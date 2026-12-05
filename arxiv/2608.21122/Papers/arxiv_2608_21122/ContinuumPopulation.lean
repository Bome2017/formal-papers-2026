module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Fryzlewicz, "LABS: Extending the
   scope of binary segmentation via a look-ahead device", arXiv:2608.21122 (v1),
   https://arxiv.org/abs/2608.21122. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2608_21122.ContinuumKernel

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_21122.DiscreteSignal

/-!
# Weighted Discretization and Riemann Approximation for LABS

This module formalizes the weighted discrete-to-continuum Gram discretization error bounds for
projected hinges and the uniform Riemann discretization estimate comparing normalized empirical
contrast profiles against noiseless population profiles on tracking windows.

## Main declarations
- `weightedDiscretization_norm`, `weightedDiscretization_inner`, `weightedDiscretization_ratio`:
  weighted discretization error bounds for the discrete projected hinge norm, inner product,
  and normalized contrast ratio.
- `discreteProfile_sub_continuum_bound`: uniform Riemann discretization estimate between the
  empirical piecewise-linear contrast profile and the continuum population profile.

## Source correspondence
Formalizes Supplement Section S2.7 (`\ref{lem:weighted}` and `\eqref{eq:riemann}`) of
Piotr Fryzlewicz, *"LABS: Extending the scope of binary segmentation via a look-ahead device"*,
`arXiv:2608.21122v1`.

## Formalization Notes
None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_21122

section Discretization

private lemma hinge_add_one_right' (k k' : ℕ) :
    max ((((k + k') + 1 : ℕ) : ℝ) - (k : ℝ)) 0 = (k' : ℝ) + 1 := by
  rw [max_eq_left] <;> [push_cast; push_cast] <;> linarith

private lemma sum_fin_hinge' (k k' : ℕ) :
    ∑ i : Fin (k + k'), max (((i.1 + 1 : ℕ) : ℝ) - (k : ℝ)) 0 =
      (k' : ℝ) * ((k' : ℝ) + 1) / 2 := by
  induction k' with
  | zero =>
      refine (Finset.sum_eq_zero fun i _ ↦ ?_).trans (by ring)
      have hi : ((i.1 + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast i.2
      rw [max_eq_right (by linarith)]
  | succ k' ih =>
      rw [show k + (k' + 1) = (k + k') + 1 from rfl, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]; rw [ih, hinge_add_one_right']; push_cast; ring

private lemma sum_fin_hinge_sq' (k k' : ℕ) :
    ∑ i : Fin (k + k'), (max (((i.1 + 1 : ℕ) : ℝ) - (k : ℝ)) 0) ^ 2 =
      (k' : ℝ) * ((k' : ℝ) + 1) * (2 * (k' : ℝ) + 1) / 6 := by
  induction k' with
  | zero =>
      refine (Finset.sum_eq_zero fun i _ ↦ ?_).trans (by ring)
      have hi : ((i.1 + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast i.2
      rw [max_eq_right (by linarith)]; norm_num
  | succ k' ih =>
      rw [show k + (k' + 1) = (k + k') + 1 from rfl, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]; rw [ih, hinge_add_one_right']; push_cast; ring

private lemma inner_localHinge_windowConst' {m k : ℕ} (_hk : k ≤ m) :
    inner ℝ (localHingeVec m k) (windowConstVec m) =
      ((m - k : ℕ) : ℝ) * (((m - k : ℕ) : ℝ) + 1) / 2 := by
  obtain ⟨k', rfl⟩ : ∃ k', m = k + k' := ⟨m - k, by omega⟩
  rw [Nat.add_sub_cancel_left]
  simp only [PiLp.inner_apply, localHingeVec_apply, windowConstVec_apply, RCLike.inner_apply,
    conj_trivial, one_mul]
  exact sum_fin_hinge' k k'

private lemma normSq_localHinge' {m k : ℕ} (_hk : k ≤ m) :
    ‖localHingeVec m k‖ ^ 2 =
      ((m - k : ℕ) : ℝ) * (((m - k : ℕ) : ℝ) + 1) * (2 * ((m - k : ℕ) : ℝ) + 1) / 6 := by
  obtain ⟨k', rfl⟩ : ∃ k', m = k + k' := ⟨m - k, by omega⟩
  rw [Nat.add_sub_cancel_left, EuclideanSpace.real_norm_sq_eq]
  simp only [localHingeVec_apply]; exact sum_fin_hinge_sq' k k'

private lemma inner_localHinge_localHinge {m k r : ℕ} (hkr : k ≤ r) (_hrm : r ≤ m) :
    inner ℝ (localHingeVec m k) (localHingeVec m r) =
      ‖localHingeVec m r‖ ^ 2 +
        ((r - k : ℕ) : ℝ) * inner ℝ (localHingeVec m r) (windowConstVec m) := by
  rw [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [localHingeVec_apply, windowConstVec_apply, RCLike.inner_apply, conj_trivial, one_mul]
  by_cases hir : i.1 + 1 ≤ r
  · have hle : ((i.1 + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hir
    rw [max_eq_right (by linarith)]; ring
  · have hgt : r < i.1 + 1 := Nat.lt_of_not_ge hir
    have hlt_r : (r : ℝ) < ((i.1 + 1 : ℕ) : ℝ) := by exact_mod_cast hgt
    have hlt_k : (k : ℝ) < ((i.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (lt_of_le_of_lt hkr hgt)
    rw [max_eq_left (by linarith), max_eq_left (by linarith), Nat.cast_sub hkr]; ring

private lemma projHingeVec_one_eq_zero (m : ℕ) : projHingeVec m 1 = 0 := by
  have hmem : localHingeVec m 1 ∈ windowAffineSubspace m := by
    have heq : localHingeVec m 1 = windowLinVec m - windowConstVec m := by
      ext i
      simp only [localHingeVec_apply, PiLp.sub_apply, windowLinVec_apply, windowConstVec_apply,
        Nat.cast_one]
      have hi : (1 : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ i.1 + 1)
      rw [max_eq_left (by linarith)]
    rw [heq]
    exact Submodule.sub_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  rw [projHingeVec_def, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_eq_self_iff.mpr hmem, sub_self]

private lemma inner_projHingeVec_localHinge {m r k : ℕ} (_hr2 : 2 ≤ r) (_hrm : r ≤ m - 1)
    (_hk1 : 1 ≤ k) (_hkm : k ≤ m - 1) :
    inner ℝ (projHingeVec m r) (localHingeVec m k) =
      inner ℝ (projHingeVec m k) (projHingeVec m r) :=
  (real_inner_comm _ _).trans
    (inner_localHingeVec_eq_projHingeVec
      (u := projHingeVec m r) (Submodule.starProjection_apply_mem _ _))

private lemma unitGram_flip (p v : ℝ) : unitGram (1 - p) (1 - v) = unitGram p v := by
  rw [unitGram_symm (1 - p) (1 - v)]
  rcases le_total v p with h | h <;>
    [rw [unitGram_def, unitGram_def, max_eq_right (by linarith), max_eq_right (by linarith)];
     rw [unitGram_def, unitGram_def, max_eq_left (by linarith), max_eq_left (by linarith)]] <;> ring

private lemma inner_projHingeVec_eq {m k r : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ r) (hrm : r ≤ m - 1) :
    inner ℝ (projHingeVec m k) (projHingeVec m r) =
      ((k : ℝ) * ((m - r + 1 : ℕ) : ℝ) * ((k : ℝ) - 1) * (((m - r + 1 : ℕ) : ℝ) - 1) *
        (2 * (k : ℝ) * ((m - r + 1 : ℕ) : ℝ) - (k : ℝ) - ((m - r + 1 : ℕ) : ℝ) + 2 +
          3 * ((r - k : ℕ) : ℝ) * (m : ℝ))) /
        (6 * ((m : ℝ) - 1) * (m : ℝ) * ((m : ℝ) + 1)) := by
  by_cases hk2 : 2 ≤ k
  · have hm3 : 3 ≤ m := by omega
    have hkm : k ≤ m - 1 := by omega
    have hr2 : 2 ≤ r := by omega
    set k' : ℝ := ((m - k : ℕ) : ℝ)
    set c₀ : ℝ := -((k : ℝ) * k' * (k' + 1)) / ((m : ℝ) * ((m : ℝ) - 1))
    set c₁ : ℝ := (k' * (k' + 1) * (3 * (k : ℝ) + k' - 1)) / ((m : ℝ) * ((m : ℝ) ^ 2 - 1))
    have hpk : projHingeVec m k =
        localHingeVec m k - (c₀ • windowConstVec m + c₁ • windowLinVec m) := by
      ext i; rw [projHingeVec_apply hk2 hkm i]
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, localHingeVec_apply,
        windowConstVec_apply, windowLinVec_apply, smul_eq_mul, mul_one, c₀, c₁, k']; ring
    have hstep : inner ℝ (projHingeVec m k) (projHingeVec m r) =
        inner ℝ (projHingeVec m k) (localHingeVec m r) :=
      (real_inner_comm _ _).trans (inner_projHingeVec_localHinge hk2 hkm (by omega) hrm).symm
    set r' : ℝ := ((m - r : ℕ) : ℝ)
    have hlin_r : inner ℝ (windowLinVec m) (localHingeVec m r) =
        r' * (r' + 1) * (3 * (r : ℝ) + 2 * r' + 1) / 6 := by
      rw [real_inner_comm]
      obtain ⟨s, hs⟩ : ∃ s, m = r + s := ⟨m - r, by omega⟩
      have hrs : r' = (s : ℝ) := by dsimp [r']; rw [hs, Nat.add_sub_cancel_left]
      rw [hrs]
      simp only [PiLp.inner_apply, localHingeVec_apply, windowLinVec_apply, RCLike.inner_apply,
        conj_trivial]
      clear hrm hm3 hkm hrs hstep hpk c₁ c₀ k'
      subst hs
      induction s with
      | zero =>
          refine (Finset.sum_eq_zero fun i _ ↦ ?_).trans (by ring)
          have hi : ((i.1 + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast i.2
          rw [max_eq_right (by linarith), mul_zero]
      | succ s ih =>
          rw [show r + (s + 1) = (r + s) + 1 from rfl, Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]; rw [ih, hinge_add_one_right']; push_cast; ring
    have hcw_r : inner ℝ (windowConstVec m) (localHingeVec m r) = r' * (r' + 1) / 2 := by
      rw [real_inner_comm]; exact inner_localHinge_windowConst' (by omega)
    rw [hstep, hpk, inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left,
      inner_localHinge_localHinge hkr (by omega), normSq_localHinge' (by omega),
      inner_localHinge_windowConst' (by omega), hcw_r, hlin_r]
    obtain ⟨k'ₙ, hk'ₙ⟩ : ∃ k'ₙ, m = k + k'ₙ := ⟨m - k, by omega⟩
    obtain ⟨r'ₙ, hr'ₙ⟩ : ∃ r'ₙ, m = r + r'ₙ := ⟨m - r, by omega⟩
    have hm_cast : (m : ℝ) = (k : ℝ) + (k'ₙ : ℝ) := by exact_mod_cast hk'ₙ
    have hk'_cast : k' = (k'ₙ : ℝ) := by dsimp [k']; rw [hk'ₙ, Nat.add_sub_cancel_left]
    have hr'_cast : r' = (r'ₙ : ℝ) := by dsimp [r']; rw [hr'ₙ, Nat.add_sub_cancel_left]
    have hm_cast2 : (m : ℝ) = (r : ℝ) + (r'ₙ : ℝ) := by exact_mod_cast hr'ₙ
    have hmr1 : ((m - r + 1 : ℕ) : ℝ) = (r'ₙ : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_one, ← hr'_cast]
    have hrk : ((r - k : ℕ) : ℝ) = (r : ℝ) - (k : ℝ) := Nat.cast_sub hkr
    have hm3' : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
    have hmr_cast : ((m - r : ℕ) : ℝ) = (r'ₙ : ℝ) := by rw [hr'ₙ, Nat.add_sub_cancel_left]
    have hr'_sub : (r'ₙ : ℝ) = (k : ℝ) + (k'ₙ : ℝ) - (r : ℝ) := by linarith
    rw [hmr1, hrk, hmr_cast]
    dsimp only [c₀, c₁]
    have hsq_diff :
        ((k : ℝ) + (k'ₙ : ℝ)) ^ 2 - 1 =
          ((k : ℝ) + (k'ₙ : ℝ) - 1) * ((k : ℝ) + (k'ₙ : ℝ) + 1) := by ring
    rw [hk'_cast, hr'_cast, starRingEnd_apply, star_trivial, starRingEnd_apply, star_trivial,
      hm_cast, hr'_sub, hsq_diff]
    have hne1 : (k : ℝ) + (k'ₙ : ℝ) ≠ 0 := by linarith
    have hne2 : (k : ℝ) + (k'ₙ : ℝ) - 1 ≠ 0 := by linarith
    have hne4 : (k : ℝ) + (k'ₙ : ℝ) + 1 ≠ 0 := by linarith
    field_simp
    ring
  · have hk_eq : k = 1 := by omega
    subst hk_eq; rw [projHingeVec_one_eq_zero m, inner_zero_left]
    push_cast; ring

private lemma prod_le_one {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (_hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    x * y ≤ 1 := by nlinarith

private lemma min_mul_max_self (a b : ℝ) : min a b * max a b = a * b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, mul_comm]

private lemma half_le_max_one_sub (v : ℝ) : 1 / 2 ≤ max v (1 - v) := by
  rcases le_total v (1 / 2) with h | h
  · exact le_trans (by linarith) (le_max_right v (1 - v))
  · exact le_trans h (le_max_left v (1 - v))

private lemma weighted_norm_poly_id {m r : ℝ} (hm : m ≠ 0) (hm1 : m - 1 ≠ 0) (hmp1 : m + 1 ≠ 0) :
    let v := r / m
    let h := m⁻¹
    let b := m * (1 - v + h)
    (r * b * (r - 1) * (b - 1) * (2 * r * b - r - b + 2)) /
        (6 * (m + 1 - 2) * (m + 1 - 1) * (m + 1)) / m ^ 3 -
      v ^ 3 * (1 - v) ^ 3 / 3 =
      (h * v * (v - 1) / (6 * (h ^ 2 - 1))) *
        (-h ^ 3 + h * (2 * v ^ 4 - 4 * v ^ 3 + 7 * v ^ 2 - 5 * v + 1) -
          3 * v * (2 * v - 1) * (v - 1)) := by
  intro v h b
  have hm1' : m + 1 - 2 ≠ 0 := fun e ↦ hm1 (by linarith)
  have hm0' : m + 1 - 1 ≠ 0 := fun e ↦ hm (by linarith)
  have h1m2 : (1 : ℝ) - m ^ 2 ≠ 0 := by
    intro heq
    have hmul : (m - 1) * (m + 1) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).elim hm1 hmp1
  dsimp [v, h, b]; field_simp; ring

private lemma weighted_inner_poly_id {m k r : ℝ} (hm : m ≠ 0) (hm1 : m - 1 ≠ 0) (hmp1 : m + 1 ≠ 0) :
    let u := k / m
    let v := r / m
    let h := m⁻¹
    let b := m * (1 - v + h)
    let rk := m * (v - u)
    (k * b * (k - 1) * (b - 1) * (2 * k * b - k - b + 2 + 3 * rk * m)) /
        (6 * (m - 1) * m * (m + 1)) / m ^ 3 -
      (-u ^ 2 * (1 - v) ^ 2 * (2 * u * v + u - 3 * v) / 6) =
      (h * u * (v - 1) / (6 * (h ^ 2 - 1))) *
        (-h ^ 3 + 2 * h * u ^ 2 * v ^ 2 - h * u ^ 2 * v - 3 * h * u * v ^ 2 +
          6 * h * u * v + h * v ^ 2 - 5 * h * v + h - 3 * u ^ 2 * v - 3 * u * v ^ 2 +
          6 * u * v + 3 * v ^ 2 - 3 * v) := by
  intro u v h b rk
  have h1m2 : (1 : ℝ) - m ^ 2 ≠ 0 := by
    intro heq
    have hmul : (m - 1) * (m + 1) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).elim hm1 hmp1
  dsimp [u, v, h, b, rk]; field_simp; ring

/-- Weighted discretization error for the squared norm
$N_m(v) = \|\psi_r\|^2 / m^3$ on $[0, 1]$. -/
theorem weightedDiscretization_norm :
    ∃ C > 0, ∀ {m r : ℕ}, 4 ≤ m → 2 ≤ r → r ≤ m - 1 →
      let v : ℝ := (r : ℝ) / (m : ℝ)
      let w : ℝ := min v (1 - v)
      |(‖projHingeVec m r‖ ^ 2 / (m : ℝ) ^ 3) -
        (∫ u in (0 : ℝ)..1, continuumProjHinge 0 1 v u ^ 2)| ≤
        C * (m : ℝ)⁻¹ * w ^ 2 := by
  refine ⟨6, by norm_num, fun {m r} hm hr2 hrm ↦ ?_⟩
  intro v w
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hr2' : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
  have hr1_le : (r : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : r + 1 ≤ m)
  have hr_le : (r : ℝ) ≤ (m : ℝ) - 1 := by linarith
  set h : ℝ := (m : ℝ)⁻¹
  have hh0 : 0 < h := inv_pos.mpr hm_pos
  have hh4 : h ≤ 1 / 4 := by rw [inv_le_iff_one_le_mul₀ hm_pos]; linarith
  have hv0 : 0 ≤ v := by positivity
  have hv1 : v ≤ 1 := (div_le_one hm_pos).mpr (by linarith)
  have h1v : 0 ≤ 1 - v := sub_nonneg.mpr hv1
  have hw0 : 0 ≤ w := le_min hv0 h1v
  have hvw : v * (1 - v) ≤ w := by
    dsimp [w]
    rcases le_total v (1 - v) with hle | hle <;>
      [rw [min_eq_left hle]; rw [min_eq_right hle]] <;> nlinarith
  have hmr1 : ((m - r + 1 : ℕ) : ℝ) = (m : ℝ) * (1 - v + h) := by
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega)]; dsimp [v, h]; field_simp
  have hsum : (r : ℝ) + (m : ℝ) * (1 - v + h) = (m : ℝ) + 1 := by
    dsimp [v, h]; field_simp; ring
  rw [normSq_projHingeVec_eq hr2 hrm, continuum_normSq_unit hv0 hv1, hmr1, hsum,
    weighted_norm_poly_id hm_pos.ne' (by linarith) (by positivity), abs_mul]
  have hfac1 : |h * v * (v - 1) / (6 * (h ^ 2 - 1))| ≤ (1 / 4) * h * w := by
    have hden_ge : 4 ≤ 6 * (1 - h ^ 2) := by nlinarith [hh0, hh4]
    have hnum_nn : 0 ≤ h * (v * (1 - v)) / (6 * (1 - h ^ 2)) :=
      div_nonneg (mul_nonneg hh0.le (mul_nonneg hv0 h1v)) (by linarith)
    rw [show h * v * (v - 1) / (6 * (h ^ 2 - 1)) =
        -(h * (v * (1 - v))) / -(6 * (1 - h ^ 2)) by ring,
      neg_div_neg_eq, abs_of_nonneg hnum_nn]
    calc h * (v * (1 - v)) / (6 * (1 - h ^ 2))
        ≤ (h * w) / 4 := div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hvw hh0.le) (by norm_num) hden_ge
      _ = (1 / 4) * h * w := by ring
  have hpoly : |2 * v ^ 4 - 4 * v ^ 3 + 7 * v ^ 2 - 5 * v + 1| ≤ 19 :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg v, sq_nonneg (v ^ 2)],
      by nlinarith [sq_nonneg v, sq_nonneg (v ^ 2)]⟩
  have h2v1 : |2 * v - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hfac2 :
      |-h ^ 3 + h * (2 * v ^ 4 - 4 * v ^ 3 + 7 * v ^ 2 - 5 * v + 1) -
          3 * v * (2 * v - 1) * (v - 1)| ≤ 23 * w := by
    have htri :
        |-h ^ 3 + h * (2 * v ^ 4 - 4 * v ^ 3 + 7 * v ^ 2 - 5 * v + 1) -
            3 * v * (2 * v - 1) * (v - 1)| ≤
          h ^ 3 + h * |2 * v ^ 4 - 4 * v ^ 3 + 7 * v ^ 2 - 5 * v + 1| +
            3 * (v * (1 - v)) * |2 * v - 1| := by
      have h3eq : |3 * v * (2 * v - 1) * (v - 1)| = 3 * (v * (1 - v)) * |2 * v - 1| := by
        rw [show 3 * v * (2 * v - 1) * (v - 1) = -(3 * (v * (1 - v)) * (2 * v - 1)) by ring,
          abs_neg, abs_mul, abs_of_nonneg (by positivity)]
      calc _ ≤ |-h ^ 3 + h * (2 * v ^ 4 - 4 * v ^ 3 + 7 * v ^ 2 - 5 * v + 1)| +
              |3 * v * (2 * v - 1) * (v - 1)| := abs_sub _ _
        _ ≤ |-h ^ 3| + |h * (2 * v ^ 4 - 4 * v ^ 3 + 7 * v ^ 2 - 5 * v + 1)| +
              3 * (v * (1 - v)) * |2 * v - 1| := by
            linarith [abs_add_le (-h ^ 3) (h * (2 * v ^ 4 - 4 * v ^ 3 + 7 * v ^ 2 - 5 * v + 1))]
        _ = _ := by rw [abs_neg, abs_of_nonneg (by positivity), abs_mul, abs_of_pos hh0]
    have hh3 : h ^ 3 ≤ h := by nlinarith [hh0, hh4]
    have ht2 : h * |2 * v ^ 4 - 4 * v ^ 3 + 7 * v ^ 2 - 5 * v + 1| ≤ h * 19 :=
      mul_le_mul_of_nonneg_left hpoly hh0.le
    have ht3 : 3 * (v * (1 - v)) * |2 * v - 1| ≤ 3 * w * 1 := by
      calc 3 * (v * (1 - v)) * |2 * v - 1|
          ≤ 3 * (v * (1 - v)) * 1 := mul_le_mul_of_nonneg_left h2v1 (by positivity)
        _ ≤ 3 * w * 1 := by linarith
    have hhw : h ≤ w := by
      refine le_min ?_ ?_
      · dsimp [v, h]; rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right (by linarith) hm_pos.le
      · rw [show 1 - v = ((m : ℝ) - (r : ℝ)) * h by dsimp [v, h]; field_simp]
        nlinarith [hh0, hr_le]
    linarith
  calc _ ≤ ((1 / 4) * h * w) * (23 * w) := mul_le_mul hfac1 hfac2 (abs_nonneg _) (by positivity)
    _ ≤ 6 * h * w ^ 2 := by nlinarith [sq_nonneg w]

private lemma rle_poly_bound {h u v : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    |-h ^ 3 + 2 * h * u ^ 2 * v ^ 2 - h * u ^ 2 * v - 3 * h * u * v ^ 2 +
      6 * h * u * v + h * v ^ 2 - 5 * h * v + h - 3 * u ^ 2 * v - 3 * u * v ^ 2 +
      6 * u * v + 3 * v ^ 2 - 3 * v| ≤ 38 := by
  have hu2 : u ^ 2 ≤ 1 := by nlinarith
  have hv2 : v ^ 2 ≤ 1 := by nlinarith
  have hh3 : h ^ 3 ≤ 1 := pow_le_one₀ hh0 hh1
  have huv : u * v ≤ 1 := prod_le_one hu0 hu1 hv0 hv1
  have b1 : h * u ^ 2 * v ^ 2 ≤ 1 := by
    calc h * u ^ 2 * v ^ 2 ≤ 1 * 1 ^ 2 * 1 ^ 2 := by gcongr
      _ = 1 := by norm_num
  have b2 : h * u * v ≤ 1 := by
    calc h * u * v ≤ 1 * 1 * 1 := by gcongr
      _ = 1 := by norm_num
  have b3 : h * v ^ 2 ≤ 1 := by
    calc h * v ^ 2 ≤ 1 * 1 ^ 2 := by gcongr
      _ = 1 := by norm_num
  have b4 : h * u ^ 2 * v ≤ 1 := by
    calc h * u ^ 2 * v ≤ 1 * 1 ^ 2 * 1 := by gcongr
      _ = 1 := by norm_num
  have b5 : h * u * v ^ 2 ≤ 1 := by
    calc h * u * v ^ 2 ≤ 1 * 1 * 1 ^ 2 := by gcongr
      _ = 1 := by norm_num
  have b6 : h * v ≤ 1 := by
    calc h * v ≤ 1 * 1 := by gcongr
      _ = 1 := by norm_num
  have b7 : u ^ 2 * v ≤ 1 := by
    calc u ^ 2 * v ≤ 1 ^ 2 * 1 := by gcongr
      _ = 1 := by norm_num
  have b8 : u * v ^ 2 ≤ 1 := by
    calc u * v ^ 2 ≤ 1 * 1 ^ 2 := by gcongr
      _ = 1 := by norm_num
  have n1 : 0 ≤ h * u ^ 2 * v ^ 2 := by positivity
  have n2 : 0 ≤ h * u * v := by positivity
  have n3 : 0 ≤ h * v ^ 2 := by positivity
  have n4 : 0 ≤ h * u ^ 2 * v := by positivity
  have n5 : 0 ≤ h * u * v ^ 2 := by positivity
  have n6 : 0 ≤ h * v := by positivity
  have n7 : 0 ≤ u ^ 2 * v := by positivity
  have n8 : 0 ≤ u * v ^ 2 := by positivity
  have n9 : 0 ≤ h ^ 3 := by positivity
  have n10 : 0 ≤ u * v := by positivity
  have n11 : 0 ≤ v ^ 2 := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma weightedDiscretization_inner_le {m k r : ℕ} (hm : 4 ≤ m) (hk1 : 1 ≤ k)
    (hkr : k ≤ r) (hrm : r ≤ m - 1) :
    let u : ℝ := (k : ℝ) / (m : ℝ)
    let v : ℝ := (r : ℝ) / (m : ℝ)
    |(inner ℝ (projHingeVec m k) (projHingeVec m r) / (m : ℝ) ^ 3) -
      (∫ x in (0 : ℝ)..1, continuumProjHinge 0 1 u x * continuumProjHinge 0 1 v x)| ≤
      10 * (m : ℝ)⁻¹ * (u * (1 - v)) := by
  intro u v
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set h : ℝ := (m : ℝ)⁻¹
  have hh0 : 0 < h := inv_pos.mpr hm_pos
  have hh4 : h ≤ 1 / 4 := by rw [inv_le_iff_one_le_mul₀ hm_pos]; linarith
  have hu0 : 0 ≤ u := by positivity
  have huv : u ≤ v := div_le_div_of_nonneg_right (by exact_mod_cast hkr) hm_pos.le
  have hv1 : v ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast (by omega : r ≤ m))
  have hu1 : u ≤ 1 := huv.trans hv1
  have hv0 : 0 ≤ v := hu0.trans huv
  have hmr1 : ((m - r + 1 : ℕ) : ℝ) = (m : ℝ) * (1 - v + h) := by
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega)]; dsimp [v, h]; field_simp
  have hrk : ((r - k : ℕ) : ℝ) = (m : ℝ) * (v - u) := by
    rw [Nat.cast_sub hkr]; dsimp [u, v]; field_simp
  rw [inner_projHingeVec_eq hk1 hkr hrm, continuum_inner_unit_simplified hu0 huv hv1, hmr1, hrk,
    weighted_inner_poly_id hm_pos.ne' (by linarith) (by positivity), abs_mul]
  have hfac1 : |h * u * (v - 1) / (6 * (h ^ 2 - 1))| ≤ (1 / 4) * h * (u * (1 - v)) := by
    have hden_ge : 4 ≤ 6 * (1 - h ^ 2) := by nlinarith [hh0, hh4]
    have hnum_nn : 0 ≤ h * (u * (1 - v)) / (6 * (1 - h ^ 2)) :=
      div_nonneg (mul_nonneg hh0.le (mul_nonneg hu0 (sub_nonneg.mpr hv1))) (by linarith)
    rw [show h * u * (v - 1) / (6 * (h ^ 2 - 1)) =
        -(h * (u * (1 - v))) / -(6 * (1 - h ^ 2)) by ring,
      neg_div_neg_eq, abs_of_nonneg hnum_nn]
    calc h * (u * (1 - v)) / (6 * (1 - h ^ 2))
        ≤ (h * (u * (1 - v))) / 4 := div_le_div₀ (by positivity) le_rfl (by norm_num) hden_ge
      _ = (1 / 4) * h * (u * (1 - v)) := by ring
  have hRle := rle_poly_bound hh0.le (by linarith) hu0 hu1 hv0 hv1
  calc _ ≤ ((1 / 4) * h * (u * (1 - v))) * 38 :=
        mul_le_mul hfac1 hRle (abs_nonneg _) (by positivity)
    _ ≤ 10 * h * (u * (1 - v)) := by nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hv1)]

/-- Weighted discretization error for the Gram inner product
$G_m(u, v) = \langle \psi_k, \psi_r \rangle / m^3$ on $[0, 1]^2$. -/
theorem weightedDiscretization_inner {γ : ℝ} (_hγ0 : 0 < γ) (_hγ1 : γ ≤ 1 / 2) :
    ∃ C_γ > 0, ∀ {m k r : ℕ}, 4 ≤ m → 1 ≤ k → k ≤ m - 1 → 2 ≤ r → r ≤ m - 1 →
      γ ≤ (k : ℝ) / (m : ℝ) → (k : ℝ) / (m : ℝ) ≤ 1 - γ →
      let u : ℝ := (k : ℝ) / (m : ℝ)
      let v : ℝ := (r : ℝ) / (m : ℝ)
      let w : ℝ := min v (1 - v)
      |(inner ℝ (projHingeVec m k) (projHingeVec m r) / (m : ℝ) ^ 3) -
        (∫ x in (0 : ℝ)..1, continuumProjHinge 0 1 u x * continuumProjHinge 0 1 v x)| ≤
        C_γ * (m : ℝ)⁻¹ * w := by
  refine ⟨10, by norm_num, fun {m k r} hm hk1 hkm hr2 hrm _ _ ↦ ?_⟩
  intro u v w
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast (by omega : k ≤ m))
  have hv0 : 0 ≤ v := by positivity
  have hv1 : v ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast (by omega : r ≤ m))
  by_cases hkr : k ≤ r
  · have hbound := weightedDiscretization_inner_le hm hk1 hkr hrm
    have huv : u ≤ v := div_le_div_of_nonneg_right (by exact_mod_cast hkr) hm_pos.le
    have huw : u * (1 - v) ≤ w :=
      le_min (by nlinarith) (mul_le_of_le_one_left (sub_nonneg.mpr hv1) hu1)
    exact hbound.trans (mul_le_mul_of_nonneg_left huw (by positivity))
  · have hrk : r ≤ k := by omega
    have hr1 : 1 ≤ r := by omega
    have hcomm1 : inner ℝ (projHingeVec m k) (projHingeVec m r) =
        inner ℝ (projHingeVec m r) (projHingeVec m k) := real_inner_comm _ _
    have hcomm2 :
        (∫ x in (0 : ℝ)..1, continuumProjHinge 0 1 u x * continuumProjHinge 0 1 v x) =
          ∫ x in (0 : ℝ)..1, continuumProjHinge 0 1 v x * continuumProjHinge 0 1 u x :=
      intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
    rw [hcomm1, hcomm2]
    have hbound := weightedDiscretization_inner_le hm hr1 hrk hkm
    have hvu : v ≤ u := div_le_div_of_nonneg_right (by exact_mod_cast hrk) hm_pos.le
    have hvw : v * (1 - u) ≤ w :=
      le_min (mul_le_of_le_one_right hv0 (sub_le_self 1 hu0))
        ((mul_le_of_le_one_left (sub_nonneg.mpr hu1) hv1).trans (by linarith))
    exact hbound.trans (mul_le_mul_of_nonneg_left hvw (by positivity))

private lemma normSq_projHingeVec_lower {m r : ℕ} (hm : 4 ≤ m) (hr2 : 2 ≤ r) (hrm : r ≤ m - 1) :
    let v : ℝ := (r : ℝ) / (m : ℝ)
    let w : ℝ := min v (1 - v)
    w ^ 3 / 384 ≤ ‖projHingeVec m r‖ ^ 2 / (m : ℝ) ^ 3 := by
  intro v w
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set a : ℝ := (r : ℝ)
  set b : ℝ := ((m - r + 1 : ℕ) : ℝ)
  have ha2 : (2 : ℝ) ≤ a := by dsimp [a]; exact_mod_cast hr2
  have hb2 : (2 : ℝ) ≤ b := by dsimp [b]; exact_mod_cast (by omega : 2 ≤ m - r + 1)
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hab_sum : a + b = (m : ℝ) + 1 := by
    dsimp [a, b]; rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega)]; ring
  rw [normSq_projHingeVec_eq hr2 hrm, hab_sum]
  have hnum : a ^ 3 * b ^ 3 / 4 ≤ a * b * (a - 1) * (b - 1) * (2 * a * b - a - b + 2) := by
    have h12 : (a / 2) * (b / 2) ≤ (a - 1) * (b - 1) :=
      mul_le_mul (by linarith) (by linarith) (div_nonneg hb_pos.le (by norm_num))
        (sub_nonneg.mpr (by linarith))
    have h123 : ((a / 2) * (b / 2)) * (a * b) ≤ (a - 1) * (b - 1) * (2 * a * b - a - b + 2) :=
      mul_le_mul h12 (by nlinarith) (mul_nonneg ha_pos.le hb_pos.le)
        (mul_nonneg (sub_nonneg.mpr (by linarith)) (sub_nonneg.mpr (by linarith)))
    calc a ^ 3 * b ^ 3 / 4 = (a * b) * (((a / 2) * (b / 2)) * (a * b)) := by ring
      _ ≤ (a * b) * ((a - 1) * (b - 1) * (2 * a * b - a - b + 2)) :=
          mul_le_mul_of_nonneg_left h123 (by positivity)
      _ = _ := by ring
  have hden : 6 * ((m : ℝ) + 1 - 2) * ((m : ℝ) + 1 - 1) * ((m : ℝ) + 1) ≤ 12 * (m : ℝ) ^ 3 := by
    calc 6 * ((m : ℝ) + 1 - 2) * ((m : ℝ) + 1 - 1) * ((m : ℝ) + 1)
        = 6 * (m : ℝ) * ((m : ℝ) ^ 2 - 1) := by ring
      _ ≤ 6 * (m : ℝ) * (m : ℝ) ^ 2 := by gcongr; linarith
      _ = 6 * (m : ℝ) ^ 3 := by ring
      _ ≤ 12 * (m : ℝ) ^ 3 := by linarith [pow_pos hm_pos 3]
  have hden_pos : 0 < 6 * ((m : ℝ) + 1 - 2) * ((m : ℝ) + 1 - 1) * ((m : ℝ) + 1) := by
    have h1 : (0 : ℝ) < (m : ℝ) + 1 - 2 := by linarith
    have h2 : (0 : ℝ) < (m : ℝ) + 1 - 1 := by linarith
    have h3 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    positivity
  have hv1 : v ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast (by omega : r ≤ m))
  have hw0 : 0 ≤ w := le_min (by positivity) (sub_nonneg.mpr hv1)
  have hab_w : (m : ℝ) ^ 2 * (w / 2) ≤ a * b := by
    have ha_eq : a = (m : ℝ) * v := by dsimp [a, v]; field_simp
    have hb_ge : (m : ℝ) * (1 - v) ≤ b := by
      dsimp [b, v]; rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega)]; field_simp; linarith
    have hvw : w / 2 ≤ v * (1 - v) := by
      calc w / 2 = w * (1 / 2) := by ring
        _ ≤ w * max v (1 - v) := mul_le_mul_of_nonneg_left (half_le_max_one_sub v) hw0
        _ = v * (1 - v) := min_mul_max_self v (1 - v)
    have h1v_nn : 0 ≤ (m : ℝ) * (1 - v) := mul_nonneg hm_pos.le (sub_nonneg.mpr hv1)
    calc (m : ℝ) ^ 2 * (w / 2)
        ≤ (m : ℝ) ^ 2 * (v * (1 - v)) := mul_le_mul_of_nonneg_left hvw (by positivity)
      _ = ((m : ℝ) * v) * ((m : ℝ) * (1 - v)) := by ring
      _ ≤ a * b := mul_le_mul (by linarith) hb_ge h1v_nn ha_pos.le
  have hab3 : (m : ℝ) ^ 6 * (w ^ 3 / 8) ≤ a ^ 3 * b ^ 3 := by
    calc (m : ℝ) ^ 6 * (w ^ 3 / 8) = ((m : ℝ) ^ 2 * (w / 2)) ^ 3 := by ring
      _ ≤ (a * b) ^ 3 := pow_le_pow_left₀ (by positivity) hab_w 3
      _ = _ := by ring
  have ha3b3 : 0 ≤ a ^ 3 * b ^ 3 / 4 :=
    div_nonneg (mul_nonneg (pow_nonneg ha_pos.le 3) (pow_nonneg hb_pos.le 3)) (by norm_num)
  have h12m3_pos : 0 < 12 * (m : ℝ) ^ 3 := mul_pos (by norm_num) (pow_pos hm_pos 3)
  have hfrac : a ^ 3 * b ^ 3 / (48 * (m : ℝ) ^ 3) ≤
      a * b * (a - 1) * (b - 1) * (2 * a * b - a - b + 2) /
        (6 * ((m : ℝ) + 1 - 2) * ((m : ℝ) + 1 - 1) * ((m : ℝ) + 1)) := by
    calc a ^ 3 * b ^ 3 / (48 * (m : ℝ) ^ 3) = (a ^ 3 * b ^ 3 / 4) / (12 * (m : ℝ) ^ 3) := by ring
      _ ≤ (a * b * (a - 1) * (b - 1) * (2 * a * b - a - b + 2)) /
            (12 * (m : ℝ) ^ 3) :=
          div_le_div_of_nonneg_right hnum h12m3_pos.le
      _ ≤ _ := div_le_div_of_nonneg_left
          (le_trans ha3b3 hnum) hden_pos hden
  have hw3_nn : 0 ≤ w ^ 3 / 8 := by positivity
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  calc w ^ 3 / 384 = ((m : ℝ) ^ 6 * (w ^ 3 / 8)) / (48 * (m : ℝ) ^ 3) / (m : ℝ) ^ 3 := by
        field_simp; ring
    _ ≤ (a ^ 3 * b ^ 3 / (48 * (m : ℝ) ^ 3)) / (m : ℝ) ^ 3 :=
          div_le_div_of_nonneg_right
            (div_le_div_of_nonneg_right hab3 (by positivity)) (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_right hfrac (by positivity)

private lemma unitGram_abs_le_of_le {γ u v : ℝ} (hγ0 : 0 < γ) (_hγ1 : γ ≤ 1 / 2)
    (hu0 : 0 ≤ u) (huk : γ ≤ u) (huv : u ≤ v) (hv1 : v ≤ 1) :
    |unitGram u v| ≤ γ⁻¹ ^ 2 * min v (1 - v) ^ 2 := by
  set w := min v (1 - v)
  have hw0 : 0 ≤ w := le_min (hu0.trans huv) (sub_nonneg.mpr hv1)
  have hgram : unitGram u v = -u ^ 2 * (1 - v) ^ 2 * (2 * u * v + u - 3 * v) / 6 := by
    rw [unitGram_def, max_eq_left (sub_nonneg.mpr huv)]; ring
  have hpoly : |2 * u * v + u - 3 * v| ≤ 6 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have h1vw : (1 - v) ^ 2 ≤ γ⁻¹ ^ 2 * w ^ 2 := by
    rcases le_total v (1 - v) with hle | hle
    · rw [show w = v from min_eq_left hle]
      have h1_le : 1 ≤ γ⁻¹ * v := by
        calc 1 = γ⁻¹ * γ := (inv_mul_cancel₀ hγ0.ne').symm
          _ ≤ γ⁻¹ * u := mul_le_mul_of_nonneg_left huk (by positivity)
          _ ≤ γ⁻¹ * v := mul_le_mul_of_nonneg_left huv (by positivity)
      calc (1 - v) ^ 2 ≤ 1 ^ 2 := by nlinarith
        _ ≤ (γ⁻¹ * v) ^ 2 := pow_le_pow_left₀ (by positivity) h1_le 2
        _ = γ⁻¹ ^ 2 * v ^ 2 := by ring
    · rw [show w = 1 - v from min_eq_right hle]
      have hγ_le1 : 1 ≤ γ⁻¹ := (one_le_inv₀ hγ0).mpr (by linarith)
      calc (1 - v) ^ 2 = 1 * (1 - v) ^ 2 := by ring
        _ ≤ γ⁻¹ ^ 2 * (1 - v) ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  rw [hgram, show -u ^ 2 * (1 - v) ^ 2 * (2 * u * v + u - 3 * v) / 6 =
    -(u ^ 2 * (1 - v) ^ 2 * ((2 * u * v + u - 3 * v) / 6)) by ring,
    abs_neg, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
  have h6 : |(2 * u * v + u - 3 * v) / 6| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; linarith
  calc u ^ 2 * (1 - v) ^ 2 * |(2 * u * v + u - 3 * v) / 6|
      ≤ 1 * (γ⁻¹ ^ 2 * w ^ 2) * 1 :=
        mul_le_mul (mul_le_mul (by nlinarith) h1vw (sq_nonneg _) (by positivity))
          h6 (abs_nonneg _) (by positivity)
    _ = γ⁻¹ ^ 2 * w ^ 2 := by ring

/-- Weighted discretization error for the normalized ratio
$G_m(u, v) / \sqrt{N_m(v)}$. -/
theorem weightedDiscretization_ratio {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) :
    ∃ C_γ > 0, ∀ {m k r : ℕ}, 4 ≤ m → 1 ≤ k → k ≤ m - 1 → 2 ≤ r → r ≤ m - 1 →
      γ ≤ (k : ℝ) / (m : ℝ) → (k : ℝ) / (m : ℝ) ≤ 1 - γ →
      let u : ℝ := (k : ℝ) / (m : ℝ)
      let v : ℝ := (r : ℝ) / (m : ℝ)
      let w : ℝ := min v (1 - v)
      |((inner ℝ (projHingeVec m k) (projHingeVec m r) / (m : ℝ) ^ 3) /
          Real.sqrt (‖projHingeVec m r‖ ^ 2 / (m : ℝ) ^ 3)) -
        ((∫ x in (0 : ℝ)..1, continuumProjHinge 0 1 u x * continuumProjHinge 0 1 v x) /
          Real.sqrt (∫ x in (0 : ℝ)..1, continuumProjHinge 0 1 v x ^ 2))| ≤
        C_γ / ((m : ℝ) * Real.sqrt w) := by
  obtain ⟨C_N, hCN, hN_bound⟩ := weightedDiscretization_norm
  obtain ⟨C_G, hCG, hG_bound⟩ := weightedDiscretization_inner hγ0 hγ1
  refine ⟨20 * C_G + 500 * C_N * γ⁻¹ ^ 2, by positivity,
    fun {m k r} hm hk1 hkm hr2 hrm huk hku ↦ ?_⟩
  intro u v w
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast (by omega : k ≤ m))
  have hv0 : 0 < v := div_pos (by exact_mod_cast (by omega : 0 < r)) hm_pos
  have hv1 : v < 1 := (div_lt_one hm_pos).mpr (by exact_mod_cast (by omega : r < m))
  have h1v : 0 < 1 - v := sub_pos.mpr hv1
  have hw_pos : 0 < w := lt_min hv0 h1v
  set Gm := inner ℝ (projHingeVec m k) (projHingeVec m r) / (m : ℝ) ^ 3
  set Nm := ‖projHingeVec m r‖ ^ 2 / (m : ℝ) ^ 3
  set G := ∫ x in (0 : ℝ)..1, continuumProjHinge 0 1 u x * continuumProjHinge 0 1 v x
  set Nval := ∫ x in (0 : ℝ)..1, continuumProjHinge 0 1 v x ^ 2
  have hN_low : w ^ 3 / 24 ≤ Nval := by
    rw [show Nval = v ^ 3 * (1 - v) ^ 3 / 3 from continuum_normSq_unit hv0.le hv1.le]
    have hvw : w / 2 ≤ v * (1 - v) := by
      calc w / 2 = w * (1 / 2) := by ring
        _ ≤ w * max v (1 - v) := mul_le_mul_of_nonneg_left (half_le_max_one_sub v) hw_pos.le
        _ = v * (1 - v) := min_mul_max_self v (1 - v)
    calc w ^ 3 / 24 = (w / 2) ^ 3 / 3 := by ring
      _ ≤ (v * (1 - v)) ^ 3 / 3 := div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hvw 3) (by norm_num)
      _ = _ := by ring
  have hNm_low : w ^ 3 / 384 ≤ Nm := normSq_projHingeVec_lower hm hr2 hrm
  have hN_pos : 0 < Nval := lt_of_lt_of_le (by positivity) hN_low
  have hNm_pos : 0 < Nm := lt_of_lt_of_le (by positivity) hNm_low
  have hsN_pos : 0 < Real.sqrt Nval := Real.sqrt_pos.mpr hN_pos
  have hsNm_pos : 0 < Real.sqrt Nm := Real.sqrt_pos.mpr hNm_pos
  have hsplit : Gm / Real.sqrt Nm - G / Real.sqrt Nval =
      (Gm - G) / Real.sqrt Nm +
        G * (Nval - Nm) / (Real.sqrt Nm * Real.sqrt Nval * (Real.sqrt Nm + Real.sqrt Nval)) := by
    have hsum_pos : 0 < Real.sqrt Nm + Real.sqrt Nval := by positivity
    have hdiff : Nval - Nm = (Real.sqrt Nval - Real.sqrt Nm) * (Real.sqrt Nval + Real.sqrt Nm) := by
      nlinarith [Real.mul_self_sqrt hN_pos.le, Real.mul_self_sqrt hNm_pos.le]
    rw [hdiff]; field_simp; ring
  have hG_bound' : |G| ≤ γ⁻¹ ^ 2 * w ^ 2 := by
    rw [show G = unitGram u v from unitGram_eq_inner ⟨hu0, hu1⟩ ⟨hv0.le, hv1.le⟩]
    rcases le_total u v with huv | hvu
    · exact unitGram_abs_le_of_le hγ0 hγ1 hu0 huk huv hv1.le
    · have h1 : unitGram u v = unitGram (1 - u) (1 - v) := by
        rw [unitGram_def, unitGram_def, max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      rw [h1, show w = min (1 - v) (1 - (1 - v)) by dsimp [w]; rw [sub_sub_cancel, min_comm]]
      exact unitGram_abs_le_of_le hγ0 hγ1 (by linarith) (by linarith) (by linarith) (by linarith)
  have hsNm_low : w * Real.sqrt w / 20 ≤ Real.sqrt Nm := by
    refine Real.le_sqrt_of_sq_le ?_
    calc (w * Real.sqrt w / 20) ^ 2 = w ^ 2 * (Real.sqrt w) ^ 2 / 400 := by ring
      _ = w ^ 3 / 400 := by rw [Real.sq_sqrt hw_pos.le]; ring
      _ ≤ w ^ 3 / 384 := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
      _ ≤ Nm := hNm_low
  have hsN_low : w * Real.sqrt w / 5 ≤ Real.sqrt Nval := by
    refine Real.le_sqrt_of_sq_le ?_
    calc (w * Real.sqrt w / 5) ^ 2 = w ^ 2 * (Real.sqrt w) ^ 2 / 25 := by ring
      _ = w ^ 3 / 25 := by rw [Real.sq_sqrt hw_pos.le]; ring
      _ ≤ w ^ 3 / 24 := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
      _ ≤ Nval := hN_low
  have hterm1 : |(Gm - G) / Real.sqrt Nm| ≤ 20 * C_G / ((m : ℝ) * Real.sqrt w) := by
    rw [abs_div, abs_of_pos hsNm_pos]
    calc |Gm - G| / Real.sqrt Nm
        ≤ (C_G * (m : ℝ)⁻¹ * w) / (w * Real.sqrt w / 20) :=
          div_le_div₀ (by positivity) (hG_bound hm hk1 hkm hr2 hrm huk hku) (by positivity) hsNm_low
      _ = 20 * C_G / ((m : ℝ) * Real.sqrt w) := by
          have hsw_ne : Real.sqrt w ≠ 0 := Real.sqrt_ne_zero'.mpr hw_pos
          field_simp
  have hterm2 :
      |G * (Nval - Nm) / (Real.sqrt Nm * Real.sqrt Nval * (Real.sqrt Nm + Real.sqrt Nval))| ≤
        500 * C_N * γ⁻¹ ^ 2 / ((m : ℝ) * Real.sqrt w) := by
    have hN : |Nval - Nm| ≤ C_N * (m : ℝ)⁻¹ * w ^ 2 := by
      rw [abs_sub_comm]; exact hN_bound hm hr2 hrm
    have hden_low : w ^ 4 * Real.sqrt w / 500 ≤
        Real.sqrt Nm * Real.sqrt Nval * (Real.sqrt Nm + Real.sqrt Nval) := by
      have hsum_ge : w * Real.sqrt w / 5 ≤ Real.sqrt Nm + Real.sqrt Nval := by linarith
      calc w ^ 4 * Real.sqrt w / 500
          = (w * Real.sqrt w / 20) * (w * Real.sqrt w / 5) * (w * Real.sqrt w / 5) := by
              rw [show w ^ 4 * Real.sqrt w = w ^ 3 * (Real.sqrt w) ^ 2 * Real.sqrt w by
                rw [Real.sq_sqrt hw_pos.le]; ring]; ring
        _ ≤ Real.sqrt Nm * Real.sqrt Nval * (Real.sqrt Nm + Real.sqrt Nval) :=
            mul_le_mul (mul_le_mul hsNm_low hsN_low (by positivity) (by positivity))
              hsum_ge (by positivity) (by positivity)
    have hden_pos :
        0 < Real.sqrt Nm * Real.sqrt Nval * (Real.sqrt Nm + Real.sqrt Nval) := by positivity
    calc |G * (Nval - Nm) / (Real.sqrt Nm * Real.sqrt Nval * (Real.sqrt Nm + Real.sqrt Nval))|
        = |G| * |Nval - Nm| /
            (Real.sqrt Nm * Real.sqrt Nval * (Real.sqrt Nm + Real.sqrt Nval)) := by
          rw [abs_div, abs_mul, abs_of_pos hden_pos]
      _ ≤ ((γ⁻¹ ^ 2 * w ^ 2) * (C_N * (m : ℝ)⁻¹ * w ^ 2)) / (w ^ 4 * Real.sqrt w / 500) :=
          div_le_div₀ (by positivity)
            (mul_le_mul hG_bound' hN (abs_nonneg _) (by positivity)) (by positivity) hden_low
      _ = 500 * C_N * γ⁻¹ ^ 2 / ((m : ℝ) * Real.sqrt w) := by
          have hsw_ne : Real.sqrt w ≠ 0 := Real.sqrt_ne_zero'.mpr hw_pos
          field_simp
  calc |Gm / Real.sqrt Nm - G / Real.sqrt Nval|
      = |(Gm - G) / Real.sqrt Nm +
          G * (Nval - Nm) / (Real.sqrt Nm * Real.sqrt Nval * (Real.sqrt Nm + Real.sqrt Nval))| := by
        rw [hsplit]
    _ ≤ _ := abs_add_le _ _
    _ ≤ 20 * C_G / ((m : ℝ) * Real.sqrt w) +
          500 * C_N * γ⁻¹ ^ 2 / ((m : ℝ) * Real.sqrt w) := add_le_add hterm1 hterm2
    _ = _ := by ring

private lemma exists_nat_rBar_bound (K c : ℝ) (hc : 0 < c) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      4 ≤ n ∧ max K 0 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) + 1 ≤ c * (n : ℝ) := by
  obtain ⟨M, hM⟩ := exists_nat_ge ((2 * max K 0 + 1) / c + 2)
  refine ⟨max 4 (M ^ 4), fun n hn ↦ ⟨(le_max_left _ _).trans hn, ?_⟩⟩
  have hnM : (M : ℝ) ^ 4 ≤ (n : ℝ) := by exact_mod_cast (le_max_right 4 (M ^ 4)).trans hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  set y : ℝ := Real.sqrt (Real.sqrt (n : ℝ))
  have hy1 : 1 ≤ y := Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hn1)
  have hy_pos : 0 < y := by positivity
  have hy4 : y ^ 4 = (n : ℝ) := by
    calc y ^ 4 = (y ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (n : ℝ)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
      _ = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hMy : (M : ℝ) ≤ y := le_of_pow_le_pow_left₀ (by norm_num) hy_pos.le (hy4 ▸ hnM)
  have hlog : Real.log (n : ℝ) ≤ 4 * y := by
    rw [← hy4, Real.log_pow, Nat.cast_ofNat]; linarith [Real.log_le_sub_one_of_pos hy_pos]
  have hsqrt_le : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ 2 * y ^ 3 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h1 : (n : ℝ) * Real.log (n : ℝ) ≤ y ^ 4 * (4 * y) := by
      rw [← hy4]; exact mul_le_mul_of_nonneg_left (hy4 ▸ hlog) (by positivity)
    have h2 : y ^ 4 * (4 * y) ≤ 4 * y ^ 6 := by
      have hy56 : y ^ 5 ≤ y ^ 6 := by
        calc y ^ 5 = y ^ 5 * 1 := (mul_one _).symm
          _ ≤ y ^ 5 * y := mul_le_mul_of_nonneg_left hy1 (by positivity)
          _ = y ^ 6 := by ring
      linarith
    linarith [show 4 * y ^ 6 = (2 * y ^ 3) ^ 2 by ring]
  have hcy : 2 * max K 0 + 1 ≤ c * y := by
    have h := (div_le_iff₀ hc).mp (show (2 * max K 0 + 1) / c ≤ y by linarith)
    linarith
  calc max K 0 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) + 1
      ≤ max K 0 * (2 * y ^ 3) + 1 := by
        linarith [mul_le_mul_of_nonneg_left hsqrt_le (le_max_right K 0)]
    _ ≤ (2 * max K 0 + 1) * y ^ 3 := by nlinarith [one_le_pow₀ hy1 (n := 3)]
    _ ≤ (c * y) * y ^ 3 := mul_le_mul_of_nonneg_right hcy (by positivity)
    _ = c * (n : ℝ) := by rw [← hy4]; ring

private lemma poly36_bound {u₁ u₂ v : ℝ} (hu₁0 : 0 ≤ u₁) (hu₁1 : u₁ ≤ 1)
    (hu₂0 : 0 ≤ u₂) (hu₂1 : u₂ ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    |-3 + 6 * u₁ + 6 * u₂ - 3 * u₁ ^ 2 - 3 * u₁ * u₂ - 3 * u₂ ^ 2 -
      3 * v * u₁ - 3 * v * u₂ + 2 * v * u₁ ^ 2 + 2 * v * u₁ * u₂ + 2 * v * u₂ ^ 2| ≤ 36 := by
  have b1 : u₁ ^ 2 ≤ 1 := by nlinarith
  have b2 : u₂ ^ 2 ≤ 1 := by nlinarith
  have b3 : u₁ * u₂ ≤ 1 := prod_le_one hu₁0 hu₁1 hu₂0 hu₂1
  have b4 : v * u₁ ≤ 1 := prod_le_one hv0 hv1 hu₁0 hu₁1
  have b5 : v * u₂ ≤ 1 := prod_le_one hv0 hv1 hu₂0 hu₂1
  have b6 : v * u₁ ^ 2 ≤ 1 := prod_le_one hv0 hv1 (sq_nonneg u₁) b1
  have b7 : v * u₂ ^ 2 ≤ 1 := prod_le_one hv0 hv1 (sq_nonneg u₂) b2
  have b8 : v * u₁ * u₂ ≤ 1 := prod_le_one (mul_nonneg hv0 hu₁0) b4 hu₂0 hu₂1
  have n1 : 0 ≤ u₁ ^ 2 := sq_nonneg u₁
  have n2 : 0 ≤ u₂ ^ 2 := sq_nonneg u₂
  have n3 : 0 ≤ u₁ * u₂ := mul_nonneg hu₁0 hu₂0
  have n4 : 0 ≤ v * u₁ := mul_nonneg hv0 hu₁0
  have n5 : 0 ≤ v * u₂ := mul_nonneg hv0 hu₂0
  have n6 : 0 ≤ v * u₁ ^ 2 := mul_nonneg hv0 n1
  have n7 : 0 ≤ v * u₂ ^ 2 := mul_nonneg hv0 n2
  have n8 : 0 ≤ v * u₁ * u₂ := mul_nonneg n4 hu₂0
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma unitGram_diff_mid_bound {u₁ u₂ v : ℝ} (hu₁0 : 0 ≤ u₁) (hu₁1 : u₁ ≤ 1)
    (hu₂0 : 0 ≤ u₂) (hu₂1 : u₂ ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    |unitGram u₁ v - unitGram u₂ v| ≤ 7 * |u₁ - u₂| := by
  have hQ := poly36_bound hu₁0 hu₁1 hu₂0 hu₂1 hv0 hv1
  have hv2 : v ^ 2 ≤ 1 := by nlinarith
  have ha0 : 0 ≤ max (v - u₁) 0 := le_max_right _ _
  have ha1 : max (v - u₁) 0 ≤ 1 := max_le (by linarith) (by norm_num)
  have hb0 : 0 ≤ max (v - u₂) 0 := le_max_right _ _
  have hb1 : max (v - u₂) 0 ≤ 1 := max_le (by linarith) (by norm_num)
  have hab_sub : |max (v - u₁) 0 - max (v - u₂) 0| ≤ |u₁ - u₂| := by
    calc |max (v - u₁) 0 - max (v - u₂) 0|
        ≤ |(v - u₁) - (v - u₂)| := abs_max_sub_max_le_abs _ _ _
      _ = |u₁ - u₂| := by rw [show (v - u₁) - (v - u₂) = -(u₁ - u₂) by ring, abs_neg]
  have hab_nn : 0 ≤ max (v - u₁) 0 ^ 2 + max (v - u₁) 0 * max (v - u₂) 0 + max (v - u₂) 0 ^ 2 := by
    nlinarith [mul_nonneg ha0 hb0]
  have hab_poly :
      |max (v - u₁) 0 ^ 2 + max (v - u₁) 0 * max (v - u₂) 0 + max (v - u₂) 0 ^ 2| ≤ 3 :=
    abs_le.mpr ⟨by linarith, by nlinarith⟩
  have hP : |(-v ^ 2 * (1 - u₁) ^ 2 * (2 * v * u₁ + v - 3 * u₁) / 6) -
      (-v ^ 2 * (1 - u₂) ^ 2 * (2 * v * u₂ + v - 3 * u₂) / 6)| ≤ 6 * |u₁ - u₂| := by
    have hdiff : (-v ^ 2 * (1 - u₁) ^ 2 * (2 * v * u₁ + v - 3 * u₁) / 6) -
        (-v ^ 2 * (1 - u₂) ^ 2 * (2 * v * u₂ + v - 3 * u₂) / 6) =
        (-v ^ 2 / 6) * (u₁ - u₂) * (-3 + 6 * u₁ + 6 * u₂ - 3 * u₁ ^ 2 - 3 * u₁ * u₂ -
          3 * u₂ ^ 2 - 3 * v * u₁ - 3 * v * u₂ + 2 * v * u₁ ^ 2 + 2 * v * u₁ * u₂ +
          2 * v * u₂ ^ 2) := by ring
    rw [hdiff, abs_mul, abs_mul, abs_div, abs_neg, abs_of_nonneg (sq_nonneg _),
      abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    calc v ^ 2 / 6 * |u₁ - u₂| * _ ≤ 1 / 6 * |u₁ - u₂| * 36 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
            hQ (abs_nonneg _) (by positivity)
      _ = 6 * |u₁ - u₂| := by ring
  have hH : |max (v - u₁) 0 ^ 3 / 6 - max (v - u₂) 0 ^ 3 / 6| ≤ |u₁ - u₂| := by
    rw [show max (v - u₁) 0 ^ 3 / 6 - max (v - u₂) 0 ^ 3 / 6 =
        (max (v - u₁) 0 - max (v - u₂) 0) *
          (max (v - u₁) 0 ^ 2 + max (v - u₁) 0 * max (v - u₂) 0 + max (v - u₂) 0 ^ 2) / 6 by
        ring, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    calc |max (v - u₁) 0 - max (v - u₂) 0| *
          |max (v - u₁) 0 ^ 2 + max (v - u₁) 0 * max (v - u₂) 0 + max (v - u₂) 0 ^ 2| / 6
        ≤ |u₁ - u₂| * 3 / 6 :=
          div_le_div_of_nonneg_right (mul_le_mul hab_sub hab_poly (abs_nonneg _) (by positivity))
            (by norm_num)
      _ ≤ |u₁ - u₂| := by linarith [abs_nonneg (u₁ - u₂)]
  rw [show unitGram u₁ v - unitGram u₂ v =
      ((-v ^ 2 * (1 - u₁) ^ 2 * (2 * v * u₁ + v - 3 * u₁) / 6) -
        (-v ^ 2 * (1 - u₂) ^ 2 * (2 * v * u₂ + v - 3 * u₂) / 6)) +
      (max (v - u₁) 0 ^ 3 / 6 - max (v - u₂) 0 ^ 3 / 6) by simp only [unitGram_def]; ring]
  linarith [abs_add_le
    ((-v ^ 2 * (1 - u₁) ^ 2 * (2 * v * u₁ + v - 3 * u₁) / 6) -
      (-v ^ 2 * (1 - u₂) ^ 2 * (2 * v * u₂ + v - 3 * u₂) / 6))
    (max (v - u₁) 0 ^ 3 / 6 - max (v - u₂) 0 ^ 3 / 6)]

private lemma unitRatio_lipschitz_u_lo {γ u₁ u₂ v : ℝ} (hγ1 : γ ≤ 1 / 2)
    (hu₁0 : γ / 4 ≤ u₁) (hu₁1 : u₁ ≤ 1 - γ / 4) (hu₂0 : γ / 4 ≤ u₂) (hu₂1 : u₂ ≤ 1 - γ / 4)
    (hv0 : 0 < v) (hv_lo : v ≤ γ / 4) :
    |unitGram u₁ v / Real.sqrt (v ^ 3 * (1 - v) ^ 3 / 3) -
      unitGram u₂ v / Real.sqrt (v ^ 3 * (1 - v) ^ 3 / 3)| ≤
      24 * |u₁ - u₂| / Real.sqrt (min v (1 - v)) := by
  have hv1 : v < 1 := by linarith
  have h1v : 0 < 1 - v := sub_pos.mpr hv1
  have hw_eq : min v (1 - v) = v := min_eq_left (by linarith)
  have hsw_pos : 0 < Real.sqrt (min v (1 - v)) := by rw [hw_eq]; exact Real.sqrt_pos.mpr hv0
  have hden_pos : 0 < Real.sqrt (v ^ 3 * (1 - v) ^ 3 / 3) := by positivity
  rw [← sub_div, abs_div, abs_of_pos hden_pos]
  have hg1 : unitGram u₁ v = -v ^ 2 * (1 - u₁) ^ 2 * (2 * v * u₁ + v - 3 * u₁) / 6 := by
    rw [unitGram_def, max_eq_right (sub_nonpos.mpr (hv_lo.trans hu₁0))]; ring
  have hg2 : unitGram u₂ v = -v ^ 2 * (1 - u₂) ^ 2 * (2 * v * u₂ + v - 3 * u₂) / 6 := by
    rw [unitGram_def, max_eq_right (sub_nonpos.mpr (hv_lo.trans hu₂0))]; ring
  set Q := -3 + 6 * u₁ + 6 * u₂ - 3 * u₁ ^ 2 - 3 * u₁ * u₂ - 3 * u₂ ^ 2 -
    3 * v * u₁ - 3 * v * u₂ + 2 * v * u₁ ^ 2 + 2 * v * u₁ * u₂ + 2 * v * u₂ ^ 2
  have hdiff_g : unitGram u₁ v - unitGram u₂ v = (-v ^ 2 / 6) * (u₁ - u₂) * Q := by
    rw [hg1, hg2]; dsimp [Q]; ring
  have hQ := poly36_bound (u₁ := u₁) (u₂ := u₂) (v := v)
    (by linarith) (by linarith) (by linarith) (by linarith) hv0.le hv1.le
  have hnum_le : |unitGram u₁ v - unitGram u₂ v| ≤ 6 * v ^ 2 * |u₁ - u₂| := by
    rw [hdiff_g, abs_mul, abs_mul, abs_div, abs_neg, abs_of_nonneg (sq_nonneg _),
      abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have hmul : v ^ 2 / 6 * |u₁ - u₂| * |Q| ≤ v ^ 2 / 6 * |u₁ - u₂| * 36 :=
      mul_le_mul_of_nonneg_left hQ (by positivity)
    linarith
  have h1v_ge : 7 / 8 ≤ 1 - v := by linarith
  have hden_ge : v * Real.sqrt (min v (1 - v)) / 4 ≤ Real.sqrt (v ^ 3 * (1 - v) ^ 3 / 3) := by
    rw [hw_eq]; refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, mul_pow, Real.sq_sqrt hv0.le]
    have h16 : (1 : ℝ) / 16 ≤ (1 - v) ^ 3 / 3 := by nlinarith
    calc v ^ 2 * v / 4 ^ 2 = v ^ 3 * (1 / 16) := by ring
      _ ≤ v ^ 3 * ((1 - v) ^ 3 / 3) := mul_le_mul_of_nonneg_left h16 (by positivity)
      _ = _ := by ring
  have hsw_ne : Real.sqrt (min v (1 - v)) ≠ 0 := hsw_pos.ne'
  have hv_ne : v ≠ 0 := hv0.ne'
  calc |unitGram u₁ v - unitGram u₂ v| / Real.sqrt (v ^ 3 * (1 - v) ^ 3 / 3)
      ≤ (6 * v ^ 2 * |u₁ - u₂|) / (v * Real.sqrt (min v (1 - v)) / 4) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
    _ = v * (24 * |u₁ - u₂| / Real.sqrt (min v (1 - v))) := by field_simp; ring
    _ ≤ 1 * (24 * |u₁ - u₂| / Real.sqrt (min v (1 - v))) :=
        mul_le_mul_of_nonneg_right hv1.le (by positivity)
    _ = 24 * |u₁ - u₂| / Real.sqrt (min v (1 - v)) := one_mul _

private lemma unitRatio_lipschitz_u {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2) :
    ∃ L_γ > 0, ∀ {u₁ u₂ v : ℝ},
      γ / 4 ≤ u₁ → u₁ ≤ 1 - γ / 4 → γ / 4 ≤ u₂ → u₂ ≤ 1 - γ / 4 → 0 < v → v < 1 →
      |unitGram u₁ v / Real.sqrt (v ^ 3 * (1 - v) ^ 3 / 3) -
        unitGram u₂ v / Real.sqrt (v ^ 3 * (1 - v) ^ 3 / 3)| ≤
        L_γ * |u₁ - u₂| / Real.sqrt (min v (1 - v)) := by
  refine ⟨2500 * γ⁻¹ ^ 2, by positivity,
    fun {u₁ u₂ v} hu₁0 hu₁1 hu₂0 hu₂1 hv0 hv1 ↦ ?_⟩
  have hγ_le1 : 1 ≤ γ⁻¹ := (one_le_inv₀ hγ0).mpr (by linarith)
  have hγ_sq : 1 ≤ γ⁻¹ ^ 2 := by nlinarith
  have hsw_nn : 0 ≤ Real.sqrt (min v (1 - v)) := Real.sqrt_nonneg _
  have h24 : 24 * |u₁ - u₂| / Real.sqrt (min v (1 - v)) ≤
      (2500 * γ⁻¹ ^ 2) * |u₁ - u₂| / Real.sqrt (min v (1 - v)) := by
    gcongr; nlinarith [abs_nonneg (u₁ - u₂)]
  rcases le_or_gt v (γ / 4) with hv_lo | hv_nlo
  · exact (unitRatio_lipschitz_u_lo hγ1 hu₁0 hu₁1 hu₂0 hu₂1 hv0 hv_lo).trans h24
  · rcases le_or_gt (1 - γ / 4) v with hv_hi | hv_mid
    · have hsym := unitRatio_lipschitz_u_lo hγ1 (u₁ := 1 - u₁) (u₂ := 1 - u₂) (v := 1 - v)
        (by linarith) (by linarith) (by linarith) (by linarith) (sub_pos.mpr hv1) (by linarith)
      rw [unitGram_symm (1 - u₁) (1 - v), unitGram_symm (1 - u₂) (1 - v)] at hsym
      have heq1 : unitGram (1 - v) (1 - u₁) = unitGram u₁ v := by
        rcases le_total v u₁ with h | h
        · rw [unitGram_def, unitGram_def, max_eq_right (by linarith), max_eq_right (by linarith)]
          ring
        · rw [unitGram_def, unitGram_def, max_eq_left (by linarith), max_eq_left (by linarith)]
          ring
      have heq2 : unitGram (1 - v) (1 - u₂) = unitGram u₂ v := by
        rcases le_total v u₂ with h | h
        · rw [unitGram_def, unitGram_def, max_eq_right (by linarith), max_eq_right (by linarith)]
          ring
        · rw [unitGram_def, unitGram_def, max_eq_left (by linarith), max_eq_left (by linarith)]
          ring
      have hpoly_eq : (1 - v) ^ 3 * (1 - (1 - v)) ^ 3 / 3 = v ^ 3 * (1 - v) ^ 3 / 3 := by ring
      have habs_eq : |(1 - u₁) - (1 - u₂)| = |u₁ - u₂| := by
        rw [show (1 - u₁) - (1 - u₂) = -(u₁ - u₂) by ring, abs_neg]
      have hmin_eq : min (1 - v) (1 - (1 - v)) = min v (1 - v) := by
        rw [sub_sub_cancel, min_comm]
      rw [heq1, heq2, hpoly_eq, habs_eq, hmin_eq] at hsym
      exact hsym.trans h24
    · set w := min v (1 - v)
      have h1v : 0 < 1 - v := sub_pos.mpr hv1
      have hw_pos : 0 < w := lt_min hv0 h1v
      have hsw_pos : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw_pos
      have hw_ge : γ / 4 ≤ w := le_min hv_nlo.le (by linarith)
      have hnum_le := unitGram_diff_mid_bound (u₁ := u₁) (u₂ := u₂) (v := v)
        (by linarith) (by linarith) (by linarith) (by linarith) hv0.le hv1.le
      have hsN_ge : γ * Real.sqrt w / 20 ≤ Real.sqrt (v ^ 3 * (1 - v) ^ 3 / 3) := by
        refine Real.le_sqrt_of_sq_le ?_
        have hvw : w / 2 ≤ v * (1 - v) := by
          calc w / 2 = w * (1 / 2) := by ring
            _ ≤ w * max v (1 - v) := mul_le_mul_of_nonneg_left (half_le_max_one_sub v) hw_pos.le
            _ = v * (1 - v) := min_mul_max_self v (1 - v)
        have h1 : γ * Real.sqrt w / 20 ≤ w * Real.sqrt w / 5 := by
          have hsw_nn' : 0 ≤ Real.sqrt w := hsw_pos.le
          nlinarith
        calc (γ * Real.sqrt w / 20) ^ 2 ≤ (w * Real.sqrt w / 5) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h1 2
          _ = w ^ 3 / 25 := by rw [div_pow, mul_pow, Real.sq_sqrt hw_pos.le]; ring
          _ ≤ (w / 2) ^ 3 / 3 := by linarith [pow_pos hw_pos 3]
          _ ≤ (v * (1 - v)) ^ 3 / 3 :=
              div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hvw 3) (by norm_num)
          _ = _ := by ring
      have hden_pos : 0 < Real.sqrt (v ^ 3 * (1 - v) ^ 3 / 3) := by positivity
      have hnum_nn : 0 ≤ 7 * |u₁ - u₂| := by positivity
      have hsN_pos : 0 < γ * Real.sqrt w / 20 := by positivity
      rw [← sub_div, abs_div, abs_of_pos hden_pos]
      calc |unitGram u₁ v - unitGram u₂ v| / Real.sqrt (v ^ 3 * (1 - v) ^ 3 / 3)
          ≤ (7 * |u₁ - u₂|) / (γ * Real.sqrt w / 20) :=
            div_le_div₀ hnum_nn hnum_le hsN_pos hsN_ge
        _ = (140 * γ⁻¹) * |u₁ - u₂| / Real.sqrt w := by
            have hγ_ne := hγ0.ne'; have hsw_ne := hsw_pos.ne'; field_simp; ring
        _ ≤ (2500 * γ⁻¹ ^ 2) * |u₁ - u₂| / Real.sqrt w := by
            have hsw_nn' : 0 ≤ Real.sqrt w := hsw_pos.le
            have hinv_le : γ⁻¹ ≤ γ⁻¹ ^ 2 := by nlinarith
            gcongr; norm_num

private lemma sum_hinge_mul_neg_contrastVec {s e b τ : ℕ}
    (hb : b ∈ plCandidateSet s e) (hsk : s ≤ τ) (hk1 : 1 ≤ τ - s) (hτm : τ - s ≤ e - s - 1) :
    (∑ t ∈ windowSet s e, hinge τ t * (-contrastVec s e b t)) =
      inner ℝ (projHingeVec (e - s) (τ - s)) (projHingeVec (e - s) (b - s)) /
        ‖projHingeVec (e - s) (b - s)‖ := by
  obtain ⟨hsb, hbe⟩ := mem_plCandidateSet.mp hb
  rw [sum_windowSet_eq_sum_fin s e]
  have hcongr :
      (∑ i : Fin (e - s), hinge τ (s + i.1 + 1) * (-contrastVec s e b (s + i.1 + 1))) =
        ∑ i : Fin (e - s),
          (projHingeVec (e - s) (b - s) i * localHingeVec (e - s) (τ - s) i) /
            ‖projHingeVec (e - s) (b - s)‖ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [contrastVec_eq_neg_unitProjHingeVec hb i, hinge_def, localHingeVec_apply]
    have hsub_eq : (((s + i.1 + 1 : ℕ) : ℝ) - (τ : ℝ)) =
        (((i.1 + 1 : ℕ) : ℝ) - ((τ - s : ℕ) : ℝ)) := by
      rw [Nat.cast_sub hsk]; push_cast; ring
    rw [hsub_eq]; ring
  rw [hcongr, ← Finset.sum_div]
  have hinner :
      (∑ i : Fin (e - s),
          projHingeVec (e - s) (b - s) i * localHingeVec (e - s) (τ - s) i) =
        inner ℝ (projHingeVec (e - s) (b - s)) (localHingeVec (e - s) (τ - s)) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    simp_rw [mul_comm]
  rw [hinner]
  exact congrArg (· / ‖projHingeVec (e - s) (b - s)‖)
    (inner_projHingeVec_localHinge (by omega) (by omega) hk1 hτm)

private lemma discreteProfile_term_bound
    {α β γ C_W L_W qj dj : ℝ} {n s e b : ℕ}
    (hγ0 : 0 < γ) (_hγ1 : γ ≤ 1 / 2)
    (hCW : 0 < C_W) (hLW : 0 < L_W)
    (hW_bound : ∀ {m k r : ℕ}, 4 ≤ m → 1 ≤ k → k ≤ m - 1 → 2 ≤ r → r ≤ m - 1 →
      γ / 8 ≤ (k : ℝ) / (m : ℝ) → (k : ℝ) / (m : ℝ) ≤ 1 - γ / 8 →
      let u : ℝ := (k : ℝ) / (m : ℝ)
      let v : ℝ := (r : ℝ) / (m : ℝ)
      let w : ℝ := min v (1 - v)
      |((inner ℝ (projHingeVec m k) (projHingeVec m r) / (m : ℝ) ^ 3) /
          Real.sqrt (‖projHingeVec m r‖ ^ 2 / (m : ℝ) ^ 3)) -
        ((∫ x in (0 : ℝ)..1, continuumProjHinge 0 1 u x * continuumProjHinge 0 1 v x) /
          Real.sqrt (∫ x in (0 : ℝ)..1, continuumProjHinge 0 1 v x ^ 2))| ≤
        C_W / ((m : ℝ) * Real.sqrt w))
    (hL_bound : ∀ {u₁ u₂ v : ℝ},
      γ / 8 ≤ u₁ → u₁ ≤ 1 - γ / 8 → γ / 8 ≤ u₂ → u₂ ≤ 1 - γ / 8 → 0 < v → v < 1 →
      |unitGram u₁ v / Real.sqrt (v ^ 3 * (1 - v) ^ 3 / 3) -
        unitGram u₂ v / Real.sqrt (v ^ 3 * (1 - v) ^ 3 / 3)| ≤
        L_W * |u₁ - u₂| / Real.sqrt (min v (1 - v)))
    (hn : 4 ≤ n) (hmes : 4 ≤ e - s) (hb : b ∈ plCandidateSet s e)
    (hj_lo : α + γ * (β - α) ≤ qj) (hj_hi : qj ≤ β - γ * (β - α))
    (hs_lo : (n : ℝ) * α - γ * (β - α) / 16 * (n : ℝ) ≤ (s : ℝ))
    (hs_hi : (s : ℝ) ≤ (n : ℝ) * α + γ * (β - α) / 16 * (n : ℝ))
    (he_lo : (n : ℝ) * β - γ * (β - α) / 16 * (n : ℝ) ≤ (e : ℝ))
    (he_hi : (e : ℝ) ≤ (n : ℝ) * β + γ * (β - α) / 16 * (n : ℝ))
    (h1_gap : 1 ≤ γ * (β - α) / 16 * (n : ℝ)) :
    let m : ℕ := e - s
    let v : ℝ := ((b - s : ℕ) : ℝ) / (m : ℝ)
    let w : ℝ := min v (1 - v)
    |(dj / (n : ℝ)) *
        (∑ t ∈ windowSet s e, hinge (Nat.floor (qj * (n : ℝ))) t * (-contrastVec s e b t)) -
      (m : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ) *
        (dj * (unitGram (max 0 (min (((qj - (s : ℝ) / (n : ℝ)) /
            ((e : ℝ) / (n : ℝ) - (s : ℝ) / (n : ℝ)))) 1)) v /
          Real.sqrt (v ^ 3 * (1 - v) ^ 3 / 3)))| ≤
      |dj| * (C_W + L_W) * (Real.sqrt (m : ℝ) / (n : ℝ)) * (1 / Real.sqrt w) := by
  intro m v w
  obtain ⟨hsb, hbe⟩ := mem_plCandidateSet.mp hb
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_cast : (m : ℝ) = (e : ℝ) - (s : ℝ) := Nat.cast_sub (by omega : s ≤ e)
  set r : ℕ := b - s
  have hr2 : 2 ≤ r := by omega
  have hrm : r ≤ m - 1 := by omega
  have hv0 : 0 < v := div_pos (by exact_mod_cast (by omega : 0 < r)) hm_pos
  have hv1 : v < 1 := (div_lt_one hm_pos).mpr (by exact_mod_cast (by omega : r < m))
  have hw_pos : 0 < w := lt_min hv0 (sub_pos.mpr hv1)
  have hsw_pos : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw_pos
  have hqj_n_lo : (s : ℝ) + γ * (β - α) / 2 * (n : ℝ) ≤ qj * (n : ℝ) := by nlinarith
  have hqj_n_hi : qj * (n : ℝ) ≤ (e : ℝ) - γ * (β - α) / 2 * (n : ℝ) := by nlinarith
  have hqj_nonneg : 0 ≤ qj * (n : ℝ) := by linarith
  set τ : ℕ := Nat.floor (qj * (n : ℝ))
  have hτ_le : (τ : ℝ) ≤ qj * (n : ℝ) := Nat.floor_le hqj_nonneg
  have hτ_gt : qj * (n : ℝ) - 1 < (τ : ℝ) := Nat.sub_one_lt_floor (qj * (n : ℝ))
  have hγ_quarter : γ / 4 * (m : ℝ) ≤ γ * (β - α) / 2 * (n : ℝ) := by nlinarith
  have h1_le_gap : 1 ≤ γ / 8 * (m : ℝ) := by nlinarith
  set k : ℕ := τ - s
  have hsk : s ≤ τ := by exact_mod_cast (by linarith : (s : ℝ) < (τ : ℝ)).le
  have hk_cast : (k : ℝ) = (τ : ℝ) - (s : ℝ) := Nat.cast_sub hsk
  have hk_lo : γ / 8 * (m : ℝ) ≤ (k : ℝ) := by linarith
  have hk_hi : (k : ℝ) ≤ (1 - γ / 8) * (m : ℝ) := by linarith
  have hk1 : 1 ≤ k := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (k : ℝ))
  have hkm : k ≤ m - 1 := by
    have h2 : k + 1 ≤ m := by exact_mod_cast (by linarith : (k : ℝ) + 1 ≤ (m : ℝ))
    omega
  have hk_div_lo : γ / 8 ≤ (k : ℝ) / (m : ℝ) := (le_div_iff₀ hm_pos).mpr hk_lo
  have hk_div_hi : (k : ℝ) / (m : ℝ) ≤ 1 - γ / 8 := (div_le_iff₀ hm_pos).mpr hk_hi
  set u_cont : ℝ := (qj - (s : ℝ) / (n : ℝ)) / ((e : ℝ) / (n : ℝ) - (s : ℝ) / (n : ℝ))
  have hu_eq : u_cont = (qj * (n : ℝ) - (s : ℝ)) / (m : ℝ) := by
    dsimp [u_cont]; rw [hm_cast]; field_simp
  have hu_lo : γ / 8 ≤ u_cont := by
    rw [hu_eq, le_div_iff₀ hm_pos]
    have : 0 ≤ γ / 8 * (m : ℝ) := by positivity
    linarith
  have hu_hi : u_cont ≤ 1 - γ / 8 := by
    rw [hu_eq, div_le_iff₀ hm_pos]
    have : 0 ≤ γ / 8 * (m : ℝ) := by positivity
    linarith
  have hmax_min : max 0 (min u_cont 1) = u_cont := by
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  have hdisc_sum := sum_hinge_mul_neg_contrastVec hb hsk hk1 hkm
  have hnorm_pos : 0 < ‖projHingeVec m r‖ := by
    have h1 : 0 < ‖projHingeVec m r‖ ^ 2 / (m : ℝ) ^ 3 :=
      lt_of_lt_of_le (by positivity) (normSq_projHingeVec_lower hmes hr2 hrm)
    have h2 : 0 < ‖projHingeVec m r‖ ^ 2 := by
      by_contra hle; push Not at hle
      linarith [div_nonpos_of_nonpos_of_nonneg hle (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 3)]
    exact norm_pos_iff.mpr fun hzero ↦ by
      rw [hzero, norm_zero, zero_pow (by norm_num)] at h2; exact lt_irrefl 0 h2
  have hdisc_rewrite :
      (dj / (n : ℝ)) * (∑ t ∈ windowSet s e, hinge τ t * (-contrastVec s e b t)) =
        dj * ((m : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ)) *
          ((inner ℝ (projHingeVec m k) (projHingeVec m r) / (m : ℝ) ^ 3) /
            Real.sqrt (‖projHingeVec m r‖ ^ 2 / (m : ℝ) ^ 3)) := by
    rw [hdisc_sum]
    have hsq_m : Real.sqrt (‖projHingeVec m r‖ ^ 2 / (m : ℝ) ^ 3) =
        ‖projHingeVec m r‖ / (m : ℝ) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hnorm_pos.le,
        Real.sqrt_eq_rpow, ← Real.rpow_natCast (m : ℝ) 3, ← Real.rpow_mul hm_pos.le]; norm_num
    rw [hsq_m]
    have hm32_ne : (m : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := by positivity
    have hm3_ne : (m : ℝ) ^ 3 ≠ 0 := by positivity
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hnp_ne : ‖projHingeVec m r‖ ≠ 0 := hnorm_pos.ne'
    have hm3_mul : (m : ℝ) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (3 / 2 : ℝ) = (m : ℝ) ^ 3 := by
      rw [← Real.rpow_add hm_pos]; norm_num
    calc (dj / (n : ℝ)) * (inner ℝ (projHingeVec m k) (projHingeVec m r) / ‖projHingeVec m r‖)
        = dj * ((m : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ)) *
            ((inner ℝ (projHingeVec m k) (projHingeVec m r) /
              ((m : ℝ) ^ (3 / 2 : ℝ) * (m : ℝ) ^ (3 / 2 : ℝ))) /
              (‖projHingeVec m r‖ / (m : ℝ) ^ (3 / 2 : ℝ))) := by
            field_simp
      _ = _ := by rw [hm3_mul]
  have hcont_rewrite :
      (m : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ) *
          (dj * (unitGram (max 0 (min u_cont 1)) v / Real.sqrt (v ^ 3 * (1 - v) ^ 3 / 3))) =
        dj * ((m : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ)) *
          (unitGram u_cont v / Real.sqrt (v ^ 3 * (1 - v) ^ 3 / 3)) := by
    rw [hmax_min]; ring
  rw [hdisc_rewrite, hcont_rewrite, ← mul_sub, abs_mul, abs_mul,
    abs_of_pos (div_pos (by positivity) hn_pos)]
  set Gm := inner ℝ (projHingeVec m k) (projHingeVec m r) / (m : ℝ) ^ 3
  set Nm := ‖projHingeVec m r‖ ^ 2 / (m : ℝ) ^ 3
  set ratio_k := unitGram ((k : ℝ) / (m : ℝ)) v / Real.sqrt (v ^ 3 * (1 - v) ^ 3 / 3)
  set ratio_u := unitGram u_cont v / Real.sqrt (v ^ 3 * (1 - v) ^ 3 / 3)
  have h1 : |Gm / Real.sqrt Nm - ratio_k| ≤ C_W / ((m : ℝ) * Real.sqrt w) := by
    have hG := hW_bound hmes hk1 hkm hr2 hrm hk_div_lo hk_div_hi
    dsimp only at hG
    rwa [unitGram_eq_inner ⟨by linarith, by linarith⟩ ⟨hv0.le, hv1.le⟩,
      continuum_normSq_unit hv0.le hv1.le] at hG
  have h2 : |ratio_k - ratio_u| ≤ L_W * |(k : ℝ) / (m : ℝ) - u_cont| / Real.sqrt w :=
    hL_bound hk_div_lo hk_div_hi hu_lo hu_hi hv0 hv1
  have hku_diff : |(k : ℝ) / (m : ℝ) - u_cont| ≤ 1 / (m : ℝ) := by
    rw [hu_eq, ← sub_div, abs_div, abs_of_pos hm_pos]
    have hkt : (k : ℝ) - (qj * (n : ℝ) - (s : ℝ)) = (τ : ℝ) - qj * (n : ℝ) := by
      rw [hk_cast]; ring
    rw [hkt, abs_sub_comm]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hm_pos.le
  have htot : |Gm / Real.sqrt Nm - ratio_u| ≤ (C_W + L_W) / ((m : ℝ) * Real.sqrt w) := by
    have h2' : |ratio_k - ratio_u| ≤ (L_W / (m : ℝ)) / Real.sqrt w := by
      calc |ratio_k - ratio_u| ≤ L_W * |(k : ℝ) / (m : ℝ) - u_cont| / Real.sqrt w := h2
        _ ≤ L_W * (1 / (m : ℝ)) / Real.sqrt w := by gcongr
        _ = _ := by ring
    calc |Gm / Real.sqrt Nm - ratio_u|
        = |(Gm / Real.sqrt Nm - ratio_k) + (ratio_k - ratio_u)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ C_W / ((m : ℝ) * Real.sqrt w) + (L_W / (m : ℝ)) / Real.sqrt w := add_le_add h1 h2'
      _ = _ := by ring
  have hm32_div : ((m : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ)) * ((C_W + L_W) / ((m : ℝ) * Real.sqrt w)) =
      (C_W + L_W) * (Real.sqrt (m : ℝ) / (n : ℝ)) * (1 / Real.sqrt w) := by
    have hm_rpow : (m : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt (m : ℝ) * (m : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hm_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have hm_ne := hm_pos.ne'; have hsw_ne := hsw_pos.ne'
    rw [hm_rpow]; field_simp
  calc |dj| * ((m : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ)) * |Gm / Real.sqrt Nm - ratio_u|
      ≤ |dj| * ((m : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ)) * ((C_W + L_W) / ((m : ℝ) * Real.sqrt w)) := by
        gcongr
    _ = |dj| * (((m : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ)) * ((C_W + L_W) / ((m : ℝ) * Real.sqrt w))) :=
        mul_assoc _ _ _
    _ = |dj| * (C_W + L_W) * (Real.sqrt (m : ℝ) / (n : ℝ)) * (1 / Real.sqrt w) := by
        rw [hm32_div]; ring

/-- Riemann discretization estimate: on a window $(s, e]$ tracking
$(\alpha, \beta)$ at scale $K \bar r_n$, the normalized discrete contrast profile formed from
interior kinks $V$ approximates $n^{1/2} \bar D_{\alpha_n\beta_n}[V](b/n)$ within
$C (m/n) x_b(s,e)^{-1/2}$ for all $b \in B_{s,e}$. -/
theorem discreteProfile_sub_continuum_bound {N : ℕ} (q d : Fin N → ℝ)
    {α β γ : ℝ} (hαβ : α < β) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1 / 2)
    (V : Finset (Fin N))
    (hV : ∀ j ∈ V, α + γ * (β - α) ≤ q j ∧ q j ≤ β - γ * (β - α)) :
    ∃ C > 0, ∀ K : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s e b : ℕ,
      4 ≤ e - s →
      |(s : ℝ) - (n : ℝ) * α| ≤ K * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) →
      |(e : ℝ) - (n : ℝ) * β| ≤ K * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) →
      b ∈ plCandidateSet s e →
      |∑ j ∈ V, (d j / (n : ℝ)) *
          (∑ t ∈ windowSet s e,
            hinge (Nat.floor (q j * (n : ℝ))) t * (-contrastVec s e b t)) -
        Real.sqrt (n : ℝ) *
          popProfileSubset q d V ((s : ℝ) / (n : ℝ)) ((e : ℝ) / (n : ℝ))
            ((b : ℝ) / (n : ℝ))| ≤
        C * (((e - s : ℕ) : ℝ) / (n : ℝ)) * (edgeDist s e b : ℝ) ^ (-1 / 2 : ℝ) := by
  obtain ⟨C_W, hCW, hW_bound⟩ := weightedDiscretization_ratio (by positivity : 0 < γ / 8)
    (by linarith : γ / 8 ≤ 1 / 2)
  obtain ⟨L_W, hLW, hL_bound'⟩ := unitRatio_lipschitz_u (by positivity : 0 < γ / 2)
    (by linarith : γ / 2 ≤ 1 / 2)
  have hL_bound : ∀ {u₁ u₂ v : ℝ},
      γ / 8 ≤ u₁ → u₁ ≤ 1 - γ / 8 → γ / 8 ≤ u₂ → u₂ ≤ 1 - γ / 8 → 0 < v → v < 1 →
      |unitGram u₁ v / Real.sqrt (v ^ 3 * (1 - v) ^ 3 / 3) -
        unitGram u₂ v / Real.sqrt (v ^ 3 * (1 - v) ^ 3 / 3)| ≤
        L_W * |u₁ - u₂| / Real.sqrt (min v (1 - v)) :=
    fun hu₁0 hu₁1 hu₂0 hu₂1 hv0 hv1 ↦
      hL_bound' (by linarith) (by linarith) (by linarith) (by linarith) hv0 hv1
  set D : ℝ := ∑ j ∈ V, |d j|
  refine ⟨2 * (D + 1) * (C_W + L_W), by positivity, fun K ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := exists_nat_rBar_bound K (min (γ * (β - α) / 16) ((β - α) / 8)) (by positivity)
  refine ⟨n₀, fun n hn s e b hmes hs_err he_err hb ↦ ?_⟩
  obtain ⟨hn4, hrBar⟩ := hn₀ n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hK_le : K * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤
      max K 0 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
    mul_le_mul_of_nonneg_right (le_max_left K 0) (Real.sqrt_nonneg _)
  have hc1 : min (γ * (β - α) / 16) ((β - α) / 8) * (n : ℝ) ≤ γ * (β - α) / 16 * (n : ℝ) :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hn_pos.le
  have hc2 : min (γ * (β - α) / 16) ((β - α) / 8) * (n : ℝ) ≤ (β - α) / 8 * (n : ℝ) :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hn_pos.le
  have hs_lo : (n : ℝ) * α - γ * (β - α) / 16 * (n : ℝ) ≤ (s : ℝ) := by
    linarith [(abs_le.mp hs_err).1]
  have hs_hi : (s : ℝ) ≤ (n : ℝ) * α + γ * (β - α) / 16 * (n : ℝ) := by
    linarith [(abs_le.mp hs_err).2]
  have he_lo : (n : ℝ) * β - γ * (β - α) / 16 * (n : ℝ) ≤ (e : ℝ) := by
    linarith [(abs_le.mp he_err).1]
  have he_hi : (e : ℝ) ≤ (n : ℝ) * β + γ * (β - α) / 16 * (n : ℝ) := by
    linarith [(abs_le.mp he_err).2]
  have h1_gap : 1 ≤ γ * (β - α) / 16 * (n : ℝ) := by
    linarith [Real.sqrt_nonneg ((n : ℝ) * Real.log (n : ℝ)), le_max_right K 0,
      mul_nonneg (le_max_right K 0) (Real.sqrt_nonneg ((n : ℝ) * Real.log (n : ℝ)))]
  set m : ℕ := e - s
  have hse : s < e := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_cast : (m : ℝ) = (e : ℝ) - (s : ℝ) := Nat.cast_sub hse.le
  obtain ⟨hsb, hbe⟩ := mem_plCandidateSet.mp hb
  set r : ℕ := b - s
  have hr2 : 2 ≤ r := by omega
  have hrm : r ≤ m - 1 := by omega
  have hrb : (r : ℝ) = (b : ℝ) - (s : ℝ) := Nat.cast_sub (by omega : s ≤ b)
  set v : ℝ := (r : ℝ) / (m : ℝ)
  set w : ℝ := min v (1 - v)
  have hv0 : 0 < v := div_pos (by exact_mod_cast (by omega : 0 < r)) hm_pos
  have hv1 : v < 1 := (div_lt_one hm_pos).mpr (by exact_mod_cast (by omega : r < m))
  have hw_pos : 0 < w := lt_min hv0 (sub_pos.mpr hv1)
  have hsw_pos : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw_pos
  have hedge_le : (edgeDist s e b : ℝ) ≤ 2 * (m : ℝ) * w := by
    rw [edgeDist_of_mem hb, Nat.cast_min]
    have hbs : ((b - s : ℕ) : ℝ) = (m : ℝ) * v := by
      rw [Nat.cast_sub (by omega : s ≤ b)]; dsimp [v]; rw [hrb]; field_simp
    have heb1 : ((e + 1 - b : ℕ) : ℝ) ≤ 2 * ((m : ℝ) * (1 - v)) := by
      have h1 : ((e + 1 - b : ℕ) : ℝ) = ((m : ℝ) - (r : ℝ)) + 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; rw [hm_cast, hrb]; ring
      have h2 : (m : ℝ) - (r : ℝ) = (m : ℝ) * (1 - v) := by
        dsimp [v]; field_simp
      have h3 : (1 : ℝ) ≤ (m : ℝ) - (r : ℝ) := by
        have : (1 : ℝ) ≤ ((m - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - r)
        rwa [Nat.cast_sub (by omega : r ≤ m)] at this
      linarith
    have h2m_nn : 0 ≤ 2 * (m : ℝ) := by positivity
    have hmul_min : min (2 * ((m : ℝ) * v)) (2 * ((m : ℝ) * (1 - v))) = 2 * (m : ℝ) * w := by
      rw [← mul_assoc, ← mul_assoc, ← mul_min_of_nonneg _ _ h2m_nn]
    calc min ((b - s : ℕ) : ℝ) ((e + 1 - b : ℕ) : ℝ)
        ≤ min ((m : ℝ) * v) (2 * ((m : ℝ) * (1 - v))) := min_le_min (by linarith) heb1
      _ ≤ min (2 * ((m : ℝ) * v)) (2 * ((m : ℝ) * (1 - v))) :=
          min_le_min (by nlinarith [hv0]) le_rfl
      _ = 2 * (m : ℝ) * w := hmul_min
  have hedge_pos : 0 < (edgeDist s e b : ℝ) := by
    rw [edgeDist_of_mem hb]; exact_mod_cast lt_min (by omega : 0 < b - s) (by omega : 0 < e + 1 - b)
  have hsw_inv : 1 / Real.sqrt w ≤ 2 * Real.sqrt (m : ℝ) * (edgeDist s e b : ℝ) ^ (-1 / 2 : ℝ) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hedge_pos.le,
      ← Real.sqrt_eq_rpow, one_div_le hsw_pos (by positivity)]
    have h1 : (edgeDist s e b : ℝ) ≤ (2 * Real.sqrt (m : ℝ) * Real.sqrt w) ^ 2 := by
      calc (edgeDist s e b : ℝ) ≤ 2 * (m : ℝ) * w := hedge_le
        _ ≤ 4 * (m : ℝ) * w := by nlinarith [hw_pos]
        _ = (2 * Real.sqrt (m : ℝ) * Real.sqrt w) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hm_pos.le, Real.sq_sqrt hw_pos.le]; ring
    have h2 : Real.sqrt (edgeDist s e b : ℝ) ≤ 2 * Real.sqrt (m : ℝ) * Real.sqrt w :=
      Real.sqrt_le_iff.mpr ⟨by positivity, h1⟩
    calc 1 / (2 * Real.sqrt (m : ℝ) * (Real.sqrt (edgeDist s e b : ℝ))⁻¹)
        = Real.sqrt (edgeDist s e b : ℝ) / (2 * Real.sqrt (m : ℝ)) := by
          have _ := Real.sqrt_ne_zero'.mpr hm_pos
          have _ := Real.sqrt_ne_zero'.mpr hedge_pos
          field_simp
      _ ≤ Real.sqrt w := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hαn_lt_βn : (s : ℝ) / (n : ℝ) < (e : ℝ) / (n : ℝ) :=
    div_lt_div_of_pos_right (by exact_mod_cast hse) hn_pos
  have hbn_mem : (b : ℝ) / (n : ℝ) ∈ Set.Ioo ((s : ℝ) / (n : ℝ)) ((e : ℝ) / (n : ℝ)) :=
    ⟨div_lt_div_of_pos_right (by exact_mod_cast (by omega : s < b)) hn_pos,
     div_lt_div_of_pos_right (by exact_mod_cast (by omega : b < e)) hn_pos⟩
  have hv_eq : ((b : ℝ) / (n : ℝ) - (s : ℝ) / (n : ℝ)) /
      ((e : ℝ) / (n : ℝ) - (s : ℝ) / (n : ℝ)) = v := by
    dsimp [v]; rw [hm_cast, hrb]; field_simp
  have hcont_prof :
      Real.sqrt (n : ℝ) *
          popProfileSubset q d V ((s : ℝ) / (n : ℝ)) ((e : ℝ) / (n : ℝ)) ((b : ℝ) / (n : ℝ)) =
        (m : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ) *
          ∑ j ∈ V, d j *
            (unitGram (max 0 (min (((q j - (s : ℝ) / (n : ℝ)) /
                ((e : ℝ) / (n : ℝ) - (s : ℝ) / (n : ℝ)))) 1)) v /
              Real.sqrt (v ^ 3 * (1 - v) ^ 3 / 3)) := by
    rw [popProfileSubset_eq_sum_unit q d V hαn_lt_βn hbn_mem, hv_eq, ← mul_assoc]
    congr 1
    have hdiff_eq : (e : ℝ) / (n : ℝ) - (s : ℝ) / (n : ℝ) = (m : ℝ) / (n : ℝ) := by
      rw [hm_cast]; field_simp
    have hmrpow : (m : ℝ) ^ (3 / 2 : ℝ) = (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hm_pos, Real.rpow_one]
    have hnrpow : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hn_pos, Real.rpow_one]
    rw [hdiff_eq, Real.div_rpow hm_pos.le hn_pos.le, Real.sqrt_eq_rpow, hmrpow, hnrpow]
    have h12 : (n : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
    have hm12 : (m : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := by positivity
    field_simp
  have hterm_bound : ∀ j ∈ V,
      |(d j / (n : ℝ)) *
          (∑ t ∈ windowSet s e, hinge (Nat.floor (q j * (n : ℝ))) t * (-contrastVec s e b t)) -
        (m : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ) *
          (d j * (unitGram (max 0 (min (((q j - (s : ℝ) / (n : ℝ)) /
              ((e : ℝ) / (n : ℝ) - (s : ℝ) / (n : ℝ)))) 1)) v /
            Real.sqrt (v ^ 3 * (1 - v) ^ 3 / 3)))| ≤
        |d j| * (C_W + L_W) * (Real.sqrt (m : ℝ) / (n : ℝ)) * (1 / Real.sqrt w) := by
    intro j hj
    exact discreteProfile_term_bound hγ0 hγ1 hCW hLW hW_bound hL_bound hn4 hmes hb
      (hV j hj).1 (hV j hj).2 hs_lo hs_hi he_lo he_hi h1_gap
  rw [hcont_prof, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc |∑ j ∈ V, ((d j / (n : ℝ)) *
          (∑ t ∈ windowSet s e, hinge (Nat.floor (q j * (n : ℝ))) t * (-contrastVec s e b t)) -
        (m : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ) *
          (d j * (unitGram (max 0 (min (((q j - (s : ℝ) / (n : ℝ)) /
              ((e : ℝ) / (n : ℝ) - (s : ℝ) / (n : ℝ)))) 1)) v /
            Real.sqrt (v ^ 3 * (1 - v) ^ 3 / 3))))|
      ≤ ∑ j ∈ V, |(d j / (n : ℝ)) *
          (∑ t ∈ windowSet s e, hinge (Nat.floor (q j * (n : ℝ))) t * (-contrastVec s e b t)) -
        (m : ℝ) ^ (3 / 2 : ℝ) / (n : ℝ) *
          (d j * (unitGram (max 0 (min (((q j - (s : ℝ) / (n : ℝ)) /
              ((e : ℝ) / (n : ℝ) - (s : ℝ) / (n : ℝ)))) 1)) v /
            Real.sqrt (v ^ 3 * (1 - v) ^ 3 / 3)))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ V, |d j| * (C_W + L_W) * (Real.sqrt (m : ℝ) / (n : ℝ)) * (1 / Real.sqrt w) :=
        Finset.sum_le_sum hterm_bound
    _ = D * (C_W + L_W) * (Real.sqrt (m : ℝ) / (n : ℝ)) * (1 / Real.sqrt w) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
    _ ≤ D * (C_W + L_W) * (Real.sqrt (m : ℝ) / (n : ℝ)) *
          (2 * Real.sqrt (m : ℝ) * (edgeDist s e b : ℝ) ^ (-1 / 2 : ℝ)) := by gcongr
    _ = 2 * D * (C_W + L_W) * ((m : ℝ) / (n : ℝ)) * (edgeDist s e b : ℝ) ^ (-1 / 2 : ℝ) := by
        have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
        calc _ = 2 * D * (C_W + L_W) * ((Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) / (n : ℝ)) *
              (edgeDist s e b : ℝ) ^ (-1 / 2 : ℝ) := by ring
          _ = _ := by rw [hsq]
    _ ≤ 2 * (D + 1) * (C_W + L_W) * ((m : ℝ) / (n : ℝ)) *
          (edgeDist s e b : ℝ) ^ (-1 / 2 : ℝ) := by
        have hD : 0 ≤ D := Finset.sum_nonneg fun j _ ↦ abs_nonneg (d j)
        gcongr; linarith

end Discretization

end Papers.arxiv_2608_21122

end

end
