module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W{\l}odzimierz Fechner, "A note on two
   functional inequalities", arXiv:2611.11403 (v1), https://arxiv.org/abs/2611.11403. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2611_11403.Defs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classification of Solutions to $(I_+)$

This module formalizes the analysis of nonzero solutions to the composite functional inequality
$(I_+)$:
$$f(x^2 + y f(z)) \ge x f(x) + z f(y) \quad (x, y, z \in \mathbb{R}),$$
showing that the only nonzero solution is the identity function.

## Main declarations

- `Papers.«arxiv-2611.11403».claim1_plus`: evaluates `f 0 = 0`, `f 1 = 1`, `f (-1) = -1`, and
  nonvanishing off zero.
- `Papers.«arxiv-2611.11403».claim2_plus`: bounds `|f z| ≤ z` for `z > 0`.
- `Papers.«arxiv-2611.11403».claim3_plus`: proves `f z = z` when `z > 0` and `f z > 0`.
- `Papers.«arxiv-2611.11403».claim4_plus`: proves `f z = -z` or `f z = z` for `z > 0`.
- `Papers.«arxiv-2611.11403».claim5`: concludes `f x = x` for all `x : ℝ`.

## Source correspondence

- `main_arxiv_2.tex:74-109` (`Claim 1`, case $(I_+)$): `claim1_plus`.
- `main_arxiv_2.tex:144-177` (`Claim 2`, case $(I_+)$): `claim2_plus`.
- `main_arxiv_2.tex:180-186` (`Claim 3`, case $(I_+)$): `claim3_plus`.
- `main_arxiv_2.tex:199-208` (`Claim 4`, case $(I_+)$): `claim4_plus`.
- `main_arxiv_2.tex:215-248` (`Claim 5`): `claim5`.
- Compiled source version: `arXiv:2611.11403v1`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2611_11403

public section

private lemma exists_pos_of_solvesIneqPlus {f : ℝ → ℝ} (hf : SolvesIneqPlus f) (hf0 : f ≠ 0) :
    ∃ x : ℝ, 0 < f x := by
  by_contra h
  push Not at h
  apply hf0
  funext u
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have h1 := mul_self_le_map_sq_of_plus hf u
    have h2 : f (u ^ 2) ≤ 0 := h (u ^ 2)
    have h3 : 0 ≤ u * f u := mul_nonneg_of_nonpos_of_nonpos hu.le (h u)
    have h4 : u * f u = 0 := by linarith
    exact (mul_eq_zero.mp h4).resolve_left hu.ne
  · exact map_zero_of_solvesIneqPlus hf
  · have hsqrt : -Real.sqrt u < 0 := by
      have : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
      linarith
    have h1 := mul_self_le_map_sq_of_plus hf (-Real.sqrt u)
    have hsq : (-Real.sqrt u) ^ 2 = u := by
      rw [neg_sq, Real.sq_sqrt hu.le]
    have h2 : f u ≤ 0 := h u
    have h3 : 0 ≤ -Real.sqrt u * f (-Real.sqrt u) :=
      mul_nonneg_of_nonpos_of_nonpos hsqrt.le (h (-Real.sqrt u))
    rw [hsq] at h1
    change f u = 0; linarith

private lemma exists_neg_of_solvesIneqPlus {f : ℝ → ℝ} (hf : SolvesIneqPlus f) (hf0 : f ≠ 0) :
    ∃ x : ℝ, f x < 0 := by
  by_contra h
  push Not at h
  have hf_zero : f 0 = 0 := map_zero_of_solvesIneqPlus hf
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℝ, 0 < f y₀ := exists_pos_of_solvesIneqPlus hf hf0
  have hpos : ∀ z : ℝ, 0 < z → 0 < f z := by
    intro z hz
    have h1 := mul_le_map_mul_of_plus hf y₀ z
    have h2 : 0 < z * f y₀ := mul_pos hz hy₀
    have h3 : f (y₀ * f z) ≠ 0 := by linarith
    have h4 : f z ≠ 0 := by
      intro hfz
      rw [hfz, mul_zero, hf_zero] at h3
      exact h3 rfl
    exact lt_of_le_of_ne (h z) (Ne.symm h4)
  have hc : 0 < f 1 := hpos 1 one_pos
  have hineq := solvesIneqPlus_apply hf 1 (-1 / f 1) 1
  have harg : (1 : ℝ) ^ 2 + (-1 / f 1) * f 1 = 0 := by
    have hne : f 1 ≠ 0 := hc.ne'
    field_simp [hne]
    ring
  rw [harg, hf_zero] at hineq
  have hneg : 0 ≤ f (-1 / f 1) := h (-1 / f 1)
  linarith

private lemma ne_zero_of_solvesIneqPlus {f : ℝ → ℝ} (hf : SolvesIneqPlus f) (hf0 : f ≠ 0) :
    ∀ t : ℝ, t ≠ 0 → f t ≠ 0 := by
  obtain ⟨y_pos, hy_pos⟩ := exists_pos_of_solvesIneqPlus hf hf0
  obtain ⟨y_neg, hy_neg⟩ := exists_neg_of_solvesIneqPlus hf hf0
  have hf_zero : f 0 = 0 := map_zero_of_solvesIneqPlus hf
  intro t ht hft
  rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
  · have h1 := mul_le_map_mul_of_plus hf y_neg t
    rw [hft, mul_zero, hf_zero] at h1
    have h2 : 0 < t * f y_neg := mul_pos_of_neg_of_neg ht_neg hy_neg
    linarith
  · have h1 := mul_le_map_mul_of_plus hf y_pos t
    rw [hft, mul_zero, hf_zero] at h1
    have h2 : 0 < t * f y_pos := mul_pos ht_pos hy_pos
    linarith

/-- Any nonzero solution to $(I_+)$ satisfies `f 0 = 0`, `f 1 = 1`, `f (-1) = -1`, and vanishes
only at `0`. -/
theorem claim1_plus {f : ℝ → ℝ} (hf : SolvesIneqPlus f) (hf0 : f ≠ 0) :
    f 0 = 0 ∧ f 1 = 1 ∧ f (-1) = -1 ∧ ∀ t : ℝ, t ≠ 0 → f t ≠ 0 := by
  have hf_zero : f 0 = 0 := map_zero_of_solvesIneqPlus hf
  have hnz : ∀ t : ℝ, t ≠ 0 → f t ≠ 0 := ne_zero_of_solvesIneqPlus hf hf0
  have hc_one : f 1 = 1 := by
    by_contra hc_ne
    have hle : ∀ x : ℝ, x * f x ≤ 0 := by
      intro x
      have hineq := solvesIneqPlus_apply hf x (x ^ 2 / (1 - f 1)) 1
      have hsub : 1 - f 1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hc_ne)
      have harg : x ^ 2 + x ^ 2 / (1 - f 1) * f 1 = x ^ 2 / (1 - f 1) := by
        field_simp [hsub]
        ring
      rw [harg] at hineq
      linarith
    have hpos_neg : ∀ x : ℝ, 0 < x → f x < 0 := by
      intro x hx
      have h1 : x * f x ≤ 0 := hle x
      have h2 : f x ≤ 0 := nonpos_of_mul_nonpos_right h1 hx
      exact lt_of_le_of_ne h2 (hnz x hx.ne')
    have hc_neg : f 1 < 0 := hpos_neg 1 one_pos
    have hneg_pos : ∀ x : ℝ, x < 0 → 0 < f x := by
      intro x hx
      have hx2 : 0 < x ^ 2 := sq_pos_of_neg hx
      have h1 : f (x ^ 2) < 0 := hpos_neg (x ^ 2) hx2
      have h2 : x * f x ≤ f (x ^ 2) := mul_self_le_map_sq_of_plus hf x
      have h3 : x * f x < 0 := lt_of_le_of_lt h2 h1
      exact pos_of_mul_neg_right h3 hx.le
    have hm1_pos : 0 < f (-1) := hneg_pos (-1) (by norm_num)
    have hmc_neg : f (-f 1) < 0 := hpos_neg (-f 1) (by linarith)
    have hstep := mul_le_map_mul_of_plus hf (-1) 1
    rw [one_mul, neg_one_mul] at hstep
    linarith
  have hm1 : f (-1) = -1 := by
    have h1 := mul_self_le_map_sq_of_plus hf (-1)
    rw [neg_one_sq, hc_one] at h1
    have h2 := solvesIneqPlus_apply hf 1 (-1) 1
    rw [one_pow, hc_one, mul_one, one_mul, neg_one_mul, add_neg_cancel, hf_zero] at h2
    linarith
  exact ⟨hf_zero, hc_one, hm1, hnz⟩

private lemma mul_pow_le_map_mul_pow_of_plus {f : ℝ → ℝ} (hf : SolvesIneqPlus f)
    {z : ℝ} (hz : 0 < z) (y : ℝ) : ∀ m : ℕ, z ^ m * f y ≤ f (y * (f z) ^ m)
  | 0 => by simp
  | m + 1 => by
      have ih := mul_pow_le_map_mul_pow_of_plus hf hz y m
      have hstep := mul_le_map_mul_of_plus hf (y * (f z) ^ m) z
      have hmul : z * (z ^ m * f y) ≤ z * f (y * (f z) ^ m) :=
        mul_le_mul_of_nonneg_left ih hz.le
      have h1 : z ^ (m + 1) * f y = z * (z ^ m * f y) := by ring
      have h2 : y * (f z) ^ (m + 1) = y * (f z) ^ m * f z := by ring
      rw [h1, h2]
      exact hmul.trans hstep

/-- Every nonzero solution to $(I_+)$ satisfies `|f z| ≤ z` for all `z > 0`. -/
theorem claim2_plus {f : ℝ → ℝ} (hf : SolvesIneqPlus f) (hf0 : f ≠ 0) :
    ∀ z : ℝ, 0 < z → |f z| ≤ z := by
  have hc := claim1_plus hf hf0
  have hf_zero : f 0 = 0 := hc.1
  have hc_one : f 1 = 1 := hc.2.1
  have hm1 : f (-1) = -1 := hc.2.2.1
  have hshift : ∀ x y : ℝ, x * f x + f y ≤ f (x ^ 2 + y) := by
    intro x y
    have h := solvesIneqPlus_apply hf x y 1
    rwa [hc_one, mul_one, one_mul] at h
  intro z hz
  set a : ℝ := f z
  have h2 : z ^ 2 ≤ f (a ^ 2) := by
    have h := mul_pow_le_map_mul_pow_of_plus hf hz 1 2
    rwa [hc_one, mul_one, one_mul] at h
  have h4 : -z ^ 4 ≤ f (-a ^ 4) := by
    have h := mul_pow_le_map_mul_pow_of_plus hf hz (-1) 4
    rwa [hm1, mul_neg_one, neg_one_mul] at h
  have hadd := hshift (a ^ 2) (-a ^ 4)
  have harg : (a ^ 2) ^ 2 + -a ^ 4 = 0 := by ring
  rw [harg, hf_zero] at hadd
  have ha2_nn : 0 ≤ a ^ 2 := sq_nonneg a
  have hmul : a ^ 2 * z ^ 2 ≤ a ^ 2 * f (a ^ 2) :=
    mul_le_mul_of_nonneg_left h2 ha2_nn
  have hsq : a ^ 2 * z ^ 2 ≤ z ^ 4 := by linarith
  have hz2_pos : 0 < z ^ 2 := sq_pos_of_pos hz
  have ha2_le : a ^ 2 ≤ z ^ 2 := by
    have : (z ^ 2 - a ^ 2) * z ^ 2 ≥ 0 := by linarith
    have : 0 ≤ z ^ 2 - a ^ 2 := nonneg_of_mul_nonneg_left this hz2_pos
    linarith
  exact abs_le.mpr (abs_le_of_sq_le_sq' ha2_le hz.le)

/-- If a nonzero solution to $(I_+)$ satisfies `f z > 0` for `z > 0`, then `f z = z`. -/
theorem claim3_plus {f : ℝ → ℝ} (hf : SolvesIneqPlus f) (hf0 : f ≠ 0) :
    ∀ z : ℝ, 0 < z → 0 < f z → f z = z := by
  have hc_one : f 1 = 1 := (claim1_plus hf hf0).2.1
  intro z hz hfz
  have h1 : z ≤ f (f z) := by
    have h := mul_le_map_mul_of_plus hf 1 z
    rwa [hc_one, mul_one, one_mul] at h
  have h2 : f (f z) ≤ f z := le_trans (le_abs_self _) (claim2_plus hf hf0 (f z) hfz)
  have h3 : f z ≤ z := le_trans (le_abs_self _) (claim2_plus hf hf0 z hz)
  linarith

/-- Any nonzero solution to $(I_+)$ satisfies `f z = -z` or `f z = z` for all `z > 0`. -/
theorem claim4_plus {f : ℝ → ℝ} (hf : SolvesIneqPlus f) (hf0 : f ≠ 0) :
    ∀ z : ℝ, 0 < z → f z = -z ∨ f z = z := by
  have hc := claim1_plus hf hf0
  have hc_one : f 1 = 1 := hc.2.1
  have hnz : ∀ t : ℝ, t ≠ 0 → f t ≠ 0 := hc.2.2.2
  intro z hz
  rcases lt_trichotomy (f z) 0 with hneg | hzero | hpos
  · left
    set a : ℝ := f z
    have h1 : z ≤ f a := by
      have h := mul_le_map_mul_of_plus hf 1 z
      rwa [hc_one, mul_one, one_mul] at h
    have h2 : z * f a ≤ f (a ^ 2) := by
      have h := mul_le_map_mul_of_plus hf a z
      rwa [← sq] at h
    have hz2_le : z ^ 2 ≤ f (a ^ 2) := by
      have hmul : z * z ≤ z * f a := mul_le_mul_of_nonneg_left h1 hz.le
      rw [← sq] at hmul
      exact hmul.trans h2
    have ha2_pos : 0 < a ^ 2 := sq_pos_of_neg hneg
    have hf_a2_le : f (a ^ 2) ≤ a ^ 2 :=
      le_trans (le_abs_self _) (claim2_plus hf hf0 (a ^ 2) ha2_pos)
    have ha_abs : |a| ≤ z := claim2_plus hf hf0 z hz
    have ha2_le : a ^ 2 ≤ z ^ 2 := by
      have : |a| = -a := abs_of_neg hneg
      nlinarith [abs_nonneg a]
    have hsq_eq : a ^ 2 = z ^ 2 := by linarith
    have hprod : (a + z) * (a - z) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with hadd | hsub
    · linarith
    · exfalso; linarith
  · exact absurd hzero (hnz z hz.ne')
  · right
    exact claim3_plus hf hf0 z hz hpos

private lemma add_nat_le_map_add_nat_of_plus {f : ℝ → ℝ} (hf : SolvesIneqPlus f)
    (hc_one : f 1 = 1) (t : ℝ) : ∀ k : ℕ, f t + k ≤ f (t + k)
  | 0 => by simp
  | k + 1 => by
      have ih := add_nat_le_map_add_nat_of_plus hf hc_one t k
      have hstep := solvesIneqPlus_apply hf 1 (t + k) 1
      rw [one_pow, hc_one, mul_one, one_mul, mul_one] at hstep
      have harg : 1 + (t + (k : ℝ)) = t + ↑(k + 1) := by
        push_cast
        ring
      rw [harg] at hstep
      push_cast at hstep ⊢
      linarith

/-- Any nonzero solution to $(I_+)$ is the identity function `f x = x` for all `x : ℝ`. -/
theorem claim5 {f : ℝ → ℝ} (hf : SolvesIneqPlus f) (hf0 : f ≠ 0) :
    ∀ x : ℝ, f x = x := by
  have hc := claim1_plus hf hf0
  have hf_zero : f 0 = 0 := hc.1
  have hc_one : f 1 = 1 := hc.2.1
  have hm1 : f (-1) = -1 := hc.2.2.1
  have hnat : ∀ n : ℕ, f n = n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hf_zero]
    · have h1 := add_nat_le_map_add_nat_of_plus hf hc_one 0 n
      rw [hf_zero, zero_add] at h1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have h2 : f n ≤ n := le_trans (le_abs_self _) (claim2_plus hf hf0 n hn_pos)
      linarith
  have hpos : ∀ z : ℝ, 0 < z → f z = z := by
    intro z hz
    by_contra hne
    have hfz_neg : f z = -z := (claim4_plus hf hf0 z hz).resolve_right hne
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / z)
    have hnz_gt : 1 < (n : ℝ) * z := by
      have := (div_lt_iff₀ hz).mp hn
      linarith
    set k : ℕ := Nat.ceil ((n : ℝ) * z)
    have hk_ge : (n : ℝ) * z ≤ k := Nat.le_ceil ((n : ℝ) * z)
    have hk_lt : (k : ℝ) < (n : ℝ) * z + 1 := Nat.ceil_lt_add_one (by linarith)
    set u : ℝ := (k : ℝ) - (n : ℝ) * z
    have hu_nn : 0 ≤ u := sub_nonneg.mpr hk_ge
    have hu_lt : u < 1 := by linarith
    have h1 : (n : ℝ) * z ≤ f (-((n : ℝ) * z)) := by
      have h := mul_le_map_mul_of_plus hf (n : ℝ) z
      rw [hnat n, hfz_neg, mul_neg, mul_comm z (n : ℝ)] at h
      exact h
    have h2 : f (-((n : ℝ) * z)) + k ≤ f u := by
      have h := add_nat_le_map_add_nat_of_plus hf hc_one (-((n : ℝ) * z)) k
      have harg : -((n : ℝ) * z) + k = u := by ring
      rwa [harg] at h
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hfu_gt : 1 < f u := by linarith
    rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
    · rw [← hu0, hf_zero] at hfu_gt
      linarith
    · have hfu_le : f u ≤ u := le_trans (le_abs_self _) (claim2_plus hf hf0 u hu_pos)
      linarith
  intro x
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · set t : ℝ := -x
    have ht : 0 < t := neg_pos.mpr hx_neg
    have h1 : -t ≤ f (-t) := by
      have h := mul_le_map_mul_of_plus hf t (-1)
      rw [hm1, mul_neg_one, hpos t ht, neg_one_mul] at h
      exact h
    have h2 : f (-t) ≤ -t := by
      have h := solvesIneqPlus_apply hf (Real.sqrt t) (-t) 1
      have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
      rw [hpos (Real.sqrt t) hsqrt_pos, hc_one, mul_one, one_mul,
        ← sq, Real.sq_sqrt ht.le, add_neg_cancel, hf_zero] at h
      linarith
    have hx_eq : x = -t := by ring
    rw [hx_eq]
    linarith
  · exact hf_zero
  · exact hpos x hx_pos

end

end Papers.arxiv_2611_11403
