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
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Classification of Solutions to $(I_-)$

This module formalizes the analysis of nonzero solutions $f : \mathbb{R} \to \mathbb{R}$ to the
composite functional inequality $(I_-)$:
$$f(x^2 + y f(z)) \le x f(x) + z f(y), \qquad x, y, z \in \mathbb{R},$$
culminating in the proof that $f(x) = x$ for all $x \in \mathbb{R}$.

## Main declarations

- `Papers.«arxiv-2611.11403».claim1_minus`: $f(0) = 0$, $f(1) = 1$, $f(-1) = -1$, and
  $f(t) \ne 0$ for all $t \ne 0$.
- `Papers.«arxiv-2611.11403».claim2_minus`: for $z > 0$, $z \le |f(z)|$ and $f(f(z)^2) > 0$.
- `Papers.«arxiv-2611.11403».claim3_minus`: for $z > 0$ with $f(z) > 0$, $f(z) = z$.
- `Papers.«arxiv-2611.11403».claim4_minus`: for $z > 0$, $f(z) = -z$ or $f(z) = z$.
- `Papers.«arxiv-2611.11403».claim6`: every nonzero solution to $(I_-)$ is the identity.

## Source correspondence

- Claim 1, case $(I_-)$ (`main_arxiv_2.tex`, lines 74–85, 110–141): `claim1_minus`.
- Claim 2, case $(I_-)$ (`main_arxiv_2.tex`, lines 144–177): `claim2_minus`.
- Claim 3, case $(I_-)$ (`main_arxiv_2.tex`, lines 180, 188–196): `claim3_minus`.
- Claim 4, case $(I_-)$ (`main_arxiv_2.tex`, lines 199, 209–212): `claim4_minus`.
- Claim 6 (`main_arxiv_2.tex`, lines 251–264): `claim6`.
- Compiled source version: `arXiv:2611.11403v1`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2611_11403

public section

private lemma map_sq_add_le_of_minus {f : ℝ → ℝ} (hf : SolvesIneqMinus f)
    (hf1 : f 1 = 1) (x y : ℝ) : f (x ^ 2 + y) ≤ x * f x + f y := by
  have h := solvesIneqMinus_apply hf x y 1
  simpa [hf1] using h

private lemma map_mul_pow_le_of_minus {f : ℝ → ℝ} (hf : SolvesIneqMinus f)
    (z : ℝ) (hz : 0 < z) : ∀ (m : ℕ) (y : ℝ), f (y * f z ^ m) ≤ z ^ m * f y
  | 0, y => by simp
  | m + 1, y => by
    have ih := map_mul_pow_le_of_minus hf z hz m y
    have h1 := map_mul_le_mul_of_minus hf (y * f z ^ m) z
    rw [show y * f z ^ (m + 1) = y * f z ^ m * f z by ring]
    calc
      f (y * f z ^ m * f z) ≤ z * f (y * f z ^ m) := h1
      _ ≤ z * (z ^ m * f y) := mul_le_mul_of_nonneg_left ih hz.le
      _ = z ^ (m + 1) * f y := by ring

private lemma nat_le_two_pow_sub_one : ∀ m : ℕ, m ≤ 2 ^ m - 1
  | 0 => le_rfl
  | m + 1 => by
    have ih := nat_le_two_pow_sub_one m
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega

private lemma map_one_eq_one_of_minus {f : ℝ → ℝ} (hf : SolvesIneqMinus f)
    (hf0 : f ≠ 0) : f 1 = 1 := by
  set c : ℝ := f 1
  have h0 : f 0 = 0 := map_zero_of_solvesIneqMinus hf
  have hc0 : c ≠ 0 := by
    intro hc
    have hnonneg : ∀ y : ℝ, 0 ≤ f y := fun y ↦ by
      have h := map_mul_le_mul_of_minus hf y 1
      simpa [c, hc, h0] using h
    have hneg_zero : ∀ x : ℝ, x < 0 → f x = 0 := fun x hx ↦ by
      have h1 := map_sq_le_mul_self_of_minus hf x
      have h2 := hnonneg (x ^ 2)
      have h3 : x * f x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx.le (hnonneg x)
      have hxf : x * f x = 0 := by linarith
      exact (mul_eq_zero.mp hxf).resolve_left hx.ne
    have hpos_zero : ∀ y : ℝ, 0 < y → f y = 0 := fun y hy ↦ by
      set x : ℝ := -Real.sqrt y
      have hx : x < 0 := neg_lt_zero.mpr (Real.sqrt_pos.mpr hy)
      have h1 := map_sq_le_mul_self_of_minus hf x
      have h2 := hnonneg (x ^ 2)
      rw [hneg_zero x hx, mul_zero] at h1
      have hsq : x ^ 2 = y := by
        dsimp [x]
        rw [neg_sq, Real.sq_sqrt hy.le]
      rw [hsq] at h1 h2
      linarith
    apply hf0
    funext y
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · exact hneg_zero y hy
    · exact h0
    · exact hpos_zero y hy
  by_contra hc1
  have hxfx : ∀ x : ℝ, 0 ≤ x * f x := fun x ↦ by
    have h := solvesIneqMinus_apply hf x (x ^ 2 / (1 - c)) 1
    have h1mc : 1 - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc1)
    have heq : x ^ 2 + x ^ 2 / (1 - c) * c = x ^ 2 / (1 - c) := by
      calc
        x ^ 2 + x ^ 2 / (1 - c) * c
            = (x ^ 2 * (1 - c)) / (1 - c) + (x ^ 2 * c) / (1 - c) := by
                rw [mul_div_cancel_right₀ _ h1mc, div_mul_eq_mul_div]
        _ = (x ^ 2 * (1 - c) + x ^ 2 * c) / (1 - c) := (add_div _ _ _).symm
        _ = x ^ 2 / (1 - c) := by ring
    change f (x ^ 2 + x ^ 2 / (1 - c) * c) ≤ x * f x + 1 * f (x ^ 2 / (1 - c)) at h
    rw [heq, one_mul] at h
    linarith
  have hcpos : 0 < c := by
    have h1 := hxfx 1
    rw [one_mul] at h1
    exact lt_of_le_of_ne h1 hc0.symm
  have hct : ∀ t : ℝ, f (c * t) ≤ f t := fun t ↦ by
    have h := map_mul_le_mul_of_minus hf t 1
    change f (t * c) ≤ 1 * f t at h
    rwa [mul_comm, one_mul] at h
  rcases lt_or_gt_of_ne hc1 with hclt1 | hcgt1
  · have hcn : ∀ n : ℕ, f (c ^ n) ≤ c := by
      intro n
      induction n with
      | zero => simp [c]
      | succ n ih =>
        rw [pow_succ']
        exact (hct (c ^ n)).trans ih
    have hmcn : ∀ m : ℕ, f (-c ^ m) ≤ f (-1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', show -(c * c ^ m) = c * (-c ^ m) by ring]
        exact (hct (-c ^ m)).trans ih
    have hm1 : f (-1) ≤ -c := by
      have h := map_sq_le_mul_self_of_minus hf (-1)
      have hsq : (-1 : ℝ) ^ 2 = 1 := by norm_num
      rw [hsq] at h
      change c ≤ -1 * f (-1) at h
      linarith
    have hm1_neg : 0 < -f (-1) := by linarith
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hm1_neg hclt1
    set n : ℕ := N + 1
    have hmain := solvesIneqMinus_apply hf (c ^ n) (-c ^ (2 * n - 1)) 1
    have hexp : 2 * n - 1 + 1 = 2 * n := by omega
    have harg : (c ^ n) ^ 2 + (-c ^ (2 * n - 1)) * c = 0 := by
      have hpow : c ^ (2 * n - 1) * c = c ^ (2 * n) := by
        rw [← pow_succ, hexp]
      calc
        (c ^ n) ^ 2 + (-c ^ (2 * n - 1)) * c
            = c ^ (2 * n) - c ^ (2 * n - 1) * c := by rw [← pow_mul]; ring
        _ = 0 := by rw [hpow, sub_self]
    change f ((c ^ n) ^ 2 + (-c ^ (2 * n - 1)) * c) ≤
      c ^ n * f (c ^ n) + 1 * f (-c ^ (2 * n - 1)) at hmain
    rw [harg, h0, one_mul] at hmain
    have hpow_le : c ^ (n + 1) ≤ c ^ N :=
      pow_le_pow_of_le_one hcpos.le hclt1.le (by omega)
    have hrhs : c ^ n * f (c ^ n) + f (-c ^ (2 * n - 1)) ≤ c ^ (n + 1) + f (-1) := by
      have h1 : c ^ n * f (c ^ n) ≤ c ^ (n + 1) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_left (hcn n) (pow_nonneg hcpos.le n)
      have h2 : f (-c ^ (2 * n - 1)) ≤ f (-1) := hmcn (2 * n - 1)
      linarith
    linarith
  · set b : ℝ := c⁻¹
    have hbpos : 0 < b := inv_pos.mpr hcpos
    have hblt1 : b < 1 := inv_lt_one_of_one_lt₀ hcgt1
    have hbs : ∀ s : ℝ, f s ≤ f (b * s) := fun s ↦ by
      have h := hct (b * s)
      have hcb : c * (b * s) = s := by
        dsimp [b]
        rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
      rwa [hcb] at h
    have hbn : ∀ n : ℕ, c ≤ f (b ^ n) := by
      intro n
      induction n with
      | zero => simp [c]
      | succ n ih =>
        rw [pow_succ']
        exact ih.trans (hbs (b ^ n))
    have h2k : ∀ k : ℕ, f (b ^ (2 ^ k)) ≤ b ^ (2 ^ k - 1) * f b := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hsq := map_sq_le_mul_self_of_minus hf (b ^ (2 ^ k))
        have hexp1 : 2 ^ (k + 1) = 2 ^ k * 2 := by ring
        have hexp2 : 2 ^ k + (2 ^ k - 1) = 2 ^ (k + 1) - 1 := by
          have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          omega
        rw [hexp1, pow_mul]
        calc
          f ((b ^ (2 ^ k)) ^ 2) ≤ b ^ (2 ^ k) * f (b ^ (2 ^ k)) := hsq
          _ ≤ b ^ (2 ^ k) * (b ^ (2 ^ k - 1) * f b) :=
            mul_le_mul_of_nonneg_left ih (pow_nonneg hbpos.le _)
          _ = (b ^ (2 ^ k) * b ^ (2 ^ k - 1)) * f b := by ring
          _ = b ^ (2 ^ (k + 1) - 1) * f b := by rw [← pow_add, hexp2]
    rcases le_or_gt (f b) 0 with hfb_le | hfb_pos
    · have h1 := hbn 2
      have h2 := h2k 1
      have h3 : b ^ (2 ^ 1 - 1) * f b ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hbpos.le _) hfb_le
      norm_num at h1 h2 h3
      linarith
    · have hc_div_pos : 0 < c / f b := div_pos hcpos hfb_pos
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hc_div_pos hblt1
      have hbm : b ^ m * f b < c := (lt_div_iff₀ hfb_pos).mp hm
      have hpow_le : b ^ (2 ^ m - 1) ≤ b ^ m :=
        pow_le_pow_of_le_one hbpos.le hblt1.le (nat_le_two_pow_sub_one m)
      have hmul_le : b ^ (2 ^ m - 1) * f b ≤ b ^ m * f b :=
        mul_le_mul_of_nonneg_right hpow_le hfb_pos.le
      have hlow := hbn (2 ^ m)
      have hup := h2k m
      linarith

/-- For a nonzero solution `f` to $(I_-)$, `f 0 = 0`, `f 1 = 1`, `f (-1) = -1`, and `f t ≠ 0`
for all `t ≠ 0`. -/
theorem claim1_minus {f : ℝ → ℝ} (hf : SolvesIneqMinus f) (hf0 : f ≠ 0) :
    f 0 = 0 ∧ f 1 = 1 ∧ f (-1) = -1 ∧ ∀ t : ℝ, t ≠ 0 → f t ≠ 0 := by
  have h0 : f 0 = 0 := map_zero_of_solvesIneqMinus hf
  have h1 : f 1 = 1 := map_one_eq_one_of_minus hf hf0
  have hm1 : f (-1) = -1 := by
    have ha := map_sq_le_mul_self_of_minus hf (-1)
    have hsq : (-1 : ℝ) ^ 2 = 1 := by norm_num
    rw [hsq, h1] at ha
    have hb := solvesIneqMinus_apply hf 1 (-1) 1
    have harg : (1 : ℝ) ^ 2 + (-1) * f 1 = 0 := by rw [h1]; ring
    rw [harg, h0, h1] at hb
    linarith
  refine ⟨h0, h1, hm1, fun t ht hft ↦ ht ?_⟩
  have hall : ∀ y : ℝ, 0 ≤ t * f y := fun y ↦ by
    have h := map_mul_le_mul_of_minus hf y t
    rwa [hft, mul_zero, h0] at h
  have hy1 := hall 1
  have hym1 := hall (-1)
  rw [h1, mul_one] at hy1
  rw [hm1, mul_neg_one] at hym1
  linarith

/-- For a nonzero solution `f` to $(I_-)$ and any `z > 0`, `z ≤ |f z|` and `0 < f (f z ^ 2)`. -/
theorem claim2_minus {f : ℝ → ℝ} (hf : SolvesIneqMinus f) (hf0 : f ≠ 0) :
    ∀ z : ℝ, 0 < z → z ≤ |f z| ∧ 0 < f (f z ^ 2) := by
  intro z hz
  obtain ⟨h0, h1, hm1, _⟩ := claim1_minus hf hf0
  set a : ℝ := f z
  have ha2 : f (a ^ 2) ≤ z ^ 2 := by
    have h := map_mul_pow_le_of_minus hf z hz 2 1
    simpa [a, h1] using h
  have ha4 : f (-a ^ 4) ≤ -z ^ 4 := by
    have h := map_mul_pow_le_of_minus hf z hz 4 (-1)
    simpa [a, hm1] using h
  have h4 := map_sq_add_le_of_minus hf h1 (a ^ 2) (-a ^ 4)
  have harg : (a ^ 2) ^ 2 + (-a ^ 4) = 0 := by ring
  rw [harg, h0] at h4
  have hkey : z ^ 4 ≤ a ^ 2 * f (a ^ 2) := by linarith
  have hsq : z ^ 2 ≤ a ^ 2 := by
    have hprod : 0 ≤ z ^ 2 * (a ^ 2 - z ^ 2) := by
      have : 0 ≤ a ^ 2 * z ^ 2 - z ^ 4 := by
        have hpos : 0 ≤ a ^ 2 := sq_nonneg a
        nlinarith [mul_le_mul_of_nonneg_left ha2 hpos]
      linarith
    have hz2 : 0 < z ^ 2 := sq_pos_of_pos hz
    nlinarith
  have habs : z ≤ |a| := by
    rw [← abs_of_pos hz]
    exact sq_le_sq.mp hsq
  have hfa2_pos : 0 < f (a ^ 2) := by
    have hz4 : 0 < z ^ 4 := pow_pos hz 4
    have ha2_nonneg : 0 ≤ a ^ 2 := sq_nonneg a
    nlinarith
  exact ⟨habs, hfa2_pos⟩

/-- For a nonzero solution `f` to $(I_-)$ and `z > 0`, if `0 < f z`, then `f z = z`. -/
theorem claim3_minus {f : ℝ → ℝ} (hf : SolvesIneqMinus f) (hf0 : f ≠ 0) :
    ∀ z : ℝ, 0 < z → 0 < f z → f z = z := by
  intro z hz hfz
  obtain ⟨h0, h1, hm1, _⟩ := claim1_minus hf hf0
  set a : ℝ := f z
  have hfa_le : f a ≤ z := by
    have h := map_mul_pow_le_of_minus hf z hz 1 1
    simpa [a, h1] using h
  have hfa2_le : f (-a ^ 2) ≤ -z ^ 2 := by
    have h := map_mul_pow_le_of_minus hf z hz 2 (-1)
    simpa [a, hm1] using h
  have h4 := map_sq_add_le_of_minus hf h1 a (-a ^ 2)
  have harg : a ^ 2 + (-a ^ 2) = 0 := by ring
  rw [harg, h0] at h4
  have hfa_pos : 0 < f a := by
    have hz2 : 0 < z ^ 2 := sq_pos_of_pos hz
    have ha_pos : 0 < a := hfz
    nlinarith
  have ha_le_fa : a ≤ f a := by
    have h := (claim2_minus hf hf0 a hfz).1
    rwa [abs_of_pos hfa_pos] at h
  have hz_le_a : z ≤ a := by
    have h := (claim2_minus hf hf0 z hz).1
    rwa [abs_of_pos hfz] at h
  linarith

/-- For a nonzero solution `f` to $(I_-)$ and `z > 0`, either `f z = -z` or `f z = z`. -/
theorem claim4_minus {f : ℝ → ℝ} (hf : SolvesIneqMinus f) (hf0 : f ≠ 0) :
    ∀ z : ℝ, 0 < z → f z = -z ∨ f z = z := by
  intro z hz
  obtain ⟨_, h1, _, hnz⟩ := claim1_minus hf hf0
  rcases lt_trichotomy (f z) 0 with hfz | hfz | hfz
  · left
    set a : ℝ := f z
    have h2 := claim2_minus hf hf0 z hz
    have hfa2_pos : 0 < f (a ^ 2) := h2.2
    have ha2_pos : 0 < a ^ 2 := sq_pos_of_neg hfz
    have hfa2_eq : f (a ^ 2) = a ^ 2 := claim3_minus hf hf0 (a ^ 2) ha2_pos hfa2_pos
    have hfa2_le : f (a ^ 2) ≤ z ^ 2 := by
      have h := map_mul_pow_le_of_minus hf z hz 2 1
      simpa [a, h1] using h
    have hz_le_neg_a : z ≤ -a := by
      have h := h2.1
      rwa [abs_of_neg hfz] at h
    have hz2_le : z ^ 2 ≤ a ^ 2 := by nlinarith
    have ha2_eq : a ^ 2 = z ^ 2 := by linarith
    nlinarith
  · exact absurd hfz (hnz z hz.ne')
  · right
    exact claim3_minus hf hf0 z hz hfz

/-- Every nonzero solution `f` to $(I_-)$ is the identity function `f x = x`. -/
theorem claim6 {f : ℝ → ℝ} (hf : SolvesIneqMinus f) (hf0 : f ≠ 0) :
    ∀ x : ℝ, f x = x := by
  obtain ⟨h0, _, hm1, _⟩ := claim1_minus hf hf0
  have hpos : ∀ z : ℝ, 0 < z → f z = z := fun z hz ↦ by
    rcases claim4_minus hf hf0 z hz with hneg | hpos_eq
    · exfalso
      have h2 := claim2_minus hf hf0 z hz
      have hfa2_pos : 0 < f (f z ^ 2) := h2.2
      have hsq : f z ^ 2 = z ^ 2 := by rw [hneg]; ring
      rw [hsq] at hfa2_pos
      have hfz2_eq : f (z ^ 2) = z ^ 2 :=
        claim3_minus hf hf0 (z ^ 2) (sq_pos_of_pos hz) hfa2_pos
      have hsq_le := map_sq_le_mul_self_of_minus hf z
      rw [hfz2_eq, hneg] at hsq_le
      have hz2_pos : 0 < z ^ 2 := sq_pos_of_pos hz
      nlinarith
    · exact hpos_eq
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · set t : ℝ := -x
    have ht : 0 < t := neg_pos.mpr hx
    have hup : f (-t) ≤ -t := by
      have h := solvesIneqMinus_apply hf 0 t (-1)
      rw [zero_pow (by norm_num), zero_add, hm1, zero_mul, zero_add,
        hpos t ht, mul_neg_one, neg_one_mul] at h
      exact h
    have hlow : -t ≤ f (-t) := by
      set s : ℝ := Real.sqrt t
      have hs : 0 < s := Real.sqrt_pos.mpr ht
      have h := solvesIneqMinus_apply hf s (-t) 1
      have harg : s ^ 2 + (-t) * f 1 = 0 := by
        dsimp [s]
        rw [Real.sq_sqrt ht.le, (claim1_minus hf hf0).2.1]
        ring
      rw [harg, h0, hpos s hs, one_mul] at h
      have hss : s * s = t := Real.mul_self_sqrt ht.le
      linarith
    have heq : f (-t) = -t := le_antisymm hup hlow
    simpa [t] using heq
  · exact h0
  · exact hpos x hx

end

end Papers.arxiv_2611_11403
