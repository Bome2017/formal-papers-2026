module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Schönfelder, "The 1/3-phenomenon of
   placement probabilities of tilings in the semiregular hexagon", arXiv:2607.10449 (v2),
   https://arxiv.org/abs/2607.10449v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10449.BaseCaseRecurrence

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proposition 3.5 (`IFshape`): Asymptotic Shapes of `sumI_top` and `sumF_top`

Proves Proposition 3.5 in Lean with standard axioms: for all
$a, b, c \in \mathbb{N}$ and $x, y \in \mathbb{Z}$, `sumI_top a b c x y` is an eventual rational
multiple of `scaleI` and `sumF_top a b c x y` is an eventual rational multiple of `scaleF`.

## Main declarations

- `Papers.arxiv_2607_10449.isEventuallyRatMul_sumI_top`: first half of Proposition 3.5.
- `Papers.arxiv_2607_10449.isEventuallyRatMul_sumF_top`: second half of Proposition 3.5.

## Source correspondence

Source file: `main.tex` (`arXiv:2607.10449v2`):

- Proposition 3.5 `\label{IFshape}` (`main.tex` lines 397--405, proof lines 429--598):
  `isEventuallyRatMul_sumI_top`, `isEventuallyRatMul_sumF_top`.

## Formalization notes

None (uses the repaired `sumI_top` recurrences from `HypergeometricShape.lean`).
-/

public section

namespace Papers.arxiv_2607_10449

open Finset Polynomial

/-! ### Proposition 3.5: Asymptotic Shapes of `sumI_top` and `sumF_top` -/

private theorem isEventuallyRatMul_of_poly_rel3 {F₀ F₁ F₂ C : ℕ → ℚ}
    {P₀ P₁ P₂ : Polynomial ℚ} (hP₀ : ∃ m : ℕ, P₀.eval (m : ℚ) ≠ 0)
    (hrel : ∀ n : ℕ, P₀.eval (n : ℚ) * F₀ n + P₁.eval (n : ℚ) * F₁ n +
      P₂.eval (n : ℚ) * F₂ n = 0)
    (h₁ : IsEventuallyRatMul F₁ C) (h₂ : IsEventuallyRatMul F₂ C) :
    IsEventuallyRatMul F₀ C := by
  have hP₀_ne : P₀ ≠ 0 := by rintro rfl; obtain ⟨m, hm⟩ := hP₀; exact hm eval_zero
  let q₀ : RatFunc ℚ := algebraMap (Polynomial ℚ) (RatFunc ℚ) P₀
  have hq₀_ne : q₀ ≠ 0 := RatFunc.algebraMap_ne_zero hP₀_ne
  obtain ⟨M, hM⟩ := exists_nat_denom_and_ratEval_ne_zero hq₀_ne
  let r₁ : RatFunc ℚ := -(algebraMap (Polynomial ℚ) (RatFunc ℚ) P₁ / q₀)
  let r₂ : RatFunc ℚ := -(algebraMap (Polynomial ℚ) (RatFunc ℚ) P₂ / q₀)
  refine ((h₁.ratFunc_mul r₁).add (h₂.ratFunc_mul r₂)).congr_eventually ⟨M, fun n hn _ ↦ ?_⟩
  obtain ⟨hd₀, hr₀⟩ := hM n hn
  have hP₀_n : P₀.eval (n : ℚ) ≠ 0 := by simpa [q₀] using hr₀
  have hdr₁ : (algebraMap (Polynomial ℚ) (RatFunc ℚ) P₁ / q₀).denom.eval (n : ℚ) ≠ 0 :=
    denom_div_eval_ne_zero (by simp) hr₀
  have hdr₂ : (algebraMap (Polynomial ℚ) (RatFunc ℚ) P₂ / q₀).denom.eval (n : ℚ) ≠ 0 :=
    denom_div_eval_ne_zero (by simp) hr₀
  dsimp only [r₁, r₂]
  rw [ratEval_neg hdr₁, ratEval_neg hdr₂, ratEval_div (by simp) hd₀ hr₀,
    ratEval_div (by simp) hd₀ hr₀]
  simp only [q₀, ratEval_algebraMap]
  apply mul_left_cancel₀ hP₀_n
  field_simp [hP₀_n]
  linear_combination hrel n

private noncomputable def linP (k c : ℤ) : Polynomial ℚ := C (k : ℚ) * X + C (c : ℚ)

private theorem eval_linP (k c : ℤ) (n : ℕ) :
    (linP k c).eval (n : ℚ) = (k : ℚ) * (n : ℚ) + (c : ℚ) := by
  simp [linP]

private theorem pos_linP_eval {k c : ℤ} {m : ℕ} (hk : 0 < k) (hc : c.natAbs < m) :
    0 < (k : ℚ) * (m : ℚ) + (c : ℚ) := by
  have h1 : (1 : ℤ) * (m : ℤ) ≤ k * (m : ℤ) :=
    Int.mul_le_mul_of_nonneg_right hk (by positivity)
  have h2 : -(c.natAbs : ℤ) ≤ c := neg_le_of_abs_le (by simp)
  exact_mod_cast (by omega : (0 : ℤ) < k * (m : ℤ) + c)

private theorem exists_eval_linP1 {k : ℤ} (hk : 0 < k) (c : ℤ) :
    ∃ m : ℕ, (linP k c).eval (m : ℚ) ≠ 0 :=
  ⟨c.natAbs + 1, by rw [eval_linP]; exact (pos_linP_eval hk (by omega)).ne'⟩

private theorem exists_eval_linP2 {k₁ k₂ : ℤ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (c₁ c₂ : ℤ) :
    ∃ m : ℕ, (linP k₁ c₁ * linP k₂ c₂).eval (m : ℚ) ≠ 0 := by
  refine ⟨c₁.natAbs + c₂.natAbs + 1, ?_⟩
  rw [eval_mul, eval_linP, eval_linP]
  exact mul_ne_zero (pos_linP_eval hk₁ (by omega)).ne' (pos_linP_eval hk₂ (by omega)).ne'

private theorem exists_eval_linP3 {k₁ k₂ k₃ : ℤ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hk₃ : 0 < k₃) (c₁ c₂ c₃ : ℤ) :
    ∃ m : ℕ, (linP k₁ c₁ * linP k₂ c₂ * linP k₃ c₃).eval (m : ℚ) ≠ 0 := by
  refine ⟨c₁.natAbs + c₂.natAbs + c₃.natAbs + 1, ?_⟩
  rw [eval_mul, eval_mul, eval_linP, eval_linP, eval_linP]
  exact mul_ne_zero
    (mul_ne_zero (pos_linP_eval hk₁ (by omega)).ne' (pos_linP_eval hk₂ (by omega)).ne')
    (pos_linP_eval hk₃ (by omega)).ne'

private theorem isEventuallyRatMul_sumI_zero :
    IsEventuallyRatMul (sumI_top 0 0 0 0 0) scaleI := by
  let q : RatFunc ℚ := -(1 / algebraMap (Polynomial ℚ) (RatFunc ℚ) (linP 18 6))
  rw [isEventuallyRatMul_def]
  refine ⟨1, q, fun n hn _ ↦ ?_⟩
  have hden : (linP 18 6).eval (n : ℚ) ≠ 0 := by rw [eval_linP]; positivity
  have hd : (1 / algebraMap (Polynomial ℚ) (RatFunc ℚ) (linP 18 6)).denom.eval (n : ℚ) ≠ 0 :=
    denom_div_eval_ne_zero (by simp) (by simpa using hden)
  refine ⟨denom_neg_eval_ne_zero hd, ?_⟩
  dsimp only [q]
  rw [sumI_top_zero_eq hn, ratEval_neg hd, ratEval_div (by simp) (by simp) (by simpa using hden),
    ratEval_one, ratEval_algebraMap, eval_linP]
  ring

private theorem isEventuallyRatMul_sumI_one :
    IsEventuallyRatMul (sumI_top 1 0 0 0 0) scaleI := by
  let q : RatFunc ℚ := -(1 / algebraMap (Polynomial ℚ) (RatFunc ℚ) (linP 6 2))
  rw [isEventuallyRatMul_def]
  refine ⟨1, q, fun n hn _ ↦ ?_⟩
  have hden : (linP 6 2).eval (n : ℚ) ≠ 0 := by rw [eval_linP]; positivity
  have hd : (1 / algebraMap (Polynomial ℚ) (RatFunc ℚ) (linP 6 2)).denom.eval (n : ℚ) ≠ 0 :=
    denom_div_eval_ne_zero (by simp) (by simpa using hden)
  refine ⟨denom_neg_eval_ne_zero hd, ?_⟩
  dsimp only [q]
  rw [sumI_top_one_eq hn, ratEval_neg hd, ratEval_div (by simp) (by simp) (by simpa using hden),
    ratEval_one, ratEval_algebraMap, eval_linP]
  ring

private theorem isEventuallyRatMul_sumI_a0 :
    ∀ a : ℕ, IsEventuallyRatMul (sumI_top a 0 0 0 0) scaleI := by
  have hpair : ∀ a : ℕ, IsEventuallyRatMul (sumI_top a 0 0 0 0) scaleI ∧
      IsEventuallyRatMul (sumI_top ((a + 1 : ℕ) : ℤ) 0 0 0 0) scaleI := fun a ↦ by
    induction a with
    | zero => exact ⟨isEventuallyRatMul_sumI_zero, isEventuallyRatMul_sumI_one⟩
    | succ a ih =>
      refine ⟨ih.2, isEventuallyRatMul_of_poly_rel3
        (P₀ := linP 2 (1 + a) * linP 2 (1 + a))
        (P₁ := C (-12 : ℚ) * X ^ 2 + C ((-6 - 12 * (a : ℤ) : ℤ) : ℚ) * X +
          C ((-1 - 2 * (a : ℤ) - 2 * (a : ℤ) ^ 2 : ℤ) : ℚ))
        (P₂ := linP 6 a * linP 2 a)
        (exists_eval_linP2 (by omega) (by omega) _ _) (fun n ↦ ?_) ih.2 ih.1⟩
      have h := repaired_arec_sumI_top (a := a) (b := 0) (c := 0) 0 0 n
      rw [show ((a + 1 + 1 : ℕ) : ℤ) = (a : ℤ) + 2 by omega,
        show ((a + 1 : ℕ) : ℤ) = (a : ℤ) + 1 by omega]
      simp only [eval_mul, eval_add, eval_pow, eval_C, eval_X, eval_linP]
      push_cast at h ⊢; linear_combination h
  exact fun a ↦ (hpair a).1

private theorem isEventuallyRatMul_sumI_ab0 :
    ∀ b a : ℕ, IsEventuallyRatMul (sumI_top a b 0 0 0) scaleI := by
  intro b
  induction b with
  | zero => exact isEventuallyRatMul_sumI_a0
  | succ b ih =>
    intro a
    refine isEventuallyRatMul_of_poly_rel3
      (P₀ := linP 2 b * linP 2 (b + 1)) (P₁ := linP 2 a * linP 2 a)
      (P₂ := -(linP 6 (a + b) * linP 2 (a + b)))
      (exists_eval_linP2 (by omega) (by omega) _ _) (fun n ↦ ?_) (ih (a + 1)) (ih a)
    have h := recIb_sumI_top (a := a) (b := b) (c := 0) 0 0 n
    rw [show ((b + 1 : ℕ) : ℤ) = (b : ℤ) + 1 by omega,
      show ((a + 1 : ℕ) : ℤ) = (a : ℤ) + 1 by omega]
    simp only [eval_mul, eval_neg, eval_linP]; push_cast at h ⊢; linear_combination -h

private theorem isEventuallyRatMul_sumI_ab0x0 (a b : ℕ) :
    ∀ x : ℤ, IsEventuallyRatMul (sumI_top a b 0 x 0) scaleI := by
  have hx1 : IsEventuallyRatMul (sumI_top a b 0 1 0) scaleI := by
    let PA := linP 2 a; let PS := linP 6 (a + b)
    let PM := linP 4 a; let PL := linP 4 (a + 1); let PK := -linP 2 (a + b - 1)
    refine isEventuallyRatMul_of_poly_rel3
      (P₀ := PS * linP 2 (a + b - 1) * linP 2 0) (P₁ := -(PA * PS * PA))
      (P₂ := PS * (-PM * PL + PA * PS + PA * PA + PS * PA + PK * PM))
      (exists_eval_linP3 (by omega) (by omega) (by omega) _ _ _) (fun n ↦ ?_)
      (isEventuallyRatMul_sumI_ab0 b (a + 1)) (isEventuallyRatMul_sumI_ab0 b a)
    have h := recIx_sumI_top (a := a) (b := b) (c := 0) 0 0 n
    dsimp only at h; simp only [zero_add] at h
    rw [show ((a + 1 : ℕ) : ℤ) = (a : ℤ) + 1 by omega]
    simp only [PA, PS, PM, PL, PK, eval_mul, eval_add, eval_neg, eval_linP]
    push_cast at h ⊢; linear_combination h
  let midP (x0 : ℤ) : Polynomial ℚ :=
    linP 2 x0 * (C (-4 : ℚ) * X ^ 2 + C ((2 - 4 * (b : ℤ) : ℤ) : ℚ) * X +
      C ((1 - (b : ℤ) + 3 * x0 - (a : ℤ) * x0 - 2 * (b : ℤ) * x0 + 2 * x0 ^ 2 : ℤ) : ℚ))
  have hpos : ∀ k : ℕ, IsEventuallyRatMul (sumI_top a b 0 k 0) scaleI ∧
      IsEventuallyRatMul (sumI_top a b 0 ((k : ℤ) + 1) 0) scaleI := fun k ↦ by
    induction k with
    | zero => exact ⟨isEventuallyRatMul_sumI_ab0 b a, hx1⟩
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega]
      refine ⟨ih.2, isEventuallyRatMul_of_poly_rel3
        (P₀ := linP 2 k * linP 2 (-2 + a + b - k) * linP 2 (1 + k))
        (P₁ := midP k) (P₂ := linP 2 k * linP 2 k * linP 2 (b - k))
        (exists_eval_linP3 (by omega) (by omega) (by omega) _ _ _) (fun n ↦ ?_) ih.2 ih.1⟩
      have h := recIx2_sumI_top (a := a) (b := b) (c := 0) (k : ℤ) 0 n
      rw [show (k : ℤ) + 1 + 1 = (k : ℤ) + 2 by ring]
      simp only [midP, eval_mul, eval_add, eval_pow, eval_C, eval_X, eval_linP]
      push_cast at h ⊢; linear_combination h
  have hneg : ∀ k : ℕ, IsEventuallyRatMul (sumI_top a b 0 (1 - (k : ℤ)) 0) scaleI ∧
      IsEventuallyRatMul (sumI_top a b 0 (-(k : ℤ)) 0) scaleI := fun k ↦ by
    induction k with
    | zero => simpa using ⟨(hpos 0).2, (hpos 0).1⟩
    | succ k ih =>
      rw [show 1 - ((k + 1 : ℕ) : ℤ) = -(k : ℤ) by omega]
      let x0 : ℤ := -((k + 1 : ℕ) : ℤ)
      refine ⟨ih.2, isEventuallyRatMul_of_poly_rel3
        (P₀ := linP 2 x0 * linP 2 x0 * linP 2 (b - x0)) (P₁ := midP x0)
        (P₂ := linP 2 x0 * linP 2 (-2 + a + b - x0) * linP 2 (1 + x0))
        (exists_eval_linP3 (by omega) (by omega) (by omega) _ _ _) (fun n ↦ ?_) ih.2 ih.1⟩
      have h := recIx2_sumI_top (a := a) (b := b) (c := 0) x0 0 n
      rw [show -(k : ℤ) = x0 + 1 by dsimp [x0]; omega,
        show 1 - (k : ℤ) = x0 + 2 by dsimp [x0]; omega]
      simp only [midP, eval_mul, eval_add, eval_pow, eval_C, eval_X, eval_linP]
      dsimp only [x0] at h ⊢
      push_cast at h ⊢; linear_combination h
  intro x
  rcases Int.eq_nat_or_neg x with ⟨k, rfl | rfl⟩
  · exact (hpos k).1
  · exact (hneg k).2

private theorem isEventuallyRatMul_sumI_ab0xy (a b : ℕ) :
    ∀ x y : ℤ, IsEventuallyRatMul (sumI_top a b 0 x y) scaleI := by
  have hy_pos : ∀ (k : ℕ) (x : ℤ), IsEventuallyRatMul (sumI_top a b 0 x k) scaleI := fun k ↦ by
    induction k with
    | zero => exact isEventuallyRatMul_sumI_ab0x0 a b
    | succ k ih =>
      intro x
      refine ((ih x).sub (ih (x - 1))).congr_eventually ⟨0, fun n _ _ ↦ ?_⟩
      have h := recIy_sumI_top a b 0 x ((k : ℤ) + 1) n
      rw [show (k : ℤ) + 1 - 1 = (k : ℤ) by ring] at h
      rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega]
      linear_combination -h
  intro x
  let midPy (y0 : ℤ) : Polynomial ℚ :=
    linP 2 (x - 2) * (C (-4 : ℚ) * X ^ 2 + C (-2 : ℚ) * X +
      C ((1 - (a : ℤ) - x + (a : ℤ) * x + 2 * (y0 + 1) - (a : ℤ) * (y0 + 1) +
        (b : ℤ) * (y0 + 1) - 2 * x * (y0 + 1) + 2 * (y0 + 1) ^ 2 : ℤ) : ℚ))
  have hy_neg : ∀ k : ℕ, IsEventuallyRatMul (sumI_top a b 0 x (1 - (k : ℤ))) scaleI ∧
      IsEventuallyRatMul (sumI_top a b 0 x (-(k : ℤ))) scaleI := fun k ↦ by
    induction k with
    | zero => simpa using ⟨hy_pos 1 x, hy_pos 0 x⟩
    | succ k ih =>
      rw [show 1 - ((k + 1 : ℕ) : ℤ) = -(k : ℤ) by omega]
      let y0 : ℤ := -((k + 1 : ℕ) : ℤ)
      refine ⟨ih.2, isEventuallyRatMul_of_poly_rel3
        (P₀ := linP 2 (x - 2) * linP 2 (a - (y0 + 1)) * linP 2 (y0 + 1)) (P₁ := midPy y0)
        (P₂ := linP 2 (x - 2) * linP 2 (x - (y0 + 1) - 1) * linP 2 (b - x + y0 + 2))
        (exists_eval_linP3 (by omega) (by omega) (by omega) _ _ _) (fun n ↦ ?_) ih.2 ih.1⟩
      have h := recIy2_sumI_top (a := a) (b := b) (c := 0) x y0 n
      rw [show -(k : ℤ) = y0 + 1 by dsimp [y0]; omega,
        show 1 - (k : ℤ) = y0 + 2 by dsimp [y0]; omega]
      simp only [midPy, eval_mul, eval_add, eval_pow, eval_C, eval_X, eval_linP]
      dsimp only [y0] at h ⊢
      push_cast at h ⊢; linear_combination h
  intro y
  rcases Int.eq_nat_or_neg y with ⟨k, rfl | rfl⟩
  · exact hy_pos k x
  · exact (hy_neg k).2

/-- **Proposition 3.5 (`\label{IFshape}`, first part)**: for all $a, b, c \in \mathbb{N}$ and
$x, y \in \mathbb{Z}$, $I_{a,b,c,x,y}(a + 2n; n)$ is an eventual rational multiple of
$\mathrm{scaleI}(n) = (-1)^n (3n+1)! / (n!)^3$. -/
theorem isEventuallyRatMul_sumI_top (a b c : ℕ) (x y : ℤ) :
    IsEventuallyRatMul (sumI_top a b c x y) scaleI := by
  have hc_all : ∀ (c' a' b' : ℕ) (x' y' : ℤ),
      IsEventuallyRatMul (sumI_top a' b' c' x' y') scaleI := by
    intro c'
    induction c' with
    | zero => exact fun a' b' x' y' ↦ isEventuallyRatMul_sumI_ab0xy a' b' x' y'
    | succ c' ih =>
      intro a' b' x' y'
      have hsucc : ∀ m : ℕ,
          IsEventuallyRatMul (sumI_top ((m + 1 : ℕ) : ℤ) b' (c' + 1) x' y') scaleI := fun m ↦ by
        refine isEventuallyRatMul_of_poly_rel3
          (P₀ := linP 2 (c' + 1)) (P₁ := -linP 4 (m + c' + 1)) (P₂ := linP 6 (m + b' + c' + 1))
          (exists_eval_linP1 (by omega) _) (fun n ↦ ?_)
          (ih (m + 1) (b' + 1) x' (y' - 1)) (ih m (b' + 1) x' (y' - 1))
        have h := recIc_sumI_top (a := m) (b := b') (c := c') x' (y' - 1) n
        rw [show y' - 1 + 1 = y' by ring] at h
        simp only [eval_neg, eval_linP]; push_cast at h ⊢; linear_combination h
      rcases a' with _ | m
      · refine isEventuallyRatMul_of_poly_rel3
          (P₀ := linP 6 (b' + (c' + 1)) * linP 2 (b' - x'))
          (P₁ := C (-12 : ℚ) * X ^ 2 +
            C ((-10 - 4 * (b' : ℤ) - 4 * ((c' + 1 : ℕ) : ℤ) + 4 * x' +
              4 * (y' + 1) : ℤ) : ℚ) * X +
            C ((-1 - 2 * (b' : ℤ) - ((c' + 1 : ℕ) : ℤ) -
              (b' : ℤ) * ((c' + 1 : ℕ) : ℤ) + x' + ((c' + 1 : ℕ) : ℤ) * x' +
              (b' : ℤ) * (y' + 1) : ℤ) : ℚ))
          (P₂ := linP 2 1 * linP 2 (2 + (c' + 1) - (y' + 1)))
          (exists_eval_linP2 (by omega) (by omega) _ _) (fun n ↦ ?_) (hsucc 0) (hsucc 1)
        have h := repaired_arec_sumI_top (a := 0) (b := b') (c := c' + 1) x' y' n
        simp only [Nat.cast_zero, zero_add] at h ⊢
        simp only [eval_mul, eval_add, eval_pow, eval_C, eval_X, eval_linP]
        push_cast at h ⊢; linear_combination h
      · exact hsucc m
  exact hc_all c a b x y

private theorem isEventuallyRatMul_sumF_zero :
    IsEventuallyRatMul (sumF_top 0 0 0 0 0) scaleF := by
  let numP : Polynomial ℚ := C 4 * X * (C 6 * X + C 1)
  let q : RatFunc ℚ := -(algebraMap (Polynomial ℚ) (RatFunc ℚ) numP /
    algebraMap (Polynomial ℚ) (RatFunc ℚ) (linP 2 (-1)))
  rw [isEventuallyRatMul_def]
  refine ⟨1, q, fun n hn _ ↦ ?_⟩
  have hden : (linP 2 (-1)).eval (n : ℚ) ≠ 0 := by
    rw [eval_linP]; push_cast
    have : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  have hd : (algebraMap (Polynomial ℚ) (RatFunc ℚ) numP /
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (linP 2 (-1))).denom.eval (n : ℚ) ≠ 0 :=
    denom_div_eval_ne_zero (by simp) (by simpa using hden)
  refine ⟨denom_neg_eval_ne_zero hd, ?_⟩
  dsimp only [q]
  rw [sumF_top_zero_eq hn, ratEval_neg hd, ratEval_div (by simp) (by simp) (by simpa using hden),
    ratEval_algebraMap, ratEval_algebraMap, eval_linP]
  simp only [numP, eval_mul, eval_add, eval_C, eval_X]; ring

private theorem isEventuallyRatMul_sumF_one :
    IsEventuallyRatMul (sumF_top 1 0 0 0 0) scaleF := by
  let q : RatFunc ℚ := algebraMap (Polynomial ℚ) (RatFunc ℚ) (-linP 6 1)
  rw [isEventuallyRatMul_def]
  refine ⟨1, q, fun n hn _ ↦ ⟨by rw [RatFunc.denom_algebraMap]; simp, ?_⟩⟩
  dsimp only [q]
  rw [sumF_top_one_eq hn, ratEval_algebraMap, eval_neg, eval_linP]; ring

private theorem isEventuallyRatMul_sumF_a0 :
    ∀ a : ℕ, IsEventuallyRatMul (sumF_top a 0 0 0 0) scaleF := by
  have hpair : ∀ a : ℕ, IsEventuallyRatMul (sumF_top a 0 0 0 0) scaleF ∧
      IsEventuallyRatMul (sumF_top ((a + 1 : ℕ) : ℤ) 0 0 0 0) scaleF := fun a ↦ by
    induction a with
    | zero => exact ⟨isEventuallyRatMul_sumF_zero, isEventuallyRatMul_sumF_one⟩
    | succ a ih =>
      refine ⟨ih.2, isEventuallyRatMul_of_poly_rel3
        (P₀ := linP 6 (1 + a) * linP 2 (1 + a))
        (P₁ := C (-12 : ℚ) * X ^ 2 + C ((-2 - 12 * (a : ℤ) : ℤ) : ℚ) * X +
          C ((-(a : ℤ) - 2 * (a : ℤ) ^ 2 : ℤ) : ℚ))
        (P₂ := linP 2 a * linP 2 (-1 + a))
        (exists_eval_linP2 (by omega) (by omega) _ _) (fun n ↦ ?_) ih.2 ih.1⟩
      have h := recFa_sumF_top (a := a) (b := 0) (c := 0) 0 0 n
      rw [show ((a + 1 + 1 : ℕ) : ℤ) = (a : ℤ) + 2 by omega,
        show ((a + 1 : ℕ) : ℤ) = (a : ℤ) + 1 by omega]
      simp only [eval_mul, eval_add, eval_pow, eval_C, eval_X, eval_linP]
      push_cast at h ⊢; linear_combination h
  exact fun a ↦ (hpair a).1

private theorem isEventuallyRatMul_sumF_a0c :
    ∀ c a : ℕ, IsEventuallyRatMul (sumF_top a 0 c 0 0) scaleF := by
  intro c
  induction c with
  | zero => exact isEventuallyRatMul_sumF_a0
  | succ c ih =>
    intro a
    refine isEventuallyRatMul_of_poly_rel3
      (P₀ := linP 2 a * linP 2 c * linP 2 c)
      (P₁ := linP 4 (c + 1) * linP 2 a * linP 2 a)
      (P₂ := -(linP 2 a * linP 4 (c + 1) * linP 2 (a + c - 1)))
      (exists_eval_linP3 (by omega) (by omega) (by omega) _ _ _) (fun n ↦ ?_)
      (ih (a + 1)) (ih a)
    have h := recFc_sumF_top (a := a) (b := 0) (c := c) 0 0 n
    rw [show ((c + 1 : ℕ) : ℤ) = (c : ℤ) + 1 by omega,
      show ((a + 1 : ℕ) : ℤ) = (a : ℤ) + 1 by omega]
    simp only [eval_mul, eval_neg, eval_linP]; push_cast at h ⊢; linear_combination -h

private theorem isEventuallyRatMul_sumF_a0c0y (a c : ℕ) :
    ∀ y : ℤ, IsEventuallyRatMul (sumF_top a 0 c 0 y) scaleF := by
  have hy1 : IsEventuallyRatMul (sumF_top a 0 c 0 1) scaleF := by
    let PA := linP 2 a; let PM := linP 4 (a + 1)
    let PS := linP 6 (a + c); let PK := -linP 2 (a + c - 2)
    refine isEventuallyRatMul_of_poly_rel3
      (P₀ := PA * linP 2 (a + c - 2) * linP 2 1) (P₁ := -(PA * PA * PS))
      (P₂ := PA * (-PM * PM + PA * PA + PA * PS + PA * PS + PK * PM))
      (exists_eval_linP3 (by omega) (by omega) (by omega) _ _ _) (fun n ↦ ?_)
      (isEventuallyRatMul_sumF_a0c c (a + 1)) (isEventuallyRatMul_sumF_a0c c a)
    have h := recFy_sumF_top (a := a) (b := 0) (c := c) 0 0 n
    dsimp only at h; simp only [add_zero] at h
    rw [show ((a + 1 : ℕ) : ℤ) = (a : ℤ) + 1 by omega]
    simp only [PA, PM, PS, PK, eval_mul, eval_add, eval_neg, eval_linP]
    push_cast at h ⊢; linear_combination h
  let midQ (y0 : ℤ) : Polynomial ℚ :=
    linP 2 (1 + y0) * (C (-4 : ℚ) * X ^ 2 + C ((2 - 4 * (c : ℤ) : ℤ) : ℚ) * X +
      C ((6 - (a : ℤ) - 3 * (c : ℤ) + 7 * y0 - (a : ℤ) * y0 - 2 * (c : ℤ) * y0 +
        2 * y0 ^ 2 : ℤ) : ℚ))
  have hpos : ∀ k : ℕ, IsEventuallyRatMul (sumF_top a 0 c 0 k) scaleF ∧
      IsEventuallyRatMul (sumF_top a 0 c 0 ((k : ℤ) + 1)) scaleF := fun k ↦ by
    induction k with
    | zero => exact ⟨isEventuallyRatMul_sumF_a0c c a, hy1⟩
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega]
      refine ⟨ih.2, isEventuallyRatMul_of_poly_rel3
        (P₀ := linP 2 (1 + k) * linP 2 (-3 + a + c - k) * linP 2 (2 + k))
        (P₁ := midQ k) (P₂ := linP 2 (1 + k) * linP 2 (-1 + c - k) * linP 2 (1 + k))
        (exists_eval_linP3 (by omega) (by omega) (by omega) _ _ _) (fun n ↦ ?_) ih.2 ih.1⟩
      have h := recFy2_sumF_top (a := a) (b := 0) (c := c) 0 (k : ℤ) n
      rw [show (k : ℤ) + 1 + 1 = (k : ℤ) + 2 by ring]
      simp only [midQ, eval_mul, eval_add, eval_pow, eval_C, eval_X, eval_linP]
      push_cast at h ⊢; linear_combination h
  have hneg : ∀ k : ℕ, IsEventuallyRatMul (sumF_top a 0 c 0 (1 - (k : ℤ))) scaleF ∧
      IsEventuallyRatMul (sumF_top a 0 c 0 (-(k : ℤ))) scaleF := fun k ↦ by
    induction k with
    | zero => simpa using ⟨(hpos 0).2, (hpos 0).1⟩
    | succ k ih =>
      rw [show 1 - ((k + 1 : ℕ) : ℤ) = -(k : ℤ) by omega]
      let y0 : ℤ := -((k + 1 : ℕ) : ℤ)
      refine ⟨ih.2, isEventuallyRatMul_of_poly_rel3
        (P₀ := linP 2 (1 + y0) * linP 2 (-1 + c - y0) * linP 2 (1 + y0)) (P₁ := midQ y0)
        (P₂ := linP 2 (1 + y0) * linP 2 (-3 + a + c - y0) * linP 2 (2 + y0))
        (exists_eval_linP3 (by omega) (by omega) (by omega) _ _ _) (fun n ↦ ?_) ih.2 ih.1⟩
      have h := recFy2_sumF_top (a := a) (b := 0) (c := c) 0 y0 n
      rw [show -(k : ℤ) = y0 + 1 by dsimp [y0]; omega,
        show 1 - (k : ℤ) = y0 + 2 by dsimp [y0]; omega]
      simp only [midQ, eval_mul, eval_add, eval_pow, eval_C, eval_X, eval_linP]
      dsimp only [y0] at h ⊢
      push_cast at h ⊢; linear_combination h
  intro y
  rcases Int.eq_nat_or_neg y with ⟨k, rfl | rfl⟩
  · exact (hpos k).1
  · exact (hneg k).2

private theorem isEventuallyRatMul_sumF_a0cxy (a c : ℕ) :
    ∀ x y : ℤ, IsEventuallyRatMul (sumF_top a 0 c x y) scaleF := by
  have hx_pos : ∀ (k : ℕ) (y : ℤ), IsEventuallyRatMul (sumF_top a 0 c k y) scaleF := fun k ↦ by
    induction k with
    | zero => exact isEventuallyRatMul_sumF_a0c0y a c
    | succ k ih =>
      intro y
      refine ((ih y).sub (ih (y - 1))).congr_eventually ⟨0, fun n _ _ ↦ ?_⟩
      have h := recFx_sumF_top (a := a) (b := 0) (c := c) (k : ℤ) (y - 1) n
      rw [show y - 1 + 1 = y by ring] at h
      rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by omega]
      linear_combination -h
  intro x y
  let midQx (x0 : ℤ) : Polynomial ℚ :=
    linP 2 (y - 1) * (C (-4 : ℚ) * X ^ 2 + C (-2 : ℚ) * X +
      C ((2 - (a : ℤ) + (c : ℤ) + 4 * x0 - (a : ℤ) * x0 + (c : ℤ) * x0 + 2 * x0 ^ 2 -
        3 * y + (a : ℤ) * y - 2 * x0 * y : ℤ) : ℚ))
  have hx_neg : ∀ k : ℕ, IsEventuallyRatMul (sumF_top a 0 c (1 - (k : ℤ)) y) scaleF ∧
      IsEventuallyRatMul (sumF_top a 0 c (-(k : ℤ)) y) scaleF := fun k ↦ by
    induction k with
    | zero => simpa using ⟨hx_pos 1 y, hx_pos 0 y⟩
    | succ k ih =>
      rw [show 1 - ((k + 1 : ℕ) : ℤ) = -(k : ℤ) by omega]
      let x0 : ℤ := -((k + 1 : ℕ) : ℤ)
      refine ⟨ih.2, isEventuallyRatMul_of_poly_rel3
        (P₀ := linP 2 (y - 1) * linP 2 (-1 + a - x0) * linP 2 (1 + x0)) (P₁ := midQx x0)
        (P₂ := linP 2 (y - 1) * linP 2 (1 + c + x0 - y) * linP 2 (-1 - x0 + y))
        (exists_eval_linP3 (by omega) (by omega) (by omega) _ _ _) (fun n ↦ ?_) ih.2 ih.1⟩
      have h := recFx2_sumF_top (a := a) (b := 0) (c := c) x0 y n
      rw [show -(k : ℤ) = x0 + 1 by dsimp [x0]; omega,
        show 1 - (k : ℤ) = x0 + 2 by dsimp [x0]; omega]
      simp only [midQx, eval_mul, eval_add, eval_pow, eval_C, eval_X, eval_linP]
      dsimp only [x0] at h ⊢
      push_cast at h ⊢; linear_combination h
  rcases Int.eq_nat_or_neg x with ⟨k, rfl | rfl⟩
  · exact hx_pos k y
  · exact (hx_neg k).2

/-- **Proposition 3.5 (`\label{IFshape}`, second part)**: for all $a, b, c \in \mathbb{N}$ and
$x, y \in \mathbb{Z}$, $F_{a,b,c,x,y}(a + 2n; n)$ is an eventual rational multiple of
$\mathrm{scaleF}(n) = (-1)^n (2n)!(3n+1)!(4n)! / ((n!)^3 (6n+2)!)$. -/
theorem isEventuallyRatMul_sumF_top (a b c : ℕ) (x y : ℤ) :
    IsEventuallyRatMul (sumF_top a b c x y) scaleF := by
  have hb_all : ∀ (b' a' c' : ℕ) (x' y' : ℤ),
      IsEventuallyRatMul (sumF_top a' b' c' x' y') scaleF := by
    intro b'
    induction b' with
    | zero => exact fun a' c' x' y' ↦ isEventuallyRatMul_sumF_a0cxy a' c' x' y'
    | succ b' ih =>
      intro a' c' x' y'
      have hsucc : ∀ m : ℕ,
          IsEventuallyRatMul (sumF_top ((m + 1 : ℕ) : ℤ) (b' + 1) c' x' y') scaleF := fun m ↦ by
        refine isEventuallyRatMul_of_poly_rel3
          (P₀ := linP 2 (b' + 1)) (P₁ := -linP 4 (m + b' + 1)) (P₂ := linP 2 m)
          (exists_eval_linP1 (by omega) _) (fun n ↦ ?_)
          (ih (m + 1) (c' + 1) (x' - 1) y') (ih m (c' + 1) (x' - 1) y')
        have h := recFb_sumF_top (a := m) (b := b') (c := c') (x' - 1) y' n
        rw [show x' - 1 + 1 = x' by ring] at h
        simp only [eval_neg, eval_linP]; push_cast at h ⊢; linear_combination h
      rcases a' with _ | m
      · refine isEventuallyRatMul_of_poly_rel3
          (P₀ := linP 2 0 * linP 2 (-1 + c' - y'))
          (P₁ := C (-12 : ℚ) * X ^ 2 +
            C ((-2 - 4 * ((b' + 1 : ℕ) : ℤ) - 4 * (c' : ℤ) + 4 * x' + 4 * y' : ℤ) : ℚ) * X +
            C ((-(c' : ℤ) - ((b' + 1 : ℕ) : ℤ) * (c' : ℤ) + (c' : ℤ) * x' + y' +
              ((b' + 1 : ℕ) : ℤ) * y' : ℤ) : ℚ))
          (P₂ := linP 6 (1 + (b' + 1) + c') * linP 2 (1 + (b' + 1) - x'))
          (exists_eval_linP2 (by omega) (by omega) _ _) (fun n ↦ ?_) (hsucc 0) (hsucc 1)
        have h := recFa_sumF_top (a := 0) (b := b' + 1) (c := c') x' y' n
        simp only [Nat.cast_zero, zero_add] at h ⊢
        simp only [eval_mul, eval_add, eval_pow, eval_C, eval_X, eval_linP]
        push_cast at h ⊢; linear_combination h
      · exact hsucc m
  exact hb_all b a c x y

end Papers.arxiv_2607_10449
