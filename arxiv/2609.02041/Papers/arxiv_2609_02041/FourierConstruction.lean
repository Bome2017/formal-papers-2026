module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pitchayut Saengrungkongka, "Sparse $k$-AP
   Covering Sets and the Arithmetic Kakeya Conjecture", arXiv:2609.02041,
   https://arxiv.org/abs/2609.02041. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier-Analytic Construction on Cyclic Groups

This module formalizes the Fourier-analytic construction on $\mathbb{Z}/p\mathbb{Z}$, the
Chinese remainder theorem amplification, and the smoothing step from Section 2 of Pitchayut
Saengrungkongka, *Sparse $k$-AP Covering Sets and the Arithmetic Kakeya Conjecture*
(`arXiv:2609.02041`), proved under standard Lean axioms.

In the Chinese remainder step, rather than appealing to an asymptotic prime number theorem bound,
we construct an explicit strictly increasing sequence of primes above $2^{100k}$ using Bertrand's
postulate; its product satisfies $\log Q = O(n^2) = o(1.001^n)$, yielding the required
amplification directly.

## Main declarations

- `Papers.arxiv_2609_02041.uniformExp`: uniform expectation
  $\mathbb{E}_{x \in \mathbb{Z}/N\mathbb{Z}}[f(x)]$.
- `Papers.arxiv_2609_02041.uniformExp_chineseRemainder`: multiplicativity of `uniformExp` under
  the Chinese remainder isomorphism.
- `Papers.arxiv_2609_02041.lemma_fourier`: existence of $f_p : \mathbb{Z}/p\mathbb{Z} \to (0,2)$
  with expectation $1$ and triple-product expectation $> 1.001$ for primes $p > 100$.
- `Papers.arxiv_2609_02041.lemma_crt`: arbitrarily large $Q$ admitting $f : \mathbb{Z}/Q\mathbb{Z}
  \to (0, Q^{1/(100k)})$ with expectation $1$ and triple-product expectation $> 100^{k^2}\log Q$.
- `Papers.arxiv_2609_02041.lemma_smoothing` and
  `Papers.arxiv_2609_02041.exists_smoothing_of_le`: smoothed weights
  $g : \mathbb{Z}/Q\mathbb{Z} \to (0, Q^{1/(100k)})$ controlling all $(k-1)$-term products
  $\prod_{j=1}^{k-1} g(a - jx)$ with expectation $> 50^{k^2}\log Q$.

## Source correspondence

- `ap_covering_paper.tex`, Section 2:
  , , and .

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_02041

section UniformExp

/-- The uniform expectation $\mathbb{E}_{x \in \mathbb{Z}/N\mathbb{Z}}[f(x)]$ of a real-valued
function `f` on `ZMod N`. -/
noncomputable def uniformExp (N : ℕ) [NeZero N] (f : ZMod N → ℝ) : ℝ :=
  (∑ x : ZMod N, f x) / (N : ℝ)

/-- Definitional unfolding of `uniformExp`. -/
theorem uniformExp_def (N : ℕ) [NeZero N] (f : ZMod N → ℝ) :
    uniformExp N f = (∑ x : ZMod N, f x) / (N : ℝ) := rfl

@[simp]
theorem uniformExp_const (N : ℕ) [NeZero N] (c : ℝ) :
    uniformExp N (fun _ ↦ c) = c := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [uniformExp_def, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    mul_div_cancel_left₀ c hN]

/-- Additivity of the uniform expectation on `ZMod N`. -/
theorem uniformExp_add (N : ℕ) [NeZero N] (f g : ZMod N → ℝ) :
    uniformExp N (fun x ↦ f x + g x) = uniformExp N f + uniformExp N g := by
  simp only [uniformExp_def, Finset.sum_add_distrib, add_div]

/-- Homogeneity of the uniform expectation under left scalar multiplication. -/
theorem uniformExp_const_mul (N : ℕ) [NeZero N] (c : ℝ) (f : ZMod N → ℝ) :
    uniformExp N (fun x ↦ c * f x) = c * uniformExp N f := by
  simp only [uniformExp_def, ← Finset.mul_sum, mul_div_assoc']

/-- Homogeneity of the uniform expectation under division by a constant. -/
theorem uniformExp_div_const (N : ℕ) [NeZero N] (f : ZMod N → ℝ) (c : ℝ) :
    uniformExp N (fun x ↦ f x / c) = uniformExp N f / c := by
  simp only [div_eq_mul_inv, mul_comm _ c⁻¹, uniformExp_const_mul]

/-- Monotonicity of the uniform expectation under pointwise non-strict inequalities. -/
theorem uniformExp_le_of_forall_le {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
    (h : ∀ x, f x ≤ g x) : uniformExp N f ≤ uniformExp N g := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ ↦ h x) hN.le

/-- Monotonicity of the uniform expectation under pointwise strict inequalities. -/
theorem uniformExp_lt_of_forall_lt {N : ℕ} [NeZero N] {f g : ZMod N → ℝ}
    (h : ∀ x, f x < g x) : uniformExp N f < uniformExp N g := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  refine div_lt_div_of_pos_right (Finset.sum_lt_sum (fun x _ ↦ (h x).le) ?_) hN
  exact ⟨0, Finset.mem_univ _, h 0⟩

/-- If `uniformExp N f = c`, then `f` attains a value at least `c` at some point of `ZMod N`. -/
theorem exists_le_of_uniformExp_eq {N : ℕ} [NeZero N] {f : ZMod N → ℝ} {c : ℝ}
    (h : uniformExp N f = c) : ∃ x : ZMod N, c ≤ f x := by
  by_contra hlt
  push Not at hlt
  have : uniformExp N f < uniformExp N (fun _ ↦ c) := uniformExp_lt_of_forall_lt hlt
  rw [h, uniformExp_const] at this
  exact lt_irrefl c this

/-- Multiplicativity of the uniform expectation under the Chinese remainder isomorphism
`ZMod (m * n) ≃+* ZMod m × ZMod n` for coprime `m` and `n`. -/
theorem uniformExp_chineseRemainder {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n)
    (g₁ : ZMod m → ℝ) (g₂ : ZMod n → ℝ) :
    uniformExp (m * n)
        (fun x ↦ g₁ (ZMod.castHom (dvd_mul_right m n) (ZMod m) x) *
          g₂ (ZMod.castHom (dvd_mul_left n m) (ZMod n) x)) =
      uniformExp m g₁ * uniformExp n g₂ := by
  let e := ZMod.chineseRemainder h
  have hsum :
      ∑ x : ZMod (m * n),
        g₁ (ZMod.castHom (dvd_mul_right m n) (ZMod m) x) *
          g₂ (ZMod.castHom (dvd_mul_left n m) (ZMod n) x) =
        (∑ y₁ : ZMod m, g₁ y₁) * (∑ y₂ : ZMod n, g₂ y₂) := by
    have he := Fintype.sum_equiv e.toEquiv
      (fun x ↦ g₁ (ZMod.castHom (dvd_mul_right m n) (ZMod m) x) *
        g₂ (ZMod.castHom (dvd_mul_left n m) (ZMod n) x))
      (fun y ↦ g₁ y.1 * g₂ y.2) (fun x ↦ by
        have h1 : (e.toEquiv x).1 = ZMod.castHom (dvd_mul_right m n) (ZMod m) x := by
          change (ZMod.cast x : ZMod m × ZMod n).1 = ZMod.cast x
          exact Prod.fst_zmod_cast x
        have h2 : (e.toEquiv x).2 = ZMod.castHom (dvd_mul_left n m) (ZMod n) x := by
          change (ZMod.cast x : ZMod m × ZMod n).2 = ZMod.cast x
          exact Prod.snd_zmod_cast x
        rw [h1, h2])
    rw [he, Fintype.sum_prod_type, Finset.sum_mul_sum]
  rw [uniformExp_def, hsum, uniformExp_def, uniformExp_def, Nat.cast_mul, mul_div_mul_comm]

end UniformExp

section FourierLemma

private lemma stdAddChar_add_neg_eq (N : ℕ) [NeZero N] (y : ZMod N) :
    ZMod.stdAddChar y + ZMod.stdAddChar (-y) = ((2 * (ZMod.stdAddChar y).re : ℝ) : ℂ) := by
  have h1 : ZMod.stdAddChar y * ZMod.stdAddChar (-y) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have h2 : ZMod.stdAddChar y * starRingEnd ℂ (ZMod.stdAddChar y) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ZMod.stdAddChar_apply, Circle.norm_coe]
    norm_num
  have hneg : ZMod.stdAddChar (-y) = starRingEnd ℂ (ZMod.stdAddChar y) :=
    mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h1) (h1.trans h2.symm)
  rw [hneg, Complex.add_conj]

private lemma stdAddChar_add_neg_re (N : ℕ) [NeZero N] (y : ZMod N) :
    (ZMod.stdAddChar y + ZMod.stdAddChar (-y)).re = 2 * (ZMod.stdAddChar y).re := by
  rw [stdAddChar_add_neg_eq, Complex.ofReal_re]

private lemma stdAddChar_add_neg_ofReal_re (N : ℕ) [NeZero N] (y : ZMod N) :
    ((ZMod.stdAddChar y + ZMod.stdAddChar (-y)).re : ℂ) =
      ZMod.stdAddChar y + ZMod.stdAddChar (-y) := by
  rw [stdAddChar_add_neg_re, stdAddChar_add_neg_eq]

private lemma stdAddChar_re_bounds (N : ℕ) [NeZero N] (y : ZMod N) :
    -1 ≤ (ZMod.stdAddChar y).re ∧ (ZMod.stdAddChar y).re ≤ 1 := by
  have hnorm : ‖ZMod.stdAddChar y‖ = 1 := by
    rw [ZMod.stdAddChar_apply, Circle.norm_coe]
  have habs : |(ZMod.stdAddChar y).re| ≤ 1 := by
    simpa [hnorm] using Complex.abs_re_le_norm (ZMod.stdAddChar y)
  exact abs_le.mp habs

private lemma intCast_zmod_ne_zero {p : ℕ} {z : ℤ}
    (hz0 : z ≠ 0) (hzp : z.natAbs < p) : (z : ZMod p) ≠ 0 := by
  intro hzero
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hzero
  have hdvd : p ∣ z.natAbs := Int.natCast_dvd.mp hzero
  have hpos : 0 < z.natAbs := Int.natAbs_pos.mpr hz0
  exact absurd (Nat.le_of_dvd hpos hdvd) (not_le_of_gt hzp)

private def fourierCoeff : Fin 5 → ℚ := ![1, 1 / 5, 1 / 5, 1 / 10, 1 / 10]

private def fourierFreq : Fin 5 → ℤ := ![0, 1, -1, 2, -2]

private lemma fourier_triple_bound (i₁ i₂ i₃ : Fin 5) :
    (3 * fourierFreq i₁ + 4 * fourierFreq i₂ + 5 * fourierFreq i₃).natAbs ≤ 24 := by
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;> decide

private def resonantTriples : Finset (Fin 5 × Fin 5 × Fin 5) :=
  {(0, 0, 0), (1, 4, 1), (2, 3, 2), (3, 1, 4), (4, 2, 3)}

private lemma mem_resonantTriples_iff (t : Fin 5 × Fin 5 × Fin 5) :
    3 * fourierFreq t.1 + 4 * fourierFreq t.2.1 + 5 * fourierFreq t.2.2 = 0 ↔
      t ∈ resonantTriples := by
  rcases t with ⟨i₁, i₂, i₃⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;> decide

private lemma fourier_resonant_sum_eq (G : ℤ → ℂ) :
    (∑ t : Fin 5 × Fin 5 × Fin 5,
      if 3 * fourierFreq t.1 + 4 * fourierFreq t.2.1 + 5 * fourierFreq t.2.2 = 0
      then ((fourierCoeff t.1 * fourierCoeff t.2.1 * fourierCoeff t.2.2 : ℚ) : ℂ) *
        G (fourierFreq t.1 + fourierFreq t.2.1 + fourierFreq t.2.2)
      else 0) =
      (126 / 125 : ℂ) * G 0 + (1 / 500 : ℂ) * G 1 + (1 / 500 : ℂ) * G (-1) := by
  rw [← Finset.sum_filter]
  have hfilt : (Finset.univ.filter fun t : Fin 5 × Fin 5 × Fin 5 ↦
      3 * fourierFreq t.1 + 4 * fourierFreq t.2.1 + 5 * fourierFreq t.2.2 = 0) =
      resonantTriples := by
    ext t
    simp [mem_resonantTriples_iff]
  rw [hfilt]
  have h0 : ((0 : Fin 5), (0 : Fin 5), (0 : Fin 5)) ∉
      ({(1, 4, 1), (2, 3, 2), (3, 1, 4), (4, 2, 3)} : Finset (Fin 5 × Fin 5 × Fin 5)) := by
    decide
  have h1 : ((1 : Fin 5), (4 : Fin 5), (1 : Fin 5)) ∉
      ({(2, 3, 2), (3, 1, 4), (4, 2, 3)} : Finset (Fin 5 × Fin 5 × Fin 5)) := by
    decide
  have h2 : ((2 : Fin 5), (3 : Fin 5), (2 : Fin 5)) ∉
      ({(3, 1, 4), (4, 2, 3)} : Finset (Fin 5 × Fin 5 × Fin 5)) := by
    decide
  have h3 : ((3 : Fin 5), (1 : Fin 5), (4 : Fin 5)) ∉
      ({(4, 2, 3)} : Finset (Fin 5 × Fin 5 × Fin 5)) := by
    decide
  simp only [resonantTriples, Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2,
    Finset.sum_insert h3, Finset.sum_singleton]
  simp only [fourierFreq, fourierCoeff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num
  ring

/-- Existence of a positive weight function on `ZMod p` for prime `p > 100` with uniform
expectation `1` and three-term expectation along `(a - 3x, a - 4x, a - 5x)` strictly above
`1001 / 1000`. -/
theorem lemma_fourier {p : ℕ} (hp : p.Prime) (hp100 : 100 < p) :
    ∃ f_p : ZMod p → ℝ,
      have : NeZero p := ⟨hp.ne_zero⟩
      (∀ x : ZMod p, 0 < f_p x ∧ f_p x < 2) ∧
      uniformExp p f_p = 1 ∧
      (∀ a : ZMod p, (1001 / 1000 : ℝ) <
        uniformExp p (fun x ↦ f_p (a - 3 * x) * f_p (a - 4 * x) * f_p (a - 5 * x))) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let ψ : AddChar (ZMod p) ℂ := ZMod.stdAddChar
  let f_p : ZMod p → ℝ := fun x ↦
    1 + (1 / 5 : ℝ) * (ψ x + ψ (-x)).re + (1 / 10 : ℝ) * (ψ (2 * x) + ψ (-(2 * x))).re
  refine ⟨f_p, ?_, ?_, ?_⟩
  · intro x
    have h1 := stdAddChar_re_bounds p x
    have h2 := stdAddChar_re_bounds p (2 * x)
    have hr1 : (ψ x + ψ (-x)).re = 2 * (ψ x).re := stdAddChar_add_neg_re p x
    have hr2 : (ψ (2 * x) + ψ (-(2 * x))).re = 2 * (ψ (2 * x)).re :=
      stdAddChar_add_neg_re p (2 * x)
    dsimp only [f_p]
    constructor <;> linarith
  · have hcoe (x : ZMod p) :
        (f_p x : ℂ) = 1 + (1 / 5 : ℂ) * (ψ x + ψ (-x)) +
          (1 / 10 : ℂ) * (ψ (2 * x) + ψ (-(2 * x))) := by
      have he1 : ((ψ x + ψ (-x)).re : ℂ) = ψ x + ψ (-x) :=
        stdAddChar_add_neg_ofReal_re p x
      have he2 : ((ψ (2 * x) + ψ (-(2 * x))).re : ℂ) = ψ (2 * x) + ψ (-(2 * x)) :=
        stdAddChar_add_neg_ofReal_re p (2 * x)
      dsimp only [f_p]
      push_cast
      rw [he1, he2]
    have hsum_zero (z : ℤ) (hz0 : z ≠ 0) (hzp : z.natAbs < p) :
        ∑ x : ZMod p, ψ ((z : ZMod p) * x) = 0 := by
      have hne : (z : ZMod p) ≠ 0 := intCast_zmod_ne_zero hz0 hzp
      have hs := AddChar.sum_mulShift (z : ZMod p) (ZMod.isPrimitive_stdAddChar p)
      simpa [ψ, mul_comm, hne] using hs
    have h1 : ∑ x : ZMod p, ψ x = 0 := by
      simpa using hsum_zero 1 (by decide) (by omega)
    have hm1 : ∑ x : ZMod p, ψ (-x) = 0 := by
      simpa using hsum_zero (-1) (by decide) (by omega)
    have h2 : ∑ x : ZMod p, ψ (2 * x) = 0 := by
      simpa using hsum_zero 2 (by decide) (by omega)
    have hm2 : ∑ x : ZMod p, ψ (-(2 * x)) = 0 := by
      simpa [neg_mul] using hsum_zero (-2) (by decide) (by omega)
    have hcsum : ∑ x : ZMod p, (f_p x : ℂ) = (p : ℂ) := by
      simp only [hcoe, Finset.sum_add_distrib, ← Finset.mul_sum, h1, hm1, h2, hm2,
        add_zero, mul_zero, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    have hrsum : ∑ x : ZMod p, f_p x = (p : ℝ) := by
      have hre := congrArg Complex.re hcsum
      simpa [Complex.re_sum] using hre
    rw [uniformExp_def, hrsum, div_self (Nat.cast_ne_zero.mpr hp.ne_zero)]
  · intro a
    have hfourier (y : ZMod p) :
        (f_p y : ℂ) =
          ∑ i : Fin 5, ((fourierCoeff i : ℚ) : ℂ) * ψ ((fourierFreq i : ZMod p) * y) := by
      have he1 : ((ψ y + ψ (-y)).re : ℂ) = ψ y + ψ (-y) :=
        stdAddChar_add_neg_ofReal_re p y
      have he2 : ((ψ (2 * y) + ψ (-(2 * y))).re : ℂ) = ψ (2 * y) + ψ (-(2 * y)) :=
        stdAddChar_add_neg_ofReal_re p (2 * y)
      rw [Fin.sum_univ_five]
      dsimp only [fourierCoeff, fourierFreq, f_p]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      push_cast
      rw [he1, he2]
      have hneg2 : (-2 : ZMod p) * y = -(2 * y) := by ring
      have hneg1 : (-1 : ZMod p) * y = -y := by ring
      have hzero : (0 : ZMod p) * y = 0 := by ring
      have hone : (1 : ZMod p) * y = y := by ring
      rw [hzero, hone, hneg1, hneg2, ψ.map_zero_eq_one]
      ring
    have hexpand (x : ZMod p) :
        ((f_p (a - 3 * x) * f_p (a - 4 * x) * f_p (a - 5 * x) : ℝ) : ℂ) =
          ∑ t : Fin 5 × Fin 5 × Fin 5,
            ((fourierCoeff t.1 * fourierCoeff t.2.1 * fourierCoeff t.2.2 : ℚ) : ℂ) *
              (ψ (((fourierFreq t.1 + fourierFreq t.2.1 + fourierFreq t.2.2 : ℤ) : ZMod p) * a) *
                ψ (x * (-((3 * fourierFreq t.1 + 4 * fourierFreq t.2.1 +
                  5 * fourierFreq t.2.2 : ℤ) : ZMod p)))) := by
      push_cast
      rw [hfourier (a - 3 * x), hfourier (a - 4 * x), hfourier (a - 5 * x)]
      rw [Finset.sum_mul, Finset.sum_mul]
      simp_rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
        Finset.sum_congr rfl fun i₃ _ ↦ ?_
      have harg :
          (fourierFreq i₁ : ZMod p) * (a - 3 * x) +
              (fourierFreq i₂ : ZMod p) * (a - 4 * x) +
              (fourierFreq i₃ : ZMod p) * (a - 5 * x) =
            ((fourierFreq i₁ + fourierFreq i₂ + fourierFreq i₃ : ℤ) : ZMod p) * a +
              x * (-((3 * fourierFreq i₁ + 4 * fourierFreq i₂ +
                5 * fourierFreq i₃ : ℤ) : ZMod p)) := by
        push_cast
        ring
      have hψmul :
          ψ ((fourierFreq i₁ : ZMod p) * (a - 3 * x)) *
              ψ ((fourierFreq i₂ : ZMod p) * (a - 4 * x)) *
              ψ ((fourierFreq i₃ : ZMod p) * (a - 5 * x)) =
            ψ (((fourierFreq i₁ + fourierFreq i₂ + fourierFreq i₃ : ℤ) : ZMod p) * a) *
              ψ (x * (-((3 * fourierFreq i₁ + 4 * fourierFreq i₂ +
                5 * fourierFreq i₃ : ℤ) : ZMod p))) := by
        rw [← ψ.map_add_eq_mul, ← ψ.map_add_eq_mul, ← ψ.map_add_eq_mul, harg]
      calc
        ((fourierCoeff i₁ : ℂ) *
            (ψ ((fourierFreq i₁ : ZMod p) * (a - 3 * x)) *
              ((fourierCoeff i₂ : ℂ) * ψ ((fourierFreq i₂ : ZMod p) * (a - 4 * x)) *
                ((fourierCoeff i₃ : ℂ) * ψ ((fourierFreq i₃ : ZMod p) * (a - 5 * x))))))
            = ((fourierCoeff i₁ : ℂ) * (fourierCoeff i₂ : ℂ) * (fourierCoeff i₃ : ℂ)) *
                (ψ ((fourierFreq i₁ : ZMod p) * (a - 3 * x)) *
                  ψ ((fourierFreq i₂ : ZMod p) * (a - 4 * x)) *
                  ψ ((fourierFreq i₃ : ZMod p) * (a - 5 * x))) := by ring
        _ = ((fourierCoeff i₁ : ℂ) * (fourierCoeff i₂ : ℂ) * (fourierCoeff i₃ : ℂ)) *
              (ψ (((fourierFreq i₁ + fourierFreq i₂ + fourierFreq i₃ : ℤ) : ZMod p) * a) *
                ψ (x * (-((3 * fourierFreq i₁ + 4 * fourierFreq i₂ +
                  5 * fourierFreq i₃ : ℤ) : ZMod p)))) := by rw [hψmul]
        _ = ((fourierCoeff i₁ : ℂ) * ((fourierCoeff i₂ : ℂ) * ((fourierCoeff i₃ : ℂ) *
              (ψ (((fourierFreq i₁ + fourierFreq i₂ + fourierFreq i₃ : ℤ) : ZMod p) * a) *
                ψ (x * (-((3 * fourierFreq i₁ + 4 * fourierFreq i₂ +
                  5 * fourierFreq i₃ : ℤ) : ZMod p))))))) := by ring
        _ = _ := by
              push_cast
              rfl
    have hcsum :
        ∑ x : ZMod p, ((f_p (a - 3 * x) * f_p (a - 4 * x) * f_p (a - 5 * x) : ℝ) : ℂ) =
          (p : ℂ) * ((126 / 125 : ℂ) + (1 / 500 : ℂ) * (ψ a + ψ (-a))) := by
      simp_rw [hexpand]
      rw [Finset.sum_comm]
      have hinner (t : Fin 5 × Fin 5 × Fin 5) :
          ∑ x : ZMod p,
            ((fourierCoeff t.1 * fourierCoeff t.2.1 * fourierCoeff t.2.2 : ℚ) : ℂ) *
              (ψ (((fourierFreq t.1 + fourierFreq t.2.1 + fourierFreq t.2.2 : ℤ) : ZMod p) * a) *
                ψ (x * (-((3 * fourierFreq t.1 + 4 * fourierFreq t.2.1 +
                  5 * fourierFreq t.2.2 : ℤ) : ZMod p)))) =
          (p : ℂ) *
            (if 3 * fourierFreq t.1 + 4 * fourierFreq t.2.1 + 5 * fourierFreq t.2.2 = 0
            then ((fourierCoeff t.1 * fourierCoeff t.2.1 * fourierCoeff t.2.2 : ℚ) : ℂ) *
              ψ (((fourierFreq t.1 + fourierFreq t.2.1 + fourierFreq t.2.2 : ℤ) : ZMod p) * a)
            else 0) := by
        simp_rw [← Finset.mul_sum]
        have hs := AddChar.sum_mulShift
          (-((3 * fourierFreq t.1 + 4 * fourierFreq t.2.1 + 5 * fourierFreq t.2.2 : ℤ) : ZMod p))
          (ZMod.isPrimitive_stdAddChar p)
        change ∑ x : ZMod p, ψ (x * _) = _ at hs
        rw [hs, ZMod.card]
        have hiff :
            (-((3 * fourierFreq t.1 + 4 * fourierFreq t.2.1 +
              5 * fourierFreq t.2.2 : ℤ) : ZMod p) = 0) ↔
              3 * fourierFreq t.1 + 4 * fourierFreq t.2.1 + 5 * fourierFreq t.2.2 = 0 := by
          constructor
          · intro hz
            by_contra hne
            have hle := fourier_triple_bound t.1 t.2.1 t.2.2
            have hlt : (3 * fourierFreq t.1 + 4 * fourierFreq t.2.1 +
                5 * fourierFreq t.2.2).natAbs < p := by omega
            have hnz := intCast_zmod_ne_zero hne hlt
            exact hnz (neg_eq_zero.mp hz)
          · intro hz
            simp [hz]
        by_cases h0 : 3 * fourierFreq t.1 + 4 * fourierFreq t.2.1 + 5 * fourierFreq t.2.2 = 0
        · have hz := hiff.mpr h0
          rw [ite_eq_left_iff.mpr (fun hne ↦ absurd hz hne),
            ite_eq_left_iff.mpr (fun hne ↦ absurd h0 hne)]
          ring
        · have hnz : (-((3 * fourierFreq t.1 + 4 * fourierFreq t.2.1 +
              5 * fourierFreq t.2.2 : ℤ) : ZMod p)) ≠ 0 := mt hiff.mp h0
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnz),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
          simp
      simp_rw [hinner, ← Finset.mul_sum]
      rw [fourier_resonant_sum_eq (fun s : ℤ ↦ ψ ((s : ZMod p) * a))]
      have hG0 : ψ (((0 : ℤ) : ZMod p) * a) = 1 := by simp [ψ.map_zero_eq_one]
      have hG1 : ψ (((1 : ℤ) : ZMod p) * a) = ψ a := by simp
      have hGm1 : ψ (((-1 : ℤ) : ZMod p) * a) = ψ (-a) := by simp
      rw [hG0, hG1, hGm1]
      ring
    have hrsum :
        ∑ x : ZMod p, f_p (a - 3 * x) * f_p (a - 4 * x) * f_p (a - 5 * x) =
          (p : ℝ) * (126 / 125 + (1 / 500 : ℝ) * (ψ a + ψ (-a)).re) := by
      have hre := congrArg Complex.re hcsum
      simpa [Complex.re_sum, stdAddChar_add_neg_eq] using hre
    rw [uniformExp_def, hrsum, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero),
      stdAddChar_add_neg_re]
    have hre := (stdAddChar_re_bounds p a).1
    linarith

end FourierLemma

section CRTLemma

private noncomputable def nextPrime (n : ℕ) (hn : n ≠ 0) :
    { p : ℕ // Nat.Prime p ∧ n < p ∧ p ≤ 2 * n } :=
  ⟨(Nat.exists_prime_lt_and_le_two_mul n hn).choose,
    (Nat.exists_prime_lt_and_le_two_mul n hn).choose_spec⟩

private noncomputable def primeChainAux (k : ℕ) :
    ℕ → { p : ℕ // Nat.Prime p ∧ 2 ^ (100 * k) < p }
  | 0 =>
      let r := nextPrime (2 ^ (100 * k)) (by positivity)
      ⟨r.1, r.2.1, r.2.2.1⟩
  | n + 1 =>
      let prev := primeChainAux k n
      let r := nextPrime prev.1 prev.2.1.ne_zero
      ⟨r.1, r.2.1, prev.2.2.trans r.2.2.1⟩

private noncomputable def primeChain (k n : ℕ) : ℕ :=
  (primeChainAux k n).1

private lemma primeChain_prime (k n : ℕ) : Nat.Prime (primeChain k n) :=
  (primeChainAux k n).2.1

private lemma two_pow_lt_primeChain (k n : ℕ) : 2 ^ (100 * k) < primeChain k n :=
  (primeChainAux k n).2.2

private lemma primeChain_lt_succ (k n : ℕ) : primeChain k n < primeChain k (n + 1) := by
  dsimp only [primeChain, primeChainAux]
  exact (nextPrime (primeChainAux k n).1 (primeChainAux k n).2.1.ne_zero).2.2.1

private lemma primeChain_strictMono (k : ℕ) : StrictMono (primeChain k) :=
  strictMono_nat_of_lt_succ (primeChain_lt_succ k)

private lemma primeChain_le_two_pow (k n : ℕ) :
    primeChain k n ≤ 2 ^ (n + 1 + 100 * k) := by
  induction n with
  | zero =>
      have h0 : primeChain k 0 ≤ 2 * 2 ^ (100 * k) :=
        (nextPrime (2 ^ (100 * k)) (by positivity)).2.2.2
      calc
        primeChain k 0 ≤ 2 * 2 ^ (100 * k) := h0
        _ = 2 ^ (0 + 1 + 100 * k) := by ring
  | succ n ih =>
      have hs : primeChain k (n + 1) ≤ 2 * primeChain k n := by
        dsimp only [primeChain, primeChainAux]
        exact (nextPrime (primeChainAux k n).1 (primeChainAux k n).2.1.ne_zero).2.2.2
      calc
        primeChain k (n + 1) ≤ 2 * primeChain k n := hs
        _ ≤ 2 * 2 ^ (n + 1 + 100 * k) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (n + 1 + 1 + 100 * k) := by ring

private noncomputable def qProd (q : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => qProd q n * q n

private lemma qProd_pos {q : ℕ → ℕ} (hq : ∀ i, 0 < q i) (n : ℕ) : 0 < qProd q n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih => exact Nat.mul_pos ih (hq n)

private lemma qProd_coprime {q : ℕ → ℕ} (hp : ∀ i, Nat.Prime (q i))
    (hs : StrictMono q) (n : ℕ) : (qProd q n).Coprime (q n) := by
  suffices h : ∀ m ≤ n, (qProd q m).Coprime (q n) from h n le_rfl
  intro m hm
  induction m with
  | zero => simp [qProd]
  | succ m ih =>
      have hmn : m < n := hm
      have hqm_lt : q m < q n := hs hmn
      have hndvd : ¬ q n ∣ q m := by
        intro hdvd
        exact absurd (Nat.le_of_dvd (hp m).pos hdvd) (not_le_of_gt hqm_lt)
      have hcop_m : (q m).Coprime (q n) := (hp n).coprime_iff_not_dvd.mpr hndvd |>.symm
      exact (ih (Nat.le_of_lt hmn)).mul_left hcop_m

private lemma two_pow_le_qProd (k n : ℕ) : 2 ^ n ≤ qProd (primeChain k) n := by
  induction n with
  | zero => simp [qProd]
  | succ n ih =>
      have h2 : 2 ≤ primeChain k n := (primeChain_prime k n).two_le
      calc
        2 ^ (n + 1) = 2 ^ n * 2 := by ring
        _ ≤ qProd (primeChain k) n * primeChain k n := Nat.mul_le_mul ih h2

private lemma qProd_le_two_pow (k n : ℕ) :
    qProd (primeChain k) n ≤ 2 ^ (n * (n + 100 * k)) := by
  suffices h : ∀ m ≤ n, qProd (primeChain k) m ≤ 2 ^ (m * (n + 100 * k)) from h n le_rfl
  intro m hm
  induction m with
  | zero => simp [qProd]
  | succ m ih =>
      have hpm : primeChain k m ≤ 2 ^ (n + 100 * k) :=
        (primeChain_le_two_pow k m).trans (Nat.pow_le_pow_right (by positivity) (by omega))
      calc
        qProd (primeChain k) (m + 1)
            = qProd (primeChain k) m * primeChain k m := rfl
        _ ≤ 2 ^ (m * (n + 100 * k)) * 2 ^ (n + 100 * k) :=
            Nat.mul_le_mul (ih (Nat.le_of_lt hm)) hpm
        _ = 2 ^ ((m + 1) * (n + 100 * k)) := by
            rw [← pow_add, add_mul, one_mul]

private noncomputable def fProd (q : ℕ → ℕ) (f : ∀ i, ZMod (q i) → ℝ) :
    ∀ n, ZMod (qProd q n) → ℝ
  | 0, _ => 1
  | n + 1, x => fProd q f n (ZMod.cast x) * f n (ZMod.cast x)

private lemma uniformExp_qProd_succ {q : ℕ → ℕ}
    (hp : ∀ i, Nat.Prime (q i)) (hs : StrictMono q) (n : ℕ)
    [NeZero (qProd q n)] [NeZero (q n)] [NeZero (qProd q (n + 1))]
    (g₁ : ZMod (qProd q n) → ℝ) (g₂ : ZMod (q n) → ℝ) :
    uniformExp (qProd q (n + 1)) (fun x ↦ g₁ (ZMod.cast x) * g₂ (ZMod.cast x)) =
      uniformExp (qProd q n) g₁ * uniformExp (q n) g₂ :=
  uniformExp_chineseRemainder (qProd_coprime hp hs n) g₁ g₂

private lemma fProd_bounds {q : ℕ → ℕ} {f : ∀ i, ZMod (q i) → ℝ} {r : ℝ}
    (hq : ∀ i, 0 < q i) (hf : ∀ i y, 0 < f i y ∧ f i y < (q i : ℝ) ^ r) :
    ∀ n x, 0 < fProd q f n x ∧
      (if n = 0 then fProd q f n x ≤ (qProd q n : ℝ) ^ r
       else fProd q f n x < (qProd q n : ℝ) ^ r) := by
  intro n
  induction n with
  | zero =>
      intro x
      simp [fProd, qProd]
  | succ n ih =>
      intro x
      have hqpos : 0 < qProd q n := qProd_pos hq n
      have ih₁ := ih (ZMod.cast x)
      have h2 := hf n (ZMod.cast x)
      refine ⟨mul_pos ih₁.1 h2.1, ?_⟩
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hpow : ((qProd q n : ℝ) ^ r) * ((q n : ℝ) ^ r) = (qProd q (n + 1) : ℝ) ^ r := by
        rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), qProd, Nat.cast_mul]
      rw [← hpow]
      by_cases hn : n = 0
      · have hle1 : fProd q f n (ZMod.cast x) ≤ (qProd q n : ℝ) ^ r := by
          simpa [hn] using ih₁.2
        have hm1 : fProd q f n (ZMod.cast x) * f n (ZMod.cast x) ≤
            (qProd q n : ℝ) ^ r * f n (ZMod.cast x) :=
          mul_le_mul_of_nonneg_right hle1 h2.1.le
        have hm2 : (qProd q n : ℝ) ^ r * f n (ZMod.cast x) <
            (qProd q n : ℝ) ^ r * (q n : ℝ) ^ r :=
          mul_lt_mul_of_pos_left h2.2 (by positivity)
        exact hm1.trans_lt hm2
      · have hlt1 : fProd q f n (ZMod.cast x) < (qProd q n : ℝ) ^ r := by
          simpa [hn] using ih₁.2
        exact mul_lt_mul' hlt1.le h2.2 h2.1.le (by positivity)

private lemma fProd_uniformExp {q : ℕ → ℕ} (hq : ∀ i, 0 < q i)
    (hp : ∀ i, Nat.Prime (q i)) (hs : StrictMono q) {f : ∀ i, ZMod (q i) → ℝ}
    (hf : ∀ i, have : NeZero (q i) := ⟨(hq i).ne'⟩; uniformExp (q i) (f i) = 1) :
    ∀ n, have : NeZero (qProd q n) := ⟨(qProd_pos hq n).ne'⟩
      uniformExp (qProd q n) (fProd q f n) = 1 := by
  intro n
  dsimp only
  induction n with
  | zero =>
      have : NeZero (qProd q 0) := ⟨(qProd_pos hq 0).ne'⟩
      exact uniformExp_const 1 1
  | succ n ih =>
      have : NeZero (qProd q n) := ⟨(qProd_pos hq n).ne'⟩
      have : NeZero (q n) := ⟨(hq n).ne'⟩
      have : NeZero (qProd q (n + 1)) := ⟨(qProd_pos hq (n + 1)).ne'⟩
      have hfun : fProd q f (n + 1) = fun x ↦ fProd q f n (ZMod.cast x) * f n (ZMod.cast x) :=
        rfl
      rw [hfun, uniformExp_qProd_succ hp hs n, ih, hf n, mul_one]

private lemma fProd_triple_uniformExp {q : ℕ → ℕ} (hq : ∀ i, 0 < q i)
    (hp : ∀ i, Nat.Prime (q i)) (hs : StrictMono q) {f : ∀ i, ZMod (q i) → ℝ}
    (hf : ∀ i a, have : NeZero (q i) := ⟨(hq i).ne'⟩
      (1001 / 1000 : ℝ) < uniformExp (q i) (fun x ↦ f i (a - 3 * x) * f i (a - 4 * x) *
        f i (a - 5 * x))) :
    ∀ n a, have : NeZero (qProd q n) := ⟨(qProd_pos hq n).ne'⟩
      (1001 / 1000 : ℝ) ^ n ≤
        uniformExp (qProd q n) (fun x ↦ fProd q f n (a - 3 * x) * fProd q f n (a - 4 * x) *
          fProd q f n (a - 5 * x)) := by
  intro n
  induction n with
  | zero =>
      intro a
      dsimp only
      have : NeZero (qProd q 0) := ⟨(qProd_pos hq 0).ne'⟩
      change (1001 / 1000 : ℝ) ^ 0 ≤ uniformExp 1 (fun _ ↦ 1 * 1 * 1)
      simp
  | succ n ih =>
      intro a
      dsimp only
      have : NeZero (qProd q n) := ⟨(qProd_pos hq n).ne'⟩
      have : NeZero (q n) := ⟨(hq n).ne'⟩
      have : NeZero (qProd q (n + 1)) := ⟨(qProd_pos hq (n + 1)).ne'⟩
      let π₁ : ZMod (qProd q (n + 1)) →+* ZMod (qProd q n) :=
        ZMod.castHom ⟨q n, rfl⟩ (ZMod (qProd q n))
      let π₂ : ZMod (qProd q (n + 1)) →+* ZMod (q n) :=
        ZMod.castHom ⟨qProd q n, mul_comm _ _⟩ (ZMod (q n))
      have hcast₁ (y : ZMod (qProd q (n + 1))) : (ZMod.cast y : ZMod (qProd q n)) = π₁ y := rfl
      have hcast₂ (y : ZMod (qProd q (n + 1))) : (ZMod.cast y : ZMod (q n)) = π₂ y := rfl
      have hfun (x : ZMod (qProd q (n + 1))) :
          fProd q f (n + 1) (a - 3 * x) * fProd q f (n + 1) (a - 4 * x) *
              fProd q f (n + 1) (a - 5 * x) =
            (fProd q f n (ZMod.cast a - 3 * ZMod.cast x) *
              fProd q f n (ZMod.cast a - 4 * ZMod.cast x) *
              fProd q f n (ZMod.cast a - 5 * ZMod.cast x)) *
            (f n (ZMod.cast a - 3 * ZMod.cast x) *
              f n (ZMod.cast a - 4 * ZMod.cast x) *
              f n (ZMod.cast a - 5 * ZMod.cast x)) := by
        dsimp only [fProd]
        simp only [hcast₁, hcast₂]
        have hπ₁ (c : ℕ) :
            π₁ (a - (c : ZMod (qProd q (n + 1))) * x) = π₁ a - (c : ZMod (qProd q n)) * π₁ x := by
          rw [map_sub, map_mul, map_natCast]
        have hπ₂ (c : ℕ) :
            π₂ (a - (c : ZMod (qProd q (n + 1))) * x) = π₂ a - (c : ZMod (q n)) * π₂ x := by
          rw [map_sub, map_mul, map_natCast]
        have h31 : π₁ (a - 3 * x) = π₁ a - 3 * π₁ x := by simpa using hπ₁ 3
        have h41 : π₁ (a - 4 * x) = π₁ a - 4 * π₁ x := by simpa using hπ₁ 4
        have h51 : π₁ (a - 5 * x) = π₁ a - 5 * π₁ x := by simpa using hπ₁ 5
        have h32 : π₂ (a - 3 * x) = π₂ a - 3 * π₂ x := by simpa using hπ₂ 3
        have h42 : π₂ (a - 4 * x) = π₂ a - 4 * π₂ x := by simpa using hπ₂ 4
        have h52 : π₂ (a - 5 * x) = π₂ a - 5 * π₂ x := by simpa using hπ₂ 5
        rw [h31, h41, h51, h32, h42, h52]
        ring
      simp_rw [hfun]
      rw [uniformExp_qProd_succ hp hs n
        (fun y ↦ fProd q f n (ZMod.cast a - 3 * y) * fProd q f n (ZMod.cast a - 4 * y) *
          fProd q f n (ZMod.cast a - 5 * y))
        (fun z ↦ f n (ZMod.cast a - 3 * z) * f n (ZMod.cast a - 4 * z) *
          f n (ZMod.cast a - 5 * z))]
      have h1 := ih (ZMod.cast a)
      have h2 := hf n (ZMod.cast a)
      have hpow : (1001 / 1000 : ℝ) ^ (n + 1) = (1001 / 1000 : ℝ) ^ n * (1001 / 1000 : ℝ) := by
        ring
      rw [hpow]
      exact mul_le_mul h1 h2.le (by positivity) ((by positivity : (0 : ℝ) ≤ _).trans h1)

/-- For every `k ≥ 6`, there exist arbitrarily large positive integers `Q` admitting a weight
function `f : ZMod Q → ℝ` with `0 < f x < Q ^ (1 / (100 * k))`, uniform expectation `1`, and
three-term expectation along `(a - 3x, a - 4x, a - 5x)` strictly exceeding `100 ^ (k ^ 2) * log Q`.
-/
theorem lemma_crt {k : ℕ} (hk : 6 ≤ k) :
    ∀ M : ℕ, ∃ (Q : ℕ) (hQ : 0 < Q), M ≤ Q ∧ ∃ f : ZMod Q → ℝ,
      have : NeZero Q := ⟨hQ.ne'⟩
      (∀ x : ZMod Q, 0 < f x ∧ f x < (Q : ℝ) ^ (1 / (100 * k : ℝ))) ∧
      uniformExp Q f = 1 ∧
      (∀ a : ZMod Q, (100 : ℝ) ^ (k ^ 2) * Real.log (Q : ℝ) <
        uniformExp Q (fun x ↦ f (a - 3 * x) * f (a - 4 * x) * f (a - 5 * x))) := by
  intro M
  let q := primeChain k
  have hqp : ∀ i, Nat.Prime (q i) := primeChain_prime k
  have hqpos : ∀ i, 0 < q i := fun i ↦ (hqp i).pos
  have hqs : StrictMono q := primeChain_strictMono k
  have hq100 (i : ℕ) : 100 < q i := by
    have hk10 : 10 ≤ 100 * k := by omega
    have hpow : 100 < 2 ^ (100 * k) := by
      have h10 : 1024 ≤ 2 ^ (100 * k) := by
        simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk10
      omega
    exact hpow.trans (two_pow_lt_primeChain k i)
  let f : ∀ i, ZMod (q i) → ℝ := fun i ↦ (lemma_fourier (hqp i) (hq100 i)).choose
  have hf_spec (i : ℕ) := (lemma_fourier (hqp i) (hq100 i)).choose_spec
  have hfr : ∀ i y, 0 < f i y ∧ f i y < (q i : ℝ) ^ (1 / (100 * k : ℝ)) := by
    intro i y
    have hy := (hf_spec i).1 y
    refine ⟨hy.1, ?_⟩
    have hr : (0 : ℝ) < 1 / (100 * k : ℝ) := by positivity
    have hq_gt : (2 : ℝ) ^ (100 * k : ℝ) < (q i : ℝ) := by
      have hnat : 2 ^ (100 * k) < q i := two_pow_lt_primeChain k i
      have hreal : ((2 ^ (100 * k) : ℕ) : ℝ) < (q i : ℝ) := Nat.cast_lt.mpr hnat
      simpa [← Real.rpow_natCast] using hreal
    have h2lt : (2 : ℝ) < (q i : ℝ) ^ (1 / (100 * k : ℝ)) := by
      have hpow := Real.rpow_lt_rpow (by positivity) hq_gt hr
      have hk0 : (100 * k : ℝ) ≠ 0 := by positivity
      rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hk0, Real.rpow_one] at hpow
    exact hy.2.trans h2lt
  have htend : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 / (1001 / 1000 : ℝ) ^ n)
      Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num)
  let C : ℝ := (100 : ℝ) ^ (k ^ 2) * ((1 + 100 * (k : ℝ)) * Real.log 2) + 1
  have hCpos : 0 < C := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hevent : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ 2 / (1001 / 1000 : ℝ) ^ n < 1 / C :=
    htend.eventually (gt_mem_nhds (by positivity))
  rw [Filter.eventually_atTop] at hevent
  obtain ⟨N₀, hN₀⟩ := hevent
  let n : ℕ := max (max M 1) N₀
  have hnM : M ≤ n := (le_max_left M 1).trans (le_max_left _ _)
  have hn1 : 1 ≤ n := (le_max_right M 1).trans (le_max_left _ _)
  have hnN0 : N₀ ≤ n := le_max_right (max M 1) N₀
  have hQpos : 0 < qProd q n := qProd_pos hqpos n
  have : NeZero (qProd q n) := ⟨hQpos.ne'⟩
  refine ⟨qProd q n, hQpos, ?_, fProd q f n, ?_, ?_, ?_⟩
  · have hMn : M ≤ 2 ^ n := hnM.trans (Nat.lt_two_pow_self.le)
    exact hMn.trans (two_pow_le_qProd k n)
  · intro x
    have hb := fProd_bounds hqpos hfr n x
    have hn0 : n ≠ 0 := by omega
    refine ⟨hb.1, ?_⟩
    simpa [hn0] using hb.2
  · exact fProd_uniformExp hqpos hqp hqs (fun i ↦ (hf_spec i).2.1) n
  · intro a
    have htri := fProd_triple_uniformExp hqpos hqp hqs (fun i a' ↦ (hf_spec i).2.2 a') n a
    have hlog_le : Real.log (qProd q n : ℝ) ≤
        ((n : ℝ) ^ 2 + 100 * (k : ℝ) * (n : ℝ)) * Real.log 2 := by
      have hqle : (qProd q n : ℝ) ≤ (2 : ℝ) ^ (n * (n + 100 * k)) := by
        have := Nat.cast_le (α := ℝ).mpr (qProd_le_two_pow k n)
        simpa using this
      have hlog := Real.log_le_log (Nat.cast_pos.mpr hQpos) hqle
      rw [Real.log_pow] at hlog
      push_cast at hlog
      linarith
    have hquad : (n : ℝ) ^ 2 + 100 * (k : ℝ) * (n : ℝ) ≤ (1 + 100 * (k : ℝ)) * (n : ℝ) ^ 2 := by
      have hn_le : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        nlinarith
      nlinarith
    have hlog2_pos : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    have hbound1 : (100 : ℝ) ^ (k ^ 2) * Real.log (qProd q n : ℝ) ≤ C * (n : ℝ) ^ 2 := by
      have h1 : Real.log (qProd q n : ℝ) ≤ ((1 + 100 * (k : ℝ)) * Real.log 2) * (n : ℝ) ^ 2 := by
        calc
          Real.log (qProd q n : ℝ)
              ≤ ((n : ℝ) ^ 2 + 100 * (k : ℝ) * (n : ℝ)) * Real.log 2 := hlog_le
          _ ≤ ((1 + 100 * (k : ℝ)) * (n : ℝ) ^ 2) * Real.log 2 :=
              mul_le_mul_of_nonneg_right hquad hlog2_pos
          _ = ((1 + 100 * (k : ℝ)) * Real.log 2) * (n : ℝ) ^ 2 := by ring
      have h2 : (100 : ℝ) ^ (k ^ 2) * Real.log (qProd q n : ℝ) ≤
          ((100 : ℝ) ^ (k ^ 2) * ((1 + 100 * (k : ℝ)) * Real.log 2)) * (n : ℝ) ^ 2 := by
        calc
          (100 : ℝ) ^ (k ^ 2) * Real.log (qProd q n : ℝ)
              ≤ (100 : ℝ) ^ (k ^ 2) * (((1 + 100 * (k : ℝ)) * Real.log 2) * (n : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = ((100 : ℝ) ^ (k ^ 2) * ((1 + 100 * (k : ℝ)) * Real.log 2)) * (n : ℝ) ^ 2 := by ring
      have h3 : ((100 : ℝ) ^ (k ^ 2) * ((1 + 100 * (k : ℝ)) * Real.log 2)) * (n : ℝ) ^ 2 ≤
          C * (n : ℝ) ^ 2 := by
        dsimp only [C]
        nlinarith [sq_nonneg (n : ℝ)]
      exact h2.trans h3
    have hbound2 : C * (n : ℝ) ^ 2 < (1001 / 1000 : ℝ) ^ n := by
      have hdiv := hN₀ n hnN0
      have hpow_pos : (0 : ℝ) < (1001 / 1000 : ℝ) ^ n := by positivity
      rw [div_lt_iff₀ hpow_pos] at hdiv
      have hdiv2 : C * (n : ℝ) ^ 2 < C * ((1 / C) * (1001 / 1000 : ℝ) ^ n) :=
        mul_lt_mul_of_pos_left hdiv hCpos
      have hsimp : C * ((1 / C) * (1001 / 1000 : ℝ) ^ n) = (1001 / 1000 : ℝ) ^ n := by
        field_simp [hCpos.ne']
      exact hdiv2.trans_eq hsimp
    exact (hbound1.trans_lt hbound2).trans_le htri

end CRTLemma

section SmoothingLemma

/-- Smoothing `g x := (1 + f x) / 2` turns a CRT weight `f : ZMod Q → ℝ` into a weight
controlling all `(k - 1)`-fold arithmetic progression products `∏ j ∈ Ico 1 k, g (a - j * x)`
with expectation strictly exceeding `50 ^ (k ^ 2) * log Q`. -/
theorem lemma_smoothing {k Q : ℕ} (hk : 6 ≤ k) (hQ : 0 < Q) {f : ZMod Q → ℝ}
    (h : have : NeZero Q := ⟨hQ.ne'⟩
      (∀ x : ZMod Q, 0 < f x ∧ f x < (Q : ℝ) ^ (1 / (100 * k : ℝ))) ∧
      uniformExp Q f = 1 ∧
      (∀ a : ZMod Q, (100 : ℝ) ^ (k ^ 2) * Real.log (Q : ℝ) <
        uniformExp Q (fun x ↦ f (a - 3 * x) * f (a - 4 * x) * f (a - 5 * x)))) :
    2 ≤ Q ∧ ∃ g : ZMod Q → ℝ,
      have : NeZero Q := ⟨hQ.ne'⟩
      (∀ x : ZMod Q, 0 < g x ∧ g x < (Q : ℝ) ^ (1 / (100 * k : ℝ))) ∧
      uniformExp Q g = 1 ∧
      (∀ a : ZMod Q, (50 : ℝ) ^ (k ^ 2) * Real.log (Q : ℝ) <
        uniformExp Q (fun x ↦ ∏ j ∈ Finset.Ico 1 k, g (a - (j : ZMod Q) * x))) := by
  have : NeZero Q := ⟨hQ.ne'⟩
  rcases h with ⟨ha, hb, hc⟩
  obtain ⟨x₀, hx₀⟩ := exists_le_of_uniformExp_eq hb
  have hrpow_gt : (1 : ℝ) < (Q : ℝ) ^ (1 / (100 * k : ℝ)) := hx₀.trans_lt (ha x₀).2
  have hQ2 : 2 ≤ Q := by
    by_contra hlt
    have hQ1 : Q = 1 := by omega
    simp [hQ1] at hrpow_gt
  refine ⟨hQ2, fun x ↦ (1 + f x) / 2, ?_, ?_, ?_⟩
  · intro x
    have hx := ha x
    constructor <;> linarith
  · have hadd : (fun x ↦ (1 + f x) / 2) = fun x ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * f x := by
      ext x
      ring
    rw [hadd, uniformExp_add, uniformExp_const, uniformExp_const_mul, hb]
    ring
  · intro a
    let g : ZMod Q → ℝ := fun x ↦ (1 + f x) / 2
    let S : Finset ℕ := {3, 4, 5}
    have hSsub : S ⊆ Finset.Ico 1 k := by
      intro j hj
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hj
      simp only [Finset.mem_Ico]
      omega
    have hpoint (x : ZMod Q) :
        (1 / (2 : ℝ) ^ (k - 1)) * (f (a - 3 * x) * f (a - 4 * x) * f (a - 5 * x)) ≤
          ∏ j ∈ Finset.Ico 1 k, g (a - (j : ZMod Q) * x) := by
      have hsplit : ∏ j ∈ Finset.Ico 1 k, g (a - (j : ZMod Q) * x) =
          (∏ j ∈ S, g (a - (j : ZMod Q) * x)) *
            ∏ j ∈ Finset.Ico 1 k \ S, g (a - (j : ZMod Q) * x) := by
        rw [← Finset.prod_sdiff hSsub, mul_comm]
      have hS_prod :
          (1 / 2 : ℝ) ^ 3 * (f (a - 3 * x) * f (a - 4 * x) * f (a - 5 * x)) ≤
            ∏ j ∈ S, g (a - (j : ZMod Q) * x) := by
        have h34 : (3 : ℕ) ∉ ({4, 5} : Finset ℕ) := by decide
        have h45 : (4 : ℕ) ∉ ({5} : Finset ℕ) := by decide
        simp only [S, Finset.prod_insert h34, Finset.prod_insert h45, Finset.prod_singleton]
        have hg3 : f (a - 3 * x) / 2 ≤ g (a - (3 : ZMod Q) * x) := by
          dsimp only [g]; linarith
        have hg4 : f (a - 4 * x) / 2 ≤ g (a - (4 : ZMod Q) * x) := by
          dsimp only [g]; linarith
        have hg5 : f (a - 5 * x) / 2 ≤ g (a - (5 : ZMod Q) * x) := by
          dsimp only [g]; linarith
        have hf3 : 0 ≤ f (a - 3 * x) / 2 := by linarith [(ha (a - 3 * x)).1]
        have hf4 : 0 ≤ f (a - 4 * x) / 2 := by linarith [(ha (a - 4 * x)).1]
        have hf5 : 0 ≤ f (a - 5 * x) / 2 := by linarith [(ha (a - 5 * x)).1]
        have hmul := mul_le_mul (mul_le_mul hg3 hg4 hf4 (hf3.trans hg3)) hg5 hf5
          (mul_nonneg (hf3.trans hg3) (hf4.trans hg4))
        calc
          (1 / 2 : ℝ) ^ 3 * (f (a - 3 * x) * f (a - 4 * x) * f (a - 5 * x))
              = (f (a - 3 * x) / 2) * (f (a - 4 * x) / 2) * (f (a - 5 * x) / 2) := by ring
          _ ≤ g (a - (3 : ZMod Q) * x) * g (a - (4 : ZMod Q) * x) *
                g (a - (5 : ZMod Q) * x) := hmul
          _ = g (a - (3 : ZMod Q) * x) * (g (a - (4 : ZMod Q) * x) *
                g (a - (5 : ZMod Q) * x)) := mul_assoc _ _ _
      have hrest_prod :
          (1 / 2 : ℝ) ^ (k - 1 - 3) ≤ ∏ j ∈ Finset.Ico 1 k \ S, g (a - (j : ZMod Q) * x) := by
        have hcard : (Finset.Ico 1 k \ S).card = k - 1 - 3 := by
          rw [Finset.card_sdiff_of_subset hSsub, Nat.card_Ico]
          have hScard : S.card = 3 := by decide
          rw [hScard]
        have hle_prod : ∏ _j ∈ Finset.Ico 1 k \ S, (1 / 2 : ℝ) ≤
            ∏ j ∈ Finset.Ico 1 k \ S, g (a - (j : ZMod Q) * x) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun j _ ↦ ?_
          dsimp only [g]
          linarith [(ha (a - (j : ZMod Q) * x)).1]
        simpa [Finset.prod_const, hcard] using hle_prod
      have hS_nonneg : 0 ≤ (1 / 2 : ℝ) ^ 3 * (f (a - 3 * x) * f (a - 4 * x) * f (a - 5 * x)) :=
        mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (ha (a - 3 * x)).1.le
          (ha (a - 4 * x)).1.le) (ha (a - 5 * x)).1.le)
      have hprod := mul_le_mul hS_prod hrest_prod (by positivity) (hS_nonneg.trans hS_prod)
      rw [← hsplit] at hprod
      have hpow :
          (1 / 2 : ℝ) ^ 3 * (f (a - 3 * x) * f (a - 4 * x) * f (a - 5 * x)) *
              (1 / 2 : ℝ) ^ (k - 1 - 3) =
            (1 / (2 : ℝ) ^ (k - 1)) * (f (a - 3 * x) * f (a - 4 * x) * f (a - 5 * x)) := by
        have hsub : 3 + (k - 1 - 3) = k - 1 := by omega
        calc
          (1 / 2 : ℝ) ^ 3 * (f (a - 3 * x) * f (a - 4 * x) * f (a - 5 * x)) *
              (1 / 2 : ℝ) ^ (k - 1 - 3)
              = ((1 / 2 : ℝ) ^ 3 * (1 / 2 : ℝ) ^ (k - 1 - 3)) *
                  (f (a - 3 * x) * f (a - 4 * x) * f (a - 5 * x)) := by ring
          _ = (1 / 2 : ℝ) ^ (3 + (k - 1 - 3)) *
                (f (a - 3 * x) * f (a - 4 * x) * f (a - 5 * x)) := by rw [← pow_add]
          _ = (1 / (2 : ℝ) ^ (k - 1)) * (f (a - 3 * x) * f (a - 4 * x) * f (a - 5 * x)) := by
                rw [hsub, one_div, inv_pow, one_div]
      exact hpow ▸ hprod
    have hexp := uniformExp_le_of_forall_le hpoint
    rw [uniformExp_const_mul] at hexp
    have hcoeff : (50 : ℝ) ^ (k ^ 2) ≤ (1 / (2 : ℝ) ^ (k - 1)) * (100 : ℝ) ^ (k ^ 2) := by
      have hk_le : k - 1 ≤ k ^ 2 := by
        have hkk : k ≤ k * k := Nat.le_mul_self k
        simpa [sq] using Nat.sub_le_of_le_add (hkk.trans (Nat.le_add_right _ 1))
      have h2_le : (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ (k ^ 2) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide) hk_le
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
      rw [one_div, inv_mul_eq_div, le_div_iff₀ h2pos]
      calc
        (50 : ℝ) ^ (k ^ 2) * (2 : ℝ) ^ (k - 1)
            ≤ (50 : ℝ) ^ (k ^ 2) * (2 : ℝ) ^ (k ^ 2) :=
            mul_le_mul_of_nonneg_left h2_le (by positivity)
        _ = (100 : ℝ) ^ (k ^ 2) := by
            rw [← mul_pow]
            norm_num
    have hlog_pos : 0 < Real.log (Q : ℝ) := by
      refine Real.log_pos ?_
      exact_mod_cast (by omega : 1 < Q)
    have h50 : (50 : ℝ) ^ (k ^ 2) * Real.log (Q : ℝ) ≤
        (1 / (2 : ℝ) ^ (k - 1)) * ((100 : ℝ) ^ (k ^ 2) * Real.log (Q : ℝ)) := by
      calc
        (50 : ℝ) ^ (k ^ 2) * Real.log (Q : ℝ)
            ≤ ((1 / (2 : ℝ) ^ (k - 1)) * (100 : ℝ) ^ (k ^ 2)) * Real.log (Q : ℝ) :=
            mul_le_mul_of_nonneg_right hcoeff hlog_pos.le
        _ = (1 / (2 : ℝ) ^ (k - 1)) * ((100 : ℝ) ^ (k ^ 2) * Real.log (Q : ℝ)) := by ring
    have hstrict :
        (1 / (2 : ℝ) ^ (k - 1)) * ((100 : ℝ) ^ (k ^ 2) * Real.log (Q : ℝ)) <
          (1 / (2 : ℝ) ^ (k - 1)) *
            uniformExp Q (fun x ↦ f (a - 3 * x) * f (a - 4 * x) * f (a - 5 * x)) :=
      mul_lt_mul_of_pos_left (hc a) (by positivity)
    exact (h50.trans_lt hstrict).trans_le hexp

/-- Combined form of the Chinese remainder and smoothing steps: for every `k ≥ 6` and `M : ℕ`,
there exist `Q ≥ max M 2` and a weight `g : ZMod Q → ℝ` with `0 < g x < Q ^ (1 / (100 * k))`,
uniform expectation `1`, and `(k - 1)`-fold progression expectation `> 50 ^ (k ^ 2) * log Q`. -/
theorem exists_smoothing_of_le {k : ℕ} (hk : 6 ≤ k) (M : ℕ) :
    ∃ (Q : ℕ) (hQ : 2 ≤ Q), M ≤ Q ∧ ∃ g : ZMod Q → ℝ,
      have : NeZero Q := ⟨by omega⟩
      (∀ x : ZMod Q, 0 < g x ∧ g x < (Q : ℝ) ^ (1 / (100 * k : ℝ))) ∧
      uniformExp Q g = 1 ∧
      (∀ a : ZMod Q, (50 : ℝ) ^ (k ^ 2) * Real.log (Q : ℝ) <
        uniformExp Q (fun x ↦ ∏ j ∈ Finset.Ico 1 k, g (a - (j : ZMod Q) * x))) := by
  obtain ⟨Q, hQpos, hMQ, f, hf⟩ := lemma_crt hk M
  obtain ⟨hQ2, g, hg⟩ := lemma_smoothing hk hQpos hf
  have : NeZero Q := ⟨hQpos.ne'⟩
  exact ⟨Q, hQ2, hMQ, g, hg⟩

end SmoothingLemma

end Papers.arxiv_2609_02041
