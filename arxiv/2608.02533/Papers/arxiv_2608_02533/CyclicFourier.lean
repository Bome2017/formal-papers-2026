module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chirag Pabbaraju, "Optimal Unambiguous DNFs
   and Alon-Saks-Seymour", arXiv:2608.02533, https://arxiv.org/abs/2608.02533. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2608_02533.PolynomialAnalysis
public import Papers.arxiv_2608_02533.UnambiguousDNF

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cyclic Gadget, Characterizing Matrix, and Spectral Independent-Set Bound

Formalization of Sections 4.1–4.3 and the spectral conclusion of Section 4.4 (`lifting.tex:42-327,
589-616`) of Chirag Pabbaraju, *Optimal Unambiguous DNFs and Alon-Saks-Seymour*
(`arXiv:2608.02533`).

## Main definitions

* `bit3ToZMod8`: canonical equivalence between `{0,1}³` and `ZMod 8`.
* `cyclicGadgetZMod`, `cyclicGadget`: the 3-bit cyclic gadget `g(x, y) = 0 ↔ y - x ∈ {-1, 0, 1}`.
* `liftedPabbarajuZMod`, `liftedPabbaraju`: the lifted communication problem `h = f ∘ g^{n²}`.
* `specRho`: the spectral decay constant `ρ = 2/3 + √2 / 6 < 1`.

## Main results

* `lemma_eig_to_independent_set` (`lemma:eig-to-independent-set`): spectral independent-set bound
  `|S| ≤ (ε / (1 + ε)) N ≤ ε N`.
* `rayleigh_ge_of_eigenbasis`: variational Rayleigh bound from an orthogonal complex eigenbasis.
* `indepSet_liftedPabbarajuZMod_le`: every `0`-monochromatic diagonal set (independent set in `G_M`)
  has size at most `ρ^(n² / 5000) * 8^(n²)` for `n ≥ 88`.
-/

public section

open Finset Cslib Cslib.QueryComplexity

namespace Papers.arxiv_2608_02533

/-! ### Cyclic gadget on `ZMod 8` and `{0,1}³` (`lifting.tex:42-60`) -/

section CyclicGadget

/-- Canonical equivalence between 3-bit strings `{0,1}³` and `ZMod 8` via binary expansion. -/
@[expose] def bit3ToZMod8 : BitString 3 ≃ ZMod 8 where
  toFun b :=
    ((if b 0 then 1 else 0) + (if b 1 then 2 else 0) + (if b 2 then 4 else 0) : ZMod 8)
  invFun z i :=
    match i with
    | ⟨0, _⟩ => z.val % 2 == 1
    | ⟨1, _⟩ => (z.val / 2) % 2 == 1
    | ⟨2, _⟩ => (z.val / 4) % 2 == 1
  left_inv := by
    intro b
    funext i
    fin_cases i
    · change _ = b 0
      cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;>
        · simp only [h0, h1, h2, ↓reduceIte]; decide
    · change _ = b 1
      cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;>
        · simp only [h0, h1, h2, ↓reduceIte]; decide
    · change _ = b 2
      cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;>
        · simp only [h0, h1, h2, ↓reduceIte]; decide
  right_inv := by
    intro z
    fin_cases z <;> rfl

/-- The cyclic gadget on `ZMod 8`: `g(a, b) = false ↔ b - a ∈ {-1, 0, 1} mod 8`. -/
@[expose] def cyclicGadgetZMod (a b : ZMod 8) : Bool :=
  decide (b - a ≠ 0 ∧ b - a ≠ 1 ∧ b - a ≠ 7)

/-- The 3-bit cyclic gadget `g : {0,1}³ × {0,1}³ → {0,1}` (`lifting.tex:45-53`). -/
@[expose] def cyclicGadget (x y : BitString 3) : Bool :=
  cyclicGadgetZMod (bit3ToZMod8 x) (bit3ToZMod8 y)

/-- Symmetry of the cyclic gadget on `ZMod 8`. -/
theorem cyclicGadgetZMod_symm (a b : ZMod 8) : cyclicGadgetZMod a b = cyclicGadgetZMod b a := by
  fin_cases a <;> fin_cases b <;> decide

/-- Irreflexivity of the cyclic gadget on `ZMod 8`: `g(a, a) = false`. -/
@[simp] theorem cyclicGadgetZMod_self (a : ZMod 8) : cyclicGadgetZMod a a = false := by
  fin_cases a <;> decide

/-- Symmetry of the 3-bit cyclic gadget. -/
theorem cyclicGadget_symm (x y : BitString 3) : cyclicGadget x y = cyclicGadget y x :=
  cyclicGadgetZMod_symm _ _

/-- Irreflexivity of the 3-bit cyclic gadget. -/
@[simp] theorem cyclicGadget_self (x : BitString 3) : cyclicGadget x x = false :=
  cyclicGadgetZMod_self _

/-- Explicit `AND` restriction of `cyclicGadgetZMod`: `(7, 1) ↦ true` and other pairs in
`{0, 7} × {0, 1}` map to `false`. -/
theorem cyclicGadgetZMod_and (a b : Bool) :
    cyclicGadgetZMod (if a then (7 : ZMod 8) else 0) (if b then (1 : ZMod 8) else 0) =
      (a && b) := by
  cases a <;> cases b <;> decide

/-- Domain `(ZMod 8)^(n²)` for the lifted communication problem `h`. -/
abbrev ZModDomain (n : ℕ) : Type := Fin (n * n) → ZMod 8

/-- Cardinality of `ZModDomain n` is `2^(3 * n²)`. -/
theorem card_zmodDomain (n : ℕ) : Fintype.card (ZModDomain n) = 2 ^ (3 * (n * n)) := by
  have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
  simp only [ZModDomain, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, h8, ← pow_mul]

/-- Equivalence between `BitString (3 * m)` and `Fin m → BitString 3`. -/
@[expose] def bitStringThreeEquiv (m : ℕ) : BitString (3 * m) ≃ (Fin m → BitString 3) where
  toFun z u j := z (finProdFinEquiv (j, u))
  invFun f p :=
    let q := finProdFinEquiv.symm p
    f q.2 q.1
  left_inv z := by
    funext p
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv f := by
    funext u j
    simp only [Equiv.symm_apply_apply]

/-- Equivalence between `Fin m → BitString 3` and `Fin m → ZMod 8`. -/
@[expose] def liftDomainEquiv (m : ℕ) : (Fin m → BitString 3) ≃ (Fin m → ZMod 8) :=
  Equiv.piCongrRight fun _ => bit3ToZMod8

/-- The lifted communication problem `h = f ∘ g^{n²}` on `(ZMod 8)^(n²) × (ZMod 8)^(n²)`. -/
noncomputable def liftedPabbarajuZMod (n : ℕ) (hn : 2 ≤ n) (x y : ZModDomain n) : Bool :=
  pabbarajuFun n hn fun u => cyclicGadgetZMod (x u) (y u)

/-- The lifted communication problem `h = f ∘ g^{n²}` on `{0,1}^{3n²} × {0,1}^{3n²}`. -/
noncomputable def liftedPabbaraju (n : ℕ) (hn : 2 ≤ n) (x y : BitString (3 * (n * n))) : Bool :=
  liftFun (pabbarajuFun n hn) cyclicGadget
    (bitStringThreeEquiv (n * n) x) (bitStringThreeEquiv (n * n) y)

/-- `liftedPabbarajuZMod` is symmetric. -/
theorem liftedPabbarajuZMod_symm {n : ℕ} (hn : 2 ≤ n) (x y : ZModDomain n) :
    liftedPabbarajuZMod n hn x y = liftedPabbarajuZMod n hn y x := by
  simp only [liftedPabbarajuZMod]
  congr 1
  funext u
  exact cyclicGadgetZMod_symm (x u) (y u)

/-- `liftedPabbarajuZMod` vanishes on the diagonal: `h(x, x) = false`. -/
theorem liftedPabbarajuZMod_self {n : ℕ} (hn : 2 ≤ n) (x : ZModDomain n) :
    liftedPabbarajuZMod n hn x x = false := by
  simp only [liftedPabbarajuZMod, cyclicGadgetZMod_self]
  exact pabbarajuFun_zero hn

/-- Relation between `liftedPabbaraju` and `liftedPabbarajuZMod`. -/
theorem liftedPabbaraju_eq_zmod {n : ℕ} (hn : 2 ≤ n) (x y : BitString (3 * (n * n))) :
    liftedPabbaraju n hn x y =
      liftedPabbarajuZMod n hn
        (liftDomainEquiv (n * n) (bitStringThreeEquiv (n * n) x))
        (liftDomainEquiv (n * n) (bitStringThreeEquiv (n * n) y)) := by
  rw [liftedPabbaraju, liftedPabbarajuZMod, liftFun_apply]
  rfl

/-- Unfolding lemma for `liftedPabbarajuZMod`. -/
theorem liftedPabbarajuZMod_apply {n : ℕ} (hn : 2 ≤ n) (x y : ZModDomain n) :
    liftedPabbarajuZMod n hn x y = pabbarajuFun n hn (fun u => cyclicGadgetZMod (x u) (y u)) := by
  rfl

/-- Unfolding lemma for `liftedPabbaraju`. -/
theorem liftedPabbaraju_apply {n : ℕ} (hn : 2 ≤ n) (x y : BitString (3 * (n * n))) :
    liftedPabbaraju n hn x y =
      liftFun (pabbarajuFun n hn) cyclicGadget
        (bitStringThreeEquiv (n * n) x) (bitStringThreeEquiv (n * n) y) := by
  rfl

end CyclicGadget

/-! ### 1D Fourier spectrum on `ZMod 8` (`lifting.tex:66-106, 222-257, 310-327`) -/

section FourierZMod8

/-- Primitive 8th root of unity `ω = (1 + i) / √2` in `ℂ`. -/
private noncomputable def ω8 : ℂ := ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩

private theorem ω8_sq : ω8 ^ 2 = Complex.I := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [sq, ω8, Complex.mul_re, Complex.I_re]
    ring
  · simp only [sq, ω8, Complex.mul_im, Complex.I_im]
    linarith

private theorem ω8_pow_four : ω8 ^ 4 = -1 := by
  calc ω8 ^ 4 = (ω8 ^ 2) ^ 2 := by ring
    _ = Complex.I ^ 2 := by rw [ω8_sq]
    _ = -1 := Complex.I_sq

private theorem ω8_pow_eight : ω8 ^ 8 = 1 := by
  calc ω8 ^ 8 = (ω8 ^ 4) ^ 2 := by ring
    _ = (-1) ^ 2 := by rw [ω8_pow_four]
    _ = 1 := by ring

private theorem ω8_pow_mod (k : ℕ) : ω8 ^ k = ω8 ^ (k % 8) := by
  conv_lhs => rw [← Nat.div_add_mod k 8]
  rw [pow_add, pow_mul, ω8_pow_eight, one_pow, one_mul]

private theorem star_ω8 : star ω8 = ω8 ^ 7 := by
  have h7 : ω8 ^ 7 = -Complex.I * ω8 := by
    calc ω8 ^ 7 = ω8 ^ 4 * ω8 ^ 2 * ω8 := by ring
      _ = (-1) * Complex.I * ω8 := by rw [ω8_pow_four, ω8_sq]
      _ = -Complex.I * ω8 := by ring
  rw [h7]
  apply Complex.ext
  · simp [ω8]
  · simp [ω8]

/-- Explicit real part `cos(2π r / 8) = Re(ω8^r)` for `r ∈ ZMod 8`. -/
private noncomputable def cos8 (r : ZMod 8) : ℝ :=
  (ω8 ^ r.val).re

private theorem cos8_val :
    cos8 0 = 1 ∧ cos8 1 = Real.sqrt 2 / 2 ∧ cos8 2 = 0 ∧ cos8 3 = -(Real.sqrt 2 / 2) ∧
    cos8 4 = -1 ∧ cos8 5 = -(Real.sqrt 2 / 2) ∧ cos8 6 = 0 ∧ cos8 7 = Real.sqrt 2 / 2 := by
  have h3 : ω8 ^ 3 = Complex.I * ω8 := by rw [show ω8 ^ 3 = ω8 ^ 2 * ω8 by ring, ω8_sq]
  have h5 : ω8 ^ 5 = -ω8 := by rw [show ω8 ^ 5 = ω8 ^ 4 * ω8 by ring, ω8_pow_four]; ring
  have h6 : ω8 ^ 6 = -Complex.I := by
    rw [show ω8 ^ 6 = ω8 ^ 4 * ω8 ^ 2 by ring, ω8_pow_four, ω8_sq]; ring
  have h7 : ω8 ^ 7 = -Complex.I * ω8 := by
    rw [show ω8 ^ 7 = ω8 ^ 4 * ω8 ^ 2 * ω8 by ring, ω8_pow_four, ω8_sq]; ring
  have v0 : (0 : ZMod 8).val = 0 := by decide
  have v1 : (1 : ZMod 8).val = 1 := by decide
  have v2 : (2 : ZMod 8).val = 2 := by decide
  have v3 : (3 : ZMod 8).val = 3 := by decide
  have v4 : (4 : ZMod 8).val = 4 := by decide
  have v5 : (5 : ZMod 8).val = 5 := by decide
  have v6 : (6 : ZMod 8).val = 6 := by decide
  have v7 : (7 : ZMod 8).val = 7 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [cos8, v0]
  · simp [cos8, v1, ω8]
  · rw [cos8, v2, ω8_sq]; simp
  · rw [cos8, v3, h3]; simp [ω8]
  · rw [cos8, v4, ω8_pow_four]; simp
  · rw [cos8, v5, h5]; simp [ω8]
  · rw [cos8, v6, h6]; simp
  · rw [cos8, v7, h7]; simp [ω8]

private theorem cos8_bounds (r : ZMod 8) : -1 ≤ cos8 r ∧ cos8 r ≤ 1 := by
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hlt : Real.sqrt 2 < 2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := cos8_val
  fin_cases r
  · change -1 ≤ cos8 0 ∧ cos8 0 ≤ 1; constructor <;> linarith
  · change -1 ≤ cos8 1 ∧ cos8 1 ≤ 1; constructor <;> linarith
  · change -1 ≤ cos8 2 ∧ cos8 2 ≤ 1; constructor <;> linarith
  · change -1 ≤ cos8 3 ∧ cos8 3 ≤ 1; constructor <;> linarith
  · change -1 ≤ cos8 4 ∧ cos8 4 ≤ 1; constructor <;> linarith
  · change -1 ≤ cos8 5 ∧ cos8 5 ≤ 1; constructor <;> linarith
  · change -1 ≤ cos8 6 ∧ cos8 6 ≤ 1; constructor <;> linarith
  · change -1 ≤ cos8 7 ∧ cos8 7 ≤ 1; constructor <;> linarith

/-- Fourier character `χ_r(a) = ω8^(r · a)` on `ZMod 8`. -/
private noncomputable def char8 (r a : ZMod 8) : ℂ :=
  ω8 ^ (r.val * a.val)

private theorem char8_comm (r a : ZMod 8) : char8 r a = char8 a r := by
  simp only [char8, mul_comm]

private theorem char8_zero_left (a : ZMod 8) : char8 0 a = 1 := by
  simp [char8]

private theorem char8_one_right (r : ZMod 8) : char8 r 1 = ω8 ^ r.val := by
  have v1 : (1 : ZMod 8).val = 1 := by decide
  simp [char8, v1]

private theorem char8_add_right (r a b : ZMod 8) :
    char8 r (a + b) = char8 r a * char8 r b := by
  simp only [char8, ← pow_add]
  rw [ω8_pow_mod, ω8_pow_mod (r.val * a.val + r.val * b.val)]
  congr 1
  rw [ZMod.val_add, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_add]

private theorem star_char8 (r a : ZMod 8) : star (char8 r a) = char8 r (-a) := by
  simp only [char8, star_pow, star_ω8, ← pow_mul]
  rw [ω8_pow_mod, ω8_pow_mod (r.val * (-a).val)]
  congr 1
  have hcast : ((7 * (r.val * a.val) : ℕ) : ZMod 8) = ((r.val * (-a).val : ℕ) : ZMod 8) := by
    push_cast
    simp only [ZMod.natCast_zmod_val]
    have h7 : (7 : ZMod 8) = -1 := by decide
    rw [h7]
    ring
  exact (ZMod.natCast_eq_natCast_iff' _ _ 8).mp hcast

private theorem ω8_pow_ne_one {r : ZMod 8} (hr : r ≠ 0) : ω8 ^ r.val ≠ 1 := by
  intro heq
  have hre := congrArg Complex.re heq
  simp only [Complex.one_re] at hre
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsq : Real.sqrt 2 < 2 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have ⟨_, h1, h2, h3, h4, h5, h6, h7⟩ := cos8_val
  fin_cases r
  · exact hr rfl
  · change cos8 1 = 1 at hre; linarith
  · change cos8 2 = 1 at hre; linarith
  · change cos8 3 = 1 at hre; linarith
  · change cos8 4 = 1 at hre; linarith
  · change cos8 5 = 1 at hre; linarith
  · change cos8 6 = 1 at hre; linarith
  · change cos8 7 = 1 at hre; linarith

private theorem sum_char8 (r : ZMod 8) :
    ∑ a : ZMod 8, char8 r a = if r = 0 then (8 : ℂ) else 0 := by
  by_cases hr : r = 0
  · subst hr
    simp [char8_zero_left]
  · simp only [hr, ↓reduceIte]
    have hshift : ∑ a : ZMod 8, char8 r (a + 1) = ∑ a : ZMod 8, char8 r a :=
      Fintype.sum_equiv (Equiv.addRight (1 : ZMod 8)) _ _ fun _ => rfl
    have hmul : ∑ a : ZMod 8, char8 r (a + 1) = char8 r 1 * ∑ a : ZMod 8, char8 r a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [char8_add_right, mul_comm]
    have hne : char8 r 1 - 1 ≠ 0 := by
      rw [sub_ne_zero, char8_one_right]
      exact ω8_pow_ne_one hr
    have hzero : (char8 r 1 - 1) * ∑ a : ZMod 8, char8 r a = 0 := by
      calc (char8 r 1 - 1) * ∑ a : ZMod 8, char8 r a
          = char8 r 1 * (∑ a : ZMod 8, char8 r a) - ∑ a : ZMod 8, char8 r a := by ring
        _ = (∑ a : ZMod 8, char8 r (a + 1)) - ∑ a : ZMod 8, char8 r a := by rw [← hmul]
        _ = 0 := by rw [hshift, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left hne

private theorem char8_one_add_seven (r : ZMod 8) :
    char8 r 1 + char8 r 7 = ((2 * cos8 r : ℝ) : ℂ) := by
  have h1 : char8 r 1 = ω8 ^ r.val := char8_one_right r
  have h7 : char8 r 7 = star (ω8 ^ r.val) := by
    have : (7 : ZMod 8) = -(1 : ZMod 8) := by decide
    rw [this, ← star_char8, h1]
  rw [h1, h7, Complex.star_def, Complex.add_conj]
  simp [cos8]

/-- Circulant matrix `W₀ = I₈ + (1/4) C₈` on `ZMod 8` (`lifting.tex:72`). -/
@[expose] noncomputable def W0 (a b : ZMod 8) : ℝ :=
  if b - a = 0 then 1 else if b - a = 1 ∨ b - a = 7 then 1 / 4 else 0

/-- Circulant matrix `W₁ = J₈ - I₈ - C₈` on `ZMod 8` (`lifting.tex:79`). -/
@[expose] noncomputable def W1 (a b : ZMod 8) : ℝ :=
  if cyclicGadgetZMod a b then 1 else 0

private theorem W0_nonneg (a b : ZMod 8) : 0 ≤ W0 a b := by
  simp only [W0]; split_ifs <;> norm_num

private theorem W1_nonneg (a b : ZMod 8) : 0 ≤ W1 a b := by
  simp only [W1]; split_ifs <;> norm_num

private theorem W0_symm (a b : ZMod 8) : W0 a b = W0 b a := by
  have h0 : b - a = 0 ↔ a - b = 0 := by
    constructor <;> intro h <;> rw [sub_eq_zero] at h ⊢ <;> exact h.symm
  have h17 : (b - a = 1 ∨ b - a = 7) ↔ (a - b = 1 ∨ a - b = 7) := by
    have h7 : (7 : ZMod 8) = -1 := by decide
    have h1 : (1 : ZMod 8) = -7 := by decide
    constructor
    · rintro (h | h)
      · right; rw [← neg_sub, h, h7]
      · left; rw [← neg_sub, h, h1]
    · rintro (h | h)
      · right; rw [← neg_sub, h, h7]
      · left; rw [← neg_sub, h, h1]
  simp only [W0, h0, h17]

private theorem W1_symm (a b : ZMod 8) : W1 a b = W1 b a := by
  simp only [W1, cyclicGadgetZMod_symm]

private theorem W0_pos_iff (a b : ZMod 8) : 0 < W0 a b ↔ cyclicGadgetZMod a b = false := by
  simp only [W0, cyclicGadgetZMod, decide_eq_false_iff_not, not_and, not_not]
  by_cases h0 : b - a = 0
  · simp [h0]
  · by_cases h1 : b - a = 1 ∨ b - a = 7
    · simp only [h0, ↓reduceIte, h1, show (0 : ℝ) < 1 / 4 by norm_num, true_iff]
      intro _ hne1
      exact h1.resolve_left hne1
    · push Not at h1
      simp [h0, h1.1, h1.2]

private theorem W1_pos_iff (a b : ZMod 8) : 0 < W1 a b ↔ cyclicGadgetZMod a b = true := by
  simp only [W1]
  cases cyclicGadgetZMod a b <;> norm_num

/-- Eigenvalue `c_r = 1 + (1/2) cos(2π r / 8)` of `W₀` at frequency `r ∈ ZMod 8`. -/
private noncomputable def cEig (r : ZMod 8) : ℝ :=
  1 + (1 / 2 : ℝ) * cos8 r

/-- Eigenvalue `w_r` of `W₁` at frequency `r ∈ ZMod 8`. -/
private noncomputable def wEig (r : ZMod 8) : ℝ :=
  if r = 0 then 5 else -1 - 2 * cos8 r

/-- Normalized eigenvalue ratio `q_r = (w_r / 5) / (c_r / (3/2))` (`lifting.tex:285`). -/
private noncomputable def qEig (r : ZMod 8) : ℝ :=
  (wEig r / 5) / (cEig r / (3 / 2 : ℝ))

/-- Spectral contraction factor `ρ = (1 + (1/2) cos(π/4)) / (3/2) = 2/3 + √2 / 6 < 1`. -/
noncomputable def specRho : ℝ :=
  2 / 3 + Real.sqrt 2 / 6

/-- `0 < specRho`. -/
theorem specRho_pos : 0 < specRho := by
  have : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  unfold specRho
  linarith

/-- `specRho < 1`. -/
theorem specRho_lt_one : specRho < 1 := by
  have hsq : Real.sqrt 2 < 3 / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  unfold specRho
  linarith

private theorem cEig_zero : cEig 0 = 3 / 2 := by
  simp [cEig, cos8_val.1]; norm_num

private theorem wEig_zero : wEig 0 = 5 := by
  simp [wEig]

private theorem qEig_zero : qEig 0 = 1 := by
  simp [qEig, wEig_zero, cEig_zero]

private theorem cEig_pos (r : ZMod 8) : 0 < cEig r := by
  have ⟨hlo, _⟩ := cos8_bounds r
  unfold cEig
  linarith

private theorem cEig_div_le_specRho {r : ZMod 8} (hr : r ≠ 0) :
    cEig r / (3 / 2 : ℝ) ≤ specRho := by
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have ⟨_, h1, h2, h3, h4, h5, h6, h7⟩ := cos8_val
  unfold specRho cEig
  fin_cases r
  · exact absurd rfl hr
  · change (1 + 1 / 2 * cos8 1) / (3 / 2) ≤ _; rw [h1]; linarith
  · change (1 + 1 / 2 * cos8 2) / (3 / 2) ≤ _; rw [h2]; linarith
  · change (1 + 1 / 2 * cos8 3) / (3 / 2) ≤ _; rw [h3]; linarith
  · change (1 + 1 / 2 * cos8 4) / (3 / 2) ≤ _; rw [h4]; linarith
  · change (1 + 1 / 2 * cos8 5) / (3 / 2) ≤ _; rw [h5]; linarith
  · change (1 + 1 / 2 * cos8 6) / (3 / 2) ≤ _; rw [h6]; linarith
  · change (1 + 1 / 2 * cos8 7) / (3 / 2) ≤ _; rw [h7]; linarith

private theorem abs_qEig_le {r : ZMod 8} (hr : r ≠ 0) : |qEig r| ≤ 3 / 5 := by
  have ⟨hlo, hhi⟩ := cos8_bounds r
  have hc : 0 < cEig r := cEig_pos r
  have hden : 0 < cEig r / (3 / 2 : ℝ) := by positivity
  rw [qEig, abs_div, abs_of_pos hden, div_le_iff₀ hden, abs_le]
  simp only [wEig, hr, ↓reduceIte, cEig]
  constructor <;> linarith

private theorem W0_mul_char8 (r a : ZMod 8) :
    ∑ b : ZMod 8, (W0 a b : ℂ) * char8 r b = (cEig r : ℂ) * char8 r a := by
  have hshift : ∑ b : ZMod 8, (W0 a b : ℂ) * char8 r b =
      ∑ d : ZMod 8, (W0 0 d : ℂ) * char8 r (a + d) := by
    refine Fintype.sum_equiv (Equiv.subRight a) _ _ fun b => ?_
    simp only [Equiv.subRight_apply, W0, sub_zero, add_sub_cancel]
  rw [hshift]
  have hfac : ∑ d : ZMod 8, (W0 0 d : ℂ) * char8 r (a + d) =
      (∑ d : ZMod 8, (W0 0 d : ℂ) * char8 r d) * char8 r a := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [char8_add_right]
    ring
  rw [hfac]
  congr 1
  have hsum8 : ∑ d : ZMod 8, (W0 0 d : ℂ) * char8 r d =
      char8 r 0 + (1 / 4 : ℂ) * (char8 r 1 + char8 r 7) := by
    have hfin : ∑ d : ZMod 8, (W0 0 d : ℂ) * char8 r d =
        (W0 0 0 : ℂ) * char8 r 0 + (W0 0 1 : ℂ) * char8 r 1 + (W0 0 2 : ℂ) * char8 r 2 +
        (W0 0 3 : ℂ) * char8 r 3 + (W0 0 4 : ℂ) * char8 r 4 + (W0 0 5 : ℂ) * char8 r 5 +
        (W0 0 6 : ℂ) * char8 r 6 + (W0 0 7 : ℂ) * char8 r 7 := by
      exact Fin.sum_univ_eight (fun d : ZMod 8 => (W0 0 d : ℂ) * char8 r d)
    have hW0 : W0 0 0 = 1 ∧ W0 0 1 = 1 / 4 ∧ W0 0 2 = 0 ∧ W0 0 3 = 0 ∧
        W0 0 4 = 0 ∧ W0 0 5 = 0 ∧ W0 0 6 = 0 ∧ W0 0 7 = 1 / 4 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [W0, show (0 : ZMod 8) - 0 = 0 by decide, ↓reduceIte]
      · simp only [W0, show ¬((1 : ZMod 8) - 0 = 0) by decide,
          show (1 : ZMod 8) - 0 = 1 ∨ (1 : ZMod 8) - 0 = 7 by decide, ↓reduceIte]
      · simp only [W0, show ¬((2 : ZMod 8) - 0 = 0) by decide,
          show ¬((2 : ZMod 8) - 0 = 1 ∨ (2 : ZMod 8) - 0 = 7) by decide, ↓reduceIte]
      · simp only [W0, show ¬((3 : ZMod 8) - 0 = 0) by decide,
          show ¬((3 : ZMod 8) - 0 = 1 ∨ (3 : ZMod 8) - 0 = 7) by decide, ↓reduceIte]
      · simp only [W0, show ¬((4 : ZMod 8) - 0 = 0) by decide,
          show ¬((4 : ZMod 8) - 0 = 1 ∨ (4 : ZMod 8) - 0 = 7) by decide, ↓reduceIte]
      · simp only [W0, show ¬((5 : ZMod 8) - 0 = 0) by decide,
          show ¬((5 : ZMod 8) - 0 = 1 ∨ (5 : ZMod 8) - 0 = 7) by decide, ↓reduceIte]
      · simp only [W0, show ¬((6 : ZMod 8) - 0 = 0) by decide,
          show ¬((6 : ZMod 8) - 0 = 1 ∨ (6 : ZMod 8) - 0 = 7) by decide, ↓reduceIte]
      · simp only [W0, show ¬((7 : ZMod 8) - 0 = 0) by decide,
          show (7 : ZMod 8) - 0 = 1 ∨ (7 : ZMod 8) - 0 = 7 by decide, ↓reduceIte]
    rw [hfin, hW0.1, hW0.2.1, hW0.2.2.1, hW0.2.2.2.1, hW0.2.2.2.2.1, hW0.2.2.2.2.2.1,
      hW0.2.2.2.2.2.2.1, hW0.2.2.2.2.2.2.2]
    push_cast
    ring
  rw [hsum8, char8_comm r 0, char8_zero_left, char8_one_add_seven]
  simp only [cEig]
  push_cast
  ring

private theorem W1_mul_char8 (r a : ZMod 8) :
    ∑ b : ZMod 8, (W1 a b : ℂ) * char8 r b = (wEig r : ℂ) * char8 r a := by
  have hshift : ∑ b : ZMod 8, (W1 a b : ℂ) * char8 r b =
      ∑ d : ZMod 8, (W1 0 d : ℂ) * char8 r (a + d) := by
    refine Fintype.sum_equiv (Equiv.subRight a) _ _ fun b => ?_
    simp only [Equiv.subRight_apply, W1, cyclicGadgetZMod, sub_zero, add_sub_cancel]
    rfl
  rw [hshift]
  have hfac : ∑ d : ZMod 8, (W1 0 d : ℂ) * char8 r (a + d) =
      (∑ d : ZMod 8, (W1 0 d : ℂ) * char8 r d) * char8 r a := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [char8_add_right]
    ring
  rw [hfac]
  congr 1
  have hcomp : ∑ d : ZMod 8, (W1 0 d : ℂ) * char8 r d =
      (∑ d : ZMod 8, char8 r d) - (char8 r 0 + char8 r 1 + char8 r 7) := by
    have hfin1 : ∑ d : ZMod 8, (W1 0 d : ℂ) * char8 r d =
        (W1 0 0 : ℂ) * char8 r 0 + (W1 0 1 : ℂ) * char8 r 1 + (W1 0 2 : ℂ) * char8 r 2 +
        (W1 0 3 : ℂ) * char8 r 3 + (W1 0 4 : ℂ) * char8 r 4 + (W1 0 5 : ℂ) * char8 r 5 +
        (W1 0 6 : ℂ) * char8 r 6 + (W1 0 7 : ℂ) * char8 r 7 :=
      Fin.sum_univ_eight (fun d : ZMod 8 => (W1 0 d : ℂ) * char8 r d)
    have hfin2 : ∑ d : ZMod 8, char8 r d =
        char8 r 0 + char8 r 1 + char8 r 2 + char8 r 3 +
        char8 r 4 + char8 r 5 + char8 r 6 + char8 r 7 :=
      Fin.sum_univ_eight (fun d : ZMod 8 => char8 r d)
    have hW1 : W1 0 0 = 0 ∧ W1 0 1 = 0 ∧ W1 0 2 = 1 ∧ W1 0 3 = 1 ∧
        W1 0 4 = 1 ∧ W1 0 5 = 1 ∧ W1 0 6 = 1 ∧ W1 0 7 = 0 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [W1, show cyclicGadgetZMod 0 0 = false by decide, Bool.false_eq_true, ↓reduceIte]
      · simp only [W1, show cyclicGadgetZMod 0 1 = false by decide, Bool.false_eq_true, ↓reduceIte]
      · simp only [W1, show cyclicGadgetZMod 0 2 = true by decide, ↓reduceIte]
      · simp only [W1, show cyclicGadgetZMod 0 3 = true by decide, ↓reduceIte]
      · simp only [W1, show cyclicGadgetZMod 0 4 = true by decide, ↓reduceIte]
      · simp only [W1, show cyclicGadgetZMod 0 5 = true by decide, ↓reduceIte]
      · simp only [W1, show cyclicGadgetZMod 0 6 = true by decide, ↓reduceIte]
      · simp only [W1, show cyclicGadgetZMod 0 7 = false by decide, Bool.false_eq_true, ↓reduceIte]
    rw [hfin1, hfin2, hW1.1, hW1.2.1, hW1.2.2.1, hW1.2.2.2.1, hW1.2.2.2.2.1, hW1.2.2.2.2.2.1,
      hW1.2.2.2.2.2.2.1, hW1.2.2.2.2.2.2.2]
    push_cast
    ring
  rw [hcomp, sum_char8, char8_comm r 0, char8_zero_left, add_assoc, char8_one_add_seven]
  by_cases hr : r = 0
  · subst hr
    simp only [↓reduceIte, wEig, cos8_val.1]
    push_cast
    ring
  · simp only [hr, ↓reduceIte, wEig]
    push_cast
    ring

end FourierZMod8

/-! ### Lemma 4.1: Spectral independent-set bound (`lifting.tex:151-199`) -/

section SpectralIndependentSet

/-- **Lemma 4.1 (`lemma:eig-to-independent-set`, `lifting.tex:159-199`)**: Let `M : V → V → ℝ`
be a matrix on a finite vertex set `V` with constant row and column sum `d > 0` whose quadratic form
is bounded below by `-(d * ε) * ‖z‖²` (`ε ≥ 0`). Then every subset `S ⊆ V` on which `M` vanishes
satisfies `|S| ≤ (ε / (1 + ε)) * |V| ≤ ε * |V|`. -/
theorem lemma_eig_to_independent_set {V : Type*} [Fintype V]
    (M : V → V → ℝ) {d ε : ℝ} (hd : 0 < d) (hε : 0 ≤ ε)
    (hrow : ∀ x : V, ∑ y : V, M x y = d)
    (hcol : ∀ y : V, ∑ x : V, M x y = d)
    (hspec : ∀ z : V → ℝ, -(d * ε) * ∑ x : V, (z x) ^ 2 ≤ ∑ x : V, ∑ y : V, z x * M x y * z y)
    (S : Finset V) (hindep : ∀ x ∈ S, ∀ y ∈ S, M x y = 0) :
    (S.card : ℝ) ≤ (ε / (1 + ε)) * (Fintype.card V : ℝ) ∧
      (S.card : ℝ) ≤ ε * (Fintype.card V : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos S.card with hS0 | hSpos
  · rw [hS0, Nat.cast_zero]
    exact ⟨by positivity, by positivity⟩
  · have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      have : 0 < Fintype.card V := lt_of_lt_of_le hSpos (Finset.card_le_univ S)
      exact_mod_cast this
    set N : ℝ := (Fintype.card V : ℝ)
    set δ : ℝ := (S.card : ℝ) / N
    have hδ_pos : 0 < δ := div_pos (by exact_mod_cast hSpos) hVpos
    let indS : V → ℝ := fun x => if x ∈ S then 1 else 0
    let z : V → ℝ := fun x => indS x - δ
    have hsum_ind : ∑ x : V, indS x = δ * N := by
      have h1 : ∑ x : V, indS x = (S.card : ℝ) := by simp [indS]
      rw [h1, div_mul_cancel₀ _ hVpos.ne']
    have hnorm_z : ∑ x : V, (z x) ^ 2 = δ * N * (1 - δ) := by
      have hexp : ∀ x : V, (z x) ^ 2 = indS x - 2 * δ * indS x + δ ^ 2 := fun x => by
        simp only [z, indS]
        split_ifs <;> ring
      calc ∑ x : V, (z x) ^ 2
          = ∑ x : V, (indS x - 2 * δ * indS x + δ ^ 2) := Finset.sum_congr rfl fun x _ => hexp x
        _ = (∑ x : V, indS x) - 2 * δ * (∑ x : V, indS x) + N * δ ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = δ * N - 2 * δ * (δ * N) + N * δ ^ 2 := by rw [hsum_ind]
        _ = δ * N * (1 - δ) := by ring
    have hquad_ind : ∑ x : V, ∑ y : V, indS x * M x y * indS y = 0 := by
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
      · simp [indS, hx, hy, hindep x hx y hy]
      · simp [indS, hx, hy]
      · simp [indS, hx, hy]
      · simp [indS, hx, hy]
    have hquad_z : ∑ x : V, ∑ y : V, z x * M x y * z y = -(δ ^ 2 * N * d) := by
      have hexp : ∀ x y : V, z x * M x y * z y =
          indS x * M x y * indS y - δ * (indS x * M x y) -
            δ * (M x y * indS y) + δ ^ 2 * M x y := fun x y => by
        simp only [z]; ring
      have h1 : ∑ x : V, ∑ y : V, indS x * M x y = δ * N * d := by
        calc ∑ x : V, ∑ y : V, indS x * M x y
            = ∑ x : V, indS x * ∑ y : V, M x y :=
              Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ x : V, indS x * d := Finset.sum_congr rfl fun x _ => by rw [hrow x]
          _ = (∑ x : V, indS x) * d := (Finset.sum_mul _ _ _).symm
          _ = δ * N * d := by rw [hsum_ind]
      have h2 : ∑ x : V, ∑ y : V, M x y * indS y = δ * N * d := by
        rw [Finset.sum_comm]
        calc ∑ y : V, ∑ x : V, M x y * indS y
            = ∑ y : V, (∑ x : V, M x y) * indS y :=
              Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
          _ = ∑ y : V, d * indS y := Finset.sum_congr rfl fun y _ => by rw [hcol y]
          _ = d * ∑ y : V, indS y := (Finset.mul_sum _ _ _).symm
          _ = δ * N * d := by rw [hsum_ind]; ring
      have h3 : ∑ x : V, ∑ y : V, M x y = N * d := by
        calc ∑ x : V, ∑ y : V, M x y = ∑ _x : V, d := Finset.sum_congr rfl fun x _ => hrow x
          _ = N * d := by simp [N]
      calc ∑ x : V, ∑ y : V, z x * M x y * z y
          = ∑ x : V, ∑ y : V, (indS x * M x y * indS y - δ * (indS x * M x y) -
              δ * (M x y * indS y) + δ ^ 2 * M x y) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hexp x y
        _ = (∑ x : V, ∑ y : V, indS x * M x y * indS y) -
              δ * (∑ x : V, ∑ y : V, indS x * M x y) -
              δ * (∑ x : V, ∑ y : V, M x y * indS y) +
              δ ^ 2 * (∑ x : V, ∑ y : V, M x y) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = 0 - δ * (δ * N * d) - δ * (δ * N * d) + δ ^ 2 * (N * d) := by
            rw [hquad_ind, h1, h2, h3]
        _ = -(δ ^ 2 * N * d) := by ring
    have hvar := hspec z
    rw [hnorm_z, hquad_z] at hvar
    have hfac : (δ * N * d) * (δ - ε * (1 - δ)) ≤ 0 := by linarith
    have hpos_fac : 0 < δ * N * d := by positivity
    have hδ_le : δ - ε * (1 - δ) ≤ 0 := nonpos_of_mul_nonpos_right hfac hpos_fac
    have h1ε : 0 < 1 + ε := by linarith
    have hδ_frac : δ ≤ ε / (1 + ε) := by
      rw [le_div_iff₀ h1ε]; linarith
    have hS_frac : (S.card : ℝ) ≤ (ε / (1 + ε)) * N := by
      have := mul_le_mul_of_nonneg_right hδ_frac hVpos.le
      rwa [div_mul_cancel₀ _ hVpos.ne'] at this
    have hfrac_le : ε / (1 + ε) ≤ ε := by
      rw [div_le_iff₀ h1ε]; nlinarith
    exact ⟨hS_frac, hS_frac.trans (mul_le_mul_of_nonneg_right hfrac_le hVpos.le)⟩

/-- Variational Rayleigh bound from a complete orthogonal complex eigenbasis `{χ_ξ}` with real
eigenvalues `λ_ξ ≥ lamMin`. -/
theorem rayleigh_ge_of_eigenbasis {V : Type*} [Fintype V] [DecidableEq V]
    (M : V → V → ℝ) (χ : V → V → ℂ) (lam : V → ℝ) {C lamMin : ℝ} (hC : 0 < C)
    (hcompl : ∀ x y : V, ∑ ξ : V, star (χ ξ x) * χ ξ y = if x = y then (C : ℂ) else 0)
    (heig : ∀ ξ x : V, ∑ y : V, (M x y : ℂ) * χ ξ y = (lam ξ : ℂ) * χ ξ x)
    (hmin : ∀ ξ : V, lamMin ≤ lam ξ) (z : V → ℝ) :
    lamMin * ∑ x : V, (z x) ^ 2 ≤ ∑ x : V, ∑ y : V, z x * M x y * z y := by
  let zhat (ξ : V) : ℂ := ∑ y : V, (z y : ℂ) * star (χ ξ y)
  have hstar_zhat (ξ : V) : star (zhat ξ) = ∑ y : V, (z y : ℂ) * χ ξ y := by
    simp only [zhat, star_sum, star_mul, Complex.star_def, Complex.conj_ofReal,
      starRingEnd_self_apply, mul_comm]
  have hnorm_sq (ξ : V) : (zhat ξ * star (zhat ξ)).re = ‖zhat ξ‖ ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hparseval : ∑ ξ : V, ‖zhat ξ‖ ^ 2 = C * ∑ x : V, (z x) ^ 2 := by
    have hC_eq : ∑ ξ : V, zhat ξ * star (zhat ξ) = (C : ℂ) * ∑ x : V, ((z x) ^ 2 : ℂ) := by
      have hexp : ∀ ξ : V, zhat ξ * star (zhat ξ) =
          ∑ x : V, ∑ y : V, (z x : ℂ) * (z y : ℂ) * (star (χ ξ x) * χ ξ y) := fun ξ => by
        rw [hstar_zhat]
        simp only [zhat, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      calc ∑ ξ : V, zhat ξ * star (zhat ξ)
          = ∑ ξ : V, ∑ x : V, ∑ y : V, (z x : ℂ) * (z y : ℂ) * (star (χ ξ x) * χ ξ y) :=
            Finset.sum_congr rfl fun ξ _ => hexp ξ
        _ = ∑ x : V, ∑ y : V, ∑ ξ : V, (z x : ℂ) * (z y : ℂ) * (star (χ ξ x) * χ ξ y) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ x : V, ∑ y : V, (z x : ℂ) * (z y : ℂ) * (if x = y then (C : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [← Finset.mul_sum, hcompl x y]
        _ = ∑ x : V, (z x : ℂ) * (z x : ℂ) * (C : ℂ) :=
            Finset.sum_congr rfl fun x _ => by simp
        _ = (C : ℂ) * ∑ x : V, ((z x) ^ 2 : ℂ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by ring
    have hre := congrArg Complex.re hC_eq
    simp only [Complex.re_sum, hnorm_sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hre
    simpa [← Complex.ofReal_pow, Complex.ofReal_re] using hre
  have hquad_spec : ∑ ξ : V, lam ξ * ‖zhat ξ‖ ^ 2 = C * ∑ x : V, ∑ y : V, z x * M x y * z y := by
    have hconj_eig : ∀ ξ x : V,
        ∑ w : V, (M x w : ℂ) * star (χ ξ w) = (lam ξ : ℂ) * star (χ ξ x) := fun ξ x => by
      have h := congrArg star (heig ξ x)
      simp only [star_sum, star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm] at h
      simpa only [mul_comm, Complex.star_def] using h
    have hC_eq : ∑ ξ : V, (lam ξ : ℂ) * (zhat ξ * star (zhat ξ)) =
        (C : ℂ) * ∑ x : V, ∑ y : V, (z x : ℂ) * (M x y : ℂ) * (z y : ℂ) := by
      have hexp : ∀ ξ : V, (lam ξ : ℂ) * (zhat ξ * star (zhat ξ)) =
          ∑ x : V, ∑ y : V, ∑ w : V,
            (z x : ℂ) * (M x w : ℂ) * (z y : ℂ) * (star (χ ξ w) * χ ξ y) := fun ξ => by
        calc (lam ξ : ℂ) * (zhat ξ * star (zhat ξ))
            = (∑ x : V, (z x : ℂ) * ((lam ξ : ℂ) * star (χ ξ x))) *
                (∑ y : V, (z y : ℂ) * χ ξ y) := by
              rw [hstar_zhat, ← mul_assoc]
              congr 1
              simp only [zhat, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => by ring
          _ = (∑ x : V, (z x : ℂ) * ∑ w : V, (M x w : ℂ) * star (χ ξ w)) *
                (∑ y : V, (z y : ℂ) * χ ξ y) := by
              congr 1
              refine Finset.sum_congr rfl fun x _ => by rw [← hconj_eig ξ x]
          _ = ∑ x : V, ∑ y : V, ∑ w : V,
                (z x : ℂ) * (M x w : ℂ) * (z y : ℂ) * (star (χ ξ w) * χ ξ y) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun w _ => by ring
      calc ∑ ξ : V, (lam ξ : ℂ) * (zhat ξ * star (zhat ξ))
          = ∑ ξ : V, ∑ x : V, ∑ y : V, ∑ w : V,
              (z x : ℂ) * (M x w : ℂ) * (z y : ℂ) * (star (χ ξ w) * χ ξ y) :=
            Finset.sum_congr rfl fun ξ _ => hexp ξ
        _ = ∑ x : V, ∑ y : V, ∑ w : V, ∑ ξ : V,
              (z x : ℂ) * (M x w : ℂ) * (z y : ℂ) * (star (χ ξ w) * χ ξ y) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
        _ = ∑ x : V, ∑ y : V, ∑ w : V,
              (z x : ℂ) * (M x w : ℂ) * (z y : ℂ) * (if w = y then (C : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
              Finset.sum_congr rfl fun w _ => ?_
            rw [← Finset.mul_sum, hcompl w y]
        _ = ∑ x : V, ∑ y : V, (z x : ℂ) * (M x y : ℂ) * (z y : ℂ) * (C : ℂ) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by simp
        _ = (C : ℂ) * ∑ x : V, ∑ y : V, (z x : ℂ) * (M x y : ℂ) * (z y : ℂ) := by
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    have hre := congrArg Complex.re hC_eq
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, sub_zero, hnorm_sq] at hre
    exact hre
  have hge : lamMin * (C * ∑ x : V, (z x) ^ 2) ≤ C * ∑ x : V, ∑ y : V, z x * M x y * z y := by
    rw [← hparseval, ← hquad_spec, Finset.mul_sum]
    refine Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_right (hmin ξ) (sq_nonneg _)
  have hge' : C * (lamMin * ∑ x : V, (z x) ^ 2) ≤ C * ∑ x : V, ∑ y : V, z x * M x y * z y := by
    linarith
  exact le_of_mul_le_mul_left hge' hC

end SpectralIndependentSet

/-! ### Characterizing matrix `M` and its tensor Fourier spectrum (`lifting.tex:108-327`) -/

section CharacterizingMatrix

private noncomputable def tensorChar {m : ℕ} (ξ x : Fin m → ZMod 8) : ℂ :=
  ∏ u : Fin m, char8 (ξ u) (x u)

private theorem sum_tensorChar_conj_mul {m : ℕ} (x y : Fin m → ZMod 8) :
    ∑ ξ : Fin m → ZMod 8, star (tensorChar ξ x) * tensorChar ξ y =
      if x = y then ((8 ^ m : ℕ) : ℂ) else 0 := by
  have hfac : ∀ ξ : Fin m → ZMod 8,
      star (tensorChar ξ x) * tensorChar ξ y = ∏ u : Fin m, char8 (y u - x u) (ξ u) := fun ξ => by
    simp only [tensorChar, star_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u _ => ?_
    rw [star_char8, ← char8_add_right, sub_eq_neg_add, char8_comm]
  rw [Finset.sum_congr rfl fun ξ _ => hfac ξ, ← Fintype.prod_sum]
  have hinner : ∀ u : Fin m,
      ∑ r : ZMod 8, char8 (y u - x u) r = if x u = y u then (8 : ℂ) else 0 := fun u => by
    rw [sum_char8]
    by_cases h : x u = y u
    · simp [h]
    · have hne : y u - x u ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      simp [h, hne]
  rw [Finset.prod_congr rfl fun u _ => hinner u]
  by_cases hxy : x = y
  · subst hxy
    simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ u : Fin m, x u ≠ y u := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    obtain ⟨u₀, hu₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ u₀) (by simp [hu₀])

private noncomputable def M_term (n : ℕ) (i : Fin n) (S : Finset (Fin n))
    (x y : ZModDomain n) : ℝ :=
  ∏ u : Fin (n * n), if u ∈ pabbarajuPosSet n i S then W1 (x u) (y u) else W0 (x u) (y u)

private noncomputable def M_mat (n : ℕ) (x y : ZModDomain n) : ℝ :=
  ∑ i : Fin n, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n / 2), M_term n i S x y

private noncomputable def M_rowSum (n : ℕ) : ℝ :=
  (n : ℝ) * (n.choose (n / 2) : ℝ) * (3 / 2 : ℝ) ^ (n * n) * ((5 : ℝ) / (3 / 2 : ℝ)) ^ (n / 2)

private noncomputable def M_eig (n : ℕ) (ξ : ZModDomain n) : ℝ :=
  M_rowSum n * (∏ u : Fin (n * n), cEig (ξ u) / (3 / 2 : ℝ)) *
    ((1 / (n : ℝ)) * ∑ i : Fin n,
      esymmFin (n / 2) (fun v : Fin n => qEig (ξ (bucketEmb n i v))) /
        (n.choose (n / 2) : ℝ))

private theorem M_term_nonneg (n : ℕ) (i : Fin n) (S : Finset (Fin n)) (x y : ZModDomain n) :
    0 ≤ M_term n i S x y :=
  Finset.prod_nonneg fun _ _ => by split_ifs <;> [exact W1_nonneg _ _; exact W0_nonneg _ _]

private theorem M_term_symm (n : ℕ) (i : Fin n) (S : Finset (Fin n)) (x y : ZModDomain n) :
    M_term n i S x y = M_term n i S y x :=
  Finset.prod_congr rfl fun _ _ => by split_ifs <;> [exact W1_symm _ _; exact W0_symm _ _]

private theorem M_mat_symm (n : ℕ) (x y : ZModDomain n) : M_mat n x y = M_mat n y x :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => M_term_symm _ _ _ _ _

private theorem M_mat_eq_zero_of_false {n : ℕ} (hn : 2 ≤ n) {x y : ZModDomain n}
    (hxy : liftedPabbarajuZMod n hn x y = false) : M_mat n x y = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun S hS => ?_
  have hScard : S.card = n / 2 := (Finset.mem_powersetCard.mp hS).2
  by_contra hne
  have hpos : 0 < M_term n i S x y := lt_of_le_of_ne (M_term_nonneg n i S x y) (Ne.symm hne)
  have hfac_pos : ∀ u : Fin (n * n),
      0 < (if u ∈ pabbarajuPosSet n i S then W1 (x u) (y u) else W0 (x u) (y u)) := by
    intro u
    by_contra hle
    push Not at hle
    have hnn : 0 ≤ (if u ∈ pabbarajuPosSet n i S then W1 (x u) (y u) else W0 (x u) (y u)) := by
      split_ifs <;> [exact W1_nonneg _ _; exact W0_nonneg _ _]
    have h0 : (if u ∈ pabbarajuPosSet n i S then W1 (x u) (y u) else W0 (x u) (y u)) = 0 :=
      le_antisymm hle hnn
    have hm0 : M_term n i S x y = 0 := Finset.prod_eq_zero (Finset.mem_univ u) h0
    linarith
  have hg_eq : (fun u : Fin (n * n) => cyclicGadgetZMod (x u) (y u)) =
      fun u => decide (u ∈ pabbarajuPosSet n i S) := by
    funext u
    have hu := hfac_pos u
    by_cases hmem : u ∈ pabbarajuPosSet n i S
    · simp only [hmem, ↓reduceIte] at hu
      rw [W1_pos_iff] at hu
      simp [hmem, hu]
    · simp only [hmem, ↓reduceIte] at hu
      rw [W0_pos_iff] at hu
      simp [hmem, hu]
  have htrue : liftedPabbarajuZMod n hn x y = true := by
    simp only [liftedPabbarajuZMod, hg_eq]
    exact pabbarajuFun_indicator_eq_true hn i hScard
  rw [hxy] at htrue
  cases htrue

private theorem M_term_mul_tensorChar {n : ℕ} (i : Fin n) {S : Finset (Fin n)}
    (hS : S.card = n / 2) (ξ x : ZModDomain n) :
    ∑ y : ZModDomain n, (M_term n i S x y : ℂ) * tensorChar ξ y =
      ((∏ u : Fin (n * n), cEig (ξ u)) * ((5 : ℝ) / (3 / 2 : ℝ)) ^ (n / 2) *
        ∏ v ∈ S, qEig (ξ (bucketEmb n i v)) : ℝ) * tensorChar ξ x := by
  have hprod : ∑ y : ZModDomain n, (M_term n i S x y : ℂ) * tensorChar ξ y =
      ∏ u : Fin (n * n), ∑ b : ZMod 8,
        ((if u ∈ pabbarajuPosSet n i S then W1 (x u) b else W0 (x u) b : ℝ) : ℂ) *
          char8 (ξ u) b := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [M_term, tensorChar, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  rw [hprod]
  have hinner : ∀ u : Fin (n * n),
      ∑ b : ZMod 8,
          ((if u ∈ pabbarajuPosSet n i S then W1 (x u) b else W0 (x u) b : ℝ) : ℂ) *
            char8 (ξ u) b =
        ((if u ∈ pabbarajuPosSet n i S then wEig (ξ u) else cEig (ξ u) : ℝ) : ℂ) *
          char8 (ξ u) (x u) := fun u => by
    by_cases hu : u ∈ pabbarajuPosSet n i S
    · simp only [hu, ↓reduceIte]; exact W1_mul_char8 (ξ u) (x u)
    · simp only [hu, ↓reduceIte]; exact W0_mul_char8 (ξ u) (x u)
  rw [Finset.prod_congr rfl fun u _ => hinner u, Finset.prod_mul_distrib]
  change (∏ u : Fin (n * n),
      ((if u ∈ pabbarajuPosSet n i S then wEig (ξ u) else cEig (ξ u) : ℝ) : ℂ)) *
        tensorChar ξ x = _
  congr 1
  rw [← Complex.ofReal_prod]
  congr 1
  have hratio : ∀ u : Fin (n * n),
      (if u ∈ pabbarajuPosSet n i S then wEig (ξ u) else cEig (ξ u)) =
        cEig (ξ u) *
          if u ∈ pabbarajuPosSet n i S then ((5 : ℝ) / (3 / 2 : ℝ)) * qEig (ξ u) else 1 := by
    intro u
    by_cases hu : u ∈ pabbarajuPosSet n i S
    · simp only [hu, ↓reduceIte, qEig]
      have hc : cEig (ξ u) ≠ 0 := (cEig_pos (ξ u)).ne'
      field_simp [hc]
    · simp [hu]
  rw [Finset.prod_congr rfl fun u _ => hratio u, Finset.prod_mul_distrib, mul_assoc]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ pabbarajuPosSet n i S)]
  have hnot : ∏ u ∈ Finset.univ.filter (fun u => u ∉ pabbarajuPosSet n i S),
      (if u ∈ pabbarajuPosSet n i S then ((5 : ℝ) / (3 / 2 : ℝ)) * qEig (ξ u) else 1) = 1 :=
    Finset.prod_eq_one fun u hu => by simp [(Finset.mem_filter.mp hu).2]
  have hfilt : Finset.univ.filter (· ∈ pabbarajuPosSet n i S) = pabbarajuPosSet n i S := by
    ext u; simp
  rw [hnot, mul_one, hfilt]
  have hin : ∏ u ∈ pabbarajuPosSet n i S,
      (if u ∈ pabbarajuPosSet n i S then ((5 : ℝ) / (3 / 2 : ℝ)) * qEig (ξ u) else 1) =
      ∏ u ∈ pabbarajuPosSet n i S, (((5 : ℝ) / (3 / 2 : ℝ)) * qEig (ξ u)) :=
    Finset.prod_congr rfl fun u hu => by simp [hu]
  rw [hin, prod_pabbarajuPosSet, Finset.prod_mul_distrib, Finset.prod_const, hS]

private theorem M_mat_mul_tensorChar {n : ℕ} (hn : 2 ≤ n) (ξ x : ZModDomain n) :
    ∑ y : ZModDomain n, (M_mat n x y : ℂ) * tensorChar ξ y =
      (M_eig n ξ : ℂ) * tensorChar ξ x := by
  have hsum : ∑ y : ZModDomain n, (M_mat n x y : ℂ) * tensorChar ξ y =
      ∑ i : Fin n, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n / 2),
        ∑ y : ZModDomain n, (M_term n i S x y : ℂ) * tensorChar ξ y := by
    simp only [M_mat, Complex.ofReal_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hsum]
  have hterm : ∀ i : Fin n,
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (n / 2),
        ∑ y : ZModDomain n, (M_term n i S x y : ℂ) * tensorChar ξ y =
      (((∏ u : Fin (n * n), cEig (ξ u)) * ((5 : ℝ) / (3 / 2 : ℝ)) ^ (n / 2) *
        esymmFin (n / 2) (fun v : Fin n => qEig (ξ (bucketEmb n i v))) : ℝ) : ℂ) *
          tensorChar ξ x := fun i => by
    rw [Finset.sum_congr rfl fun S hS =>
      M_term_mul_tensorChar i (Finset.mem_powersetCard.mp hS).2 ξ x]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.mul_sum]
    rfl
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_mul, ← Complex.ofReal_sum]
  congr 1
  congr 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hch_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : n / 2 ≤ n)
  have hprod_div : (∏ u : Fin (n * n), cEig (ξ u) / (3 / 2 : ℝ)) =
      (∏ u : Fin (n * n), cEig (ξ u)) / (3 / 2 : ℝ) ^ (n * n) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [M_eig, M_rowSum, hprod_div, ← Finset.mul_sum, ← Finset.sum_div]
  have h32 : (3 / 2 : ℝ) ^ (n * n) ≠ 0 := by positivity
  field_simp [hn_pos.ne', hch_pos.ne', h32]

private theorem M_mat_rowSum {n : ℕ} (hn : 2 ≤ n) (x : ZModDomain n) :
    ∑ y : ZModDomain n, M_mat n x y = M_rowSum n := by
  have h := congrArg Complex.re (M_mat_mul_tensorChar hn 0 x)
  have ht0 : ∀ y : ZModDomain n, tensorChar (0 : ZModDomain n) y = 1 := fun y =>
    Finset.prod_eq_one fun u _ => char8_zero_left (y u)
  simp only [ht0, mul_one, Complex.re_sum, Complex.ofReal_re] at h
  rw [h, M_eig]
  have hc0 : ∏ u : Fin (n * n), cEig ((0 : ZModDomain n) u) / (3 / 2 : ℝ) = 1 :=
    Finset.prod_eq_one fun _ _ => by simp [cEig_zero]
  have hq0 : ∀ i : Fin n,
      esymmFin (n / 2) (fun v : Fin n => qEig ((0 : ZModDomain n) (bucketEmb n i v))) =
        (n.choose (n / 2) : ℝ) := fun i => by
    have : (fun v : Fin n => qEig ((0 : ZModDomain n) (bucketEmb n i v))) = fun _ => (1 : ℝ) := by
      funext v; exact qEig_zero
    rw [this, esymmFin_const, one_pow, mul_one]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hch_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : n / 2 ≤ n)
  simp only [hc0, mul_one, hq0, div_self hch_pos.ne', Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp [hn_pos.ne']

private theorem M_rowSum_pos {n : ℕ} (hn : 2 ≤ n) : 0 < M_rowSum n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hch_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : n / 2 ≤ n)
  unfold M_rowSum
  positivity

private theorem M_eig_ge {n : ℕ} (hn : 88 ≤ n) (ξ : ZModDomain n) :
    -(M_rowSum n * specRho ^ ((n : ℝ) ^ 2 / 5000)) ≤ M_eig n ξ := by
  classical
  have hn2 : 2 ≤ n := by omega
  have hd_pos : 0 < M_rowSum n := M_rowSum_pos hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let nzBlock (i : Fin n) : Finset (Fin n) :=
    Finset.univ.filter fun v : Fin n => ξ (bucketEmb n i v) ≠ 0
  let ℓ (i : Fin n) : ℕ := (nzBlock i).card
  let P (i : Fin n) : ℝ :=
    esymmFin (n / 2) (fun v : Fin n => qEig (ξ (bucketEmb n i v))) / (n.choose (n / 2) : ℝ)
  have hP_mixed : ∀ i : Fin n, ∃ t : Fin (ℓ i) → ℝ,
      (∀ r, |t r| ≤ 3 / 5) ∧
      P i = esymmFin (n / 2) (mixedVec n (ℓ i) t) / (n.choose (n / 2) : ℝ) := by
    intro i
    let A : Finset (Fin n) := Finset.univ.filter fun r : Fin n => r.val < ℓ i
    have hA_card : A.card = ℓ i := by
      have himg : A.image Fin.val = Finset.range (ℓ i) := by
        ext a
        simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        have hℓn : ℓ i ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
        exact ⟨fun ⟨r, hr, heq⟩ => heq ▸ hr, fun ha => ⟨⟨a, by omega⟩, ha, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
    have hcompl : Fintype.card {r : Fin n // r ∉ A} =
      Fintype.card {v : Fin n // v ∉ nzBlock i} := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe,
        Fintype.card_coe, hA_card]
    obtain ⟨e1⟩ : Nonempty (A ≃ nzBlock i) :=
      Fintype.card_eq.mp (by rw [Fintype.card_coe, Fintype.card_coe, hA_card])
    obtain ⟨e2⟩ : Nonempty ({r : Fin n // r ∉ A} ≃ {v : Fin n // v ∉ nzBlock i}) :=
      Fintype.card_eq.mp hcompl
    let σ : Equiv.Perm (Fin n) :=
      (Equiv.sumCompl (· ∈ A)).symm.trans
        ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ nzBlock i)))
    have hσ_mem : ∀ r : Fin n, r ∈ A → σ r ∈ nzBlock i := fun r hr => by simp [σ, hr]
    have hσ_nmem : ∀ r : Fin n, r ∉ A → σ r ∉ nzBlock i := fun r hr => by
      have : σ r = (e2 ⟨r, hr⟩).1 := by simp [σ, hr]
      rw [this]
      exact (e2 ⟨r, hr⟩).2
    have hℓn : ℓ i ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    let t : Fin (ℓ i) → ℝ := fun r => qEig (ξ (bucketEmb n i (σ ⟨r.val, by omega⟩)))
    refine ⟨t, fun r => ?_, ?_⟩
    · have hrA : (⟨r.val, by omega⟩ : Fin n) ∈ A :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩
      exact abs_qEig_le (Finset.mem_filter.mp (hσ_mem _ hrA)).2
    · dsimp only [P]
      rw [← esymmFin_comp_equiv (n / 2) σ _]
      congr 1
      have hvec : (fun v : Fin n => qEig (ξ (bucketEmb n i v))) ∘ σ = mixedVec n (ℓ i) t := by
        funext r
        simp only [Function.comp_apply, mixedVec_apply]
        by_cases hr : r.val < ℓ i
        · simp only [hr, ↓reduceDIte, t]
        · simp only [hr, ↓reduceDIte]
          have hrnA : r ∉ A := by simp [A, hr]
          have h0 : ξ (bucketEmb n i (σ r)) = 0 := by
            have := hσ_nmem r hrnA
            simp only [nzBlock, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this
            exact this
          rw [h0, qEig_zero]
      rw [hvec]
  have hP_abs : ∀ i : Fin n, |P i| ≤ (88 / 100 : ℝ) ^ (ℓ i) := fun i => by
    obtain ⟨t, ht, hPi⟩ := hP_mixed i
    rw [hPi]
    have hℓn : ℓ i ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    exact lemma_elementary_polynomial_bound_a (by omega) hℓn (by omega) (by omega) ht
  have hP_good : ∀ i : Fin n, 128 * ℓ i ≤ n → (12 / 100 : ℝ) ^ (ℓ i) ≤ P i := fun i hgood => by
    obtain ⟨t, ht, hPi⟩ := hP_mixed i
    rw [hPi]
    exact lemma_elementary_polynomial_bound_b hn hgood (by omega) ht
  have hprod_pos : 0 < ∏ u : Fin (n * n), cEig (ξ u) / (3 / 2 : ℝ) :=
    Finset.prod_pos fun u _ => div_pos (cEig_pos (ξ u)) (by norm_num)
  by_cases hsum_neg : ∑ i : Fin n, P i < 0
  · have hL_big : n ^ 2 ≤ 5000 * ∑ i : Fin n, ℓ i :=
      sum_blocks_neg_imp_large_L hn ℓ P hP_abs hP_good hsum_neg
    set L : ℕ := ∑ i : Fin n, ℓ i
    have hL_eq : #(Finset.univ.filter fun u : Fin (n * n) => ξ u ≠ 0) = L := by
      have hbi : (Finset.univ.filter fun u : Fin (n * n) => ξ u ≠ 0) =
          Finset.univ.biUnion fun i : Fin n => (nzBlock i).map (bucketEmb n i) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_map, nzBlock]
        constructor
        · intro hu
          obtain ⟨⟨i, v⟩, rfl⟩ := finProdFinEquiv.surjective u
          exact ⟨i, v, hu, rfl⟩
        · rintro ⟨i, v, hv, rfl⟩
          exact hv
      have hdisj : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
          (fun i => (nzBlock i).map (bucketEmb n i)) := by
        intro i _ j _ hij
        rw [Function.onFun, Finset.disjoint_left]
        intro u hui huj
        obtain ⟨v₁, _, rfl⟩ := Finset.mem_map.mp hui
        obtain ⟨v₂, _, h2⟩ := Finset.mem_map.mp huj
        exact hij (Prod.mk.inj (finProdFinEquiv.injective h2)).1.symm
      rw [hbi, Finset.card_biUnion hdisj]
      exact Finset.sum_congr rfl fun i _ => Finset.card_map _
    have hprod_le : ∏ u : Fin (n * n), cEig (ξ u) / (3 / 2 : ℝ) ≤ specRho ^ L := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun u : Fin (n * n) => ξ u ≠ 0)]
      have hzeros : ∏ u ∈ Finset.univ.filter (fun u : Fin (n * n) => ¬ ξ u ≠ 0),
          cEig (ξ u) / (3 / 2 : ℝ) = 1 :=
        Finset.prod_eq_one fun u hu => by
          have h0 : ξ u = 0 := not_not.mp (Finset.mem_filter.mp hu).2
          rw [h0, cEig_zero, div_self (by norm_num)]
      rw [hzeros, mul_one]
      calc ∏ u ∈ Finset.univ.filter (fun u : Fin (n * n) => ξ u ≠ 0), cEig (ξ u) / (3 / 2 : ℝ)
          ≤ ∏ _u ∈ Finset.univ.filter (fun u : Fin (n * n) => ξ u ≠ 0), specRho :=
            Finset.prod_le_prod₀ (fun u _ => (div_pos (cEig_pos (ξ u)) (by norm_num)).le)
              (fun u hu => cEig_div_le_specRho (Finset.mem_filter.mp hu).2)
        _ = specRho ^ L := by rw [Finset.prod_const, hL_eq]
    have hrho_le : specRho ^ L ≤ specRho ^ ((n : ℝ) ^ 2 / 5000) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_ge specRho_pos specRho_lt_one.le ?_
      have hLr : (n : ℝ) ^ 2 ≤ 5000 * (L : ℝ) := by exact_mod_cast hL_big
      linarith
    have havg_ge : (-1 : ℝ) ≤ (1 / (n : ℝ)) * ∑ i : Fin n, P i := by
      have hsum_ge : -(n : ℝ) ≤ ∑ i : Fin n, P i := by
        calc -(n : ℝ) = ∑ _i : Fin n, (-1 : ℝ) := by simp
          _ ≤ ∑ i : Fin n, P i := Finset.sum_le_sum fun i _ =>
              (abs_le.mp ((hP_abs i).trans (pow_le_one₀ (by norm_num) (by norm_num)))).1
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hn_pos]
      linarith
    have hcomb : -(specRho ^ ((n : ℝ) ^ 2 / 5000)) ≤
        (∏ u : Fin (n * n), cEig (ξ u) / (3 / 2 : ℝ)) * ((1 / (n : ℝ)) * ∑ i : Fin n, P i) := by
      calc -(specRho ^ ((n : ℝ) ^ 2 / 5000))
          ≤ -(specRho ^ L) := neg_le_neg hrho_le
        _ ≤ -(∏ u : Fin (n * n), cEig (ξ u) / (3 / 2 : ℝ)) := neg_le_neg hprod_le
        _ = (∏ u : Fin (n * n), cEig (ξ u) / (3 / 2 : ℝ)) * (-1) := by ring
        _ ≤ (∏ u : Fin (n * n), cEig (ξ u) / (3 / 2 : ℝ)) *
              ((1 / (n : ℝ)) * ∑ i : Fin n, P i) :=
            mul_le_mul_of_nonneg_left havg_ge hprod_pos.le
    rw [M_eig, mul_assoc]
    have hmul := mul_le_mul_of_nonneg_left hcomb hd_pos.le
    linarith
  · push Not at hsum_neg
    have heig_nn : 0 ≤ M_eig n ξ := by
      rw [M_eig]
      have havg_nn : 0 ≤ (1 / (n : ℝ)) * ∑ i : Fin n, P i := mul_nonneg (by positivity) hsum_neg
      exact mul_nonneg (mul_nonneg hd_pos.le hprod_pos.le) havg_nn
    have hpow_nn : 0 ≤ M_rowSum n * specRho ^ ((n : ℝ) ^ 2 / 5000) :=
      mul_nonneg hd_pos.le (Real.rpow_nonneg specRho_pos.le _)
    linarith

/-- Independent-set upper bound for `liftedPabbarajuZMod`: for `n ≥ 88`, any subset
`S ⊆ (ZMod 8)^(n²)` such that `h(x, y) = false` for all `x, y ∈ S` has cardinality at most
`ρ^(n² / 5000) * 8^(n²)`. -/
theorem indepSet_liftedPabbarajuZMod_le {n : ℕ} (hn : 88 ≤ n) (S : Finset (ZModDomain n))
    (hS : ∀ x ∈ S, ∀ y ∈ S, liftedPabbarajuZMod n (by omega) x y = false) :
    (S.card : ℝ) ≤ specRho ^ ((n : ℝ) ^ 2 / 5000) * (Fintype.card (ZModDomain n) : ℝ) := by
  have hn2 : 2 ≤ n := by omega
  have hd : 0 < M_rowSum n := M_rowSum_pos hn2
  set ε : ℝ := specRho ^ ((n : ℝ) ^ 2 / 5000)
  have hε : 0 ≤ ε := Real.rpow_nonneg specRho_pos.le _
  have hC : (0 : ℝ) < ((8 ^ (n * n) : ℕ) : ℝ) := by positivity
  have hspec : ∀ z : ZModDomain n → ℝ,
      -(M_rowSum n * ε) * ∑ x : ZModDomain n, (z x) ^ 2 ≤
        ∑ x : ZModDomain n, ∑ y : ZModDomain n, z x * M_mat n x y * z y := fun z =>
    rayleigh_ge_of_eigenbasis (M_mat n) tensorChar (M_eig n) hC
      sum_tensorChar_conj_mul (M_mat_mul_tensorChar hn2) (M_eig_ge hn) z
  have hcol : ∀ y : ZModDomain n, ∑ x : ZModDomain n, M_mat n x y = M_rowSum n := fun y => by
    have : ∀ x : ZModDomain n, M_mat n x y = M_mat n y x := fun x => M_mat_symm n x y
    rw [Finset.sum_congr rfl fun x _ => this x]
    exact M_mat_rowSum hn2 y
  have hindep : ∀ x ∈ S, ∀ y ∈ S, M_mat n x y = 0 := fun x hx y hy =>
    M_mat_eq_zero_of_false hn2 (hS x hx y hy)
  exact (lemma_eig_to_independent_set (M_mat n) hd hε (M_mat_rowSum hn2) hcol hspec S hindep).2

end CharacterizingMatrix

end Papers.arxiv_2608_02533
