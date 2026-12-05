module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassane Bakkaoui, "Unconditional Primality
   Certificates for the Hexagonal 3-smooth Family p = 3m(m+1) + 1: Deterministic Pocklington
   Witnesses and Arithmetic Filters", arXiv:2606.18859 (v1), https://arxiv.org/abs/2606.18859.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Definitions for the Hexagonal $3$-Smooth Pocklington Family

This module defines the centred hexagonal numbers $H(m) = 3m(m + 1) + 1$, the $3$-smooth
subfamily $m(a, b) = 2^a 3^b - 1$, $p(a, b) = H(m(a, b))$, its factored part
$F(a, b) = 2^a 3^{b + 1}$, the logarithmic decimal digit count estimate $D(a, b)$, the Pocklington
witness predicate, and the residue class sets modulo $7$ and $21$ governing divisibility by $7$ and
the cubic character of $7$.

## Main declarations

- `Papers.«arxiv-2606.18859».hexagonalNumber`: the centred hexagonal number $3m(m + 1) + 1$.
- `Papers.«arxiv-2606.18859».subfamilyM`: the $3$-smooth parameter $m(a, b) = 2^a 3^b - 1$.
- `Papers.«arxiv-2606.18859».subfamilyP`: the candidate $p(a, b) = 3m(m + 1) + 1$.
- `Papers.«arxiv-2606.18859».subfamilyF`: the factored divisor $F(a, b) = 2^a 3^{b + 1}$ of
  $p(a, b) - 1$.
- `Papers.«arxiv-2606.18859».digitCountEstimate`: the decimal digit count
  $D(a, b) = \lfloor 2a \log_{10} 2 + (2b + 1) \log_{10} 3 \rfloor + 1$.
- `Papers.«arxiv-2606.18859».IsPocklingtonWitness`: validity of a Pocklington witness $w$ for a
  prime factor $q$ of $n - 1$.
- `Papers.«arxiv-2606.18859».forbiddenMod7Set`: the set
  $\mathcal{F}_7 \subset (\mathbb{Z}/3\mathbb{Z}) \times (\mathbb{Z}/6\mathbb{Z})$ of residue
  classes with $7 \mid p(a, b)$.
- `Papers.«arxiv-2606.18859».invalidW3Mod7Set`: the set $\{(0, 1), (1, 5), (2, 3)\}$ where
  $m(a, b) \equiv 2 \pmod{7}$.
- `Papers.«arxiv-2606.18859».cubicResidueClassesMod21`: the $5$ residue classes modulo $21$ for
  which $7$ is a cubic residue modulo $H(m)$.

## Source correspondence

- `paper_IV.tex` (`\label{def:fam}`, `\label{sec:subfamily}`):
  `hexagonalNumber`, `subfamilyM`, `subfamilyP`, `subfamilyF`, `digitCountEstimate`.
- `paper_IV.tex` (`\label{thm:pock}`): `IsPocklingtonWitness`.
- `paper_IV.tex` (`\label{thm:mod7}`, `\label{thm:w3}`,
  `\label{prop:cubicgen}`): `forbiddenMod7Set`, `invalidW3Mod7Set`, `cubicResidueClassesMod21`.
-/

public section

namespace Papers.arxiv_2606_18859

/-! ### 1. The Centred Hexagonal Family and $3$-Smooth Subfamily -/

/-- The centred hexagonal number $H(m) = 3m(m + 1) + 1 = 3m^2 + 3m + 1 = (m + 1)^3 - m^3$. -/
@[expose] def hexagonalNumber (m : ℕ) : ℕ :=
  3 * m * (m + 1) + 1

/-- Definitional unfolding of `hexagonalNumber`. -/
theorem hexagonalNumber_def (m : ℕ) :
    hexagonalNumber m = 3 * m * (m + 1) + 1 := rfl

/-- Evaluation of `hexagonalNumber` at `0`. -/
@[simp]
theorem hexagonalNumber_zero : hexagonalNumber 0 = 1 := rfl

/-- Evaluation of `hexagonalNumber` at `1`. -/
@[simp]
theorem hexagonalNumber_one : hexagonalNumber 1 = 7 := rfl

/-- Expanded quadratic form $H(m) = 3m^2 + 3m + 1$. -/
theorem hexagonalNumber_eq_sq (m : ℕ) :
    hexagonalNumber m = 3 * m ^ 2 + 3 * m + 1 := by
  rw [hexagonalNumber_def]
  ring

/-- Difference-of-cubes identity $H(m) = (m + 1)^3 - m^3$. -/
theorem hexagonalNumber_eq_sub_cube (m : ℕ) :
    hexagonalNumber m = (m + 1) ^ 3 - m ^ 3 := by
  rw [hexagonalNumber_eq_sq]
  symm
  exact Nat.sub_eq_of_eq_add (by ring)

/-- Every centred hexagonal number is strictly positive. -/
theorem hexagonalNumber_pos (m : ℕ) : 0 < hexagonalNumber m := by
  rw [hexagonalNumber_def]
  omega

/-- For $1 \le m$, $1 < H(m)$. -/
theorem one_lt_hexagonalNumber {m : ℕ} (hm : 1 ≤ m) : 1 < hexagonalNumber m := by
  rw [hexagonalNumber_def]
  nlinarith

/-- Strict monotonicity of $m \mapsto 3m(m + 1) + 1$ on $\mathbb{N}$. -/
theorem hexagonalNumber_strictMono : StrictMono hexagonalNumber := by
  intro m n hmn
  rw [hexagonalNumber_eq_sq, hexagonalNumber_eq_sq]
  nlinarith

/-- For $2 \le m$, $H(m) \ne 7$. -/
theorem hexagonalNumber_ne_seven {m : ℕ} (hm : 2 ≤ m) : hexagonalNumber m ≠ 7 := by
  have hlt : hexagonalNumber 1 < hexagonalNumber m := hexagonalNumber_strictMono (by omega)
  rw [hexagonalNumber_one] at hlt
  omega

/-- The $3$-smooth parameter $m(a, b) = 2^a 3^b - 1$. -/
@[expose] def subfamilyM (a b : ℕ) : ℕ :=
  2 ^ a * 3 ^ b - 1

/-- Definitional unfolding of `subfamilyM`. -/
theorem subfamilyM_def (a b : ℕ) :
    subfamilyM a b = 2 ^ a * 3 ^ b - 1 := rfl

/-- $m(a, b) + 1 = 2^a 3^b$. -/
@[simp]
theorem subfamilyM_add_one (a b : ℕ) :
    subfamilyM a b + 1 = 2 ^ a * 3 ^ b := by
  rw [subfamilyM_def]
  have hpos : 1 ≤ 2 ^ a * 3 ^ b := Nat.mul_pos (Nat.two_pow_pos a) (Nat.pow_pos (by decide))
  omega

/-- For $a, b \ge 1$, $5 \le m(a, b)$. -/
theorem five_le_subfamilyM {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    5 ≤ subfamilyM a b := by
  have ha2 : 2 ^ 1 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) ha
  have hb3 : 3 ^ 1 ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) hb
  have hmul : 6 ≤ subfamilyM a b + 1 := by
    rw [subfamilyM_add_one]
    nlinarith
  omega

/-- For $a, b \ge 1$, $0 < m(a, b)$. -/
theorem subfamilyM_pos {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    0 < subfamilyM a b := by
  have := five_le_subfamilyM ha hb
  omega

/-- The candidate $p(a, b) = 3 m(a, b)(m(a, b) + 1) + 1$ of the hexagonal $3$-smooth family. -/
@[expose] def subfamilyP (a b : ℕ) : ℕ :=
  hexagonalNumber (subfamilyM a b)

/-- Definitional unfolding of `subfamilyP` in terms of `hexagonalNumber` and `subfamilyM`. -/
theorem subfamilyP_def (a b : ℕ) :
    subfamilyP a b = hexagonalNumber (subfamilyM a b) := rfl

/-- Expanded formula $p(a, b) = 3 m(a, b)(m(a, b) + 1) + 1$. -/
theorem subfamilyP_eq (a b : ℕ) :
    subfamilyP a b = 3 * subfamilyM a b * (subfamilyM a b + 1) + 1 :=
  hexagonalNumber_def (subfamilyM a b)

/-- For $a, b \ge 1$, $91 \le p(a, b)$. -/
theorem ninety_one_le_subfamilyP {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    91 ≤ subfamilyP a b := by
  have hm := five_le_subfamilyM ha hb
  rw [subfamilyP_eq]
  nlinarith

/-- For $a, b \ge 1$, $1 < p(a, b)$. -/
theorem one_lt_subfamilyP {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    1 < subfamilyP a b := by
  have := ninety_one_le_subfamilyP ha hb
  omega

/-- For $a, b \ge 1$, $p(a, b) \ne 7$. -/
theorem subfamilyP_ne_seven {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    subfamilyP a b ≠ 7 := by
  have := ninety_one_le_subfamilyP ha hb
  omega

/-- The factored divisor $F(a, b) = 2^a 3^{b + 1}$ of $p(a, b) - 1$. -/
@[expose] def subfamilyF (a b : ℕ) : ℕ :=
  2 ^ a * 3 ^ (b + 1)

/-- Definitional unfolding of `subfamilyF`. -/
theorem subfamilyF_def (a b : ℕ) :
    subfamilyF a b = 2 ^ a * 3 ^ (b + 1) := rfl

/-- $F(a, b)$ is strictly positive. -/
theorem subfamilyF_pos (a b : ℕ) : 0 < subfamilyF a b :=
  Nat.mul_pos (Nat.two_pow_pos a) (Nat.pow_pos (by decide))

/-- Relation $F(a, b) = 3 (m(a, b) + 1)$. -/
theorem subfamilyF_eq_three_mul (a b : ℕ) :
    subfamilyF a b = 3 * (subfamilyM a b + 1) := by
  rw [subfamilyF_def, subfamilyM_add_one, pow_succ']
  ring

/-- The decimal digit count formula
$D(a, b) = \lfloor 2a \log_{10} 2 + (2b + 1) \log_{10} 3 \rfloor + 1$. -/
@[expose] noncomputable def digitCountEstimate (a b : ℕ) : ℕ :=
  ⌊2 * (a : ℝ) * Real.logb 10 2 + (2 * (b : ℝ) + 1) * Real.logb 10 3⌋₊ + 1

/-- Definitional unfolding of `digitCountEstimate`. -/
theorem digitCountEstimate_def (a b : ℕ) :
    digitCountEstimate a b =
      ⌊2 * (a : ℝ) * Real.logb 10 2 + (2 * (b : ℝ) + 1) * Real.logb 10 3⌋₊ + 1 := rfl

/-! ### 2. Pocklington Witness Predicate and Residue Class Sets -/

/-- A natural number $w$ is a valid Pocklington witness for a prime divisor $q$ of $n - 1$ when
$w^{n - 1} \equiv 1 \pmod{n}$ and $w^{(n - 1)/q} - 1$ is invertible in $\mathbb{Z}/n\mathbb{Z}$. -/
@[expose] def IsPocklingtonWitness (n q w : ℕ) : Prop :=
  (w : ZMod n) ^ (n - 1) = 1 ∧ IsUnit ((w : ZMod n) ^ ((n - 1) / q) - 1)

/-- Characterization of `IsPocklingtonWitness`. -/
@[simp]
theorem isPocklingtonWitness_iff (n q w : ℕ) :
    IsPocklingtonWitness n q w ↔
      (w : ZMod n) ^ (n - 1) = 1 ∧ IsUnit ((w : ZMod n) ^ ((n - 1) / q) - 1) :=
  Iff.rfl

/-- Natural-number modular arithmetic characterization of `IsPocklingtonWitness` for $1 \le w$:
$w^{n - 1} \equiv 1 \pmod{n}$ and $\gcd(w^{(n - 1)/q} - 1, n) = 1$. -/
theorem isPocklingtonWitness_iff_nat {n q w : ℕ} (hw : 1 ≤ w) :
    IsPocklingtonWitness n q w ↔
      w ^ (n - 1) ≡ 1 [MOD n] ∧ Nat.Coprime (w ^ ((n - 1) / q) - 1) n := by
  have hpow_pos : 1 ≤ w ^ ((n - 1) / q) := Nat.one_le_pow _ _ hw
  have hcast : ((w ^ ((n - 1) / q) - 1 : ℕ) : ZMod n) = (w : ZMod n) ^ ((n - 1) / q) - 1 := by
    rw [Nat.cast_sub hpow_pos, Nat.cast_pow, Nat.cast_one]
  rw [isPocklingtonWitness_iff, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one,
    ← ZMod.isUnit_iff_coprime, hcast]

/-- The set $\mathcal{F}_7 = \{(0, 2), (0, 3), (1, 0), (1, 1), (2, 4), (2, 5)\} \subset
(\mathbb{Z}/3\mathbb{Z}) \times (\mathbb{Z}/6\mathbb{Z})$ of forbidden residue classes where
$7 \mid p(a, b)$. -/
@[expose] def forbiddenMod7Set : Finset (ZMod 3 × ZMod 6) :=
  {(0, 2), (0, 3), (1, 0), (1, 1), (2, 4), (2, 5)}

/-- Definitional unfolding of `forbiddenMod7Set`. -/
theorem forbiddenMod7Set_def :
    forbiddenMod7Set = {(0, 2), (0, 3), (1, 0), (1, 1), (2, 4), (2, 5)} := rfl

/-- Cardinality $|\mathcal{F}_7| = 6$ (one third of the $18$ classes in
$(\mathbb{Z}/3\mathbb{Z}) \times (\mathbb{Z}/6\mathbb{Z})$). -/
@[simp]
theorem card_forbiddenMod7Set : forbiddenMod7Set.card = 6 := by
  decide

/-- The set $\{(0, 1), (1, 5), (2, 3)\} \subset (\mathbb{Z}/3\mathbb{Z}) \times
(\mathbb{Z}/6\mathbb{Z})$ of residue classes where $m(a, b) \equiv 2 \pmod{7}$ (so $w_3 = 7$ is
invalid). -/
@[expose] def invalidW3Mod7Set : Finset (ZMod 3 × ZMod 6) :=
  {(0, 1), (1, 5), (2, 3)}

/-- Definitional unfolding of `invalidW3Mod7Set`. -/
theorem invalidW3Mod7Set_def :
    invalidW3Mod7Set = {(0, 1), (1, 5), (2, 3)} := rfl

/-- Cardinality of `invalidW3Mod7Set` is $3$. -/
@[simp]
theorem card_invalidW3Mod7Set : invalidW3Mod7Set.card = 3 := by
  decide

/-- The $5$ residue classes $\{0, 2, 10, 18, 20\} \subset \mathbb{Z}/21\mathbb{Z}$ for which $7$
is a cubic residue modulo $p = 3m^2 + 3m + 1$. -/
@[expose] def cubicResidueClassesMod21 : Finset ℕ :=
  {0, 2, 10, 18, 20}

/-- Definitional unfolding of `cubicResidueClassesMod21`. -/
theorem cubicResidueClassesMod21_def :
    cubicResidueClassesMod21 = {0, 2, 10, 18, 20} := rfl

/-- There are $5$ cubic-residue classes modulo $21$. -/
@[simp]
theorem card_cubicResidueClassesMod21 : cubicResidueClassesMod21.card = 5 := by
  decide

end Papers.arxiv_2606_18859
