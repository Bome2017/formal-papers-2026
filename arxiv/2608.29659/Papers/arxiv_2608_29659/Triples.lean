module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franz Lemmermeyer, "On the Babylonian
   Division of Trapezoids", arXiv:2608.29659 (v1), https://arxiv.org/abs/2608.29659. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.PythagoreanTriples

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Babylonian and Pythagorean Triples

Formalization of the section on Babylonian and Pythagorean triples from
`trapez.tex` (`arXiv:2608.29659v1`), developed under
standard Lean axioms.

## Main declarations

- `IsNatPythagoreanTriple`, `IsBabylonianTriple`, `IsBabylonianTripleInt`: definitions and API
  for natural-number Pythagorean triples (`x ^ 2 + y ^ 2 = z ^ 2`) and Babylonian triples
  (`a ^ 2 + c ^ 2 = 2 * b ^ 2`) over `ℕ` and `ℤ`, bridged to Mathlib's `PythagoreanTriple`.
- `isBabylonianTripleInt_of_pythagoreanTriple`, `pythagoreanTriple_of_isBabylonianTripleInt`,
  `isBabylonianTriple_of_natPythagoreanTriple`, `natPythagoreanTriple_of_isBabylonianTriple`,
  `pythagoreanBabylonianEquiv`: the exact correspondence `(x, y, z) ↦ (y + x, z, y - x)` and
  its inverse `((a - c) / 2, (a + c) / 2, b)`.
- `pythagorasTriple`, `pythagorasBabylonianTriple`, `platoTriple`, `platoBabylonianTriple`:
  the parametric families of Pythagoras and Plato, their Babylonian transforms, the odd/even
  distinction for Plato's parameter, and the `m = 2` inversion `(4, 3, 5) ↦ (7, 5, 1)`.
- `table1_left_entries`, `table1_right_entries`, `ao17264_side_triangle_inequality`,
  `ao17264_exists_trapezoid`: numerical table verifications and Euclidean feasibility of the
  trapezoidal field on tablet AO 17264.

## Source correspondence

- `trapez.tex` (`arXiv:2608.29659v1`), section "Babylonian and
  Pythagorean Triples" (lines 202-263), including `\label{TabT}` and tablet AO 17264.

## Formalization Notes

- At `m = 2` in Plato's family (`trapez.tex:219-221`, `\label{TabT}` right row 1), the legs `(4, 3)`
  satisfy `y < x` rather than `x < y` (`platoTriple_two_gt`), so `(y - x : ℤ) = -1` and taking
  `|y - x| = 1` reproduces `(7, 5, 1)` from Pythagoras's `m = 1` row; for even `m = 2 * k` with
  `2 ≤ k`, `x < y` holds and the families are disjoint
  (`platoBabylonianTriple_ne_pythagorasBabylonianTriple`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2608_29659

/-! ### Babylonian and Pythagorean triples: definitions and basic API -/

/-- A triple `(x, y, z)` of natural numbers is a Pythagorean triple if `x ^ 2 + y ^ 2 = z ^ 2`. -/
def IsNatPythagoreanTriple (x y z : ℕ) : Prop :=
  x ^ 2 + y ^ 2 = z ^ 2

/-- Unapplied definitional equality for `IsNatPythagoreanTriple`. -/
theorem isNatPythagoreanTriple_def :
    IsNatPythagoreanTriple = fun x y z ↦ x ^ 2 + y ^ 2 = z ^ 2 := by
  funext x y z
  exact propext Iff.rfl

/-- Characterization of `IsNatPythagoreanTriple` as `x ^ 2 + y ^ 2 = z ^ 2`. -/
@[simp, grind =]
theorem isNatPythagoreanTriple_iff (x y z : ℕ) :
    IsNatPythagoreanTriple x y z ↔ x ^ 2 + y ^ 2 = z ^ 2 :=
  Iff.rfl

/-- Underlying equation of a natural-number Pythagorean triple. -/
theorem IsNatPythagoreanTriple.eq {x y z : ℕ} (h : IsNatPythagoreanTriple x y z) :
    x ^ 2 + y ^ 2 = z ^ 2 :=
  h

/-- Symmetry of the legs of a natural-number Pythagorean triple. -/
theorem IsNatPythagoreanTriple.symm {x y z : ℕ} (h : IsNatPythagoreanTriple x y z) :
    IsNatPythagoreanTriple y x z := by
  rw [isNatPythagoreanTriple_iff, add_comm]
  exact h.eq

/-- Commutativity of the legs in `IsNatPythagoreanTriple`. -/
theorem isNatPythagoreanTriple_comm {x y z : ℕ} :
    IsNatPythagoreanTriple x y z ↔ IsNatPythagoreanTriple y x z :=
  ⟨IsNatPythagoreanTriple.symm, IsNatPythagoreanTriple.symm⟩

/-- Equivalence between `IsNatPythagoreanTriple x y z` and Mathlib's `PythagoreanTriple` on
integer casts `(x : ℤ), (y : ℤ), (z : ℤ)`. -/
theorem isNatPythagoreanTriple_iff_pythagoreanTriple {x y z : ℕ} :
    IsNatPythagoreanTriple x y z ↔ PythagoreanTriple (x : ℤ) (y : ℤ) (z : ℤ) := by
  constructor
  · intro h
    change (x : ℤ) * x + (y : ℤ) * y = (z : ℤ) * z
    have hz : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 = (z : ℤ) ^ 2 := by exact_mod_cast h.eq
    linear_combination hz
  · intro h
    rw [isNatPythagoreanTriple_iff]
    have hz : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 = (z : ℤ) ^ 2 := by
      have heq := h.eq
      linear_combination heq
    exact_mod_cast hz

/-- A triple `(a, b, c)` of natural numbers is a Babylonian triple if
`a ^ 2 + c ^ 2 = 2 * b ^ 2`. -/
def IsBabylonianTriple (a b c : ℕ) : Prop :=
  a ^ 2 + c ^ 2 = 2 * b ^ 2

/-- Unapplied definitional equality for `IsBabylonianTriple`. -/
theorem isBabylonianTriple_def :
    IsBabylonianTriple = fun a b c ↦ a ^ 2 + c ^ 2 = 2 * b ^ 2 := by
  funext a b c
  exact propext Iff.rfl

/-- Characterization of `IsBabylonianTriple` as `a ^ 2 + c ^ 2 = 2 * b ^ 2`. -/
@[simp, grind =]
theorem isBabylonianTriple_iff (a b c : ℕ) :
    IsBabylonianTriple a b c ↔ a ^ 2 + c ^ 2 = 2 * b ^ 2 :=
  Iff.rfl

/-- Underlying equation of a Babylonian triple of natural numbers. -/
theorem IsBabylonianTriple.eq {a b c : ℕ} (h : IsBabylonianTriple a b c) :
    a ^ 2 + c ^ 2 = 2 * b ^ 2 :=
  h

/-- Symmetry between the outer entries of a Babylonian triple. -/
theorem IsBabylonianTriple.symm {a b c : ℕ} (h : IsBabylonianTriple a b c) :
    IsBabylonianTriple c b a := by
  rw [isBabylonianTriple_iff, add_comm]
  exact h.eq

/-- Commutativity of the outer entries in `IsBabylonianTriple`. -/
theorem isBabylonianTriple_comm {a b c : ℕ} :
    IsBabylonianTriple a b c ↔ IsBabylonianTriple c b a :=
  ⟨IsBabylonianTriple.symm, IsBabylonianTriple.symm⟩

/-- Outer entries of a Babylonian triple have the same parity. -/
theorem IsBabylonianTriple.parity_eq {a b c : ℕ} (h : IsBabylonianTriple a b c) :
    a % 2 = c % 2 := by
  have hmod : (a ^ 2 + c ^ 2) % 2 = (2 * b ^ 2) % 2 := congr_arg (· % 2) h.eq
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;>
    simp [Nat.add_mod, Nat.pow_mod, ha, hc] at hmod <;>
    omega

/-- A triple `(a, b, c)` of integers is an integer Babylonian triple if
`a ^ 2 + c ^ 2 = 2 * b ^ 2`. -/
def IsBabylonianTripleInt (a b c : ℤ) : Prop :=
  a ^ 2 + c ^ 2 = 2 * b ^ 2

/-- Unapplied definitional equality for `IsBabylonianTripleInt`. -/
theorem isBabylonianTripleInt_def :
    IsBabylonianTripleInt = fun a b c ↦ a ^ 2 + c ^ 2 = 2 * b ^ 2 := by
  funext a b c
  exact propext Iff.rfl

/-- Characterization of `IsBabylonianTripleInt` as `a ^ 2 + c ^ 2 = 2 * b ^ 2`. -/
@[simp, grind =]
theorem isBabylonianTripleInt_iff (a b c : ℤ) :
    IsBabylonianTripleInt a b c ↔ a ^ 2 + c ^ 2 = 2 * b ^ 2 :=
  Iff.rfl

/-- Underlying equation of an integer Babylonian triple. -/
theorem IsBabylonianTripleInt.eq {a b c : ℤ} (h : IsBabylonianTripleInt a b c) :
    a ^ 2 + c ^ 2 = 2 * b ^ 2 :=
  h

/-- Symmetry between the outer entries of an integer Babylonian triple. -/
theorem IsBabylonianTripleInt.symm {a b c : ℤ} (h : IsBabylonianTripleInt a b c) :
    IsBabylonianTripleInt c b a := by
  rw [isBabylonianTripleInt_iff, add_comm]
  exact h.eq

/-- Equivalence between `IsBabylonianTriple` on natural numbers and `IsBabylonianTripleInt` on
their integer casts. -/
theorem isBabylonianTriple_iff_isBabylonianTripleInt {a b c : ℕ} :
    IsBabylonianTriple a b c ↔ IsBabylonianTripleInt (a : ℤ) (b : ℤ) (c : ℤ) := by
  constructor
  · intro h
    rw [isBabylonianTripleInt_iff]
    exact_mod_cast h.eq
  · intro h
    rw [isBabylonianTriple_iff]
    exact_mod_cast h.eq

/-- Outer entries of an integer Babylonian triple have the same parity. -/
theorem IsBabylonianTripleInt.parity_eq {a b c : ℤ} (h : IsBabylonianTripleInt a b c) :
    a % 2 = c % 2 := by
  have hmod : (a ^ 2 + c ^ 2) % 2 = (2 * b ^ 2) % 2 := congr_arg (· % 2) h.eq
  rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
    rcases Int.emod_two_eq_zero_or_one c with hc | hc <;>
    simp [Int.add_emod, sq, Int.mul_emod, ha, hc] at hmod <;>
    omega

/-! ### Correspondence between Pythagorean and Babylonian triples -/

/-- Every integer Pythagorean triple `(x, y, z)` yields the integer Babylonian triple
`(y + x, z, y - x)` via the identity `(y + x) ^ 2 + (y - x) ^ 2 = 2 * z ^ 2`. -/
theorem isBabylonianTripleInt_of_pythagoreanTriple {x y z : ℤ} (h : PythagoreanTriple x y z) :
    IsBabylonianTripleInt (y + x) z (y - x) := by
  rw [isBabylonianTripleInt_iff]
  have heq := h.eq
  linear_combination 2 * heq

/-- Every integer Babylonian triple `(a, b, c)` has `a - c` and `a + c` even and yields the
integer Pythagorean triple `((a - c) / 2, (a + c) / 2, b)`. -/
theorem pythagoreanTriple_of_isBabylonianTripleInt {a b c : ℤ} (h : IsBabylonianTripleInt a b c) :
    2 ∣ a - c ∧ 2 ∣ a + c ∧ PythagoreanTriple ((a - c) / 2) ((a + c) / 2) b := by
  have hpar : a % 2 = c % 2 := h.parity_eq
  have hsub : 2 ∣ a - c := Int.dvd_of_emod_eq_zero (by omega)
  have hadd : 2 ∣ a + c := Int.dvd_of_emod_eq_zero (by omega)
  refine ⟨hsub, hadd, ?_⟩
  obtain ⟨u, hu⟩ := hsub
  obtain ⟨v, hv⟩ := hadd
  have hu' : (a - c) / 2 = u := by rw [hu, Int.mul_ediv_cancel_left _ two_ne_zero]
  have hv' : (a + c) / 2 = v := by rw [hv, Int.mul_ediv_cancel_left _ two_ne_zero]
  rw [hu', hv']
  change u * u + v * v = b * b
  have h4 : 4 * (u * u + v * v) = 4 * (b * b) := by
    have heq := h.eq
    linear_combination 2 * heq - (a - c + 2 * u) * hu - (a + c + 2 * v) * hv
  linarith

/-- Every natural-number Pythagorean triple `(x, y, z)` with `x ≤ y` yields the Babylonian
triple `(y + x, z, y - x)`. -/
theorem isBabylonianTriple_of_natPythagoreanTriple {x y z : ℕ}
    (h : IsNatPythagoreanTriple x y z) (hxy : x ≤ y) :
    IsBabylonianTriple (y + x) z (y - x) := by
  rw [isBabylonianTriple_iff_isBabylonianTripleInt]
  rw [isNatPythagoreanTriple_iff_pythagoreanTriple] at h
  have hz := isBabylonianTripleInt_of_pythagoreanTriple h
  rwa [Nat.cast_add, Nat.cast_sub hxy]

/-- Strict-inequality specialization: if `(x, y, z)` is a natural-number Pythagorean triple
with `x < y`, then `(y + x, z, y - x)` is a Babylonian triple. -/
theorem isBabylonianTriple_of_natPythagoreanTriple_lt {x y z : ℕ}
    (h : IsNatPythagoreanTriple x y z) (hxy : x < y) :
    IsBabylonianTriple (y + x) z (y - x) :=
  isBabylonianTriple_of_natPythagoreanTriple h hxy.le

/-- Every natural-number Babylonian triple `(a, b, c)` with `c ≤ a` has `a - c` and `a + c` even
and yields the natural-number Pythagorean triple `((a - c) / 2, (a + c) / 2, b)`. -/
theorem natPythagoreanTriple_of_isBabylonianTriple {a b c : ℕ}
    (h : IsBabylonianTriple a b c) (hca : c ≤ a) :
    2 ∣ a - c ∧ 2 ∣ a + c ∧ IsNatPythagoreanTriple ((a - c) / 2) ((a + c) / 2) b := by
  have hz := isBabylonianTriple_iff_isBabylonianTripleInt.mp h
  obtain ⟨hsubZ, haddZ, hptZ⟩ := pythagoreanTriple_of_isBabylonianTripleInt hz
  have hsub : 2 ∣ a - c := by
    refine Int.natCast_dvd_natCast.mp ?_
    rwa [Nat.cast_sub hca]
  have hadd : 2 ∣ a + c := by
    refine Int.natCast_dvd_natCast.mp ?_
    push_cast
    exact haddZ
  refine ⟨hsub, hadd, ?_⟩
  rw [isNatPythagoreanTriple_iff_pythagoreanTriple]
  rwa [Int.natCast_ediv, Int.natCast_ediv, Nat.cast_sub hca, Nat.cast_add]

/-- Explicit bijection between natural-number Pythagorean triples `(x, y, z)` satisfying `x ≤ y`
and natural-number Babylonian triples `(a, b, c)` satisfying `c ≤ a`. -/
def pythagoreanBabylonianEquiv :
    {t : ℕ × ℕ × ℕ // IsNatPythagoreanTriple t.1 t.2.1 t.2.2 ∧ t.1 ≤ t.2.1} ≃
      {t : ℕ × ℕ × ℕ // IsBabylonianTriple t.1 t.2.1 t.2.2 ∧ t.2.2 ≤ t.1} where
  toFun t :=
    ⟨(t.1.2.1 + t.1.1, t.1.2.2, t.1.2.1 - t.1.1),
      isBabylonianTriple_of_natPythagoreanTriple t.2.1 t.2.2, by dsimp; omega⟩
  invFun t :=
    ⟨((t.1.1 - t.1.2.2) / 2, (t.1.1 + t.1.2.2) / 2, t.1.2.1),
      (natPythagoreanTriple_of_isBabylonianTriple t.2.1 t.2.2).2.2, by dsimp; omega⟩
  left_inv t := by
    rcases t with ⟨⟨x, y, z⟩, _, hxy⟩
    dsimp only at hxy
    exact Subtype.ext (Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) rfl))
  right_inv t := by
    rcases t with ⟨⟨a, b, c⟩, hbt, hca⟩
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, _⟩ := natPythagoreanTriple_of_isBabylonianTriple hbt hca
    dsimp only at hca hu hv
    exact Subtype.ext (Prod.ext (by dsimp; omega) (Prod.ext rfl (by dsimp; omega)))

/-- Value of `pythagoreanBabylonianEquiv` on underlying triples. -/
@[simp]
theorem pythagoreanBabylonianEquiv_apply
    (t : {t : ℕ × ℕ × ℕ // IsNatPythagoreanTriple t.1 t.2.1 t.2.2 ∧ t.1 ≤ t.2.1}) :
    (pythagoreanBabylonianEquiv t).1 = (t.1.2.1 + t.1.1, t.1.2.2, t.1.2.1 - t.1.1) := by
  dsimp [pythagoreanBabylonianEquiv]

/-- Value of `pythagoreanBabylonianEquiv.symm` on underlying triples. -/
@[simp]
theorem pythagoreanBabylonianEquiv_symm_apply
    (t : {t : ℕ × ℕ × ℕ // IsBabylonianTriple t.1 t.2.1 t.2.2 ∧ t.2.2 ≤ t.1}) :
    (pythagoreanBabylonianEquiv.symm t).1 =
      ((t.1.1 - t.1.2.2) / 2, (t.1.1 + t.1.2.2) / 2, t.1.2.1) := by
  dsimp [pythagoreanBabylonianEquiv]

/-- Explicit bijection between integer Pythagorean triples `(x, y, z)` and integer Babylonian
triples `(a, b, c)`. -/
def pythagoreanBabylonianIntEquiv :
    {t : ℤ × ℤ × ℤ // PythagoreanTriple t.1 t.2.1 t.2.2} ≃
      {t : ℤ × ℤ × ℤ // IsBabylonianTripleInt t.1 t.2.1 t.2.2} where
  toFun t :=
    ⟨(t.1.2.1 + t.1.1, t.1.2.2, t.1.2.1 - t.1.1),
      isBabylonianTripleInt_of_pythagoreanTriple t.2⟩
  invFun t :=
    ⟨((t.1.1 - t.1.2.2) / 2, (t.1.1 + t.1.2.2) / 2, t.1.2.1),
      (pythagoreanTriple_of_isBabylonianTripleInt t.2).2.2⟩
  left_inv t := by
    rcases t with ⟨⟨x, y, z⟩, _⟩
    exact Subtype.ext (Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) rfl))
  right_inv t := by
    rcases t with ⟨⟨a, b, c⟩, hbt⟩
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, _⟩ := pythagoreanTriple_of_isBabylonianTripleInt hbt
    dsimp only at hu hv
    exact Subtype.ext (Prod.ext (by dsimp; omega) (Prod.ext rfl (by dsimp; omega)))

/-! ### Pythagoras's family of Pythagorean and Babylonian triples -/

/-- Pythagoras's parametric family of Pythagorean triples
`(2m + 1, ((2m + 1)^2 - 1) / 2, ((2m + 1)^2 + 1) / 2)`. -/
def pythagorasTriple (m : ℕ) : ℕ × ℕ × ℕ :=
  (2 * m + 1, ((2 * m + 1) ^ 2 - 1) / 2, ((2 * m + 1) ^ 2 + 1) / 2)

/-- Unapplied definitional equality for `pythagorasTriple`. -/
theorem pythagorasTriple_def :
    pythagorasTriple =
      fun m ↦ (2 * m + 1, ((2 * m + 1) ^ 2 - 1) / 2, ((2 * m + 1) ^ 2 + 1) / 2) := by
  funext m
  dsimp [pythagorasTriple]

/-- Simplified polynomial closed form for `pythagorasTriple m`. -/
theorem pythagorasTriple_eq (m : ℕ) :
    pythagorasTriple m = (2 * m + 1, 2 * m ^ 2 + 2 * m, 2 * m ^ 2 + 2 * m + 1) := by
  have h1 : (2 * m + 1) ^ 2 - 1 = 2 * (2 * m ^ 2 + 2 * m) :=
    Nat.sub_eq_of_eq_add (by ring)
  have h2 : (2 * m + 1) ^ 2 + 1 = 2 * (2 * m ^ 2 + 2 * m + 1) := by ring
  dsimp [pythagorasTriple]
  rw [h1, h2, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]

/-- Every member of Pythagoras's family is a natural-number Pythagorean triple. -/
theorem pythagorasTriple_isNatPythagoreanTriple (m : ℕ) :
    IsNatPythagoreanTriple
      (pythagorasTriple m).1 (pythagorasTriple m).2.1 (pythagorasTriple m).2.2 := by
  rw [pythagorasTriple_eq, isNatPythagoreanTriple_iff]
  ring

/-- For `1 ≤ m`, the first leg of `pythagorasTriple m` is strictly smaller than the second. -/
theorem pythagorasTriple_fst_lt_snd {m : ℕ} (hm : 1 ≤ m) :
    (pythagorasTriple m).1 < (pythagorasTriple m).2.1 := by
  rw [pythagorasTriple_eq]
  dsimp
  nlinarith

/-- Babylonian triple associated with `pythagorasTriple m`. -/
def pythagorasBabylonianTriple (m : ℕ) : ℕ × ℕ × ℕ :=
  ((pythagorasTriple m).2.1 + (pythagorasTriple m).1, (pythagorasTriple m).2.2,
    (pythagorasTriple m).2.1 - (pythagorasTriple m).1)

/-- Unapplied definitional equality for `pythagorasBabylonianTriple`. -/
theorem pythagorasBabylonianTriple_def :
    pythagorasBabylonianTriple = fun m ↦
      ((pythagorasTriple m).2.1 + (pythagorasTriple m).1, (pythagorasTriple m).2.2,
        (pythagorasTriple m).2.1 - (pythagorasTriple m).1) := by
  funext m
  dsimp [pythagorasBabylonianTriple]

/-- Closed form for the first entry `2 * m ^ 2 + 4 * m + 1` of `pythagorasBabylonianTriple m`. -/
theorem pythagorasBabylonianTriple_fst (m : ℕ) :
    (pythagorasBabylonianTriple m).1 = 2 * m ^ 2 + 4 * m + 1 := by
  dsimp [pythagorasBabylonianTriple]
  rw [pythagorasTriple_eq]
  dsimp
  ring

/-- Closed form for the middle entry `2 * m ^ 2 + 2 * m + 1` of
`pythagorasBabylonianTriple m`. -/
theorem pythagorasBabylonianTriple_snd (m : ℕ) :
    (pythagorasBabylonianTriple m).2.1 = 2 * m ^ 2 + 2 * m + 1 := by
  dsimp [pythagorasBabylonianTriple]
  rw [pythagorasTriple_eq]

/-- Closed form for the third entry `2 * m ^ 2 - 1` of `pythagorasBabylonianTriple m` when
`1 ≤ m`. -/
theorem pythagorasBabylonianTriple_thd {m : ℕ} (hm : 1 ≤ m) :
    (pythagorasBabylonianTriple m).2.2 = 2 * m ^ 2 - 1 := by
  dsimp [pythagorasBabylonianTriple]
  rw [pythagorasTriple_eq]
  dsimp
  have h1 : 1 ≤ 2 * m ^ 2 := by nlinarith
  zify [h1]
  have hle : 2 * m + 1 ≤ 2 * m ^ 2 + 2 * m := by nlinarith
  zify [hle]
  ring

/-- Closed polynomial form for `pythagorasBabylonianTriple m` when `1 ≤ m`. -/
theorem pythagorasBabylonianTriple_eq {m : ℕ} (hm : 1 ≤ m) :
    pythagorasBabylonianTriple m =
      (2 * m ^ 2 + 4 * m + 1, 2 * m ^ 2 + 2 * m + 1, 2 * m ^ 2 - 1) := by
  ext <;> simp only [pythagorasBabylonianTriple_fst, pythagorasBabylonianTriple_snd,
    pythagorasBabylonianTriple_thd hm]

/-- For `1 ≤ m`, `pythagorasBabylonianTriple m` is a Babylonian triple. -/
theorem pythagorasBabylonianTriple_isBabylonianTriple {m : ℕ} (hm : 1 ≤ m) :
    IsBabylonianTriple (pythagorasBabylonianTriple m).1
      (pythagorasBabylonianTriple m).2.1 (pythagorasBabylonianTriple m).2.2 :=
  isBabylonianTriple_of_natPythagoreanTriple
    (pythagorasTriple_isNatPythagoreanTriple m) (pythagorasTriple_fst_lt_snd hm).le

/-! ### Plato's family of Pythagorean and Babylonian triples -/

/-- Plato's parametric family of Pythagorean triples `(2m, m^2 - 1, m^2 + 1)`. -/
def platoTriple (m : ℕ) : ℕ × ℕ × ℕ :=
  (2 * m, m ^ 2 - 1, m ^ 2 + 1)

/-- Unapplied definitional equality for `platoTriple`. -/
theorem platoTriple_def :
    platoTriple = fun m ↦ (2 * m, m ^ 2 - 1, m ^ 2 + 1) := by
  funext m
  dsimp [platoTriple]

/-- For `1 ≤ m`, `platoTriple m` is a natural-number Pythagorean triple. -/
theorem platoTriple_isNatPythagoreanTriple {m : ℕ} (hm : 1 ≤ m) :
    IsNatPythagoreanTriple (platoTriple m).1 (platoTriple m).2.1 (platoTriple m).2.2 := by
  dsimp [platoTriple]
  rw [isNatPythagoreanTriple_iff]
  have h1 : 1 ≤ m ^ 2 := by nlinarith
  zify [h1]
  ring

/-- For `3 ≤ m`, the first leg of `platoTriple m` is strictly smaller than the second. -/
theorem platoTriple_fst_lt_snd {m : ℕ} (hm : 3 ≤ m) :
    (platoTriple m).1 < (platoTriple m).2.1 := by
  dsimp [platoTriple]
  have h : 2 * m + 1 < m ^ 2 := by nlinarith
  omega

/-- Odd parameters `m = 2k + 1` in Plato's family merely double `pythagorasTriple k`, which is
why even parameters `m = 2k` are used to obtain a distinct Babylonian family. -/
theorem platoTriple_odd_eq_two_mul_pythagorasTriple (k : ℕ) :
    platoTriple (2 * k + 1) =
      (2 * (pythagorasTriple k).1, 2 * (pythagorasTriple k).2.1,
        2 * (pythagorasTriple k).2.2) := by
  rw [pythagorasTriple_eq]
  dsimp [platoTriple]
  have h2 : (2 * k + 1) ^ 2 - 1 = 2 * (2 * k ^ 2 + 2 * k) :=
    Nat.sub_eq_of_eq_add (by ring)
  exact Prod.ext (by ring) (Prod.ext h2 (by ring))

/-- Babylonian triple family arising from Plato's triples for even parameters `m = 2k`:
`(4k^2 + 4k - 1, 4k^2 + 1, 4k^2 - 4k - 1)`. -/
def platoBabylonianTriple (k : ℕ) : ℕ × ℕ × ℕ :=
  (4 * k ^ 2 + 4 * k - 1, 4 * k ^ 2 + 1, 4 * k ^ 2 - 4 * k - 1)

/-- Unapplied definitional equality for `platoBabylonianTriple`. -/
theorem platoBabylonianTriple_def :
    platoBabylonianTriple =
      fun k ↦ (4 * k ^ 2 + 4 * k - 1, 4 * k ^ 2 + 1, 4 * k ^ 2 - 4 * k - 1) := by
  funext k
  dsimp [platoBabylonianTriple]

/-- For `2 ≤ k`, `platoBabylonianTriple k` coincides with the standard Pythagorean-to-Babylonian
transform applied to `platoTriple (2 * k)`. -/
theorem platoBabylonianTriple_eq_transform {k : ℕ} (hk : 2 ≤ k) :
    platoBabylonianTriple k =
      ((platoTriple (2 * k)).2.1 + (platoTriple (2 * k)).1, (platoTriple (2 * k)).2.2,
        (platoTriple (2 * k)).2.1 - (platoTriple (2 * k)).1) := by
  dsimp [platoBabylonianTriple, platoTriple]
  have hsq : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
  have h2k : 2 * (2 * k) = 4 * k := by ring
  rw [hsq, h2k]
  have ha : 4 * k ^ 2 + 4 * k - 1 = (4 * k ^ 2 - 1) + 4 * k := by
    rw [Nat.sub_add_comm (by nlinarith)]
  have hc : 4 * k ^ 2 - 4 * k - 1 = (4 * k ^ 2 - 1) - 4 * k :=
    Nat.sub_right_comm _ _ _
  exact Prod.ext ha (Prod.ext rfl hc)

/-- For `2 ≤ k`, `platoBabylonianTriple k` is a Babylonian triple. -/
theorem platoBabylonianTriple_isBabylonianTriple {k : ℕ} (hk : 2 ≤ k) :
    IsBabylonianTriple (platoBabylonianTriple k).1
      (platoBabylonianTriple k).2.1 (platoBabylonianTriple k).2.2 := by
  rw [platoBabylonianTriple_eq_transform hk]
  exact isBabylonianTriple_of_natPythagoreanTriple
    (platoTriple_isNatPythagoreanTriple (by omega))
    (platoTriple_fst_lt_snd (by omega)).le

/-- For all `k ≥ 2` and `m ≥ 1`, the outer differences `a - c` are `8k` versus `4m + 2`, so the
even-parameter Plato family and Pythagoras family produce disjoint Babylonian triples. -/
theorem platoBabylonianTriple_ne_pythagorasBabylonianTriple {k m : ℕ}
    (hk : 2 ≤ k) (hm : 1 ≤ m) :
    platoBabylonianTriple k ≠ pythagorasBabylonianTriple m := by
  intro h
  have h1 : (platoBabylonianTriple k).1 - (platoBabylonianTriple k).2.2 =
      (pythagorasBabylonianTriple m).1 - (pythagorasBabylonianTriple m).2.2 := by
    rw [h]
  rw [pythagorasBabylonianTriple_eq hm] at h1
  dsimp [platoBabylonianTriple] at h1
  have hc0 : 4 * k ≤ 4 * k ^ 2 := by nlinarith
  have h4k : 4 * k + 1 ≤ 4 * k ^ 2 := by nlinarith
  have hc1 : 1 ≤ 4 * k ^ 2 - 4 * k := by omega
  have ha1 : 1 ≤ 4 * k ^ 2 + 4 * k := by nlinarith
  have hm1 : 1 ≤ 2 * m ^ 2 := by nlinarith
  have hl : (4 * k ^ 2 + 4 * k - 1) - (4 * k ^ 2 - 4 * k - 1) = 4 * (2 * k) := by
    have hle : 4 * k ^ 2 - 4 * k - 1 ≤ 4 * k ^ 2 + 4 * k - 1 := by omega
    zify [hle, ha1, hc1, hc0]
    ring
  have hr : (2 * m ^ 2 + 4 * m + 1) - (2 * m ^ 2 - 1) = 4 * m + 2 := by
    have hle : 2 * m ^ 2 - 1 ≤ 2 * m ^ 2 + 4 * m + 1 := by omega
    zify [hle, hm1]
    ring
  have hmod := congr_arg (· % 4) h1
  rw [hl, hr] at hmod
  omega

/-- At `m = 2`, Plato's triple is `(4, 3, 5)` with `y < x` (`3 < 4`), inverting the `x < y` order
assumed in the general `ℕ` transformation. -/
theorem platoTriple_two_gt :
    platoTriple 2 = (4, 3, 5) ∧ (platoTriple 2).2.1 < (platoTriple 2).1 := by
  dsimp [platoTriple]
  decide

/-- At `m = 2`, `(y + x, z, y - x)` over `ℤ` produces `(7, 5, -1)` whose third entry `-1` is not a
natural number, while reversing `x - y = 4 - 3 = 1` reproduces `(7, 5, 1) =
pythagorasBabylonianTriple 1` (overlapping with the Pythagoras family at `m = 1`). -/
theorem platoTriple_two_babylonian_note :
    IsBabylonianTriple (3 + 4) 5 (4 - 3) ∧
      pythagorasBabylonianTriple 1 = (7, 5, 1) ∧
      IsBabylonianTripleInt ((platoTriple 2).2.1 + (platoTriple 2).1 : ℤ)
        (platoTriple 2).2.2 ((platoTriple 2).2.1 - (platoTriple 2).1 : ℤ) ∧
      ((platoTriple 2).2.1 - (platoTriple 2).1 : ℤ) = -1 ∧
      ¬ ∃ c : ℕ, (c : ℤ) = (platoTriple 2).2.1 - (platoTriple 2).1 := by
  dsimp [platoTriple, pythagorasBabylonianTriple]
  simp only [isBabylonianTriple_iff, isBabylonianTripleInt_iff]
  refine ⟨by norm_num, rfl, by norm_num, by norm_num, ?_⟩
  rintro ⟨c, hc⟩
  omega

/-! ### Sequences of trapezoids and tablet AO 17264 -/

/-- Verification of all five Pythagoras-family entries in the first sequence of trapezoids
(`m = 1..5`): `(3,4,5) ↦ (7,5,1)`, `(5,12,13) ↦ (17,13,7)`, `(7,24,25) ↦ (31,25,17)`,
`(9,40,41) ↦ (49,41,31)`, and `(11,60,61) ↦ (71,61,49)`. -/
theorem table1_left_entries :
    (pythagorasTriple 1 = (3, 4, 5) ∧ pythagorasBabylonianTriple 1 = (7, 5, 1) ∧
      IsNatPythagoreanTriple 3 4 5 ∧ IsBabylonianTriple 7 5 1) ∧
    (pythagorasTriple 2 = (5, 12, 13) ∧ pythagorasBabylonianTriple 2 = (17, 13, 7) ∧
      IsNatPythagoreanTriple 5 12 13 ∧ IsBabylonianTriple 17 13 7) ∧
    (pythagorasTriple 3 = (7, 24, 25) ∧ pythagorasBabylonianTriple 3 = (31, 25, 17) ∧
      IsNatPythagoreanTriple 7 24 25 ∧ IsBabylonianTriple 31 25 17) ∧
    (pythagorasTriple 4 = (9, 40, 41) ∧ pythagorasBabylonianTriple 4 = (49, 41, 31) ∧
      IsNatPythagoreanTriple 9 40 41 ∧ IsBabylonianTriple 49 41 31) ∧
    (pythagorasTriple 5 = (11, 60, 61) ∧ pythagorasBabylonianTriple 5 = (71, 61, 49) ∧
      IsNatPythagoreanTriple 11 60 61 ∧ IsBabylonianTriple 71 61 49) := by
  dsimp [pythagorasBabylonianTriple, pythagorasTriple]
  simp only [isNatPythagoreanTriple_iff, isBabylonianTriple_iff]
  decide

/-- Verification of all five Plato-family entries in the second sequence of trapezoids
(`k = 1..5`, i.e., `m = 2, 4, 6, 8, 10`): `(4,3,5) ↦ (7,5,1)`, `(8,15,17) ↦ (23,17,7)`,
`(12,35,37) ↦ (47,37,23)`, `(16,63,65) ↦ (79,65,47)`, and `(20,99,101) ↦ (119,101,79)`. -/
theorem table1_right_entries :
    (platoTriple 2 = (4, 3, 5) ∧ (3 + 4, 5, 4 - 3) = (7, 5, 1) ∧
      IsNatPythagoreanTriple 4 3 5 ∧ IsBabylonianTriple 7 5 1) ∧
    (platoTriple 4 = (8, 15, 17) ∧ platoBabylonianTriple 2 = (23, 17, 7) ∧
      IsNatPythagoreanTriple 8 15 17 ∧ IsBabylonianTriple 23 17 7) ∧
    (platoTriple 6 = (12, 35, 37) ∧ platoBabylonianTriple 3 = (47, 37, 23) ∧
      IsNatPythagoreanTriple 12 35 37 ∧ IsBabylonianTriple 47 37 23) ∧
    (platoTriple 8 = (16, 63, 65) ∧ platoBabylonianTriple 4 = (79, 65, 47) ∧
      IsNatPythagoreanTriple 16 63 65 ∧ IsBabylonianTriple 79 65 47) ∧
    (platoTriple 10 = (20, 99, 101) ∧ platoBabylonianTriple 5 = (119, 101, 79) ∧
      IsNatPythagoreanTriple 20 99 101 ∧ IsBabylonianTriple 119 101 79) := by
  dsimp [platoTriple, platoBabylonianTriple]
  simp only [isNatPythagoreanTriple_iff, isBabylonianTriple_iff]
  decide

/-- Triangle-inequality verification for the trapezoidal field on tablet AO 17264 with parallel
sides `51`, `213` and legs `135`, `81`: translating the shorter leg onto the longer yields a
nondegenerate Euclidean triangle of side lengths `162`, `135`, and `81`. -/
theorem ao17264_side_triangle_inequality :
    51 < 213 ∧ 213 - 51 = 162 ∧ 81 + 135 > 162 ∧ 162 + 81 > 135 ∧ 135 + 162 > 81 := by
  decide

/-- Explicit coordinate realization in `ℝ × ℝ` of a nondegenerate Euclidean trapezoid with
parallel horizontal sides of lengths `213` and `51`, positive height, and leg lengths `135`
and `81`, matching tablet AO 17264. -/
theorem ao17264_exists_trapezoid :
    ∃ A B C D : ℝ × ℝ,
      A.2 = 0 ∧ B.2 = 0 ∧ B.1 - A.1 = 213 ∧
      C.2 = D.2 ∧ 0 < D.2 ∧ C.1 - D.1 = 51 ∧
      (D.1 - A.1) ^ 2 + (D.2 - A.2) ^ 2 = 135 ^ 2 ∧
      (C.1 - B.1) ^ 2 + (C.2 - B.2) ^ 2 = 81 ^ 2 := by
  refine ⟨(0, 0), (213, 0), (168, 18 * Real.sqrt 14), (117, 18 * Real.sqrt 14), ?_⟩
  refine ⟨rfl, rfl, by norm_num, rfl, by positivity, by norm_num, ?_, ?_⟩
  · have hsq : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by norm_num)
    linear_combination 324 * hsq
  · have hsq : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by norm_num)
    linear_combination 324 * hsq

end Papers.arxiv_2608_29659

end
