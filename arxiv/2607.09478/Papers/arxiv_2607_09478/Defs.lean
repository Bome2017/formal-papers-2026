module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pieter Thijs Eendebak, "A divisibility
   theorem for odd $J$-characteristics of two-level designs", arXiv:2607.09478,
   https://arxiv.org/abs/2607.09478v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Order.Units
public import Mathlib.Data.Multiset.Count
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Preliminaries: Two-Level Designs, $J$-Characteristics, and Walsh–Hadamard Identities

This module formalizes Sections 1 and 2 of Pieter Thijs Eendebak, *"A divisibility theorem for
odd $J$-characteristics of two-level designs"* (`arXiv:2607.09478v1` / `arXiv:2607.09478`).

Levels in $\{-1, +1\}$ are represented by the canonical multiplicative unit group `ℤˣ`, runs on a
factor set $\iota$ (specializing to $[n] = \mathrm{Fin}\,n$) by functions `ι → ℤˣ`, and two-level
designs with $N$ runs on $n$ factors by multisets `Multiset (Fin n → ℤˣ)` with row-multiplicity
encoding `rowMultiplicity : Multiset (Fin n → ℤˣ) → (Fin n → ℤˣ) → ℤ`.

## Main declarations

- `Papers.arxiv_2607_09478.walshChar` / `Papers.arxiv_2607_09478.walshCharHom`: Walsh–Hadamard
  character $\chi_s(x) = \prod_{i \in s} x_i \in \{-1, +1\}$ and its bundled group homomorphism.
- `Papers.arxiv_2607_09478.jChar`: signed $J$-characteristic
  $j_f(s) = \sum_{x \in \{-1, +1\}^\iota} f(x)\,\chi_s(x)$ of an integer-valued function $f$.
- `Papers.arxiv_2607_09478.designJChar`, `Papers.arxiv_2607_09478.designAbsJChar`,
  `Papers.arxiv_2607_09478.VanishesAtOrder`, `Papers.arxiv_2607_09478.HasStrength`,
  `Papers.arxiv_2607_09478.IsEvenOddDesign`: signed and unsigned $J$-characteristics of a
  multiset design, vanishing at order $q$ ($J_q \equiv 0$), strength $t$, and strength-$3$
  even–odd designs.
- `Papers.arxiv_2607_09478.rowMultiplicity`: row-multiplicity vector $f(x)$ of a two-level
  design, satisfying $\sum_x f(x) = |A|$ and $j_f(s) = j_A(s)$.
- `Papers.arxiv_2607_09478.sum_walshChar_mul_walshChar` and
  `Papers.arxiv_2607_09478.walshChar_orthogonality`: Walsh–Hadamard subset orthogonality.
- `Papers.arxiv_2607_09478.two_pow_card_mul_apply_eq_sum_jChar` and
  `Papers.arxiv_2607_09478.walshChar_inversion`: integer Walsh–Hadamard inversion formula.

## Source correspondence

- Equation `eq:jchar-intro` (`divisibility_arxiv.tex:64-66`): `designJChar`, `designAbsJChar`,
  `VanishesAtOrder`, `HasStrength`, `IsEvenOddDesign`.
- Equation `eq:chi-jc` (`divisibility_arxiv.tex:99-104`): `walshChar`, `jChar`, `rowMultiplicity`,
  `jChar_rowMultiplicity`, `abs_jChar_le_sum`, `abs_designJChar_le_card`.
- Lemma `lem:orth` / Equation `eq:orth` (`divisibility_arxiv.tex:108-121`):
  `sum_walshChar_mul_walshChar`, `walshChar_orthogonality`.
- Lemma `lem:inv` / Equation `eq:inv` (`divisibility_arxiv.tex:123-139`):
  `two_pow_card_mul_apply_eq_sum_jChar`, `walshChar_inversion`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_09478

/-! ### Walsh–Hadamard characters on $\{-1, +1\}^\iota$ -/

section WalshChar

variable {ι : Type*}

/-- The Walsh–Hadamard character $\chi_s(x) = \prod_{i \in s} x_i \in \{-1, +1\}$ associated to a
finite subset $s \subseteq \iota$ of factors. -/
def walshChar (s : Finset ι) (x : ι → ℤˣ) : ℤˣ :=
  ∏ i ∈ s, x i

lemma walshChar_def (s : Finset ι) (x : ι → ℤˣ) :
    walshChar s x = ∏ i ∈ s, x i := by rfl

@[simp, grind =]
lemma walshChar_empty (x : ι → ℤˣ) : walshChar (∅ : Finset ι) x = 1 := by
  simp [walshChar_def]

@[simp, grind =]
lemma walshChar_singleton (i : ι) (x : ι → ℤˣ) : walshChar {i} x = x i := by
  simp [walshChar_def]

lemma walshChar_insert [DecidableEq ι] {i : ι} {s : Finset ι} (hi : i ∉ s) (x : ι → ℤˣ) :
    walshChar (insert i s) x = x i * walshChar s x := by
  rw [walshChar_def, Finset.prod_insert hi, ← walshChar_def]

@[simp, grind =]
lemma walshChar_one (s : Finset ι) : walshChar s (1 : ι → ℤˣ) = 1 := by
  simp [walshChar_def]

@[simp, grind =]
lemma walshChar_mul (s : Finset ι) (x y : ι → ℤˣ) :
    walshChar s (x * y) = walshChar s x * walshChar s y := by
  simp [walshChar_def, Finset.prod_mul_distrib]

/-- The Walsh–Hadamard character $x \mapsto \chi_s(x)$ bundled as a multiplicative group
homomorphism from $(\{-1, +1\}^\iota, \cdot)$ to $\{-1, +1\}$. -/
def walshCharHom (s : Finset ι) : (ι → ℤˣ) →* ℤˣ where
  toFun := walshChar s
  map_one' := walshChar_one s
  map_mul' := walshChar_mul s

lemma walshCharHom_def (s : Finset ι) :
    (walshCharHom s : (ι → ℤˣ) → ℤˣ) = walshChar s := by rfl

@[simp, grind =]
lemma walshCharHom_apply (s : Finset ι) (x : ι → ℤˣ) :
    walshCharHom s x = walshChar s x := by rfl

lemma walshChar_mul_self (s : Finset ι) (x : ι → ℤˣ) :
    walshChar s x * walshChar s x = 1 :=
  Int.units_mul_self (walshChar s x)

lemma coe_walshChar_mul_self (s : Finset ι) (x : ι → ℤˣ) :
    (walshChar s x : ℤ) * (walshChar s x : ℤ) = 1 :=
  Int.units_coe_mul_self (walshChar s x)

@[simp, grind =]
lemma abs_coe_walshChar (s : Finset ι) (x : ι → ℤˣ) :
    |(walshChar s x : ℤ)| = 1 := by
  rcases Int.units_eq_one_or (walshChar s x) with h | h <;> simp [h]

/-- Evaluating $\chi_s$ at the negated run $-x$ multiplies $\chi_s(x)$ by $(-1)^{|s|}$. -/
lemma walshChar_neg (s : Finset ι) (x : ι → ℤˣ) :
    walshChar s (-x) = (-1 : ℤˣ) ^ s.card * walshChar s x := by
  calc
    walshChar s (-x) = ∏ i ∈ s, (-1 : ℤˣ) * x i := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp
    _ = (∏ _ ∈ s, (-1 : ℤˣ)) * ∏ i ∈ s, x i := Finset.prod_mul_distrib
    _ = (-1 : ℤˣ) ^ s.card * walshChar s x := by simp [walshChar_def]

/-- Integer-coerced parity identity $\chi_s(-x) = (-1)^{|s|}\,\chi_s(x)$. -/
lemma coe_walshChar_neg (s : Finset ι) (x : ι → ℤˣ) :
    (walshChar s (-x) : ℤ) = (-1 : ℤ) ^ s.card * (walshChar s x : ℤ) := by
  rw [walshChar_neg, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

lemma coe_walshChar_eq_prod (s : Finset ι) (x : ι → ℤˣ) :
    (walshChar s x : ℤ) = ∏ i ∈ s, (x i : ℤ) :=
  map_prod (Units.coeHom ℤ) x s

end WalshChar

/-! ### Signed $J$-characteristics of functions on the cube -/

section JChar

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The signed $J$-characteristic $j_f(s) = \sum_{x \in \{-1, +1\}^\iota} f(x)\,\chi_s(x)$ of an
integer-valued function $f$ on the two-level cube. -/
def jChar (f : (ι → ℤˣ) → ℤ) (s : Finset ι) : ℤ :=
  ∑ x : ι → ℤˣ, f x * (walshChar s x : ℤ)

lemma jChar_def (f : (ι → ℤˣ) → ℤ) (s : Finset ι) :
    jChar f s = ∑ x : ι → ℤˣ, f x * (walshChar s x : ℤ) := by rfl

@[simp, grind =]
lemma jChar_zero (s : Finset ι) : jChar (0 : (ι → ℤˣ) → ℤ) s = 0 := by
  simp [jChar_def]

@[simp, grind =]
lemma jChar_empty (f : (ι → ℤˣ) → ℤ) :
    jChar f (∅ : Finset ι) = ∑ x : ι → ℤˣ, f x := by
  simp [jChar_def]

lemma jChar_add (f g : (ι → ℤˣ) → ℤ) (s : Finset ι) :
    jChar (f + g) s = jChar f s + jChar g s := by
  simp only [jChar_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma jChar_sub (f g : (ι → ℤˣ) → ℤ) (s : Finset ι) :
    jChar (f - g) s = jChar f s - jChar g s := by
  simp only [jChar_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

@[simp]
lemma jChar_neg (f : (ι → ℤˣ) → ℤ) (s : Finset ι) :
    jChar (-f) s = -jChar f s := by
  simp only [jChar_def, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-- Triangle-inequality bound $|j_f(s)| \le \sum_x |f(x)|$ for every integer-valued function $f$
on the cube. -/
lemma abs_jChar_le_sum_abs (f : (ι → ℤˣ) → ℤ) (s : Finset ι) :
    |jChar f s| ≤ ∑ x : ι → ℤˣ, |f x| := by
  calc
    |jChar f s| ≤ ∑ x : ι → ℤˣ, |f x * (walshChar s x : ℤ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : ι → ℤˣ, |f x| := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [abs_mul, abs_coe_walshChar, mul_one]

/-- For a non-negative function $f : \{-1, +1\}^\iota \to \mathbb{Z}_{\ge 0}$, every signed
$J$-characteristic satisfies $|j_f(s)| \le \sum_x f(x)$. -/
theorem abs_jChar_le_sum {f : (ι → ℤˣ) → ℤ} (hf : ∀ x, 0 ≤ f x) (s : Finset ι) :
    |jChar f s| ≤ ∑ x : ι → ℤˣ, f x := by
  refine (abs_jChar_le_sum_abs f s).trans_eq ?_
  exact Finset.sum_congr rfl fun x _ ↦ abs_of_nonneg (hf x)

end JChar

/-! ### Two-level designs as multisets of runs and row-multiplicity encoding -/

section Designs

/-- The signed $J$-characteristic $j_A(s) = \sum_{r \in A} \prod_{i \in s} r_i$ of a two-level
design $A$ on $n$ factors, represented as a multiset of runs in $\{-1, +1\}^n$. -/
def designJChar {n : ℕ} (A : Multiset (Fin n → ℤˣ)) (s : Finset (Fin n)) : ℤ :=
  (A.map fun r ↦ (walshChar s r : ℤ)).sum

lemma designJChar_def {n : ℕ} (A : Multiset (Fin n → ℤˣ)) (s : Finset (Fin n)) :
    designJChar A s = (A.map fun r ↦ (walshChar s r : ℤ)).sum := by rfl

@[simp, grind =]
lemma designJChar_zero {n : ℕ} (s : Finset (Fin n)) :
    designJChar (0 : Multiset (Fin n → ℤˣ)) s = 0 := by
  simp [designJChar_def]

@[simp, grind =]
lemma designJChar_cons {n : ℕ} (r : Fin n → ℤˣ) (A : Multiset (Fin n → ℤˣ))
    (s : Finset (Fin n)) :
    designJChar (r ::ₘ A) s = (walshChar s r : ℤ) + designJChar A s := by
  simp [designJChar_def]

@[simp, grind =]
lemma designJChar_add {n : ℕ} (A B : Multiset (Fin n → ℤˣ)) (s : Finset (Fin n)) :
    designJChar (A + B) s = designJChar A s + designJChar B s := by
  simp [designJChar_def]

@[simp, grind =]
lemma designJChar_empty {n : ℕ} (A : Multiset (Fin n → ℤˣ)) :
    designJChar A ∅ = (A.card : ℤ) := by
  simp [designJChar_def]

/-- The unsigned $J$-characteristic $J(s) = |j(s)|$ of a two-level design $A$. -/
def designAbsJChar {n : ℕ} (A : Multiset (Fin n → ℤˣ)) (s : Finset (Fin n)) : ℤ :=
  |designJChar A s|

lemma designAbsJChar_def {n : ℕ} (A : Multiset (Fin n → ℤˣ)) (s : Finset (Fin n)) :
    designAbsJChar A s = |designJChar A s| := by rfl

@[simp, grind =]
lemma designAbsJChar_eq_zero_iff {n : ℕ} (A : Multiset (Fin n → ℤˣ)) (s : Finset (Fin n)) :
    designAbsJChar A s = 0 ↔ designJChar A s = 0 := by
  rw [designAbsJChar_def, abs_eq_zero]

/-- Order-$q$ vanishing $J_q \equiv 0$: every $q$-element subset $s \subseteq [n]$ has vanishing
$J$-characteristic $j_A(s) = 0$. -/
def VanishesAtOrder {n : ℕ} (A : Multiset (Fin n → ℤˣ)) (q : ℕ) : Prop :=
  ∀ s : Finset (Fin n), s.card = q → designJChar A s = 0

@[simp, grind =]
lemma vanishesAtOrder_iff {n : ℕ} (A : Multiset (Fin n → ℤˣ)) (q : ℕ) :
    VanishesAtOrder A q ↔ ∀ s : Finset (Fin n), s.card = q → designJChar A s = 0 := by
  rfl

/-- A two-level design $A$ has strength $t$ when $J_1 \equiv \dots \equiv J_t \equiv 0$. -/
def HasStrength {n : ℕ} (A : Multiset (Fin n → ℤˣ)) (t : ℕ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → q ≤ t → VanishesAtOrder A q

@[simp, grind =]
lemma hasStrength_iff {n : ℕ} (A : Multiset (Fin n → ℤˣ)) (t : ℕ) :
    HasStrength A t ↔ ∀ q : ℕ, 1 ≤ q → q ≤ t → VanishesAtOrder A q := by
  rfl

lemma hasStrength_iff_card {n : ℕ} (A : Multiset (Fin n → ℤˣ)) (t : ℕ) :
    HasStrength A t ↔ ∀ s : Finset (Fin n), 1 ≤ s.card → s.card ≤ t → designJChar A s = 0 := by
  constructor
  · intro h s hs1 hst
    exact h s.card hs1 hst s rfl
  · intro h q hq1 hqt s hs
    exact h s (hs ▸ hq1) (hs ▸ hqt)

lemma HasStrength.mono {n : ℕ} {A : Multiset (Fin n → ℤˣ)} {t₁ t₂ : ℕ}
    (h : HasStrength A t₂) (hle : t₁ ≤ t₂) : HasStrength A t₁ :=
  fun q hq1 hqt1 ↦ h q hq1 (hqt1.trans hle)

/-- A strength-$3$ even–odd design is a two-level strength-$3$ design carrying both a nonzero
positive-even-order $J$-characteristic and a nonzero odd-order $J$-characteristic. -/
def IsEvenOddDesign {n : ℕ} (A : Multiset (Fin n → ℤˣ)) : Prop :=
  HasStrength A 3 ∧
    (∃ s : Finset (Fin n), s ≠ ∅ ∧ Even s.card ∧ designJChar A s ≠ 0) ∧
    (∃ s : Finset (Fin n), Odd s.card ∧ designJChar A s ≠ 0)

@[simp, grind =]
lemma isEvenOddDesign_iff {n : ℕ} (A : Multiset (Fin n → ℤˣ)) :
    IsEvenOddDesign A ↔
      HasStrength A 3 ∧
        (∃ s : Finset (Fin n), s ≠ ∅ ∧ Even s.card ∧ designJChar A s ≠ 0) ∧
        (∃ s : Finset (Fin n), Odd s.card ∧ designJChar A s ≠ 0) := by
  rfl

/-- The row-multiplicity vector $f_A : \{-1, +1\}^n \to \mathbb{Z}$ encoding a two-level design
$A$, where $f_A(x) \ge 0$ counts the multiplicity of run $x$ in $A$. -/
def rowMultiplicity {n : ℕ} (A : Multiset (Fin n → ℤˣ)) (x : Fin n → ℤˣ) : ℤ :=
  (A.count x : ℤ)

lemma rowMultiplicity_def {n : ℕ} (A : Multiset (Fin n → ℤˣ)) :
    rowMultiplicity A = fun x ↦ (A.count x : ℤ) := by rfl

@[simp, grind =]
lemma rowMultiplicity_apply {n : ℕ} (A : Multiset (Fin n → ℤˣ)) (x : Fin n → ℤˣ) :
    rowMultiplicity A x = (A.count x : ℤ) := by rfl

lemma rowMultiplicity_nonneg {n : ℕ} (A : Multiset (Fin n → ℤˣ)) (x : Fin n → ℤˣ) :
    0 ≤ rowMultiplicity A x :=
  Nat.cast_nonneg (A.count x)

/-- The row-multiplicity vector sums over $\{-1, +1\}^n$ to the run count $|A|$. -/
theorem sum_rowMultiplicity {n : ℕ} (A : Multiset (Fin n → ℤˣ)) :
    (∑ x : Fin n → ℤˣ, rowMultiplicity A x) = (A.card : ℤ) := by
  simp only [rowMultiplicity_apply, ← Nat.cast_sum]
  congr 1
  simp

/-- Computing $j_f(s)$ from the row-multiplicity vector $f = \mathrm{rowMultiplicity}\,A$ agrees
with the run-sum definition $j_A(s)$ on the multiset $A$. -/
@[simp, grind =]
theorem jChar_rowMultiplicity {n : ℕ} (A : Multiset (Fin n → ℤˣ)) (s : Finset (Fin n)) :
    jChar (rowMultiplicity A) s = designJChar A s := by
  rw [jChar_def, designJChar_def,
    Finset.sum_multiset_map_count A fun x : Fin n → ℤˣ ↦ (walshChar s x : ℤ)]
  simp only [rowMultiplicity_apply, nsmul_eq_mul]
  symm
  refine Finset.sum_subset (Finset.subset_univ A.toFinset) fun x _ hx ↦ ?_
  rw [Multiset.mem_toFinset, ← Multiset.count_eq_zero] at hx
  simp [hx]

/-- Every signed $J$-characteristic of a two-level design $A$ satisfies $|j_A(s)| \le |A|$. -/
theorem abs_designJChar_le_card {n : ℕ} (A : Multiset (Fin n → ℤˣ)) (s : Finset (Fin n)) :
    |designJChar A s| ≤ (A.card : ℤ) := by
  rw [← jChar_rowMultiplicity, ← sum_rowMultiplicity]
  exact abs_jChar_le_sum (rowMultiplicity_nonneg A) s

end Designs

/-! ### Walsh–Hadamard orthogonality and inversion over $\mathbb{Z}$ -/

section OrthogonalityAndInversion

private lemma one_add_mul_units_int (u v : ℤˣ) :
    (1 : ℤ) + (u : ℤ) * (v : ℤ) = if u = v then 2 else 0 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;> decide

/-- Subset orthogonality of Walsh–Hadamard characters over any finite factor set $\iota$:
$\sum_{s \subseteq \iota} \chi_s(x)\,\chi_s(y) = 2^{|\iota|}$ if $x = y$, and $0$ otherwise. -/
theorem sum_walshChar_mul_walshChar {ι : Type*} [Fintype ι] (x y : ι → ℤˣ) :
    (∑ s : Finset ι, (walshChar s x : ℤ) * (walshChar s y : ℤ)) =
      if x = y then (2 : ℤ) ^ Fintype.card ι else 0 := by
  classical
  have hprod :
      (∑ s : Finset ι, (walshChar s x : ℤ) * (walshChar s y : ℤ)) =
        ∏ i : ι, ((1 : ℤ) + (x i : ℤ) * (y i : ℤ)) := by
    simp_rw [coe_walshChar_eq_prod, ← Finset.prod_mul_distrib]
    rw [← Finset.powerset_univ, ← Finset.prod_one_add]
  rw [hprod]
  split_ifs with hxy
  · subst hxy
    simp
  · have hne : ∃ i : ι, x i ≠ y i := by
      by_contra! hall
      exact hxy (funext hall)
    obtain ⟨i, hi⟩ := hne
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [one_add_mul_units_int, hi]

/-- Subset orthogonality of Walsh–Hadamard characters on $\{-1, +1\}^n$:
$\sum_{s \subseteq [n]} \chi_s(x)\,\chi_s(y)$ equals $2^n$ when $x = y$ and $0$ when $x \ne y$. -/
theorem walshChar_orthogonality {n : ℕ} (x y : Fin n → ℤˣ) :
    (∑ s : Finset (Fin n), (walshChar s x : ℤ) * (walshChar s y : ℤ)) =
      if x = y then (2 : ℤ) ^ n else 0 := by
  simpa [Fintype.card_fin] using sum_walshChar_mul_walshChar x y

/-- Integer Walsh–Hadamard inversion over any finite factor set $\iota$: for every
$f : \{-1, +1\}^\iota \to \mathbb{Z}$ and $x \in \{-1, +1\}^\iota$,
$2^{|\iota|}\,f(x) = \sum_{s \subseteq \iota} j_f(s)\,\chi_s(x)$. -/
theorem two_pow_card_mul_apply_eq_sum_jChar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℤˣ) → ℤ) (x : ι → ℤˣ) :
    (2 : ℤ) ^ Fintype.card ι * f x =
      ∑ s : Finset ι, jChar f s * (walshChar s x : ℤ) := by
  calc
    (2 : ℤ) ^ Fintype.card ι * f x
        = ∑ y : ι → ℤˣ, f y * (if y = x then (2 : ℤ) ^ Fintype.card ι else 0) := by
          simp [mul_comm]
    _ = ∑ y : ι → ℤˣ, f y * ∑ s : Finset ι, (walshChar s y : ℤ) * (walshChar s x : ℤ) := by
          simp_rw [sum_walshChar_mul_walshChar]
    _ = ∑ y : ι → ℤˣ, ∑ s : Finset ι, f y * ((walshChar s y : ℤ) * (walshChar s x : ℤ)) := by
          simp_rw [Finset.mul_sum]
    _ = ∑ s : Finset ι, ∑ y : ι → ℤˣ, (f y * (walshChar s y : ℤ)) * (walshChar s x : ℤ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          ring
    _ = ∑ s : Finset ι, jChar f s * (walshChar s x : ℤ) := by
          simp_rw [← Finset.sum_mul, ← jChar_def]

/-- Integer Walsh–Hadamard inversion on $\{-1, +1\}^n$: for every
$f : \{-1, +1\}^n \to \mathbb{Z}$ and every $x \in \{-1, +1\}^n$,
$2^n\,f(x) = \sum_{s \subseteq [n]} j_f(s)\,\chi_s(x)$. -/
theorem walshChar_inversion {n : ℕ} (f : (Fin n → ℤˣ) → ℤ) (x : Fin n → ℤˣ) :
    (2 : ℤ) ^ n * f x = ∑ s : Finset (Fin n), jChar f s * (walshChar s x : ℤ) := by
  simpa [Fintype.card_fin] using two_pow_card_mul_apply_eq_sum_jChar f x

end OrthogonalityAndInversion

end Papers.arxiv_2607_09478
