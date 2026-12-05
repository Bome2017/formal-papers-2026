module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nitin Kenjale and Anuradha S. Garge, "On the Algebraic Structure Underlying the Support Enumerators
of Linear Codes", arXiv:2601.08744 (v1), https://arxiv.org/abs/2601.08744. Original paper copyright
(c) 2026 Nitin Kenjale and Anuradha S. Garge, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_08744/README.md. -/

public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.MacWilliams.Basic

/-!
# Preliminaries: Additive Characters, Code Orthogonality, and MacWilliams' Identity

This module formalizes Section 1.1 ("Preliminaries", lines 99–157) of Nitin Kenjale and
Anuradha S. Garge, *On the Algebraic Structure Underlying the Support Enumerators of Linear Codes*
(`arXiv:2601.08744v1`):

1. **Additive characters over finite fields (lines 112–135)**: primitivity of nontrivial additive
   characters on a field (`addChar_isPrimitive_of_ne_one`), full-field character sums
   (`sum_addChar_eq_ite`), and unit-group character sums (`sum_addChar_units_mul_elem`,
   `sum_addChar_units_mul`).
2. **Code character sums and orthogonality (Lemma 1.1, lines 137–150)**: the character sum
   $S(u) = \sum_{c \in C} \chi(u \cdot c^t)$ (`charSum`) and its dichotomy between `u ∈ C⊥` and
   `u ∉ C⊥` (`charSum_eq_ite`, `charSum_eq_natCard_of_mem_euclideanDual`,
   `charSum_eq_zero_of_notMem_euclideanDual`).
3. **MacWilliams' identity (Theorem 1.2, lines 152–157)**: the homogeneous weight enumerator
   transformation $W_{C^\perp}(x, y) = |C|^{-1} W_C(x + (q - 1)y, x - y)$
   (`macWilliams_identity`, `aeval_macWilliams_identity_rat`).

## Main declarations

* `Papers.arxiv_2601_08744.addChar_isPrimitive_of_ne_one`,
  `Papers.arxiv_2601_08744.sum_addChar_eq_ite`,
  `Papers.arxiv_2601_08744.sum_addChar_units_mul_elem`,
  `Papers.arxiv_2601_08744.sum_addChar_units_mul`.
* `Papers.arxiv_2601_08744.charSum`, `Papers.arxiv_2601_08744.charSum_def`,
  `Papers.arxiv_2601_08744.charSum_eq_sum_subtype`,
  `Papers.arxiv_2601_08744.charSum_eq_ite`,
  `Papers.arxiv_2601_08744.charSum_eq_natCard_of_mem_euclideanDual`,
  `Papers.arxiv_2601_08744.charSum_eq_zero_of_notMem_euclideanDual`.
* `Papers.arxiv_2601_08744.macWilliams_identity`,
  `Papers.arxiv_2601_08744.aeval_macWilliams_identity_rat`.

## Source correspondence

* Section 1.1 (`Support-Identity-Kenjale-Garge.tex`, lines 99–157):
  * Additive character sum identities (lines 120–134):
    `Papers.arxiv_2601_08744.addChar_isPrimitive_of_ne_one`,
    `Papers.arxiv_2601_08744.sum_addChar_eq_ite`,
    `Papers.arxiv_2601_08744.sum_addChar_units_mul_elem`,
    `Papers.arxiv_2601_08744.sum_addChar_units_mul`.
  * Lemma 1.1 (lines 137–150): `Papers.arxiv_2601_08744.charSum`,
    `Papers.arxiv_2601_08744.charSum_eq_ite`,
    `Papers.arxiv_2601_08744.charSum_eq_natCard_of_mem_euclideanDual`,
    `Papers.arxiv_2601_08744.charSum_eq_zero_of_notMem_euclideanDual`.
  * Theorem 1.2 (MacWilliams' theorem, lines 152–157):
    `Papers.arxiv_2601_08744.macWilliams_identity`,
    `Papers.arxiv_2601_08744.aeval_macWilliams_identity_rat`.
-/

public section

open Finset MvPolynomial TauCeti

namespace Papers.arxiv_2601_08744

/-! ### Section 1.1: Additive character sums, code orthogonality, and MacWilliams' identity -/

section Preliminaries

/-- Over a field `F`, any nontrivial additive character `χ ≠ 1` is primitive. -/
theorem addChar_isPrimitive_of_ne_one {F S : Type*} [Field F] [CommMonoid S]
    {χ : AddChar F S} (hχ : χ ≠ 1) : χ.IsPrimitive :=
  AddChar.IsPrimitive.of_ne_one hχ

/-- The character sum of an additive character `χ : AddChar F S` over a finite additive group `F`
with values in an integral domain `S` equals `|F|` if `χ = 1` and `0` if `χ ≠ 1`. -/
theorem sum_addChar_eq_ite {F S : Type*} [AddGroup F] [Fintype F] [CommRing S] [IsDomain S]
    (χ : AddChar F S) [Decidable (χ = 1)] :
    ∑ x : F, χ x = if χ = 1 then (Nat.card F : S) else 0 := by
  split_ifs with hχ
  · rw [AddChar.sum_eq_card_of_eq_one hχ, Nat.card_eq_fintype_card]
  · exact AddChar.sum_eq_zero_of_ne_one hχ

private lemma sum_eq_zero_add_sum_units {F M : Type*} [GroupWithZero F] [Fintype F] [DecidableEq F]
    [AddCommMonoid M] (f : F → M) :
    ∑ a : F, f a = f 0 + ∑ u : Fˣ, f (u : F) := by
  rw [← Finset.insert_erase (Finset.mem_univ (0 : F)),
    Finset.sum_insert (Finset.notMem_erase _ _)]
  congr 1
  refine Finset.sum_bij (fun a ha ↦ Units.mk0 a (Finset.mem_erase.mp ha).1)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by simpa [Units.ext_iff] using h)
    (fun u _ ↦ ⟨(u : F), Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩,
      Units.mk0_val u u.ne_zero⟩)
    (fun _ _ ↦ rfl)

/-- Summing a nontrivial additive character `χ` over `(a : F) * x` for units `a : Fˣ` of a finite
field `F` yields `|F| - 1` when `x = 0` and `-1` when `x ≠ 0`. -/
theorem sum_addChar_units_mul_elem {F S : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CommRing S] [IsDomain S] {χ : AddChar F S} (hχ : χ ≠ 1) (x : F) :
    ∑ a : Fˣ, χ ((a : F) * x) = if x = 0 then (Nat.card F : S) - 1 else -1 := by
  have htot := AddChar.sum_mulShift x (AddChar.IsPrimitive.of_ne_one hχ)
  rw [sum_eq_zero_add_sum_units (fun a : F ↦ χ (a * x)), zero_mul,
    AddChar.map_zero_eq_one, ← Nat.card_eq_fintype_card] at htot
  split_ifs with hx
  · subst hx
    simp only [↓reduceIte] at htot
    exact eq_sub_iff_add_eq'.mpr htot
  · simp only [hx, ↓reduceIte, Nat.cast_zero] at htot
    exact eq_neg_of_add_eq_zero_right htot

/-- For a nontrivial additive character `χ` on a finite field `F`, word `c : ι → F`, and coordinate
`j : ι`, summing `χ ((a : F) * c j)` over `a : Fˣ` gives `|F| - 1` if `c j = 0` and `-1` if
`c j ≠ 0`. -/
theorem sum_addChar_units_mul {ι F S : Type*} [Field F] [Fintype F] [DecidableEq F]
    [CommRing S] [IsDomain S] {χ : AddChar F S} (hχ : χ ≠ 1) (c : ι → F) (j : ι) :
    ∑ a : Fˣ, χ ((a : F) * c j) = if c j = 0 then (Nat.card F : S) - 1 else -1 :=
  sum_addChar_units_mul_elem hχ (c j)

/-- The code character sum $S(u) = \sum_{c \in C} \chi(u \cdot c^t)$ associated to a linear code
`C` over a finite commutative ring `F`, an additive character `χ`, and a vector `u : ι → F`. -/
noncomputable def charSum {ι F S : Type*} [Fintype ι] [CommRing F] [Finite F] [CommRing S]
    (C : LinearCode F ι) (χ : AddChar F S) (u : ι → F) : S :=
  ∑ c ∈ (Set.toFinite (C : Set (ι → F))).toFinset, χ (u ⬝ᵥ c)

/-- Definitional expansion of `Papers.arxiv_2601_08744.charSum` as a finite-set sum. -/
theorem charSum_def {ι F S : Type*} [Fintype ι] [CommRing F] [Finite F] [CommRing S]
    (C : LinearCode F ι) (χ : AddChar F S) (u : ι → F) :
    charSum C χ u = ∑ c ∈ (Set.toFinite (C : Set (ι → F))).toFinset, χ (u ⬝ᵥ c) := by
  rfl

/-- Subtype-sum characterization of `charSum` for any `[Fintype C]` instance. -/
theorem charSum_eq_sum_subtype {ι F S : Type*} [Fintype ι] [CommRing F] [Finite F] [CommRing S]
    (C : LinearCode F ι) [Fintype C] (χ : AddChar F S) (u : ι → F) :
    charSum C χ u = ∑ c : C, χ (u ⬝ᵥ (c : ι → F)) := by
  rw [charSum_def]
  exact Finset.sum_subtype (F := ‹Fintype C›) (Set.toFinite (C : Set (ι → F))).toFinset
    (fun _ ↦ Set.Finite.mem_toFinset _) (fun c ↦ χ (u ⬝ᵥ c))

/-- **Character orthogonality over a linear code** (Lemma 1.1): for a linear code `C`
over a finite field `F` and a nontrivial additive character `χ : AddChar F S` with values in an
integral domain `S`, `charSum C χ u` equals `|C|` if `u ∈ C.euclideanDual` and `0` otherwise. -/
theorem charSum_eq_ite {ι F S : Type*} [Fintype ι] [Field F] [Finite F] [CommRing S] [IsDomain S]
    (C : LinearCode F ι) {χ : AddChar F S} (hχ : χ ≠ 1) (u : ι → F)
    [Decidable (u ∈ C.euclideanDual)] :
    charSum C χ u = if u ∈ C.euclideanDual then (Nat.card C : S) else 0 := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  rw [charSum_eq_sum_subtype]
  simp_rw [dotProduct_comm u]
  rw [C.sum_addChar_dotProduct (AddChar.IsPrimitive.of_ne_one hχ) u, Nat.card_eq_fintype_card]
  congr 1

/-- Branch of Lemma 1.1 when `u ∈ C.euclideanDual`: `charSum C χ u = |C|`. -/
theorem charSum_eq_natCard_of_mem_euclideanDual {ι F S : Type*} [Fintype ι] [Field F] [Finite F]
    [CommRing S] [IsDomain S] (C : LinearCode F ι) {χ : AddChar F S} (hχ : χ ≠ 1) {u : ι → F}
    (hu : u ∈ C.euclideanDual) :
    charSum C χ u = (Nat.card C : S) := by
  classical
  rw [charSum_eq_ite C hχ u]
  simp [hu]

/-- Branch of Lemma 1.1 when `u ∉ C.euclideanDual`: `charSum C χ u = 0`. -/
theorem charSum_eq_zero_of_notMem_euclideanDual {ι F S : Type*} [Fintype ι] [Field F] [Finite F]
    [CommRing S] [IsDomain S] (C : LinearCode F ι) {χ : AddChar F S} (hχ : χ ≠ 1) {u : ι → F}
    (hu : u ∉ C.euclideanDual) :
    charSum C χ u = 0 := by
  classical
  rw [charSum_eq_ite C hχ u]
  simp [hu]

/-- **MacWilliams' identity** for a linear code `C` over a finite field `F` with coefficients in a
characteristic-zero field `K`:
$W_{C^\perp}(x, y) = |C|^{-1} W_C(x + (|F| - 1)y, x - y)$. -/
theorem macWilliams_identity {ι F : Type*} [Fintype ι] [Field F] [Finite F] [DecidableEq F]
    (K : Type*) [Field K] [CharZero K] (C : LinearCode F ι) :
    MvPolynomial.map (Int.castRingHom K) (C.euclideanDual : Set (ι → F)).weightEnumerator =
      (Nat.card C : K)⁻¹ •
        MvPolynomial.aeval
          ![MvPolynomial.X 0 + (Nat.card F - 1 : MvPolynomial (Fin 2) K) * MvPolynomial.X 1,
            MvPolynomial.X 0 - MvPolynomial.X 1]
          (C : Set (ι → F)).weightEnumerator :=
  C.map_weightEnumerator_euclideanDual K

/-- Evaluated form of MacWilliams' identity at `(x, y) : K × K` over a characteristic-zero field
`K`: evaluating `W_{C^\perp}` at `(x, y)` equals `|C|⁻¹` times `W_C` evaluated at
`(x + (|F| - 1) * y, x - y)`. -/
theorem aeval_macWilliams_identity_rat {ι F K : Type*} [Fintype ι] [Field F] [Finite F]
    [DecidableEq F] [Field K] [CharZero K] (C : LinearCode F ι) (x y : K) :
    MvPolynomial.aeval ![x, y] (C.euclideanDual : Set (ι → F)).weightEnumerator =
      (Nat.card C : K)⁻¹ *
        MvPolynomial.aeval ![x + (Nat.card F - 1 : K) * y, x - y]
          (C : Set (ι → F)).weightEnumerator := by
  rw [eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  exact TauCeti.aeval_macWilliams_identity C.natCard_mul_weightEnumerator_euclideanDual x y

end Preliminaries

end Papers.arxiv_2601_08744
