module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nicolas Bonneel, David Coeurjolly, and Victor Ostromoukhov, "Perfectly equidistributed
Quasi-Monte Carlo sequences from Artin-Schreier polynomials", arXiv:2607.15141 (v1),
https://arxiv.org/abs/2607.15141v1. Original paper copyright (c) 2026 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.FieldTheory.Galois.ArtinSchreier
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Consecutive Polynomials and Artin-Schreier Irreducible Polynomials over `GF(b)`

This module formalizes the polynomial foundations from Sections 1, 3, 6, and 7.2 of
Bonneel, Coeurjolly, and Ostromoukhov (arXiv:2607.15141v1):

1. **Consecutive polynomials** (`shiftedPoly`, `ConsecutivePolyFamily`): families of monic
   degree-$e$ polynomials $p_i(x) = p(x) + c_i$ over a commutative ring $R$ that differ only
   by distinct constant shifts $c_i$.
2. **Artin-Schreier polynomials** (`artinSchreierBasePoly`, `artinSchreierPoly`,
   `artinSchreierFamily`): the polynomials $p_c(x) = x^b - x + c$ over $\mathrm{GF}(b) =
   \mathtt{ZMod}\ b$ for prime $b$, their sign-convention bridge to
   `Polynomial.artinSchreier` (`artinSchreierPoly_eq_artinSchreier`), their translation
   invariance under $x \mapsto x + a$, the irreducibility criterion $p_c(x)$ is irreducible
   over $\mathrm{GF}(b)$ iff $c \neq 0$ deduced from `Polynomial.irreducible_artinSchreier_iff`,
   and the concrete base-$5$ irreducible family $x^5 + 4x + c$ ($c \in \{1, 2, 3, 4\}$) from
   Section 3.
3. **Maximality of $s = b - 1$ for degree $e > 1$ vs. $s = b$ for degree $e = 1$**
   (`card_consecutive_irreducible_le_sub_one_of_poly`,
   `card_consecutive_irreducible_le_sub_one`, `affineFamily`,
   `irreducible_affineFamily_poly`): any consecutive family of irreducible polynomials of
   degree $e > 1$ over $\mathrm{GF}(b)$ has size at most $b - 1$ because the constant shift
   $c = -p(0)$ has root $0$, whereas the degree-$1$ affine family $x + c$ achieves size $b$.

## Main declarations

* `Papers.arxiv_2607_15141.shiftedPoly`: the constant-shifted polynomial $p(x) + c$.
* `Papers.arxiv_2607_15141.ConsecutivePolyFamily`: an $s$-tuple of distinct consecutive monic
  polynomials $p(x) + c_i$ of degree $e \ge 1$.
* `Papers.arxiv_2607_15141.artinSchreierBasePoly`: the base polynomial
  $x^b - x \in (\mathtt{ZMod}\ b)[X]$.
* `Papers.arxiv_2607_15141.artinSchreierPoly`: the Artin-Schreier polynomial
  $x^b - x + c \in (\mathtt{ZMod}\ b)[X]$.
* `Papers.arxiv_2607_15141.artinSchreierPoly_eq_artinSchreier`: bridge between
  `artinSchreierPoly b c` and `Polynomial.artinSchreier b (-c)`.
* `Papers.arxiv_2607_15141.comp_X_add_C_artinSchreierPoly`: translation invariance
  $p_c(x + a) = p_c(x)$ in $(\mathtt{ZMod}\ b)[X]$ for prime $b$.
* `Papers.arxiv_2607_15141.irreducible_artinSchreierPoly_iff`: $x^b - x + c$ is irreducible
  over $\mathtt{ZMod}\ b$ if and only if $c \neq 0$.
* `Papers.arxiv_2607_15141.irreducible_artinSchreierPoly`: irreducibility of $x^b - x + c$
  over $\mathtt{ZMod}\ b$ for prime $b$ and $c \neq 0$.
* `Papers.arxiv_2607_15141.artinSchreierFamily`: the $(b - 1)$-dimensional consecutive family
  of irreducible Artin-Schreier polynomials of degree $b$.
* `Papers.arxiv_2607_15141.card_consecutive_irreducible_le_sub_one_of_poly`: sharp upper bound
  $s \le b - 1$ for any degree-$> 1$ base polynomial over $\mathtt{ZMod}\ b$ and injective shifts.
* `Papers.arxiv_2607_15141.card_consecutive_irreducible_le_sub_one`: sharp upper bound
  $s \le b - 1$ on any `ConsecutivePolyFamily` of irreducible polynomials of degree $e > 1$ over
  $\mathtt{ZMod}\ b$.
* `Papers.arxiv_2607_15141.affineFamily`: the $b$-dimensional consecutive family of
  irreducible degree-$1$ affine polynomials $x + c$ over $\mathtt{ZMod}\ b$.

## Source correspondence

* Section 1, lines 235–237 & Section 6, lines 708–710: `artinSchreierPoly`,
  `irreducible_artinSchreierPoly`, `artinSchreierFamily`,
  `irreducible_artinSchreierFamily_poly`, `card_consecutive_irreducible_le_sub_one_of_poly`,
  `card_consecutive_irreducible_le_sub_one`.
* Section 3, lines 295, 303–305: `shiftedPoly`, `ConsecutivePolyFamily`,
  `irreducible_base5_example`.
* Section 7.2, line 847: `affineFamily`, `irreducible_affineFamily_poly`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_15141

open Polynomial

/-! ### Consecutive Polynomials -/

section CommRing

variable {R : Type*} [CommRing R]

/-- The polynomial `p(X) + c` obtained by shifting a base polynomial `p : R[X]` by a
constant `c : R`. -/
noncomputable def shiftedPoly (p : R[X]) (c : R) : R[X] := p + C c

theorem shiftedPoly_def (p : R[X]) (c : R) : shiftedPoly p c = p + C c := by rfl

@[simp, grind =]
theorem shiftedPoly_zero (p : R[X]) : shiftedPoly p 0 = p := by simp [shiftedPoly]

theorem shiftedPoly_add (p : R[X]) (c₁ c₂ : R) :
    shiftedPoly (shiftedPoly p c₁) c₂ = shiftedPoly p (c₁ + c₂) := by
  simp [shiftedPoly, add_assoc]

/-- Two shifted polynomials with the same base polynomial differ by a constant polynomial. -/
theorem shiftedPoly_sub_shiftedPoly (p : R[X]) (c₁ c₂ : R) :
    shiftedPoly p c₁ - shiftedPoly p c₂ = C (c₁ - c₂) := by
  rw [shiftedPoly, shiftedPoly, map_sub]; ring

@[simp, grind =]
theorem coeff_zero_shiftedPoly (p : R[X]) (c : R) :
    (shiftedPoly p c).coeff 0 = p.coeff 0 + c := by simp [shiftedPoly]

theorem coeff_shiftedPoly_of_pos (p : R[X]) (c : R) {k : ℕ} (hk : 0 < k) :
    (shiftedPoly p c).coeff k = p.coeff k := by
  rw [shiftedPoly, coeff_add, coeff_C_of_ne_zero (Nat.ne_of_gt hk), add_zero]

@[simp, grind =]
theorem eval_shiftedPoly (p : R[X]) (c x : R) :
    (shiftedPoly p c).eval x = p.eval x + c := by simp [shiftedPoly]

/-- Shifting a polynomial of degree at least `1` by a constant preserves its `natDegree`. -/
theorem natDegree_shiftedPoly {p : R[X]} (hp : 1 ≤ p.natDegree) (c : R) :
    (shiftedPoly p c).natDegree = p.natDegree := by
  rw [shiftedPoly]
  exact natDegree_add_eq_left_of_natDegree_lt (natDegree_C c ▸ hp)

/-- Shifting a monic polynomial of degree at least `1` by a constant preserves monicity. -/
theorem monic_shiftedPoly {p : R[X]} (hmon : p.Monic) (hp : 1 ≤ p.natDegree) (c : R) :
    (shiftedPoly p c).Monic := by
  rw [shiftedPoly]
  refine hmon.add_of_left (degree_C_le.trans_lt ?_)
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  rw [degree_eq_natDegree hp0]
  exact WithBot.coe_lt_coe.mpr hp

/-- The constant shift map `c ↦ shiftedPoly p c` is injective for any base polynomial `p`. -/
theorem shiftedPoly_injective (p : R[X]) : Function.Injective (shiftedPoly p) := by
  intro c₁ c₂ h
  have h0 : (shiftedPoly p c₁).coeff 0 = (shiftedPoly p c₂).coeff 0 := by rw [h]
  simpa using h0

end CommRing

/-- An `s`-tuple of distinct consecutive monic polynomials `p_i(X) = p(X) + c_i` of degree
`e ≥ 1` over a commutative ring `R`. -/
structure ConsecutivePolyFamily (R : Type*) [CommRing R] (s e : ℕ) where
  /-- The shared monic base polynomial `p(X)` of degree `e`. -/
  basePoly : R[X]
  /-- The base polynomial is monic. -/
  monic_basePoly : basePoly.Monic
  /-- The base polynomial has degree `e`. -/
  natDegree_basePoly : basePoly.natDegree = e
  /-- The common degree `e` is at least `1`. -/
  one_le_deg : 1 ≤ e
  /-- The constant shift `c_i` for each family index `i : Fin s`. -/
  shift : Fin s → R
  /-- Distinct indices have distinct constant shifts. -/
  injective_shift : Function.Injective shift

section ConsecutivePolyFamily

variable {R : Type*} [CommRing R] {s e : ℕ}

/-- The `i`-th polynomial `p_i(X) = p(X) + c_i` of a consecutive polynomial family. -/
noncomputable def ConsecutivePolyFamily.poly (F : ConsecutivePolyFamily R s e) (i : Fin s) :
    R[X] :=
  shiftedPoly F.basePoly (F.shift i)

theorem ConsecutivePolyFamily.poly_def (F : ConsecutivePolyFamily R s e) (i : Fin s) :
    F.poly i = shiftedPoly F.basePoly (F.shift i) := by rfl

/-- Every polynomial in a `ConsecutivePolyFamily` is monic. -/
@[simp]
theorem ConsecutivePolyFamily.monic_poly (F : ConsecutivePolyFamily R s e) (i : Fin s) :
    (F.poly i).Monic := by
  rw [ConsecutivePolyFamily.poly_def]
  exact monic_shiftedPoly F.monic_basePoly (F.natDegree_basePoly.symm ▸ F.one_le_deg) (F.shift i)

/-- Every polynomial in a `ConsecutivePolyFamily` has degree `e`. -/
@[simp]
theorem ConsecutivePolyFamily.natDegree_poly (F : ConsecutivePolyFamily R s e) (i : Fin s) :
    (F.poly i).natDegree = e := by
  rw [ConsecutivePolyFamily.poly_def,
    natDegree_shiftedPoly (F.natDegree_basePoly.symm ▸ F.one_le_deg), F.natDegree_basePoly]

/-- The member polynomials of a `ConsecutivePolyFamily` are pairwise distinct. -/
theorem ConsecutivePolyFamily.poly_injective (F : ConsecutivePolyFamily R s e) :
    Function.Injective F.poly := by
  intro i₁ i₂ h
  rw [ConsecutivePolyFamily.poly_def, ConsecutivePolyFamily.poly_def] at h
  exact F.injective_shift (shiftedPoly_injective F.basePoly h)

end ConsecutivePolyFamily

/-! ### Artin-Schreier Polynomials over `ZMod b` -/

/-- The unshifted Artin-Schreier base polynomial `X^b - X` in `(ZMod b)[X]`. -/
noncomputable def artinSchreierBasePoly (b : ℕ) : (ZMod b)[X] := X ^ b - X

theorem artinSchreierBasePoly_def (b : ℕ) : artinSchreierBasePoly b = X ^ b - X := by rfl

/-- The Artin-Schreier polynomial `p_c(X) = X^b - X + c` in `(ZMod b)[X]`. -/
noncomputable def artinSchreierPoly (b : ℕ) (c : ZMod b) : (ZMod b)[X] := X ^ b - X + C c

theorem artinSchreierPoly_def (b : ℕ) (c : ZMod b) :
    artinSchreierPoly b c = X ^ b - X + C c := by rfl

/-- The Artin-Schreier polynomial `X^b - X + c` is the shift of `artinSchreierBasePoly b`
by `c`. -/
theorem artinSchreierPoly_eq_shiftedPoly (b : ℕ) (c : ZMod b) :
    artinSchreierPoly b c = shiftedPoly (artinSchreierBasePoly b) c := by rfl

/-- Bridge between the `+ c` sign convention `artinSchreierPoly b c = X^b - X + C c` and the
canonical `Polynomial.artinSchreier b (-c) = X^b - X - C (-c)`. -/
theorem artinSchreierPoly_eq_artinSchreier (b : ℕ) (c : ZMod b) :
    artinSchreierPoly b c = Polynomial.artinSchreier b (-c) := by
  rw [artinSchreierPoly_def, Polynomial.artinSchreier_def, map_neg, sub_neg_eq_add]

section PrimeBase

variable (b : ℕ) [Fact b.Prime]

/-- For prime `b`, the Artin-Schreier base polynomial `X^b - X` is monic. -/
theorem monic_artinSchreierBasePoly : (artinSchreierBasePoly b).Monic := by
  rw [artinSchreierBasePoly]
  exact monic_X_pow_sub
    (by rw [degree_X]; exact WithBot.coe_lt_coe.mpr (Fact.out : b.Prime).one_lt)

/-- For prime `b`, the Artin-Schreier base polynomial `X^b - X` has degree `b`. -/
theorem natDegree_artinSchreierBasePoly : (artinSchreierBasePoly b).natDegree = b := by
  rw [artinSchreierBasePoly, natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X, natDegree_X_pow]
  exact (Fact.out : b.Prime).one_lt

/-- For prime `b`, every Artin-Schreier polynomial `X^b - X + c` is monic. -/
theorem monic_artinSchreierPoly (c : ZMod b) : (artinSchreierPoly b c).Monic := by
  rw [artinSchreierPoly_eq_artinSchreier]
  exact Polynomial.monic_artinSchreier (Fact.out : b.Prime).one_lt (-c)

/-- For prime `b`, every Artin-Schreier polynomial `X^b - X + c` has degree `b`. -/
theorem natDegree_artinSchreierPoly (c : ZMod b) : (artinSchreierPoly b c).natDegree = b := by
  rw [artinSchreierPoly_eq_artinSchreier]
  exact Polynomial.natDegree_artinSchreier (Fact.out : b.Prime).one_lt (-c)

/-- By Fermat's Little Theorem in `ZMod b`, evaluating `X^b - X + c` at any `x : ZMod b`
yields `c`. -/
@[simp]
theorem eval_artinSchreierPoly (c x : ZMod b) : (artinSchreierPoly b c).eval x = c := by
  simp [artinSchreierPoly, ZMod.pow_card]

variable {b} in
/-- For prime `b` and `c ≠ 0`, the Artin-Schreier polynomial `X^b - X + c` has no roots in
`ZMod b`. -/
theorem not_isRoot_artinSchreierPoly {c : ZMod b} (hc : c ≠ 0) (x : ZMod b) :
    ¬ (artinSchreierPoly b c).IsRoot x := by
  rw [IsRoot.def, eval_artinSchreierPoly]
  exact hc

/-- Translation invariance of Artin-Schreier polynomials over `ZMod b`:
`p_c(X + a) = p_c(X)` for all `a : ZMod b`. -/
theorem comp_X_add_C_artinSchreierPoly (c a : ZMod b) :
    (artinSchreierPoly b c).comp (X + C a) = artinSchreierPoly b c := by
  rw [artinSchreierPoly, add_comp, sub_comp, pow_comp, X_comp, C_comp,
    add_pow_char, ← C_pow, ZMod.pow_card]
  ring

end PrimeBase

/-! ### Artin-Schreier Irreducibility Theorem over `ZMod b` -/

/-- For prime `b`, the Artin-Schreier polynomial `X^b - X + c` is irreducible over `ZMod b`
if and only if `c ≠ 0`. -/
@[simp, grind =]
theorem irreducible_artinSchreierPoly_iff {b : ℕ} [Fact b.Prime] (c : ZMod b) :
    Irreducible (artinSchreierPoly b c) ↔ c ≠ 0 := by
  rw [artinSchreierPoly_eq_artinSchreier, Polynomial.irreducible_artinSchreier_iff]
  simp [ZMod.pow_card, eq_comm]

/-- **Artin-Schreier Irreducibility Theorem over `ZMod b`**: for prime `b` and any nonzero
`c : ZMod b`, the polynomial `X^b - X + c` is irreducible in `(ZMod b)[X]`. -/
theorem irreducible_artinSchreierPoly {b : ℕ} [Fact b.Prime] {c : ZMod b} (hc : c ≠ 0) :
    Irreducible (artinSchreierPoly b c) :=
  (irreducible_artinSchreierPoly_iff c).mpr hc

/-! ### The `(b - 1)`-Dimensional Artin-Schreier Family and Base-`5` Example -/

/-- The `i`-th nonzero element `(i : ℕ) + 1` of `ZMod b` for `i : Fin (b - 1)`. -/
def nonzeroZMod (b : ℕ) (i : Fin (b - 1)) : ZMod b :=
  ((i : ℕ) + 1 : ZMod b)

theorem nonzeroZMod_def (b : ℕ) (i : Fin (b - 1)) :
    nonzeroZMod b i = ((i : ℕ) + 1 : ZMod b) := by rfl

/-- For prime `b`, every `nonzeroZMod b i` is nonzero in `ZMod b`. -/
theorem nonzeroZMod_ne_zero (b : ℕ) [Fact b.Prime] (i : Fin (b - 1)) :
    nonzeroZMod b i ≠ 0 := by
  have hb : b.Prime := Fact.out
  have hval : (i : ℕ) + 1 < b := by omega
  have hcast : (((i : ℕ) + 1 : ℕ) : ZMod b) = nonzeroZMod b i := by
    simp [nonzeroZMod]
  rw [← hcast, Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hval

/-- For prime `b`, the map `nonzeroZMod b : Fin (b - 1) → ZMod b` is injective. -/
theorem nonzeroZMod_injective (b : ℕ) [Fact b.Prime] :
    Function.Injective (nonzeroZMod b) := by
  have : NeZero b := ⟨(Fact.out : b.Prime).ne_zero⟩
  intro i₁ i₂ h
  have hcast₁ : (((i₁ : ℕ) + 1 : ℕ) : ZMod b) = nonzeroZMod b i₁ := by simp [nonzeroZMod]
  have hcast₂ : (((i₂ : ℕ) + 1 : ℕ) : ZMod b) = nonzeroZMod b i₂ := by simp [nonzeroZMod]
  have hval : (((i₁ : ℕ) + 1 : ℕ) : ZMod b).val = (((i₂ : ℕ) + 1 : ℕ) : ZMod b).val := by
    rw [hcast₁, hcast₂, h]
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  exact Fin.ext (by omega)

/-- The `(b - 1)`-dimensional consecutive polynomial family of degree-`b` Artin-Schreier
polynomials `X^b - X + c_i` over `ZMod b` with `c_i ∈ (ZMod b)ˣ`. -/
noncomputable def artinSchreierFamily (b : ℕ) [Fact b.Prime] :
    ConsecutivePolyFamily (ZMod b) (b - 1) b where
  basePoly := artinSchreierBasePoly b
  monic_basePoly := monic_artinSchreierBasePoly b
  natDegree_basePoly := natDegree_artinSchreierBasePoly b
  one_le_deg := (Fact.out : b.Prime).one_lt.le
  shift := nonzeroZMod b
  injective_shift := nonzeroZMod_injective b

@[simp]
theorem artinSchreierFamily_basePoly (b : ℕ) [Fact b.Prime] :
    (artinSchreierFamily b).basePoly = artinSchreierBasePoly b := by rfl

@[simp]
theorem artinSchreierFamily_shift (b : ℕ) [Fact b.Prime] (i : Fin (b - 1)) :
    (artinSchreierFamily b).shift i = nonzeroZMod b i := by rfl

@[simp]
theorem artinSchreierFamily_poly (b : ℕ) [Fact b.Prime] (i : Fin (b - 1)) :
    (artinSchreierFamily b).poly i = artinSchreierPoly b (nonzeroZMod b i) := by rfl

/-- Every polynomial in the `(b - 1)`-dimensional Artin-Schreier family is irreducible
over `ZMod b`. -/
theorem irreducible_artinSchreierFamily_poly (b : ℕ) [Fact b.Prime] (i : Fin (b - 1)) :
    Irreducible ((artinSchreierFamily b).poly i) := by
  rw [artinSchreierFamily_poly]
  exact irreducible_artinSchreierPoly (nonzeroZMod_ne_zero b i)

/-- In `(ZMod 5)[X]`, `X^5 + 4X + c` coincides with `artinSchreierPoly 5 c = X^5 - X + c`. -/
theorem artinSchreierPoly_five_eq (c : ZMod 5) :
    (X ^ 5 + C (4 : ZMod 5) * X + C c : (ZMod 5)[X]) = artinSchreierPoly 5 c := by
  have h4 : (4 : ZMod 5) = -1 := by decide
  rw [artinSchreierPoly, h4, map_neg, map_one, neg_one_mul, sub_eq_add_neg]

/-- Concrete base-`5` example: the four consecutive degree-`5` polynomials `X^5 + 4X + 1`,
`X^5 + 4X + 2`, `X^5 + 4X + 3`, and `X^5 + 4X + 4` over `ZMod 5` are all irreducible. -/
theorem irreducible_base5_example :
    Irreducible (X ^ 5 + C (4 : ZMod 5) * X + C 1 : (ZMod 5)[X]) ∧
    Irreducible (X ^ 5 + C (4 : ZMod 5) * X + C 2 : (ZMod 5)[X]) ∧
    Irreducible (X ^ 5 + C (4 : ZMod 5) * X + C 3 : (ZMod 5)[X]) ∧
    Irreducible (X ^ 5 + C (4 : ZMod 5) * X + C 4 : (ZMod 5)[X]) := by
  simp only [artinSchreierPoly_five_eq,
    @irreducible_artinSchreierPoly_iff 5 ⟨by decide⟩]
  decide

/-! ### Maximality of `s = b - 1` for Degree `e > 1` vs. `s = b` for Degree `e = 1` -/

/-- For any polynomial `p : R[X]`, shifting by `-p.eval 0` produces a polynomial with root `0`. -/
theorem isRoot_zero_shiftedPoly_neg_eval_zero {R : Type*} [CommRing R] (p : R[X]) :
    (shiftedPoly p (-p.eval 0)).IsRoot 0 := by
  rw [IsRoot.def, eval_shiftedPoly, add_neg_cancel]

/-- For prime `b` and any polynomial `p : (ZMod b)[X]` of degree strictly greater than `1`,
the constant shift `shiftedPoly p (-p.eval 0)` is reducible because `0` is a root. -/
theorem not_irreducible_shiftedPoly_neg_eval_zero {b : ℕ} [Fact b.Prime] {p : (ZMod b)[X]}
    (hp : 1 < p.natDegree) : ¬ Irreducible (shiftedPoly p (-p.eval 0)) := by
  intro hirr
  have hdeg : (shiftedPoly p (-p.eval 0)).natDegree ≠ 1 := by
    rw [natDegree_shiftedPoly hp.le]
    omega
  exact hirr.not_isRoot_of_natDegree_ne_one hdeg (isRoot_zero_shiftedPoly_neg_eval_zero p)

/-- **Maximality of `s = b - 1` for degree `> 1` (general base polynomial)**: for any polynomial
`p : (ZMod b)[X]` of degree strictly greater than `1` and any injective family of constant shifts
`shift : Fin s → ZMod b` such that each `shiftedPoly p (shift i)` is irreducible over `ZMod b`,
we have `s ≤ b - 1`. -/
theorem card_consecutive_irreducible_le_sub_one_of_poly {b s : ℕ} [Fact b.Prime]
    {p : (ZMod b)[X]} (hp : 1 < p.natDegree) {shift : Fin s → ZMod b}
    (hinj : Function.Injective shift)
    (hirr : ∀ i : Fin s, Irreducible (shiftedPoly p (shift i))) : s ≤ b - 1 := by
  have hnot_mem : -p.eval 0 ∉ Finset.image shift Finset.univ := by
    rw [Finset.mem_image]
    rintro ⟨i, _, hi⟩
    apply not_irreducible_shiftedPoly_neg_eval_zero hp
    rw [← hi]
    exact hirr i
  have hsub : Finset.image shift Finset.univ ⊆ Finset.univ.erase (-p.eval 0) := by
    intro c hc
    exact Finset.mem_erase.mpr ⟨fun h ↦ hnot_mem (h ▸ hc), Finset.mem_univ c⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_fin,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at hcard
  exact hcard

/-- **Maximality of `s = b - 1` for degree `e > 1`**: any `ConsecutivePolyFamily (ZMod b) s e`
with `e > 1` consisting of irreducible polynomials over `ZMod b` has at most `b - 1` members. -/
theorem card_consecutive_irreducible_le_sub_one {b s e : ℕ} [Fact b.Prime]
    (F : ConsecutivePolyFamily (ZMod b) s e) (he : 1 < e)
    (hirr : ∀ i : Fin s, Irreducible (F.poly i)) : s ≤ b - 1 := by
  refine card_consecutive_irreducible_le_sub_one_of_poly
    (F.natDegree_basePoly.symm ▸ he) F.injective_shift fun i ↦ ?_
  simpa only [ConsecutivePolyFamily.poly_def] using hirr i

/-- The `b`-dimensional consecutive polynomial family of degree-`1` affine polynomials
`X + c` over `ZMod b`. -/
noncomputable def affineFamily (b : ℕ) [Fact b.Prime] :
    ConsecutivePolyFamily (ZMod b) b 1 where
  basePoly := X
  monic_basePoly := monic_X
  natDegree_basePoly := natDegree_X
  one_le_deg := le_rfl
  shift i := (i : ZMod b)
  injective_shift := by
    have : NeZero b := ⟨(Fact.out : b.Prime).ne_zero⟩
    intro i₁ i₂ h
    have hval : ((i₁ : ℕ) : ZMod b).val = ((i₂ : ℕ) : ZMod b).val := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt i₁.isLt, ZMod.val_natCast_of_lt i₂.isLt] at hval
    exact Fin.ext hval

@[simp]
theorem affineFamily_basePoly (b : ℕ) [Fact b.Prime] :
    (affineFamily b).basePoly = X := by rfl

@[simp]
theorem affineFamily_shift (b : ℕ) [Fact b.Prime] (i : Fin b) :
    (affineFamily b).shift i = (i : ZMod b) := by rfl

@[simp]
theorem affineFamily_poly (b : ℕ) [Fact b.Prime] (i : Fin b) :
    (affineFamily b).poly i = X + C (i : ZMod b) := by rfl

/-- Every polynomial in the `b`-dimensional degree-`1` affine family `X + c_i` over `ZMod b`
is irreducible. -/
theorem irreducible_affineFamily_poly (b : ℕ) [Fact b.Prime] (i : Fin b) :
    Irreducible ((affineFamily b).poly i) := by
  apply irreducible_of_degree_eq_one
  rw [affineFamily_poly]
  exact degree_X_add_C (i : ZMod b)

end Papers.arxiv_2607_15141
