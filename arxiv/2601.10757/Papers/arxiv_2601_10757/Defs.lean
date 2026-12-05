module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenichi Takemura, "Rank Duality of
   Circulant Matrices from Primitive Roots", arXiv:2601.10757 (v1),
   https://arxiv.org/abs/2601.10757. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Definitions for Circulant Matrices from Primitive Roots

Core definitions and foundational API for Kenichi Takemura, *Rank Duality of Circulant Matrices
from Primitive Roots* (`arXiv:2601.10757v1`).

## Main declarations

- `primRootSeq`: the canonical residue sequence $a_j \in \{1, \dots, p-1\}$ with $a_j \equiv g^j
  \pmod p$ for $0 \le j \le p - 2$.
- `primRootCirculantNat`, `primRootCirculantReal`, `primRootCirculantComplex`,
  `primRootCirculantZMod`: the $(p-1) \times (p-1)$ circulant matrix
  $T_p = \mathrm{circ}(a_0, a_1, \dots, a_{p-2})$ with entries in $\mathbb{N}$, $\mathbb{R}$,
  $\mathbb{C}$, and $\mathbb{F}_p$.
- `primRootExpEquiv`, `primRootLogEquiv`, `primRootChar`: the discrete logarithm isomorphism
  $(\mathbb{Z}/p\mathbb{Z})^\times \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/(p-1)\mathbb{Z})$
  and the Dirichlet characters $\chi_k$ ($0 \le k \le p - 2$) defined by
  $\chi_k(g^j) = \exp(2\pi i k j / (p - 1))$.
- `firstMoment`: the first-moment character sum $S(\chi) = \sum_{x \in \mathbb{F}_p^\times}
  x\,\chi(x)$ weighted by canonical integer representatives in $\{1, \dots, p - 1\}$.

## Source correspondence

- `main.tex` (Section 2, lines 64–76; Section 3, lines 80–91)

## Formalization notes

None in the definitions (see `Papers/arxiv_2601_10757/README.md`, `## Formalization Notes`, for
the closed-form expression in Lemma 1(2)).
-/

public section

namespace Papers.arxiv_2601_10757

open Complex Finset ZMod

/-! ### Canonical primitive-root residue sequence and circulant matrices -/

section CirculantDef

/-- Canonical integer representatives $a_j \in \{1, \dots, p-1\}$ of $g^j \bmod p$ for
$j = 0, \dots, p - 2$. -/
@[expose] def primRootSeq (p : ℕ) (g : (ZMod p)ˣ) : Fin (p - 1) → ℕ :=
  fun j ↦ ((g ^ j.1 : (ZMod p)ˣ) : ZMod p).val

/-- Definitional unfolding of `primRootSeq`. -/
theorem primRootSeq_def (p : ℕ) (g : (ZMod p)ˣ) :
    primRootSeq p g = fun j ↦ ((g ^ j.1 : (ZMod p)ˣ) : ZMod p).val := rfl

@[simp, grind =]
theorem primRootSeq_apply (p : ℕ) (g : (ZMod p)ˣ) (j : Fin (p - 1)) :
    primRootSeq p g j = ((g ^ j.1 : (ZMod p)ˣ) : ZMod p).val := rfl

/-- Every entry $a_j$ of the primitive-root residue sequence is at least $1$. -/
theorem primRootSeq_pos {p : ℕ} [Fact p.Prime] (g : (ZMod p)ˣ) (j : Fin (p - 1)) :
    1 ≤ primRootSeq p g j :=
  ZMod.val_pos.mpr (Units.ne_zero _)

/-- Every entry $a_j$ of the primitive-root residue sequence is strictly less than $p$. -/
theorem primRootSeq_lt {p : ℕ} [Fact p.Prime] (g : (ZMod p)ˣ) (j : Fin (p - 1)) :
    primRootSeq p g j < p :=
  ZMod.val_lt _

/-- Every entry $a_j$ of the primitive-root residue sequence lies in $\{1, \dots, p - 1\}$. -/
theorem primRootSeq_le_sub_one {p : ℕ} [Fact p.Prime] (g : (ZMod p)ˣ) (j : Fin (p - 1)) :
    primRootSeq p g j ≤ p - 1 :=
  Nat.le_sub_one_of_lt (primRootSeq_lt g j)

/-- Reducing `primRootSeq p g j` modulo $p$ recovers $g^j \in \mathbb{F}_p$. -/
theorem natCast_primRootSeq {p : ℕ} [Fact p.Prime] (g : (ZMod p)ˣ) (j : Fin (p - 1)) :
    (primRootSeq p g j : ZMod p) = ((g ^ j.1 : (ZMod p)ˣ) : ZMod p) :=
  ZMod.natCast_zmod_val _

/-- The $(p - 1) \times (p - 1)$ circulant matrix $T_p = \mathrm{circ}(a_0, \dots, a_{p-2})$ over
$\mathbb{N}$ whose first row is $(a_0, \dots, a_{p-2})$ and whose subsequent rows are right cyclic
shifts. -/
@[expose] def primRootCirculantNat (p : ℕ) (g : (ZMod p)ˣ) :
    Matrix (Fin (p - 1)) (Fin (p - 1)) ℕ :=
  Matrix.rowCirculant (primRootSeq p g)

/-- Definitional unfolding of `primRootCirculantNat`. -/
theorem primRootCirculantNat_def (p : ℕ) (g : (ZMod p)ˣ) :
    primRootCirculantNat p g = Matrix.rowCirculant (primRootSeq p g) := rfl

@[simp, grind =]
theorem primRootCirculantNat_apply (p : ℕ) (g : (ZMod p)ˣ) (i j : Fin (p - 1)) :
    primRootCirculantNat p g i j = primRootSeq p g (j - i) := rfl

/-- The circulant matrix $T_p$ viewed over $\mathbb{R}$. -/
@[expose] noncomputable def primRootCirculantReal (p : ℕ) (g : (ZMod p)ˣ) :
    Matrix (Fin (p - 1)) (Fin (p - 1)) ℝ :=
  (primRootCirculantNat p g).map Nat.cast

/-- Definitional unfolding of `primRootCirculantReal`. -/
theorem primRootCirculantReal_def (p : ℕ) (g : (ZMod p)ˣ) :
    primRootCirculantReal p g = (primRootCirculantNat p g).map Nat.cast := rfl

@[simp, grind =]
theorem primRootCirculantReal_apply (p : ℕ) (g : (ZMod p)ˣ) (i j : Fin (p - 1)) :
    primRootCirculantReal p g i j = (primRootSeq p g (j - i) : ℝ) := rfl

/-- `primRootCirculantReal` as `Matrix.rowCirculant`. -/
theorem primRootCirculantReal_eq_rowCirculant (p : ℕ) (g : (ZMod p)ˣ) :
    primRootCirculantReal p g = Matrix.rowCirculant (fun j ↦ (primRootSeq p g j : ℝ)) := by
  ext i j; rfl

/-- The circulant matrix $T_p$ viewed over $\mathbb{C}$. -/
@[expose] noncomputable def primRootCirculantComplex (p : ℕ) (g : (ZMod p)ˣ) :
    Matrix (Fin (p - 1)) (Fin (p - 1)) ℂ :=
  (primRootCirculantNat p g).map Nat.cast

/-- Definitional unfolding of `primRootCirculantComplex`. -/
theorem primRootCirculantComplex_def (p : ℕ) (g : (ZMod p)ˣ) :
    primRootCirculantComplex p g = (primRootCirculantNat p g).map Nat.cast := rfl

@[simp, grind =]
theorem primRootCirculantComplex_apply (p : ℕ) (g : (ZMod p)ˣ) (i j : Fin (p - 1)) :
    primRootCirculantComplex p g i j = (primRootSeq p g (j - i) : ℂ) := rfl

/-- `primRootCirculantComplex` as `Matrix.rowCirculant`. -/
theorem primRootCirculantComplex_eq_rowCirculant (p : ℕ) (g : (ZMod p)ˣ) :
    primRootCirculantComplex p g = Matrix.rowCirculant (fun j ↦ (primRootSeq p g j : ℂ)) := by
  ext i j; rfl

/-- `primRootCirculantComplex` is the complex base-change of `primRootCirculantReal`. -/
theorem primRootCirculantComplex_eq_map_ofReal (p : ℕ) (g : (ZMod p)ˣ) :
    primRootCirculantComplex p g =
      (primRootCirculantReal p g).map (algebraMap ℝ ℂ) := by
  ext i j; simp

/-- The circulant matrix $T_p$ reduced modulo $p$, with entries in $\mathbb{F}_p$. -/
@[expose] def primRootCirculantZMod (p : ℕ) (g : (ZMod p)ˣ) :
    Matrix (Fin (p - 1)) (Fin (p - 1)) (ZMod p) :=
  (primRootCirculantNat p g).map Nat.cast

/-- Definitional unfolding of `primRootCirculantZMod`. -/
theorem primRootCirculantZMod_def (p : ℕ) (g : (ZMod p)ˣ) :
    primRootCirculantZMod p g = (primRootCirculantNat p g).map Nat.cast := rfl

@[simp, grind =]
theorem primRootCirculantZMod_apply (p : ℕ) (g : (ZMod p)ˣ) (i j : Fin (p - 1)) :
    primRootCirculantZMod p g i j = (primRootSeq p g (j - i) : ZMod p) := rfl

/-- `primRootCirculantZMod` as `Matrix.rowCirculant`. -/
theorem primRootCirculantZMod_eq_rowCirculant (p : ℕ) (g : (ZMod p)ˣ) :
    primRootCirculantZMod p g =
      Matrix.rowCirculant (fun j ↦ (primRootSeq p g j : ZMod p)) := by
  ext i j; rfl

end CirculantDef

/-! ### Multiplicative characters $\chi_k$ and the first moment $S(\chi)$ -/

section CharactersAndMoment

private lemma zpowers_eq_top_of_isPrimitiveRoot {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : IsPrimitiveRoot g (p - 1)) : Subgroup.zpowers g = ⊤ := by
  have hp : p.Prime := Fact.out
  apply Subgroup.eq_top_of_card_eq
  rw [Nat.card_zpowers, ← hg.eq_orderOf, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime hp]

/-- The exponential isomorphism $\mathrm{Multiplicative}(\mathbb{Z}/(p-1)\mathbb{Z}) \simeq^*
(\mathbb{Z}/p\mathbb{Z})^\times$ sending $j \bmod (p - 1)$ to $g^j$. -/
noncomputable def primRootExpEquiv {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : IsPrimitiveRoot g (p - 1)) :
    Multiplicative (ZMod (p - 1)) ≃* (ZMod p)ˣ := by
  have hp : p.Prime := Fact.out
  have : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt hp.one_lt⟩
  let e1 : Multiplicative (ZMod (p - 1)) ≃* Subgroup.zpowers g :=
    { toFun := fun a ↦ (hg.zmodEquivZPowers a.toAdd).toMul
      invFun := fun b ↦ Multiplicative.ofAdd (hg.zmodEquivZPowers.symm (Additive.ofMul b))
      left_inv := fun a ↦ by simp
      right_inv := fun b ↦ by simp
      map_mul' := fun a b ↦ by simp [map_add] }
  exact e1.trans
    ((MulEquiv.subgroupCongr (zpowers_eq_top_of_isPrimitiveRoot hg)).trans Subgroup.topEquiv)

/-- The discrete logarithm isomorphism $(\mathbb{Z}/p\mathbb{Z})^\times \simeq^*
\mathrm{Multiplicative}(\mathbb{Z}/(p-1)\mathbb{Z})$ with respect to the primitive root $g$. -/
noncomputable def primRootLogEquiv {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : IsPrimitiveRoot g (p - 1)) :
    (ZMod p)ˣ ≃* Multiplicative (ZMod (p - 1)) :=
  (primRootExpEquiv hg).symm

@[simp]
theorem primRootExpEquiv_apply_ofAdd_natCast {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : IsPrimitiveRoot g (p - 1)) (j : ℕ) :
    primRootExpEquiv hg (Multiplicative.ofAdd (j : ZMod (p - 1))) = g ^ j := by
  have hp : p.Prime := Fact.out
  have : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt hp.one_lt⟩
  simp [primRootExpEquiv, IsPrimitiveRoot.zmodEquivZPowers_apply_natCast]

@[simp]
theorem primRootLogEquiv_apply_pow {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : IsPrimitiveRoot g (p - 1)) (j : ℕ) :
    primRootLogEquiv hg (g ^ j) = Multiplicative.ofAdd (j : ZMod (p - 1)) := by
  rw [primRootLogEquiv, MulEquiv.symm_apply_eq, primRootExpEquiv_apply_ofAdd_natCast]

private lemma exp_two_pi_I_mul_nat (m : ℕ) :
    Complex.exp ((m : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
  rw [Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

private noncomputable def primRootCharUnitHom {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : IsPrimitiveRoot g (p - 1)) (k : Fin (p - 1)) : (ZMod p)ˣ →* ℂˣ where
  toFun u := Units.mk0
    (Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) *
      ((primRootLogEquiv hg u).toAdd.val : ℕ) / ((p - 1 : ℕ) : ℂ)))
    (Complex.exp_ne_zero _)
  map_one' := by
    ext
    simp [Complex.exp_zero]
  map_mul' u v := by
    ext
    have hp : p.Prime := Fact.out
    have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    have : NeZero (p - 1) := ⟨hp1.ne'⟩
    simp only [Units.val_mk0, Units.val_mul, map_mul, toAdd_mul, ZMod.val_add]
    set a := (primRootLogEquiv hg u).toAdd.val
    set b := (primRootLogEquiv hg v).toAdd.val
    have hdiv : (a + b) % (p - 1) + (p - 1) * ((a + b) / (p - 1)) = a + b :=
      Nat.mod_add_div (a + b) (p - 1)
    have hcast : (((a + b) % (p - 1) : ℕ) : ℂ) =
        (a : ℂ) + (b : ℂ) - ((p - 1 : ℕ) : ℂ) * (((a + b) / (p - 1) : ℕ) : ℂ) := by
      have h1 : (((a + b) % (p - 1) + (p - 1) * ((a + b) / (p - 1)) : ℕ) : ℂ) =
          ((a + b : ℕ) : ℂ) := congrArg Nat.cast hdiv
      push_cast at h1
      linear_combination h1
    have hp1c : ((p - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp1.ne'
    have hrew : 2 * Real.pi * Complex.I * (k : ℕ) *
        ((a : ℂ) + (b : ℂ) - ((p - 1 : ℕ) : ℂ) * (((a + b) / (p - 1) : ℕ) : ℂ)) /
        ((p - 1 : ℕ) : ℂ) +
        (((k : ℕ) * ((a + b) / (p - 1)) : ℕ) : ℂ) * (2 * Real.pi * Complex.I) =
        2 * Real.pi * Complex.I * (k : ℕ) * (a : ℂ) / ((p - 1 : ℕ) : ℂ) +
        2 * Real.pi * Complex.I * (k : ℕ) * (b : ℂ) / ((p - 1 : ℕ) : ℂ) := by
      push_cast
      field_simp [hp1c]
      ring
    rw [hcast, ← Complex.exp_add, ← hrew, Complex.exp_add, exp_two_pi_I_mul_nat, mul_one]

/-- The multiplicative character $\chi_k$ on $\mathbb{F}_p$ ($0 \le k \le p - 2$) determined by
$\chi_k(g^j) = \exp(2\pi i k j / (p - 1))$ and $\chi_k(0) = 0$. -/
noncomputable def primRootChar (p : ℕ) [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : IsPrimitiveRoot g (p - 1)) (k : Fin (p - 1)) : DirichletCharacter ℂ p :=
  MulChar.ofUnitHom (primRootCharUnitHom hg k)

/-- Evaluation of $\chi_k$ on powers $g^j$. -/
theorem primRootChar_apply_pow {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : IsPrimitiveRoot g (p - 1)) (k : Fin (p - 1)) (j : ℕ) :
    primRootChar p hg k ((g ^ j : (ZMod p)ˣ) : ZMod p) =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) * j / ((p - 1 : ℕ) : ℂ)) := by
  have hp : p.Prime := Fact.out
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have : NeZero (p - 1) := ⟨hp1.ne'⟩
  rw [primRootChar, MulChar.ofUnitHom_coe]
  simp only [primRootCharUnitHom, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0,
    primRootLogEquiv_apply_pow, toAdd_ofAdd, ZMod.val_natCast]
  have hdiv : j % (p - 1) + (p - 1) * (j / (p - 1)) = j := Nat.mod_add_div j (p - 1)
  have hcast : ((j % (p - 1) : ℕ) : ℂ) =
      (j : ℂ) - ((p - 1 : ℕ) : ℂ) * ((j / (p - 1) : ℕ) : ℂ) := by
    have h1 : ((j % (p - 1) + (p - 1) * (j / (p - 1)) : ℕ) : ℂ) = (j : ℂ) :=
      congrArg Nat.cast hdiv
    push_cast at h1
    linear_combination h1
  have hp1c : ((p - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp1.ne'
  have hrew : 2 * Real.pi * Complex.I * (k : ℕ) *
      ((j : ℂ) - ((p - 1 : ℕ) : ℂ) * ((j / (p - 1) : ℕ) : ℂ)) / ((p - 1 : ℕ) : ℂ) +
      (((k : ℕ) * (j / (p - 1)) : ℕ) : ℂ) * (2 * Real.pi * Complex.I) =
      2 * Real.pi * Complex.I * (k : ℕ) * (j : ℂ) / ((p - 1 : ℕ) : ℂ) := by
    push_cast
    field_simp [hp1c]
    ring
  rw [hcast, ← mul_one (Complex.exp _), ← exp_two_pi_I_mul_nat ((k : ℕ) * (j / (p - 1))),
    ← Complex.exp_add, hrew]

@[simp]
theorem primRootChar_zero {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : IsPrimitiveRoot g (p - 1)) (k : Fin (p - 1)) :
    primRootChar p hg k 0 = 0 :=
  MulChar.map_zero _

/-- The character $\chi_0$ is the trivial Dirichlet character modulo $p$. -/
@[simp]
theorem primRootChar_zero_eq_one {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : IsPrimitiveRoot g (p - 1)) :
    primRootChar p hg ⟨0, Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt⟩ = 1 := by
  ext u
  have : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt⟩
  have hpow : g ^ (primRootLogEquiv hg u).toAdd.val = u := by
    have h1 := (primRootExpEquiv hg).apply_symm_apply u
    rw [← primRootLogEquiv, ← ofAdd_toAdd (primRootLogEquiv hg u),
      ← ZMod.natCast_zmod_val (primRootLogEquiv hg u).toAdd,
      primRootExpEquiv_apply_ofAdd_natCast] at h1
    exact h1
  rw [← hpow, primRootChar_apply_pow]
  simp [MulChar.one_apply (Units.isUnit _)]

/-- `primRootChar p hg k` is the trivial character if and only if $k = 0$. -/
theorem primRootChar_eq_one_iff {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : IsPrimitiveRoot g (p - 1)) (k : Fin (p - 1)) :
    primRootChar p hg k = 1 ↔ (k : ℕ) = 0 := by
  constructor
  · intro hk
    have hval := congrFun (congrArg DFunLike.coe hk) (g : ZMod p)
    have h1 : primRootChar p hg k ((g ^ 1 : (ZMod p)ˣ) : ZMod p) = 1 := by
      simpa [MulChar.one_apply g.isUnit] using hval
    rw [primRootChar_apply_pow, Nat.cast_one, mul_one, Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hp : p.Prime := Fact.out
    have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hp1c : ((p - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp1.ne'
    have hkn : ((k : ℕ) : ℂ) = (n : ℂ) * ((p - 1 : ℕ) : ℂ) := by
      have h2 : (2 * Real.pi * Complex.I) * ((k : ℕ) : ℂ) =
          (2 * Real.pi * Complex.I) * ((n : ℂ) * ((p - 1 : ℕ) : ℂ)) := by
        have h3 := congrArg (· * ((p - 1 : ℕ) : ℂ)) hn
        field_simp [hp1c] at h3 ⊢
        linear_combination h3
      exact mul_left_cancel₀ hpi h2
    have hkn' : ((k : ℕ) : ℤ) = n * ((p - 1 : ℕ) : ℤ) := by exact_mod_cast hkn
    have hklt : ((k : ℕ) : ℤ) < ((p - 1 : ℕ) : ℤ) := Int.ofNat_lt.mpr k.isLt
    have hk0 : (0 : ℤ) ≤ ((k : ℕ) : ℤ) := Int.natCast_nonneg _
    have hn0 : n = 0 := by nlinarith
    have hkz : ((k : ℕ) : ℤ) = 0 := by simp [hkn', hn0]
    exact Int.ofNat_eq_zero.mp hkz
  · intro hk0
    have hkeq : k = ⟨0, Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt⟩ := Fin.ext hk0
    rw [hkeq]
    exact primRootChar_zero_eq_one hg

private lemma pow_half_sub_one_eq_neg_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {g : (ZMod p)ˣ} (hg : IsPrimitiveRoot g (p - 1)) :
    g ^ ((p - 1) / 2) = -1 := by
  have hp : p.Prime := Fact.out
  have heven : Even (p - 1) := hp.even_sub_one hp2
  have h2m : 2 * ((p - 1) / 2) = p - 1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp heven)
  have hsq : ((g ^ ((p - 1) / 2) : (ZMod p)ˣ) : ZMod p) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, h2m, hg.pow_eq_one, Units.val_one]
  have hne : ((g ^ ((p - 1) / 2) : (ZMod p)ˣ) : ZMod p) ≠ 1 := by
    intro h1
    have h1u : g ^ ((p - 1) / 2) = 1 := Units.ext h1
    have hdvd : p - 1 ∣ (p - 1) / 2 := hg.dvd_of_pow_eq_one _ h1u
    have h1lt : 1 < p := hp.one_lt
    have hpos : 0 < (p - 1) / 2 := by omega
    have hle := Nat.le_of_dvd hpos hdvd
    omega
  ext
  exact (sq_eq_one_iff.mp hsq).resolve_left hne

/-- Evaluation of $\chi_k$ at $-1$ for an odd prime $p$: $\chi_k(-1) = (-1)^k$. -/
@[simp]
theorem primRootChar_neg_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {g : (ZMod p)ˣ}
    (hg : IsPrimitiveRoot g (p - 1)) (k : Fin (p - 1)) :
    primRootChar p hg k (-1) = (-1 : ℂ) ^ (k : ℕ) := by
  have hp : p.Prime := Fact.out
  have heven : Even (p - 1) := hp.even_sub_one hp2
  have h2m : 2 * ((p - 1) / 2) = p - 1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp heven)
  have hneg : ((-1 : (ZMod p)ˣ) : ZMod p) = -1 := by simp
  rw [← hneg, ← pow_half_sub_one_eq_neg_one hp2 hg, primRootChar_apply_pow]
  have hp1c : ((p - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hp.one_lt)
  have h2mc : (2 : ℂ) * (((p - 1) / 2 : ℕ) : ℂ) = ((p - 1 : ℕ) : ℂ) := by exact_mod_cast h2m
  have harg : 2 * Real.pi * Complex.I * (k : ℕ) * (((p - 1) / 2 : ℕ) : ℂ) /
      ((p - 1 : ℕ) : ℂ) = (k : ℕ) * (Real.pi * Complex.I) := by
    calc 2 * Real.pi * Complex.I * (k : ℕ) * (((p - 1) / 2 : ℕ) : ℂ) / ((p - 1 : ℕ) : ℂ)
        = (k : ℕ) * (Real.pi * Complex.I) * (2 * (((p - 1) / 2 : ℕ) : ℂ)) /
            ((p - 1 : ℕ) : ℂ) := by ring
      _ = (k : ℕ) * (Real.pi * Complex.I) * ((p - 1 : ℕ) : ℂ) / ((p - 1 : ℕ) : ℂ) := by
          rw [h2mc]
      _ = (k : ℕ) * (Real.pi * Complex.I) := mul_div_cancel_right₀ _ hp1c
  rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

/-- For an odd prime $p$, $\chi_k$ is an even Dirichlet character iff $k$ is even. -/
theorem primRootChar_even_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {g : (ZMod p)ˣ}
    (hg : IsPrimitiveRoot g (p - 1)) (k : Fin (p - 1)) :
    (primRootChar p hg k).Even ↔ Even (k : ℕ) := by
  rw [DirichletCharacter.Even, primRootChar_neg_one hp2 hg k, neg_one_pow_eq_one_iff_even]
  norm_num

/-- For an odd prime $p$, $\chi_k$ is an odd Dirichlet character iff $k$ is odd. -/
theorem primRootChar_odd_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {g : (ZMod p)ˣ}
    (hg : IsPrimitiveRoot g (p - 1)) (k : Fin (p - 1)) :
    (primRootChar p hg k).Odd ↔ Odd (k : ℕ) := by
  rw [DirichletCharacter.Odd, primRootChar_neg_one hp2 hg k, neg_one_pow_eq_neg_one_iff_odd]
  norm_num

/-- The first moment $S(\chi) = \sum_{x \in \mathbb{F}_p^\times} x\,\chi(x)$ weighted by the
canonical integer representatives in $\{1, \dots, p - 1\}$. -/
@[expose] noncomputable def firstMoment (p : ℕ) [NeZero p] (χ : DirichletCharacter ℂ p) : ℂ :=
  ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, (x.val : ℂ) * χ x

/-- Definitional unfolding of `firstMoment`. -/
theorem firstMoment_def (p : ℕ) [NeZero p] (χ : DirichletCharacter ℂ p) :
    firstMoment p χ =
      ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, (x.val : ℂ) * χ x := rfl

/-- `firstMoment p χ` equals the full sum over `ZMod p` since the $x = 0$ term vanishes. -/
theorem firstMoment_eq_sum_univ (p : ℕ) [NeZero p] (χ : DirichletCharacter ℂ p) :
    firstMoment p χ = ∑ x : ZMod p, (x.val : ℂ) * χ x := by
  rw [firstMoment_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
  simp

/-- Rewriting $S(\chi)$ by reindexing $\mathbb{F}_p^\times$ via the powers $g^j$
($0 \le j \le p - 2$). -/
theorem firstMoment_eq_sum_primRootSeq {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : IsPrimitiveRoot g (p - 1)) (χ : DirichletCharacter ℂ p) :
    firstMoment p χ =
      ∑ j : Fin (p - 1), (primRootSeq p g j : ℂ) * χ ((g ^ j.1 : (ZMod p)ˣ) : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have : NeZero (p - 1) := ⟨hp1.ne'⟩
  rw [firstMoment_def]
  refine Finset.sum_nbij'
    (fun x ↦ if hx : x = 0 then ⟨0, hp1⟩
      else ⟨(primRootLogEquiv hg (Units.mk0 x hx)).toAdd.val, ZMod.val_lt _⟩)
    (fun j ↦ ((g ^ j.1 : (ZMod p)ˣ) : ZMod p))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun j _ ↦ Finset.mem_erase.mpr ⟨Units.ne_zero _, Finset.mem_univ _⟩)
    (fun x hx ↦ ?_)
    (fun j _ ↦ ?_)
    (fun x hx ↦ ?_)
  · have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hx
    simp only [hx0, ↓reduceDIte]
    set u : (ZMod p)ˣ := Units.mk0 x hx0
    have hpow : g ^ (primRootLogEquiv hg u).toAdd.val = u := by
      have h1 := (primRootExpEquiv hg).apply_symm_apply u
      rw [← primRootLogEquiv, ← ofAdd_toAdd (primRootLogEquiv hg u),
        ← ZMod.natCast_zmod_val (primRootLogEquiv hg u).toAdd,
        primRootExpEquiv_apply_ofAdd_natCast] at h1
      exact h1
    exact congrArg Units.val hpow
  · have hne : ((g ^ j.1 : (ZMod p)ˣ) : ZMod p) ≠ 0 := Units.ne_zero _
    simp only [hne, ↓reduceDIte]
    have hu : Units.mk0 (((g : ZMod p)) ^ j.1) (by simp) = g ^ j.1 := by ext; simp
    ext
    simp [hu, ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt]
  · have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hx
    simp only [hx0, ↓reduceDIte]
    set u : (ZMod p)ˣ := Units.mk0 x hx0
    have hpow : g ^ (primRootLogEquiv hg u).toAdd.val = u := by
      have h1 := (primRootExpEquiv hg).apply_symm_apply u
      rw [← primRootLogEquiv, ← ofAdd_toAdd (primRootLogEquiv hg u),
        ← ZMod.natCast_zmod_val (primRootLogEquiv hg u).toAdd,
        primRootExpEquiv_apply_ofAdd_natCast] at h1
      exact h1
    have hu : ((g ^ (primRootLogEquiv hg u).toAdd.val : (ZMod p)ˣ) : ZMod p) = x :=
      congrArg Units.val hpow
    rw [primRootSeq_apply, hu]

end CharactersAndMoment

end Papers.arxiv_2601_10757
