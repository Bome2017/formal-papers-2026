module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Miroslav Kolařík, Helmut
   Länger, "Lattices and semilattices derived from commutative rings of characteristic 2
   satisfying the identity $x^{2^n}\approx x$", arXiv:2607.07323,
   https://arxiv.org/abs/2607.07323. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.ZMod.Defs
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2607_07323.GeneralConstruction

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Galois.NormalBasis
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.Spectrum.Prime.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Derived Lattice and Boolean Algebra Structure for the Variety $\mathcal{V}_n$

This module formalizes Section 4 ("Derived lattice structure", lines 291–480) of Chajda,
Kolařík, and Länger (`arXiv:2607.07323`), constructing a Boolean algebra structure via dual
normal bases over $\mathbb{F}_{2^n}$ and lifting the resulting binary ring term operation to
every ring in the variety $\mathcal{V}_n$.

## Main declarations

* `frobeniusSumOp`, `unitalFrobeniusSumOp`, `frobeniusSumOp_distributive`: Lemma 4.1, showing
  that commutative Frobenius-power sum operations distribute over `+` in characteristic `2`.
* `ffTrace`, `ffTrace_sq`, `ffTrace_mem_zero_one`: the finite field trace $\mathrm{Tr}(x)
  = \sum_{i=0}^{n-1} x^{2^i}$ and its `{0, 1}`-valuedness in $\mathcal{V}_n$.
* `DualNormalBasis`, `exists_dualNormalBasis`: existence of trace-dual normal bases
  $\{\alpha^{2^i}\}$ and $\{\beta^{2^j}\}$ in `GaloisField 2 n` (`n > 0`).
* `normalBasisInfOp`, `normalBasisInfOp_eq_diag_add_upper_and_trace`: Lemma 4.2, giving the
  symmetric diagonal-plus-upper-triangle and trace-product expansions of `x ∧ y`.
* `normalBasisInfOp_basis_self`: Lemma 4.3, `α_i ∧ α_j = δ_{ij} α_i`.
* `basisSubsetSum`, `basisSubsetSum_univ_eq_one`, `normalBasisInfOp_basisSubsetSum`: Lemma 4.4,
  `x({0, ..., n - 1}) = 1` and `x(I) ∧ x(J) = x(I ∩ J)`.
* `normalBasisInfOp_idem`, `normalBasisInfOp_comm`, `normalBasisInfOp_assoc`,
  `normalBasisInfOp_inf_one`: Proposition 4.5, semilattice and top laws on $\mathbb{F}_{2^n}$.
* `fieldDerivedBooleanAlgebra`: Theorem 4.6, equipping $\mathbb{F}_{2^n}$ with a `BooleanAlgebra`.
* `varietyV_iff_embeds_pi_galoisField`: Proposition 4.7, characterizing $\mathcal{V}_n$ as rings
  embedding into a product of copies of `GaloisField 2 n`.
* `varietyTermInfOp`, `varietyV_exists_term_booleanAlgebra`: Theorem 4.8, exhibiting a uniform
  binary ring term operation inducing a `BooleanAlgebra` on every ring in $\mathcal{V}_n$.

## Source correspondence

* Lemma 4.1 (`\label{lem4}`, `Cha_Kol_Lae_Rings.tex`, lines 297–311):
  `frobeniusSumOp`, `unitalFrobeniusSumOp`, `frobeniusSumOp_distributive`.
* Finite field trace and dual normal basis (`Cha_Kol_Lae_Rings.tex`, lines 313–343):
  `ffTrace`, `ffTrace_add`, `ffTrace_sq`, `ffTrace_mem_zero_one`, `DualNormalBasis`,
  `exists_dualNormalBasis`, `normalBasisInfOp`.
* Lemma 4.2 (`\label{lem1}`, `Cha_Kol_Lae_Rings.tex`, lines 345–364):
  `normalBasisInfOp_eq_diag_add_upper_and_trace`.
* Lemma 4.3 (`\label{lem5}`, `Cha_Kol_Lae_Rings.tex`, lines 366–375):
  `normalBasisInfOp_basis_self`.
* Lemma 4.4 (`\label{lem6}`, `Cha_Kol_Lae_Rings.tex`, lines 377–391):
  `basisSubsetSum`, `basisSubsetSum_univ_eq_one`, `normalBasisInfOp_basisSubsetSum`.
* Proposition 4.5 (`\label{prop1}`, `Cha_Kol_Lae_Rings.tex`, lines 393–407):
  `normalBasisInfOp_idem`, `normalBasisInfOp_comm`, `normalBasisInfOp_assoc`,
  `normalBasisInfOp_inf_one`.
* Theorem 4.6 (`\label{th2}`, `Cha_Kol_Lae_Rings.tex`, lines 411–423):
  `fieldDerivedBooleanAlgebra`.
* Proposition 4.7 (`\label{prop3}`, `Cha_Kol_Lae_Rings.tex`, lines 427–470):
  `varietyV_iff_embeds_pi_galoisField`.
* Theorem 4.8 (`\label{th3}`, `Cha_Kol_Lae_Rings.tex`, lines 474–480):
  `varietyTermInfOp`, `varietyV_exists_term_booleanAlgebra`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07323

section FrobeniusSumOp

/-- Frobenius-power sum binary operation `∑ (i, j) ∈ I, x^(2^i) * y^(2^j)` on a (possibly
non-unital) semiring `R`. -/
@[expose] def frobeniusSumOp (I : Finset (ℕ × ℕ)) {R : Type*} [NonUnitalSemiring R]
    (x y : R) : R :=
  ∑ p ∈ I, posPow x (2 ^ p.1) * posPow y (2 ^ p.2)

theorem frobeniusSumOp_def (I : Finset (ℕ × ℕ)) {R : Type*} [NonUnitalSemiring R] :
    frobeniusSumOp I (R := R) = fun x y ↦ ∑ p ∈ I, posPow x (2 ^ p.1) * posPow y (2 ^ p.2) :=
  rfl

@[simp]
theorem frobeniusSumOp_apply (I : Finset (ℕ × ℕ)) {R : Type*} [NonUnitalSemiring R] (x y : R) :
    frobeniusSumOp I x y = ∑ p ∈ I, posPow x (2 ^ p.1) * posPow y (2 ^ p.2) :=
  rfl

/-- Unital Frobenius-power sum binary operation `∑ (i, j) ∈ I, x ^ (2 ^ i) * y ^ (2 ^ j)`. -/
@[expose] def unitalFrobeniusSumOp (I : Finset (ℕ × ℕ)) {R : Type*} [Semiring R]
    (x y : R) : R :=
  ∑ p ∈ I, x ^ (2 ^ p.1) * y ^ (2 ^ p.2)

theorem unitalFrobeniusSumOp_def (I : Finset (ℕ × ℕ)) {R : Type*} [Semiring R] :
    unitalFrobeniusSumOp I (R := R) = fun x y ↦ ∑ p ∈ I, x ^ (2 ^ p.1) * y ^ (2 ^ p.2) :=
  rfl

@[simp]
theorem unitalFrobeniusSumOp_apply (I : Finset (ℕ × ℕ)) {R : Type*} [Semiring R] (x y : R) :
    unitalFrobeniusSumOp I x y = ∑ p ∈ I, x ^ (2 ^ p.1) * y ^ (2 ^ p.2) :=
  rfl

theorem frobeniusSumOp_eq_unitalFrobeniusSumOp (I : Finset (ℕ × ℕ)) {R : Type*} [Semiring R]
    (x y : R) : frobeniusSumOp I x y = unitalFrobeniusSumOp I x y := by
  simp only [frobeniusSumOp_apply, unitalFrobeniusSumOp_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [posPow_eq_pow x (Nat.two_pow_pos p.1), posPow_eq_pow y (Nat.two_pow_pos p.2)]

/-- Frobenius additivity `(x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k)` in a unital commutative
ring of characteristic `2`. -/
theorem add_pow_two_pow_of_isCharTwo {R : Type*} [CommRing R] (hchar : IsCharTwo R)
    (x y : R) (k : ℕ) : (x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k) := by
  have hk : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [← posPow_eq_pow _ hk, ← posPow_eq_pow _ hk, ← posPow_eq_pow _ hk]
  exact add_posPow_two_pow_of_isCharTwo hchar x y k

/-- Left distributivity of `frobeniusSumOp I` over `+` in characteristic `2`. -/
theorem isDistributiveOp_frobeniusSumOp {R : Type*} [NonUnitalCommRing R]
    (hchar : IsCharTwo R) (I : Finset (ℕ × ℕ)) :
    IsDistributiveOp R (frobeniusSumOp I) := by
  intro a b c
  simp only [frobeniusSumOp_apply, add_posPow_two_pow_of_isCharTwo hchar, add_mul,
    Finset.sum_add_distrib]

/-- **Lemma 4.1**: In a commutative ring `R` of characteristic `2`, if
`frobeniusSumOp I` is commutative, then it is distributive with respect to `+`. -/
theorem frobeniusSumOp_distributive {R : Type*} [NonUnitalCommRing R]
    (hchar : IsCharTwo R) (I : Finset (ℕ × ℕ))
    (hcomm : ∀ x y : R, frobeniusSumOp I x y = frobeniusSumOp I y x) :
    IsDistributiveOp R (frobeniusSumOp I) ∧
      ∀ x y z : R, frobeniusSumOp I x (y + z) = frobeniusSumOp I x y + frobeniusSumOp I x z :=
  let hleft := isDistributiveOp_frobeniusSumOp hchar I
  ⟨hleft, isDistributiveOp_right hcomm hleft⟩

/-- **Lemma 4.1** (`\label{lem4}`, unital form): In a unitary commutative ring `R` of
characteristic `2`, if `unitalFrobeniusSumOp I` is commutative, then it is distributive with
respect to `+`. -/
theorem unitalFrobeniusSumOp_distributive {R : Type*} [CommRing R]
    (hchar : IsCharTwo R) (I : Finset (ℕ × ℕ))
    (hcomm : ∀ x y : R, unitalFrobeniusSumOp I x y = unitalFrobeniusSumOp I y x) :
    IsDistributiveOp R (unitalFrobeniusSumOp I) ∧
      ∀ x y z : R,
        unitalFrobeniusSumOp I x (y + z) =
          unitalFrobeniusSumOp I x y + unitalFrobeniusSumOp I x z := by
  have hcomm' : ∀ x y : R, frobeniusSumOp I x y = frobeniusSumOp I y x := fun x y ↦ by
    simpa only [frobeniusSumOp_eq_unitalFrobeniusSumOp] using hcomm x y
  obtain ⟨hl, hr⟩ := frobeniusSumOp_distributive hchar I hcomm'
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simpa only [frobeniusSumOp_eq_unitalFrobeniusSumOp] using hl x y z
  · simpa only [frobeniusSumOp_eq_unitalFrobeniusSumOp] using hr x y z

end FrobeniusSumOp

section FiniteFieldTraceAndDualNormalBasis

/-- Finite field trace map `Tr(x) = ∑ i < n, x ^ (2 ^ i)` (Section 4, p. 5). -/
@[expose] def ffTrace (n : ℕ) {F : Type*} [Semiring F] (x : F) : F :=
  ∑ i ∈ Finset.range n, x ^ (2 ^ i)

theorem ffTrace_def (n : ℕ) {F : Type*} [Semiring F] :
    ffTrace n (F := F) = fun x ↦ ∑ i ∈ Finset.range n, x ^ (2 ^ i) :=
  rfl

@[simp]
theorem ffTrace_apply (n : ℕ) {F : Type*} [Semiring F] (x : F) :
    ffTrace n x = ∑ i ∈ Finset.range n, x ^ (2 ^ i) :=
  rfl

theorem ffTrace_zero (n : ℕ) {F : Type*} [Semiring F] : ffTrace n (0 : F) = 0 := by
  simp [ffTrace_apply]

/-- Additivity of `ffTrace n` in characteristic `2`. -/
theorem ffTrace_add {n : ℕ} {F : Type*} [CommRing F] (hchar : IsCharTwo F) (x y : F) :
    ffTrace n (x + y) = ffTrace n x + ffTrace n y := by
  simp only [ffTrace_apply, add_pow_two_pow_of_isCharTwo hchar, Finset.sum_add_distrib]

/-- Frobenius invariance `Tr(x ^ 2) = Tr(x)` in `𝒱_n`. -/
theorem ffTrace_pow_two {n : ℕ} {F : Type*} [CommRing F] (hV : InVarietyV n F) (x : F) :
    ffTrace n (x ^ 2) = ffTrace n x := by
  cases n with
  | zero => simp
  | succ m =>
    simp only [ffTrace_apply]
    have hshift :
        ∑ i ∈ Finset.range (m + 1), (x ^ 2) ^ (2 ^ i) =
          ∑ i ∈ Finset.range (m + 1), x ^ (2 ^ (i + 1)) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [← pow_mul, ← pow_succ']
    rw [hshift, Finset.sum_range_succ, Finset.sum_range_succ', hV.2 x, pow_zero, pow_one, add_comm]

/-- Iterated Frobenius invariance `Tr(x ^ (2 ^ k)) = Tr(x)` in `𝒱_n`. -/
theorem ffTrace_pow_two_pow {n : ℕ} {F : Type*} [CommRing F] (hV : InVarietyV n F)
    (x : F) (k : ℕ) : ffTrace n (x ^ (2 ^ k)) = ffTrace n x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih => rw [pow_succ', pow_mul, ih (x ^ 2), ffTrace_pow_two hV x]

/-- Idempotence `(Tr(x)) ^ 2 = Tr(x)` of the finite field trace in `𝒱_n`. -/
theorem ffTrace_sq {n : ℕ} {F : Type*} [CommRing F] (hV : InVarietyV n F) (x : F) :
    (ffTrace n x) ^ 2 = ffTrace n x := by
  have hchar : IsCharTwo F := hV.1
  cases n with
  | zero => simp
  | succ m =>
    have hsq : ∀ k : ℕ, (ffTrace (k + 1) x) ^ 2 = ffTrace (k + 1) (x ^ 2) := by
      intro k
      simp only [ffTrace_apply]
      induction k with
      | zero => simp
      | succ k ihk =>
        conv_lhs => rw [Finset.sum_range_succ]
        conv_rhs => rw [Finset.sum_range_succ]
        have hadd2 :
            ((∑ i ∈ Finset.range (k + 1), x ^ (2 ^ i)) + x ^ (2 ^ (k + 1))) ^ 2 =
              (∑ i ∈ Finset.range (k + 1), x ^ (2 ^ i)) ^ 2 + (x ^ (2 ^ (k + 1))) ^ 2 := by
          simpa using add_pow_two_pow_of_isCharTwo hchar
            (∑ i ∈ Finset.range (k + 1), x ^ (2 ^ i)) (x ^ (2 ^ (k + 1))) 1
        rw [hadd2, ihk, ← pow_mul, mul_comm, pow_mul]
    rw [hsq m, ffTrace_pow_two hV x]

/-- In a field `F ∈ 𝒱_n`, `Tr(x) ∈ {0, 1}` for every `x : F`. -/
theorem ffTrace_mem_zero_one {n : ℕ} {F : Type*} [Field F] (hV : InVarietyV n F) (x : F) :
    ffTrace n x = 0 ∨ ffTrace n x = 1 := by
  have h : ffTrace n x * (ffTrace n x - 1) = 0 := by
    calc
      ffTrace n x * (ffTrace n x - 1) = (ffTrace n x) ^ 2 - ffTrace n x := by ring
      _ = 0 := sub_eq_zero.mpr (ffTrace_sq hV x)
  exact (mul_eq_zero.mp h).imp_right sub_eq_zero.mp

/-- A pair of trace-dual normal bases `{α^(2^0), ..., α^(2^(n-1))}` and
`{β^(2^0), ..., β^(2^(n-1))}` of `F` over `ZMod 2`. -/
structure DualNormalBasis (n : ℕ) (F : Type*) [Field F] [Module (ZMod 2) F] where
  /-- Generator of the primal normal basis. -/
  α : F
  /-- Generator of the trace-dual normal basis. -/
  β : F
  /-- Linear independence of `{α^(2^i) | i < n}` over `ZMod 2`. -/
  hα : LinearIndependent (ZMod 2) (fun i : Fin n ↦ α ^ (2 ^ (i : ℕ)))
  /-- Linear independence of `{β^(2^i) | i < n}` over `ZMod 2`. -/
  hβ : LinearIndependent (ZMod 2) (fun i : Fin n ↦ β ^ (2 ^ (i : ℕ)))
  /-- Trace duality `Tr(α^(2^i) * β^(2^j)) = δ_{ij}`. -/
  hdual : ∀ i j : Fin n,
    ffTrace n (α ^ (2 ^ (i : ℕ)) * β ^ (2 ^ (j : ℕ))) = if i = j then 1 else 0

private theorem galoisField_two_inVarietyV {n : ℕ} (hn : 0 < n) :
    InVarietyV n (GaloisField 2 n) := by
  let : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · have h2 : (2 : GaloisField 2 n) = 0 := CharP.cast_eq_zero (GaloisField 2 n) 2
    rw [← two_mul, h2, zero_mul]
  · have hcard : Fintype.card (GaloisField 2 n) = 2 ^ n := by
      rw [Fintype.card_eq_nat_card, GaloisField.card 2 (n := n) hn.ne']
    rw [← hcard]
    exact FiniteField.pow_card x

private theorem galoisField_two_algebraMap_trace {n : ℕ} (hn : 0 < n) (x : GaloisField 2 n) :
    algebraMap (ZMod 2) (GaloisField 2 n) (Algebra.trace (ZMod 2) (GaloisField 2 n) x) =
      ffTrace n x := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow, GaloisField.finrank 2 hn.ne', Nat.card_zmod,
    ffTrace_apply]

/-- Existence of a pair of trace-dual normal bases in `GaloisField 2 n` for `n > 0`
(Normal Basis Theorem, Lidl–Niederreiter Theorem 2.35 and Exercise 2.43). -/
theorem exists_dualNormalBasis (n : ℕ) (hn : 0 < n) :
    Nonempty (DualNormalBasis n (GaloisField 2 n)) := by
  let F := GaloisField 2 n
  have hV : InVarietyV n F := galoisField_two_inVarietyV hn
  have hfin : Module.finrank (ZMod 2) F = n := GaloisField.finrank 2 hn.ne'
  let φ : Gal(F / ZMod 2) := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) F
  let e : Fin n ≃ Gal(F / ZMod 2) :=
    (finCongr hfin.symm).trans
      (Equiv.ofBijective _ (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod 2) F))
  let nb := IsGalois.normalBasis (ZMod 2) F
  let bα : Module.Basis (Fin n) (ZMod 2) F := nb.reindex e.symm
  let α : F := nb 1
  have hbα_apply : ∀ i : Fin n, bα i = α ^ (2 ^ (i : ℕ)) := fun i ↦ by
    simp only [bα, Module.Basis.reindex_apply, Equiv.symm_symm]
    rw [IsGalois.normalBasis_apply]
    change (φ ^ (i : ℕ)) α = α ^ (2 ^ (i : ℕ))
    rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card 2]
  let B := Algebra.traceForm (ZMod 2) F
  have hB_nd : B.Nondegenerate := traceForm_nondegenerate (ZMod 2) F
  have hB_symm : B.IsSymm := ⟨fun x y ↦ by simp only [B, Algebra.traceForm_apply, mul_comm]⟩
  let bβ : Module.Basis (Fin n) (ZMod 2) F := B.dualBasis hB_nd bα
  have hdual_b : ∀ i j : Fin n,
      Algebra.trace (ZMod 2) F (bα i * bβ j) = if i = j then 1 else 0 := fun i j ↦ by
    simpa only [B, Algebra.traceForm_apply] using B.apply_dualBasis_right hB_nd hB_symm bα i j
  let β : F := bβ ⟨0, hn⟩
  have htrace_fro : ∀ (k : ℕ) (z : F),
      Algebra.trace (ZMod 2) F (z ^ (2 ^ k)) = Algebra.trace (ZMod 2) F z := fun k z ↦
    (algebraMap (ZMod 2) F).injective <| by
      rw [galoisField_two_algebraMap_trace hn, galoisField_two_algebraMap_trace hn,
        ffTrace_pow_two_pow hV z k]
  have hbβ_apply : ∀ j : Fin n, β ^ (2 ^ (j : ℕ)) = bβ j := by
    intro j
    apply LinearMap.ker_eq_bot.mp hB_nd.ker_eq_bot
    apply bα.ext
    intro i
    simp only [B, Algebra.traceForm_apply]
    rw [mul_comm (β ^ (2 ^ (j : ℕ))) (bα i), mul_comm (bβ j) (bα i)]
    have hpow_eq :
        (bα i * β ^ (2 ^ (j : ℕ))) ^ (2 ^ (n - j)) =
          bα ⟨(i + n - j) % n, Nat.mod_lt _ hn⟩ * bβ ⟨0, hn⟩ := by
      rw [mul_pow, hbα_apply i, hbα_apply ⟨(i + n - j) % n, Nat.mod_lt _ hn⟩,
        ← pow_mul, ← pow_add, ← pow_mul, ← pow_add]
      have hmod_div := (Nat.mod_add_div (i + n - j) n).symm
      have h1 : (i : ℕ) + (n - j) = (i + n - j) % n + n * ((i + n - j) / n) := by omega
      have h2 : (j : ℕ) + (n - j) = n := by omega
      have hpow_n : ∀ (z : F) (q : ℕ), z ^ ((2 ^ n) ^ q) = z := fun z q ↦ by
        induction q with
        | zero => simp
        | succ q ihq => rw [pow_succ, pow_mul, ihq, hV.2 z]
      rw [h1, pow_add, pow_mul, pow_mul, hpow_n, h2, hV.2 β]
    rw [← htrace_fro (n - j) (bα i * β ^ (2 ^ (j : ℕ))), hpow_eq, hdual_b, hdual_b]
    have hmod_iff : (⟨(i + n - j) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨0, hn⟩ ↔ i = j := by
      simp only [Fin.ext_iff]
      refine ⟨fun h0 ↦ ?_, fun hij_val ↦ by
        have : (i : ℕ) + n - (j : ℕ) = n := by omega
        rw [this, Nat.mod_self]⟩
      rcases Nat.dvd_of_mod_eq_zero h0 with ⟨q, hq⟩
      have hq_ne0 : q ≠ 0 := fun hq0 ↦ by rw [hq0, mul_zero] at hq; omega
      have hq_lt2 : q < 2 := by
        by_contra hge
        have h2n : 2 * n ≤ n * q := by nlinarith
        omega
      have hq1 : q = 1 := by omega
      rw [hq1, mul_one] at hq
      omega
    by_cases hij : i = j
    · simp [hij]
    · have hne : (⟨(i + n - j) % n, Nat.mod_lt _ hn⟩ : Fin n) ≠ ⟨0, hn⟩ :=
        fun h ↦ hij (hmod_iff.mp h)
      simp [hij, hne]
  have hα_li : LinearIndependent (ZMod 2) (fun i : Fin n ↦ α ^ (2 ^ (i : ℕ))) := by
    convert bα.linearIndependent using 1
    exact funext fun i ↦ (hbα_apply i).symm
  have hβ_li : LinearIndependent (ZMod 2) (fun j : Fin n ↦ β ^ (2 ^ (j : ℕ))) := by
    convert bβ.linearIndependent using 1
    exact funext hbβ_apply
  refine ⟨⟨α, β, hα_li, hβ_li, fun i j ↦ ?_⟩⟩
  rw [← hbα_apply i, hbβ_apply j, ← galoisField_two_algebraMap_trace hn, hdual_b i j]
  split_ifs <;> simp

/-- Binary operation `x ∧ y = ∑ i < n, ∑ j < n, Tr(α * β^(2^i) * β^(2^j)) * x^(2^i) * y^(2^j)`
defined from a dual normal basis `(α, β)` (Section 4, p. 5). -/
@[expose] def normalBasisInfOp (n : ℕ) {F : Type*} [Semiring F] (α β x y : F) : F :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
    ffTrace n (α * β ^ (2 ^ i) * β ^ (2 ^ j)) * x ^ (2 ^ i) * y ^ (2 ^ j)

theorem normalBasisInfOp_def (n : ℕ) {F : Type*} [Semiring F] (α β : F) :
    normalBasisInfOp n α β = fun x y ↦
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        ffTrace n (α * β ^ (2 ^ i) * β ^ (2 ^ j)) * x ^ (2 ^ i) * y ^ (2 ^ j) :=
  rfl

@[simp]
theorem normalBasisInfOp_apply (n : ℕ) {F : Type*} [Semiring F] (α β x y : F) :
    normalBasisInfOp n α β x y =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        ffTrace n (α * β ^ (2 ^ i) * β ^ (2 ^ j)) * x ^ (2 ^ i) * y ^ (2 ^ j) :=
  rfl

end FiniteFieldTraceAndDualNormalBasis

section NormalBasisBooleanAlgebra

private theorem sum_range_double_split {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → ℕ → M) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, f i j =
      (∑ i ∈ Finset.range n, f i i) +
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.Ioo i n, (f i j + f j i) := by
  have hsplit : ∀ i ∈ Finset.range n,
      ∑ j ∈ Finset.range n, f i j =
        (∑ j ∈ Finset.range i, f i j) + f i i + ∑ j ∈ Finset.Ioo i n, f i j := by
    intro i hi
    have hin : i < n := Finset.mem_range.mp hi
    have hunion : Finset.range n = Finset.range (i + 1) ∪ Finset.Ioo i n := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioo]; omega
    have hdisj : Disjoint (Finset.range (i + 1)) (Finset.Ioo i n) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_range, Finset.mem_Ioo] at hj1 hj2; omega
    rw [hunion, Finset.sum_union hdisj, Finset.sum_range_succ]
  rw [Finset.sum_congr rfl hsplit]
  simp only [Finset.sum_add_distrib]
  have hswap :
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range i, f i j =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.Ioo i n, f j i := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun p ↦ ⟨p.2, p.1⟩)
      (fun p hp ↦ by simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo] at hp ⊢; omega)
      (fun p hp ↦ by simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ioo] at hp ⊢; omega)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  rw [hswap]; abel

/-- **Lemma 4.2(a)**: Symmetric diagonal-plus-upper-triangle decomposition of
`normalBasisInfOp n b.α b.β x y`. -/
theorem normalBasisInfOp_eq_diag_add_upper {n : ℕ} (hn : 0 < n) {F : Type*} [Field F]
    [Module (ZMod 2) F] (hV : InVarietyV n F) (b : DualNormalBasis n F) (x y : F) :
    normalBasisInfOp n b.α b.β x y =
      x ^ (2 ^ (n - 1)) * y ^ (2 ^ (n - 1)) +
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.Ioo i n,
          ffTrace n (b.α * b.β ^ (2 ^ i) * b.β ^ (2 ^ j)) *
            (x ^ (2 ^ i) * y ^ (2 ^ j) + x ^ (2 ^ j) * y ^ (2 ^ i)) := by
  simp only [normalBasisInfOp_apply]
  rw [sum_range_double_split]
  congr 1
  · have hdiag : ∀ i ∈ Finset.range n,
        ffTrace n (b.α * b.β ^ (2 ^ i) * b.β ^ (2 ^ i)) * x ^ (2 ^ i) * y ^ (2 ^ i) =
          if i = n - 1 then x ^ (2 ^ (n - 1)) * y ^ (2 ^ (n - 1)) else 0 := by
      intro i hi
      have hin : i < n := Finset.mem_range.mp hi
      have hterm : b.α * b.β ^ (2 ^ i) * b.β ^ (2 ^ i) = b.α ^ (2 ^ 0) * b.β ^ (2 ^ (i + 1)) := by
        rw [pow_zero, pow_one, mul_assoc, ← pow_add, ← two_mul, pow_succ']
      rw [hterm]
      by_cases hlast : i = n - 1
      · have hsub : i + 1 = n := by omega
        rw [hsub, hV.2 b.β, ← pow_one b.β, ← pow_zero (2 : ℕ)]
        have hd := b.hdual ⟨0, hn⟩ ⟨0, hn⟩
        simp only [↓reduceIte] at hd
        rw [hd, one_mul]; simp [hlast]
      · have hilt : i + 1 < n := by omega
        have hd := b.hdual ⟨0, hn⟩ ⟨i + 1, hilt⟩
        have hne : (⟨0, hn⟩ : Fin n) ≠ ⟨i + 1, hilt⟩ := by simp [Fin.ext_iff]
        simp only [hne, ↓reduceIte] at hd
        rw [hd, zero_mul, zero_mul, ite_eq_right_iff.mpr fun h ↦ absurd h hlast]
    rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (Nat.sub_lt hn Nat.one_pos)) h]
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hsymm :
        ffTrace n (b.α * b.β ^ (2 ^ j) * b.β ^ (2 ^ i)) =
          ffTrace n (b.α * b.β ^ (2 ^ i) * b.β ^ (2 ^ j)) := by congr 1; ring
    rw [hsymm]; ring

/-- **Lemma 4.2(b)**: Trace-product expansion
`x ∧ y = ∑ k < n, Tr(β_k x) Tr(β_k y) α_k`. -/
theorem normalBasisInfOp_eq_sum_trace {n : ℕ} {F : Type*} [Field F] [Module (ZMod 2) F]
    (b : DualNormalBasis n F) (x y : F) :
    normalBasisInfOp n b.α b.β x y =
      ∑ k ∈ Finset.range n,
        ffTrace n (b.β ^ (2 ^ k) * x) * ffTrace n (b.β ^ (2 ^ k) * y) * b.α ^ (2 ^ k) := by
  simp only [normalBasisInfOp_apply, ffTrace_apply]
  have hexpand : ∀ (i j : ℕ),
      (∑ k ∈ Finset.range n, (b.α * b.β ^ (2 ^ i) * b.β ^ (2 ^ j)) ^ (2 ^ k)) *
        x ^ (2 ^ i) * y ^ (2 ^ j) =
      ∑ k ∈ Finset.range n,
        ((b.β ^ (2 ^ k) * x) ^ (2 ^ i)) * ((b.β ^ (2 ^ k) * y) ^ (2 ^ j)) * b.α ^ (2 ^ k) := by
    intro i j
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      Nat.mul_comm (2 ^ i), Nat.mul_comm (2 ^ j)]
    ring
  simp_rw [hexpand]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [← Finset.sum_mul]
  congr 1
  rw [Finset.sum_mul_sum]

/-- **Lemma 4.2**: Combined statement of both explicit identities for
`normalBasisInfOp n b.α b.β x y`. -/
theorem normalBasisInfOp_eq_diag_add_upper_and_trace {n : ℕ} (hn : 0 < n) {F : Type*} [Field F]
    [Module (ZMod 2) F] (hV : InVarietyV n F) (b : DualNormalBasis n F) (x y : F) :
    normalBasisInfOp n b.α b.β x y =
      x ^ (2 ^ (n - 1)) * y ^ (2 ^ (n - 1)) +
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.Ioo i n,
          ffTrace n (b.α * b.β ^ (2 ^ i) * b.β ^ (2 ^ j)) *
            (x ^ (2 ^ i) * y ^ (2 ^ j) + x ^ (2 ^ j) * y ^ (2 ^ i)) ∧
    normalBasisInfOp n b.α b.β x y =
      ∑ k ∈ Finset.range n,
        ffTrace n (b.β ^ (2 ^ k) * x) * ffTrace n (b.β ^ (2 ^ k) * y) * b.α ^ (2 ^ k) :=
  ⟨normalBasisInfOp_eq_diag_add_upper hn hV b x y, normalBasisInfOp_eq_sum_trace b x y⟩

/-- **Proposition 4.5(ii)**: Commutativity of `normalBasisInfOp n α β`. -/
theorem normalBasisInfOp_comm {n : ℕ} {F : Type*} [CommSemiring F] (α β x y : F) :
    normalBasisInfOp n α β x y = normalBasisInfOp n α β y x := by
  simp only [normalBasisInfOp_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have htr :
      ffTrace n (α * β ^ (2 ^ i) * β ^ (2 ^ j)) = ffTrace n (α * β ^ (2 ^ j) * β ^ (2 ^ i)) := by
    congr 1; rw [mul_assoc, mul_comm (β ^ (2 ^ i)), ← mul_assoc]
  rw [htr, mul_assoc _ (x ^ (2 ^ j)), mul_comm (x ^ (2 ^ j)) (y ^ (2 ^ i)), ← mul_assoc]

/-- Left distributivity of `normalBasisInfOp n α β` over `+` in characteristic `2` (Lemma 4.1). -/
theorem isDistributiveOp_normalBasisInfOp {n : ℕ} {F : Type*} [CommRing F]
    (hchar : IsCharTwo F) (α β : F) :
    IsDistributiveOp F (normalBasisInfOp n α β) := by
  intro a b c
  simp only [normalBasisInfOp_apply, add_pow_two_pow_of_isCharTwo hchar, mul_add, add_mul,
    Finset.sum_add_distrib]

/-- **Lemma 4.3**: On the normal basis elements `α_i = α^(2^i)`,
`α_i ∧ α_j = δ_{ij} α_i` for `i, j < n`. -/
theorem normalBasisInfOp_basis_self {n : ℕ} {F : Type*} [Field F] [Module (ZMod 2) F]
    (b : DualNormalBasis n F) {i j : ℕ} (hi : i < n) (hj : j < n) :
    normalBasisInfOp n b.α b.β (b.α ^ (2 ^ i)) (b.α ^ (2 ^ j)) =
      if i = j then b.α ^ (2 ^ i) else 0 := by
  rw [normalBasisInfOp_eq_sum_trace b]
  have hterm : ∀ k ∈ Finset.range n,
      ffTrace n (b.β ^ (2 ^ k) * b.α ^ (2 ^ i)) *
        ffTrace n (b.β ^ (2 ^ k) * b.α ^ (2 ^ j)) * b.α ^ (2 ^ k) =
      if k = i then (if i = j then b.α ^ (2 ^ i) else 0) else 0 := by
    intro k hk
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hki : ffTrace n (b.β ^ (2 ^ k) * b.α ^ (2 ^ i)) = if i = k then 1 else 0 := by
      rw [mul_comm]; simpa [Fin.ext_iff] using b.hdual ⟨i, hi⟩ ⟨k, hk_lt⟩
    have hkj : ffTrace n (b.β ^ (2 ^ k) * b.α ^ (2 ^ j)) = if j = k then 1 else 0 := by
      rw [mul_comm]; simpa [Fin.ext_iff] using b.hdual ⟨j, hj⟩ ⟨k, hk_lt⟩
    rw [hki, hkj]
    by_cases hki_eq : k = i
    · subst hki_eq
      by_cases hkj_eq : k = j
      · subst hkj_eq; simp
      · simp [hkj_eq, Ne.symm hkj_eq]
    · simp [hki_eq, Ne.symm hki_eq]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr hi) h]

/-- Subset sum `x(I) = ∑ i ∈ I, α^(2^i)` for `I ⊆ {0, ..., n - 1}` (Section 4, p. 6). -/
@[expose] def basisSubsetSum {n : ℕ} {F : Type*} [Semiring F] (α : F) (I : Finset (Fin n)) : F :=
  ∑ i ∈ I, α ^ (2 ^ (i : ℕ))

theorem basisSubsetSum_def {n : ℕ} {F : Type*} [Semiring F] (α : F) :
    basisSubsetSum (n := n) α = fun (I : Finset (Fin n)) ↦ ∑ i ∈ I, α ^ (2 ^ (i : ℕ)) :=
  rfl

@[simp]
theorem basisSubsetSum_apply {n : ℕ} {F : Type*} [Semiring F] (α : F) (I : Finset (Fin n)) :
    basisSubsetSum α I = ∑ i ∈ I, α ^ (2 ^ (i : ℕ)) :=
  rfl

/-- **Lemma 4.4(i)**: `x({0, ..., n - 1}) = 1` in `F`. -/
theorem basisSubsetSum_univ_eq_one {n : ℕ} (hn : 0 < n) {F : Type*} [Field F]
    [Module (ZMod 2) F] (hV : InVarietyV n F) (b : DualNormalBasis n F) :
    basisSubsetSum b.α (Finset.univ : Finset (Fin n)) = 1 := by
  have hsum : basisSubsetSum b.α (Finset.univ : Finset (Fin n)) = ffTrace n b.α := by
    rw [basisSubsetSum_apply, Fin.sum_univ_eq_sum_range (fun i ↦ b.α ^ (2 ^ i)) n,
      ffTrace_apply]
  have hne : ffTrace n b.α ≠ 0 := by
    intro h0
    have hlin : ∑ i : Fin n, (1 : ZMod 2) • b.α ^ (2 ^ (i : ℕ)) = 0 := by
      simpa [basisSubsetSum_apply] using hsum.trans h0
    exact one_ne_zero (Fintype.linearIndependent_iff.mp b.hα (fun _ ↦ 1) hlin ⟨0, hn⟩)
  rw [hsum]
  exact (ffTrace_mem_zero_one hV b.α).resolve_left hne

/-- **Lemma 4.4(ii)**: `x(I) ∧ x(J) = x(I ∩ J)` for all
`I, J ⊆ {0, ..., n - 1}`. -/
theorem normalBasisInfOp_basisSubsetSum {n : ℕ} {F : Type*} [Field F] [Module (ZMod 2) F]
    (hV : InVarietyV n F) (b : DualNormalBasis n F) (I J : Finset (Fin n)) :
    normalBasisInfOp n b.α b.β (basisSubsetSum b.α I) (basisSubsetSum b.α J) =
      basisSubsetSum b.α (I ∩ J) := by
  have hleft : ∀ (S : Finset (Fin n)) (y : F),
      normalBasisInfOp n b.α b.β (∑ i ∈ S, b.α ^ (2 ^ (i : ℕ))) y =
        ∑ i ∈ S, normalBasisInfOp n b.α b.β (b.α ^ (2 ^ (i : ℕ))) y := by
    intro S y
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, normalBasisInfOp_apply, zero_pow (Nat.two_pow_pos _).ne',
        mul_zero, zero_mul, Finset.sum_const_zero]
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        isDistributiveOp_normalBasisInfOp hV.1 b.α b.β, ih]
  have hright : ∀ (x : F) (S : Finset (Fin n)),
      normalBasisInfOp n b.α b.β x (∑ j ∈ S, b.α ^ (2 ^ (j : ℕ))) =
        ∑ j ∈ S, normalBasisInfOp n b.α b.β x (b.α ^ (2 ^ (j : ℕ))) := fun x S ↦ by
    rw [normalBasisInfOp_comm, hleft]
    exact Finset.sum_congr rfl fun j _ ↦ normalBasisInfOp_comm b.α b.β _ _
  simp only [basisSubsetSum_apply]
  rw [hleft]
  simp_rw [hright]
  have hinner : ∀ i ∈ I,
      ∑ j ∈ J, normalBasisInfOp n b.α b.β (b.α ^ (2 ^ (i : ℕ))) (b.α ^ (2 ^ (j : ℕ))) =
        if i ∈ J then b.α ^ (2 ^ (i : ℕ)) else 0 := fun i _ ↦ by
    have hdiag : ∀ j ∈ J,
        normalBasisInfOp n b.α b.β (b.α ^ (2 ^ (i : ℕ))) (b.α ^ (2 ^ (j : ℕ))) =
          if j = i then b.α ^ (2 ^ (i : ℕ)) else 0 := fun j _ ↦ by
      rw [normalBasisInfOp_basis_self b i.isLt j.isLt]
      by_cases hij : i = j
      · subst hij; simp
      · simp [Ne.symm hij, Fin.val_ne_of_ne hij]
    rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq']
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.filter_mem_eq_inter]

private theorem pos_of_field_card_eq_two_pow {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (hcard : Fintype.card F = 2 ^ n) : 0 < n := by
  have hgt : 1 < 2 ^ n := hcard ▸ Fintype.one_lt_card
  exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hgt

private theorem exists_basisSubsetSum_eq {n : ℕ} {F : Type*} [Field F] [Module (ZMod 2) F]
    [Fintype F] (hcard : Fintype.card F = 2 ^ n) (b : DualNormalBasis n F) (x : F) :
    ∃ I : Finset (Fin n), x = basisSubsetSum b.α I := by
  have hn : 0 < n := pos_of_field_card_eq_two_pow hcard
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hfinrank : Module.finrank (ZMod 2) F = n :=
    Nat.pow_right_injective (by norm_num) (hcard ▸ FiniteField.pow_finrank_eq_card 2 F)
  have hcard_eq : Fintype.card (Fin n) = Module.finrank (ZMod 2) F := by
    rw [Fintype.card_fin, hfinrank]
  let B := basisOfLinearIndependentOfCardEqFinrank b.hα hcard_eq
  refine ⟨Finset.univ.filter (fun i : Fin n ↦ B.repr x i = 1), ?_⟩
  conv_lhs => rw [← B.sum_repr x]
  rw [basisSubsetSum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hBi : B i = b.α ^ (2 ^ (i : ℕ)) :=
    congr_fun (coe_basisOfLinearIndependentOfCardEqFinrank b.hα hcard_eq) i
  rw [hBi]
  rcases B.repr x i with ⟨_ | _ | m, hlt⟩
  · change (0 : ZMod 2) • b.α ^ (2 ^ (i : ℕ)) = if (0 : ZMod 2) = 1 then _ else _; simp
  · change (1 : ZMod 2) • b.α ^ (2 ^ (i : ℕ)) = if (1 : ZMod 2) = 1 then _ else _; simp
  · exact absurd hlt (Nat.not_lt_of_ge (Nat.le_add_left 2 m))

private theorem inVarietyV_of_card_eq_two_pow {n : ℕ} (hn : 0 < n) {F : Type*} [Field F]
    [Fintype F] (hcard : Fintype.card F = 2 ^ n) : InVarietyV n F :=
  inVarietyV_of_pow_eq_self hn fun x ↦ by rw [← hcard]; exact FiniteField.pow_card x

/-- **Proposition 4.5(i)**: Idempotence `x ∧ x = x` of `normalBasisInfOp` on
a field `F` of cardinality `2 ^ n`. -/
theorem normalBasisInfOp_idem {n : ℕ} {F : Type*} [Field F] [Module (ZMod 2) F] [Fintype F]
    (hcard : Fintype.card F = 2 ^ n) (b : DualNormalBasis n F) (x : F) :
    normalBasisInfOp n b.α b.β x x = x := by
  have hV := inVarietyV_of_card_eq_two_pow (pos_of_field_card_eq_two_pow hcard) hcard
  obtain ⟨I, rfl⟩ := exists_basisSubsetSum_eq hcard b x
  rw [normalBasisInfOp_basisSubsetSum hV b I I, Finset.inter_self]

/-- **Proposition 4.5(iii)**: Associativity `(x ∧ y) ∧ z = x ∧ (y ∧ z)` of
`normalBasisInfOp` on a field `F` of cardinality `2 ^ n`. -/
theorem normalBasisInfOp_assoc {n : ℕ} {F : Type*} [Field F] [Module (ZMod 2) F] [Fintype F]
    (hcard : Fintype.card F = 2 ^ n) (b : DualNormalBasis n F) (x y z : F) :
    normalBasisInfOp n b.α b.β (normalBasisInfOp n b.α b.β x y) z =
      normalBasisInfOp n b.α b.β x (normalBasisInfOp n b.α b.β y z) := by
  have hV := inVarietyV_of_card_eq_two_pow (pos_of_field_card_eq_two_pow hcard) hcard
  obtain ⟨I, rfl⟩ := exists_basisSubsetSum_eq hcard b x
  obtain ⟨J, rfl⟩ := exists_basisSubsetSum_eq hcard b y
  obtain ⟨K, rfl⟩ := exists_basisSubsetSum_eq hcard b z
  rw [normalBasisInfOp_basisSubsetSum hV b I J, normalBasisInfOp_basisSubsetSum hV b (I ∩ J) K,
    normalBasisInfOp_basisSubsetSum hV b J K, normalBasisInfOp_basisSubsetSum hV b I (J ∩ K),
    Finset.inter_assoc]

/-- **Proposition 4.5(iv)**: Top identity `x ∧ 1 = x` of `normalBasisInfOp` on
a field `F` of cardinality `2 ^ n`. -/
theorem normalBasisInfOp_inf_one {n : ℕ} {F : Type*} [Field F] [Module (ZMod 2) F] [Fintype F]
    (hcard : Fintype.card F = 2 ^ n) (b : DualNormalBasis n F) (x : F) :
    normalBasisInfOp n b.α b.β x 1 = x := by
  have hn := pos_of_field_card_eq_two_pow hcard
  have hV := inVarietyV_of_card_eq_two_pow hn hcard
  obtain ⟨I, rfl⟩ := exists_basisSubsetSum_eq hcard b x
  rw [← basisSubsetSum_univ_eq_one hn hV b, normalBasisInfOp_basisSubsetSum hV b I Finset.univ,
    Finset.inter_univ]

@[instance_reducible]
private def mkDerivedBooleanAlgebra {R : Type*} [Ring R] (hchar : IsCharTwo R)
    (inf : R → R → R) (hidem : ∀ x, inf x x = x) (hcomm : ∀ x y, inf x y = inf y x)
    (hassoc : ∀ x y z, inf (inf x y) z = inf x (inf y z))
    (hdistrib : IsDistributiveOp R inf) (hinf_one : ∀ x, inf x 1 = x) : BooleanAlgebra R :=
  let hlat : Lattice R := @Lattice.mk' R ⟨derivedSup inf⟩ ⟨inf⟩
    (derivedSup_comm hcomm) (derivedSup_assoc hcomm hassoc hdistrib) hcomm hassoc
    (fun a b ↦ by
      change derivedSup inf a (inf a b) = a; rw [derivedSup_comm hcomm]
      exact inf_derivedSup_self hchar hidem hcomm hassoc a b)
    (fun a b ↦ by
      change inf a (derivedSup inf a b) = a; rw [hcomm]
      exact derivedSup_inf_self hchar hidem hcomm hassoc hdistrib a b)
  let hdist : DistribLattice R := @DistribLattice.ofInfSupLe R hlat fun a b c ↦ le_of_eq <| by
    change inf a (derivedSup inf b c) = derivedSup inf (inf a b) (inf a c)
    rw [hcomm a (derivedSup inf b c), derivedSup_inf_distrib_right hidem hcomm hassoc hdistrib,
      hcomm b a, hcomm c a]
  { hdist with
    compl := fun x ↦ x + 1, top := 1, bot := 0
    inf_compl_le_bot := fun x ↦ by
      change inf x (x + 1) ≤ 0; rw [inf_add_one_self hchar hidem hcomm hdistrib hinf_one x]
    top_le_sup_compl := fun x ↦ by
      change (1 : R) ≤ derivedSup inf x (x + 1)
      rw [derivedSup_add_one_self hchar hidem hcomm hdistrib hinf_one x]
    le_top := fun a ↦ by
      change derivedSup inf a 1 = 1; simp only [derivedSup_def, hinf_one a]
      calc a + 1 + a = (a + a) + 1 := by abel
        _ = 1 := by rw [hchar a, zero_add]
    bot_le := fun a ↦ by
      change derivedSup inf 0 a = a; simp only [derivedSup_def]
      have h0 : inf 0 a = 0 := add_left_cancel <| by
        have h := hdistrib 0 0 a; rw [zero_add] at h
        rw [← h, add_zero]
      rw [h0, zero_add, add_zero] }

/-- **Theorem 4.6**: Equipping a finite field `F` of cardinality `2 ^ n` with a
`BooleanAlgebra` structure via `normalBasisInfOp n b.α b.β`, `derivedSup`, complement `x + 1`,
`⊥ = 0`, and `⊤ = 1`. -/
@[instance_reducible]
def fieldDerivedBooleanAlgebra {n : ℕ} {F : Type*} [Field F] [Module (ZMod 2) F] [Fintype F]
    (hcard : Fintype.card F = 2 ^ n) (b : DualNormalBasis n F) : BooleanAlgebra F :=
  have hV := inVarietyV_of_card_eq_two_pow (pos_of_field_card_eq_two_pow hcard) hcard
  mkDerivedBooleanAlgebra hV.1 (normalBasisInfOp n b.α b.β) (normalBasisInfOp_idem hcard b)
    (normalBasisInfOp_comm b.α b.β) (normalBasisInfOp_assoc hcard b)
    (isDistributiveOp_normalBasisInfOp hV.1 b.α b.β) (normalBasisInfOp_inf_one hcard b)

end NormalBasisBooleanAlgebra

section VarietyRepresentationAndTermBooleanAlgebra

universe u

/-- Every ring `R ∈ 𝒱_n` (`n > 0`) is reduced (`IsReduced R`). -/
theorem isReduced_of_inVarietyV {n : ℕ} (hn : 0 < n) {R : Type*} [CommRing R]
    (hV : InVarietyV n R) : IsReduced R := by
  refine ⟨fun a ⟨k, hk⟩ ↦ ?_⟩
  have hiter : ∀ m : ℕ, a ^ ((2 ^ n) ^ m) = a := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_mul, ih, hV.2 a]
  have hle : k ≤ (2 ^ n) ^ k := (Nat.lt_pow_self (Nat.one_lt_two_pow hn.ne')).le
  rw [← hiter k, (Nat.add_sub_of_le hle).symm, pow_add, hk, zero_mul]

/-- Every ring `R ∈ 𝒱_n` (`n > 0`) has zero nilradical (`nilradical R = ⊥`). -/
theorem nilradical_eq_bot_of_inVarietyV {n : ℕ} (hn : 0 < n) {R : Type*} [CommRing R]
    (hV : InVarietyV n R) : nilradical R = ⊥ :=
  eq_bot_iff.mpr fun x ⟨k, hk⟩ ↦ (isReduced_of_inVarietyV hn hV).eq_zero x ⟨k, hk⟩

private theorem inVarietyV_quotient_of_surjective {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (hV : InVarietyV n R) (f : R →+* S) (hf : Function.Surjective f) : InVarietyV n S := by
  refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := hf y; rw [← map_add, hV.1 x, map_zero]
  · obtain ⟨x, rfl⟩ := hf y; rw [← map_pow, hV.2 x]

private theorem dvd_of_two_pow_sub_one_dvd {d n : ℕ} (hd : 0 < d)
    (hdvd : 2 ^ d - 1 ∣ 2 ^ n - 1) : d ∣ n := by
  rw [Nat.dvd_iff_mod_eq_zero]
  by_contra hr0
  have hr_pos : 0 < n % d := Nat.pos_of_ne_zero hr0
  have hr_lt : n % d < d := Nat.mod_lt n hd
  set k := n / d
  set r := n % d
  have hdvd_dk : 2 ^ d - 1 ∣ 2 ^ (d * k) - 1 := by
    rw [pow_mul]; simpa using Nat.sub_dvd_pow_sub_pow (2 ^ d) 1 k
  have hdecomp : 2 ^ n - 1 = (2 ^ (d * k) - 1) * 2 ^ r + (2 ^ r - 1) := by
    zify [Nat.one_le_two_pow (n := d * k), Nat.one_le_two_pow (n := r),
      Nat.one_le_two_pow (n := n)]
    rw [(Nat.div_add_mod n d).symm, pow_add]; ring
  rw [hdecomp] at hdvd
  have hdvd_r : 2 ^ d - 1 ∣ 2 ^ r - 1 :=
    (Nat.dvd_add_right (dvd_mul_of_dvd_left hdvd_dk (2 ^ r))).mp hdvd
  have hpos_r : 0 < 2 ^ r - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow hr_pos.ne')
  have hlt_r : 2 ^ r - 1 < 2 ^ d - 1 :=
    Nat.sub_lt_sub_right Nat.one_le_two_pow (Nat.pow_lt_pow_right (by norm_num) hr_lt)
  exact Nat.not_lt.mpr (Nat.le_of_dvd hpos_r hdvd_r) hlt_r

private theorem exists_ringHom_quotient_prime_galoisField {n : ℕ} (hn : 0 < n) {R : Type*}
    [CommRing R] (hV : InVarietyV n R) (p : PrimeSpectrum R) :
    ∃ ψ : (R ⧸ p.asIdeal) →+* GaloisField 2 n, Function.Injective ψ := by
  classical
  have : p.asIdeal.IsPrime := p.isPrime
  let K := R ⧸ p.asIdeal
  have hVK : InVarietyV n K :=
    inVarietyV_quotient_of_surjective hV (Ideal.Quotient.mk p.asIdeal) Ideal.Quotient.mk_surjective
  have hfinK : Finite K := by
    let P : Polynomial K := Polynomial.X ^ (2 ^ n) - Polynomial.X
    have hP : P ≠ 0 := Polynomial.X_pow_sub_X_ne_zero (Nat.one_lt_two_pow hn.ne')
    refine Finite.of_injective (fun u : K ↦ (⟨u, ?_⟩ : P.roots.toFinset)) fun u v h ↦ ?_
    · rw [Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def]
      simp [P, hVK.2 u]
    · exact Subtype.mk.inj h
  let : Field K := (Finite.isField_of_domain K).toField
  let : Fintype K := Fintype.ofFinite K
  have h2K : (2 : K) = 0 := one_add_one_eq_two.symm.trans (hVK.1 1)
  have hcharK : CharP K 2 := by
    refine ⟨fun m ↦ ?_⟩
    rw [Nat.dvd_iff_mod_eq_zero]
    have hmod : (m : K) = ((m % 2 : ℕ) : K) := by
      conv_lhs => rw [← Nat.div_add_mod m 2]
      push_cast; rw [h2K, zero_mul, zero_add]
    rw [hmod]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm]
  obtain ⟨d, _, hcardK⟩ := FiniteField.card K 2
  have hnatCardK : Nat.card K = 2 ^ (d : ℕ) := Nat.card_eq_fintype_card.trans hcardK
  have hdvd_sub : 2 ^ (d : ℕ) - 1 ∣ 2 ^ n - 1 := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
    have hord : orderOf g = 2 ^ (d : ℕ) - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, hnatCardK]
    have hg_pow : g ^ (2 ^ n - 1) = 1 := by
      apply Units.ext; push_cast
      exact mul_right_cancel₀ g.ne_zero <| by
        rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow, hVK.2 (g : K), one_mul]
    rw [← hord]; exact orderOf_dvd_of_pow_eq_one hg_pow
  let : Algebra (ZMod 2) K := ZMod.algebra K 2
  have hfinrankK : Module.finrank (ZMod 2) K = (d : ℕ) :=
    Nat.pow_right_injective (by norm_num) (hnatCardK ▸ FiniteField.pow_finrank_eq_natCard 2 K)
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod 2) (K := K)
    (L := GaloisField 2 n) (by
      rw [hfinrankK, GaloisField.finrank 2 hn.ne']
      exact dvd_of_two_pow_sub_one_dvd d.pos hdvd_sub)
  exact ⟨φ.toRingHom, φ.toRingHom.injective⟩

/-- **Proposition 4.7**: For `n > 0`, a unitary commutative ring `R` belongs
to the variety `𝒱_n` if and only if `R` embeds into a direct product of copies of
`GaloisField 2 n`. -/
theorem varietyV_iff_embeds_pi_galoisField {n : ℕ} (hn : 0 < n) {R : Type u} [CommRing R] :
    InVarietyV n R ↔
      ∃ (I : Type u) (f : R →+* (I → GaloisField 2 n)), Function.Injective f := by
  constructor
  · intro hV
    have hnil : nilradical R = ⊥ := nilradical_eq_bot_of_inVarietyV hn hV
    choose ψ hψ_inj using fun p : PrimeSpectrum R ↦
      exists_ringHom_quotient_prime_galoisField hn hV p
    refine ⟨PrimeSpectrum R, RingHom.pi fun p ↦ (ψ p).comp (Ideal.Quotient.mk p.asIdeal), ?_⟩
    rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [RingHom.mem_ker] at hx
    have hmem_primes : x ∈ sInf {J : Ideal R | J.IsPrime} := by
      rw [Ideal.mem_sInf]
      intro J hJ
      have hp : (ψ ⟨J, hJ⟩) (Ideal.Quotient.mk J x) = 0 := congr_fun hx (⟨J, hJ⟩ : PrimeSpectrum R)
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      exact hψ_inj ⟨J, hJ⟩ (hp.trans (map_zero _).symm)
    rwa [← nilradical_eq_sInf, hnil] at hmem_primes
  · rintro ⟨I, f, hf⟩
    have hVG : InVarietyV n (GaloisField 2 n) := galoisField_two_inVarietyV hn
    refine ⟨fun x ↦ hf (funext fun i ↦ ?_), fun x ↦ hf (funext fun i ↦ ?_)⟩
    · have h1 := hVG.1 (f x i); simp [map_add, h1]
    · simp [map_pow, hVG.2]

/-- Binary ring term operation `∑ i < n, ∑ j < n, if c i j then x^(2^i) * y^(2^j) else 0`
parameterized by a `{0, 1}` coefficient table `c : Fin n → Fin n → Bool`. -/
@[expose] def varietyTermInfOp (n : ℕ) (c : Fin n → Fin n → Bool) {R : Type*}
    [NonUnitalSemiring R] (x y : R) : R :=
  ∑ i : Fin n, ∑ j : Fin n,
    if c i j then posPow x (2 ^ (i : ℕ)) * posPow y (2 ^ (j : ℕ)) else 0

theorem varietyTermInfOp_def (n : ℕ) (c : Fin n → Fin n → Bool) {R : Type*}
    [NonUnitalSemiring R] :
    varietyTermInfOp n c (R := R) = fun x y ↦
      ∑ i : Fin n, ∑ j : Fin n,
        if c i j then posPow x (2 ^ (i : ℕ)) * posPow y (2 ^ (j : ℕ)) else 0 :=
  rfl

@[simp]
theorem varietyTermInfOp_apply (n : ℕ) (c : Fin n → Fin n → Bool) {R : Type*}
    [NonUnitalSemiring R] (x y : R) :
    varietyTermInfOp n c x y =
      ∑ i : Fin n, ∑ j : Fin n,
        if c i j then posPow x (2 ^ (i : ℕ)) * posPow y (2 ^ (j : ℕ)) else 0 :=
  rfl

/-- `varietyTermInfOp n c` commutes with every unital ring homomorphism. -/
theorem map_varietyTermInfOp {n : ℕ} (c : Fin n → Fin n → Bool) {R S : Type*} [Semiring R]
    [Semiring S] (g : R →+* S) (x y : R) :
    g (varietyTermInfOp n c x y) = varietyTermInfOp n c (g x) (g y) := by
  simp only [varietyTermInfOp_apply, posPow_eq_pow _ (Nat.two_pow_pos _), map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  cases c i j <;> simp [map_mul, map_pow]

/-- Left distributivity of `varietyTermInfOp n c` over `+` in characteristic `2`. -/
theorem isDistributiveOp_varietyTermInfOp {n : ℕ} (c : Fin n → Fin n → Bool) {R : Type*}
    [NonUnitalCommRing R] (hchar : IsCharTwo R) :
    IsDistributiveOp R (varietyTermInfOp n c) := by
  intro a b d
  simp only [varietyTermInfOp_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  cases c i j <;> simp [add_posPow_two_pow_of_isCharTwo hchar, add_mul]

/-- **Theorem 4.8**: For every positive integer `n`, there exists a binary ring
term operation `∧ = varietyTermInfOp n c` such that for every unitary commutative ring
`R ∈ 𝒱_n`, `(R, ∨, ∧, ', 0, 1)` with `x ∨ y := x + y + (x ∧ y)` and `x' := x + 1` is a
Boolean algebra. -/
theorem varietyV_exists_term_booleanAlgebra {n : ℕ} (hn : 0 < n) :
    ∃ c : Fin n → Fin n → Bool,
      ∀ {R : Type*} [CommRing R], InVarietyV n R →
        ∃ ba : BooleanAlgebra R,
          ba.inf = varietyTermInfOp n c ∧
          ba.sup = derivedSup (varietyTermInfOp n c) ∧
          ba.compl = (· + 1) ∧
          ba.bot = 0 ∧
          ba.top = 1 := by
  classical
  obtain ⟨b⟩ := exists_dualNormalBasis n hn
  let F := GaloisField 2 n
  have hVF : InVarietyV n F := galoisField_two_inVarietyV hn
  let : Fintype F := Fintype.ofFinite F
  have hcardF : Fintype.card F = 2 ^ n := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 (n := n) hn.ne']
  let c : Fin n → Fin n → Bool := fun i j ↦
    decide (ffTrace n (b.α * b.β ^ (2 ^ (i : ℕ)) * b.β ^ (2 ^ (j : ℕ))) = 1)
  have hagree_F : ∀ x y : F, varietyTermInfOp n c x y = normalBasisInfOp n b.α b.β x y := by
    intro x y
    dsimp only [c]
    simp only [varietyTermInfOp_apply, posPow_eq_pow _ (Nat.two_pow_pos _),
      normalBasisInfOp_apply, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rcases ffTrace_mem_zero_one hVF (b.α * b.β ^ (2 ^ (i : ℕ)) * b.β ^ (2 ^ (j : ℕ))) with
      h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp
  refine ⟨c, fun {R} _ hVR ↦ ?_⟩
  obtain ⟨I, f, hf⟩ := (varietyV_iff_embeds_pi_galoisField hn).mp hVR
  have heval : ∀ (idx : I) (x y : R),
      f (varietyTermInfOp n c x y) idx = normalBasisInfOp n b.α b.β (f x idx) (f y idx) := by
    intro idx x y
    let ev : R →+* F := (Pi.evalRingHom (fun _ : I ↦ F) idx).comp f
    change ev (varietyTermInfOp n c x y) = normalBasisInfOp n b.α b.β (ev x) (ev y)
    rw [map_varietyTermInfOp, hagree_F]
  refine ⟨mkDerivedBooleanAlgebra hVR.1 (varietyTermInfOp n c)
    (fun x ↦ hf <| funext fun idx ↦ by rw [heval, normalBasisInfOp_idem hcardF b])
    (fun x y ↦ hf <| funext fun idx ↦ by rw [heval, heval, normalBasisInfOp_comm])
    (fun x y z ↦ hf <| funext fun idx ↦ by
      rw [heval, heval, heval, heval, normalBasisInfOp_assoc hcardF b])
    (isDistributiveOp_varietyTermInfOp c hVR.1)
    (fun x ↦ hf <| funext fun idx ↦ by
      rw [heval, map_one, Pi.one_apply, normalBasisInfOp_inf_one hcardF b]),
    rfl, rfl, rfl, rfl, rfl⟩

end VarietyRepresentationAndTermBooleanAlgebra

end Papers.arxiv_2607_07323
