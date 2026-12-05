module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swastik Kopparty, Itzhak Tamo, "Algebraic
   Expander Codes", arXiv:2603.24788 (v1), https://arxiv.org/abs/2603.24788. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_24788.BaseDegree
public import Papers.arxiv_2603_24788.PolytopeVolume
public import Papers.arxiv_2603_24788.AffineGroup
public import Papers.arxiv_2603_24788.AffineOrbitCode
public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import Mathlib.FieldTheory.SplittingField.Construction

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# First Algebraic Expander Code Instantiation: Ambient Field, Subgroups, and Rate Bound

This file formalizes Section 4 (and Appendix B) of Swastik Kopparty and Itzhak Tamo,
*Algebraic Expander Codes* (`arXiv:2603.24788v1`):

- **Ambient finite field and subgroups** (Section 4.1): `firstGPoly`, `FirstField p m`,
  `firstSubgroupG`, `firstSubfield`, `firstSubgroupH`, their cardinalities `|G| = p ^ m` and
  `|H| = p ^ m - 1`, and their invariant polynomials `g(X) = X ^ (p ^ m) + X ^ p + X` and
  `h(X) = X ^ (p ^ m - 1)`.
- **Moore-type linear independence and `|S| = p ^ (m ^ 2)`** (Lemma 4.1, Appendix B):
  `linearIndependent_firstSubfield_of_firstSubgroupG` and `card_span_firstSubgroupG_eq`.
- **Frobenius $h$-base degree weights** (Lemma 4.4):
  `firstWeight` and `baseDegree_firstH_firstG_pow_prime_pow`.
- **Finite-`p` and asymptotic rate lower bound** (Section 4.2, Theorem 4.3 rate bound):
  `finrank_messageSpace_first_ge`, `eventually_one_le_finrank_messageSpace_first`, and
  `liminf_rate_first_ge`.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2603_24788

open Polynomial

/-! ### 1. Concrete Ambient Finite Field `FirstField p m` and Subgroups `G`, `H` -/

section AmbientFieldAndSubgroups

/-- The linearized polynomial `g(X) = X ^ (p ^ m) + X ^ p + X` of Section 4.1. -/
noncomputable def firstGPoly (F : Type*) [Semiring F] (p m : ℕ) : F[X] :=
  X ^ (p ^ m) + X ^ p + X

/-- Definitional unfolding of `firstGPoly`. -/
theorem firstGPoly_def (F : Type*) [Semiring F] (p m : ℕ) :
    firstGPoly F p m = X ^ (p ^ m) + X ^ p + X := (rfl)

/-- Pointwise evaluation of `firstGPoly F p m`. -/
@[simp]
theorem eval_firstGPoly (F : Type*) [CommSemiring F] (p m : ℕ) (x : F) :
    (firstGPoly F p m).eval x = x ^ (p ^ m) + x ^ p + x := by
  simp [firstGPoly]

private lemma degree_X_pow_add_X_lt {F : Type*} [Semiring F] [Nontrivial F] {p m : ℕ}
    (hp : 2 ≤ p) (hm : 2 ≤ m) :
    (X ^ p + X : F[X]).degree < ((X ^ (p ^ m) : F[X])).degree := by
  have hlt1 : p < p ^ m := by
    simpa only [pow_one] using Nat.pow_lt_pow_right (by omega) (by omega : 1 < m)
  rw [Polynomial.degree_X_pow]
  refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
  · rw [Polynomial.degree_X_pow]; exact Nat.cast_lt.mpr hlt1
  · rw [Polynomial.degree_X]; exact Nat.cast_lt.mpr (by omega : 1 < p ^ m)

/-- `firstGPoly F p m` has `natDegree = p ^ m` for `2 ≤ p` and `2 ≤ m`. -/
theorem natDegree_firstGPoly {F : Type*} [Semiring F] [Nontrivial F] {p m : ℕ}
    (hp : 2 ≤ p) (hm : 2 ≤ m) : (firstGPoly F p m).natDegree = p ^ m := by
  rw [firstGPoly_def, add_assoc,
    Polynomial.natDegree_add_eq_left_of_degree_lt (degree_X_pow_add_X_lt hp hm),
    Polynomial.natDegree_X_pow]

/-- `firstGPoly F p m` is monic for `2 ≤ p` and `2 ≤ m`. -/
theorem monic_firstGPoly {F : Type*} [Semiring F] [Nontrivial F] {p m : ℕ}
    (hp : 2 ≤ p) (hm : 2 ≤ m) : (firstGPoly F p m).Monic := by
  rw [firstGPoly_def, add_assoc]
  exact (Polynomial.monic_X_pow (p ^ m)).add_of_left (degree_X_pow_add_X_lt hp hm)

/-- Over any commutative ring of characteristic `p`, `derivative (firstGPoly F p m) = 1` for
`1 ≤ m`. -/
theorem derivative_firstGPoly (F : Type*) [CommRing F] {p : ℕ} [CharP F p] {m : ℕ} (hm : 1 ≤ m) :
    Polynomial.derivative (firstGPoly F p m) = 1 := by
  have hp0 : ((p : ℕ) : F) = 0 := CharP.cast_eq_zero F p
  have hpm0 : ((p ^ m : ℕ) : F) = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    rw [pow_succ, Nat.cast_mul, hp0, mul_zero]
  simp [firstGPoly_def, Polynomial.derivative_add, Polynomial.derivative_X_pow, hpm0]

/-- Over any field of characteristic `p`, `firstGPoly F p m` is separable for `1 ≤ m`. -/
theorem separable_firstGPoly (F : Type*) [Field F] {p : ℕ} [CharP F p] {m : ℕ} (hm : 1 ≤ m) :
    (firstGPoly F p m).Separable := by
  rw [Polynomial.Separable, derivative_firstGPoly F hm]; exact isCoprime_one_right

private abbrev FirstSplitField (p m : ℕ) [Fact p.Prime] : Type :=
  Polynomial.SplittingField (firstGPoly (GaloisField p m) p m)

private noncomputable instance instCharPFirstSplitField (p m : ℕ) [Fact p.Prime] :
    CharP (FirstSplitField p m) p :=
  charP_of_injective_ringHom
    (algebraMap (GaloisField p m) (FirstSplitField p m)).injective p

private noncomputable instance instAlgebraZModFirstSplitField (p m : ℕ) [Fact p.Prime] :
    Algebra (ZMod p) (FirstSplitField p m) :=
  ZMod.algebra (FirstSplitField p m) p

/-- Degree over `ZMod p` of the splitting field of `X ^ (p ^ m) + X ^ p + X` over
`GaloisField p m`. -/
noncomputable def firstSplitDegree (p m : ℕ) [Fact p.Prime] : ℕ :=
  Module.finrank (ZMod p) (FirstSplitField p m)

/-- Concrete ambient finite field `FirstField p m = GaloisField p (d * (m ^ 2 + m + 2))`
containing a splitting field of `firstGPoly` and satisfying
`|FirstField p m| ≥ p ^ (m ^ 2 + m + 2)`. -/
def FirstField (p m : ℕ) [Fact p.Prime] : Type :=
  GaloisField p (firstSplitDegree p m * (m ^ 2 + m + 2))

noncomputable instance instFieldFirstField (p m : ℕ) [Fact p.Prime] : Field (FirstField p m) :=
  inferInstanceAs (Field (GaloisField p (firstSplitDegree p m * (m ^ 2 + m + 2))))

instance instFiniteFirstField (p m : ℕ) [Fact p.Prime] : Finite (FirstField p m) :=
  inferInstanceAs (Finite (GaloisField p (firstSplitDegree p m * (m ^ 2 + m + 2))))

noncomputable instance instFintypeFirstField (p m : ℕ) [Fact p.Prime] : Fintype (FirstField p m) :=
  Fintype.ofFinite _

noncomputable instance instDecidableEqFirstField (p m : ℕ) [Fact p.Prime] :
    DecidableEq (FirstField p m) :=
  Classical.decEq _

instance instCharPFirstField (p m : ℕ) [Fact p.Prime] : CharP (FirstField p m) p :=
  inferInstanceAs (CharP (GaloisField p (firstSplitDegree p m * (m ^ 2 + m + 2))) p)

noncomputable instance instAlgebraZModFirstField (p m : ℕ) [Fact p.Prime] :
    Algebra (ZMod p) (FirstField p m) :=
  inferInstanceAs (Algebra (ZMod p) (GaloisField p (firstSplitDegree p m * (m ^ 2 + m + 2))))

/-- Cardinality of `FirstField p m`. -/
@[simp]
theorem card_firstField (p m : ℕ) [Fact p.Prime] :
    Fintype.card (FirstField p m) = p ^ (firstSplitDegree p m * (m ^ 2 + m + 2)) := by
  have hd_pos : 0 < firstSplitDegree p m :=
    Module.finrank_pos (R := ZMod p) (M := FirstSplitField p m)
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card p _ (Nat.mul_ne_zero (Nat.ne_of_gt hd_pos) (by positivity))

/-- `ZMod p`-dimension of `FirstField p m`. -/
theorem finrank_firstField (p m : ℕ) [Fact p.Prime] :
    Module.finrank (ZMod p) (FirstField p m) = firstSplitDegree p m * (m ^ 2 + m + 2) := by
  have hpow : p ^ Module.finrank (ZMod p) (FirstField p m) =
      p ^ (firstSplitDegree p m * (m ^ 2 + m + 2)) := by
    rw [FiniteField.pow_finrank_eq_natCard p (FirstField p m), Nat.card_eq_fintype_card,
      card_firstField]
  exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt hpow

/-- `m` divides `Module.finrank (ZMod p) (FirstField p m)` whenever `m ≠ 0`. -/
theorem dvd_finrank_firstField (p m : ℕ) [Fact p.Prime] (hm0 : m ≠ 0) :
    m ∣ Module.finrank (ZMod p) (FirstField p m) := by
  have hdvd : Module.finrank (ZMod p) (GaloisField p m) ∣ firstSplitDegree p m :=
    ⟨Module.finrank (GaloisField p m) (FirstSplitField p m),
      (Module.finrank_mul_finrank (ZMod p) (GaloisField p m) (FirstSplitField p m)).symm⟩
  rw [GaloisField.finrank p hm0] at hdvd
  rw [finrank_firstField]; exact dvd_mul_of_dvd_left hdvd _

/-- `firstGPoly (FirstField p m) p m` splits into linear factors over `FirstField p m`. -/
theorem splits_firstGPoly_firstField (p m : ℕ) [Fact p.Prime] :
    (firstGPoly (FirstField p m) p m).Splits := by
  let _ : Fintype (FirstSplitField p m) := Fintype.ofFinite _
  let E := IntermediateField.frobeniusPow (ZMod p) (FirstField p m) (firstSplitDegree p m)
  let _ : Fintype E := Fintype.ofFinite E
  have hdvd : firstSplitDegree p m ∣ Module.finrank (ZMod p) (FirstField p m) := by
    rw [finrank_firstField]; exact dvd_mul_right _ _
  have hcardEq : Fintype.card (FirstSplitField p m) = Fintype.card E := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← FiniteField.pow_finrank_eq_natCard p (FirstSplitField p m),
      IntermediateField.natCard_frobeniusPow_of_dvd hdvd, Nat.card_zmod]; rfl
  let ι : FirstSplitField p m →+* FirstField p m :=
    E.val.toRingHom.comp (FiniteField.ringEquivOfCardEq hcardEq).toRingHom
  have hsplitsF := (Polynomial.SplittingField.splits (firstGPoly (GaloisField p m) p m)).map ι
  have hmapEq :
      ((firstGPoly (GaloisField p m) p m).map
        (algebraMap (GaloisField p m) (FirstSplitField p m))).map ι =
      firstGPoly (FirstField p m) p m := by simp [firstGPoly_def]
  rwa [hmapEq] at hsplitsF

/-- The additive root subgroup `G = {x : F | x ^ (p ^ m) + x ^ p + x = 0} ≤ (F, +)`. -/
def firstSubgroupG (F : Type*) [Field F] (p : ℕ) [CharP F p] (m : ℕ) [Fact p.Prime] :
    AddSubgroup F where
  carrier := { x : F | (firstGPoly F p m).eval x = 0 }
  zero_mem' := by
    have hp0 : 0 < p := (Fact.out : p.Prime).pos
    simp [eval_firstGPoly, zero_pow (Nat.ne_of_gt (pow_pos hp0 m)), zero_pow (Nat.ne_of_gt hp0)]
  add_mem' {x y} hx hy := by
    change (firstGPoly F p m).eval x = 0 at hx
    change (firstGPoly F p m).eval y = 0 at hy
    change (firstGPoly F p m).eval (x + y) = 0
    rw [eval_firstGPoly] at hx hy ⊢
    rw [add_pow_char_pow (p := p) x y, add_pow_char (p := p) x y]; linear_combination hx + hy
  neg_mem' {x} hx := by
    change (firstGPoly F p m).eval x = 0 at hx
    change (firstGPoly F p m).eval (-x) = 0
    rw [eval_firstGPoly] at hx ⊢
    have hp0 : 0 < p := (Fact.out : p.Prime).pos
    have hsum : ((-x) ^ (p ^ m) + (-x) ^ p + (-x)) + (x ^ (p ^ m) + x ^ p + x) = 0 := by
      calc ((-x) ^ (p ^ m) + (-x) ^ p + (-x)) + (x ^ (p ^ m) + x ^ p + x)
          = (-x + x) ^ (p ^ m) + (-x + x) ^ p + (-x + x) := by
            rw [add_pow_char_pow (p := p) (-x) x, add_pow_char (p := p) (-x) x]; ring
        _ = 0 := by simp [zero_pow (Nat.ne_of_gt (pow_pos hp0 m)), zero_pow (Nat.ne_of_gt hp0)]
    linear_combination hsum - hx

/-- Membership characterization for `firstSubgroupG F p m`. -/
@[simp]
theorem mem_firstSubgroupG {F : Type*} [Field F] {p : ℕ} [CharP F p] {m : ℕ} [Fact p.Prime]
    {x : F} : x ∈ firstSubgroupG F p m ↔ x ^ (p ^ m) + x ^ p + x = 0 := by
  change (firstGPoly F p m).eval x = 0 ↔ _; simp [eval_firstGPoly]

/-- Cardinality of `firstSubgroupG F p m` equals `p ^ m` when `firstGPoly` splits in `F`. -/
theorem card_firstSubgroupG {F : Type*} [Field F] {p : ℕ} [CharP F p] {m : ℕ}
    [Fact p.Prime] (hm : 2 ≤ m) (hsplit : (firstGPoly F p m).Splits)
    [Fintype (firstSubgroupG F p m)] :
    Fintype.card (firstSubgroupG F p m) = p ^ m := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hne0 : firstGPoly F p m ≠ 0 := (monic_firstGPoly (F := F) hp2 hm).ne_zero
  have hroots_eq : (firstGPoly F p m).roots.toFinset = (firstSubgroupG F p m : Set F).toFinset := by
    ext x; simp [Multiset.mem_toFinset, Polynomial.mem_roots hne0, Polynomial.IsRoot.def]
  have hcard_eq :
      Fintype.card (firstSubgroupG F p m) = (firstSubgroupG F p m : Set F).toFinset.card := by
    rw [Set.toFinset_card]; exact Fintype.card_congr (Equiv.refl _)
  rw [hcard_eq, ← hroots_eq,
    Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots (separable_firstGPoly F (by omega))),
    Polynomial.splits_iff_card_roots.mp hsplit, natDegree_firstGPoly hp2 hm]

/-- The annihilator polynomial of `firstSubgroupG F p m` is `firstGPoly F p m`. -/
theorem annihilatorPoly_firstSubgroupG {F : Type*} [Field F] [Fintype F]
    {p : ℕ} [CharP F p] {m : ℕ} [Fact p.Prime] (hm : 2 ≤ m)
    (hsplit : (firstGPoly F p m).Splits) :
    annihilatorPoly (firstSubgroupG F p m) = firstGPoly F p m := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hdvd : annihilatorPoly (firstSubgroupG F p m) ∣ firstGPoly F p m := by
    rw [annihilatorPoly_def]
    exact Finset.prod_dvd_of_coprime
      (fun u _ v _ huv ↦
        (Polynomial.pairwise_coprime_X_sub_C (K := F) Function.injective_id) huv)
      fun u hu ↦ Polynomial.dvd_iff_isRoot.mpr (Set.mem_toFinset.mp hu)
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (monic_annihilatorPoly (firstSubgroupG F p m)) (monic_firstGPoly hp2 hm) hdvd
    (by rw [natDegree_annihilatorPoly, card_firstSubgroupG hm hsplit,
          natDegree_firstGPoly hp2 hm])).symm

/-- The subfield `𝔽_{p ^ m} = IntermediateField.frobeniusPow (ZMod p) F m` inside `F`. -/
noncomputable def firstSubfield (F : Type*) [Field F] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) F] (m : ℕ) : IntermediateField (ZMod p) F :=
  IntermediateField.frobeniusPow (ZMod p) F m

/-- Membership characterization for `firstSubfield F p m`. -/
@[simp]
theorem mem_firstSubfield {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) F] {m : ℕ} {x : F} :
    x ∈ firstSubfield F p m ↔ x ^ (p ^ m) = x := by
  change x ∈ IntermediateField.frobeniusPow (ZMod p) F m ↔ _
  rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod]

/-- Cardinality of `firstSubfield F p m` equals `p ^ m` when `m ∣ finrank (ZMod p) F`. -/
theorem card_firstSubfield {F : Type*} [Field F] [Finite F] {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) F] {m : ℕ} (hm : m ∣ Module.finrank (ZMod p) F)
    [Fintype (firstSubfield F p m)] :
    Fintype.card (firstSubfield F p m) = p ^ m := by
  rw [← Nat.card_eq_fintype_card]
  simpa [Nat.card_zmod] using
    IntermediateField.natCard_frobeniusPow_of_dvd (K := ZMod p) (L := F) hm

/-- The multiplicative subgroup `H = (firstSubfield F p m)ˣ ≤ Fˣ` of Section 4.1. -/
def firstSubgroupH (F : Type*) [Field F] (p : ℕ) [Fact p.Prime]
    [Algebra (ZMod p) F] (m : ℕ) : Subgroup Fˣ where
  carrier := { u : Fˣ | (u : F) ∈ firstSubfield F p m }
  mul_mem' {u v} hu hv := (firstSubfield F p m).mul_mem hu hv
  one_mem' := (firstSubfield F p m).one_mem
  inv_mem' {u} hu := by
    change ((u⁻¹ : Fˣ) : F) ∈ firstSubfield F p m
    rw [Units.val_inv_eq_inv_val]; exact (firstSubfield F p m).inv_mem hu

/-- Membership characterization for `firstSubgroupH F p m`. -/
@[simp]
theorem mem_firstSubgroupH {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) F] {m : ℕ} {u : Fˣ} :
    u ∈ firstSubgroupH F p m ↔ (u : F) ^ (p ^ m) = (u : F) :=
  mem_firstSubfield

/-- Cardinality of `firstSubgroupH F p m` equals `p ^ m - 1` when `m ∣ finrank (ZMod p) F`. -/
theorem card_firstSubgroupH {F : Type*} [Field F] [Finite F] {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) F] {m : ℕ} (hm : m ∣ Module.finrank (ZMod p) F)
    [Fintype (firstSubgroupH F p m)] :
    Fintype.card (firstSubgroupH F p m) = p ^ m - 1 := by
  classical
  let _ : Fintype (firstSubfield F p m) := Fintype.ofFinite _
  let e : firstSubgroupH F p m ≃ (firstSubfield F p m)ˣ :=
    { toFun := fun u ↦ Units.mk0 (⟨(u.1 : F), u.2⟩ : firstSubfield F p m)
        (fun h0 ↦ u.1.ne_zero (congrArg Subtype.val h0))
      invFun := fun v ↦ ⟨Units.mk0 (v.1 : F) (fun h0 ↦ v.ne_zero (Subtype.ext h0)), v.1.2⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  rw [Fintype.card_congr e, Fintype.card_units, card_firstSubfield hm]

/-- The scaling invariant polynomial of `firstSubgroupH F p m` is `X ^ (p ^ m - 1)`. -/
theorem scalingPoly_firstSubgroupH {F : Type*} [Field F] [Finite F] {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) F] {m : ℕ} (hm : m ∣ Module.finrank (ZMod p) F)
    [Fintype (firstSubgroupH F p m)] :
    scalingPoly (firstSubgroupH F p m) = X ^ (p ^ m - 1) := by
  rw [scalingPoly_def, card_firstSubgroupH hm]

/-- The product `|G| * |H| = p ^ m * (p ^ m - 1)` is bounded by `|FirstField p m|`. -/
theorem card_firstSubgroupG_mul_card_firstSubgroupH_le_firstField (p m : ℕ) [Fact p.Prime]
    [Fintype (firstSubgroupG (FirstField p m) p m)]
    [Fintype (firstSubgroupH (FirstField p m) p m)] (hm : 2 ≤ m) :
    Fintype.card (firstSubgroupG (FirstField p m) p m) *
      Fintype.card (firstSubgroupH (FirstField p m) p m) ≤ Fintype.card (FirstField p m) := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hd_pos : 1 ≤ firstSplitDegree p m :=
    Module.finrank_pos (R := ZMod p) (M := FirstSplitField p m)
  rw [card_firstSubgroupG hm (splits_firstGPoly_firstField p m),
    card_firstSubgroupH (dvd_finrank_firstField p m (by omega)), card_firstField]
  have hexp : 2 * m ≤ firstSplitDegree p m * (m ^ 2 + m + 2) := by
    have h1 : 2 * m ≤ m ^ 2 + m + 2 := by nlinarith
    have h2 : m ^ 2 + m + 2 ≤ firstSplitDegree p m * (m ^ 2 + m + 2) :=
      Nat.le_mul_of_pos_left _ hd_pos
    omega
  calc p ^ m * (p ^ m - 1) ≤ p ^ m * p ^ m := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = p ^ (2 * m) := by rw [← pow_add, two_mul]
    _ ≤ p ^ (firstSplitDegree p m * (m ^ 2 + m + 2)) := Nat.pow_le_pow_right (by omega) hexp

end AmbientFieldAndSubgroups

/-! ### 2. Lemma 4.1: Linear Independence Over `𝔽_{p ^ m}` and `|S| = p ^ (m ^ 2)` -/

section MooreSpan

private lemma finset_sum_pow_char_pow {F : Type*} [CommRing F] (p : ℕ) [Fact p.Prime] [CharP F p]
    {ι : Type*} (s : Finset ι) (f : ι → F) (k : ℕ) :
    (∑ i ∈ s, f i) ^ (p ^ k) = ∑ i ∈ s, (f i) ^ (p ^ k) := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (pow_ne_zero k (Nat.ne_of_gt hp))]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, add_pow_char_pow (p := p) _ _, ih, Finset.sum_insert ha]

/-- Lemma 4.1 (core linear independence step, Appendix B): any `𝔽_p`-linearly independent
family of elements in `firstSubgroupG F p m` is linearly independent over `firstSubfield F p m`. -/
theorem linearIndependent_firstSubfield_of_firstSubgroupG {F : Type*} [Field F] [Finite F]
    {p : ℕ} [Fact p.Prime] [CharP F p] [Algebra (ZMod p) F] {m : ℕ} {ι : Type*} {v : ι → F}
    (hvG : ∀ i, v i ∈ firstSubgroupG F p m)
    (hvInd : LinearIndependent (ZMod p) v) :
    LinearIndependent (firstSubfield F p m) v := by
  classical
  let E := firstSubfield F p m
  rw [linearIndependent_iff']
  by_contra hnot; push Not at hnot
  have hex : ∃ n : ℕ, ∃ (s : Finset ι) (α : ι → E),
      s.card = n ∧ (∑ i ∈ s, α i • v i = 0) ∧ ∃ i₀ ∈ s, α i₀ ≠ 0 := by
    obtain ⟨s, α, hsum, i₀, hi₀, hne⟩ := hnot; exact ⟨s.card, s, α, rfl, hsum, i₀, hi₀, hne⟩
  obtain ⟨s, α, hcard, hsum, i₁, hi₁, hα₁⟩ := Nat.find_spec hex
  let β : ι → E := fun i ↦ (α i₁)⁻¹ * α i
  have hβ₁ : β i₁ = 1 := inv_mul_cancel₀ hα₁
  have hsumβ : ∑ i ∈ s, (β i : F) * v i = 0 := by
    have hsmul : (((α i₁)⁻¹ : E) : F) * (∑ i ∈ s, α i • v i) = 0 := by rw [hsum, mul_zero]
    rw [Finset.mul_sum] at hsmul
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hsmul
    change (((α i₁)⁻¹ * α i : E) : F) * v i = (((α i₁)⁻¹ : E) : F) * ((α i : F) * v i)
    rw [MulMemClass.coe_mul, mul_assoc]
  have hfro_sum : ∑ i ∈ s, ((β i : F) ^ p - (β i : F)) * (v i) ^ p = 0 := by
    have hg0 : (∑ i ∈ s, (β i : F) * v i) ^ (p ^ m) +
        (∑ i ∈ s, (β i : F) * v i) ^ p + ∑ i ∈ s, (β i : F) * v i = 0 := by
      rw [hsumβ]; simp [zero_pow (pow_ne_zero m (Fact.out : p.Prime).ne_zero),
        zero_pow (Fact.out : p.Prime).ne_zero]
    rw [finset_sum_pow_char_pow p s _ m,
      show (∑ i ∈ s, (β i : F) * v i) ^ p = ∑ i ∈ s, ((β i : F) * v i) ^ p from by
        simpa only [pow_one] using finset_sum_pow_char_pow p s (fun i ↦ (β i : F) * v i) 1,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at hg0
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hg0
    have hvi : (v i) ^ (p ^ m) = -(v i) ^ p - v i := by
      have h0 := mem_firstSubgroupG.mp (hvG i); linear_combination h0
    rw [mul_pow, mem_firstSubfield.mp (β i).2, mul_pow, hvi]; ring
  have herase_sum : ∑ i ∈ s.erase i₁, ((β i : F) ^ p - (β i : F)) * (v i) ^ p = 0 := by
    have hsplit := Finset.add_sum_erase s (fun i ↦ ((β i : F) ^ p - (β i : F)) * (v i) ^ p) hi₁
    simp only [hβ₁, OneMemClass.coe_one, one_pow, sub_self, zero_mul, zero_add] at hsplit
    exact hsplit.trans hfro_sum
  let dF : ℕ := Module.finrank (ZMod p) F
  have hdF_pos : 1 ≤ dF := Module.finrank_pos (R := ZMod p) (M := F)
  have hpow_dF : ∀ x : F, x ^ (p ^ dF) = x := fun x ↦ by
    simpa [Nat.card_zmod, dF] using (IntermediateField.mem_iff_pow_natCard_pow_finrank
      (E := (⊤ : IntermediateField (ZMod p) F)) x).mp trivial
  let γ : ι → E := fun i ↦ (β i ^ p - β i) ^ (p ^ (dF - 1))
  have hγ_sum : ∑ i ∈ s.erase i₁, (γ i) • v i = 0 := by
    have hpow := congrArg (fun z : F ↦ z ^ (p ^ (dF - 1))) herase_sum
    rw [finset_sum_pow_char_pow p (s.erase i₁) _ (dF - 1),
      zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)] at hpow
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hpow
    change ((γ i : E) : F) * v i = (((β i : F) ^ p - (β i : F)) * (v i) ^ p) ^ (p ^ (dF - 1))
    rw [mul_pow, ← pow_mul, ← pow_succ', Nat.sub_add_cancel hdF_pos, hpow_dF (v i)]; simp [γ]
  have hβ_in_ZMod : ∀ i ∈ s, ∃ c : ZMod p, (β i : F) = c • (1 : F) := fun i hi ↦ by
    have hfix1 : ((β i : F)) ^ (p ^ 1) = (β i : F) := by
      by_cases hii₁ : i = i₁
      · subst hii₁; simp [hβ₁]
      · have hγ0 : γ i = 0 := by
          by_contra hγne
          exact Nat.find_min hex (by rw [← hcard]; exact Finset.card_erase_lt_of_mem hi₁)
            ⟨s.erase i₁, γ, rfl, hγ_sum, i, Finset.mem_erase.mpr ⟨hii₁, hi⟩, hγne⟩
        have h0 : (((β i : F) ^ p - (β i : F)) ^ (p ^ (dF - 1))) = 0 := by
          simpa only [γ, ZeroMemClass.coe_zero, SubmonoidClass.coe_pow,
            AddSubgroupClass.coe_sub] using congrArg Subtype.val hγ0
        simpa [pow_one] using sub_eq_zero.mp (eq_zero_of_pow_eq_zero h0)
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp (by
      rw [← IntermediateField.frobeniusPow_one (ZMod p) F, IntermediateField.mem_frobeniusPow,
        Nat.card_zmod]; exact hfix1)
    exact ⟨c, by rw [← hc, Algebra.smul_def, mul_one]⟩
  choose c hc using fun i (hi : i ∈ s) ↦ hβ_in_ZMod i hi
  let c₀ : ι → ZMod p := fun i ↦ if hi : i ∈ s then c i hi else 0
  have hc_sum : ∑ i ∈ s, c₀ i • v i = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun i hi ↦ ?_) hsumβ
    have hc₀_eq : c₀ i = c i hi := dite_eq_left hi
    rw [hc₀_eq, Algebra.smul_def, show algebraMap (ZMod p) F (c i hi) = (β i : F) from by
      rw [hc i hi, Algebra.smul_def, mul_one]]
  have hc₁_ne : c₀ i₁ ≠ 0 := fun hc₁ ↦ by
    have hc₀_eq : c₀ i₁ = c i₁ hi₁ := dite_eq_left hi₁
    rw [hc₀_eq] at hc₁
    have h := hc i₁ hi₁
    rw [hc₁, zero_smul, hβ₁, OneMemClass.coe_one] at h; exact one_ne_zero h
  exact hc₁_ne (linearIndependent_iff'.mp hvInd s c₀ hc_sum i₁ hi₁)

/-- `firstSubgroupG F p m` viewed as an `𝔽_p`-subspace of `F`. -/
def firstSubspaceG (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    [Algebra (ZMod p) F] (m : ℕ) : Submodule (ZMod p) F where
  toAddSubmonoid := (firstSubgroupG F p m).toAddSubmonoid
  smul_mem' c {x} hx := by
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    have hsm : (c.val : ZMod p) • x = c.val • x := Nat.cast_smul_eq_nsmul (ZMod p) c.val x
    rw [← ZMod.natCast_zmod_val c, hsm]
    exact (firstSubgroupG F p m).nsmul_mem hx c.val

/-- Lemma 4.1: `|Span_{𝔽_{p ^ m}}(G)| = p ^ (m ^ 2)` when `firstGPoly` splits and
`m ∣ finrank (ZMod p) F`. -/
theorem card_span_firstSubgroupG_eq {F : Type*} [Field F] [Finite F] {p : ℕ} [Fact p.Prime]
    [CharP F p] [Algebra (ZMod p) F] {m : ℕ}
    (hm : 2 ≤ m) (hsplit : (firstGPoly F p m).Splits)
    (hm_dvd : m ∣ Module.finrank (ZMod p) F)
    [Fintype (Submodule.span (firstSubfield F p m) (firstSubgroupG F p m : Set F))] :
    Fintype.card (Submodule.span (firstSubfield F p m) (firstSubgroupG F p m : Set F)) =
      p ^ (m ^ 2) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let E := firstSubfield F p m
  let W := firstSubspaceG F p m
  have hfinW : Module.finrank (ZMod p) W = m := by
    have hpow : p ^ Module.finrank (ZMod p) W = p ^ m := by
      rw [FiniteField.pow_finrank_eq_natCard p W, Nat.card_eq_fintype_card]
      exact card_firstSubgroupG hm hsplit
    exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt hpow
  let b : Module.Basis (Fin m) (ZMod p) W := Module.finBasisOfFinrankEq (ZMod p) W hfinW
  let v : Fin m → F := fun i ↦ (b i : F)
  have hvIndE : LinearIndependent E v := linearIndependent_firstSubfield_of_firstSubgroupG
    (fun i ↦ (b i).2) (b.linearIndependent.map' W.subtype (Submodule.ker_subtype W))
  have hspan_eq : Submodule.span E (firstSubgroupG F p m : Set F) =
      Submodule.span E (Set.range v) := by
    refine le_antisymm (Submodule.span_le.mpr fun x hx ↦ ?_)
      (Submodule.span_mono (Set.range_subset_iff.mpr fun i ↦ (b i).2))
    let c : Fin m → ZMod p := b.repr ⟨x, hx⟩
    have hx_eq : x = ∑ i : Fin m, (algebraMap (ZMod p) E (c i)) • v i := by
      have hval := congrArg W.subtype (b.sum_repr ⟨x, hx⟩)
      rw [map_sum] at hval; change _ = x at hval; rw [← hval]
      exact Finset.sum_congr rfl fun i _ ↦ by
        change c i • (b i : F) = (algebraMap (ZMod p) E (c i)) • (b i : F); rw [algebraMap_smul]
    rw [hx_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [Fintype.card_congr (Equiv.refl _), Module.card_eq_pow_finrank (K := E),
    card_firstSubfield hm_dvd, hspan_eq, finrank_span_eq_card hvIndE, Fintype.card_fin,
    ← pow_mul, sq]

end MooreSpan

/-! ### 3. Lemma 4.4: $h$-Base Degree of $g^{p^k}$ -/

section FrobeniusBaseDegree

/-- The Frobenius $h$-base degree weight `W_k` of Lemma 4.4. -/
def firstWeight (p m k : ℕ) : ℕ :=
  if k % m ≠ m - 1 then p ^ (k % m + 1) else p ^ (m - 1)

/-- Definitional unfolding of `firstWeight`. -/
theorem firstWeight_def (p m k : ℕ) :
    firstWeight p m k = if k % m ≠ m - 1 then p ^ (k % m + 1) else p ^ (m - 1) := (rfl)

/-- Evaluation lemma for `firstWeight`. -/
@[simp]
theorem firstWeight_apply (p m k : ℕ) :
    firstWeight p m k = if k % m ≠ m - 1 then p ^ (k % m + 1) else p ^ (m - 1) := (rfl)

private lemma geomSum_prime_pow_mul {p : ℕ} (hp : 1 ≤ p) (m a : ℕ) :
    (p ^ m - 1) * (∑ j ∈ Finset.range a, p ^ (j * m)) + 1 = p ^ (a * m) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, mul_add, add_right_comm, ih, Nat.succ_mul, pow_add]
    have h1 : 1 ≤ p ^ m := Nat.one_le_pow m p hp
    have h2 : 1 ≤ p ^ (a * m) := Nat.one_le_pow _ p hp
    zify [h1]; ring

private lemma prime_pow_pred_lt_prime_pow_sub_one {p m : ℕ} (hp : 2 ≤ p) (hm : 2 ≤ m) :
    p ^ (m - 1) < p ^ m - 1 := by
  have h1 : 2 * p ^ (m - 1) ≤ p ^ m := by
    calc 2 * p ^ (m - 1) ≤ p * p ^ (m - 1) := Nat.mul_le_mul_right _ hp
      _ = p ^ m := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have h2 : 2 ≤ p ^ (m - 1) := by
    calc 2 ≤ p := hp
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

private lemma X_pow_degree_lt_firstH {F : Type*} [Field F] {p m d : ℕ}
    (hp : 2 ≤ p) (hm : 2 ≤ m) (hd : d ≤ p ^ (m - 1)) :
    ((X : F[X]) ^ d).degree < ((X : F[X]) ^ (p ^ m - 1)).degree := by
  rw [Polynomial.degree_X_pow, Polynomial.degree_X_pow]
  exact Nat.cast_lt.mpr (lt_of_le_of_lt hd (prime_pow_pred_lt_prime_pow_sub_one hp hm))

private lemma baseDegree_three_terms {F : Type*} [Field F] {h p₁ p₂ : F[X]}
    (hh : 0 < h.natDegree) (hp₁ : p₁.degree < h.degree) (hp₂ : p₂.degree < h.degree)
    {e₁ e₂ e₃ : ℕ} (he32 : e₃ < e₂) (he21 : e₂ < e₁)
    {f : F[X]} (hf : f = p₁ * h ^ e₁ + p₂ * h ^ e₂ + p₁ * h ^ e₃) :
    baseDegree h f = max p₁.degree p₂.degree := by
  let c : ℕ → F[X] := fun e ↦ if e = e₂ then p₂ else p₁
  have hc_deg : ∀ e ∈ ({e₁, e₂, e₃} : Finset ℕ), (c e).degree < h.degree := fun e _ ↦ by
    dsimp only [c]; split_ifs <;> assumption
  have h12 : e₁ ≠ e₂ := by omega
  have h23 : e₂ ≠ e₃ := by omega
  have hf_eq : f = ∑ e ∈ ({e₁, e₂, e₃} : Finset ℕ), c e * h ^ e := by
    rw [Finset.sum_insert (by simp [h12, show e₁ ≠ e₃ by omega]), Finset.sum_pair h23]
    simp only [c, h12, h23.symm, ↓reduceIte, hf]; ring
  rw [baseDegree_of_expansion hh hc_deg hf_eq, Finset.sup_insert, Finset.sup_insert,
    Finset.sup_singleton]
  simp only [c, h12, h23.symm, ↓reduceIte]
  exact le_antisymm (max_le (le_max_left _ _) (max_le (le_max_right _ _) (le_max_left _ _)))
    (max_le (le_max_left _ _) (le_max_of_le_right (le_max_left _ _)))

/-- Lemma 4.4: for `h = X ^ (p ^ m - 1)` and
`g = X ^ (p ^ m) + X ^ p + X` over a field `F` of prime characteristic `p` (`2 ≤ m`),
`baseDegree h (g ^ (p ^ k)) = firstWeight p m k` for every `k : ℕ`. -/
theorem baseDegree_firstH_firstG_pow_prime_pow {F : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fact p.Prime] {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    baseDegree ((X : F[X]) ^ (p ^ m - 1)) ((firstGPoly F p m) ^ (p ^ k)) =
      (firstWeight p m k : WithBot ℕ) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1 : 1 ≤ p := by omega
  let h : F[X] := X ^ (p ^ m - 1)
  have hh_pos : 0 < h.natDegree := by
    rw [Polynomial.natDegree_X_pow]; have := prime_pow_pred_lt_prime_pow_sub_one hp2 hm; omega
  let a := k / m; let b := k % m
  have hb_lt : b < m := Nat.mod_lt k (by omega)
  have hk_eq : a * m + b = k := by
    dsimp only [a, b]; rw [mul_comm]; exact Nat.div_add_mod k m
  let Q := ∑ j ∈ Finset.range a, p ^ (j * m)
  have hQ_eq : (p ^ m - 1) * Q = p ^ (a * m) - 1 := by
    have hsum := geomSum_prime_pow_mul hp1 m a; dsimp only [Q]; omega
  have hX_am : (X : F[X]) ^ (p ^ (a * m)) = X * h ^ Q := by
    rw [← geomSum_prime_pow_mul hp1 m a, pow_add, pow_one, pow_mul, mul_comm]
  have hX_k : (X : F[X]) ^ (p ^ k) = X ^ (p ^ b) * h ^ (Q * p ^ b) := by
    rw [← hk_eq, pow_add, pow_mul, hX_am, mul_pow, ← pow_mul]
  have hg_pk : (firstGPoly F p m) ^ (p ^ k) =
      (X : F[X]) ^ (p ^ k) * h ^ (p ^ k) + X ^ (p ^ (k + 1)) + X ^ (p ^ k) := by
    have hg_split : firstGPoly F p m = X * h + X ^ p + X := by
      rw [firstGPoly_def]; dsimp only [h]
      rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow m p hp1)]
    rw [hg_split, add_pow_char_pow (p := p) _ _, add_pow_char_pow (p := p) _ _, mul_pow,
      ← pow_mul X p (p ^ k), ← pow_succ']
  have hp_le : p ≤ p ^ m - 1 := by
    have : p ^ 1 < p ^ m := Nat.pow_lt_pow_right hp2 (by omega)
    rw [pow_one] at this; omega
  by_cases hb : b ≠ m - 1
  · have hX_k1 : (X : F[X]) ^ (p ^ (k + 1)) = X ^ (p ^ (b + 1)) * h ^ (Q * p ^ (b + 1)) := by
      rw [show k + 1 = a * m + (b + 1) by omega, pow_add, pow_mul, hX_am, mul_pow, ← pow_mul]
    have hexp_expand : (firstGPoly F p m) ^ (p ^ k) =
        X ^ (p ^ b) * h ^ (Q * p ^ b + p ^ k) +
          X ^ (p ^ (b + 1)) * h ^ (Q * p ^ (b + 1)) +
          X ^ (p ^ b) * h ^ (Q * p ^ b) := by
      rw [hg_pk, hX_k, hX_k1, pow_add]; ring
    have hdeg_pb := X_pow_degree_lt_firstH (F := F) hp2 hm
      (Nat.pow_le_pow_right hp1 (by omega : b ≤ m - 1))
    have hdeg_pb1 := X_pow_degree_lt_firstH (F := F) hp2 hm
      (Nat.pow_le_pow_right hp1 (by omega : b + 1 ≤ m - 1))
    have hlt_pow : p ^ b < p ^ (b + 1) := Nat.pow_lt_pow_right hp2 (Nat.lt_succ_self b)
    rw [firstWeight_apply, ite_eq_left_iff.mpr (fun hnot ↦ absurd hb hnot)]
    by_cases ha0 : a = 0
    · have hQ0 : Q = 0 := by simp [Q, ha0]
      have he_ne : p ^ k ≠ 0 := Nat.ne_of_gt (pow_pos (by omega) k)
      let c : ℕ → F[X] := fun e ↦ if e = p ^ k then X ^ (p ^ b) else X ^ (p ^ (b + 1)) + X ^ (p ^ b)
      have hc_deg : ∀ e ∈ ({p ^ k, 0} : Finset ℕ), (c e).degree < h.degree := fun e _ ↦ by
        dsimp only [c]; split_ifs
        · exact hdeg_pb
        · exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt hdeg_pb1 hdeg_pb)
      have h0_ne : 0 ≠ p ^ k := he_ne.symm
      have hf_eq : (firstGPoly F p m) ^ (p ^ k) = ∑ e ∈ ({p ^ k, 0} : Finset ℕ), c e * h ^ e := by
        rw [Finset.sum_pair he_ne]
        simp only [c, ↓reduceIte, ite_eq_right_iff.mpr (fun h ↦ absurd h h0_ne),
          hexp_expand, hQ0, zero_mul, zero_add, pow_zero, mul_one]; ring
      rw [baseDegree_of_expansion hh_pos hc_deg hf_eq, Finset.sup_insert, Finset.sup_singleton]
      simp only [c, ↓reduceIte, ite_eq_right_iff.mpr (fun h ↦ absurd h h0_ne)]
      have hadd_deg : ((X : F[X]) ^ (p ^ (b + 1)) + X ^ (p ^ b)).degree =
          ((p ^ (b + 1) : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_add_eq_left_of_degree_lt
          (by rw [Polynomial.degree_X_pow, Polynomial.degree_X_pow]; exact Nat.cast_lt.mpr hlt_pow),
          Polynomial.degree_X_pow]
      rw [Polynomial.degree_X_pow, hadd_deg, max_eq_right (Nat.cast_le.mpr hlt_pow.le)]
    · have hQpos : 1 ≤ Q := by
        calc 1 = p ^ (0 * m) := by simp
          _ ≤ Q := Finset.single_le_sum (f := fun j ↦ p ^ (j * m))
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.pos_of_ne_zero ha0))
      have he2_lt_e1 : Q * p ^ (b + 1) < Q * p ^ b + p ^ k := by
        refine Nat.lt_of_mul_lt_mul_left (a := p ^ m - 1) ?_
        have hk_pow : (p ^ m - 1) * p ^ k = (p ^ m - 1) * p ^ (a * m + b) := by rw [hk_eq]
        rw [← mul_assoc, hQ_eq, mul_add, ← mul_assoc, hQ_eq, hk_pow]
        have ham1 : 1 ≤ p ^ (a * m) := Nat.one_le_pow _ p hp1
        have h1 : (p ^ (a * m) - 1) * p ^ (b + 1) < p ^ (a * m + b + 1) := by
          calc (p ^ (a * m) - 1) * p ^ (b + 1) < p ^ (a * m) * p ^ (b + 1) :=
                Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)
            _ = p ^ (a * m + b + 1) := by rw [← pow_add, add_assoc]
        have h2 : p ^ (a * m + b + 1) ≤ (p ^ m - 1) * p ^ (a * m + b) := by
          rw [pow_succ']; exact Nat.mul_le_mul_right _ hp_le
        omega
      rw [baseDegree_three_terms hh_pos hdeg_pb hdeg_pb1
        (Nat.mul_lt_mul_of_pos_left hlt_pow hQpos) he2_lt_e1 hexp_expand,
        Polynomial.degree_X_pow, Polynomial.degree_X_pow,
        max_eq_right (Nat.cast_le.mpr hlt_pow.le)]
  · push Not at hb
    rw [firstWeight_apply, ite_eq_right_iff.mpr (fun hne ↦ absurd hb hne)]
    have hk1_eq : (a + 1) * m = k + 1 := by rw [Nat.succ_mul]; omega
    have hX_k1 : (X : F[X]) ^ (p ^ (k + 1)) = X * h ^ (Q * p ^ m + 1) := by
      rw [← hk1_eq, Nat.succ_mul, pow_add, pow_mul, hX_am, mul_pow, ← pow_mul]
      calc (X : F[X]) ^ (p ^ m) * h ^ (Q * p ^ m)
          = (X * h) * h ^ (Q * p ^ m) := by
            dsimp only [h]; rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow m p hp1)]
        _ = X * h ^ (Q * p ^ m + 1) := by rw [mul_assoc, ← pow_succ']
    have hexp_expand : (firstGPoly F p m) ^ (p ^ k) =
        X ^ (p ^ (m - 1)) * h ^ (Q * p ^ (m - 1) + p ^ k) +
          X * h ^ (Q * p ^ m + 1) +
          X ^ (p ^ (m - 1)) * h ^ (Q * p ^ (m - 1)) := by
      rw [hg_pk, hX_k, hX_k1, hb, pow_add]; ring
    have he32 : Q * p ^ (m - 1) < Q * p ^ m + 1 := by
      have := Nat.mul_le_mul_left Q (Nat.pow_le_pow_right hp1 (by omega : m - 1 ≤ m)); omega
    have he21 : Q * p ^ m + 1 < Q * p ^ (m - 1) + p ^ k := by
      refine Nat.lt_of_mul_lt_mul_left (a := p ^ m - 1) ?_
      rw [mul_add, ← mul_assoc, hQ_eq, mul_one, mul_add, ← mul_assoc, hQ_eq]
      have ham1 : 1 ≤ p ^ (a * m) := Nat.one_le_pow _ p hp1
      have hpm1 : 1 ≤ p ^ m := Nat.one_le_pow m p hp1
      have hpm_le_hapm : p ^ m ≤ p ^ (a * m + m) := Nat.pow_le_pow_right hp1 (by omega)
      have h1 : (p ^ (a * m) - 1) * p ^ m + (p ^ m - 1) < p ^ (a * m + m) := by
        rw [Nat.sub_mul, one_mul, ← pow_add]; omega
      have h2 : p ^ (a * m + m) ≤ (p ^ m - 1) * p ^ k := by
        calc p ^ (a * m + m) = p * p ^ k := by rw [← pow_succ', show a * m + m = k + 1 by omega]
          _ ≤ (p ^ m - 1) * p ^ k := Nat.mul_le_mul_right _ hp_le
      omega
    have hdeg_pm1 := X_pow_degree_lt_firstH (F := F) hp2 hm le_rfl
    have hdeg_X : (X : F[X]).degree < h.degree := by
      simpa only [pow_one] using
        X_pow_degree_lt_firstH (F := F) hp2 hm (Nat.one_le_pow (m - 1) p hp1)
    rw [baseDegree_three_terms hh_pos hdeg_pm1 hdeg_X he32 he21 hexp_expand,
      Polynomial.degree_X, Polynomial.degree_X_pow,
      max_eq_left (Nat.one_le_cast.mpr (Nat.one_le_pow (m - 1) p hp1))]

end FrobeniusBaseDegree

/-! ### 4. Finite-`p` Dimension Lower Bound and Asymptotic Rate Bound -/

section RateLowerBound

private def domSet (m : ℕ) : Finset (Fin (m ^ 2)) :=
  Finset.univ.filter (fun k ↦ m - 2 ≤ k.1 % m)

private def subSet (m : ℕ) : Finset (Fin (m ^ 2)) :=
  Finset.univ.filter (fun k ↦ ¬ (m - 2 ≤ k.1 % m))

private lemma domSet_card {m : ℕ} (hm : 2 ≤ m) : (domSet m).card = 2 * m := by
  let e : Fin m × Fin m ≃ Fin (m ^ 2) := finProdFinEquiv.trans (finCongr (sq m).symm)
  let R : Finset (Fin m) := Finset.univ.filter (fun r : Fin m ↦ m - 2 ≤ r.1)
  have hpre : (domSet m).map e.symm.toEmbedding = Finset.univ ×ˢ R := by
    ext ⟨q, r⟩
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, domSet, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_product, R]
    constructor
    · rintro ⟨k, hk, heq⟩
      have hk' : k = e (q, r) := e.symm_apply_eq.mp heq
      subst hk'
      have hmod : (e (q, r)).1 % m = r.1 := by
        change (r.1 + m * q.1) % m = r.1
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]
      simpa [hmod] using hk
    · intro hr
      refine ⟨e (q, r), ?_, e.symm_apply_apply _⟩
      change m - 2 ≤ (r.1 + m * q.1) % m
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.2]; exact hr
  have hR_eq : R = {⟨m - 2, by omega⟩, ⟨m - 1, by omega⟩} := by
    ext r; simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
    have hr := r.2; omega
  have hR_card : R.card = 2 := by
    rw [hR_eq, Finset.card_pair (by intro h; have := congrArg Fin.val h; simp at this; omega)]
  have hcard := congrArg Finset.card hpre
  rw [Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin, hR_card,
    mul_comm] at hcard
  exact hcard

private lemma subSet_card {m : ℕ} (hm : 2 ≤ m) : (subSet m).card = m ^ 2 - 2 * m := by
  have hdisj : Disjoint (domSet m) (subSet m) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : domSet m ∪ subSet m = Finset.univ := by
    ext k; simp only [Finset.mem_union, domSet, subSet, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]; exact em _
  have hsum := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin,
    domSet_card hm] at hsum
  omega

private def domIso {m : ℕ} (hm : 2 ≤ m) : Fin (2 * m) ≃o domSet m :=
  Finset.orderIsoOfFin (domSet m) (domSet_card hm)

private def subIso {m : ℕ} (hm : 2 ≤ m) : Fin (m ^ 2 - 2 * m) ≃o subSet m :=
  Finset.orderIsoOfFin (subSet m) (subSet_card hm)

private def subSubtypeEquiv (m : ℕ) :
    subSet m ≃ { k : Fin (m ^ 2) // ¬ (m - 2 ≤ k.1 % m) } where
  toFun s := ⟨s.1, (Finset.mem_filter.mp s.2).2⟩
  invFun s := ⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private def domSubtypeEquiv (m : ℕ) :
    domSet m ≃ { k : Fin (m ^ 2) // ¬ ¬ (m - 2 ≤ k.1 % m) } where
  toFun t := ⟨t.1, not_not.mpr (Finset.mem_filter.mp t.2).2⟩
  invFun t := ⟨t.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_not.mp t.2⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

private def idxSplitEquiv {m : ℕ} (hm : 2 ≤ m) :
    Fin (m ^ 2 - 2 * m) ⊕ Fin (2 * m) ≃ Fin (m ^ 2) :=
  ((subIso hm).toEquiv.sumCongr (domIso hm).toEquiv).trans
    (((subSubtypeEquiv m).sumCongr (domSubtypeEquiv m)).trans
      (Equiv.sumCompl fun k : Fin (m ^ 2) ↦ ¬ (m - 2 ≤ k.1 % m)))

private lemma domIso_last {m : ℕ} (hm : 2 ≤ m) :
    (domIso hm ⟨2 * m - 1, by omega⟩).1.1 = m ^ 2 - 1 := by
  have hm2_pos : 1 ≤ m ^ 2 := by nlinarith
  have hmod_last : (m ^ 2 - 1) % m = m - 1 := by
    have hmul : (m - 1) * m + (m - 1) = m ^ 2 - 1 := by
      zify [show 1 ≤ m by omega, hm2_pos]; ring
    rw [← hmul, mul_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  let kmax : domSet m := ⟨⟨m ^ 2 - 1, by omega⟩, by
    simp only [domSet, Finset.mem_filter, Finset.mem_univ, true_and, hmod_last]; omega⟩
  have hmax : ∀ t : Fin (2 * m), t ≤ (domIso hm).symm kmax := fun t ↦ by
    rw [OrderIso.le_symm_apply]; exact Nat.le_pred_of_lt (domIso hm t).1.2
  have heq : (domIso hm).symm kmax = ⟨2 * m - 1, by omega⟩ :=
    le_antisymm (Nat.le_pred_of_lt ((domIso hm).symm kmax).2) (hmax _)
  exact congrArg (fun x : domSet m ↦ x.1.1) ((OrderIso.symm_apply_eq (domIso hm)).mp heq).symm

private lemma firstWeight_domIso {m : ℕ} (hm : 2 ≤ m) (p : ℕ) (t : Fin (2 * m)) :
    firstWeight p m (domIso hm t).1.1 = p ^ (m - 1) := by
  have hmem := (domIso hm t).2
  simp only [domSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  have hmod_lt : (domIso hm t).1.1 % m < m := Nat.mod_lt _ (by omega)
  dsimp only [firstWeight]; split_ifs with hne
  · congr 1; omega
  · rfl

private lemma firstWeight_subIso_le {m : ℕ} (hm : 2 ≤ m) (p : ℕ) (hp : 1 ≤ p)
    (s : Fin (m ^ 2 - 2 * m)) :
    firstWeight p m (subIso hm s).1.1 ≤ p ^ (m - 2) := by
  have hmem := (subIso hm s).2
  simp only [subSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  dsimp only [firstWeight]
  rw [ite_eq_left_iff.mpr (fun _ ↦ by omega)]
  exact Nat.pow_le_pow_right hp (by omega)

private lemma digits_sum_lt_pow {p : ℕ} :
    ∀ (N : ℕ) (d : ℕ → ℕ), (∀ k < N, d k < p) → ∑ k ∈ Finset.range N, d k * p ^ k < p ^ N
  | 0, _, _ => by simp
  | N + 1, d, hd => by
    rw [Finset.sum_range_succ, pow_succ]
    have ih := digits_sum_lt_pow N d (fun k hk ↦ hd k (Nat.lt_succ_of_lt hk))
    have hN : d N + 1 ≤ p := hd N (Nat.lt_succ_self N)
    calc (∑ k ∈ Finset.range N, d k * p ^ k) + d N * p ^ N
        < p ^ N + d N * p ^ N := Nat.add_lt_add_right ih _
      _ = (d N + 1) * p ^ N := by ring
      _ ≤ p * p ^ N := Nat.mul_le_mul_right _ hN
      _ = p ^ N * p := mul_comm _ _

private lemma digits_sum_injective {p : ℕ} :
    ∀ (N : ℕ) {d₁ d₂ : ℕ → ℕ},
      (∀ k < N, d₁ k < p) → (∀ k < N, d₂ k < p) →
      (∑ k ∈ Finset.range N, d₁ k * p ^ k = ∑ k ∈ Finset.range N, d₂ k * p ^ k) →
      ∀ k < N, d₁ k = d₂ k
  | 0, _, _, _, _, _, _, hk => (Nat.not_lt_zero _ hk).elim
  | N + 1, d₁, d₂, hd₁, hd₂, hsum, k, hk => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at hsum
    have hlt₁ := digits_sum_lt_pow N d₁ (fun j hj ↦ hd₁ j (Nat.lt_succ_of_lt hj))
    have hlt₂ := digits_sum_lt_pow N d₂ (fun j hj ↦ hd₂ j (Nat.lt_succ_of_lt hj))
    have hlast : d₁ N = d₂ N := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have : (d₁ N + 1) * p ^ N ≤ d₂ N * p ^ N := Nat.mul_le_mul_right _ h
        rw [add_mul, one_mul] at this; omega
      · have : (d₂ N + 1) * p ^ N ≤ d₁ N * p ^ N := Nat.mul_le_mul_right _ h
        rw [add_mul, one_mul] at this; omega
    rw [hlast, add_left_inj] at hsum
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact digits_sum_injective N (fun j hj ↦ hd₁ j (Nat.lt_succ_of_lt hj))
        (fun j hj ↦ hd₂ j (Nat.lt_succ_of_lt hj)) hsum k hlt
    · exact hlast

private lemma baseDegree_firstH_firstG_pow_mul_X_pow_le {F : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fact p.Prime] {m : ℕ} (hm : 2 ≤ m) (d : Fin (m ^ 2) → Fin p) (j : ℕ) (hj : j ≤ p ^ m - 1) :
    baseDegree ((X : F[X]) ^ (p ^ m - 1))
      ((firstGPoly F p m) ^ (∑ k : Fin (m ^ 2), (d k : ℕ) * p ^ k.1) * X ^ j) ≤
      ((∑ k : Fin (m ^ 2), (d k : ℕ) * firstWeight p m k.1 + j : ℕ) : WithBot ℕ) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let h : F[X] := X ^ (p ^ m - 1)
  have hh_pos : 0 < h.natDegree := by
    rw [Polynomial.natDegree_X_pow]; have := prime_pow_pred_lt_prime_pow_sub_one hp2 hm; omega
  have h1_deg : (1 : F[X]).degree < h.degree := by
    simpa only [pow_zero] using X_pow_degree_lt_firstH (F := F) hp2 hm (Nat.zero_le _)
  have h1_bdeg : baseDegree h 1 = (0 : WithBot ℕ) := by
    rw [baseDegree_eq_degree_of_degree_lt hh_pos h1_deg, Polynomial.degree_one]
  have hprod_le : ∀ (s : Finset (Fin (m ^ 2))),
      baseDegree h ((firstGPoly F p m) ^ (∑ k ∈ s, (d k : ℕ) * p ^ k.1)) ≤
        ((∑ k ∈ s, (d k : ℕ) * firstWeight p m k.1 : ℕ) : WithBot ℕ) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [h1_bdeg]
    | @insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, pow_add, mul_comm ((d k : ℕ)) (p ^ k.1),
        pow_mul, Nat.cast_add]
      refine le_trans (baseDegree_mul_le hh_pos _ _) (add_le_add ?_ ih)
      induction (d k : ℕ) with
      | zero => simp [h1_bdeg]
      | succ c ihc =>
        rw [pow_succ', Nat.succ_mul, add_comm (c * _), Nat.cast_add]
        refine le_trans (baseDegree_mul_le hh_pos _ _) (add_le_add ?_ ihc)
        rw [baseDegree_firstH_firstG_pow_prime_pow hm k.1]
  rw [Nat.cast_add]
  refine le_trans (baseDegree_mul_le hh_pos _ _) (add_le_add (hprod_le Finset.univ) ?_)
  rcases lt_or_eq_of_le hj with hlt | rfl
  · rw [baseDegree_eq_degree_of_degree_lt hh_pos
      (by rw [Polynomial.degree_X_pow, Polynomial.degree_X_pow]; exact Nat.cast_lt.mpr hlt),
      Polynomial.degree_X_pow]
  · have hh_eq : h = ∑ e ∈ ({1} : Finset ℕ), (1 : F[X]) * h ^ e := by simp
    rw [show (X : F[X]) ^ (p ^ m - 1) = h from rfl,
      baseDegree_of_expansion hh_pos (fun _ _ ↦ h1_deg) hh_eq,
      Finset.sup_singleton, Polynomial.degree_one]
    exact Nat.cast_nonneg _

private lemma linearIndependent_of_natDegree_inj {F : Type*} [Field F] {ι : Type*}
    (f : ι → F[X]) (hne : ∀ i, f i ≠ 0) (hinj : Function.Injective fun i ↦ (f i).natDegree) :
    LinearIndependent F f := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum
  induction hn : s.card generalizing s with
  | zero => rw [Finset.card_eq_zero.mp hn]; intro i hi; exact False.elim (Finset.notMem_empty i hi)
  | succ n ih =>
    obtain ⟨m₀, hm₀, hmax⟩ := Finset.exists_max_image s (fun i ↦ (f i).natDegree)
      (Finset.card_pos.mp (by omega))
    have hcoeff : (∑ i ∈ s, c i • f i).coeff (f m₀).natDegree = 0 := by
      rw [hsum, Polynomial.coeff_zero]
    rw [← Finset.add_sum_erase s (fun i ↦ c i • f i) hm₀, Polynomial.coeff_add,
      Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul] at hcoeff
    have hrest : (∑ i ∈ s.erase m₀, c i • f i).coeff (f m₀).natDegree = 0 := by
      rw [← Polynomial.lcoeff_apply, map_sum]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_erase] at hi
      have hlt : (f i).natDegree < (f m₀).natDegree :=
        lt_of_le_of_ne (hmax i hi.2) (fun heq ↦ hi.1 (hinj heq))
      rw [map_smul, Polynomial.lcoeff_apply, smul_eq_mul,
        Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
    rw [hrest, add_zero, mul_eq_zero] at hcoeff
    have hcm₀ : c m₀ = 0 := hcoeff.resolve_right (Polynomial.leadingCoeff_ne_zero.mpr (hne m₀))
    have hsum' : ∑ i ∈ s.erase m₀, c i • f i = 0 := by
      have hsplit := Finset.add_sum_erase s (fun i ↦ c i • f i) hm₀
      rw [hcm₀, zero_smul, zero_add] at hsplit; exact hsplit.trans hsum
    have hcard' : (s.erase m₀).card = n := by
      rw [Finset.card_erase_of_mem hm₀, hn]; omega
    intro i hi
    by_cases him : i = m₀
    · exact him ▸ hcm₀
    · exact ih (s.erase m₀) hsum' hcard' i (Finset.mem_erase.mpr ⟨him, hi⟩)

private abbrev FirstGridTuple (m p : ℕ) : Type :=
  (Fin (m ^ 2 - 2 * m) → Fin p) × (Fin (2 * m) → Fin p) × Fin (p ^ m)

private def firstDigitsOf {m p : ℕ} (hm : 2 ≤ m) (q : FirstGridTuple m p) : Fin (m ^ 2) → Fin p :=
  fun k ↦ match (idxSplitEquiv hm).symm k with
    | Sum.inl s => q.1 s
    | Sum.inr t => q.2.1 t

private lemma idxSplitEquiv_inl {m : ℕ} (hm : 2 ≤ m) (s : Fin (m ^ 2 - 2 * m)) :
    idxSplitEquiv hm (Sum.inl s) = (subIso hm s).1 := by
  simp [idxSplitEquiv]; rfl

private lemma idxSplitEquiv_inr {m : ℕ} (hm : 2 ≤ m) (t : Fin (2 * m)) :
    idxSplitEquiv hm (Sum.inr t) = (domIso hm t).1 := by
  simp [idxSplitEquiv]; rfl

private lemma firstDigitsOf_sub {m p : ℕ} (hm : 2 ≤ m) (q : FirstGridTuple m p)
    (s : Fin (m ^ 2 - 2 * m)) :
    firstDigitsOf hm q (subIso hm s).1 = q.1 s := by
  dsimp only [firstDigitsOf]; rw [← idxSplitEquiv_inl hm s, Equiv.symm_apply_apply]

private lemma firstDigitsOf_dom {m p : ℕ} (hm : 2 ≤ m) (q : FirstGridTuple m p) (t : Fin (2 * m)) :
    firstDigitsOf hm q (domIso hm t).1 = q.2.1 t := by
  dsimp only [firstDigitsOf]; rw [← idxSplitEquiv_inr hm t, Equiv.symm_apply_apply]

private def firstExpI {m p : ℕ} (hm : 2 ≤ m) (q : FirstGridTuple m p) : ℕ :=
  ∑ k : Fin (m ^ 2), (firstDigitsOf hm q k : ℕ) * p ^ k.1

private noncomputable def firstPolyOf (F : Type*) [Semiring F] {m p : ℕ} (hm : 2 ≤ m)
    (q : FirstGridTuple m p) : F[X] :=
  (firstGPoly F p m) ^ (firstExpI hm q) * X ^ (q.2.2 : ℕ)

private lemma natDegree_firstPolyOf_inj {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]
    {m : ℕ} (hm : 2 ≤ m) :
    Function.Injective fun q : FirstGridTuple m p ↦ (firstPolyOf F hm q).natDegree := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hdegOf : ∀ q : FirstGridTuple m p,
      (firstPolyOf F hm q).natDegree = firstExpI hm q * p ^ m + (q.2.2 : ℕ) := fun q ↦ by
    rw [firstPolyOf, Polynomial.natDegree_mul
        (pow_ne_zero _ (monic_firstGPoly hp2 hm).ne_zero) (pow_ne_zero _ Polynomial.X_ne_zero),
      (monic_firstGPoly hp2 hm).natDegree_pow _, natDegree_firstGPoly hp2 hm,
      Polynomial.natDegree_X_pow]
  intro q₁ q₂ hdeg; dsimp only at hdeg; rw [hdegOf, hdegOf] at hdeg
  have hpm0 : 0 < p ^ m := pow_pos (by omega) m
  have h1 : (firstExpI hm q₁ * p ^ m + (q₁.2.2 : ℕ)) / p ^ m = firstExpI hm q₁ := by
    rw [mul_comm, Nat.mul_add_div hpm0, Nat.div_eq_of_lt (q₁.2.2).2, add_zero]
  have h2 : (firstExpI hm q₂ * p ^ m + (q₂.2.2 : ℕ)) / p ^ m = firstExpI hm q₂ := by
    rw [mul_comm, Nat.mul_add_div hpm0, Nat.div_eq_of_lt (q₂.2.2).2, add_zero]
  have hexp_eq : firstExpI hm q₁ = firstExpI hm q₂ := by rw [← h1, ← h2, hdeg]
  have hj_eq : (q₁.2.2 : ℕ) = (q₂.2.2 : ℕ) := by
    rw [hexp_eq] at hdeg; exact Nat.add_left_cancel hdeg
  have hdig_eq : firstDigitsOf hm q₁ = firstDigitsOf hm q₂ := by
    ext k
    let d₁ : ℕ → ℕ := fun i ↦ if hi : i < m ^ 2 then (firstDigitsOf hm q₁ ⟨i, hi⟩ : ℕ) else 0
    let d₂ : ℕ → ℕ := fun i ↦ if hi : i < m ^ 2 then (firstDigitsOf hm q₂ ⟨i, hi⟩ : ℕ) else 0
    have hsum_eq : ∑ i ∈ Finset.range (m ^ 2), d₁ i * p ^ i =
        ∑ i ∈ Finset.range (m ^ 2), d₂ i * p ^ i := by
      convert hexp_eq using 1 <;>
        (dsimp only [firstExpI, d₁, d₂]; rw [← Fin.sum_univ_eq_sum_range];
          exact Finset.sum_congr rfl fun j _ ↦ by simp [j.2])
    have hk := digits_sum_injective (m ^ 2)
      (fun i hi ↦ by
        dsimp only [d₁]; rw [dite_eq_left hi]; exact (firstDigitsOf hm q₁ _).2)
      (fun i hi ↦ by
        dsimp only [d₂]; rw [dite_eq_left hi]; exact (firstDigitsOf hm q₂ _).2)
      hsum_eq k.1 k.2
    dsimp only [d₁, d₂] at hk
    rwa [dite_eq_left k.2, dite_eq_left k.2] at hk
  refine Prod.ext (funext fun s ↦ Fin.ext ?_) (Prod.ext (funext fun t ↦ Fin.ext ?_) (Fin.ext hj_eq))
  · have := congrFun hdig_eq (subIso hm s).1
    rw [firstDigitsOf_sub, firstDigitsOf_sub] at this; exact congrArg Fin.val this
  · have := congrFun hdig_eq (domIso hm t).1
    rw [firstDigitsOf_dom, firstDigitsOf_dom] at this; exact congrArg Fin.val this

private lemma firstPolyOf_mem_messageSpace {F : Type*} [Field F] {p : ℕ} [CharP F p]
    [Fact p.Prime] {m : ℕ} (hm : 2 ≤ m) {r r' ρ' : ℝ}
    (hr1 : r ≤ 1) (hr' : r' ≤ r - ((m ^ 2 + 1 : ℝ) / (p : ℝ)))
    {D : ℕ} (hρ' : ρ' ≤ (D : ℝ) / ((p : ℝ) ^ (m ^ 2 + m)) - 1 / (p : ℝ))
    {q : FirstGridTuple m p}
    (hq : ((fun i ↦ (q.2.1 i : ℝ) / (p : ℝ)), (q.2.2 : ℝ) / (p : ℝ) ^ m) ∈
      firstPolytope (2 * m) r' ρ') :
    firstPolyOf F hm q ∈ messageSpace (firstGPoly F p m) ((X : F[X]) ^ (p ^ m - 1)) r D := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp1 : 1 ≤ p := by omega
  have hpPos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hpm_pos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hpPos m
  let g : F[X] := firstGPoly F p m
  let h : F[X] := X ^ (p ^ m - 1)
  have hg_deg : g.natDegree = p ^ m := natDegree_firstGPoly hp2 hm
  have hh_deg : h.natDegree = p ^ m - 1 := Polynomial.natDegree_X_pow _
  rw [mem_firstPolytope_iff] at hq
  obtain ⟨_, _, hsum_lt, hlast_lt⟩ := hq
  have hlast_lt' : ((q.2.1 ⟨2 * m - 1, by omega⟩ : ℕ) : ℝ) / (p : ℝ) < ρ' := hlast_lt (by omega)
  have hsub_sum : ∑ s : Fin (m ^ 2 - 2 * m),
      (q.1 s : ℕ) * firstWeight p m (subIso hm s).1.1 ≤ m ^ 2 * p ^ (m - 1) := by
    calc ∑ s : Fin (m ^ 2 - 2 * m), (q.1 s : ℕ) * firstWeight p m (subIso hm s).1.1
        ≤ ∑ _ : Fin (m ^ 2 - 2 * m), p ^ (m - 1) := Finset.sum_le_sum fun s _ ↦ by
            calc (q.1 s : ℕ) * firstWeight p m (subIso hm s).1.1
                ≤ p * p ^ (m - 2) :=
                  Nat.mul_le_mul (Nat.le_of_lt (q.1 s).2) (firstWeight_subIso_le hm p hp1 s)
              _ = p ^ (m - 1) := by rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
      _ = (m ^ 2 - 2 * m) * p ^ (m - 1) := by simp
      _ ≤ m ^ 2 * p ^ (m - 1) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hweight_split : ∑ k : Fin (m ^ 2), (firstDigitsOf hm q k : ℕ) * firstWeight p m k.1 =
      (∑ s : Fin (m ^ 2 - 2 * m), (q.1 s : ℕ) * firstWeight p m (subIso hm s).1.1) +
      (∑ t : Fin (2 * m), (q.2.1 t : ℕ) * p ^ (m - 1)) := by
    rw [← Equiv.sum_comp (idxSplitEquiv hm)
      (fun k ↦ (firstDigitsOf hm q k : ℕ) * firstWeight p m k.1), Fintype.sum_sum_type]
    congr 1
    · exact Finset.sum_congr rfl fun s _ ↦ by
        rw [idxSplitEquiv_inl hm s, firstDigitsOf_sub]
    · exact Finset.sum_congr rfl fun t _ ↦ by
        rw [idxSplitEquiv_inr hm t, firstDigitsOf_dom, firstWeight_domIso hm p t]
  have hlocal_real :
      ((∑ k : Fin (m ^ 2), (firstDigitsOf hm q k : ℕ) * firstWeight p m k.1 + (q.2.2 : ℕ) : ℕ) :
        ℝ) < r * ((p ^ m - 1 : ℕ) : ℝ) := by
    have hpm_split : (p : ℝ) ^ m = (p : ℝ) * (p : ℝ) ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hdom_real : ((∑ t : Fin (2 * m), (q.2.1 t : ℕ) * p ^ (m - 1) : ℕ) : ℝ) +
        ((q.2.2 : ℕ) : ℝ) < (p : ℝ) ^ m * r' := by
      have hsum_dom : ((∑ t : Fin (2 * m), (q.2.1 t : ℕ) * p ^ (m - 1) : ℕ) : ℝ) =
          (p : ℝ) ^ m * ∑ t : Fin (2 * m), ((q.2.1 t : ℕ) : ℝ) / (p : ℝ) := by
        push_cast; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ ↦ by rw [hpm_split]; field_simp [hpPos.ne']
      have hj_real : ((q.2.2 : ℕ) : ℝ) =
          (p : ℝ) ^ m * (((q.2.2 : ℕ) : ℝ) / (p : ℝ) ^ m) := by field_simp [hpm_pos.ne']
      rw [hsum_dom, hj_real, ← mul_add]; exact mul_lt_mul_of_pos_left hsum_lt hpm_pos
    have hsub_real : ((∑ s : Fin (m ^ 2 - 2 * m),
        (q.1 s : ℕ) * firstWeight p m (subIso hm s).1.1 : ℕ) : ℝ) ≤
        (m : ℝ) ^ 2 * (p : ℝ) ^ (m - 1) := by exact_mod_cast hsub_sum
    have hpm1_ge : (1 : ℝ) ≤ (p : ℝ) ^ (m - 1) := by exact_mod_cast Nat.one_le_pow (m - 1) p hp1
    have hcast_pm : ((p ^ m - 1 : ℕ) : ℝ) = (p : ℝ) ^ m - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow m p hp1)]; simp
    rw [Nat.cast_add, hweight_split, Nat.cast_add, add_assoc, hcast_pm]
    have hr'_mul : (p : ℝ) ^ m * r' ≤
        (p : ℝ) ^ m * r - ((m : ℝ) ^ 2 + 1) * (p : ℝ) ^ (m - 1) := by
      calc (p : ℝ) ^ m * r'
          ≤ (p : ℝ) ^ m * (r - ((m ^ 2 + 1 : ℝ) / (p : ℝ))) :=
            mul_le_mul_of_nonneg_left hr' hpm_pos.le
        _ = (p : ℝ) ^ m * r - ((m : ℝ) ^ 2 + 1) * (p : ℝ) ^ (m - 1) := by
            rw [hpm_split]; field_simp [hpPos.ne']
    have hr_expand : r * ((p : ℝ) ^ m - 1) = (p : ℝ) ^ m * r - r := by ring
    linarith
  have hglobal_nat : firstExpI hm q * p ^ m + (q.2.2 : ℕ) < D := by
    have hm2_pos : 1 ≤ m ^ 2 := by nlinarith
    let N := m ^ 2 - 1
    have hN : N + 1 = m ^ 2 := by omega
    have hexp_split : firstExpI hm q =
        (∑ k : Fin N, (firstDigitsOf hm q ⟨k.1, by omega⟩ : ℕ) * p ^ k.1) +
        (q.2.1 ⟨2 * m - 1, by omega⟩ : ℕ) * p ^ N := by
      dsimp only [firstExpI]
      rw [← Equiv.sum_comp (finCongr hN)
        (fun k : Fin (m ^ 2) ↦ (firstDigitsOf hm q k : ℕ) * p ^ k.1), Fin.sum_univ_castSucc]
      have hlast_idx : finCongr hN (Fin.last N) = (domIso hm ⟨2 * m - 1, by omega⟩).1 :=
        Fin.ext (by simp [finCongr, domIso_last hm, N])
      rw [hlast_idx, firstDigitsOf_dom, domIso_last hm]; rfl
    have hhead_lt : (∑ k : Fin N, (firstDigitsOf hm q ⟨k.1, by omega⟩ : ℕ) * p ^ k.1) < p ^ N := by
      have hsum_rng : (∑ k : Fin N, (firstDigitsOf hm q ⟨k.1, by omega⟩ : ℕ) * p ^ k.1) =
          ∑ k ∈ Finset.range N,
            (if hk : k < N then (firstDigitsOf hm q ⟨k, by omega⟩ : ℕ) else 0) * p ^ k := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [k.2]
      rw [hsum_rng]; refine digits_sum_lt_pow N _ fun k hk ↦ ?_
      rw [dite_eq_left hk]; exact (firstDigitsOf hm q _).2
    have hdeg_lt_nat : firstExpI hm q * p ^ m + (q.2.2 : ℕ) <
        ((q.2.1 ⟨2 * m - 1, by omega⟩ : ℕ) + 1) * p ^ (m ^ 2 + m - 1) := by
      have hpow_merge : p ^ N * p ^ m = p ^ (m ^ 2 + m - 1) := by
        rw [← pow_add]; congr 1; omega
      have hexp_le : firstExpI hm q ≤
          (p ^ N - 1) + (q.2.1 ⟨2 * m - 1, by omega⟩ : ℕ) * p ^ N := by rw [hexp_split]; omega
      have h1_le_pN : 1 ≤ p ^ N := Nat.one_le_pow N p hp1
      have hle1 : p ^ m ≤ p ^ (m ^ 2 + m - 1) := Nat.pow_le_pow_right hp1 (by omega)
      have hle2 : 1 ≤ p ^ m := Nat.one_le_pow m p hp1
      calc firstExpI hm q * p ^ m + (q.2.2 : ℕ)
          ≤ ((p ^ N - 1) + (q.2.1 ⟨2 * m - 1, by omega⟩ : ℕ) * p ^ N) * p ^ m + (p ^ m - 1) :=
            Nat.add_le_add (Nat.mul_le_mul_right _ hexp_le) (Nat.le_pred_of_lt (q.2.2).2)
        _ = (p ^ (m ^ 2 + m - 1) - p ^ m) +
              (q.2.1 ⟨2 * m - 1, by omega⟩ : ℕ) * p ^ (m ^ 2 + m - 1) + (p ^ m - 1) := by
            rw [Nat.add_mul, Nat.sub_mul, one_mul, mul_assoc, hpow_merge]
        _ < ((q.2.1 ⟨2 * m - 1, by omega⟩ : ℕ) + 1) * p ^ (m ^ 2 + m - 1) := by
            rw [Nat.succ_mul ((q.2.1 ⟨2 * m - 1, by omega⟩ : ℕ))]; omega
    have hdeg_real : ((firstExpI hm q * p ^ m + (q.2.2 : ℕ) : ℕ) : ℝ) < (D : ℝ) := by
      have h1 : ((firstExpI hm q * p ^ m + (q.2.2 : ℕ) : ℕ) : ℝ) <
          (((q.2.1 ⟨2 * m - 1, by omega⟩ : ℕ) + 1 : ℕ) : ℝ) * (p : ℝ) ^ (m ^ 2 + m - 1) := by
        exact_mod_cast hdeg_lt_nat
      have hpm_tot : (p : ℝ) ^ (m ^ 2 + m) = (p : ℝ) * (p : ℝ) ^ (m ^ 2 + m - 1) := by
        rw [← pow_succ', show m ^ 2 + m - 1 + 1 = m ^ 2 + m by omega]
      have htot_pos : (0 : ℝ) < (p : ℝ) ^ (m ^ 2 + m) := pow_pos hpPos _
      have h2 : (((q.2.1 ⟨2 * m - 1, by omega⟩ : ℕ) + 1 : ℕ) : ℝ) * (p : ℝ) ^ (m ^ 2 + m - 1) =
          (p : ℝ) ^ (m ^ 2 + m) *
            (((q.2.1 ⟨2 * m - 1, by omega⟩ : ℕ) : ℝ) / (p : ℝ) + 1 / (p : ℝ)) := by
        push_cast; rw [hpm_tot]; field_simp [hpPos.ne']
      have h3 : (p : ℝ) ^ (m ^ 2 + m) * (ρ' + 1 / (p : ℝ)) ≤ (D : ℝ) := by
        calc (p : ℝ) ^ (m ^ 2 + m) * (ρ' + 1 / (p : ℝ))
            ≤ (p : ℝ) ^ (m ^ 2 + m) *
                (((D : ℝ) / ((p : ℝ) ^ (m ^ 2 + m)) - 1 / (p : ℝ)) + 1 / (p : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) htot_pos.le
          _ = (D : ℝ) := by field_simp [htot_pos.ne']; ring
      have h4 := mul_lt_mul_of_pos_left (by linarith :
        ((q.2.1 ⟨2 * m - 1, by omega⟩ : ℕ) : ℝ) / (p : ℝ) + 1 / (p : ℝ) < ρ' + 1 / (p : ℝ))
        htot_pos
      linarith
    exact_mod_cast hdeg_real
  have hne0 : firstPolyOf F hm q ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (monic_firstGPoly hp2 hm).ne_zero)
      (pow_ne_zero _ Polynomial.X_ne_zero)
  rw [mem_messageSpace]
  refine ⟨?_, ?_, ?_⟩
  · rw [Polynomial.degree_eq_natDegree hne0, firstPolyOf,
      Polynomial.natDegree_mul (pow_ne_zero _ (monic_firstGPoly hp2 hm).ne_zero)
        (pow_ne_zero _ Polynomial.X_ne_zero),
      (monic_firstGPoly hp2 hm).natDegree_pow _, natDegree_firstGPoly hp2 hm,
      Polynomial.natDegree_X_pow]
    exact Nat.cast_lt.mpr hglobal_nat
  · rw [firstPolyOf, mul_comm, baseDegree_mul_u_pow (by omega : 0 < g.natDegree),
      baseDegree_eq_degree_of_degree_lt (by omega : 0 < g.natDegree)]
    · rw [Polynomial.degree_X_pow]
      have h1 : 1 ≤ p ^ m := Nat.one_le_pow m p hp1
      have hcast : ((p ^ m - 1 : ℕ) : ℝ) = (p : ℝ) ^ m - 1 := by rw [Nat.cast_sub h1]; simp
      have hnonneg : (0 : ℝ) ≤
          ((∑ k : Fin (m ^ 2), (firstDigitsOf hm q k : ℕ) * firstWeight p m k.1 : ℕ) : ℝ) :=
        Nat.cast_nonneg _
      have hloc' : ((q.2.2 : ℕ) : ℝ) < r * ((p : ℝ) ^ m - 1) := by
        rw [Nat.cast_add, hcast] at hlocal_real; linarith
      have hr_pos : 0 < r := pos_of_mul_pos_left (lt_of_le_of_lt (Nat.cast_nonneg _) hloc')
        (by linarith [show (1 : ℝ) ≤ (p : ℝ) ^ m by exact_mod_cast h1])
      have hlt_pm : r * ((p : ℝ) ^ m - 1) < ((p ^ m : ℕ) : ℝ) * r := by
        push_cast; nlinarith [show (1 : ℝ) ≤ (p : ℝ) ^ m by exact_mod_cast h1]
      rw [hg_deg]; exact Nat.cast_lt.mpr (Nat.lt_ceil.mpr (by linarith))
    · rw [Polynomial.degree_X_pow,
        Polynomial.degree_eq_natDegree (monic_firstGPoly hp2 hm).ne_zero, hg_deg]
      exact Nat.cast_lt.mpr (q.2.2).2
  · refine lt_of_le_of_lt (baseDegree_firstH_firstG_pow_mul_X_pow_le hm (firstDigitsOf hm q)
      (q.2.2 : ℕ) (by have := (q.2.2).2; omega)) ?_
    rw [hh_deg]; exact Nat.cast_lt.mpr (Nat.lt_ceil.mpr hlocal_real)

/-- Finite-`p` dimension lower bound for `messageSpace g h r D`: for `r ≤ 1` and any tightened
parameters `r' ≤ r - (m ^ 2 + 1) / p` and `ρ' ≤ D / p ^ (m ^ 2 + m) - 1 / p`, the number of grid
points in `(Fin (m ^ 2 - 2 * m) → Fin p) × (Fin (2 * m) → Fin p) × Fin (p ^ m)` falling inside
`firstPolytope (2 * m) r' ρ'` is a lower bound on `Module.finrank F (messageSpace g h r D)`. -/
theorem finrank_messageSpace_first_ge {F : Type*} [Field F] {p : ℕ} [CharP F p] [Fact p.Prime]
    {m : ℕ} (hm : 2 ≤ m) {r r' ρ' : ℝ}
    (hr1 : r ≤ 1) (hr' : r' ≤ r - ((m ^ 2 + 1 : ℝ) / (p : ℝ)))
    {D : ℕ} (hρ' : ρ' ≤ (D : ℝ) / ((p : ℝ) ^ (m ^ 2 + m)) - 1 / (p : ℝ)) :
    (@Finset.filter _ (fun q : (Fin (m ^ 2 - 2 * m) → Fin p) × (Fin (2 * m) → Fin p) ×
        Fin (p ^ m) ↦
      ((fun i ↦ (q.2.1 i : ℝ) / (p : ℝ)), (q.2.2 : ℝ) / (p : ℝ) ^ m) ∈
        firstPolytope (2 * m) r' ρ')
      (fun _ ↦ Classical.propDecidable _) Finset.univ).card ≤
      Module.finrank F (messageSpace (firstGPoly F p m) ((X : F[X]) ^ (p ^ m - 1)) r D) := by
  classical
  let GBox := @Finset.filter _ (fun q : FirstGridTuple m p ↦
    ((fun i ↦ (q.2.1 i : ℝ) / (p : ℝ)), (q.2.2 : ℝ) / (p : ℝ) ^ m) ∈
      firstPolytope (2 * m) r' ρ')
    (fun _ ↦ Classical.propDecidable _) Finset.univ
  let W := messageSpace (firstGPoly F p m) ((X : F[X]) ^ (p ^ m - 1)) r D
  let b : GBox → W := fun q ↦
    ⟨firstPolyOf F hm q.1, firstPolyOf_mem_messageSpace hm hr1 hr' hρ' (Finset.mem_filter.mp q.2).2⟩
  have hne0 : ∀ q : FirstGridTuple m p, firstPolyOf F hm q ≠ 0 := fun q ↦
    mul_ne_zero (pow_ne_zero _ (monic_firstGPoly (Fact.out : p.Prime).two_le hm).ne_zero)
      (pow_ne_zero _ Polynomial.X_ne_zero)
  have hb_ind : LinearIndependent F b := by
    have hsub_ind : LinearIndependent F (W.subtype ∘ b) :=
      (linearIndependent_of_natDegree_inj (fun q : FirstGridTuple m p ↦ firstPolyOf F hm q)
        hne0 (natDegree_firstPolyOf_inj hm)).comp
        (Subtype.val : GBox → FirstGridTuple m p) Subtype.val_injective
    exact (LinearMap.linearIndependent_iff W.subtype (Submodule.ker_subtype W)).mp hsub_ind
  let eDeg : Polynomial.degreeLT F D ≃ₗ[F] (Fin D → F) := Polynomial.degreeLTEquiv F D
  have : Module.Finite F (Polynomial.degreeLT F D) := Module.Finite.equiv eDeg.symm
  let inc : W →ₗ[F] Polynomial.degreeLT F D := W.inclusion (messageSpace_le_degreeLT _ _ r D)
  have : Module.Finite F W :=
    Module.Finite.of_injective inc
      (Submodule.inclusion_injective (messageSpace_le_degreeLT _ _ r D))
  calc GBox.card = Fintype.card GBox := (Fintype.card_coe GBox).symm
    _ ≤ Module.finrank F W := hb_ind.fintype_card_le_finrank

private lemma eventually_tightened_bounds {m : ℕ} (hm : 2 ≤ m) {r ρ ε : ℝ} (hε : 0 < ε)
    (D : ℕ → ℕ)
    (hD_lim : Filter.Tendsto
      (fun p : ℕ ↦ (D p : ℝ) / ((p : ℝ) ^ (m ^ 2) * ((p : ℝ) ^ m - 1)))
      (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}) (nhds ρ)) :
    ∀ᶠ p : ℕ in Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime},
      p.Prime ∧ r - ε ≤ r - ((m ^ 2 + 1 : ℝ) / (p : ℝ)) ∧
        ρ - ε ≤ (D p : ℝ) / ((p : ℝ) ^ (m ^ 2 + m)) - 1 / (p : ℝ) := by
  let l := Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}
  have hp_prime : ∀ᶠ p : ℕ in l, p.Prime := Filter.mem_inf_of_right (Filter.mem_principal_self _)
  have h1 : ∀ᶠ p : ℕ in l, r - ε ≤ r - ((m ^ 2 + 1 : ℝ) / (p : ℝ)) := by
    refine Filter.mem_inf_of_left ?_
    have ht : Filter.Tendsto (fun p : ℕ ↦ ((m ^ 2 + 1 : ℝ) / (p : ℝ))) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with p hp; linarith
  have hinv_m : Filter.Tendsto (fun p : ℕ ↦ 1 / (p : ℝ) ^ m) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Filter.Tendsto (fun p : ℕ ↦ (1 : ℝ) / (p : ℝ)) Filter.atTop (nhds 0))
    filter_upwards [Filter.eventually_ge_atTop 2] with p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left zero_le_one hp0 (le_self_pow₀ hp1 (by omega))
  have hb' : Filter.Tendsto (fun p : ℕ ↦ 1 / (p : ℝ)) l (nhds 0) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).mono_left inf_le_left
  have ha' : Filter.Tendsto (fun p : ℕ ↦ ((p : ℝ) ^ m - 1) / (p : ℝ) ^ m) l (nhds 1) := by
    have h0 : Filter.Tendsto (fun p : ℕ ↦ 1 - 1 / (p : ℝ) ^ m) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hinv_m
    refine (h0.mono_left inf_le_left).congr' ?_
    filter_upwards [Filter.mem_inf_of_left (Filter.eventually_ge_atTop 2)] with p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    field_simp [(pow_pos hp0 m).ne']
  have hprod : Filter.Tendsto
      (fun p : ℕ ↦ ((D p : ℝ) / ((p : ℝ) ^ (m ^ 2) * ((p : ℝ) ^ m - 1))) *
        (((p : ℝ) ^ m - 1) / (p : ℝ) ^ m) - 1 / (p : ℝ))
      l (nhds (ρ * 1 - 0)) := (hD_lim.mul ha').sub hb'
  have hrew : ∀ᶠ p : ℕ in l,
      ((D p : ℝ) / ((p : ℝ) ^ (m ^ 2) * ((p : ℝ) ^ m - 1))) *
        (((p : ℝ) ^ m - 1) / (p : ℝ) ^ m) - 1 / (p : ℝ) =
      (D p : ℝ) / ((p : ℝ) ^ (m ^ 2 + m)) - 1 / (p : ℝ) := by
    filter_upwards [hp_prime] with p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hpm1 : (1 : ℝ) < (p : ℝ) ^ m := by
      have : 1 < p ^ m := Nat.one_lt_pow (by omega) hp.one_lt; exact_mod_cast this
    rw [pow_add]
    field_simp [(pow_pos hp0 (m ^ 2)).ne', (pow_pos hp0 m).ne', (sub_pos.mpr hpm1).ne']
  filter_upwards [hp_prime, h1, hprod.eventually (lt_mem_nhds (by linarith : ρ - ε < ρ * 1 - 0)),
    hrew] with p hp hr_p hlt heq
  exact ⟨hp, hr_p, by linarith⟩

/-- For sufficiently large primes `p`, the first-construction message space `W_{r, D(p)}` is
non-trivial (`1 ≤ Module.finrank (F p) (messageSpace ...)`). -/
theorem eventually_one_le_finrank_messageSpace_first {m : ℕ} (hm : 2 ≤ m) {r ρ : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hρ0 : 0 < ρ)
    (F : ℕ → Type*) [∀ p, Field (F p)] [∀ p, CharP (F p) p]
    (D : ℕ → ℕ)
    (hD_lim : Filter.Tendsto
      (fun p : ℕ ↦ (D p : ℝ) / ((p : ℝ) ^ (m ^ 2) * ((p : ℝ) ^ m - 1)))
      (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}) (nhds ρ)) :
    ∀ᶠ p : ℕ in Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime},
      1 ≤ Module.finrank (F p)
        (messageSpace (firstGPoly (F p) p m) ((X : (F p)[X]) ^ (p ^ m - 1)) r (D p)) := by
  classical
  let ε := min (r / 2) (ρ / 2)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  filter_upwards [eventually_tightened_bounds (r := r) (ρ := ρ) hm hε D hD_lim] with
    p ⟨hp, hr_p, hρ_p⟩
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : 0 < p := hp.pos
  have hle := finrank_messageSpace_first_ge (F := F p) (p := p) hm (r := r) hr1
    (r' := r / 2) (ρ' := ρ / 2) (by linarith [(min_le_left (r / 2) (ρ / 2))])
    (D := D p) (by linarith [(min_le_right (r / 2) (ρ / 2))])
  let q₀ : (Fin (m ^ 2 - 2 * m) → Fin p) × (Fin (2 * m) → Fin p) × Fin (p ^ m) :=
    (fun _ ↦ ⟨0, hp0⟩, fun _ ↦ ⟨0, hp0⟩, ⟨0, pow_pos hp0 m⟩)
  have hq₀_mem : q₀ ∈ @Finset.filter _ (fun q : (Fin (m ^ 2 - 2 * m) → Fin p) ×
      (Fin (2 * m) → Fin p) × Fin (p ^ m) ↦
    ((fun i ↦ (q.2.1 i : ℝ) / (p : ℝ)), (q.2.2 : ℝ) / (p : ℝ) ^ m) ∈
      firstPolytope (2 * m) (r / 2) (ρ / 2))
    (fun _ ↦ Classical.propDecidable _) Finset.univ := by
    simp [q₀, mem_firstPolytope_iff, hr0, hρ0]
  exact le_trans (Finset.one_le_card.mpr ⟨q₀, hq₀_mem⟩) hle

/-- Asymptotic rate lower bound (Theorem 4.3, item 3): as `p → ∞`
through primes with `D(p) / (p ^ (m ^ 2) * (p ^ m - 1)) → ρ`, the `liminf` of the normalized
dimension `finrank (W_{r, D(p)}) / (p ^ (m ^ 2) * (p ^ m - 1))` is at least
`(r ^ (2 * m + 1) - max(0, r - ρ) ^ (2 * m + 1)) / (2 * m + 1)!`. -/
theorem liminf_rate_first_ge {m : ℕ} (hm : 2 ≤ m) {r ρ : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hρ0 : 0 < ρ)
    (F : ℕ → Type*) [∀ p, Field (F p)] [∀ p, CharP (F p) p]
    (D : ℕ → ℕ)
    (hD_lim : Filter.Tendsto
      (fun p : ℕ ↦ (D p : ℝ) / ((p : ℝ) ^ (m ^ 2) * ((p : ℝ) ^ m - 1)))
      (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}) (nhds ρ)) :
    ENNReal.ofReal ((r ^ (2 * m + 1) - (max 0 (r - ρ)) ^ (2 * m + 1)) /
        ((2 * m + 1).factorial : ℝ)) ≤
      Filter.liminf (fun p : ℕ ↦
        ENNReal.ofReal
          ((Module.finrank (F p)
              (messageSpace (firstGPoly (F p) p m) ((X : (F p)[X]) ^ (p ^ m - 1)) r (D p)) :
            ℝ) / ((p : ℝ) ^ (m ^ 2) * ((p : ℝ) ^ m - 1))))
        (Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}) := by
  classical
  let l := Filter.atTop ⊓ Filter.principal {p : ℕ | p.Prime}
  have : Filter.NeBot l := Filter.frequently_iff_neBot.mp
    (Filter.frequently_atTop.mpr fun n ↦
      let ⟨p, hnp, hp⟩ := Nat.exists_infinite_primes n; ⟨p, hnp, hp⟩)
  let rhs := Filter.liminf (fun p : ℕ ↦
    ENNReal.ofReal
      ((Module.finrank (F p)
          (messageSpace (firstGPoly (F p) p m) ((X : (F p)[X]) ^ (p ^ m - 1)) r (D p)) :
        ℝ) / ((p : ℝ) ^ (m ^ 2) * ((p : ℝ) ^ m - 1)))) l
  have h_eps : ∀ ε : ℝ, 0 < ε → ε < min r ρ →
      ENNReal.ofReal (((r - ε) ^ (2 * m + 1) - (max 0 (r - ρ)) ^ (2 * m + 1)) /
        ((2 * m + 1).factorial : ℝ)) ≤ rhs := by
    intro ε hε0 hε_min
    have hrε_pos : 0 < r - ε := by linarith [(lt_min_iff.mp hε_min).1]
    have hρε_pos : 0 < ρ - ε := by linarith [(lt_min_iff.mp hε_min).2]
    have hrε_le1 : r - ε ≤ 1 := by linarith
    have hev : ∀ᶠ p : ℕ in l,
        ENNReal.ofReal
          (((@Finset.filter _ (fun q : (Fin (m ^ 2 - 2 * m) → Fin p) ×
              (Fin (2 * m) → Fin p) × Fin (p ^ m) ↦
            ((fun i ↦ (q.2.1 i : ℝ) / (p : ℝ)), (q.2.2 : ℝ) / (p : ℝ) ^ m) ∈
              firstPolytope (2 * m) (r - ε) (ρ - ε))
            (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) /
            ((p : ℝ) ^ (m ^ 2 + m))) ≤
        ENNReal.ofReal
          ((Module.finrank (F p)
              (messageSpace (firstGPoly (F p) p m) ((X : (F p)[X]) ^ (p ^ m - 1)) r (D p)) :
            ℝ) / ((p : ℝ) ^ (m ^ 2) * ((p : ℝ) ^ m - 1))) := by
      filter_upwards [eventually_tightened_bounds (r := r) (ρ := ρ) hm hε0 D hD_lim] with
        p ⟨hp, hr_p, hρ_p⟩
      have : Fact p.Prime := ⟨hp⟩
      refine ENNReal.ofReal_le_ofReal ?_
      have hcard : ((@Finset.filter _ (fun q : (Fin (m ^ 2 - 2 * m) → Fin p) ×
          (Fin (2 * m) → Fin p) × Fin (p ^ m) ↦
        ((fun i ↦ (q.2.1 i : ℝ) / (p : ℝ)), (q.2.2 : ℝ) / (p : ℝ) ^ m) ∈
          firstPolytope (2 * m) (r - ε) (ρ - ε))
        (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) ≤
          (Module.finrank (F p)
            (messageSpace (firstGPoly (F p) p m) ((X : (F p)[X]) ^ (p ^ m - 1)) r (D p)) :
            ℝ) := by
        exact_mod_cast
          finrank_messageSpace_first_ge (F := F p) (p := p) hm (r := r) hr1 hr_p hρ_p
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hpm1_pos : (0 : ℝ) < (p : ℝ) ^ m - 1 := by
        have : 1 < p ^ m := Nat.one_lt_pow (by omega) hp.one_lt
        have : (1 : ℝ) < (p : ℝ) ^ m := by exact_mod_cast this
        linarith
      have hden_le : (p : ℝ) ^ (m ^ 2) * ((p : ℝ) ^ m - 1) ≤ (p : ℝ) ^ (m ^ 2 + m) := by
        rw [pow_add]; nlinarith [pow_pos hp0 (m ^ 2), pow_pos hp0 m]
      calc ((@Finset.filter _ _ _ Finset.univ).card : ℝ) / ((p : ℝ) ^ (m ^ 2 + m))
          ≤ (Module.finrank (F p) _ : ℝ) / ((p : ℝ) ^ (m ^ 2 + m)) :=
            div_le_div_of_nonneg_right hcard (pow_pos hp0 _).le
        _ ≤ (Module.finrank (F p) _ : ℝ) / ((p : ℝ) ^ (m ^ 2) * ((p : ℝ) ^ m - 1)) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _)
              (mul_pos (pow_pos hp0 _) hpm1_pos) hden_le
    have hvol := volume_firstPolytope_toReal (C := 2 * m) (by omega) hrε_pos hρε_pos
    rw [show (r - ε) - (ρ - ε) = r - ρ by ring] at hvol
    calc ENNReal.ofReal (((r - ε) ^ (2 * m + 1) - (max 0 (r - ρ)) ^ (2 * m + 1)) /
            ((2 * m + 1).factorial : ℝ))
        = ENNReal.ofReal
            ((MeasureTheory.volume (firstPolytope (2 * m) (r - ε) (ρ - ε))).toReal) := by
          rw [hvol]
      _ ≤ Filter.liminf (fun p : ℕ ↦
            ENNReal.ofReal
              (((@Finset.filter _ (fun q : (Fin (m ^ 2 - 2 * m) → Fin p) ×
                  (Fin (2 * m) → Fin p) × Fin (p ^ m) ↦
                ((fun i ↦ (q.2.1 i : ℝ) / (p : ℝ)), (q.2.2 : ℝ) / (p : ℝ) ^ m) ∈
                  firstPolytope (2 * m) (r - ε) (ρ - ε))
                (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) /
                ((p : ℝ) ^ (m ^ 2 + m)))) Filter.atTop :=
          liminf_gridCard_firstPolytope_ge (by nlinarith) hrε_le1
      _ ≤ Filter.liminf (fun p : ℕ ↦
            ENNReal.ofReal
              (((@Finset.filter _ (fun q : (Fin (m ^ 2 - 2 * m) → Fin p) ×
                  (Fin (2 * m) → Fin p) × Fin (p ^ m) ↦
                ((fun i ↦ (q.2.1 i : ℝ) / (p : ℝ)), (q.2.2 : ℝ) / (p : ℝ) ^ m) ∈
                  firstPolytope (2 * m) (r - ε) (ρ - ε))
                (fun _ ↦ Classical.propDecidable _) Finset.univ).card : ℝ) /
                ((p : ℝ) ^ (m ^ 2 + m)))) l :=
          Filter.liminf_le_liminf_of_le inf_le_left
      _ ≤ rhs := Filter.liminf_le_liminf hev
  let a : ℕ → ℝ := fun n ↦ min r ρ / ((n : ℝ) + 2)
  have ha_tend : Filter.Tendsto a Filter.atTop (nhds 0) := by
    dsimp only [a]
    exact tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right Filter.atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
  let g : ℝ → ENNReal := fun ε ↦
    ENNReal.ofReal (((r - ε) ^ (2 * m + 1) - (max 0 (r - ρ)) ^ (2 * m + 1)) /
      ((2 * m + 1).factorial : ℝ))
  have hc : Continuous g :=
    ENNReal.continuous_ofReal.comp
      ((((continuous_const.sub continuous_id).pow (2 * m + 1)).sub continuous_const).div_const _)
  have hseq_tend : Filter.Tendsto (g ∘ a) Filter.atTop (nhds (g 0)) :=
    (hc.continuousAt (x := 0)).tendsto.comp ha_tend
  have hg0 : g 0 = ENNReal.ofReal ((r ^ (2 * m + 1) - (max 0 (r - ρ)) ^ (2 * m + 1)) /
      ((2 * m + 1).factorial : ℝ)) := by simp [g]
  rw [← hg0]
  refine le_of_tendsto hseq_tend (Filter.Eventually.of_forall fun n ↦ h_eps (a n) ?_ ?_)
  · dsimp only [a]; exact div_pos (lt_min hr0 hρ0) (by positivity)
  · dsimp only [a]; exact div_lt_self (lt_min hr0 hρ0) (by linarith [Nat.cast_nonneg (α := ℝ) n])

end RateLowerBound

end Papers.arxiv_2603_24788

end
