module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olle Torstensson, "Weighted Alternating
   Tree Automata", arXiv:2608.24262, https://arxiv.org/abs/2608.24262, DOI:
   https://doi.org/10.4204/EPTCS.451.20. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24262.Defs
public import Papers.arxiv_2608_24262.NormalForms
public import Papers.arxiv_2608_24262.Closure
public import Papers.arxiv_2608_24262.LocallyFiniteAux
public import Papers.arxiv_2608_24262.LocallyFiniteIdem

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Theorem 4.1 (Locally Finite Characterization) and Corollary 6.4

This module completes the proof of Theorem 4.1 (`thm:eq-iff-loc-fin`, incorporating an
unconditional proof of Kostolányi–Mišún 2018, Theorem 7.1 under standard Lean axioms) and
deduces Corollary 6.4 (Grabolle 2023, Theorem 7.1) of Olle Torstensson, *Weighted Alternating
Tree Automata* (`arXiv:2608.24262`, Sections 4 and 6):

## Main results

- `rec_eq_recAlt_iff_isLocallyFinite`: Theorem 4.1 (`thm:eq-iff-loc-fin`),
  `Rec(K) = Rec_alt(K) ↔ IsLocallyFinite K`.
- `invHomImage_rec_eq_rec_iff_isLocallyFinite`: Corollary 6.4,
  `HOM ; Rec(K) = Rec(K) ↔ IsLocallyFinite K`.
-/

public section

namespace Papers.arxiv_2608_24262

universe u v q

/-! ### Grothendieck ring of a commutative semiring -/

private def grothSetoid (S : Type v) [CommSemiring S] : Setoid (S × S) where
  r p q := ∃ z : S, p.1 + q.2 + z = q.1 + p.2 + z
  iseqv :=
    { refl := fun _ ↦ ⟨0, rfl⟩
      symm := fun ⟨z, hz⟩ ↦ ⟨z, hz.symm⟩
      trans := fun {p q r} ⟨z₁, h₁⟩ ⟨z₂, h₂⟩ ↦ by
        refine ⟨q.1 + q.2 + z₁ + z₂, ?_⟩
        calc p.1 + r.2 + (q.1 + q.2 + z₁ + z₂)
            = (p.1 + q.2 + z₁) + (q.1 + r.2 + z₂) := by ac_rfl
          _ = (q.1 + p.2 + z₁) + (r.1 + q.2 + z₂) := by rw [h₁, h₂]
          _ = r.1 + p.2 + (q.1 + q.2 + z₁ + z₂) := by ac_rfl }

private def Groth (S : Type v) [CommSemiring S] : Type v :=
  Quotient (grothSetoid S)

private def Groth.mk {S : Type v} [CommSemiring S] (x y : S) : Groth S :=
  Quotient.mk (grothSetoid S) (x, y)

private lemma groth_eq_iff {S : Type v} [CommSemiring S] {x₁ y₁ x₂ y₂ : S} :
    Groth.mk x₁ y₁ = Groth.mk x₂ y₂ ↔ ∃ z : S, x₁ + y₂ + z = x₂ + y₁ + z :=
  Quotient.eq (r := grothSetoid S)

private def grothAdd {S : Type v} [CommSemiring S] : Groth S → Groth S → Groth S :=
  @Quotient.lift₂ (S × S) (S × S) (Groth S) (grothSetoid S) (grothSetoid S)
    (fun p q ↦ Groth.mk (p.1 + q.1) (p.2 + q.2))
    (fun p₁ q₁ p₂ q₂ h₁ h₂ ↦ by
      rcases h₁ with ⟨z₁, h₁⟩
      rcases h₂ with ⟨z₂, h₂⟩
      apply Quotient.sound (s := grothSetoid S)
      refine ⟨z₁ + z₂, ?_⟩
      change p₁.1 + q₁.1 + (p₂.2 + q₂.2) + (z₁ + z₂) = p₂.1 + q₂.1 + (p₁.2 + q₁.2) + (z₁ + z₂)
      calc p₁.1 + q₁.1 + (p₂.2 + q₂.2) + (z₁ + z₂)
          = (p₁.1 + p₂.2 + z₁) + (q₁.1 + q₂.2 + z₂) := by ac_rfl
        _ = (p₂.1 + p₁.2 + z₁) + (q₂.1 + q₁.2 + z₂) := by rw [h₁, h₂]
        _ = p₂.1 + q₂.1 + (p₁.2 + q₁.2) + (z₁ + z₂) := by ac_rfl)

private def grothNeg {S : Type v} [CommSemiring S] : Groth S → Groth S :=
  @Quotient.lift (S × S) (Groth S) (grothSetoid S) (fun p ↦ Groth.mk p.2 p.1)
    (fun p q h ↦ by
      rcases h with ⟨z, hz⟩
      apply Quotient.sound (s := grothSetoid S)
      refine ⟨z, ?_⟩
      change p.2 + q.1 + z = q.2 + p.1 + z
      calc p.2 + q.1 + z = q.1 + p.2 + z := by ac_rfl
        _ = p.1 + q.2 + z := hz.symm
        _ = q.2 + p.1 + z := by ac_rfl)

private def grothMul {S : Type v} [CommSemiring S] : Groth S → Groth S → Groth S :=
  @Quotient.lift₂ (S × S) (S × S) (Groth S) (grothSetoid S) (grothSetoid S)
    (fun p q ↦ Groth.mk (p.1 * q.1 + p.2 * q.2) (p.1 * q.2 + p.2 * q.1))
    (fun p₁ q₁ p₂ q₂ h₁ h₂ ↦ by
      rcases h₁ with ⟨z₁, h₁⟩
      rcases h₂ with ⟨z₂, h₂⟩
      apply Quotient.sound (s := grothSetoid S)
      have hrel1 : (grothSetoid S).r
          (p₁.1 * q₁.1 + p₁.2 * q₁.2, p₁.1 * q₁.2 + p₁.2 * q₁.1)
          (p₂.1 * q₁.1 + p₂.2 * q₁.2, p₂.1 * q₁.2 + p₂.2 * q₁.1) := by
        refine ⟨z₁ * q₁.1 + z₁ * q₁.2, ?_⟩
        change p₁.1 * q₁.1 + p₁.2 * q₁.2 + (p₂.1 * q₁.2 + p₂.2 * q₁.1) +
            (z₁ * q₁.1 + z₁ * q₁.2) =
          p₂.1 * q₁.1 + p₂.2 * q₁.2 + (p₁.1 * q₁.2 + p₁.2 * q₁.1) +
            (z₁ * q₁.1 + z₁ * q₁.2)
        calc _ = (p₁.1 + p₂.2 + z₁) * q₁.1 + (p₂.1 + p₁.2 + z₁) * q₁.2 := by ring
          _ = (p₂.1 + p₁.2 + z₁) * q₁.1 + (p₁.1 + p₂.2 + z₁) * q₁.2 := by rw [h₁]
          _ = _ := by ring
      have hrel2 : (grothSetoid S).r
          (p₂.1 * q₁.1 + p₂.2 * q₁.2, p₂.1 * q₁.2 + p₂.2 * q₁.1)
          (p₂.1 * q₂.1 + p₂.2 * q₂.2, p₂.1 * q₂.2 + p₂.2 * q₂.1) := by
        refine ⟨p₂.1 * z₂ + p₂.2 * z₂, ?_⟩
        change p₂.1 * q₁.1 + p₂.2 * q₁.2 + (p₂.1 * q₂.2 + p₂.2 * q₂.1) +
            (p₂.1 * z₂ + p₂.2 * z₂) =
          p₂.1 * q₂.1 + p₂.2 * q₂.2 + (p₂.1 * q₁.2 + p₂.2 * q₁.1) +
            (p₂.1 * z₂ + p₂.2 * z₂)
        calc _ = p₂.1 * (q₁.1 + q₂.2 + z₂) + p₂.2 * (q₂.1 + q₁.2 + z₂) := by ring
          _ = p₂.1 * (q₂.1 + q₁.2 + z₂) + p₂.2 * (q₁.1 + q₂.2 + z₂) := by rw [h₂]
          _ = _ := by ring
      exact (grothSetoid S).iseqv.trans hrel1 hrel2)

private lemma groth_sound0 {S : Type v} [CommSemiring S] {a b : S × S}
    (h : a.1 + b.2 + 0 = b.1 + a.2 + 0) :
    Quotient.mk (grothSetoid S) a = Quotient.mk (grothSetoid S) b :=
  Quotient.sound (s := grothSetoid S) ⟨0, h⟩

private local instance instCommRingGroth (S : Type v) [CommSemiring S] : CommRing (Groth S) where
  zero := Groth.mk 0 0
  one := Groth.mk 1 0
  add := grothAdd
  neg := grothNeg
  mul := grothMul
  add_assoc x y z := Quotient.inductionOn₃ x y z fun _ _ _ ↦ groth_sound0 (by ring)
  zero_add x := Quotient.inductionOn x fun _ ↦ groth_sound0 (by ring)
  add_zero x := Quotient.inductionOn x fun _ ↦ groth_sound0 (by ring)
  nsmul := @nsmulRec (Groth S) ⟨Groth.mk 0 0⟩ ⟨grothAdd⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := @zsmulRec (Groth S) ⟨Groth.mk 0 0⟩ ⟨grothAdd⟩ ⟨grothNeg⟩
    (@nsmulRec (Groth S) ⟨Groth.mk 0 0⟩ ⟨grothAdd⟩)
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel x := Quotient.inductionOn x fun _ ↦ groth_sound0 (by ring)
  add_comm x y := Quotient.inductionOn₂ x y fun _ _ ↦ groth_sound0 (by ring)
  mul_assoc x y z := Quotient.inductionOn₃ x y z fun _ _ _ ↦ groth_sound0 (by ring)
  zero_mul x := Quotient.inductionOn x fun _ ↦ groth_sound0 (by ring)
  mul_zero x := Quotient.inductionOn x fun _ ↦ groth_sound0 (by ring)
  one_mul x := Quotient.inductionOn x fun _ ↦ groth_sound0 (by ring)
  mul_one x := Quotient.inductionOn x fun _ ↦ groth_sound0 (by ring)
  left_distrib x y z := Quotient.inductionOn₃ x y z fun _ _ _ ↦ groth_sound0 (by ring)
  right_distrib x y z := Quotient.inductionOn₃ x y z fun _ _ _ ↦ groth_sound0 (by ring)
  mul_comm x y := Quotient.inductionOn₂ x y fun _ _ ↦ groth_sound0 (by ring)

private def grothHom (S : Type v) [CommSemiring S] : S →+* Groth S where
  toFun x := Groth.mk x 0
  map_one' := rfl
  map_mul' _ _ := groth_sound0 (by ring)
  map_zero' := rfl
  map_add' _ _ := groth_sound0 (by ring)

/-! ### Step 2B: Monic Vandermonde reduction in `Groth` -/

/-- In a commutative ring `R` of characteristic dividing `q ≥ 1`, if a power `β` satisfies a
Vandermonde determinant relation `∏_{i < j} (β^j - β^i) = 0` for `i, j : Fin (k + 1)` (`k ≥ 1`),
then `β` has finite multiplicative order (`∃ r₁ < s₁, β^r₁ = β^s₁`). -/
private lemma exists_pow_eq_of_vandermonde_zero {R : Type v} [CommRing R]
    {q k : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k) (hq0 : (q : R) = 0) (β : R)
    (hvan : (Matrix.vandermonde (fun i : Fin (k + 1) ↦ β ^ i.1)).det = 0) :
    ∃ r₁ s₁ : ℕ, r₁ < s₁ ∧ β ^ r₁ = β ^ s₁ := by
  classical
  -- Construct the monic integer polynomial `P = ∏_{i < j} (X^j - X^i)`.
  let P : Polynomial ℤ :=
    ∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, (Polynomial.X ^ j.1 - Polynomial.X ^ i.1)
  have hfactor_monic : ∀ (i j : Fin (k + 1)), i < j →
      (Polynomial.X ^ j.1 - Polynomial.X ^ i.1 : Polynomial ℤ).Monic := by
    intro i j hij
    refine (Polynomial.monic_X_pow j.1).sub_of_left ?_
    rw [Polynomial.degree_X_pow, Polynomial.degree_X_pow]
    exact Nat.cast_lt.mpr hij
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦
      Polynomial.monic_prod_of_monic _ _ fun j hj ↦
        hfactor_monic i j (Finset.mem_Ioi.mp hj)
  have hP_eval : Polynomial.eval₂RingHom (Int.castRingHom R) β P = 0 := by
    have hX : Polynomial.eval₂RingHom (Int.castRingHom R) β Polynomial.X = β :=
      Polynomial.eval₂_X _ _
    dsimp only [P]
    rw [map_prod]
    simp_rw [map_prod, map_sub, map_pow, hX]
    rw [← Matrix.det_vandermonde]
    exact hvan
  have hD_pos : 0 < P.natDegree := by
    have hdeg_eq : P.natDegree =
        ∑ i : Fin (k + 1), ∑ j ∈ Finset.Ioi i,
          (Polynomial.X ^ j.1 - Polynomial.X ^ i.1 : Polynomial ℤ).natDegree := by
      dsimp only [P]
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ ↦
        Polynomial.monic_prod_of_monic _ _ fun j hj ↦
          hfactor_monic i j (Finset.mem_Ioi.mp hj))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact Polynomial.natDegree_prod_of_monic _ _ fun j hj ↦
        hfactor_monic i j (Finset.mem_Ioi.mp hj)
    rw [hdeg_eq]
    let i0 : Fin (k + 1) := ⟨0, by omega⟩
    let j1 : Fin (k + 1) := ⟨1, by omega⟩
    have hj1_mem : j1 ∈ Finset.Ioi i0 := Finset.mem_Ioi.mpr (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
    have hdeg1 : (Polynomial.X ^ j1.1 - Polynomial.X ^ i0.1 : Polynomial ℤ).natDegree = 1 := by
      have hsub := Polynomial.natDegree_sub_eq_left_of_natDegree_lt
        (p := (Polynomial.X ^ j1.1 : Polynomial ℤ))
        (q := (Polynomial.X ^ i0.1 : Polynomial ℤ)) (by simp [i0, j1])
      simpa [j1] using hsub
    have hle1 : 1 ≤ ∑ j ∈ Finset.Ioi i0,
        (Polynomial.X ^ j.1 - Polynomial.X ^ i0.1 : Polynomial ℤ).natDegree :=
      le_trans (le_of_eq hdeg1.symm)
        (Finset.single_le_sum
          (f := fun j : Fin (k + 1) ↦
            (Polynomial.X ^ j.1 - Polynomial.X ^ i0.1 : Polynomial ℤ).natDegree)
          (fun _ _ ↦ Nat.zero_le _) hj1_mem)
    exact lt_of_lt_of_le Nat.zero_lt_one
      (le_trans hle1
        (Finset.single_le_sum
          (f := fun i : Fin (k + 1) ↦ ∑ j ∈ Finset.Ioi i,
            (Polynomial.X ^ j.1 - Polynomial.X ^ i.1 : Polynomial ℤ).natDegree)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i0)))
  let D : ℕ := P.natDegree
  -- Express `β ^ D` as an integer linear combination of `1, β, …, β^(D-1)`.
  have hbeta_D : β ^ D = ∑ r : Fin D, ((- P.coeff r.1 : ℤ) : R) * β ^ r.1 := by
    have hsum : P = ∑ r ∈ Finset.range (D + 1), Polynomial.monomial r (P.coeff r) :=
      P.as_sum_range' (D + 1) (Nat.lt_succ_self D)
    have hev := congrArg (Polynomial.eval₂RingHom (Int.castRingHom R) β) hsum
    rw [hP_eval, map_sum, Finset.sum_range_succ] at hev
    have hterm : ∀ r : ℕ,
        Polynomial.eval₂RingHom (Int.castRingHom R) β (Polynomial.monomial r (P.coeff r)) =
          (P.coeff r : R) * β ^ r := fun r ↦ by
      simp [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
    simp_rw [hterm] at hev
    have hlead : P.coeff D = 1 := hP_monic.coeff_natDegree
    rw [hlead, Int.cast_one, one_mul] at hev
    have hfin : (∑ r ∈ Finset.range D, (P.coeff r : R) * β ^ r) =
        ∑ r : Fin D, (P.coeff r.1 : R) * β ^ r.1 :=
      (Fin.sum_univ_eq_sum_range (fun r ↦ (P.coeff r : R) * β ^ r) D).symm
    rw [hfin] at hev
    have hneg : β ^ D = - ∑ r : Fin D, (P.coeff r.1 : R) * β ^ r.1 :=
      eq_neg_of_add_eq_zero_right hev.symm
    rw [hneg, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ by simp
  -- Every integer cast into `R` equals `((c : ℕ) : R)` for some `c : Fin q`.
  have hint_mod : ∀ z : ℤ, ∃ c : Fin q, ((c.1 : ℕ) : R) = (z : R) := by
    intro z
    have hq_posZ : (0 : ℤ) < (q : ℤ) := by omega
    have hmod_nonneg : 0 ≤ z % (q : ℤ) := Int.emod_nonneg z (ne_of_gt hq_posZ)
    have hmod_lt : z % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos z hq_posZ
    refine ⟨⟨(z % (q : ℤ)).toNat, by omega⟩, ?_⟩
    have hdiv : (q : ℤ) * (z / (q : ℤ)) + z % (q : ℤ) = z := Int.mul_ediv_add_emod z (q : ℤ)
    have hcast_q : ((q : ℤ) : R) = 0 := by simpa using hq0
    have htoNat : (((z % (q : ℤ)).toNat : ℕ) : ℤ) = z % (q : ℤ) :=
      Int.toNat_of_nonneg hmod_nonneg
    calc (((z % (q : ℤ)).toNat : ℕ) : R)
        = ((((z % (q : ℤ)).toNat : ℕ) : ℤ) : R) := (Int.cast_natCast _).symm
      _ = ((z % (q : ℤ) : ℤ) : R) := by rw [htoNat]
      _ = ((q : ℤ) : R) * ((z / (q : ℤ) : ℤ) : R) + ((z % (q : ℤ) : ℤ) : R) := by
          rw [hcast_q, zero_mul, zero_add]
      _ = (z : R) := by rw [← Int.cast_mul, ← Int.cast_add, hdiv]
  -- By induction on `n`, every `β ^ n` lies in the finite span `{ ∑ r : Fin D, c r * β ^ r }`.
  have hspan : ∀ n : ℕ, ∃ c : Fin D → Fin q, β ^ n = ∑ r : Fin D, ((c r).1 : R) * β ^ r.1 := by
    intro n
    induction n with
    | zero =>
      rcases hint_mod 1 with ⟨c1, hc1⟩
      rcases hint_mod 0 with ⟨c0, hc0⟩
      refine ⟨fun r ↦ if r.1 = 0 then c1 else c0, ?_⟩
      rw [Finset.sum_eq_single ⟨0, hD_pos⟩]
      · simp [hc1]
      · intro r _ hne
        have hr0 : r.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
        simp [hr0, hc0]
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ n ih =>
      rcases ih with ⟨c, hc⟩
      let rLast : Fin D := ⟨D - 1, by omega⟩
      -- Express `β ^ (n + 1)` as an integer combination of `1, β, …, β^(D-1)`.
      let zCoeff : Fin D → ℤ := fun r ↦
        (if h : 0 < r.1 then ((c ⟨r.1 - 1, by omega⟩).1 : ℤ) else 0) +
          ((c rLast).1 : ℤ) * (- P.coeff r.1)
      have hcomb : β ^ (n + 1) = ∑ r : Fin D, (zCoeff r : R) * β ^ r.1 := by
        rw [pow_succ, hc, Finset.sum_mul]
        have hshift :
            (∑ r : Fin D, ((c r).1 : R) * β ^ r.1 * β) =
            (∑ r ∈ Finset.univ.erase rLast, ((c r).1 : R) * β ^ (r.1 + 1)) +
              ((c rLast).1 : R) * β ^ D := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ rLast)]
          congr 1
          · refine Finset.sum_congr rfl fun r _ ↦ by rw [mul_assoc, ← pow_succ]
          · rw [mul_assoc, ← pow_succ]
            congr 2; dsimp only [rLast]; omega
        rw [hshift, hbeta_D, Finset.mul_sum]
        have hpart1 :
            (∑ r ∈ Finset.univ.erase rLast, ((c r).1 : R) * β ^ (r.1 + 1)) =
            ∑ r : Fin D,
              (if h : 0 < r.1 then ((c ⟨r.1 - 1, by omega⟩).1 : R) else 0) * β ^ r.1 := by
          have hzero0 : (if h : 0 < (⟨0, hD_pos⟩ : Fin D).1 then
              ((c ⟨(⟨0, hD_pos⟩ : Fin D).1 - 1, by omega⟩).1 : R) else 0) * β ^ 0 = 0 := by simp
          conv_rhs =>
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hD_pos⟩ : Fin D)),
              hzero0, zero_add]
          refine Finset.sum_bij (fun r hr ↦ ⟨r.1 + 1, by
            have hne : r ≠ rLast := Finset.ne_of_mem_erase hr
            have h1 := r.2; have h2 : r.1 ≠ D - 1 := fun h ↦ hne (Fin.ext h); omega⟩) ?_ ?_ ?_ ?_
          · intro r hr
            simp only [Finset.mem_erase, Finset.mem_univ, and_true]
            intro heq
            have := congrArg Fin.val heq
            dsimp only at this
            omega
          · intro r₁ _ r₂ _ h
            exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
          · intro s hs
            have hs0 : 0 < s.1 := by
              have hne := Finset.ne_of_mem_erase hs
              have hval : s.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
              omega
            refine ⟨⟨s.1 - 1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
            · intro h; have := congrArg Fin.val h; dsimp only [rLast] at this; omega
            · exact Fin.ext (by dsimp only; omega)
          · intro r hr
            have hpos : 0 < r.1 + 1 := Nat.succ_pos _
            simp only [hpos, ↓reduceDIte]
            have heq : (⟨r.1 + 1 - 1, by omega⟩ : Fin D) = r := Fin.ext (by simp)
            rw [heq]
        rw [hpart1, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp only [zCoeff]
        rw [Int.cast_add, add_mul]
        congr 1
        · split_ifs <;> simp
        · rw [Int.cast_mul, mul_assoc]; simp
      choose c' hc' using fun r ↦ hint_mod (zCoeff r)
      refine ⟨c', ?_⟩
      rw [hcomb]
      refine Finset.sum_congr rfl fun r _ ↦ by rw [hc' r]
  choose c hc using hspan
  let N := Fintype.card (Fin D → Fin q)
  have hcard_lt : Fintype.card (Fin D → Fin q) < Fintype.card (Fin (N + 1)) := by simp [N]
  rcases Fintype.exists_ne_map_eq_of_card_lt (fun n : Fin (N + 1) ↦ c n.1) hcard_lt with
    ⟨i, j, hij, hceq⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact ⟨i.1, j.1, hlt, by rw [hc i.1, hc j.1, hceq]⟩
  · exact ⟨j.1, i.1, hgt, by rw [hc j.1, hc i.1, hceq]⟩

/-! ### Step 2C: Killer Lemma, Preorder Shift Lemma, and Sum Lemma -/

private lemma nat_le_choose {N j : ℕ} (hj1 : 1 ≤ j) (hjN : j < N) : N ≤ N.choose j := by
  induction N generalizing j with
  | zero => omega
  | succ N ih =>
    cases j with
    | zero => omega
    | succ j' =>
      rw [Nat.choose_succ_succ, Nat.succ_eq_add_one]
      by_cases hj0 : j' = 0
      · subst hj0; simp
      · by_cases hjend : j' + 1 = N
        · rw [hjend, Nat.choose_self]
          have h1 : N.choose (N - 1) = N := by
            cases N with
            | zero => omega
            | succ M => simp [Nat.choose_succ_self_right]
          have h2 : j' = N - 1 := by omega
          rw [h2, h1]
        · have h1 := ih (j := j') (by omega) (by omega)
          have h2 := ih (j := j' + 1) (by omega) (by omega)
          omega

/-- Non-constant functions `Fin e → ι` have at least `e` permutations with the same histogram. -/
private lemma fiber_hist_card_ge {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ℕ} (he : 2 ≤ e)
    (f : Fin e → ι) (hnc : ¬ ∃ φ : ι, f = fun _ ↦ φ) :
    e ≤ ((Finset.univ : Finset (Fin e → ι)).filter
      (fun g ↦ ∀ φ : ι, (Finset.univ.filter (fun r ↦ g r = φ)).card =
        (Finset.univ.filter (fun r ↦ f r = φ)).card)).card := by
  classical
  let r₀ : Fin e := ⟨0, by omega⟩
  let a : ι := f r₀
  let A : Finset (Fin e) := Finset.univ.filter (fun r ↦ f r = a)
  let B : Finset (Fin e) := Finset.univ.filter (fun r ↦ f r ≠ a)
  have hr₀_mem : r₀ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hB_ne : B.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hnc
    refine ⟨a, funext fun r ↦ ?_⟩
    by_contra hne
    have hmem : r ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    rw [h] at hmem
    exact Finset.notMem_empty r hmem
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : A ∪ B = Finset.univ := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, A, B]
    exact em (f r = a)
  have hcard_sum : A.card + B.card = e := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨r₀, hr₀_mem⟩
  have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr hB_ne
  let Fib : Finset (Fin e → ι) :=
    Finset.univ.filter (fun g ↦ ∀ φ : ι, (Finset.univ.filter (fun r ↦ g r = φ)).card =
      (Finset.univ.filter (fun r ↦ f r = φ)).card)
  let swapFun : (Fin e × Fin e) → (Fin e → ι) := fun p r ↦ f (Equiv.swap p.1 p.2 r)
  have hmem_fib : ∀ p : Fin e × Fin e, swapFun p ∈ Fib := by
    intro p
    simp only [Fib, Finset.mem_filter, Finset.mem_univ, true_and]
    intro φ
    refine Finset.card_bij (fun r _ ↦ Equiv.swap p.1 p.2 r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, swapFun] at hr ⊢
      exact hr
    · intro r₁ _ r₂ _ h
      exact (Equiv.swap p.1 p.2).injective h
    · intro r hr
      refine ⟨Equiv.swap p.1 p.2 r, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, swapFun,
        Equiv.swap_apply_self] at hr ⊢
      exact hr
  have hf_mem : f ∈ Fib := by simp [Fib]
  have hnot_f : ∀ p ∈ A ×ˢ B, swapFun p ≠ f := by
    intro ⟨r₁, r₂⟩ hp heq
    have h1 : f r₁ = a := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
    have h2 : f r₂ ≠ a := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
    have hat := congrFun heq r₁
    simp only [swapFun, Equiv.swap_apply_left] at hat
    exact h2 (hat.trans h1)
  have hinj : Set.InjOn swapFun (A ×ˢ B : Finset (Fin e × Fin e)) := by
    intro ⟨r₁, r₂⟩ hp₁ ⟨s₁, s₂⟩ hp₂ heq
    have hr₁ : f r₁ = a := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2
    have hr₂ : f r₂ ≠ a := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).2).2
    have hs₁ : f s₁ = a := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1).2
    have hs₂ : f s₂ ≠ a := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).2).2
    have hr12 : r₁ ≠ r₂ := fun h ↦ hr₂ (h ▸ hr₁)
    have hs12 : s₁ ≠ s₂ := fun h ↦ hs₂ (h ▸ hs₁)
    have h1 : r₁ = s₁ := by
      by_contra hne
      have hat := congrFun heq r₁
      simp only [swapFun, Equiv.swap_apply_left] at hat
      have hne2 : r₁ ≠ s₂ := fun h ↦ hs₂ (h ▸ hr₁)
      rw [Equiv.swap_apply_of_ne_of_ne hne hne2] at hat
      exact hr₂ (hat.trans hr₁)
    have h2 : r₂ = s₂ := by
      by_contra hne
      have hat := congrFun heq r₂
      simp only [swapFun, Equiv.swap_apply_right] at hat
      have hne1 : r₂ ≠ s₁ := fun h ↦ hr₂ (h ▸ hs₁)
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne] at hat
      exact hr₂ (hat.symm.trans hr₁)
    exact Prod.ext h1 h2
  have hsub : insert f ((A ×ˢ B).image swapFun) ⊆ Fib := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | himg
    · exact hf_mem
    · rcases Finset.mem_image.mp himg with ⟨p, _, rfl⟩
      exact hmem_fib p
  have hf_notin : f ∉ (A ×ˢ B).image swapFun := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨p, hp, hpeq⟩
    exact hnot_f p hp hpeq
  have hcard_ge : A.card * B.card + 1 ≤ Fib.card := by
    calc A.card * B.card + 1 = (A ×ˢ B).card + 1 := by rw [Finset.card_product]
      _ = ((A ×ˢ B).image swapFun).card + 1 := by rw [Finset.card_image_of_injOn hinj]
      _ = (insert f ((A ×ˢ B).image swapFun)).card := (Finset.card_insert_of_notMem hf_notin).symm
      _ ≤ Fib.card := Finset.card_le_card hsub
  have harith : e ≤ A.card * B.card + 1 := by
    have hnonneg : 0 ≤ ((A.card : ℤ) - 1) * ((B.card : ℤ) - 1) :=
      mul_nonneg (by omega) (by omega)
    have hexp : ((A.card : ℤ) - 1) * ((B.card : ℤ) - 1) =
        (A.card : ℤ) * (B.card : ℤ) + 1 - ((A.card : ℤ) + (B.card : ℤ)) := by ring
    omega
  exact le_trans harith hcard_ge

/-- Step 2C (combined): given `K'` with `p, q ≥ 1`, `e = (p+1)*q`, `e₀' = (e : K')`, and a unit
`c : K'` with inverse `cInv` satisfying `e₀' * c = e₀'`, `c + e₀' = 1 + e₀'`, and `n ↦ c^n`
injective, `mulWATA c` cannot be WTA-recognizable over `K'`. -/
private theorem step2C_contradiction {K' : Type v} [CommSemiring K']
    {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hnat_per : ∀ m : ℕ, p ≤ m → ((m + q : ℕ) : K') = (m : K'))
    {c cInv : K'} (hc_inv : c * cInv = 1)
    (he_c : (((p + 1) * q : ℕ) : K') * c = (((p + 1) * q : ℕ) : K'))
    (hc_add_e : c + (((p + 1) * q : ℕ) : K') = 1 + (((p + 1) * q : ℕ) : K'))
    (hc_inj : Function.Injective (fun n : ℕ ↦ c ^ n))
    (hmul : IsRec mulAlphabet.{u} (mulWATA.{u} c).lang) :
    False := by
  classical
  let e : ℕ := (p + 1) * q
  let e₀ : K' := (e : K')
  have he_ge_2 : 2 ≤ e := by
    have h1 : 2 ≤ p + 1 := by omega
    calc 2 = 2 * 1 := (mul_one 2).symm
      _ ≤ (p + 1) * q := Nat.mul_le_mul h1 hq
  have he_ge_p : p ≤ e := by
    calc p ≤ p + 1 := Nat.le_succ p
      _ = (p + 1) * 1 := (mul_one _).symm
      _ ≤ (p + 1) * q := Nat.mul_le_mul_left _ hq
  have hnat_mul_q : ∀ m t : ℕ, p ≤ m → ((m + t * q : ℕ) : K') = (m : K') := by
    intro m t hm
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 : m + (t + 1) * q = (m + t * q) + q := by rw [Nat.add_mul, one_mul, Nat.add_assoc]
      rw [h1, hnat_per (m + t * q) (by omega), ih]
  have hnat_dvd_e₀ : ∀ m : ℕ, p ≤ m → q ∣ m → (m : K') = e₀ := by
    intro m hm hdiv
    rcases hdiv with ⟨t, rfl⟩
    have h1 : ((q * t + (p + 1) * q : ℕ) : K') = ((q * t : ℕ) : K') :=
      hnat_mul_q (q * t) (p + 1) hm
    have h2 : ((e + t * q : ℕ) : K') = e₀ := hnat_mul_q e t he_ge_p
    have heq : q * t + (p + 1) * q = e + t * q := by dsimp only [e]; ring
    rw [heq] at h1
    exact h1.symm.trans h2
  have he₀_add : e₀ + e₀ = e₀ := by
    have h1 : ((e + e : ℕ) : K') = e₀ :=
      hnat_dvd_e₀ (e + e) (by omega) ⟨2 * (p + 1), by dsimp only [e]; ring⟩
    simpa [e₀, Nat.cast_add] using h1
  have he₀_mul : e₀ * e₀ = e₀ := by
    have h1 : ((e * e : ℕ) : K') = e₀ :=
      hnat_dvd_e₀ (e * e) (by
        calc p ≤ e := he_ge_p
          _ = e * 1 := (mul_one e).symm
          _ ≤ e * e := Nat.mul_le_mul_left e (by omega))
        ⟨e * (p + 1), by dsimp only [e]; ring⟩
    simpa [e₀, Nat.cast_mul] using h1
  have he_cInv : e₀ * cInv = e₀ := by
    calc e₀ * cInv = (e₀ * c) * cInv := by rw [he_c]
      _ = e₀ * (c * cInv) := mul_assoc _ _ _
      _ = e₀ := by rw [hc_inv, mul_one]
  have he_cpow : ∀ n : ℕ, e₀ * c ^ n = e₀ := fun n ↦ by
    induction n with | zero => simp | succ _ ih => rw [pow_succ, ← mul_assoc, ih, he_c]
  have he_cInv_pow : ∀ n : ℕ, e₀ * cInv ^ n = e₀ := fun n ↦ by
    induction n with | zero => simp | succ _ ih => rw [pow_succ, ← mul_assoc, ih, he_cInv]
  have hc_pow_add_e : ∀ n : ℕ, c ^ n + e₀ = 1 + e₀ := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      calc c ^ (n + 1) + e₀ = (c ^ n + e₀) * c := by rw [pow_succ, add_mul, he_c]
        _ = (1 + e₀) * c := by rw [ih]
        _ = 1 + e₀ := by rw [add_mul, one_mul, he_c, hc_add_e]
  -- Sublemma 1 (Killer Lemma): for any `m ≥ 1`, `¬ ∃ u : K', 1 + u = c ^ m`.
  have hkiller : ∀ {m : ℕ}, 1 ≤ m → ¬ ∃ u : K', 1 + u = c ^ m := by
    intro m hm ⟨u, hu⟩
    let B : K' := c ^ m
    let BInv : K' := cInv ^ m
    have hB_inv : B * BInv = 1 := by
      dsimp only [B, BInv]; rw [← mul_pow, hc_inv, one_pow]
    have he_BInv : e₀ * BInv = e₀ := he_cInv_pow m
    have hB_add_e : B + e₀ = 1 + e₀ := hc_pow_add_e m
    -- Binomial expansion of `B ^ e = (1 + u) ^ e` gives `1 + e₀ * u = 1`.
    have hBe_exp : B ^ e = 1 + e₀ * u +
        ∑ j ∈ Finset.Icc 2 e, ((e.choose j : ℕ) : K') * u ^ j := by
      have h1 : B ^ e = (u + 1) ^ e := by dsimp only [B]; rw [← hu, add_comm]
      rw [h1, add_pow]
      have hsplit : (Finset.range (e + 1)) = insert 0 (insert 1 (Finset.Icc 2 e)) := by
        ext j
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
        pow_one, Nat.choose_one_right]
      rw [add_assoc]
      congr 1
      congr 1
      · rw [mul_comm]
      · refine Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]
    have h1_eu : 1 + e₀ * u = 1 := by
      have hBe_abs : B ^ e + e₀ * u = B ^ e := by
        rw [hBe_exp]
        calc 1 + e₀ * u + (∑ j ∈ Finset.Icc 2 e, ((e.choose j : ℕ) : K') * u ^ j) + e₀ * u
            = 1 + (e₀ * u + e₀ * u) +
                ∑ j ∈ Finset.Icc 2 e, ((e.choose j : ℕ) : K') * u ^ j := by ac_rfl
          _ = 1 + e₀ * u + ∑ j ∈ Finset.Icc 2 e, ((e.choose j : ℕ) : K') * u ^ j := by
                rw [← add_mul, he₀_add]
      have hmul' := congrArg (fun x ↦ x * BInv ^ e) hBe_abs
      simp only [add_mul, ← mul_pow, hB_inv, one_pow] at hmul'
      have he_BInv_e : e₀ * u * BInv ^ e = e₀ * u := by
        have hBi : e₀ * BInv ^ e = e₀ := by
          dsimp only [BInv]; rw [← pow_mul]; exact he_cInv_pow (m * e)
        calc e₀ * u * BInv ^ e = (e₀ * BInv ^ e) * u := by ac_rfl
          _ = e₀ * u := by rw [hBi]
      rw [he_BInv_e] at hmul'
      exact hmul'
    -- From `1 + u + e₀ = 1 + e₀`, adding `(e - 1)` gives `u + e₀ = e₀`.
    have hu_e : u + e₀ = e₀ := by
      have h1 : 1 + u + e₀ = 1 + e₀ := by rw [hu, hB_add_e]
      have h2 := congrArg (fun x ↦ ((e - 1 : ℕ) : K') + x) h1
      have he1 : ((e - 1 : ℕ) : K') + 1 = e₀ := by
        rw [show (1 : K') = ((1 : ℕ) : K') from Nat.cast_one.symm, ← Nat.cast_add]
        congr 1; omega
      calc u + e₀ = u + (e₀ + e₀) := by rw [he₀_add]
        _ = ((e - 1 : ℕ) : K') + 1 + u + e₀ := by rw [he1]; ac_rfl
        _ = ((e - 1 : ℕ) : K') + (1 + u + e₀) := by ac_rfl
        _ = ((e - 1 : ℕ) : K') + (1 + e₀) := h2
        _ = e₀ + e₀ := by rw [← add_assoc, he1]
        _ = e₀ := he₀_add
    have heu_pow : ∀ j : ℕ, 2 ≤ j → u ^ j + e₀ * u = e₀ * u := by
      intro j hj
      induction j with
      | zero => omega
      | succ j ih =>
        by_cases hj1 : j = 1
        · subst hj1
          calc u ^ 2 + e₀ * u = (u + e₀) * u := by rw [sq, add_mul]
            _ = e₀ * u := by rw [hu_e]
        · have hj2 : 2 ≤ j := by omega
          have hstep : e₀ * u ^ 2 + e₀ * u = e₀ * u := by
            calc e₀ * u ^ 2 + e₀ * u = (e₀ * u + e₀) * u := by ring
              _ = (e₀ * u + (e₀ * e₀ + e₀)) * u := by rw [he₀_mul, he₀_add]
              _ = (e₀ * (u + e₀) + e₀) * u := by ring
              _ = e₀ * u := by rw [hu_e, he₀_mul, he₀_add]
          calc u ^ (j + 1) + e₀ * u
              = u ^ (j + 1) + (e₀ * u ^ 2 + e₀ * u) := by rw [hstep]
            _ = (u ^ j + e₀ * u) * u + e₀ * u := by rw [pow_succ, sq]; ring
            _ = e₀ * u ^ 2 + e₀ * u := by rw [ih hj2, sq]; ring
            _ = e₀ * u := hstep
    have h1_uj : ∀ j : ℕ, 2 ≤ j → 1 + u ^ j = 1 := by
      intro j hj
      calc 1 + u ^ j = (1 + e₀ * u) + u ^ j := by rw [h1_eu]
        _ = 1 + (u ^ j + e₀ * u) := by ac_rfl
        _ = 1 + e₀ * u := by rw [heu_pow j hj]
        _ = 1 := h1_eu
    have h1_mul_uj : ∀ (n j : ℕ), 2 ≤ j → 1 + (n : K') * u ^ j = 1 := by
      intro n j hj
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, ih, h1_uj j hj]
    have hBe_one : B ^ e = 1 := by
      rw [hBe_exp, h1_eu]
      have hfold : ∀ s : Finset ℕ, (∀ j ∈ s, 2 ≤ j) →
          1 + ∑ j ∈ s, ((e.choose j : ℕ) : K') * u ^ j = 1 := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, ← add_assoc,
            h1_mul_uj (e.choose a) a (hs a (Finset.mem_insert_self a s))]
          exact ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)
      exact hfold (Finset.Icc 2 e) fun j hj ↦ (Finset.mem_Icc.mp hj).1
    have hc_eq : c ^ (m * e) = c ^ 0 := by
      rw [pow_mul, pow_zero]
      exact hBe_one
    have hme0 := hc_inj hc_eq
    have hme_pos : 0 < m * e := Nat.mul_pos (by omega) (by omega)
    omega
  -- Sublemma 2 (Preorder Shift Lemma): if `t + u = 1` and `t + v = B` (with `B * BInv = 1`,
  -- `e₀ * BInv = e₀`), and `N ≥ max p 2`, then `∃ w, t * B ^ (N - 1) + w = 1`.
  have hshift : ∀ {t u v B BInv : K'} {N : ℕ},
      t + u = 1 → t + v = B → B * BInv = 1 → e₀ * BInv = e₀ →
      max p 2 ≤ N → ∃ w : K', t * B ^ (N - 1) + w = 1 := by
    intro t u v B BInv N htu htv hBinv heBinv hN
    have hN_ge_p : p ≤ N := le_trans (le_max_left _ _) hN
    have hN_ge_2 : 2 ≤ N := le_trans (le_max_right _ _) hN
    -- Expand `1 = (t + u) ^ N = t ^ N + X₁`.
    have h1_split : ∃ X₁ : K', t ^ N + X₁ = 1 := by
      have hexp : (1 : K') = (t + u) ^ N := by rw [htu, one_pow]
      rw [add_pow, Finset.sum_range_succ] at hexp
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one] at hexp
      exact ⟨∑ m ∈ Finset.range N, t ^ m * u ^ (N - m) * (N.choose m : K'),
        by rw [add_comm, ← hexp]⟩
    -- Expand `B ^ N = (t + v) ^ N = t ^ N + v ^ N + X₂`.
    let X₂ : K' := ∑ j ∈ Finset.Ioo 0 N, ((N.choose j : ℕ) : K') * (t ^ (N - j) * v ^ j)
    have hBN_split : B ^ N = t ^ N + v ^ N + X₂ := by
      rw [← htv, add_comm t v, add_pow]
      have hpart : Finset.range (N + 1) = insert 0 (insert N (Finset.Ioo 0 N)) := by
        ext j
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
        omega
      rw [hpart, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
        Nat.sub_self, Nat.choose_self]
      have hcomm : (∑ j ∈ Finset.Ioo 0 N, v ^ j * t ^ (N - j) * (N.choose j : K')) = X₂ := by
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hcomm]; ac_rfl
    have hqX₂_abs : X₂ + (q : K') * X₂ = X₂ := by
      dsimp only [X₂]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := by have := (Finset.mem_Ioo.mp hj).1; omega
      have hjN : j < N := (Finset.mem_Ioo.mp hj).2
      have hch_ge : p ≤ N.choose j := le_trans hN_ge_p (nat_le_choose hj1 hjN)
      have hper : ((N.choose j + N.choose j * q : ℕ) : K') = (N.choose j : K') :=
        hnat_mul_q (N.choose j) (N.choose j) hch_ge
      calc (N.choose j : K') * (t ^ (N - j) * v ^ j) +
            (q : K') * ((N.choose j : K') * (t ^ (N - j) * v ^ j))
          = ((N.choose j + N.choose j * q : ℕ) : K') * (t ^ (N - j) * v ^ j) := by
              push_cast; ring
        _ = (N.choose j : K') * (t ^ (N - j) * v ^ j) := by rw [hper]
    have hqX₂_idem : e₀ * ((q : K') * X₂) = (q : K') * X₂ := by
      dsimp only [X₂]
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := by have := (Finset.mem_Ioo.mp hj).1; omega
      have hjN : j < N := (Finset.mem_Ioo.mp hj).2
      have hch_ge : p ≤ q * N.choose j := by
        calc p ≤ N := hN_ge_p
          _ ≤ N.choose j := nat_le_choose hj1 hjN
          _ = 1 * N.choose j := (one_mul _).symm
          _ ≤ q * N.choose j := Nat.mul_le_mul_right _ hq
      have hqch : ((q * N.choose j : ℕ) : K') = e₀ :=
        hnat_dvd_e₀ (q * N.choose j) hch_ge ⟨N.choose j, rfl⟩
      calc e₀ * ((q : K') * ((N.choose j : K') * (t ^ (N - j) * v ^ j)))
          = e₀ * (((q * N.choose j : ℕ) : K') * (t ^ (N - j) * v ^ j)) := by push_cast; ring
        _ = (e₀ * e₀) * (t ^ (N - j) * v ^ j) := by rw [hqch, mul_assoc]
        _ = e₀ * (t ^ (N - j) * v ^ j) := by rw [he₀_mul]
        _ = ((q * N.choose j : ℕ) : K') * (t ^ (N - j) * v ^ j) := by rw [hqch]
        _ = (q : K') * ((N.choose j : K') * (t ^ (N - j) * v ^ j)) := by push_cast; ring
    have h1_qX₂ : 1 + (q : K') * X₂ = 1 := by
      have hBN_abs : B ^ N + (q : K') * X₂ = B ^ N := by
        rw [hBN_split, add_assoc, hqX₂_abs]
      have hmul' := congrArg (fun x ↦ x * BInv ^ N) hBN_abs
      simp only [add_mul, ← mul_pow, hBinv, one_pow] at hmul'
      have he_BN : e₀ * BInv ^ N = e₀ := by
        clear hmul' hBN_abs hqX₂_idem hqX₂_abs hBN_split h1_split hN_ge_2 hN_ge_p hN
        induction N with
        | zero => simp
        | succ m ih => rw [pow_succ, ← mul_assoc, ih, heBinv]
      have hkeep : (q : K') * X₂ * BInv ^ N = (q : K') * X₂ := by
        calc (q : K') * X₂ * BInv ^ N = (e₀ * ((q : K') * X₂)) * BInv ^ N := by rw [hqX₂_idem]
          _ = (e₀ * BInv ^ N) * ((q : K') * X₂) := by ac_rfl
          _ = e₀ * ((q : K') * X₂) := by rw [he_BN]
          _ = (q : K') * X₂ := hqX₂_idem
      rw [hkeep] at hmul'
      exact hmul'
    -- Expand `t * B ^ (N - 1) = t ^ N + ∑_{1 ≤ j < N} C(N-1, j) * t^(N-j) * v^j`
    -- and compare coefficients against `q * C(N, j)`.
    have htB_le : ∃ R : K', t * B ^ (N - 1) + R = t ^ N + (q : K') * X₂ := by
      have hexp : t * B ^ (N - 1) = t ^ N +
          ∑ j ∈ Finset.Ioo 0 N, (((N - 1).choose j : ℕ) : K') * (t ^ (N - j) * v ^ j) := by
        rw [← htv, add_comm t v, add_pow, Finset.mul_sum]
        have hpart : Finset.range ((N - 1) + 1) = insert 0 (Finset.Ioo 0 N) := by
          ext j
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
          omega
        rw [hpart, Finset.sum_insert (by simp)]
        simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
        congr 1
        · rw [← pow_succ']; congr 1; omega
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjN : j ≤ N - 1 := by have := (Finset.mem_Ioo.mp hj).2; omega
          have hexp_t : t * t ^ (N - 1 - j) = t ^ (N - j) := by
            rw [← pow_succ']; congr 1; omega
          calc t * (v ^ j * t ^ (N - 1 - j) * ((N - 1).choose j : K'))
              = ((N - 1).choose j : K') * ((t * t ^ (N - 1 - j)) * v ^ j) := by ring
            _ = ((N - 1).choose j : K') * (t ^ (N - j) * v ^ j) := by rw [hexp_t]
      let R : K' :=
        ∑ j ∈ Finset.Ioo 0 N, ((q * N.choose j - (N - 1).choose j : ℕ) : K') * (t ^ (N - j) * v ^ j)
      refine ⟨R, ?_⟩
      rw [hexp, add_assoc]
      congr 1
      dsimp only [R, X₂]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := by have := (Finset.mem_Ioo.mp hj).1; omega
      have hle_ch : (N - 1).choose j ≤ q * N.choose j := by
        have h1 : (N - 1).choose j ≤ N.choose j := by
          have hN1 : N = (N - 1) + 1 := by omega
          conv_rhs => rw [hN1]
          cases j with
          | zero => omega
          | succ j' => rw [Nat.choose_succ_succ, Nat.succ_eq_add_one]; omega
        calc (N - 1).choose j ≤ 1 * N.choose j := by simpa using h1
          _ ≤ q * N.choose j := Nat.mul_le_mul_right _ hq
      have hadd_nat : (N - 1).choose j + (q * N.choose j - (N - 1).choose j) = q * N.choose j :=
        Nat.add_sub_of_le hle_ch
      calc (((N - 1).choose j : ℕ) : K') * (t ^ (N - j) * v ^ j) +
            ((q * N.choose j - (N - 1).choose j : ℕ) : K') * (t ^ (N - j) * v ^ j)
          = ((((N - 1).choose j + (q * N.choose j - (N - 1).choose j) : ℕ) : K')) *
              (t ^ (N - j) * v ^ j) := by push_cast; ring
        _ = ((q * N.choose j : ℕ) : K') * (t ^ (N - j) * v ^ j) := by rw [hadd_nat]
        _ = (q : K') * ((N.choose j : K') * (t ^ (N - j) * v ^ j)) := by push_cast; ring
    rcases h1_split with ⟨X₁, hX₁⟩
    rcases htB_le with ⟨R, hR⟩
    refine ⟨R + X₁, ?_⟩
    calc t * B ^ (N - 1) + (R + X₁) = (t * B ^ (N - 1) + R) + X₁ := (add_assoc _ _ _).symm
      _ = (t ^ N + (q : K') * X₂) + X₁ := by rw [hR]
      _ = (t ^ N + X₁) + (q : K') * X₂ := by ac_rfl
      _ = 1 + (q : K') * X₂ := by rw [hX₁]
      _ = 1 := h1_qX₂
  -- Sublemma 3 (Sum Lemma): if `∑ φ, x φ = 1` and `∀ φ, ∃ w, x φ + w = B` (with `e₀ * B = e₀`),
  -- then `∃ W, 1 + W = B ^ (e - 1)`.
  have hsum_lem : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → K') {B : K'},
      (∑ φ : ι, x φ) = 1 → (∀ φ : ι, ∃ w : K', x φ + w = B) → e₀ * B = e₀ →
      ∃ W : K', 1 + W = B ^ (e - 1) := by
    intro ι _ _ x B hsum1 hleB heB
    let Const : Finset (Fin e → ι) := Finset.univ.filter (fun f ↦ ∃ φ : ι, f = fun _ ↦ φ)
    let NonConst : Finset (Fin e → ι) := Finset.univ.filter (fun f ↦ ¬ ∃ φ : ι, f = fun _ ↦ φ)
    have hdisj_CN : Disjoint Const NonConst := by
      rw [Finset.disjoint_left]
      intro f h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion_CN : Const ∪ NonConst = Finset.univ := by
      ext f
      simp only [Const, NonConst, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      exact em _
    let Cross : K' := ∑ f ∈ NonConst, ∏ r : Fin e, x (f r)
    have hconst_sum : (∑ f ∈ Const, ∏ r : Fin e, x (f r)) = ∑ φ : ι, x φ ^ e := by
      refine Finset.sum_nbij (fun f ↦ f ⟨0, by omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro f₁ hf₁ f₂ hf₂ heq
        rcases (Finset.mem_filter.mp hf₁).2 with ⟨φ₁, rfl⟩
        rcases (Finset.mem_filter.mp hf₂).2 with ⟨φ₂, rfl⟩
        have : φ₁ = φ₂ := heq
        subst this; rfl
      · intro φ _
        refine ⟨fun _ ↦ φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨φ, rfl⟩⟩, rfl⟩
      · intro f hf
        rcases (Finset.mem_filter.mp hf).2 with ⟨φ, rfl⟩
        simp [Finset.prod_const]
    have h1_decomp : (∑ φ : ι, x φ ^ e) + Cross = 1 := by
      have hexp : (∑ φ : ι, x φ) ^ e = ∑ f : Fin e → ι, ∏ r : Fin e, x (f r) := by
        have hpow : (∑ φ : ι, x φ) ^ e = ∏ _r : Fin e, ∑ φ : ι, x φ := by
          simp [Finset.prod_const]
        rw [hpow]
        exact Fintype.prod_sum (fun (_ : Fin e) (φ : ι) ↦ x φ)
      rw [hsum1, one_pow] at hexp
      rw [← hconst_sum, ← Finset.sum_union hdisj_CN, hunion_CN]
      exact hexp.symm
    -- Group `NonConst` by histogram `hist f : ι → ℕ`.
    let hist : (Fin e → ι) → (ι → ℕ) := fun f φ ↦ (Finset.univ.filter (fun r ↦ f r = φ)).card
    have hmon_hist : ∀ f : Fin e → ι, (∏ r : Fin e, x (f r)) = ∏ φ : ι, x φ ^ (hist f φ) := by
      intro f
      have hfib := Finset.prod_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Fin e))) (t := (Finset.univ : Finset ι)) (g := f)
        (fun _ _ ↦ Finset.mem_univ _) (fun r ↦ x (f r))
      rw [← hfib]
      refine Finset.prod_congr rfl fun φ _ ↦ ?_
      have hcon : (∏ r ∈ Finset.univ.filter (fun r ↦ f r = φ), x (f r)) =
          ∏ _r ∈ Finset.univ.filter (fun r ↦ f r = φ), x φ :=
        Finset.prod_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2]
      rw [hcon, Finset.prod_const]
    have hCross_fib : Cross = ∑ h ∈ NonConst.image hist,
        ((NonConst.filter (fun f ↦ hist f = h)).card : K') * ∏ φ : ι, x φ ^ (h φ) := by
      dsimp only [Cross]
      rw [← Finset.sum_fiberwise_of_maps_to
        (fun f hf ↦ Finset.mem_image_of_mem hist hf) (fun f ↦ ∏ r : Fin e, x (f r))]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      have hterm : ∀ f ∈ NonConst.filter (fun f ↦ hist f = h),
          (∏ r : Fin e, x (f r)) = ∏ φ : ι, x φ ^ (h φ) := by
        intro f hf
        rw [hmon_hist f, (Finset.mem_filter.mp hf).2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hfib_card_ge_p : ∀ h ∈ NonConst.image hist,
        p ≤ (NonConst.filter (fun f ↦ hist f = h)).card := by
      intro h hh
      rcases Finset.mem_image.mp hh with ⟨f, hf, rfl⟩
      have hnc : ¬ ∃ φ : ι, f = fun _ ↦ φ := (Finset.mem_filter.mp hf).2
      have hge_e := fiber_hist_card_ge he_ge_2 f hnc
      have hsub : (Finset.univ : Finset (Fin e → ι)).filter
          (fun g ↦ ∀ φ : ι, (Finset.univ.filter (fun r ↦ g r = φ)).card =
            (Finset.univ.filter (fun r ↦ f r = φ)).card) ⊆
          NonConst.filter (fun g ↦ hist g = hist f) := by
        intro g hg
        have hgeq : hist g = hist f := funext (Finset.mem_filter.mp hg).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hgeq⟩
        rintro ⟨φ, rfl⟩
        apply hnc
        refine ⟨φ, funext fun r ↦ ?_⟩
        have hcard_f : (Finset.univ.filter (fun r' : Fin e ↦ f r' = φ)).card = e := by
          have := congrFun hgeq φ
          dsimp only [hist] at this
          rw [← this]
          simp
        have hall : Finset.univ.filter (fun r' : Fin e ↦ f r' = φ) = Finset.univ :=
          Finset.eq_univ_of_card _ (by simpa using hcard_f)
        have hmem : r ∈ Finset.univ.filter (fun r' : Fin e ↦ f r' = φ) := by
          rw [hall]; exact Finset.mem_univ r
        exact (Finset.mem_filter.mp hmem).2
      exact le_trans he_ge_p (le_trans hge_e (Finset.card_le_card hsub))
    have hqCross_abs : Cross + (q : K') * Cross = Cross := by
      rw [hCross_fib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      let c := (NonConst.filter (fun f ↦ hist f = h)).card
      have hc_ge : p ≤ c := hfib_card_ge_p h hh
      have hper : ((c + c * q : ℕ) : K') = (c : K') := hnat_mul_q c c hc_ge
      calc (c : K') * (∏ φ : ι, x φ ^ h φ) + (q : K') * ((c : K') * ∏ φ : ι, x φ ^ h φ)
          = ((c + c * q : ℕ) : K') * (∏ φ : ι, x φ ^ h φ) := by push_cast; ring
        _ = (c : K') * (∏ φ : ι, x φ ^ h φ) := by rw [hper]
    have hqCross_idem : e₀ * ((q : K') * Cross) = (q : K') * Cross := by
      rw [hCross_fib, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      let c := (NonConst.filter (fun f ↦ hist f = h)).card
      have hc_ge : p ≤ q * c := by
        calc p ≤ c := hfib_card_ge_p h hh
          _ = 1 * c := (one_mul c).symm
          _ ≤ q * c := Nat.mul_le_mul_right c hq
      have hqc : ((q * c : ℕ) : K') = e₀ := hnat_dvd_e₀ (q * c) hc_ge ⟨c, rfl⟩
      calc e₀ * ((q : K') * ((c : K') * ∏ φ : ι, x φ ^ h φ))
          = e₀ * (((q * c : ℕ) : K') * ∏ φ : ι, x φ ^ h φ) := by push_cast; ring
        _ = (e₀ * e₀) * ∏ φ : ι, x φ ^ h φ := by rw [hqc, mul_assoc]
        _ = e₀ * ∏ φ : ι, x φ ^ h φ := by rw [he₀_mul]
        _ = ((q * c : ℕ) : K') * ∏ φ : ι, x φ ^ h φ := by rw [hqc]
        _ = (q : K') * ((c : K') * ∏ φ : ι, x φ ^ h φ) := by push_cast; ring
    have hBe_qCross : B ^ (e - 1) + (q : K') * Cross = B ^ (e - 1) := by
      have h1_abs : 1 + (q : K') * Cross = 1 := by
        rw [← h1_decomp, add_assoc, hqCross_abs]
      have hmul' := congrArg (fun z ↦ B ^ (e - 1) * z) h1_abs
      simp only [mul_add, mul_one] at hmul'
      have he_Bpow : e₀ * B ^ (e - 1) = e₀ := by
        clear hmul'
        induction (e - 1) with
        | zero => simp
        | succ m ih => rw [pow_succ, ← mul_assoc, ih, heB]
      have hkeep : B ^ (e - 1) * ((q : K') * Cross) = (q : K') * Cross := by
        calc B ^ (e - 1) * ((q : K') * Cross)
            = B ^ (e - 1) * (e₀ * ((q : K') * Cross)) := by rw [hqCross_idem]
          _ = (e₀ * B ^ (e - 1)) * ((q : K') * Cross) := by ac_rfl
          _ = e₀ * ((q : K') * Cross) := by rw [he_Bpow]
          _ = (q : K') * Cross := hqCross_idem
      rw [hkeep] at hmul'
      exact hmul'
    -- From `x φ + w φ = B`, get `x φ * B ^ (e - 1) = x φ ^ e + W_φ`.
    have hphi_pow : ∀ φ : ι, ∃ Wφ : K', x φ ^ e + Wφ = x φ * B ^ (e - 1) := by
      intro φ
      rcases hleB φ with ⟨w, hw⟩
      have hexp : B ^ (e - 1) = (x φ + w) ^ (e - 1) := by rw [hw]
      rw [add_pow, Finset.sum_range_succ] at hexp
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one] at hexp
      refine ⟨x φ * ∑ m ∈ Finset.range (e - 1),
        x φ ^ m * w ^ (e - 1 - m) * ((e - 1).choose m : K'), ?_⟩
      rw [hexp, mul_add, add_comm]
      congr 1
      rw [← pow_succ']; congr 1; omega
    choose Wφ hWφ using hphi_pow
    have hsum_B : (∑ φ : ι, x φ ^ e) + (∑ φ : ι, Wφ φ) = B ^ (e - 1) := by
      rw [← Finset.sum_add_distrib]
      calc ∑ φ : ι, (x φ ^ e + Wφ φ) = ∑ φ : ι, x φ * B ^ (e - 1) :=
            Finset.sum_congr rfl fun φ _ ↦ hWφ φ
        _ = (∑ φ : ι, x φ) * B ^ (e - 1) := (Finset.sum_mul _ _ _).symm
        _ = B ^ (e - 1) := by rw [hsum1, one_mul]
    have hq_split : (q : K') * Cross = Cross + ((q - 1 : ℕ) : K') * Cross := by
      have hq1 : q = 1 + (q - 1) := by omega
      conv_lhs => rw [hq1]
      push_cast; ring
    refine ⟨((q - 1 : ℕ) : K') * Cross + ∑ φ : ι, Wφ φ, ?_⟩
    calc 1 + (((q - 1 : ℕ) : K') * Cross + ∑ φ : ι, Wφ φ)
        = ((∑ φ : ι, x φ ^ e) + Cross) + (((q - 1 : ℕ) : K') * Cross + ∑ φ : ι, Wφ φ) := by
            rw [h1_decomp]
      _ = ((∑ φ : ι, x φ ^ e) + ∑ φ : ι, Wφ φ) + (Cross + ((q - 1 : ℕ) : K') * Cross) := by ac_rfl
      _ = B ^ (e - 1) + (q : K') * Cross := by rw [hsum_B, ← hq_split]
      _ = B ^ (e - 1) := hBe_qCross
  -- Final assembly: unpack the `k`-state WTA `B` for `mulWATA c` and trigger the contradiction!
  rw [isRec_iff] at hmul
  rcases hmul with ⟨Q, hF, hN, B, hB⟩
  let k : ℕ := Fintype.card Q
  have hk_pos : 1 ≤ k := Fintype.card_pos
  let eQ : Q ≃ Fin k := Fintype.equivFin Q
  let M : Matrix Q Q K' := wtaUnaryMatrix B mulU rfl
  let α : Fin k → ℕ → K' := fun r i ↦ ∑ p ∈ B.designated, (M ^ i) p (eQ.symm r)
  let β : Fin k → ℕ → K' := fun r j ↦ B.evalState (eQ.symm r) (mulTree 0 j)
  have hB_fact : ∀ i j : ℕ, (∑ r : Fin k, α r i * β r j) = c ^ (i * j) := by
    intro i j
    have hiter : Nat.iterate (fun t : Tree mulAlphabet.{u} ↦ .node mulU (fun _ ↦ t))
        i (mulTree 0 j) = mulTree i j := by
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply', ih, mulTree_succ]
    rw [← mulWATA_lang.{u} c i j, ← hB, WTA.lang_eq]
    have hsum : (∑ r : Fin k, α r i * β r j) =
        ∑ p ∈ B.designated, ∑ q : Q, (M ^ i) p q * B.evalState q (mulTree 0 j) := by
      rw [Fintype.sum_equiv eQ.symm _ (fun q : Q ↦
        (∑ p ∈ B.designated, (M ^ i) p q) * B.evalState q (mulTree 0 j)) (fun _ ↦ rfl)]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hsum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← hiter]
    exact (wta_evalState_unary_iter B mulU rfl (mulTree 0 j) i p).symm
  let E : ℕ := ∑ s : Fin (k + 1), s.1 * s.1
  let x : (Fin (k + 1) → Fin k) → K' :=
    fun φ ↦ cInv ^ E * ∏ s : Fin (k + 1), (α (φ s) s.1 * β (φ s) s.1)
  have hx_sum : (∑ φ : Fin (k + 1) → Fin k, x φ) = 1 := by
    dsimp only [x]
    rw [← Finset.mul_sum]
    have hexpand : (∑ φ : Fin (k + 1) → Fin k, ∏ s : Fin (k + 1), (α (φ s) s.1 * β (φ s) s.1)) =
        c ^ E := by
      rw [← Fintype.prod_sum (fun (s : Fin (k + 1)) (r : Fin k) ↦ α r s.1 * β r s.1)]
      simp_rw [hB_fact]
      exact Finset.prod_pow_eq_pow_sum Finset.univ (fun s : Fin (k + 1) ↦ s.1 * s.1) c
    rw [hexpand, ← mul_pow, mul_comm cInv c, hc_inv, one_pow]
  let L : ℕ := (k * k).factorial * max p 2
  have hL_pos : 1 ≤ L := Nat.mul_pos (Nat.factorial_pos _) (by omega)
  have hx_le : ∀ φ : Fin (k + 1) → Fin k, ∃ w : K', x φ + w = c ^ L := by
    intro φ
    -- `x φ ≤ 1`:
    have hx_le_1 : ∃ u : K', x φ + u = 1 :=
      ⟨∑ ψ ∈ Finset.univ.erase φ, x ψ, by
        rw [Finset.add_sum_erase _ _ (Finset.mem_univ φ), hx_sum]⟩
    -- By pigeonhole, `∃ s₁ ≠ s₂` with `φ s₁ = φ s₂`, giving `x φ ≤ cInv ^ d` with `1 ≤ d ≤ k^2`.
    have hcard_lt : Fintype.card (Fin k) < Fintype.card (Fin (k + 1)) := by simp
    rcases Fintype.exists_ne_map_eq_of_card_lt φ hcard_lt with ⟨s₁, s₂, hsne, hφeq⟩
    let τ : Equiv.Perm (Fin (k + 1)) := Equiv.swap s₁ s₂
    have hφτ : ∀ s : Fin (k + 1), φ (τ s) = φ s := by
      intro s
      by_cases h1 : s = s₁
      · subst h1; simp [τ, hφeq]
      · by_cases h2 : s = s₂
        · subst h2; simp [τ, hφeq]
        · simp [τ, Equiv.swap_apply_of_ne_of_ne h1 h2]
    let Eτ : ℕ := ∑ s : Fin (k + 1), s.1 * (τ s).1
    have hdiff_eq : (E : ℤ) - (Eτ : ℤ) = ((s₁.1 : ℤ) - (s₂.1 : ℤ)) ^ 2 := by
      dsimp only [E, Eτ]
      push_cast
      rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ s₁)]
      have hs₂_mem : s₂ ∈ Finset.univ.erase s₁ :=
        Finset.mem_erase.mpr ⟨hsne.symm, Finset.mem_univ s₂⟩
      rw [← Finset.add_sum_erase _ _ hs₂_mem]
      have hrest0 : (∑ s ∈ (Finset.univ.erase s₁).erase s₂,
          ((s.1 : ℤ) * s.1 - (s.1 : ℤ) * (τ s).1)) = 0 := by
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        have hne2 : s ≠ s₂ := Finset.ne_of_mem_erase hs
        have hne1 : s ≠ s₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hs)
        simp [τ, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      rw [hrest0, add_zero]
      simp only [τ, Equiv.swap_apply_left, Equiv.swap_apply_right]
      ring
    let d : ℕ := E - Eτ
    have hd_pos : 1 ≤ d := by
      have hneZ : (s₁.1 : ℤ) - (s₂.1 : ℤ) ≠ 0 := by
        intro h; exact hsne (Fin.ext (by omega))
      have hsq : (1 : ℤ) ≤ ((s₁.1 : ℤ) - (s₂.1 : ℤ)) ^ 2 := sq_pos_of_ne_zero hneZ
      dsimp only [d]; omega
    have hd_le : d ≤ k * k := by
      have hbound : ((s₁.1 : ℤ) - (s₂.1 : ℤ)) ^ 2 ≤ (k : ℤ) * (k : ℤ) := by
        have h1 : (s₁.1 : ℤ) - (s₂.1 : ℤ) ≤ (k : ℤ) := by have := s₁.2; omega
        have h2 : -(k : ℤ) ≤ (s₁.1 : ℤ) - (s₂.1 : ℤ) := by have := s₂.2; omega
        nlinarith
      dsimp only [d]; omega
    have hE_eq : Eτ + d = E := by
      dsimp only [d]; omega
    have hx_le_cInvd : ∃ v : K', x φ + v = cInv ^ d := by
      let termSwap : (Fin (k + 1) → Fin k) → K' :=
        fun ψ ↦ cInv ^ E * ∏ s : Fin (k + 1), (α (ψ s) s.1 * β (ψ s) (τ s).1)
      have hts_eq : termSwap φ = x φ := by
        dsimp only [termSwap, x]
        congr 1
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        congr 1
        have hperm : (∏ s : Fin (k + 1), β (φ (τ s)) (τ s).1) =
            ∏ s : Fin (k + 1), β (φ s) s.1 :=
          Equiv.prod_comp τ (fun s ↦ β (φ s) s.1)
        rw [← hperm]
        refine Finset.prod_congr rfl fun s _ ↦ by rw [hφτ s]
      have hts_sum : (∑ ψ : Fin (k + 1) → Fin k, termSwap ψ) = cInv ^ d := by
        dsimp only [termSwap]
        rw [← Finset.mul_sum,
          ← Fintype.prod_sum (fun (s : Fin (k + 1)) (r : Fin k) ↦ α r s.1 * β r (τ s).1)]
        simp_rw [hB_fact, Finset.prod_pow_eq_pow_sum]
        change cInv ^ E * c ^ Eτ = cInv ^ d
        rw [← hE_eq, pow_add]
        calc cInv ^ Eτ * cInv ^ d * c ^ Eτ = (c * cInv) ^ Eτ * cInv ^ d := by
              rw [mul_pow]; ac_rfl
          _ = cInv ^ d := by rw [hc_inv, one_pow, one_mul]
      refine ⟨∑ ψ ∈ Finset.univ.erase φ, termSwap ψ, ?_⟩
      rw [← hts_eq, Finset.add_sum_erase _ _ (Finset.mem_univ φ), hts_sum]
    -- Apply Preorder Shift Lemma with `B = cInv ^ d` and `N = L / d + 1 ≥ max p 2`.
    have hd_dvd_L : d ∣ L := dvd_mul_of_dvd_left (Nat.dvd_factorial hd_pos hd_le) (max p 2)
    let N : ℕ := L / d + 1
    have hN_ge : max p 2 ≤ N := by
      have h1 : 1 ≤ (k * k).factorial / d := by
        have hdvd := Nat.dvd_factorial hd_pos hd_le
        have hmul_eq := Nat.div_mul_cancel hdvd
        by_contra h0
        have hq0 : (k * k).factorial / d = 0 := Nat.eq_zero_of_not_pos (by omega)
        rw [hq0, zero_mul] at hmul_eq
        have hpos := Nat.factorial_pos (k * k)
        omega
      have h2 : max p 2 ≤ L / d := by
        dsimp only [L]
        rw [Nat.mul_div_right_comm (Nat.dvd_factorial hd_pos hd_le)]
        calc max p 2 = 1 * max p 2 := (one_mul _).symm
          _ ≤ ((k * k).factorial / d) * max p 2 := Nat.mul_le_mul_right _ h1
      dsimp only [N]; omega
    rcases hx_le_1 with ⟨u, hu⟩
    rcases hx_le_cInvd with ⟨v, hv⟩
    have hBinv : cInv ^ d * c ^ d = 1 := by
      rw [← mul_pow, mul_comm cInv c, hc_inv, one_pow]
    rcases hshift hu hv hBinv (he_cpow d) hN_ge with ⟨w, hw⟩
    have hmul_d : d * (N - 1) = L := by
      have : N - 1 = L / d := by dsimp only [N]; omega
      rw [this, mul_comm]
      exact Nat.div_mul_cancel hd_dvd_L
    refine ⟨w * c ^ L, ?_⟩
    have hmul_cL := congrArg (fun z ↦ z * c ^ L) hw
    simp only [add_mul, one_mul] at hmul_cL
    have hlhs : x φ * (cInv ^ d) ^ (N - 1) * c ^ L = x φ := by
      rw [← pow_mul, hmul_d, mul_assoc, ← mul_pow, mul_comm cInv c, hc_inv, one_pow, mul_one]
    rw [hlhs] at hmul_cL
    exact hmul_cL
  rcases hsum_lem x hx_sum hx_le (he_cpow L) with ⟨W, hW⟩
  have hLe_pos : 1 ≤ L * (e - 1) := Nat.mul_pos hL_pos (by omega)
  rw [← pow_mul] at hW
  exact hkiller hLe_pos ⟨W, hW⟩

/-! ### Theorem 4.1 (`thm:eq-iff-loc-fin`) and Corollary 6.4 -/

/-- Theorem 4.1 (`thm:eq-iff-loc-fin`): `Rec(K) = Rec_alt(K)` if and only if `K` is locally
finite. -/
theorem rec_eq_recAlt_iff_isLocallyFinite (K : Type v) [CommSemiring K] :
    Rec.{u, v} K = RecAlt.{u, v} K ↔ IsLocallyFinite K := by
  constructor
  · intro heq
    by_contra hnotLF
    have hRecAlt_to_Rec : ∀ (S : RankedAlphabet.{u}) (L : Tree S → K),
        IsRecAlt S L → IsRec S L := by
      intro S L hL
      have hmem : (⟨S, L⟩ : WeightedTreeLang.{u, v} K) ∈ RecAlt.{u, v} K :=
        (mem_recAlt_iff).mpr hL
      rw [← heq, mem_rec_iff] at hmem
      exact hmem
    -- Case 1: `Nat.cast : ℕ → K` is injective.
    by_cases hnat : Function.Injective (Nat.cast : ℕ → K)
    · have hrec : IsRec monadicAlphabet.{u} (sqWATA.{u} (2 : K)).lang :=
        hRecAlt_to_Rec monadicAlphabet.{u} _ (sqWATA.{u} (2 : K)).isRecAlt_lang
      exact not_rec_sqWATA_two_of_natCast_injective hnat hrec
    · -- Case 2: `Nat.cast : ℕ → K` is not injective.
      have hex_pq : ∃ p q : ℕ, 1 ≤ p ∧ 1 ≤ q ∧ ((p + q : ℕ) : K) = (p : K) := by
        have hnot := hnat
        unfold Function.Injective at hnot
        push Not at hnot
        rcases hnot with ⟨i, j, hij, hne⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · refine ⟨i + 1, j - i, by omega, by omega, ?_⟩
          have h1 : (i + 1) + (j - i) = j + 1 := by omega
          rw [h1, Nat.cast_succ, Nat.cast_succ, hij]
        · refine ⟨j + 1, i - j, by omega, by omega, ?_⟩
          have h1 : (j + 1) + (i - j) = i + 1 := by omega
          rw [h1, Nat.cast_succ, Nat.cast_succ, hij]
      rcases hex_pq with ⟨p, q, hp, hq, hpq⟩
      have hnat_per_K : ∀ m : ℕ, p ≤ m → ((m + q : ℕ) : K) = (m : K) := by
        intro m hm
        have hdecomp : m = p + (m - p) := (Nat.add_sub_of_le hm).symm
        rw [hdecomp, Nat.add_right_comm, Nat.cast_add, hpq, ← Nat.cast_add]
      rcases exists_pow_injective_of_not_isLocallyFinite hnotLF with ⟨a, ha_inj⟩
      -- Pass to `K' := LocPow K a`.
      let K' := LocPow K a
      let ι : K →+* K' := locHom a
      have hnat_per : ∀ m : ℕ, p ≤ m → ((m + q : ℕ) : K') = (m : K') := by
        intro m hm
        have h := congrArg ι (hnat_per_K m hm)
        simpa using h
      let e : ℕ := (p + 1) * q
      let e₀' : K' := (e : K')
      have he_ge_p : p ≤ e := by
        calc p ≤ p + 1 := Nat.le_succ p
          _ = (p + 1) * 1 := (mul_one _).symm
          _ ≤ (p + 1) * q := Nat.mul_le_mul_left _ hq
      have hnat_mul_q : ∀ m t : ℕ, p ≤ m → ((m + t * q : ℕ) : K') = (m : K') := by
        intro m t hm
        induction t with
        | zero => simp
        | succ t ih =>
          have h1 : m + (t + 1) * q = (m + t * q) + q := by rw [Nat.add_mul, one_mul, Nat.add_assoc]
          rw [h1, hnat_per (m + t * q) (by omega), ih]
      have hnat_dvd_e₀ : ∀ m : ℕ, p ≤ m → q ∣ m → (m : K') = e₀' := by
        intro m hm hdiv
        rcases hdiv with ⟨t, rfl⟩
        have h1 := hnat_mul_q (q * t) (p + 1) hm
        have h2 := hnat_mul_q e t he_ge_p
        have heq : q * t + (p + 1) * q = e + t * q := by dsimp only [e]; ring
        rw [heq] at h1
        exact h1.symm.trans h2
      have he₀_add : e₀' + e₀' = e₀' := by
        have h1 : ((e + e : ℕ) : K') = e₀' :=
          hnat_dvd_e₀ (e + e) (by omega) ⟨2 * (p + 1), by dsimp only [e]; ring⟩
        simpa [e₀', Nat.cast_add] using h1
      have he₀_mul : e₀' * e₀' = e₀' := by
        have h1 : ((e * e : ℕ) : K') = e₀' :=
          hnat_dvd_e₀ (e * e) (by
            calc p ≤ e := he_ge_p
              _ = e * 1 := (mul_one e).symm
              _ ≤ e * e := Nat.mul_le_mul_left e (by
                  calc 1 ≤ p + 1 := by omega
                    _ = (p + 1) * 1 := (mul_one _).symm
                    _ ≤ e := Nat.mul_le_mul_left _ hq))
            ⟨e * (p + 1), by dsimp only [e]; ring⟩
        simpa [e₀', Nat.cast_mul] using h1
      -- Helper: push any `sqWATA (a^m)` or `mulWATA (a^m)` along any hom `φ : K' →+* R`.
      have hpush_sq : ∀ {R : Type v} [CommSemiring R] (φ : K' →+* R) (m : ℕ),
          IsRec monadicAlphabet.{u} (sqWATA.{u} (φ (ι (a ^ m)))).lang := by
        intro R _ φ m
        have hrecK : IsRec monadicAlphabet.{u} (sqWATA.{u} (a ^ m)).lang :=
          hRecAlt_to_Rec monadicAlphabet.{u} _ (sqWATA.{u} (a ^ m)).isRecAlt_lang
        have hrecR := rec_closed_ringHom (φ.comp ι) hrecK
        have heq_lang : (φ.comp ι) ∘ (sqWATA.{u} (a ^ m)).lang =
            (sqWATA.{u} (φ (ι (a ^ m)))).lang := by
          funext t
          rcases monadicTree_bijective.2 t with ⟨n, rfl⟩
          simp [sqWATA_lang]
        rwa [heq_lang] at hrecR
      have hpush_mul : ∀ {R : Type v} [CommSemiring R] (φ : K' →+* R) (m : ℕ),
          IsRec mulAlphabet.{u} (mulWATA.{u} (φ (ι (a ^ m)))).lang := by
        intro R _ φ m
        have hrecK : IsRec mulAlphabet.{u} (mulWATA.{u} (a ^ m)).lang :=
          hRecAlt_to_Rec mulAlphabet.{u} _ (mulWATA.{u} (a ^ m)).isRecAlt_lang
        have hrecR := rec_closed_ringHom (φ.comp ι) hrecK
        rwa [ringHom_comp_mulWATA_lang (φ.comp ι) (a ^ m)] at hrecR
      -- Step 2A: apply `not_pow_inj_of_idempotent_rec` on `IdemSub e₀'` to get `d ≥ 1`
      -- with `e₀' * (ι a) ^ d = e₀'`.
      let _ : CommSemiring (IdemSub e₀') := instCommSemiringIdemSub he₀_mul
      let π : K' →+* IdemSub e₀' := idemProj he₀_mul
      have hnot_inj_I : ¬ Function.Injective (fun n : ℕ ↦ (π (ι a)) ^ n) :=
        not_pow_inj_of_idempotent_rec (idemSub_add_self he₀_add he₀_mul)
          (by simpa using hpush_sq π 1) (by simpa using hpush_mul π 1)
      have hex_d : ∃ d : ℕ, 1 ≤ d ∧ e₀' * (ι a) ^ d = e₀' := by
        unfold Function.Injective at hnot_inj_I
        push Not at hnot_inj_I
        rcases hnot_inj_I with ⟨i₁, j₁, hij, hne⟩
        have hlt : ∃ r s : ℕ, r < s ∧ e₀' * (ι a) ^ r = e₀' * (ι a) ^ s := by
          have hv := congrArg IdemSub.val hij
          have hpow_val : ∀ n : ℕ, ((π (ι a)) ^ n).val = e₀' * (ι a) ^ n := by
            intro n; rw [← map_pow]; exact idemProj_val he₀_mul _
          rw [hpow_val i₁, hpow_val j₁] at hv
          rcases lt_or_gt_of_ne hne with h | h
          · exact ⟨i₁, j₁, h, hv⟩
          · exact ⟨j₁, i₁, h, hv.symm⟩
        rcases hlt with ⟨r, s, hrs, hmul_eq⟩
        refine ⟨s - r, by omega, ?_⟩
        have hs_eq : s = r + (s - r) := by omega
        have hcancel := congrArg (fun z ↦ z * (locInv a) ^ r) hmul_eq
        rw [hs_eq, pow_add] at hcancel
        have hleft : e₀' * (ι a) ^ r * (locInv a) ^ r = e₀' := by
          rw [mul_assoc, ← mul_pow, locHom_mul_locInv, one_pow, mul_one]
        have hright : e₀' * ((ι a) ^ r * (ι a) ^ (s - r)) * (locInv a) ^ r =
            e₀' * (ι a) ^ (s - r) := by
          calc e₀' * ((ι a) ^ r * (ι a) ^ (s - r)) * (locInv a) ^ r
              = e₀' * (ι a) ^ (s - r) * ((ι a) ^ r * (locInv a) ^ r) := by ac_rfl
            _ = e₀' * (ι a) ^ (s - r) := by rw [← mul_pow, locHom_mul_locInv, one_pow, mul_one]
        rw [hleft, hright] at hcancel
        exact hcancel.symm
      rcases hex_d with ⟨d, hd_pos, he_b⟩
      let b : K' := (ι a) ^ d
      let bInv : K' := (locInv a) ^ d
      have hb_inv : b * bInv = 1 := by
        dsimp only [b, bInv]; rw [← mul_pow, locHom_mul_locInv, one_pow]
      have he_bInv : e₀' * bInv = e₀' := by
        calc e₀' * bInv = (e₀' * b) * bInv := by rw [he_b]
          _ = e₀' * (b * bInv) := mul_assoc _ _ _
          _ = e₀' := by rw [hb_inv, mul_one]
      -- Step 2B: pass to `S' := IdemSub (1 + e₀')` and subsemiring
      -- `S₁ = { x ∈ S' | e₀_S * x + e₀_S = e₀_S }`.
      have h1e_mul : (1 + e₀') * (1 + e₀') = 1 + e₀' := by
        calc (1 + e₀') * (1 + e₀') = 1 + (e₀' + e₀' + e₀' * e₀') := by ring
          _ = 1 + e₀' := by rw [he₀_mul, he₀_add, he₀_add]
      let _ : CommSemiring (IdemSub (1 + e₀')) := instCommSemiringIdemSub h1e_mul
      let τ : K' →+* IdemSub (1 + e₀') := idemProj h1e_mul
      let e₀S : IdemSub (1 + e₀') := τ e₀'
      let b' : IdemSub (1 + e₀') := τ b
      have he₀S_val : e₀S.val = e₀' := by
        rw [show e₀S.val = (1 + e₀') * e₀' from idemProj_val h1e_mul e₀',
          add_mul, one_mul, he₀_mul, he₀_add]
      have he₀S_add : e₀S + e₀S = e₀S := IdemSub.ext (by
        rw [idemSub_add_val h1e_mul, he₀S_val, he₀_add])
      have he₀S_mul : e₀S * e₀S = e₀S := IdemSub.ext (by
        rw [idemSub_mul_val h1e_mul, he₀S_val, he₀_mul])
      have he₀S_b' : e₀S * b' = e₀S := by
        rw [← map_mul, he_b]
      have hx_add_e₀S : ∀ x : IdemSub (1 + e₀'), x + e₀S * x = x := by
        intro x
        apply IdemSub.ext
        rw [idemSub_add_val h1e_mul, idemSub_mul_val h1e_mul, he₀S_val]
        calc x.val + e₀' * x.val = (1 + e₀') * x.val := by rw [add_mul, one_mul]
          _ = x.val := x.mul_eq
      let S₁ : Subsemiring (IdemSub (1 + e₀')) :=
        { carrier := { x | e₀S * x + e₀S = e₀S }
          zero_mem' := by simp
          one_mem' := by simpa using he₀S_add
          add_mem' := fun {x y} hx hy ↦ by
            change e₀S * (x + y) + e₀S = e₀S
            calc e₀S * (x + y) + e₀S = (e₀S * x + e₀S) + (e₀S * y + e₀S) := by
                  rw [mul_add]; calc e₀S * x + e₀S * y + e₀S =
                      e₀S * x + e₀S * y + (e₀S + e₀S) := by rw [he₀S_add]
                    _ = _ := by ac_rfl
              _ = e₀S + e₀S := by rw [hx, hy]
              _ = e₀S := he₀S_add
          mul_mem' := fun {x y} hx hy ↦ by
            change e₀S * (x * y) + e₀S = e₀S
            have h1 : e₀S * (x * y) + e₀S * x = e₀S * x := by
              calc e₀S * (x * y) + e₀S * x = (e₀S * x) * (e₀S * y + e₀S) := by
                    rw [mul_add]; congr 1
                    · calc e₀S * (x * y) = (e₀S * e₀S) * (x * y) := by rw [he₀S_mul]
                        _ = (e₀S * x) * (e₀S * y) := by ac_rfl
                    · calc e₀S * x = (e₀S * e₀S) * x := by rw [he₀S_mul]
                        _ = (e₀S * x) * e₀S := by ac_rfl
                _ = (e₀S * x) * e₀S := by rw [hy]
                _ = e₀S * x := by
                    calc (e₀S * x) * e₀S = (e₀S * e₀S) * x := by ac_rfl
                      _ = e₀S * x := by rw [he₀S_mul]
            calc e₀S * (x * y) + e₀S = e₀S * (x * y) + (e₀S * x + e₀S) := by rw [hx]
              _ = (e₀S * (x * y) + e₀S * x) + e₀S := (add_assoc _ _ _).symm
              _ = e₀S * x + e₀S := by rw [h1]
              _ = e₀S := hx }
      have hb'_mem : b' ∈ S₁ := by change e₀S * b' + e₀S = e₀S; rw [he₀S_b', he₀S_add]
      have he₀S_mem : e₀S ∈ S₁ := by change e₀S * e₀S + e₀S = e₀S; rw [he₀S_mul, he₀S_add]
      -- From the `k`-state WTA for `mulWATA (a ^ d)` over `S'`, get Vandermonde = 0 in `Groth S₁`.
      have hrec_S' : IsRec mulAlphabet.{u} (mulWATA.{u} b').lang := by
        simpa [b', b, map_pow] using hpush_mul τ d
      rw [isRec_iff] at hrec_S'
      rcases hrec_S' with ⟨Q₂, hF₂, hN₂, B₂, hB₂⟩
      let k₂ : ℕ := Fintype.card Q₂
      have hk₂ : 1 ≤ k₂ := Fintype.card_pos
      have hdet_S' :=
        wta_mul_hankel_det B₂ (fun i : Fin (k₂ + 1) ↦ i.1) (fun j : Fin (k₂ + 1) ↦ j.1)
      simp only [hB₂, mulWATA_lang] at hdet_S'
      let b₁ : S₁ := ⟨b', hb'_mem⟩
      have hdet_S₁ :
          (∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (k₂ + 1)))).filter
              (fun σ ↦ Equiv.Perm.sign σ = 1), ∏ i : Fin (k₂ + 1), b₁ ^ (i.1 * (σ i).1)) =
          (∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (k₂ + 1)))).filter
              (fun σ ↦ Equiv.Perm.sign σ = -1), ∏ i : Fin (k₂ + 1), b₁ ^ (i.1 * (σ i).1)) := by
        apply Subtype.ext
        simpa [b₁] using hdet_S'
      let β : Groth S₁ := grothHom S₁ b₁
      have hvan_zero : (Matrix.vandermonde (fun i : Fin (k₂ + 1) ↦ β ^ i.1)).det = 0 := by
        rw [← Matrix.det_transpose, Matrix.det_apply]
        let Spos : Finset (Equiv.Perm (Fin (k₂ + 1))) :=
          Finset.univ.filter (fun σ ↦ Equiv.Perm.sign σ = 1)
        let Sneg : Finset (Equiv.Perm (Fin (k₂ + 1))) :=
          Finset.univ.filter (fun σ ↦ Equiv.Perm.sign σ = -1)
        have hdisj : Disjoint Spos Sneg := by
          rw [Finset.disjoint_left]
          intro σ h1 h2
          have e1 := (Finset.mem_filter.mp h1).2
          have e2 := (Finset.mem_filter.mp h2).2
          exact absurd (congrArg Units.val (e1.symm.trans e2)) (by decide)
        have hunion : Spos ∪ Sneg = Finset.univ := by
          ext σ
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
            Spos, Sneg]
          exact Int.units_eq_one_or (Equiv.Perm.sign σ)
        rw [← hunion, Finset.sum_union hdisj]
        have hpos : (∑ σ ∈ Spos, Equiv.Perm.sign σ •
            ∏ i : Fin (k₂ + 1),
              (Matrix.vandermonde (fun r : Fin (k₂ + 1) ↦ β ^ r.1)).transpose (σ i) i) =
            ∑ σ ∈ Spos, ∏ i : Fin (k₂ + 1), β ^ (i.1 * (σ i).1) := by
          refine Finset.sum_congr rfl fun σ hσ ↦ ?_
          rw [(Finset.mem_filter.mp hσ).2, one_smul]
          refine Finset.prod_congr rfl fun i _ ↦ by simp [Matrix.vandermonde, ← pow_mul]
        have hneg : (∑ σ ∈ Sneg, Equiv.Perm.sign σ •
            ∏ i : Fin (k₂ + 1),
              (Matrix.vandermonde (fun r : Fin (k₂ + 1) ↦ β ^ r.1)).transpose (σ i) i) =
            - ∑ σ ∈ Sneg, ∏ i : Fin (k₂ + 1), β ^ (i.1 * (σ i).1) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun σ hσ ↦ ?_
          rw [(Finset.mem_filter.mp hσ).2, Units.neg_smul, one_smul]
          congr 1
          refine Finset.prod_congr rfl fun i _ ↦ by simp [Matrix.vandermonde, ← pow_mul]
        rw [hpos, hneg, ← sub_eq_add_neg, sub_eq_zero]
        have hg := congrArg (grothHom S₁) hdet_S₁
        simpa [β] using hg
      have hq0_groth : ((q : ℕ) : Groth S₁) = 0 := by
        have hq_S₁ : ((q : ℕ) : S₁) = ⟨e₀S, he₀S_mem⟩ := by
          apply Subtype.ext
          apply IdemSub.ext
          change ((q : ℕ) : IdemSub (1 + e₀')).val = e₀S.val
          rw [idemSub_natCast_val h1e_mul q, he₀S_val, add_mul, one_mul]
          have hqe : e₀' * (q : K') = e₀' := by
            have h1 : ((e * q : ℕ) : K') = e₀' :=
              hnat_dvd_e₀ (e * q) (by
                calc p ≤ e := he_ge_p
                  _ = e * 1 := (mul_one e).symm
                  _ ≤ e * q := Nat.mul_le_mul_left e hq)
                ⟨e, by ring⟩
            simpa [e₀', Nat.cast_mul] using h1
          rw [hqe, add_comm]
          have h1 : ((e + 1 * q : ℕ) : K') = e₀' := hnat_mul_q e 1 he_ge_p
          simpa [e₀', Nat.cast_add] using h1
        have hgroth_e₀ : grothHom S₁ ⟨e₀S, he₀S_mem⟩ = 0 := by
          rw [show (0 : Groth S₁) = grothHom S₁ 0 from (map_zero _).symm]
          apply groth_eq_iff.mpr
          refine ⟨1, ?_⟩
          apply Subtype.ext
          change e₀S + 0 + 1 = 0 + 0 + 1
          have h1 := hx_add_e₀S 1
          rw [mul_one] at h1
          simpa [add_comm] using h1
        rw [← map_natCast (grothHom S₁), hq_S₁, hgroth_e₀]
      rcases exists_pow_eq_of_vandermonde_zero hq hk₂ hq0_groth β hvan_zero with
        ⟨r₁, s₁, hrs₁, hβ_eq⟩
      rw [← map_pow, ← map_pow] at hβ_eq
      rcases groth_eq_iff.mp hβ_eq with ⟨z, hz⟩
      have hz_S' : b' ^ r₁ + z.1 = b' ^ s₁ + z.1 := by
        have h := congrArg Subtype.val hz
        simpa [add_zero] using h
      -- Absorb `z` using `(e - 1) • z + e₀S`: `b' ^ r₁ = b' ^ s₁` in `S'`.
      have he_z : ((e : ℕ) : IdemSub (1 + e₀')) * z.1 = e₀S * z.1 := by
        have h1 : ((e : ℕ) : IdemSub (1 + e₀')) = e₀S := IdemSub.ext (by
          rw [idemSub_natCast_val h1e_mul e, he₀S_val, add_mul, one_mul, he₀_mul, he₀_add])
        rw [h1]
      have hb'_add_e₀S : ∀ n : ℕ, b' ^ n + e₀S = b' ^ n := fun n ↦ by
        have he_bn : e₀S * b' ^ n = e₀S := by
          induction n with | zero => simp | succ _ ih => rw [pow_succ, ← mul_assoc, ih, he₀S_b']
        calc b' ^ n + e₀S = b' ^ n + e₀S * b' ^ n := by rw [he_bn]
          _ = b' ^ n := hx_add_e₀S (b' ^ n)
      have hb'_eq : b' ^ r₁ = b' ^ s₁ := by
        have h1 := congrArg (fun w ↦ w + ((e - 1 : ℕ) : IdemSub (1 + e₀')) * z.1 + e₀S) hz_S'
        have hz_abs : z.1 + ((e - 1 : ℕ) : IdemSub (1 + e₀')) * z.1 + e₀S = e₀S := by
          have he1 : 1 + ((e - 1 : ℕ) : IdemSub (1 + e₀')) = (e : IdemSub (1 + e₀')) := by
            rw [show (1 : IdemSub (1 + e₀')) = ((1 : ℕ) : IdemSub (1 + e₀')) from Nat.cast_one.symm,
              ← Nat.cast_add]
            congr 1; omega
          calc z.1 + ((e - 1 : ℕ) : IdemSub (1 + e₀')) * z.1 + e₀S
              = (1 + ((e - 1 : ℕ) : IdemSub (1 + e₀'))) * z.1 + e₀S := by ring
            _ = (e : IdemSub (1 + e₀')) * z.1 + e₀S := by rw [he1]
            _ = e₀S * z.1 + e₀S := by rw [he_z]
            _ = e₀S := z.2
        calc b' ^ r₁ = b' ^ r₁ + e₀S := (hb'_add_e₀S r₁).symm
          _ = b' ^ r₁ + (z.1 + ((e - 1 : ℕ) : IdemSub (1 + e₀')) * z.1 + e₀S) := by rw [hz_abs]
          _ = b' ^ r₁ + z.1 + ((e - 1 : ℕ) : IdemSub (1 + e₀')) * z.1 + e₀S := by ac_rfl
          _ = b' ^ s₁ + z.1 + ((e - 1 : ℕ) : IdemSub (1 + e₀')) * z.1 + e₀S := h1
          _ = b' ^ s₁ + (z.1 + ((e - 1 : ℕ) : IdemSub (1 + e₀')) * z.1 + e₀S) := by ac_rfl
          _ = b' ^ s₁ + e₀S := by rw [hz_abs]
          _ = b' ^ s₁ := hb'_add_e₀S s₁
      -- Extract `c := b ^ (s₁ - r₁)` with `e₀' * c = e₀'` and `c + e₀' = 1 + e₀'`.
      have hval_b' : ∀ n : ℕ, (b' ^ n).val = b ^ n + e₀' := by
        intro n
        rw [← map_pow, idemProj_val h1e_mul, add_mul, one_mul]
        congr 1
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, ← mul_assoc, ih, he_b]
      have hbr_eq : b ^ r₁ + e₀' = b ^ s₁ + e₀' := by
        have h := congrArg IdemSub.val hb'_eq
        rwa [hval_b' r₁, hval_b' s₁] at h
      let m : ℕ := s₁ - r₁
      have hm_pos : 1 ≤ m := by dsimp only [m]; omega
      let c : K' := b ^ m
      let cInv : K' := bInv ^ m
      have hc_inv : c * cInv = 1 := by
        dsimp only [c, cInv]; rw [← mul_pow, hb_inv, one_pow]
      have he_c : e₀' * c = e₀' := by
        dsimp only [c]
        induction m with | zero => simp | succ _ ih => rw [pow_succ, ← mul_assoc, ih, he_b]
      have hc_add_e : c + e₀' = 1 + e₀' := by
        have hmul' := congrArg (fun w ↦ w * bInv ^ r₁) hbr_eq
        simp only [add_mul] at hmul'
        have he_bInv_r : e₀' * bInv ^ r₁ = e₀' := by
          have hall : ∀ n : ℕ, e₀' * bInv ^ n = e₀' := fun n ↦ by
            induction n with | zero => simp | succ _ ih => rw [pow_succ, ← mul_assoc, ih, he_bInv]
          exact hall r₁
        have hs_eq : s₁ = r₁ + m := by dsimp only [m]; omega
        rw [hs_eq, pow_add] at hmul'
        have hl : b ^ r₁ * bInv ^ r₁ = 1 := by rw [← mul_pow, hb_inv, one_pow]
        have hr : b ^ r₁ * b ^ m * bInv ^ r₁ = c := by
          calc b ^ r₁ * b ^ m * bInv ^ r₁ = (b ^ r₁ * bInv ^ r₁) * c := by dsimp only [c]; ac_rfl
            _ = c := by rw [hl, one_mul]
        rw [hl, hr, he_bInv_r] at hmul'
        exact hmul'.symm
      have hc_inj : Function.Injective (fun n : ℕ ↦ c ^ n) := by
        intro n₁ n₂ heqn
        have h1 : (ι a) ^ (d * m * n₁) = (ι a) ^ (d * m * n₂) := by
          simpa [c, b, ← pow_mul] using heqn
        have h2 := locHom_pow_injective ha_inj h1
        have hdm_pos : 0 < d * m := Nat.mul_pos (by omega) (by omega)
        exact Nat.eq_of_mul_eq_mul_left hdm_pos h2
      have hrec_c : IsRec mulAlphabet.{u} (mulWATA.{u} c).lang := by
        have hc_eq : c = ι (a ^ (d * m)) := by
          dsimp only [c, b]; rw [← pow_mul, map_pow]
        rw [hc_eq]
        simpa using hpush_mul (RingHom.id K') (d * m)
      exact step2C_contradiction hp hq hnat_per hc_inv he_c hc_add_e hc_inj hrec_c
  · intro hLF
    refine Set.Subset.antisymm (rec_subset_recAlt K) fun L hL ↦ ?_
    rw [mem_recAlt_iff] at hL
    rw [mem_rec_iff]
    exact locallyFinite_recAlt_subset_rec hLF hL

/-- Corollary 6.4 (Grabolle 2023, Theorem 7.1): `HOM ; Rec(K) = Rec(K)` if and only if `K` is
locally finite. -/
theorem invHomImage_rec_eq_rec_iff_isLocallyFinite (K : Type v) [CommSemiring K] :
    invHomImage.{u, v} (Rec.{u, v} K) = Rec.{u, v} K ↔ IsLocallyFinite K := by
  rw [← recAlt_eq_invHomImage_rec K, eq_comm, rec_eq_recAlt_iff_isLocallyFinite K]

end Papers.arxiv_2608_24262
