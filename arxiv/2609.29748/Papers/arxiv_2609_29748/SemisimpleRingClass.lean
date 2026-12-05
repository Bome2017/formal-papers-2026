module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanna De Lauri, Dan Fretwell, Jack Ye,
   "On smooth elements in arithmetic semigroups", arXiv:2609.29748,
   https://arxiv.org/abs/2609.29748. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29748.Defs
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin

import Mathlib.RingTheory.LittleWedderburn

/-!
# Wedderburn–Artin Classification of Finite Semisimple Associative Rings

This module formalizes the arithmetic semigroup carrier for Section 5, Example 2 (`sec:app`) of
Giovanna De Lauri, Dan Fretwell, and Jack Ye, *"On smooth elements in arithmetic semigroups"*
(`arXiv:2609.29748`), under standard Lean axioms.

## Main declarations

- `SimpleFiniteRingIndex`, `FiniteSemisimpleRingClass`, `simpleField`, `SimpleMatrixRing`,
  `FiniteSemisimpleRingClass.RingRep`: isomorphism-class carrier for finite semisimple associative
  rings and canonical matrix-ring direct products $M_m(\mathbb{F}_{p^r})$
- `exists_finiteSemisimpleRingClass_ringEquiv`,
  `FiniteSemisimpleRingClass.nonempty_ringEquiv_ringRep_iff`,
  `FiniteSemisimpleRingClass.existsUnique_finiteSemisimpleRingClass_ringEquiv`: existence and
  uniqueness via Wedderburn–Artin and Wedderburn's little theorem
- `simpleRingPrime`, `FiniteSemisimpleRingClass.card`, `semisimpleRingArithmeticSemigroup`,
  `semisimpleRingArithmeticSemigroup_not_additively_graded`: $G_{\mathrm{sar}}$ structure

## Source correspondence

Corresponds to `arXiv:2609.29748` (Section 5, Example 2):
- Semigroup $G_{\mathrm{sar}}$ and prime generators $P_{\mathrm{sar}}$: `FiniteSemisimpleRingClass`,
  `FiniteSemisimpleRingClass.existsUnique_finiteSemisimpleRingClass_ringEquiv`,
  `simpleRingPrime`, `semisimpleRingArithmeticSemigroup`,
  `semisimpleRingArithmeticSemigroup_not_additively_graded`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_29748

/-! ### Wedderburn–Artin Classification of Finite Semisimple Rings -/

section WedderburnArtinFinite

/-- Index `(m, p, r)` parametrizing isomorphism classes of finite simple rings
$M_m(\mathbb{F}_{p^r})$ with matrix size `m : ℕ+`, prime `p : Nat.Primes`, and degree `r : ℕ+`. -/
abbrev SimpleFiniteRingIndex := (_m : ℕ+) × (_p : Nat.Primes) × ℕ+

/-- Isomorphism classes of finite semisimple associative rings, represented by the finitely
supported multiplicity vector of simple matrix factors $M_m(\mathbb{F}_{p^r})$ in the
Wedderburn–Artin decomposition. -/
@[expose] def FiniteSemisimpleRingClass : Type := (_m : ℕ+) × (_p : Nat.Primes) × ℕ+ →₀ ℕ

/-- View a `FiniteSemisimpleRingClass` as a finitely supported multiplicity function. -/
@[expose] def FiniteSemisimpleRingClass.toFinsupp (R : FiniteSemisimpleRingClass) :
    SimpleFiniteRingIndex →₀ ℕ := R

/-- Construct a `FiniteSemisimpleRingClass` from a finitely supported multiplicity function. -/
@[expose] def FiniteSemisimpleRingClass.ofFinsupp (f : SimpleFiniteRingIndex →₀ ℕ) :
    FiniteSemisimpleRingClass := f

/-- Direct product of isomorphism classes of finite semisimple rings corresponds to pointwise
addition of multiplicities of simple matrix factors, with the zero ring as identity. -/
noncomputable instance : CommMonoid FiniteSemisimpleRingClass where
  one := FiniteSemisimpleRingClass.ofFinsupp 0
  mul R S := FiniteSemisimpleRingClass.ofFinsupp (R.toFinsupp + S.toFinsupp)
  mul_assoc R S T := congrArg FiniteSemisimpleRingClass.ofFinsupp
    (add_assoc R.toFinsupp S.toFinsupp T.toFinsupp)
  one_mul R := congrArg FiniteSemisimpleRingClass.ofFinsupp (zero_add R.toFinsupp)
  mul_one R := congrArg FiniteSemisimpleRingClass.ofFinsupp (add_zero R.toFinsupp)
  mul_comm R S := congrArg FiniteSemisimpleRingClass.ofFinsupp (add_comm R.toFinsupp S.toFinsupp)

/-- Function-like coercion viewing a finite semisimple ring class as multiplicity counts. -/
instance instDFunLikeFiniteSemisimpleRingClass :
    DFunLike FiniteSemisimpleRingClass SimpleFiniteRingIndex (fun _ ↦ ℕ) :=
  inferInstanceAs (DFunLike (SimpleFiniteRingIndex →₀ ℕ) SimpleFiniteRingIndex (fun _ ↦ ℕ))

@[simp] theorem FiniteSemisimpleRingClass.toFinsupp_apply (R : FiniteSemisimpleRingClass)
    (idx : SimpleFiniteRingIndex) : R.toFinsupp idx = R idx := rfl
@[simp] theorem FiniteSemisimpleRingClass.ofFinsupp_apply (f : SimpleFiniteRingIndex →₀ ℕ)
    (idx : SimpleFiniteRingIndex) : (FiniteSemisimpleRingClass.ofFinsupp f) idx = f idx := rfl
@[simp] theorem FiniteSemisimpleRingClass.toFinsupp_ofFinsupp (f : SimpleFiniteRingIndex →₀ ℕ) :
    (FiniteSemisimpleRingClass.ofFinsupp f).toFinsupp = f := rfl
@[simp] theorem FiniteSemisimpleRingClass.ofFinsupp_toFinsupp (R : FiniteSemisimpleRingClass) :
    FiniteSemisimpleRingClass.ofFinsupp R.toFinsupp = R := rfl
/-- Extensionality for `FiniteSemisimpleRingClass` via factor multiplicities. -/
@[ext] theorem FiniteSemisimpleRingClass.ext {R S : FiniteSemisimpleRingClass}
    (h : ∀ idx, R idx = S idx) : R = S := Finsupp.ext h
@[simp] theorem FiniteSemisimpleRingClass.one_apply (idx : SimpleFiniteRingIndex) :
    (1 : FiniteSemisimpleRingClass) idx = 0 := rfl
@[simp] theorem FiniteSemisimpleRingClass.mul_apply (R S : FiniteSemisimpleRingClass)
    (idx : SimpleFiniteRingIndex) : (R * S) idx = R idx + S idx := rfl
@[simp] theorem FiniteSemisimpleRingClass.toFinsupp_one :
    (1 : FiniteSemisimpleRingClass).toFinsupp = 0 := rfl
@[simp] theorem FiniteSemisimpleRingClass.toFinsupp_mul (R S : FiniteSemisimpleRingClass) :
    (R * S).toFinsupp = R.toFinsupp + S.toFinsupp := rfl

/-- Canonical finite field $\mathbb{F}_{p^r}$ associated to `⟨m, p, r⟩`. -/
@[expose] noncomputable def simpleField (idx : SimpleFiniteRingIndex) : Type :=
  have : Fact (idx.2.1 : ℕ).Prime := ⟨idx.2.1.2⟩; GaloisField (idx.2.1 : ℕ) (idx.2.2 : ℕ)

/-- Canonical `Field` structure on `simpleField idx`. -/
noncomputable instance instFieldSimpleField (idx : SimpleFiniteRingIndex) :
    Field (simpleField idx) := by
  have : Fact (idx.2.1 : ℕ).Prime := ⟨idx.2.1.2⟩; dsimp only [simpleField]; infer_instance

/-- Finiteness of `simpleField idx`. -/
noncomputable instance instFiniteSimpleField (idx : SimpleFiniteRingIndex) :
    Finite (simpleField idx) := by
  have : Fact (idx.2.1 : ℕ).Prime := ⟨idx.2.1.2⟩; dsimp only [simpleField]; infer_instance

private theorem natCard_simpleField (idx : SimpleFiniteRingIndex) :
    Nat.card (simpleField idx) = (idx.2.1 : ℕ) ^ (idx.2.2 : ℕ) := by
  have : Fact (idx.2.1 : ℕ).Prime := ⟨idx.2.1.2⟩
  let e : simpleField idx ≃ GaloisField (idx.2.1 : ℕ) (idx.2.2 : ℕ) := Equiv.refl _
  rw [Nat.card_congr e, GaloisField.card _ _ idx.2.2.ne_zero]

/-- Canonical finite simple matrix ring $M_m(\mathbb{F}_{p^r})$ associated to `⟨m, p, r⟩`. -/
abbrev SimpleMatrixRing (idx : SimpleFiniteRingIndex) : Type :=
  Matrix (Fin idx.1) (Fin idx.1) (simpleField idx)

/-- Cardinality of $M_m(\mathbb{F}_{p^r})$ equals $p^{r m^2}$. -/
theorem natCard_simpleMatrixRing (idx : SimpleFiniteRingIndex) :
    Nat.card (SimpleMatrixRing idx) = (idx.2.1 : ℕ) ^ ((idx.2.2 : ℕ) * (idx.1 : ℕ) ^ 2) := by
  have : Fact (idx.2.1 : ℕ).Prime := ⟨idx.2.1.2⟩
  let e : SimpleMatrixRing idx ≃
      (Fin idx.1 → Fin idx.1 → GaloisField (idx.2.1 : ℕ) (idx.2.2 : ℕ)) := Equiv.refl _
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fun, Nat.card_fin,
    GaloisField.card _ _ idx.2.2.ne_zero, ← pow_mul, ← pow_mul, sq]

private def piSigmaRingEquiv {ι : Type*} {κ : ι → Type*} {R : (i : ι) → κ i → Type*}
    [∀ i j, NonAssocSemiring (R i j)] :
    ((i : ι) → (j : κ i) → R i j) ≃+* ((p : Σ i, κ i) → R p.1 p.2) where
  toFun f p := f p.1 p.2; invFun f i j := f ⟨i, j⟩
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl; map_add' _ _ := rfl

private theorem finite_divisionRing_ringEquiv_galoisField (D : Type*) [DivisionRing D] [Finite D] :
    ∃ (p : Nat.Primes) (r : ℕ+), Nonempty (D ≃+*
      have : Fact (p : ℕ).Prime := ⟨p.2⟩; GaloisField (p : ℕ) (r : ℕ)) := by
  classical
  let _ : Field D := { ‹DivisionRing D› with mul_comm := (Finite.isDomain_to_isField D).mul_comm }
  let _ : Fintype D := Fintype.ofFinite D
  obtain ⟨p, _⟩ := CharP.exists D; obtain ⟨r, hpPrime, hcard⟩ := FiniteField.card D p
  have : Fact p.Prime := ⟨hpPrime⟩; have : Fintype (GaloisField p (r : ℕ)) := Fintype.ofFinite _
  have hcardGal : Fintype.card D = Fintype.card (GaloisField p (r : ℕ)) := by
    rw [hcard, ← Nat.card_eq_fintype_card, GaloisField.card p (r : ℕ) r.ne_zero]
  exact ⟨⟨p, hpPrime⟩, r, ⟨by convert FiniteField.ringEquivOfCardEq hcardGal⟩⟩

private noncomputable def matrixRingEquivSimpleMatrixRing {d : ℕ+} {p : Nat.Primes} {r : ℕ+}
    {D : Type*} [Ring D]
    (e : D ≃+* have : Fact (p : ℕ).Prime := ⟨p.2⟩; GaloisField (p : ℕ) (r : ℕ)) :
    Matrix (Fin d) (Fin d) D ≃+* SimpleMatrixRing ⟨d, p, r⟩ where
  toFun M i j := e (M i j); invFun M i j := e.symm (M i j)
  left_inv M := Matrix.ext fun i j ↦ e.symm_apply_apply (M i j)
  right_inv M := Matrix.ext fun i j ↦ e.apply_symm_apply (M i j)
  map_mul' A B := Matrix.ext fun i j ↦ by
    change e ((A * B) i j) =
      ((Matrix.of fun r c ↦ e (A r c)) * (Matrix.of fun r c ↦ e (B r c))) i j
    simp [Matrix.mul_apply, map_sum, map_mul]
  map_add' A B := Matrix.ext fun i j ↦ by
    change e ((A + B) i j) =
      ((Matrix.of fun r c ↦ e (A r c)) + (Matrix.of fun r c ↦ e (B r c))) i j
    simp [map_add]

/-- Canonical finite semisimple ring representing `R : FiniteSemisimpleRingClass`, given by the
finite direct product $\prod_{(m, p, r)} M_m(\mathbb{F}_{p^r})^{R(m, p, r)}$. -/
@[expose] noncomputable def FiniteSemisimpleRingClass.RingRep (R : FiniteSemisimpleRingClass) :
    Type :=
  (idx : R.toFinsupp.support) → Fin (R idx.1) → SimpleMatrixRing idx.1

/-- Ring structure on the canonical direct-product representative `R.RingRep`. -/
noncomputable instance instRingRingRep (R : FiniteSemisimpleRingClass) : Ring R.RingRep := by
  dsimp only [FiniteSemisimpleRingClass.RingRep]; infer_instance

/-- Finiteness of the canonical direct-product representative `R.RingRep`. -/
instance instFiniteRingRep (R : FiniteSemisimpleRingClass) : Finite R.RingRep := by
  dsimp only [FiniteSemisimpleRingClass.RingRep]; infer_instance

/-- Every canonical direct-product representative `R.RingRep` is semisimple. -/
instance instIsSemisimpleRingRingRep (R : FiniteSemisimpleRingClass) :
    IsSemisimpleRing R.RingRep := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ((idx : R.toFinsupp.support) × Fin (R idx.1))
  exact isSemisimpleRing_iff_pi_matrix_divisionRing.mpr
    ⟨n, fun j ↦ simpleField (e.symm j).1.1, fun j ↦ (e.symm j).1.1.1, fun _ ↦ inferInstance,
      ⟨piSigmaRingEquiv.trans (RingEquiv.piCongrLeft' (fun p ↦ SimpleMatrixRing p.1.1) e)⟩⟩

/-- **Wedderburn–Artin and Wedderburn's Little Theorem**: every finite semisimple ring `S` is
isomorphic as a ring to a finite direct product of simple matrix rings $M_m(\mathbb{F}_{p^r})$. -/
theorem exists_ringEquiv_pi_matrix_galoisField (S : Type*) [Ring S] [Finite S]
    [IsSemisimpleRing S] : ∃ (n : ℕ) (idx : Fin n → SimpleFiniteRingIndex),
      Nonempty (S ≃+* ∀ i, SimpleMatrixRing (idx i)) := by
  classical
  obtain ⟨k, D, d, hD, ⟨eS⟩⟩ := isSemisimpleRing_iff_pi_matrix_divisionRing.mp ‹IsSemisimpleRing S›
  have : Finite (∀ i, Matrix (Fin (d i)) (Fin (d i)) (D i)) := Finite.of_equiv S eS.toEquiv
  let Sub := {i : Fin k // 0 < d i}
  let eDrop : (∀ i, Matrix (Fin (d i)) (Fin (d i)) (D i)) ≃+*
      (∀ i : Sub, Matrix (Fin (d i.1)) (Fin (d i.1)) (D i.1)) :=
    { toFun := fun M i ↦ M i.1, invFun := fun M i ↦ if hi : 0 < d i then M ⟨i, hi⟩ else 0,
      left_inv := fun M ↦ by
        ext i r c; by_cases hi : 0 < d i; · simp [hi]
        · exact absurd r.isLt (by omega),
      right_inv := fun M ↦ by dsimp only; ext ⟨i, hi⟩ r c; simp [hi],
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  have hfactor (i : Sub) : ∃ idx : SimpleFiniteRingIndex,
      Nonempty (Matrix (Fin (d i.1)) (Fin (d i.1)) (D i.1) ≃+* SimpleMatrixRing idx) := by
    let _ : DivisionRing (D i.1) := hD i.1
    have : Finite (D i.1) := Finite.of_surjective
      (fun M : ∀ j, Matrix (Fin (d j)) (Fin (d j)) (D j) ↦ M i.1 ⟨0, i.2⟩ ⟨0, i.2⟩)
      fun x ↦ ⟨fun j _ _ ↦ if hj : j = i.1 then hj ▸ x else 0, by simp⟩
    obtain ⟨p, r, ⟨eField⟩⟩ := finite_divisionRing_ringEquiv_galoisField (D i.1)
    exact ⟨⟨⟨d i.1, i.2⟩, p, r⟩, ⟨matrixRingEquivSimpleMatrixRing (d := ⟨d i.1, i.2⟩) eField⟩⟩
  choose idx hEquiv using hfactor; let eIdx : Sub ≃ Fin (Fintype.card Sub) := Fintype.equivFin Sub
  exact ⟨Fintype.card Sub, fun j ↦ idx (eIdx.symm j),
    ⟨eS.trans (eDrop.trans ((RingEquiv.piCongrRight fun i ↦ (hEquiv i).some).trans
      (RingEquiv.piCongrLeft' (fun i ↦ SimpleMatrixRing (idx i)) eIdx)))⟩⟩

/-- Every finite semisimple ring `S` is isomorphic as a ring to `R.RingRep` for some
`R : FiniteSemisimpleRingClass`. -/
theorem exists_finiteSemisimpleRingClass_ringEquiv (S : Type*) [Ring S] [Finite S]
    [IsSemisimpleRing S] : ∃ R : FiniteSemisimpleRingClass, Nonempty (S ≃+* R.RingRep) := by
  classical
  obtain ⟨n, idx, ⟨eS⟩⟩ := exists_ringEquiv_pi_matrix_galoisField S
  let f : SimpleFiniteRingIndex →₀ ℕ := ∑ j : Fin n, Finsupp.single (idx j) 1
  let R : FiniteSemisimpleRingClass := FiniteSemisimpleRingClass.ofFinsupp f
  have hcardFiber (i : R.toFinsupp.support) : Fintype.card {j : Fin n // idx j = i.1} = R i.1 := by
    rw [show R i.1 = ∑ j : Fin n, (Finsupp.single (idx j) 1) i.1 by simp [R, f],
      Fintype.card_subtype, Finset.card_filter]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Finsupp.single_apply, eq_comm]
  let fiberEquiv (i : R.toFinsupp.support) : Fin (R i.1) ≃ {j : Fin n // idx j = i.1} :=
    (Fintype.equivFinOfCardEq (hcardFiber i)).symm
  let toFinN (p : (i : R.toFinsupp.support) × Fin (R i.1)) : Fin n := (fiberEquiv p.1 p.2).1
  have hinj : Function.Injective toFinN := fun ⟨i₁, k₁⟩ ⟨i₂, k₂⟩ heq ↦ by
    have hi : i₁ = i₂ := Subtype.ext
      ((fiberEquiv i₁ k₁).2.symm.trans ((congrArg idx heq).trans (fiberEquiv i₂ k₂).2))
    subst hi; exact congrArg (Sigma.mk i₁) ((fiberEquiv i₁).injective (Subtype.ext heq))
  have hcardTotal :
      Fintype.card ((i : R.toFinsupp.support) × Fin (R i.1)) = Fintype.card (Fin n) := by
    rw [Fintype.card_sigma, Fintype.card_fin]
    simp only [Fintype.card_fin, Finset.sum_coe_sort R.toFinsupp.support (fun i ↦ R i)]
    change f.sum (fun _ k ↦ k) = n
    have hsumFin (s : Finset (Fin n)) :
        (∑ j ∈ s, Finsupp.single (idx j) 1).sum (fun _ k ↦ k) = s.card := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl, ih, Finset.card_insert_of_notMem ha, add_comm]
    simpa [f] using hsumFin Finset.univ
  let σ : ((i : R.toFinsupp.support) × Fin (R i.1)) ≃ Fin n := Equiv.ofBijective toFinN
      ((Fintype.bijective_iff_injective_and_card toFinN).mpr ⟨hinj, hcardTotal⟩)
  exact ⟨R, ⟨eS.trans ((RingEquiv.piCongrLeft' (fun j ↦ SimpleMatrixRing (idx j)) σ.symm).trans
    ((RingEquiv.piCongrRight fun p ↦
      have hidx_eq : idx (σ.symm.symm p) = p.1.1 := by simpa [σ] using (fiberEquiv p.1 p.2).2
      hidx_eq ▸ RingEquiv.refl _).trans piSigmaRingEquiv.symm))⟩⟩

/-! #### Uniqueness up to Ring Isomorphism -/

private theorem simpleMatrixRing_one_ne_zero (idx : SimpleFiniteRingIndex) :
    (1 : SimpleMatrixRing idx) ≠ 0 := by
  intro h
  have h00 := congrArg (fun M : SimpleMatrixRing idx ↦ M ⟨0, idx.1.2⟩ ⟨0, idx.1.2⟩) h
  simp at h00

private theorem eq_scalar_of_mem_center {idx : SimpleFiniteRingIndex}
    {A : SimpleMatrixRing idx} (hA : A ∈ Subring.center (SimpleMatrixRing idx)) :
    A = Matrix.scalar (Fin idx.1) (A ⟨0, idx.1.2⟩ ⟨0, idx.1.2⟩) := by
  have hA' : ∀ g : SimpleMatrixRing idx, g * A = A * g := Subring.mem_center_iff.mp hA
  let z : Fin idx.1 := ⟨0, idx.1.2⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    have hcomm := congrArg (fun M : SimpleMatrixRing idx ↦ M z i) (hA' (Matrix.single z i 1))
    have hL : (Matrix.single z i (1 : simpleField idx) * A) z i = A i i :=
      (Matrix.single_mul_apply_same (1 : simpleField idx) z i i A).trans (one_mul _)
    have hR : (A * Matrix.single z i (1 : simpleField idx)) z i = A z z :=
      (Matrix.mul_single_apply_same (1 : simpleField idx) z i z A).trans (mul_one _)
    rw [hL, hR] at hcomm
    rw [Matrix.scalar_apply, Matrix.diagonal_apply_eq]
    exact hcomm
  · have hcomm := congrArg (fun M : SimpleMatrixRing idx ↦ M i j) (hA' (Matrix.single i i 1))
    have hL : (Matrix.single i i (1 : simpleField idx) * A) i j = A i j :=
      (Matrix.single_mul_apply_same (1 : simpleField idx) i i j A).trans (one_mul _)
    have hR : (A * Matrix.single i i (1 : simpleField idx)) i j = 0 :=
      Matrix.mul_single_apply_of_ne 1 i i i j (Ne.symm hij) A
    rw [hL, hR] at hcomm
    rw [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij]
    exact hcomm

private noncomputable def centerSimpleMatrixRingEquiv (idx : SimpleFiniteRingIndex) :
    simpleField idx ≃+* Subring.center (SimpleMatrixRing idx) where
  toFun c := ⟨Matrix.scalar (Fin idx.1) c, Subring.mem_center_iff.mpr fun M ↦ by
    rw [Matrix.scalar_apply]
    exact Matrix.ext fun i j ↦ (Matrix.mul_diagonal (fun _ ↦ c) M i j).trans
      ((mul_comm _ _).trans (Matrix.diagonal_mul (fun _ ↦ c) M i j).symm)⟩
  invFun A := A.1 ⟨0, idx.1.2⟩ ⟨0, idx.1.2⟩
  left_inv c := by simp [Matrix.scalar_apply]
  right_inv A := Subtype.ext (eq_scalar_of_mem_center A.2).symm
  map_mul' c d := Subtype.ext (map_mul (Matrix.scalar (Fin idx.1)) c d)
  map_add' c d := Subtype.ext (map_add (Matrix.scalar (Fin idx.1)) c d)

private theorem natCard_center_simpleMatrixRing (idx : SimpleFiniteRingIndex) :
    Nat.card (Subring.center (SimpleMatrixRing idx)) = (idx.2.1 : ℕ) ^ (idx.2.2 : ℕ) := by
  rw [← Nat.card_congr (centerSimpleMatrixRingEquiv idx).toEquiv, natCard_simpleField]

private theorem simpleMatrixRing_central_idempotent_eq_zero_or_one {idx : SimpleFiniteRingIndex}
    {c : SimpleMatrixRing idx} (hc_idem : c * c = c) (hc_comm : ∀ x, c * x = x * c) :
    c = 0 ∨ c = 1 := by
  have hmem : c ∈ Subring.center (SimpleMatrixRing idx) :=
    Subring.mem_center_iff.mpr fun x ↦ (hc_comm x).symm
  have hc_eq := eq_scalar_of_mem_center hmem
  set k : simpleField idx := c ⟨0, idx.1.2⟩ ⟨0, idx.1.2⟩
  have hk2 : k * k = k := by
    have h00 := congrArg (fun M : SimpleMatrixRing idx ↦ M ⟨0, idx.1.2⟩ ⟨0, idx.1.2⟩) hc_idem
    rw [hc_eq, ← map_mul, Matrix.scalar_apply, Matrix.diagonal_apply_eq] at h00
    exact h00
  have hk01 : k = 0 ∨ k = 1 := by
    have hfac : k * (k - 1) = 0 := by rw [mul_sub, mul_one, hk2, sub_self]
    rcases mul_eq_zero.mp hfac with hk0 | hk1
    · exact Or.inl hk0
    · exact Or.inr (sub_eq_zero.mp hk1)
  rcases hk01 with hk0 | hk1
  · left; rw [hc_eq, hk0, map_zero]
  · right; rw [hc_eq, hk1, map_one]

private def IsAtomicCentralIdempotent {A : Type*} [Ring A] (e : A) : Prop :=
  e * e = e ∧ (∀ x, e * x = x * e) ∧ e ≠ 0 ∧
    ∀ c : A, c * c = c → (∀ x, c * x = x * c) → c * e = e ∨ c * e = 0

private theorem isAtomicCentralIdempotent_map {A₁ A₂ : Type*} [Ring A₁] [Ring A₂]
    (φ : A₁ ≃+* A₂) {e : A₁} (he : IsAtomicCentralIdempotent e) :
    IsAtomicCentralIdempotent (φ e) := by
  refine ⟨by rw [← map_mul, he.1], fun y ↦ ?_, fun h0 ↦ he.2.2.1 (φ.injective (by simpa using h0)),
    fun c hc_idem hc_comm ↦ ?_⟩
  · simpa using congrArg φ (he.2.1 (φ.symm y))
  · have hc' := he.2.2.2 (φ.symm c) (by rw [← map_mul, hc_idem])
      (fun x ↦ φ.injective (by simpa using hc_comm (φ x)))
    rcases hc' with h1 | h0
    · left; simpa using congrArg φ h1
    · right; simpa using congrArg φ h0

private theorem pi_single_one_isAtomicCentralIdempotent {α : Type*} [DecidableEq α]
    (f : α → SimpleFiniteRingIndex) (a : α) :
    IsAtomicCentralIdempotent (Pi.single (M := fun b ↦ SimpleMatrixRing (f b)) a 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext b; by_cases hb : b = a
    · subst hb; simp
    · simp [hb]
  · intro x; funext b; by_cases hb : b = a
    · subst hb; simp
    · simp [hb]
  · intro h0
    have h := congrFun h0 a
    simp only [Pi.single_eq_same, Pi.zero_apply] at h
    exact simpleMatrixRing_one_ne_zero (f a) h
  · intro c hc_idem hc_comm
    have hc_comm_a : ∀ y : SimpleMatrixRing (f a), c a * y = y * c a := fun y ↦ by
      simpa [Pi.single_eq_same] using
        congrFun (hc_comm (Pi.single (M := fun b ↦ SimpleMatrixRing (f b)) a y)) a
    have hca : c a = 0 ∨ c a = 1 :=
      simpleMatrixRing_central_idempotent_eq_zero_or_one (congrFun hc_idem a) hc_comm_a
    rcases hca with h0 | h1
    · right; funext b; by_cases hb : b = a
      · subst hb; simp [h0]
      · simp [hb]
    · left; funext b; by_cases hb : b = a
      · subst hb; simp [h1]
      · simp [hb]

private theorem isAtomicCentralIdempotent_iff_exists_pi_single {α : Type*} [DecidableEq α]
    (f : α → SimpleFiniteRingIndex) (e : (a : α) → SimpleMatrixRing (f a)) :
    IsAtomicCentralIdempotent e ↔
      ∃ a : α, e = Pi.single (M := fun b ↦ SimpleMatrixRing (f b)) a 1 := by
  refine ⟨fun he ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ pi_single_one_isAtomicCentralIdempotent f a⟩
  have h01 (b : α) : e b = 0 ∨ e b = 1 :=
    simpleMatrixRing_central_idempotent_eq_zero_or_one (congrFun he.1 b) fun y ↦ by
      simpa [Pi.single_eq_same] using
        congrFun (he.2.1 (Pi.single (M := fun d ↦ SimpleMatrixRing (f d)) b y)) b
  have hne : ∃ a : α, e a ≠ 0 := by
    by_contra h
    push Not at h
    exact he.2.2.1 (funext h)
  obtain ⟨a, ha0⟩ := hne
  have ha1 : e a = 1 := (h01 a).resolve_left ha0
  let c : (b : α) → SimpleMatrixRing (f b) :=
    Pi.single (M := fun b ↦ SimpleMatrixRing (f b)) a 1
  have hc := pi_single_one_isAtomicCentralIdempotent f a
  rcases he.2.2.2 c hc.1 hc.2.1 with hce | hce
  · refine ⟨a, ?_⟩
    rw [← hce]
    funext b
    by_cases hb : b = a
    · subst hb; simp [c, ha1]
    · simp [c, hb]
  · exfalso
    have h := congrFun hce a
    simp only [Pi.mul_apply, c, Pi.single_eq_same, one_mul, Pi.zero_apply, ha1] at h
    exact simpleMatrixRing_one_ne_zero (f a) h

private noncomputable def piSingleEquivAtomicIdempotent {α : Type*} [DecidableEq α]
    (f : α → SimpleFiniteRingIndex) :
    α ≃ {e : (a : α) → SimpleMatrixRing (f a) // IsAtomicCentralIdempotent e} where
  toFun a := ⟨Pi.single (M := fun b ↦ SimpleMatrixRing (f b)) a 1,
    pi_single_one_isAtomicCentralIdempotent f a⟩
  invFun e := ((isAtomicCentralIdempotent_iff_exists_pi_single f e.1).mp e.2).choose
  left_inv a := by
    have hspec := ((isAtomicCentralIdempotent_iff_exists_pi_single f _).mp
      (pi_single_one_isAtomicCentralIdempotent f a)).choose_spec
    by_contra hne
    have h := congrFun hspec a
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne)] at h
    exact simpleMatrixRing_one_ne_zero (f a) h
  right_inv e := Subtype.ext
    ((isAtomicCentralIdempotent_iff_exists_pi_single f e.1).mp e.2).choose_spec.symm

private noncomputable def factorRingEquivOfPiSingleEq {α₁ α₂ : Type*}
    [DecidableEq α₁] [DecidableEq α₂]
    {f₁ : α₁ → SimpleFiniteRingIndex} {f₂ : α₂ → SimpleFiniteRingIndex}
    (φ : ((a : α₁) → SimpleMatrixRing (f₁ a)) ≃+* ((b : α₂) → SimpleMatrixRing (f₂ b)))
    {a : α₁} {b : α₂}
    (hφ : φ (Pi.single (M := fun a' ↦ SimpleMatrixRing (f₁ a')) a 1) =
      Pi.single (M := fun b' ↦ SimpleMatrixRing (f₂ b')) b 1) :
    SimpleMatrixRing (f₁ a) ≃+* SimpleMatrixRing (f₂ b) where
  toFun M := (φ (Pi.single (M := fun a' ↦ SimpleMatrixRing (f₁ a')) a M)) b
  invFun N := (φ.symm (Pi.single (M := fun b' ↦ SimpleMatrixRing (f₂ b')) b N)) a
  left_inv M := by
    have h1 : Pi.single (M := fun a' ↦ SimpleMatrixRing (f₁ a')) a 1 *
        Pi.single (M := fun a' ↦ SimpleMatrixRing (f₁ a')) a M =
        Pi.single (M := fun a' ↦ SimpleMatrixRing (f₁ a')) a M := by
      funext a'; by_cases ha : a' = a
      · subst ha; simp
      · simp [ha]
    have h2 : φ (Pi.single (M := fun a' ↦ SimpleMatrixRing (f₁ a')) a M) =
        Pi.single (M := fun b' ↦ SimpleMatrixRing (f₂ b')) b
          ((φ (Pi.single (M := fun a' ↦ SimpleMatrixRing (f₁ a')) a M)) b) := by
      calc φ (Pi.single (M := fun a' ↦ SimpleMatrixRing (f₁ a')) a M)
          = φ (Pi.single (M := fun a' ↦ SimpleMatrixRing (f₁ a')) a 1 *
              Pi.single (M := fun a' ↦ SimpleMatrixRing (f₁ a')) a M) := congrArg φ h1.symm
        _ = Pi.single (M := fun b' ↦ SimpleMatrixRing (f₂ b')) b 1 *
              φ (Pi.single (M := fun a' ↦ SimpleMatrixRing (f₁ a')) a M) := by rw [map_mul, hφ]
        _ = Pi.single (M := fun b' ↦ SimpleMatrixRing (f₂ b')) b
              ((φ (Pi.single (M := fun a' ↦ SimpleMatrixRing (f₁ a')) a M)) b) := by
            funext b'; by_cases hb : b' = b
            · subst hb; simp
            · simp [hb]
    have h3 := congrArg φ.symm h2
    rw [φ.symm_apply_apply] at h3
    simpa using congrFun h3.symm a
  right_inv N := by
    have hφ' : φ.symm (Pi.single (M := fun b' ↦ SimpleMatrixRing (f₂ b')) b 1) =
        Pi.single (M := fun a' ↦ SimpleMatrixRing (f₁ a')) a 1 :=
      φ.injective (by simpa using hφ.symm)
    have h1 : Pi.single (M := fun b' ↦ SimpleMatrixRing (f₂ b')) b 1 *
        Pi.single (M := fun b' ↦ SimpleMatrixRing (f₂ b')) b N =
        Pi.single (M := fun b' ↦ SimpleMatrixRing (f₂ b')) b N := by
      funext b'; by_cases hb : b' = b
      · subst hb; simp
      · simp [hb]
    have h2 : φ.symm (Pi.single (M := fun b' ↦ SimpleMatrixRing (f₂ b')) b N) =
        Pi.single (M := fun a' ↦ SimpleMatrixRing (f₁ a')) a
          ((φ.symm (Pi.single (M := fun b' ↦ SimpleMatrixRing (f₂ b')) b N)) a) := by
      calc φ.symm (Pi.single (M := fun b' ↦ SimpleMatrixRing (f₂ b')) b N)
          = φ.symm (Pi.single (M := fun b' ↦ SimpleMatrixRing (f₂ b')) b 1 *
              Pi.single (M := fun b' ↦ SimpleMatrixRing (f₂ b')) b N) := congrArg φ.symm h1.symm
        _ = Pi.single (M := fun a' ↦ SimpleMatrixRing (f₁ a')) a 1 *
              φ.symm (Pi.single (M := fun b' ↦ SimpleMatrixRing (f₂ b')) b N) := by
            rw [map_mul, hφ']
        _ = Pi.single (M := fun a' ↦ SimpleMatrixRing (f₁ a')) a
              ((φ.symm (Pi.single (M := fun b' ↦ SimpleMatrixRing (f₂ b')) b N)) a) := by
            funext a'; by_cases ha : a' = a
            · subst ha; simp
            · simp [ha]
    have h3 := congrArg φ h2
    rw [φ.apply_symm_apply] at h3
    simpa using congrFun h3.symm b
  map_mul' M₁ M₂ := by
    have hmul : Pi.single (M := fun a' ↦ SimpleMatrixRing (f₁ a')) a (M₁ * M₂) =
        Pi.single (M := fun a' ↦ SimpleMatrixRing (f₁ a')) a M₁ *
        Pi.single (M := fun a' ↦ SimpleMatrixRing (f₁ a')) a M₂ := by
      funext a'; by_cases ha : a' = a
      · subst ha; simp
      · simp [ha]
    rw [hmul, map_mul, Pi.mul_apply]
  map_add' M₁ M₂ := by
    have hadd : Pi.single (M := fun a' ↦ SimpleMatrixRing (f₁ a')) a (M₁ + M₂) =
        Pi.single (M := fun a' ↦ SimpleMatrixRing (f₁ a')) a M₁ +
        Pi.single (M := fun a' ↦ SimpleMatrixRing (f₁ a')) a M₂ := by
      funext a'; by_cases ha : a' = a
      · subst ha; simp
      · simp [ha]
    rw [hadd, map_add, Pi.add_apply]

private theorem simpleFiniteRingIndex_eq_of_ringEquiv {idx₁ idx₂ : SimpleFiniteRingIndex}
    (e : SimpleMatrixRing idx₁ ≃+* SimpleMatrixRing idx₂) : idx₁ = idx₂ := by
  have hcard : Nat.card (SimpleMatrixRing idx₁) = Nat.card (SimpleMatrixRing idx₂) :=
    Nat.card_congr e.toEquiv
  have hcenter : Nat.card (Subring.center (SimpleMatrixRing idx₁)) =
      Nat.card (Subring.center (SimpleMatrixRing idx₂)) :=
    Nat.card_congr (Subring.centerCongr e).toEquiv
  rw [natCard_simpleMatrixRing, natCard_simpleMatrixRing] at hcard
  rw [natCard_center_simpleMatrixRing, natCard_center_simpleMatrixRing] at hcenter
  have hdvd : idx₁.2.1.val ∣ idx₂.2.1.val := idx₁.2.1.2.dvd_of_dvd_pow
    (hcenter ▸ dvd_pow_self idx₁.2.1.val idx₁.2.2.ne_zero)
  have hp_eq : idx₁.2.1.val = idx₂.2.1.val :=
    (Nat.prime_dvd_prime_iff_eq idx₁.2.1.2 idx₂.2.1.2).mp hdvd
  have hr_eq : idx₁.2.2.val = idx₂.2.2.val :=
    Nat.pow_right_injective idx₂.2.1.2.two_le (hp_eq ▸ hcenter)
  have hmul_eq : idx₂.2.2.val * idx₁.1.val ^ 2 = idx₂.2.2.val * idx₂.1.val ^ 2 :=
    Nat.pow_right_injective idx₂.2.1.2.two_le (by rwa [hp_eq, hr_eq] at hcard)
  have hm_sq : idx₁.1.val ^ 2 = idx₂.1.val ^ 2 := Nat.eq_of_mul_eq_mul_left idx₂.2.2.2 hmul_eq
  have hm_eq : idx₁.1.val = idx₂.1.val := Nat.pow_left_injective (by norm_num) hm_sq
  rcases idx₁ with ⟨m₁, p₁, r₁⟩
  rcases idx₂ with ⟨m₂, p₂, r₂⟩
  obtain rfl : m₁ = m₂ := PNat.eq hm_eq
  obtain rfl : p₁ = p₂ := Subtype.ext hp_eq
  obtain rfl : r₁ = r₂ := PNat.eq hr_eq
  rfl

private noncomputable def ringRepFiberEquivFin (R : FiniteSemisimpleRingClass)
    (idx : SimpleFiniteRingIndex) :
    {a : (Σ i : R.toFinsupp.support, Fin (R i.1)) // a.1.1 = idx} ≃ Fin (R idx) where
  toFun a := a.2 ▸ a.1.2
  invFun k := ⟨⟨⟨idx, Finsupp.mem_support_iff.mpr (Nat.ne_of_gt k.pos)⟩, k⟩, rfl⟩
  left_inv a := by
    rcases a with ⟨⟨⟨i, hi⟩, k⟩, h⟩
    dsimp only at h
    subst h
    rfl
  right_inv _ := rfl

/-- **Wedderburn–Artin uniqueness for finite semisimple rings**: two canonical representatives
`R₁.RingRep` and `R₂.RingRep` are isomorphic as rings if and only if `R₁ = R₂`. -/
theorem FiniteSemisimpleRingClass.nonempty_ringEquiv_ringRep_iff
    {R₁ R₂ : FiniteSemisimpleRingClass} :
    Nonempty (R₁.RingRep ≃+* R₂.RingRep) ↔ R₁ = R₂ := by
  refine ⟨fun ⟨φ₀⟩ ↦ ?_, fun h ↦ h ▸ ⟨RingEquiv.refl _⟩⟩
  classical
  let α₁ := Σ i : R₁.toFinsupp.support, Fin (R₁ i.1)
  let α₂ := Σ j : R₂.toFinsupp.support, Fin (R₂ j.1)
  let φ : ((a : α₁) → SimpleMatrixRing a.1.1) ≃+* ((b : α₂) → SimpleMatrixRing b.1.1) :=
    (piSigmaRingEquiv.symm.trans φ₀).trans piSigmaRingEquiv
  let eAtomic : {e : (a : α₁) → SimpleMatrixRing a.1.1 // IsAtomicCentralIdempotent e} ≃
      {e : (b : α₂) → SimpleMatrixRing b.1.1 // IsAtomicCentralIdempotent e} :=
    { toFun := fun e ↦ ⟨φ e.1, isAtomicCentralIdempotent_map φ e.2⟩
      invFun := fun e ↦ ⟨φ.symm e.1, isAtomicCentralIdempotent_map φ.symm e.2⟩
      left_inv := fun e ↦ Subtype.ext (φ.symm_apply_apply e.1)
      right_inv := fun e ↦ Subtype.ext (φ.apply_symm_apply e.1) }
  let σ : α₁ ≃ α₂ :=
    ((piSingleEquivAtomicIdempotent (fun a : α₁ ↦ a.1.1)).trans eAtomic).trans
      (piSingleEquivAtomicIdempotent (fun b : α₂ ↦ b.1.1)).symm
  have hσ_eq (a : α₁) : a.1.1 = (σ a).1.1 := by
    have hpi : φ (Pi.single (M := fun a' : α₁ ↦ SimpleMatrixRing a'.1.1) a 1) =
        Pi.single (M := fun b' : α₂ ↦ SimpleMatrixRing b'.1.1) (σ a) 1 := by
      have hspec := congrArg Subtype.val
        ((piSingleEquivAtomicIdempotent (fun b : α₂ ↦ b.1.1)).apply_symm_apply
          ⟨φ (Pi.single (M := fun a' : α₁ ↦ SimpleMatrixRing a'.1.1) a 1),
            isAtomicCentralIdempotent_map φ
              (pi_single_one_isAtomicCentralIdempotent (fun a : α₁ ↦ a.1.1) a)⟩)
      exact hspec.symm
    exact simpleFiniteRingIndex_eq_of_ringEquiv (factorRingEquivOfPiSingleEq φ hpi)
  ext idx
  let eFiber : {a : α₁ // a.1.1 = idx} ≃ {b : α₂ // b.1.1 = idx} :=
    { toFun := fun a ↦ ⟨σ a.1, (hσ_eq a.1).symm.trans a.2⟩
      invFun := fun b ↦ ⟨σ.symm b.1, (hσ_eq (σ.symm b.1)).trans
        (by simpa [Equiv.apply_symm_apply] using b.2)⟩
      left_inv := fun a ↦ Subtype.ext (σ.symm_apply_apply a.1)
      right_inv := fun b ↦ Subtype.ext (σ.apply_symm_apply b.1) }
  have hcard : Nat.card (Fin (R₁ idx)) = Nat.card (Fin (R₂ idx)) := Nat.card_congr
    (((ringRepFiberEquivFin R₁ idx).symm.trans eFiber).trans (ringRepFiberEquivFin R₂ idx))
  simpa using hcard

/-- Every finite semisimple ring `S` is isomorphic as a ring to `R.RingRep` for a **unique**
`R : FiniteSemisimpleRingClass`. -/
theorem FiniteSemisimpleRingClass.existsUnique_finiteSemisimpleRingClass_ringEquiv
    (S : Type*) [Ring S] [Finite S] [IsSemisimpleRing S] :
    ∃! R : FiniteSemisimpleRingClass, Nonempty (S ≃+* R.RingRep) := by
  obtain ⟨R, ⟨e⟩⟩ := exists_finiteSemisimpleRingClass_ringEquiv S
  refine ⟨R, ⟨e⟩, fun R' ⟨e'⟩ ↦ ?_⟩
  exact FiniteSemisimpleRingClass.nonempty_ringEquiv_ringRep_iff.mp ⟨e'.symm.trans e⟩

end WedderburnArtinFinite

/-! ### Arithmetic Semigroup Structure on `FiniteSemisimpleRingClass` -/

section ArithmeticSemigroupStructure

/-- Prime generator in `FiniteSemisimpleRingClass` corresponding to the simple matrix ring
$M_m(\mathbb{F}_{p^r})$. -/
noncomputable def simpleRingPrime (m : ℕ+) (p : Nat.Primes) (r : ℕ+) :
    FiniteSemisimpleRingClass :=
  FiniteSemisimpleRingClass.ofFinsupp (Finsupp.single ⟨m, p, r⟩ 1)

/-- Unfolding characterization of `simpleRingPrime`. -/
theorem simpleRingPrime_def (m : ℕ+) (p : Nat.Primes) (r : ℕ+) :
    simpleRingPrime m p r = FiniteSemisimpleRingClass.ofFinsupp (Finsupp.single ⟨m, p, r⟩ 1) := by
  unfold simpleRingPrime; rfl

/-- Cardinality $|R| = \#R$ of a finite semisimple ring isomorphism class `R` as a natural
number. -/
noncomputable def FiniteSemisimpleRingClass.card (R : FiniteSemisimpleRingClass) : ℕ :=
  R.toFinsupp.prod fun idx k ↦ (idx.2.1.val ^ (idx.2.2.val * idx.1.val ^ 2)) ^ k

/-- Unfolding characterization of `FiniteSemisimpleRingClass.card`. -/
theorem FiniteSemisimpleRingClass.card_def (R : FiniteSemisimpleRingClass) :
    R.card = R.toFinsupp.prod fun idx k ↦ (idx.2.1.val ^ (idx.2.2.val * idx.1.val ^ 2)) ^ k := by
  unfold FiniteSemisimpleRingClass.card; rfl

/-- Formula for the cardinality of a `FiniteSemisimpleRingClass` constructed via `ofFinsupp`. -/
theorem FiniteSemisimpleRingClass.card_ofFinsupp (f : SimpleFiniteRingIndex →₀ ℕ) :
    (FiniteSemisimpleRingClass.ofFinsupp f).card =
      f.prod fun idx k ↦ (idx.2.1.val ^ (idx.2.2.val * idx.1.val ^ 2)) ^ k := by
  unfold FiniteSemisimpleRingClass.card; rfl

/-- Every finite semisimple ring isomorphism class has strictly positive cardinality. -/
theorem FiniteSemisimpleRingClass.card_pos (R : FiniteSemisimpleRingClass) : 0 < R.card :=
  Finset.prod_pos fun idx _ ↦ pow_pos (pow_pos idx.2.1.2.pos _) _
@[simp] theorem FiniteSemisimpleRingClass.card_one : (1 : FiniteSemisimpleRingClass).card = 1 :=
  Finsupp.prod_zero_index
@[simp] theorem FiniteSemisimpleRingClass.card_mul (R S : FiniteSemisimpleRingClass) :
    (R * S).card = R.card * S.card :=
  Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)
@[simp] theorem card_simpleRingPrime (m : ℕ+) (p : Nat.Primes) (r : ℕ+) :
    (simpleRingPrime m p r).card = p.val ^ (r.val * m.val ^ 2) := by
  rw [simpleRingPrime_def, FiniteSemisimpleRingClass.card_ofFinsupp]; simp

/-- The cardinality of `R.RingRep` equals `R.card`. -/
theorem natCard_ringRep (R : FiniteSemisimpleRingClass) : Nat.card R.RingRep = R.card := by
  classical
  rw [FiniteSemisimpleRingClass.RingRep, Nat.card_pi, FiniteSemisimpleRingClass.card_def,
    Finsupp.prod, ← Finset.prod_coe_sort R.toFinsupp.support]
  exact Finset.prod_congr rfl fun idx _ ↦ by
    rw [Nat.card_fun, Nat.card_fin, natCard_simpleMatrixRing]; rfl

private lemma mapDomain_sum_single_symm {α β : Type*} (e : α ≃ β) (g : β →₀ ℕ) :
    Finsupp.mapDomain e (g.sum fun p k ↦ Finsupp.single (e.symm p) k) = g := by
  classical
  induction g using Finsupp.induction with
  | zero => simp
  | single_add a b f _ _ ih =>
    rw [Finsupp.sum_add_index' (fun _ ↦ Finsupp.single_zero _)
        (fun _ _ _ ↦ Finsupp.single_add _ _ _),
      Finsupp.sum_single_index (Finsupp.single_zero _), Finsupp.mapDomain_add,
      Finsupp.mapDomain_single, Equiv.apply_symm_apply, ih]

private theorem primeFactorizationHom_semisimple_apply
    (m : {R : FiniteSemisimpleRingClass | ∃ idx : SimpleFiniteRingIndex,
      R = FiniteSemisimpleRingClass.ofFinsupp (Finsupp.single idx 1)} →₀ ℕ) :
    NumberTheory.primeFactorizationHom {R : FiniteSemisimpleRingClass |
      ∃ idx : SimpleFiniteRingIndex, R = FiniteSemisimpleRingClass.ofFinsupp
        (Finsupp.single idx 1)} (Multiplicative.ofAdd m) =
      FiniteSemisimpleRingClass.ofFinsupp (m.sum fun p k ↦ Finsupp.single p.2.choose k) := by
  classical
  induction m using Finsupp.induction with
  | zero => ext; simp
  | single_add a b f _ _ ih =>
    rw [ofAdd_add, map_mul, ih, Finsupp.sum_add_index' (fun _ ↦ Finsupp.single_zero _)
        (fun _ _ _ ↦ Finsupp.single_add _ _ _), Finsupp.sum_single_index (Finsupp.single_zero _)]
    ext idx; rw [NumberTheory.primeFactorizationHom_apply, Finsupp.prod_single_index (by simp),
      FiniteSemisimpleRingClass.mul_apply, FiniteSemisimpleRingClass.ofFinsupp_apply,
      FiniteSemisimpleRingClass.ofFinsupp_apply, Finsupp.add_apply]; congr 1
    have hpow : ∀ k : ℕ, ((a : FiniteSemisimpleRingClass) ^ k) idx =
        (Finsupp.single a.2.choose k) idx := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [pow_succ, FiniteSemisimpleRingClass.mul_apply, ihk,
          congrArg (fun X : FiniteSemisimpleRingClass ↦ X idx) a.2.choose_spec]
        simp [Finsupp.single_apply]
    exact hpow b

/-- The arithmetic semigroup $G_{\mathrm{sar}}$ of isomorphism classes of finite semisimple
associative rings under direct product, with simple matrix rings $M_m(\mathbb{F}_{p^r})$ as
primes and cardinality $|R| = \#R$ as norm. -/
noncomputable def semisimpleRingArithmeticSemigroup :
    NumberTheory.ArithmeticSemigroup FiniteSemisimpleRingClass where
  primes := {R : FiniteSemisimpleRingClass |
    ∃ idx : SimpleFiniteRingIndex, R = FiniteSemisimpleRingClass.ofFinsupp (Finsupp.single idx 1)}
  norm R := (R.card : ℝ)
  norm_one := by simp
  one_lt_norm_prime {P} hP := by
    obtain ⟨⟨m, p, r⟩, rfl⟩ := hP; change 1 < ((simpleRingPrime m p r).card : ℝ)
    rw [card_simpleRingPrime]; exact Nat.one_lt_cast.mpr
      (Nat.one_lt_pow (mul_ne_zero r.ne_zero (pow_ne_zero 2 m.ne_zero)) p.2.one_lt)
  norm_mul R S := by rw [FiniteSemisimpleRingClass.card_mul, Nat.cast_mul]
  finite_norm_le x := by
    classical
    let B := ⌊x⌋₊; let I : Finset SimpleFiniteRingIndex := (Finset.Icc 1 B).biUnion fun m ↦
      (Finset.Icc 1 B).biUnion fun p ↦ (Finset.Icc 1 B).biUnion fun r ↦
        if hm : 0 < m then if hp : p.Prime then if hr : 0 < r then
          {⟨⟨m, hm⟩, ⟨p, hp⟩, ⟨r, hr⟩⟩} else ∅ else ∅ else ∅
    refine (Set.finite_range (fun g : I → Finset.Icc 0 B ↦
      FiniteSemisimpleRingClass.ofFinsupp (∑ idx : I, Finsupp.single idx.1 (g idx).1))).subset ?_
    intro R hRx; have hbound (idx) (hidx : idx ∈ R.toFinsupp.support) :
        idx.1.val ≤ B ∧ idx.2.1.val ≤ B ∧ idx.2.2.val ≤ B ∧ R idx ≤ B := by
      have hk1 : 1 ≤ R idx := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hidx)
      have hrm1 : 1 ≤ idx.2.2.val * idx.1.val ^ 2 :=
        Nat.one_le_iff_ne_zero.mpr (mul_ne_zero idx.2.2.ne_zero (pow_ne_zero 2 idx.1.ne_zero))
      have htot : (idx.2.1.val ^ (idx.2.2.val * idx.1.val ^ 2)) ^ (R idx) ≤ B :=
        (Finset.single_le_prod (f := fun j ↦ (j.2.1.val ^ (j.2.2.val * j.1.val ^ 2)) ^ R j)
          (fun j _ ↦ Nat.one_le_pow _ _ (pow_pos j.2.1.2.pos _)) hidx).trans (Nat.le_floor hRx)
      have hp_le : idx.2.1.val ≤ B := le_trans (le_trans (by simp)
        ((Nat.pow_le_pow_right (pow_pos idx.2.1.2.pos 1) hk1).trans
          (Nat.pow_le_pow_left (Nat.pow_le_pow_right idx.2.1.2.pos hrm1) _))) htot
      have hexp_le : idx.2.2.val * idx.1.val ^ 2 * R idx ≤ B := le_trans
        (Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left idx.2.1.2.two_le _).trans
          (pow_mul _ _ _).le)) htot
      have hm_pos : 1 ≤ idx.1.val := idx.1.2; have hr_pos : 1 ≤ idx.2.2.val := idx.2.2.2
      have hm_sq : 1 ≤ idx.1.val ^ 2 := Nat.one_le_pow 2 _ idx.1.2
      exact ⟨by nlinarith, hp_le, by nlinarith, by nlinarith⟩
    refine ⟨fun idx ↦ ⟨R idx.1, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by
      by_cases hmem : idx.1 ∈ R.toFinsupp.support; · exact (hbound idx.1 hmem).2.2.2
      · rw [← FiniteSemisimpleRingClass.toFinsupp_apply,
          Finsupp.notMem_support_iff.mp hmem]; simp⟩⟩, ?_⟩
    ext idx; rw [FiniteSemisimpleRingClass.ofFinsupp_apply, Finset.sum_apply']
    by_cases hmem : idx ∈ R.toFinsupp.support
    · obtain ⟨hm, hp, hr, _⟩ := hbound idx hmem
      have hidxI : idx ∈ I := by
        simp only [I, Finset.mem_biUnion, Finset.mem_Icc]
        exact ⟨idx.1.val, ⟨idx.1.2, hm⟩, idx.2.1.val, ⟨idx.2.1.2.pos, hp⟩, idx.2.2.val,
          ⟨idx.2.2.2, hr⟩, by rcases idx with ⟨⟨m, hm'⟩, ⟨p, hp'⟩, ⟨r, hr'⟩⟩; simp [hm', hp', hr']⟩
      rw [Finset.sum_eq_single ⟨idx, hidxI⟩]
      exacts [by simp, fun j _ hne ↦ by simp [show j.1 ≠ idx from fun h ↦ hne (Subtype.ext h)],
        fun hnot ↦ absurd (Finset.mem_univ _) hnot]
    · have h0 : R idx = 0 := Finsupp.notMem_support_iff.mp hmem; rw [h0]
      exact Finset.sum_eq_zero fun j _ ↦ by
        by_cases hj : j.1 = idx; · subst hj; simp [h0]
        · simp [hj]
  bijective_factorization := by
    classical
    let P := {R : FiniteSemisimpleRingClass |
      ∃ idx : SimpleFiniteRingIndex, R = FiniteSemisimpleRingClass.ofFinsupp (Finsupp.single idx 1)}
    let eP : SimpleFiniteRingIndex ≃ P := Equiv.ofBijective
      (fun idx ↦ ⟨FiniteSemisimpleRingClass.ofFinsupp (Finsupp.single idx 1), ⟨idx, rfl⟩⟩)
      ⟨fun idx₁ idx₂ h ↦ by
        have h1 := congrArg (fun q : P ↦ (q.1 : FiniteSemisimpleRingClass) idx₁) h
        simp only [FiniteSemisimpleRingClass.ofFinsupp_apply] at h1
        by_contra hne; simp [Ne.symm hne] at h1,
      fun p ↦ ⟨p.2.choose, Subtype.ext p.2.choose_spec.symm⟩⟩
    have hchoose (p : P) : p.2.choose = eP.symm p :=
      eP.injective (Subtype.ext p.2.choose_spec.symm |>.trans (eP.apply_symm_apply p).symm)
    let eAll : Multiplicative (P →₀ ℕ) ≃ FiniteSemisimpleRingClass :=
      { toFun := fun m ↦ FiniteSemisimpleRingClass.ofFinsupp
          ((Multiplicative.toAdd m).sum fun p k ↦ Finsupp.single (eP.symm p) k)
        invFun := fun R ↦ Multiplicative.ofAdd (R.toFinsupp.mapDomain eP)
        left_inv := fun m ↦ Multiplicative.toAdd.injective (by
          obtain ⟨g, rfl⟩ := Multiplicative.ofAdd.surjective m; rw [toAdd_ofAdd]
          exact mapDomain_sum_single_symm eP g)
        right_inv := fun R ↦ congrArg FiniteSemisimpleRingClass.ofFinsupp
          (mapDomain_sum_single_symm eP.symm R.toFinsupp) }
    have heq : (NumberTheory.primeFactorizationHom P :
        Multiplicative (P →₀ ℕ) → FiniteSemisimpleRingClass) = eAll := by
      ext m idx; rw [← ofAdd_toAdd m, congrArg (fun X : FiniteSemisimpleRingClass ↦ X idx)
        (primeFactorizationHom_semisimple_apply m.toAdd), ofAdd_toAdd]
      change (FiniteSemisimpleRingClass.ofFinsupp
          ((Multiplicative.toAdd m).sum fun p k ↦ Finsupp.single (Exists.choose _) k)) idx =
        (FiniteSemisimpleRingClass.ofFinsupp
          ((Multiplicative.toAdd m).sum fun p k ↦ Finsupp.single (eP.symm p) k)) idx
      rw [FiniteSemisimpleRingClass.ofFinsupp_apply, FiniteSemisimpleRingClass.ofFinsupp_apply,
        Finsupp.sum_apply, Finsupp.sum_apply]; exact Finsupp.sum_congr fun p _ ↦ by simp [hchoose]
    rw [heq]; exact eAll.bijective

/-- Prime elements of `semisimpleRingArithmeticSemigroup` are precisely `simpleRingPrime m p r`. -/
@[simp]
theorem mem_semisimpleRingArithmeticSemigroup_primes {R : FiniteSemisimpleRingClass} :
    R ∈ semisimpleRingArithmeticSemigroup.primes ↔
      ∃ (m : ℕ+) (p : Nat.Primes) (r : ℕ+), R = simpleRingPrime m p r := by
  unfold semisimpleRingArithmeticSemigroup
  exact ⟨fun ⟨⟨m, p, r⟩, h⟩ ↦ ⟨m, p, r, h.trans (simpleRingPrime_def m p r).symm⟩,
    fun ⟨m, p, r, h⟩ ↦ ⟨⟨m, p, r⟩, h.trans (simpleRingPrime_def m p r)⟩⟩

@[simp] lemma norm_semisimpleRingArithmeticSemigroup (R : FiniteSemisimpleRingClass) :
    semisimpleRingArithmeticSemigroup.norm R = (R.card : ℝ) := by
  unfold semisimpleRingArithmeticSemigroup; rfl

/-- The arithmetic semigroup $G_{\mathrm{sar}}$ of finite semisimple associative rings is not
additively graded, since $|R \times S| = |R|\cdot|S| \ne |R| + |S|$ in general (for instance for
$\mathbb{F}_2$ and $\mathbb{F}_3$). -/
theorem semisimpleRingArithmeticSemigroup_not_additively_graded :
    ∃ R S : FiniteSemisimpleRingClass, semisimpleRingArithmeticSemigroup.norm (R * S) ≠
        semisimpleRingArithmeticSemigroup.norm R + semisimpleRingArithmeticSemigroup.norm S := by
  let p2 : Nat.Primes := ⟨2, Nat.prime_two⟩; let p3 : Nat.Primes := ⟨3, Nat.prime_three⟩
  refine ⟨simpleRingPrime 1 p2 1, simpleRingPrime 1 p3 1, ?_⟩
  rw [norm_semisimpleRingArithmeticSemigroup, norm_semisimpleRingArithmeticSemigroup,
    norm_semisimpleRingArithmeticSemigroup, FiniteSemisimpleRingClass.card_mul,
    card_simpleRingPrime, card_simpleRingPrime]; norm_num

end ArithmeticSemigroupStructure

end Papers.arxiv_2609_29748
