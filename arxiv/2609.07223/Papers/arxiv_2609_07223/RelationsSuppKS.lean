module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peigen Li, Siyong Tao, "On the relations
   among algebraic models for the MinRank problem", arXiv:2609.07223,
   https://arxiv.org/abs/2609.07223. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07223.GrassmannPlucker
public import Papers.arxiv_2609_07223.Models
public import Papers.arxiv_2609_07223.Preliminaries

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Ring
import TauCeti.Data.Finset.Sort

/-!
# Ideal-Theoretic Relations Between Support Minors and Kipnis–Shamir

This module formalizes Proposition 3.3 and Corollary 3.4 from Section 3.2 of Peigen Li and Siyong
Tao, *"On the relations among algebraic models for the MinRank problem"* (`arXiv:2609.07223`), in
standard Lean axioms, establishing the ideal-theoretic equivalence between the dehomogenized
Support Minors ideal `I_supp` contracted to the single-replacement subring
`R̃_supp = R[C_{T_{i,j}}]` and the Kipnis–Shamir ideal `I_KS`.

## Main declarations

* **Augmented matrices and Proposition 3.3**:
  `suppSubBYiMatrix`, `suppBYiMatrix`, `suppSubPoly`, `minor_BYi_singleSupportS`,
  `minor_suppBYi_singleSupportS`, `minorIdeal_suppSubBYiMatrix_eq_span`,
  `iSup_minorIdeal_suppSubBYiMatrix_eq_span`, `suppIdeal_comap_suppSubIncl_eq_iSup`,
  `suppIdeal_comap_suppSubIncl_eq_span`, `suppIdeal_comap_suppSubIncl_eq`.
* **Isomorphism to Kipnis–Shamir (Corollary 3.4)**:
  `phiIso`, `phiIso_suppSubPoly`, `phiIso_map_comap_suppIdeal_eq_ksIdeal`.

## Source correspondence

* `Reg.tex`, Section 3.2 (`Relations between I_supp and I_KS`):
  - Augmented matrix `B_{Y,i}`: `suppSubBYiMatrix`, `suppBYiMatrix`.
  - Proposition 3.3 (`I_supp ∩ R̃_supp = ∑_i I_{r+1}(B_{Y,i}) = ⟨g_{i, S_j}⟩`):
    `minor_BYi_singleSupportS`, `minor_suppBYi_singleSupportS`, `suppIdeal_comap_suppSubIncl_eq`.
  - Corollary 3.4 (`Φ(I_supp ∩ R̃_supp) = I_KS`):
    `phiIso`, `phiIso_map_comap_suppIdeal_eq_ksIdeal`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_07223

open Finset
open scoped Matrix

private def erCard {n k : ℕ} (S : Set.powersetCard (Fin n) (k + 1)) {x : Fin n} (hx : x ∈ S.val) :
    Set.powersetCard (Fin n) k :=
  ⟨S.val.erase x, by rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem hx, S.prop]; simp⟩

/-! ### Ideal relations between Support Minors and Kipnis–Shamir -/

section RelationsSuppKS

/-- The `(r + 1) × n` matrix `B_{Y, i}` over `R̃_supp = R[C_{T_{i,j}}]` obtained by prepending the
`i`-th row `(M_x)_{i, *}` to `B_Y`. -/
noncomputable def suppSubBYiMatrix {Fq : Type*} [CommRing Fq] {k m n : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) Fq) {r : ℕ} (hrn : r ≤ n) (i : Fin m) :
    Matrix (Fin (r + 1)) (Fin n) (MvPolynomial (SuppSubVar k n r hrn) Fq) :=
  Matrix.of fun a t ↦
    Fin.cases (suppSubInclBase Fq k n r hrn (mxMatrix M i t))
      (fun l ↦ suppSubBYMatrix Fq k hrn l t) a

theorem suppSubBYiMatrix_def {Fq : Type*} [CommRing Fq] {k m n : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) Fq) {r : ℕ} (hrn : r ≤ n) (i : Fin m) :
    suppSubBYiMatrix M hrn i =
      Matrix.of fun a t ↦
        Fin.cases (suppSubInclBase Fq k n r hrn (mxMatrix M i t))
          (fun l ↦ suppSubBYMatrix Fq k hrn l t) a := rfl

@[simp]
theorem suppSubBYiMatrix_apply_zero {Fq : Type*} [CommRing Fq] {k m n : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) Fq) {r : ℕ} (hrn : r ≤ n) (i : Fin m) (t : Fin n) :
    suppSubBYiMatrix M hrn i 0 t = suppSubInclBase Fq k n r hrn (mxMatrix M i t) := rfl

@[simp]
theorem suppSubBYiMatrix_apply_succ {Fq : Type*} [CommRing Fq] {k m n : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) Fq) {r : ℕ} (hrn : r ≤ n) (i : Fin m) (l : Fin r)
    (t : Fin n) :
    suppSubBYiMatrix M hrn i l.succ t = suppSubBYMatrix Fq k hrn l t := rfl

/-- The `(r + 1) × n` matrix `B_{Y, i}` over `R_supp` obtained by prepending `(M_x)_{i, *}` to
`B_Y`. -/
noncomputable def suppBYiMatrix {Fq : Type*} [CommRing Fq] {k m n : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) Fq) {r : ℕ} (hrn : r ≤ n) (i : Fin m) :
    Matrix (Fin (r + 1)) (Fin n) (MvPolynomial (SuppVar k n r hrn) Fq) :=
  Matrix.of fun a t ↦
    Fin.cases (suppIncl Fq k n r hrn (mxMatrix M i t))
      (fun l ↦ suppBYMatrix Fq k hrn l t) a

theorem suppBYiMatrix_def {Fq : Type*} [CommRing Fq] {k m n : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) Fq) {r : ℕ} (hrn : r ≤ n) (i : Fin m) :
    suppBYiMatrix M hrn i =
      Matrix.of fun a t ↦
        Fin.cases (suppIncl Fq k n r hrn (mxMatrix M i t))
          (fun l ↦ suppBYMatrix Fq k hrn l t) a := rfl

@[simp]
theorem suppBYiMatrix_apply_zero {Fq : Type*} [CommRing Fq] {k m n : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) Fq) {r : ℕ} (hrn : r ≤ n) (i : Fin m) (t : Fin n) :
    suppBYiMatrix M hrn i 0 t = suppIncl Fq k n r hrn (mxMatrix M i t) := rfl

@[simp]
theorem suppBYiMatrix_apply_succ {Fq : Type*} [CommRing Fq] {k m n : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) Fq) {r : ℕ} (hrn : r ≤ n) (i : Fin m) (l : Fin r)
    (t : Fin n) :
    suppBYiMatrix M hrn i l.succ t = suppBYMatrix Fq k hrn l t := rfl

theorem suppSubBYiMatrix_map_suppSubIncl {Fq : Type*} [CommRing Fq] {k m n : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) Fq) {r : ℕ} (hrn : r ≤ n) (i : Fin m) :
    (suppSubBYiMatrix M hrn i).map (suppSubIncl Fq k n r hrn).toRingHom =
      suppBYiMatrix M hrn i := by
  apply Matrix.ext
  intro a t
  cases a using Fin.cases with
  | zero =>
    simp only [Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      suppSubBYiMatrix_apply_zero, suppBYiMatrix_apply_zero, suppSubIncl_suppSubInclBase]
  | succ l =>
    have hm := congrArg (fun X : Matrix (Fin r) (Fin n) _ ↦ X l t)
      (suppSubBYMatrix_map_suppSubIncl Fq k hrn)
    simpa only [Matrix.map_apply, suppSubBYiMatrix_apply_succ, suppBYiMatrix_apply_succ] using hm

/-- The support-minors generator `g_{i, S_j}` viewed directly in `R̃_supp = R[C_{T_{i,j}}]`. -/
noncomputable def suppSubPoly {Fq : Type*} [CommRing Fq] {k m n : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) Fq) {r : ℕ} (hrn : r ≤ n)
    (i : Fin m) (j : Fin (n - r)) : MvPolynomial (SuppSubVar k n r hrn) Fq :=
  suppSubInclBase Fq k n r hrn (mxMatrix M i (Fin.castLE (Nat.sub_le n r) j)) +
    ∑ l : Fin r,
      (-1 : MvPolynomial (SuppSubVar k n r hrn) Fq) ^ (l.val + 1) *
        suppSubInclBase Fq k n r hrn (mxMatrix M i ⟨n - r + l.val, by omega⟩) *
        MvPolynomial.X (Sum.inr ⟨singleReplaceT n r hrn l j, l, j, rfl⟩)

theorem suppSubPoly_def {Fq : Type*} [CommRing Fq] {k m n : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) Fq) {r : ℕ} (hrn : r ≤ n)
    (i : Fin m) (j : Fin (n - r)) :
    suppSubPoly M hrn i j =
      suppSubInclBase Fq k n r hrn (mxMatrix M i (Fin.castLE (Nat.sub_le n r) j)) +
        ∑ l : Fin r,
          (-1 : MvPolynomial (SuppSubVar k n r hrn) Fq) ^ (l.val + 1) *
            suppSubInclBase Fq k n r hrn (mxMatrix M i ⟨n - r + l.val, by omega⟩) *
            MvPolynomial.X (Sum.inr ⟨singleReplaceT n r hrn l j, l, j, rfl⟩) := rfl

private lemma ofFinEmbEquiv_symm_erase_eq_ks {n r : ℕ}
    (S : Set.powersetCard (Fin n) (r + 1)) (k : Fin (r + 1)) :
    (fun t : Fin r ↦ Set.powersetCard.ofFinEmbEquiv.symm S (k.succAbove t)) =
      Set.powersetCard.ofFinEmbEquiv.symm (erCard S (by
        simpa [Set.powersetCard.ofFinEmbEquiv_symm_apply] using
          Finset.orderEmbOfFin_mem S.val S.prop k)) := by
  let e := Set.powersetCard.ofFinEmbEquiv.symm S
  conv_rhs => rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
  refine Finset.orderEmbOfFin_unique _ (fun l ↦ ?_)
    (e.strictMono.comp (Fin.strictMono_succAbove k))
  rw [erCard, Finset.mem_erase]
  refine ⟨fun h ↦ k.succAbove_ne l (e.injective h), ?_⟩
  simpa [e, Set.powersetCard.ofFinEmbEquiv_symm_apply] using
    Finset.orderEmbOfFin_mem S.val S.prop (k.succAbove l)

private lemma det_cons_submatrixMinor_eq_sum {R_ring : Type*} [CommRing R_ring] {n r : ℕ}
    (row : Fin n → R_ring) (B : Matrix (Fin r) (Fin n) R_ring)
    (S : Set.powersetCard (Fin n) (r + 1)) :
    submatrixMinor (Matrix.of fun (a : Fin (r + 1)) t ↦ Fin.cases (row t) (fun l ↦ B l t) a)
        (topBlockT₀ (r + 1) (r + 1) le_rfl) S =
      ∑ j ∈ S.val.attach,
        (-1 : R_ring) ^ sgnFinset j.1 S.val * row j.1 *
          submatrixMinor B (topBlockT₀ r r le_rfl)
            ⟨S.val.erase j.1, by
              rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem j.2, S.prop]; simp⟩ := by
  let e : Fin (r + 1) ↪o Fin n := Set.powersetCard.ofFinEmbEquiv.symm S
  rw [submatrixMinor_def, ofFinEmbEquiv_symm_topBlockT₀_self, Matrix.det_succ_row_zero]
  refine Finset.sum_bij
    (fun k _ ↦ ⟨e k, by
      simpa [e, Set.powersetCard.ofFinEmbEquiv_symm_apply] using
        Finset.orderEmbOfFin_mem S.val S.prop k⟩)
    (fun _ _ ↦ Finset.mem_attach _ _) ?_ ?_ ?_
  · intro k₁ _ k₂ _ heq; exact e.injective (Subtype.mk.inj heq)
  · rintro ⟨j, hj⟩ _
    obtain ⟨k, rfl⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S j).mpr hj
    exact ⟨k, Finset.mem_univ k, Subtype.ext rfl⟩
  · intro k _
    have hsgn : sgnFinset (e k) S.val = k.val := sgnFinset_ofFinEmbEquiv_symm S k
    have hmat :
        ((Matrix.of fun (a : Fin (r + 1)) t ↦ Fin.cases (row t) (fun l ↦ B l t) a).submatrix
            id e).submatrix Fin.succ k.succAbove =
          B.submatrix (Set.powersetCard.ofFinEmbEquiv.symm (topBlockT₀ r r le_rfl))
            (Set.powersetCard.ofFinEmbEquiv.symm (erCard S (by
              simpa [e, Set.powersetCard.ofFinEmbEquiv_symm_apply] using
                Finset.orderEmbOfFin_mem S.val S.prop k))) := by
      ext a l
      have hcol := congrFun (ofFinEmbEquiv_symm_erase_eq_ks S k) l
      simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, Fin.cases_succ,
        ofFinEmbEquiv_symm_topBlockT₀_self]
      exact congrArg (B a) hcol
    have he_er : erCard S (by
          simpa [e, Set.powersetCard.ofFinEmbEquiv_symm_apply] using
            Finset.orderEmbOfFin_mem S.val S.prop k) =
        ⟨S.val.erase (e k), by
          rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem (by
            simpa [e, Set.powersetCard.ofFinEmbEquiv_symm_apply] using
              Finset.orderEmbOfFin_mem S.val S.prop k), S.prop]; simp⟩ := by
      ext y
      simp [erCard, e, Set.powersetCard.ofFinEmbEquiv_symm_apply]
    rw [hsgn, hmat, submatrixMinor_def, ofFinEmbEquiv_symm_topBlockT₀_self, he_er]
    simp [e, mul_assoc]

private lemma sum_singleSupportS_eq {R_ring : Type*} [CommRing R_ring] {n r : ℕ}
    (hrlt : r < n) (j : Fin (n - r)) (f : Fin n → R_ring)
    (g : Set.powersetCard (Fin n) r → R_ring) :
    (∑ x ∈ (singleSupportS n r hrlt j).val.attach,
      (-1 : R_ring) ^ sgnFinset x.1 (singleSupportS n r hrlt j).val * f x.1 *
        g ⟨(singleSupportS n r hrlt j).val.erase x.1, by
          rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem x.2,
            (singleSupportS n r hrlt j).prop]; simp⟩) =
      f (Fin.castLE (Nat.sub_le n r) j) * g (topBlockT₀ n r hrlt.le) +
        ∑ l : Fin r, (-1 : R_ring) ^ (l.val + 1) * f ⟨n - r + l.val, by omega⟩ *
          g (singleReplaceT n r hrlt.le l j) := by
  let S := singleSupportS n r hrlt j
  let j₀ : S.val := ⟨Fin.castLE (Nat.sub_le n r) j,
    (mem_singleSupportS_iff hrlt j _).mpr (Or.inl rfl)⟩
  rw [← Finset.add_sum_erase S.val.attach _ (Finset.mem_attach _ j₀)]
  congr 1
  · have hsgn0 : sgnFinset j₀.1 S.val = 0 := sgnFinset_singleSupportS_left hrlt j
    have herase : (⟨S.val.erase j₀.1, by
        rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem j₀.2, S.prop]; simp⟩ :
        Set.powersetCard (Fin n) r) = topBlockT₀ n r hrlt.le :=
      Subtype.ext (erase_singleSupportS_left hrlt j)
    rw [hsgn0, pow_zero, one_mul, herase]
  · refine Finset.sum_bij
      (fun x hx ↦ ⟨x.1.val - (n - r), by
        have hx' := Finset.mem_erase.mp hx
        have hmem := (mem_singleSupportS_iff hrlt j x.1).mp x.2
        have hne : x.1.val ≠ j.val := fun h ↦ hx'.1 (Subtype.ext (Fin.ext h))
        omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro x₁ hx₁ x₂ hx₂ heq
      have hx₁' := Finset.mem_erase.mp hx₁
      have hx₂' := Finset.mem_erase.mp hx₂
      have hm₁ := (mem_singleSupportS_iff hrlt j x₁.1).mp x₁.2
      have hm₂ := (mem_singleSupportS_iff hrlt j x₂.1).mp x₂.2
      have hne₁ : x₁.1.val ≠ j.val := fun h ↦ hx₁'.1 (Subtype.ext (Fin.ext h))
      have hne₂ : x₂.1.val ≠ j.val := fun h ↦ hx₂'.1 (Subtype.ext (Fin.ext h))
      have hv := congrArg Fin.val heq; dsimp only at hv
      exact Subtype.ext (Fin.ext (by omega))
    · intro l _
      have hmem : (⟨n - r + l.val, by omega⟩ : Fin n) ∈ S.val :=
        (mem_singleSupportS_iff hrlt j _).mpr (Or.inr (Nat.le_add_right _ _))
      refine ⟨⟨⟨n - r + l.val, by omega⟩, hmem⟩,
        Finset.mem_erase.mpr ⟨?_, Finset.mem_attach _ _⟩, by ext; simp⟩
      intro heq
      have hv := congrArg (fun x : S.val ↦ x.1.val) heq
      simp only [j₀, Fin.val_castLE] at hv; omega
    · intro x hx
      have hx' := Finset.mem_erase.mp hx
      have hm := (mem_singleSupportS_iff hrlt j x.1).mp x.2
      have hne : x.1.val ≠ j.val := fun h ↦ hx'.1 (Subtype.ext (Fin.ext h))
      let l₀ : Fin r := ⟨x.1.val - (n - r), by omega⟩
      have hx_eq : x.1 = ⟨n - r + l₀.val, by omega⟩ := Fin.ext (by simp [l₀]; omega)
      have hsgn : sgnFinset x.1 S.val = l₀.val + 1 := by
        rw [hx_eq]; exact sgnFinset_singleSupportS_right hrlt l₀ j
      have herase : erCard S x.2 = singleReplaceT n r hrlt.le l₀ j :=
        Subtype.ext (by dsimp only [erCard]; rw [hx_eq]; exact erase_singleSupportS_right hrlt l₀ j)
      have herase' : (⟨S.val.erase x.1, by
          rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem x.2, S.prop]; simp⟩ :
          Set.powersetCard (Fin n) r) = erCard S x.2 := rfl
      rw [hsgn, herase', herase, ← hx_eq]

@[simp]
theorem suppSubIncl_suppSubPoly {Fq : Type*} [CommRing Fq] {k m n : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) Fq) {r : ℕ} (hrn : r ≤ n)
    (i : Fin m) (j : Fin (n - r)) :
    suppSubIncl Fq k n r hrn (suppSubPoly M hrn i j) =
      suppPoly M hrn i (singleSupportS n r (by have := j.isLt; omega) j) := by
  have hrlt : r < n := by have := j.isLt; omega
  rw [suppPoly_def, sum_singleSupportS_eq hrlt j
    (fun t ↦ suppIncl Fq k n r hrn (mxMatrix M i t)) (suppYVar Fq hrn),
    suppYVar_topBlockT₀, mul_one, suppSubPoly_def, map_add, suppSubIncl_suppSubInclBase, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_mul, map_mul, map_pow, map_neg, map_one, suppSubIncl_suppSubInclBase,
    suppYVar_of_ne Fq hrn (singleReplaceT_ne_topBlockT₀ n r hrn l j), suppSubIncl_X_inr]

/-- Maximal `(r + 1) × (r + 1)` minor of `B_{Y, i}` over `R̃_supp` on columns `S_j` equals
`g_{i, S_j}`. -/
theorem minor_BYi_singleSupportS {Fq : Type*} [CommRing Fq] {k m n : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) Fq) {r : ℕ} (hrn : r ≤ n)
    (i : Fin m) (j : Fin (n - r)) :
    submatrixMinor (suppSubBYiMatrix M hrn i) (topBlockT₀ (r + 1) (r + 1) le_rfl)
        (singleSupportS n r (by have := j.isLt; omega) j) =
      suppSubPoly M hrn i j := by
  have hrlt : r < n := by have := j.isLt; omega
  rw [suppSubBYiMatrix_def, det_cons_submatrixMinor_eq_sum, sum_singleSupportS_eq hrlt j
    (fun t ↦ suppSubInclBase Fq k n r hrn (mxMatrix M i t))
    (fun T ↦ submatrixMinor (suppSubBYMatrix Fq k hrn) (topBlockT₀ r r le_rfl) T),
    suppSubBYMinor_topBlockT₀, mul_one, suppSubPoly_def]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [suppSubBYMinor_singleReplaceT]

/-- Maximal `(r + 1) × (r + 1)` minor of `B_{Y, i}` over `R_supp` on columns `S_j` equals
`g_{i, S_j}`. -/
theorem minor_suppBYi_singleSupportS {Fq : Type*} [CommRing Fq] {k m n : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) Fq) {r : ℕ} (hrn : r ≤ n)
    (i : Fin m) (j : Fin (n - r)) :
    submatrixMinor (suppBYiMatrix M hrn i) (topBlockT₀ (r + 1) (r + 1) le_rfl)
        (singleSupportS n r (by have := j.isLt; omega) j) =
      suppPoly M hrn i (singleSupportS n r (by have := j.isLt; omega) j) := by
  have hm := congrArg (suppSubIncl Fq k n r hrn) (minor_BYi_singleSupportS M hrn i j)
  have hmap := map_submatrixMinor (suppSubIncl Fq k n r hrn).toRingHom
    (suppSubBYiMatrix M hrn i) (topBlockT₀ (r + 1) (r + 1) le_rfl)
    (singleSupportS n r (by have := j.isLt; omega) j)
  rw [suppSubBYiMatrix_map_suppSubIncl] at hmap
  dsimp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hmap
  rw [← hmap, hm, suppSubIncl_suppSubPoly]

/-- The `(r + 1)`-minor ideal `I_{r+1}(B_{Y,i})` in `R̃_supp` equals
`⟨g_{i, S_j} : j ∈ Fin (n - r)⟩`. -/
theorem minorIdeal_suppSubBYiMatrix_eq_span {Fq : Type*} [CommRing Fq] {k m n : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) Fq) {r : ℕ} (hrn : r ≤ n) (i : Fin m) :
    minorIdeal (r + 1) (suppSubBYiMatrix M hrn i) =
      Ideal.span (Set.range fun j : Fin (n - r) ↦ suppSubPoly M hrn i j) := by
  refine le_antisymm ?_ ?_
  · rw [minorIdeal_le_iff]
    intro row col
    by_cases hrow : Function.Injective row
    · let σ : Equiv.Perm (Fin (r + 1)) :=
        Equiv.ofBijective row ((Fintype.bijective_iff_injective_and_card row).mpr ⟨hrow, rfl⟩)
      have hsub : (suppSubBYiMatrix M hrn i).submatrix row col =
          ((suppSubBYiMatrix M hrn i).submatrix id col).submatrix σ id := by
        ext a b; rfl
      rw [hsub, Matrix.det_permute]
      refine Ideal.mul_mem_left _ _ ?_
      let R' := MvPolynomial (SuppSubVar k n r hrn) Fq
      let A₁ : Matrix (Fin (r + 1)) (Fin (r + 1)) R' :=
        (suppSubBYiMatrix M hrn i).submatrix id col
      let b : Fin r → (Fin (r + 1) → R') :=
        fun l a ↦ suppSubBYiMatrix M hrn i a ⟨n - r + l.val, by omega⟩
      let u : Fin (r + 1) → Fin r → R' := fun t l ↦
        if ht : (col t).val < n - r then
          -((-1 : R') ^ (l.val + 1) *
            MvPolynomial.X (Sum.inr ⟨singleReplaceT n r hrn l ⟨(col t).val, ht⟩,
              l, ⟨(col t).val, ht⟩, rfl⟩))
        else if (col t).val - (n - r) = l.val then 1 else 0
      let A : Matrix (Fin (r + 1)) (Fin (r + 1)) R' :=
        Matrix.of fun a t ↦ ∑ l : Fin r, u t l * b l a
      let c : Fin (r + 1) → (Fin (r + 1) → R') := fun t a ↦
        if a = 0 then
          (if ht : (col t).val < n - r then suppSubPoly M hrn i ⟨(col t).val, ht⟩ else 0)
        else 0
      have hA : ∀ t, Aᵀ t = ∑ l : Fin r, u t l • b l := fun t ↦ by ext a; simp [A]
      have hA₁ : ∀ a t, A₁ a t = A a t + c t a := by
        intro a t
        cases a using Fin.cases with
        | zero =>
          by_cases ht : (col t).val < n - r
          · let j : Fin (n - r) := ⟨(col t).val, ht⟩
            have hj_eq : Fin.castLE (Nat.sub_le n r) j = col t := Fin.ext rfl
            have hA0 : A 0 t =
                -∑ l : Fin r,
                  (-1 : R') ^ (l.val + 1) *
                    suppSubInclBase Fq k n r hrn (mxMatrix M i ⟨n - r + l.val, by omega⟩) *
                    MvPolynomial.X (Sum.inr ⟨singleReplaceT n r hrn l j, l, j, rfl⟩) := by
              simp only [A, Matrix.of_apply, u, ht, ↓reduceDIte, b, suppSubBYiMatrix_apply_zero,
                neg_mul, Finset.sum_neg_distrib]
              congr 1; refine Finset.sum_congr rfl fun l _ ↦ by ring
            have hA₁0 : A₁ 0 t = suppSubInclBase Fq k n r hrn (mxMatrix M i (col t)) := rfl
            have hc0 : c t 0 = suppSubPoly M hrn i j := by simp [c, ht, j]
            rw [hA₁0, hA0, hc0, suppSubPoly_def, hj_eq]; ring
          · let l₀ : Fin r := ⟨(col t).val - (n - r), by omega⟩
            have hl₀_eq : (⟨n - r + l₀.val, by omega⟩ : Fin n) = col t :=
              Fin.ext (by simp [l₀]; omega)
            have hA0 : A 0 t = suppSubInclBase Fq k n r hrn (mxMatrix M i (col t)) := by
              simp only [A, Matrix.of_apply, u, ht, ↓reduceDIte, b, suppSubBYiMatrix_apply_zero]
              rw [Finset.sum_eq_single l₀]
              · simp [l₀, hl₀_eq]
              · intro l _ hne
                simp [show (col t).val - (n - r) ≠ l.val from fun h ↦ hne (Fin.ext h).symm]
              · intro hl₀; exact absurd (Finset.mem_univ l₀) hl₀
            simp [c, ht, A₁, suppSubBYiMatrix_apply_zero, hA0]
        | succ a' =>
          by_cases ht : (col t).val < n - r
          · let j : Fin (n - r) := ⟨(col t).val, ht⟩
            have hj_eq : Fin.castLE (Nat.sub_le n r) j = col t := Fin.ext rfl
            have hAa' : A a'.succ t =
                (-1 : R') ^ a'.val *
                  MvPolynomial.X (Sum.inr ⟨singleReplaceT n r hrn a' j, a', j, rfl⟩) := by
              simp only [A, Matrix.of_apply, u, ht, ↓reduceDIte, b,
                suppSubBYiMatrix_apply_succ, suppSubBYMatrix_apply_ge]
              rw [Finset.sum_eq_single a']
              · simp only [↓reduceIte, mul_one]; rw [pow_succ]; ring
              · intro l _ hne; simp [hne.symm]
              · intro ha'; exact absurd (Finset.mem_univ a') ha'
            have hA₁a' : A₁ a'.succ t =
                (-1 : R') ^ a'.val *
                  MvPolynomial.X (Sum.inr ⟨singleReplaceT n r hrn a' j, a', j, rfl⟩) := by
              change suppSubBYiMatrix M hrn i a'.succ (col t) = _
              rw [suppSubBYiMatrix_apply_succ, ← hj_eq, suppSubBYMatrix_apply_lt]
            simp [c, Fin.succ_ne_zero, hAa', hA₁a']
          · let l₀ : Fin r := ⟨(col t).val - (n - r), by omega⟩
            have hl₀_eq : (⟨n - r + l₀.val, by omega⟩ : Fin n) = col t :=
              Fin.ext (by simp [l₀]; omega)
            have hAa' : A a'.succ t = if a' = l₀ then 1 else 0 := by
              simp only [A, Matrix.of_apply, u, ht, ↓reduceDIte, b,
                suppSubBYiMatrix_apply_succ, suppSubBYMatrix_apply_ge]
              rw [Finset.sum_eq_single l₀]
              · simp [l₀]
              · intro l _ hne
                simp [show (col t).val - (n - r) ≠ l.val from fun h ↦ hne (Fin.ext h).symm]
              · intro hl₀; exact absurd (Finset.mem_univ l₀) hl₀
            have hA₁a' : A₁ a'.succ t = if a' = l₀ then 1 else 0 := by
              change suppSubBYiMatrix M hrn i a'.succ (col t) = _
              rw [suppSubBYiMatrix_apply_succ, ← hl₀_eq, suppSubBYMatrix_apply_ge]
            simp [c, Fin.succ_ne_zero, hAa', hA₁a']
      have hmem := det_add_cols_mem_iSup_vecEntryIdeal (Nat.lt_succ_self r) A A₁ b u hA c hA₁
      have hle : (⨆ t, vecEntryIdeal (c t)) ≤
          Ideal.span (Set.range fun j : Fin (n - r) ↦ suppSubPoly M hrn i j) := by
        refine iSup_le fun t ↦ ?_
        rw [vecEntryIdeal_le_iff]
        intro a
        cases a using Fin.cases with
        | zero =>
          by_cases ht : (col t).val < n - r
          · simp only [c, ↓reduceIte, dite_eq_left ht]
            exact Ideal.subset_span ⟨⟨(col t).val, ht⟩, rfl⟩
          · simp only [c, ↓reduceIte, dite_eq_right ht]
            exact Ideal.zero_mem _
        | succ a' => simp [c, Fin.succ_ne_zero]
      exact hle hmem
    · obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hrow
      rw [Matrix.det_zero_of_row_eq hne (funext fun t ↦ by simp [hab])]
      exact Ideal.zero_mem _
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    dsimp only
    rw [← minor_BYi_singleSupportS M hrn i j, submatrixMinor_def]
    exact det_submatrix_mem_minorIdeal _ _ _

/-- The sum of the `(r + 1)`-minor ideals `⨆ i, I_{r+1}(B_{Y,i})` equals
`⟨g_{i, S_j} : i ∈ Fin m, j ∈ Fin (n - r)⟩`. -/
theorem iSup_minorIdeal_suppSubBYiMatrix_eq_span {Fq : Type*} [CommRing Fq] {k m n : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) Fq) {r : ℕ} (hrn : r ≤ n) :
    (⨆ i : Fin m, minorIdeal (r + 1) (suppSubBYiMatrix M hrn i)) =
      Ideal.span (Set.range fun p : Fin m × Fin (n - r) ↦ suppSubPoly M hrn p.1 p.2) := by
  simp_rw [minorIdeal_suppSubBYiMatrix_eq_span]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun i ↦ Ideal.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩; exact Ideal.subset_span ⟨(i, j), rfl⟩
  · rw [Ideal.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩; exact Ideal.mem_iSup_of_mem i (Ideal.subset_span ⟨j, rfl⟩)

private abbrev SuppExtraVar (n r : ℕ) (hrn : r ≤ n) : Type :=
  {T : Set.powersetCard (Fin n) r // T ≠ topBlockT₀ n r hrn ∧ ¬ isSingleReplaceT n r hrn T}

private noncomputable def suppVarEquiv (k n r : ℕ) (hrn : r ≤ n) :
    SuppSubVar k n r hrn ⊕ SuppExtraVar n r hrn ≃ SuppVar k n r hrn where
  toFun := Sum.elim
    (Sum.elim Sum.inl fun T ↦ Sum.inr ⟨T.1, T.2.ne_topBlockT₀⟩)
    (fun T ↦ Sum.inr ⟨T.1, T.2.1⟩)
  invFun := Sum.elim
    (fun s ↦ Sum.inl (Sum.inl s))
    (fun T ↦ by
      classical
      exact if hs : isSingleReplaceT n r hrn T.1 then
        Sum.inl (Sum.inr ⟨T.1, hs⟩)
      else
        Sum.inr ⟨T.1, T.2, hs⟩)
  left_inv x := by
    classical
    rcases x with (s | ⟨T, hT⟩) | ⟨T, hne, hns⟩ <;> simp [*]
  right_inv x := by
    classical
    rcases x with s | ⟨T, hT⟩
    · rfl
    · dsimp only [Sum.elim_inr]; split_ifs <;> rfl

/-- Contraction of `I_supp` to `R̃_supp = R[C_{T_{i,j}}]` equals `⨆ i, I_{r+1}(B_{Y, i})`. -/
theorem suppIdeal_comap_suppSubIncl_eq_iSup {Fq : Type*} [CommRing Fq] {k m n : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) Fq) {r : ℕ} (hrn : r ≤ n) :
    (suppIdeal M hrn).comap (suppSubIncl Fq k n r hrn).toRingHom =
      ⨆ i : Fin m, minorIdeal (r + 1) (suppSubBYiMatrix M hrn i) := by
  classical
  have hle_left :
      Ideal.span (Set.range fun p : Fin m × Fin (n - r) ↦ suppSubPoly M hrn p.1 p.2) ≤
        (suppIdeal M hrn).comap (suppSubIncl Fq k n r hrn).toRingHom := by
    rw [Ideal.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      suppSubIncl_suppSubPoly]
    exact Ideal.subset_span ⟨(i, singleSupportS n r (by have := j.isLt; omega) j), rfl⟩
  rw [iSup_minorIdeal_suppSubBYiMatrix_eq_span M hrn]
  refine le_antisymm ?_ hle_left
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hbij : Function.Bijective (Sum.map (id : Fin k → Fin k)
        (fun T : {T : Set.powersetCard (Fin n) 0 // isSingleReplaceT n 0 hrn T} ↦
          (⟨T.1, T.2.ne_topBlockT₀⟩ : SuppPureVar n 0 hrn))) := by
      refine ⟨?_, ?_⟩
      · rintro (s₁ | ⟨T₁, ⟨i₁, _⟩⟩) (s₂ | ⟨T₂, ⟨i₂, _⟩⟩) h
        · simp_all
        · exact Fin.elim0 i₂
        · exact Fin.elim0 i₁
        · exact Fin.elim0 i₁
      · rintro (s | ⟨T, hT⟩)
        · exact ⟨Sum.inl s, rfl⟩
        · exfalso; apply hT
          exact Subtype.ext (by rw [Finset.card_eq_zero.mp T.prop,
            Finset.card_eq_zero.mp (topBlockT₀ n 0 hrn).prop])
    have hmap : suppIdeal M hrn =
        Ideal.map (suppSubIncl Fq k n 0 hrn).toRingHom
          (Ideal.span (Set.range fun p : Fin m × Fin (n - 0) ↦ suppSubPoly M hrn p.1 p.2)) := by
      rw [suppIdeal_def, Ideal.map_span, ← Set.range_comp]
      refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
      · rintro _ ⟨⟨i, S⟩, rfl⟩
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp S.prop
        have hxlt : x.val < n - 0 := by have := x.isLt; omega
        let j : Fin (n - 0) := ⟨x.val, hxlt⟩
        have hS_eq : S = singleSupportS n 0 (by omega) j := by
          ext y
          rw [hx, Finset.mem_singleton, Set.powersetCard.mem_coe_iff, mem_singleSupportS_iff]
          simp [j, Fin.ext_iff]
        dsimp only
        rw [hS_eq, ← suppSubIncl_suppSubPoly M hrn i j]
        exact Ideal.subset_span ⟨(i, j), rfl⟩
      · rintro _ ⟨⟨i, j⟩, rfl⟩
        simp only [Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          suppSubIncl_suppSubPoly]
        exact Ideal.subset_span ⟨(i, singleSupportS n 0 (by have := j.isLt; omega) j), rfl⟩
    intro p hp
    rw [Ideal.mem_comap, hmap] at hp
    rcases (Ideal.mem_map_iff_of_surjective (suppSubIncl Fq k n 0 hrn).toRingHom
        (MvPolynomial.rename_surjective _ hbij.2)).mp hp with ⟨p₀, hp₀, hp₀_eq⟩
    rwa [← suppSubIncl_injective Fq k n 0 hrn hp₀_eq]
  · let ρ : MvPolynomial (SuppSubVar k n r hrn ⊕ SuppExtraVar n r hrn) Fq ≃ₐ[Fq]
        MvPolynomial (SuppVar k n r hrn) Fq :=
      MvPolynomial.renameEquiv Fq (suppVarEquiv k n r hrn)
    have hcomp : ρ.toAlgHom.comp (MvPolynomial.rename Sum.inl) = suppSubIncl Fq k n r hrn := by
      refine MvPolynomial.algHom_ext ?_
      rintro (s | ⟨T, hT⟩)
      · simp [ρ, MvPolynomial.renameEquiv_apply, suppVarEquiv]
      · simp [ρ, MvPolynomial.renameEquiv_apply, suppVarEquiv]
    have hcomp_apply (q : MvPolynomial (SuppSubVar k n r hrn) Fq) :
        ρ (MvPolynomial.rename Sum.inl q) = suppSubIncl Fq k n r hrn q :=
      DFunLike.congr_fun hcomp q
    have hρ_C (c : Fq) : ρ (MvPolynomial.C c) = MvPolynomial.C c := by
      simp [ρ]
    have hρ_symm_C (c : Fq) : ρ.symm (MvPolynomial.C c) = MvPolynomial.C c := by
      rw [AlgEquiv.symm_apply_eq, hρ_C]
    let J : Ideal (MvPolynomial (SuppVar k n r hrn) Fq) := suppIdeal M hrn ⊔ gpIdeal Fq k hrn hr
    have hcomap_le : (suppIdeal M hrn).comap (suppSubIncl Fq k n r hrn).toRingHom ≤
        (J.comap ρ.toRingEquiv).comap (MvPolynomial.rename Sum.inl) := by
      intro q hq
      simp only [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hq ⊢
      change ρ ((MvPolynomial.rename Sum.inl) q) ∈ J
      rw [hcomp_apply]
      exact Ideal.mem_sup_left hq
    refine le_trans hcomap_le ?_
    let u : SuppExtraVar n r hrn → MvPolynomial (SuppSubVar k n r hrn) Fq :=
      fun t ↦ submatrixMinor (suppSubBYMatrix Fq k hrn) (topBlockT₀ r r le_rfl) t.1
    have hJ_span :
        J = Ideal.span
          ((Set.range fun p : Fin m × Set.powersetCard (Fin n) (r + 1) ↦
              suppPoly M hrn p.1 p.2) ∪
            (Set.range fun T : Set.powersetCard (Fin n) r ↦
              suppYVar Fq hrn T -
                submatrixMinor (suppBYMatrix Fq k hrn) (topBlockT₀ r r le_rfl) T)) := by
      dsimp only [J]
      rw [suppIdeal_def, gpIdeal_eq_span_sub_minor_BY Fq k hrn hr, Ideal.span_union]
    have hJ_comap_span :
        J.comap ρ.toRingEquiv =
          Ideal.span (ρ.symm ''
            ((Set.range fun p : Fin m × Set.powersetCard (Fin n) (r + 1) ↦
                suppPoly M hrn p.1 p.2) ∪
              (Set.range fun T : Set.powersetCard (Fin n) r ↦
                suppYVar Fq hrn T -
                  submatrixMinor (suppBYMatrix Fq k hrn) (topBlockT₀ r r le_rfl) T))) := by
      rw [hJ_span, ← Ideal.map_symm ρ.toRingEquiv, Ideal.map_span]
      rfl
    have hu : ∀ t : SuppExtraVar n r hrn,
        MvPolynomial.X (Sum.inr t) - MvPolynomial.rename Sum.inl (u t) ∈
          Ideal.span (ρ.symm ''
            ((Set.range fun p : Fin m × Set.powersetCard (Fin n) (r + 1) ↦
                suppPoly M hrn p.1 p.2) ∪
              (Set.range fun T : Set.powersetCard (Fin n) r ↦
                suppYVar Fq hrn T -
                  submatrixMinor (suppBYMatrix Fq k hrn) (topBlockT₀ r r le_rfl) T))) := by
      intro t
      rw [← hJ_comap_span, Ideal.mem_comap]
      change ρ (MvPolynomial.X (Sum.inr t) - MvPolynomial.rename Sum.inl (u t)) ∈ J
      rw [map_sub, hcomp_apply]
      have hρ_inr : ρ (MvPolynomial.X (Sum.inr t)) = suppYVar Fq hrn t.1 := by
        simp [ρ, MvPolynomial.renameEquiv_apply, suppVarEquiv, suppYVar_of_ne Fq hrn t.2.1]
      have hmap : suppSubIncl Fq k n r hrn (u t) =
          submatrixMinor (suppBYMatrix Fq k hrn) (topBlockT₀ r r le_rfl) t.1 := by
        have hm := map_submatrixMinor (suppSubIncl Fq k n r hrn).toRingHom
          (suppSubBYMatrix Fq k hrn) (topBlockT₀ r r le_rfl) t.1
        rw [suppSubBYMatrix_map_suppSubIncl] at hm
        exact hm
      rw [hρ_inr, hmap, show J = suppIdeal M hrn ⊔ gpIdeal Fq k hrn hr from rfl,
        gpIdeal_eq_span_sub_minor_BY Fq k hrn hr]
      exact Ideal.mem_sup_right (Ideal.subset_span ⟨t.1, rfl⟩)
    rw [hJ_comap_span, comap_rename_inl_eq_span_eval₂_of_X_inr_sub_mem _ u hu, Ideal.span_le]
    let evalφ : MvPolynomial (SuppSubVar k n r hrn ⊕ SuppExtraVar n r hrn) Fq →+*
        MvPolynomial (SuppSubVar k n r hrn) Fq :=
      MvPolynomial.eval₂Hom MvPolynomial.C (Sum.elim MvPolynomial.X u)
    have hρ_symm_X (v : SuppVar k n r hrn) :
        ρ.symm (MvPolynomial.X v) = MvPolynomial.X ((suppVarEquiv k n r hrn).symm v) := by
      change (MvPolynomial.renameEquiv Fq (suppVarEquiv k n r hrn)).symm (MvPolynomial.X v) = _
      rw [MvPolynomial.renameEquiv_symm, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    have heval_suppIncl (p : MvPolynomial (Fin k) Fq) :
        evalφ (ρ.symm (suppIncl Fq k n r hrn p)) = suppSubInclBase Fq k n r hrn p := by
      have hring :
          evalφ.comp (ρ.symm.toRingEquiv.toRingHom.comp (suppIncl Fq k n r hrn).toRingHom) =
            (suppSubInclBase Fq k n r hrn).toRingHom := by
        refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun s ↦ ?_)
        · simp [evalφ, hρ_symm_C]
        · simp [evalφ, hρ_symm_X, suppVarEquiv]
      exact DFunLike.congr_fun hring p
    have heval_suppYVar (T : Set.powersetCard (Fin n) r) :
        evalφ (ρ.symm (suppYVar Fq hrn T)) =
          submatrixMinor (suppSubBYMatrix Fq k hrn) (topBlockT₀ r r le_rfl) T := by
      by_cases hT : T = topBlockT₀ n r hrn
      · subst hT; simp [evalφ]
      · rw [suppYVar_of_ne Fq hrn hT, hρ_symm_X]
        dsimp only [suppVarEquiv, Equiv.coe_fn_symm_mk, Sum.elim_inr]
        split_ifs with hs
        · rcases hs with ⟨i, j, rfl⟩; simp [evalφ]
        · simp [evalφ, u]
    have heval_minor (T : Set.powersetCard (Fin n) r) :
        evalφ (ρ.symm (submatrixMinor (suppBYMatrix Fq k hrn) (topBlockT₀ r r le_rfl) T)) =
          submatrixMinor (suppSubBYMatrix Fq k hrn) (topBlockT₀ r r le_rfl) T := by
      rw [← suppSubBYMatrix_map_suppSubIncl Fq k hrn,
        ← map_submatrixMinor (suppSubIncl Fq k n r hrn).toRingHom, ← hcomp]
      change evalφ (ρ.symm (ρ (MvPolynomial.rename Sum.inl
        (submatrixMinor (suppSubBYMatrix Fq k hrn) (topBlockT₀ r r le_rfl) T)))) = _
      rw [AlgEquiv.symm_apply_apply]
      have hleft : evalφ.comp (MvPolynomial.rename Sum.inl).toRingHom = RingHom.id _ :=
        MvPolynomial.ringHom_ext (fun _ ↦ by simp [evalφ]) (fun _ ↦ by simp [evalφ])
      exact DFunLike.congr_fun hleft _
    rw [← iSup_minorIdeal_suppSubBYiMatrix_eq_span M hrn]
    rintro _ ⟨_, ⟨_, (⟨⟨i, S⟩, rfl⟩ | ⟨T, rfl⟩), rfl⟩, rfl⟩
    · change evalφ (ρ.symm (suppPoly M hrn i S)) ∈ _
      rw [suppPoly_def, map_sum, map_sum]
      have hterm :
          (∑ j ∈ S.val.attach,
            evalφ (ρ.symm ((-1 : MvPolynomial (SuppVar k n r hrn) Fq) ^ sgnFinset j.1 S.val *
              suppIncl Fq k n r hrn (mxMatrix M i j.1) *
              suppYVar Fq hrn ⟨S.val.erase j.1, by
                rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem j.2, S.prop]; simp⟩))) =
          submatrixMinor (suppSubBYiMatrix M hrn i) (topBlockT₀ (r + 1) (r + 1) le_rfl) S := by
        rw [suppSubBYiMatrix_def, det_cons_submatrixMinor_eq_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [map_mul, map_pow, map_neg, map_one, heval_suppIncl, heval_suppYVar]
      rw [SetLike.mem_coe, hterm]
      exact Ideal.mem_iSup_of_mem i
        (by rw [submatrixMinor_def]; exact det_submatrix_mem_minorIdeal _ _ _)
    · change evalφ (ρ.symm (suppYVar Fq hrn T -
          submatrixMinor (suppBYMatrix Fq k hrn) (topBlockT₀ r r le_rfl) T)) ∈ _
      rw [map_sub, map_sub, heval_suppYVar, heval_minor, sub_self]
      exact Ideal.zero_mem _

/-- Contraction of `I_supp` to `R̃_supp = R[C_{T_{i,j}}]` equals
`⟨g_{i, S_j} : i ∈ Fin m, j ∈ Fin (n - r)⟩`. -/
theorem suppIdeal_comap_suppSubIncl_eq_span {Fq : Type*} [CommRing Fq] {k m n : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) Fq) {r : ℕ} (hrn : r ≤ n) :
    (suppIdeal M hrn).comap (suppSubIncl Fq k n r hrn).toRingHom =
      Ideal.span (Set.range fun p : Fin m × Fin (n - r) ↦ suppSubPoly M hrn p.1 p.2) := by
  rw [suppIdeal_comap_suppSubIncl_eq_iSup, iSup_minorIdeal_suppSubBYiMatrix_eq_span]

/-- Contraction of `I_supp` to `R̃_supp = R[C_{T_{i,j}}]` equals both
`⨆ i, I_{r+1}(B_{Y, i})` and `⟨g_{i, S_j} : i ∈ Fin m, j ∈ Fin (n - r)⟩`. -/
theorem suppIdeal_comap_suppSubIncl_eq {Fq : Type*} [CommRing Fq] {k m n : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) Fq) {r : ℕ} (hrn : r ≤ n) :
    (suppIdeal M hrn).comap (suppSubIncl Fq k n r hrn).toRingHom =
        (⨆ i : Fin m, minorIdeal (r + 1) (suppSubBYiMatrix M hrn i)) ∧
      (⨆ i : Fin m, minorIdeal (r + 1) (suppSubBYiMatrix M hrn i)) =
        Ideal.span (Set.range fun p : Fin m × Fin (n - r) ↦ suppSubPoly M hrn p.1 p.2) :=
  ⟨suppIdeal_comap_suppSubIncl_eq_iSup M hrn, iSup_minorIdeal_suppSubBYiMatrix_eq_span M hrn⟩

/-- The `Fq`-algebra isomorphism `Φ : R̃_supp →ₐ[Fq] R_KS` sending `x_s ↦ x_s` and
`C_{T_{i, j}} ↦ (-1)^(i + 1) * y_{i, j}`. -/
noncomputable def phiIso (Fq : Type*) [CommRing Fq] (k n r : ℕ) (hrn : r ≤ n) :
    MvPolynomial (SuppSubVar k n r hrn) Fq ≃ₐ[Fq] MvPolynomial (KSVar k n r) Fq :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval (Sum.elim (fun s ↦ MvPolynomial.X (Sum.inl s)) fun T ↦
      (-1 : MvPolynomial (KSVar k n r) Fq) ^
          (((singleReplaceEquiv n r hrn).symm T).1.val + 1) *
        MvPolynomial.X (Sum.inr ((singleReplaceEquiv n r hrn).symm T))))
    (MvPolynomial.aeval (Sum.elim (fun s ↦ MvPolynomial.X (Sum.inl s)) fun p ↦
      (-1 : MvPolynomial (SuppSubVar k n r hrn) Fq) ^ (p.1.val + 1) *
        MvPolynomial.X (Sum.inr (singleReplaceEquiv n r hrn p))))
    (MvPolynomial.algHom_ext <| by
      rintro (s | ⟨i, j⟩)
      · simp
      · simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, Sum.elim_inr,
          map_mul, map_pow, map_neg, map_one, Equiv.symm_apply_apply]
        rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul])
    (MvPolynomial.algHom_ext <| by
      rintro (s | T)
      · simp
      · simp only [AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X, Sum.elim_inr,
          map_mul, map_pow, map_neg, map_one, Equiv.apply_symm_apply]
        rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul])

@[simp]
theorem phiIso_X_inl (Fq : Type*) [CommRing Fq] (k n r : ℕ) (hrn : r ≤ n) (s : Fin k) :
    phiIso Fq k n r hrn (MvPolynomial.X (Sum.inl s)) = MvPolynomial.X (Sum.inl s) := by
  simp [phiIso]

@[simp]
theorem phiIso_X_inr (Fq : Type*) [CommRing Fq] (k n r : ℕ) (hrn : r ≤ n)
    (T : {T : Set.powersetCard (Fin n) r // isSingleReplaceT n r hrn T}) :
    phiIso Fq k n r hrn (MvPolynomial.X (Sum.inr T)) =
      (-1 : MvPolynomial (KSVar k n r) Fq) ^
          (((singleReplaceEquiv n r hrn).symm T).1.val + 1) *
        MvPolynomial.X (Sum.inr ((singleReplaceEquiv n r hrn).symm T)) := by
  simp [phiIso]

theorem phiIso_X_inr_singleReplaceT (Fq : Type*) [CommRing Fq] (k n r : ℕ) (hrn : r ≤ n)
    (i : Fin r) (j : Fin (n - r)) (h : isSingleReplaceT n r hrn (singleReplaceT n r hrn i j)) :
    phiIso Fq k n r hrn (MvPolynomial.X (Sum.inr ⟨singleReplaceT n r hrn i j, h⟩)) =
      (-1 : MvPolynomial (KSVar k n r) Fq) ^ (i.val + 1) * MvPolynomial.X (Sum.inr (i, j)) := by
  simp

@[simp]
theorem phiIso_symm_X_inl (Fq : Type*) [CommRing Fq] (k n r : ℕ) (hrn : r ≤ n) (s : Fin k) :
    (phiIso Fq k n r hrn).symm (MvPolynomial.X (Sum.inl s)) = MvPolynomial.X (Sum.inl s) := by
  simp [phiIso]

@[simp]
theorem phiIso_symm_X_inr (Fq : Type*) [CommRing Fq] (k n r : ℕ) (hrn : r ≤ n)
    (p : Fin r × Fin (n - r)) :
    (phiIso Fq k n r hrn).symm (MvPolynomial.X (Sum.inr p)) =
      (-1 : MvPolynomial (SuppSubVar k n r hrn) Fq) ^ (p.1.val + 1) *
        MvPolynomial.X (Sum.inr (singleReplaceEquiv n r hrn p)) := by
  simp [phiIso]

@[simp]
theorem phiIso_suppSubInclBase (Fq : Type*) [CommRing Fq] (k n r : ℕ) (hrn : r ≤ n)
    (p : MvPolynomial (Fin k) Fq) :
    phiIso Fq k n r hrn (suppSubInclBase Fq k n r hrn p) = ksIncl Fq k n r p := by
  have hcomp : (phiIso Fq k n r hrn).toAlgHom.comp (suppSubInclBase Fq k n r hrn) =
      ksIncl Fq k n r := by
    refine MvPolynomial.algHom_ext fun s ↦ ?_
    simp [suppSubInclBase_X, ksIncl_X]
  exact DFunLike.congr_fun hcomp p

@[simp]
theorem phiIso_suppSubPoly {Fq : Type*} [CommRing Fq] {k m n : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) Fq) {r : ℕ} (hrn : r ≤ n)
    (i : Fin m) (j : Fin (n - r)) :
    phiIso Fq k n r hrn (suppSubPoly M hrn i j) = ksPoly M hrn i j := by
  rw [suppSubPoly_def, ksPoly_eq, map_add, phiIso_suppSubInclBase, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_mul, map_mul, map_pow, map_neg, map_one, phiIso_suppSubInclBase,
    phiIso_X_inr_singleReplaceT Fq k n r hrn l j ⟨l, j, rfl⟩]
  calc (-1 : MvPolynomial (KSVar k n r) Fq) ^ (l.val + 1) *
        ksIncl Fq k n r (mxMatrix M i ⟨n - r + l.val, by omega⟩) *
        ((-1 : MvPolynomial (KSVar k n r) Fq) ^ (l.val + 1) * MvPolynomial.X (Sum.inr (l, j)))
      = ((-1 : MvPolynomial (KSVar k n r) Fq) ^ (l.val + 1) *
          (-1 : MvPolynomial (KSVar k n r) Fq) ^ (l.val + 1)) *
          (ksIncl Fq k n r (mxMatrix M i ⟨n - r + l.val, by omega⟩) *
            MvPolynomial.X (Sum.inr (l, j))) := by ring
    _ = ksIncl Fq k n r (mxMatrix M i ⟨n - r + l.val, by omega⟩) *
          MvPolynomial.X (Sum.inr (l, j)) := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- The `Fq`-algebra isomorphism `Φ : R̃_supp ≃ₐ[Fq] R_KS` maps `I_supp ∩ R̃_supp` onto
`I_KS`. -/
theorem phiIso_map_comap_suppIdeal_eq_ksIdeal {Fq : Type*} [CommRing Fq] {k m n : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) Fq) {r : ℕ} (hrn : r ≤ n) :
    ((suppIdeal M hrn).comap (suppSubIncl Fq k n r hrn).toRingHom).map
        (phiIso Fq k n r hrn).toRingHom =
      ksIdeal M hrn := by
  rw [suppIdeal_comap_suppSubIncl_eq_span M hrn, Ideal.map_span, ksIdeal_def, ← Set.range_comp]
  congr 1; ext p; simp [Function.comp_apply]

end RelationsSuppKS

end Papers.arxiv_2609_07223
