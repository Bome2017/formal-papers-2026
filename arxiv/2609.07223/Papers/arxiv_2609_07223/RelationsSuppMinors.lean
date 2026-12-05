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

public import PaperLib.RingTheory.Nullstellensatz.FiniteField
public import Mathlib.RingTheory.Ideal.Colon
public import Papers.arxiv_2609_07223.Models
public import Papers.arxiv_2609_07223.Preliminaries

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.RingTheory.Ideal.Operations
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Relations Between `I_supp^Gb` and `I_minors`

This module formalizes Section 3.3 of Peigen Li and Siyong Tao, *"On the relations among algebraic
models for the MinRank problem"* (`arXiv:2609.07223`), relating the unnormalized support-minors
modeling (`I_supp^Gb`, `V_supp^Gb`) and the minors modeling (`I_minors`, `V_minors`), together with
a formal counterexample and sharp repair for a vanishing-ideal identification in the source, under
standard Lean axioms.

## Main declarations

* `image_suppGbVariety_eq_minorsVariety`: projecting `V_supp^Gb` onto the first `k` coordinates
  gives `V_minors` whenever `r < n`.
* `rank_submatrix_lt_of_mem_suppGbVariety_of_eq_zero`: if `(a, c) ∈ V_supp^Gb` and `c_{T₁} = 0`,
  then `(M_a)_{*, T₁}` has rank strictly less than `r`.
* `X_pow_mul_minorsIdeal_le_suppGbIdeal`: `C_T^(r + 1) * I_minors ⊆ I_supp^Gb` for every
  `T ∈ P_r(n)`.
* `vanishingIdeal_minorsVariety_eq_sup_frobenius`, `vanishingIdeal_zeroLocus_suppGbIdeal`,
  `colon_vanishingIdeal_suppGbVariety_eq_self`, `vanishingIdeal_suppGbVariety_eq_colon`,
  `vanishingIdeal_minorsVariety_eq_comap_vanishingIdeal`,
  `vanishingIdeal_minorsVariety_eq_colon_vanishingIdeal`,
  `vanishingIdeal_minorsVariety_eq_colon_frobenius`, `minorsIdeal_sup_frobenius_eq_colon_comap`:
  the finite-field Nullstellensatz and colon-ideal identities for `V_minors` and `V_supp^Gb`.
* `erratum_line583_counterexample`: genuine MinRank instance (`k = 1`, `m = 2`, `n = 2`, `r = 1`,
  `M 0 = I_2` over `ZMod 2`) showing `I(V_supp^Gb) ≠ I_supp^Gb ⊔ frobeniusVanishingIdeal`
  because `V_supp^Gb` excludes `Fq^k × {0}`.

## Source correspondence

* `Reg.tex`, Section 3.3 (and Theorem 1.1(3),
  ):
  - Proposition 3.5: `image_suppGbVariety_eq_minorsVariety`.
  - Proposition 3.6: `rank_submatrix_lt_of_mem_suppGbVariety_of_eq_zero`.
  - Proposition 3.7(1) & Theorem 1.1(3): `X_pow_mul_minorsIdeal_le_suppGbIdeal`.
  - Proposition 3.7(2) & Theorem 1.1(3): `vanishingIdeal_minorsVariety_eq_sup_frobenius`,
    `vanishingIdeal_zeroLocus_suppGbIdeal`, `vanishingIdeal_suppGbVariety_eq_colon`,
    `vanishingIdeal_minorsVariety_eq_colon_frobenius`,
    `vanishingIdeal_minorsVariety_eq_colon_vanishingIdeal`,
    `minorsIdeal_sup_frobenius_eq_colon_comap`.

## Formalization Notes

* `Reg.tex`, Proposition 3.7(2), line 583 states that `I(V_supp^Gb)` equals
  `I_supp^Gb + ⟨x_i^q - x_i, C_T^q - C_T⟩`, omitting the saturation by
  `⟨C_T : T ∈ P_r(n)⟩` forced by excluding `Fq^k × {0}` from `V_supp^Gb`. Disproved by
  `erratum_line583_counterexample` and repaired in `vanishingIdeal_suppGbVariety_eq_colon`.
-/

@[expose] public section

namespace Papers.arxiv_2609_07223

open Finset
open scoped Matrix

/-! ### 1. Projection of `V_supp^Gb` onto `V_minors` -/

section ProjectionAndRank

private lemma aeval_suppGbPoly {Fq : Type*} [CommRing Fq] {k m n : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) Fq) (r : ℕ) (z : SuppGbVar k n r → Fq)
    (i : Fin m) (S : Set.powersetCard (Fin n) (r + 1)) :
    MvPolynomial.aeval (R := Fq) z (suppGbPoly M r i S) =
      ∑ j ∈ S.val.attach,
        (-1 : Fq) ^ sgnFinset j.1 S.val * evalMatrix M (z ∘ Sum.inl) i j.1 *
          z (Sum.inr ⟨S.val.erase j.1, by
            rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem j.2, S.prop]
            simp⟩) := by
  rw [suppGbPoly_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_mul, map_pow, map_neg, map_one, suppGbIncl_def,
    MvPolynomial.aeval_rename, MvPolynomial.aeval_X]
  have hmx : MvPolynomial.aeval (R := Fq) (z ∘ Sum.inl) (mxMatrix M i j.1) =
      evalMatrix M (z ∘ Sum.inl) i j.1 :=
    congrArg (fun X : Matrix (Fin m) (Fin n) Fq ↦ X i j.1) (map_aeval_mxMatrix M (z ∘ Sum.inl))
  rw [hmx]

private lemma mem_zeroLocus_suppGbIdeal_iff {Fq : Type*} [Field Fq] {k m n : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) Fq) (r : ℕ) (z : SuppGbVar k n r → Fq) :
    z ∈ MvPolynomial.zeroLocus Fq (suppGbIdeal M r) ↔
      ∀ (i : Fin m) (S : Set.powersetCard (Fin n) (r + 1)),
        MvPolynomial.aeval (R := Fq) z (suppGbPoly M r i S) = 0 := by
  rw [suppGbIdeal_def, MvPolynomial.zeroLocus_span, Set.mem_ofPred_eq]
  refine ⟨fun hz i S ↦ hz _ ⟨(i, S), rfl⟩, ?_⟩
  rintro hz _ ⟨⟨i, S⟩, rfl⟩
  exact hz i S

private lemma sum_attach_insert {M : Type*} [AddCommMonoid M] {n r : ℕ}
    (T : Set.powersetCard (Fin n) r) {j : Fin n} (hj : j ∉ T.val)
    (f : Fin n → Set.powersetCard (Fin n) r → M) :
    (∑ x ∈ (⟨insert j T.val, by
        rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem hj, T.prop]⟩ :
        Set.powersetCard (Fin n) (r + 1)).val.attach,
      f x.1 ⟨(insert j T.val).erase x.1, by
        rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem x.2,
          Finset.card_insert_of_notMem hj, T.prop]; simp⟩) =
      f j T + ∑ l : Fin r,
        let eT := Set.powersetCard.ofFinEmbEquiv.symm T
        f (eT l) ⟨(insert j T.val).erase (eT l), by
          have hel : eT l ∈ T.val :=
            (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T (eT l)).mp ⟨l, rfl⟩
          rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem (Finset.mem_insert_of_mem hel),
            Finset.card_insert_of_notMem hj, T.prop]; simp⟩ := by
  classical
  let eT := Set.powersetCard.ofFinEmbEquiv.symm T
  let S : Set.powersetCard (Fin n) (r + 1) :=
    ⟨insert j T.val, by rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem hj, T.prop]⟩
  let j₀ : S.val := ⟨j, Finset.mem_insert_self j T.val⟩
  let hex (x : S.val) (hx : x ∈ S.val.attach.erase j₀) : ∃ l : Fin r, eT l = x.1 :=
    (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T x.1).mpr <| by
      have hx' := Finset.mem_erase.mp hx
      exact (Finset.mem_insert.mp x.2).resolve_left (fun he ↦ hx'.1 (Subtype.ext he))
  change ∑ x ∈ S.val.attach, f x.1 ⟨S.val.erase x.1, _⟩ = _
  rw [← Finset.add_sum_erase S.val.attach _ (Finset.mem_attach _ j₀)]
  congr 1
  · have hj_eq : (⟨S.val.erase j₀.1, by
          rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem j₀.2, S.prop]; simp⟩ :
          Set.powersetCard (Fin n) r) = T :=
      Subtype.ext (Finset.erase_insert hj)
    rw [hj_eq]
  · refine Finset.sum_bij (fun x hx ↦ (hex x hx).choose)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 : eT (hex x₁ hx₁).choose = x₁.1 := (hex x₁ hx₁).choose_spec
      have h2 : eT (hex x₂ hx₂).choose = x₂.1 := (hex x₂ hx₂).choose_spec
      exact Subtype.ext (h1.symm.trans ((congrArg eT heq).trans h2))
    · intro l _
      have hel : eT l ∈ T.val :=
        (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T (eT l)).mp ⟨l, rfl⟩
      have hne : (⟨eT l, Finset.mem_insert_of_mem hel⟩ : S.val) ≠ j₀ := by
        intro he
        have he' : eT l = j := congrArg Subtype.val he
        exact hj (he' ▸ hel)
      refine ⟨⟨eT l, Finset.mem_insert_of_mem hel⟩,
        Finset.mem_erase.mpr ⟨hne, Finset.mem_attach _ _⟩, ?_⟩
      apply eT.injective
      exact (hex _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_attach _ _⟩)).choose_spec
    · intro x hx
      have hspec : eT (hex x hx).choose = x.1 := (hex x hx).choose_spec
      congr 1
      · exact hspec.symm
      · exact Subtype.ext (congrArg S.val.erase hspec.symm)

private lemma exists_perm_ofFinEmbEquiv_of_injective_fin {p n : ℕ} (f : Fin p ↪ Fin n) :
    ∃ (T : Set.powersetCard (Fin n) p) (σ : Equiv.Perm (Fin p)),
      ⇑f = Set.powersetCard.ofFinEmbEquiv.symm T ∘ σ := by
  let s : Finset (Fin n) := Finset.univ.image f
  have hs : s.card = p := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_fin]
  have hmem (i : Fin p) : f i ∈ s := Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩
  let τ : Fin p ≃ s := Equiv.ofBijective (fun i ↦ ⟨f i, hmem i⟩)
    ⟨fun _ _ hij ↦ f.injective (congrArg Subtype.val hij), fun ⟨_, hy⟩ ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
      exact ⟨i, rfl⟩⟩
  refine ⟨⟨s, hs⟩, τ.trans (s.orderIsoOfFin hs).symm.toEquiv, funext fun i ↦ ?_⟩
  change f i = (s.orderIsoOfFin hs ((s.orderIsoOfFin hs).symm (τ i)) : Fin n)
  rw [OrderIso.apply_symm_apply]
  rfl

private lemma exists_linearIndependent_extend_add {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] {r₀ : ℕ} {v : Fin r₀ → V} (hv : LinearIndependent K v) :
    ∀ (d : ℕ), r₀ + d ≤ Module.finrank K V →
      ∃ w : Fin (r₀ + d) → V, LinearIndependent K w ∧
        ∀ i : Fin r₀, w (Fin.castLE (Nat.le_add_right r₀ d) i) = v i
  | 0, _ => ⟨v, hv, fun i ↦ congrArg v (Fin.ext rfl)⟩
  | d + 1, hd => by
    obtain ⟨w', hw', hweq⟩ :=
      exists_linearIndependent_extend_add hv d (Nat.le_trans (Nat.le_succ _) hd)
    have hlt : r₀ + d < Module.finrank K V := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hd
    obtain ⟨x, hx⟩ := exists_linearIndependent_snoc_of_lt_finrank hw' hlt
    refine ⟨Fin.snoc w' x, hx, fun i ↦ ?_⟩
    have hcast : Fin.castLE (Nat.le_add_right r₀ (d + 1)) i =
        (Fin.castLE (Nat.le_add_right r₀ d) i).castSucc := Fin.ext rfl
    rw [hcast, Fin.snoc_castSucc, hweq]

private lemma exists_linearIndependent_extend_fin {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] {r₀ r : ℕ} (hr₀ : r₀ ≤ r) (hr : r ≤ Module.finrank K V)
    {v : Fin r₀ → V} (hv : LinearIndependent K v) :
    ∃ w : Fin r → V, LinearIndependent K w ∧ ∀ i : Fin r₀, w (Fin.castLE hr₀ i) = v i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr₀
  exact exists_linearIndependent_extend_add hv d hr

private lemma det_cons_submatrix_eq_sum_gb {S_ring : Type*} [CommRing S_ring] {n r : ℕ}
    (row : Fin n → S_ring) (W : Matrix (Fin r) (Fin n) S_ring)
    (S : Set.powersetCard (Fin n) (r + 1)) :
    ((Matrix.of fun (a : Fin (r + 1)) ↦
      if h : a = 0 then row else W (a.pred h)).submatrix id
      (Set.powersetCard.ofFinEmbEquiv.symm S)).det =
    ∑ j ∈ S.val.attach,
      (-1 : S_ring) ^ sgnFinset j.1 S.val * row j.1 *
        (W.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm
          ⟨S.val.erase j.1, by
            rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem j.2, S.prop]
            simp⟩)).det := by
  let e : Fin (r + 1) ↪o Fin n := Set.powersetCard.ofFinEmbEquiv.symm S
  rw [Matrix.det_succ_row_zero]
  refine Finset.sum_bij (fun k _ ↦ ⟨e k, by
    simpa [e, Set.powersetCard.ofFinEmbEquiv_symm_apply] using
      Finset.orderEmbOfFin_mem S.val S.prop k⟩)
    (fun _ _ ↦ Finset.mem_attach _ _) ?_ ?_ ?_
  · intro _ _ _ _ heq
    exact e.injective (congrArg Subtype.val heq)
  · rintro ⟨j, hj⟩ _
    have hj' : j ∈ Set.range e :=
      (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S j).mpr hj
    rcases hj' with ⟨k, rfl⟩
    exact ⟨k, Finset.mem_univ k, Subtype.ext rfl⟩
  · intro k _
    have hsgn : sgnFinset (e k) S.val = k.val := sgnFinset_ofFinEmbEquiv_symm S k
    have hek : e k ∈ S.val := by
      simpa [e, Set.powersetCard.ofFinEmbEquiv_symm_apply] using
        Finset.orderEmbOfFin_mem S.val S.prop k
    have he_sub : (fun l : Fin r ↦ e (k.succAbove l)) =
        Set.powersetCard.ofFinEmbEquiv.symm
          ⟨S.val.erase (e k), by
            rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem hek, S.prop]; simp⟩ := by
      rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
      refine Finset.orderEmbOfFin_unique _ (fun l ↦ ?_)
        (e.strictMono.comp (Fin.strictMono_succAbove k))
      rw [Finset.mem_erase]
      refine ⟨fun h ↦ k.succAbove_ne l (e.injective h), ?_⟩
      simpa [e, Set.powersetCard.ofFinEmbEquiv_symm_apply] using
        Finset.orderEmbOfFin_mem S.val S.prop (k.succAbove l)
    have hmat : (((Matrix.of fun (a : Fin (r + 1)) ↦
          if h : a = 0 then row else W (a.pred h)).submatrix id e).submatrix
          Fin.succ k.succAbove) =
        W.submatrix id
          (Set.powersetCard.ofFinEmbEquiv.symm
            ⟨S.val.erase (e k), by
              rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem hek, S.prop]; simp⟩) := by
      ext a l
      simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply,
        dite_eq_right (Fin.succ_ne_zero a), Fin.pred_succ]
      exact congrArg (W a) (congrFun he_sub l)
    rw [hsgn, hmat]
    simp [e, mul_assoc]

private lemma mem_minorsVariety_of_mem_suppGbVariety {Fq : Type*} [Field Fq] {k m n : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) Fq) {r : ℕ} {z : SuppGbVar k n r → Fq}
    (hz : z ∈ suppGbVariety M r) : z ∘ Sum.inl ∈ minorsVariety M r := by
  classical
  rw [mem_minorsVariety_iff_rank_le]
  have hne : ∃ T₁ : Set.powersetCard (Fin n) r, z (Sum.inr T₁) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hz.2 hc
  obtain ⟨T₁, hT₁⟩ := hne
  let A : Matrix (Fin m) (Fin n) Fq := evalMatrix M (z ∘ Sum.inl)
  let e₁ : Fin r ↪o Fin n := Set.powersetCard.ofFinEmbEquiv.symm T₁
  let B : Matrix (Fin m) (Fin r) Fq := A.submatrix id e₁
  have hcol : ∀ j : Fin n, ∃ u : Fin r → Fq, ∀ i : Fin m, A i j = ∑ l : Fin r, B i l * u l := by
    intro j
    by_cases hj : j ∈ T₁.val
    · obtain ⟨l₀, hl₀⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T₁ j).mpr hj
      refine ⟨fun l ↦ if l = l₀ then 1 else 0, fun i ↦ ?_⟩
      rw [Finset.sum_eq_single l₀]
      · dsimp only
        rw [ite_eq_left rfl]
        change A i j = A i (e₁ l₀) * 1
        rw [mul_one, show e₁ l₀ = j from hl₀]
      · intro l _ hl
        simp [hl]
      · intro hl₀'
        exact absurd (Finset.mem_univ l₀) hl₀'
    · let S : Set.powersetCard (Fin n) (r + 1) :=
        ⟨insert j T₁.val, by
          rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem hj, T₁.prop]⟩
      let s_j : Fq := (-1 : Fq) ^ sgnFinset j S.val
      have hs_sq : s_j * s_j = 1 := by
        dsimp only [s_j]
        rw [← pow_add, ← two_mul, pow_mul]
        simp
      refine ⟨fun l ↦ -(s_j * (z (Sum.inr T₁))⁻¹ * (-1 : Fq) ^ sgnFinset (e₁ l) S.val *
          z (Sum.inr ⟨S.val.erase (e₁ l), by
            have hel : e₁ l ∈ T₁.val :=
              (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T₁ (e₁ l)).mp ⟨l, rfl⟩
            rw [Set.powersetCard.mem_iff,
              Finset.card_erase_of_mem (Finset.mem_insert_of_mem hel), S.prop]
            simp⟩)), fun i ↦ ?_⟩
      have hS := (mem_zeroLocus_suppGbIdeal_iff M r z).mp hz.1 i S
      rw [aeval_suppGbPoly] at hS
      let f : Fin n → Set.powersetCard (Fin n) r → Fq := fun y T' ↦
        (-1 : Fq) ^ sgnFinset y S.val * A i y * z (Sum.inr T')
      have hS' : (∑ x ∈ S.val.attach, f x.1 ⟨S.val.erase x.1, by
            rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem x.2, S.prop]; simp⟩) = 0 := hS
      rw [sum_attach_insert T₁ hj f] at hS'
      have hmul := congrArg (s_j * (z (Sum.inr T₁))⁻¹ * ·) hS'
      simp only [mul_zero] at hmul
      have hlin : s_j * (z (Sum.inr T₁))⁻¹ * (s_j * A i j * z (Sum.inr T₁)) = A i j := by
        calc s_j * (z (Sum.inr T₁))⁻¹ * (s_j * A i j * z (Sum.inr T₁))
            = (s_j * s_j) * (z (Sum.inr T₁) * (z (Sum.inr T₁))⁻¹) * A i j := by ring
          _ = 1 * 1 * A i j := by rw [hs_sq, mul_inv_cancel₀ hT₁]
          _ = A i j := by ring
      rw [mul_add, hlin, Finset.mul_sum] at hmul
      rw [eq_neg_of_add_eq_zero_left hmul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [B, Matrix.submatrix_apply, id_eq]
      ring
  choose u hu using hcol
  let U : Matrix (Fin r) (Fin n) Fq := Matrix.of fun l j ↦ u j l
  have hAU : A = B * U := by
    ext i j
    rw [Matrix.mul_apply, hu j i]
    rfl
  calc A.rank = (B * U).rank := by rw [hAU]
    _ ≤ B.rank := Matrix.rank_mul_le_left B U
    _ ≤ Fintype.card (Fin r) := B.rank_le_card_width
    _ = r := Fintype.card_fin r

private lemma mem_image_suppGbVariety_of_mem_minorsVariety {Fq : Type*} [Field Fq] {k m n : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) Fq) {r : ℕ} (hrn : r < n) {a : Fin k → Fq}
    (ha : a ∈ minorsVariety M r) :
    a ∈ (fun z : SuppGbVar k n r → Fq ↦ z ∘ Sum.inl) '' suppGbVariety M r := by
  classical
  rw [mem_minorsVariety_iff_rank_le] at ha
  let A : Matrix (Fin m) (Fin n) Fq := evalMatrix M a
  let V : Submodule Fq (Fin n → Fq) := Submodule.span Fq (Set.range A.row)
  have hfin : Module.finrank Fq V = A.rank := by
    rw [← Matrix.rank_transpose A, Matrix.rank_eq_finrank_span_cols]
    rfl
  let r₀ : ℕ := Module.finrank Fq V
  have hr₀ : r₀ ≤ r := by simpa [r₀, hfin] using ha
  let bV : Module.Basis (Fin r₀) Fq V := Module.finBasis Fq V
  let v₀ : Fin r₀ → (Fin n → Fq) := fun i ↦ (bV i).1
  have hv₀ : LinearIndependent Fq v₀ :=
    bV.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
  have hr_le : r ≤ Module.finrank Fq (Fin n → Fq) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    exact hrn.le
  obtain ⟨w, hw, hw_ext⟩ := exists_linearIndependent_extend_fin hr₀ hr_le hv₀
  let W : Matrix (Fin r) (Fin n) Fq := Matrix.of w
  have hw_row : LinearIndependent Fq W.row := hw
  obtain ⟨e, he⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp hw_row
  obtain ⟨T₀, σ, he_eq⟩ := exists_perm_ofFinEmbEquiv_of_injective_fin e
  let c : Set.powersetCard (Fin n) r → Fq :=
    fun T ↦ (W.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm T)).det
  have hcT₀ : c T₀ ≠ 0 := by
    intro h0
    have hsub : W.submatrix id e =
        (W.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm T₀)).submatrix id σ := by
      ext i j
      simp [he_eq]
    dsimp only [c] at h0
    rw [hsub, Matrix.det_permute', h0, mul_zero] at he
    exact he rfl
  let z : SuppGbVar k n r → Fq := Sum.elim a c
  refine ⟨z, ⟨?_, ?_⟩, rfl⟩
  · rw [mem_zeroLocus_suppGbIdeal_iff]
    intro i S
    have hrow_mem : A.row i ∈ V := Submodule.subset_span ⟨i, rfl⟩
    have hrepr : A.row i = ∑ l : Fin r₀, bV.repr ⟨A.row i, hrow_mem⟩ l • v₀ l := by
      have hsum : ((∑ l : Fin r₀, bV.repr ⟨A.row i, hrow_mem⟩ l • bV l : V) : Fin n → Fq) =
          A.row i := congrArg Subtype.val (bV.sum_repr ⟨A.row i, hrow_mem⟩)
      conv_lhs => rw [← hsum]
      simp only [Submodule.coe_sum, SetLike.val_smul, v₀]
    let α : Fin r → Fq := fun l ↦
      if hl : l.val < r₀ then bV.repr ⟨A.row i, hrow_mem⟩ ⟨l.val, hl⟩ else 0
    have hrow_w : A.row i = ∑ l : Fin r, α l • w l := by
      rw [hrepr, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin r ↦ l.val < r₀)]
      have hzero : (∑ l ∈ Finset.univ.filter (fun l : Fin r ↦ ¬ l.val < r₀),
          α l • w l) = 0 := by
        refine Finset.sum_eq_zero fun l hl ↦ ?_
        rw [Finset.mem_filter] at hl
        simp [α, hl.2]
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun l _ ↦ Fin.castLE hr₀ l) ?_ ?_ ?_ ?_
      · intro l _
        simp [l.isLt]
      · intro l₁ _ l₂ _ h
        exact Fin.ext (Fin.mk.inj h)
      · intro l hl
        rw [Finset.mem_filter] at hl
        exact ⟨⟨l.val, hl.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro l _
        simp only [α, Fin.val_castLE, dite_eq_left l.isLt, Fin.eta]
        rw [hw_ext l]
    let eS := Set.powersetCard.ofFinEmbEquiv.symm S
    let Wi : Matrix (Fin (r + 1)) (Fin n) Fq :=
      Matrix.of fun a' ↦ if h : a' = 0 then A.row i else W (a'.pred h)
    let M_mat : Matrix (Fin (r + 1)) (Fin (r + 1)) Fq := (Wi.submatrix id eS)ᵀ
    let u : Fin (r + 1) → Fin r → Fq := fun a' l ↦
      if ha' : a' = 0 then α l else if a'.pred ha' = l then 1 else 0
    have hM_det : M_mat.det = 0 := by
      refine det_eq_zero_of_eq_sum_mul (Nat.lt_succ_self r) M_mat (fun l j ↦ W l (eS j)) u ?_
      intro j a'
      simp only [M_mat, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Wi, Matrix.of_apply]
      by_cases ha' : a' = 0
      · subst ha'
        have hpt := congrFun hrow_w (eS j)
        simp only [Matrix.row_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hpt
        simpa [u, W] using hpt
      · simp [u, dite_eq_right ha']
    have hWi_det : (Wi.submatrix id eS).det = 0 := by
      rw [← Matrix.det_transpose (Wi.submatrix id eS)]
      exact hM_det
    rw [aeval_suppGbPoly]
    change ∑ j ∈ S.val.attach, (-1 : Fq) ^ sgnFinset j.1 S.val * A.row i j.1 *
        (W.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm ⟨S.val.erase j.1, by
          rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem j.2, S.prop]; simp⟩)).det = 0
    rw [← det_cons_submatrix_eq_sum_gb (A.row i) W S]
    exact hWi_det
  · intro hc
    exact hcT₀ (hc T₀)

/-- Projecting `V_supp^Gb` onto the first `k` coordinates yields `V_minors` whenever `r < n`. -/
theorem image_suppGbVariety_eq_minorsVariety {Fq : Type*} [Field Fq] {k m n : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) Fq) {r : ℕ} (hrn : r < n) :
    (fun z : SuppGbVar k n r → Fq ↦ z ∘ Sum.inl) '' suppGbVariety M r = minorsVariety M r := by
  ext a
  refine ⟨?_, mem_image_suppGbVariety_of_mem_minorsVariety M hrn⟩
  rintro ⟨z, hz, rfl⟩
  exact mem_minorsVariety_of_mem_suppGbVariety M hz

end ProjectionAndRank

/-! ### 2. Rank-Deficient Submatrices from Vanishing Coordinates -/

section VanishingCoordinateRank

/-- If `(a, c) ∈ V_supp^Gb` and `c_{T₁} = 0` for some `T₁ ∈ P_r(n)`, then the column submatrix
`(M_a)_{*, T₁}` has rank strictly less than `r`. -/
theorem rank_submatrix_lt_of_mem_suppGbVariety_of_eq_zero {Fq : Type*} [Field Fq] {k m n : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) Fq) {r : ℕ} {z : SuppGbVar k n r → Fq}
    (hz : z ∈ suppGbVariety M r) (T₁ : Set.powersetCard (Fin n) r)
    (hT₁ : z (Sum.inr T₁) = 0) :
    ((evalMatrix M (z ∘ Sum.inl)).submatrix id
      (Set.powersetCard.ofFinEmbEquiv.symm T₁)).rank < r := by
  classical
  let A : Matrix (Fin m) (Fin n) Fq := evalMatrix M (z ∘ Sum.inl)
  let e₁ : Fin r ↪o Fin n := Set.powersetCard.ofFinEmbEquiv.symm T₁
  let B : Matrix (Fin m) (Fin r) Fq := A.submatrix id e₁
  by_contra hlt
  change ¬ B.rank < r at hlt
  have hrank : B.rank = Fintype.card (Fin r) := by
    have hle := B.rank_le_card_width
    rw [Fintype.card_fin] at hle ⊢
    omega
  have hinj : Function.Injective B.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective B).mp hrank
  have hzero : ∀ (d : ℕ) (T : Set.powersetCard (Fin n) r),
      (T.val \ T₁.val).card = d → z (Sum.inr T) = 0 := by
    intro d
    induction d with
    | zero =>
      intro T hd
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hd
      have hT_eq : T = T₁ :=
        Subtype.ext (Finset.eq_of_subset_of_card_le hd (by rw [T.prop, T₁.prop]))
      simpa [hT_eq] using hT₁
    | succ d ih =>
      intro T hd
      have hcard_comm : (T₁.val \ T.val).card = (T.val \ T₁.val).card := by
        have h1 := Finset.card_sdiff_add_card_inter T₁.val T.val
        have h2 := Finset.card_sdiff_add_card_inter T.val T₁.val
        rw [Finset.inter_comm T₁.val T.val] at h1
        rw [T₁.prop] at h1
        rw [T.prop] at h2
        omega
      have hne : (T₁.val \ T.val).Nonempty := by
        rw [← Finset.card_pos, hcard_comm, hd]
        exact Nat.succ_pos d
      obtain ⟨j, hj⟩ := hne
      rw [Finset.mem_sdiff] at hj
      rcases hj with ⟨hjT₁, hjT⟩
      let S : Set.powersetCard (Fin n) (r + 1) :=
        ⟨insert j T.val, by
          rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem hjT, T.prop]⟩
      have h_ih : ∀ x ∈ S.val, x ∉ T₁.val →
          ∀ (pf : (S.val.erase x).card = r), z (Sum.inr ⟨S.val.erase x, pf⟩) = 0 := by
        intro x hx hxT₁ pf
        have hx_ne : x ≠ j := fun h ↦ hxT₁ (h ▸ hjT₁)
        have hxT : x ∈ T.val := (Finset.mem_insert.mp hx).resolve_left hx_ne
        have hsdiff : (S.val.erase x) \ T₁.val = (T.val \ T₁.val).erase x := by
          ext y
          simp only [Finset.mem_sdiff, Finset.mem_erase, S, Finset.mem_insert]
          by_cases hyj : y = j
          · subst hyj
            simp [hjT₁]
          · simp [hyj, and_assoc]
        refine ih ⟨S.val.erase x, pf⟩ ?_
        rw [hsdiff, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hxT, hxT₁⟩), hd]
        simp
      let v : Fin r → Fq := fun k ↦
        if hk : e₁ k ∈ S.val then
          (-1 : Fq) ^ sgnFinset (e₁ k) S.val *
            z (Sum.inr ⟨S.val.erase (e₁ k), by
              rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem hk, S.prop]; simp⟩)
        else 0
      have hmul : B.mulVec v = 0 := by
        ext i
        have hS := (mem_zeroLocus_suppGbIdeal_iff M r z).mp hz.1 i S
        rw [aeval_suppGbPoly] at hS
        have hS_filt :
            (∑ x ∈ S.val.attach,
              (-1 : Fq) ^ sgnFinset x.1 S.val * A i x.1 *
                z (Sum.inr ⟨S.val.erase x.1, by
                  rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem x.2, S.prop]; simp⟩)) =
            ∑ x ∈ S.val.attach.filter (fun x : S.val ↦ x.1 ∈ T₁.val),
              (-1 : Fq) ^ sgnFinset x.1 S.val * A i x.1 *
                z (Sum.inr ⟨S.val.erase x.1, by
                  rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem x.2, S.prop]; simp⟩) := by
          rw [← Finset.sum_filter_add_sum_filter_not S.val.attach (fun x : S.val ↦ x.1 ∈ T₁.val)]
          have h0 :
              (∑ x ∈ S.val.attach.filter (fun x : S.val ↦ x.1 ∉ T₁.val),
                (-1 : Fq) ^ sgnFinset x.1 S.val * A i x.1 *
                  z (Sum.inr ⟨S.val.erase x.1, by
                    rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem x.2, S.prop]
                    simp⟩)) = 0 := by
            refine Finset.sum_eq_zero fun x hx ↦ ?_
            rw [Finset.mem_filter] at hx
            have hz_x := h_ih x.1 x.2 hx.2 (by
              rw [Finset.card_erase_of_mem x.2, S.prop]
              simp)
            rw [hz_x, mul_zero]
          rw [h0, add_zero]
        have hB_filt :
            (B.mulVec v) i =
              ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ e₁ k ∈ S.val), B i k * v k := by
          change ∑ k : Fin r, B i k * v k = _
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin r ↦ e₁ k ∈ S.val)]
          have h0 : (∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ e₁ k ∉ S.val), B i k * v k) = 0 := by
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            rw [Finset.mem_filter] at hk
            simp [v, hk.2]
          rw [h0, add_zero]
        have hbij :
            (∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ e₁ k ∈ S.val), B i k * v k) =
            ∑ x ∈ S.val.attach.filter (fun x : S.val ↦ x.1 ∈ T₁.val),
              (-1 : Fq) ^ sgnFinset x.1 S.val * A i x.1 *
                z (Sum.inr ⟨S.val.erase x.1, by
                  rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem x.2, S.prop]; simp⟩) := by
          refine Finset.sum_bij (fun k hk ↦ ⟨e₁ k, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
          · intro k _
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_attach _ _,
              (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T₁ (e₁ k)).mp ⟨k, rfl⟩⟩
          · intro k₁ _ k₂ _ heq
            exact e₁.injective (Subtype.mk.inj heq)
          · intro x hx
            rw [Finset.mem_filter] at hx
            obtain ⟨k, hk⟩ :=
              (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T₁ x.1).mpr hx.2
            refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.symm ▸ x.2⟩, ?_⟩
            exact Subtype.ext hk
          · intro k hk
            have hkS : e₁ k ∈ S.val := (Finset.mem_filter.mp hk).2
            simp only [B, Matrix.submatrix_apply, id_eq, v, dite_eq_left hkS]
            ring
        rw [hB_filt, hbij, ← hS_filt]
        exact hS
      have hv0 : v = 0 := hinj (hmul.trans (Matrix.mulVec_zero B).symm)
      obtain ⟨k₀, hk₀⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T₁ j).mpr hjT₁
      change e₁ k₀ = j at hk₀
      have hvk₀ := congrFun hv0 k₀
      have hjS : e₁ k₀ ∈ S.val := hk₀.symm ▸ Finset.mem_insert_self j T.val
      simp only [v, dite_eq_left hjS, Pi.zero_apply] at hvk₀
      have hsgn_ne : ((-1 : Fq) ^ sgnFinset (e₁ k₀) S.val) ≠ 0 :=
        pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
      have hz0 : z (Sum.inr ⟨S.val.erase (e₁ k₀), by
            rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem hjS, S.prop]; simp⟩) = 0 :=
        (mul_eq_zero.mp hvk₀).resolve_left hsgn_ne
      have hT_eq : (⟨S.val.erase (e₁ k₀), by
            rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem hjS, S.prop]; simp⟩ :
            Set.powersetCard (Fin n) r) = T :=
        Subtype.ext (by simp [S, hk₀, Finset.erase_insert hjT])
      simpa [hT_eq] using hz0
  exact hz.2 fun T ↦ hzero (T.val \ T₁.val).card T rfl

end VanishingCoordinateRank

/-! ### 3. Ideal Containment `C_T^(r + 1) * I_minors ⊆ I_supp^Gb` -/

section IdealContainment

/-- For any `T ∈ P_r(n)` and `p ∈ I_minors`, `C_T ^ (r + 1) * p` belongs to `I_supp^Gb`. -/
theorem X_pow_mul_minorsIdeal_le_suppGbIdeal {Fq : Type*} [CommRing Fq] {k m n : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) Fq) (r : ℕ) (T : Set.powersetCard (Fin n) r)
    {p : MvPolynomial (Fin k) Fq} (hp : p ∈ minorsIdeal M r) :
    MvPolynomial.X (Sum.inr T) ^ (r + 1) * suppGbIncl Fq k n r p ∈ suppGbIdeal M r := by
  classical
  let Rgb := MvPolynomial (SuppGbVar k n r) Fq
  let CT : Rgb := MvPolynomial.X (Sum.inr T)
  let XM : Matrix (Fin m) (Fin n) Rgb := (mxMatrix M).map (suppGbIncl Fq k n r)
  let eT : Fin r ↪o Fin n := Set.powersetCard.ofFinEmbEquiv.symm T
  let J : Ideal (MvPolynomial (Fin k) Fq) :=
    ((suppGbIdeal M r).colon ({CT ^ (r + 1)} : Set Rgb)).comap (suppGbIncl Fq k n r).toRingHom
  suffices hle : minorsIdeal M r ≤ J by
    have hmem := hle hp
    rwa [Ideal.mem_comap, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at hmem
  rw [minorsIdeal_def, minorsIdealOfRank_def, Ideal.span_le]
  rintro _ ⟨⟨S₁, S₂⟩, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap, Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
  dsimp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have hmap_det : suppGbIncl Fq k n r (submatrixMinor (mxMatrix M) S₁ S₂) =
      submatrixMinor XM S₁ S₂ :=
    map_submatrixMinor (suppGbIncl Fq k n r).toRingHom (mxMatrix M) S₁ S₂
  rw [hmap_det, submatrixMinor_def]
  let e₁ : Fin (r + 1) ↪o Fin m := Set.powersetCard.ofFinEmbEquiv.symm S₁
  let e₂ : Fin (r + 1) ↪o Fin n := Set.powersetCard.ofFinEmbEquiv.symm S₂
  let s : Finset (Fin (r + 1)) := Finset.univ.filter (fun b ↦ e₂ b ∉ T.val)
  let D : Matrix (Fin (r + 1)) (Fin (r + 1)) Rgb :=
    Matrix.diagonal (fun b ↦ if b ∈ s then CT else 1)
  let A₁ : Matrix (Fin (r + 1)) (Fin (r + 1)) Rgb := (XM.submatrix e₁ e₂) * D
  have hD_det : D.det = CT ^ s.card := by
    rw [Matrix.det_diagonal, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    simp [s]
  have hA₁_det : A₁.det = (XM.submatrix e₁ e₂).det * CT ^ s.card := by
    rw [Matrix.det_mul, hD_det]
  let u_notMem : (j : Fin n) → j ∉ T.val → Fin r → Rgb := fun j hj l ↦
    let Sj : Finset (Fin n) := insert j T.val
    let sj : Rgb := (-1 : Rgb) ^ sgnFinset j Sj
    (-sj) * (-1 : Rgb) ^ sgnFinset (eT l) Sj *
      MvPolynomial.X (Sum.inr ⟨Sj.erase (eT l), by
        have hel : eT l ∈ T.val :=
          (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T (eT l)).mp ⟨l, rfl⟩
        have hcard : Sj.card = r + 1 := by
          rw [Finset.card_insert_of_notMem hj, T.prop]
        rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem (Finset.mem_insert_of_mem hel),
          hcard]
        simp⟩)
  have hcol_rel (i : Fin m) (j : Fin n) (hj : j ∉ T.val) :
      CT * XM i j =
        (∑ l : Fin r, u_notMem j hj l * XM i (eT l)) +
          (-1 : Rgb) ^ sgnFinset j (insert j T.val) *
            suppGbPoly M r i ⟨insert j T.val, by
              rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem hj, T.prop]⟩ := by
    let S : Set.powersetCard (Fin n) (r + 1) :=
      ⟨insert j T.val, by rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem hj, T.prop]⟩
    let sj : Rgb := (-1 : Rgb) ^ sgnFinset j S.val
    have hsj_sq : sj * sj = 1 := by
      dsimp only [sj]
      rw [← pow_add, ← two_mul, pow_mul]
      simp
    let f : Fin n → Set.powersetCard (Fin n) r → Rgb := fun y T' ↦
      (-1 : Rgb) ^ sgnFinset y S.val * XM i y * MvPolynomial.X (Sum.inr T')
    have hpoly : suppGbPoly M r i S =
        sj * XM i j * CT +
          ∑ l : Fin r, (-1 : Rgb) ^ sgnFinset (eT l) S.val * XM i (eT l) *
            MvPolynomial.X (Sum.inr ⟨S.val.erase (eT l), by
              have hel : eT l ∈ T.val :=
                (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T (eT l)).mp ⟨l, rfl⟩
              rw [Set.powersetCard.mem_iff,
                Finset.card_erase_of_mem (Finset.mem_insert_of_mem hel), S.prop]
              simp⟩) := by
      change ∑ x ∈ S.val.attach, f x.1 ⟨S.val.erase x.1, by
          rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem x.2, S.prop]; simp⟩ = _
      rw [sum_attach_insert T hj f]
    have hmul := congrArg (sj * ·) hpoly
    rw [mul_add, ← mul_assoc, ← mul_assoc, hsj_sq, one_mul, Finset.mul_sum] at hmul
    have hsum_eq : sj * suppGbPoly M r i S = CT * XM i j +
        ∑ l : Fin r, sj * ((-1 : Rgb) ^ sgnFinset (eT l) S.val * XM i (eT l) *
          MvPolynomial.X (Sum.inr ⟨S.val.erase (eT l), by
            have hel : eT l ∈ T.val :=
              (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T (eT l)).mp ⟨l, rfl⟩
            rw [Set.powersetCard.mem_iff,
              Finset.card_erase_of_mem (Finset.mem_insert_of_mem hel), S.prop]
            simp⟩)) := by
      rw [hmul, mul_comm CT (XM i j)]
    have heq := eq_neg_add_of_add_eq ((add_comm _ (CT * XM i j)).trans hsum_eq.symm)
    rw [heq, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [u_notMem, S]
    ring
  let b_vec : Fin r → (Fin (r + 1) → Rgb) := fun l a ↦ XM (e₁ a) (eT l)
  let u : Fin (r + 1) → Fin r → Rgb := fun b l ↦
    if hb : e₂ b ∈ T.val then (if eT l = e₂ b then 1 else 0) else u_notMem (e₂ b) hb l
  let A : Matrix (Fin (r + 1)) (Fin (r + 1)) Rgb :=
    Matrix.of fun a b ↦ ∑ l : Fin r, u b l * b_vec l a
  let c_err : Fin (r + 1) → (Fin (r + 1) → Rgb) := fun b a ↦
    if hb : e₂ b ∈ T.val then 0
    else (-1 : Rgb) ^ sgnFinset (e₂ b) (insert (e₂ b) T.val) *
      suppGbPoly M r (e₁ a) ⟨insert (e₂ b) T.val, by
        rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem hb, T.prop]⟩
  have hA_col : ∀ b : Fin (r + 1), Aᵀ b = ∑ l : Fin r, u b l • b_vec l := by
    intro b
    ext a
    simp [A, Finset.sum_apply, smul_eq_mul]
  have hA₁_mem : ∀ b ∈ s, ∀ a : Fin (r + 1), A₁ a b = A a b + c_err b a := by
    intro b hb a
    have hnot : e₂ b ∉ T.val := (Finset.mem_filter.mp hb).2
    have hA₁_entry : A₁ a b = CT * XM (e₁ a) (e₂ b) := by
      simp [A₁, D, Matrix.mul_diagonal, hb, mul_comm]
    rw [hA₁_entry, hcol_rel (e₁ a) (e₂ b) hnot]
    simp [A, u, b_vec, c_err, dite_eq_right hnot]
  have hA₁_notMem : ∀ b ∉ s, ∀ a : Fin (r + 1), A₁ a b = A a b := by
    intro b hb a
    have hmem : e₂ b ∈ T.val := by
      by_contra hc
      exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
    have hA₁_entry : A₁ a b = XM (e₁ a) (e₂ b) := by
      simp [A₁, D, Matrix.mul_diagonal, hb]
    obtain ⟨l₀, hl₀⟩ :=
      (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T (e₂ b)).mpr hmem
    change eT l₀ = e₂ b at hl₀
    rw [hA₁_entry]
    simp only [A, Matrix.of_apply, u, dite_eq_left hmem, b_vec]
    rw [Finset.sum_eq_single l₀]
    · simp [hl₀]
    · intro l _ hl
      have hne : eT l ≠ e₂ b := fun h ↦ hl (eT.injective (h.trans hl₀.symm))
      simp [hne]
    · intro hl₀'
      exact absurd (Finset.mem_univ l₀) hl₀'
  have hdet_mem : A₁.det ∈ ⨆ b ∈ s, vecEntryIdeal (c_err b) :=
    det_add_cols_mem_biSup_vecEntryIdeal (Nat.lt_succ_self r) A A₁ b_vec u hA_col s c_err
      hA₁_mem hA₁_notMem
  have hle : (⨆ b ∈ s, vecEntryIdeal (c_err b)) ≤ suppGbIdeal M r := by
    refine iSup₂_le fun b hb ↦ ?_
    rw [vecEntryIdeal_le_iff]
    intro a
    have hnot : e₂ b ∉ T.val := (Finset.mem_filter.mp hb).2
    simp only [c_err, dite_eq_right hnot]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨(e₁ a, _), rfl⟩)
  have hA₁_ideal : A₁.det ∈ suppGbIdeal M r := hle hdet_mem
  have hcard : s.card ≤ r + 1 := by
    calc s.card ≤ (Finset.univ : Finset (Fin (r + 1))).card := Finset.card_filter_le _ _
      _ = r + 1 := Finset.card_fin (r + 1)
  have hpow : CT ^ (r + 1) = CT ^ (r + 1 - s.card) * CT ^ s.card := by
    rw [← pow_add, Nat.sub_add_cancel hcard]
  rw [hpow, mul_assoc, mul_comm (CT ^ s.card), ← hA₁_det]
  exact Ideal.mul_mem_left _ _ hA₁_ideal

end IdealContainment

/-! ### 4. Vanishing Ideals, Nullstellensatz, and Counterexample -/

section VanishingIdealsAndErratum

/-- Over a finite field `Fq`, `I(V_minors) = I_minors + ⟨x_i^q - x_i⟩`. -/
theorem vanishingIdeal_minorsVariety_eq_sup_frobenius {Fq : Type*} [Field Fq] [Finite Fq]
    {k m n : ℕ} (M : Fin k → Matrix (Fin m) (Fin n) Fq) (r : ℕ) :
    MvPolynomial.vanishingIdeal Fq (minorsVariety M r) =
      minorsIdeal M r ⊔ MvPolynomial.frobeniusVanishingIdeal Fq (Fin k) :=
  MvPolynomial.vanishingIdeal_zeroLocus_eq_sup_frobeniusVanishingIdeal (minorsIdeal M r)

/-- Over a finite field `Fq`, `I(V(I_supp^Gb)) = I_supp^Gb + ⟨x_i^q - x_i, C_T^q - C_T⟩`. -/
theorem vanishingIdeal_zeroLocus_suppGbIdeal {Fq : Type*} [Field Fq] [Finite Fq]
    {k m n : ℕ} (M : Fin k → Matrix (Fin m) (Fin n) Fq) (r : ℕ) :
    MvPolynomial.vanishingIdeal Fq (MvPolynomial.zeroLocus Fq (suppGbIdeal M r)) =
      suppGbIdeal M r ⊔ MvPolynomial.frobeniusVanishingIdeal Fq (SuppGbVar k n r) :=
  MvPolynomial.vanishingIdeal_zeroLocus_eq_sup_frobeniusVanishingIdeal (suppGbIdeal M r)

/-- Colon stability of `I(V_supp^Gb)`: `(I(V_supp^Gb) : ⟨C_T : T ∈ P_r(n)⟩) = I(V_supp^Gb)`. -/
theorem colon_vanishingIdeal_suppGbVariety_eq_self {Fq : Type*} [Field Fq] {k m n : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) Fq) (r : ℕ) :
    (MvPolynomial.vanishingIdeal Fq (suppGbVariety M r)).colon
        (Ideal.span (Set.range fun T : Set.powersetCard (Fin n) r ↦
          (MvPolynomial.X (Sum.inr T) : MvPolynomial (SuppGbVar k n r) Fq))) =
      MvPolynomial.vanishingIdeal Fq (suppGbVariety M r) := by
  refine le_antisymm ?_ Ideal.le_colon
  intro f hf
  rw [Ideal.colon_span, Submodule.mem_colon] at hf
  rw [MvPolynomial.mem_vanishingIdeal_iff]
  intro z hz
  have hne : ∃ T : Set.powersetCard (Fin n) r, z (Sum.inr T) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hz.2 hc
  obtain ⟨T, hT⟩ := hne
  have hmul := hf (MvPolynomial.X (Sum.inr T)) ⟨T, rfl⟩
  rw [smul_eq_mul, MvPolynomial.mem_vanishingIdeal_iff] at hmul
  have hz_mul := hmul z hz
  simp only [map_mul, MvPolynomial.aeval_X] at hz_mul
  exact (mul_eq_zero.mp hz_mul).resolve_right hT

/-- Over a finite field `Fq`, `I(V_supp^Gb)` equals the saturation
`(I_supp^Gb + ⟨x_i^q - x_i, C_T^q - C_T⟩) : ⟨C_T : T ∈ P_r(n)⟩`. -/
theorem vanishingIdeal_suppGbVariety_eq_colon {Fq : Type*} [Field Fq] [Finite Fq]
    {k m n : ℕ} (M : Fin k → Matrix (Fin m) (Fin n) Fq) (r : ℕ) :
    MvPolynomial.vanishingIdeal Fq (suppGbVariety M r) =
      (suppGbIdeal M r ⊔ MvPolynomial.frobeniusVanishingIdeal Fq (SuppGbVar k n r)).colon
        (Ideal.span (Set.range fun T : Set.powersetCard (Fin n) r ↦
          (MvPolynomial.X (Sum.inr T) : MvPolynomial (SuppGbVar k n r) Fq))) := by
  rw [← vanishingIdeal_zeroLocus_suppGbIdeal, Ideal.colon_span]
  ext f
  rw [Submodule.mem_colon]
  simp only [smul_eq_mul, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff,
    MvPolynomial.mem_vanishingIdeal_iff, map_mul, MvPolynomial.aeval_X]
  refine ⟨fun hf T z hz ↦ ?_, fun hf z hz ↦ ?_⟩
  · by_cases hzero : ∀ T', z (Sum.inr T') = 0
    · rw [hzero T, mul_zero]
    · rw [hf z ⟨hz, hzero⟩, zero_mul]
  · have hne : ∃ T : Set.powersetCard (Fin n) r, z (Sum.inr T) ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hz.2 hc
    obtain ⟨T, hT⟩ := hne
    exact (mul_eq_zero.mp (hf T z hz.1)).resolve_right hT

/-- Pulling back `I(V_supp^Gb)` to `Fq[x_1, ..., x_k]` gives `I(V_minors)` when `r < n`. -/
theorem vanishingIdeal_minorsVariety_eq_comap_vanishingIdeal {Fq : Type*} [Field Fq] {k m n : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) Fq) {r : ℕ} (hrn : r < n) :
    MvPolynomial.vanishingIdeal Fq (minorsVariety M r) =
      (MvPolynomial.vanishingIdeal Fq (suppGbVariety M r)).comap
        (suppGbIncl Fq k n r).toRingHom := by
  ext f
  simp only [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.mem_vanishingIdeal_iff, suppGbIncl_def, MvPolynomial.aeval_rename]
  rw [← image_suppGbVariety_eq_minorsVariety M hrn]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- For `r < n`, `I(V_minors) = (I(V_supp^Gb) : ⟨C_T : T ∈ P_r(n)⟩) ∩ Fq[x_1, ..., x_k]`. -/
theorem vanishingIdeal_minorsVariety_eq_colon_vanishingIdeal {Fq : Type*} [Field Fq] {k m n : ℕ}
    (M : Fin k → Matrix (Fin m) (Fin n) Fq) {r : ℕ} (hrn : r < n) :
    MvPolynomial.vanishingIdeal Fq (minorsVariety M r) =
      ((MvPolynomial.vanishingIdeal Fq (suppGbVariety M r)).colon
        (Ideal.span (Set.range fun T : Set.powersetCard (Fin n) r ↦
          (MvPolynomial.X (Sum.inr T) : MvPolynomial (SuppGbVar k n r) Fq)))).comap
        (suppGbIncl Fq k n r).toRingHom := by
  rw [colon_vanishingIdeal_suppGbVariety_eq_self,
    vanishingIdeal_minorsVariety_eq_comap_vanishingIdeal M hrn]

/-- Over a finite field `Fq` with `r < n`,
`I(V_minors) = ((I_supp^Gb + ⟨x_i^q - x_i, C_T^q - C_T⟩) : ⟨C_T : T ∈ P_r(n)⟩) ∩ Fq[x]`. -/
theorem vanishingIdeal_minorsVariety_eq_colon_frobenius {Fq : Type*} [Field Fq] [Finite Fq]
    {k m n : ℕ} (M : Fin k → Matrix (Fin m) (Fin n) Fq) {r : ℕ} (hrn : r < n) :
    MvPolynomial.vanishingIdeal Fq (minorsVariety M r) =
      ((suppGbIdeal M r ⊔ MvPolynomial.frobeniusVanishingIdeal Fq (SuppGbVar k n r)).colon
        (Ideal.span (Set.range fun T : Set.powersetCard (Fin n) r ↦
          (MvPolynomial.X (Sum.inr T) : MvPolynomial (SuppGbVar k n r) Fq)))).comap
        (suppGbIncl Fq k n r).toRingHom := by
  rw [← vanishingIdeal_suppGbVariety_eq_colon,
    vanishingIdeal_minorsVariety_eq_comap_vanishingIdeal M hrn]

/-- Over a finite field `Fq` with `r < n`,
`I_minors + ⟨x_i^q - x_i⟩ = ((I_supp^Gb + ⟨x_i^q - x_i, C_T^q - C_T⟩) : ⟨C_T⟩) ∩ Fq[x]`. -/
theorem minorsIdeal_sup_frobenius_eq_colon_comap {Fq : Type*} [Field Fq] [Finite Fq]
    {k m n : ℕ} (M : Fin k → Matrix (Fin m) (Fin n) Fq) {r : ℕ} (hrn : r < n) :
    minorsIdeal M r ⊔ MvPolynomial.frobeniusVanishingIdeal Fq (Fin k) =
      ((suppGbIdeal M r ⊔ MvPolynomial.frobeniusVanishingIdeal Fq (SuppGbVar k n r)).colon
        (Ideal.span (Set.range fun T : Set.powersetCard (Fin n) r ↦
          (MvPolynomial.X (Sum.inr T) : MvPolynomial (SuppGbVar k n r) Fq)))).comap
        (suppGbIncl Fq k n r).toRingHom := by
  rw [← vanishingIdeal_minorsVariety_eq_sup_frobenius,
    vanishingIdeal_minorsVariety_eq_colon_frobenius M hrn]

/-- Counterexample for the un-saturated vanishing-ideal formula on `V_supp^Gb`: for the genuine
MinRank instance `k = 1`, `m = 2`, `n = 2`, `r = 1` over `ZMod 2` with `M 0 = I_2` (satisfying
`0 < r < min m n`), `X (Sum.inl 0)` belongs to `I(V_supp^Gb)` but not to
`I_supp^Gb ⊔ frobeniusVanishingIdeal` (witnessed by `(a, c) = (1, 0)`). -/
theorem erratum_line583_counterexample :
    MvPolynomial.X (Sum.inl (0 : Fin 1)) ∈
        MvPolynomial.vanishingIdeal (ZMod 2)
          (suppGbVariety (fun _ : Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))) 1) ∧
      MvPolynomial.X (Sum.inl (0 : Fin 1)) ∉
        suppGbIdeal (fun _ : Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))) 1 ⊔
          MvPolynomial.frobeniusVanishingIdeal (ZMod 2) (SuppGbVar 1 2 1) ∧
      MvPolynomial.vanishingIdeal (ZMod 2)
          (suppGbVariety (fun _ : Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))) 1) ≠
        suppGbIdeal (fun _ : Fin 1 ↦ (1 : Matrix (Fin 2) (Fin 2) (ZMod 2))) 1 ⊔
          MvPolynomial.frobeniusVanishingIdeal (ZMod 2) (SuppGbVar 1 2 1) := by
  let M₀ : Fin 1 → Matrix (Fin 2) (Fin 2) (ZMod 2) := fun _ ↦ 1
  have hx_mem : MvPolynomial.X (Sum.inl (0 : Fin 1)) ∈
      MvPolynomial.vanishingIdeal (ZMod 2) (suppGbVariety M₀ 1) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro z hz
    have hmin : z ∘ Sum.inl ∈ minorsVariety M₀ 1 := by
      rw [← image_suppGbVariety_eq_minorsVariety M₀ (by decide : 1 < 2)]
      exact ⟨z, hz, rfl⟩
    rw [mem_minorsVariety_iff_rank_le] at hmin
    have ha0 : z (Sum.inl 0) = 0 := by
      by_contra hne
      have hz_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      have hz1 : z (Sum.inl 0) = 1 := (hz_cases (z (Sum.inl 0))).resolve_left hne
      have heval : evalMatrix M₀ (z ∘ Sum.inl) = (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
        ext i j
        simp [M₀, hz1, Matrix.one_apply]
      rw [heval, Matrix.rank_one, Fintype.card_fin] at hmin
      omega
    simp [ha0]
  have hx_notMem : MvPolynomial.X (Sum.inl (0 : Fin 1)) ∉
      suppGbIdeal M₀ 1 ⊔ MvPolynomial.frobeniusVanishingIdeal (ZMod 2) (SuppGbVar 1 2 1) := by
    intro hx
    let z₀ : SuppGbVar 1 2 1 → ZMod 2 := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
    have hz₀_supp : z₀ ∈ MvPolynomial.zeroLocus (ZMod 2) (suppGbIdeal M₀ 1) := by
      rw [mem_zeroLocus_suppGbIdeal_iff]
      intro i S
      rw [aeval_suppGbPoly]
      simp [z₀]
    have hz₀_frob : ∀ p ∈ MvPolynomial.frobeniusVanishingIdeal (ZMod 2) (SuppGbVar 1 2 1),
        MvPolynomial.aeval z₀ p = 0 := fun p hp ↦
      MvPolynomial.frobeniusVanishingIdeal_le_vanishingIdeal_univ (ZMod 2) (SuppGbVar 1 2 1)
        hp z₀ (Set.mem_univ _)
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, hab⟩
    have hev : MvPolynomial.aeval z₀ (a + b) = 0 := by
      rw [map_add, hz₀_supp _ ha, hz₀_frob _ hb, add_zero]
    rw [hab] at hev
    simp [z₀] at hev
  refine ⟨hx_mem, hx_notMem, fun heq ↦ hx_notMem (heq ▸ hx_mem)⟩

end VanishingIdealsAndErratum

end Papers.arxiv_2609_07223
