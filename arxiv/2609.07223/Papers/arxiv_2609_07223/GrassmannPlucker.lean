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

public import Papers.arxiv_2609_07223.Models

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.Tactic.Ring
import TauCeti.Data.Finset.Sort

/-!
# Grassmann–Plücker Relations and `B_Y` Minors

This module formalizes the Grassmann–Plücker ideal characterization (Lemma 3.2) from Section 3.2
of Peigen Li and Siyong Tao, *"On the relations among algebraic models for the MinRank problem"*
(`arXiv:2609.07223`), under standard Lean axioms.

## Main declarations

* **Pure Grassmann–Plücker polynomials and Lemma 3.2**:
  `SuppPureVar`, `gpYVarPure`, `gpBYMatrixPure`, `gpPolyPure`, `gpIdealPure`,
  `sum_gp_submatrixMinor_eq_zero`, `sum_gp_submatrixMinor_eq_zero_of_pos`,
  `gpIdealPure_eq_span_sub_minor_BY`.
* **Support-minors `R_supp` and `R̃_supp` formulations**:
  `suppSubInclBase`, `suppSubBYMatrix`, `suppBYMatrix`, `gpPoly`, `gpIdeal`,
  `gpIdeal_eq_map_gpIdealPure`, `gpIdeal_eq_span_sub_minor_BY`.

## Source correspondence

* `Reg.tex`, Section 3.2 (`Relations between I_supp and I_KS`):
  - Grassmann–Plücker polynomials `F_{L,S}` (`\eqref{eq:GS}`): `gpPolyPure`, `gpPoly`.
  - Matrix `B_Y`: `gpBYMatrixPure`, `suppSubBYMatrix`, `suppBYMatrix`.
  - Lemma 3.2 (`I_GP = ⟨Y_T - |(B_Y)_{*, T}|⟩`):
    `gpIdealPure_eq_span_sub_minor_BY`, `gpIdeal_eq_span_sub_minor_BY`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_07223

open Finset
open scoped Matrix

private def insCard {n k : ℕ} (L : Set.powersetCard (Fin n) k) {x : Fin n} (hx : x ∉ L.val) :
    Set.powersetCard (Fin n) (k + 1) :=
  ⟨insert x L.val, by rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem hx, L.prop]⟩

private def erCard {n k : ℕ} (S : Set.powersetCard (Fin n) (k + 1)) {x : Fin n} (hx : x ∈ S.val) :
    Set.powersetCard (Fin n) k :=
  ⟨S.val.erase x, by rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem hx, S.prop]; simp⟩

/-! ### 1. Pure Grassmann–Plücker ideal and matrix minors -/

section PureGrassmannPlucker

/-- Variable index type `P_r(n) \ {T₀}` for the pure `C_T`-polynomial ring. -/
abbrev SuppPureVar (n r : ℕ) (hrn : r ≤ n) : Type :=
  {T : Set.powersetCard (Fin n) r // T ≠ topBlockT₀ n r hrn}

/-- The symbol `Y_T` in `B[C_T : T ≠ T₀]`, equal to `1` if `T = T₀` and `C_T` otherwise. -/
noncomputable def gpYVarPure (B : Type*) [CommRing B] {n r : ℕ} (hrn : r ≤ n)
    (T : Set.powersetCard (Fin n) r) : MvPolynomial (SuppPureVar n r hrn) B :=
  if h : T = topBlockT₀ n r hrn then 1 else MvPolynomial.X ⟨T, h⟩

theorem gpYVarPure_def (B : Type*) [CommRing B] {n r : ℕ} (hrn : r ≤ n)
    (T : Set.powersetCard (Fin n) r) :
    gpYVarPure B hrn T =
      if h : T = topBlockT₀ n r hrn then 1 else MvPolynomial.X ⟨T, h⟩ := rfl

@[simp]
theorem gpYVarPure_topBlockT₀ (B : Type*) [CommRing B] {n r : ℕ} (hrn : r ≤ n) :
    gpYVarPure B hrn (topBlockT₀ n r hrn) = 1 :=
  dite_eq_left rfl

@[simp]
theorem gpYVarPure_of_ne (B : Type*) [CommRing B] {n r : ℕ} (hrn : r ≤ n)
    {T : Set.powersetCard (Fin n) r} (h : T ≠ topBlockT₀ n r hrn) :
    gpYVarPure B hrn T = MvPolynomial.X ⟨T, h⟩ :=
  dite_eq_right h

@[simp]
theorem rename_inr_gpYVarPure {Fq : Type*} [CommRing Fq] {k n r : ℕ} (hrn : r ≤ n)
    (T : Set.powersetCard (Fin n) r) :
    MvPolynomial.rename (Sum.inr : SuppPureVar n r hrn → SuppVar k n r hrn)
        (gpYVarPure Fq hrn T) =
      suppYVar (k := k) Fq hrn T := by
  by_cases h : T = topBlockT₀ n r hrn
  · subst h; simp
  · rw [gpYVarPure_of_ne Fq hrn h, suppYVar_of_ne Fq hrn h, MvPolynomial.rename_X]

/-- The `r × n` matrix `B_Y` over `B[C_T : T ≠ T₀]` whose `(i, j)`-entry for `j < n - r` is
`(-1)^i * C_{T_{i,j}}` and whose last `r` columns form the identity matrix `I_r`. -/
noncomputable def gpBYMatrixPure (B : Type*) [CommRing B] {n r : ℕ} (hrn : r ≤ n) :
    Matrix (Fin r) (Fin n) (MvPolynomial (SuppPureVar n r hrn) B) :=
  ksByMatrix hrn fun p ↦
    (-1 : MvPolynomial (SuppPureVar n r hrn) B) ^ (p.1.val + 1) *
      MvPolynomial.X ⟨singleReplaceT n r hrn p.1 p.2,
        singleReplaceT_ne_topBlockT₀ n r hrn p.1 p.2⟩

theorem gpBYMatrixPure_def (B : Type*) [CommRing B] {n r : ℕ} (hrn : r ≤ n) :
    gpBYMatrixPure B hrn =
      ksByMatrix hrn fun p ↦
        (-1 : MvPolynomial (SuppPureVar n r hrn) B) ^ (p.1.val + 1) *
          MvPolynomial.X ⟨singleReplaceT n r hrn p.1 p.2,
            singleReplaceT_ne_topBlockT₀ n r hrn p.1 p.2⟩ := rfl

@[simp]
theorem gpBYMatrixPure_apply_lt (B : Type*) [CommRing B] {n r : ℕ} (hrn : r ≤ n)
    (i : Fin r) (j : Fin (n - r)) :
    gpBYMatrixPure B hrn i (Fin.castLE (Nat.sub_le n r) j) =
      (-1 : MvPolynomial (SuppPureVar n r hrn) B) ^ i.val *
        gpYVarPure B hrn (singleReplaceT n r hrn i j) := by
  rw [gpBYMatrixPure_def, ksByMatrix_apply_castLE,
    gpYVarPure_of_ne B hrn (singleReplaceT_ne_topBlockT₀ n r hrn i j), pow_succ]
  ring

@[simp]
theorem gpBYMatrixPure_apply_ge (B : Type*) [CommRing B] {n r : ℕ} (hrn : r ≤ n)
    (i l : Fin r) :
    gpBYMatrixPure B hrn i ⟨n - r + l.val, by omega⟩ = if i = l then 1 else 0 := by
  rw [gpBYMatrixPure_def, ksByMatrix_apply_add]

@[simp]
theorem gpBYMinorPure_topBlockT₀ (B : Type*) [CommRing B] {n r : ℕ} (hrn : r ≤ n) :
    submatrixMinor (gpBYMatrixPure B hrn) (topBlockT₀ r r le_rfl) (topBlockT₀ n r hrn) = 1 :=
  ksByMinor_topBlockT₀ hrn _

@[simp]
theorem gpBYMinorPure_singleReplaceT (B : Type*) [CommRing B] {n r : ℕ} (hrn : r ≤ n)
    (i : Fin r) (j : Fin (n - r)) :
    submatrixMinor (gpBYMatrixPure B hrn) (topBlockT₀ r r le_rfl)
        (singleReplaceT n r hrn i j) =
      gpYVarPure B hrn (singleReplaceT n r hrn i j) := by
  change ksByMinor hrn _ (singleReplaceT n r hrn i j) = _
  rw [ksByMinor_singleReplaceT, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
    one_pow, one_mul, gpYVarPure_of_ne B hrn (singleReplaceT_ne_topBlockT₀ n r hrn i j)]

/-- The Grassmann–Plücker quadratic polynomial `F_{L, S}` in `B[C_T : T ≠ T₀]` for `0 < r`,
`L ∈ P_{r-1}(n)`, and `S ∈ P_{r+1}(n)`. -/
noncomputable def gpPolyPure (B : Type*) [CommRing B] {n r : ℕ} (hrn : r ≤ n) (hr : 0 < r)
    (L : Set.powersetCard (Fin n) (r - 1)) (S : Set.powersetCard (Fin n) (r + 1)) :
    MvPolynomial (SuppPureVar n r hrn) B :=
  ∑ i ∈ (S.val \ L.val).attach,
    (-1 : MvPolynomial (SuppPureVar n r hrn) B) ^ (sgnFinset i.1 S.val + sgnFinset i.1 L.val) *
      gpYVarPure B hrn ⟨insert i.1 L.val, by
        have hnot : i.1 ∉ L.val := (Finset.mem_sdiff.mp i.2).2
        rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem hnot, L.prop]
        omega⟩ *
      gpYVarPure B hrn ⟨S.val.erase i.1, by
        have hmem : i.1 ∈ S.val := (Finset.mem_sdiff.mp i.2).1
        rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem hmem, S.prop]
        omega⟩

theorem gpPolyPure_def (B : Type*) [CommRing B] {n r : ℕ} (hrn : r ≤ n) (hr : 0 < r)
    (L : Set.powersetCard (Fin n) (r - 1)) (S : Set.powersetCard (Fin n) (r + 1)) :
    gpPolyPure B hrn hr L S =
      ∑ i ∈ (S.val \ L.val).attach,
        (-1 : MvPolynomial (SuppPureVar n r hrn) B) ^
            (sgnFinset i.1 S.val + sgnFinset i.1 L.val) *
          gpYVarPure B hrn ⟨insert i.1 L.val, by
            have hnot : i.1 ∉ L.val := (Finset.mem_sdiff.mp i.2).2
            rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem hnot, L.prop]
            omega⟩ *
          gpYVarPure B hrn ⟨S.val.erase i.1, by
            have hmem : i.1 ∈ S.val := (Finset.mem_sdiff.mp i.2).1
            rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem hmem, S.prop]
            omega⟩ := rfl

/-- The Grassmann–Plücker ideal `I_GP` in `B[C_T : T ≠ T₀]` generated by all `F_{L, S}`. -/
noncomputable def gpIdealPure (B : Type*) [CommRing B] {n r : ℕ} (hrn : r ≤ n) (hr : 0 < r) :
    Ideal (MvPolynomial (SuppPureVar n r hrn) B) :=
  Ideal.span
    (Set.range fun p : Set.powersetCard (Fin n) (r - 1) × Set.powersetCard (Fin n) (r + 1) ↦
      gpPolyPure B hrn hr p.1 p.2)

theorem gpIdealPure_def (B : Type*) [CommRing B] {n r : ℕ} (hrn : r ≤ n) (hr : 0 < r) :
    gpIdealPure B hrn hr =
      Ideal.span
        (Set.range fun p : Set.powersetCard (Fin n) (r - 1) × Set.powersetCard (Fin n) (r + 1) ↦
          gpPolyPure B hrn hr p.1 p.2) := rfl

theorem gpPolyPure_mem_gpIdealPure (B : Type*) [CommRing B] {n r : ℕ} (hrn : r ≤ n)
    (hr : 0 < r) (L : Set.powersetCard (Fin n) (r - 1))
    (S : Set.powersetCard (Fin n) (r + 1)) :
    gpPolyPure B hrn hr L S ∈ gpIdealPure B hrn hr :=
  Ideal.subset_span ⟨(L, S), rfl⟩

private lemma ofFinEmbEquiv_symm_erase_eq {n r : ℕ}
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

private lemma ofFinEmbEquiv_symm_apply_sgnFinset {n r : ℕ}
    (T : Set.powersetCard (Fin n) r) {x : Fin n} (hx : x ∈ T.val)
    (hlt : sgnFinset x T.val < r) :
    Set.powersetCard.ofFinEmbEquiv.symm T ⟨sgnFinset x T.val, hlt⟩ = x := by
  obtain ⟨m, hm⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T x).mpr hx
  have hm_eq : (⟨sgnFinset x T.val, hlt⟩ : Fin r) = m :=
    Fin.ext (show sgnFinset x T.val = m.val by rw [← hm, sgnFinset_ofFinEmbEquiv_symm])
  rw [hm_eq, hm]

private lemma ofFinEmbEquiv_symm_insert_comp_cycleRange_symm {n r' : ℕ}
    (L : Set.powersetCard (Fin n) r') {x : Fin n} (hx : x ∉ L.val) :
    let p : Fin (r' + 1) := ⟨sgnFinset x L.val, by
      have hle := Finset.card_le_card (Finset.filter_subset (· < x) L.val)
      rw [L.prop] at hle
      exact Nat.lt_succ_of_le hle⟩
    Fin.cons x (⇑(Set.powersetCard.ofFinEmbEquiv.symm L)) =
      ⇑(Set.powersetCard.ofFinEmbEquiv.symm (insCard L hx)) ∘ p.cycleRange.symm := by
  intro p
  let A := Set.powersetCard.ofFinEmbEquiv.symm L
  let T_ins := insCard L hx
  funext a
  cases a using Fin.cases with
  | zero =>
    rw [Fin.cons_zero, Function.comp_apply, Fin.cycleRange_symm_zero]
    have hsgn : sgnFinset x T_ins.val = p.val := sgnFinset_insert_of_le L.val le_rfl
    have hlt : sgnFinset x T_ins.val < r' + 1 := by rw [hsgn]; exact p.isLt
    have hp_eq : p = ⟨sgnFinset x T_ins.val, hlt⟩ := Fin.ext hsgn.symm
    rw [hp_eq]
    exact (ofFinEmbEquiv_symm_apply_sgnFinset T_ins (Finset.mem_insert_self x L.val) hlt).symm
  | succ l =>
    rw [Fin.cons_succ, Function.comp_apply, Fin.cycleRange_symm_succ]
    have hAl : A l ∈ L.val := by
      simpa [A, Set.powersetCard.ofFinEmbEquiv_symm_apply] using
        Finset.orderEmbOfFin_mem L.val L.prop l
    have hAl_ins : A l ∈ T_ins.val := Finset.mem_insert_of_mem hAl
    have hsgn_Al : sgnFinset (A l) L.val = l.val := sgnFinset_ofFinEmbEquiv_symm L l
    have hne : A l ≠ x := fun heq ↦ hx (heq ▸ hAl)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsgn_ins : sgnFinset (A l) T_ins.val = l.val := by
        change sgnFinset (A l) (insert x L.val) = l.val
        rw [sgnFinset_insert_of_le L.val hlt.le, hsgn_Al]
      have hp_gt : l.castSucc < p := by
        rw [Fin.lt_def, Fin.val_castSucc]
        change l.val < sgnFinset x L.val
        rw [← hsgn_Al, sgnFinset_def, sgnFinset_def]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
        · intro y hy; rw [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, lt_trans hy.2 hlt⟩
        · intro heq
          have hmem : A l ∈ L.val.filter (· < x) := Finset.mem_filter.mpr ⟨hAl, hlt⟩
          rw [← heq, Finset.mem_filter] at hmem
          exact lt_irrefl _ hmem.2
      have hlt' : sgnFinset (A l) T_ins.val < r' + 1 := by omega
      have hidx : p.succAbove l = ⟨sgnFinset (A l) T_ins.val, hlt'⟩ := by
        ext; simp [Fin.succAbove_of_castSucc_lt p l hp_gt, hsgn_ins]
      rw [hidx]
      exact (ofFinEmbEquiv_symm_apply_sgnFinset T_ins hAl_ins hlt').symm
    · have hsgn_ins : sgnFinset (A l) T_ins.val = l.val + 1 := by
        change sgnFinset (A l) (insert x L.val) = l.val + 1
        rw [sgnFinset_insert_of_lt_of_notMem hgt hx, hsgn_Al]
      have hp_le : p ≤ l.castSucc := by
        rw [Fin.le_def, Fin.val_castSucc]
        change sgnFinset x L.val ≤ l.val
        rw [← hsgn_Al, sgnFinset_def, sgnFinset_def]
        refine Finset.card_le_card fun y hy ↦ ?_
        rw [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, lt_trans hy.2 hgt⟩
      have hlt' : sgnFinset (A l) T_ins.val < r' + 1 := by omega
      have hidx : p.succAbove l = ⟨sgnFinset (A l) T_ins.val, hlt'⟩ := by
        ext; simp [Fin.succAbove_of_le_castSucc p l hp_le, hsgn_ins]
      rw [hidx]
      exact (ofFinEmbEquiv_symm_apply_sgnFinset T_ins hAl_ins hlt').symm

/-- Universal quadratic Grassmann–Plücker relation for the maximal minors of any
`(r' + 1) × n` matrix over any commutative ring `R`. -/
theorem sum_gp_submatrixMinor_eq_zero {R : Type*} [CommRing R] {n r' : ℕ}
    (B : Matrix (Fin (r' + 1)) (Fin n) R)
    (L : Set.powersetCard (Fin n) r') (S : Set.powersetCard (Fin n) (r' + 2)) :
    ∑ i ∈ (S.val \ L.val).attach,
      (-1 : R) ^ (sgnFinset i.1 S.val + sgnFinset i.1 L.val) *
        submatrixMinor B (topBlockT₀ (r' + 1) (r' + 1) le_rfl)
          ⟨insert i.1 L.val, by
            have hnot : i.1 ∉ L.val := (Finset.mem_sdiff.mp i.2).2
            rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem hnot, L.prop]⟩ *
        submatrixMinor B (topBlockT₀ (r' + 1) (r' + 1) le_rfl)
          ⟨S.val.erase i.1, by
            have hmem : i.1 ∈ S.val := (Finset.mem_sdiff.mp i.2).1
            rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem hmem, S.prop]; simp⟩ = 0 := by
  classical
  let D : (Fin (r' + 1) → R) [⋀^Fin (r' + 1)]→ₗ[R] R := Matrix.detRowAlternating
  let A := Set.powersetCard.ofFinEmbEquiv.symm L
  let Bemb := Set.powersetCard.ofFinEmbEquiv.symm S
  let w : Fin r' → Fin (r' + 1) → R := fun t i ↦ B i (A t)
  let w₀ : Fin (r' + 1) → Fin (r' + 1) → R := Fin.snoc (α := fun _ ↦ Fin (r' + 1) → R) w 0
  let φ : (Fin (r' + 1) → R) →ₗ[R] R := D.toMultilinearMap.toLinearMap w₀ (Fin.last r')
  let f : (Fin (r' + 1) → R) →ₗ[R] ((Fin (r' + 1) → R) [⋀^Fin (r' + 1)]→ₗ[R] R) :=
    LinearMap.smulRight φ D
  have hzero : AlternatingMap.alternatizeUncurryFin f = 0 :=
    Module.Basis.ext_alternating (Pi.basisFun R (Fin (r' + 1))) fun idx hidx ↦
      absurd (Fintype.card_le_of_injective idx hidx) (by simp)
  let u : Fin (r' + 2) → Fin (r' + 1) → R := fun k i ↦ B i (Bemb k)
  have hu := AlternatingMap.congr_fun hzero u
  rw [AlternatingMap.alternatizeUncurryFin_apply, zero_apply] at hu
  have hsnoc_update (k : Fin (r' + 2)) :
      Function.update w₀ (Fin.last r') (u k) =
        Fin.snoc (α := fun _ ↦ Fin (r' + 1) → R) w (u k) := by
    ext j i; refine Fin.lastCases ?_ ?_ j <;> simp [w₀]
  have hzero_in (k : Fin (r' + 2)) (hk : Bemb k ∈ L.val) : φ (u k) = 0 := by
    obtain ⟨t, ht⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem L (Bemb k)).mpr hk
    change D (Function.update w₀ (Fin.last r') (u k)) = 0
    rw [hsnoc_update k]
    refine D.map_eq_zero_of_eq _ ?_ (Fin.castSucc_ne_last t)
    rw [Fin.snoc_castSucc, Fin.snoc_last]
    ext i
    exact congrArg (B i) ht
  have h_notMem (k : Fin (r' + 2)) (hk : Bemb k ∉ L.val) :
      (-1 : R) ^ r' * φ (u k) =
        (-1 : R) ^ sgnFinset (Bemb k) L.val *
          submatrixMinor B (topBlockT₀ (r' + 1) (r' + 1) le_rfl) (insCard L hk) := by
    let E := Set.powersetCard.ofFinEmbEquiv.symm (insCard L hk)
    let p : Fin (r' + 1) := ⟨sgnFinset (Bemb k) L.val, by
      have hle := Finset.card_le_card (Finset.filter_subset (· < Bemb k) L.val)
      rw [L.prop] at hle; exact Nat.lt_succ_of_le hle⟩
    have hcons := ofFinEmbEquiv_symm_insert_comp_cycleRange_symm L hk
    have hsnoc_perm : Fin.snoc (α := fun _ ↦ Fin (r' + 1) → R) w (u k) =
        (fun t i ↦ B i (E (p.cycleRange.symm t))) ∘ (Fin.last r').cycleRange := by
      ext a i
      cases a using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last, Function.comp_apply, Fin.cycleRange_self]
        have h0 := congrFun hcons 0
        rw [Fin.cons_zero, Function.comp_apply] at h0
        exact congrArg (B i) h0
      | cast j =>
        have hlt : j.castSucc < Fin.last r' := Fin.castSucc_lt_last j
        have hsucc : j.castSucc + 1 = j.succ := Fin.ext (by simp)
        rw [Fin.snoc_castSucc, Function.comp_apply, Fin.cycleRange_of_lt hlt, hsucc]
        have hs := congrFun hcons j.succ
        rw [Fin.cons_succ, Function.comp_apply] at hs
        exact congrArg (B i) hs
    have hD1 : D (Fin.snoc (α := fun _ ↦ Fin (r' + 1) → R) w (u k)) =
        (-1 : R) ^ r' * D (fun t i ↦ B i (E (p.cycleRange.symm t))) := by
      rw [hsnoc_perm, D.map_perm, Fin.sign_cycleRange, Units.smul_def, zsmul_eq_mul]; simp
    have hD2 : D (fun t i ↦ B i (E (p.cycleRange.symm t))) =
        (-1 : R) ^ (p : ℕ) *
          submatrixMinor B (topBlockT₀ (r' + 1) (r' + 1) le_rfl) (insCard L hk) := by
      change D ((fun t i ↦ B i (E t)) ∘ p.cycleRange.symm) = _
      rw [D.map_perm, Equiv.Perm.sign_symm, Fin.sign_cycleRange, Units.smul_def, zsmul_eq_mul]
      have hdet : D (fun t i ↦ B i (E t)) =
          submatrixMinor B (topBlockT₀ (r' + 1) (r' + 1) le_rfl) (insCard L hk) := by
        change (Matrix.of fun t i ↦ B i (E t)).det = _
        rw [← Matrix.det_transpose, submatrixMinor_def, ofFinEmbEquiv_symm_topBlockT₀_self]; rfl
      rw [hdet]; simp
    change (-1 : R) ^ r' * D (Function.update w₀ (Fin.last r') (u k)) = _
    rw [hsnoc_update k, hD1, hD2, ← mul_assoc, ← mul_assoc, ← pow_add, ← two_mul, pow_mul,
      neg_one_sq, one_pow, one_mul]
  have hu_scaled :
      (∑ k : Fin (r' + 2),
        (-1 : R) ^ r' * ((-1 : R) ^ (k : ℕ) * (φ (u k) * D (k.removeNth u)))) = 0 := by
    have hsum :
        (∑ k : Fin (r' + 2), (-1 : R) ^ (k : ℕ) * (φ (u k) * D (k.removeNth u))) = 0 := by
      simpa [f, LinearMap.smulRight_apply, smul_apply, smul_eq_mul,
        zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] using hu
    rw [← Finset.mul_sum, hsum, mul_zero]
  rw [← hu_scaled, eq_comm,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (r' + 2) ↦ Bemb k ∉ L.val)]
  have hzero_rest :
      (∑ k ∈ Finset.univ.filter (fun k : Fin (r' + 2) ↦ ¬ Bemb k ∉ L.val),
        (-1 : R) ^ r' * ((-1 : R) ^ (k : ℕ) * (φ (u k) * D (k.removeNth u)))) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_filter, not_not] at hk
    rw [hzero_in k hk.2, zero_mul, mul_zero, mul_zero]
  rw [hzero_rest, add_zero]
  refine Finset.sum_bij
    (fun k hk ↦ ⟨Bemb k, Finset.mem_sdiff.mpr ⟨by
      simpa [Bemb, Set.powersetCard.ofFinEmbEquiv_symm_apply] using
        Finset.orderEmbOfFin_mem S.val S.prop k,
      (Finset.mem_filter.mp hk).2⟩⟩)
    (fun _ _ ↦ Finset.mem_attach _ _) ?_ ?_ ?_
  · intro k₁ _ k₂ _ heq; exact Bemb.injective (Subtype.mk.inj heq)
  · rintro ⟨x, hx⟩ _
    obtain ⟨hxS, hxL⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨k, rfl⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S x).mpr hxS
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hxL⟩, Subtype.ext rfl⟩
  · intro k hk
    have hkL : Bemb k ∉ L.val := (Finset.mem_filter.mp hk).2
    have hkS : Bemb k ∈ S.val := by
      simpa [Bemb, Set.powersetCard.ofFinEmbEquiv_symm_apply] using
        Finset.orderEmbOfFin_mem S.val S.prop k
    have hrem : D (k.removeNth u) =
        submatrixMinor B (topBlockT₀ (r' + 1) (r' + 1) le_rfl) (erCard S hkS) := by
      have hmat : (Matrix.of (k.removeNth u))ᵀ =
          B.submatrix id (Set.powersetCard.ofFinEmbEquiv.symm (erCard S hkS)) := by
        ext i t
        have hsub := congrFun (ofFinEmbEquiv_symm_erase_eq S k) t
        change u (k.succAbove t) i =
          B i (Set.powersetCard.ofFinEmbEquiv.symm (erCard S hkS) t)
        exact congrArg (B i) hsub
      change (Matrix.of (k.removeNth u)).det = _
      rw [← Matrix.det_transpose, hmat, submatrixMinor_def, ofFinEmbEquiv_symm_topBlockT₀_self]
    have hlhs : (-1 : R) ^ r' * ((-1 : R) ^ (k : ℕ) * (φ (u k) * D (k.removeNth u))) =
        (-1 : R) ^ (k : ℕ) * ((-1 : R) ^ r' * φ (u k)) * D (k.removeNth u) := by ring
    have hsgnS : sgnFinset (Bemb k) S.val = k.val := sgnFinset_ofFinEmbEquiv_symm S k
    rw [hlhs, h_notMem k hkL, hrem, hsgnS, pow_add]
    dsimp only [insCard, erCard]
    ring

/-- Positive-`r` version of `sum_gp_submatrixMinor_eq_zero`. -/
theorem sum_gp_submatrixMinor_eq_zero_of_pos {R : Type*} [CommRing R] {n r : ℕ} (hr : 0 < r)
    (B : Matrix (Fin r) (Fin n) R)
    (L : Set.powersetCard (Fin n) (r - 1)) (S : Set.powersetCard (Fin n) (r + 1)) :
    ∑ i ∈ (S.val \ L.val).attach,
      (-1 : R) ^ (sgnFinset i.1 S.val + sgnFinset i.1 L.val) *
        submatrixMinor B (topBlockT₀ r r le_rfl)
          ⟨insert i.1 L.val, by
            have hnot : i.1 ∉ L.val := (Finset.mem_sdiff.mp i.2).2
            rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem hnot, L.prop]; omega⟩ *
        submatrixMinor B (topBlockT₀ r r le_rfl)
          ⟨S.val.erase i.1, by
            have hmem : i.1 ∈ S.val := (Finset.mem_sdiff.mp i.2).1
            rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem hmem, S.prop]; omega⟩ = 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero hr.ne' with ⟨r', rfl⟩
  exact sum_gp_submatrixMinor_eq_zero B L S

private lemma submatrixMinor_gpBYMatrixPure_expand (B : Type*) [CommRing B] {n r' : ℕ}
    (hrn : r' + 1 ≤ n) (T : Set.powersetCard (Fin n) (r' + 1)) (i : Fin (r' + 1))
    (ht₀ : (⟨n - (r' + 1) + i.val, by omega⟩ : Fin n) ∉ T.val) :
    let t₀ : Fin n := ⟨n - (r' + 1) + i.val, by omega⟩
    let S := insCard T ht₀
    let L := erCard (topBlockT₀ n (r' + 1) hrn)
      ((mem_topBlockT₀_iff hrn (j := ⟨n - (r' + 1) + i.val, by omega⟩)).mpr
        (Nat.le_add_right _ _))
    submatrixMinor (gpBYMatrixPure B hrn) (topBlockT₀ (r' + 1) (r' + 1) le_rfl) T =
      ∑ x ∈ (T.val \ (topBlockT₀ n (r' + 1) hrn).val).attach,
        (-1 : MvPolynomial (SuppPureVar n (r' + 1) hrn) B) ^
            (sgnFinset x.1 T.val + sgnFinset t₀ T.val + i.val + 1) *
          gpYVarPure B hrn (insCard L (fun hc ↦
            (Finset.mem_sdiff.mp x.2).2 (Finset.mem_of_mem_erase hc))) *
          submatrixMinor (gpBYMatrixPure B hrn) (topBlockT₀ (r' + 1) (r' + 1) le_rfl)
            (erCard S (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp x.2).1)) := by
  classical
  intro t₀ S L
  let R := MvPolynomial (SuppPureVar n (r' + 1) hrn) B
  let M := gpBYMatrixPure B hrn
  let e := Set.powersetCard.ofFinEmbEquiv.symm T
  change submatrixMinor M (topBlockT₀ (r' + 1) (r' + 1) le_rfl) T = _
  rw [submatrixMinor_def, ofFinEmbEquiv_symm_topBlockT₀_self, Matrix.det_succ_row _ i]
  change (∑ k : Fin (r' + 1), (-1 : R) ^ (i.val + k.val) * M i (e k) *
      ((M.submatrix id e).submatrix i.succAbove k.succAbove).det) = _
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Fin (r' + 1) ↦ e k ∉ (topBlockT₀ n (r' + 1) hrn).val)]
  have hzero :
      (∑ k ∈ Finset.univ.filter (fun k : Fin (r' + 1) ↦ ¬ e k ∉ (topBlockT₀ n (r' + 1) hrn).val),
        (-1 : R) ^ (i.val + k.val) * M i (e k) *
          ((M.submatrix id e).submatrix i.succAbove k.succAbove).det) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_filter, not_not] at hk
    have hmemT : e k ∈ T.val := by
      simpa [e, Set.powersetCard.ofFinEmbEquiv_symm_apply] using
        Finset.orderEmbOfFin_mem T.val T.prop k
    have hge : n - (r' + 1) ≤ (e k).val := (mem_topBlockT₀_iff hrn).mp hk.2
    let l : Fin (r' + 1) := ⟨(e k).val - (n - (r' + 1)), by have := (e k).isLt; omega⟩
    have hek_eq : e k = ⟨n - (r' + 1) + l.val, by omega⟩ := Fin.ext (by simp [l]; omega)
    have hne : i ≠ l := fun heq ↦ ht₀ <| by
      have heq' : (⟨n - (r' + 1) + i.val, by omega⟩ : Fin n) = e k := by
        rw [hek_eq]; ext; simp [heq]
      exact heq' ▸ hmemT
    have hM0 : M i (e k) = 0 := by
      rw [hek_eq, show M = gpBYMatrixPure B hrn from rfl, gpBYMatrixPure_apply_ge,
        ite_eq_right hne]
    rw [hM0, mul_zero, zero_mul]
  rw [hzero, add_zero]
  refine Finset.sum_bij
    (fun k hk ↦ ⟨e k, Finset.mem_sdiff.mpr ⟨by
      simpa [e, Set.powersetCard.ofFinEmbEquiv_symm_apply] using
        Finset.orderEmbOfFin_mem T.val T.prop k,
      (Finset.mem_filter.mp hk).2⟩⟩)
    (fun _ _ ↦ Finset.mem_attach _ _) ?_ ?_ ?_
  · intro k₁ _ k₂ _ heq; exact e.injective (Subtype.mk.inj heq)
  · rintro ⟨x, hx⟩ _
    obtain ⟨hxT, hxT₀⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨k, rfl⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T x).mpr hxT
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hxT₀⟩, Subtype.ext rfl⟩
  · intro k hk
    have hkT₀ : e k ∉ (topBlockT₀ n (r' + 1) hrn).val := (Finset.mem_filter.mp hk).2
    have hkT : e k ∈ T.val := by
      simpa [e, Set.powersetCard.ofFinEmbEquiv_symm_apply] using
        Finset.orderEmbOfFin_mem T.val T.prop k
    have hk_lt : (e k).val < n - (r' + 1) := by
      by_contra hge
      exact hkT₀ ((mem_topBlockT₀_iff hrn).mpr (Nat.le_of_not_lt hge))
    let j : Fin (n - (r' + 1)) := ⟨(e k).val, hk_lt⟩
    have hek_cast : e k = Fin.castLE (Nat.sub_le n (r' + 1)) j := Fin.ext rfl
    have hM_entry : M i (e k) =
        (-1 : R) ^ i.val * gpYVarPure B hrn (singleReplaceT n (r' + 1) hrn i j) := by
      rw [hek_cast]; exact gpBYMatrixPure_apply_lt B hrn i j
    have hT_ins' : singleReplaceT n (r' + 1) hrn i j =
        insCard L (fun hc ↦ hkT₀ (Finset.mem_of_mem_erase hc)) := by
      ext y
      simp only [Set.powersetCard.mem_coe_iff, mem_singleReplaceT_iff, insCard, erCard, L,
        Finset.mem_insert, Finset.mem_erase, mem_topBlockT₀_iff hrn, ne_eq, Fin.ext_iff]
      change y.val = (e k).val ∨ n - (r' + 1) ≤ y.val ∧ y.val ≠ n - (r' + 1) + i.val ↔
        y.val = (e k).val ∨ y.val ≠ n - (r' + 1) + i.val ∧ n - (r' + 1) ≤ y.val
      omega
    let T' := erCard S (Finset.mem_insert_of_mem hkT)
    have ht₀_mem' : t₀ ∈ T'.val := by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_insert_self t₀ T.val⟩
      intro heq; apply hkT₀; rw [← heq]; exact (mem_topBlockT₀_iff hrn).mpr (Nat.le_add_right _ _)
    let e' := Set.powersetCard.ofFinEmbEquiv.symm T'
    have hlt_p : sgnFinset t₀ T'.val < r' + 1 := sgnFinset_lt_card_of_mem T' ht₀_mem'
    let p : Fin (r' + 1) := ⟨sgnFinset t₀ T'.val, hlt_p⟩
    have he'p : e' p = t₀ := ofFinEmbEquiv_symm_apply_sgnFinset T' ht₀_mem' hlt_p
    have hminor :
        submatrixMinor M (topBlockT₀ (r' + 1) (r' + 1) le_rfl) T' =
          (-1 : R) ^ (i.val + p.val) *
            ((M.submatrix id e).submatrix i.succAbove k.succAbove).det := by
      rw [submatrixMinor_def, ofFinEmbEquiv_symm_topBlockT₀_self, Matrix.det_succ_column _ p]
      change (∑ a : Fin (r' + 1), (-1 : R) ^ (a.val + p.val) * M a (e' p) *
          ((M.submatrix id e').submatrix a.succAbove p.succAbove).det) = _
      rw [Finset.sum_eq_single i]
      · have hMi : M i (e' p) = 1 := by
          rw [he'p]; exact (gpBYMatrixPure_apply_ge B hrn i i).trans (ite_eq_left rfl)
        have hsub_eq : (M.submatrix id e').submatrix i.succAbove p.succAbove =
            (M.submatrix id e).submatrix i.succAbove k.succAbove := by
          have hT_erase : erCard T' (by rw [he'p]; exact ht₀_mem' : e' p ∈ T'.val) =
              erCard T hkT := by
            ext y
            simp only [erCard, T', S, insCard, he'p, Finset.mem_erase, Finset.mem_insert]
            constructor
            · rintro ⟨h1, _, h2 | h3⟩
              · exact absurd h2 h1
              · exact ⟨‹y ≠ e k›, h3⟩
            · rintro ⟨h1, h2⟩
              refine ⟨fun h ↦ ht₀ ?_, h1, Or.inr h2⟩
              change y = ⟨n - (r' + 1) + i.val, by omega⟩ at h
              rwa [← h]
          have hcol : (fun t : Fin r' ↦ e' (p.succAbove t)) =
              fun t : Fin r' ↦ e (k.succAbove t) := by
            change (fun t : Fin r' ↦ Set.powersetCard.ofFinEmbEquiv.symm T' (p.succAbove t)) =
              fun t : Fin r' ↦ Set.powersetCard.ofFinEmbEquiv.symm T (k.succAbove t)
            rw [ofFinEmbEquiv_symm_erase_eq T' p, ofFinEmbEquiv_symm_erase_eq T k]
            exact congrArg (fun X ↦ ⇑(Set.powersetCard.ofFinEmbEquiv.symm X)) hT_erase
          apply Matrix.ext
          intro a t
          exact congrArg (M (i.succAbove a)) (congrFun hcol t)
        rw [hMi, mul_one, hsub_eq]
      · intro a _ hai
        have hMa : M a (e' p) = 0 := by
          rw [he'p]; exact (gpBYMatrixPure_apply_ge B hrn a i).trans (ite_eq_right hai)
        rw [hMa, mul_zero, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hdet_eq : ((M.submatrix id e).submatrix i.succAbove k.succAbove).det =
        (-1 : R) ^ (i.val + p.val) * submatrixMinor M (topBlockT₀ (r' + 1) (r' + 1) le_rfl) T' := by
      rw [hminor, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    have hsgn_k : sgnFinset (e k) T.val = k.val := sgnFinset_ofFinEmbEquiv_symm T k
    have hek_lt_t₀ : e k < t₀ := by
      rw [Fin.lt_def]; change (e k).val < n - (r' + 1) + i.val; omega
    have hp_val : p.val + 1 = sgnFinset t₀ T.val := by
      change sgnFinset t₀ ((insert t₀ T.val).erase (e k)) + 1 = sgnFinset t₀ T.val
      rw [sgnFinset_erase_of_lt_of_mem_add hek_lt_t₀ (Finset.mem_insert_of_mem hkT),
        sgnFinset_insert_of_le T.val le_rfl]
    have hpow : (-1 : R) ^ (i.val + k.val) * (-1 : R) ^ i.val * (-1 : R) ^ (i.val + p.val) =
        (-1 : R) ^ (sgnFinset (e k) T.val + sgnFinset t₀ T.val + i.val + 1) := by
      rw [hsgn_k, ← hp_val]
      have hsq : (-1 : R) ^ (i.val + k.val + i.val + (i.val + p.val)) * (-1 : R) ^ 2 =
          (-1 : R) ^ (2 * i.val + (k.val + (p.val + 1) + i.val + 1)) := by
        rw [← pow_add]; congr 1; ring
      rw [neg_one_sq, mul_one] at hsq
      rw [← pow_add, ← pow_add, hsq, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [hM_entry, hdet_eq, ← hT_ins']
    calc (-1 : R) ^ (i.val + k.val) *
          ((-1 : R) ^ i.val * gpYVarPure B hrn (singleReplaceT n (r' + 1) hrn i j)) *
          ((-1 : R) ^ (i.val + p.val) *
            submatrixMinor M (topBlockT₀ (r' + 1) (r' + 1) le_rfl) T')
        = ((-1 : R) ^ (i.val + k.val) * (-1 : R) ^ i.val * (-1 : R) ^ (i.val + p.val)) *
            gpYVarPure B hrn (singleReplaceT n (r' + 1) hrn i j) *
            submatrixMinor M (topBlockT₀ (r' + 1) (r' + 1) le_rfl) T' := by ring
      _ = _ := by rw [hpow]

/-- Characterization of the pure Grassmann–Plücker ideal as the ideal generated by the differences
`Y_T - |(B_Y)_{*, T}|` over `B[C_T : T ∈ P_r(n) \ {T₀}]`. -/
theorem gpIdealPure_eq_span_sub_minor_BY (B : Type*) [CommRing B] {n r : ℕ}
    (hrn : r ≤ n) (hr : 0 < r) :
    gpIdealPure B hrn hr =
      Ideal.span (Set.range fun T : Set.powersetCard (Fin n) r ↦
        gpYVarPure B hrn T -
          submatrixMinor (gpBYMatrixPure B hrn) (topBlockT₀ r r le_rfl) T) := by
  classical
  rcases Nat.exists_eq_succ_of_ne_zero hr.ne' with ⟨r', rfl⟩
  let R := MvPolynomial (SuppPureVar n (r' + 1) hrn) B
  let M := gpBYMatrixPure B hrn
  let T₀ := topBlockT₀ n (r' + 1) hrn
  refine le_antisymm ?_ ?_
  · rw [gpIdealPure_def, Ideal.span_le]
    rintro _ ⟨⟨L, S⟩, rfl⟩
    let J := Ideal.span (Set.range fun T : Set.powersetCard (Fin n) (r' + 1) ↦
      gpYVarPure B hrn T - submatrixMinor M (topBlockT₀ (r' + 1) (r' + 1) le_rfl) T)
    change gpPolyPure B hrn hr L S ∈ J
    have hdiff (T : Set.powersetCard (Fin n) (r' + 1)) :
        gpYVarPure B hrn T - submatrixMinor M (topBlockT₀ (r' + 1) (r' + 1) le_rfl) T ∈ J :=
      Ideal.subset_span ⟨T, rfl⟩
    have hsub :
        gpPolyPure B hrn hr L S -
          ∑ i ∈ (S.val \ L.val).attach,
            (-1 : R) ^ (sgnFinset i.1 S.val + sgnFinset i.1 L.val) *
              submatrixMinor M (topBlockT₀ (r' + 1) (r' + 1) le_rfl)
                (insCard L (Finset.mem_sdiff.mp i.2).2) *
              submatrixMinor M (topBlockT₀ (r' + 1) (r' + 1) le_rfl)
                (erCard S (Finset.mem_sdiff.mp i.2).1) ∈ J := by
      rw [gpPolyPure_def, ← Finset.sum_sub_distrib]
      refine J.sum_mem fun i _ ↦ ?_
      let T₁ := insCard L (Finset.mem_sdiff.mp i.2).2
      let T₂ := erCard S (Finset.mem_sdiff.mp i.2).1
      have hT₁ : (⟨insert i.1 L.val, by
          have hnot := (Finset.mem_sdiff.mp i.2).2
          rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem hnot, L.prop]; simp⟩ :
          Set.powersetCard (Fin n) (r' + 1)) = T₁ := Subtype.ext rfl
      have hT₂ : (⟨S.val.erase i.1, by
          have hmem := (Finset.mem_sdiff.mp i.2).1
          rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem hmem, S.prop]; simp⟩ :
          Set.powersetCard (Fin n) (r' + 1)) = T₂ := Subtype.ext rfl
      have hid :
          (-1 : R) ^ (sgnFinset i.1 S.val + sgnFinset i.1 L.val) * gpYVarPure B hrn T₁ *
              gpYVarPure B hrn T₂ -
            (-1 : R) ^ (sgnFinset i.1 S.val + sgnFinset i.1 L.val) *
              submatrixMinor M (topBlockT₀ (r' + 1) (r' + 1) le_rfl) T₁ *
              submatrixMinor M (topBlockT₀ (r' + 1) (r' + 1) le_rfl) T₂ =
            (-1 : R) ^ (sgnFinset i.1 S.val + sgnFinset i.1 L.val) *
              (gpYVarPure B hrn T₁ * (gpYVarPure B hrn T₂ -
                  submatrixMinor M (topBlockT₀ (r' + 1) (r' + 1) le_rfl) T₂) +
                (gpYVarPure B hrn T₁ -
                  submatrixMinor M (topBlockT₀ (r' + 1) (r' + 1) le_rfl) T₁) *
                  submatrixMinor M (topBlockT₀ (r' + 1) (r' + 1) le_rfl) T₂) := by ring
      rw [hT₁, hT₂, hid]
      exact J.mul_mem_left _ (J.add_mem (J.mul_mem_left _ (hdiff T₂))
        (J.mul_mem_right _ (hdiff T₁)))
    have hgp := sum_gp_submatrixMinor_eq_zero M L S
    have hgp' :
        (∑ i ∈ (S.val \ L.val).attach,
          (-1 : R) ^ (sgnFinset i.1 S.val + sgnFinset i.1 L.val) *
            submatrixMinor M (topBlockT₀ (r' + 1) (r' + 1) le_rfl)
              (insCard L (Finset.mem_sdiff.mp i.2).2) *
            submatrixMinor M (topBlockT₀ (r' + 1) (r' + 1) le_rfl)
              (erCard S (Finset.mem_sdiff.mp i.2).1)) = 0 := hgp
    rw [hgp', sub_zero] at hsub
    exact hsub
  · rw [Ideal.span_le]
    rintro _ ⟨T, rfl⟩
    change gpYVarPure B hrn T - submatrixMinor M (topBlockT₀ (r' + 1) (r' + 1) le_rfl) T ∈
      gpIdealPure B hrn hr
    have hind : ∀ (d : ℕ) (T : Set.powersetCard (Fin n) (r' + 1)),
        (T.val \ T₀.val).card = d →
        gpYVarPure B hrn T - submatrixMinor M (topBlockT₀ (r' + 1) (r' + 1) le_rfl) T ∈
          gpIdealPure B hrn hr := by
      intro d
      induction d with
      | zero =>
        intro T hcard
        have hsub : T.val ⊆ T₀.val :=
          Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard)
        have hT : T = T₀ := Subtype.ext (Finset.eq_of_subset_of_card_le hsub
          (by rw [T.prop, T₀.prop]))
        rw [hT, gpYVarPure_topBlockT₀, gpBYMinorPure_topBlockT₀, sub_self]
        exact (gpIdealPure B hrn hr).zero_mem
      | succ d ih =>
        intro T hcard
        have hne_sdiff : (T₀.val \ T.val).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have hsub : T₀.val ⊆ T.val := Finset.sdiff_eq_empty_iff_subset.mp hemp
          have hT : T₀ = T := Subtype.ext (Finset.eq_of_subset_of_card_le hsub
            (by rw [T.prop, T₀.prop]))
          rw [← hT, Finset.sdiff_self, Finset.card_empty] at hcard; omega
        obtain ⟨t₀_raw, ht₀_mem⟩ := hne_sdiff
        obtain ⟨ht₀_in, ht₀_not⟩ := Finset.mem_sdiff.mp ht₀_mem
        have ht₀_ge : n - (r' + 1) ≤ t₀_raw.val := (mem_topBlockT₀_iff hrn).mp ht₀_in
        let i : Fin (r' + 1) := ⟨t₀_raw.val - (n - (r' + 1)), by have := t₀_raw.isLt; omega⟩
        have ht₀_eq : (⟨n - (r' + 1) + i.val, by omega⟩ : Fin n) = t₀_raw :=
          Fin.ext (by simp [i]; omega)
        let t₀ : Fin n := ⟨n - (r' + 1) + i.val, by omega⟩
        have ht₀_in' : t₀ ∈ T₀.val := by dsimp only [t₀]; rw [ht₀_eq]; exact ht₀_in
        have ht₀_not' : t₀ ∉ T.val := by dsimp only [t₀]; rw [ht₀_eq]; exact ht₀_not
        let S := insCard T ht₀_not'
        let L := erCard T₀ ht₀_in'
        have hexp := submatrixMinor_gpBYMatrixPure_expand B hrn T i ht₀_not'
        have hSL : S.val \ L.val = insert t₀ (T.val \ T₀.val) := by
          ext y
          simp only [S, L, insCard, erCard, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          by_cases hy : y = t₀ <;> simp [hy, ht₀_not']
        have ht₀_notin_sdiff : t₀ ∉ T.val \ T₀.val := fun hc ↦ (Finset.mem_sdiff.mp hc).2 ht₀_in'
        have hF :
            gpPolyPure B hrn hr L S =
              (-1 : R) ^ (sgnFinset t₀ T.val + i.val) * gpYVarPure B hrn T +
                ∑ x ∈ (T.val \ T₀.val).attach,
                  (-1 : R) ^ sgnFinset x.1 T.val *
                    gpYVarPure B hrn (insCard L (fun hc ↦
                      (Finset.mem_sdiff.mp x.2).2 (Finset.mem_of_mem_erase hc))) *
                    gpYVarPure B hrn (erCard S (Finset.mem_insert_of_mem
                      (Finset.mem_sdiff.mp x.2).1)) := by
          rw [gpPolyPure_def]
          have hSL_attach :
              (∑ j ∈ (S.val \ L.val).attach,
                (-1 : R) ^ (sgnFinset j.1 S.val + sgnFinset j.1 L.val) *
                  gpYVarPure B hrn ⟨insert j.1 L.val, by
                    have hnot := (Finset.mem_sdiff.mp j.2).2
                    rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem hnot, L.prop]⟩ *
                  gpYVarPure B hrn ⟨S.val.erase j.1, by
                    have hmem := (Finset.mem_sdiff.mp j.2).1
                    rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem hmem, S.prop]; simp⟩) =
              ∑ j ∈ (insert t₀ (T.val \ T₀.val)).attach,
                (-1 : R) ^ (sgnFinset j.1 S.val + sgnFinset j.1 L.val) *
                  gpYVarPure B hrn (insCard L (by
                    have hj : j.1 ∈ S.val \ L.val := by rw [hSL]; exact j.2
                    exact (Finset.mem_sdiff.mp hj).2)) *
                  gpYVarPure B hrn (erCard S (by
                    have hj : j.1 ∈ S.val \ L.val := by rw [hSL]; exact j.2
                    exact (Finset.mem_sdiff.mp hj).1)) := by
            refine Finset.sum_bij (fun j _ ↦ ⟨j.1, by rw [← hSL]; exact j.2⟩)
              (fun _ _ ↦ Finset.mem_attach _ _)
              (fun a₁ _ a₂ _ h ↦ Subtype.ext (Subtype.mk.inj h))
              (fun b _ ↦ ⟨⟨b.1, by rw [hSL]; exact b.2⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)
              (fun j _ ↦ by congr 2)
          rw [hSL_attach]
          let t₀' : {x // x ∈ insert t₀ (T.val \ T₀.val)} := ⟨t₀, Finset.mem_insert_self _ _⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_attach _ t₀')]
          congr 1
          · have hsgnS : sgnFinset t₀ S.val = sgnFinset t₀ T.val :=
              sgnFinset_insert_of_le T.val le_rfl
            have hsgnL : sgnFinset t₀ L.val = i.val := by
              rw [show L.val = T₀.val.erase t₀ from rfl, sgnFinset_erase_self]
              have ht₀_emb : Set.powersetCard.ofFinEmbEquiv.symm T₀ i = t₀ := by
                rw [ofFinEmbEquiv_symm_topBlockT₀]
              rw [← ht₀_emb, sgnFinset_ofFinEmbEquiv_symm]
            have hinsL : insCard L (Finset.notMem_erase t₀ T₀.val) = T₀ :=
              Subtype.ext (Finset.insert_erase ht₀_in')
            have heraseS : erCard S (Finset.mem_insert_self _ _) = T :=
              Subtype.ext (Finset.erase_insert ht₀_not')
            rw [hsgnS, hsgnL, hinsL, heraseS, gpYVarPure_topBlockT₀, mul_one]
          · refine Finset.sum_bij
              (fun x hx ↦ ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left
                (fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h))⟩)
              (fun _ _ ↦ Finset.mem_attach _ _)
              (fun _ _ _ _ heq ↦ Subtype.ext (Subtype.mk.inj heq))
              (fun x _ ↦ ⟨⟨x.1, Finset.mem_insert_of_mem x.2⟩, Finset.mem_erase.mpr
                ⟨fun h ↦ ht₀_notin_sdiff ((Subtype.mk.inj h) ▸ x.2), Finset.mem_attach _ _⟩,
                Subtype.ext rfl⟩)
              (fun x hx ↦ ?_)
            have hx_ne : x.1 ≠ t₀ := fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h)
            have hx_sdiff : x.1 ∈ T.val \ T₀.val := (Finset.mem_insert.mp x.2).resolve_left hx_ne
            have hxT₀ : x.1 ∉ T₀.val := (Finset.mem_sdiff.mp hx_sdiff).2
            have hx_lt : x.1.val < n - (r' + 1) := by
              by_contra hge
              exact hxT₀ ((mem_topBlockT₀_iff hrn).mpr (Nat.le_of_not_lt hge))
            have hsgnS : sgnFinset x.1 S.val = sgnFinset x.1 T.val :=
              sgnFinset_insert_of_le T.val (by rw [Fin.le_def]; omega)
            have hsgnL : sgnFinset x.1 L.val = 0 := by
              rw [sgnFinset_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro y hy
              have hy_ge : n - (r' + 1) ≤ y.val :=
                (mem_topBlockT₀_iff hrn).mp (Finset.mem_of_mem_erase hy)
              rw [not_lt, Fin.le_def]; omega
            rw [hsgnS, hsgnL, add_zero]
        have hsign_mul :
            (-1 : R) ^ (sgnFinset t₀ T.val + i.val) *
              submatrixMinor M (topBlockT₀ (r' + 1) (r' + 1) le_rfl) T =
            -∑ x ∈ (T.val \ T₀.val).attach,
              (-1 : R) ^ sgnFinset x.1 T.val *
                gpYVarPure B hrn (insCard L (fun hc ↦
                  (Finset.mem_sdiff.mp x.2).2 (Finset.mem_of_mem_erase hc))) *
                submatrixMinor M (topBlockT₀ (r' + 1) (r' + 1) le_rfl)
                  (erCard S (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp x.2).1)) := by
          rw [show M = gpBYMatrixPure B hrn from rfl, hexp, Finset.mul_sum,
            ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hpow_x :
              (-1 : R) ^ (sgnFinset t₀ T.val + i.val) *
                (-1 : R) ^ (sgnFinset x.1 T.val + sgnFinset t₀ T.val + i.val + 1) =
              -((-1 : R) ^ sgnFinset x.1 T.val) := by
            rw [← pow_add]
            have harg : sgnFinset t₀ T.val + i.val +
                (sgnFinset x.1 T.val + sgnFinset t₀ T.val + i.val + 1) =
                2 * (sgnFinset t₀ T.val + i.val) + sgnFinset x.1 T.val + 1 := by ring
            rw [harg, pow_add, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]; ring
          rw [← mul_assoc, ← mul_assoc, hpow_x]
          ring
        have hid :
            (-1 : R) ^ (sgnFinset t₀ T.val + i.val) *
                (gpYVarPure B hrn T -
                  submatrixMinor M (topBlockT₀ (r' + 1) (r' + 1) le_rfl) T) =
              gpPolyPure B hrn hr L S -
                ∑ x ∈ (T.val \ T₀.val).attach,
                  (-1 : R) ^ sgnFinset x.1 T.val *
                    gpYVarPure B hrn (insCard L (fun hc ↦
                      (Finset.mem_sdiff.mp x.2).2 (Finset.mem_of_mem_erase hc))) *
                    (gpYVarPure B hrn (erCard S (Finset.mem_insert_of_mem
                        (Finset.mem_sdiff.mp x.2).1)) -
                      submatrixMinor M (topBlockT₀ (r' + 1) (r' + 1) le_rfl)
                        (erCard S (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp x.2).1))) := by
          rw [mul_sub, hsign_mul, sub_neg_eq_add, hF, add_sub_assoc]
          congr 1
          rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ by ring
        have hmem_rhs :
            (-1 : R) ^ (sgnFinset t₀ T.val + i.val) *
              (gpYVarPure B hrn T - submatrixMinor M (topBlockT₀ (r' + 1) (r' + 1) le_rfl) T) ∈
              gpIdealPure B hrn hr := by
          rw [hid]
          refine (gpIdealPure B hrn hr).sub_mem (gpPolyPure_mem_gpIdealPure B hrn hr L S) ?_
          refine (gpIdealPure B hrn hr).sum_mem fun x _ ↦
            (gpIdealPure B hrn hr).mul_mem_left _ (ih (erCard S (Finset.mem_insert_of_mem
              (Finset.mem_sdiff.mp x.2).1)) ?_)
          have h_sdiff_eq :
              (erCard S (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp x.2).1)).val \ T₀.val =
                (T.val \ T₀.val).erase x.1 := by
            ext y
            simp only [erCard, S, insCard, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
            by_cases hy : y = t₀ <;> simp [hy, ht₀_in', and_assoc]
          rw [h_sdiff_eq, Finset.card_erase_of_mem x.2, hcard]; simp
        have hmul_back := (gpIdealPure B hrn hr).mul_mem_left
          ((-1 : R) ^ (sgnFinset t₀ T.val + i.val)) hmem_rhs
        have hcancel :
            (-1 : R) ^ (sgnFinset t₀ T.val + i.val) *
              ((-1 : R) ^ (sgnFinset t₀ T.val + i.val) *
                (gpYVarPure B hrn T -
                  submatrixMinor M (topBlockT₀ (r' + 1) (r' + 1) le_rfl) T)) =
              gpYVarPure B hrn T - submatrixMinor M (topBlockT₀ (r' + 1) (r' + 1) le_rfl) T := by
          rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
        rwa [hcancel] at hmul_back
    exact hind (T.val \ T₀.val).card T rfl

end PureGrassmannPlucker

/-! ### 2. Matrices `B_Y` and Grassmann–Plücker ideal in `R_supp` -/

section SupportGrassmannPluckerAndBY

/-- Canonical `Fq`-algebra inclusion `Fq[x_1, ..., x_k] →ₐ[Fq] R̃_supp`. -/
noncomputable def suppSubInclBase (Fq : Type*) [CommRing Fq] (k n r : ℕ) (hrn : r ≤ n) :
    MvPolynomial (Fin k) Fq →ₐ[Fq] MvPolynomial (SuppSubVar k n r hrn) Fq :=
  MvPolynomial.rename Sum.inl

theorem suppSubInclBase_def (Fq : Type*) [CommRing Fq] (k n r : ℕ) (hrn : r ≤ n) :
    suppSubInclBase Fq k n r hrn = MvPolynomial.rename Sum.inl := rfl

@[simp]
theorem suppSubInclBase_X (Fq : Type*) [CommRing Fq] (k n r : ℕ) (hrn : r ≤ n) (s : Fin k) :
    suppSubInclBase Fq k n r hrn (MvPolynomial.X s) = MvPolynomial.X (Sum.inl s) :=
  MvPolynomial.rename_X _ _

@[simp]
theorem suppSubIncl_suppSubInclBase (Fq : Type*) [CommRing Fq] (k n r : ℕ) (hrn : r ≤ n)
    (p : MvPolynomial (Fin k) Fq) :
    suppSubIncl Fq k n r hrn (suppSubInclBase Fq k n r hrn p) = suppIncl Fq k n r hrn p := by
  rw [suppSubIncl_def, suppSubInclBase_def, suppIncl_def, MvPolynomial.rename_rename]
  rfl

/-- The `r × n` matrix `B_Y` over `R̃_supp = R[C_{T_{i,j}}]`. -/
noncomputable def suppSubBYMatrix (Fq : Type*) [CommRing Fq] (k : ℕ) {n r : ℕ} (hrn : r ≤ n) :
    Matrix (Fin r) (Fin n) (MvPolynomial (SuppSubVar k n r hrn) Fq) :=
  ksByMatrix hrn fun p ↦
    (-1 : MvPolynomial (SuppSubVar k n r hrn) Fq) ^ (p.1.val + 1) *
      MvPolynomial.X (Sum.inr ⟨singleReplaceT n r hrn p.1 p.2, p.1, p.2, rfl⟩)

theorem suppSubBYMatrix_def (Fq : Type*) [CommRing Fq] (k : ℕ) {n r : ℕ} (hrn : r ≤ n) :
    suppSubBYMatrix Fq k hrn =
      ksByMatrix hrn fun p ↦
        (-1 : MvPolynomial (SuppSubVar k n r hrn) Fq) ^ (p.1.val + 1) *
          MvPolynomial.X (Sum.inr ⟨singleReplaceT n r hrn p.1 p.2, p.1, p.2, rfl⟩) := rfl

@[simp]
theorem suppSubBYMatrix_apply_lt (Fq : Type*) [CommRing Fq] (k : ℕ) {n r : ℕ} (hrn : r ≤ n)
    (i : Fin r) (j : Fin (n - r)) :
    suppSubBYMatrix Fq k hrn i (Fin.castLE (Nat.sub_le n r) j) =
      (-1 : MvPolynomial (SuppSubVar k n r hrn) Fq) ^ i.val *
        MvPolynomial.X (Sum.inr ⟨singleReplaceT n r hrn i j, i, j, rfl⟩) := by
  rw [suppSubBYMatrix_def, ksByMatrix_apply_castLE, pow_succ]
  ring

@[simp]
theorem suppSubBYMatrix_apply_ge (Fq : Type*) [CommRing Fq] (k : ℕ) {n r : ℕ} (hrn : r ≤ n)
    (i l : Fin r) :
    suppSubBYMatrix Fq k hrn i ⟨n - r + l.val, by omega⟩ = if i = l then 1 else 0 := by
  rw [suppSubBYMatrix_def, ksByMatrix_apply_add]

@[simp]
theorem suppSubBYMinor_topBlockT₀ (Fq : Type*) [CommRing Fq] (k : ℕ) {n r : ℕ} (hrn : r ≤ n) :
    submatrixMinor (suppSubBYMatrix Fq k hrn) (topBlockT₀ r r le_rfl) (topBlockT₀ n r hrn) = 1 :=
  ksByMinor_topBlockT₀ hrn _

@[simp]
theorem suppSubBYMinor_singleReplaceT (Fq : Type*) [CommRing Fq] (k : ℕ) {n r : ℕ}
    (hrn : r ≤ n) (i : Fin r) (j : Fin (n - r)) :
    submatrixMinor (suppSubBYMatrix Fq k hrn) (topBlockT₀ r r le_rfl)
        (singleReplaceT n r hrn i j) =
      MvPolynomial.X (Sum.inr ⟨singleReplaceT n r hrn i j, i, j, rfl⟩) := by
  change ksByMinor hrn _ (singleReplaceT n r hrn i j) = _
  rw [ksByMinor_singleReplaceT, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
    one_pow, one_mul]

/-- The `r × n` matrix `B_Y` over `R_supp = R[C_T : T ≠ T₀]`. -/
noncomputable def suppBYMatrix (Fq : Type*) [CommRing Fq] (k : ℕ) {n r : ℕ} (hrn : r ≤ n) :
    Matrix (Fin r) (Fin n) (MvPolynomial (SuppVar k n r hrn) Fq) :=
  ksByMatrix hrn fun p ↦
    (-1 : MvPolynomial (SuppVar k n r hrn) Fq) ^ (p.1.val + 1) *
      suppYVar Fq hrn (singleReplaceT n r hrn p.1 p.2)

theorem suppBYMatrix_def (Fq : Type*) [CommRing Fq] (k : ℕ) {n r : ℕ} (hrn : r ≤ n) :
    suppBYMatrix Fq k hrn =
      ksByMatrix hrn fun p ↦
        (-1 : MvPolynomial (SuppVar k n r hrn) Fq) ^ (p.1.val + 1) *
          suppYVar Fq hrn (singleReplaceT n r hrn p.1 p.2) := rfl

@[simp]
theorem suppBYMatrix_apply_lt (Fq : Type*) [CommRing Fq] (k : ℕ) {n r : ℕ} (hrn : r ≤ n)
    (i : Fin r) (j : Fin (n - r)) :
    suppBYMatrix Fq k hrn i (Fin.castLE (Nat.sub_le n r) j) =
      (-1 : MvPolynomial (SuppVar k n r hrn) Fq) ^ i.val *
        suppYVar Fq hrn (singleReplaceT n r hrn i j) := by
  rw [suppBYMatrix_def, ksByMatrix_apply_castLE, pow_succ]
  ring

@[simp]
theorem suppBYMatrix_apply_ge (Fq : Type*) [CommRing Fq] (k : ℕ) {n r : ℕ} (hrn : r ≤ n)
    (i l : Fin r) :
    suppBYMatrix Fq k hrn i ⟨n - r + l.val, by omega⟩ = if i = l then 1 else 0 := by
  rw [suppBYMatrix_def, ksByMatrix_apply_add]

theorem suppSubBYMatrix_map_suppSubIncl (Fq : Type*) [CommRing Fq] (k : ℕ) {n r : ℕ}
    (hrn : r ≤ n) :
    (suppSubBYMatrix Fq k hrn).map (suppSubIncl Fq k n r hrn).toRingHom =
      suppBYMatrix Fq k hrn := by
  apply Matrix.ext
  intro i t
  simp only [Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  by_cases ht : t.val < n - r
  · let j : Fin (n - r) := ⟨t.val, ht⟩
    have ht_eq : t = Fin.castLE (Nat.sub_le n r) j := Fin.ext rfl
    rw [ht_eq, suppSubBYMatrix_apply_lt, suppBYMatrix_apply_lt]
    simp only [map_mul, map_pow, map_neg, map_one, suppSubIncl_X_inr,
      suppYVar_of_ne Fq hrn (singleReplaceT_ne_topBlockT₀ n r hrn i j)]
  · let l : Fin r := ⟨t.val - (n - r), by omega⟩
    have ht_eq : t = ⟨n - r + l.val, by omega⟩ := Fin.ext (by simp [l]; omega)
    rw [ht_eq, suppSubBYMatrix_apply_ge, suppBYMatrix_apply_ge]
    split_ifs <;> simp

theorem gpBYMatrixPure_map_rename_inr (Fq : Type*) [CommRing Fq] (k : ℕ) {n r : ℕ}
    (hrn : r ≤ n) :
    (gpBYMatrixPure Fq hrn).map
        (MvPolynomial.rename (Sum.inr : SuppPureVar n r hrn → SuppVar k n r hrn)).toRingHom =
      suppBYMatrix Fq k hrn := by
  apply Matrix.ext
  intro i t
  simp only [Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  by_cases ht : t.val < n - r
  · let j : Fin (n - r) := ⟨t.val, ht⟩
    have ht_eq : t = Fin.castLE (Nat.sub_le n r) j := Fin.ext rfl
    rw [ht_eq, gpBYMatrixPure_apply_lt, suppBYMatrix_apply_lt]
    simp only [map_mul, map_pow, map_neg, map_one, rename_inr_gpYVarPure]
  · let l : Fin r := ⟨t.val - (n - r), by omega⟩
    have ht_eq : t = ⟨n - r + l.val, by omega⟩ := Fin.ext (by simp [l]; omega)
    rw [ht_eq, gpBYMatrixPure_apply_ge, suppBYMatrix_apply_ge]
    split_ifs <;> simp

@[simp]
theorem suppBYMinor_topBlockT₀ (Fq : Type*) [CommRing Fq] (k : ℕ) {n r : ℕ} (hrn : r ≤ n) :
    submatrixMinor (suppBYMatrix Fq k hrn) (topBlockT₀ r r le_rfl) (topBlockT₀ n r hrn) = 1 :=
  ksByMinor_topBlockT₀ hrn _

@[simp]
theorem suppBYMinor_singleReplaceT (Fq : Type*) [CommRing Fq] (k : ℕ) {n r : ℕ} (hrn : r ≤ n)
    (i : Fin r) (j : Fin (n - r)) :
    submatrixMinor (suppBYMatrix Fq k hrn) (topBlockT₀ r r le_rfl) (singleReplaceT n r hrn i j) =
      suppYVar Fq hrn (singleReplaceT n r hrn i j) := by
  change ksByMinor hrn _ (singleReplaceT n r hrn i j) = _
  rw [ksByMinor_singleReplaceT, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
    one_pow, one_mul]

/-- The Grassmann–Plücker polynomial `F_{L, S}` in `R_supp = R[C_T : T ≠ T₀]` for `0 < r`,
`L ∈ P_{r-1}(n)`, and `S ∈ P_{r+1}(n)`. -/
noncomputable def gpPoly (Fq : Type*) [CommRing Fq] (k : ℕ) {n r : ℕ} (hrn : r ≤ n)
    (hr : 0 < r) (L : Set.powersetCard (Fin n) (r - 1))
    (S : Set.powersetCard (Fin n) (r + 1)) : MvPolynomial (SuppVar k n r hrn) Fq :=
  ∑ i ∈ (S.val \ L.val).attach,
    (-1 : MvPolynomial (SuppVar k n r hrn) Fq) ^ (sgnFinset i.1 S.val + sgnFinset i.1 L.val) *
      suppYVar Fq hrn ⟨insert i.1 L.val, by
        have hnot : i.1 ∉ L.val := (Finset.mem_sdiff.mp i.2).2
        rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem hnot, L.prop]; omega⟩ *
      suppYVar Fq hrn ⟨S.val.erase i.1, by
        have hmem : i.1 ∈ S.val := (Finset.mem_sdiff.mp i.2).1
        rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem hmem, S.prop]; omega⟩

theorem gpPoly_def (Fq : Type*) [CommRing Fq] (k : ℕ) {n r : ℕ} (hrn : r ≤ n) (hr : 0 < r)
    (L : Set.powersetCard (Fin n) (r - 1)) (S : Set.powersetCard (Fin n) (r + 1)) :
    gpPoly Fq k hrn hr L S =
      ∑ i ∈ (S.val \ L.val).attach,
        (-1 : MvPolynomial (SuppVar k n r hrn) Fq) ^
            (sgnFinset i.1 S.val + sgnFinset i.1 L.val) *
          suppYVar Fq hrn ⟨insert i.1 L.val, by
            have hnot : i.1 ∉ L.val := (Finset.mem_sdiff.mp i.2).2
            rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem hnot, L.prop]; omega⟩ *
          suppYVar Fq hrn ⟨S.val.erase i.1, by
            have hmem : i.1 ∈ S.val := (Finset.mem_sdiff.mp i.2).1
            rw [Set.powersetCard.mem_iff, Finset.card_erase_of_mem hmem, S.prop]; omega⟩ := rfl

@[simp]
theorem rename_inr_gpPolyPure (Fq : Type*) [CommRing Fq] (k : ℕ) {n r : ℕ} (hrn : r ≤ n)
    (hr : 0 < r) (L : Set.powersetCard (Fin n) (r - 1))
    (S : Set.powersetCard (Fin n) (r + 1)) :
    MvPolynomial.rename (Sum.inr : SuppPureVar n r hrn → SuppVar k n r hrn)
        (gpPolyPure Fq hrn hr L S) =
      gpPoly Fq k hrn hr L S := by
  rw [gpPolyPure_def, gpPoly_def]
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, rename_inr_gpYVarPure]

/-- The Grassmann–Plücker ideal `I_GP` inside `R_supp = R[C_T : T ≠ T₀]`. -/
noncomputable def gpIdeal (Fq : Type*) [CommRing Fq] (k : ℕ) {n r : ℕ} (hrn : r ≤ n)
    (hr : 0 < r) : Ideal (MvPolynomial (SuppVar k n r hrn) Fq) :=
  Ideal.span
    (Set.range fun p : Set.powersetCard (Fin n) (r - 1) × Set.powersetCard (Fin n) (r + 1) ↦
      gpPoly Fq k hrn hr p.1 p.2)

theorem gpIdeal_def (Fq : Type*) [CommRing Fq] (k : ℕ) {n r : ℕ} (hrn : r ≤ n) (hr : 0 < r) :
    gpIdeal Fq k hrn hr =
      Ideal.span
        (Set.range fun p : Set.powersetCard (Fin n) (r - 1) × Set.powersetCard (Fin n) (r + 1) ↦
          gpPoly Fq k hrn hr p.1 p.2) := rfl

theorem gpIdeal_eq_map_gpIdealPure (Fq : Type*) [CommRing Fq] (k : ℕ) {n r : ℕ}
    (hrn : r ≤ n) (hr : 0 < r) :
    gpIdeal Fq k hrn hr =
      (gpIdealPure Fq hrn hr).map
        (MvPolynomial.rename (Sum.inr : SuppPureVar n r hrn → SuppVar k n r hrn)).toRingHom := by
  rw [gpIdealPure_def, Ideal.map_span, gpIdeal_def, ← Set.range_comp]
  congr 1; ext x; simp [Function.comp_apply]

/-- Characterization of the Grassmann–Plücker ideal inside `R_supp` as the ideal generated by
`Y_T - |(B_Y)_{*, T}|` for `T ∈ P_r(n)`. -/
theorem gpIdeal_eq_span_sub_minor_BY (Fq : Type*) [CommRing Fq] (k : ℕ) {n r : ℕ}
    (hrn : r ≤ n) (hr : 0 < r) :
    gpIdeal Fq k hrn hr =
      Ideal.span (Set.range fun T : Set.powersetCard (Fin n) r ↦
        suppYVar Fq hrn T -
          submatrixMinor (suppBYMatrix Fq k hrn) (topBlockT₀ r r le_rfl) T) := by
  rw [gpIdeal_eq_map_gpIdealPure, gpIdealPure_eq_span_sub_minor_BY Fq hrn hr, Ideal.map_span,
    ← Set.range_comp]
  congr 1
  ext p
  simp only [Set.mem_range, Function.comp_apply]
  refine exists_congr fun T ↦ ?_
  rw [map_sub, map_submatrixMinor, gpBYMatrixPure_map_rename_inr,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_inr_gpYVarPure]

end SupportGrassmannPluckerAndBY

end Papers.arxiv_2609_07223
