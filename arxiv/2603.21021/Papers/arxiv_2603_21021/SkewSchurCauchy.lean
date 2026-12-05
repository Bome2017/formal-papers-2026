module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shane Chern, Theresia Eisenkölbl, Ilse
   Fischer, Moritz Gangl, Mona Gatzweiler, Álvaro Gutiérrez, Christian Krattenthaler, Nishu
   Kumari, Markus Reibnegger, Marcus Schönfelder, Atsuro Yoshida, "More minor summation
   formulae", arXiv:2603.21021, https://arxiv.org/abs/2603.21021. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SymmetricFunction.BiAlphabet
public import PaperLib.Combinatorics.SymmetricFunction.SkewSchur
public import PaperLib.Combinatorics.SymmetricFunction.StablePieri
public import Papers.arxiv_2603_21021.Basic
public import TauCeti.Combinatorics.Young.OfRowLens

import PaperLib.Combinatorics.SymmetricFunction.Bases
import PaperLib.Combinatorics.SymmetricFunction.SkewJacobiTrudi
import PaperLib.LinearAlgebra.Determinant.LaplaceExpansion
import Papers.arxiv_2603_21021.AsymmetricMinorSummation

/-!
# A Cauchy-Type Identity for Skew Schur Functions

Formalization of Subsection `\label{sec:Cauchy}` (`\label{eq:Schur}`, `\label{thm:Cauchy}`,
`\label{eq:Cauchy}`) of Chern et al., *More minor summation formulae*
(`minorsum.tex`, lines 1323--1389):

1. **Stable signed-degree complete homogeneous symmetric functions (`stableHsymmInt`) and
   stable skew Jacobi--Trudi identity (`of_stableSkewSchur_eq_det_stableHsymmInt`)**:
   lifts `TauCeti.skewSchurPoly_eq_det_hsymmInt` to `TauCeti.SymmetricFunction R` via
   `TauCeti.SymmetricFunction.ext_specialization`.
2. **Subset-to-Young-diagram correspondence (`diagramOfFinset`)**:
   maps each `(m / 2)`-subset `I = {i_0 < i_1 < ⋯ < i_{m/2 - 1}} ⊆ Fin n` to the Young diagram
   `λ(I) = (i_{m/2 - 1} - (m / 2 - 1), …, i_1 - 1, i_0)` via `YoungDiagram.ofRowLensFin`, and
   proves that `(diagramOfFinset J).InterlacedBy (diagramOfFinset I)` (horizontal strip
   `λ(J) / λ(I)`) is equivalent to `IsWeakStrictPair I J`.
3. **Cauchy-type identity for skew Schur functions (`skewSchur_cauchy_pfaffian`,
   `skewSchur_cauchy_pfaffian_union`)**:
   for every even `m : ℕ` and arbitrary `n : ℕ`, over any commutative ring `R`, in the
   bi-alphabet symmetric function algebra `TauCeti.SymmetricFunction.BiSym R`:
   ```
   ∑_{R ∪ S = Finset.univ, |R| = |S| = m/2} (-1)^(∑ r ∈ R, r) *
     ∑_{I, J ⊆ Fin n, |I| = |J| = m/2, λ(J)/λ(I) hor. strip}
       s_{λ(I)/λ(R)}[X] ⊗ s_{λ(J)/λ(S)}[Y]
   = Pf(∑_{k ≤ l < n} (h_{k - i}[X] ⊗ h_{l - j}[Y] - h_{k - j}[X] ⊗ h_{l - i}[Y]))_{i, j < m}.
   ```
   Proved by specializing `\label{thm:AB2}` (`sum_isWeakStrictChain_det_altCols_eq_evenPfaffian`)
   to `A_{i, j} = inlX R (h_{j - i})` and `B_{i, j} = inrY R (h_{j - i})`, expanding
   `det (colConcat A B I J)` along the first `m / 2` columns via
   `Matrix.det_eq_columnMinorSum_of_forall_mem_iff_lt`, cancelling `(-1)^C(m/2, 2)`, and reversing
   rows and columns via `Fin.revPerm`.
4. **Non-vacuity witness (`skewSchur_cauchy_pfaffian_nontrivial_fin_two`)**:
   concrete `[Nontrivial R]` evaluation for `m = 2, n = 2` showing both sides equal
   `1 + (h_1[X] ⊗ 1 - 1 ⊗ h_1[Y]) ≠ 0`.

## Main declarations

* `stableHsymmInt`, `stableHsymmInt_of_nonneg`, `stableHsymmInt_of_neg`,
  `specialization_stableHsymmInt`
* `of_stableSkewSchur_eq_det_stableHsymmInt` (`\label{eq:Schur}`)
* `diagramOfFinset`, `rowLen_diagramOfFinset_fin`, `colLen_zero_diagramOfFinset_le`,
  `interlacedBy_diagramOfFinset_iff`
* `skewSchur_cauchy_pfaffian`, `skewSchur_cauchy_pfaffian_union` (`\label{thm:Cauchy}`,
  `\label{eq:Cauchy}`)
* `skewSchur_cauchy_pfaffian_nontrivial_fin_two`

## Source correspondence

* `minorsum.tex`:
  - Equation `\label{eq:Schur}` (lines 1348--1351): `of_stableSkewSchur_eq_det_stableHsymmInt`.
  - Theorem `\label{thm:Cauchy}`, Equation `\label{eq:Cauchy}` (lines 1353--1389):
    `skewSchur_cauchy_pfaffian`, `skewSchur_cauchy_pfaffian_union`.

-/

@[expose] public section

namespace Papers.arxiv_2603_21021

open Matrix
open scoped TensorProduct

section StableSkewJacobiTrudi

/-- Complete homogeneous symmetric function `h_z` in `TauCeti.SymmetricFunction R` indexed by
`z : ℤ`, equal to `DirectSum.of _ z.toNat (TauCeti.stableHsymm R z.toNat)` for `0 ≤ z` and `0` for
`z < 0`. -/
noncomputable def stableHsymmInt (R : Type*) [CommRing R] (z : ℤ) :
    TauCeti.SymmetricFunction R :=
  if 0 ≤ z then DirectSum.of _ z.toNat (TauCeti.stableHsymm R z.toNat) else 0

theorem stableHsymmInt_def (R : Type*) [CommRing R] (z : ℤ) :
    stableHsymmInt R z =
      if 0 ≤ z then DirectSum.of _ z.toNat (TauCeti.stableHsymm R z.toNat) else 0 := rfl

@[simp]
theorem stableHsymmInt_of_nonneg (R : Type*) [CommRing R] {z : ℤ} (hz : 0 ≤ z) :
    stableHsymmInt R z = DirectSum.of _ z.toNat (TauCeti.stableHsymm R z.toNat) :=
  ite_eq_left hz

@[simp]
theorem stableHsymmInt_of_neg (R : Type*) [CommRing R] {z : ℤ} (hz : z < 0) :
    stableHsymmInt R z = 0 :=
  ite_eq_right (not_le.mpr hz)

@[simp]
theorem specialization_stableHsymmInt (R : Type*) [CommRing R] (d : ℕ) (z : ℤ) :
    TauCeti.SymmetricFunction.specialization R d (stableHsymmInt R z) =
      TauCeti.hsymmInt (Fin d) R z := by
  by_cases hz : 0 ≤ z
  · rw [stableHsymmInt_of_nonneg R hz, TauCeti.SymmetricFunction.specialization_of,
      TauCeti.coe_stableSymmetricProj_stableHsymm, TauCeti.hsymmInt_of_nonneg hz]
  · have hlt : z < 0 := not_le.mp hz
    rw [stableHsymmInt_of_neg R hlt, map_zero, TauCeti.hsymmInt_of_neg hlt]

/-- **Stable skew Jacobi--Trudi identity**: for any commutative ring `R`,
Young diagrams `inner` and `outer`, and `r : ℕ` with `inner.colLen 0 ≤ r` and
`outer.colLen 0 ≤ r`, the graded skew Schur function `s_{outer / inner}` in
`TauCeti.SymmetricFunction R` equals the `r × r` determinant
`det (h_{outer_i - i - (inner_j - j)})_{0 ≤ i, j < r}`. -/
theorem of_stableSkewSchur_eq_det_stableHsymmInt {R : Type*} [CommRing R]
    (inner outer : YoungDiagram) {r : ℕ}
    (hinner : inner.colLen 0 ≤ r) (houter : outer.colLen 0 ≤ r) :
    (DirectSum.of (fun n ↦ TauCeti.stableSymmetricSubmodule R n) (outer.card - inner.card)
        (TauCeti.stableSkewSchur R inner outer) : TauCeti.SymmetricFunction R) =
      (Matrix.of fun i j : Fin r ↦
        stableHsymmInt R
          ((outer.rowLen i : ℤ) - (i : ℕ) - ((inner.rowLen j : ℤ) - (j : ℕ)))).det := by
  refine TauCeti.SymmetricFunction.ext_specialization fun d ↦ ?_
  rw [TauCeti.SymmetricFunction.specialization_of_stableSkewSchur,
    TauCeti.skewSchurPoly_eq_det_hsymmInt d R inner outer hinner houter, AlgHom.map_det]
  congr 1
  ext i j
  simp

end StableSkewJacobiTrudi

section SubsetPartition

private lemma card_eq {α : Type*} {k : ℕ} (s : Set.powersetCard α k) : s.val.card = k := s.prop

private def embOf {n k : ℕ} (I : Set.powersetCard (Fin n) k) : Fin k ↪o Fin n :=
  I.val.orderEmbOfFin (card_eq I)

private lemma le_embOf {n k : ℕ} (I : Set.powersetCard (Fin n) k) (r : Fin k) :
    r.1 ≤ (embOf I r).1 := by
  obtain ⟨m, hm⟩ := r
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have h1 : m ≤ (embOf I ⟨m, by omega⟩).1 := ih (by omega)
    have hlt : (⟨m, by omega⟩ : Fin k) < ⟨m + 1, hm⟩ := Nat.lt_succ_self _
    have h2 : (embOf I ⟨m, by omega⟩).1 < (embOf I ⟨m + 1, hm⟩).1 :=
      Fin.lt_def.mp ((embOf I).strictMono hlt)
    change m + 1 ≤ (embOf I ⟨m + 1, hm⟩).1
    omega

private lemma strictMono_embOf_add_le {n k : ℕ} (I : Set.powersetCard (Fin n) k) (d : ℕ) :
    ∀ (u : Fin k) (hud : (u : ℕ) + d < k),
      (embOf I u).1 + d ≤ (embOf I ⟨(u : ℕ) + d, hud⟩).1 := by
  induction d with
  | zero =>
    intro u _
    simp
  | succ d ih =>
    intro u hud
    have h1 := ih u (by omega)
    have hlt : (⟨(u : ℕ) + d, by omega⟩ : Fin k) < ⟨(u : ℕ) + (d + 1), hud⟩ := by
      simp [Fin.lt_def]
    have h2 : (embOf I ⟨(u : ℕ) + d, by omega⟩).1 <
        (embOf I ⟨(u : ℕ) + (d + 1), hud⟩).1 :=
      Fin.lt_def.mp ((embOf I).strictMono hlt)
    omega

/-- Antitonicity of the row lengths `i_{k-1-r} - (k-1-r)` associated to a `k`-subset
`I ⊆ Fin n`. -/
theorem antitone_rowLensOfFinset {n k : ℕ} (I : Set.powersetCard (Fin n) k) :
    Antitone (fun r : Fin k ↦
      (I.val.orderEmbOfFin I.prop (Fin.rev r) : ℕ) - (Fin.rev r : ℕ)) := by
  intro r₁ r₂ hr
  have hrev : (Fin.rev r₂ : ℕ) ≤ (Fin.rev r₁ : ℕ) := by
    simp only [Fin.val_rev]
    omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hrev
  have hu₁ : Fin.rev r₁ = ⟨(Fin.rev r₂ : ℕ) + d, by rw [← hd]; exact (Fin.rev r₁).isLt⟩ :=
    Fin.ext hd
  have hstep : (embOf I (Fin.rev r₂)).1 + d ≤ (embOf I (Fin.rev r₁)).1 := by
    rw [hu₁]
    exact strictMono_embOf_add_le I d (Fin.rev r₂) (by rw [← hd]; exact (Fin.rev r₁).isLt)
  dsimp only [embOf] at hstep ⊢
  omega

/-- Young diagram `λ(I) = (i_{k-1} - (k-1), …, i_1 - 1, i_0)` associated to a `k`-subset
`I = {i_0 < i_1 < ⋯ < i_{k-1}} ⊆ Fin n`. -/
def diagramOfFinset {n k : ℕ} (I : Set.powersetCard (Fin n) k) : YoungDiagram :=
  YoungDiagram.ofRowLensFin
    (fun r : Fin k ↦ (I.val.orderEmbOfFin I.prop (Fin.rev r) : ℕ) - (Fin.rev r : ℕ))
    (antitone_rowLensOfFinset I)

@[simp]
theorem rowLen_diagramOfFinset_fin {n k : ℕ} (I : Set.powersetCard (Fin n) k) (r : Fin k) :
    (diagramOfFinset I).rowLen r =
      (I.val.orderEmbOfFin I.prop (Fin.rev r) : ℕ) - (Fin.rev r : ℕ) :=
  YoungDiagram.rowLen_ofRowLensFin _ _ r

theorem rowLen_diagramOfFinset_eq_zero_of_le {n k : ℕ} (I : Set.powersetCard (Fin n) k)
    {r : ℕ} (hr : k ≤ r) :
    (diagramOfFinset I).rowLen r = 0 :=
  YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hr

theorem colLen_zero_diagramOfFinset_le {n k : ℕ} (I : Set.powersetCard (Fin n) k) :
    (diagramOfFinset I).colLen 0 ≤ k :=
  YoungDiagram.colLen_zero_ofRowLensFin_le _ _

/-- The skew shape `λ(J) / λ(I)` is a horizontal strip (`(diagramOfFinset J).InterlacedBy
(diagramOfFinset I)`) if and only if `(I, J)` is a weak-strict interlacing pair
`i_0 ≤ j_0 < i_1 ≤ j_1 < ⋯`. -/
theorem interlacedBy_diagramOfFinset_iff {n k : ℕ}
    (I J : Set.powersetCard (Fin n) k) :
    (diagramOfFinset J).InterlacedBy (diagramOfFinset I) ↔ IsWeakStrictPair I J := by
  rw [YoungDiagram.interlacedBy_iff, isWeakStrictPair_iff]
  constructor
  · intro h
    refine ⟨fun r _ ↦ ?_, fun r hr ↦ ?_⟩
    · have hu := (h (Fin.rev r)).2
      simp only [rowLen_diagramOfFinset_fin, Fin.rev_rev] at hu
      have hgeI : (r : ℕ) ≤ (I.val.orderEmbOfFin I.prop r : ℕ) := le_embOf I r
      have hgeJ : (r : ℕ) ≤ (J.val.orderEmbOfFin J.prop r : ℕ) := le_embOf J r
      change (I.val.orderEmbOfFin I.prop r : ℕ) ≤ (J.val.orderEmbOfFin J.prop r : ℕ)
      omega
    · let u : Fin k := ⟨k - 1 - (r.1 + 1), by omega⟩
      have hu := (h u).1
      have hrev_u : Fin.rev u = ⟨r.1 + 1, hr⟩ := Fin.ext (by simp [u]; omega)
      have hrev_succ : (u : ℕ) + 1 = (Fin.rev r : ℕ) := by simp [u]; omega
      rw [hrev_succ, rowLen_diagramOfFinset_fin, rowLen_diagramOfFinset_fin, hrev_u,
        Fin.rev_rev] at hu
      have hge : (r : ℕ) ≤ (J.val.orderEmbOfFin J.prop r : ℕ) := le_embOf J r
      have hge' : (⟨r.1 + 1, hr⟩ : Fin k).1 ≤
          (I.val.orderEmbOfFin I.prop ⟨r.1 + 1, hr⟩ : ℕ) :=
        le_embOf I ⟨r.1 + 1, hr⟩
      have hval : ((⟨r.1 + 1, hr⟩ : Fin k) : ℕ) = r.1 + 1 := rfl
      rw [hval] at hu hge'
      change (J.val.orderEmbOfFin J.prop r : ℕ) <
        (I.val.orderEmbOfFin I.prop ⟨r.1 + 1, hr⟩ : ℕ)
      omega
  · rintro ⟨h1, h2⟩ u
    refine ⟨?_, ?_⟩
    · by_cases hu1 : u + 1 < k
      · let r : Fin k := ⟨k - 1 - (u + 1), by omega⟩
        have hrev_r : (Fin.rev r : ℕ) = u + 1 := by simp [r]; omega
        have hrev_u : Fin.rev (⟨u, by omega⟩ : Fin k) = ⟨r.1 + 1, by simp [r]; omega⟩ :=
          Fin.ext (by simp [r]; omega)
        have hlt := h2 r (by simp [r]; omega)
        have hge : (r : ℕ) ≤ (J.val.orderEmbOfFin J.prop r : ℕ) := le_embOf J r
        have hrowJ : (diagramOfFinset J).rowLen (u + 1) =
            (diagramOfFinset J).rowLen (Fin.rev r) := by rw [hrev_r]
        have hrowI : (diagramOfFinset I).rowLen u =
            (diagramOfFinset I).rowLen (⟨u, by omega⟩ : Fin k) := rfl
        rw [hrowJ, hrowI, rowLen_diagramOfFinset_fin, rowLen_diagramOfFinset_fin,
          hrev_u, Fin.rev_rev]
        have hlt' : (J.val.orderEmbOfFin J.prop r : ℕ) <
            (I.val.orderEmbOfFin I.prop ⟨r.1 + 1, by simp [r]; omega⟩ : ℕ) := hlt
        have hval : ((⟨r.1 + 1, by simp [r]; omega⟩ : Fin k) : ℕ) = r.1 + 1 := rfl
        rw [hval]
        omega
      · rw [rowLen_diagramOfFinset_eq_zero_of_le J (by omega)]
        exact Nat.zero_le _
    · by_cases hu : u < k
      · have hle : (I.val.orderEmbOfFin I.prop (Fin.rev ⟨u, hu⟩) : ℕ) ≤
            (J.val.orderEmbOfFin J.prop (Fin.rev ⟨u, hu⟩) : ℕ) :=
          h1 (Fin.rev ⟨u, hu⟩) (Fin.rev ⟨u, hu⟩).isLt
        change (diagramOfFinset I).rowLen (⟨u, hu⟩ : Fin k) ≤
          (diagramOfFinset J).rowLen (⟨u, hu⟩ : Fin k)
        rw [rowLen_diagramOfFinset_fin, rowLen_diagramOfFinset_fin]
        omega
      · rw [rowLen_diagramOfFinset_eq_zero_of_le I (by omega),
          rowLen_diagramOfFinset_eq_zero_of_le J (by omega)]

end SubsetPartition

section CauchyIdentity

/-- Complement of a `k`-subset `s ⊆ Fin m` when `k + k = m`. -/
def complFinset {m k : ℕ} (hk : k + k = m) (s : Set.powersetCard (Fin m) k) :
    Set.powersetCard (Fin m) k :=
  ⟨s.valᶜ, by change s.valᶜ.card = k; rw [Finset.card_compl, Fintype.card_fin, s.prop]; omega⟩

private lemma neg_one_pow_sign_mul_choose_two {R : Type*} [Ring R] {m k : ℕ}
    (s : Set.powersetCard (Fin m) k) :
    (-1 : R) ^ k.choose 2 * (Set.powersetCard.sign s : R) =
      (-1 : R) ^ (∑ r ∈ s.val, (r : ℕ)) := by
  simp only [Set.powersetCard.sign_eq_neg_one_pow_sum, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one, ← pow_add]
  have hsum_id : ∑ a : Fin k, (a : ℕ) = k.choose 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun a ↦ a) k, Finset.sum_range_id, Nat.choose_two_right]
  rw [hsum_id]
  have hexp : k.choose 2 + (∑ r ∈ s.val, (r : ℕ) + k.choose 2) =
      (∑ r ∈ s.val, (r : ℕ)) + 2 * k.choose 2 := by omega
  rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

private lemma det_stableHsymmInt_submatrix_eq_skewSchur {m n k : ℕ} {R : Type*} [CommRing R]
    (s : Set.powersetCard (Fin m) k) (I : Set.powersetCard (Fin n) k) :
    (Matrix.of fun a b : Fin k ↦
      stableHsymmInt R
        ((I.val.orderEmbOfFin I.prop b : ℤ) - (s.val.orderEmbOfFin s.prop a : ℤ))).det =
      (DirectSum.of (fun d ↦ TauCeti.stableSymmetricSubmodule R d)
        ((diagramOfFinset I).card - (diagramOfFinset s).card)
        (TauCeti.stableSkewSchur R (diagramOfFinset s) (diagramOfFinset I)) :
        TauCeti.SymmetricFunction R) := by
  rw [of_stableSkewSchur_eq_det_stableHsymmInt (diagramOfFinset s) (diagramOfFinset I)
    (colLen_zero_diagramOfFinset_le s) (colLen_zero_diagramOfFinset_le I)]
  let M : Matrix (Fin k) (Fin k) (TauCeti.SymmetricFunction R) :=
    Matrix.of fun a b : Fin k ↦
      stableHsymmInt R ((I.val.orderEmbOfFin I.prop b : ℤ) - (s.val.orderEmbOfFin s.prop a : ℤ))
  have hrev :
      (M.submatrix Fin.revPerm Fin.revPerm)ᵀ =
      Matrix.of fun i j : Fin k ↦
        stableHsymmInt R
          (((diagramOfFinset I).rowLen i : ℤ) - (i : ℕ) -
            (((diagramOfFinset s).rowLen j : ℤ) - (j : ℕ))) := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, Fin.revPerm_apply, Matrix.of_apply,
      M, rowLen_diagramOfFinset_fin]
    have hi : (Fin.rev i : ℕ) ≤ (I.val.orderEmbOfFin I.prop (Fin.rev i) : ℕ) :=
      le_embOf I (Fin.rev i)
    have hj : (Fin.rev j : ℕ) ≤ (s.val.orderEmbOfFin s.prop (Fin.rev j) : ℕ) :=
      le_embOf s (Fin.rev j)
    have hrev_i : ((Fin.rev i : ℕ) : ℤ) + ((i : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) := by
      exact_mod_cast (show (Fin.rev i : ℕ) + (i : ℕ) = k - 1 by simp; omega)
    have hrev_j : ((Fin.rev j : ℕ) : ℤ) + ((j : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) := by
      exact_mod_cast (show (Fin.rev j : ℕ) + (j : ℕ) = k - 1 by simp; omega)
    congr 1
    rw [Nat.cast_sub hi, Nat.cast_sub hj]
    linarith
  rw [← hrev, Matrix.det_transpose, Matrix.det_submatrix_equiv_self]

private lemma orderEmb_lt_set_eq {m k : ℕ} (hk : k ≤ m)
    (H : Finset (Fin m)) (hH : ∀ c : Fin m, c ∈ H ↔ c.1 < k) (hH_card : H.card = k) :
    ∀ a : Fin k, H.orderEmbOfFin hH_card a = ⟨a.1, by omega⟩ := by
  have hge : ∀ a : Fin k, a.1 ≤ (H.orderEmbOfFin hH_card a).1 := by
    intro ⟨u, hu⟩
    induction u with
    | zero => exact Nat.zero_le _
    | succ u ih =>
      let u0 : Fin k := ⟨u, by omega⟩
      let u1 : Fin k := ⟨u + 1, hu⟩
      have hu0 : u0.1 = u := rfl
      have hu1 : u1.1 = u + 1 := rfl
      have h1 : u0.1 ≤ (H.orderEmbOfFin hH_card u0).1 := ih (by omega)
      have hlt : u0 < u1 := by rw [Fin.lt_def, hu0, hu1]; omega
      have h2 : (H.orderEmbOfFin hH_card u0).1 < (H.orderEmbOfFin hH_card u1).1 :=
        Fin.lt_def.mp ((H.orderEmbOfFin hH_card).strictMono hlt)
      change u1.1 ≤ (H.orderEmbOfFin hH_card u1).1
      rw [hu0] at h1
      rw [hu1]
      omega
  have hle : ∀ d : ℕ, ∀ (hd : d < k),
      (H.orderEmbOfFin hH_card ⟨k - 1 - d, by omega⟩).1 ≤ k - 1 - d := by
    intro d
    induction d with
    | zero =>
      intro hd
      let u0 : Fin k := ⟨k - 1, by omega⟩
      have hu0 : u0.1 = k - 1 := rfl
      have hmem : H.orderEmbOfFin hH_card u0 ∈ H := Finset.orderEmbOfFin_mem H hH_card _
      have hlt : (H.orderEmbOfFin hH_card u0).1 < k := (hH _).mp hmem
      change (H.orderEmbOfFin hH_card ⟨k - 1 - 0, by omega⟩).1 ≤ k - 1 - 0
      have heq : (⟨k - 1 - 0, by omega⟩ : Fin k) = u0 := Fin.ext (by simp [hu0])
      rw [heq]
      omega
    | succ d ih =>
      intro hd
      let u0 : Fin k := ⟨k - 1 - (d + 1), by omega⟩
      let u1 : Fin k := ⟨k - 1 - d, by omega⟩
      have hu0 : u0.1 = k - 1 - (d + 1) := rfl
      have hu1 : u1.1 = k - 1 - d := rfl
      have h1 : (H.orderEmbOfFin hH_card u1).1 ≤ k - 1 - d := ih (by omega)
      have hlt : u0 < u1 := by rw [Fin.lt_def, hu0, hu1]; omega
      have h2 : (H.orderEmbOfFin hH_card u0).1 < (H.orderEmbOfFin hH_card u1).1 :=
        Fin.lt_def.mp ((H.orderEmbOfFin hH_card).strictMono hlt)
      change (H.orderEmbOfFin hH_card u0).1 ≤ k - 1 - (d + 1)
      omega
  intro a
  have h1 : a.1 ≤ (H.orderEmbOfFin hH_card a).1 := hge a
  have h2 : (H.orderEmbOfFin hH_card ⟨k - 1 - (k - 1 - a.1), by omega⟩).1 ≤
      k - 1 - (k - 1 - a.1) := hle (k - 1 - a.1) (by omega)
  have ha_eq : (⟨k - 1 - (k - 1 - a.1), by omega⟩ : Fin k) = a := Fin.ext (by dsimp; omega)
  have ha_val : k - 1 - (k - 1 - a.1) = a.1 := by omega
  rw [ha_eq, ha_val] at h2
  exact Fin.ext (le_antisymm h2 h1)

private lemma orderEmb_ge_set_eq {m k : ℕ} (hk : k ≤ m)
    (Hc : Finset (Fin m)) (hHc : ∀ c : Fin m, c ∈ Hc ↔ k ≤ c.1) (hHc_card : Hc.card = m - k) :
    ∀ b : Fin (m - k), Hc.orderEmbOfFin hHc_card b = ⟨k + b.1, by omega⟩ := by
  have hge : ∀ b : Fin (m - k), k + b.1 ≤ (Hc.orderEmbOfFin hHc_card b).1 := by
    intro ⟨u, hu⟩
    induction u with
    | zero =>
      let u0 : Fin (m - k) := ⟨0, hu⟩
      have hmem : Hc.orderEmbOfFin hHc_card u0 ∈ Hc := Finset.orderEmbOfFin_mem Hc hHc_card _
      have hge0 : k ≤ (Hc.orderEmbOfFin hHc_card u0).1 := (hHc _).mp hmem
      change k + 0 ≤ (Hc.orderEmbOfFin hHc_card u0).1
      omega
    | succ u ih =>
      let u0 : Fin (m - k) := ⟨u, by omega⟩
      let u1 : Fin (m - k) := ⟨u + 1, hu⟩
      have hu0 : u0.1 = u := rfl
      have hu1 : u1.1 = u + 1 := rfl
      have h1 : k + u ≤ (Hc.orderEmbOfFin hHc_card u0).1 := ih (by omega)
      have hlt : u0 < u1 := by rw [Fin.lt_def, hu0, hu1]; omega
      have h2 : (Hc.orderEmbOfFin hHc_card u0).1 < (Hc.orderEmbOfFin hHc_card u1).1 :=
        Fin.lt_def.mp ((Hc.orderEmbOfFin hHc_card).strictMono hlt)
      change k + (u + 1) ≤ (Hc.orderEmbOfFin hHc_card u1).1
      omega
  have hle : ∀ d : ℕ, ∀ (hd : d < m - k),
      (Hc.orderEmbOfFin hHc_card ⟨m - k - 1 - d, by omega⟩).1 ≤ m - 1 - d := by
    intro d
    induction d with
    | zero =>
      intro hd
      let u0 : Fin (m - k) := ⟨m - k - 1, by omega⟩
      have hu0 : u0.1 = m - k - 1 := rfl
      have hlt : (Hc.orderEmbOfFin hHc_card u0).1 < m :=
        (Hc.orderEmbOfFin hHc_card u0).isLt
      change (Hc.orderEmbOfFin hHc_card ⟨m - k - 1 - 0, by omega⟩).1 ≤ m - 1 - 0
      have heq : (⟨m - k - 1 - 0, by omega⟩ : Fin (m - k)) = u0 := Fin.ext (by simp [hu0])
      rw [heq]
      omega
    | succ d ih =>
      intro hd
      let u0 : Fin (m - k) := ⟨m - k - 1 - (d + 1), by omega⟩
      let u1 : Fin (m - k) := ⟨m - k - 1 - d, by omega⟩
      have hu0 : u0.1 = m - k - 1 - (d + 1) := rfl
      have hu1 : u1.1 = m - k - 1 - d := rfl
      have h1 : (Hc.orderEmbOfFin hHc_card u1).1 ≤ m - 1 - d := ih (by omega)
      have hlt : u0 < u1 := by rw [Fin.lt_def, hu0, hu1]; omega
      have h2 : (Hc.orderEmbOfFin hHc_card u0).1 < (Hc.orderEmbOfFin hHc_card u1).1 :=
        Fin.lt_def.mp ((Hc.orderEmbOfFin hHc_card).strictMono hlt)
      change (Hc.orderEmbOfFin hHc_card u0).1 ≤ m - 1 - (d + 1)
      omega
  intro b
  have h1 : k + b.1 ≤ (Hc.orderEmbOfFin hHc_card b).1 := hge b
  have h2 : (Hc.orderEmbOfFin hHc_card ⟨m - k - 1 - (m - k - 1 - b.1), by omega⟩).1 ≤
      m - 1 - (m - k - 1 - b.1) := hle (m - k - 1 - b.1) (by omega)
  have hb_eq : (⟨m - k - 1 - (m - k - 1 - b.1), by omega⟩ : Fin (m - k)) = b :=
    Fin.ext (by dsimp; omega)
  have hb_val : m - 1 - (m - k - 1 - b.1) = k + b.1 := by omega
  rw [hb_eq, hb_val] at h2
  exact Fin.ext (le_antisymm h2 h1)

private lemma orderEmbOfFin_val_eq {α : Type*} [LinearOrder α] (S : Finset α)
    {n₁ n₂ : ℕ} (h₁ : S.card = n₁) (h₂ : S.card = n₂)
    (i₁ : Fin n₁) (i₂ : Fin n₂) (hi : i₁.1 = i₂.1) :
    S.orderEmbOfFin h₁ i₁ = S.orderEmbOfFin h₂ i₂ := by
  subst h₁ h₂
  exact congrArg (S.orderEmbOfFin rfl) (Fin.ext hi)

private lemma det_colConcat_stableHsymm_eq_sum {m n k : ℕ} {R : Type*} [CommRing R]
    (hk : k + k = m) (I J : Set.powersetCard (Fin n) k) :
    let A : Matrix (Fin m) (Fin n) (TauCeti.SymmetricFunction.BiSym R) :=
      Matrix.of fun i j ↦
        TauCeti.SymmetricFunction.inlX R (stableHsymmInt R ((j : ℤ) - (i : ℤ)))
    let B : Matrix (Fin m) (Fin n) (TauCeti.SymmetricFunction.BiSym R) :=
      Matrix.of fun i j ↦
        TauCeti.SymmetricFunction.inrY R (stableHsymmInt R ((j : ℤ) - (i : ℤ)))
    (-1 : TauCeti.SymmetricFunction.BiSym R) ^ k.choose 2 *
        (colConcat A B I J hk).det =
      ∑ s : Set.powersetCard (Fin m) k,
        (-1 : TauCeti.SymmetricFunction.BiSym R) ^ (∑ r ∈ s.val, (r : ℕ)) *
          ((DirectSum.of (fun d ↦ TauCeti.stableSymmetricSubmodule R d)
              ((diagramOfFinset I).card - (diagramOfFinset s).card)
              (TauCeti.stableSkewSchur R (diagramOfFinset s) (diagramOfFinset I)) :
              TauCeti.SymmetricFunction R) ⊗ₜ[R]
            (DirectSum.of (fun d ↦ TauCeti.stableSymmetricSubmodule R d)
              ((diagramOfFinset J).card -
                (diagramOfFinset (complFinset hk s)).card)
              (TauCeti.stableSkewSchur R
                (diagramOfFinset (complFinset hk s))
                (diagramOfFinset J)) : TauCeti.SymmetricFunction R)) := by
  intro A B
  let H : Finset (Fin m) := Finset.univ.filter fun c : Fin m ↦ c.1 < k
  have hH_card : H.card = k := by
    refine (Finset.card_bij (fun c hc ↦ (⟨c.1, (Finset.mem_filter.mp hc).2⟩ : Fin k))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun c₁ _ c₂ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun a _ ↦ ⟨⟨a.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩, rfl⟩)).trans
      (Finset.card_univ.trans (Fintype.card_fin k))
  have hH_emb : ∀ a : Fin k, H.orderEmbOfFin hH_card a = ⟨a.1, by omega⟩ :=
    orderEmb_lt_set_eq (by omega) H (fun c ↦ by simp [H]) hH_card
  have hHc_emb :
      ∀ (hHc : Hᶜ.card = m - k) (b : Fin (m - k)),
        Hᶜ.orderEmbOfFin hHc b = ⟨k + b.1, by omega⟩ := fun hHc ↦
    orderEmb_ge_set_eq (by omega) Hᶜ (fun c ↦ by simp [H]) hHc
  rw [Matrix.det_eq_columnMinorSum_of_forall_mem_iff_lt (colConcat A B I J hk) H hH_card
    (fun c ↦ by simp [H]), Matrix.columnMinorSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul, ← mul_assoc, neg_one_pow_sign_mul_choose_two]
  congr 1
  have hminor1 :
      ((colConcat A B I J hk).submatrix (s.val.orderEmbOfFin (card_eq s))
        (H.orderEmbOfFin hH_card)).det =
      TauCeti.SymmetricFunction.inlX R
        (DirectSum.of _ ((diagramOfFinset I).card - (diagramOfFinset s).card)
          (TauCeti.stableSkewSchur R (diagramOfFinset s) (diagramOfFinset I))) := by
    have hmat :
        (colConcat A B I J hk).submatrix (s.val.orderEmbOfFin (card_eq s))
          (H.orderEmbOfFin hH_card) =
        (Matrix.of fun a b : Fin k ↦
          stableHsymmInt R
            ((I.val.orderEmbOfFin I.prop b : ℤ) - (s.val.orderEmbOfFin s.prop a : ℤ))).map
          (TauCeti.SymmetricFunction.inlX R) := by
      ext a b
      simp [colConcat_apply, hH_emb, A]
    have hdet_map :
        ∀ M : Matrix (Fin k) (Fin k) (TauCeti.SymmetricFunction R),
          (M.map (TauCeti.SymmetricFunction.inlX R)).det =
            TauCeti.SymmetricFunction.inlX R M.det :=
      fun M ↦ (AlgHom.map_det (TauCeti.SymmetricFunction.inlX R) M).symm
    rw [hmat, hdet_map, det_stableHsymmInt_submatrix_eq_skewSchur s I]
  have hminor2 :
      ((colConcat A B I J hk).submatrix
        (s.valᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, card_eq s]))
        (Hᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, hH_card]))).det =
      TauCeti.SymmetricFunction.inrY R
        (DirectSum.of _ ((diagramOfFinset J).card -
            (diagramOfFinset (complFinset hk s)).card)
          (TauCeti.stableSkewSchur R
            (diagramOfFinset (complFinset hk s))
            (diagramOfFinset J))) := by
    let sc : Set.powersetCard (Fin m) k := complFinset hk s
    let e_mk : Fin (m - k) ≃ Fin k := finCongr (by omega)
    rw [← Matrix.det_submatrix_equiv_self e_mk.symm]
    have hmat :
        (((colConcat A B I J hk).submatrix
          (s.valᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, card_eq s]))
          (Hᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, hH_card]))).submatrix
          e_mk.symm e_mk.symm) =
        (Matrix.of fun a b : Fin k ↦
          stableHsymmInt R
            ((J.val.orderEmbOfFin J.prop b : ℤ) - (sc.val.orderEmbOfFin sc.prop a : ℤ))).map
          (TauCeti.SymmetricFunction.inrY R) := by
      ext a b
      simp only [Matrix.submatrix_apply, colConcat_apply, hHc_emb, B, Matrix.map_apply,
        Matrix.of_apply, Nat.not_lt_of_ge (Nat.le_add_right k _), dite_false]
      congr 3
      exact congrArg (fun x : Fin k ↦ (((J.val.orderEmbOfFin J.prop x : Fin n) : ℕ) : ℤ))
        (Fin.ext (by dsimp [e_mk]; omega))
    have hdet_map :
        ∀ M : Matrix (Fin k) (Fin k) (TauCeti.SymmetricFunction R),
          (M.map (TauCeti.SymmetricFunction.inrY R)).det =
            TauCeti.SymmetricFunction.inrY R M.det :=
      fun M ↦ (AlgHom.map_det (TauCeti.SymmetricFunction.inrY R) M).symm
    rw [hmat, hdet_map, det_stableHsymmInt_submatrix_eq_skewSchur sc J]
  rw [hminor1, hminor2, TauCeti.SymmetricFunction.inlX_mul_inrY]

/-- **Cauchy-type identity for skew Schur functions**:
for every even `m : ℕ` and arbitrary `n : ℕ`, over any commutative ring `R`, in the bi-alphabet
symmetric function algebra `TauCeti.SymmetricFunction.BiSym R`,
```
∑_{|R| = m/2} (-1)^(∑ r ∈ R, r) *
  ∑_{I, J ⊆ Fin n, |I| = |J| = m/2, λ(J)/λ(I) hor. strip}
    s_{λ(I)/λ(R)}[X] ⊗ s_{λ(J)/λ(Finset.univ \ R)}[Y]
= Pf(∑_{k ≤ l < n} (h_{k - i}[X] ⊗ h_{l - j}[Y] - h_{k - j}[X] ⊗ h_{l - i}[Y]))_{i, j < m}.
``` -/
theorem skewSchur_cauchy_pfaffian {m n : ℕ} {R : Type*} [CommRing R] (hm : Even m) :
    (∑ s : Set.powersetCard (Fin m) (m / 2),
      (-1 : TauCeti.SymmetricFunction.BiSym R) ^ (∑ r ∈ s.val, (r : ℕ)) *
        ∑ I : Set.powersetCard (Fin n) (m / 2),
          ∑ J : Set.powersetCard (Fin n) (m / 2),
            if (diagramOfFinset J).InterlacedBy (diagramOfFinset I) then
              (DirectSum.of _ ((diagramOfFinset I).card - (diagramOfFinset s).card)
                  (TauCeti.stableSkewSchur R (diagramOfFinset s) (diagramOfFinset I)) :
                  TauCeti.SymmetricFunction R) ⊗ₜ[R]
                (DirectSum.of _ ((diagramOfFinset J).card -
                    (diagramOfFinset (complFinset (by obtain ⟨t, rfl⟩ := hm; omega) s)).card)
                  (TauCeti.stableSkewSchur R
                    (diagramOfFinset (complFinset (by obtain ⟨t, rfl⟩ := hm; omega) s))
                    (diagramOfFinset J)) : TauCeti.SymmetricFunction R)
            else 0) =
      evenPfaffian hm (Matrix.of fun i j : Fin m ↦
        ∑ k : Fin n, ∑ l : Fin n,
          if k ≤ l then
            stableHsymmInt R ((k : ℤ) - (i : ℤ)) ⊗ₜ[R] stableHsymmInt R ((l : ℤ) - (j : ℤ)) -
              stableHsymmInt R ((k : ℤ) - (j : ℤ)) ⊗ₜ[R] stableHsymmInt R ((l : ℤ) - (i : ℤ))
          else 0) := by
  have hk : m / 2 + m / 2 = m := by obtain ⟨t, rfl⟩ := hm; omega
  let A : Matrix (Fin m) (Fin n) (TauCeti.SymmetricFunction.BiSym R) :=
    Matrix.of fun i j ↦
      TauCeti.SymmetricFunction.inlX R (stableHsymmInt R ((j : ℤ) - (i : ℤ)))
  let B : Matrix (Fin m) (Fin n) (TauCeti.SymmetricFunction.BiSym R) :=
    Matrix.of fun i j ↦
      TauCeti.SymmetricFunction.inrY R (stableHsymmInt R ((j : ℤ) - (i : ℤ)))
  have hmat :
      A * (strictUpperOnes n (TauCeti.SymmetricFunction.BiSym R) + 1) * Bᵀ -
          B * ((strictUpperOnes n (TauCeti.SymmetricFunction.BiSym R))ᵀ + 1) * Aᵀ =
        Matrix.of fun i j : Fin m ↦
          ∑ k : Fin n, ∑ l : Fin n,
            if k ≤ l then
              stableHsymmInt R ((k : ℤ) - (i : ℤ)) ⊗ₜ[R] stableHsymmInt R ((l : ℤ) - (j : ℤ)) -
                stableHsymmInt R ((k : ℤ) - (j : ℤ)) ⊗ₜ[R] stableHsymmInt R ((l : ℤ) - (i : ℤ))
            else 0 := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
      strictUpperOnes_apply, Matrix.one_apply, Matrix.of_apply, A, B]
    have hsum1 :
        (∑ x : Fin n, (∑ x_1 : Fin n,
          TauCeti.SymmetricFunction.inlX R (stableHsymmInt R ((x_1 : ℤ) - (i : ℤ))) *
            ((if x_1 < x then (1 : TauCeti.SymmetricFunction.BiSym R) else 0) +
              if x_1 = x then 1 else 0)) *
          TauCeti.SymmetricFunction.inrY R (stableHsymmInt R ((x : ℤ) - (j : ℤ)))) =
        ∑ k : Fin n, ∑ l : Fin n,
          if k ≤ l then
            stableHsymmInt R ((k : ℤ) - (i : ℤ)) ⊗ₜ[R] stableHsymmInt R ((l : ℤ) - (j : ℤ))
          else 0 := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hkl : k ≤ l
      · rw [ite_eq_left hkl]
        rcases lt_or_eq_of_le hkl with hlt | rfl
        · simp [hlt, hlt.ne, TauCeti.SymmetricFunction.inlX_mul_inrY]
        · simp [TauCeti.SymmetricFunction.inlX_mul_inrY]
      · rw [ite_eq_right hkl]
        have h1 : ¬ k < l := fun h ↦ hkl h.le
        have h2 : k ≠ l := fun h ↦ hkl h.le
        simp [h1, h2]
    have hsum2 :
        (∑ x : Fin n, (∑ x_1 : Fin n,
          TauCeti.SymmetricFunction.inrY R (stableHsymmInt R ((x_1 : ℤ) - (i : ℤ))) *
            ((if x < x_1 then (1 : TauCeti.SymmetricFunction.BiSym R) else 0) +
              if x_1 = x then 1 else 0)) *
          TauCeti.SymmetricFunction.inlX R (stableHsymmInt R ((x : ℤ) - (j : ℤ)))) =
        ∑ k : Fin n, ∑ l : Fin n,
          if k ≤ l then
            stableHsymmInt R ((k : ℤ) - (j : ℤ)) ⊗ₜ[R] stableHsymmInt R ((l : ℤ) - (i : ℤ))
          else 0 := by
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hkl : k ≤ l
      · rw [ite_eq_left hkl]
        rcases lt_or_eq_of_le hkl with hlt | rfl
        · simp [hlt, hlt.ne', TauCeti.SymmetricFunction.inrY_mul_inlX]
        · simp [TauCeti.SymmetricFunction.inrY_mul_inlX]
      · rw [ite_eq_right hkl]
        have h1 : ¬ k < l := fun h ↦ hkl h.le
        have h2 : l ≠ k := fun h ↦ hkl h.ge
        simp [h1, h2]
    rw [hsum1, hsum2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs
    · rfl
    · exact sub_zero 0
  rw [← hmat, ← sum_isWeakStrictChain_det_altCols_eq_evenPfaffian hm A B]
  rw [← Equiv.sum_comp (weakStrictChainEquiv hk (le_refl _) (by omega)).symm
    (fun idx ↦ (altCols A B idx.1).det)]
  have hpair :
      (∑ p : {pIJ : Set.powersetCard (Fin n) (m / 2) × Set.powersetCard (Fin n) (m / 2) //
          IsWeakStrictPair pIJ.1 pIJ.2},
        (altCols A B ((weakStrictChainEquiv hk (le_refl _) (by omega)).symm p).1).det) =
      ∑ I : Set.powersetCard (Fin n) (m / 2),
        ∑ J : Set.powersetCard (Fin n) (m / 2),
          if (diagramOfFinset J).InterlacedBy (diagramOfFinset I) then
            (-1 : TauCeti.SymmetricFunction.BiSym R) ^ (m / 2).choose 2 *
              (colConcat A B I J hk).det
          else 0 := by
    have hsub :
        (∑ p : {pIJ : Set.powersetCard (Fin n) (m / 2) × Set.powersetCard (Fin n) (m / 2) //
            IsWeakStrictPair pIJ.1 pIJ.2},
          (altCols A B ((weakStrictChainEquiv hk (le_refl _) (by omega)).symm p).1).det) =
        ∑ p : Set.powersetCard (Fin n) (m / 2) × Set.powersetCard (Fin n) (m / 2),
          if IsWeakStrictPair p.1 p.2 then
            (altCols A B (interleavePair hk (le_refl _) (by omega) p.1 p.2)).det
          else 0 := by
      rw [← Finset.sum_filter]
      exact Finset.sum_bij (fun p _ ↦ p.1)
        (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    rw [hsub, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
    by_cases h1 : IsWeakStrictPair I J
    · have h2 : (diagramOfFinset J).InterlacedBy (diagramOfFinset I) :=
        (interlacedBy_diagramOfFinset_iff I J).mpr h1
      rw [ite_eq_left h1, ite_eq_left h2, det_altCols_eq_neg_one_pow_det_colConcat]
    · have h2 : ¬ (diagramOfFinset J).InterlacedBy (diagramOfFinset I) :=
        fun h ↦ h1 ((interlacedBy_diagramOfFinset_iff I J).mp h)
      rw [ite_eq_right h1, ite_eq_right h2]
  rw [hpair]
  have hterm :
      (∑ I : Set.powersetCard (Fin n) (m / 2),
        ∑ J : Set.powersetCard (Fin n) (m / 2),
          if (diagramOfFinset J).InterlacedBy (diagramOfFinset I) then
            (-1 : TauCeti.SymmetricFunction.BiSym R) ^ (m / 2).choose 2 *
              (colConcat A B I J hk).det
          else 0) =
      ∑ I : Set.powersetCard (Fin n) (m / 2),
        ∑ J : Set.powersetCard (Fin n) (m / 2),
          ∑ s : Set.powersetCard (Fin m) (m / 2),
            if (diagramOfFinset J).InterlacedBy (diagramOfFinset I) then
              (-1 : TauCeti.SymmetricFunction.BiSym R) ^ (∑ r ∈ s.val, (r : ℕ)) *
                ((DirectSum.of (fun d ↦ TauCeti.stableSymmetricSubmodule R d)
                    ((diagramOfFinset I).card - (diagramOfFinset s).card)
                    (TauCeti.stableSkewSchur R (diagramOfFinset s) (diagramOfFinset I)) :
                    TauCeti.SymmetricFunction R) ⊗ₜ[R]
                  (DirectSum.of (fun d ↦ TauCeti.stableSymmetricSubmodule R d)
                    ((diagramOfFinset J).card -
                      (diagramOfFinset (complFinset hk s)).card)
                    (TauCeti.stableSkewSchur R
                      (diagramOfFinset (complFinset hk s))
                      (diagramOfFinset J)) : TauCeti.SymmetricFunction R))
            else 0 := by
    refine Finset.sum_congr rfl fun I _ ↦ Finset.sum_congr rfl fun J _ ↦ ?_
    split_ifs with hIJ
    · exact det_colConcat_stableHsymm_eq_sum hk I J
    · exact Finset.sum_const_zero.symm
  rw [hterm, Finset.sum_congr rfl (fun I _ ↦ Finset.sum_comm), Finset.sum_comm]
  simp_rw [← mul_ite_zero, ← Finset.mul_sum]

/-- **Double-sum `R ∪ S = Finset.univ` Cauchy-type Pfaffian identity for skew Schur functions**:
explicitly sums over pairs `(R, S)` of `(m / 2)`-subsets of `Fin m` satisfying
`R.val ∪ S.val = Finset.univ`. -/
theorem skewSchur_cauchy_pfaffian_union {m n : ℕ} {R : Type*} [CommRing R] (hm : Even m) :
    (∑ s : Set.powersetCard (Fin m) (m / 2),
      ∑ t : Set.powersetCard (Fin m) (m / 2),
        if s.val ∪ t.val = Finset.univ then
          (-1 : TauCeti.SymmetricFunction.BiSym R) ^ (∑ r ∈ s.val, (r : ℕ)) *
            ∑ I : Set.powersetCard (Fin n) (m / 2),
              ∑ J : Set.powersetCard (Fin n) (m / 2),
                if (diagramOfFinset J).InterlacedBy (diagramOfFinset I) then
                  (DirectSum.of _ ((diagramOfFinset I).card - (diagramOfFinset s).card)
                      (TauCeti.stableSkewSchur R (diagramOfFinset s) (diagramOfFinset I)) :
                      TauCeti.SymmetricFunction R) ⊗ₜ[R]
                    (DirectSum.of _ ((diagramOfFinset J).card - (diagramOfFinset t).card)
                      (TauCeti.stableSkewSchur R (diagramOfFinset t) (diagramOfFinset J)) :
                      TauCeti.SymmetricFunction R)
                else 0
        else 0) =
      evenPfaffian hm (Matrix.of fun i j : Fin m ↦
        ∑ k : Fin n, ∑ l : Fin n,
          if k ≤ l then
            stableHsymmInt R ((k : ℤ) - (i : ℤ)) ⊗ₜ[R] stableHsymmInt R ((l : ℤ) - (j : ℤ)) -
              stableHsymmInt R ((k : ℤ) - (j : ℤ)) ⊗ₜ[R] stableHsymmInt R ((l : ℤ) - (i : ℤ))
          else 0) := by
  have hk : m / 2 + m / 2 = m := by obtain ⟨u, rfl⟩ := hm; omega
  rw [← skewSchur_cauchy_pfaffian hm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  let sc := complFinset hk s
  rw [Finset.sum_eq_single sc]
  · have huniv : s.val ∪ sc.val = Finset.univ := by
      dsimp only [sc, complFinset]
      exact Finset.union_compl s.val
    rw [ite_eq_left huniv]
  · intro t _ hne
    have hnot : s.val ∪ t.val ≠ Finset.univ := by
      intro huniv
      apply hne
      apply Subtype.ext
      dsimp only [sc, complFinset]
      have hdisj : Disjoint s.val t.val := by
        rw [Finset.disjoint_iff_inter_eq_empty]
        have hcard := Finset.card_union_add_card_inter s.val t.val
        rw [huniv, Finset.card_univ, Fintype.card_fin, card_eq s, card_eq t] at hcard
        exact Finset.card_eq_zero.mp (by omega)
      have hcompl : s.valᶜ = Finset.univ \ s.val := Finset.compl_eq_univ_sdiff s.val
      rw [hcompl, ← huniv, Finset.union_sdiff_cancel_left hdisj]
    rw [ite_eq_right hnot]
  · intro hsc
    exact absurd (Finset.mem_univ sc) hsc

end CauchyIdentity

section ConcreteChecks

/-- Concrete `[Nontrivial]` non-vacuity check for the skew Schur Cauchy-type Pfaffian identity in
dimension `m = 2, n = 2`, showing the Pfaffian equals `1 ⊗ 1 + (h_1[X] ⊗ 1 - 1 ⊗ h_1[Y]) ≠ 0`. -/
theorem skewSchur_cauchy_pfaffian_nontrivial_fin_two {R : Type*} [CommRing R] [Nontrivial R] :
    let pf := evenPfaffian (even_two_mul 1) (Matrix.of fun i j : Fin 2 ↦
      ∑ k : Fin 2, ∑ l : Fin 2,
        if k ≤ l then
          stableHsymmInt R ((k : ℤ) - (i : ℤ)) ⊗ₜ[R] stableHsymmInt R ((l : ℤ) - (j : ℤ)) -
            stableHsymmInt R ((k : ℤ) - (j : ℤ)) ⊗ₜ[R] stableHsymmInt R ((l : ℤ) - (i : ℤ))
        else 0)
    pf =
      1 +
        ((DirectSum.of _ 1 (TauCeti.stableHsymm R 1) : TauCeti.SymmetricFunction R) ⊗ₜ[R] 1 -
          1 ⊗ₜ[R] (DirectSum.of _ 1 (TauCeti.stableHsymm R 1) : TauCeti.SymmetricFunction R)) ∧
      pf ≠ 0 := by
  intro pf
  let h1 : TauCeti.SymmetricFunction R := DirectSum.of _ 1 (TauCeti.stableHsymm R 1)
  have hh0 : stableHsymmInt R 0 = 1 := by
    rw [stableHsymmInt_of_nonneg R le_rfl]
    exact TauCeti.SymmetricFunction.ext_specialization fun d ↦ by
      simp [TauCeti.stableHsymm_zero]
  have hh1 : stableHsymmInt R 1 = h1 := by
    rw [stableHsymmInt_of_nonneg R zero_le_one]
    rfl
  have hhneg : stableHsymmInt R (-1) = 0 := stableHsymmInt_of_neg R (by decide)
  have h10 : ¬ ((1 : Fin 2) ≤ 0) := by decide
  have h01 :
      (∑ k : Fin 2, ∑ l : Fin 2,
        if k ≤ l then
          stableHsymmInt R ((k : ℤ) - ((0 : Fin 2) : ℤ)) ⊗ₜ[R]
              stableHsymmInt R ((l : ℤ) - ((1 : Fin 2) : ℤ)) -
            stableHsymmInt R ((k : ℤ) - ((1 : Fin 2) : ℤ)) ⊗ₜ[R]
              stableHsymmInt R ((l : ℤ) - ((0 : Fin 2) : ℤ))
        else 0) = 1 + (h1 ⊗ₜ[R] 1 - 1 ⊗ₜ[R] h1) := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
      le_refl, zero_le_one, h10, ite_true, ite_false,
      sub_self, zero_sub, sub_zero, hh0, hh1, hhneg,
      TensorProduct.tmul_zero, TensorProduct.zero_tmul,
      sub_zero, zero_sub, zero_add]
    rfl
  have hpf : pf = 1 + (h1 ⊗ₜ[R] 1 - 1 ⊗ₜ[R] h1) := by
    dsimp [pf]
    rw [evenPfaffian_eq_pfaffian, pfaffian_fin_two, Matrix.of_apply, h01]
  refine ⟨hpf, ?_⟩
  rw [hpf]
  intro heq
  have hspec := congrArg
    (Algebra.TensorProduct.productMap
      (TauCeti.SymmetricFunction.specialization R 1)
      (TauCeti.SymmetricFunction.specialization R 1)) heq
  simp only [map_add, map_sub, map_one, map_zero,
    Algebra.TensorProduct.productMap_apply_tmul,
    TauCeti.SymmetricFunction.specialization_of, TauCeti.coe_stableSymmetricProj_stableHsymm,
    h1, mul_one, one_mul, sub_self, add_zero] at hspec
  exact one_ne_zero hspec

end ConcreteChecks

end Papers.arxiv_2603_21021
