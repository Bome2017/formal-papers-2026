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

public import Papers.arxiv_2603_21021.Basic

/-!
# Minors of Upper-Triangular Matrices with Superdiagonal Ones

Auxiliary minor evaluations for upper-triangular `n × n` matrices `X` over a commutative ring `R`
satisfying `X i j = 0` for `j < i` and `X i j = 1` for `i < j`, together with their bordered
extensions `(𝟏 X_{I,J})` and specializations to `strictUpperOnes n R` (`U_n`) and
`strictUpperOnes n R + 1` (`U_n + Id_n`):

1. **Square minors (`det_submatrix_of_upperOnes`)**: `det (X_{I,J})` vanishes unless
   `i_0 ≤ j_0 ≤ i_1 ≤ j_1 ≤ ⋯ ≤ j_{l-1}`, in which case it equals
   `∏ k, X_{i_k, i_k}^{χ(i_k = j_k)} (1 - X_{i_k, i_k})^{χ(j_{k-1} = i_k)}`.
2. **Bordered minors (`det_prependOnesCol_submatrix_of_upperOnes`)**:
   `det (𝟏 X_{I,J})` vanishes unless `i_0 ≤ j_0 ≤ i_1 ≤ ⋯ ≤ j_{l-1} ≤ i_l`, in which case it
   equals `(-1)^l ∏ k, X_{i_k, i_k}^{χ(i_k = j_k)} (1 - X_{i_{k+1}, i_{k+1}})^{χ(j_k = i_{k+1})}`.
3. **Specializations to `U_n` and `U_n + 1`**: evaluates both square and bordered minors at
   `strictUpperOnes n R` (selecting `IsStrictWeakPair I J`) and
   `strictUpperOnes n R + 1` (selecting `IsWeakStrictPair I J`).
4. **Non-vacuity witnesses**: parametric checks for `X = diagonal d + strictUpperOnes 3 R`
   exhibiting both `X_{i_k, i_k}` and `1 - X_{i_k, i_k}` factors as well as vanishing off the
   interlacing chain, plus separation witnesses for `U_3` and `U_3 + 1`.

## Main declarations

* `det_submatrix_of_upperOnes`
* `det_prependOnesCol_submatrix_of_upperOnes`
* `det_submatrix_strictUpperOnes`
* `det_submatrix_strictUpperOnes_add_one`
* `det_prependOnesCol_submatrix_strictUpperOnes`
* `det_prependOnesCol_submatrix_strictUpperOnes_add_one`

## Source correspondence

Corresponds to auxiliary results in Subsection `\label{sec:AB}` of
`minorsum.tex`:

* `\label{lem:X1}`, `\label{eq:X1}` (lines 1065--1129): `det_submatrix_of_upperOnes`.
* `\label{lem:X2}`, `\label{eq:X2}` (lines 1131--1222):
  `det_prependOnesCol_submatrix_of_upperOnes`.
* Downstream specializations used in `\label{thm:AB}` and `\label{thm:AB2}`:
  `det_submatrix_strictUpperOnes`, `det_submatrix_strictUpperOnes_add_one`,
  `det_prependOnesCol_submatrix_strictUpperOnes`,
  `det_prependOnesCol_submatrix_strictUpperOnes_add_one`.

-/

@[expose] public section

namespace Papers.arxiv_2603_21021

open Matrix

section UpperTriangularMinors

private lemma det_eq_mul_of_last_row_eq_zero {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (hrow : ∀ c : Fin (m + 1), c ≠ Fin.last m → M (Fin.last m) c = 0) :
    M.det = M (Fin.last m) (Fin.last m) * (M.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [det_succ_row M (Fin.last m), Finset.sum_eq_single (Fin.last m)]
  · have hpow : (-1 : R) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ)) = 1 := by
      rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    simp only [hpow, one_mul, Fin.succAbove_last]
  · intro c _ hc
    simp [hrow c hc]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma det_eq_mul_of_last_col_eq_zero {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (hcol : ∀ r : Fin (m + 1), r ≠ Fin.last m → M r (Fin.last m) = 0) :
    M.det = M (Fin.last m) (Fin.last m) * (M.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [det_succ_column M (Fin.last m), Finset.sum_eq_single (Fin.last m)]
  · have hpow : (-1 : R) ^ ((Fin.last m : ℕ) + (Fin.last m : ℕ)) = 1 := by
      rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    simp only [hpow, one_mul, Fin.succAbove_last]
  · intro r _ hr
    simp [hcol r hr]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma det_eq_zero_of_last_row_eq_zero {m : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (hrow : ∀ c : Fin (m + 1), M (Fin.last m) c = 0) : M.det = 0 := by
  rw [det_succ_row M (Fin.last m)]
  exact Finset.sum_eq_zero fun c _ ↦ by simp [hrow c]

private lemma det_submatrix_of_upperOnes_of_strictMono {n : ℕ} {R : Type*} [CommRing R]
    {X : Matrix (Fin n) (Fin n) R} (hlower : ∀ a b : Fin n, b < a → X a b = 0)
    (habove : ∀ a b : Fin n, a < b → X a b = 1) :
    ∀ {l : ℕ} (i j : Fin l → Fin n), StrictMono i → StrictMono j →
      (X.submatrix i j).det =
        if (∀ k : Fin l, i k ≤ j k) ∧ (∀ (k : Fin l) (hk : k.1 + 1 < l), j k ≤ i ⟨k.1 + 1, hk⟩)
        then
          ∏ k : Fin l,
            (if i k = j k then X (i k) (i k) else 1) *
              (if hk : 0 < k.1 then
                if j ⟨k.1 - 1, by omega⟩ = i k then 1 - X (i k) (i k) else 1
               else 1)
        else 0
  | 0, i, j, _, _ => by
    simp [det_fin_zero]
  | 1, i, j, _, _ => by
    rw [det_unique, Fin.default_eq_zero, submatrix_apply]
    rcases lt_trichotomy (i 0) (j 0) with hlt | heq | hgt
    · have hcond : (∀ k : Fin 1, i k ≤ j k) ∧
          (∀ (k : Fin 1) (hk : k.1 + 1 < 1), j k ≤ i ⟨k.1 + 1, hk⟩) :=
        ⟨fun k ↦ by rw [Fin.eq_zero k]; exact hlt.le, fun k hk ↦ by omega⟩
      rw [ite_eq_left hcond, Fin.prod_univ_one]
      simp [habove _ _ hlt, hlt.ne]
    · have hcond : (∀ k : Fin 1, i k ≤ j k) ∧
          (∀ (k : Fin 1) (hk : k.1 + 1 < 1), j k ≤ i ⟨k.1 + 1, hk⟩) :=
        ⟨fun k ↦ by rw [Fin.eq_zero k]; exact heq.le, fun k hk ↦ by omega⟩
      rw [ite_eq_left hcond, Fin.prod_univ_one]
      simp [heq]
    · have hnc : ¬ ((∀ k : Fin 1, i k ≤ j k) ∧
          (∀ (k : Fin 1) (hk : k.1 + 1 < 1), j k ≤ i ⟨k.1 + 1, hk⟩)) := by
        rintro ⟨h1, _⟩
        exact hgt.not_ge (h1 0)
      rw [ite_eq_right hnc]
      exact hlower _ _ hgt
  | k + 2, i, j, hi, hj => by
    let last : Fin (k + 2) := Fin.last (k + 1)
    let prev : Fin (k + 2) := (Fin.last k).castSucc
    let i' : Fin (k + 1) → Fin n := i ∘ Fin.castSucc
    let j' : Fin (k + 1) → Fin n := j ∘ Fin.castSucc
    have hi' : StrictMono i' := fun a b hab ↦ hi (Fin.castSucc_lt_castSucc_iff.mpr hab)
    have hj' : StrictMono j' := fun a b hab ↦ hj (Fin.castSucc_lt_castSucc_iff.mpr hab)
    have ih := det_submatrix_of_upperOnes_of_strictMono hlower habove i' j' hi' hj'
    have hsub : (X.submatrix i j).submatrix Fin.castSucc Fin.castSucc = X.submatrix i' j' := rfl
    have hcond_iff :
        ((∀ r : Fin (k + 2), i r ≤ j r) ∧
            (∀ (r : Fin (k + 2)) (hr : r.1 + 1 < k + 2), j r ≤ i ⟨r.1 + 1, hr⟩)) ↔
          (((∀ r : Fin (k + 1), i' r ≤ j' r) ∧
              (∀ (r : Fin (k + 1)) (hr : r.1 + 1 < k + 1), j' r ≤ i' ⟨r.1 + 1, hr⟩)) ∧
            i last ≤ j last ∧ j prev ≤ i last) := by
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨fun r ↦ h1 r.castSucc, fun r hr ↦ ?_⟩, h1 last, ?_⟩
        · have := h2 r.castSucc (by dsimp; omega)
          simpa [i', j', Fin.castSucc_mk] using this
        · have := h2 prev (by dsimp [prev]; omega)
          simpa [prev, last, Fin.last] using this
      · rintro ⟨⟨h1, h2⟩, hil, hjl⟩
        refine ⟨fun r ↦ ?_, fun r hr ↦ ?_⟩
        · refine Fin.lastCases hil (fun r₀ ↦ h1 r₀) r
        · by_cases hrk : r.1 = k
          · have hr_eq : r = prev := Fin.ext (by simp [prev, hrk])
            have hr1_eq : (⟨r.1 + 1, hr⟩ : Fin (k + 2)) = last := Fin.ext (by simp [last, hrk])
            have h1' : j r = j prev := congrArg j hr_eq
            have h2' : i ⟨r.1 + 1, hr⟩ = i last := congrArg i hr1_eq
            rw [h1', h2']
            exact hjl
          · have hr0 : r.1 < k + 1 := by omega
            have hr0' : r.1 + 1 < k + 1 := by omega
            have h1' : j r = j' ⟨r.1, hr0⟩ := rfl
            have h2' : i ⟨r.1 + 1, hr⟩ = i' ⟨r.1 + 1, hr0'⟩ := rfl
            rw [h1', h2']
            exact h2 ⟨r.1, hr0⟩ hr0'
    have hprod_eq :
        (∏ r : Fin (k + 2),
          (if i r = j r then X (i r) (i r) else 1) *
            (if hr : 0 < r.1 then
              if j ⟨r.1 - 1, by omega⟩ = i r then 1 - X (i r) (i r) else 1
             else 1)) =
        (∏ r : Fin (k + 1),
          (if i' r = j' r then X (i' r) (i' r) else 1) *
            (if hr : 0 < r.1 then
              if j' ⟨r.1 - 1, by omega⟩ = i' r then 1 - X (i' r) (i' r) else 1
             else 1)) *
          ((if i last = j last then X (i last) (i last) else 1) *
            (if j prev = i last then 1 - X (i last) (i last) else 1)) := by
      rw [Fin.prod_univ_castSucc]
      rfl
    rcases lt_trichotomy (i last) (j last) with hlt | heq | hgt
    · rcases lt_trichotomy (j prev) (i last) with hprev_lt | hprev_eq | hprev_gt
      · have hrow : ∀ c : Fin (k + 2), c ≠ last → (X.submatrix i j) last c = 0 := by
          intro c hc
          have hcle : c ≤ prev := by
            have : c.1 ≠ k + 1 := fun h ↦ hc (Fin.ext (by simpa [last] using h))
            exact Fin.le_def.mpr (by simp [prev]; omega)
          exact hlower _ _ ((hj.monotone hcle).trans_lt hprev_lt)
        rw [det_eq_mul_of_last_row_eq_zero _ hrow, submatrix_apply, habove _ _ hlt, one_mul,
          hsub, ih]
        by_cases hcond : (∀ r : Fin (k + 1), i' r ≤ j' r) ∧
            (∀ (r : Fin (k + 1)) (hr : r.1 + 1 < k + 1), j' r ≤ i' ⟨r.1 + 1, hr⟩)
        · have hcond2 := hcond_iff.mpr ⟨hcond, hlt.le, hprev_lt.le⟩
          rw [ite_eq_left hcond, ite_eq_left hcond2, hprod_eq]
          simp [hlt.ne, hprev_lt.ne]
        · have hnc2 : ¬ ((∀ r : Fin (k + 2), i r ≤ j r) ∧
              (∀ (r : Fin (k + 2)) (hr : r.1 + 1 < k + 2), j r ≤ i ⟨r.1 + 1, hr⟩)) :=
            fun h ↦ hcond (hcond_iff.mp h).1
          rw [ite_eq_right hcond, ite_eq_right hnc2]
      · let M : Matrix (Fin (k + 2)) (Fin (k + 2)) R := X.submatrix i j
        let M' : Matrix (Fin (k + 2)) (Fin (k + 2)) R :=
          M.updateCol last (fun r ↦ M r last + (-1 : R) • M r prev)
        have hne : last ≠ prev := by simp [Fin.ext_iff, last, prev]
        have hdet : M.det = M'.det :=
          (det_updateCol_add_smul_self M hne (-1 : R)).symm
        have hcol : ∀ r : Fin (k + 2), r ≠ last → M' r last = 0 := by
          intro r hr
          have hrlt : r < last := lt_of_le_of_ne (Fin.le_last r) hr
          have hir : i r < i last := hi hrlt
          have hm1 : M r last = 1 := habove _ _ (hir.trans hlt)
          have hm2 : M r prev = 1 := habove _ _ (hprev_eq ▸ hir)
          simp [M', hm1, hm2]
        have hM'sub : M'.submatrix Fin.castSucc Fin.castSucc = X.submatrix i' j' := by
          ext r c
          have hne_c : c.castSucc ≠ last := Fin.castSucc_ne_last c
          simp [M', M, hne_c, i', j']
        have hM'last : M' last last = 1 - X (i last) (i last) := by
          have hm1 : M last last = 1 := habove _ _ hlt
          have hm2 : M last prev = X (i last) (i last) := by simp [M, hprev_eq]
          simp [M', hm1, hm2, sub_eq_add_neg]
        change M.det = _
        rw [hdet, det_eq_mul_of_last_col_eq_zero M' hcol, hM'last, hM'sub, ih]
        by_cases hcond : (∀ r : Fin (k + 1), i' r ≤ j' r) ∧
            (∀ (r : Fin (k + 1)) (hr : r.1 + 1 < k + 1), j' r ≤ i' ⟨r.1 + 1, hr⟩)
        · have hcond2 := hcond_iff.mpr ⟨hcond, hlt.le, hprev_eq.le⟩
          rw [ite_eq_left hcond, ite_eq_left hcond2, hprod_eq]
          simp [hlt.ne, hprev_eq, mul_comm]
        · have hnc2 : ¬ ((∀ r : Fin (k + 2), i r ≤ j r) ∧
              (∀ (r : Fin (k + 2)) (hr : r.1 + 1 < k + 2), j r ≤ i ⟨r.1 + 1, hr⟩)) :=
            fun h ↦ hcond (hcond_iff.mp h).1
          rw [ite_eq_right hcond, ite_eq_right hnc2, mul_zero]
      · have hne : prev ≠ last := by simp [Fin.ext_iff, last, prev]
        have hcol : ∀ r : Fin (k + 2), (X.submatrix i j) r prev = (X.submatrix i j) r last := by
          intro r
          have hri : i r ≤ i last := hi.monotone (Fin.le_last r)
          have h1 : i r < j prev := hri.trans_lt hprev_gt
          have h2 : i r < j last := h1.trans (hj (by simp [Fin.lt_def, prev, last]))
          simp [habove _ _ h1, habove _ _ h2]
        rw [det_zero_of_column_eq hne hcol]
        have hnc : ¬ ((∀ r : Fin (k + 2), i r ≤ j r) ∧
            (∀ (r : Fin (k + 2)) (hr : r.1 + 1 < k + 2), j r ≤ i ⟨r.1 + 1, hr⟩)) :=
          fun h ↦ hprev_gt.not_ge (hcond_iff.mp h).2.2
        rw [ite_eq_right hnc]
    · have hrow : ∀ c : Fin (k + 2), c ≠ last → (X.submatrix i j) last c = 0 := by
        intro c hc
        have hclt : c < last := lt_of_le_of_ne (Fin.le_last c) hc
        exact hlower _ _ (heq ▸ hj hclt)
      have hprev_lt : j prev < i last := heq ▸ hj (by simp [Fin.lt_def, prev, last])
      rw [det_eq_mul_of_last_row_eq_zero _ hrow, submatrix_apply, ← heq, hsub, ih]
      by_cases hcond : (∀ r : Fin (k + 1), i' r ≤ j' r) ∧
          (∀ (r : Fin (k + 1)) (hr : r.1 + 1 < k + 1), j' r ≤ i' ⟨r.1 + 1, hr⟩)
      · have hcond2 := hcond_iff.mpr ⟨hcond, heq.le, hprev_lt.le⟩
        have hf1 : (if i last = j last then X (i last) (i last) else 1) = X (i last) (i last) :=
          ite_eq_left heq
        have hf2 : (if j prev = i last then 1 - X (i last) (i last) else 1) = 1 :=
          ite_eq_right hprev_lt.ne
        rw [ite_eq_left hcond, ite_eq_left hcond2, hprod_eq, hf1, hf2, mul_one, mul_comm]
      · have hnc2 : ¬ ((∀ r : Fin (k + 2), i r ≤ j r) ∧
            (∀ (r : Fin (k + 2)) (hr : r.1 + 1 < k + 2), j r ≤ i ⟨r.1 + 1, hr⟩)) :=
          fun h ↦ hcond (hcond_iff.mp h).1
        rw [ite_eq_right hcond, ite_eq_right hnc2, mul_zero]
    · have hrow : ∀ c : Fin (k + 2), (X.submatrix i j) last c = 0 := by
        intro c
        exact hlower _ _ ((hj.monotone (Fin.le_last c)).trans_lt hgt)
      rw [det_eq_zero_of_last_row_eq_zero _ hrow]
      have hnc : ¬ ((∀ r : Fin (k + 2), i r ≤ j r) ∧
          (∀ (r : Fin (k + 2)) (hr : r.1 + 1 < k + 2), j r ≤ i ⟨r.1 + 1, hr⟩)) :=
        fun h ↦ hgt.not_ge (hcond_iff.mp h).2.1
      rw [ite_eq_right hnc]

/-- **Minor formula for upper-ones matrices**: determinant of an `l × l` submatrix `X_{I,J}`
of an upper-triangular matrix `X` with `1`s strictly above the diagonal. -/
theorem det_submatrix_of_upperOnes {n l : ℕ} {R : Type*} [CommRing R]
    {X : Matrix (Fin n) (Fin n) R} (hlower : ∀ i j : Fin n, j < i → X i j = 0)
    (habove : ∀ i j : Fin n, i < j → X i j = 1) (I J : Set.powersetCard (Fin n) l) :
    let i := I.val.orderEmbOfFin I.prop
    let j := J.val.orderEmbOfFin J.prop
    (X.submatrix i j).det =
      if (∀ k : Fin l, i k ≤ j k) ∧ (∀ (k : Fin l) (hk : k.1 + 1 < l), j k ≤ i ⟨k.1 + 1, hk⟩)
      then
        ∏ k : Fin l,
          (if i k = j k then X (i k) (i k) else 1) *
            (if hk : 0 < k.1 then
              if j ⟨k.1 - 1, by omega⟩ = i k then 1 - X (i k) (i k) else 1
             else 1)
      else 0 :=
  det_submatrix_of_upperOnes_of_strictMono hlower habove
    (I.val.orderEmbOfFin I.prop) (J.val.orderEmbOfFin J.prop)
    (I.val.orderEmbOfFin I.prop).strictMono (J.val.orderEmbOfFin J.prop).strictMono

private lemma prod_shifted_eq {m n : ℕ} {R : Type*} [CommRing R]
    {X : Matrix (Fin n) (Fin n) R} (i j : Fin (m + 1) → Fin n) :
    (∏ k : Fin (m + 1),
      (if hk : 0 < k.1 then
        if j ⟨k.1 - 1, by omega⟩ = i k then 1 - X (i k) (i k) else 1
       else 1)) =
    ∏ r : Fin m,
      (if j r.castSucc = i r.succ then 1 - X (i r.succ) (i r.succ) else 1) := by
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, one_mul]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  have hpos : 0 < r.succ.1 := Nat.succ_pos r.1
  rw [dite_eq_left hpos]
  have hcast : (⟨r.succ.1 - 1, by omega⟩ : Fin (m + 1)) = r.castSucc := Fin.ext (by simp)
  rw [hcast]

private lemma det_prependOnesCol_submatrix_of_upperOnes_of_strictMono {n : ℕ} {R : Type*}
    [CommRing R] {X : Matrix (Fin n) (Fin n) R} (hlower : ∀ a b : Fin n, b < a → X a b = 0)
    (habove : ∀ a b : Fin n, a < b → X a b = 1) :
    ∀ {l : ℕ} (i : Fin (l + 1) → Fin n) (j : Fin l → Fin n), StrictMono i → StrictMono j →
      (prependOnesCol (X.submatrix i j)).det =
        if ∀ k : Fin l, i k.castSucc ≤ j k ∧ j k ≤ i k.succ then
          (-1 : R) ^ l * ∏ k : Fin l,
            (if i k.castSucc = j k then X (i k.castSucc) (i k.castSucc) else 1) *
              (if j k = i k.succ then 1 - X (i k.succ) (i k.succ) else 1)
        else 0
  | 0, i, j, _, _ => by
    rw [det_prependOnesCol_eq_sum, Fin.sum_univ_one]
    simp [det_fin_zero]
  | m + 1, i, j, hi, hj => by
    let P : Matrix (Fin (m + 2)) (Fin (m + 2)) R := prependOnesCol (X.submatrix i j)
    let i_last := i (Fin.last (m + 1))
    let j_last := j (Fin.last m)
    let i' : Fin (m + 1) → Fin n := i ∘ Fin.castSucc
    let j' : Fin m → Fin n := j ∘ Fin.castSucc
    have hi' : StrictMono i' := fun a b hab ↦ hi (Fin.castSucc_lt_castSucc_iff.mpr hab)
    have hj' : StrictMono j' := fun a b hab ↦ hj (Fin.castSucc_lt_castSucc_iff.mpr hab)
    have hX1 := det_submatrix_of_upperOnes_of_strictMono hlower habove i' j hi' hj
    have ih := det_prependOnesCol_submatrix_of_upperOnes_of_strictMono hlower habove i' j' hi' hj'
    have hx1_cond_iff :
        ((∀ k : Fin (m + 1), i' k ≤ j k) ∧
            (∀ (k : Fin (m + 1)) (hk : k.1 + 1 < m + 1), j k ≤ i' ⟨k.1 + 1, hk⟩)) ↔
          (∀ k : Fin (m + 1), i k.castSucc ≤ j k ∧ (k.1 + 1 < m + 1 → j k ≤ i k.succ)) := by
      constructor
      · rintro ⟨h1, h2⟩ k
        refine ⟨h1 k, fun hk ↦ ?_⟩
        have hsucc : (⟨k.1 + 1, hk⟩ : Fin (m + 1)).castSucc = k.succ := Fin.ext (by simp)
        simpa [i', hsucc] using h2 k hk
      · intro h
        refine ⟨fun k ↦ (h k).1, fun k hk ↦ ?_⟩
        have hsucc : (⟨k.1 + 1, hk⟩ : Fin (m + 1)).castSucc = k.succ := Fin.ext (by simp)
        simpa [i', hsucc] using (h k).2 hk
    have hsub0 : P.submatrix Fin.castSucc Fin.succ = X.submatrix i' j := by
      ext r c
      simp [P, i']
    have hsubLast : P.submatrix Fin.castSucc Fin.castSucc = prependOnesCol (X.submatrix i' j') := by
      ext r c
      cases c using Fin.cases with
      | zero => simp [P]
      | succ c => simp [P, i', j', Fin.castSucc_succ]
    rcases lt_trichotomy i_last j_last with hlt | heq | hgt
    · have hne : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by simp [Fin.ext_iff]
      have hcol : ∀ r : Fin (m + 2), P r 0 = P r (Fin.last (m + 1)) := by
        intro r
        have hle : i r ≤ i_last := hi.monotone (Fin.le_last r)
        have hr_lt : i r < j_last := hle.trans_lt hlt
        have hlast_eq : Fin.last (m + 1) = (Fin.last m).succ := rfl
        dsimp only [P]
        rw [hlast_eq, prependOnesCol_apply_zero, prependOnesCol_apply_succ, submatrix_apply]
        exact (habove _ _ hr_lt).symm
      change P.det = _
      rw [det_zero_of_column_eq hne hcol]
      have hnc : ¬ ∀ k : Fin (m + 1), i k.castSucc ≤ j k ∧ j k ≤ i k.succ := by
        intro h
        exact hlt.not_ge (h (Fin.last m)).2
      rw [ite_eq_right hnc]
    · have hrow_other : ∀ c : Fin (m + 2), c ≠ 0 → c ≠ Fin.last (m + 1) →
          P (Fin.last (m + 1)) c = 0 := by
        intro c hc0 hcL
        cases c using Fin.cases with
        | zero => exact absurd rfl hc0
        | succ c' =>
          have hc'lt : c' < Fin.last m :=
            lt_of_le_of_ne (Fin.le_last c') (fun h ↦ hcL (by rw [h]; rfl))
          have hjlt : j c' < i_last := heq ▸ hj hc'lt
          simp [P, i_last, hlower _ _ hjlt]
      have hdetP : P.det =
          (-1 : R) ^ (m + 1) * (X.submatrix i' j).det +
            X i_last i_last * (prependOnesCol (X.submatrix i' j')).det := by
        rw [det_succ_row P (Fin.last (m + 1)), Fin.sum_univ_succ, Fin.sum_univ_castSucc]
        have hmid :
            ∑ x : Fin m,
              (-1 : R) ^ ((Fin.last (m + 1) : ℕ) + (x.castSucc.succ : ℕ)) *
                P (Fin.last (m + 1)) x.castSucc.succ *
                (P.submatrix (Fin.last (m + 1)).succAbove x.castSucc.succ.succAbove).det = 0 := by
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          have h0 := hrow_other x.castSucc.succ (Fin.succ_ne_zero _)
            (fun h ↦ Fin.castSucc_ne_last x (Fin.succ_injective _ h))
          simp [h0]
        have hpow0 : (-1 : R) ^ ((Fin.last (m + 1) : ℕ) + ((0 : Fin (m + 2)) : ℕ)) =
            (-1 : R) ^ (m + 1) := by simp
        have hpowL :
            (-1 : R) ^ ((Fin.last (m + 1) : ℕ) + ((Fin.last m).succ : ℕ)) = 1 := by
          have : (Fin.last (m + 1) : ℕ) + ((Fin.last m).succ : ℕ) = 2 * (m + 1) := by
            simp; omega
          rw [this, pow_mul, neg_one_sq, one_pow]
        have hlast_succ : (Fin.last m).succ = Fin.last (m + 1) := rfl
        have hlast_entry : P (Fin.last (m + 1)) (Fin.last m).succ = X i_last i_last := by
          dsimp only [P]
          rw [prependOnesCol_apply_succ, submatrix_apply]
          exact congrArg (X i_last) heq.symm
        rw [hmid, zero_add, hpow0, hpowL, one_mul, Fin.succAbove_last, Fin.succAbove_zero,
          hsub0, show P (Fin.last (m + 1)) 0 = 1 from rfl, mul_one, hlast_entry, hlast_succ,
          Fin.succAbove_last, hsubLast]
      have hcond_iff :
          (∀ k : Fin (m + 1), i k.castSucc ≤ j k ∧ j k ≤ i k.succ) ↔
            (∀ r : Fin m, i' r.castSucc ≤ j' r ∧ j' r ≤ i' r.succ) := by
        constructor
        · intro h r
          simpa [i', j', Fin.castSucc_succ] using h r.castSucc
        · intro h k
          refine Fin.lastCases ?_ (fun r ↦ ?_) k
          · have hlt_i : i (Fin.last m).castSucc < i_last := hi (Fin.castSucc_lt_last _)
            exact ⟨(heq ▸ hlt_i).le, heq.symm.le⟩
          · simpa [i', j', Fin.castSucc_succ] using h r
      have hx1_eq :
          ((∀ k : Fin (m + 1), i' k ≤ j k) ∧
              (∀ (k : Fin (m + 1)) (hk : k.1 + 1 < m + 1), j k ≤ i' ⟨k.1 + 1, hk⟩)) ↔
            (∀ r : Fin m, i' r.castSucc ≤ j' r ∧ j' r ≤ i' r.succ) := by
        rw [hx1_cond_iff]
        constructor
        · intro h r
          exact ⟨(h r.castSucc).1, (h r.castSucc).2 (by simp)⟩
        · intro h k
          refine Fin.lastCases ?_ (fun r ↦ ?_) k
          · have hlt_i : i (Fin.last m).castSucc < i_last := hi (Fin.castSucc_lt_last _)
            exact ⟨(heq ▸ hlt_i).le, fun hk ↦ by simp at hk⟩
          · exact ⟨(h r).1, fun _ ↦ (h r).2⟩
      change P.det = _
      rw [hdetP, hX1, ih]
      by_cases hcond : ∀ r : Fin m, i' r.castSucc ≤ j' r ∧ j' r ≤ i' r.succ
      · have hcond_x1 := hx1_eq.mpr hcond
        have hcond_x2 := hcond_iff.mpr hcond
        rw [ite_eq_left hcond_x1, ite_eq_left hcond, ite_eq_left hcond_x2]
        have hprod1 :
            (∏ k : Fin (m + 1), (if i' k = j k then X (i' k) (i' k) else 1)) =
              ∏ r : Fin m,
                (if i' r.castSucc = j' r then X (i' r.castSucc) (i' r.castSucc) else 1) := by
          rw [Fin.prod_univ_castSucc]
          have hne_last : i' (Fin.last m) ≠ j (Fin.last m) :=
            ((hi (Fin.castSucc_lt_last (Fin.last m))).trans_eq heq).ne
          simp [hne_last, j']
        have hprodX1 :
            (∏ k : Fin (m + 1),
              (if i' k = j k then X (i' k) (i' k) else 1) *
                (if hk : 0 < k.1 then
                  if j ⟨k.1 - 1, by omega⟩ = i' k then 1 - X (i' k) (i' k) else 1
                 else 1)) =
            (∏ r : Fin m,
              (if i' r.castSucc = j' r then X (i' r.castSucc) (i' r.castSucc) else 1) *
                (if j' r = i' r.succ then 1 - X (i' r.succ) (i' r.succ) else 1)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hprod1, prod_shifted_eq i' j]
          rfl
        have hprodX2 :
            (∏ k : Fin (m + 1),
              (if i k.castSucc = j k then X (i k.castSucc) (i k.castSucc) else 1) *
                (if j k = i k.succ then 1 - X (i k.succ) (i k.succ) else 1)) =
            (∏ r : Fin m,
              (if i' r.castSucc = j' r then X (i' r.castSucc) (i' r.castSucc) else 1) *
                (if j' r = i' r.succ then 1 - X (i' r.succ) (i' r.succ) else 1)) *
              (1 - X i_last i_last) := by
          rw [Fin.prod_univ_castSucc]
          have hne_last : i (Fin.last m).castSucc ≠ j (Fin.last m) :=
            ((hi (Fin.castSucc_lt_last (Fin.last m))).trans_eq heq).ne
          have heq_last : j (Fin.last m) = i (Fin.last m).succ := heq.symm
          rw [ite_eq_right hne_last, one_mul, ite_eq_left heq_last]
          rfl
        rw [hprodX1, hprodX2, pow_succ (-1 : R) m]
        ring
      · have hnc_x1 : ¬ ((∀ k : Fin (m + 1), i' k ≤ j k) ∧
            (∀ (k : Fin (m + 1)) (hk : k.1 + 1 < m + 1), j k ≤ i' ⟨k.1 + 1, hk⟩)) :=
          fun h ↦ hcond (hx1_eq.mp h)
        have hnc_x2 : ¬ (∀ k : Fin (m + 1), i k.castSucc ≤ j k ∧ j k ≤ i k.succ) :=
          fun h ↦ hcond (hcond_iff.mp h)
        rw [ite_eq_right hnc_x1, ite_eq_right hcond, ite_eq_right hnc_x2]
        ring
    · have hrow : ∀ c : Fin (m + 2), c ≠ 0 → P (Fin.last (m + 1)) c = 0 := by
        intro c hc
        cases c using Fin.cases with
        | zero => exact absurd rfl hc
        | succ c' =>
          have hjle : j c' ≤ j_last := hj.monotone (Fin.le_last c')
          exact hlower _ _ (hjle.trans_lt hgt)
      have hdetP : P.det = (-1 : R) ^ (m + 1) * (X.submatrix i' j).det := by
        rw [det_succ_row P (Fin.last (m + 1)), Finset.sum_eq_single 0]
        · have hpow : (-1 : R) ^ ((Fin.last (m + 1) : ℕ) + ((0 : Fin (m + 2)) : ℕ)) =
              (-1 : R) ^ (m + 1) := by simp
          rw [hpow, Fin.succAbove_last, Fin.succAbove_zero, hsub0]
          simp [P]
        · intro c _ hc
          simp [hrow c hc]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      have hcond_iff :
          ((∀ k : Fin (m + 1), i' k ≤ j k) ∧
              (∀ (k : Fin (m + 1)) (hk : k.1 + 1 < m + 1), j k ≤ i' ⟨k.1 + 1, hk⟩)) ↔
            (∀ k : Fin (m + 1), i k.castSucc ≤ j k ∧ j k ≤ i k.succ) := by
        rw [hx1_cond_iff]
        refine forall_congr' fun k ↦ and_congr_right fun _ ↦ ?_
        refine Fin.lastCases ?_ (fun r ↦ ?_) k
        · simp only [Fin.val_last, lt_self_iff_false, false_implies, true_iff]
          exact hgt.le
        · simp
      change P.det = _
      rw [hdetP, hX1]
      by_cases hcond : ∀ k : Fin (m + 1), i k.castSucc ≤ j k ∧ j k ≤ i k.succ
      · have hcond_x1 := hcond_iff.mpr hcond
        rw [ite_eq_left hcond_x1, ite_eq_left hcond, Finset.prod_mul_distrib,
          Finset.prod_mul_distrib, prod_shifted_eq i' j]
        congr 2
        rw [Fin.prod_univ_castSucc]
        have hne_last : j (Fin.last m) ≠ i (Fin.last m).succ := hgt.ne
        rw [ite_eq_right hne_last, mul_one]
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        simp [i', Fin.castSucc_succ]
      · have hnc_x1 : ¬ ((∀ k : Fin (m + 1), i' k ≤ j k) ∧
            (∀ (k : Fin (m + 1)) (hk : k.1 + 1 < m + 1), j k ≤ i' ⟨k.1 + 1, hk⟩)) :=
          fun h ↦ hcond (hcond_iff.mp h)
        rw [ite_eq_right hnc_x1, ite_eq_right hcond, mul_zero]

/-- **Bordered minor formula for upper-ones matrices**: determinant of the `(l + 1) × (l + 1)`
bordered submatrix `(𝟏 X_{I,J})` of an upper-triangular matrix `X` with `1`s strictly above the
diagonal. -/
theorem det_prependOnesCol_submatrix_of_upperOnes {n l : ℕ} {R : Type*} [CommRing R]
    {X : Matrix (Fin n) (Fin n) R} (hlower : ∀ i j : Fin n, j < i → X i j = 0)
    (habove : ∀ i j : Fin n, i < j → X i j = 1)
    (I : Set.powersetCard (Fin n) (l + 1)) (J : Set.powersetCard (Fin n) l) :
    let i := I.val.orderEmbOfFin I.prop
    let j := J.val.orderEmbOfFin J.prop
    (prependOnesCol (X.submatrix i j)).det =
      if ∀ k : Fin l, i k.castSucc ≤ j k ∧ j k ≤ i k.succ then
        (-1 : R) ^ l * ∏ k : Fin l,
          (if i k.castSucc = j k then X (i k.castSucc) (i k.castSucc) else 1) *
            (if j k = i k.succ then 1 - X (i k.succ) (i k.succ) else 1)
      else 0 :=
  det_prependOnesCol_submatrix_of_upperOnes_of_strictMono hlower habove
    (I.val.orderEmbOfFin I.prop) (J.val.orderEmbOfFin J.prop)
    (I.val.orderEmbOfFin I.prop).strictMono (J.val.orderEmbOfFin J.prop).strictMono

end UpperTriangularMinors

section Specializations

private lemma strictUpperOnes_lower {n : ℕ} {R : Type*} [CommRing R]
    (a b : Fin n) (h : b < a) : strictUpperOnes n R a b = 0 := by
  simp [strictUpperOnes_apply, h.not_gt]

private lemma strictUpperOnes_above {n : ℕ} {R : Type*} [CommRing R]
    (a b : Fin n) (h : a < b) : strictUpperOnes n R a b = 1 := by
  simp [strictUpperOnes_apply, h]

private lemma strictUpperOnes_add_one_lower {n : ℕ} {R : Type*} [CommRing R]
    (a b : Fin n) (h : b < a) : (strictUpperOnes n R + 1) a b = 0 := by
  simp [strictUpperOnes_apply, h.not_gt, h.ne']

private lemma strictUpperOnes_add_one_above {n : ℕ} {R : Type*} [CommRing R]
    (a b : Fin n) (h : a < b) : (strictUpperOnes n R + 1) a b = 1 := by
  simp [strictUpperOnes_apply, h, h.ne]

/-- Specialization of `det_submatrix_of_upperOnes` to `strictUpperOnes n R` (`U_n`):
selects strict-weak interlacing pairs `IsStrictWeakPair I J`. -/
theorem det_submatrix_strictUpperOnes {n l : ℕ} {R : Type*} [CommRing R]
    (I J : Set.powersetCard (Fin n) l) :
    ((strictUpperOnes n R).submatrix (I.val.orderEmbOfFin I.prop)
        (J.val.orderEmbOfFin J.prop)).det =
      if IsStrictWeakPair I J then 1 else 0 := by
  rw [det_submatrix_of_upperOnes strictUpperOnes_lower strictUpperOnes_above I J]
  set i := I.val.orderEmbOfFin I.prop
  set j := J.val.orderEmbOfFin J.prop
  by_cases hsw : IsStrictWeakPair I J
  · rw [ite_eq_left hsw]
    rw [isStrictWeakPair_iff] at hsw
    have hcond : (∀ k : Fin l, i k ≤ j k) ∧
        (∀ (k : Fin l) (hk : k.1 + 1 < l), j k ≤ i ⟨k.1 + 1, hk⟩) :=
      ⟨fun k ↦ (hsw.1 k k.isLt).le, fun k hk ↦ hsw.2 k hk⟩
    rw [ite_eq_left hcond]
    refine Finset.prod_eq_one fun k _ ↦ ?_
    have hne : i k ≠ j k := (hsw.1 k k.isLt).ne
    simp [hne]
  · rw [ite_eq_right hsw]
    by_cases hcond : (∀ k : Fin l, i k ≤ j k) ∧
        (∀ (k : Fin l) (hk : k.1 + 1 < l), j k ≤ i ⟨k.1 + 1, hk⟩)
    · rw [ite_eq_left hcond]
      rw [isStrictWeakPair_iff] at hsw
      have hex : ∃ k : Fin l, i k = j k := by
        by_contra hne
        push Not at hne
        exact hsw ⟨fun k _ ↦ lt_of_le_of_ne (hcond.1 k) (hne k), fun k hk ↦ hcond.2 k hk⟩
      obtain ⟨k₀, hk₀⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
      simp [hk₀]
    · rw [ite_eq_right hcond]

/-- Specialization of `det_submatrix_of_upperOnes` to `strictUpperOnes n R + 1`
(`U_n + Id_n`): selects weak-strict interlacing pairs `IsWeakStrictPair I J`. -/
theorem det_submatrix_strictUpperOnes_add_one {n l : ℕ} {R : Type*} [CommRing R]
    (I J : Set.powersetCard (Fin n) l) :
    ((strictUpperOnes n R + 1).submatrix (I.val.orderEmbOfFin I.prop)
        (J.val.orderEmbOfFin J.prop)).det =
      if IsWeakStrictPair I J then 1 else 0 := by
  rw [det_submatrix_of_upperOnes strictUpperOnes_add_one_lower strictUpperOnes_add_one_above I J]
  set i := I.val.orderEmbOfFin I.prop
  set j := J.val.orderEmbOfFin J.prop
  by_cases hws : IsWeakStrictPair I J
  · rw [ite_eq_left hws]
    rw [isWeakStrictPair_iff] at hws
    have hcond : (∀ k : Fin l, i k ≤ j k) ∧
        (∀ (k : Fin l) (hk : k.1 + 1 < l), j k ≤ i ⟨k.1 + 1, hk⟩) :=
      ⟨fun k ↦ hws.1 k k.isLt, fun k hk ↦ (hws.2 k hk).le⟩
    rw [ite_eq_left hcond]
    refine Finset.prod_eq_one fun k _ ↦ ?_
    have h1 : (strictUpperOnes n R + 1) (i k) (i k) = 1 := by
      simp [strictUpperOnes_apply]
    have hf1 : (if i k = j k then (strictUpperOnes n R + 1) (i k) (i k) else 1) = 1 := by
      split_ifs <;> simp [h1]
    have hf2 : (if hk : 0 < k.1 then
        if j ⟨k.1 - 1, by omega⟩ = i k then 1 - (strictUpperOnes n R + 1) (i k) (i k) else 1
        else 1) = 1 := by
      by_cases hk : 0 < k.1
      · have hlt : k.1 - 1 + 1 < l := by have := k.isLt; omega
        have hkn : (⟨(⟨k.1 - 1, by omega⟩ : Fin l).1 + 1, hlt⟩ : Fin l) = k :=
          Fin.ext (by dsimp; omega)
        have hne : j ⟨k.1 - 1, by omega⟩ ≠ i k :=
          (congrArg i hkn ▸ hws.2 ⟨k.1 - 1, by omega⟩ hlt).ne
        simp [hk, hne]
      · simp [hk]
    rw [hf1, hf2, one_mul]
  · rw [ite_eq_right hws]
    by_cases hcond : (∀ k : Fin l, i k ≤ j k) ∧
        (∀ (k : Fin l) (hk : k.1 + 1 < l), j k ≤ i ⟨k.1 + 1, hk⟩)
    · rw [ite_eq_left hcond]
      rw [isWeakStrictPair_iff] at hws
      have hex : ∃ (k : Fin l) (hk : k.1 + 1 < l), j k = i ⟨k.1 + 1, hk⟩ := by
        by_contra hne
        push Not at hne
        exact hws ⟨fun k _ ↦ hcond.1 k, fun k hk ↦ lt_of_le_of_ne (hcond.2 k hk) (hne k hk)⟩
      obtain ⟨k₀, hk₀, heq⟩ := hex
      let k₁ : Fin l := ⟨k₀.1 + 1, hk₀⟩
      refine Finset.prod_eq_zero (Finset.mem_univ k₁) ?_
      have hk1_pos : 0 < k₁.1 := by simp [k₁]
      have hpred : (⟨k₁.1 - 1, by omega⟩ : Fin l) = k₀ := Fin.ext (by simp [k₁])
      have h1 : (strictUpperOnes n R + 1) (i k₁) (i k₁) = 1 := by
        simp [strictUpperOnes_apply]
      have heq' : j k₀ = i k₁ := heq
      simp [hk1_pos, hpred, heq', h1]
    · rw [ite_eq_right hcond]

/-- Specialization of `det_prependOnesCol_submatrix_of_upperOnes` to
`strictUpperOnes n R` (`U_n`): selects strict-weak interlacing pairs
`IsStrictWeakPair I J` with sign `(-1 : R) ^ l`. -/
theorem det_prependOnesCol_submatrix_strictUpperOnes {n l : ℕ} {R : Type*} [CommRing R]
    (I : Set.powersetCard (Fin n) (l + 1)) (J : Set.powersetCard (Fin n) l) :
    (prependOnesCol ((strictUpperOnes n R).submatrix (I.val.orderEmbOfFin I.prop)
        (J.val.orderEmbOfFin J.prop))).det =
      if IsStrictWeakPair I J then (-1 : R) ^ l else 0 := by
  rw [det_prependOnesCol_submatrix_of_upperOnes strictUpperOnes_lower strictUpperOnes_above I J]
  set i := I.val.orderEmbOfFin I.prop
  set j := J.val.orderEmbOfFin J.prop
  by_cases hsw : IsStrictWeakPair I J
  · rw [ite_eq_left hsw]
    rw [isStrictWeakPair_iff] at hsw
    have hcond : ∀ k : Fin l, i k.castSucc ≤ j k ∧ j k ≤ i k.succ := fun k ↦
      ⟨(hsw.1 k (by omega)).le, hsw.2 k (by omega)⟩
    rw [ite_eq_left hcond]
    have hprod :
        (∏ k : Fin l,
          (if i k.castSucc = j k then strictUpperOnes n R (i k.castSucc) (i k.castSucc) else 1) *
            (if j k = i k.succ then 1 - strictUpperOnes n R (i k.succ) (i k.succ) else 1)) = 1 := by
      refine Finset.prod_eq_one fun k _ ↦ ?_
      have hne : i k.castSucc ≠ j k := (hsw.1 k (by omega)).ne
      simp [hne]
    rw [hprod, mul_one]
  · rw [ite_eq_right hsw]
    by_cases hcond : ∀ k : Fin l, i k.castSucc ≤ j k ∧ j k ≤ i k.succ
    · rw [ite_eq_left hcond]
      rw [isStrictWeakPair_iff] at hsw
      have hex : ∃ k : Fin l, i k.castSucc = j k := by
        by_contra hne
        push Not at hne
        exact hsw ⟨fun k _ ↦ lt_of_le_of_ne (hcond k).1 (hne k), fun k _ ↦ (hcond k).2⟩
      obtain ⟨k₀, hk₀⟩ := hex
      have hprod :
          (∏ k : Fin l,
            (if i k.castSucc = j k then strictUpperOnes n R (i k.castSucc) (i k.castSucc) else 1) *
              (if j k = i k.succ then
                1 - strictUpperOnes n R (i k.succ) (i k.succ) else 1)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
        simp [hk₀]
      rw [hprod, mul_zero]
    · rw [ite_eq_right hcond]

/-- Specialization of `det_prependOnesCol_submatrix_of_upperOnes` to
`strictUpperOnes n R + 1` (`U_n + Id_n`): selects weak-strict interlacing pairs
`IsWeakStrictPair I J` with sign `(-1 : R) ^ l`. -/
theorem det_prependOnesCol_submatrix_strictUpperOnes_add_one {n l : ℕ} {R : Type*} [CommRing R]
    (I : Set.powersetCard (Fin n) (l + 1)) (J : Set.powersetCard (Fin n) l) :
    (prependOnesCol ((strictUpperOnes n R + 1).submatrix (I.val.orderEmbOfFin I.prop)
        (J.val.orderEmbOfFin J.prop))).det =
      if IsWeakStrictPair I J then (-1 : R) ^ l else 0 := by
  rw [det_prependOnesCol_submatrix_of_upperOnes strictUpperOnes_add_one_lower
    strictUpperOnes_add_one_above I J]
  set i := I.val.orderEmbOfFin I.prop
  set j := J.val.orderEmbOfFin J.prop
  by_cases hws : IsWeakStrictPair I J
  · rw [ite_eq_left hws]
    rw [isWeakStrictPair_iff] at hws
    have hcond : ∀ k : Fin l, i k.castSucc ≤ j k ∧ j k ≤ i k.succ := fun k ↦
      ⟨hws.1 k (by omega), (hws.2 k (by omega)).le⟩
    rw [ite_eq_left hcond]
    have hprod :
        (∏ k : Fin l,
          (if i k.castSucc = j k then
              (strictUpperOnes n R + 1) (i k.castSucc) (i k.castSucc) else 1) *
            (if j k = i k.succ then
              1 - (strictUpperOnes n R + 1) (i k.succ) (i k.succ) else 1)) = 1 := by
      refine Finset.prod_eq_one fun k _ ↦ ?_
      have hne : j k ≠ i k.succ := (hws.2 k (by omega)).ne
      have h1 : (strictUpperOnes n R + 1) (i k.castSucc) (i k.castSucc) = 1 := by
        simp [strictUpperOnes_apply]
      split_ifs <;> simp [h1]
    rw [hprod, mul_one]
  · rw [ite_eq_right hws]
    by_cases hcond : ∀ k : Fin l, i k.castSucc ≤ j k ∧ j k ≤ i k.succ
    · rw [ite_eq_left hcond]
      rw [isWeakStrictPair_iff] at hws
      have hex : ∃ k : Fin l, j k = i k.succ := by
        by_contra hne
        push Not at hne
        exact hws ⟨fun k _ ↦ (hcond k).1, fun k _ ↦ lt_of_le_of_ne (hcond k).2 (hne k)⟩
      obtain ⟨k₀, hk₀⟩ := hex
      have hprod :
          (∏ k : Fin l,
            (if i k.castSucc = j k then
                (strictUpperOnes n R + 1) (i k.castSucc) (i k.castSucc) else 1) *
              (if j k = i k.succ then
                1 - (strictUpperOnes n R + 1) (i k.succ) (i k.succ) else 1)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
        have h1 : (strictUpperOnes n R + 1) (i k₀.succ) (i k₀.succ) = 1 := by
          simp [strictUpperOnes_apply]
        simp [hk₀, h1]
      rw [hprod, mul_zero]
    · rw [ite_eq_right hcond]

end Specializations

section ConcreteChecks

private lemma orderEmbOfFin_pair {n : ℕ} {a b : Fin n} (hab : a < b)
    (hcard : ({a, b} : Finset (Fin n)).card = 2) :
    ⇑(({a, b} : Finset (Fin n)).orderEmbOfFin hcard) = ![a, b] := by
  symm
  refine Finset.orderEmbOfFin_unique hcard (fun x ↦ ?_) ?_
  · fin_cases x <;> simp
  · intro x y hxy
    fin_cases x <;> fin_cases y
    · exact absurd hxy (lt_irrefl _)
    · simpa using hab
    · exact absurd hxy (by decide)
    · exact absurd hxy (lt_irrefl _)

private lemma orderEmbOfFin_triple {n : ℕ} {a b c : Fin n} (hab : a < b) (hbc : b < c)
    (hcard : ({a, b, c} : Finset (Fin n)).card = 3) :
    ⇑(({a, b, c} : Finset (Fin n)).orderEmbOfFin hcard) = ![a, b, c] := by
  symm
  refine Finset.orderEmbOfFin_unique hcard (fun x ↦ ?_) ?_
  · fin_cases x <;> simp
  · intro x y hxy
    fin_cases x <;> fin_cases y
    · exact absurd hxy (lt_irrefl _)
    · simpa using hab
    · simpa using hab.trans hbc
    · exact absurd hxy (by decide)
    · exact absurd hxy (lt_irrefl _)
    · simpa using hbc
    · exact absurd hxy (by decide)
    · exact absurd hxy (by decide)
    · exact absurd hxy (lt_irrefl _)

private lemma orderEmbOfFin_singleton_eq {n : ℕ} (a : Fin n)
    (hcard : ({a} : Finset (Fin n)).card = 1) :
    ⇑(({a} : Finset (Fin n)).orderEmbOfFin hcard) = ![a] := by
  ext x
  rw [Fin.eq_zero x, Finset.orderEmbOfFin_singleton]
  rfl

/-- Non-vacuity witness on `X = diagonal d + strictUpperOnes 3 R` for `det_submatrix_of_upperOnes`
(`l = 2`) and `det_prependOnesCol_submatrix_of_upperOnes` (`l = 2` and `l = 1`), exhibiting both
`X_{i_k, i_k}` and `1 - X_{i_k, i_k}` factors as well as vanishing off the interlacing chain. -/
theorem upperOnes_parametric_diagonal_witness {R : Type*} [CommRing R] (d : Fin 3 → R) :
    let X : Matrix (Fin 3) (Fin 3) R := diagonal d + strictUpperOnes 3 R
    let s01 : Set.powersetCard (Fin 3) 2 := ⟨{0, 1}, Set.powersetCard.mem_iff.mpr (by decide)⟩
    let s02 : Set.powersetCard (Fin 3) 2 := ⟨{0, 2}, Set.powersetCard.mem_iff.mpr (by decide)⟩
    let s12 : Set.powersetCard (Fin 3) 2 := ⟨{1, 2}, Set.powersetCard.mem_iff.mpr (by decide)⟩
    let s012 : Set.powersetCard (Fin 3) 3 :=
      ⟨{0, 1, 2}, Set.powersetCard.mem_iff.mpr (by decide)⟩
    let s0 : Set.powersetCard (Fin 3) 1 := ⟨{0}, Set.powersetCard.mem_iff.mpr (by decide)⟩
    let s2 : Set.powersetCard (Fin 3) 1 := ⟨{2}, Set.powersetCard.mem_iff.mpr (by decide)⟩
    (X.submatrix (s01.val.orderEmbOfFin s01.prop) (s02.val.orderEmbOfFin s02.prop)).det = d 0 ∧
    (X.submatrix (s01.val.orderEmbOfFin s01.prop) (s12.val.orderEmbOfFin s12.prop)).det =
      1 - d 1 ∧
    (X.submatrix (s12.val.orderEmbOfFin s12.prop) (s02.val.orderEmbOfFin s02.prop)).det = 0 ∧
    (prependOnesCol (X.submatrix (s012.val.orderEmbOfFin s012.prop)
      (s02.val.orderEmbOfFin s02.prop))).det = d 0 * (1 - d 2) ∧
    (prependOnesCol (X.submatrix (s12.val.orderEmbOfFin s12.prop)
      (s0.val.orderEmbOfFin s0.prop))).det = 0 ∧
    (prependOnesCol (X.submatrix (s01.val.orderEmbOfFin s01.prop)
      (s2.val.orderEmbOfFin s2.prop))).det = 0 := by
  intro X s01 s02 s12 s012 s0 s2
  have hlower : ∀ i j : Fin 3, j < i → X i j = 0 := fun i j hij ↦ by
    simp [X, strictUpperOnes_apply, hij.ne', hij.not_gt]
  have habove : ∀ i j : Fin 3, i < j → X i j = 1 := fun i j hij ↦ by
    simp [X, strictUpperOnes_apply, hij.ne, hij]
  have hdiag : ∀ i : Fin 3, X i i = d i := fun i ↦ by
    simp [X, strictUpperOnes_apply]
  have he01 : ⇑(s01.val.orderEmbOfFin s01.prop) = ![0, 1] :=
    orderEmbOfFin_pair (by decide) s01.prop
  have he02 : ⇑(s02.val.orderEmbOfFin s02.prop) = ![0, 2] :=
    orderEmbOfFin_pair (by decide) s02.prop
  have he12 : ⇑(s12.val.orderEmbOfFin s12.prop) = ![1, 2] :=
    orderEmbOfFin_pair (by decide) s12.prop
  have he012 : ⇑(s012.val.orderEmbOfFin s012.prop) = ![0, 1, 2] :=
    orderEmbOfFin_triple (by decide) (by decide) s012.prop
  have he0 : ⇑(s0.val.orderEmbOfFin s0.prop) = ![0] := orderEmbOfFin_singleton_eq 0 s0.prop
  have he2 : ⇑(s2.val.orderEmbOfFin s2.prop) = ![2] := orderEmbOfFin_singleton_eq 2 s2.prop
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [det_submatrix_of_upperOnes hlower habove s01 s02]
    have hcond : (∀ k : Fin 2, s01.val.orderEmbOfFin s01.prop k ≤
          s02.val.orderEmbOfFin s02.prop k) ∧
        (∀ (k : Fin 2) (hk : k.1 + 1 < 2), s02.val.orderEmbOfFin s02.prop k ≤
          s01.val.orderEmbOfFin s01.prop ⟨k.1 + 1, hk⟩) := by
      rw [he01, he02]
      decide
    rw [ite_eq_left hcond, Fin.prod_univ_two, he01, he02]
    simp [hdiag]
  · rw [det_submatrix_of_upperOnes hlower habove s01 s12]
    have hcond : (∀ k : Fin 2, s01.val.orderEmbOfFin s01.prop k ≤
          s12.val.orderEmbOfFin s12.prop k) ∧
        (∀ (k : Fin 2) (hk : k.1 + 1 < 2), s12.val.orderEmbOfFin s12.prop k ≤
          s01.val.orderEmbOfFin s01.prop ⟨k.1 + 1, hk⟩) := by
      rw [he01, he12]
      decide
    rw [ite_eq_left hcond, Fin.prod_univ_two, he01, he12]
    simp [hdiag]
  · rw [det_submatrix_of_upperOnes hlower habove s12 s02]
    have hnc : ¬ ((∀ k : Fin 2, s12.val.orderEmbOfFin s12.prop k ≤
          s02.val.orderEmbOfFin s02.prop k) ∧
        (∀ (k : Fin 2) (hk : k.1 + 1 < 2), s02.val.orderEmbOfFin s02.prop k ≤
          s12.val.orderEmbOfFin s12.prop ⟨k.1 + 1, hk⟩)) := by
      rw [he12, he02]
      decide
    rw [ite_eq_right hnc]
  · rw [det_prependOnesCol_submatrix_of_upperOnes hlower habove s012 s02]
    have hcond : ∀ k : Fin 2, s012.val.orderEmbOfFin s012.prop k.castSucc ≤
        s02.val.orderEmbOfFin s02.prop k ∧
        s02.val.orderEmbOfFin s02.prop k ≤ s012.val.orderEmbOfFin s012.prop k.succ := by
      rw [he012, he02]
      decide
    rw [ite_eq_left hcond, Fin.prod_univ_two, he012, he02]
    simp [hdiag]
  · rw [det_prependOnesCol_submatrix_of_upperOnes hlower habove s12 s0]
    have hnc : ¬ ∀ k : Fin 1, s12.val.orderEmbOfFin s12.prop k.castSucc ≤
        s0.val.orderEmbOfFin s0.prop k ∧
        s0.val.orderEmbOfFin s0.prop k ≤ s12.val.orderEmbOfFin s12.prop k.succ := by
      rw [he12, he0]
      decide
    rw [ite_eq_right hnc]
  · rw [det_prependOnesCol_submatrix_of_upperOnes hlower habove s01 s2]
    have hnc : ¬ ∀ k : Fin 1, s01.val.orderEmbOfFin s01.prop k.castSucc ≤
        s2.val.orderEmbOfFin s2.prop k ∧
        s2.val.orderEmbOfFin s2.prop k ≤ s01.val.orderEmbOfFin s01.prop k.succ := by
      rw [he01, he2]
      decide
    rw [ite_eq_right hnc]

/-- Concrete `[Nontrivial]` separation witness for `strictUpperOnes 3 R` vs
`strictUpperOnes 3 R + 1` on `2 × 2`, `2 × 1` bordered, and `3 × 2` bordered minors. -/
theorem strictUpperOnes_minors_separation_witness {R : Type*} [CommRing R] [Nontrivial R] :
    let s01 : Set.powersetCard (Fin 3) 2 := ⟨{0, 1}, Set.powersetCard.mem_iff.mpr (by decide)⟩
    let s02 : Set.powersetCard (Fin 3) 2 := ⟨{0, 2}, Set.powersetCard.mem_iff.mpr (by decide)⟩
    let s12 : Set.powersetCard (Fin 3) 2 := ⟨{1, 2}, Set.powersetCard.mem_iff.mpr (by decide)⟩
    let s012 : Set.powersetCard (Fin 3) 3 :=
      ⟨{0, 1, 2}, Set.powersetCard.mem_iff.mpr (by decide)⟩
    let s0 : Set.powersetCard (Fin 3) 1 := ⟨{0}, Set.powersetCard.mem_iff.mpr (by decide)⟩
    let s1 : Set.powersetCard (Fin 3) 1 := ⟨{1}, Set.powersetCard.mem_iff.mpr (by decide)⟩
    ((strictUpperOnes 3 R).submatrix (s01.val.orderEmbOfFin s01.prop)
        (s01.val.orderEmbOfFin s01.prop)).det = 0 ∧
      ((strictUpperOnes 3 R + 1).submatrix (s01.val.orderEmbOfFin s01.prop)
          (s01.val.orderEmbOfFin s01.prop)).det = 1 ∧
      ((strictUpperOnes 3 R).submatrix (s01.val.orderEmbOfFin s01.prop)
          (s12.val.orderEmbOfFin s12.prop)).det = 1 ∧
      ((strictUpperOnes 3 R + 1).submatrix (s01.val.orderEmbOfFin s01.prop)
          (s12.val.orderEmbOfFin s12.prop)).det = 0 ∧
      (prependOnesCol ((strictUpperOnes 3 R).submatrix (s02.val.orderEmbOfFin s02.prop)
          (s1.val.orderEmbOfFin s1.prop))).det = -1 ∧
      (prependOnesCol ((strictUpperOnes 3 R + 1).submatrix (s01.val.orderEmbOfFin s01.prop)
          (s0.val.orderEmbOfFin s0.prop))).det = -1 ∧
      (prependOnesCol ((strictUpperOnes 3 R).submatrix (s012.val.orderEmbOfFin s012.prop)
          (s12.val.orderEmbOfFin s12.prop))).det = 1 ∧
      (prependOnesCol ((strictUpperOnes 3 R + 1).submatrix (s012.val.orderEmbOfFin s012.prop)
          (s01.val.orderEmbOfFin s01.prop))).det = 1 ∧
      ((strictUpperOnes 3 R + 1).submatrix (s01.val.orderEmbOfFin s01.prop)
          (s01.val.orderEmbOfFin s01.prop)).det ≠ 0 := by
  intro s01 s02 s12 s012 s0 s1
  have he01 : ⇑(s01.val.orderEmbOfFin s01.prop) = ![0, 1] :=
    orderEmbOfFin_pair (by decide) s01.prop
  have he02 : ⇑(s02.val.orderEmbOfFin s02.prop) = ![0, 2] :=
    orderEmbOfFin_pair (by decide) s02.prop
  have he12 : ⇑(s12.val.orderEmbOfFin s12.prop) = ![1, 2] :=
    orderEmbOfFin_pair (by decide) s12.prop
  have he012 : ⇑(s012.val.orderEmbOfFin s012.prop) = ![0, 1, 2] :=
    orderEmbOfFin_triple (by decide) (by decide) s012.prop
  have he0 : ⇑(s0.val.orderEmbOfFin s0.prop) = ![0] := orderEmbOfFin_singleton_eq 0 s0.prop
  have he1 : ⇑(s1.val.orderEmbOfFin s1.prop) = ![1] := orderEmbOfFin_singleton_eq 1 s1.prop
  have hns01 : ¬ IsStrictWeakPair s01 s01 := by
    rw [isStrictWeakPair_iff, he01]; decide
  have hw01 : IsWeakStrictPair s01 s01 := by
    rw [isWeakStrictPair_iff, he01]; decide
  have hs0112 : IsStrictWeakPair s01 s12 := by
    rw [isStrictWeakPair_iff, he01, he12]; decide
  have hnw0112 : ¬ IsWeakStrictPair s01 s12 := by
    rw [isWeakStrictPair_iff, he01, he12]; decide
  have hs021 : IsStrictWeakPair s02 s1 := by
    rw [isStrictWeakPair_iff, he02, he1]; decide
  have hw010 : IsWeakStrictPair s01 s0 := by
    rw [isWeakStrictPair_iff, he01, he0]; decide
  have hs01212 : IsStrictWeakPair s012 s12 := by
    rw [isStrictWeakPair_iff, he012, he12]; decide
  have hw01201 : IsWeakStrictPair s012 s01 := by
    rw [isWeakStrictPair_iff, he012, he01]; decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [det_submatrix_strictUpperOnes, ite_eq_right hns01]
  · rw [det_submatrix_strictUpperOnes_add_one, ite_eq_left hw01]
  · rw [det_submatrix_strictUpperOnes, ite_eq_left hs0112]
  · rw [det_submatrix_strictUpperOnes_add_one, ite_eq_right hnw0112]
  · rw [det_prependOnesCol_submatrix_strictUpperOnes, ite_eq_left hs021, pow_one]
  · rw [det_prependOnesCol_submatrix_strictUpperOnes_add_one, ite_eq_left hw010, pow_one]
  · rw [det_prependOnesCol_submatrix_strictUpperOnes, ite_eq_left hs01212]; norm_num
  · rw [det_prependOnesCol_submatrix_strictUpperOnes_add_one, ite_eq_left hw01201]; norm_num
  · rw [det_submatrix_strictUpperOnes_add_one, ite_eq_left hw01]; exact one_ne_zero

end ConcreteChecks

end Papers.arxiv_2603_21021
