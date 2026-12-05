module

/- Source paper attribution (adapted work):
Authors: Amin Bahmanian, Anna Johnsen-Yu.
Title: "The Andersen-Hoffman Theorem for Equitable Rectangles",
arXiv:2606.28634v1 (arXiv:2606.28634, v1), https://arxiv.org/abs/2606.28634.
Copyright © 2026 Amin Bahmanian, Anna Johnsen-Yu.
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ and
https://creativecommons.org/licenses/by/4.0/legalcode.
Disclaimer of warranties: provided without warranties per CC BY 4.0 Section 5.
Adaptation: AI-generated Lean 4 formalization adapted from the source preprint;
no endorsement by the original authors is implied. -/

public import Papers.arxiv_2606_28634.Defs

import Papers.arxiv_2606_28634.MainTheorem

/-!
# Classical and Equitable Corollaries of the Main Extension Theorem

Specializations and corollaries of `exists_equitableRhoLatinSquare_extends_iff` and
`exists_symm_equitableRhoLatinSquare_extends_iff` from *The Andersen-Hoffman Theorem for Equitable
Rectangles* (`arXiv:2606.28634v1`), covering construction from `r = 0` with prescribed diagonal,
Andersen's theorem, Hoffman's theorem, Cruse's theorem, full-tail simplification, unprescribed
diagonal tails (`d = 0`), forced symbol budgets (`∀ ℓ, n ∣ ρ ℓ`), and the Bahmanian–Hilton
$\boldsymbol{\rho}$-Latin square specialization.

## Main declarations

All declarations in this file live in `namespace Papers.arxiv_2606_28634`:

- `exists_symm_equitableRhoLatinSquare_prescribedDiagonal_iff`: `r = 0` construction of symmetric
  equitable $\boldsymbol{\rho}$-Latin squares with prescribed diagonal.
- `exists_latinSquare_extends_isSymmetricOff_iff`,
  `exists_latinSquare_extends_isSymmetricOff_iff_sub`: Andersen's theorem for extending externally
  symmetric Latin rectangles to Latin squares symmetric off `M` with prescribed diagonal tail.
- `exists_symm_latinSquare_extends_iff`: Hoffman's theorem for extending symmetric Latin rectangles
  to symmetric Latin squares with a completely prescribed diagonal tail.
- `exists_symm_latinSquare_extends_unprescribed_iff`: Cruse's theorem for extending symmetric Latin
  rectangles to symmetric Latin squares without diagonal constraints.
- `nCond2_and_nCond3_iff_even_of_sum_eq`,
  `exists_equitableRhoLatinSquare_extends_fullTail_iff`: parity simplification and extension
  characterization for completely prescribed diagonal tails (`∑ ℓ, d ℓ = n - r`).
- `exists_equitableRhoLatinSquare_extends_unprescribed_iff`: unprescribed diagonal tail (`d = 0`)
  specialization.
- `exists_equitableRhoLatinSquare_extends_of_dvd_iff`: forced-symbol specialization
  (`∀ ℓ, n ∣ ρ ℓ`).
- `exists_symm_rhoLatinSquare_extends_iff`: symmetric $\boldsymbol{\rho}$-Latin square
  (`∀ ℓ, ρ ℓ ≤ n`) specialization.

## Source correspondence

`arXiv_The_Andersen_Hoffman_Theorem_for_Equitable_Rectangles.tex`
(`arXiv:2606.28634v1`):
- Section 4, `\label{corr=0}` (lines 531--541):
  `exists_symm_equitableRhoLatinSquare_prescribedDiagonal_iff`.
- Section 1 & Section 4, `\label{thm:andersen}` & `\label{cor:andersen}` (lines 135--141,
  191, 544--570): `exists_latinSquare_extends_isSymmetricOff_iff`,
  `exists_latinSquare_extends_isSymmetricOff_iff_sub`.
- Section 1, `\label{thm:hoffman}` (lines 126--133, 191):
  `exists_symm_latinSquare_extends_iff`.
- Section 1, Cruse's theorem (lines 123, 191):
  `exists_symm_latinSquare_extends_unprescribed_iff`.
- Section 4, full-tail remark (lines 572--578): `nCond2_and_nCond3_iff_even_of_sum_eq`,
  `exists_equitableRhoLatinSquare_extends_fullTail_iff`.
- Section 4, `\label{cor2}` (lines 580--592):
  `exists_equitableRhoLatinSquare_extends_unprescribed_iff`.
- Section 4, `\label{cor3}` (lines 596--606):
  `exists_equitableRhoLatinSquare_extends_of_dvd_iff`.
- Section 1, Bahmanian–Hilton reduction (lines 143, 145, 191):
  `exists_symm_rhoLatinSquare_extends_iff`.

## Formalization Notes

- **Formalization notes**: In `\label{thm:hoffman}` (line 128), the source writes
  `\sum_{\ell\in[k]} d_\ell = n - r` where `k = n`; in `\label{cor3}` (line 604), the proof text
  refers to `M` as symmetric while the statement assumes externally symmetric `M`. The classical
  Latin-square theorems (`exists_latinSquare_extends_isSymmetricOff_iff`,
  `exists_symm_latinSquare_extends_iff`, `exists_symm_latinSquare_extends_unprescribed_iff`) are
  stated and proved for all `r ≤ n`, including `n = 0`.
-/

@[expose] public section

namespace Papers.arxiv_2606_28634

open Matrix

/-! ### 1. Construction from `r = 0` with Prescribed Diagonal -/

section PrescribedDiagonalZero

/-- Existence of a symmetric `n × n` equitable `ρ`-Latin square (`1 ≤ n`, `IsSymbolBudget n ρ`)
with prescribed diagonal `d` (`∑ ℓ, d ℓ ≤ n`) is equivalent to `d ℓ ≤ ρ ℓ` for all `ℓ` together
with the odd-slack bound and parity conditions on `{ℓ | ¬ 2 ∣ ((ρ ℓ : ℤ) - d ℓ)}`. -/
theorem exists_symm_equitableRhoLatinSquare_prescribedDiagonal_iff {n k : ℕ}
    (hn : 1 ≤ n) {ρ d : Fin k → ℕ}
    (hρ : IsSymbolBudget n ρ) (hd : ∑ ℓ : Fin k, d ℓ ≤ n) :
    (∃ N : Matrix (Fin n) (Fin n) (Fin k),
      N.IsSymm ∧ (IsEquitableRhoLatinSquare ρ N) ∧ (HasPrescribedDiagonal d N)) ↔
      (∀ ℓ : Fin k, d ℓ ≤ ρ ℓ) ∧
        ((Finset.univ.filter fun ℓ : Fin k ↦ ¬ (2 : ℤ) ∣ ((ρ ℓ : ℤ) - d ℓ)).card : ℤ) ≤
          (n : ℤ) - ∑ ℓ : Fin k, (d ℓ : ℤ) ∧
        (2 : ℤ) ∣ (((n : ℤ) - ∑ ℓ : Fin k, (d ℓ : ℤ)) -
          (Finset.univ.filter fun ℓ : Fin k ↦ ¬ (2 : ℤ) ∣ ((ρ ℓ : ℤ) - d ℓ)).card) := by
  let M₀ : Matrix (Fin 0) (Fin 0) (Fin k) := Matrix.of Fin.elim0
  have hM₀_symm : M₀.IsSymm := IsSymm.ext fun i ↦ Fin.elim0 i
  have hM₀_count : ∀ ℓ : Fin k, symbolCount M₀ ℓ = 0 := fun ℓ ↦ by
    rw [symbolCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨i, _⟩; exact Fin.elim0 i
  have hM₀_rect : IsEquitableRhoLatinRect n ρ M₀ :=
    (isEquitableRhoLatinRect_iff n ρ M₀).mpr
      ⟨fun ℓ ↦ by rw [hM₀_count ℓ]; exact Nat.zero_le _,
        fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩
  have hd' : IsDiagonalTail n 0 d := (isDiagonalTail_iff n 0 d).mpr (by simpa using hd)
  have hLHS :
      (∃ N : Matrix (Fin n) (Fin n) (Fin k),
        N.IsSymm ∧ (IsEquitableRhoLatinSquare ρ N) ∧ (HasPrescribedDiagonal d N)) ↔
        ∃ N : Matrix (Fin n) (Fin n) (Fin k),
          N.IsSymm ∧ ExtendsTopLeft (Nat.zero_le n) M₀ N ∧
            (IsEquitableRhoLatinSquare ρ N) ∧ (HasDiagonalTail 0 d N) := by
    refine exists_congr fun N ↦ ?_
    simp only [extendsTopLeft_iff, hasPrescribedDiagonal_iff]
    exact ⟨fun ⟨hs, hsq, hp⟩ ↦ ⟨hs, fun i ↦ Fin.elim0 i, hsq, hp⟩,
      fun ⟨hs, _, hsq, hp⟩ ↦ ⟨hs, hsq, hp⟩⟩
  rw [hLHS, exists_symm_equitableRhoLatinSquare_extends_iff hn (Nat.zero_le n) hρ hd'
    hM₀_symm hM₀_rect]
  let S₀ : Finset (Fin k) :=
    Finset.univ.filter fun ℓ : Fin k ↦ ¬ (2 : ℤ) ∣ ((ρ ℓ : ℤ) - d ℓ)
  have hodd : oddSlackSymbols ρ d M₀ = S₀ := by
    ext ℓ; rw [mem_oddSlackSymbols_iff, Finset.mem_filter]
    simp [hM₀_count ℓ]
  have h4 : NCond4 n ρ M₀ := by
    rw [nCond4_iff]; intro I
    have hI : I = ∅ := Finset.eq_empty_of_isEmpty I
    subst hI; simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    refine Finset.sum_nonneg fun ℓ _ ↦ le_min ?_ (Int.natCast_nonneg _)
    have hcl := le_mul_ceil_div (ρ ℓ) hn
    omega
  have h1_of_0 : (∀ ℓ : Fin k, d ℓ ≤ ρ ℓ) → NCond1 n ρ d M₀ := fun h0 ↦ by
    rw [nCond1_iff]; intro ℓ
    have hfl := mul_floor_div_le (ρ ℓ) hn
    have hcl := le_mul_ceil_div (ρ ℓ) hn
    have hdl := h0 ℓ
    rw [hM₀_count ℓ]
    simp only [Nat.cast_zero, sub_zero]
    refine ⟨hfl, ?_⟩
    nlinarith
  have h5_of_0 : (∀ ℓ : Fin k, d ℓ ≤ ρ ℓ) → NCond5 n ρ d M₀ := fun h0 ↦ by
    rw [nCond5_iff]; intro K _
    have hrhs :
        ∑ i : Fin 0, min (∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - n) (etaRow n ρ M₀ K i) = 0 := by
      simp
    rw [hrhs]
    refine Finset.sum_nonpos fun ℓ _ ↦ max_le ?_ (max_le ?_ le_rfl)
    · rw [hM₀_count ℓ]
      simp only [Nat.cast_zero, zero_mul, add_zero, zero_sub, neg_nonpos]
      refine Int.floor_nonneg.mpr (div_nonneg (sub_nonneg.mpr ?_) (by norm_num))
      exact_mod_cast h0 ℓ
    · have hfl := mul_floor_div_le (ρ ℓ) hn
      simp only [Nat.cast_zero, zero_mul, zero_add]
      omega
  rw [isEquitablyAdmissible_iff, nCond0_iff, nCond2_iff, nCond3_iff, hodd]
  simp only [hM₀_count, zero_add, Nat.cast_zero, sub_zero]
  constructor
  · rintro ⟨⟨h0, -, h2, h3⟩, -, -⟩
    exact ⟨h0, h2, h3⟩
  · rintro ⟨h0, h2, h3⟩
    exact ⟨⟨h0, h1_of_0 h0, h2, h3⟩, h4, h5_of_0 h0⟩

end PrescribedDiagonalZero

/-! ### 2. Andersen's, Hoffman's, and Cruse's Classical Latin Square Theorems -/

section ClassicalLatinSquare

/-- Andersen's theorem: for any `r ≤ n`, an externally symmetric `r × r` Latin rectangle `M`
over `Fin n` extends in the top-left `r × r` corner to an `n × n` Latin square symmetric off `M`
with prescribed diagonal tail `d` (`IsDiagonalTail n r d`) if and only if
`2 * r - n + d ℓ ≤ |M_ℓ|` for all `ℓ` and `|M_ℓ| + d ℓ ≡ n [MOD 2]` for at least `r + ∑ ℓ, d ℓ`
symbols `ℓ`. -/
theorem exists_latinSquare_extends_isSymmetricOff_iff {n r : ℕ}
    (hr : r ≤ n) {d : Fin n → ℕ} (hd : IsDiagonalTail n r d)
    {M : Matrix (Fin r) (Fin r) (Fin n)}
    (hM_symm : (IsExternallySymmetric M)) (hM_latin : IsLatinRectangle M) :
    (∃ N : Matrix (Fin n) (Fin n) (Fin n),
      ExtendsTopLeft hr M N ∧ (IsSymmetricOff r N) ∧
        IsLatinSquare N ∧ (HasDiagonalTail r d N)) ↔
      (∀ ℓ : Fin n, 2 * (r : ℤ) - n + d ℓ ≤ (symbolCount M) ℓ) ∧
        r + ∑ ℓ : Fin n, d ℓ ≤
          (Finset.univ.filter fun ℓ : Fin n ↦
            (2 : ℤ) ∣ (((symbolCount M) ℓ : ℤ) + d ℓ - n)).card := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hr0 : r = 0 := by omega
    subst hr0
    constructor
    · intro _
      exact ⟨fun ℓ ↦ Fin.elim0 ℓ, by simp⟩
    · intro _
      exact ⟨M, (extendsTopLeft_iff hr M M).mpr fun i ↦ Fin.elim0 i,
        (isSymmetricOff_iff 0 M).mpr fun i ↦ Fin.elim0 i,
        isLatinSquare_iff.mpr ⟨fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j⟩,
        (hasDiagonalTail_iff 0 d M).mpr fun ℓ ↦ Fin.elim0 ℓ⟩
  · let ρ : Fin n → ℕ := fun _ ↦ n
    have hρ : IsSymbolBudget n ρ :=
      (isSymbolBudget_iff n ρ).mpr ⟨fun _ ↦ hn, by simp [ρ, sq]⟩
    have hM_rect : (IsEquitableRhoLatinRect n ρ M) :=
      (isEquitableRhoLatinRect_const_iff_isLatinRectangle hn hr M).mpr hM_latin
    have hLHS :
        (∃ N : Matrix (Fin n) (Fin n) (Fin n),
          ExtendsTopLeft hr M N ∧ (IsSymmetricOff r N) ∧
            IsLatinSquare N ∧ (HasDiagonalTail r d N)) ↔
          ∃ N : Matrix (Fin n) (Fin n) (Fin n),
            ExtendsTopLeft hr M N ∧ (IsSymmetricOff r N) ∧
              (IsEquitableRhoLatinSquare ρ N) ∧ (HasDiagonalTail r d N) :=
      exists_congr fun N ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
        and_congr_left fun _ ↦ (isEquitableRhoLatinSquare_const_iff_isLatinSquare hn N).symm
    rw [hLHS, exists_equitableRhoLatinSquare_extends_iff hn hr hρ hd hM_symm hM_rect]
    have hnq : (n : ℚ) / (n : ℚ) = 1 := div_self (by exact_mod_cast (by omega : n ≠ 0))
    have hceil : ∀ ℓ : Fin n, ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ = 1 :=
      fun _ ↦ by dsimp [ρ]; rw [hnq, Int.ceil_one]
    have hfloor : ∀ ℓ : Fin n, ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋ = 1 :=
      fun _ ↦ by dsimp [ρ]; rw [hnq, Int.floor_one]
    have hfree : freeSymbols n ρ = ∅ := by
      rw [freeSymbols_def, Finset.filter_eq_empty_iff]; intro ℓ _; simp [ρ]
    have h4 : (NCond4 n ρ M) := by rw [nCond4_iff]; intro I; simp [hceil, hfree]
    have h5 : (NCond5 n ρ d M) := by
      rw [nCond5_iff]; intro K hK
      rw [hfree, Finset.subset_empty] at hK; subst hK; simp [hceil, etaRow_def]
    have h3 : (NCond3 n ρ d M) := nCond3_of_sum_eq_sq hρ.2 M
    have hcnt_le : ∀ ℓ : Fin n, (symbolCount M) ℓ ≤ r := fun ℓ ↦ by
      rw [← (sum_rowSymbolCount_eq_symbolCount M) ℓ]
      calc
        ∑ i : Fin r, (rowSymbolCount M) i ℓ ≤ ∑ _i : Fin r, 1 := Finset.sum_le_sum fun i _ ↦ by
          have hi := ((isEquitableRhoLatinRect_iff n ρ M).mp hM_rect).2.1 i ℓ
          rw [hceil ℓ] at hi
          exact_mod_cast hi
        _ = r := by simp
    have h0 : (NCond0 ρ d M) := (nCond0_iff ρ d M).mpr fun ℓ ↦ by
      have hd_le : d ℓ ≤ n - r := le_trans
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ℓ))
        ((isDiagonalTail_iff n r d).mp hd)
      have hcnt := hcnt_le ℓ
      dsimp [ρ]; omega
    have h1_iff : (NCond1 n ρ d M) ↔ ∀ ℓ : Fin n, 2 * (r : ℤ) - n + d ℓ ≤ (symbolCount M) ℓ := by
      rw [nCond1_iff]
      refine forall_congr' fun ℓ ↦ ?_
      rw [hfloor ℓ, hceil ℓ]
      have hcnt := hcnt_le ℓ
      dsimp [ρ]; omega
    let S_even : Finset (Fin n) :=
      Finset.univ.filter fun ℓ : Fin n ↦ (2 : ℤ) ∣ (((symbolCount M) ℓ : ℤ) + d ℓ - n)
    have hcompl : (oddSlackSymbols ρ d M) = S_evenᶜ := by
      ext ℓ; rw [Finset.mem_compl, mem_oddSlackSymbols_iff]
      simp only [S_even, Finset.mem_filter, Finset.mem_univ, true_and, not_iff_not, ρ]
      rw [show ((n : ℤ) - (symbolCount M) ℓ - d ℓ) = -(((symbolCount M) ℓ : ℤ) + d ℓ - n) by ring,
        dvd_neg]
    have hcard_even_le : S_even.card ≤ n := by simpa using S_even.card_le_univ
    have hcard_odd :
        (((oddSlackSymbols ρ d M)).card : ℤ) = (n : ℤ) - (S_even.card : ℤ) := by
      rw [hcompl, Finset.card_compl, Fintype.card_fin, Nat.cast_sub hcard_even_le]
    have h2_iff : (NCond2 n ρ d M) ↔ r + ∑ ℓ : Fin n, d ℓ ≤ S_even.card := by
      rw [nCond2_iff, hcard_odd]
      constructor
      · intro h
        have hz : (r : ℤ) + ∑ ℓ : Fin n, (d ℓ : ℤ) ≤ S_even.card := by omega
        exact_mod_cast hz
      · intro h
        have hz : (r : ℤ) + ∑ ℓ : Fin n, (d ℓ : ℤ) ≤ S_even.card := by exact_mod_cast h
        omega
    rw [isEquitablyAdmissible_iff, h1_iff, h2_iff]
    exact ⟨fun h ↦ ⟨h.1.2.1, h.1.2.2.1⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h0, h1, h2, h3⟩, h4, h5⟩⟩

/-- Andersen's theorem with the count lower bound written in difference form
`2 * r - n ≤ |M_ℓ| - d ℓ`. -/
theorem exists_latinSquare_extends_isSymmetricOff_iff_sub {n r : ℕ}
    (hr : r ≤ n) {d : Fin n → ℕ} (hd : IsDiagonalTail n r d)
    {M : Matrix (Fin r) (Fin r) (Fin n)}
    (hM_symm : (IsExternallySymmetric M)) (hM_latin : IsLatinRectangle M) :
    (∃ N : Matrix (Fin n) (Fin n) (Fin n),
      ExtendsTopLeft hr M N ∧ (IsSymmetricOff r N) ∧
        IsLatinSquare N ∧ (HasDiagonalTail r d N)) ↔
      (∀ ℓ : Fin n, 2 * (r : ℤ) - n ≤ ((symbolCount M) ℓ : ℤ) - d ℓ) ∧
        r + ∑ ℓ : Fin n, d ℓ ≤
          (Finset.univ.filter fun ℓ : Fin n ↦
            (2 : ℤ) ∣ (((symbolCount M) ℓ : ℤ) + d ℓ - n)).card := by
  rw [exists_latinSquare_extends_isSymmetricOff_iff hr hd hM_symm hM_latin]
  refine and_congr_left fun _ ↦ forall_congr' fun ℓ ↦ ?_
  omega

/-- Hoffman's theorem: for any `r ≤ n` and completely prescribed diagonal tail `d`
(`∑ ℓ, d ℓ = n - r`), a symmetric `r × r` Latin rectangle `M` over `Fin n` extends in the top-left
`r × r` corner to a symmetric `n × n` Latin square with diagonal tail `d` if and only if
`2 * r - n + d ℓ ≤ |M_ℓ|` and `2 ∣ (|M_ℓ| + d ℓ - n)` for all `ℓ`. -/
theorem exists_symm_latinSquare_extends_iff {n r : ℕ}
    (hr : r ≤ n) {d : Fin n → ℕ} (hd : ∑ ℓ : Fin n, d ℓ = n - r)
    {M : Matrix (Fin r) (Fin r) (Fin n)}
    (hM_symm : M.IsSymm) (hM_latin : IsLatinRectangle M) :
    (∃ N : Matrix (Fin n) (Fin n) (Fin n),
      N.IsSymm ∧ ExtendsTopLeft hr M N ∧
        IsLatinSquare N ∧ (HasDiagonalTail r d N)) ↔
      (∀ ℓ : Fin n, 2 * (r : ℤ) - n + d ℓ ≤ (symbolCount M) ℓ) ∧
        ∀ ℓ : Fin n, (2 : ℤ) ∣ (((symbolCount M) ℓ : ℤ) + d ℓ - n) := by
  have hd' : IsDiagonalTail n r d := (isDiagonalTail_iff n r d).mpr hd.le
  have hLHS :
      (∃ N : Matrix (Fin n) (Fin n) (Fin n),
        N.IsSymm ∧ ExtendsTopLeft hr M N ∧ IsLatinSquare N ∧ (HasDiagonalTail r d N)) ↔
        ∃ N : Matrix (Fin n) (Fin n) (Fin n),
          ExtendsTopLeft hr M N ∧ (IsSymmetricOff r N) ∧
            IsLatinSquare N ∧ (HasDiagonalTail r d N) := by
    refine exists_congr fun N ↦ ⟨fun ⟨hsym, hext, hLS, htail⟩ ↦
        ⟨hext, (isSymmetricOff_iff r N).mpr fun i j _ ↦ hsym.apply j i, hLS, htail⟩,
      fun ⟨hext, hoff, hLS, htail⟩ ↦
        ⟨IsSymm.isSymm_of_extendsTopLeft_isSymmetricOff hM_symm hext hoff, hext, hLS, htail⟩⟩
  rw [hLHS, exists_latinSquare_extends_isSymmetricOff_iff hr hd'
    (IsSymm.isExternallySymmetric hM_symm) hM_latin]
  refine and_congr_right fun _ ↦ ?_
  have hsum : r + ∑ ℓ : Fin n, d ℓ = n := by omega
  rw [hsum]
  let S_even : Finset (Fin n) :=
    Finset.univ.filter fun ℓ : Fin n ↦ (2 : ℤ) ∣ (((symbolCount M) ℓ : ℤ) + d ℓ - n)
  change n ≤ S_even.card ↔ ∀ ℓ : Fin n, (2 : ℤ) ∣ (((symbolCount M) ℓ : ℤ) + d ℓ - n)
  constructor
  · intro hcard ℓ
    by_contra hnot
    have hsub : S_even ⊆ Finset.univ.erase ℓ := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩
      rintro rfl
      exact hnot (Finset.mem_filter.mp hx).2
    have hlt : S_even.card ≤ (Finset.univ.erase ℓ).card := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ ℓ), Finset.card_univ, Fintype.card_fin] at hlt
    have hn_pos : 0 < n := ℓ.pos
    omega
  · intro hforall
    have huniv : S_even = Finset.univ :=
      Finset.filter_eq_self.mpr fun ℓ _ ↦ hforall ℓ
    rw [huniv, Finset.card_univ, Fintype.card_fin]

/-- Cruse's theorem: for any `r ≤ n`, a symmetric `r × r` Latin rectangle `M` over `Fin n`
extends in the top-left `r × r` corner to a symmetric `n × n` Latin square if and only if
`2 * r - n ≤ |M_ℓ|` for all `ℓ` and `2 ∣ (|M_ℓ| - n)` for at least `r` symbols `ℓ`. -/
theorem exists_symm_latinSquare_extends_unprescribed_iff {n r : ℕ}
    (hr : r ≤ n) {M : Matrix (Fin r) (Fin r) (Fin n)}
    (hM_symm : M.IsSymm) (hM_latin : IsLatinRectangle M) :
    (∃ N : Matrix (Fin n) (Fin n) (Fin n),
      N.IsSymm ∧ ExtendsTopLeft hr M N ∧ IsLatinSquare N) ↔
      (∀ ℓ : Fin n, 2 * (r : ℤ) - n ≤ (symbolCount M) ℓ) ∧
        r ≤ (Finset.univ.filter fun ℓ : Fin n ↦
          (2 : ℤ) ∣ (((symbolCount M) ℓ : ℤ) - n)).card := by
  have hd0 : IsDiagonalTail n r (0 : Fin n → ℕ) := (isDiagonalTail_iff n r 0).mpr (by simp)
  have hLHS :
      (∃ N : Matrix (Fin n) (Fin n) (Fin n),
        N.IsSymm ∧ ExtendsTopLeft hr M N ∧ IsLatinSquare N) ↔
        ∃ N : Matrix (Fin n) (Fin n) (Fin n),
          ExtendsTopLeft hr M N ∧ (IsSymmetricOff r N) ∧
            IsLatinSquare N ∧ (HasDiagonalTail r (0 : Fin n → ℕ) N) := by
    refine exists_congr fun N ↦ ⟨fun ⟨hsym, hext, hLS⟩ ↦
        ⟨hext, (isSymmetricOff_iff r N).mpr fun i j _ ↦ hsym.apply j i, hLS,
          (hasDiagonalTail_iff r 0 N).mpr fun _ ↦ Nat.zero_le _⟩,
      fun ⟨hext, hoff, hLS, _⟩ ↦
        ⟨IsSymm.isSymm_of_extendsTopLeft_isSymmetricOff hM_symm hext hoff, hext, hLS⟩⟩
  rw [hLHS, exists_latinSquare_extends_isSymmetricOff_iff hr hd0
    (IsSymm.isExternallySymmetric hM_symm) hM_latin]
  simp only [Pi.zero_apply, Nat.cast_zero, add_zero, Finset.sum_const_zero]

end ClassicalLatinSquare

/-! ### 3. Equitable Diagonal-Tail, Forced-Symbol, and $\boldsymbol{\rho}$-Latin Specializations -/

section EquitableCorollaries

/-- When `r ≤ n`, `∑ ℓ, ρ ℓ = n ^ 2`, and `∑ ℓ, d ℓ = n - r`, conditions `NCond2` and `NCond3`
jointly simplify to `2 ∣ (ρ ℓ - |M_ℓ| - d ℓ)` for all `ℓ`. -/
theorem nCond2_and_nCond3_iff_even_of_sum_eq {n r k : ℕ}
    (hr : r ≤ n) {ρ d : Fin k → ℕ}
    (hρ : ∑ ℓ : Fin k, ρ ℓ = n ^ 2) (hd : ∑ ℓ : Fin k, d ℓ = n - r)
    (M : Matrix (Fin r) (Fin r) (Fin k)) :
    ((NCond2 n ρ d M) ∧ (NCond3 n ρ d M)) ↔
      ∀ ℓ : Fin k, (2 : ℤ) ∣ ((ρ ℓ : ℤ) - (symbolCount M) ℓ - d ℓ) := by
  have h3 : (NCond3 n ρ d M) := nCond3_of_sum_eq_sq hρ M
  have hdZ : (n : ℤ) - r - ∑ ℓ : Fin k, (d ℓ : ℤ) = 0 := by
    have hsum : ∑ ℓ : Fin k, (d ℓ : ℤ) = ((n - r : ℕ) : ℤ) := by exact_mod_cast hd
    rw [hsum, Nat.cast_sub hr]; omega
  rw [nCond2_iff, hdZ]
  simp only [and_iff_left h3, Nat.cast_nonpos, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem, mem_oddSlackSymbols_iff, not_not]

/-- Extension characterization for a completely prescribed diagonal tail (`∑ ℓ, d ℓ = n - r`),
replacing `NCond2` and `NCond3` by evenness of `ρ ℓ - |M_ℓ| - d ℓ` for every symbol `ℓ`. -/
theorem exists_equitableRhoLatinSquare_extends_fullTail_iff {n r k : ℕ}
    (hn : 1 ≤ n) (hr : r ≤ n) {ρ d : Fin k → ℕ}
    (hρ : IsSymbolBudget n ρ) (hd : ∑ ℓ : Fin k, d ℓ = n - r)
    {M : Matrix (Fin r) (Fin r) (Fin k)}
    (hM_symm : (IsExternallySymmetric M)) (hM_rect : (IsEquitableRhoLatinRect n ρ M)) :
    (∃ N : Matrix (Fin n) (Fin n) (Fin k),
      ExtendsTopLeft hr M N ∧ (IsSymmetricOff r N) ∧
        (IsEquitableRhoLatinSquare ρ N) ∧ (HasDiagonalTail r d N)) ↔
      (NCond0 ρ d M) ∧ (NCond1 n ρ d M) ∧
        (∀ ℓ : Fin k, (2 : ℤ) ∣ ((ρ ℓ : ℤ) - (symbolCount M) ℓ - d ℓ)) ∧
        (NCond4 n ρ M) ∧ (NCond5 n ρ d M) := by
  have hd' : IsDiagonalTail n r d := (isDiagonalTail_iff n r d).mpr hd.le
  rw [exists_equitableRhoLatinSquare_extends_iff hn hr hρ hd' hM_symm hM_rect,
    isEquitablyAdmissible_iff]
  have h23 := nCond2_and_nCond3_iff_even_of_sum_eq hr hρ.2 hd M
  constructor
  · rintro ⟨⟨h0, h1, h2, h3⟩, h4, h5⟩
    exact ⟨h0, h1, h23.mp ⟨h2, h3⟩, h4, h5⟩
  · rintro ⟨h0, h1, hev, h4, h5⟩
    obtain ⟨h2, h3⟩ := h23.mpr hev
    exact ⟨⟨h0, h1, h2, h3⟩, h4, h5⟩

/-- Unprescribed diagonal tail (`d = 0`): characterization of when an externally symmetric
`r × r` equitable `ρ`-Latin rectangle `M` (`1 ≤ n`, `r ≤ n`, `IsSymbolBudget n ρ`) extends to an
`n × n` equitable `ρ`-Latin square symmetric off `M`. -/
theorem exists_equitableRhoLatinSquare_extends_unprescribed_iff {n r k : ℕ}
    (hn : 1 ≤ n) (hr : r ≤ n) {ρ : Fin k → ℕ} (hρ : IsSymbolBudget n ρ)
    {M : Matrix (Fin r) (Fin r) (Fin k)}
    (hM_symm : (IsExternallySymmetric M)) (hM_rect : (IsEquitableRhoLatinRect n ρ M)) :
    (∃ N : Matrix (Fin n) (Fin n) (Fin k),
      ExtendsTopLeft hr M N ∧ (IsSymmetricOff r N) ∧ (IsEquitableRhoLatinSquare ρ N)) ↔
      (∀ ℓ : Fin k,
        ((n : ℤ) - r) * ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋ ≤ (ρ ℓ : ℤ) - (symbolCount M) ℓ ∧
          (ρ ℓ : ℤ) - (symbolCount M) ℓ ≤ 2 * ((n : ℤ) - r) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉) ∧
      (∀ I : Finset (Fin r),
        (I.card : ℤ) * (∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - n) ≤
          ∑ ℓ : Fin k, min ((n : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ρ ℓ) ((etaSym n ρ M) I ℓ)) ∧
      (∀ K ⊆ freeSymbols n ρ,
        ∑ ℓ ∈ K,
            max ((r : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ⌊((ρ ℓ : ℚ) + (symbolCount M) ℓ) / 2⌋)
              (max ((r : ℤ) * (⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋) +
                  (n : ℤ) * ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋ - ρ ℓ) 0) ≤
          ∑ i : Fin r, min (∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - n) ((etaRow n ρ M) K i)) ∧
      0 ≤ (n : ℤ) - r - (((oddSlackSymbols ρ 0 M)).card : ℤ) ∧
      Even ((n : ℤ) - r - (((oddSlackSymbols ρ 0 M)).card : ℤ)) := by
  have hd0 : IsDiagonalTail n r (0 : Fin k → ℕ) := (isDiagonalTail_iff n r 0).mpr (by simp)
  have hLHS :
      (∃ N : Matrix (Fin n) (Fin n) (Fin k),
        ExtendsTopLeft hr M N ∧ (IsSymmetricOff r N) ∧ (IsEquitableRhoLatinSquare ρ N)) ↔
        ∃ N : Matrix (Fin n) (Fin n) (Fin k),
          ExtendsTopLeft hr M N ∧ (IsSymmetricOff r N) ∧
            (IsEquitableRhoLatinSquare ρ N) ∧ (HasDiagonalTail r (0 : Fin k → ℕ) N) := by
    refine exists_congr fun N ↦ ⟨fun ⟨hext, hoff, hsq⟩ ↦
        ⟨hext, hoff, hsq, (hasDiagonalTail_iff r 0 N).mpr fun _ ↦ Nat.zero_le _⟩,
      fun ⟨hext, hoff, hsq, _⟩ ↦ ⟨hext, hoff, hsq⟩⟩
  rw [hLHS, exists_equitableRhoLatinSquare_extends_iff hn hr hρ hd0 hM_symm hM_rect]
  have h0 : (NCond0 ρ 0 M) := (nCond0_iff ρ 0 M).mpr fun ℓ ↦ by
    simpa only [Pi.zero_apply, add_zero] using ((isEquitableRhoLatinRect_iff n ρ M).mp hM_rect).1 ℓ
  have hsum_free : ∀ I : Finset (Fin r),
      ∑ ℓ ∈ freeSymbols n ρ,
          min ((n : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ρ ℓ) ((etaSym n ρ M) I ℓ) =
        ∑ ℓ : Fin k,
          min ((n : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ρ ℓ) ((etaSym n ρ M) I ℓ) := fun I ↦ by
    rw [← Finset.sum_add_sum_compl (freeSymbols n ρ)]
    have hzero :
        ∑ ℓ ∈ (freeSymbols n ρ)ᶜ,
          min ((n : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ρ ℓ) ((etaSym n ρ M) I ℓ) = 0 := by
      refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
      have hdvd : n ∣ ρ ℓ := by
        simpa only [Finset.mem_compl, mem_freeSymbols_iff, not_not] using hℓ
      have hceil_eq : (n : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ρ ℓ = 0 := by
        linarith [mul_ceil_div_eq_of_dvd hn hdvd]
      have heta : (etaSym n ρ M) I ℓ = 0 := by rw [etaSym_def]; simp [hdvd]
      rw [hceil_eq, heta]; simp
    rw [hzero, add_zero]
  have h4_iff :
      (NCond4 n ρ M) ↔
        ∀ I : Finset (Fin r),
          (I.card : ℤ) * (∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - n) ≤
            ∑ ℓ : Fin k, min ((n : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ρ ℓ) ((etaSym n ρ M) I ℓ) := by
    rw [nCond4_iff]
    refine forall_congr' fun I ↦ ?_
    rw [hsum_free I]
  have h5_iff :
      (NCond5 n ρ 0 M) ↔
        ∀ K ⊆ freeSymbols n ρ,
          ∑ ℓ ∈ K,
              max ((r : ℤ) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ⌊((ρ ℓ : ℚ) + (symbolCount M) ℓ) / 2⌋)
                (max ((r : ℤ) * (⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋) +
                    (n : ℤ) * ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋ - ρ ℓ) 0) ≤
            ∑ i : Fin r, min (∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ - n) ((etaRow n ρ M) K i) := by
    rw [nCond5_iff]
    simp only [Pi.zero_apply, Nat.cast_zero, sub_zero]
  have h1_iff :
      (NCond1 n ρ 0 M) ↔
        ∀ ℓ : Fin k,
          ((n : ℤ) - r) * ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋ ≤ (ρ ℓ : ℤ) - (symbolCount M) ℓ ∧
            (ρ ℓ : ℤ) - (symbolCount M) ℓ ≤ 2 * ((n : ℤ) - r) * ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ := by
    rw [nCond1_iff]
    simp only [Pi.zero_apply, Nat.cast_zero, sub_zero]
  have h23_iff :
      ((NCond2 n ρ 0 M) ∧ (NCond3 n ρ 0 M)) ↔
        0 ≤ (n : ℤ) - r - (((oddSlackSymbols ρ 0 M)).card : ℤ) ∧
          Even ((n : ℤ) - r - (((oddSlackSymbols ρ 0 M)).card : ℤ)) := by
    rw [nCond2_and_nCond3_iff]
    simp only [Pi.zero_apply, Nat.cast_zero, Finset.sum_const_zero, sub_zero]
  rw [isEquitablyAdmissible_iff, h1_iff, h4_iff, h5_iff]
  constructor
  · rintro ⟨⟨-, h1, h2, h3⟩, h4, h5⟩
    have h23 := h23_iff.mp ⟨h2, h3⟩
    exact ⟨h1, h4, h5, h23.1, h23.2⟩
  · rintro ⟨h1, h4, h5, h23₁, h23₂⟩
    obtain ⟨h2, h3⟩ := h23_iff.mpr ⟨h23₁, h23₂⟩
    exact ⟨⟨h0, h1, h2, h3⟩, h4, h5⟩

/-- Forced-symbol specialization (`∀ ℓ, n ∣ ρ ℓ`): when every symbol is forced, `NCond4` and
`NCond5` hold automatically and extension reduces to admissibility with `⌊ρ ℓ / n⌋ = ⌈ρ ℓ / n⌉ =
ρ ℓ / n`. -/
theorem exists_equitableRhoLatinSquare_extends_of_dvd_iff {n r k : ℕ}
    (hn : 1 ≤ n) (hr : r ≤ n) {ρ d : Fin k → ℕ}
    (hρ : IsSymbolBudget n ρ) (hd : IsDiagonalTail n r d)
    (hdvd : ∀ ℓ : Fin k, n ∣ ρ ℓ)
    {M : Matrix (Fin r) (Fin r) (Fin k)}
    (hM_symm : (IsExternallySymmetric M)) (hM_rect : (IsEquitableRhoLatinRect n ρ M)) :
    (∃ N : Matrix (Fin n) (Fin n) (Fin k),
      ExtendsTopLeft hr M N ∧ (IsSymmetricOff r N) ∧
        (IsEquitableRhoLatinSquare ρ N) ∧ (HasDiagonalTail r d N)) ↔
      (0 ≤ (n : ℤ) - r - (∑ ℓ : Fin k, (d ℓ : ℤ)) - (((oddSlackSymbols ρ d M)).card : ℤ) ∧
        Even ((n : ℤ) - r - (∑ ℓ : Fin k, (d ℓ : ℤ)) - (((oddSlackSymbols ρ d M)).card : ℤ))) ∧
      (∀ ℓ : Fin k, (symbolCount M) ℓ + d ℓ ≤ ρ ℓ) ∧
      ∀ ℓ : Fin k,
        ((n : ℤ) - r) * ((ρ ℓ / n : ℕ) : ℤ) ≤ (ρ ℓ : ℤ) - (symbolCount M) ℓ ∧
          (ρ ℓ : ℤ) - (symbolCount M) ℓ ≤ 2 * ((n : ℤ) - r) * ((ρ ℓ / n : ℕ) : ℤ) - d ℓ := by
  rw [exists_equitableRhoLatinSquare_extends_iff hn hr hρ hd hM_symm hM_rect]
  have hn0 : (n : ℤ) ≠ 0 := by omega
  have hfloor : ∀ ℓ : Fin k, ⌊(ρ ℓ : ℚ) / (n : ℚ)⌋ = ((ρ ℓ / n : ℕ) : ℤ) := fun ℓ ↦ by
    have hmul : (n : ℤ) * ((ρ ℓ / n : ℕ) : ℤ) = (ρ ℓ : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' (hdvd ℓ)
    exact mul_left_cancel₀ hn0 ((mul_floor_div_eq_of_dvd (hdvd ℓ)).trans hmul.symm)
  have hceil : ∀ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ = ((ρ ℓ / n : ℕ) : ℤ) := fun ℓ ↦
    ((dvd_iff_ceil_div_eq_floor_div hn).mp (hdvd ℓ)).trans (hfloor ℓ)
  have hsum_ceil : ∑ ℓ : Fin k, ⌈(ρ ℓ : ℚ) / (n : ℚ)⌉ = (n : ℤ) := by
    apply mul_left_cancel₀ hn0
    rw [Finset.mul_sum]
    simp_rw [mul_ceil_div_eq_of_dvd hn (hdvd _)]
    exact_mod_cast hρ.2.trans (sq n)
  have hfree : freeSymbols n ρ = ∅ := by
    rw [freeSymbols_def, Finset.filter_eq_empty_iff]; intro ℓ _; simp [hdvd ℓ]
  have h4 : (NCond4 n ρ M) := by rw [nCond4_iff]; intro I; simp [hsum_ceil, hfree]
  have h5 : (NCond5 n ρ d M) := by
    rw [nCond5_iff]; intro K hK
    rw [hfree, Finset.subset_empty] at hK; subst hK; simp [hsum_ceil, etaRow_def]
  have h1_iff :
      (NCond1 n ρ d M) ↔
        ∀ ℓ : Fin k,
          ((n : ℤ) - r) * ((ρ ℓ / n : ℕ) : ℤ) ≤ (ρ ℓ : ℤ) - (symbolCount M) ℓ ∧
            (ρ ℓ : ℤ) - (symbolCount M) ℓ ≤ 2 * ((n : ℤ) - r) * ((ρ ℓ / n : ℕ) : ℤ) - d ℓ := by
    rw [nCond1_iff]
    refine forall_congr' fun ℓ ↦ ?_
    rw [hfloor ℓ, hceil ℓ]
  rw [isEquitablyAdmissible_iff, nCond0_iff, h1_iff, nCond2_and_nCond3_iff]
  constructor
  · rintro ⟨⟨h0, h1, h23⟩, -, -⟩
    exact ⟨h23, h0, h1⟩
  · rintro ⟨h23, h0, h1⟩
    exact ⟨⟨h0, h1, h23⟩, h4, h5⟩

/-- Bahmanian–Hilton specialization: a symmetric `r × r` `ρ`-Latin rectangle `M` (`1 ≤ n`,
`r ≤ n`, `IsSymbolBudget n ρ`, `IsDiagonalTail n r d`) extends in the top-left `r × r` corner to
a symmetric `n × n` `ρ`-Latin square with diagonal tail `d` if and only if `M` is equitably
`(ρ, d)`-admissible and satisfies `NCond4` and `NCond5`. -/
theorem exists_symm_rhoLatinSquare_extends_iff {n r k : ℕ}
    (hn : 1 ≤ n) (hr : r ≤ n) {ρ d : Fin k → ℕ}
    (hρ : IsSymbolBudget n ρ) (hd : IsDiagonalTail n r d)
    {M : Matrix (Fin r) (Fin r) (Fin k)}
    (hM_symm : M.IsSymm) (hM_rect : (IsRhoLatinRect n ρ M)) :
    (∃ N : Matrix (Fin n) (Fin n) (Fin k),
      N.IsSymm ∧ ExtendsTopLeft hr M N ∧
        (IsRhoLatinSquare ρ N) ∧ (HasDiagonalTail r d N)) ↔
      (IsEquitablyAdmissible n ρ d M) ∧ (NCond4 n ρ M) ∧ (NCond5 n ρ d M) := by
  have hρ_le : ∀ ℓ : Fin k, ρ ℓ ≤ n := ((isRhoLatinRect_iff n ρ M).mp hM_rect).1
  have hM_eq : (IsEquitableRhoLatinRect n ρ M) := ((isRhoLatinRect_iff n ρ M).mp hM_rect).2
  refine Iff.trans ?_
    (exists_symm_equitableRhoLatinSquare_extends_iff hn hr hρ hd hM_symm hM_eq)
  refine exists_congr fun N ↦ ?_
  simp only [isRhoLatinSquare_iff, hρ_le]
  exact ⟨fun ⟨hs, he, ⟨_, hsq⟩, ht⟩ ↦ ⟨hs, he, hsq, ht⟩,
    fun ⟨hs, he, hsq, ht⟩ ↦ ⟨hs, he, ⟨fun _ ↦ trivial, hsq⟩, ht⟩⟩

end EquitableCorollaries

end Papers.arxiv_2606_28634
