module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bachner, "Linear sofic
   representations of amenable algebras", arXiv:2602.05039 (v3),
   https://arxiv.org/abs/2602.05039. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Group.Subgroup.RatLocalizedSubgroup
public import PaperLib.GroupTheory.MarkedGroup.Orderable
public import PaperLib.GroupTheory.Sofic.Permanence
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Papers.arxiv_2602_05039.AmenableExamples
public import Papers.arxiv_2602_05039.Defs
public import TauCeti.GroupTheory.Amenable.Basic
public import TauCeti.GroupTheory.Amenable.DiscreteFoelner

import PaperLib.LinearAlgebra.GeneralLinearGroup.Malcev
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.GroupTheory.Amenable.Abelian
import TauCeti.GroupTheory.Amenable.Extension

/-!
# Abels' Group, Generators, Solvability, and Amenability

This module formalizes the foundational definitions and Section 1–4 properties of Abels' group
`AbelsGroup p` (`[Fact p.Prime]`) needed in Subsection 6.1 of Benjamin Bachner,
*Linear sofic representations of amenable algebras* (`arXiv:2602.05039v3`), under standard Lean
axioms: using canonical `Rat.subringInvPrime p = ℤ[1/p]`, the upper-triangular matrix group
`AbelsGroup p` and diagonal homomorphism `abelsDiagHom`, explicit five-generator finite generation
(`Group.FG`) and algebra generators `abelsGenFinset`, solvability (`Group.IsSolvable`), amenability
and amenability of `MonoidAlgebra K (AbelsGroup p)`, and soficity of the central quotient
`AbelsGroup p ⧸ Subgroup.zpowers (abelsCenterOne p)`.

## Main declarations

- `Papers.«arxiv-2602.05039».AbelsGroup`, `Papers.«arxiv-2602.05039».abelsExp₁`,
  `Papers.«arxiv-2602.05039».abelsExp₂`, `Papers.«arxiv-2602.05039».abelsDiagHom`
- `Papers.«arxiv-2602.05039».abelsDiag`, `Papers.«arxiv-2602.05039».abelsUnip`,
  `Papers.«arxiv-2602.05039».abelsCenterOne`, `Papers.«arxiv-2602.05039».abelsCenterInvP`,
  `Papers.«arxiv-2602.05039».closure_abelsFiveGens_eq_top`,
  `Papers.«arxiv-2602.05039».instFGAbelsGroup`, `Papers.«arxiv-2602.05039».abelsGenFinset`,
  `Papers.«arxiv-2602.05039».adjoin_abelsGenFinset_eq_top`
- `Papers.«arxiv-2602.05039».instIsSolvableAbelsGroup`,
  `Papers.«arxiv-2602.05039».amenable_abelsGroup`,
  `Papers.«arxiv-2602.05039».hasFoelnerSets_abelsGroup`,
  `Papers.«arxiv-2602.05039».isAmenableAlgebra_monoidAlgebra_abelsGroup`,
  `Papers.«arxiv-2602.05039».isSofic_quotient_abelsCenterOne`

## Source correspondence

Anchored to
`Linear_sofic_representations_of_amenable_algebras_12.tex`
(Subsection 6.1 `\label{subsec:abels}`, lines 882–908).
-/

public section

namespace Papers.arxiv_2602_05039

/-! ### 1. Membership Helpers for `Rat.subringInvPrime p = ℤ[1/p]` -/

section SubringInvPrime

/-- `(p : ℚ)⁻¹` lies in `Rat.subringInvPrime p`. -/
theorem inv_mem_subringInvPrime (p : ℕ) [Fact p.Prime] :
    (p : ℚ)⁻¹ ∈ Rat.subringInvPrime p := by
  simpa [Rat.mem_subringInvPrimes, Rat.mem_addSubgroupInvPrimes] using
    Rat.inv_natCast_pow_mem_addSubgroupInvPrime (Fact.out : p.Prime) 1

/-- Every natural number lies in `Rat.subringInvPrime p`. -/
theorem natCast_mem_subringInvPrime (p : ℕ) (n : ℕ) :
    (n : ℚ) ∈ Rat.subringInvPrime p :=
  natCast_mem (Rat.subringInvPrime p) n

/-- Every integer lies in `Rat.subringInvPrime p`. -/
theorem intCast_mem_subringInvPrime (p : ℕ) (a : ℤ) :
    (a : ℚ) ∈ Rat.subringInvPrime p :=
  Rat.intCast_mem_addSubgroupInvPrimes {p} a

private lemma zpow_p_mem_subringInvPrime (p : ℕ) [Fact p.Prime] (m : ℤ) :
    (p : ℚ) ^ m ∈ Rat.subringInvPrime p := by
  cases m with
  | ofNat k =>
    simpa [zpow_natCast] using
      (Rat.subringInvPrime p).pow_mem (natCast_mem_subringInvPrime p p) k
  | negSucc k =>
    rw [zpow_negSucc, ← inv_pow]
    exact (Rat.subringInvPrime p).pow_mem (inv_mem_subringInvPrime p) (k + 1)

private lemma mem_subringInvPrime_iff (p : ℕ) [Fact p.Prime] {r : ℚ} :
    r ∈ Rat.subringInvPrime p ↔ ∃ (a : ℤ) (k : ℕ), r = (a : ℚ) * ((p : ℚ)⁻¹) ^ k := by
  have h := Rat.mem_addSubgroupInvPrime_iff_exists_div_pow (Fact.out : p.Prime) (q := r)
  simp only [Rat.mem_addSubgroupInvPrimes, ← Rat.mem_subringInvPrimes, div_eq_mul_inv,
    ← inv_pow] at h
  exact h

private lemma inv_p_ne_intCast (p : ℕ) [Fact p.Prime] (k : ℤ) : (p : ℚ)⁻¹ ≠ (k : ℚ) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  intro heq
  have hint : (p : ℤ) * k = 1 := by
    exact_mod_cast (show (p : ℚ) * (k : ℚ) = 1 by rw [← heq, mul_inv_cancel₀ hp_pos.ne'])
  rcases le_or_gt k 0 with hk0 | hk1
  · have hnp : (p : ℤ) * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hk0
    omega
  · have hp_ge2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).two_le
    nlinarith

end SubringInvPrime

/-! ### 2. Abels' Group `AbelsGroup p ≤ GL (Fin 4) ℚ` and Diagonal Exponents -/

section AbelsGroupDef

private lemma upperTri4_mul_apply_of_lt {A B : Matrix (Fin 4) (Fin 4) ℚ}
    (hA : ∀ i j : Fin 4, j < i → A i j = 0) (hB : ∀ i j : Fin 4, j < i → B i j = 0)
    {i j : Fin 4} (hij : j < i) : (A * B) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rcases lt_or_ge k i with hki | hik
  · rw [hA i k hki, zero_mul]
  · rw [hB k j (hij.trans_le hik), mul_zero]

private lemma upperTri4_mul_diag {A B : Matrix (Fin 4) (Fin 4) ℚ}
    (hA : ∀ i j : Fin 4, j < i → A i j = 0) (hB : ∀ i j : Fin 4, j < i → B i j = 0)
    (i : Fin 4) : (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [hA i k hlt, zero_mul]
    · rw [hB k i hgt, mul_zero]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

private lemma upperTri4_inv_props {M : GL (Fin 4) ℚ}
    (hlow : ∀ i j : Fin 4, j < i → M.1 i j = 0) :
    (∀ i : Fin 4, M.1 i i ≠ 0) ∧ (∀ i : Fin 4, (M⁻¹).1 i i = (M.1 i i)⁻¹) ∧
    (∀ i j : Fin 4, j < i → (M⁻¹).1 i j = 0) := by
  let N : Matrix (Fin 4) (Fin 4) ℚ := (M⁻¹).1
  have hNM : N * M.1 = 1 := by change (M⁻¹ * M).1 = 1; rw [inv_mul_cancel, Units.val_one]
  have entry (r c : Fin 4) :
      N r 0 * M.1 0 c + N r 1 * M.1 1 c + N r 2 * M.1 2 c + N r 3 * M.1 3 c =
        (1 : Matrix (Fin 4) (Fin 4) ℚ) r c := by
    have h := congrFun (congrFun hNM r) c; rwa [Matrix.mul_apply, Fin.sum_univ_four] at h
  have hM10 := hlow 1 0 (by decide); have hM20 := hlow 2 0 (by decide)
  have hM30 := hlow 3 0 (by decide); have hM21 := hlow 2 1 (by decide)
  have hM31 := hlow 3 1 (by decide); have hM32 := hlow 3 2 (by decide)
  have h00 : N 0 0 * M.1 0 0 = 1 := by simpa [hM10, hM20, hM30] using entry 0 0
  have hM00_ne := right_ne_zero_of_mul_eq_one h00; have hN00 := eq_inv_of_mul_eq_one_left h00
  have hN10 := (mul_eq_zero.mp (by simpa [hM10, hM20, hM30] using entry 1 0)).resolve_right hM00_ne
  have hN20 := (mul_eq_zero.mp (by simpa [hM10, hM20, hM30] using entry 2 0)).resolve_right hM00_ne
  have hN30 := (mul_eq_zero.mp (by simpa [hM10, hM20, hM30] using entry 3 0)).resolve_right hM00_ne
  have h11 : N 1 1 * M.1 1 1 = 1 := by simpa [hN10, hM21, hM31] using entry 1 1
  have hM11_ne := right_ne_zero_of_mul_eq_one h11; have hN11 := eq_inv_of_mul_eq_one_left h11
  have hN21 := (mul_eq_zero.mp (by simpa [hN20, hM21, hM31] using entry 2 1)).resolve_right hM11_ne
  have hN31 := (mul_eq_zero.mp (by simpa [hN30, hM21, hM31] using entry 3 1)).resolve_right hM11_ne
  have h22 : N 2 2 * M.1 2 2 = 1 := by simpa [hN20, hN21, hM32] using entry 2 2
  have hM22_ne := right_ne_zero_of_mul_eq_one h22; have hN22 := eq_inv_of_mul_eq_one_left h22
  have hN32 := (mul_eq_zero.mp (by simpa [hN30, hN31, hM32] using entry 3 2)).resolve_right hM22_ne
  have h33 : N 3 3 * M.1 3 3 = 1 := by simpa [hN30, hN31, hN32] using entry 3 3
  have hM33_ne := right_ne_zero_of_mul_eq_one h33; have hN33 := eq_inv_of_mul_eq_one_left h33
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> assumption
  · fin_cases i <;> assumption
  · fin_cases i <;> fin_cases j <;> simp at hij <;> assumption

private lemma mem_subringInvPrime_of_linear {p : ℕ} {d x s : ℚ} (hd : d ≠ 0)
    (hd_inv : d⁻¹ ∈ Rat.subringInvPrime p) (hs : s ∈ Rat.subringInvPrime p)
    (heq : d * x + s = 0) : x ∈ Rat.subringInvPrime p := by
  have hx : x = -d⁻¹ * s := by field_simp [hd]; linarith
  exact hx ▸ (Rat.subringInvPrime p).mul_mem ((Rat.subringInvPrime p).neg_mem hd_inv) hs

private lemma upperTri4_inv_mem_subringInvPrime (p : ℕ) {M : GL (Fin 4) ℚ}
    (hlow : ∀ i j : Fin 4, j < i → M.1 i j = 0)
    (hdiag_inv : ∀ i : Fin 4, (M.1 i i)⁻¹ ∈ Rat.subringInvPrime p)
    (hup : ∀ i j : Fin 4, i < j → M.1 i j ∈ Rat.subringInvPrime p) :
    ∀ i j : Fin 4, i < j → (M⁻¹).1 i j ∈ Rat.subringInvPrime p := by
  obtain ⟨hMne, hNdiag, hNlow⟩ := upperTri4_inv_props hlow
  have hMN : M.1 * (M⁻¹).1 = 1 := by change (M * M⁻¹).1 = 1; rw [mul_inv_cancel, Units.val_one]
  have row (r c : Fin 4) (hrc : r < c) :
      M.1 r 0 * (M⁻¹).1 0 c + M.1 r 1 * (M⁻¹).1 1 c +
        M.1 r 2 * (M⁻¹).1 2 c + M.1 r 3 * (M⁻¹).1 3 c = 0 := by
    have h := congrFun (congrFun hMN r) c
    rwa [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply_ne hrc.ne] at h
  have hNd (i : Fin 4) : (M⁻¹).1 i i ∈ Rat.subringInvPrime p := hNdiag i ▸ hdiag_inv i
  have hN23 : (M⁻¹).1 2 3 ∈ Rat.subringInvPrime p := mem_subringInvPrime_of_linear
    (hMne 2) (hdiag_inv 2) ((Rat.subringInvPrime p).mul_mem (hup 2 3 (by decide)) (hNd 3))
    (by linear_combination row 2 3 (by decide) - hlow 2 0 (by decide) * (M⁻¹).1 0 3 -
          hlow 2 1 (by decide) * (M⁻¹).1 1 3)
  have hN12 : (M⁻¹).1 1 2 ∈ Rat.subringInvPrime p := mem_subringInvPrime_of_linear
    (hMne 1) (hdiag_inv 1) ((Rat.subringInvPrime p).mul_mem (hup 1 2 (by decide)) (hNd 2))
    (by linear_combination row 1 2 (by decide) - hlow 1 0 (by decide) * (M⁻¹).1 0 2 -
          M.1 1 3 * hNlow 3 2 (by decide))
  have hN13 : (M⁻¹).1 1 3 ∈ Rat.subringInvPrime p := mem_subringInvPrime_of_linear
    (hMne 1) (hdiag_inv 1)
    ((Rat.subringInvPrime p).add_mem
      ((Rat.subringInvPrime p).mul_mem (hup 1 2 (by decide)) hN23)
      ((Rat.subringInvPrime p).mul_mem (hup 1 3 (by decide)) (hNd 3)))
    (by linear_combination row 1 3 (by decide) - hlow 1 0 (by decide) * (M⁻¹).1 0 3)
  have hN01 : (M⁻¹).1 0 1 ∈ Rat.subringInvPrime p := mem_subringInvPrime_of_linear
    (hMne 0) (hdiag_inv 0) ((Rat.subringInvPrime p).mul_mem (hup 0 1 (by decide)) (hNd 1))
    (by linear_combination row 0 1 (by decide) - M.1 0 2 * hNlow 2 1 (by decide) -
          M.1 0 3 * hNlow 3 1 (by decide))
  have hN02 : (M⁻¹).1 0 2 ∈ Rat.subringInvPrime p := mem_subringInvPrime_of_linear
    (hMne 0) (hdiag_inv 0)
    ((Rat.subringInvPrime p).add_mem
      ((Rat.subringInvPrime p).mul_mem (hup 0 1 (by decide)) hN12)
      ((Rat.subringInvPrime p).mul_mem (hup 0 2 (by decide)) (hNd 2)))
    (by linear_combination row 0 2 (by decide) - M.1 0 3 * hNlow 3 2 (by decide))
  have hN03 : (M⁻¹).1 0 3 ∈ Rat.subringInvPrime p := mem_subringInvPrime_of_linear
    (hMne 0) (hdiag_inv 0)
    ((Rat.subringInvPrime p).add_mem
      ((Rat.subringInvPrime p).add_mem
        ((Rat.subringInvPrime p).mul_mem (hup 0 1 (by decide)) hN13)
        ((Rat.subringInvPrime p).mul_mem (hup 0 2 (by decide)) hN23))
      ((Rat.subringInvPrime p).mul_mem (hup 0 3 (by decide)) (hNd 3)))
    (by linear_combination row 0 3 (by decide))
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact absurd hij (by decide) | exact hN01 | exact hN02 | exact hN03 |
      exact hN12 | exact hN13 | exact hN23

private lemma zpow_mul_zpow_of_ne_zero {p : ℕ} {a b : ℤ}
    (ha : (p : ℚ) ^ a ≠ 0) (hb : (p : ℚ) ^ b ≠ 0) :
    (p : ℚ) ^ a * (p : ℚ) ^ b = (p : ℚ) ^ (a + b) := by
  rcases eq_or_ne (p : ℚ) 0 with hp0 | hp0
  · have ha0 : a = 0 := by by_contra h; exact ha (by rw [hp0, zero_zpow a h])
    have hb0 : b = 0 := by by_contra h; exact hb (by rw [hp0, zero_zpow b h])
    simp [ha0, hb0]
  · exact (zpow_add₀ hp0 a b).symm

/-- **Abels' Group `A_p`** as a subgroup of `GL (Fin 4) ℚ`: upper-triangular `4 × 4` invertible
rational matrices with diagonal `(1, p^m, p^n, 1)` (`m, n ∈ ℤ`) and strictly upper-triangular
entries in `Rat.subringInvPrime p = ℤ[1/p]`. -/
def AbelsGroup (p : ℕ) [Fact p.Prime] : Subgroup (GL (Fin 4) ℚ) where
  carrier := {M : GL (Fin 4) ℚ |
    M.1 0 0 = 1 ∧ M.1 3 3 = 1 ∧ (∃ m : ℤ, M.1 1 1 = (p : ℚ) ^ m) ∧
    (∃ n : ℤ, M.1 2 2 = (p : ℚ) ^ n) ∧ (∀ i j : Fin 4, j < i → M.1 i j = 0) ∧
    (∀ i j : Fin 4, i < j → M.1 i j ∈ Rat.subringInvPrime p)}
  one_mem' := ⟨rfl, rfl, ⟨0, by simp⟩, ⟨0, by simp⟩,
    fun _ _ hij ↦ Matrix.one_apply_ne hij.ne',
    fun _ _ hij ↦ by
      rw [Units.val_one, Matrix.one_apply_ne hij.ne]; exact (Rat.subringInvPrime p).zero_mem⟩
  mul_mem' := by
    rintro A B ⟨hA0, hA3, ⟨mA, hA1⟩, ⟨nA, hA2⟩, hAlow, hAup⟩
      ⟨hB0, hB3, ⟨mB, hB1⟩, ⟨nB, hB2⟩, hBlow, hBup⟩
    have hentry (M : GL (Fin 4) ℚ) (h0 : M.1 0 0 = 1) (h3 : M.1 3 3 = 1)
        (h1 : ∃ m : ℤ, M.1 1 1 = (p : ℚ) ^ m) (h2 : ∃ n : ℤ, M.1 2 2 = (p : ℚ) ^ n)
        (hlow : ∀ i j, j < i → M.1 i j = 0)
        (hup : ∀ i j, i < j → M.1 i j ∈ Rat.subringInvPrime p)
        (i j : Fin 4) : M.1 i j ∈ Rat.subringInvPrime p := by
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact hup i j hij
      · obtain ⟨m, hm⟩ := h1; obtain ⟨n, hn⟩ := h2
        fin_cases i
        · exact h0 ▸ one_mem (Rat.subringInvPrime p)
        · exact hm ▸ zpow_p_mem_subringInvPrime p m
        · exact hn ▸ zpow_p_mem_subringInvPrime p n
        · exact h3 ▸ one_mem (Rat.subringInvPrime p)
      · rw [hlow i j hji]; exact (Rat.subringInvPrime p).zero_mem
    obtain ⟨hAne, _, _⟩ := upperTri4_inv_props hAlow
    obtain ⟨hBne, _, _⟩ := upperTri4_inv_props hBlow
    refine ⟨?_, ?_, ⟨mA + mB, ?_⟩, ⟨nA + nB, ?_⟩,
      fun _ _ hij ↦ upperTri4_mul_apply_of_lt hAlow hBlow hij, fun i j _ ↦ ?_⟩
    · change (A.1 * B.1) 0 0 = 1; rw [upperTri4_mul_diag hAlow hBlow 0, hA0, hB0, mul_one]
    · change (A.1 * B.1) 3 3 = 1; rw [upperTri4_mul_diag hAlow hBlow 3, hA3, hB3, mul_one]
    · change (A.1 * B.1) 1 1 = (p : ℚ) ^ (mA + mB)
      rw [upperTri4_mul_diag hAlow hBlow 1, hA1, hB1]
      exact zpow_mul_zpow_of_ne_zero (hA1 ▸ hAne 1) (hB1 ▸ hBne 1)
    · change (A.1 * B.1) 2 2 = (p : ℚ) ^ (nA + nB)
      rw [upperTri4_mul_diag hAlow hBlow 2, hA2, hB2]
      exact zpow_mul_zpow_of_ne_zero (hA2 ▸ hAne 2) (hB2 ▸ hBne 2)
    · change (A.1 * B.1) i j ∈ Rat.subringInvPrime p; rw [Matrix.mul_apply]
      exact (Rat.subringInvPrime p).sum_mem fun k _ ↦ (Rat.subringInvPrime p).mul_mem
        (hentry A hA0 hA3 ⟨mA, hA1⟩ ⟨nA, hA2⟩ hAlow hAup i k)
        (hentry B hB0 hB3 ⟨mB, hB1⟩ ⟨nB, hB2⟩ hBlow hBup k j)
  inv_mem' := by
    rintro M ⟨hM0, hM3, ⟨m, hM1⟩, ⟨n, hM2⟩, hMlow, hMup⟩
    obtain ⟨_, hNdiag, hNlow⟩ := upperTri4_inv_props hMlow
    have hdiag_inv : ∀ i : Fin 4, (M.1 i i)⁻¹ ∈ Rat.subringInvPrime p := fun i ↦ by
      fin_cases i
      · simp [hM0, one_mem]
      · dsimp; rw [hM1, ← zpow_neg]; exact zpow_p_mem_subringInvPrime p (-m)
      · dsimp; rw [hM2, ← zpow_neg]; exact zpow_p_mem_subringInvPrime p (-n)
      · simp [hM3, one_mem]
    exact ⟨by rw [hNdiag 0, hM0, inv_one], by rw [hNdiag 3, hM3, inv_one],
      ⟨-m, by rw [hNdiag 1, hM1, zpow_neg]⟩, ⟨-n, by rw [hNdiag 2, hM2, zpow_neg]⟩,
      hNlow, upperTri4_inv_mem_subringInvPrime p hMlow hdiag_inv hMup⟩

/-- Definitional characterization of `AbelsGroup p` via its underlying carrier set. -/
theorem abelsGroup_def (p : ℕ) [Fact p.Prime] :
    (AbelsGroup p : Set (GL (Fin 4) ℚ)) =
      {M : GL (Fin 4) ℚ | M.1 0 0 = 1 ∧ M.1 3 3 = 1 ∧ (∃ m : ℤ, M.1 1 1 = (p : ℚ) ^ m) ∧
        (∃ n : ℤ, M.1 2 2 = (p : ℚ) ^ n) ∧ (∀ i j : Fin 4, j < i → M.1 i j = 0) ∧
        (∀ i j : Fin 4, i < j → M.1 i j ∈ Rat.subringInvPrime p)} := (rfl)

/-- Membership characterization for `AbelsGroup p`. -/
@[simp]
theorem mem_abelsGroup_iff (p : ℕ) [Fact p.Prime] {M : GL (Fin 4) ℚ} :
    M ∈ AbelsGroup p ↔
      M.1 0 0 = 1 ∧ M.1 3 3 = 1 ∧ (∃ m : ℤ, M.1 1 1 = (p : ℚ) ^ m) ∧
      (∃ n : ℤ, M.1 2 2 = (p : ℚ) ^ n) ∧ (∀ i j : Fin 4, j < i → M.1 i j = 0) ∧
      (∀ i j : Fin 4, i < j → M.1 i j ∈ Rat.subringInvPrime p) := Iff.rfl

/-- Top-left diagonal entry of any element of `AbelsGroup p` is `1`. -/
@[simp]
theorem abelsGroup_entry_zero_zero {p : ℕ} [Fact p.Prime] (g : AbelsGroup p) :
    g.1.1 0 0 = 1 := g.2.1

/-- Bottom-right diagonal entry of any element of `AbelsGroup p` is `1`. -/
@[simp]
theorem abelsGroup_entry_three_three {p : ℕ} [Fact p.Prime] (g : AbelsGroup p) :
    g.1.1 3 3 = 1 := g.2.2.1

/-- Lower-triangular entries of any element of `AbelsGroup p` vanish. -/
theorem abelsGroup_entry_eq_zero_of_lt {p : ℕ} [Fact p.Prime] (g : AbelsGroup p) {i j : Fin 4}
    (h : j < i) : g.1.1 i j = 0 := g.2.2.2.2.2.1 i j h

/-- Strictly upper-triangular entries of any element of `AbelsGroup p` lie in
`Rat.subringInvPrime p`. -/
theorem abelsGroup_entry_mem_subringInvPrime_of_lt {p : ℕ} [Fact p.Prime] (g : AbelsGroup p)
    {i j : Fin 4} (h : i < j) : g.1.1 i j ∈ Rat.subringInvPrime p :=
  g.2.2.2.2.2.2 i j h

/-- Every entry of `g ∈ AbelsGroup p` lies in `Rat.subringInvPrime p`. -/
theorem abelsGroup_entry_mem_subringInvPrime {p : ℕ} [Fact p.Prime] (g : AbelsGroup p)
    (i j : Fin 4) : g.1.1 i j ∈ Rat.subringInvPrime p := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact abelsGroup_entry_mem_subringInvPrime_of_lt g hij
  · fin_cases i
    · simp [one_mem]
    · obtain ⟨m, hm⟩ := g.2.2.2.1
      change g.1.1 1 1 ∈ Rat.subringInvPrime p
      exact hm ▸ zpow_p_mem_subringInvPrime p m
    · obtain ⟨n, hn⟩ := g.2.2.2.2.1
      change g.1.1 2 2 ∈ Rat.subringInvPrime p
      exact hn ▸ zpow_p_mem_subringInvPrime p n
    · simp [one_mem]
  · rw [abelsGroup_entry_eq_zero_of_lt g hji]; exact (Rat.subringInvPrime p).zero_mem

/-- Diagonal entries multiply entrywise in `AbelsGroup p`. -/
theorem abelsGroup_mul_diag {p : ℕ} [Fact p.Prime] (g h : AbelsGroup p) (i : Fin 4) :
    (g * h).1.1 i i = g.1.1 i i * h.1.1 i i :=
  upperTri4_mul_diag (fun _ _ ↦ abelsGroup_entry_eq_zero_of_lt g)
    (fun _ _ ↦ abelsGroup_entry_eq_zero_of_lt h) i

/-- Diagonal entries invert entrywise in `AbelsGroup p`. -/
theorem abelsGroup_inv_diag {p : ℕ} [Fact p.Prime] (g : AbelsGroup p) (i : Fin 4) :
    (g⁻¹).1.1 i i = (g.1.1 i i)⁻¹ :=
  (upperTri4_inv_props (fun _ _ ↦ abelsGroup_entry_eq_zero_of_lt g)).2.1 i

private lemma zpow_p_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (fun m : ℤ ↦ (p : ℚ) ^ m) := by
  have hp1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact zpow_right_injective₀ (by positivity) hp1.ne'

/-- First diagonal exponent `m : ℤ` of `g ∈ AbelsGroup p`, determined by `g.1.1 1 1 = p^m`. -/
noncomputable def abelsExp₁ (p : ℕ) [Fact p.Prime] (g : AbelsGroup p) : ℤ :=
  g.2.2.2.1.choose

/-- Second diagonal exponent `n : ℤ` of `g ∈ AbelsGroup p`, determined by `g.1.1 2 2 = p^n`. -/
noncomputable def abelsExp₂ (p : ℕ) [Fact p.Prime] (g : AbelsGroup p) : ℤ :=
  g.2.2.2.2.1.choose

/-- The `(1, 1)`-entry of `g ∈ AbelsGroup p` equals `(p : ℚ) ^ abelsExp₁ p g`. -/
theorem abelsGroup_entry_one_one (p : ℕ) [Fact p.Prime] (g : AbelsGroup p) :
    g.1.1 1 1 = (p : ℚ) ^ abelsExp₁ p g := g.2.2.2.1.choose_spec

/-- The `(2, 2)`-entry of `g ∈ AbelsGroup p` equals `(p : ℚ) ^ abelsExp₂ p g`. -/
theorem abelsGroup_entry_two_two (p : ℕ) [Fact p.Prime] (g : AbelsGroup p) :
    g.1.1 2 2 = (p : ℚ) ^ abelsExp₂ p g := g.2.2.2.2.1.choose_spec

/-- Uniqueness characterization of `abelsExp₁`. -/
theorem abelsExp₁_eq_iff (p : ℕ) [Fact p.Prime] {g : AbelsGroup p} {m : ℤ} :
    abelsExp₁ p g = m ↔ g.1.1 1 1 = (p : ℚ) ^ m :=
  ⟨fun h ↦ h ▸ abelsGroup_entry_one_one p g,
    fun h ↦ zpow_p_injective p ((abelsGroup_entry_one_one p g).symm.trans h)⟩

/-- Uniqueness characterization of `abelsExp₂`. -/
theorem abelsExp₂_eq_iff (p : ℕ) [Fact p.Prime] {g : AbelsGroup p} {n : ℤ} :
    abelsExp₂ p g = n ↔ g.1.1 2 2 = (p : ℚ) ^ n :=
  ⟨fun h ↦ h ▸ abelsGroup_entry_two_two p g,
    fun h ↦ zpow_p_injective p ((abelsGroup_entry_two_two p g).symm.trans h)⟩

/-- `abelsExp₁` of `1` is `0`. -/
@[simp]
theorem abelsExp₁_one (p : ℕ) [Fact p.Prime] : abelsExp₁ p 1 = 0 :=
  (abelsExp₁_eq_iff p).mpr (by simp)

/-- `abelsExp₂` of `1` is `0`. -/
@[simp]
theorem abelsExp₂_one (p : ℕ) [Fact p.Prime] : abelsExp₂ p 1 = 0 :=
  (abelsExp₂_eq_iff p).mpr (by simp)

/-- `abelsExp₁` is additive under multiplication in `AbelsGroup p`. -/
@[simp]
theorem abelsExp₁_mul (p : ℕ) [Fact p.Prime] (g h : AbelsGroup p) :
    abelsExp₁ p (g * h) = abelsExp₁ p g + abelsExp₁ p h := by
  rw [abelsExp₁_eq_iff, abelsGroup_mul_diag g h 1, abelsGroup_entry_one_one,
    abelsGroup_entry_one_one, zpow_add₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)]

/-- `abelsExp₂` is additive under multiplication in `AbelsGroup p`. -/
@[simp]
theorem abelsExp₂_mul (p : ℕ) [Fact p.Prime] (g h : AbelsGroup p) :
    abelsExp₂ p (g * h) = abelsExp₂ p g + abelsExp₂ p h := by
  rw [abelsExp₂_eq_iff, abelsGroup_mul_diag g h 2, abelsGroup_entry_two_two,
    abelsGroup_entry_two_two, zpow_add₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)]

/-- `abelsExp₁` negates under inversion in `AbelsGroup p`. -/
@[simp]
theorem abelsExp₁_inv (p : ℕ) [Fact p.Prime] (g : AbelsGroup p) :
    abelsExp₁ p g⁻¹ = -abelsExp₁ p g := by
  rw [abelsExp₁_eq_iff, abelsGroup_inv_diag g 1, abelsGroup_entry_one_one, zpow_neg]

/-- `abelsExp₂` negates under inversion in `AbelsGroup p`. -/
@[simp]
theorem abelsExp₂_inv (p : ℕ) [Fact p.Prime] (g : AbelsGroup p) :
    abelsExp₂ p g⁻¹ = -abelsExp₂ p g := by
  rw [abelsExp₂_eq_iff, abelsGroup_inv_diag g 2, abelsGroup_entry_two_two, zpow_neg]

/-- Diagonal exponent homomorphism `AbelsGroup p →* Multiplicative (ℤ × ℤ)` sending a matrix with
diagonal `(1, p^m, p^n, 1)` to `Multiplicative.ofAdd (m, n)`. -/
noncomputable def abelsDiagHom (p : ℕ) [Fact p.Prime] :
    AbelsGroup p →* Multiplicative (ℤ × ℤ) where
  toFun g := Multiplicative.ofAdd (abelsExp₁ p g, abelsExp₂ p g)
  map_one' := by simp [Prod.mk_zero_zero]
  map_mul' _ _ := by rw [← ofAdd_add]; simp

/-- Evaluation formula for `abelsDiagHom`. -/
@[simp]
theorem abelsDiagHom_apply (p : ℕ) [Fact p.Prime] (g : AbelsGroup p) :
    abelsDiagHom p g = Multiplicative.ofAdd (abelsExp₁ p g, abelsExp₂ p g) := (rfl)

/-- Kernel characterization of `abelsDiagHom`: an element of `AbelsGroup p` lies in
`(abelsDiagHom p).ker` if and only if its diagonal is `(1, 1, 1, 1)`. -/
theorem mem_ker_abelsDiagHom_iff (p : ℕ) [Fact p.Prime] {g : AbelsGroup p} :
    g ∈ (abelsDiagHom p).ker ↔ g.1.1 1 1 = 1 ∧ g.1.1 2 2 = 1 := by
  rw [MonoidHom.mem_ker, abelsDiagHom_apply, ofAdd_eq_one, Prod.mk_eq_zero,
    abelsExp₁_eq_iff, abelsExp₂_eq_iff, zpow_zero]

end AbelsGroupDef

/-! ### 3. Explicit Generators, Commutator/Conjugation Identities, and Finite Generation -/

section GeneratorsAndFG

/-- Diagonal vector `(1, p^m, p^n, 1)` on `Fin 4`. -/
def abelsDiagVec (p : ℕ) (m n : ℤ) (i : Fin 4) : ℚ :=
  if i = 1 then (p : ℚ) ^ m else if i = 2 then (p : ℚ) ^ n else 1

private lemma abelsDiagVec_mul (p : ℕ) [Fact p.Prime] (m₁ n₁ m₂ n₂ : ℤ) (i : Fin 4) :
    abelsDiagVec p m₁ n₁ i * abelsDiagVec p m₂ n₂ i =
      abelsDiagVec p (m₁ + m₂) (n₁ + n₂) i := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp only [abelsDiagVec]
  fin_cases i <;> simp [zpow_add₀ hp0]

/-- Diagonal element `diag(1, p^m, p^n, 1)` in `AbelsGroup p`. -/
def abelsDiag (p : ℕ) [Fact p.Prime] (m n : ℤ) : AbelsGroup p :=
  ⟨⟨Matrix.diagonal (abelsDiagVec p m n), Matrix.diagonal (abelsDiagVec p (-m) (-n)),
      by
        rw [Matrix.diagonal_mul_diagonal]
        convert Matrix.diagonal_one using 2
        ext i
        simpa [abelsDiagVec] using abelsDiagVec_mul p m n (-m) (-n) i,
      by
        rw [Matrix.diagonal_mul_diagonal]
        convert Matrix.diagonal_one using 2
        ext i
        simpa [abelsDiagVec] using abelsDiagVec_mul p (-m) (-n) m n i⟩,
    by
      refine ⟨by simp [abelsDiagVec], by simp [abelsDiagVec],
        ⟨m, by simp [abelsDiagVec]⟩, ⟨n, by simp [abelsDiagVec]⟩,
        fun i j hij ↦ Matrix.diagonal_apply_ne _ hij.ne',
        fun i j hij ↦ ?_⟩
      change Matrix.diagonal (abelsDiagVec p m n) i j ∈ Rat.subringInvPrime p
      rw [Matrix.diagonal_apply_ne _ hij.ne]
      exact (Rat.subringInvPrime p).zero_mem⟩

/-- Underlying matrix of `abelsDiag p m n`. -/
@[simp]
theorem abelsDiag_mat (p : ℕ) [Fact p.Prime] (m n : ℤ) :
    (abelsDiag p m n).1.1 = Matrix.diagonal (abelsDiagVec p m n) :=
  (rfl)

/-- First diagonal exponent of `abelsDiag p m n`. -/
@[simp]
theorem abelsExp₁_abelsDiag (p : ℕ) [Fact p.Prime] (m n : ℤ) :
    abelsExp₁ p (abelsDiag p m n) = m :=
  (abelsExp₁_eq_iff p).mpr (by simp [abelsDiagVec])

/-- Second diagonal exponent of `abelsDiag p m n`. -/
@[simp]
theorem abelsExp₂_abelsDiag (p : ℕ) [Fact p.Prime] (m n : ℤ) :
    abelsExp₂ p (abelsDiag p m n) = n :=
  (abelsExp₂_eq_iff p).mpr (by simp [abelsDiagVec])

/-- Multiplication law for `abelsDiag`. -/
theorem abelsDiag_add (p : ℕ) [Fact p.Prime] (m₁ n₁ m₂ n₂ : ℤ) :
    abelsDiag p (m₁ + m₂) (n₁ + n₂) = abelsDiag p m₁ n₁ * abelsDiag p m₂ n₂ := by
  apply Subtype.ext; apply Units.ext
  change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; ext i
  exact (abelsDiagVec_mul p m₁ n₁ m₂ n₂ i).symm

/-- `abelsDiag p 0 0` is the identity of `AbelsGroup p`. -/
@[simp]
theorem abelsDiag_zero (p : ℕ) [Fact p.Prime] : abelsDiag p 0 0 = 1 := by
  apply Subtype.ext; apply Units.ext
  change Matrix.diagonal (abelsDiagVec p 0 0) = 1
  convert Matrix.diagonal_one using 2
  ext i; fin_cases i <;> rfl

/-- Inverse of `abelsDiag p m n`. -/
@[simp]
theorem abelsDiag_inv (p : ℕ) [Fact p.Prime] (m n : ℤ) :
    (abelsDiag p m n)⁻¹ = abelsDiag p (-m) (-n) :=
  inv_eq_of_mul_eq_one_right <| by
    rw [← abelsDiag_add, add_neg_cancel, add_neg_cancel, abelsDiag_zero]

/-- First diagonal generator `diag(1, p, 1, 1)` of `AbelsGroup p`. -/
def abelsDiag₁ (p : ℕ) [Fact p.Prime] : AbelsGroup p :=
  abelsDiag p 1 0

/-- Second diagonal generator `diag(1, 1, p, 1)` of `AbelsGroup p`. -/
def abelsDiag₂ (p : ℕ) [Fact p.Prime] : AbelsGroup p :=
  abelsDiag p 0 1

/-- Integer powers of `abelsDiag₁ p` equal `abelsDiag p m 0`. -/
theorem abelsDiag₁_zpow (p : ℕ) [Fact p.Prime] (m : ℤ) :
    (abelsDiag₁ p) ^ m = abelsDiag p m 0 := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, ih, abelsDiag₁, ← abelsDiag_add, add_zero]
  | pred k ih =>
    rw [zpow_sub_one, ih, abelsDiag₁, abelsDiag_inv, ← abelsDiag_add]
    simp [sub_eq_add_neg]

/-- Integer powers of `abelsDiag₂ p` equal `abelsDiag p 0 n`. -/
theorem abelsDiag₂_zpow (p : ℕ) [Fact p.Prime] (n : ℤ) :
    (abelsDiag₂ p) ^ n = abelsDiag p 0 n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, ih, abelsDiag₂, ← abelsDiag_add, zero_add]
  | pred k ih =>
    rw [zpow_sub_one, ih, abelsDiag₂, abelsDiag_inv, ← abelsDiag_add]
    simp [sub_eq_add_neg]

/-- Elementary unipotent matrix `1 + Matrix.single i j x` (`i < j`, `x ∈ Rat.subringInvPrime p`)
in `AbelsGroup p`. -/
def abelsUnip (p : ℕ) [Fact p.Prime] (i j : Fin 4) (hij : i < j) (x : ℚ)
    (hx : x ∈ Rat.subringInvPrime p) : AbelsGroup p :=
  ⟨⟨1 + Matrix.single i j x, 1 + Matrix.single i j (-x),
      by
        rw [add_mul, one_mul, mul_add, mul_one,
          Matrix.single_mul_single_of_ne x i j i hij.ne' (-x), add_zero]
        ext r c; simp only [Matrix.add_apply, Matrix.single_apply]; split_ifs <;> ring,
      by
        rw [add_mul, one_mul, mul_add, mul_one,
          Matrix.single_mul_single_of_ne (-x) i j i hij.ne' x, add_zero]
        ext r c; simp only [Matrix.add_apply, Matrix.single_apply]; split_ifs <;> ring⟩,
    by
      have hdiag (k : Fin 4) : (1 + Matrix.single i j x) k k = 1 := by
        rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply]
        have hne : ¬ (i = k ∧ j = k) := fun ⟨hi, hj⟩ ↦ hij.ne (hi.trans hj.symm)
        simp [hne]
      refine ⟨hdiag 0, hdiag 3, ⟨0, by simp [hdiag 1]⟩, ⟨0, by simp [hdiag 2]⟩,
        fun r c hrc ↦ ?_, fun r c hrc ↦ ?_⟩
      · change (1 + Matrix.single i j x) r c = 0
        rw [Matrix.add_apply, Matrix.one_apply_ne hrc.ne', zero_add, Matrix.single_apply]
        exact ite_eq_right_iff.mpr fun ⟨hr, hc⟩ ↦ absurd (hr ▸ hc ▸ hij) hrc.asymm
      · change (1 + Matrix.single i j x) r c ∈ Rat.subringInvPrime p
        rw [Matrix.add_apply, Matrix.one_apply_ne hrc.ne, zero_add, Matrix.single_apply]
        split_ifs
        · exact hx
        · exact (Rat.subringInvPrime p).zero_mem⟩

/-- Underlying matrix of `abelsUnip`. -/
@[simp]
theorem abelsUnip_mat (p : ℕ) [Fact p.Prime] (i j : Fin 4) (hij : i < j) (x : ℚ)
    (hx : x ∈ Rat.subringInvPrime p) :
    (abelsUnip p i j hij x hx).1.1 = 1 + Matrix.single i j x :=
  (rfl)

/-- `abelsUnip` at `0` is `1`. -/
@[simp]
theorem abelsUnip_zero (p : ℕ) [Fact p.Prime] (i j : Fin 4) (hij : i < j) :
    abelsUnip p i j hij 0 (Rat.subringInvPrime p).zero_mem = 1 := by
  apply Subtype.ext; apply Units.ext
  simp

/-- Additivity of `abelsUnip` in the upper-triangular parameter `x`. -/
theorem abelsUnip_add (p : ℕ) [Fact p.Prime] (i j : Fin 4) (hij : i < j) {x y : ℚ}
    (hx : x ∈ Rat.subringInvPrime p) (hy : y ∈ Rat.subringInvPrime p) :
    abelsUnip p i j hij (x + y) ((Rat.subringInvPrime p).add_mem hx hy) =
      abelsUnip p i j hij x hx * abelsUnip p i j hij y hy := by
  apply Subtype.ext; apply Units.ext
  change 1 + Matrix.single i j (x + y) = (1 + Matrix.single i j x) * (1 + Matrix.single i j y)
  rw [add_mul, one_mul, mul_add, mul_one,
    Matrix.single_mul_single_of_ne x i j i hij.ne' y, add_zero]
  ext r c
  simp only [Matrix.add_apply, Matrix.single_apply]
  split_ifs <;> ring

/-- Inverse of `abelsUnip`. -/
@[simp]
theorem abelsUnip_inv (p : ℕ) [Fact p.Prime] (i j : Fin 4) (hij : i < j) (x : ℚ)
    (hx : x ∈ Rat.subringInvPrime p) :
    (abelsUnip p i j hij x hx)⁻¹ =
      abelsUnip p i j hij (-x) ((Rat.subringInvPrime p).neg_mem hx) :=
  inv_eq_of_mul_eq_one_right <| by
    rw [← abelsUnip_add]
    convert abelsUnip_zero p i j hij using 2
    ring

/-- Natural powers of `abelsUnip`. -/
theorem abelsUnip_pow (p : ℕ) [Fact p.Prime] (i j : Fin 4) (hij : i < j) (x : ℚ)
    (hx : x ∈ Rat.subringInvPrime p) (k : ℕ) :
    (abelsUnip p i j hij x hx) ^ k =
      abelsUnip p i j hij ((k : ℚ) * x)
        ((Rat.subringInvPrime p).mul_mem (natCast_mem_subringInvPrime p k) hx) := by
  induction k with
  | zero =>
    rw [pow_zero]
    symm
    convert abelsUnip_zero p i j hij using 2
    simp
  | succ k ih =>
    rw [pow_succ, ih, ← abelsUnip_add]
    congr 1
    push_cast
    ring

/-- Integer powers of `abelsUnip`. -/
theorem abelsUnip_zpow (p : ℕ) [Fact p.Prime] (i j : Fin 4) (hij : i < j) (x : ℚ)
    (hx : x ∈ Rat.subringInvPrime p) (m : ℤ) :
    (abelsUnip p i j hij x hx) ^ m =
      abelsUnip p i j hij ((m : ℚ) * x)
        ((Rat.subringInvPrime p).mul_mem (intCast_mem_subringInvPrime p m) hx) := by
  cases m with
  | ofNat k =>
    simpa using abelsUnip_pow p i j hij x hx k
  | negSucc k =>
    rw [zpow_negSucc, abelsUnip_pow, abelsUnip_inv]
    congr 1
    push_cast
    ring

/-- Commutator identity for elementary unipotents in `AbelsGroup p` when `i < j < k`. -/
theorem abelsComm_unip (p : ℕ) [Fact p.Prime] {i j k : Fin 4} (hij : i < j) (hjk : j < k)
    (x y : ℚ) (hx : x ∈ Rat.subringInvPrime p) (hy : y ∈ Rat.subringInvPrime p) :
    abelsUnip p i j hij x hx * abelsUnip p j k hjk y hy *
        (abelsUnip p i j hij x hx)⁻¹ * (abelsUnip p j k hjk y hy)⁻¹ =
      abelsUnip p i k (hij.trans hjk) (x * y) ((Rat.subringInvPrime p).mul_mem hx hy) := by
  have hik : i < k := hij.trans hjk
  rw [abelsUnip_inv, abelsUnip_inv]
  apply Subtype.ext; apply Units.ext
  change (1 + Matrix.single i j x) * (1 + Matrix.single j k y) *
      (1 + Matrix.single i j (-x)) * (1 + Matrix.single j k (-y)) =
    1 + Matrix.single i k (x * y)
  have h1 : (1 + Matrix.single i j x) * (1 + Matrix.single j k y) =
      1 + Matrix.single i j x + Matrix.single j k y + Matrix.single i k (x * y) := by
    rw [add_mul, one_mul, mul_add, mul_one, Matrix.single_mul_single_same]
    ext r c; simp only [Matrix.add_apply]; ring
  have h2 : (1 + Matrix.single i j x + Matrix.single j k y + Matrix.single i k (x * y)) *
      (1 + Matrix.single i j (-x)) =
      1 + Matrix.single j k y + Matrix.single i k (x * y) := by
    simp only [add_mul, mul_add, mul_one, one_mul,
      Matrix.single_mul_single_of_ne x i j i hij.ne' (-x),
      Matrix.single_mul_single_of_ne y j k i hik.ne' (-x),
      Matrix.single_mul_single_of_ne (x * y) i k i hik.ne' (-x), add_zero]
    ext r c; simp only [Matrix.add_apply, Matrix.single_apply]; split_ifs <;> ring
  have h3 : (1 + Matrix.single j k y + Matrix.single i k (x * y)) *
      (1 + Matrix.single j k (-y)) = 1 + Matrix.single i k (x * y) := by
    simp only [add_mul, mul_add, mul_one, one_mul,
      Matrix.single_mul_single_of_ne y j k j hjk.ne' (-y),
      Matrix.single_mul_single_of_ne (x * y) i k j hjk.ne' (-y), add_zero]
    ext r c; simp only [Matrix.add_apply, Matrix.single_apply]; split_ifs <;> ring
  rw [h1, h2, h3]

/-- Commutator `[u₀₁(x), u₁₃(1)] = u₀₃(x)` in `AbelsGroup p`. -/
theorem abelsComm_01_13 (p : ℕ) [Fact p.Prime] (x : ℚ) (hx : x ∈ Rat.subringInvPrime p) :
    abelsUnip p 0 1 (by decide) x hx * abelsUnip p 1 3 (by decide) 1 (one_mem _) *
        (abelsUnip p 0 1 (by decide) x hx)⁻¹ *
        (abelsUnip p 1 3 (by decide) 1 (one_mem _))⁻¹ =
      abelsUnip p 0 3 (by decide) x hx := by
  simpa using abelsComm_unip p (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 3)
    x 1 hx (one_mem _)

private lemma abelsDiag_conj_unip (p : ℕ) [Fact p.Prime] (m n : ℤ)
    (i j : Fin 4) (hij : i < j) (x : ℚ) (hx : x ∈ Rat.subringInvPrime p)
    (hmem : abelsDiagVec p m n i * x * abelsDiagVec p (-m) (-n) j ∈ Rat.subringInvPrime p) :
    abelsDiag p m n * abelsUnip p i j hij x hx * (abelsDiag p m n)⁻¹ =
      abelsUnip p i j hij (abelsDiagVec p m n i * x * abelsDiagVec p (-m) (-n) j) hmem := by
  rw [abelsDiag_inv]
  apply Subtype.ext; apply Units.ext
  change Matrix.diagonal (abelsDiagVec p m n) * (1 + Matrix.single i j x) *
      Matrix.diagonal (abelsDiagVec p (-m) (-n)) =
    1 + Matrix.single i j (abelsDiagVec p m n i * x * abelsDiagVec p (-m) (-n) j)
  ext r c
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.add_apply, Matrix.add_apply,
    Matrix.one_apply, Matrix.single_apply, Matrix.single_apply]
  by_cases hrc : r = c
  · subst hrc
    have hne : ¬ (i = r ∧ j = r) := fun ⟨hr, hc⟩ ↦ hij.ne (hr.trans hc.symm)
    simp only [ite_true, hne, ite_false, add_zero, mul_one]
    simpa [abelsDiagVec] using abelsDiagVec_mul p m n (-m) (-n) r
  · simp only [hrc, ite_false, zero_add]
    by_cases hij_rc : i = r ∧ j = c
    · rcases hij_rc with ⟨rfl, rfl⟩
      simp
    · simp [hij_rc]

/-- Conjugation identity `(abelsDiag₁ p)⁻¹ ^ M * u₀₁(x) * (abelsDiag₁ p) ^ M = u₀₁(x) ^ (p ^ M)`.
-/
theorem abelsDiag₁_inv_conj_unip01 (p : ℕ) [Fact p.Prime] (M : ℕ) (x : ℚ)
    (hx : x ∈ Rat.subringInvPrime p) :
    (abelsDiag₁ p)⁻¹ ^ M * abelsUnip p 0 1 (by decide) x hx * (abelsDiag₁ p) ^ M =
      (abelsUnip p 0 1 (by decide) x hx) ^ (p ^ M) := by
  have h1 : (abelsDiag₁ p) ^ M = abelsDiag p (M : ℤ) 0 := by
    simpa using abelsDiag₁_zpow p (M : ℤ)
  have h2 : (abelsDiag₁ p)⁻¹ ^ M = abelsDiag p (-(M : ℤ)) 0 := by
    rw [inv_pow, h1, abelsDiag_inv, neg_zero]
  have hval : abelsDiagVec p (-(M : ℤ)) 0 0 * x * abelsDiagVec p (M : ℤ) 0 1 =
      ((p ^ M : ℕ) : ℚ) * x := by
    simp only [abelsDiagVec, show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide,
      ite_false, ite_true, zpow_natCast, Nat.cast_pow]
    ring
  have hmem :
      abelsDiagVec p (-(M : ℤ)) 0 0 * x * abelsDiagVec p (M : ℤ) 0 1 ∈
        Rat.subringInvPrime p := by
    rw [hval]
    exact (Rat.subringInvPrime p).mul_mem (natCast_mem_subringInvPrime p (p ^ M)) hx
  have hconj := abelsDiag_conj_unip p (-(M : ℤ)) 0 0 1 (by decide) x hx
    (by simpa [neg_neg] using hmem)
  rw [h2, h1, show abelsDiag p (M : ℤ) 0 = (abelsDiag p (-(M : ℤ)) 0)⁻¹ by simp,
    hconj, abelsUnip_pow]
  congr 1
  simpa [neg_neg] using hval

/-- The central generator `z = I + E_{0,3}` of the integer corner subgroup in `AbelsGroup p`. -/
def abelsCenterOne (p : ℕ) [Fact p.Prime] : AbelsGroup p :=
  abelsUnip p 0 3 (by decide) 1 (one_mem _)

/-- Definitional unfolding of `abelsCenterOne`. -/
theorem abelsCenterOne_def (p : ℕ) [Fact p.Prime] :
    abelsCenterOne p = abelsUnip p 0 3 (by decide) 1 (one_mem _) :=
  (rfl)

/-- The `p`-th root central element `z₁ = I + p⁻¹ E_{0,3}` in `AbelsGroup p`. -/
def abelsCenterInvP (p : ℕ) [Fact p.Prime] : AbelsGroup p :=
  abelsUnip p 0 3 (by decide) (p : ℚ)⁻¹ (inv_mem_subringInvPrime p)

/-- Definitional unfolding of `abelsCenterInvP`. -/
theorem abelsCenterInvP_def (p : ℕ) [Fact p.Prime] :
    abelsCenterInvP p =
      abelsUnip p 0 3 (by decide) (p : ℚ)⁻¹ (inv_mem_subringInvPrime p) :=
  (rfl)

/-- Every corner unipotent `I + x E_{0,3}` is central in `AbelsGroup p`. -/
theorem abelsCenter_comm (p : ℕ) [Fact p.Prime] (x : ℚ) (hx : x ∈ Rat.subringInvPrime p)
    (g : AbelsGroup p) :
    g * abelsUnip p 0 3 (by decide) x hx = abelsUnip p 0 3 (by decide) x hx * g := by
  let E : Matrix (Fin 4) (Fin 4) ℚ := Matrix.single (0 : Fin 4) (3 : Fin 4) x
  apply Subtype.ext; apply Units.ext
  change g.1.1 * (1 + E) = (1 + E) * g.1.1
  rw [mul_add, mul_one, add_mul, one_mul]
  congr 1
  ext r c
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four]
  have hL : g.1.1 r 0 * E 0 c + g.1.1 r 1 * E 1 c + g.1.1 r 2 * E 2 c + g.1.1 r 3 * E 3 c =
      E r c := by
    fin_cases r <;> fin_cases c <;>
      simp [E, abelsGroup_entry_zero_zero g,
        abelsGroup_entry_eq_zero_of_lt g (by decide : (0 : Fin 4) < 1),
        abelsGroup_entry_eq_zero_of_lt g (by decide : (0 : Fin 4) < 2),
        abelsGroup_entry_eq_zero_of_lt g (by decide : (0 : Fin 4) < 3)]
  have hR : E r 0 * g.1.1 0 c + E r 1 * g.1.1 1 c + E r 2 * g.1.1 2 c + E r 3 * g.1.1 3 c =
      E r c := by
    fin_cases r <;> fin_cases c <;>
      simp [E, abelsGroup_entry_three_three g,
        abelsGroup_entry_eq_zero_of_lt g (by decide : (0 : Fin 4) < 3),
        abelsGroup_entry_eq_zero_of_lt g (by decide : (1 : Fin 4) < 3),
        abelsGroup_entry_eq_zero_of_lt g (by decide : (2 : Fin 4) < 3)]
  exact hL.trans hR.symm

/-- `abelsCenterOne p` belongs to the center of `AbelsGroup p`. -/
theorem abelsCenterOne_mem_center (p : ℕ) [Fact p.Prime] :
    abelsCenterOne p ∈ Subgroup.center (AbelsGroup p) :=
  Subgroup.mem_center_iff.mpr (abelsCenter_comm p 1 (one_mem _))

/-- `Subgroup.zpowers (abelsCenterOne p)` is normal in `AbelsGroup p`. -/
instance instNormalZpowersAbelsCenterOne (p : ℕ) [Fact p.Prime] :
    (Subgroup.zpowers (abelsCenterOne p)).Normal :=
  Subgroup.normal_of_le_center
    (Subgroup.zpowers_le.mpr (abelsCenterOne_mem_center p))

/-- `(abelsCenterInvP p) ^ p = abelsCenterOne p`. -/
theorem abelsCenterInvP_pow_p (p : ℕ) [Fact p.Prime] :
    (abelsCenterInvP p) ^ p = abelsCenterOne p := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [abelsCenterInvP_def, abelsUnip_pow, abelsCenterOne_def]
  congr 1
  exact mul_inv_cancel₀ hp0

/-- `abelsCenterInvP p` does not lie in `Subgroup.zpowers (abelsCenterOne p)`. -/
theorem abelsCenterInvP_not_mem_zpowers (p : ℕ) [Fact p.Prime] :
    abelsCenterInvP p ∉ Subgroup.zpowers (abelsCenterOne p) := by
  intro hmem
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
  rw [abelsCenterOne_def, abelsUnip_zpow, abelsCenterInvP_def] at hk
  have hentry := congrFun (congrFun (congrArg (fun g : AbelsGroup p ↦ g.1.1) hk) 0) 3
  simp only [abelsUnip_mat, Matrix.add_apply, Matrix.one_apply_ne (by decide : (0 : Fin 4) ≠ 3),
    zero_add, Matrix.single_apply, and_self, ite_true, mul_one] at hentry
  exact inv_p_ne_intCast p k hentry.symm

/-- The five-element generating set `{t₁, t₂, u₀₁(1), u₁₂(1), u₂₃(1)}` of `AbelsGroup p`. -/
def abelsFiveGens (p : ℕ) [Fact p.Prime] : Set (AbelsGroup p) :=
  {abelsDiag₁ p, abelsDiag₂ p,
    abelsUnip p 0 1 (by decide) 1 (one_mem _),
    abelsUnip p 1 2 (by decide) 1 (one_mem _),
    abelsUnip p 2 3 (by decide) 1 (one_mem _)}

private lemma unitri_row_elim {p : ℕ} [Fact p.Prime] {i j : Fin 4} (hij : i < j)
    {u : AbelsGroup p} (hdiag : ∀ k : Fin 4, u.1.1 k k = 1) :
    let s := abelsUnip p i j hij (-u.1.1 i j)
      ((Rat.subringInvPrime p).neg_mem (abelsGroup_entry_mem_subringInvPrime_of_lt u hij))
    (∀ k : Fin 4, (s * u).1.1 k k = 1) ∧
    (s * u).1.1 i j = 0 ∧
    (∀ r c : Fin 4, r ≠ i → (s * u).1.1 r c = u.1.1 r c) ∧
    (∀ r c : Fin 4, c < j → (s * u).1.1 r c = u.1.1 r c) := by
  intro s
  have hentry (r c : Fin 4) : (s * u).1.1 r c =
      u.1.1 r c + (if i = r then (-u.1.1 i j) * u.1.1 j c else 0) := by
    change ((1 + Matrix.single i j (-u.1.1 i j)) * u.1.1) r c = _
    rw [add_mul, one_mul, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases j <;> fin_cases i <;> fin_cases r <;> simp at hij <;> simp
  refine ⟨fun k ↦ ?_, ?_, fun r c hr ↦ ?_, fun r c hc ↦ ?_⟩
  · rw [abelsGroup_mul_diag, hdiag k]
    change (1 + Matrix.single i j (-u.1.1 i j)) k k * 1 = 1
    rw [mul_one, Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply]
    have hne : ¬ (i = k ∧ j = k) := fun ⟨hi, hj⟩ ↦ hij.ne (hi.trans hj.symm)
    simp [hne]
  · rw [hentry i j, hdiag j]; simp
  · rw [hentry r c, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hr, add_zero]
  · rw [hentry r c, abelsGroup_entry_eq_zero_of_lt u hc, mul_zero, ite_self, add_zero]

/-- The five generators `abelsFiveGens p` generate `AbelsGroup p`. -/
theorem closure_abelsFiveGens_eq_top (p : ℕ) [Fact p.Prime] :
    Subgroup.closure (abelsFiveGens p) = ⊤ := by
  let H : Subgroup (AbelsGroup p) := Subgroup.closure (abelsFiveGens p)
  have ht₁ : abelsDiag₁ p ∈ H := Subgroup.subset_closure (by simp [abelsFiveGens])
  have ht₂ : abelsDiag₂ p ∈ H := Subgroup.subset_closure (by simp [abelsFiveGens])
  have hu01_1 : abelsUnip p 0 1 (by decide) 1 (one_mem _) ∈ H :=
    Subgroup.subset_closure (by simp [abelsFiveGens])
  have hu12_1 : abelsUnip p 1 2 (by decide) 1 (one_mem _) ∈ H :=
    Subgroup.subset_closure (by simp [abelsFiveGens])
  have hu23_1 : abelsUnip p 2 3 (by decide) 1 (one_mem _) ∈ H :=
    Subgroup.subset_closure (by simp [abelsFiveGens])
  have hu01 : ∀ (x : ℚ) (hx : x ∈ Rat.subringInvPrime p),
      abelsUnip p 0 1 (by decide) x hx ∈ H := by
    intro x hx
    obtain ⟨a, k, rfl⟩ := (mem_subringInvPrime_iff p).mp hx
    have ha :
        abelsUnip p 0 1 (by decide) (a : ℚ) (intCast_mem_subringInvPrime p a) ∈ H := by
      simpa [abelsUnip_zpow] using H.zpow_mem hu01_1 a
    have hval : abelsDiagVec p (k : ℤ) 0 0 * (a : ℚ) * abelsDiagVec p (-(k : ℤ)) 0 1 =
        (a : ℚ) * ((p : ℚ)⁻¹) ^ k := by
      simp [abelsDiagVec, zpow_neg, inv_pow]
    have hconj := abelsDiag_conj_unip p (k : ℤ) 0 0 1 (by decide) (a : ℚ)
      (intCast_mem_subringInvPrime p a) (hval ▸ hx)
    have heq : (abelsDiag₁ p) ^ k *
        abelsUnip p 0 1 (by decide) (a : ℚ) (intCast_mem_subringInvPrime p a) *
        ((abelsDiag₁ p) ^ k)⁻¹ =
        abelsUnip p 0 1 (by decide) ((a : ℚ) * ((p : ℚ)⁻¹) ^ k) hx := by
      have hk : (abelsDiag₁ p) ^ k = abelsDiag p (k : ℤ) 0 := by
        simpa using abelsDiag₁_zpow p (k : ℤ)
      rw [hk, hconj]
      congr 1
    rw [← heq]
    exact H.mul_mem (H.mul_mem (H.pow_mem ht₁ k) ha) (H.inv_mem (H.pow_mem ht₁ k))
  have hu12 : ∀ (x : ℚ) (hx : x ∈ Rat.subringInvPrime p),
      abelsUnip p 1 2 (by decide) x hx ∈ H := by
    intro x hx
    obtain ⟨a, k, rfl⟩ := (mem_subringInvPrime_iff p).mp hx
    have ha :
        abelsUnip p 1 2 (by decide) (a : ℚ) (intCast_mem_subringInvPrime p a) ∈ H := by
      simpa [abelsUnip_zpow] using H.zpow_mem hu12_1 a
    have hval : abelsDiagVec p 0 (k : ℤ) 1 * (a : ℚ) * abelsDiagVec p (-0) (-(k : ℤ)) 2 =
        (a : ℚ) * ((p : ℚ)⁻¹) ^ k := by
      simp [abelsDiagVec, zpow_neg, inv_pow]
    have hconj := abelsDiag_conj_unip p 0 (k : ℤ) 1 2 (by decide) (a : ℚ)
      (intCast_mem_subringInvPrime p a) (hval ▸ hx)
    have heq : (abelsDiag₂ p) ^ k *
        abelsUnip p 1 2 (by decide) (a : ℚ) (intCast_mem_subringInvPrime p a) *
        ((abelsDiag₂ p) ^ k)⁻¹ =
        abelsUnip p 1 2 (by decide) ((a : ℚ) * ((p : ℚ)⁻¹) ^ k) hx := by
      have hk : (abelsDiag₂ p) ^ k = abelsDiag p 0 (k : ℤ) := by
        simpa using abelsDiag₂_zpow p (k : ℤ)
      rw [hk, hconj]
      congr 1
    rw [← heq]
    exact H.mul_mem (H.mul_mem (H.pow_mem ht₂ k) ha) (H.inv_mem (H.pow_mem ht₂ k))
  have hu23 : ∀ (x : ℚ) (hx : x ∈ Rat.subringInvPrime p),
      abelsUnip p 2 3 (by decide) x hx ∈ H := by
    intro x hx
    obtain ⟨a, k, rfl⟩ := (mem_subringInvPrime_iff p).mp hx
    have ha :
        abelsUnip p 2 3 (by decide) (a : ℚ) (intCast_mem_subringInvPrime p a) ∈ H := by
      simpa [abelsUnip_zpow] using H.zpow_mem hu23_1 a
    have hval : abelsDiagVec p 0 (-(k : ℤ)) 2 * (a : ℚ) *
        abelsDiagVec p (-0) (-(-(k : ℤ))) 3 = (a : ℚ) * ((p : ℚ)⁻¹) ^ k := by
      simp [abelsDiagVec, zpow_neg, inv_pow, mul_comm]
    have hconj := abelsDiag_conj_unip p 0 (-(k : ℤ)) 2 3 (by decide) (a : ℚ)
      (intCast_mem_subringInvPrime p a) (hval ▸ hx)
    have heq : ((abelsDiag₂ p)⁻¹) ^ k *
        abelsUnip p 2 3 (by decide) (a : ℚ) (intCast_mem_subringInvPrime p a) *
        (((abelsDiag₂ p)⁻¹) ^ k)⁻¹ =
        abelsUnip p 2 3 (by decide) ((a : ℚ) * ((p : ℚ)⁻¹) ^ k) hx := by
      have hk : ((abelsDiag₂ p)⁻¹) ^ k = abelsDiag p 0 (-(k : ℤ)) := by
        rw [← zpow_natCast, ← zpow_neg_one, ← zpow_mul, neg_one_mul, abelsDiag₂_zpow]
      rw [hk, hconj]
      congr 1
    rw [← heq]
    exact H.mul_mem (H.mul_mem (H.pow_mem (H.inv_mem ht₂) k) ha)
      (H.inv_mem (H.pow_mem (H.inv_mem ht₂) k))
  have hu02 : ∀ (x : ℚ) (hx : x ∈ Rat.subringInvPrime p),
      abelsUnip p 0 2 (by decide) x hx ∈ H := fun x hx ↦ by
    have hcomm := abelsComm_unip p (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 2)
      x 1 hx (one_mem _)
    have heq : abelsUnip p 0 2 (by decide) x hx =
        abelsUnip p 0 1 (by decide) x hx * abelsUnip p 1 2 (by decide) 1 (one_mem _) *
        (abelsUnip p 0 1 (by decide) x hx)⁻¹ * (abelsUnip p 1 2 (by decide) 1 (one_mem _))⁻¹ := by
      simpa using hcomm.symm
    rw [heq]
    exact H.mul_mem (H.mul_mem (H.mul_mem (hu01 x hx) hu12_1) (H.inv_mem (hu01 x hx)))
      (H.inv_mem hu12_1)
  have hu13 : ∀ (x : ℚ) (hx : x ∈ Rat.subringInvPrime p),
      abelsUnip p 1 3 (by decide) x hx ∈ H := fun x hx ↦ by
    have hcomm := abelsComm_unip p (by decide : (1 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3)
      x 1 hx (one_mem _)
    have heq : abelsUnip p 1 3 (by decide) x hx =
        abelsUnip p 1 2 (by decide) x hx * abelsUnip p 2 3 (by decide) 1 (one_mem _) *
        (abelsUnip p 1 2 (by decide) x hx)⁻¹ * (abelsUnip p 2 3 (by decide) 1 (one_mem _))⁻¹ := by
      simpa using hcomm.symm
    rw [heq]
    exact H.mul_mem (H.mul_mem (H.mul_mem (hu12 x hx) hu23_1) (H.inv_mem (hu12 x hx)))
      (H.inv_mem hu23_1)
  have hu03 : ∀ (x : ℚ) (hx : x ∈ Rat.subringInvPrime p),
      abelsUnip p 0 3 (by decide) x hx ∈ H := fun x hx ↦ by
    rw [← abelsComm_01_13 p x hx]
    exact H.mul_mem (H.mul_mem (H.mul_mem (hu01 x hx) (hu13 1 (one_mem _)))
      (H.inv_mem (hu01 x hx))) (H.inv_mem (hu13 1 (one_mem _)))
  rw [eq_top_iff]
  intro g _
  let d : AbelsGroup p := abelsDiag p (abelsExp₁ p g) (abelsExp₂ p g)
  have hdH : d ∈ H := by
    have hd_eq : d = (abelsDiag₁ p) ^ abelsExp₁ p g * (abelsDiag₂ p) ^ abelsExp₂ p g := by
      simp [d, abelsDiag₁_zpow, abelsDiag₂_zpow, ← abelsDiag_add]
    rw [hd_eq]
    exact H.mul_mem (H.zpow_mem ht₁ _) (H.zpow_mem ht₂ _)
  let u₀ : AbelsGroup p := d⁻¹ * g
  have hu₀_diag : ∀ k : Fin 4, u₀.1.1 k k = 1 := fun k ↦ by
    fin_cases k
    · exact abelsGroup_entry_zero_zero u₀
    · dsimp; rw [abelsGroup_entry_one_one p u₀]; simp [u₀, d]
    · dsimp; rw [abelsGroup_entry_two_two p u₀]; simp [u₀, d]
    · exact abelsGroup_entry_three_three u₀
  let s₁ := abelsUnip p 0 1 (by decide) (-u₀.1.1 0 1)
    ((Rat.subringInvPrime p).neg_mem (abelsGroup_entry_mem_subringInvPrime_of_lt u₀ (by decide)))
  let u₁ := s₁ * u₀
  obtain ⟨hu₁_d, hu₁_01, _, _⟩ := unitri_row_elim (by decide : (0 : Fin 4) < 1) hu₀_diag
  let s₂ := abelsUnip p 1 2 (by decide) (-u₁.1.1 1 2)
    ((Rat.subringInvPrime p).neg_mem (abelsGroup_entry_mem_subringInvPrime_of_lt u₁ (by decide)))
  let u₂ := s₂ * u₁
  obtain ⟨hu₂_d, hu₂_12, _, hu₂_col⟩ := unitri_row_elim (by decide : (1 : Fin 4) < 2) hu₁_d
  let s₃ := abelsUnip p 0 2 (by decide) (-u₂.1.1 0 2)
    ((Rat.subringInvPrime p).neg_mem (abelsGroup_entry_mem_subringInvPrime_of_lt u₂ (by decide)))
  let u₃ := s₃ * u₂
  obtain ⟨hu₃_d, hu₃_02, hu₃_row, hu₃_col⟩ := unitri_row_elim (by decide : (0 : Fin 4) < 2) hu₂_d
  let s₄ := abelsUnip p 2 3 (by decide) (-u₃.1.1 2 3)
    ((Rat.subringInvPrime p).neg_mem (abelsGroup_entry_mem_subringInvPrime_of_lt u₃ (by decide)))
  let u₄ := s₄ * u₃
  obtain ⟨hu₄_d, hu₄_23, _, hu₄_col⟩ := unitri_row_elim (by decide : (2 : Fin 4) < 3) hu₃_d
  let s₅ := abelsUnip p 1 3 (by decide) (-u₄.1.1 1 3)
    ((Rat.subringInvPrime p).neg_mem (abelsGroup_entry_mem_subringInvPrime_of_lt u₄ (by decide)))
  let u₅ := s₅ * u₄
  obtain ⟨hu₅_d, hu₅_13, hu₅_row, hu₅_col⟩ := unitri_row_elim (by decide : (1 : Fin 4) < 3) hu₄_d
  let s₆ := abelsUnip p 0 3 (by decide) (-u₅.1.1 0 3)
    ((Rat.subringInvPrime p).neg_mem (abelsGroup_entry_mem_subringInvPrime_of_lt u₅ (by decide)))
  let u₆ := s₆ * u₅
  obtain ⟨hu₆_d, hu₆_03, hu₆_row, hu₆_col⟩ := unitri_row_elim (by decide : (0 : Fin 4) < 3) hu₅_d
  have hu₆_one : u₆ = 1 := by
    apply Subtype.ext; apply Units.ext; ext r c
    change u₆.1.1 r c = (1 : Matrix (Fin 4) (Fin 4) ℚ) r c
    rcases lt_trichotomy r c with hrc | rfl | hcr
    · rw [Matrix.one_apply_ne hrc.ne]
      fin_cases r <;> fin_cases c <;> simp at hrc <;> dsimp
      · exact (hu₆_col 0 1 (by decide)).trans ((hu₅_col 0 1 (by decide)).trans
          ((hu₄_col 0 1 (by decide)).trans ((hu₃_col 0 1 (by decide)).trans
            ((hu₂_col 0 1 (by decide)).trans hu₁_01))))
      · exact (hu₆_col 0 2 (by decide)).trans ((hu₅_col 0 2 (by decide)).trans
          ((hu₄_col 0 2 (by decide)).trans hu₃_02))
      · exact hu₆_03
      · exact (hu₆_col 1 2 (by decide)).trans ((hu₅_col 1 2 (by decide)).trans
          ((hu₄_col 1 2 (by decide)).trans ((hu₃_row 1 2 (by decide)).trans hu₂_12)))
      · exact (hu₆_row 1 3 (by decide)).trans hu₅_13
      · exact (hu₆_row 2 3 (by decide)).trans ((hu₅_row 2 3 (by decide)).trans hu₄_23)
    · rw [Matrix.one_apply_eq]; exact hu₆_d r
    · rw [Matrix.one_apply_ne hcr.ne']; exact abelsGroup_entry_eq_zero_of_lt u₆ hcr
  have hg_eq : g = d * (s₁⁻¹ * (s₂⁻¹ * (s₃⁻¹ * (s₄⁻¹ * (s₅⁻¹ * (s₆⁻¹ * u₆)))))) := by
    simp only [u₆, u₅, u₄, u₃, u₂, u₁, u₀]; group
  rw [hg_eq, hu₆_one, mul_one]
  exact H.mul_mem hdH (H.mul_mem (H.inv_mem (hu01 _ _)) (H.mul_mem (H.inv_mem (hu12 _ _))
    (H.mul_mem (H.inv_mem (hu02 _ _)) (H.mul_mem (H.inv_mem (hu23 _ _))
      (H.mul_mem (H.inv_mem (hu13 _ _)) (H.inv_mem (hu03 _ _)))))))

/-- `AbelsGroup p` is finitely generated (generated by `5` elements). -/
instance instFGAbelsGroup (p : ℕ) [Fact p.Prime] : Group.FG (AbelsGroup p) :=
  Group.fg_iff.mpr ⟨abelsFiveGens p, closure_abelsFiveGens_eq_top p, by simp [abelsFiveGens]⟩

/-- Finite generating subset of `MonoidAlgebra K (AbelsGroup p)` consisting of `1` together with
the five generators of `AbelsGroup p` and their inverses. -/
noncomputable def abelsGenFinset (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] :
    Finset (MonoidAlgebra K (AbelsGroup p)) := by
  classical
  let G5 : Finset (AbelsGroup p) :=
    {abelsDiag₁ p, abelsDiag₂ p,
      abelsUnip p 0 1 (by decide) 1 (one_mem _),
      abelsUnip p 1 2 (by decide) 1 (one_mem _),
      abelsUnip p 2 3 (by decide) 1 (one_mem _)}
  exact insert 1 ((G5 ∪ G5.image (·⁻¹)).image (MonoidAlgebra.of K (AbelsGroup p)))

/-- `1` belongs to `abelsGenFinset K p`. -/
@[simp]
theorem one_mem_abelsGenFinset (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] :
    (1 : MonoidAlgebra K (AbelsGroup p)) ∈ abelsGenFinset K p := by
  classical
  unfold abelsGenFinset
  exact Finset.mem_insert_self 1 _

/-- `abelsGenFinset K p` generates `MonoidAlgebra K (AbelsGroup p)` as a `K`-algebra. -/
theorem adjoin_abelsGenFinset_eq_top (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] :
    Algebra.adjoin K (abelsGenFinset K p : Set (MonoidAlgebra K (AbelsGroup p))) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro x _
  let A₀ : Subalgebra K (MonoidAlgebra K (AbelsGroup p)) :=
    Algebra.adjoin K (abelsGenFinset K p : Set (MonoidAlgebra K (AbelsGroup p)))
  have hof_mem : ∀ g : AbelsGroup p, MonoidAlgebra.of K (AbelsGroup p) g ∈ A₀ := by
    let Sgp : Subgroup (AbelsGroup p) :=
      { carrier := {g : AbelsGroup p | MonoidAlgebra.of K (AbelsGroup p) g ∈ A₀ ∧
          MonoidAlgebra.of K (AbelsGroup p) g⁻¹ ∈ A₀}
        one_mem' := ⟨by rw [map_one]; exact A₀.one_mem,
          by rw [inv_one, map_one]; exact A₀.one_mem⟩
        mul_mem' := fun {a b} ha hb ↦ by
          refine ⟨?_, ?_⟩
          · rw [map_mul]; exact A₀.mul_mem ha.1 hb.1
          · rw [mul_inv_rev, map_mul]; exact A₀.mul_mem hb.2 ha.2
        inv_mem' := fun {a} ha ↦ ⟨ha.2, by simpa using ha.1⟩ }
    have hle : Subgroup.closure (abelsFiveGens p) ≤ Sgp := by
      rw [Subgroup.closure_le]
      intro g hg
      have hmem_pos : MonoidAlgebra.of K (AbelsGroup p) g ∈ abelsGenFinset K p := by
        unfold abelsGenFinset
        refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨g, Finset.mem_union_left _ ?_, rfl⟩)
        simpa [abelsFiveGens] using hg
      have hmem_inv : MonoidAlgebra.of K (AbelsGroup p) g⁻¹ ∈ abelsGenFinset K p := by
        unfold abelsGenFinset
        refine Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨g⁻¹, Finset.mem_union_right _ ?_, rfl⟩)
        refine Finset.mem_image.mpr ⟨g, ?_, rfl⟩
        simpa [abelsFiveGens] using hg
      exact ⟨Algebra.subset_adjoin hmem_pos, Algebra.subset_adjoin hmem_inv⟩
    rw [closure_abelsFiveGens_eq_top p] at hle
    intro g
    exact (hle (Subgroup.mem_top g)).1
  rw [← MonoidAlgebra.sum_coeff_single x, Finsupp.sum]
  refine A₀.sum_mem fun g _ ↦ ?_
  have hsingle : MonoidAlgebra.single g (x.coeff g) =
      x.coeff g • MonoidAlgebra.of K (AbelsGroup p) g := by
    simp [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single]
  rw [hsingle]
  exact A₀.smul_mem (hof_mem g) (x.coeff g)

end GeneratorsAndFG

/-! ### 4. Solvability, Amenability, and Soficity of `AbelsGroup p ⧸ ⟨z⟩` -/

section SolvableAndSofic

/-- Diagonal entries of an element in `(abelsDiagHom p).ker` are all `1`. -/
lemma unitri_diag_eq_one {p : ℕ} [Fact p.Prime] {u : AbelsGroup p}
    (hu : u ∈ (abelsDiagHom p).ker) (k : Fin 4) : u.1.1 k k = 1 := by
  obtain ⟨h1, h2⟩ := (mem_ker_abelsDiagHom_iff p).mp hu
  fin_cases k
  · exact abelsGroup_entry_zero_zero u
  · exact h1
  · exact h2
  · exact abelsGroup_entry_three_three u

/-- Abelianization homomorphism on the unitriangular subgroup `(abelsDiagHom p).ker` reading the
three first-superdiagonal entries `(M₀₁, M₁₂, M₂₃)`. -/
noncomputable def abelsSuperDiagHom (p : ℕ) [Fact p.Prime] :
    (abelsDiagHom p).ker →* Multiplicative ℚ × (Multiplicative ℚ × Multiplicative ℚ) where
  toFun u :=
    (Multiplicative.ofAdd (u.1.1.1 0 1),
      (Multiplicative.ofAdd (u.1.1.1 1 2), Multiplicative.ofAdd (u.1.1.1 2 3)))
  map_one' := by ext <;> rfl
  map_mul' u v := by
    have hu := unitri_diag_eq_one u.2
    have hv := unitri_diag_eq_one v.2
    have h01 : (u.1.1.1 * v.1.1.1) 0 1 = u.1.1.1 0 1 + v.1.1.1 0 1 := by
      rw [Matrix.mul_apply, Fin.sum_univ_four, hu 0, hv 1,
        abelsGroup_entry_eq_zero_of_lt v.1 (by decide : (1 : Fin 4) < 2),
        abelsGroup_entry_eq_zero_of_lt v.1 (by decide : (1 : Fin 4) < 3)]
      ring
    have h12 : (u.1.1.1 * v.1.1.1) 1 2 = u.1.1.1 1 2 + v.1.1.1 1 2 := by
      rw [Matrix.mul_apply, Fin.sum_univ_four, hu 1, hv 2,
        abelsGroup_entry_eq_zero_of_lt u.1 (by decide : (0 : Fin 4) < 1),
        abelsGroup_entry_eq_zero_of_lt v.1 (by decide : (2 : Fin 4) < 3)]
      ring
    have h23 : (u.1.1.1 * v.1.1.1) 2 3 = u.1.1.1 2 3 + v.1.1.1 2 3 := by
      rw [Matrix.mul_apply, Fin.sum_univ_four, hu 2, hv 3,
        abelsGroup_entry_eq_zero_of_lt u.1 (by decide : (0 : Fin 4) < 2),
        abelsGroup_entry_eq_zero_of_lt u.1 (by decide : (1 : Fin 4) < 2)]
      ring
    ext
    · change Multiplicative.toAdd (Multiplicative.ofAdd ((u.1.1.1 * v.1.1.1) 0 1)) = _
      simpa [toAdd_mul] using h01
    · change Multiplicative.toAdd (Multiplicative.ofAdd ((u.1.1.1 * v.1.1.1) 1 2)) = _
      simpa [toAdd_mul] using h12
    · change Multiplicative.toAdd (Multiplicative.ofAdd ((u.1.1.1 * v.1.1.1) 2 3)) = _
      simpa [toAdd_mul] using h23

/-- Evaluation formula for `abelsSuperDiagHom p`. -/
@[simp]
theorem abelsSuperDiagHom_apply {p : ℕ} [Fact p.Prime] (u : (abelsDiagHom p).ker) :
    abelsSuperDiagHom p u =
      (Multiplicative.ofAdd (u.1.1.1 0 1),
        (Multiplicative.ofAdd (u.1.1.1 1 2), Multiplicative.ofAdd (u.1.1.1 2 3))) :=
  (rfl)

/-- Kernel membership criterion for `abelsSuperDiagHom p`. -/
lemma mem_ker_abelsSuperDiagHom_iff {p : ℕ} [Fact p.Prime] {u : (abelsDiagHom p).ker} :
    u ∈ (abelsSuperDiagHom p).ker ↔
      u.1.1.1 0 1 = 0 ∧ u.1.1.1 1 2 = 0 ∧ u.1.1.1 2 3 = 0 := by
  rw [MonoidHom.mem_ker, Prod.ext_iff, Prod.ext_iff]
  simp

/-- Abelian homomorphism on `(abelsSuperDiagHom p).ker` reading the remaining upper-triangular
entries `(M₀₂, M₁₃, M₀₃)`. -/
noncomputable def abelsSecondSuperHom (p : ℕ) [Fact p.Prime] :
    (abelsSuperDiagHom p).ker →* Multiplicative ℚ × (Multiplicative ℚ × Multiplicative ℚ) where
  toFun w :=
    (Multiplicative.ofAdd (w.1.1.1.1 0 2),
      (Multiplicative.ofAdd (w.1.1.1.1 1 3), Multiplicative.ofAdd (w.1.1.1.1 0 3)))
  map_one' := by ext <;> rfl
  map_mul' u v := by
    have hu := unitri_diag_eq_one u.1.2
    have hv := unitri_diag_eq_one v.1.2
    obtain ⟨hu01, hu12, _⟩ := mem_ker_abelsSuperDiagHom_iff.mp u.2
    obtain ⟨_, hv12, hv23⟩ := mem_ker_abelsSuperDiagHom_iff.mp v.2
    have h02 : (u.1.1.1.1 * v.1.1.1.1) 0 2 = u.1.1.1.1 0 2 + v.1.1.1.1 0 2 := by
      rw [Matrix.mul_apply, Fin.sum_univ_four, hu 0, hv 2, hu01, hv12,
        abelsGroup_entry_eq_zero_of_lt v.1.1 (by decide : (2 : Fin 4) < 3)]
      ring
    have h13 : (u.1.1.1.1 * v.1.1.1.1) 1 3 = u.1.1.1.1 1 3 + v.1.1.1.1 1 3 := by
      rw [Matrix.mul_apply, Fin.sum_univ_four, hu 1, hv 3, hu12, hv23,
        abelsGroup_entry_eq_zero_of_lt u.1.1 (by decide : (0 : Fin 4) < 1)]
      ring
    have h03 : (u.1.1.1.1 * v.1.1.1.1) 0 3 = u.1.1.1.1 0 3 + v.1.1.1.1 0 3 := by
      rw [Matrix.mul_apply, Fin.sum_univ_four, hu 0, hv 3, hu01, hv23]
      ring
    ext
    · change Multiplicative.toAdd (Multiplicative.ofAdd ((u.1.1.1.1 * v.1.1.1.1) 0 2)) = _
      simpa [toAdd_mul] using h02
    · change Multiplicative.toAdd (Multiplicative.ofAdd ((u.1.1.1.1 * v.1.1.1.1) 1 3)) = _
      simpa [toAdd_mul] using h13
    · change Multiplicative.toAdd (Multiplicative.ofAdd ((u.1.1.1.1 * v.1.1.1.1) 0 3)) = _
      simpa [toAdd_mul] using h03

/-- Evaluation formula for `abelsSecondSuperHom p`. -/
@[simp]
theorem abelsSecondSuperHom_apply {p : ℕ} [Fact p.Prime] (w : (abelsSuperDiagHom p).ker) :
    abelsSecondSuperHom p w =
      (Multiplicative.ofAdd (w.1.1.1.1 0 2),
        (Multiplicative.ofAdd (w.1.1.1.1 1 3), Multiplicative.ofAdd (w.1.1.1.1 0 3))) :=
  (rfl)

/-- Injectivity of `abelsSecondSuperHom p`. -/
lemma abelsSecondSuperHom_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (abelsSecondSuperHom p) := by
  intro u v huv
  have h02 : u.1.1.1.1 0 2 = v.1.1.1.1 0 2 :=
    congrArg (fun q ↦ Multiplicative.toAdd q.1) huv
  have h13 : u.1.1.1.1 1 3 = v.1.1.1.1 1 3 :=
    congrArg (fun q ↦ Multiplicative.toAdd q.2.1) huv
  have h03 : u.1.1.1.1 0 3 = v.1.1.1.1 0 3 :=
    congrArg (fun q ↦ Multiplicative.toAdd q.2.2) huv
  obtain ⟨hu01, hu12, hu23⟩ := mem_ker_abelsSuperDiagHom_iff.mp u.2
  obtain ⟨hv01, hv12, hv23⟩ := mem_ker_abelsSuperDiagHom_iff.mp v.2
  apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Units.ext
  ext r c
  rcases lt_trichotomy r c with hrc | rfl | hcr
  · fin_cases r <;> fin_cases c <;> simp at hrc <;> dsimp
    · exact hu01.trans hv01.symm
    · exact h02
    · exact h03
    · exact hu12.trans hv12.symm
    · exact h13
    · exact hu23.trans hv23.symm
  · exact (unitri_diag_eq_one u.1.2 r).trans (unitri_diag_eq_one v.1.2 r).symm
  · exact (abelsGroup_entry_eq_zero_of_lt u.1.1 hcr).trans
      (abelsGroup_entry_eq_zero_of_lt v.1.1 hcr).symm

/-- `AbelsGroup p` is solvable (of derived length at most `3`). -/
instance instIsSolvableAbelsGroup (p : ℕ) [Fact p.Prime] :
    Group.IsSolvable (AbelsGroup p) := by
  have hcomm_U2 : ∀ a b : (abelsSuperDiagHom p).ker, a * b = b * a := fun a b ↦
    abelsSecondSuperHom_injective p <| by
      rw [map_mul, map_mul, mul_comm]
  let _ : CommGroup (abelsSuperDiagHom p).ker :=
    { (inferInstance : Group (abelsSuperDiagHom p).ker) with mul_comm := hcomm_U2 }
  have _ : Group.IsSolvable (abelsDiagHom p).ker :=
    Group.isSolvable_of_ker_le_range (abelsSuperDiagHom p).ker.subtype (abelsSuperDiagHom p)
      (by simp)
  exact Group.isSolvable_of_ker_le_range (abelsDiagHom p).ker.subtype (abelsDiagHom p) (by simp)

/-- `AbelsGroup p` is amenable under the discrete topology, via its three-step abelian
filtration `(abelsSuperDiagHom p).ker ⊴ (abelsDiagHom p).ker ⊴ AbelsGroup p`. -/
private lemma amenable_abelsGroup_discrete (p : ℕ) [Fact p.Prime] :
    @TauCeti.Amenable (AbelsGroup p) _ ⊥ (by
      let _ : TopologicalSpace (AbelsGroup p) := ⊥
      have _ : DiscreteTopology (AbelsGroup p) := discreteTopology_bot _
      infer_instance) := by
  let _ : TopologicalSpace (AbelsGroup p) := ⊥
  have _ : DiscreteTopology (AbelsGroup p) := discreteTopology_bot _
  let _ : TopologicalSpace (abelsDiagHom p).ker := ⊥
  have _ : DiscreteTopology (abelsDiagHom p).ker := discreteTopology_bot _
  let _ : TopologicalSpace (abelsSuperDiagHom p).ker := ⊥
  have _ : DiscreteTopology (abelsSuperDiagHom p).ker := discreteTopology_bot _
  let _ : TopologicalSpace (Multiplicative (ℤ × ℤ)) := ⊥
  have _ : DiscreteTopology (Multiplicative (ℤ × ℤ)) := discreteTopology_bot _
  let _ : TopologicalSpace (Multiplicative ℚ × (Multiplicative ℚ × Multiplicative ℚ)) := ⊥
  have _ : DiscreteTopology (Multiplicative ℚ × (Multiplicative ℚ × Multiplicative ℚ)) :=
    discreteTopology_bot _
  have hcomm_U2 : ∀ a b : (abelsSuperDiagHom p).ker, a * b = b * a := fun a b ↦
    abelsSecondSuperHom_injective p <| by
      rw [map_mul, map_mul, mul_comm]
  let _ : CommGroup (abelsSuperDiagHom p).ker :=
    { (inferInstance : Group (abelsSuperDiagHom p).ker) with mul_comm := hcomm_U2 }
  have _ : TauCeti.Amenable (abelsSuperDiagHom p).ker := TauCeti.Amenable.of_commGroup
  have _ : TauCeti.Amenable (Multiplicative ℚ × (Multiplicative ℚ × Multiplicative ℚ)) :=
    TauCeti.Amenable.of_commGroup
  have _ : TauCeti.Amenable (abelsDiagHom p).ker :=
    TauCeti.Amenable.of_ker_le_range (abelsSuperDiagHom p).ker.subtype (abelsSuperDiagHom p)
      (by simp)
  have _ : TauCeti.Amenable (Multiplicative (ℤ × ℤ)) := TauCeti.Amenable.of_commGroup
  exact TauCeti.Amenable.of_ker_le_range (abelsDiagHom p).ker.subtype (abelsDiagHom p) (by simp)

/-- `AbelsGroup p` is amenable under any topological group structure (including the discrete
topology and the subspace topology inherited from `GL (Fin 4) ℚ`). -/
theorem amenable_abelsGroup (p : ℕ) [Fact p.Prime]
    {t : TopologicalSpace (AbelsGroup p)} [@IsTopologicalGroup (AbelsGroup p) t _] :
    @TauCeti.Amenable (AbelsGroup p) _ t _ :=
  @TauCeti.Amenable.of_le (AbelsGroup p) _ ⊥ t (by
      let _ : TopologicalSpace (AbelsGroup p) := ⊥
      have _ : DiscreteTopology (AbelsGroup p) := discreteTopology_bot _
      infer_instance) _ bot_le (amenable_abelsGroup_discrete p)

/-- `AbelsGroup p` admits counting-measure Følner sets. -/
theorem hasFoelnerSets_abelsGroup (p : ℕ) [Fact p.Prime] :
    TauCeti.HasFoelnerSets (AbelsGroup p) := by
  let _ : TopologicalSpace (AbelsGroup p) := ⊥
  have _ : DiscreteTopology (AbelsGroup p) := discreteTopology_bot _
  have _ : TauCeti.Amenable (AbelsGroup p) := amenable_abelsGroup p
  exact TauCeti.Amenable.hasFoelnerSets

/-- For every field `K` and prime `p`, the group algebra `MonoidAlgebra K (AbelsGroup p)` is an
amenable `K`-algebra. -/
theorem isAmenableAlgebra_monoidAlgebra_abelsGroup (K : Type*) [Field K] (p : ℕ)
    [Fact p.Prime] : IsAmenableAlgebra K (MonoidAlgebra K (AbelsGroup p)) := by
  let _ : TopologicalSpace (AbelsGroup p) := ⊥
  have _ : DiscreteTopology (AbelsGroup p) := discreteTopology_bot _
  have _ : TauCeti.Amenable (AbelsGroup p) := amenable_abelsGroup p
  exact isAmenableAlgebra_monoidAlgebra K (AbelsGroup p)

/-- The central quotient `AbelsGroup p ⧸ Subgroup.zpowers (abelsCenterOne p)` is amenable under
the discrete topology and admits Følner sets. -/
theorem hasFoelnerSets_quotient_abelsCenterOne (p : ℕ) [Fact p.Prime] :
    TauCeti.HasFoelnerSets (AbelsGroup p ⧸ Subgroup.zpowers (abelsCenterOne p)) := by
  let _ : TopologicalSpace (AbelsGroup p) := ⊥
  have _ : DiscreteTopology (AbelsGroup p) := discreteTopology_bot _
  have _ : DiscreteTopology (AbelsGroup p ⧸ Subgroup.zpowers (abelsCenterOne p)) :=
    ⟨eq_bot_iff.mpr fun _ _ ↦ isOpen_coinduced.mpr (isOpen_discrete _)⟩
  have _ : TauCeti.Amenable (AbelsGroup p) := amenable_abelsGroup p
  have _ : TauCeti.Amenable (AbelsGroup p ⧸ Subgroup.zpowers (abelsCenterOne p)) :=
    ((TauCeti.amenable_iff_subgroup_quotient (Subgroup.zpowers (abelsCenterOne p))).mp
      (amenable_abelsGroup p)).2
  exact TauCeti.Amenable.hasFoelnerSets

/-- The central quotient `AbelsGroup p ⧸ Subgroup.zpowers (abelsCenterOne p)` is sofic. -/
theorem isSofic_quotient_abelsCenterOne (p : ℕ) [Fact p.Prime] :
    Group.IsSofic (AbelsGroup p ⧸ Subgroup.zpowers (abelsCenterOne p)) :=
  Group.isSofic_of_hasFoelnerSets (hasFoelnerSets_quotient_abelsCenterOne p)

/-- Sofic group instance on `AbelsGroup p ⧸ Subgroup.zpowers (abelsCenterOne p)`. -/
instance instIsSoficQuotientAbelsCenterOne (p : ℕ) [Fact p.Prime] :
    Group.IsSofic (AbelsGroup p ⧸ Subgroup.zpowers (abelsCenterOne p)) :=
  isSofic_quotient_abelsCenterOne p

end SolvableAndSofic

end Papers.arxiv_2602_05039
