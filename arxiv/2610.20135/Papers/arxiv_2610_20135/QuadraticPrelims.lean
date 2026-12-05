module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koustav Banerjee, Manosij Ghosh Dastidar,
   "Conguences for Odd Unimodal Sequences and a Problem of Bringmann And Lovejoy",
   arXiv:2610.20135v1, https://arxiv.org/abs/2610.20135v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_20135.Defs
public import PaperLib.NumberTheory.QSeries.TwoDissection

import PaperLib.NumberTheory.QuadraticForm.BinaryRepresentation.DivisorSum
import PaperLib.NumberTheory.QuadraticForm.BinaryRepresentation.Prime

/-!
# Quadratic Form and $q$-Series Preliminaries for Odd Unimodal Sequences

Formalization of the preliminary lemmas of Section 2 (`\label{lem4}`, `\label{lem5}`) and
Section 3 (`\eqref{eqn7}`, `\eqref{eqn7a}`) of
`UnimodalcongruenceBL.tex` (`arXiv:2610.20135`):

* `lem5`: Jacobi's two-square divisor-sum identity `r₂(n) = 4 ∑_{d ∣ n} χ_{-4}(d)` for `n ≥ 1`.
* `lem4` and `lem4_of_commRing`: twisted divisor-sum generating function identity
  `E(q^2)^2 E(q^6)^2 / (E(q) E(q^3)) = ∑_{n ≥ 0} D_3(2n + 1) q^n`.
* `card_X3_eq` and `odd_D3_iff`: representation count `#X_3(k)` and parity characterization
  `Odd (D_3(k)) ↔ IsSquare k` for `3 ∤ k`.

## Main declarations

* `lem5`: two-square representation formula for `r2`.
* `D3_nonneg`, `lem4`, `lem4_of_commRing`, `card_X3_eq`, `odd_D3_iff`: generating series,
  representation counts, and parity criterion for `D3`.

## Source correspondence

Section 2 (`\label{lem4}`, `\label{lem5}`) and Section 3 (`\eqref{eqn7}`, `\eqref{eqn7a}`) of
`UnimodalcongruenceBL.tex` (`arXiv:2610.20135`).
-/

@[expose] public section

namespace Papers.arxiv_2610_20135

open PowerSeries QAnalogue TauCeti TauCeti.BinaryQuadraticForm
open scoped PowerSeries.WithPiTopology NumberTheorySymbols

/-! ### Part 1: Kronecker-Symbol Bridges and Lemma 5 (`r_2(n)`) -/

private theorem kroneckerSym_neg_four_two : kroneckerSym (-4) 2 = 0 := by
  rw [kroneckerSym_two_right]; decide

private theorem kroneckerSym_neg_four_three : kroneckerSym (-4) 3 = -1 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, kroneckerSym_eq_legendreSym (-4) 3 (by decide)]
  exact (legendreSym.eq_neg_one_iff 3).mpr (by decide)

private theorem kroneckerSym_neg_three_two : kroneckerSym (-3) 2 = -1 := by
  rw [kroneckerSym_two_right]; decide

private theorem kroneckerSym_neg_four_eq_chiNeg4 (d : ℕ) :
    kroneckerSym (-4) d = chiNeg4 d := by
  have hmod : kroneckerSym (-4) (d : ℤ) = kroneckerSym (-4) ((d : ℤ) % 4) := by
    simpa [Int.emod_neg] using kroneckerSym_mod_right (D := -4) (Or.inl (by decide)) (d : ℤ)
  rw [hmod, show ((d : ℤ) % 4) = ((d % 4 : ℕ) : ℤ) by push_cast; rfl, chiNeg4_def]
  have hd4 : d % 4 < 4 := Nat.mod_lt d (by decide)
  interval_cases h : d % 4
  · rw [ite_eq_left_iff.mpr (by omega)]; exact kroneckerSym_zero_right (-4)
  · rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
    exact kroneckerSym_one_right (-4)
  · rw [ite_eq_left_iff.mpr (by omega)]; exact kroneckerSym_neg_four_two
  · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    exact kroneckerSym_neg_four_three

private theorem kroneckerSym_neg_three_eq_chiNeg3 (d : ℕ) :
    kroneckerSym (-3) d = chiNeg3 d := by
  have hmod : kroneckerSym (-3) (d : ℤ) = kroneckerSym (-3) ((d : ℤ) % 3) := by
    simpa [Int.emod_neg] using kroneckerSym_mod_right (D := -3) (Or.inr (by decide)) (d : ℤ)
  rw [hmod, show ((d : ℤ) % 3) = ((d % 3 : ℕ) : ℤ) by push_cast; rfl, chiNeg3_def]
  have hd3 : d % 3 < 3 := Nat.mod_lt d (by decide)
  interval_cases h : d % 3
  · rw [ite_eq_left_iff.mpr (by omega)]; exact kroneckerSym_zero_right (-3)
  · rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
    exact kroneckerSym_one_right (-3)
  · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    exact kroneckerSym_neg_three_two

private theorem r2_eq_reprCount_mk_one_zero_one (n : ℕ) :
    r2 n = (⟨1, 0, 1⟩ : BinaryQuadraticForm ℤ).reprCount n := by
  have ha : 0 < (⟨1, 0, 1⟩ : BinaryQuadraticForm ℤ).a := by decide
  have hD : (⟨1, 0, 1⟩ : BinaryQuadraticForm ℤ).discrim < 0 := by
    norm_num [discrim_def, _root_.discrim]
  rw [r2_def, reprCount_def]
  congr 1; ext ⟨x, y⟩
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc,
    mem_reprShell_iff_of_posDef ha hD, eval_def]
  dsimp only
  refine ⟨fun ⟨_, hxy⟩ ↦ by linarith, fun hxy ↦ ⟨⟨?_, ?_⟩, by linarith⟩⟩
  · have hx2 : x ^ 2 ≤ (n : ℤ) := by nlinarith [sq_nonneg y]
    rcases eq_or_ne n 0 with rfl | hn0
    · have : x = 0 := sq_eq_zero_iff.mp (le_antisymm hx2 (sq_nonneg x)); subst this; simp
    · have : (1 : ℤ) ≤ n := by omega
      exact ⟨by nlinarith, by nlinarith⟩
  · have hy2 : y ^ 2 ≤ (n : ℤ) := by nlinarith [sq_nonneg x]
    rcases eq_or_ne n 0 with rfl | hn0
    · have : y = 0 := sq_eq_zero_iff.mp (le_antisymm hy2 (sq_nonneg y)); subst this; simp
    · have : (1 : ℤ) ≤ n := by omega
      exact ⟨by nlinarith, by nlinarith⟩

/-- Lemma 5 (`\label{lem5}`): for every `n ≥ 1`, `r₂(n) = 4 ∑_{d ∣ n} χ_{-4}(d)`. -/
theorem lem5 {n : ℕ} (hn : 1 ≤ n) :
    (r2 n : ℤ) = 4 * ∑ d ∈ n.divisors, chiNeg4 d := by
  rw [r2_eq_reprCount_mk_one_zero_one n, reprCount_mk_one_zero_one hn]
  congr 1; refine Finset.sum_congr rfl fun d _ ↦ kroneckerSym_neg_four_eq_chiNeg4 d

/-! ### Part 2: Twisted Divisor Sum `D_3`, Lemma 4, Representation Count, and Parity -/

private theorem reprCount_mk_one_one_one_eq_six_mul_D3 {m : ℕ} (hm : 1 ≤ m) :
    ((⟨1, 1, 1⟩ : BinaryQuadraticForm ℤ).reprCount m : ℤ) = 6 * D3 m := by
  rw [reprCount_mk_one_one_one hm, D3_def]
  congr 1; refine Finset.sum_congr rfl fun d _ ↦ kroneckerSym_neg_three_eq_chiNeg3 d

/-- Nonnegativity of `D_3(m)` for every `m : ℕ`. -/
theorem D3_nonneg (m : ℕ) : 0 ≤ D3 m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [D3_def]
  · have h := reprCount_mk_one_one_one_eq_six_mul_D3 (Nat.pos_of_ne_zero hm0)
    omega

private def intBox (B : ℤ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B

private theorem int_abs_le_of_sq_le {N : ℕ} {x : ℤ} (hx : x ^ 2 ≤ (N : ℤ)) :
    -(N : ℤ) ≤ x ∧ x ≤ (N : ℤ) := by
  rcases eq_or_ne N 0 with rfl | hN
  · have : x = 0 := sq_eq_zero_iff.mp (le_antisymm hx (sq_nonneg x)); subst this; simp
  · have : (1 : ℤ) ≤ N := by omega
    exact ⟨by nlinarith, by nlinarith⟩

private theorem card_sq_add_three_sq_eq_two_mul_D3 (n : ℕ) :
    (((intBox (2 * n + 1)).filter fun p : ℤ × ℤ ↦
      p.1 ^ 2 + 3 * p.2 ^ 2 = (2 * n + 1 : ℕ)).card : ℤ) = 2 * D3 (2 * n + 1) := by
  set M : ℕ := 2 * n + 1
  have hM_pos : 0 < M := by dsimp [M]; omega
  have ha : 0 < (⟨1, 1, 1⟩ : BinaryQuadraticForm ℤ).a := by decide
  have hD : (⟨1, 1, 1⟩ : BinaryQuadraticForm ℤ).discrim < 0 := by
    norm_num [discrim_def, _root_.discrim]
  set S_eis := (intBox M).filter fun p : ℤ × ℤ ↦ p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = (M : ℤ)
  have hS_eis_card : (S_eis.card : ℤ) = 6 * D3 M := by
    rw [← reprCount_mk_one_one_one_eq_six_mul_D3 hM_pos, reprCount_def]
    congr 2; ext ⟨u, v⟩
    rw [Finset.mem_filter, intBox, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc,
      mem_reprShell_iff_of_posDef ha hD, eval_def]
    dsimp only
    refine ⟨fun ⟨_, huv⟩ ↦ by linarith, fun huv ↦ ⟨⟨?_, ?_⟩, by linarith⟩⟩
    · have h4' : (2 * v + u) ^ 2 + 3 * u ^ 2 = 4 * (M : ℤ) := by linarith
      have hu2 : u ^ 2 ≤ (M : ℤ) ^ 2 := by
        have h3 : 3 * u ^ 2 ≤ 4 * (M : ℤ) := by nlinarith [sq_nonneg (2 * v + u)]
        have hM1 : (1 : ℤ) ≤ M := by exact_mod_cast hM_pos
        rcases le_or_gt 4 (M : ℤ) with hM4 | hM4
        · nlinarith
        · interval_cases hMv : (M : ℤ) <;> nlinarith
      exact ⟨by nlinarith, by nlinarith⟩
    · have h4 : (2 * u + v) ^ 2 + 3 * v ^ 2 = 4 * (M : ℤ) := by linarith
      have hv2 : v ^ 2 ≤ (M : ℤ) ^ 2 := by
        have h3 : 3 * v ^ 2 ≤ 4 * (M : ℤ) := by nlinarith [sq_nonneg (2 * u + v)]
        have hM1 : (1 : ℤ) ≤ M := by exact_mod_cast hM_pos
        rcases le_or_gt 4 (M : ℤ) with hM4 | hM4
        · nlinarith
        · interval_cases hMv : (M : ℤ) <;> nlinarith
      exact ⟨by nlinarith, by nlinarith⟩
  set S₀ := S_eis.filter fun p : ℤ × ℤ ↦ Even p.2
  set S₁ := S_eis.filter fun p : ℤ × ℤ ↦ Even p.1
  set S₂ := S_eis.filter fun p : ℤ × ℤ ↦ ¬ Even p.1 ∧ ¬ Even p.2
  have hmem_S_eis : ∀ {u v : ℤ}, u ^ 2 + u * v + v ^ 2 = (M : ℤ) → (u, v) ∈ S_eis := by
    intro u v huv
    rw [Finset.mem_filter, intBox, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    have hM1 : (1 : ℤ) ≤ M := by exact_mod_cast hM_pos
    have h4 : (2 * u + v) ^ 2 + 3 * v ^ 2 = 4 * (M : ℤ) := by linarith
    have h4' : (2 * v + u) ^ 2 + 3 * u ^ 2 = 4 * (M : ℤ) := by linarith
    have hu2 : u ^ 2 ≤ (M : ℤ) ^ 2 := by
      have h3 : 3 * u ^ 2 ≤ 4 * (M : ℤ) := by nlinarith [sq_nonneg (2 * v + u)]
      rcases le_or_gt 4 (M : ℤ) with hM4 | hM4
      · nlinarith
      · interval_cases hMv : (M : ℤ) <;> nlinarith
    have hv2 : v ^ 2 ≤ (M : ℤ) ^ 2 := by
      have h3 : 3 * v ^ 2 ≤ 4 * (M : ℤ) := by nlinarith [sq_nonneg (2 * u + v)]
      rcases le_or_gt 4 (M : ℤ) with hM4 | hM4
      · nlinarith
      · interval_cases hMv : (M : ℤ) <;> nlinarith
    exact ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, huv⟩
  have hS₁_eq : S₁.card = S₀.card := by
    refine Finset.card_nbij' (fun p ↦ (-p.1 - p.2, p.1)) (fun p ↦ (p.2, -p.1 - p.2))
      ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_coe, Finset.mem_filter, S₁, S₀] at hp ⊢
      have hp_eq := (Finset.mem_filter.mp hp.1).2
      exact ⟨hmem_S_eis (by linarith), hp.2⟩
    · intro p hp; simp only [Finset.mem_coe, Finset.mem_filter, S₁, S₀] at hp ⊢
      have hp_eq := (Finset.mem_filter.mp hp.1).2
      exact ⟨hmem_S_eis (by linarith), hp.2⟩
    · intro p _; dsimp only; exact Prod.ext (by omega) (by omega)
    · intro p _; dsimp only; exact Prod.ext (by omega) (by omega)
  have hS₂_eq : S₂.card = S₀.card := by
    refine Finset.card_nbij' (fun p ↦ (p.2, -p.1 - p.2)) (fun p ↦ (-p.1 - p.2, p.1))
      ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_coe, Finset.mem_filter, S₂, S₀] at hp ⊢
      have hp_eq := (Finset.mem_filter.mp hp.1).2
      refine ⟨hmem_S_eis (by linarith), ?_⟩
      obtain ⟨a, ha⟩ := Int.not_even_iff_odd.mp hp.2.1
      obtain ⟨b, hb⟩ := Int.not_even_iff_odd.mp hp.2.2
      exact ⟨-a - b - 1, by omega⟩
    · intro p hp; simp only [Finset.mem_coe, Finset.mem_filter, S₂, S₀] at hp ⊢
      have hp_eq := (Finset.mem_filter.mp hp.1).2
      refine ⟨hmem_S_eis (by linarith), ?_⟩
      have hoddM : Odd (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2) := by
        rw [hp_eq]; exact ⟨(n : ℤ), by dsimp [M]⟩
      obtain ⟨r, hr⟩ := hp.2
      have hodd1 : Odd p.1 := by
        rw [← Int.not_even_iff_odd]; rintro ⟨s, hs⟩
        obtain ⟨t, ht⟩ := hoddM
        have hev : Even (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2) := by
          rw [hs, hr]; exact ⟨2 * s ^ 2 + 2 * s * r + 2 * r ^ 2, by ring⟩
        obtain ⟨u, hu⟩ := hev; omega
      obtain ⟨s, hs⟩ := hodd1
      exact ⟨fun ⟨t, ht⟩ ↦ by omega, fun ⟨t, ht⟩ ↦ by omega⟩
    · intro p _; dsimp only; exact Prod.ext (by omega) (by omega)
    · intro p _; dsimp only; exact Prod.ext (by omega) (by omega)
  have hpart : S_eis = S₀ ∪ (S₁ ∪ S₂) := by
    ext ⟨u, v⟩; simp only [Finset.mem_union, Finset.mem_filter, S₀, S₁, S₂]
    refine ⟨fun h ↦ ?_, by rintro (h | h | h) <;> exact h.1⟩
    by_cases hv : Even v
    · exact Or.inl ⟨h, hv⟩
    · by_cases hu : Even u
      · exact Or.inr (Or.inl ⟨h, hu⟩)
      · exact Or.inr (Or.inr ⟨h, hu, hv⟩)
  have hdisj1 : Disjoint S₀ (S₁ ∪ S₂) := by
    rw [Finset.disjoint_left]; intro ⟨u, v⟩ h0 h12
    simp only [Finset.mem_union, Finset.mem_filter, S₀, S₁, S₂] at h0 h12
    have h0_eq := (Finset.mem_filter.mp h0.1).2
    have hoddM : Odd (u ^ 2 + u * v + v ^ 2) := by
      rw [h0_eq]; exact ⟨(n : ℤ), by dsimp [M]⟩
    rcases h12 with h1 | h2
    · obtain ⟨a, ha⟩ := h0.2; obtain ⟨b, hb⟩ := h1.2; obtain ⟨t, ht⟩ := hoddM
      have hev : Even (u ^ 2 + u * v + v ^ 2) := by
        rw [ha, hb]; exact ⟨2 * b ^ 2 + 2 * b * a + 2 * a ^ 2, by ring⟩
      obtain ⟨w, hw⟩ := hev; omega
    · exact h2.2.2 h0.2
  have hdisj2 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]; intro ⟨u, v⟩ h1 h2
    simp only [Finset.mem_filter, S₁, S₂] at h1 h2; exact h2.2.1 h1.2
  have hS₀_card : S₀.card =
      ((intBox M).filter fun p : ℤ × ℤ ↦ p.1 ^ 2 + 3 * p.2 ^ 2 = (M : ℤ)).card := by
    symm; refine Finset.card_nbij' (fun q ↦ (q.1 - q.2, 2 * q.2))
      (fun p ↦ (p.1 + p.2 / 2, p.2 / 2)) ?_ ?_ ?_ ?_
    · intro q hq; simp only [Finset.mem_coe, Finset.mem_filter, S₀] at hq ⊢
      have heq : (q.1 - q.2) ^ 2 + (q.1 - q.2) * (2 * q.2) + (2 * q.2) ^ 2 = (M : ℤ) := by
        linarith [hq.2]
      exact ⟨hmem_S_eis heq, ⟨q.2, by ring⟩⟩
    · intro p hp; simp only [Finset.mem_coe, Finset.mem_filter, S₀, intBox,
        Finset.mem_product, Finset.mem_Icc] at hp ⊢
      obtain ⟨y, hy⟩ := hp.2; have hy_eq : p.2 / 2 = y := by omega
      have hsub := (Finset.mem_filter.mp hp.1).2; rw [show p.2 = 2 * y by omega] at hsub
      have heq : (p.1 + y) ^ 2 + 3 * y ^ 2 = (M : ℤ) := by linarith
      rw [hy_eq]
      exact ⟨⟨int_abs_le_of_sq_le (by nlinarith [sq_nonneg y]),
        int_abs_le_of_sq_le (by nlinarith [sq_nonneg (p.1 + y)])⟩, heq⟩
    · intro q _; dsimp only; exact Prod.ext (by omega) (by omega)
    · intro p hp; simp only [Finset.mem_coe, Finset.mem_filter, S₀] at hp
      obtain ⟨y, hy⟩ := hp.2; dsimp only; exact Prod.ext (by omega) (by omega)
  have htotal : S_eis.card = 3 * S₀.card := by
    rw [hpart, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
      hS₁_eq, hS₂_eq]; ring
  rw [show (2 * (n : ℤ) + 1) = (M : ℤ) by dsimp [M], ← hS₀_card]
  omega

private theorem card_odd_sq_add_three_sq_eq_D3 (n : ℕ) :
    (((Finset.Icc 1 (8 * n + 4) ×ˢ Finset.Icc 1 (8 * n + 4)).filter fun p : ℕ × ℕ ↦
      Odd p.1 ∧ Odd p.2 ∧ p.1 ^ 2 + 3 * p.2 ^ 2 = 8 * n + 4).card : ℤ) = D3 (2 * n + 1) := by
  set M : ℕ := 2 * n + 1
  set K : ℕ := 8 * n + 4
  set S_sol := (intBox M).filter fun q : ℤ × ℤ ↦ q.1 ^ 2 + 3 * q.2 ^ 2 = (M : ℤ)
  set S_odd := (Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter fun p : ℕ × ℕ ↦
    Odd p.1 ∧ Odd p.2 ∧ p.1 ^ 2 + 3 * p.2 ^ 2 = K
  have hfiber : ∀ p ∈ S_odd,
      (S_sol.filter fun q : ℤ × ℤ ↦
        ((q.1 - 3 * q.2).natAbs, (q.1 + q.2).natAbs) = p).card = 2 := by
    intro ⟨u, v⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S_odd] at hp
    obtain ⟨⟨⟨hu1, _⟩, ⟨hv1, _⟩⟩, hu_odd, hv_odd, huv⟩ := hp
    have hu_pos : (1 : ℤ) ≤ u := by exact_mod_cast hu1
    have hv_pos : (1 : ℤ) ≤ v := by exact_mod_cast hv1
    have h4 : (3 * (v : ℤ) + u) % 4 = 0 ∨ (3 * (v : ℤ) - u) % 4 = 0 := by
      obtain ⟨a, rfl⟩ := hu_odd; obtain ⟨b, rfl⟩ := hv_odd; push_cast; omega
    by_cases hmod : (3 * (v : ℤ) + u) % 4 = 0
    · set x₀ : ℤ := (3 * (v : ℤ) + u) / 4; set y₀ : ℤ := ((v : ℤ) - u) / 4
      have hx₀ : 4 * x₀ = 3 * (v : ℤ) + u := by omega
      have hy₀ : 4 * y₀ = (v : ℤ) - u := by omega
      have hsol₀ : (x₀, y₀) ∈ S_sol := by
        rw [Finset.mem_filter, intBox, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        have heq : x₀ ^ 2 + 3 * y₀ ^ 2 = (M : ℤ) := by
          have huvz : (u : ℤ) ^ 2 + 3 * (v : ℤ) ^ 2 = 4 * (M : ℤ) := by
            have : (u ^ 2 + 3 * v ^ 2 : ℕ) = 4 * M := by dsimp [M, K] at huv ⊢; omega
            exact_mod_cast this
          nlinarith
        exact ⟨⟨int_abs_le_of_sq_le (by nlinarith [sq_nonneg y₀]),
          int_abs_le_of_sq_le (by nlinarith [sq_nonneg x₀])⟩, heq⟩
      have hsol₁ : (-x₀, -y₀) ∈ S_sol := by
        rw [Finset.mem_filter, intBox, Finset.mem_product, Finset.mem_Icc,
          Finset.mem_Icc] at hsol₀ ⊢
        exact ⟨⟨by omega, by omega⟩, by linear_combination hsol₀.2⟩
      have hset : S_sol.filter (fun q : ℤ × ℤ ↦
            ((q.1 - 3 * q.2).natAbs, (q.1 + q.2).natAbs) = (u, v)) =
          {(x₀, y₀), (-x₀, -y₀)} := by
        ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Prod.ext_iff]
        refine ⟨fun ⟨_, h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
        · have ha : x - 3 * y = (u : ℤ) ∨ x - 3 * y = -(u : ℤ) := by
            rcases Int.natAbs_eq (x - 3 * y) with h | h <;> [left; right] <;> omega
          have hb : x + y = (v : ℤ) ∨ x + y = -(v : ℤ) := by
            rcases Int.natAbs_eq (x + y) with h | h <;> [left; right] <;> omega
          have h4y : 4 * y = (x + y) - (x - 3 * y) := by ring
          obtain ⟨a, rfl⟩ := hu_odd; obtain ⟨b, rfl⟩ := hv_odd
          rcases ha with ha | ha <;> rcases hb with hb | hb
          · left; exact ⟨by omega, by omega⟩
          · exfalso; push_cast at hmod ha hb; omega
          · exfalso; push_cast at hmod ha hb; omega
          · right; exact ⟨by omega, by omega⟩
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨hsol₀, ?_, ?_⟩
            · rw [show x₀ - 3 * y₀ = (u : ℤ) by omega]; exact Int.natAbs_natCast u
            · rw [show x₀ + y₀ = (v : ℤ) by omega]; exact Int.natAbs_natCast v
          · refine ⟨hsol₁, ?_, ?_⟩
            · rw [show -x₀ - 3 * -y₀ = -(u : ℤ) by omega, Int.natAbs_neg]
              exact Int.natAbs_natCast u
            · rw [show -x₀ + -y₀ = -(v : ℤ) by omega, Int.natAbs_neg]
              exact Int.natAbs_natCast v
      rw [hset, Finset.card_pair]
      intro heq; have h1 := (Prod.mk.inj heq).1; have h2 := (Prod.mk.inj heq).2
      have hM := (Finset.mem_filter.mp hsol₀).2
      rw [show x₀ = 0 by omega, show y₀ = 0 by omega] at hM
      dsimp [M] at hM; omega
    · have hmod' : (3 * (v : ℤ) - u) % 4 = 0 := h4.resolve_left hmod
      set x₀ : ℤ := (3 * (v : ℤ) - u) / 4; set y₀ : ℤ := ((v : ℤ) + u) / 4
      have hx₀ : 4 * x₀ = 3 * (v : ℤ) - u := by omega
      have hy₀ : 4 * y₀ = (v : ℤ) + u := by omega
      have hsol₀ : (x₀, y₀) ∈ S_sol := by
        rw [Finset.mem_filter, intBox, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        have heq : x₀ ^ 2 + 3 * y₀ ^ 2 = (M : ℤ) := by
          have huvz : (u : ℤ) ^ 2 + 3 * (v : ℤ) ^ 2 = 4 * (M : ℤ) := by
            have : (u ^ 2 + 3 * v ^ 2 : ℕ) = 4 * M := by dsimp [M, K] at huv ⊢; omega
            exact_mod_cast this
          nlinarith
        exact ⟨⟨int_abs_le_of_sq_le (by nlinarith [sq_nonneg y₀]),
          int_abs_le_of_sq_le (by nlinarith [sq_nonneg x₀])⟩, heq⟩
      have hsol₁ : (-x₀, -y₀) ∈ S_sol := by
        rw [Finset.mem_filter, intBox, Finset.mem_product, Finset.mem_Icc,
          Finset.mem_Icc] at hsol₀ ⊢
        exact ⟨⟨by omega, by omega⟩, by linear_combination hsol₀.2⟩
      have hset : S_sol.filter (fun q : ℤ × ℤ ↦
            ((q.1 - 3 * q.2).natAbs, (q.1 + q.2).natAbs) = (u, v)) =
          {(x₀, y₀), (-x₀, -y₀)} := by
        ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Prod.ext_iff]
        refine ⟨fun ⟨_, h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
        · have ha : x - 3 * y = (u : ℤ) ∨ x - 3 * y = -(u : ℤ) := by
            rcases Int.natAbs_eq (x - 3 * y) with h | h <;> [left; right] <;> omega
          have hb : x + y = (v : ℤ) ∨ x + y = -(v : ℤ) := by
            rcases Int.natAbs_eq (x + y) with h | h <;> [left; right] <;> omega
          have h4y : 4 * y = (x + y) - (x - 3 * y) := by ring
          obtain ⟨a, rfl⟩ := hu_odd; obtain ⟨b, rfl⟩ := hv_odd
          rcases ha with ha | ha <;> rcases hb with hb | hb
          · exfalso; push_cast at hmod' ha hb; omega
          · right; exact ⟨by omega, by omega⟩
          · left; exact ⟨by omega, by omega⟩
          · exfalso; push_cast at hmod' ha hb; omega
        · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · refine ⟨hsol₀, ?_, ?_⟩
            · rw [show x₀ - 3 * y₀ = -(u : ℤ) by omega, Int.natAbs_neg]
              exact Int.natAbs_natCast u
            · rw [show x₀ + y₀ = (v : ℤ) by omega]; exact Int.natAbs_natCast v
          · refine ⟨hsol₁, ?_, ?_⟩
            · rw [show -x₀ - 3 * -y₀ = (u : ℤ) by omega]; exact Int.natAbs_natCast u
            · rw [show -x₀ + -y₀ = -(v : ℤ) by omega, Int.natAbs_neg]
              exact Int.natAbs_natCast v
      rw [hset, Finset.card_pair]
      intro heq; have h1 := (Prod.mk.inj heq).1; have h2 := (Prod.mk.inj heq).2
      have hM := (Finset.mem_filter.mp hsol₀).2
      rw [show x₀ = 0 by omega, show y₀ = 0 by omega] at hM
      dsimp [M] at hM; omega
  have hmaps : ∀ q ∈ S_sol,
      ((q.1 - 3 * q.2).natAbs, (q.1 + q.2).natAbs) ∈ S_odd := by
    intro ⟨x, y⟩ hq
    simp only [Finset.mem_filter, S_sol] at hq
    have hid : (x - 3 * y) ^ 2 + 3 * (x + y) ^ 2 = (K : ℤ) := by
      have : (K : ℤ) = 4 * (M : ℤ) := by dsimp [K, M]; ring
      linarith [hq.2]
    have hpar : Odd (x - 3 * y) ∧ Odd (x + y) := by
      have hoddM : Odd (x ^ 2 + 3 * y ^ 2) := by
        rw [hq.2]; exact ⟨n, by dsimp [M]⟩
      by_cases hx : Even x <;> by_cases hy : Even y
      · exfalso; obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; obtain ⟨t, ht⟩ := hoddM
        have hev : Even ((a + a) ^ 2 + 3 * (b + b) ^ 2) :=
          ⟨2 * a ^ 2 + 6 * b ^ 2, by ring⟩
        obtain ⟨w, hw⟩ := hev; omega
      · rw [Int.not_even_iff_odd] at hy; obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
        exact ⟨⟨a - 3 * b - 2, by ring⟩, ⟨a + b, by ring⟩⟩
      · rw [Int.not_even_iff_odd] at hx; obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
        exact ⟨⟨a - 3 * b, by ring⟩, ⟨a + b, by ring⟩⟩
      · exfalso; rw [Int.not_even_iff_odd] at hx hy; obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
        obtain ⟨t, ht⟩ := hoddM
        have hev : Even ((2 * a + 1) ^ 2 + 3 * (2 * b + 1) ^ 2) :=
          ⟨2 * a ^ 2 + 2 * a + 6 * b ^ 2 + 6 * b + 2, by ring⟩
        obtain ⟨w, hw⟩ := hev; omega
    set u := (x - 3 * y).natAbs; set v := (x + y).natAbs
    have hu_odd : Odd u := Int.natAbs_odd.mpr hpar.1
    have hv_odd : Odd v := Int.natAbs_odd.mpr hpar.2
    have huv_nat : u ^ 2 + 3 * v ^ 2 = K := by
      zify; simp only [u, v, Int.natAbs_sq]; exact hid
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨⟨hu_odd.pos, by nlinarith [hv_odd.pos]⟩, ⟨hv_odd.pos, by nlinarith [hu_odd.pos]⟩⟩,
      hu_odd, hv_odd, huv_nat⟩
  have hcard_eq : S_sol.card = 2 * S_odd.card := by
    rw [Finset.card_eq_sum_card_fiberwise (t := S_odd)
      (f := fun q : ℤ × ℤ ↦ ((q.1 - 3 * q.2).natAbs, (q.1 + q.2).natAbs)) hmaps,
      Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]
  have hS_sol := card_sq_add_three_sq_eq_two_mul_D3 n
  change (S_sol.card : ℤ) = 2 * D3 M at hS_sol
  omega

private theorem coeff_ramanujanPsi_mul_expand_three (n : ℕ) :
    coeff n (ramanujanPsi ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ)) = D3 (2 * n + 1) := by
  set K : ℕ := 8 * n + 4
  have hcard_tri : coeff n (ramanujanPsi ℤ * expand 3 (NeZero.ne 3) (ramanujanPsi ℤ)) =
      (((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun p : ℕ × ℕ ↦
        p.1 * (p.1 + 1) / 2 + 3 * (p.2 * (p.2 + 1) / 2) = n).card : ℤ) := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsum : ∑ k ∈ Finset.range (n + 1),
          coeff k (ramanujanPsi ℤ) * coeff (n - k) (expand 3 (NeZero.ne 3) (ramanujanPsi ℤ)) =
        ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
          if a * (a + 1) / 2 + 3 * (b * (b + 1) / 2) = n then (1 : ℤ) else 0 := by
      rw [Finset.sum_comm]
      have hinner : ∀ b ∈ Finset.range (n + 1),
          (∑ a ∈ Finset.range (n + 1),
            if a * (a + 1) / 2 + 3 * (b * (b + 1) / 2) = n then (1 : ℤ) else 0) =
          if 3 * (b * (b + 1) / 2) ≤ n then
            coeff (n - 3 * (b * (b + 1) / 2)) (ramanujanPsi ℤ) else 0 := by
        intro b _
        split_ifs with hb
        · set r := n - 3 * (b * (b + 1) / 2)
          by_cases hex : ∃ a : ℕ, a * (a + 1) / 2 = r
          · obtain ⟨a₀, ha₀⟩ := hex
            have ha₀_lt : a₀ ∈ Finset.range (n + 1) := by
              rw [Finset.mem_range]
              have hr_le : r ≤ n := Nat.sub_le _ _
              have h2 : 2 * (a₀ * (a₀ + 1) / 2) = a₀ * (a₀ + 1) :=
                Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self a₀))
              rcases a₀ with _ | m <;> [omega; nlinarith]
            rw [Finset.sum_eq_single a₀]
            · rw [ha₀, show r + 3 * (b * (b + 1) / 2) = n by omega,
                ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ← ha₀, coeff_ramanujanPsi_tri]
            · intro a _ hne
              rw [ite_eq_right_iff]; intro heq
              exfalso; apply hne
              have ha_eq : a * (a + 1) / 2 = a₀ * (a₀ + 1) / 2 := by omega
              have h2a : 2 * (a * (a + 1) / 2) = a * (a + 1) :=
                Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self a))
              have h2a₀ : 2 * (a₀ * (a₀ + 1) / 2) = a₀ * (a₀ + 1) :=
                Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self a₀))
              nlinarith
            · intro hnot; exact absurd ha₀_lt hnot
          · push Not at hex
            rw [coeff_ramanujanPsi_eq_zero ℤ hex, Finset.sum_eq_zero]
            intro a _; rw [ite_eq_right_iff]; intro heq
            exact absurd (by omega : a * (a + 1) / 2 = r) (hex a)
        · rw [Finset.sum_eq_zero]; intro a _; rw [ite_eq_right_iff]; intro heq; omega
      rw [Finset.sum_congr rfl hinner]
      have houter : ∀ k ∈ Finset.range (n + 1),
          coeff k (ramanujanPsi ℤ) * coeff (n - k) (expand 3 (NeZero.ne 3) (ramanujanPsi ℤ)) =
          ∑ b ∈ Finset.range (n + 1),
            if 3 * (b * (b + 1) / 2) = n - k then coeff k (ramanujanPsi ℤ) else 0 := by
        intro k hk_mem
        have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
        by_cases hd3 : 3 ∣ n - k
        · obtain ⟨q, hq⟩ := hd3
          rw [hq, coeff_expand_mul]
          by_cases hex : ∃ b : ℕ, b * (b + 1) / 2 = q
          · obtain ⟨b₀, hb₀⟩ := hex
            have hb₀_lt : b₀ ∈ Finset.range (n + 1) := by
              rw [Finset.mem_range]
              have hq_le : q ≤ n := by omega
              have h2 : 2 * (b₀ * (b₀ + 1) / 2) = b₀ * (b₀ + 1) :=
                Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self b₀))
              rcases b₀ with _ | m <;> [omega; nlinarith]
            rw [← hb₀, coeff_ramanujanPsi_tri, mul_one, Finset.sum_eq_single b₀]
            · simp [hb₀]
            · intro b _ hne; rw [ite_eq_right_iff]; intro heq
              exfalso; apply hne
              have hb_eq : b * (b + 1) / 2 = b₀ * (b₀ + 1) / 2 := by omega
              have h2b : 2 * (b * (b + 1) / 2) = b * (b + 1) :=
                Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self b))
              have h2b₀ : 2 * (b₀ * (b₀ + 1) / 2) = b₀ * (b₀ + 1) :=
                Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self b₀))
              nlinarith
            · intro hnot; exact absurd hb₀_lt hnot
          · push Not at hex
            rw [coeff_ramanujanPsi_eq_zero ℤ hex, mul_zero, Finset.sum_eq_zero]
            intro b _; rw [ite_eq_right_iff]; intro heq
            exact absurd (by omega : b * (b + 1) / 2 = q) (hex b)
        · rw [coeff_expand_of_not_dvd 3 (NeZero.ne 3) _ hd3, mul_zero, Finset.sum_eq_zero]
          intro b _; rw [ite_eq_right_iff]; intro heq; exact absurd ⟨b * (b + 1) / 2, heq.symm⟩ hd3
      rw [Finset.sum_congr rfl houter, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      split_ifs with hb
      · rw [Finset.sum_eq_single (n - 3 * (b * (b + 1) / 2))]
        · simp [show n - (n - 3 * (b * (b + 1) / 2)) = 3 * (b * (b + 1) / 2) by omega]
        · intro k hk_mem hne; rw [ite_eq_right_iff]; intro heq
          have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
          omega
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [Finset.sum_eq_zero]; intro k _; rw [ite_eq_right_iff]; intro heq; omega
    rw [hsum, ← Finset.sum_product', Finset.sum_boole]
  have hbij : ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun p : ℕ × ℕ ↦
        p.1 * (p.1 + 1) / 2 + 3 * (p.2 * (p.2 + 1) / 2) = n).card =
      ((Finset.Icc 1 K ×ˢ Finset.Icc 1 K).filter fun p : ℕ × ℕ ↦
        Odd p.1 ∧ Odd p.2 ∧ p.1 ^ 2 + 3 * p.2 ^ 2 = K).card := by
    refine Finset.card_nbij' (fun p ↦ (2 * p.1 + 1, 2 * p.2 + 1))
      (fun q ↦ ((q.1 - 1) / 2, (q.2 - 1) / 2)) ?_ ?_ ?_ ?_
    · intro ⟨a, b⟩ hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_Icc] at hp ⊢
      have ha2 : 2 * (a * (a + 1) / 2) = a * (a + 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self a))
      have hb2 : 2 * (b * (b + 1) / 2) = b * (b + 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self b))
      have heq : (2 * a + 1) ^ 2 + 3 * (2 * b + 1) ^ 2 = K := by dsimp [K]; nlinarith [hp.2]
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ⟨a, rfl⟩, ⟨b, rfl⟩, heq⟩
    · intro ⟨u, v⟩ hq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_Icc] at hq ⊢
      obtain ⟨_, ⟨a, rfl⟩, ⟨b, rfl⟩, huv⟩ := hq
      have ha2 : 2 * (a * (a + 1) / 2) = a * (a + 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self a))
      have hb2 : 2 * (b * (b + 1) / 2) = b * (b + 1) :=
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self b))
      have heq : a * (a + 1) / 2 + 3 * (b * (b + 1) / 2) = n := by dsimp [K] at huv; nlinarith
      have ha_lt : a < n + 1 := by rcases a with _ | m <;> [omega; nlinarith]
      have hb_lt : b < n + 1 := by rcases b with _ | m <;> [omega; nlinarith]
      rw [show (2 * a + 1 - 1) / 2 = a by omega, show (2 * b + 1 - 1) / 2 = b by omega]
      exact ⟨⟨ha_lt, hb_lt⟩, heq⟩
    · intro ⟨a, b⟩ _; dsimp only; exact Prod.ext (by omega) (by omega)
    · intro ⟨u, v⟩ hq
      simp only [Finset.mem_coe, Finset.mem_filter] at hq
      obtain ⟨_, ⟨a, rfl⟩, ⟨b, rfl⟩, _⟩ := hq
      dsimp only; exact Prod.ext (by omega) (by omega)
  rw [hcard_tri, hbij, card_odd_sq_add_three_sq_eq_D3 n]

private theorem eta_quotient_eq_ramanujanPsi_mul_expand_three (R : Type*) [CommRing R] :
    expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
        Ring.inverse (pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R)) =
      ramanujanPsi R * expand 3 (NeZero.ne 3) (ramanujanPsi R) := by
  have hu : IsUnit (pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R)) :=
    (isUnit_pentagonalSeries R).mul (isUnit_expand_pentagonalSeries R (NeZero.ne 3))
  have hexp3 : expand 3 (NeZero.ne 3) (pentagonalSeries R) *
      expand 3 (NeZero.ne 3) (ramanujanPsi R) =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 := by
    have h := congrArg (expand 3 (NeZero.ne 3)) (pentagonalSeries_mul_ramanujanPsi (R := R))
    rw [map_mul, map_pow, ← expand_mul] at h
    exact h
  have hprod : (pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R)) *
      (ramanujanPsi R * expand 3 (NeZero.ne 3) (ramanujanPsi R)) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 := by
    calc (pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R)) *
          (ramanujanPsi R * expand 3 (NeZero.ne 3) (ramanujanPsi R))
        = (pentagonalSeries R * ramanujanPsi R) *
            (expand 3 (NeZero.ne 3) (pentagonalSeries R) *
              expand 3 (NeZero.ne 3) (ramanujanPsi R)) := by ring
      _ = expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 := by
          rw [pentagonalSeries_mul_ramanujanPsi, hexp3]
  rw [← hprod, mul_comm (pentagonalSeries R * _), mul_assoc,
    Ring.mul_inverse_cancel _ hu, mul_one]

/-- Lemma 4 (`\label{lem4}`):
`E(q^2)^2 E(q^6)^2 / (E(q) E(q^3)) = ∑_{n ≥ 0} D_3(2n + 1) q^n` in `ℤ⟦X⟧`. -/
theorem lem4 :
    expand 2 (NeZero.ne 2) (pentagonalSeries ℤ) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries ℤ) ^ 2 *
        Ring.inverse (pentagonalSeries ℤ * expand 3 (NeZero.ne 3) (pentagonalSeries ℤ)) =
      PowerSeries.mk fun n : ℕ ↦ D3 (2 * n + 1) := by
  rw [eta_quotient_eq_ramanujanPsi_mul_expand_three]
  ext n; rw [coeff_mk, coeff_ramanujanPsi_mul_expand_three]

/-- Polymorphic form of Lemma 4 over any commutative ring `R`. -/
theorem lem4_of_commRing (R : Type*) [CommRing R] :
    expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
        Ring.inverse (pentagonalSeries R * expand 3 (NeZero.ne 3) (pentagonalSeries R)) =
      PowerSeries.mk fun n : ℕ ↦ (D3 (2 * n + 1) : R) := by
  have hu : IsUnit (pentagonalSeries ℤ * expand 3 (NeZero.ne 3) (pentagonalSeries ℤ)) :=
    (isUnit_pentagonalSeries ℤ).mul (isUnit_expand_pentagonalSeries ℤ (NeZero.ne 3))
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) lem4
  rw [map_mul, map_mul, map_pow, map_pow, map_expand, map_expand, map_pentagonalSeries,
    map_ringInverse_of_isUnit _ hu, map_mul, map_expand, map_pentagonalSeries] at h
  refine h.trans ?_
  ext n; simp

/-- Representation count `\eqref{eqn7}`: for `k : ℕ` with `¬ 3 ∣ k`,
`#{(n, m) ∈ Icc 1 k ×ˢ Icc 1 k | Odd n ∧ Nat.Coprime m 6 ∧ m ^ 2 + 3 * n ^ 2 = k}`
equals `D_3(k / 4)` when `k % 8 = 4` and `0` otherwise. -/
theorem card_X3_eq {k : ℕ} (hk3 : ¬ 3 ∣ k) :
    (((Finset.Icc 1 k ×ˢ Finset.Icc 1 k).filter fun p : ℕ × ℕ ↦
      Odd p.1 ∧ Nat.Coprime p.2 6 ∧ p.2 ^ 2 + 3 * p.1 ^ 2 = k).card : ℤ) =
      if k % 8 = 4 then D3 (k / 4) else 0 := by
  by_cases hk8 : k % 8 = 4
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk8 h]
    set q : ℕ := k / 8
    have hk_eq : k = 8 * q + 4 := by omega
    have hk4 : k / 4 = 2 * q + 1 := by omega
    rw [hk4, ← card_odd_sq_add_three_sq_eq_D3 q]
    congr 1
    refine Finset.card_nbij' (fun p ↦ (p.2, p.1)) (fun p ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro ⟨n, m⟩ hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      obtain ⟨⟨hn1, hm1⟩, hn_odd, hm_cop, heq⟩ := hp
      have hm_odd : Odd m := Nat.odd_iff.mpr <| by
        by_contra h2; have : m % 2 = 0 := by omega
        have : Nat.gcd m 6 ≠ 1 := by
          intro hg; have hd : 2 ∣ Nat.gcd m 6 := Nat.dvd_gcd (by omega) (by decide); omega
        exact this hm_cop
      rw [hk_eq] at hn1 hm1 heq
      exact ⟨⟨hm1, hn1⟩, hm_odd, hn_odd, heq⟩
    · intro ⟨m, n⟩ hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      obtain ⟨⟨hm1, hn1⟩, hm_odd, hn_odd, heq⟩ := hp
      have hm_cop : Nat.Coprime m 6 := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne1
        obtain ⟨p, hp_prime, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
        have hpm : p ∣ m := dvd_trans hpdvd (Nat.gcd_dvd_left m 6)
        have hp6 : p ∣ 6 := dvd_trans hpdvd (Nat.gcd_dvd_right m 6)
        have hp_le : p ≤ 6 := Nat.le_of_dvd (by decide) hp6
        interval_cases p
        · exact absurd hp_prime (by decide)
        · exact absurd hp_prime (by decide)
        · obtain ⟨r, hr⟩ := hm_odd; omega
        · apply hk3
          have h3m2 : 3 ∣ m ^ 2 := dvd_pow hpm two_ne_zero
          have h3n2 : 3 ∣ 3 * n ^ 2 := dvd_mul_right 3 (n ^ 2)
          rw [hk_eq, ← heq]; exact dvd_add h3m2 h3n2
        · exact absurd hp_prime (by decide)
        · omega
        · exact absurd hp_prime (by decide)
      rw [← hk_eq] at hm1 hn1 heq
      exact ⟨⟨hn1, hm1⟩, hn_odd, hm_cop, heq⟩
    · intro p _; rfl
    · intro p _; rfl
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk8]
    have hempty : (Finset.Icc 1 k ×ˢ Finset.Icc 1 k).filter (fun p : ℕ × ℕ ↦
        Odd p.1 ∧ Nat.Coprime p.2 6 ∧ p.2 ^ 2 + 3 * p.1 ^ 2 = k) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro ⟨n, m⟩ _; rintro ⟨hn_odd, hm_cop, heq⟩
      have hm_odd : Odd m := Nat.odd_iff.mpr <| by
        by_contra h2; have : m % 2 = 0 := by omega
        have : Nat.gcd m 6 ≠ 1 := by
          intro hg; have hd : 2 ∣ Nat.gcd m 6 := Nat.dvd_gcd (by omega) (by decide); omega
        exact this hm_cop
      obtain ⟨a, rfl⟩ := hn_odd; obtain ⟨b, rfl⟩ := hm_odd
      have hmod8 : ((2 * b + 1) ^ 2 + 3 * (2 * a + 1) ^ 2) % 8 = 4 := by
        have hid : (2 * b + 1) ^ 2 + 3 * (2 * a + 1) ^ 2 =
            4 * (b * (b + 1) + 3 * (a * (a + 1)) + 1) := by ring
        obtain ⟨u, hu⟩ := even_iff_two_dvd.mp (Nat.even_mul_succ_self b)
        obtain ⟨v, hv⟩ := even_iff_two_dvd.mp (Nat.even_mul_succ_self a)
        rw [hid, hu, hv]; omega
      rw [heq] at hmod8; exact hk8 hmod8
    rw [hempty]; simp

/-- Parity characterization `\eqref{eqn7a}`: for `k ≥ 1` with `¬ 3 ∣ k`,
`Odd (D_3(k)).natAbs ↔ IsSquare k`. -/
theorem odd_D3_iff {k : ℕ} (hk1 : 1 ≤ k) (hk3 : ¬ 3 ∣ k) :
    Odd (D3 k).natAbs ↔ IsSquare k := by
  have hk0 : k ≠ 0 := by omega
  have hmod2 : D3 k ≡ (k.divisors.card : ℤ) [ZMOD 2] := by
    rw [Int.modEq_iff_dvd, D3_def, Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun d hd ↦ ?_
    have hd_dvd : d ∣ k := Nat.dvd_of_mem_divisors hd
    have hd3 : ¬ 3 ∣ d := fun h3d ↦ hk3 (dvd_trans h3d hd_dvd)
    rw [chiNeg3_def, ite_eq_right_iff.mpr (by omega)]
    split_ifs <;> decide
  have hodd_natAbs : Odd (D3 k).natAbs ↔ Odd k.divisors.card := by
    rw [Int.natAbs_odd, Int.odd_iff, Nat.odd_iff]
    have hmod' : D3 k % 2 = (k.divisors.card : ℤ) % 2 := hmod2
    omega
  rw [hodd_natAbs, Nat.card_divisors hk0]
  have hprod_odd : ∀ s : Finset ℕ, ∀ f : ℕ → ℕ,
      Odd (∏ p ∈ s, f p) ↔ ∀ p ∈ s, Odd (f p) := by
    intro s f; induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Nat.odd_mul, ih, Finset.forall_mem_insert]
  rw [hprod_odd]
  refine ⟨fun hev ↦ ?_, fun ⟨r, hr⟩ p _ ↦ ?_⟩
  · refine ⟨∏ p ∈ k.primeFactors, p ^ (k.factorization p / 2), ?_⟩
    have hprod_ne : (∏ p ∈ k.primeFactors, p ^ (k.factorization p / 2)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp ↦
        pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
    refine Nat.factorization_inj hk0 (mul_ne_zero hprod_ne hprod_ne) ?_
    ext p
    rw [Nat.factorization_mul hprod_ne hprod_ne, Finsupp.coe_add, Pi.add_apply,
      Nat.factorization_prod fun q hq ↦ pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero,
      Finset.sum_apply']
    by_cases hp : p ∈ k.primeFactors
    · rw [Finset.sum_eq_single p]
      · rw [Nat.Prime.factorization_pow (Nat.prime_of_mem_primeFactors hp),
          Finsupp.single_eq_same]
        have hodd_p := hev p hp
        rw [Nat.odd_iff] at hodd_p
        omega
      · intro q hq hne
        rw [Nat.Prime.factorization_pow (Nat.prime_of_mem_primeFactors hq),
          Finsupp.single_eq_of_ne hne.symm]
      · intro hnot; exact absurd hp hnot
    · have hkp0 : k.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      rw [hkp0, Finset.sum_eq_zero]
      · rfl
      · intro q hq
        rw [Nat.Prime.factorization_pow (Nat.prime_of_mem_primeFactors hq),
          Finsupp.single_eq_of_ne (fun (h : p = q) ↦ hp (h ▸ hq))]
  · subst hr
    have hr0 : r ≠ 0 := fun h ↦ hk0 (by simp [h])
    rw [← sq, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact ⟨r.factorization p, rfl⟩

end Papers.arxiv_2610_20135
