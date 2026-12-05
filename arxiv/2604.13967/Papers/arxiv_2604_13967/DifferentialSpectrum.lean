module

public import Papers.arxiv_2604_13967.EquationSystem

import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Section 3: Differential Spectrum of $F(x) = x^{3q - 2}$, Remark 1, and Examples 1–3

This module establishes the main result of Haode Yan and Kangquan Li, *A class of locally
differentially $4$-uniform power functions with Niho exponents* (`arXiv:2604.13967v1`), determining
the complete differential spectrum $\mathrm{DS}_F = [\omega_0, \omega_2, \omega_4, \omega_q]$ of the
Niho power function $F(x) = x^{3q - 2}$ over $\mathbb{F}_{q^2}$ for $q = 2^m$ with $m \ge 4$ even
(Theorem 4), together with the $m = 2$ evaluation (Remark 1), the $m = 4, 6, 8$
numerical evaluations (Examples 1–3), and unconditional instantiations on `GaloisField 2 (2 * m)`.

## Main declarations

- `Papers.arxiv_2604_13967.diffTableCount_nihoPowerFun_one_mem_four_set`,
  `Papers.arxiv_2604_13967.spectrumOmega_nihoPowerFun_eq_zero_of_notMem`: for even $m \ge 1$,
  every DDT entry $\delta_F(1, b)$ belongs to $\{0, 2, 4, q\}$, and $\omega_i = 0$ for all
  $i \notin \{0, 2, 4, q\}$.
- `Papers.arxiv_2604_13967.spectrumOmega_nihoPowerFun_q`,
  `Papers.arxiv_2604_13967.spectrumOmega_nihoPowerFun_zero`,
  `Papers.arxiv_2604_13967.spectrumOmega_nihoPowerFun_two`,
  `Papers.arxiv_2604_13967.spectrumOmega_nihoPowerFun_four`,
  `Papers.arxiv_2604_13967.spectrumOmega_nihoPowerFun_zero_pos`,
  `Papers.arxiv_2604_13967.spectrumOmega_nihoPowerFun_two_pos`,
  `Papers.arxiv_2604_13967.two_le_spectrumOmega_nihoPowerFun_four`,
  `Papers.arxiv_2604_13967.spectrumOmega_nihoPowerFun_four_pos`,
  `Papers.arxiv_2604_13967.exists_diffTableCount_nihoPowerFun_eq_four`,
  `Papers.arxiv_2604_13967.diffSpectrum_nihoPowerFun`,
  `Papers.arxiv_2604_13967.theorem4_differentialSpectrum`: **Theorem 4**.
- `Papers.arxiv_2604_13967.remark1_differentialSpectrum_m2`: **Remark 1** ($m = 2, q = 4$:
  $\omega_0 = 12, \omega_2 = 0, \omega_4 = 4$, $\mathrm{DS}_F = \{12, 4\}$).
- `Papers.arxiv_2604_13967.example1_differentialSpectrum_m4`,
  `Papers.arxiv_2604_13967.example2_differentialSpectrum_m6`,
  `Papers.arxiv_2604_13967.example3_differentialSpectrum_m8`: **Examples 1, 2, and 3**
  ($m = 4, 6, 8$).
- `Papers.arxiv_2604_13967.galoisField_theorem4_differentialSpectrum`,
  `Papers.arxiv_2604_13967.galoisField_remark1_m2`,
  `Papers.arxiv_2604_13967.galoisField_example1_m4`,
  `Papers.arxiv_2604_13967.galoisField_example2_m6`,
  `Papers.arxiv_2604_13967.galoisField_example3_m8`: unconditional instantiations on
  `GaloisField 2 (2 * m)`.

## Source correspondence

- `locally4.tex`, Section 3 (lines 587–650):
  - Theorem 4 (`\label{DS}`, lines 590–611)
  - Remark 1 (lines 616–622)
  - Example 1 (lines 627–633)
  - Example 2 (lines 635–641)
  - Example 3 (lines 643–649)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_13967

open Finset

section DifferentialSpectrum

variable {F : Type*} [Field F] [Fintype F] {q m : ℕ}

/-- For even $m \ge 1$ ($q = 2^m$, $|F| = q^2$), every DDT entry $\delta_F(1, b)$ of
$F(x) = x^{3q - 2}$ with $b \ne 1$ is $0, 2$, or $4$. -/
theorem diffTableCount_nihoPowerFun_one_eq_zero_or_two_or_four (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (heven : Even m) (hcard : Fintype.card F = q ^ 2) {b : F} (hb : b ≠ 1) :
    Function.diffTableCount (nihoPowerFun F q) 1 b = 0 ∨
      Function.diffTableCount (nihoPowerFun F q) 1 b = 2 ∨
      Function.diffTableCount (nihoPowerFun F q) 1 b = 4 := by
  have : CharP F 2 := charP_two_of_card_eq hq hm hcard
  have hle : Function.diffTableCount (nihoPowerFun F q) 1 b ≤ 4 :=
    diffTableCount_nihoPowerFun_one_le_four hq hm heven hcard hb
  rcases even_diffTableCount_nihoPowerFun_one (q := q) b with ⟨k, hk⟩
  omega

/-- For even $m \ge 1$ ($q = 2^m$, $|F| = q^2$), every DDT entry $\delta_F(1, b)$ of
$F(x) = x^{3q - 2}$ belongs to $\{0, 2, 4, q\}$. -/
theorem diffTableCount_nihoPowerFun_one_mem_four_set (hq : q = 2 ^ m) (hm : 1 ≤ m) (heven : Even m)
    (hcard : Fintype.card F = q ^ 2) (b : F) :
    Function.diffTableCount (nihoPowerFun F q) 1 b = 0 ∨
      Function.diffTableCount (nihoPowerFun F q) 1 b = 2 ∨
      Function.diffTableCount (nihoPowerFun F q) 1 b = 4 ∨
      Function.diffTableCount (nihoPowerFun F q) 1 b = q := by
  by_cases hb : b = 1
  · subst hb
    exact Or.inr (Or.inr (Or.inr (diffTableCount_nihoPowerFun_one_one hq hm heven hcard)))
  · rcases diffTableCount_nihoPowerFun_one_eq_zero_or_two_or_four hq hm heven hcard hb with
      h0 | h2 | h4
    · exact Or.inl h0
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h4))

/-- For even $m \ge 1$ ($q = 2^m$, $|F| = q^2$), the differential spectrum multiplicity
$\omega_i$ of $F(x) = x^{3q - 2}$ vanishes for every $i \notin \{0, 2, 4, q\}$
(Section 3, lines 601–602). -/
theorem spectrumOmega_nihoPowerFun_eq_zero_of_notMem (hq : q = 2 ^ m) (hm : 1 ≤ m)
    (heven : Even m) (hcard : Fintype.card F = q ^ 2) {i : ℕ}
    (hi0 : i ≠ 0) (hi2 : i ≠ 2) (hi4 : i ≠ 4) (hiq : i ≠ q) :
    spectrumOmega (nihoPowerFun F q) i = 0 := by
  classical
  rw [spectrumOmega_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro b _ h
  rcases diffTableCount_nihoPowerFun_one_mem_four_set hq hm heven hcard b with h0 | h2 | h4 | hq'
  · exact hi0 (h.symm.trans h0)
  · exact hi2 (h.symm.trans h2)
  · exact hi4 (h.symm.trans h4)
  · exact hiq (h.symm.trans hq')

/-- When $m \ge 4$ is even and $q = 2^m$, we have $16 \le q$ and in particular $4 < q$. -/
lemma sixteen_le_q_of_four_le (hq : q = 2 ^ m) (hm4 : 4 ≤ m) : 16 ≤ q := by
  rw [hq]
  calc 16 = 2 ^ 4 := by norm_num
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm4

/-- For even $m \ge 4$ ($q = 2^m$, $|F| = q^2$), $\omega_q = 1$ because $b = 1$ is the unique
element of $F$ with $\delta_F(1, b) = q$ (Theorem 4, lines 602, 607). -/
theorem spectrumOmega_nihoPowerFun_q (hq : q = 2 ^ m) (hm4 : 4 ≤ m) (heven : Even m)
    (hcard : Fintype.card F = q ^ 2) :
    spectrumOmega (nihoPowerFun F q) q = 1 := by
  classical
  have hm : 1 ≤ m := by omega
  have hq16 : 16 ≤ q := sixteen_le_q_of_four_le hq hm4
  rw [spectrumOmega_eq_card_filter]
  have hsingleton :
      (Finset.univ.filter fun b : F ↦ Function.diffTableCount (nihoPowerFun F q) 1 b = q) =
        {(1 : F)} := by
    ext b
    rw [Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and]
    constructor
    · intro hb_eq
      by_contra hb_ne
      have hle := diffTableCount_nihoPowerFun_one_le_four hq hm heven hcard hb_ne
      omega
    · rintro rfl
      exact diffTableCount_nihoPowerFun_one_one hq hm heven hcard
  rw [hsingleton, Finset.card_singleton]

/-- For even $m \ge 4$ ($q = 2^m$, $|F| = q^2$) and any weight $g : \mathbb{N} \to \mathbb{N}$,
$\sum_{i=0}^{\Delta_F} g(i)\omega_i = g(0)\omega_0 + g(2)\omega_2 + g(4)\omega_4 + g(q)\omega_q$. -/
theorem sum_Iic_mul_spectrumOmega_nihoPowerFun_of_four_le (hq : q = 2 ^ m) (hm4 : 4 ≤ m)
    (heven : Even m) (hcard : Fintype.card F = q ^ 2) (g : ℕ → ℕ) :
    (∑ i ∈ Finset.Iic (Function.differentialUniformity (nihoPowerFun F q)),
      g i * spectrumOmega (nihoPowerFun F q) i) =
      g 0 * spectrumOmega (nihoPowerFun F q) 0 +
      g 2 * spectrumOmega (nihoPowerFun F q) 2 +
      g 4 * spectrumOmega (nihoPowerFun F q) 4 +
      g q * spectrumOmega (nihoPowerFun F q) q := by
  have hm : 1 ≤ m := by omega
  have hq16 : 16 ≤ q := sixteen_le_q_of_four_le hq hm4
  rw [differentialUniformity_nihoPowerFun hq hm heven hcard]
  let S : Finset ℕ := {0, 2, 4, q}
  have hsub : S ⊆ Finset.Iic q := by
    intro i hi
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rw [Finset.mem_Iic]
    rcases hi with rfl | rfl | rfl | rfl <;> omega
  have hzero : ∀ i ∈ Finset.Iic q, i ∉ S →
      g i * spectrumOmega (nihoPowerFun F q) i = 0 := by
    intro i _ hiS
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hiS
    rcases hiS with ⟨hi0, hi2, hi4, hiq⟩
    rw [spectrumOmega_nihoPowerFun_eq_zero_of_notMem hq hm heven hcard hi0 hi2 hi4 hiq, mul_zero]
  rw [← Finset.sum_subset hsub hzero]
  have h0_not : (0 : ℕ) ∉ ({2, 4, q} : Finset ℕ) := by simp; omega
  have h2_not : (2 : ℕ) ∉ ({4, q} : Finset ℕ) := by simp; omega
  have h4_not : (4 : ℕ) ∉ ({q} : Finset ℕ) := by simp; omega
  dsimp [S]
  rw [Finset.sum_insert h0_not, Finset.sum_insert h2_not, Finset.sum_insert h4_not,
    Finset.sum_singleton]
  ring

/-- The four-equation linear system (`locally4.tex` lines 602–609)
satisfied by $\omega_0, \omega_2, \omega_4, \omega_q$ for even $m \ge 4$ ($q = 2^m$, $|F| = q^2$),
derived via Eq., Lemma 1, and Lemma 5. -/
theorem spectrumOmega_linear_system_of_four_le (hq : q = 2 ^ m) (hm4 : 4 ≤ m) (heven : Even m)
    (hcard : Fintype.card F = q ^ 2) :
    (spectrumOmega (nihoPowerFun F q) 0 : ℚ) +
      (spectrumOmega (nihoPowerFun F q) 2 : ℚ) +
      (spectrumOmega (nihoPowerFun F q) 4 : ℚ) +
      (spectrumOmega (nihoPowerFun F q) q : ℚ) = (q : ℚ) ^ 2 ∧
    2 * (spectrumOmega (nihoPowerFun F q) 2 : ℚ) +
      4 * (spectrumOmega (nihoPowerFun F q) 4 : ℚ) +
      (q : ℚ) * (spectrumOmega (nihoPowerFun F q) q : ℚ) = (q : ℚ) ^ 2 ∧
    4 * (spectrumOmega (nihoPowerFun F q) 2 : ℚ) +
      16 * (spectrumOmega (nihoPowerFun F q) 4 : ℚ) +
      (q : ℚ) ^ 2 * (spectrumOmega (nihoPowerFun F q) q : ℚ) =
      4 * (q : ℚ) ^ 2 - (tauSeq m + 2) * (q : ℚ) + 1 ∧
    spectrumOmega (nihoPowerFun F q) q = 1 := by
  classical
  have hm : 1 ≤ m := by omega
  have h1 : (spectrumOmega (nihoPowerFun F q) 0 : ℚ) +
      (spectrumOmega (nihoPowerFun F q) 2 : ℚ) +
      (spectrumOmega (nihoPowerFun F q) 4 : ℚ) +
      (spectrumOmega (nihoPowerFun F q) q : ℚ) = (q : ℚ) ^ 2 := by
    have h := sum_Iic_mul_spectrumOmega_nihoPowerFun_of_four_le (F := F) hq hm4 heven hcard
      (fun _ ↦ 1)
    simp only [one_mul] at h
    have hsum := sum_spectrumOmega (K := F) (3 * q - 2)
    rw [← nihoPowerFun_def, hcard] at hsum
    have hnat := h.symm.trans hsum
    exact_mod_cast hnat
  have h2 : 2 * (spectrumOmega (nihoPowerFun F q) 2 : ℚ) +
      4 * (spectrumOmega (nihoPowerFun F q) 4 : ℚ) +
      (q : ℚ) * (spectrumOmega (nihoPowerFun F q) q : ℚ) = (q : ℚ) ^ 2 := by
    have h := sum_Iic_mul_spectrumOmega_nihoPowerFun_of_four_le (F := F) hq hm4 heven hcard
      (fun i ↦ i)
    rw [zero_mul, zero_add] at h
    have hsum := sum_mul_spectrumOmega (K := F) (3 * q - 2)
    rw [← nihoPowerFun_def, hcard] at hsum
    have hnat := h.symm.trans hsum
    exact_mod_cast hnat
  have h3 : 4 * (spectrumOmega (nihoPowerFun F q) 2 : ℚ) +
      16 * (spectrumOmega (nihoPowerFun F q) 4 : ℚ) +
      (q : ℚ) ^ 2 * (spectrumOmega (nihoPowerFun F q) q : ℚ) =
      4 * (q : ℚ) ^ 2 - (tauSeq m + 2) * (q : ℚ) + 1 := by
    have h := sum_Iic_mul_spectrumOmega_nihoPowerFun_of_four_le (F := F) hq hm4 heven hcard
      (fun i ↦ i ^ 2)
    have hlem1 := sum_sq_mul_spectrumOmega_rat (K := F) (3 * q - 2)
    rw [← nihoPowerFun_def, hcard] at hlem1
    have hN4 := systemN4_niho_of_even (F := F) hq hm heven hcard
    have hq16 : 16 ≤ q := sixteen_le_q_of_four_le hq hm4
    have hq2_ne : (q : ℚ) ^ 2 - 1 ≠ 0 := by
      have : (16 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq16
      nlinarith
    have hdiv : ((systemN4 F (3 * q - 2) : ℚ) - ((q : ℚ) ^ 2) ^ 2) / ((q : ℚ) ^ 2 - 1) =
        4 * (q : ℚ) ^ 2 - (tauSeq m + 2) * (q : ℚ) + 1 := by
      rw [div_eq_iff hq2_ne]
      linear_combination hN4
    have hcast : ((∑ i ∈ Finset.Iic (Function.differentialUniformity (nihoPowerFun F q)),
        i ^ 2 * spectrumOmega (nihoPowerFun F q) i : ℕ) : ℚ) =
        4 * (spectrumOmega (nihoPowerFun F q) 2 : ℚ) +
        16 * (spectrumOmega (nihoPowerFun F q) 4 : ℚ) +
        (q : ℚ) ^ 2 * (spectrumOmega (nihoPowerFun F q) q : ℚ) := by
      rw [h]
      push_cast
      ring
    push_cast at hcast
    exact hcast.symm.trans (hlem1.trans hdiv)
  exact ⟨h1, h2, h3, spectrumOmega_nihoPowerFun_q hq hm4 heven hcard⟩

/-- Multiplicity $\omega_0$ in **Theorem 4** (`\label{DS}`, lines 593–598): for even $m \ge 4$
($q = 2^m$, $|F| = q^2$),
$\omega_0 = \frac{1}{8}(5q^2 + (-\tau_m + 4)q - 7)$. -/
theorem spectrumOmega_nihoPowerFun_zero (hq : q = 2 ^ m) (hm4 : 4 ≤ m) (heven : Even m)
    (hcard : Fintype.card F = q ^ 2) :
    (spectrumOmega (nihoPowerFun F q) 0 : ℚ) =
      (1 / 8) * (5 * (q : ℚ) ^ 2 + (-tauSeq m + 4) * (q : ℚ) - 7) := by
  rcases spectrumOmega_linear_system_of_four_le (F := F) hq hm4 heven hcard with
    ⟨h1, h2, h3, hq_om⟩
  have hq_om' : (spectrumOmega (nihoPowerFun F q) q : ℚ) = 1 := by exact_mod_cast hq_om
  linear_combination h1 - (3 / 4 : ℚ) * h2 + (1 / 8 : ℚ) * h3 -
    (1 - (3 / 4 : ℚ) * (q : ℚ) + (1 / 8 : ℚ) * (q : ℚ) ^ 2) * hq_om'

/-- Multiplicity $\omega_2$ in **Theorem 4** (`\label{DS}`, lines 593–598): for even $m \ge 4$
($q = 2^m$, $|F| = q^2$),
$\omega_2 = \frac{1}{4}(q^2 + (\tau_m - 2)q - 1)$. -/
theorem spectrumOmega_nihoPowerFun_two (hq : q = 2 ^ m) (hm4 : 4 ≤ m) (heven : Even m)
    (hcard : Fintype.card F = q ^ 2) :
    (spectrumOmega (nihoPowerFun F q) 2 : ℚ) =
      (1 / 4) * ((q : ℚ) ^ 2 + (tauSeq m - 2) * (q : ℚ) - 1) := by
  rcases spectrumOmega_linear_system_of_four_le (F := F) hq hm4 heven hcard with
    ⟨_, h2, h3, hq_om⟩
  have hq_om' : (spectrumOmega (nihoPowerFun F q) q : ℚ) = 1 := by exact_mod_cast hq_om
  linear_combination h2 - (1 / 4 : ℚ) * h3 -
    ((q : ℚ) - (1 / 4 : ℚ) * (q : ℚ) ^ 2) * hq_om'

/-- Multiplicity $\omega_4$ in **Theorem 4** (`\label{DS}`, lines 596–598): for even $m \ge 4$
($q = 2^m$, $|F| = q^2$),
$\omega_4 = \frac{1}{8}(q^2 - \tau_m q + 1)$. -/
theorem spectrumOmega_nihoPowerFun_four (hq : q = 2 ^ m) (hm4 : 4 ≤ m) (heven : Even m)
    (hcard : Fintype.card F = q ^ 2) :
    (spectrumOmega (nihoPowerFun F q) 4 : ℚ) =
      (1 / 8) * ((q : ℚ) ^ 2 - tauSeq m * (q : ℚ) + 1) := by
  rcases spectrumOmega_linear_system_of_four_le (F := F) hq hm4 heven hcard with
    ⟨_, h2, h3, hq_om⟩
  have hq_om' : (spectrumOmega (nihoPowerFun F q) q : ℚ) = 1 := by exact_mod_cast hq_om
  linear_combination -(1 / 4 : ℚ) * h2 + (1 / 8 : ℚ) * h3 -
    (-(1 / 4 : ℚ) * (q : ℚ) + (1 / 8 : ℚ) * (q : ℚ) ^ 2) * hq_om'

/-- For even $m \ge 4$ ($q = 2^m \ge 16$, $|F| = q^2$), $\omega_0 > 0$. -/
theorem spectrumOmega_nihoPowerFun_zero_pos (hq : q = 2 ^ m) (hm4 : 4 ≤ m) (heven : Even m)
    (hcard : Fintype.card F = q ^ 2) :
    0 < spectrumOmega (nihoPowerFun F q) 0 := by
  have h0 := spectrumOmega_nihoPowerFun_zero (F := F) hq hm4 heven hcard
  have htau := abs_le.mp (abs_tauSeq_le_two m)
  have hq16 : (16 : ℚ) ≤ (q : ℚ) := by exact_mod_cast sixteen_le_q_of_four_le hq hm4
  have hpos_rat : (0 : ℚ) < (spectrumOmega (nihoPowerFun F q) 0 : ℚ) := by
    rw [h0]
    nlinarith
  exact_mod_cast hpos_rat

/-- For even $m \ge 4$ ($q = 2^m \ge 16$, $|F| = q^2$), $\omega_2 > 0$. -/
theorem spectrumOmega_nihoPowerFun_two_pos (hq : q = 2 ^ m) (hm4 : 4 ≤ m) (heven : Even m)
    (hcard : Fintype.card F = q ^ 2) :
    0 < spectrumOmega (nihoPowerFun F q) 2 := by
  have h2 := spectrumOmega_nihoPowerFun_two (F := F) hq hm4 heven hcard
  have htau := abs_le.mp (abs_tauSeq_le_two m)
  have hq16 : (16 : ℚ) ≤ (q : ℚ) := by exact_mod_cast sixteen_le_q_of_four_le hq hm4
  have hpos_rat : (0 : ℚ) < (spectrumOmega (nihoPowerFun F q) 2 : ℚ) := by
    rw [h2]
    nlinarith
  exact_mod_cast hpos_rat

/-- For even $m \ge 4$ ($q = 2^m \ge 16$, $|F| = q^2$), $\omega_4 \ge 2$ since $|\tau_m| \le 2$. -/
theorem two_le_spectrumOmega_nihoPowerFun_four (hq : q = 2 ^ m) (hm4 : 4 ≤ m) (heven : Even m)
    (hcard : Fintype.card F = q ^ 2) :
    2 ≤ spectrumOmega (nihoPowerFun F q) 4 := by
  have h4 := spectrumOmega_nihoPowerFun_four (F := F) hq hm4 heven hcard
  have htau := abs_le.mp (abs_tauSeq_le_two m)
  have hq16 : (16 : ℚ) ≤ (q : ℚ) := by exact_mod_cast sixteen_le_q_of_four_le hq hm4
  have hge_rat : (2 : ℚ) ≤ (spectrumOmega (nihoPowerFun F q) 4 : ℚ) := by
    rw [h4]
    nlinarith
  exact_mod_cast hge_rat

/-- For even $m \ge 4$ ($q = 2^m$, $|F| = q^2$), $\omega_4 > 0$ because $|\tau_m| < 2^m = q$
(Theorem 4 proof, line 610). -/
theorem spectrumOmega_nihoPowerFun_four_pos (hq : q = 2 ^ m) (hm4 : 4 ≤ m) (heven : Even m)
    (hcard : Fintype.card F = q ^ 2) :
    0 < spectrumOmega (nihoPowerFun F q) 4 :=
  lt_of_lt_of_le (by decide) (two_le_spectrumOmega_nihoPowerFun_four hq hm4 heven hcard)

/-- For even $m \ge 4$ ($q = 2^m$, $|F| = q^2$), there exists $b \in F \setminus \{0, 1\}$ such that
$\delta_F(1, b) = 4$, witnessing sharpness of local differential $4$-uniformity
(Theorem 4 proof, line 610). -/
theorem exists_diffTableCount_nihoPowerFun_eq_four (hq : q = 2 ^ m) (hm4 : 4 ≤ m) (heven : Even m)
    (hcard : Fintype.card F = q ^ 2) :
    ∃ b : F, b ≠ 0 ∧ b ≠ 1 ∧ Function.diffTableCount (nihoPowerFun F q) 1 b = 4 := by
  classical
  have hm : 1 ≤ m := by omega
  have hq16 : 16 ≤ q := sixteen_le_q_of_four_le hq hm4
  have h2 := two_le_spectrumOmega_nihoPowerFun_four (F := F) hq hm4 heven hcard
  rw [spectrumOmega_eq_card_filter] at h2
  let S : Finset F :=
    Finset.univ.filter fun b : F ↦ Function.diffTableCount (nihoPowerFun F q) 1 b = 4
  have h2S : 2 ≤ S.card := h2
  have hS_pos : 0 < (S.erase 0).card := by
    have hsub : S.card - 1 ≤ (S.erase 0).card := Finset.pred_card_le_card_erase
    omega
  rcases Finset.card_pos.mp hS_pos with ⟨b, hb⟩
  rcases Finset.mem_erase.mp hb with ⟨hb0, hbS⟩
  have hb4 : Function.diffTableCount (nihoPowerFun F q) 1 b = 4 := (Finset.mem_filter.mp hbS).2
  have hb1 : b ≠ 1 := by
    rintro rfl
    have h1 := diffTableCount_nihoPowerFun_one_one (F := F) hq hm heven hcard
    omega
  exact ⟨b, hb0, hb1, hb4⟩

/-- Exact multiset differential spectrum $\mathrm{DS}_F = [\omega_0, \omega_2, \omega_4, 1]$
for even $m \ge 4$ ($q = 2^m$, $|F| = q^2$) in **Theorem 4** (`\label{DS}`, lines 592–597). -/
theorem diffSpectrum_nihoPowerFun (hq : q = 2 ^ m) (hm4 : 4 ≤ m) (heven : Even m)
    (hcard : Fintype.card F = q ^ 2) :
    diffSpectrum (nihoPowerFun F q) =
      {spectrumOmega (nihoPowerFun F q) 0,
       spectrumOmega (nihoPowerFun F q) 2,
       spectrumOmega (nihoPowerFun F q) 4, 1} := by
  have hm : 1 ≤ m := by omega
  have hq16 : 16 ≤ q := sixteen_le_q_of_four_le hq hm4
  have hdu : Function.differentialUniformity (nihoPowerFun F q) = q :=
    differentialUniformity_nihoPowerFun hq hm heven hcard
  let S : Finset ℕ := {0, 2, 4, q}
  have hsub : S ⊆ Finset.Iic (Function.differentialUniformity (nihoPowerFun F q)) := by
    intro i hi
    rw [hdu, Finset.mem_Iic]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> omega
  have hzero : ∀ i ∈ Finset.Iic (Function.differentialUniformity (nihoPowerFun F q)), i ∉ S →
      spectrumOmega (nihoPowerFun F q) i = 0 := by
    intro i _ hiS
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hiS
    exact spectrumOmega_nihoPowerFun_eq_zero_of_notMem hq hm heven hcard
      hiS.1 hiS.2.1 hiS.2.2.1 hiS.2.2.2
  rw [diffSpectrum_eq_filter_subset hsub hzero]
  have h0_not : (0 : ℕ) ∉ ({2, 4, q} : Finset ℕ) := by simp; omega
  have h2_not : (2 : ℕ) ∉ ({4, q} : Finset ℕ) := by simp; omega
  have h4_not : (4 : ℕ) ∉ ({q} : Finset ℕ) := by simp; omega
  have hSval : S.val = (0 ::ₘ 2 ::ₘ 4 ::ₘ {q} : Multiset ℕ) := by
    change (insert (0 : ℕ) (insert 2 (insert 4 {q})) : Finset ℕ).val = _
    rw [Finset.insert_val_of_notMem h0_not, Finset.insert_val_of_notMem h2_not,
      Finset.insert_val_of_notMem h4_not, Finset.singleton_val]
  rw [hSval]
  have hpos0 := spectrumOmega_nihoPowerFun_zero_pos (F := F) hq hm4 heven hcard
  have hpos2 := spectrumOmega_nihoPowerFun_two_pos (F := F) hq hm4 heven hcard
  have hpos4 := spectrumOmega_nihoPowerFun_four_pos (F := F) hq hm4 heven hcard
  have hq_om := spectrumOmega_nihoPowerFun_q (F := F) hq hm4 heven hcard
  simp [hpos0, hpos2, hpos4, hq_om]

/-- **Theorem 4** (`\label{DS}`, `locally4.tex` lines 590–599):
for even $m \ge 4$ and $q = 2^m$, the Niho power function $F(x) = x^{3q - 2}$ over a finite field
$F$ of cardinality $q^2$ has differential uniformity $\Delta_F = q$, differential spectrum
$\mathrm{DS}_F = [\omega_0, \omega_2, \omega_4, 1]$ with
$\omega_0 = \frac{1}{8}(5q^2 + (-\tau_m + 4)q - 7)$,
$\omega_2 = \frac{1}{4}(q^2 + (\tau_m - 2)q - 1)$,
$\omega_4 = \frac{1}{8}(q^2 - \tau_m q + 1)$,
$\omega_q = 1$, and $\omega_i = 0$ for all $i \notin \{0, 2, 4, q\}$, and is locally
differentially $4$-uniform (sharply attained at some $b \notin \{0, 1\}$). -/
theorem theorem4_differentialSpectrum (hq : q = 2 ^ m) (hm4 : 4 ≤ m) (heven : Even m)
    (hcard : Fintype.card F = q ^ 2) :
    Function.differentialUniformity (nihoPowerFun F q) = q ∧
    diffSpectrum (nihoPowerFun F q) =
      {spectrumOmega (nihoPowerFun F q) 0,
       spectrumOmega (nihoPowerFun F q) 2,
       spectrumOmega (nihoPowerFun F q) 4, 1} ∧
    (spectrumOmega (nihoPowerFun F q) 0 : ℚ) =
      (1 / 8) * (5 * (q : ℚ) ^ 2 + (-tauSeq m + 4) * (q : ℚ) - 7) ∧
    (spectrumOmega (nihoPowerFun F q) 2 : ℚ) =
      (1 / 4) * ((q : ℚ) ^ 2 + (tauSeq m - 2) * (q : ℚ) - 1) ∧
    (spectrumOmega (nihoPowerFun F q) 4 : ℚ) =
      (1 / 8) * ((q : ℚ) ^ 2 - tauSeq m * (q : ℚ) + 1) ∧
    spectrumOmega (nihoPowerFun F q) q = 1 ∧
    (∀ i : ℕ, i ≠ 0 → i ≠ 2 → i ≠ 4 → i ≠ q →
      spectrumOmega (nihoPowerFun F q) i = 0) ∧
    IsLocallyDiff4Uniform (nihoPowerFun F q) ∧
    (∃ b : F, b ≠ 0 ∧ b ≠ 1 ∧ Function.diffTableCount (nihoPowerFun F q) 1 b = 4) := by
  have hm : 1 ≤ m := by omega
  refine ⟨differentialUniformity_nihoPowerFun hq hm heven hcard,
    diffSpectrum_nihoPowerFun hq hm4 heven hcard,
    spectrumOmega_nihoPowerFun_zero hq hm4 heven hcard,
    spectrumOmega_nihoPowerFun_two hq hm4 heven hcard,
    spectrumOmega_nihoPowerFun_four hq hm4 heven hcard,
    spectrumOmega_nihoPowerFun_q hq hm4 heven hcard,
    fun i hi0 hi2 hi4 hiq ↦
      spectrumOmega_nihoPowerFun_eq_zero_of_notMem hq hm heven hcard hi0 hi2 hi4 hiq,
    isLocallyDiff4Uniform_nihoPowerFun hq hm heven hcard,
    exists_diffTableCount_nihoPowerFun_eq_four hq hm4 heven hcard⟩

/-- **Remark 1** (`locally4.tex` lines 616–622):
when $m = 2$ and $q = 4$, the Niho power function $F(x) = x^{10}$ over a finite field $F$ of
cardinality $16$ has differential uniformity $\Delta_F = 4$ and differential spectrum
$\mathrm{DS}_F = [\omega_0 = 12, \omega_4 = 4]$ ($\omega_2 = 0$ and $\omega_i = 0$ for all
$i \notin \{0, 4\}$). -/
theorem remark1_differentialSpectrum_m2 (hcard : Fintype.card F = 16) :
    Function.differentialUniformity (nihoPowerFun F 4) = 4 ∧
    diffSpectrum (nihoPowerFun F 4) = {12, 4} ∧
    spectrumOmega (nihoPowerFun F 4) 0 = 12 ∧
    spectrumOmega (nihoPowerFun F 4) 2 = 0 ∧
    spectrumOmega (nihoPowerFun F 4) 4 = 4 ∧
    ∀ i : ℕ, i ≠ 0 → i ≠ 4 → spectrumOmega (nihoPowerFun F 4) i = 0 := by
  classical
  have hq : (4 : ℕ) = 2 ^ 2 := by norm_num
  have hm : 1 ≤ 2 := by decide
  have heven : Even 2 := by decide
  have hcard' : Fintype.card F = 4 ^ 2 := by simpa using hcard
  have hdu : Function.differentialUniformity (nihoPowerFun F 4) = 4 :=
    differentialUniformity_nihoPowerFun hq hm heven hcard'
  have hvanish : ∀ i : ℕ, i ≠ 0 → i ≠ 2 → i ≠ 4 →
      spectrumOmega (nihoPowerFun F 4) i = 0 := fun i hi0 hi2 hi4 ↦
    spectrumOmega_nihoPowerFun_eq_zero_of_notMem hq hm heven hcard' hi0 hi2 hi4 hi4
  have hIic : ∀ g : ℕ → ℕ,
      (∑ i ∈ Finset.Iic (Function.differentialUniformity (nihoPowerFun F 4)),
        g i * spectrumOmega (nihoPowerFun F 4) i) =
      g 0 * spectrumOmega (nihoPowerFun F 4) 0 +
      g 2 * spectrumOmega (nihoPowerFun F 4) 2 +
      g 4 * spectrumOmega (nihoPowerFun F 4) 4 := by
    intro g
    rw [hdu]
    let S : Finset ℕ := {0, 2, 4}
    have hsub : S ⊆ Finset.Iic 4 := by
      intro i hi
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
      rw [Finset.mem_Iic]
      rcases hi with rfl | rfl | rfl <;> decide
    have hzero : ∀ i ∈ Finset.Iic 4, i ∉ S →
        g i * spectrumOmega (nihoPowerFun F 4) i = 0 := by
      intro i _ hiS
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hiS
      rcases hiS with ⟨hi0, hi2, hi4⟩
      rw [hvanish i hi0 hi2 hi4, mul_zero]
    rw [← Finset.sum_subset hsub hzero]
    dsimp [S]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have heq1 : (spectrumOmega (nihoPowerFun F 4) 0 : ℚ) +
      (spectrumOmega (nihoPowerFun F 4) 2 : ℚ) +
      (spectrumOmega (nihoPowerFun F 4) 4 : ℚ) = 16 := by
    have h := hIic (fun _ ↦ 1)
    simp only [one_mul] at h
    have hsum := sum_spectrumOmega (K := F) (3 * 4 - 2)
    rw [← nihoPowerFun_def, hcard] at hsum
    have hnat := h.symm.trans hsum
    exact_mod_cast hnat
  have heq2 : 2 * (spectrumOmega (nihoPowerFun F 4) 2 : ℚ) +
      4 * (spectrumOmega (nihoPowerFun F 4) 4 : ℚ) = 16 := by
    have h := hIic (fun i ↦ i)
    rw [zero_mul, zero_add] at h
    have hsum := sum_mul_spectrumOmega (K := F) (3 * 4 - 2)
    rw [← nihoPowerFun_def, hcard] at hsum
    have hnat := h.symm.trans hsum
    exact_mod_cast hnat
  have heq3 : 4 * (spectrumOmega (nihoPowerFun F 4) 2 : ℚ) +
      16 * (spectrumOmega (nihoPowerFun F 4) 4 : ℚ) = 64 := by
    have : CharP F 2 := charP_two_of_card_eq hq hm hcard'
    have h := hIic (fun i ↦ i ^ 2)
    have hsum := sum_apply_mul_spectrumOmega (nihoPowerFun F 4) (fun i ↦ i ^ 2)
    have hsame := sameDiffPairs_eq_sum_diffTableCount_sq (F := F) 4
    have hval := sameDiffPairs_eq_of_even (F := F) hq hm heven hcard'
    rw [tauSeq_two] at hval
    have hnat : 4 * spectrumOmega (nihoPowerFun F 4) 2 +
        16 * spectrumOmega (nihoPowerFun F 4) 4 = sameDiffPairs F 4 := by
      have h0 : 0 ^ 2 * spectrumOmega (nihoPowerFun F 4) 0 +
          2 ^ 2 * spectrumOmega (nihoPowerFun F 4) 2 +
          4 ^ 2 * spectrumOmega (nihoPowerFun F 4) 4 =
          4 * spectrumOmega (nihoPowerFun F 4) 2 +
          16 * spectrumOmega (nihoPowerFun F 4) 4 := by ring
      exact h0.symm.trans (h.symm.trans (hsum.trans hsame.symm))
    have hrat : (4 * (spectrumOmega (nihoPowerFun F 4) 2 : ℚ) +
        16 * (spectrumOmega (nihoPowerFun F 4) 4 : ℚ)) = (sameDiffPairs F 4 : ℚ) := by
      exact_mod_cast hnat
    rw [hrat, hval]
    norm_num
  have hom2_rat : (spectrumOmega (nihoPowerFun F 4) 2 : ℚ) = 0 := by
    linear_combination heq2 - (1 / 4 : ℚ) * heq3
  have hom4_rat : (spectrumOmega (nihoPowerFun F 4) 4 : ℚ) = 4 := by
    linear_combination -(1 / 4 : ℚ) * heq2 + (1 / 8 : ℚ) * heq3
  have hom0_rat : (spectrumOmega (nihoPowerFun F 4) 0 : ℚ) = 12 := by
    linear_combination heq1 - hom2_rat - hom4_rat
  have hom0 : spectrumOmega (nihoPowerFun F 4) 0 = 12 := by exact_mod_cast hom0_rat
  have hom2 : spectrumOmega (nihoPowerFun F 4) 2 = 0 := by exact_mod_cast hom2_rat
  have hom4 : spectrumOmega (nihoPowerFun F 4) 4 = 4 := by exact_mod_cast hom4_rat
  have hvanish04 : ∀ i : ℕ, i ≠ 0 → i ≠ 4 → spectrumOmega (nihoPowerFun F 4) i = 0 := by
    intro i hi0 hi4
    by_cases hi2 : i = 2
    · subst hi2; exact hom2
    · exact hvanish i hi0 hi2 hi4
  have hDS : diffSpectrum (nihoPowerFun F 4) = {12, 4} := by
    let S : Finset ℕ := {0, 4}
    have hsub : S ⊆ Finset.Iic (Function.differentialUniformity (nihoPowerFun F 4)) := by
      intro i hi
      rw [hdu, Finset.mem_Iic]
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> decide
    have hzero : ∀ i ∈ Finset.Iic (Function.differentialUniformity (nihoPowerFun F 4)), i ∉ S →
        spectrumOmega (nihoPowerFun F 4) i = 0 := by
      intro i _ hiS
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hiS
      exact hvanish04 i hiS.1 hiS.2
    rw [diffSpectrum_eq_filter_subset hsub hzero]
    have hSval : S.val = (0 ::ₘ {4} : Multiset ℕ) := by
      change (insert (0 : ℕ) {4} : Finset ℕ).val = _
      rw [Finset.insert_val_of_notMem (by decide : (0 : ℕ) ∉ ({4} : Finset ℕ)),
        Finset.singleton_val]
    rw [hSval]
    simp [hom0, hom4]
  exact ⟨hdu, hDS, hom0, hom2, hom4, hvanish04⟩

/-- **Example 1** (`locally4.tex` lines 627–633):
when $m = 4$ and $q = 16$, $F(x) = x^{46}$ over $\mathbb{F}_{256}$ has differential uniformity
$16$ and differential spectrum $\mathrm{DS}_F = [\omega_0 = 165, \omega_2 = 60, \omega_4 = 30,
\omega_{16} = 1]$. -/
theorem example1_differentialSpectrum_m4 (hcard : Fintype.card F = 256) :
    Function.differentialUniformity (nihoPowerFun F 16) = 16 ∧
    diffSpectrum (nihoPowerFun F 16) = {165, 60, 30, 1} ∧
    spectrumOmega (nihoPowerFun F 16) 0 = 165 ∧
    spectrumOmega (nihoPowerFun F 16) 2 = 60 ∧
    spectrumOmega (nihoPowerFun F 16) 4 = 30 ∧
    spectrumOmega (nihoPowerFun F 16) 16 = 1 := by
  have hq : (16 : ℕ) = 2 ^ 4 := by norm_num
  have hm4 : 4 ≤ 4 := le_rfl
  have heven : Even 4 := by decide
  have hcard' : Fintype.card F = 16 ^ 2 := by simpa using hcard
  rcases theorem4_differentialSpectrum (F := F) hq hm4 heven hcard' with
    ⟨hdu, hDS, h0, h2, h4, h16, _, _, _⟩
  rw [tauSeq_four] at h0 h2 h4
  norm_num at h0 h2 h4
  have h0' : spectrumOmega (nihoPowerFun F 16) 0 = 165 := by exact_mod_cast h0
  have h2' : spectrumOmega (nihoPowerFun F 16) 2 = 60 := by exact_mod_cast h2
  have h4' : spectrumOmega (nihoPowerFun F 16) 4 = 30 := by exact_mod_cast h4
  rw [h0', h2', h4'] at hDS
  exact ⟨hdu, hDS, h0', h2', h4', h16⟩

/-- **Example 2** (`locally4.tex` lines 635–641):
when $m = 6$ and $q = 64$, $F(x) = x^{190}$ over $\mathbb{F}_{4096}$ has differential uniformity
$64$ and differential spectrum $\mathrm{DS}_F = [\omega_0 = 2592, \omega_2 = 990, \omega_4 = 513,
\omega_{64} = 1]$. -/
theorem example2_differentialSpectrum_m6 (hcard : Fintype.card F = 4096) :
    Function.differentialUniformity (nihoPowerFun F 64) = 64 ∧
    diffSpectrum (nihoPowerFun F 64) = {2592, 990, 513, 1} ∧
    spectrumOmega (nihoPowerFun F 64) 0 = 2592 ∧
    spectrumOmega (nihoPowerFun F 64) 2 = 990 ∧
    spectrumOmega (nihoPowerFun F 64) 4 = 513 ∧
    spectrumOmega (nihoPowerFun F 64) 64 = 1 := by
  have hq : (64 : ℕ) = 2 ^ 6 := by norm_num
  have hm4 : 4 ≤ 6 := by decide
  have heven : Even 6 := by decide
  have hcard' : Fintype.card F = 64 ^ 2 := by simpa using hcard
  rcases theorem4_differentialSpectrum (F := F) hq hm4 heven hcard' with
    ⟨hdu, hDS, h0, h2, h4, h64, _, _, _⟩
  rw [tauSeq_six] at h0 h2 h4
  norm_num at h0 h2 h4
  have h0' : spectrumOmega (nihoPowerFun F 64) 0 = 2592 := by exact_mod_cast h0
  have h2' : spectrumOmega (nihoPowerFun F 64) 2 = 990 := by exact_mod_cast h2
  have h4' : spectrumOmega (nihoPowerFun F 64) 4 = 513 := by exact_mod_cast h4
  rw [h0', h2', h4'] at hDS
  exact ⟨hdu, hDS, h0', h2', h4', h64⟩

/-- **Example 3** (`locally4.tex` lines 643–649):
when $m = 8$ and $q = 256$, $F(x) = x^{766}$ over $\mathbb{F}_{65536}$ has differential uniformity
$256$ and differential spectrum $\mathrm{DS}_F = [\omega_0 = 41115, \omega_2 = 16200,
\omega_4 = 8220, \omega_{256} = 1]$. -/
theorem example3_differentialSpectrum_m8 (hcard : Fintype.card F = 65536) :
    Function.differentialUniformity (nihoPowerFun F 256) = 256 ∧
    diffSpectrum (nihoPowerFun F 256) = {41115, 16200, 8220, 1} ∧
    spectrumOmega (nihoPowerFun F 256) 0 = 41115 ∧
    spectrumOmega (nihoPowerFun F 256) 2 = 16200 ∧
    spectrumOmega (nihoPowerFun F 256) 4 = 8220 ∧
    spectrumOmega (nihoPowerFun F 256) 256 = 1 := by
  have hq : (256 : ℕ) = 2 ^ 8 := by norm_num
  have hm4 : 4 ≤ 8 := by decide
  have heven : Even 8 := by decide
  have hcard' : Fintype.card F = 256 ^ 2 := by simpa using hcard
  rcases theorem4_differentialSpectrum (F := F) hq hm4 heven hcard' with
    ⟨hdu, hDS, h0, h2, h4, h256, _, _, _⟩
  rw [tauSeq_eight] at h0 h2 h4
  norm_num at h0 h2 h4
  have h0' : spectrumOmega (nihoPowerFun F 256) 0 = 41115 := by exact_mod_cast h0
  have h2' : spectrumOmega (nihoPowerFun F 256) 2 = 16200 := by exact_mod_cast h2
  have h4' : spectrumOmega (nihoPowerFun F 256) 4 = 8220 := by exact_mod_cast h4
  rw [h0', h2', h4'] at hDS
  exact ⟨hdu, hDS, h0', h2', h4', h256⟩

end DifferentialSpectrum

/-! ### Unconditional instantiations on `GaloisField 2 (2 * m)` -/

section GaloisFieldInstances

local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The finite field `GaloisField 2 (2 * m)` ($m \ge 1$) has cardinality $(2^m)^2$. -/
theorem card_galoisField_two_mul {m : ℕ} (hm : 1 ≤ m) :
    Nat.card (GaloisField 2 (2 * m)) = (2 ^ m) ^ 2 := by
  have hne : 2 * m ≠ 0 := by omega
  rw [GaloisField.card 2 (2 * m) hne, mul_comm 2 m, pow_mul]

/-- Unconditional instantiation of **Theorem 4** on the concrete finite field
`GaloisField 2 (2 * m)` for every even $m \ge 4$. -/
theorem galoisField_theorem4_differentialSpectrum {m : ℕ} (hm4 : 4 ≤ m) (heven : Even m) :
    let F := GaloisField 2 (2 * m)
    let q := 2 ^ m
    Function.differentialUniformity (nihoPowerFun F q) = q ∧
    diffSpectrum (nihoPowerFun F q) =
      {spectrumOmega (nihoPowerFun F q) 0,
       spectrumOmega (nihoPowerFun F q) 2,
       spectrumOmega (nihoPowerFun F q) 4, 1} ∧
    (spectrumOmega (nihoPowerFun F q) 0 : ℚ) =
      (1 / 8) * (5 * (q : ℚ) ^ 2 + (-tauSeq m + 4) * (q : ℚ) - 7) ∧
    (spectrumOmega (nihoPowerFun F q) 2 : ℚ) =
      (1 / 4) * ((q : ℚ) ^ 2 + (tauSeq m - 2) * (q : ℚ) - 1) ∧
    (spectrumOmega (nihoPowerFun F q) 4 : ℚ) =
      (1 / 8) * ((q : ℚ) ^ 2 - tauSeq m * (q : ℚ) + 1) ∧
    spectrumOmega (nihoPowerFun F q) q = 1 ∧
    (∀ i : ℕ, i ≠ 0 → i ≠ 2 → i ≠ 4 → i ≠ q →
      spectrumOmega (nihoPowerFun F q) i = 0) ∧
    IsLocallyDiff4Uniform (nihoPowerFun F q) ∧
    (∃ b : F, b ≠ 0 ∧ b ≠ 1 ∧ Function.diffTableCount (nihoPowerFun F q) 1 b = 4) := by
  let _ : Fintype (GaloisField 2 (2 * m)) := Fintype.ofFinite _
  have hm1 : 1 ≤ m := le_trans (by decide : 1 ≤ 4) hm4
  have hcard : Fintype.card (GaloisField 2 (2 * m)) = (2 ^ m) ^ 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact card_galoisField_two_mul hm1
  exact theorem4_differentialSpectrum (F := GaloisField 2 (2 * m)) rfl hm4 heven hcard

/-- Unconditional instantiation of **Remark 1** ($m = 2, q = 4$) on `GaloisField 2 4`. -/
theorem galoisField_remark1_m2 :
    let F := GaloisField 2 4
    Function.differentialUniformity (nihoPowerFun F 4) = 4 ∧
    diffSpectrum (nihoPowerFun F 4) = {12, 4} ∧
    spectrumOmega (nihoPowerFun F 4) 0 = 12 ∧
    spectrumOmega (nihoPowerFun F 4) 2 = 0 ∧
    spectrumOmega (nihoPowerFun F 4) 4 = 4 ∧
    ∀ i : ℕ, i ≠ 0 → i ≠ 4 → spectrumOmega (nihoPowerFun F 4) i = 0 := by
  let _ : Fintype (GaloisField 2 4) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 4) = 16 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 4 (by decide)]
    norm_num
  exact remark1_differentialSpectrum_m2 hcard

/-- Unconditional instantiation of **Example 1** ($m = 4, q = 16$) on `GaloisField 2 8`. -/
theorem galoisField_example1_m4 :
    let F := GaloisField 2 8
    Function.differentialUniformity (nihoPowerFun F 16) = 16 ∧
    diffSpectrum (nihoPowerFun F 16) = {165, 60, 30, 1} ∧
    spectrumOmega (nihoPowerFun F 16) 0 = 165 ∧
    spectrumOmega (nihoPowerFun F 16) 2 = 60 ∧
    spectrumOmega (nihoPowerFun F 16) 4 = 30 ∧
    spectrumOmega (nihoPowerFun F 16) 16 = 1 := by
  let _ : Fintype (GaloisField 2 8) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 8) = 256 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 8 (by decide)]
    norm_num
  exact example1_differentialSpectrum_m4 hcard

/-- Unconditional instantiation of **Example 2** ($m = 6, q = 64$) on `GaloisField 2 12`. -/
theorem galoisField_example2_m6 :
    let F := GaloisField 2 12
    Function.differentialUniformity (nihoPowerFun F 64) = 64 ∧
    diffSpectrum (nihoPowerFun F 64) = {2592, 990, 513, 1} ∧
    spectrumOmega (nihoPowerFun F 64) 0 = 2592 ∧
    spectrumOmega (nihoPowerFun F 64) 2 = 990 ∧
    spectrumOmega (nihoPowerFun F 64) 4 = 513 ∧
    spectrumOmega (nihoPowerFun F 64) 64 = 1 := by
  let _ : Fintype (GaloisField 2 12) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 12) = 4096 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 12 (by decide)]
    norm_num
  exact example2_differentialSpectrum_m6 hcard

/-- Unconditional instantiation of **Example 3** ($m = 8, q = 256$) on `GaloisField 2 16`. -/
theorem galoisField_example3_m8 :
    let F := GaloisField 2 16
    Function.differentialUniformity (nihoPowerFun F 256) = 256 ∧
    diffSpectrum (nihoPowerFun F 256) = {41115, 16200, 8220, 1} ∧
    spectrumOmega (nihoPowerFun F 256) 0 = 41115 ∧
    spectrumOmega (nihoPowerFun F 256) 2 = 16200 ∧
    spectrumOmega (nihoPowerFun F 256) 4 = 8220 ∧
    spectrumOmega (nihoPowerFun F 256) 256 = 1 := by
  let _ : Fintype (GaloisField 2 16) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 16) = 65536 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 16 (by decide)]
    norm_num
  exact example3_differentialSpectrum_m8 hcard

end GaloisFieldInstances

end Papers.arxiv_2604_13967

end
