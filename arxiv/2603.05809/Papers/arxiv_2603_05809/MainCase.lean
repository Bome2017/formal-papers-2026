module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. G. Walsh, "On an elementary method for
   solving $Ax^4-By^2=1$", arXiv:2603.05809, https://arxiv.org/abs/2603.05809v1, DOI:
   https://doi.org/10.7169/facm/251013-23-12. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: P. G. Walsh,
"On an elementary method for solving $Ax^4-By^2=1$", arXiv:2603.05809 (2026-03-06 e-print),
https://arxiv.org/abs/2603.05809v1, DOI: 10.7169/facm/251013-23-12. Original paper copyright
(c) 2026 P. G. Walsh, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2603_05809/README.md.
-/

public import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Papers.arxiv_2603_05809.Sequence

/-!
# The Main Case $n \equiv 1 \pmod{840}$ (`arXiv:2603.05809`, Section 2.2)

This module formalizes Section 2.2 (`lines 202–239`), ruling out $P_n(2) = x^2$ for every
integer $n \equiv 1 \pmod{840}$ with $n \ne 1$:
- The four-parameter construction `(paramA, paramB, threeOrd, paramD)` attached to
  $n = 1 + 840 t$ ($t \ne 0$).
- Reduction `(2.3)` (`Papers.arxiv_2603_05809.seqP_one_add_840_mul_modEq_eight_mul_sub_one`):
  $P_n(2) \equiv P_{8 b - 1}(2) \pmod{2 P_b(2) + 1}$.
- Polynomial reduction `(2.4)` (`Papers.arxiv_2603_05809.seqP_eight_mul_sub_one_modEq` and
  `Papers.arxiv_2603_05809.seqP_one_add_840_mul_modEq`):
  $P_n(2) \equiv P_b(2) - 2 Q_b(2) \pmod{2 P_b(2) + 1}$.
- Jacobi symbol evaluation (`Papers.arxiv_2603_05809.jacobiSym_seqP_one_add_840_mul`):
  $\left(\frac{P_n(2)}{2 P_b(2) + 1}\right) = \left(\frac{4 Q_b(2) + 1}{2 P_b(2) + 1}\right) = -1$.
- Main non-squareness theorem (`Papers.arxiv_2603_05809.not_isSquare_seqP_one_mod_840`).

## Source correspondence

- `bumbyness.tex`:
  - Section 2.2 (`lines 217–224`): `Papers.arxiv_2603_05809.threeOrd`,
    `Papers.arxiv_2603_05809.paramD`, `Papers.arxiv_2603_05809.paramA`,
    `Papers.arxiv_2603_05809.paramB`, `Papers.arxiv_2603_05809.paramA_mul_paramB`,
    `Papers.arxiv_2603_05809.paramA_emod_twentyFour`,
    `Papers.arxiv_2603_05809.three_dvd_paramB`, `Papers.arxiv_2603_05809.paramB_emod_four`.
  - Eqs. `(2.3)` and `(2.4)` (`lines 225–230`):
    `Papers.arxiv_2603_05809.seqP_one_add_840_mul_modEq_eight_mul_sub_one`,
    `Papers.arxiv_2603_05809.seqP_eight_mul_sub_one_modEq`,
    `Papers.arxiv_2603_05809.seqP_one_add_840_mul_modEq`.
  - Jacobi symbol chain (`lines 231–238`):
    `Papers.arxiv_2603_05809.jacobiSym_seqP_one_add_840_mul`,
    `Papers.arxiv_2603_05809.not_isSquare_seqP_one_mod_840`.
-/

public section

namespace Papers.arxiv_2603_05809

section Parameters

/-- The $3$-adic valuation parameter $c = 1 + v_3(t) = \mathrm{ord}_3(840 t)$ for nonzero $t$. -/
noncomputable def threeOrd (t : ℤ) : ℕ := 1 + padicValInt 3 t

/-- Definitional formula for `Papers.arxiv_2603_05809.threeOrd`. -/
lemma threeOrd_def (t : ℤ) : threeOrd t = 1 + padicValInt 3 t := by rfl

/-- `Papers.arxiv_2603_05809.threeOrd t` is always at least $1$. -/
lemma one_le_threeOrd (t : ℤ) : 1 ≤ threeOrd t := by
  rw [threeOrd_def]
  omega

/-- For $t \ne 0$, `Papers.arxiv_2603_05809.threeOrd t` equals $\mathrm{ord}_3(840 t)$. -/
theorem threeOrd_eq_padicValInt {t : ℤ} (ht : t ≠ 0) :
    threeOrd t = padicValInt 3 (840 * t) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h840_ne : (840 : ℕ) ≠ 0 := by decide
  have h840_abs : (840 : ℤ).natAbs = 840 := by decide
  have hv840 : multiplicity 3 840 = 1 := by
    have hle : 1 ≤ multiplicity 3 840 := one_le_multiplicity_of_dvd h840_ne (by decide)
    have hlt : ¬ 2 ≤ multiplicity 3 840 := by
      rw [← multiplicity_dvd_iff_le h840_ne]
      decide
    omega
  rw [threeOrd_def, padicValInt, padicValInt, Int.natAbs_mul, h840_abs,
    Nat.multiplicity_mul h840_ne (Int.natAbs_ne_zero.mpr ht), hv840]

/-- The auxiliary integer $d = (24 t) / 3^c$. -/
noncomputable def paramD (t : ℤ) : ℤ := (24 * t) / (3 ^ threeOrd t : ℤ)

/-- Definitional formula for `Papers.arxiv_2603_05809.paramD`. -/
lemma paramD_def (t : ℤ) : paramD t = (24 * t) / (3 ^ threeOrd t : ℤ) := by rfl

private lemma three_pow_padicValInt_dvd (t : ℤ) :
    (3 : ℤ) ^ padicValInt 3 t ∣ t :=
  padicValInt_dvd t

private lemma not_three_pow_succ_padicValInt_dvd {t : ℤ} (ht : t ≠ 0) :
    ¬ (3 : ℤ) ^ (padicValInt 3 t + 1) ∣ t := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  change ¬ ((3 : ℕ) : ℤ) ^ (padicValInt 3 t + 1) ∣ t
  rw [padicValInt_dvd_iff]
  push Not
  exact ⟨ht, Nat.lt_succ_self _⟩

/-- Exact divisibility $d \cdot 3^c = 24 t$. -/
theorem paramD_mul_threePow (t : ℤ) : paramD t * (3 : ℤ) ^ threeOrd t = 24 * t := by
  rw [paramD_def, threeOrd_def]
  obtain ⟨u, hu⟩ := three_pow_padicValInt_dvd t
  have hmul : 24 * t = (8 * u) * (3 : ℤ) ^ (1 + padicValInt 3 t) := by
    conv_lhs => rw [hu]
    rw [pow_add, pow_one]
    ring
  rw [hmul, Int.mul_ediv_cancel _ (by positivity)]

/-- For $t \ne 0$, $d \equiv 8 \pmod{24}$ or $d \equiv 16 \pmod{24}$. -/
theorem paramD_emod_twentyFour {t : ℤ} (ht : t ≠ 0) :
    paramD t % 24 = 8 ∨ paramD t % 24 = 16 := by
  obtain ⟨u, hu⟩ := three_pow_padicValInt_dvd t
  have hu_ndvd : ¬ (3 : ℤ) ∣ u := by
    intro h3u
    apply not_three_pow_succ_padicValInt_dvd ht
    rcases h3u with ⟨w, rfl⟩
    refine ⟨w, ?_⟩
    conv_lhs => rw [hu]
    rw [pow_succ]
    ring
  have hD_eq : paramD t = 8 * u := by
    have hmul := paramD_mul_threePow t
    have hpow_ne : (3 : ℤ) ^ threeOrd t ≠ 0 := by positivity
    have heq : paramD t * (3 : ℤ) ^ threeOrd t = (8 * u) * (3 : ℤ) ^ threeOrd t := by
      rw [hmul, threeOrd_def]
      conv_lhs => rw [hu]
      rw [pow_add, pow_one]
      ring
    exact mul_right_cancel₀ hpow_ne heq
  rw [hD_eq]
  have hmod3 : u % 3 = 1 ∨ u % 3 = 2 := by
    have h0 : u % 3 ≠ 0 := fun h ↦ hu_ndvd (Int.dvd_of_emod_eq_zero h)
    omega
  rcases hmod3 with h1 | h2 <;> omega

/-- The auxiliary parameter $a(t)$ paired with `Papers.arxiv_2603_05809.paramB t` so that
$a(t) b(t) = 840 t$ and $a(t) \equiv 16 \pmod{24}$ for $t \ne 0$. -/
noncomputable def paramA (t : ℤ) : ℤ :=
  if paramD t % 24 = 8 then
    if Even (threeOrd t) then 35 * paramD t else 5 * paramD t
  else
    if Even (threeOrd t) then 7 * paramD t else paramD t

/-- The auxiliary index $b(t)$ satisfying $a(t) b(t) = 840 t$, $3 \mid b(t)$, and
$b(t) \equiv 1 \pmod 4$ for $t \ne 0$. -/
noncomputable def paramB (t : ℤ) : ℤ :=
  if paramD t % 24 = 8 then
    if Even (threeOrd t) then (3 : ℤ) ^ threeOrd t else 7 * (3 : ℤ) ^ threeOrd t
  else
    if Even (threeOrd t) then 5 * (3 : ℤ) ^ threeOrd t else 35 * (3 : ℤ) ^ threeOrd t

/-- Definitional formula for `Papers.arxiv_2603_05809.paramA`. -/
lemma paramA_def (t : ℤ) :
    paramA t =
      if paramD t % 24 = 8 then
        if Even (threeOrd t) then 35 * paramD t else 5 * paramD t
      else
        if Even (threeOrd t) then 7 * paramD t else paramD t := by rfl

/-- Definitional formula for `Papers.arxiv_2603_05809.paramB`. -/
lemma paramB_def (t : ℤ) :
    paramB t =
      if paramD t % 24 = 8 then
        if Even (threeOrd t) then (3 : ℤ) ^ threeOrd t else 7 * (3 : ℤ) ^ threeOrd t
      else
        if Even (threeOrd t) then 5 * (3 : ℤ) ^ threeOrd t else 35 * (3 : ℤ) ^ threeOrd t := by rfl

/-- Fundamental product identity $a \cdot b = 840 t$. -/
theorem paramA_mul_paramB (t : ℤ) : paramA t * paramB t = 840 * t := by
  rw [paramA_def, paramB_def]
  have hD := paramD_mul_threePow t
  split_ifs <;> linear_combination 35 * hD

/-- Congruence $a \equiv 16 \pmod{24}$ for all $t \ne 0$. -/
theorem paramA_emod_twentyFour {t : ℤ} (ht : t ≠ 0) : paramA t % 24 = 16 := by
  rw [paramA_def]
  rcases paramD_emod_twentyFour ht with h8 | h16
  · simp only [h8, ↓reduceIte]
    split_ifs <;> omega
  · simp only [show paramD t % 24 ≠ 8 by omega, ↓reduceIte]
    split_ifs <;> omega

/-- Divisibility $3 \mid b$ for all $t \in \mathbb{Z}$. -/
theorem three_dvd_paramB (t : ℤ) : 3 ∣ paramB t := by
  rw [paramB_def]
  have hc : 1 ≤ threeOrd t := one_le_threeOrd t
  have h3 : (3 : ℤ) ∣ (3 : ℤ) ^ threeOrd t := dvd_pow_self 3 (by omega)
  split_ifs
  · exact h3
  · exact dvd_mul_of_dvd_right h3 7
  · exact dvd_mul_of_dvd_right h3 5
  · exact dvd_mul_of_dvd_right h3 35

private lemma three_pow_emod_four (k : ℕ) :
    ((3 : ℤ) ^ k) % 4 = if Even k then 1 else 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    by_cases hk : Even k
    · have hsucc : ¬ Even (k + 1) := Nat.not_even_iff_odd.mpr hk.add_one
      simp only [hk, hsucc, ↓reduceIte] at ih ⊢
      omega
    · have hsucc : Even (k + 1) := (Nat.not_even_iff_odd.mp hk).add_one
      simp only [hk, hsucc, ↓reduceIte] at ih ⊢
      omega

/-- Congruence $b \equiv 1 \pmod 4$ for all $t \ne 0$. -/
theorem paramB_emod_four {t : ℤ} (ht : t ≠ 0) : paramB t % 4 = 1 := by
  rw [paramB_def]
  have hpow := three_pow_emod_four (threeOrd t)
  rcases paramD_emod_twentyFour ht with h8 | h16
  · simp only [h8, ↓reduceIte]
    by_cases hc : Even (threeOrd t) <;> simp only [hc, ↓reduceIte] at hpow ⊢ <;> omega
  · simp only [show paramD t % 24 ≠ 8 by omega, ↓reduceIte]
    by_cases hc : Even (threeOrd t) <;> simp only [hc, ↓reduceIte] at hpow ⊢ <;> omega

/-- Oddness of `Papers.arxiv_2603_05809.paramB t` for all $t \ne 0$. -/
theorem odd_paramB {t : ℤ} (ht : t ≠ 0) : Odd (paramB t) := by
  have h4 := paramB_emod_four ht
  exact Int.odd_iff.mpr (by omega)

/-- Lower bound $3 \le b$ for all $t \in \mathbb{Z}$. -/
theorem three_le_paramB (t : ℤ) : 3 ≤ paramB t := by
  rw [paramB_def]
  have hc : 1 ≤ threeOrd t := one_le_threeOrd t
  have hpow : (3 : ℤ) ≤ (3 : ℤ) ^ threeOrd t := by
    calc (3 : ℤ) = (3 : ℤ) ^ 1 := (pow_one 3).symm
      _ ≤ (3 : ℤ) ^ threeOrd t := pow_le_pow_right₀ (by norm_num) hc
  split_ifs <;> linarith

end Parameters

section JacobiMainCase

/-- Shift reduction modulo $2 P_b(2) + 1$: for $t \ne 0$ and $n = 1 + 840 t$,
$P_n(2) \equiv P_{8 b - 1}(2) \pmod{2 P_b(2) + 1}$, where $b = \mathrm{paramB}(t)$. -/
theorem seqP_one_add_840_mul_modEq_eight_mul_sub_one {t : ℤ} (ht : t ≠ 0) :
    seqP 2 (1 + 840 * t) ≡ seqP 2 (8 * paramB t - 1) [ZMOD 2 * seqP 2 (paramB t) + 1] := by
  set a := paramA t
  set b := paramB t
  have hab : a * b = 840 * t := paramA_mul_paramB t
  have ha : a % 24 = 16 := paramA_emod_twentyFour ht
  have hb_odd : Odd b := odd_paramB ht
  obtain ⟨m, hm⟩ : ∃ m : ℤ, a = 24 * m - 8 := ⟨(a + 8) / 24, by omega⟩
  have h1 : 1 + 840 * t = (1 - 8 * b) + 2 * (2 * m) * (6 * b) := by
    rw [← hab, hm]
    ring
  have hodd1 : Odd (1 - 8 * b) := ⟨-4 * b, by ring⟩
  have hev6 : Even (6 * b) := ⟨3 * b, by ring⟩
  have hmodQ : seqP 2 (1 + 840 * t) ≡ seqP 2 (1 - 8 * b) [ZMOD seqQ 2 (6 * b)] := by
    rw [h1]
    exact seqP_add_two_mul_mul_modEq 2 hodd1 hev6 (2 * m)
  rw [show 1 - 8 * b = -(8 * b - 1) by ring, seqP_neg] at hmodQ
  exact hmodQ.of_dvd (two_mul_seqP_add_one_dvd_seqQ_six hb_odd)

/-- Polynomial reduction modulo $2 P_b(2) + 1$: for every odd $b \in \mathbb{Z}$,
$P_{8 b - 1}(2) \equiv P_b(2) - 2 Q_b(2) \pmod{2 P_b(2) + 1}$. -/
theorem seqP_eight_mul_sub_one_modEq {b : ℤ} (hb : Odd b) :
    seqP 2 (8 * b - 1) ≡ seqP 2 b - 2 * seqQ 2 b [ZMOD 2 * seqP 2 b + 1] := by
  set p := seqP 2 b
  set q := seqQ 2 b
  set M := 2 * p + 1
  have hM_pos : 0 < M := by
    have hp : 1 ≤ p := one_le_seqP (by omega) b
    dsimp [M]
    omega
  let N := M.natAbs
  have hN_cast : (N : ℤ) = M := Int.natAbs_of_nonneg hM_pos.le
  have hN_odd : N % 2 = 1 := by
    have hM_odd : M % 2 = 1 := by dsimp [M]; omega
    omega
  rw [seqP_eight_mul_sub_one]
  have hpell : 3 * p ^ 2 - 2 * q ^ 2 = 1 := seq_pell_odd 2 hb
  have hP2b : seqP 2 (2 * b) = 6 * p ^ 2 - 1 := by
    simpa using seqP_two_mul_of_odd 2 hb
  have hQ2b : seqQ 2 (2 * b) = 2 * p * q := seqQ_two_mul_of_odd 2 hb
  have hP4b : seqP 2 (4 * b) = 2 * seqP 2 (2 * b) ^ 2 - 1 := by
    rw [show 4 * b = 2 * (2 * b) by ring]
    exact seqP_two_mul_of_even 2 ⟨b, by ring⟩
  have hQ4b : seqQ 2 (4 * b) = 2 * seqP 2 (2 * b) * seqQ 2 (2 * b) := by
    rw [show 4 * b = 2 * (2 * b) by ring]
    exact seqQ_two_mul_of_even 2 ⟨b, by ring⟩
  have hP8b : seqP 2 (8 * b) = 2 * seqP 2 (4 * b) ^ 2 - 1 := by
    rw [show 8 * b = 2 * (4 * b) by ring]
    exact seqP_two_mul_of_even 2 ⟨2 * b, by ring⟩
  have hQ8b : seqQ 2 (8 * b) = 2 * seqP 2 (4 * b) * seqQ 2 (4 * b) := by
    rw [show 8 * b = 2 * (4 * b) by ring]
    exact seqQ_two_mul_of_even 2 ⟨2 * b, by ring⟩
  have hzmod : (2 * (seqP 2 (8 * b) - 2 * seqQ 2 (8 * b)) : ZMod N) =
      (2 * (p - 2 * q) : ZMod N) := by
    have hM0 : (M : ZMod N) = 0 := by
      rw [← hN_cast]
      norm_cast
      exact ZMod.natCast_self N
    have h2p : (2 : ZMod N) * (p : ZMod N) = -1 := by
      have h : (2 : ZMod N) * (p : ZMod N) + 1 = 0 := by
        simpa [M] using hM0
      linear_combination h
    have h4p2 : (4 : ZMod N) * (p : ZMod N) ^ 2 = 1 := by
      linear_combination ((2 : ZMod N) * (p : ZMod N) - 1) * h2p
    have h2P2b : (2 : ZMod N) * (seqP 2 (2 * b) : ZMod N) = 1 := by
      rw [hP2b]; push_cast
      linear_combination 3 * h4p2
    have h2P4b : (2 : ZMod N) * (seqP 2 (4 * b) : ZMod N) = -1 := by
      rw [hP4b]; push_cast
      linear_combination ((2 : ZMod N) * (seqP 2 (2 * b) : ZMod N) + 1) * h2P2b
    have h2P8b : (2 : ZMod N) * (seqP 2 (8 * b) : ZMod N) = -1 := by
      rw [hP8b]; push_cast
      linear_combination ((2 : ZMod N) * (seqP 2 (4 * b) : ZMod N) - 1) * h2P4b
    have hQ2b_z : (seqQ 2 (2 * b) : ZMod N) = -(q : ZMod N) := by
      rw [hQ2b]; push_cast
      linear_combination (q : ZMod N) * h2p
    have hQ4b_z : (seqQ 2 (4 * b) : ZMod N) = -(q : ZMod N) := by
      rw [hQ4b]; push_cast
      rw [hQ2b_z]
      linear_combination -(q : ZMod N) * h2P2b
    have hQ8b_z : (seqQ 2 (8 * b) : ZMod N) = (q : ZMod N) := by
      rw [hQ8b]; push_cast
      rw [hQ4b_z]
      linear_combination -(q : ZMod N) * h2P4b
    linear_combination h2P8b - 4 * hQ8b_z - h2p
  have hinv2 : (((N + 1) / 2 : ℕ) : ZMod N) * 2 = 1 := by
    have hmul : (((N + 1) / 2 * 2 : ℕ) : ZMod N) = 1 := by
      have heq : (N + 1) / 2 * 2 = N + 1 := by omega
      rw [heq, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
    simpa [Nat.cast_mul] using hmul
  have hzmod' : ((seqP 2 (8 * b) - 2 * seqQ 2 (8 * b) : ℤ) : ZMod N) =
      ((p - 2 * q : ℤ) : ZMod N) := by
    have hmul := congrArg (fun x : ZMod N ↦ (((N + 1) / 2 : ℕ) : ZMod N) * x) hzmod
    push_cast at hmul ⊢
    linear_combination hmul - ((seqP 2 (8 * b) - 2 * seqQ 2 (8 * b) : ZMod N) -
      ((p : ZMod N) - 2 * (q : ZMod N))) * hinv2
  rw [← hN_cast]
  exact (ZMod.intCast_eq_intCast_iff _ _ N).mp hzmod'

/-- Congruence modulo $2 P_b(2) + 1$: for $t \ne 0$ and $n = 1 + 840 t$,
$P_n(2) \equiv P_b(2) - 2 Q_b(2) \pmod{2 P_b(2) + 1}$, where $b = \mathrm{paramB}(t)$. -/
theorem seqP_one_add_840_mul_modEq {t : ℤ} (ht : t ≠ 0) :
    seqP 2 (1 + 840 * t) ≡ seqP 2 (paramB t) - 2 * seqQ 2 (paramB t)
      [ZMOD 2 * seqP 2 (paramB t) + 1] :=
  (seqP_one_add_840_mul_modEq_eight_mul_sub_one ht).trans
    (seqP_eight_mul_sub_one_modEq (odd_paramB ht))

/-- Main Jacobi symbol evaluation: for $t \ne 0$ and $n = 1 + 840 t$,
$\left(\frac{P_n(2)}{2 P_b(2) + 1}\right) = -1$, where $b = \mathrm{paramB}(t)$. -/
theorem jacobiSym_seqP_one_add_840_mul {t : ℤ} (ht : t ≠ 0) :
    jacobiSym (seqP 2 (1 + 840 * t)) (2 * seqP 2 (paramB t) + 1).natAbs = -1 := by
  set b := paramB t
  have hb_ge3 : 3 ≤ b := three_le_paramB t
  have hb_mod4 : b % 4 = 1 := paramB_emod_four ht
  have hb_odd : Odd b := odd_paramB ht
  set r : ℤ := (b - 1) / 2
  have hr_even : Even r := ⟨(b - 1) / 4, by dsimp [r]; omega⟩
  have hb_eq : b = 2 * r + 1 := by dsimp [r]; omega
  have hr_ge1 : 1 ≤ r := by dsimp [r]; omega
  have hPr_ge1 : 1 ≤ seqP 2 r := one_le_seqP (by omega) r
  have hQr_ge1 : 1 ≤ seqQ 2 r := one_le_seqQ (by omega) hr_ge1
  set M : ℤ := 2 * seqP 2 b + 1
  have hPb_mod8 : seqP 2 b % 8 = 1 := seqP_two_odd_emod_eight hb_odd
  have hM_pos : 0 < M := by
    have := one_le_seqP (by omega : (1 : ℤ) ≤ 2) b
    dsimp [M]; omega
  have hM_mod8 : M % 8 = 3 := by dsimp [M]; omega
  set N : ℕ := M.natAbs
  have hN_cast : (N : ℤ) = M := Int.natAbs_of_nonneg hM_pos.le
  have hN_mod8 : N % 8 = 3 := by omega
  have hN_mod4 : N % 4 = 3 := by omega
  have hN_odd : Odd N := Nat.odd_iff.mpr (by omega)
  have h24 := seqP_one_add_840_mul_modEq ht
  have hstep1 : jacobiSym (seqP 2 (1 + 840 * t)) N = jacobiSym (seqP 2 b - 2 * seqQ 2 b) N := by
    refine jacobiSym.mod_left' ?_
    rw [hN_cast]
    exact h24
  have hJ2 : jacobiSym 2 N = -1 := by
    rw [jacobiSym.at_two hN_odd, ZMod.χ₈_nat_eq_if_mod_eight]
    simp [hN_mod8, show N % 2 ≠ 0 by omega]
  have hJneg1 : jacobiSym (-1) N = -1 := by
    rw [jacobiSym.at_neg_one hN_odd, ZMod.χ₄_nat_three_mod_four hN_mod4]
  have hstep2 : jacobiSym (seqP 2 b - 2 * seqQ 2 b) N =
      -jacobiSym (2 * seqP 2 b - 4 * seqQ 2 b) N := by
    have hmul := jacobiSym.mul_left 2 (seqP 2 b - 2 * seqQ 2 b) N
    rw [hJ2, show (2 : ℤ) * (seqP 2 b - 2 * seqQ 2 b) = 2 * seqP 2 b - 4 * seqQ 2 b by ring]
      at hmul
    linarith
  have hstep3 : -jacobiSym (2 * seqP 2 b - 4 * seqQ 2 b) N =
      jacobiSym (4 * seqQ 2 b + 1) N := by
    have hmod_neg : (2 * seqP 2 b - 4 * seqQ 2 b) ≡ -(4 * seqQ 2 b + 1) [ZMOD N] := by
      rw [hN_cast]
      exact Int.modEq_iff_dvd.mpr ⟨-1, by dsimp [M]; ring⟩
    rw [jacobiSym.mod_left' hmod_neg, jacobiSym.neg _ hN_odd,
      ZMod.χ₄_nat_three_mod_four hN_mod4]
    ring
  have hPb_sq : seqP 2 b = (2 * seqP 2 r ^ 2 - 1) + 4 * seqP 2 r * seqQ 2 r := by
    rw [hb_eq]
    exact seqP_two_mul_add_one_sq hr_even
  have hQb_sq : seqQ 2 b = (2 * seqP 2 r ^ 2 - 1) + 6 * seqP 2 r * seqQ 2 r := by
    rw [hb_eq]
    exact seqQ_two_mul_add_one_sq hr_even
  have hM_expr : M = 4 * seqP 2 r ^ 2 + 8 * seqP 2 r * seqQ 2 r - 1 := by
    dsimp [M]; rw [hPb_sq]; ring
  have hNum_expr : 4 * seqQ 2 b + 1 = 8 * seqP 2 r ^ 2 + 24 * seqP 2 r * seqQ 2 r - 3 := by
    rw [hQb_sq]; ring
  set K : ℤ := 8 * seqP 2 r * seqQ 2 r - 1
  have hK_pos : 0 < K := by dsimp [K]; nlinarith
  have hK_mod4 : K % 4 = 3 := by dsimp [K]; omega
  set K_nat : ℕ := K.natAbs
  have hK_cast : (K_nat : ℤ) = K := Int.natAbs_of_nonneg hK_pos.le
  have hK_nat_mod4 : K_nat % 4 = 3 := by omega
  have hstep4 : jacobiSym (4 * seqQ 2 b + 1) N = jacobiSym K N := by
    refine jacobiSym.mod_left' ?_
    rw [hN_cast]
    exact Int.modEq_iff_dvd.mpr ⟨-2, by rw [hNum_expr, hM_expr]; dsimp [K]; ring⟩
  have hstep5 : jacobiSym (K_nat : ℤ) N = -jacobiSym (N : ℤ) K_nat :=
    jacobiSym.quadratic_reciprocity_three_mod_four hK_nat_mod4 hN_mod4
  have hstep6 : jacobiSym (N : ℤ) K_nat = jacobiSym ((2 * seqP 2 r) ^ 2) K_nat := by
    refine jacobiSym.mod_left' ?_
    rw [hK_cast, hN_cast, hM_expr]
    exact Int.modEq_iff_dvd.mpr ⟨-1, by dsimp [K]; ring⟩
  have hcop : Int.gcd (2 * seqP 2 r) K_nat = 1 := by
    refine Int.isCoprime_iff_gcd_eq_one.mp ?_
    refine ⟨4 * seqQ 2 r, -1, ?_⟩
    rw [hK_cast]
    dsimp [K]
    ring
  have hsq1 : jacobiSym ((2 * seqP 2 r) ^ 2) K_nat = 1 := jacobiSym.sq_one' hcop
  rw [hstep1, hstep2, hstep3, hstep4, ← hK_cast, hstep5, hstep6, hsq1]

/-- Non-squareness in the class $1 \pmod{840}$: for every integer $n \equiv 1 \pmod{840}$ with
$n \ne 1$, $P_n(2)$ is not a square. -/
theorem not_isSquare_seqP_one_mod_840 {n : ℤ} (hmod : n ≡ 1 [ZMOD 840]) (hne : n ≠ 1) :
    ¬ IsSquare (seqP 2 n) := by
  have hdvd : (840 : ℤ) ∣ n - 1 := Int.modEq_iff_dvd.mp hmod.symm
  obtain ⟨t, ht_eq⟩ := hdvd
  have ht : t ≠ 0 := by
    intro h0
    subst h0
    apply hne
    omega
  have hn_eq : n = 1 + 840 * t := by linear_combination ht_eq
  rw [hn_eq]
  have hjac := jacobiSym_seqP_one_add_840_mul ht
  have hnsq := ZMod.nonsquare_of_jacobiSym_eq_neg_one hjac
  rintro ⟨x, hx⟩
  apply hnsq
  refine ⟨(x : ZMod (2 * seqP 2 (paramB t) + 1).natAbs), ?_⟩
  rw [hx]
  push_cast
  ring

end JacobiMainCase

end Papers.arxiv_2603_05809
