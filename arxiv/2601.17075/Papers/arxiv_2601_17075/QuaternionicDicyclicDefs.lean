module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shayne Waldron, "The quaternionic systems
   of imprimitivity for the reflection groups of rank two", arXiv:2601.17075,
   https://arxiv.org/abs/2601.17075. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Divisors
public import Papers.arxiv_2601_17075.GeneralCriteria

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dicyclic Reflection Systems, Index Sets, and Reflection Groups

Foundational definitions and structural lemmas for the dicyclic ($K = \mathcal{D}_n$) family of
imprimitive quaternionic reflection groups in Section 5 of Shayne Waldron, *The quaternionic
systems of imprimitivity for the reflection groups of rank two* (`arXiv:2601.17075`).

## Main declarations

* `dicyclicGen`, `coe_dicyclicGen`, `coe_dicyclicGen_pow`, `dicyclicGen_pow_n`,
  `dicyclicGen_pow_two_mul`, `dicyclicGen_pow_mod`, `dicyclicGen_pow_mul_unitJ`,
  `unitJ_mul_dicyclicGen_pow`, `coe_dicyclicGen_pow_mul_unitJ`, `dicyclicGen_pow_eq_one_iff`,
  `dicyclicGen_pow_eq_neg_one_iff`, `dicyclicGen_pow_re_eq_zero_iff`, `dicyclicGen_pow_eq_iff`:
  rotation generator $\omega = e^{\pi i/n}$ of $\mathcal{D}_n$ and Eq. `Dntwotypes`.
* `omegaIndexSet`, `mem_omegaIndexSet_iff`, `dicyclicReflSystem`, `dicyclicReflSystem_eq`,
  `natCard_dicyclicReflSystem`: index set $\Omega_n$ (Eq. `Andefn`), reflection systems
  $L_{(a,b)}^{(n)}$, and cardinality $|L_{(a,b)}^{(n)}| = 2n/a + 2n/b$ (Eq. `Labnsize`).
* `lambdaIndexSet`, `mem_lambdaIndexSet_iff`, `lambdaStarIndexSet`, `mem_lambdaStarIndexSet_iff`,
  `two_mul_card_lambdaStarIndexSet`, `dicyclic_r_pos_and_dvd`, `dicyclic_diag_cond_iff`:
  index sets $\Lambda_n$ (Eq. `gLndefn`) and $\Lambda_n^*$ (Eq. `Gnabrquaternionic`), with
  $|\Lambda_n^*| = \tau(2n^2)/2$ and diagonal order condition.
* `isImprimitivitySystem_imprimitiveReflGroup_orthSystem_zero`, `quatDicyclicGroup`,
  `quatDicyclicFullGroup`, `quatDicyclicHalfGroup`, `isUnitarySubgroup_quatDicyclicGroup`,
  `isIrreducible_quatDicyclicGroup`, `isUnitarySubgroup_quatDicyclicFullGroup`,
  `isIrreducible_quatDicyclicFullGroup`, `isUnitarySubgroup_quatDicyclicHalfGroup`,
  `isIrreducible_quatDicyclicHalfGroup`: dicyclic imprimitive reflection groups (Eqs. `Gnabrdefn`,
  `DnHDn`, Table `TOIDngroups-table`).
* `taylorNu`, `taylorKappa`, `taylorIndexSet`, `mem_taylorIndexSet_iff`, `dvd_taylorNu_mul_sub`,
  `dvd_taylorKappa_mul_add`, `taylorIndexSet_to_lambdaIndexSet`, `div_two_eq_div_of_dvd_two_mul`,
  `taylorDiagGen`, `taylorDiagInvGen`, `taylorDicyclicGroup`, `diagReflRight_one`,
  `diagReflRight_mul`, `diagReflRight_pow`, `diagReflRight_inv`, `diagRefl_pow`,
  `diagRefl_comm_diagReflRight`, `taylorDiagGen_pow`, `swapRefl_one_conj_diagRefl`,
  `taylorDicyclicGroup_eq_imprimitiveReflGroup`: Taylor's standard copy
  $G(\mathcal{D}_n, \mathcal{C}_r, \psi_c)$ and generator recovery (Example `TGnabr`).

## Source correspondence

* `systems-imprimitivity.tex` (`arXiv:2601.17075`):
  - Table `\label{TOIDngroups-table}` ($\mathcal{D}_n$ rows, lines 880–885);
  - Section 5 (`\label{Dntwotypes}`, $|\Lambda_n^*| = \tau(2n^2)/2$,
    Example `\label{TGnabr}`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2601_17075

/-! ### 1. Dicyclic Rotation Generator $\omega = e^{\pi i/n}$ and Relations -/

section DicyclicGen

/-- The dicyclic rotation generator $\omega = e^{\pi i/n} \in \mathrm{unitary}(\mathbb{H})$. -/
noncomputable def dicyclicGen (n : ℕ) : unitary ℍ[ℝ] :=
  Quaternion.binaryDihedralUnitaryRotation n

theorem dicyclicGen_def (n : ℕ) :
    dicyclicGen n = Quaternion.binaryDihedralUnitaryRotation n := by rfl

@[simp] theorem coe_dicyclicGen (n : ℕ) :
    (dicyclicGen n : ℍ[ℝ]) = ⟨Real.cos (Real.pi / n), Real.sin (Real.pi / n), 0, 0⟩ :=
  Quaternion.coe_binaryDihedralUnitaryRotation n

/-- Coordinate power formula for `dicyclicGen n ^ k`. -/
theorem coe_dicyclicGen_pow (n k : ℕ) :
    ((dicyclicGen n ^ k : unitary ℍ[ℝ]) : ℍ[ℝ]) =
      ⟨Real.cos (k * (Real.pi / n)), Real.sin (k * (Real.pi / n)), 0, 0⟩ := by
  induction k with
  | zero => ext <;> simp
  | succ k ih =>
    rw [pow_succ, Submonoid.coe_mul, ih, coe_dicyclicGen]
    ext <;> simp [Nat.cast_add, add_mul, Real.cos_add, Real.sin_add] <;> ring

/-- For $n \ge 1$, $\omega^n = -1$. -/
theorem dicyclicGen_pow_n {n : ℕ} (hn : 1 ≤ n) : dicyclicGen n ^ n = -1 := by
  apply Subtype.ext
  rw [coe_dicyclicGen_pow]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : (n : ℝ) * (Real.pi / (n : ℝ)) = Real.pi := mul_div_cancel₀ Real.pi hn0
  rw [hpi, Real.cos_pi, Real.sin_pi]
  ext <;> simp [Unitary.coe_neg]

/-- $\omega^{2n} = 1$ for all $n$. -/
theorem dicyclicGen_pow_two_mul (n : ℕ) : dicyclicGen n ^ (2 * n) = 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [mul_comm, pow_mul, dicyclicGen_pow_n (Nat.one_le_iff_ne_zero.mpr hn), neg_one_sq]

/-- Periodicity modulo $2n$: $\omega^k = \omega^{k \bmod 2n}$. -/
theorem dicyclicGen_pow_mod (n k : ℕ) :
    dicyclicGen n ^ k = dicyclicGen n ^ (k % (2 * n)) := by
  conv_lhs => rw [← Nat.div_add_mod k (2 * n), pow_add, pow_mul, dicyclicGen_pow_two_mul,
    one_pow, one_mul]

/-- **Eq. `Dntwotypes`**: $\omega^k j = j \omega^{-k}$ in `unitary ℍ[ℝ]`. -/
theorem dicyclicGen_pow_mul_unitJ (n k : ℕ) :
    dicyclicGen n ^ k * Quaternion.unitJ = Quaternion.unitJ * (dicyclicGen n ^ k)⁻¹ := by
  apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star,
    coe_dicyclicGen_pow, Quaternion.coe_unitJ]
  ext <;> simp

/-- Reversed commutation: $j \omega^k = \omega^{-k} j$. -/
theorem unitJ_mul_dicyclicGen_pow (n k : ℕ) :
    Quaternion.unitJ * dicyclicGen n ^ k = (dicyclicGen n ^ k)⁻¹ * Quaternion.unitJ := by
  have h := dicyclicGen_pow_mul_unitJ n k
  calc Quaternion.unitJ * dicyclicGen n ^ k
      = (dicyclicGen n ^ k)⁻¹ * (dicyclicGen n ^ k * Quaternion.unitJ) * dicyclicGen n ^ k := by
        group
    _ = (dicyclicGen n ^ k)⁻¹ * (Quaternion.unitJ * (dicyclicGen n ^ k)⁻¹) *
        dicyclicGen n ^ k := by rw [h]
    _ = (dicyclicGen n ^ k)⁻¹ * Quaternion.unitJ := by group

/-- Coordinates of $\omega^k j$: purely in the $j, k$-plane. -/
theorem coe_dicyclicGen_pow_mul_unitJ (n k : ℕ) :
    ((dicyclicGen n ^ k * Quaternion.unitJ : unitary ℍ[ℝ]) : ℍ[ℝ]) =
      ⟨0, 0, Real.cos (k * (Real.pi / n)), Real.sin (k * (Real.pi / n))⟩ := by
  rw [Submonoid.coe_mul, coe_dicyclicGen_pow, Quaternion.coe_unitJ]
  ext <;> simp

/-- For $n \ge 1$, $\omega^k = 1 \iff 2n \mid k$. -/
theorem dicyclicGen_pow_eq_one_iff {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    dicyclicGen n ^ k = 1 ↔ 2 * n ∣ k := by
  constructor
  · intro hk
    rw [dicyclicGen_pow_mod] at hk
    set r := k % (2 * n)
    have hr : r < 2 * n := Nat.mod_lt k (by omega)
    have hre : Real.cos (r * (Real.pi / n)) = 1 := by
      have h := congrArg (fun u : unitary ℍ[ℝ] ↦ (u : ℍ[ℝ]).re) hk
      rw [coe_dicyclicGen_pow] at h; simpa using h
    have him : Real.sin (r * (Real.pi / n)) = 0 := by
      have h := congrArg (fun u : unitary ℍ[ℝ] ↦ (u : ℍ[ℝ]).imI) hk
      rw [coe_dicyclicGen_pow] at h; simpa using h
    have hr0 : r = 0 := by
      by_contra hne
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      rcases lt_trichotomy r n with hlt | heq | hgt
      · have hpos : 0 < (r : ℝ) * (Real.pi / (n : ℝ)) := by
          have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hne)
          exact mul_pos hr_pos (div_pos Real.pi_pos hn_pos)
        have hlt_pi : (r : ℝ) * (Real.pi / (n : ℝ)) < Real.pi := by
          rw [mul_div_assoc', div_lt_iff₀ hn_pos]
          have : (r : ℝ) < (n : ℝ) := by exact_mod_cast hlt
          nlinarith [Real.pi_pos]
        exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi).ne' him
      · have hpi : (n : ℝ) * (Real.pi / (n : ℝ)) = Real.pi := mul_div_cancel₀ Real.pi hn_pos.ne'
        rw [heq, hpi, Real.cos_pi] at hre
        norm_num at hre
      · have hpos : 0 < ((r - n : ℕ) : ℝ) * (Real.pi / (n : ℝ)) := by
          have hr_pos : (0 : ℝ) < ((r - n : ℕ) : ℝ) := by exact_mod_cast (show 0 < r - n by omega)
          exact mul_pos hr_pos (div_pos Real.pi_pos hn_pos)
        have hlt_pi : ((r - n : ℕ) : ℝ) * (Real.pi / (n : ℝ)) < Real.pi := by
          rw [mul_div_assoc', div_lt_iff₀ hn_pos]
          have : ((r - n : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (show r - n < n by omega)
          nlinarith [Real.pi_pos]
        have hsum : (r : ℝ) * (Real.pi / (n : ℝ)) =
            ((r - n : ℕ) : ℝ) * (Real.pi / (n : ℝ)) + Real.pi := by
          rw [Nat.cast_sub hgt.le]
          field_simp [hn_pos.ne']
          ring
        rw [hsum, Real.sin_add_pi, neg_eq_zero] at him
        exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi).ne' him
    exact Nat.dvd_of_mod_eq_zero hr0
  · rintro ⟨m, rfl⟩
    rw [pow_mul, dicyclicGen_pow_two_mul, one_pow]

/-- For $n \ge 1$, $\omega^k = -1 \iff k \bmod (2n) = n$. -/
theorem dicyclicGen_pow_eq_neg_one_iff {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    dicyclicGen n ^ k = -1 ↔ k % (2 * n) = n := by
  have hiff : dicyclicGen n ^ k = -1 ↔ dicyclicGen n ^ (k + n) = 1 := by
    rw [pow_add, dicyclicGen_pow_n hn]
    constructor
    · intro h; rw [h]; simp
    · intro h
      have := congrArg (· * (-1 : unitary ℍ[ℝ])) h
      simpa [mul_assoc] using this
  rw [hiff, dicyclicGen_pow_eq_one_iff hn]
  constructor
  · intro hd
    have hm : (k + n) % (2 * n) = 0 := Nat.mod_eq_zero_of_dvd hd
    have hlt := Nat.mod_lt k (show 0 < 2 * n by omega)
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show n < 2 * n by omega)] at hm
    by_cases hge : 2 * n ≤ k % (2 * n) + n
    · rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hm; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hm; omega
  · intro h
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h, Nat.mod_eq_of_lt (show n < 2 * n by omega),
      show n + n = 2 * n by omega, Nat.mod_self]

/-- For $n \ge 1$, $\Re(\omega^k) = 0 \iff \omega^{2k} = -1 \iff (2k) \bmod (2n) = n$. -/
theorem dicyclicGen_pow_re_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ((dicyclicGen n ^ k : unitary ℍ[ℝ]) : ℍ[ℝ]).re = 0 ↔ (2 * k) % (2 * n) = n := by
  rw [← dicyclicGen_pow_eq_neg_one_iff hn (2 * k)]
  have hsq : dicyclicGen n ^ (2 * k) = dicyclicGen n ^ k * dicyclicGen n ^ k := by
    rw [two_mul, pow_add]
  rw [hsq]
  constructor
  · intro hre
    rw [coe_dicyclicGen_pow] at hre
    have hcos : Real.cos (k * (Real.pi / n)) = 0 := hre
    have hsin2 : Real.sin (k * (Real.pi / n)) ^ 2 = 1 := by
      have := Real.cos_sq_add_sin_sq (k * (Real.pi / n)); rw [hcos] at this; linarith
    apply Subtype.ext
    rw [Submonoid.coe_mul, coe_dicyclicGen_pow]
    ext <;> simp [hcos, Unitary.coe_neg]
    linarith
  · intro hneg
    have hre := congrArg (fun u : unitary ℍ[ℝ] ↦ (u : ℍ[ℝ]).re) hneg
    rw [Submonoid.coe_mul, coe_dicyclicGen_pow, Unitary.coe_neg] at hre
    simp only [Quaternion.re_mul, mul_zero, sub_zero, OneMemClass.coe_one] at hre
    have hneg1 : (-1 : ℍ[ℝ]).re = -1 := by simp
    rw [hneg1] at hre
    have hcs := Real.cos_sq_add_sin_sq (k * (Real.pi / n))
    rw [coe_dicyclicGen_pow]
    dsimp only
    nlinarith

/-- Equality of powers of `dicyclicGen n` modulo $2n$. -/
theorem dicyclicGen_pow_eq_iff {n : ℕ} (hn : 1 ≤ n) (k₁ k₂ : ℕ) :
    dicyclicGen n ^ k₁ = dicyclicGen n ^ k₂ ↔ k₁ % (2 * n) = k₂ % (2 * n) := by
  constructor
  · intro h
    rw [dicyclicGen_pow_mod n k₁, dicyclicGen_pow_mod n k₂] at h
    set r₁ := k₁ % (2 * n)
    set r₂ := k₂ % (2 * n)
    have hr₁ : r₁ < 2 * n := Nat.mod_lt k₁ (by omega)
    have hr₂ : r₂ < 2 * n := Nat.mod_lt k₂ (by omega)
    rcases le_total r₁ r₂ with hle | hle
    · have hd : dicyclicGen n ^ (r₂ - r₁) = 1 := by
        have hadd : dicyclicGen n ^ r₁ * dicyclicGen n ^ (r₂ - r₁) = dicyclicGen n ^ r₂ := by
          rw [← pow_add, Nat.add_sub_of_le hle]
        rw [h] at hadd
        exact mul_left_cancel (hadd.trans (mul_one _).symm)
      have hdvd := (dicyclicGen_pow_eq_one_iff hn (r₂ - r₁)).mp hd
      rcases Nat.eq_zero_or_pos (r₂ - r₁) with hz | hpos
      · omega
      · exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
    · have hd : dicyclicGen n ^ (r₁ - r₂) = 1 := by
        have hadd : dicyclicGen n ^ r₂ * dicyclicGen n ^ (r₁ - r₂) = dicyclicGen n ^ r₁ := by
          rw [← pow_add, Nat.add_sub_of_le hle]
        rw [← h] at hadd
        exact mul_left_cancel (hadd.trans (mul_one _).symm)
      have hdvd := (dicyclicGen_pow_eq_one_iff hn (r₁ - r₂)).mp hd
      rcases Nat.eq_zero_or_pos (r₁ - r₂) with hz | hpos
      · omega
      · exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
  · intro h
    rw [dicyclicGen_pow_mod n k₁, dicyclicGen_pow_mod n k₂, h]

end DicyclicGen

/-! ### 2. Index Set $\Omega_n$ and Reflection Systems $L_{(a,b)}^{(n)}$ (Eqs. `Andefn`, `Labnsize`)
-/

section OmegaAndReflSystem

/-- **Eq. `Andefn`**: The index set
$\Omega_n = \{(a, b) : 1 \le a \le b \le n,\; a \mid n,\; b \mid n,\; \gcd(a, b) = 1\}$. -/
def omegaIndexSet (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter
    fun p ↦ p.1 ≤ p.2 ∧ p.1 ∣ n ∧ p.2 ∣ n ∧ Nat.Coprime p.1 p.2

theorem mem_omegaIndexSet_iff {n : ℕ} {p : ℕ × ℕ} :
    p ∈ omegaIndexSet n ↔
      1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n ∧ p.1 ∣ n ∧ p.2 ∣ n ∧ Nat.Coprime p.1 p.2 := by
  simp only [omegaIndexSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, _⟩, ⟨_, h4⟩⟩, hle, ha, hb, hcop⟩
    exact ⟨h1, hle, h4, ha, hb, hcop⟩
  · rintro ⟨h1, hle, h4, ha, hb, hcop⟩
    exact ⟨⟨⟨h1, hle.trans h4⟩, ⟨h1.trans hle, h4⟩⟩, hle, ha, hb, hcop⟩

/-- The reflection system $L_{(a,b)}^{(n)} = L(\{1, \omega^a, j, \omega^b j\})$ for $\mathcal{D}_n$.
-/
noncomputable def dicyclicReflSystem (n a b : ℕ) : Set ℍ[ℝ] :=
  {x | reflSystemClosure
    {1, ((dicyclicGen n ^ a : unitary ℍ[ℝ]) : ℍ[ℝ]), (Quaternion.unitJ : ℍ[ℝ]),
      ((dicyclicGen n ^ b * Quaternion.unitJ : unitary ℍ[ℝ]) : ℍ[ℝ])} x}

/-- Explicit enumeration of the elements of $L_{(a,b)}^{(n)}$ for $n \ge 1$ and
$(a, b) \in \Omega_n$. -/
theorem dicyclicReflSystem_eq {n a b : ℕ} (hn : 1 ≤ n) (hab : (a, b) ∈ omegaIndexSet n) :
    dicyclicReflSystem n a b =
      {x | ∃ m < 2 * n / a, x = ((dicyclicGen n ^ (m * a) : unitary ℍ[ℝ]) : ℍ[ℝ])} ∪
      {x | ∃ l < 2 * n / b,
        x = ((dicyclicGen n ^ (l * b) * Quaternion.unitJ : unitary ℍ[ℝ]) : ℍ[ℝ])} := by
  obtain ⟨ha1, hle, _, ha_dvd, hb_dvd, _⟩ := mem_omegaIndexSet_iff.mp hab
  have hb1 : 1 ≤ b := le_trans ha1 hle
  have ha_2n : a ∣ 2 * n := dvd_mul_of_dvd_right ha_dvd 2
  have hb_2n : b ∣ 2 * n := dvd_mul_of_dvd_right hb_dvd 2
  have hqa_pos : 0 < 2 * n / a := Nat.div_pos (Nat.le_of_dvd (by omega) ha_2n) (by omega)
  have hqb_pos : 0 < 2 * n / b := Nat.div_pos (Nat.le_of_dvd (by omega) hb_2n) (by omega)
  have hmod_a (t : ℕ) : ∃ m < 2 * n / a,
      dicyclicGen n ^ (t * a) = dicyclicGen n ^ (m * a) := by
    refine ⟨t % (2 * n / a), Nat.mod_lt t hqa_pos, ?_⟩
    rw [dicyclicGen_pow_eq_iff hn]
    have hmul : (t % (2 * n / a)) * a = (t * a) % ((2 * n / a) * a) :=
      (Nat.mul_mod_mul_right a t (2 * n / a)).symm
    rw [Nat.div_mul_cancel ha_2n] at hmul
    rw [hmul, Nat.mod_mod]
  have hmod_b (t : ℕ) : ∃ l < 2 * n / b,
      dicyclicGen n ^ (t * b) * Quaternion.unitJ = dicyclicGen n ^ (l * b) * Quaternion.unitJ := by
    refine ⟨t % (2 * n / b), Nat.mod_lt t hqb_pos, ?_⟩
    congr 1
    rw [dicyclicGen_pow_eq_iff hn]
    have hmul : (t % (2 * n / b)) * b = (t * b) % ((2 * n / b) * b) :=
      (Nat.mul_mod_mul_right b t (2 * n / b)).symm
    rw [Nat.div_mul_cancel hb_2n] at hmul
    rw [hmul, Nat.mod_mod]
  have hinv_pow (k : ℕ) : (dicyclicGen n ^ k)⁻¹ = dicyclicGen n ^ (2 * n - k % (2 * n)) := by
    apply inv_eq_of_mul_eq_one_right
    rw [dicyclicGen_pow_mod n k, ← pow_add,
      Nat.add_sub_of_le (Nat.mod_lt k (by omega)).le, dicyclicGen_pow_two_mul]
  have hstar_j (k : ℕ) :
      star ((dicyclicGen n ^ k * Quaternion.unitJ : unitary ℍ[ℝ]) : ℍ[ℝ]) =
        ((dicyclicGen n ^ (n + k) * Quaternion.unitJ : unitary ℍ[ℝ]) : ℍ[ℝ]) := by
    rw [coe_dicyclicGen_pow_mul_unitJ, coe_dicyclicGen_pow_mul_unitJ]
    have hpi : ((n + k : ℕ) : ℝ) * (Real.pi / (n : ℝ)) =
        (k : ℝ) * (Real.pi / (n : ℝ)) + Real.pi := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hn0]; ring
    rw [hpi, Real.cos_add_pi, Real.sin_add_pi]
    ext <;> simp
  ext x
  constructor
  · intro hx
    induction hx with
    | of hmem =>
      rcases hmem with rfl | rfl | rfl | rfl
      · left; exact ⟨0, hqa_pos, by simp⟩
      · left; obtain ⟨m, hm, heq⟩ := hmod_a 1
        exact ⟨m, hm, by simpa using congrArg Subtype.val heq⟩
      · right; exact ⟨0, hqb_pos, by simp⟩
      · right; obtain ⟨l, hl, heq⟩ := hmod_b 1
        exact ⟨l, hl, by simpa using congrArg Subtype.val heq⟩
    | op _ _ iha ihb =>
      rcases iha with ⟨m₁, _, rfl⟩ | ⟨l₁, _, rfl⟩ <;> rcases ihb with ⟨m₂, _, rfl⟩ | ⟨l₂, _, rfl⟩
      · left
        rw [reflOp_unitary (dicyclicGen n ^ (m₁ * a)) (dicyclicGen n ^ (m₂ * a)),
          ← Unitary.coe_star, Unitary.star_eq_inv, hinv_pow, ← Submonoid.coe_mul,
          ← Submonoid.coe_mul, ← pow_add, ← pow_add]
        have hdvd_r : a ∣ (2 * n - (m₂ * a) % (2 * n)) := by
          have : (m₂ * a) % (2 * n) = (m₂ % (2 * n / a)) * a := by
            have h := Nat.mul_mod_mul_right a m₂ (2 * n / a)
            rwa [Nat.div_mul_cancel ha_2n] at h
          rw [this]
          exact Nat.dvd_sub ha_2n (dvd_mul_left a _)
        obtain ⟨q, hq⟩ := hdvd_r
        have hexp : m₁ * a + (2 * n - (m₂ * a) % (2 * n)) + m₁ * a = (m₁ + q + m₁) * a := by
          rw [hq]; ring
        rw [hexp]
        obtain ⟨m, hm, heq⟩ := hmod_a (m₁ + q + m₁)
        exact ⟨m, hm, congrArg Subtype.val heq⟩
      · right
        rw [reflOp_unitary (dicyclicGen n ^ (m₁ * a))
          (dicyclicGen n ^ (l₂ * b) * Quaternion.unitJ), hstar_j, ← Submonoid.coe_mul,
          ← Submonoid.coe_mul, mul_assoc, mul_assoc, unitJ_mul_dicyclicGen_pow, ← mul_assoc,
          ← mul_assoc]
        have hcancel : dicyclicGen n ^ (m₁ * a) * dicyclicGen n ^ (n + l₂ * b) *
            (dicyclicGen n ^ (m₁ * a))⁻¹ = dicyclicGen n ^ (n + l₂ * b) := by
          rw [← pow_add, add_comm (m₁ * a), pow_add, mul_assoc, mul_inv_cancel, mul_one]
        rw [hcancel]
        have hexp : n + l₂ * b = (n / b + l₂) * b := by
          rw [add_mul, Nat.div_mul_cancel hb_dvd]
        rw [hexp]
        obtain ⟨l, hl, heq⟩ := hmod_b (n / b + l₂)
        exact ⟨l, hl, congrArg Subtype.val heq⟩
      · left
        rw [reflOp_unitary (dicyclicGen n ^ (l₁ * b) * Quaternion.unitJ)
          (dicyclicGen n ^ (m₂ * a)), ← Unitary.coe_star, Unitary.star_eq_inv,
          ← Submonoid.coe_mul, ← Submonoid.coe_mul]
        have hprod : dicyclicGen n ^ (l₁ * b) * Quaternion.unitJ * (dicyclicGen n ^ (m₂ * a))⁻¹ *
            (dicyclicGen n ^ (l₁ * b) * Quaternion.unitJ) = dicyclicGen n ^ (n + m₂ * a) := by
          have hjinv : Quaternion.unitJ * (dicyclicGen n ^ (m₂ * a))⁻¹ =
              dicyclicGen n ^ (m₂ * a) * Quaternion.unitJ := (dicyclicGen_pow_mul_unitJ n _).symm
          have hjj : Quaternion.unitJ * Quaternion.unitJ = -1 := by
            ext <;> simp [Unitary.coe_neg]
          calc dicyclicGen n ^ (l₁ * b) * Quaternion.unitJ * (dicyclicGen n ^ (m₂ * a))⁻¹ *
                (dicyclicGen n ^ (l₁ * b) * Quaternion.unitJ)
              = dicyclicGen n ^ (l₁ * b) * (Quaternion.unitJ * (dicyclicGen n ^ (m₂ * a))⁻¹) *
                dicyclicGen n ^ (l₁ * b) * Quaternion.unitJ := by group
            _ = dicyclicGen n ^ (l₁ * b) * dicyclicGen n ^ (m₂ * a) *
                (Quaternion.unitJ * dicyclicGen n ^ (l₁ * b)) * Quaternion.unitJ := by
                rw [hjinv]; group
            _ = dicyclicGen n ^ (l₁ * b) * dicyclicGen n ^ (m₂ * a) *
                (dicyclicGen n ^ (l₁ * b))⁻¹ * (Quaternion.unitJ * Quaternion.unitJ) := by
                rw [unitJ_mul_dicyclicGen_pow]; group
            _ = dicyclicGen n ^ (m₂ * a) * (-1) := by
                rw [hjj, ← pow_add, add_comm (l₁ * b), pow_add]; group
            _ = dicyclicGen n ^ (n + m₂ * a) := by
                rw [pow_add, dicyclicGen_pow_n hn, mul_neg_one, neg_one_mul]
        rw [hprod]
        have hexp : n + m₂ * a = (n / a + m₂) * a := by
          rw [add_mul, Nat.div_mul_cancel ha_dvd]
        rw [hexp]
        obtain ⟨m, hm, heq⟩ := hmod_a (n / a + m₂)
        exact ⟨m, hm, congrArg Subtype.val heq⟩
      · right
        rw [reflOp_unitary (dicyclicGen n ^ (l₁ * b) * Quaternion.unitJ)
          (dicyclicGen n ^ (l₂ * b) * Quaternion.unitJ), hstar_j, ← Submonoid.coe_mul,
          ← Submonoid.coe_mul]
        have hprod : dicyclicGen n ^ (l₁ * b) * Quaternion.unitJ *
            (dicyclicGen n ^ (n + l₂ * b) * Quaternion.unitJ) *
            (dicyclicGen n ^ (l₁ * b) * Quaternion.unitJ) =
            dicyclicGen n ^ (l₁ * b + (2 * n - (l₂ * b) % (2 * n)) + l₁ * b) *
              Quaternion.unitJ := by
          have hjj : Quaternion.unitJ * Quaternion.unitJ = -1 := by
            ext <;> simp [Unitary.coe_neg]
          have h1 : dicyclicGen n ^ (l₁ * b) * Quaternion.unitJ *
              (dicyclicGen n ^ (n + l₂ * b) * Quaternion.unitJ) *
              (dicyclicGen n ^ (l₁ * b) * Quaternion.unitJ) =
              dicyclicGen n ^ (l₁ * b) * (dicyclicGen n ^ (n + l₂ * b))⁻¹ * (-1) *
              dicyclicGen n ^ (l₁ * b) * Quaternion.unitJ := by
            calc dicyclicGen n ^ (l₁ * b) * Quaternion.unitJ *
                  (dicyclicGen n ^ (n + l₂ * b) * Quaternion.unitJ) *
                  (dicyclicGen n ^ (l₁ * b) * Quaternion.unitJ)
                = dicyclicGen n ^ (l₁ * b) * (Quaternion.unitJ * dicyclicGen n ^ (n + l₂ * b)) *
                  Quaternion.unitJ * dicyclicGen n ^ (l₁ * b) * Quaternion.unitJ := by group
              _ = dicyclicGen n ^ (l₁ * b) * (dicyclicGen n ^ (n + l₂ * b))⁻¹ *
                  (Quaternion.unitJ * Quaternion.unitJ) * dicyclicGen n ^ (l₁ * b) *
                  Quaternion.unitJ := by rw [unitJ_mul_dicyclicGen_pow]; group
              _ = _ := by rw [hjj]
          rw [h1]
          have h2 : (dicyclicGen n ^ (n + l₂ * b))⁻¹ * (-1) = (dicyclicGen n ^ (l₂ * b))⁻¹ := by
            rw [pow_add, dicyclicGen_pow_n hn, mul_inv_rev]
            have hneg_inv : (-1 : unitary ℍ[ℝ])⁻¹ = -1 := inv_eq_of_mul_eq_one_right (by simp)
            rw [hneg_inv, mul_assoc, neg_one_mul, neg_neg, mul_one]
          rw [mul_assoc (dicyclicGen n ^ (l₁ * b)), h2, hinv_pow, ← pow_add, ← pow_add]
        rw [hprod]
        have hdvd_r : b ∣ (2 * n - (l₂ * b) % (2 * n)) := by
          have : (l₂ * b) % (2 * n) = (l₂ % (2 * n / b)) * b := by
            have h := Nat.mul_mod_mul_right b l₂ (2 * n / b)
            rwa [Nat.div_mul_cancel hb_2n] at h
          rw [this]
          exact Nat.dvd_sub hb_2n (dvd_mul_left b _)
        obtain ⟨q, hq⟩ := hdvd_r
        have hexp : l₁ * b + (2 * n - (l₂ * b) % (2 * n)) + l₁ * b = (l₁ + q + l₁) * b := by
          rw [hq]; ring
        rw [hexp]
        obtain ⟨l, hl, heq⟩ := hmod_b (l₁ + q + l₁)
        exact ⟨l, hl, congrArg Subtype.val heq⟩
  · have hmem_a : ∀ m : ℕ, ((dicyclicGen n ^ (m * a) : unitary ℍ[ℝ]) : ℍ[ℝ]) ∈
        dicyclicReflSystem n a b := by
      intro m
      induction m using Nat.twoStepInduction with
      | zero => exact reflSystemClosure.of (by simp)
      | one => exact reflSystemClosure.of (by simp)
      | more m ih0 ih1 =>
        have hstep : reflOp ((dicyclicGen n ^ ((m + 1) * a) : unitary ℍ[ℝ]) : ℍ[ℝ])
            ((dicyclicGen n ^ (m * a) : unitary ℍ[ℝ]) : ℍ[ℝ]) =
            ((dicyclicGen n ^ ((m + 2) * a) : unitary ℍ[ℝ]) : ℍ[ℝ]) := by
          rw [reflOp_unitary (dicyclicGen n ^ ((m + 1) * a)) (dicyclicGen n ^ (m * a)),
            ← Unitary.coe_star, Unitary.star_eq_inv, ← Submonoid.coe_mul, ← Submonoid.coe_mul]
          congr 1
          have h1 : (m + 1) * a = m * a + a := by ring
          have h2 : (m + 2) * a = (m + 1) * a + a := by ring
          rw [h2, h1, pow_add, pow_add, pow_add]
          group
        exact hstep ▸ reflSystemClosure.op ih1 ih0
    have hmem_b : ∀ l : ℕ, ((dicyclicGen n ^ (l * b) * Quaternion.unitJ : unitary ℍ[ℝ]) : ℍ[ℝ]) ∈
        dicyclicReflSystem n a b := by
      intro l
      induction l using Nat.twoStepInduction with
      | zero => exact reflSystemClosure.of (by simp)
      | one => exact reflSystemClosure.of (by simp)
      | more l ih0 ih1 =>
        have hstep : reflOp ((dicyclicGen n ^ ((l + 1) * b) * Quaternion.unitJ : unitary ℍ[ℝ]) :
              ℍ[ℝ])
            ((dicyclicGen n ^ (l * b) * Quaternion.unitJ : unitary ℍ[ℝ]) : ℍ[ℝ]) =
            ((dicyclicGen n ^ ((l + 2) * b) * Quaternion.unitJ : unitary ℍ[ℝ]) : ℍ[ℝ]) := by
          rw [reflOp_unitary (dicyclicGen n ^ ((l + 1) * b) * Quaternion.unitJ)
            (dicyclicGen n ^ (l * b) * Quaternion.unitJ), ← Unitary.coe_star, Unitary.star_eq_inv,
            ← Submonoid.coe_mul, ← Submonoid.coe_mul]
          congr 1
          rw [mul_inv_rev]
          have h1 : (l + 1) * b = l * b + b := by ring
          have h2 : (l + 2) * b = (l + 1) * b + b := by ring
          calc dicyclicGen n ^ ((l + 1) * b) * Quaternion.unitJ *
                (Quaternion.unitJ⁻¹ * (dicyclicGen n ^ (l * b))⁻¹) *
                (dicyclicGen n ^ ((l + 1) * b) * Quaternion.unitJ)
              = dicyclicGen n ^ ((l + 1) * b) *
                ((dicyclicGen n ^ (l * b))⁻¹ * dicyclicGen n ^ ((l + 1) * b)) *
                Quaternion.unitJ := by group
            _ = dicyclicGen n ^ ((l + 2) * b) * Quaternion.unitJ := by
                rw [h2, h1, pow_add, pow_add, pow_add]; group
        exact hstep ▸ reflSystemClosure.op ih1 ih0
    rintro (⟨m, _, rfl⟩ | ⟨l, _, rfl⟩)
    · exact hmem_a m
    · exact hmem_b l

/-- **Eq. `Labnsize`**: For $n \ge 1$ and $(a, b) \in \Omega_n$,
$|L_{(a,b)}^{(n)}| = \frac{2n}{a} + \frac{2n}{b}$. -/
theorem natCard_dicyclicReflSystem {n a b : ℕ} (hn : 1 ≤ n) (hab : (a, b) ∈ omegaIndexSet n) :
    Nat.card (dicyclicReflSystem n a b) = 2 * n / a + 2 * n / b := by
  classical
  obtain ⟨ha1, hle, _, ha_dvd, hb_dvd, _⟩ := mem_omegaIndexSet_iff.mp hab
  have hb1 : 1 ≤ b := le_trans ha1 hle
  let f₁ : ℕ → ℍ[ℝ] := fun m ↦ ((dicyclicGen n ^ (m * a) : unitary ℍ[ℝ]) : ℍ[ℝ])
  let f₂ : ℕ → ℍ[ℝ] := fun l ↦ ((dicyclicGen n ^ (l * b) * Quaternion.unitJ : unitary ℍ[ℝ]) : ℍ[ℝ])
  let S₁ : Finset ℍ[ℝ] := (Finset.range (2 * n / a)).image f₁
  let S₂ : Finset ℍ[ℝ] := (Finset.range (2 * n / b)).image f₂
  have hS : dicyclicReflSystem n a b = ((S₁ ∪ S₂ : Finset ℍ[ℝ]) : Set ℍ[ℝ]) := by
    rw [dicyclicReflSystem_eq hn hab]
    ext x
    simp [S₁, S₂, f₁, f₂, eq_comm]
  rw [hS, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨m, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨l, _, hEq⟩
    have hre := congrArg QuaternionAlgebra.re hEq
    have himI := congrArg QuaternionAlgebra.imI hEq
    simp only [f₁, f₂, coe_dicyclicGen_pow, coe_dicyclicGen_pow_mul_unitJ] at hre himI
    have hcs := Real.cos_sq_add_sin_sq ((m * a : ℕ) * (Real.pi / n))
    rw [← hre, ← himI] at hcs
    norm_num at hcs
  rw [Finset.card_union_of_disjoint hdisj]
  have hinj1 : Set.InjOn f₁ (Finset.range (2 * n / a) : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hm₁ hm₂
    have hu : dicyclicGen n ^ (m₁ * a) = dicyclicGen n ^ (m₂ * a) := Subtype.ext heq
    rw [dicyclicGen_pow_eq_iff hn] at hu
    have hlt1 : m₁ * a < 2 * n := by
      calc m₁ * a < (2 * n / a) * a := Nat.mul_lt_mul_of_pos_right hm₁ (by omega)
        _ = 2 * n := Nat.div_mul_cancel (dvd_mul_of_dvd_right ha_dvd 2)
    have hlt2 : m₂ * a < 2 * n := by
      calc m₂ * a < (2 * n / a) * a := Nat.mul_lt_mul_of_pos_right hm₂ (by omega)
        _ = 2 * n := Nat.div_mul_cancel (dvd_mul_of_dvd_right ha_dvd 2)
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hu
    exact Nat.eq_of_mul_eq_mul_right (by omega) hu
  have hinj2 : Set.InjOn f₂ (Finset.range (2 * n / b) : Set ℕ) := by
    intro l₁ hl₁ l₂ hl₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hl₁ hl₂
    have hu : dicyclicGen n ^ (l₁ * b) = dicyclicGen n ^ (l₂ * b) :=
      mul_right_cancel (Subtype.ext heq :
        dicyclicGen n ^ (l₁ * b) * Quaternion.unitJ = dicyclicGen n ^ (l₂ * b) * Quaternion.unitJ)
    rw [dicyclicGen_pow_eq_iff hn] at hu
    have hlt1 : l₁ * b < 2 * n := by
      calc l₁ * b < (2 * n / b) * b := Nat.mul_lt_mul_of_pos_right hl₁ (by omega)
        _ = 2 * n := Nat.div_mul_cancel (dvd_mul_of_dvd_right hb_dvd 2)
    have hlt2 : l₂ * b < 2 * n := by
      calc l₂ * b < (2 * n / b) * b := Nat.mul_lt_mul_of_pos_right hl₂ (by omega)
        _ = 2 * n := Nat.div_mul_cancel (dvd_mul_of_dvd_right hb_dvd 2)
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hu
    exact Nat.eq_of_mul_eq_mul_right (by omega) hu
  rw [Finset.card_image_of_injOn hinj1, Finset.card_image_of_injOn hinj2,
    Finset.card_range, Finset.card_range]

end OmegaAndReflSystem

/-! ### 3. Index Sets $\Lambda_n$, $\Lambda_n^*$, and $|\Lambda_n^*| = \tau(2n^2)/2$ -/

section LambdaIndex

/-- **Eq. `gLndefn`**: The index set $\Lambda_n$ of triples `(a, b, r)` representing
`[n, a, b, r]`. -/
def lambdaIndexSet (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (omegaIndexSet n).biUnion fun p ↦
    if Odd (p.1 * p.2) then {(p.1, p.2, n / (p.1 * p.2)), (p.1, p.2, 2 * n / (p.1 * p.2))}
    else {(p.1, p.2, n / (p.1 * p.2))}

theorem mem_lambdaIndexSet_iff {n a b r : ℕ} :
    (a, b, r) ∈ lambdaIndexSet n ↔
      (a, b) ∈ omegaIndexSet n ∧
        (r = n / (a * b) ∨ (Odd (a * b) ∧ r = 2 * n / (a * b))) := by
  simp only [lambdaIndexSet, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨a', b'⟩, hab, hmem⟩
    split_ifs at hmem with hodd
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨hab, Or.inl rfl⟩
      · exact ⟨hab, Or.inr ⟨hodd, rfl⟩⟩
    · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl, rfl⟩
      exact ⟨hab, Or.inl rfl⟩
  · rintro ⟨hab, hr | ⟨hodd, hr⟩⟩
    · refine ⟨(a, b), hab, ?_⟩
      split_ifs <;> simp [hr]
    · refine ⟨(a, b), hab, ?_⟩
      simp [hodd, hr]

/-- **Eq. `Gnabrquaternionic`**: The quaternionic index set
$\Lambda_n^* = \Lambda_n \setminus \{[n, 1, n, 1]\}$. -/
def lambdaStarIndexSet (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (lambdaIndexSet n).erase (1, n, 1)

theorem mem_lambdaStarIndexSet_iff {n a b r : ℕ} :
    (a, b, r) ∈ lambdaStarIndexSet n ↔ (a, b, r) ∈ lambdaIndexSet n ∧ (a, b, r) ≠ (1, n, 1) := by
  simp [lambdaStarIndexSet, and_comm]

private lemma coprime_two_pow_of_odd {k : ℕ} (hk : Odd k) (t : ℕ) : Nat.Coprime (2 ^ t) k :=
  (Nat.prime_two.coprime_iff_not_dvd.mpr
    (mt even_iff_two_dvd.mpr (Nat.not_even_iff_odd.mpr hk))).pow_left t

/-- Helper: ordered coprime divisor pairs of `k` are in bijection with `Nat.divisors (k ^ 2)`. -/
private lemma card_coprime_divisor_pairs_eq_card_divisors_sq {k : ℕ} (hk : 1 ≤ k) :
    (((Nat.divisors k) ×ˢ (Nat.divisors k)).filter fun p ↦ Nat.Coprime p.1 p.2).card =
      (Nat.divisors (k ^ 2)).card := by
  have hk0 : k ≠ 0 := by omega
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk0
  refine Finset.card_bij (fun p _ ↦ p.1 * (k / p.2)) ?_ ?_ ?_
  · intro ⟨a, b⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Nat.mem_divisors] at hp ⊢
    rcases hp with ⟨⟨⟨ha, _⟩, ⟨hb, _⟩⟩, _⟩
    refine ⟨⟨b * (k / a), ?_⟩, hk2⟩
    calc k ^ 2 = k * k := sq k
      _ = (a * (k / a)) * ((k / b) * b) := by
          rw [Nat.mul_div_cancel' ha, Nat.div_mul_cancel hb]
      _ = a * (k / b) * (b * (k / a)) := by ring
  · intro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_product, Nat.mem_divisors] at hp₁ hp₂
    rcases hp₁ with ⟨⟨⟨_, _⟩, ⟨hb₁, _⟩⟩, hcop₁⟩
    rcases hp₂ with ⟨⟨⟨_, _⟩, ⟨hb₂, _⟩⟩, hcop₂⟩
    have hg₁ : Nat.gcd (a₁ * (k / b₁)) k = k / b₁ := by
      conv_lhs => rhs; rw [← Nat.mul_div_cancel' hb₁]
      rw [Nat.gcd_mul_right, hcop₁.gcd_eq_one, one_mul]
    have hg₂ : Nat.gcd (a₂ * (k / b₂)) k = k / b₂ := by
      conv_lhs => rhs; rw [← Nat.mul_div_cancel' hb₂]
      rw [Nat.gcd_mul_right, hcop₂.gcd_eq_one, one_mul]
    have hkb : k / b₁ = k / b₂ := by rw [← hg₁, ← hg₂, heq]
    have hkb_pos : 0 < k / b₁ := Nat.div_pos (Nat.le_of_dvd (by omega) hb₁)
      (Nat.pos_of_dvd_of_pos hb₁ (by omega))
    have ha_eq : a₁ = a₂ := by
      rw [hkb] at heq
      exact Nat.eq_of_mul_eq_mul_right (hkb ▸ hkb_pos) heq
    have hb_eq : b₁ = b₂ := by
      have h1 : b₁ * (k / b₁) = k := Nat.mul_div_cancel' hb₁
      have h2 : b₂ * (k / b₂) = k := Nat.mul_div_cancel' hb₂
      rw [← hkb] at h2
      exact Nat.eq_of_mul_eq_mul_right hkb_pos (h1.trans h2.symm)
    exact Prod.ext ha_eq hb_eq
  · intro d hd
    rw [Nat.mem_divisors] at hd
    set c := Nat.gcd d k
    have hc_pos : 0 < c := Nat.gcd_pos_of_pos_right d (by omega)
    have hcd : c ∣ d := Nat.gcd_dvd_left d k
    have hck : c ∣ k := Nat.gcd_dvd_right d k
    have hcop : Nat.Coprime (d / c) (k / c) := Nat.coprime_div_gcd_div_gcd hc_pos
    have hbk : k / c ∣ k := Nat.div_dvd_of_dvd hck
    have hak : d / c ∣ k := by
      have hdvd : (d / c) * c ∣ (k / c * k) * c := by
        rw [Nat.div_mul_cancel hcd, mul_right_comm, Nat.div_mul_cancel hck, ← sq]
        exact hd.1
      have h1 : d / c ∣ (k / c) * k := (Nat.mul_dvd_mul_iff_right hc_pos).mp hdvd
      exact hcop.dvd_of_dvd_mul_left h1
    refine ⟨(d / c, k / c), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Nat.mem_divisors]
      exact ⟨⟨⟨hak, hk0⟩, ⟨hbk, hk0⟩⟩, hcop⟩
    · have hkc : k / (k / c) = c := Nat.div_div_self hck hk0
      rw [hkc, Nat.div_mul_cancel hcd]

/-- Helper: $2 |\Omega_k| = \tau(k^2) + 1$ for $k \ge 1$. -/
private lemma two_mul_card_omegaIndexSet {k : ℕ} (hk : 1 ≤ k) :
    2 * (omegaIndexSet k).card = (Nat.divisors (k ^ 2)).card + 1 := by
  have hk0 : k ≠ 0 := by omega
  let P := ((Nat.divisors k) ×ˢ (Nat.divisors k)).filter fun p ↦ Nat.Coprime p.1 p.2
  let O' := (omegaIndexSet k).erase (1, 1)
  have h11_mem : (1, 1) ∈ omegaIndexSet k := by
    rw [mem_omegaIndexSet_iff]
    exact ⟨le_rfl, le_rfl, hk, one_dvd k, one_dvd k, Nat.coprime_one_left 1⟩
  have hcard_O' : O'.card + 1 = (omegaIndexSet k).card := Finset.card_erase_add_one h11_mem
  have hP_eq : P = insert (1, 1) (O' ∪ O'.image Prod.swap) := by
    ext ⟨a, b⟩
    simp only [P, O', Finset.mem_filter, Finset.mem_product, Nat.mem_divisors, Finset.mem_insert,
      Finset.mem_union, Finset.mem_erase, Finset.mem_image, mem_omegaIndexSet_iff, Prod.mk.injEq,
      Prod.exists, Prod.swap_prod_mk]
    constructor
    · rintro ⟨⟨⟨ha, _⟩, ⟨hb, _⟩⟩, hcop⟩
      have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos ha (by omega)
      have hb1 : 1 ≤ b := Nat.pos_of_dvd_of_pos hb (by omega)
      have han : a ≤ k := Nat.le_of_dvd (by omega) ha
      have hbn : b ≤ k := Nat.le_of_dvd (by omega) hb
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · right; left; exact ⟨fun h ↦ by cases h; omega, ha1, hlt.le, hbn, ha, hb, hcop⟩
      · left
        have : a = 1 := by simpa using hcop.gcd_eq_one
        exact ⟨this, this⟩
      · right; right
        exact ⟨b, a, ⟨fun h ↦ by cases h; omega, hb1, hgt.le, han, hb, ha, hcop.symm⟩, rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨_, _, _, _, ha, hb, hcop⟩ |
        ⟨b', a', ⟨_, _, _, _, hb, ha, hcop⟩, rfl, rfl⟩)
      · exact ⟨⟨⟨one_dvd k, hk0⟩, ⟨one_dvd k, hk0⟩⟩, Nat.coprime_one_left 1⟩
      · exact ⟨⟨⟨ha, hk0⟩, ⟨hb, hk0⟩⟩, hcop⟩
      · exact ⟨⟨⟨ha, hk0⟩, ⟨hb, hk0⟩⟩, hcop.symm⟩
  have hdisj1 : (1, 1) ∉ O' ∪ O'.image Prod.swap := by simp [O']
  have hdisj2 : Disjoint O' (O'.image Prod.swap) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [O', Finset.mem_erase, Finset.mem_image, mem_omegaIndexSet_iff, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨hne, _, hle1, _, _, _, hcop⟩
    rcases h2 with ⟨b', a', ⟨_, _, hle2, _, _, _, _⟩, rfl, rfl⟩
    have hab : b' = a' := le_antisymm hle2 hle1
    subst hab
    have h1 : b' = 1 := by simpa using hcop.gcd_eq_one
    exact hne (Prod.ext h1 h1)
  have hswap_card : (O'.image Prod.swap).card = O'.card :=
    Finset.card_image_of_injective O' Prod.swap_injective
  have hP_card : P.card = 2 * O'.card + 1 := by
    rw [hP_eq, Finset.card_insert_of_notMem hdisj1, Finset.card_union_of_disjoint hdisj2,
      hswap_card]
    omega
  rw [← card_coprime_divisor_pairs_eq_card_divisors_sq hk]
  change 2 * (omegaIndexSet k).card = P.card + 1
  omega

/-- Helper: factor out the power of $2$ from any positive natural number $n$. -/
private lemma exists_two_pow_mul_odd {n : ℕ} (hn : 1 ≤ n) :
    ∃ e m : ℕ, Odd m ∧ n = 2 ^ e * m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | hodd
    · have hk1 : 1 ≤ k := by omega
      have hklt : k < n := by omega
      obtain ⟨e, m, hm, rfl⟩ := ih k hklt hk1
      refine ⟨e + 1, m, hm, ?_⟩
      rw [hk, pow_succ']; ring
    · exact ⟨0, n, hodd, by simp⟩

/-- Helper: cardinality of `Nat.divisors (2 ^ t * k)` when `Odd k`. -/
private lemma card_divisors_two_pow_mul_odd (t : ℕ) {k : ℕ} (hk : Odd k) :
    (Nat.divisors (2 ^ t * k)).card = (t + 1) * (Nat.divisors k).card := by
  have hk0 : k ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hk
  have hprod : Nat.divisors (2 ^ t * k) =
      ((Finset.range (t + 1)) ×ˢ (Nat.divisors k)).image fun p ↦ 2 ^ p.1 * p.2 := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Finset.mem_range,
      Prod.exists]
    constructor
    · rintro ⟨hd, _⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (by positivity)
      obtain ⟨e, m, hm, rfl⟩ := exists_two_pow_mul_odd hd1
      have hm_dvd : m ∣ k :=
        (coprime_two_pow_of_odd hm t).symm.dvd_of_dvd_mul_left
          (dvd_trans (dvd_mul_left m (2 ^ e)) hd)
      have he_dvd : 2 ^ e ∣ 2 ^ t :=
        (coprime_two_pow_of_odd hk e).dvd_of_dvd_mul_right (dvd_trans (dvd_mul_right (2 ^ e) m) hd)
      have he_le : e ≤ t := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp he_dvd
      exact ⟨e, m, ⟨by omega, hm_dvd, hk0⟩, rfl⟩
    · rintro ⟨e, m, ⟨he, hm, _⟩, rfl⟩
      exact ⟨mul_dvd_mul (Nat.pow_dvd_pow 2 (by omega)) hm, mul_ne_zero (by positivity) hk0⟩
  rw [hprod, Finset.card_image_of_injOn, Finset.card_product, Finset.card_range]
  intro ⟨e₁, m₁⟩ h₁ ⟨e₂, m₂⟩ h₂ heq
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Nat.mem_divisors] at h₁ h₂
  have hm₁_odd : Odd m₁ := hk.of_dvd_nat h₁.2.1
  have hm₂_odd : Odd m₂ := hk.of_dvd_nat h₂.2.1
  have he : e₁ = e₂ := by
    rcases le_total e₁ e₂ with hle | hle
    · by_contra hne
      have h2m₁ : 2 ∣ m₁ := by
        have h1 : 2 ^ e₁ * m₁ = 2 ^ e₁ * (2 ^ (e₂ - e₁) * m₂) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle]; exact heq
        have h2 := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ e₁) h1
        rw [h2]
        exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) m₂
      exact (Nat.not_even_iff_odd.mpr hm₁_odd) (even_iff_two_dvd.mpr h2m₁)
    · by_contra hne
      have h2m₂ : 2 ∣ m₂ := by
        have h1 : 2 ^ e₂ * m₂ = 2 ^ e₂ * (2 ^ (e₁ - e₂) * m₁) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle]; exact heq.symm
        have h2 := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ e₂) h1
        rw [h2]
        exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) m₁
      exact (Nat.not_even_iff_odd.mpr hm₂_odd) (even_iff_two_dvd.mpr h2m₂)
  subst he
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (by positivity) heq)

/-- **Cardinality formula** (Section 5, line 1705): $|\Lambda_n^*| = \tau(2n^2)/2$, stated without
truncating division as $2 |\Lambda_n^*| = \tau(2n^2)$, for every $n \ge 1$ ($n \ge 2$ included). -/
theorem two_mul_card_lambdaStarIndexSet {n : ℕ} (hn : 1 ≤ n) :
    2 * (lambdaStarIndexSet n).card = (Nat.divisors (2 * n ^ 2)).card := by
  have hcard_lam : (lambdaIndexSet n).card =
      (omegaIndexSet n).card + ((omegaIndexSet n).filter fun p ↦ Odd (p.1 * p.2)).card := by
    rw [lambdaIndexSet, Finset.card_biUnion]
    · have hsum : ∀ p ∈ omegaIndexSet n,
          (if Odd (p.1 * p.2) then
            ({(p.1, p.2, n / (p.1 * p.2)), (p.1, p.2, 2 * n / (p.1 * p.2))} : Finset _)
          else {(p.1, p.2, n / (p.1 * p.2))}).card =
          1 + if Odd (p.1 * p.2) then 1 else 0 := by
        intro ⟨a, b⟩ hab
        obtain ⟨ha1, hle, _, ha_dvd, hb_dvd, hcop⟩ := mem_omegaIndexSet_iff.mp hab
        have hab_dvd : a * b ∣ n := hcop.mul_dvd_of_dvd_of_dvd ha_dvd hb_dvd
        have hq_pos : 0 < n / (a * b) := Nat.div_pos (Nat.le_of_dvd (by omega) hab_dvd)
          (Nat.mul_pos (by omega) (by omega))
        have h2q : 2 * n / (a * b) = 2 * (n / (a * b)) := Nat.mul_div_assoc 2 hab_dvd
        split_ifs with hodd
        · rw [Finset.card_pair]
          intro h
          have : n / (a * b) = 2 * n / (a * b) := congrArg (fun t ↦ t.2.2) h
          omega
        · simp
      rw [Finset.sum_congr rfl hsum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
        mul_one, Finset.sum_boole, Nat.cast_id]
    · intro p₁ _ p₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      dsimp only at hx1 hx2
      have hp1 : (x.1, x.2.1) = p₁ := by
        split_ifs at hx1 <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 <;>
          rcases hx1 with rfl | rfl <;> rfl
      have hp2 : (x.1, x.2.1) = p₂ := by
        split_ifs at hx2 <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hx2 <;>
          rcases hx2 with rfl | rfl <;> rfl
      exact hne (hp1.symm.trans hp2)
  have h1n1_mem : (1, n, 1) ∈ lambdaIndexSet n := by
    rw [mem_lambdaIndexSet_iff, mem_omegaIndexSet_iff]
    exact ⟨⟨le_rfl, hn, le_rfl, one_dvd n, dvd_refl n, Nat.coprime_one_left n⟩,
      Or.inl (by rw [one_mul, Nat.div_self (by omega)])⟩
  have hstar_card : (lambdaStarIndexSet n).card + 1 = (lambdaIndexSet n).card :=
    Finset.card_erase_add_one h1n1_mem
  obtain ⟨e, m, hm_odd, rfl⟩ := exists_two_pow_mul_odd hn
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · exact absurd hm_odd Nat.not_odd_zero
    · exact hpos
  have hfilter : (omegaIndexSet (2 ^ e * m)).filter (fun p ↦ Odd (p.1 * p.2)) =
      omegaIndexSet m := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, mem_omegaIndexSet_iff]
    constructor
    · rintro ⟨⟨ha1, hle, _, ha_dvd, hb_dvd, hcop⟩, hodd⟩
      have ha_odd : Odd a := (Nat.odd_mul.mp hodd).1
      have hb_odd : Odd b := (Nat.odd_mul.mp hodd).2
      have ha_m : a ∣ m := (coprime_two_pow_of_odd ha_odd e).symm.dvd_of_dvd_mul_left ha_dvd
      have hb_m : b ∣ m := (coprime_two_pow_of_odd hb_odd e).symm.dvd_of_dvd_mul_left hb_dvd
      exact ⟨ha1, hle, Nat.le_of_dvd (by omega) hb_m, ha_m, hb_m, hcop⟩
    · rintro ⟨ha1, hle, hbm, ha_m, hb_m, hcop⟩
      have hle_n : b ≤ 2 ^ e * m := le_trans hbm (Nat.le_mul_of_pos_left m (by positivity))
      exact ⟨⟨ha1, hle, hle_n, dvd_mul_of_dvd_right ha_m _, dvd_mul_of_dvd_right hb_m _, hcop⟩,
        (hm_odd.of_dvd_nat ha_m).mul (hm_odd.of_dvd_nat hb_m)⟩
  have h1 := two_mul_card_omegaIndexSet (k := 2 ^ e * m) hn
  have h2 := two_mul_card_omegaIndexSet (k := m) hm1
  have hm2_odd : Odd (m ^ 2) := hm_odd.pow
  have hd1 : (Nat.divisors ((2 ^ e * m) ^ 2)).card =
      (2 * e + 1) * (Nat.divisors (m ^ 2)).card := by
    rw [mul_pow, ← pow_mul, mul_comm e 2, card_divisors_two_pow_mul_odd (2 * e) hm2_odd]
  have hd2 : (Nat.divisors (2 * (2 ^ e * m) ^ 2)).card =
      (2 * e + 2) * (Nat.divisors (m ^ 2)).card := by
    have heq : 2 * (2 ^ e * m) ^ 2 = 2 ^ (2 * e + 1) * m ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm e 2, pow_succ']; ring
    rw [heq, card_divisors_two_pow_mul_odd (2 * e + 1) hm2_odd]
  rw [hfilter] at hcard_lam
  linarith

theorem dicyclic_r_pos_and_dvd {n a b r : ℕ} (hn : 1 ≤ n)
    (hmem : (a, b, r) ∈ lambdaIndexSet n) :
    1 ≤ r ∧ r ∣ 2 * n := by
  obtain ⟨hab, hr | ⟨_, hr⟩⟩ := mem_lambdaIndexSet_iff.mp hmem
  · obtain ⟨ha1, hle, _, ha_dvd, hb_dvd, hcop⟩ := mem_omegaIndexSet_iff.mp hab
    have hab_dvd : a * b ∣ n := hcop.mul_dvd_of_dvd_of_dvd ha_dvd hb_dvd
    subst hr
    exact ⟨Nat.div_pos (Nat.le_of_dvd hn hab_dvd) (Nat.mul_pos ha1 (ha1.trans hle)),
      dvd_mul_of_dvd_right (Nat.div_dvd_of_dvd hab_dvd) 2⟩
  · obtain ⟨ha1, hle, _, ha_dvd, hb_dvd, hcop⟩ := mem_omegaIndexSet_iff.mp hab
    have hab_dvd : a * b ∣ 2 * n :=
      dvd_mul_of_dvd_right (hcop.mul_dvd_of_dvd_of_dvd ha_dvd hb_dvd) 2
    subst hr
    exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hab_dvd) (Nat.mul_pos ha1 (ha1.trans hle)),
      Nat.div_dvd_of_dvd hab_dvd⟩

theorem dicyclic_diag_cond_iff {n r : ℕ} (hn : 1 ≤ n) (hr1 : 1 ≤ r) (hr_dvd : r ∣ 2 * n)
    (q : ℍ[ℝ]) :
    (((dicyclicGen n ^ (2 * n / r) : unitary ℍ[ℝ]) : ℍ[ℝ]) ≠ 1 →
      ((dicyclicGen n ^ (2 * n / r) : unitary ℍ[ℝ]) : ℍ[ℝ]) =
        -(↑(Quaternion.normSq q) : ℍ[ℝ])) ↔
      r = 1 ∨ (r = 2 ∧ Quaternion.normSq q = 1) := by
  have h1_iff : ((dicyclicGen n ^ (2 * n / r) : unitary ℍ[ℝ]) : ℍ[ℝ]) = 1 ↔ r = 1 := by
    rw [show (1 : ℍ[ℝ]) = ((1 : unitary ℍ[ℝ]) : ℍ[ℝ]) by rfl, Subtype.coe_inj,
      dicyclicGen_pow_eq_one_iff hn]
    refine ⟨fun hd ↦ ?_, fun h ↦ by rw [h, Nat.div_one]⟩
    have hle := Nat.mul_le_mul_right r (Nat.le_of_dvd
      (Nat.div_pos (Nat.le_of_dvd (by omega) hr_dvd) hr1) hd)
    rw [Nat.div_mul_cancel hr_dvd] at hle
    have : r ≤ 1 := by nlinarith
    omega
  have hneg1_iff : ((dicyclicGen n ^ (2 * n / r) : unitary ℍ[ℝ]) : ℍ[ℝ]) = -1 ↔ r = 2 := by
    rw [show (-1 : ℍ[ℝ]) = ((-1 : unitary ℍ[ℝ]) : ℍ[ℝ]) by simp [Unitary.coe_neg],
      Subtype.coe_inj, dicyclicGen_pow_eq_neg_one_iff hn]
    refine ⟨fun hm ↦ ?_, fun h ↦ by
      rw [h, Nat.mul_div_cancel_left n (by norm_num), Nat.mod_eq_of_lt (by omega)]⟩
    have hr_gt1 : 1 < r := by
      by_contra hle; rw [show r = 1 by omega, Nat.div_one, Nat.mod_self] at hm; omega
    rw [Nat.mod_eq_of_lt (Nat.div_lt_self (by omega) hr_gt1)] at hm
    have hmul := congrArg (· * r) hm
    rw [Nat.div_mul_cancel hr_dvd] at hmul; nlinarith
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hr_one : r = 1
    · exact Or.inl hr_one
    · have heq := h (mt h1_iff.mp hr_one)
      have hnorm : Quaternion.normSq ((dicyclicGen n ^ (2 * n / r) : unitary ℍ[ℝ]) : ℍ[ℝ]) = 1 :=
        (Quaternion.mem_unitary_iff_normSq_eq_one _).mp (dicyclicGen n ^ (2 * n / r)).2
      rw [heq, Quaternion.normSq_neg, Quaternion.normSq_coe] at hnorm
      have hnq : Quaternion.normSq q = 1 := by nlinarith [Quaternion.normSq_nonneg (a := q)]
      exact Or.inr ⟨hneg1_iff.mp (by rwa [hnq] at heq), hnq⟩
  · rintro (rfl | ⟨rfl, hnq⟩)
    · exact fun hne ↦ absurd (h1_iff.mpr rfl) hne
    · exact fun _ ↦ by rw [hnq]; simpa using hneg1_iff.mpr rfl

end LambdaIndex

/-! ### 4. Dicyclic Reflection Groups $G(n,a,b,r)$, $G(\mathcal{D}_n,\mathcal{D}_n,\mathcal{D}_n)$,
and $G(\mathcal{D}_n,\mathcal{D}_n,\mathcal{D}_{n/2})$ -/

section DicyclicGroups

/-- Every imprimitive monomial reflection group preserves the standard orthogonal system `(1, 0)`.
-/
theorem isImprimitivitySystem_imprimitiveReflGroup_orthSystem_zero (L H : Set (unitary ℍ[ℝ])) :
    IsImprimitivitySystem (imprimitiveReflGroup L H) (orthSystem (0 : ℍ[ℝ])) := by
  rw [imprimitiveReflGroup_def, isImprimitivitySystem_orthSystem_iff_abcdq]
  · rintro g (⟨b, _, rfl⟩ | ⟨h, _, rfl⟩)
    · left; simp
    · right; simp
  · rintro g (⟨b, _, rfl⟩ | ⟨h, _, rfl⟩)
    · exact swapRefl_mem_unitary b
    · exact diagRefl_mem_unitary h

/-- **Eq. `Gnabrdefn`**: The dicyclic imprimitive reflection group
$G(n, a, b, r) = \mathcal{G}(\{1, \omega^a, j, \omega^b j\}, \{\omega^{2n/r}\})$. -/
noncomputable def quatDicyclicGroup (n a b r : ℕ) : Subgroup (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ :=
  imprimitiveReflGroup
    {1, dicyclicGen n ^ a, Quaternion.unitJ, dicyclicGen n ^ b * Quaternion.unitJ}
    {dicyclicGen n ^ (2 * n / r)}

theorem quatDicyclicGroup_def (n a b r : ℕ) :
    quatDicyclicGroup n a b r =
      imprimitiveReflGroup
        {1, dicyclicGen n ^ a, Quaternion.unitJ, dicyclicGen n ^ b * Quaternion.unitJ}
        {dicyclicGen n ^ (2 * n / r)} := by rfl

/-- **Eq. `DnHDn` (first group)**:
$G(\mathcal{D}_n, \mathcal{D}_n, \mathcal{D}_n) = \mathcal{G}(\{1, \omega, j, \omega j\},
\{\omega, j\})$. -/
noncomputable def quatDicyclicFullGroup (n : ℕ) : Subgroup (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ :=
  imprimitiveReflGroup
    {1, dicyclicGen n, Quaternion.unitJ, dicyclicGen n * Quaternion.unitJ}
    {dicyclicGen n, Quaternion.unitJ}

/-- **Eq. `DnHDn` (second group)**:
$G(\mathcal{D}_n, \mathcal{D}_n, \mathcal{D}_{n/2}) = \mathcal{G}(\{1, \omega, j, \omega j\},
\{j\})$. -/
noncomputable def quatDicyclicHalfGroup (n : ℕ) : Subgroup (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ :=
  imprimitiveReflGroup
    {1, dicyclicGen n, Quaternion.unitJ, dicyclicGen n * Quaternion.unitJ}
    {Quaternion.unitJ}

private lemma unitJ_ne_one : (Quaternion.unitJ : ℍ[ℝ]) ≠ 1 := fun h ↦ by
  have := congrArg QuaternionAlgebra.re h; simp at this

private lemma unitJ_ne_neg_one : (Quaternion.unitJ : ℍ[ℝ]) ≠ -1 := fun h ↦ by
  have := congrArg QuaternionAlgebra.re h; simp at this

theorem isUnitarySubgroup_quatDicyclicGroup (n a b r : ℕ) :
    IsUnitarySubgroup (quatDicyclicGroup n a b r) :=
  isUnitarySubgroup_imprimitiveReflGroup _ _

theorem isIrreducible_quatDicyclicGroup (n a b r : ℕ) :
    IsIrreducible (quatDicyclicGroup n a b r) :=
  isIrreducible_imprimitiveReflGroup_of_mem (by simp) (by simp) unitJ_ne_one unitJ_ne_neg_one

theorem isUnitarySubgroup_quatDicyclicFullGroup (n : ℕ) :
    IsUnitarySubgroup (quatDicyclicFullGroup n) :=
  isUnitarySubgroup_imprimitiveReflGroup _ _

theorem isIrreducible_quatDicyclicFullGroup (n : ℕ) :
    IsIrreducible (quatDicyclicFullGroup n) :=
  isIrreducible_imprimitiveReflGroup_of_mem (by simp) (by simp) unitJ_ne_one unitJ_ne_neg_one

theorem isUnitarySubgroup_quatDicyclicHalfGroup (n : ℕ) :
    IsUnitarySubgroup (quatDicyclicHalfGroup n) :=
  isUnitarySubgroup_imprimitiveReflGroup _ _

theorem isIrreducible_quatDicyclicHalfGroup (n : ℕ) :
    IsIrreducible (quatDicyclicHalfGroup n) :=
  isIrreducible_imprimitiveReflGroup_of_mem (by simp) (by simp) unitJ_ne_one unitJ_ne_neg_one

end DicyclicGroups

/-! ### 5. Taylor's Standard Copy Parameters $(n, r, c)$ and Index Bijection with $\Lambda_n$ -/

section TaylorDicyclicDefs

/-- Taylor's parameter $\nu(n, r, c) = \frac{2n/r}{\gcd(2n/r, c - 1)}$ (Example `TGnabr`). -/
def taylorNu (n r c : ℕ) : ℕ :=
  (2 * n / r) / Nat.gcd (2 * n / r) (c - 1)

theorem taylorNu_def (n r c : ℕ) :
    taylorNu n r c = (2 * n / r) / Nat.gcd (2 * n / r) (c - 1) := rfl

/-- Taylor's parameter $\kappa(n, r, c) = \frac{2n/r}{\gcd(2n/r, c + 1)}$ (Example `TGnabr`). -/
def taylorKappa (n r c : ℕ) : ℕ :=
  (2 * n / r) / Nat.gcd (2 * n / r) (c + 1)

theorem taylorKappa_def (n r c : ℕ) :
    taylorKappa n r c = (2 * n / r) / Nat.gcd (2 * n / r) (c + 1) := rfl

/-- Taylor's index set of pairs $(r, c)$ for fixed $n$: $1 \le r$, $r \mid 2n$, $1 \le c$,
$(c = 1 \lor c \le n / r)$, $\gcd(c, 2n / r) = 1$, and $\gcd(\nu, \kappa) = 1$
(Example `TGnabr`, lines 1866–1871). -/
def taylorIndexSet (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Nat.divisors (2 * n)) ×ˢ (Finset.Icc 1 (max 1 (n + 1)))).filter fun p ↦
    1 ≤ p.1 ∧ p.1 ∣ 2 * n ∧ 1 ≤ p.2 ∧ (p.2 = 1 ∨ p.2 ≤ n / p.1) ∧
    Nat.Coprime p.2 (2 * n / p.1) ∧ Nat.Coprime (taylorNu n p.1 p.2) (taylorKappa n p.1 p.2)

theorem mem_taylorIndexSet_iff {n r c : ℕ} (hn : 1 ≤ n) :
    (r, c) ∈ taylorIndexSet n ↔
      1 ≤ r ∧ r ∣ 2 * n ∧ 1 ≤ c ∧ (c = 1 ∨ c ≤ n / r) ∧
      Nat.Coprime c (2 * n / r) ∧ Nat.Coprime (taylorNu n r c) (taylorKappa n r c) := by
  simp only [taylorIndexSet, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors,
    Finset.mem_Icc]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨hr1, hr_dvd, hc1, hc_bound, hcop_c, hcop_nk⟩
    have hcle : c ≤ max 1 (n + 1) := hc_bound.elim
      (fun h ↦ h ▸ le_max_left 1 (n + 1))
      (fun hle ↦ le_trans (le_trans hle (Nat.div_le_self n r)) (by omega))
    exact ⟨⟨⟨hr_dvd, by omega⟩, ⟨hc1, hcle⟩⟩, hr1, hr_dvd, hc1, hc_bound, hcop_c, hcop_nk⟩

/-- Divisibility identities $(2n/r) \mid \nu (c - 1)$ and $(2n/r) \mid \kappa (c + 1)$. -/
theorem dvd_taylorNu_mul_sub {n r c : ℕ} : 2 * n / r ∣ taylorNu n r c * (c - 1) := by
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_right (2 * n / r) (c - 1)
  refine ⟨k, ?_⟩
  rw [taylorNu_def]
  calc (2 * n / r) / Nat.gcd (2 * n / r) (c - 1) * (c - 1)
      = (2 * n / r) / Nat.gcd (2 * n / r) (c - 1) * Nat.gcd (2 * n / r) (c - 1) * k := by
        rw [mul_assoc, ← hk]
    _ = 2 * n / r * k := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]

theorem dvd_taylorKappa_mul_add {n r c : ℕ} : 2 * n / r ∣ taylorKappa n r c * (c + 1) := by
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_right (2 * n / r) (c + 1)
  refine ⟨k, ?_⟩
  rw [taylorKappa_def]
  calc (2 * n / r) / Nat.gcd (2 * n / r) (c + 1) * (c + 1)
      = (2 * n / r) / Nat.gcd (2 * n / r) (c + 1) * Nat.gcd (2 * n / r) (c + 1) * k := by
        rw [mul_assoc, ← hk]
    _ = 2 * n / r * k := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]

/-- Helper: $\gcd(d_1, d_2) \mid 2$ when $d_1 = \gcd(q, c - 1)$ and $d_2 = \gcd(q, c + 1)$ for
$c \ge 1$. -/
private lemma gcd_sub_add_dvd_two {q c : ℕ} (hc : 1 ≤ c) :
    Nat.gcd (Nat.gcd q (c - 1)) (Nat.gcd q (c + 1)) ∣ 2 := by
  set g := Nat.gcd (Nat.gcd q (c - 1)) (Nat.gcd q (c + 1))
  have h1 : g ∣ c - 1 := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right q (c - 1))
  have h2 : g ∣ c + 1 := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right q (c + 1))
  rw [show c + 1 = (c - 1) + 2 by omega] at h2
  exact (Nat.dvd_add_right h1).mp h2

/-- Forward index map: every $(r, c) \in \text{taylorIndexSet } n$ produces
$(\min(\nu, \kappa), \max(\nu, \kappa), r) \in \Lambda_n$ with $\nu \neq \kappa$ when $n \ge 2$,
plus the exact quotient identity $q = \nu \kappa$ (when $q$ is odd) or $q = 2 \nu \kappa$ (when
$q$ is even), where $q = 2n / r$. -/
theorem taylorIndexSet_to_lambdaIndexSet {n r c : ℕ} (hn : 1 ≤ n)
    (hmem : (r, c) ∈ taylorIndexSet n) :
    (min (taylorNu n r c) (taylorKappa n r c),
     max (taylorNu n r c) (taylorKappa n r c), r) ∈ lambdaIndexSet n ∧
    ((Odd (2 * n / r) ∧ 2 * n / r = taylorNu n r c * taylorKappa n r c) ∨
     (Even (2 * n / r) ∧ 2 * n / r = 2 * (taylorNu n r c * taylorKappa n r c))) := by
  obtain ⟨hr1, hr_dvd, hc1, _, hcop_c, hcop_nk⟩ := (mem_taylorIndexSet_iff hn).mp hmem
  set q := 2 * n / r
  set d₁ := Nat.gcd q (c - 1)
  set d₂ := Nat.gcd q (c + 1)
  set ν := taylorNu n r c
  set κ := taylorKappa n r c
  have hq_mul : q * r = 2 * n := Nat.div_mul_cancel hr_dvd
  have hq_pos : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hq_mul; omega
  have hd₁_q : d₁ ∣ q := Nat.gcd_dvd_left q (c - 1)
  have hd₂_q : d₂ ∣ q := Nat.gcd_dvd_left q (c + 1)
  have hν_mul : ν * d₁ = q := Nat.div_mul_cancel hd₁_q
  have hκ_mul : κ * d₂ = q := Nat.div_mul_cancel hd₂_q
  have hν_pos : 0 < ν := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hν_mul; omega
  have hκ_pos : 0 < κ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hκ_mul; omega
  obtain ⟨m, hm_eq⟩ := hcop_nk.mul_dvd_of_dvd_of_dvd ⟨d₁, hν_mul.symm⟩ ⟨d₂, hκ_mul.symm⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hm_eq; omega
  have hd₁_eq : d₁ = κ * m :=
    Nat.eq_of_mul_eq_mul_left hν_pos (by linarith [hν_mul, hm_eq])
  have hd₂_eq : d₂ = ν * m :=
    Nat.eq_of_mul_eq_mul_left hκ_pos (by linarith [hκ_mul, hm_eq])
  have hm_dvd_gcd : m ∣ Nat.gcd d₁ d₂ :=
    Nat.dvd_gcd ⟨κ, by rw [hd₁_eq]; ring⟩ ⟨ν, by rw [hd₂_eq]; ring⟩
  have hm_dvd_2 : m ∣ 2 := dvd_trans hm_dvd_gcd (gcd_sub_add_dvd_two hc1)
  have hm_cases : m = 1 ∨ m = 2 := by have := Nat.le_of_dvd (by norm_num) hm_dvd_2; omega
  have hq_parity : (Odd q ∧ q = ν * κ) ∨ (Even q ∧ q = 2 * (ν * κ)) := by
    rcases hm_cases with rfl | rfl
    · rw [mul_one] at hm_eq
      have hq_odd : Odd q := by
        by_contra hnot_odd
        rw [Nat.not_odd_iff_even] at hnot_odd
        have hc_odd : Odd c := by
          by_contra hc_not_odd; rw [Nat.not_odd_iff_even] at hc_not_odd
          obtain ⟨u, _⟩ := hnot_odd; obtain ⟨v, _⟩ := hc_not_odd
          have h2 : 2 ∣ Nat.gcd c q := Nat.dvd_gcd ⟨v, by omega⟩ ⟨u, by omega⟩
          rw [hcop_c.gcd_eq_one] at h2; omega
        obtain ⟨u, _⟩ := hnot_odd; obtain ⟨v, _⟩ := hc_odd
        have h2_d1 : 2 ∣ d₁ := Nat.dvd_gcd ⟨u, by omega⟩ ⟨v, by omega⟩
        have h2_d2 : 2 ∣ d₂ := Nat.dvd_gcd ⟨u, by omega⟩ ⟨v + 1, by omega⟩
        rw [hd₁_eq, mul_one] at h2_d1; rw [hd₂_eq, mul_one] at h2_d2
        have h2_gcd : 2 ∣ Nat.gcd ν κ := Nat.dvd_gcd h2_d2 h2_d1
        rw [hcop_nk.gcd_eq_one] at h2_gcd; omega
      exact Or.inl ⟨hq_odd, hm_eq⟩
    · exact Or.inr ⟨⟨ν * κ, by linarith⟩, by linarith⟩
  refine ⟨?_, hq_parity⟩
  have hνκ_dvd_n : ν * κ ∣ n := by
    rcases hq_parity with ⟨hq_odd, hq_eq⟩ | ⟨_, hq_eq⟩
    · have h2n_eq : 2 * n = (ν * κ) * r := by rw [← hq_eq]; exact hq_mul.symm
      have hr_even : Even r := by
        rcases Nat.even_or_odd r with he | ho
        · exact he
        · exfalso; have hodd_prod : Odd ((ν * κ) * r) := (hq_eq ▸ hq_odd).mul ho
          rw [← h2n_eq] at hodd_prod
          exact (Nat.not_odd_iff_even.mpr ⟨n, by ring⟩) hodd_prod
      obtain ⟨r', hr'⟩ := hr_even
      exact ⟨r', by rw [hr'] at h2n_eq; linarith⟩
    · exact ⟨r, by have : 2 * n = 2 * ((ν * κ) * r) := by rw [← hq_mul, hq_eq, mul_assoc]
                   omega⟩
  have hν_n : ν ∣ n := dvd_trans (dvd_mul_right ν κ) hνκ_dvd_n
  have hκ_n : κ ∣ n := dvd_trans (dvd_mul_left κ ν) hνκ_dvd_n
  have hab_prod : min ν κ * max ν κ = ν * κ := by
    rcases le_total ν κ with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, mul_comm]
  have ha_dvd : min ν κ ∣ n := by rcases min_choice ν κ with h | h <;> rw [h] <;> assumption
  have hb_dvd : max ν κ ∣ n := by rcases max_choice ν κ with h | h <;> rw [h] <;> assumption
  have hab_cop : Nat.Coprime (min ν κ) (max ν κ) := by
    rcases le_total ν κ with h | h
    · rw [min_eq_left h, max_eq_right h]; exact hcop_nk
    · rw [min_eq_right h, max_eq_left h]; exact hcop_nk.symm
  rw [mem_lambdaIndexSet_iff, mem_omegaIndexSet_iff]
  refine ⟨⟨by omega, min_le_max, Nat.le_of_dvd hn hb_dvd, ha_dvd, hb_dvd, hab_cop⟩, ?_⟩
  rcases hq_parity with ⟨hq_odd, hq_eq⟩ | ⟨_, hq_eq⟩
  · right; rw [hab_prod, ← hq_eq]
    refine ⟨hq_odd, Nat.eq_of_mul_eq_mul_left hq_pos ?_⟩
    calc q * r = 2 * n := hq_mul
      _ = (2 * n / q) * q := (Nat.div_mul_cancel ⟨r, hq_mul.symm⟩).symm
      _ = q * (2 * n / q) := mul_comm _ _
  · left
    have hn_eq : n = (min ν κ * max ν κ) * r := by
      rw [hab_prod]
      have : 2 * n = 2 * ((ν * κ) * r) := by rw [← hq_mul, hq_eq, mul_assoc]
      omega
    rw [hn_eq, Nat.mul_div_cancel_left r (Nat.mul_pos (by omega) (by omega))]

/-- Helper: $(2n / r) / 2 = n / r$ for all $n, r \in \mathbb{N}$. -/
theorem div_two_eq_div_of_dvd_two_mul (n r : ℕ) : (2 * n / r) / 2 = n / r := by
  rw [Nat.div_div_eq_div_mul, mul_comm r 2]; exact Nat.mul_div_mul_left n r (by norm_num)

/-- The non-reflection diagonal generator $\mathrm{diag}(\omega, \omega^c)$ in Taylor's standard
copy (Eq. `TGnabr`). -/
noncomputable def taylorDiagGen (n c : ℕ) : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ :=
  diagRefl (dicyclicGen n) * diagReflRight (dicyclicGen n ^ c)

theorem taylorDiagGen_def (n c : ℕ) :
    taylorDiagGen n c = diagRefl (dicyclicGen n) * diagReflRight (dicyclicGen n ^ c) := rfl

/-- The conjugate diagonal generator $\mathrm{diag}(\omega, \omega^{-c})$ for $\kappa > \nu$
(line 1885). -/
noncomputable def taylorDiagInvGen (n c : ℕ) : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ :=
  diagRefl (dicyclicGen n) * diagReflRight ((dicyclicGen n ^ c)⁻¹)

theorem taylorDiagInvGen_def (n c : ℕ) :
    taylorDiagInvGen n c = diagRefl (dicyclicGen n) * diagReflRight ((dicyclicGen n ^ c)⁻¹) := rfl

/-- **Eq. `TGnabr`**: Taylor's standard-copy subgroup $G(\mathcal{D}_n, \mathcal{C}_r, \psi_c)$
generated by $M_1, M_j, D_{\omega^{2n/r}}, \mathrm{diag}(\omega, \omega^c)$. -/
noncomputable def taylorDicyclicGroup (n r c : ℕ) : Subgroup (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ :=
  Subgroup.closure {swapRefl 1, swapRefl Quaternion.unitJ,
    diagRefl (dicyclicGen n ^ (2 * n / r)), taylorDiagGen n c}

theorem taylorDicyclicGroup_def (n r c : ℕ) :
    taylorDicyclicGroup n r c =
      Subgroup.closure {swapRefl 1, swapRefl Quaternion.unitJ,
        diagRefl (dicyclicGen n ^ (2 * n / r)), taylorDiagGen n c} := rfl

@[simp] theorem diagReflRight_one : diagReflRight (1 : unitary ℍ[ℝ]) = 1 :=
  Units.ext (by simp [mat2_one])

theorem diagReflRight_mul (u v : unitary ℍ[ℝ]) :
    diagReflRight (u * v) = diagReflRight u * diagReflRight v :=
  Units.ext (by simp)

theorem diagReflRight_pow (u : unitary ℍ[ℝ]) (m : ℕ) :
    diagReflRight u ^ m = diagReflRight (u ^ m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih, ← diagReflRight_mul, ← pow_succ]

theorem diagReflRight_inv (u : unitary ℍ[ℝ]) :
    (diagReflRight u)⁻¹ = diagReflRight u⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [← diagReflRight_mul, mul_inv_cancel, diagReflRight_one]

theorem diagRefl_pow (u : unitary ℍ[ℝ]) (m : ℕ) :
    diagRefl u ^ m = diagRefl (u ^ m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih, ← diagRefl_mul, ← pow_succ]

theorem diagRefl_comm_diagReflRight (u v : unitary ℍ[ℝ]) :
    diagRefl u * diagReflRight v = diagReflRight v * diagRefl u :=
  Units.ext (by simp)

theorem taylorDiagGen_pow (n c m : ℕ) :
    taylorDiagGen n c ^ m =
      diagRefl (dicyclicGen n ^ m) * diagReflRight (dicyclicGen n ^ (c * m)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, taylorDiagGen, mul_assoc (diagRefl (dicyclicGen n ^ m)),
      ← mul_assoc (diagReflRight (dicyclicGen n ^ (c * m))), ← diagRefl_comm_diagReflRight,
      mul_assoc (diagRefl (dicyclicGen n)), ← diagReflRight_mul, ← mul_assoc, ← diagRefl_mul,
      ← pow_succ, ← pow_add, show c * m + c = c * (m + 1) by ring]

theorem swapRefl_one_conj_diagRefl (u : unitary ℍ[ℝ]) :
    swapRefl 1 * diagRefl u * swapRefl 1 = diagReflRight u := by
  apply Units.ext
  simp [val_swapRefl, val_diagRefl, val_diagReflRight, mat2_mul]

/-- Key generator-recovery identities for Taylor's standard copy (Example `TGnabr`, line 1876). -/
theorem taylorDicyclicGroup_eq_imprimitiveReflGroup {n r c : ℕ} (hc1 : 1 ≤ c)
    (hcop_nk : Nat.Coprime (taylorNu n r c) (taylorKappa n r c)) :
    taylorDicyclicGroup n r c =
      imprimitiveReflGroup
        {1, dicyclicGen n ^ taylorKappa n r c, Quaternion.unitJ,
          dicyclicGen n ^ taylorNu n r c * Quaternion.unitJ}
        {dicyclicGen n ^ (2 * n / r)} := by
  let q := 2 * n / r
  let ν := taylorNu n r c
  let κ := taylorKappa n r c
  obtain ⟨m₁, hm₁⟩ := dvd_taylorNu_mul_sub (n := n) (r := r) (c := c)
  obtain ⟨m₂, hm₂⟩ := dvd_taylorKappa_mul_add (n := n) (r := r) (c := c)
  have hm₁' : ν * (c - 1) = q * m₁ := hm₁
  have hm₂' : κ * (c + 1) = q * m₂ := hm₂
  have hMκ_eq : taylorDiagGen n c ^ κ * (diagReflRight (dicyclicGen n ^ q) ^ m₂)⁻¹ *
      swapRefl 1 = swapRefl (dicyclicGen n ^ κ) := by
    have hexp : dicyclicGen n ^ (c * κ) * (dicyclicGen n ^ (q * m₂))⁻¹ =
        (dicyclicGen n ^ κ)⁻¹ := by
      apply mul_inv_eq_of_eq_mul
      rw [← inv_mul_eq_iff_eq_mul, inv_inv, ← pow_add, show κ + c * κ = κ * (c + 1) by ring, hm₂']
    rw [taylorDiagGen_pow, diagReflRight_pow, ← pow_mul, diagReflRight_inv]
    apply Units.ext
    simp only [Units.val_mul, val_diagRefl, val_diagReflRight, val_swapRefl, mat2_mul,
      mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add, OneMemClass.coe_one, star_one]
    refine mat2_ext (by simp) (by simp) ?_ (by simp)
    simp only [mat2_10]
    rw [← Submonoid.coe_mul, hexp, ← Unitary.star_eq_inv, Unitary.coe_star]
  have hMν_eq : taylorDiagGen n c ^ ν * swapRefl Quaternion.unitJ *
      diagRefl (dicyclicGen n ^ q) ^ m₁ = swapRefl (dicyclicGen n ^ ν * Quaternion.unitJ) := by
    have hexp : c * ν = ν + q * m₁ := by
      have hmul : ν * c - ν = q * m₁ := by
        calc ν * c - ν = ν * (c - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
          _ = q * m₁ := hm₁'
      have hle : ν ≤ ν * c := Nat.le_mul_of_pos_right ν hc1
      have hcomm : c * ν = ν * c := mul_comm c ν
      omega
    rw [taylorDiagGen_pow, diagRefl_pow, ← pow_mul]
    apply Units.ext
    simp only [Units.val_mul, val_diagRefl, val_diagReflRight, val_swapRefl, mat2_mul,
      mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one]
    refine mat2_ext (by simp) (by simp) ?_ (by simp)
    simp only [mat2_10]
    have h1 : dicyclicGen n ^ (c * ν) * (-Quaternion.unitJ) * dicyclicGen n ^ (q * m₁) =
        -(dicyclicGen n ^ ν * Quaternion.unitJ) := by
      rw [hexp, pow_add, mul_neg, neg_mul, mul_assoc (dicyclicGen n ^ ν),
        dicyclicGen_pow_mul_unitJ n (q * m₁), mul_assoc (dicyclicGen n ^ ν),
        inv_mul_cancel_right]
    have hstar_j :
        star (Quaternion.unitJ : ℍ[ℝ]) = ((-Quaternion.unitJ : unitary ℍ[ℝ]) : ℍ[ℝ]) := by
      ext <;> simp [Unitary.coe_neg]
    have hstar_νj : star ((dicyclicGen n ^ ν * Quaternion.unitJ : unitary ℍ[ℝ]) : ℍ[ℝ]) =
        ((-(dicyclicGen n ^ ν * Quaternion.unitJ) : unitary ℍ[ℝ]) : ℍ[ℝ]) := by
      rw [coe_dicyclicGen_pow_mul_unitJ, Unitary.coe_neg, coe_dicyclicGen_pow_mul_unitJ]
      ext <;> simp
    rw [hstar_j, hstar_νj, ← Submonoid.coe_mul, ← Submonoid.coe_mul, h1]
  refine le_antisymm ?_ ?_
  · rw [taylorDicyclicGroup, Subgroup.closure_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    let G := imprimitiveReflGroup
      {1, dicyclicGen n ^ κ, Quaternion.unitJ, dicyclicGen n ^ ν * Quaternion.unitJ}
      {dicyclicGen n ^ q}
    have hM1 : swapRefl 1 ∈ G := Subgroup.subset_closure (Or.inl ⟨1, by simp, rfl⟩)
    have hMκ : swapRefl (dicyclicGen n ^ κ) ∈ G :=
      Subgroup.subset_closure (Or.inl ⟨_, by simp, rfl⟩)
    have hMj : swapRefl Quaternion.unitJ ∈ G :=
      Subgroup.subset_closure (Or.inl ⟨_, by simp, rfl⟩)
    have hMν : swapRefl (dicyclicGen n ^ ν * Quaternion.unitJ) ∈ G :=
      Subgroup.subset_closure (Or.inl ⟨_, by simp, rfl⟩)
    have hD1 : diagRefl (dicyclicGen n ^ q) ∈ G :=
      Subgroup.subset_closure (Or.inr ⟨_, by simp, rfl⟩)
    have hD2 : diagReflRight (dicyclicGen n ^ q) ∈ G := by
      rw [← swapRefl_one_conj_diagRefl]; exact mul_mem (mul_mem hM1 hD1) hM1
    rcases hg with rfl | rfl | rfl | rfl
    · exact hM1
    · exact hMj
    · exact hD1
    · have hTκ : taylorDiagGen n c ^ κ ∈ G := by
        have h : taylorDiagGen n c ^ κ =
            swapRefl (dicyclicGen n ^ κ) * swapRefl 1 * diagReflRight (dicyclicGen n ^ q) ^ m₂ := by
          rw [← hMκ_eq, mul_assoc (taylorDiagGen n c ^ κ * _), swapRefl_mul_self, mul_one,
            inv_mul_cancel_right]
        rw [h]; exact mul_mem (mul_mem hMκ hM1) (pow_mem hD2 m₂)
      have hTν : taylorDiagGen n c ^ ν ∈ G := by
        have h : taylorDiagGen n c ^ ν =
            swapRefl (dicyclicGen n ^ ν * Quaternion.unitJ) *
              (diagRefl (dicyclicGen n ^ q) ^ m₁)⁻¹ * swapRefl Quaternion.unitJ := by
          rw [← hMν_eq, mul_inv_cancel_right, mul_assoc, swapRefl_mul_self, mul_one]
        rw [h]; exact mul_mem (mul_mem hMν (inv_mem (pow_mem hD1 m₁))) hMj
      have hbez : (1 : ℤ) = ν * Nat.gcdA ν κ + κ * Nat.gcdB ν κ := by
        rw [← Nat.gcd_eq_gcd_ab, hcop_nk.gcd_eq_one, Nat.cast_one]
      have hpow1 : taylorDiagGen n c = (taylorDiagGen n c ^ (ν : ℤ)) ^ Nat.gcdA ν κ *
          (taylorDiagGen n c ^ (κ : ℤ)) ^ Nat.gcdB ν κ := by
        rw [← zpow_mul, ← zpow_mul, ← zpow_add, ← hbez, zpow_one]
      rw [hpow1, zpow_natCast, zpow_natCast]
      exact mul_mem (zpow_mem hTν _) (zpow_mem hTκ _)
  · rw [imprimitiveReflGroup_def, Subgroup.closure_le]
    rintro g (⟨β, hβ, rfl⟩ | ⟨h, hh, rfl⟩)
    · have hM1 : swapRefl 1 ∈ taylorDicyclicGroup n r c := Subgroup.subset_closure (by simp)
      have hMj : swapRefl Quaternion.unitJ ∈ taylorDicyclicGroup n r c :=
        Subgroup.subset_closure (by simp)
      have hD1 : diagRefl (dicyclicGen n ^ q) ∈ taylorDicyclicGroup n r c :=
        Subgroup.subset_closure (Or.inr (Or.inr (Or.inl rfl)))
      have hD2 : diagReflRight (dicyclicGen n ^ q) ∈ taylorDicyclicGroup n r c := by
        rw [← swapRefl_one_conj_diagRefl]; exact mul_mem (mul_mem hM1 hD1) hM1
      have hT : taylorDiagGen n c ∈ taylorDicyclicGroup n r c :=
        Subgroup.subset_closure (by simp)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hβ
      rcases hβ with rfl | rfl | rfl | rfl
      · exact hM1
      · rw [← hMκ_eq]
        exact mul_mem (mul_mem (pow_mem hT κ) (inv_mem (pow_mem hD2 m₂))) hM1
      · exact hMj
      · rw [← hMν_eq]
        exact mul_mem (mul_mem (pow_mem hT ν) hMj) (pow_mem hD1 m₁)
    · rw [Set.mem_singleton_iff.mp hh]
      exact Subgroup.subset_closure (Or.inr (Or.inr (Or.inl rfl)))

end TaylorDicyclicDefs

end Papers.arxiv_2601_17075
end
