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

public import Papers.arxiv_2601_17075.QuaternionicDicyclicDefs

import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Systems of Imprimitivity for Dicyclic Quaternionic Reflection Groups

Formalizes the classification theorem and examples for dicyclic ($K = \mathcal{D}_n$) imprimitive
reflection groups in Sections 5 and 6 of Shayne Waldron, *The quaternionic systems of imprimitivity
for the reflection groups of rank two* (`arXiv:2601.17075`).

## Main declarations

* `quatDicyclicGroup_orthSystem_iff`, `quatDicyclicGroup_systems_iff`,
  `quatDicyclicFullGroup_systems_iff`, `quatDicyclicHalfGroup_systems_iff`: **Theorem
  `G(n,a,b,r)sys`** and Table `QuaternionicSystems-table` ($\mathcal{D}_n$ rows).
* `dicyclicComplexConjUnit`, `dicyclicComplexConjUnit_conj_swapRefl_one`,
  `dicyclicComplexConjUnit_conj_swapRefl_gen`, `dicyclicComplexConjUnit_conj_swapRefl_unitJ`,
  `dicyclicComplexConjUnit_conj_diagRefl_neg_one`, `dicyclicComplexConjUnit_conj_swapRefl_unitK`,
  `quatDicyclicGroup_n1n1_eq`, `areConjugate_quatDicyclicGroup_n1n1_complexImprimitiveGroup`,
  `quatDicyclicGroup_n1n2_eq`, `quatDicyclicGroup_n1nhalf2_eq`, `quatDicyclicGroup_n2nhalf1_eq`:
  **Example `G(n,1,n,1)iscomplex`**.
* `taylorDicyclicGroup_eq_quatDicyclicGroup`, `diagReflRight_unitJ_conj_taylorDicyclicGroup`,
  `existsUnique_taylorIndexSet_of_mem_lambdaIndexSet`,
  `card_taylorIndexSet_eq_card_lambdaIndexSet`: **Example `TGnabr`**.
* `quatDicyclicGroup_2112_eq_base`, `quatDicyclicGroup_2112_eq_neg_one`,
  `quatDicyclicGroup_2112_systems`, `natCard_quatDicyclicGroup_2112_systems`,
  `quatDicyclicGroup_4122_systems`, `natCard_quatDicyclicGroup_4122_systems`,
  `quatDicyclicGroup_12_3_4_1_systems_iff`, `quatDicyclicGroup_12_2_3_2_systems_iff`:
  **Example `KMUBexample`** and line 2295 unique-system examples.
* `complexImprimitiveGroup_le_quatDicyclicGroup_chain`,
  `complexImprimitiveGroup_44_le_42_le_G2112`: Final Example inclusion chain.

## Source correspondence

* `systems-imprimitivity.tex` (`arXiv:2601.17075`):
  - Section 5: Theorem `\label{G(n,a,b,r)sys}`, Example `\label{TGnabr}`,
    Example `\label{G(n,1,n,1)iscomplex}`;
  - Table `\label{QuaternionicSystems-table}` ($\mathcal{D}_n$ rows, lines 2172–2176);
  - Section 6: unique-system examples (line 2295), Example `\label{KMUBexample}`, Final Example.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2601_17075

/-! ### 1. Theorem `G(n,a,b,r)sys` -/

section Classification

private lemma cos_eq_zero_iff_re_pow {n k : ℕ} :
    Real.cos (k * (Real.pi / n)) = 0 ↔
      ((dicyclicGen n ^ k : unitary ℍ[ℝ]) : ℍ[ℝ]).re = 0 := by
  rw [coe_dicyclicGen_pow]

private lemma omega_r_one_two_cases {n a b r : ℕ} (hn : 2 ≤ n)
    (hmem : (a, b, r) ∈ lambdaIndexSet n) :
    ((b = n ∨ 2 * b = n) ∧ (r = 1 ∨ r = 2)) ↔
      (a = 1 ∧ b = n ∧ r = 1) ∨
      (Odd n ∧ a = 1 ∧ b = n ∧ r = 2) ∨
      (Even n ∧ a = 1 ∧ b = n / 2 ∧ r = 2) ∨
      (Even n ∧ Odd (n / 2) ∧ a = 2 ∧ b = n / 2 ∧ r = 1) := by
  obtain ⟨hab, hr_cases⟩ := mem_lambdaIndexSet_iff.mp hmem
  obtain ⟨ha1, hle, hbn, ha_dvd, hb_dvd, hcop⟩ := mem_omegaIndexSet_iff.mp hab
  constructor
  · rintro ⟨(rfl | h2b), hr12⟩
    · have ha_eq1 : a = 1 := by
        have hg : Nat.gcd a b = a := Nat.gcd_eq_left ha_dvd
        rw [hcop.gcd_eq_one] at hg; exact hg.symm
      subst ha_eq1
      rcases hr_cases with hr | ⟨hodd, hr⟩
      · left; exact ⟨rfl, rfl, by rw [hr, one_mul, Nat.div_self (by omega)]⟩
      · right; left
        exact ⟨by simpa using hodd, rfl, rfl,
          by rw [hr, one_mul, Nat.mul_div_cancel 2 (by omega)]⟩
    · have heven_n : Even n := ⟨b, by omega⟩
      have hb_half : b = n / 2 := by omega
      have ha_dvd2 : a ∣ 2 := by
        have hab_dvd : a * b ∣ 2 * b := by rw [h2b]; exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hb_dvd
        exact (Nat.mul_dvd_mul_iff_right (show 0 < b by omega)).mp hab_dvd
      have ha_cases : a = 1 ∨ a = 2 := by
        have hle2 : a ≤ 2 := Nat.le_of_dvd (by norm_num) ha_dvd2
        omega
      rcases ha_cases with rfl | rfl
      · rcases hr_cases with hr | ⟨_, hr⟩
        · right; right; left
          exact ⟨heven_n, rfl, hb_half, by rw [hr, one_mul, ← h2b,
            Nat.mul_div_cancel 2 (by omega)]⟩
        · exfalso
          have hr4 : r = 4 := by
            rw [hr, one_mul, ← h2b, show 2 * (2 * b) = 4 * b by ring,
              Nat.mul_div_cancel 4 (by omega)]
          omega
      · have hodd_b : Odd b := by
          rw [Nat.odd_iff]
          by_contra hnot
          have h2_b : 2 ∣ b := by omega
          have hg := Nat.dvd_gcd (dvd_refl 2) h2_b
          rw [hcop.gcd_eq_one] at hg
          omega
        rcases hr_cases with hr | ⟨hodd_prod, _⟩
        · right; right; right
          refine ⟨heven_n, hb_half ▸ hodd_b, rfl, hb_half, ?_⟩
          rw [hr, h2b, Nat.div_self (by omega)]
        · exfalso
          exact (Nat.not_even_iff_odd.mpr hodd_prod) ⟨b, by ring⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl⟩ | ⟨⟨m, hm⟩, rfl, hb_eq, rfl⟩ |
      ⟨⟨m, hm⟩, _, rfl, hb_eq, rfl⟩)
    · exact ⟨Or.inl rfl, Or.inl rfl⟩
    · exact ⟨Or.inl rfl, Or.inr rfl⟩
    · exact ⟨Or.inr (by omega), Or.inr rfl⟩
    · exact ⟨Or.inr (by omega), Or.inl rfl⟩

private lemma omega_two_a_eq_n_iff {n a b r : ℕ} (hn : 2 ≤ n)
    (hmem : (a, b, r) ∈ lambdaIndexSet n) :
    (2 * a = n ∧ (r = 1 ∨ r = 2)) ↔
      (n = 2 ∧ a = 1 ∧ b = 2 ∧ r = 1) ∨ (n = 2 ∧ a = 1 ∧ b = 1 ∧ r = 2) := by
  obtain ⟨hab, hr_cases⟩ := mem_lambdaIndexSet_iff.mp hmem
  obtain ⟨ha1, hle, hbn, ha_dvd, hb_dvd, hcop⟩ := mem_omegaIndexSet_iff.mp hab
  constructor
  · rintro ⟨h2a, hr12⟩
    have hb_cases : b = a ∨ b = 2 * a := by
      obtain ⟨k, hk⟩ := hb_dvd
      have hk_pos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hp
        · omega
        · exact hp
      have hk_le2 : k ≤ 2 := by nlinarith
      rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
    have ha1_eq : a = 1 := by
      rcases hb_cases with rfl | hb2
      · simpa using hcop.gcd_eq_one
      · rw [hb2] at hcop
        simpa using (Nat.Coprime.coprime_mul_left_right hcop).gcd_eq_one
    subst ha1_eq
    have hn2 : n = 2 := by omega
    subst hn2
    rcases hb_cases with rfl | rfl
    · rcases hr_cases with hr | ⟨_, hr⟩
      · right; exact ⟨rfl, rfl, rfl, by norm_num [hr]⟩
      · exfalso; norm_num at hr; omega
    · rcases hr_cases with hr | ⟨hodd, _⟩
      · left; exact ⟨rfl, rfl, rfl, by norm_num [hr]⟩
      · exfalso; exact (Nat.not_odd_iff_even.mpr (by decide)) hodd
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩) <;> simp

private lemma sin_a_pi_div_n_ne_zero {n a b : ℕ} (hn : 2 ≤ n) (hab : (a, b) ∈ omegaIndexSet n) :
    Real.sin (a * (Real.pi / n)) ≠ 0 := by
  obtain ⟨ha1, hle, hbn, _, _, hcop⟩ := mem_omegaIndexSet_iff.mp hab
  have ha_lt_n : a < n := by
    rcases eq_or_lt_of_le (hle.trans hbn) with han | hlt
    · have ha_eq : a = b := by omega
      subst ha_eq
      have ha_one : a = 1 := by simpa using hcop.gcd_eq_one
      omega
    · exact hlt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpos : 0 < (a : ℝ) * (Real.pi / (n : ℝ)) :=
    mul_pos (by exact_mod_cast ha1) (div_pos Real.pi_pos hn_pos)
  have hlt_pi : (a : ℝ) * (Real.pi / (n : ℝ)) < Real.pi := by
    rw [mul_div_assoc', div_lt_iff₀ hn_pos]
    have : (a : ℝ) < (n : ℝ) := by exact_mod_cast ha_lt_n
    nlinarith [Real.pi_pos]
  exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi).ne'

/-- **Theorem `G(n,a,b,r)sys` (parameterized form)**: Exact characterization of when a nonzero
vector $(1, q) \in \mathbb{H}^2$ determines an additional system of imprimitivity `orthSystem q`
for $G(n, a, b, r)$ ($n \ge 2$, $[n, a, b, r] \in \Lambda_n$). -/
theorem quatDicyclicGroup_orthSystem_iff {n a b r : ℕ} (hn : 2 ≤ n)
    (hmem : (a, b, r) ∈ lambdaIndexSet n) {q : ℍ[ℝ]} (hq : q ≠ 0) :
    IsImprimitivitySystem (quatDicyclicGroup n a b r) (orthSystem q) ↔
      (((q = Quaternion.unitJ ∨ q = -(Quaternion.unitJ : ℍ[ℝ]) ∨
          q = Quaternion.unitK ∨ q = -(Quaternion.unitK : ℍ[ℝ])) ∧
        ((a = 1 ∧ b = n ∧ r = 1) ∨
          (Odd n ∧ a = 1 ∧ b = n ∧ r = 2) ∨
          (Even n ∧ a = 1 ∧ b = n / 2 ∧ r = 2) ∨
          (Even n ∧ Odd (n / 2) ∧ a = 2 ∧ b = n / 2 ∧ r = 1))) ∨
       ((q = 1 ∨ q = -1 ∨ q = Quaternion.unitI ∨ q = -(Quaternion.unitI : ℍ[ℝ])) ∧
        ((n = 2 ∧ a = 1 ∧ b = 2 ∧ r = 1) ∨ (n = 2 ∧ a = 1 ∧ b = 1 ∧ r = 2))) ∨
       ((∃ α : ℝ, α ≠ 0 ∧ q = α • (Quaternion.unitK : ℍ[ℝ])) ∧
        (a = 1 ∧ b = n ∧ r = 1))) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hr1, hr_dvd⟩ := dicyclic_r_pos_and_dvd hn1 hmem
  obtain ⟨hab, _⟩ := mem_lambdaIndexSet_iff.mp hmem
  obtain ⟨ha1, hle, hbn, _, _, hcop⟩ := mem_omegaIndexSet_iff.mp hab
  have hsina_ne : Real.sin (a * (Real.pi / n)) ≠ 0 := sin_a_pi_div_n_ne_zero hn hab
  rw [quatDicyclicGroup_def, isImprimitivitySystem_imprimitiveReflGroup_orthSystem_iff _ _ hq]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    OneMemClass.coe_one, one_mul, star_one, dicyclic_diag_cond_iff hn1 hr1 hr_dvd q]
  constructor
  · rintro ⟨⟨hc1, hca, hcj, hcb⟩, hdiag⟩
    have hr12 : r = 1 ∨ r = 2 := hdiag.elim Or.inl (fun h ↦ Or.inr h.1)
    have hstar_j : star (Quaternion.unitJ : ℍ[ℝ]) = -(Quaternion.unitJ : ℍ[ℝ]) := by
      ext <;> simp
    have hcos_zero_imp (k : ℕ) (hk_le : k ≤ n) (hc : Real.cos (k * (Real.pi / n)) = 0) :
        2 * k = n := by
      have hm := (dicyclicGen_pow_re_eq_zero_iff hn1 k).mp (cos_eq_zero_iff_re_pow.mp hc)
      rcases eq_or_lt_of_le hk_le with rfl | hlt
      · rw [Nat.mod_self] at hm; omega
      · rwa [Nat.mod_eq_of_lt (by omega)] at hm
    have hsin_zero_imp_b (hs : Real.sin (b * (Real.pi / n)) = 0) : b = n := by
      by_contra hb_ne
      have hb_lt : b < n := lt_of_le_of_ne hbn hb_ne
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hpos : 0 < (b : ℝ) * (Real.pi / (n : ℝ)) :=
        mul_pos (by exact_mod_cast (ha1.trans hle)) (div_pos Real.pi_pos hn_pos)
      have hlt_pi : (b : ℝ) * (Real.pi / (n : ℝ)) < Real.pi := by
        rw [mul_div_assoc', div_lt_iff₀ hn_pos]
        have : (b : ℝ) < (n : ℝ) := by exact_mod_cast hb_lt
        nlinarith [Real.pi_pos]
      exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt_pi).ne' hs
    rcases hc1 with hre0 | rfl | rfl
    · rcases hca with hrea | hqa_pos | hqa_neg
      · have himI0 : q.imI = 0 := by
          rw [coe_dicyclicGen_pow, re_mul_quat_eq] at hrea
          dsimp only at hrea; rw [hre0] at hrea
          have hprod : Real.sin (a * (Real.pi / n)) * q.imI = 0 := by linarith
          exact (mul_eq_zero.mp hprod).resolve_left hsina_ne
        rcases hcj with hrej | hqj1 | hqj2
        · have himJ0 : q.imJ = 0 := by
            rw [Quaternion.coe_unitJ, re_mul_quat_eq] at hrej
            dsimp only at hrej; linarith
          have hq_eq_k : q = q.imK • (Quaternion.unitK : ℍ[ℝ]) := by
            ext <;> simp [hre0, himI0, himJ0]
          have himK_ne : q.imK ≠ 0 := fun hz ↦ hq (by rw [hq_eq_k, hz, zero_smul])
          have hnorm_k (hnq1 : Quaternion.normSq q = 1) :
              q = Quaternion.unitK ∨ q = -(Quaternion.unitK : ℍ[ℝ]) := by
            have hk_sq : q.imK * q.imK = 1 := by
              rw [Quaternion.normSq_def', hre0, himI0, himJ0] at hnq1; linarith
            rcases sq_eq_one_iff.mp (by simpa [sq] using hk_sq) with hk1 | hkm1
            · left; rw [hq_eq_k, hk1, one_smul]
            · right; rw [hq_eq_k, hkm1, neg_one_smul]
          rcases hcb with hreb | hqb | hqb
          · rw [coe_dicyclicGen_pow_mul_unitJ, re_mul_quat_eq] at hreb
            dsimp only at hreb; rw [hre0, himI0, himJ0] at hreb
            have hprod : Real.sin (b * (Real.pi / n)) * q.imK = 0 := by linarith
            have hb_eq_n := hsin_zero_imp_b ((mul_eq_zero.mp hprod).resolve_right himK_ne)
            have hcases := (omega_r_one_two_cases hn hmem).mp ⟨Or.inl hb_eq_n, hr12⟩
            rcases hdiag with rfl | ⟨rfl, hnq1⟩
            · right; right
              rcases hcases with ⟨ha_eq, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _, _⟩
              · exact ⟨⟨q.imK, himK_ne, hq_eq_k⟩, ha_eq, hb_eq_n, rfl⟩
              all_goals omega
            · exact Or.inl ⟨Or.inr (Or.inr (hnorm_k hnq1)), hcases⟩
          all_goals
            have hcosb : Real.cos (b * (Real.pi / n)) = 0 := by
              have hJ := congrArg QuaternionAlgebra.imJ hqb
              rw [coe_dicyclicGen_pow_mul_unitJ] at hJ; simp [himJ0] at hJ; linarith
            have hnq1 : Quaternion.normSq q = 1 := by
              rw [hqb]; try rw [Quaternion.normSq_neg]
              rw [Quaternion.normSq_star]
              exact (Quaternion.mem_unitary_iff_normSq_eq_one _).mp
                (dicyclicGen n ^ b * Quaternion.unitJ).2
            exact Or.inl ⟨Or.inr (Or.inr (hnorm_k hnq1)),
              (omega_r_one_two_cases hn hmem).mp ⟨Or.inr (hcos_zero_imp b hbn hcosb), hr12⟩⟩
        · have hj_b : b = n ∨ 2 * b = n := by
            rw [hstar_j] at hqj1; rcases hcb with hreb | hqb | hqb
            · rw [hqj1, coe_dicyclicGen_pow_mul_unitJ] at hreb
              exact Or.inr (hcos_zero_imp b hbn (by simpa using hreb))
            all_goals
              have hK := congrArg QuaternionAlgebra.imK (hqj1.symm.trans hqb)
              rw [coe_dicyclicGen_pow_mul_unitJ] at hK; simp at hK
              exact Or.inl (hsin_zero_imp_b (by linarith))
          rw [hstar_j] at hqj1
          exact Or.inl ⟨Or.inr (Or.inl hqj1), (omega_r_one_two_cases hn hmem).mp ⟨hj_b, hr12⟩⟩
        · rw [hstar_j, neg_neg] at hqj2
          refine Or.inl ⟨Or.inl hqj2, (omega_r_one_two_cases hn hmem).mp ⟨?_, hr12⟩⟩
          rcases hcb with hreb | hqb | hqb
          · rw [hqj2, coe_dicyclicGen_pow_mul_unitJ] at hreb
            exact Or.inr (hcos_zero_imp b hbn (by simpa using hreb))
          all_goals
            have hK := congrArg QuaternionAlgebra.imK (hqj2.symm.trans hqb)
            rw [coe_dicyclicGen_pow_mul_unitJ] at hK; simp at hK
            exact Or.inl (hsin_zero_imp_b (by linarith))
      · have hcosa : Real.cos (a * (Real.pi / n)) = 0 := by
          have h := congrArg QuaternionAlgebra.re hqa_pos
          rw [coe_dicyclicGen_pow] at h; simp [hre0] at h; linarith
        have hidx := (omega_two_a_eq_n_iff hn hmem).mp ⟨hcos_zero_imp a (hle.trans hbn) hcosa, hr12⟩
        obtain ⟨rfl, rfl⟩ : n = 2 ∧ a = 1 :=
          hidx.elim (fun h ↦ ⟨h.1, h.2.1⟩) (fun h ↦ ⟨h.1, h.2.1⟩)
        refine Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inr ?_)), hidx⟩)
        rw [hqa_pos, pow_one, coe_dicyclicGen]
        ext <;> simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
      · have hcosa : Real.cos (a * (Real.pi / n)) = 0 := by
          have h := congrArg QuaternionAlgebra.re hqa_neg
          rw [coe_dicyclicGen_pow] at h; simp [hre0] at h; linarith
        have hidx := (omega_two_a_eq_n_iff hn hmem).mp ⟨hcos_zero_imp a (hle.trans hbn) hcosa, hr12⟩
        obtain ⟨rfl, rfl⟩ : n = 2 ∧ a = 1 :=
          hidx.elim (fun h ↦ ⟨h.1, h.2.1⟩) (fun h ↦ ⟨h.1, h.2.1⟩)
        refine Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inl ?_)), hidx⟩)
        rw [hqa_neg, pow_one, coe_dicyclicGen]
        ext <;> simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
    · have h2a : 2 * a = n := by
        rcases hca with hrea | hqa | hqa
        · exact hcos_zero_imp a (hle.trans hbn) (cos_eq_zero_iff_re_pow.mpr (by simpa using hrea))
        all_goals
          have him := congrArg QuaternionAlgebra.imI hqa
          rw [coe_dicyclicGen_pow] at him; simp at him; exact absurd (by linarith) hsina_ne
      exact Or.inr (Or.inl ⟨Or.inl rfl, (omega_two_a_eq_n_iff hn hmem).mp ⟨h2a, hr12⟩⟩)
    · have h2a : 2 * a = n := by
        rcases hca with hrea | hqa | hqa
        · rw [mul_neg, mul_one, Quaternion.re_neg, neg_eq_zero, ← cos_eq_zero_iff_re_pow] at hrea
          exact hcos_zero_imp a (hle.trans hbn) hrea
        all_goals
          have him := congrArg QuaternionAlgebra.imI hqa
          rw [coe_dicyclicGen_pow] at him; simp at him; exact absurd (by linarith) hsina_ne
      exact Or.inr (Or.inl ⟨Or.inr (Or.inl rfl), (omega_two_a_eq_n_iff hn hmem).mp ⟨h2a, hr12⟩⟩)
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg_half (h2b : 2 * b = n) : (b : ℝ) * (Real.pi / (n : ℝ)) = Real.pi / 2 := by
      have h2bR : (2 : ℝ) * (b : ℝ) = (n : ℝ) := by exact_mod_cast h2b
      field_simp [hn_ne]; linarith
    have hcos_half (h2b : 2 * b = n) : Real.cos (b * (Real.pi / n)) = 0 := by
      rw [harg_half h2b, Real.cos_pi_div_two]
    rintro (⟨hq_jk, hidx⟩ | ⟨hq_1i, hidx⟩ | ⟨⟨α, _, rfl⟩, rfl, rfl, rfl⟩)
    · have ⟨hb_cond, hr12⟩ := (omega_r_one_two_cases hn hmem).mpr hidx
      have hnq1 : Quaternion.normSq q = 1 := by
        rcases hq_jk with rfl | rfl | rfl | rfl <;> simp [Quaternion.normSq_def']
      refine ⟨?_, hr12.elim Or.inl (fun hr2 ↦ Or.inr ⟨hr2, hnq1⟩)⟩
      rcases hq_jk with rfl | rfl | rfl | rfl
      · refine ⟨Or.inl (by simp), Or.inl (by rw [coe_dicyclicGen_pow]; simp),
          Or.inr (Or.inr (by ext <;> simp)), hb_cond.elim
            (fun h ↦ Or.inr (Or.inl (by
              rw [h, dicyclicGen_pow_n hn1]; ext <;> simp [Unitary.coe_neg])))
            (fun h2b ↦ Or.inl (by
              rw [coe_dicyclicGen_pow_mul_unitJ]; simpa using neg_eq_zero.mpr (hcos_half h2b)))⟩
      · refine ⟨Or.inl (by simp), Or.inl (by rw [coe_dicyclicGen_pow]; simp),
          Or.inr (Or.inl (by ext <;> simp)), hb_cond.elim
            (fun h ↦ Or.inr (Or.inr (by
              rw [h, dicyclicGen_pow_n hn1]; ext <;> simp [Unitary.coe_neg])))
            (fun h2b ↦ Or.inl (by rw [coe_dicyclicGen_pow_mul_unitJ]; simpa using hcos_half h2b))⟩
      · refine ⟨Or.inl (by simp), Or.inl (by rw [coe_dicyclicGen_pow]; simp), Or.inl (by simp),
          hb_cond.elim
            (fun h ↦ Or.inl (by rw [h, dicyclicGen_pow_n hn1]; simp [Unitary.coe_neg]))
            (fun h2b ↦ Or.inr (Or.inr (by
              rw [coe_dicyclicGen_pow_mul_unitJ, harg_half h2b, Real.cos_pi_div_two,
                Real.sin_pi_div_two]; ext <;> simp)))⟩
      · refine ⟨Or.inl (by simp), Or.inl (by rw [coe_dicyclicGen_pow]; simp), Or.inl (by simp),
          hb_cond.elim
            (fun h ↦ Or.inl (by rw [h, dicyclicGen_pow_n hn1]; simp [Unitary.coe_neg]))
            (fun h2b ↦ Or.inr (Or.inl (by
              rw [coe_dicyclicGen_pow_mul_unitJ, harg_half h2b, Real.cos_pi_div_two,
                Real.sin_pi_div_two]; ext <;> simp)))⟩
    · have hnq1 : Quaternion.normSq q = 1 := by
        rcases hq_1i with rfl | rfl | rfl | rfl <;> simp [Quaternion.normSq_def']
      have hd2 : (dicyclicGen 2 ^ 1 : unitary ℍ[ℝ]) = Quaternion.unitI := by
        ext <;> simp [coe_dicyclicGen, Real.cos_pi_div_two, Real.sin_pi_div_two]
      have hd22 : (dicyclicGen 2 ^ 2 : unitary ℍ[ℝ]) = -1 := dicyclicGen_pow_n (by norm_num)
      have hcond12 : ((q.re = 0 ∨ q = 1 ∨ q = -1) ∧
          (((Quaternion.unitI : ℍ[ℝ]) * q).re = 0 ∨
            q = star (Quaternion.unitI : ℍ[ℝ]) ∨ q = -star (Quaternion.unitI : ℍ[ℝ])) ∧
          ((Quaternion.unitJ : ℍ[ℝ]) * q).re = 0) := by
        rcases hq_1i with rfl | rfl | rfl | rfl
        · exact ⟨Or.inr (Or.inl rfl), Or.inl (by simp), by simp⟩
        · exact ⟨Or.inr (Or.inr rfl), Or.inl (by simp), by simp⟩
        · exact ⟨Or.inl (by simp), Or.inr (Or.inr (by ext <;> simp)), by simp⟩
        · exact ⟨Or.inl (by simp), Or.inr (Or.inl (by ext <;> simp)), by simp⟩
      rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · refine ⟨?_, Or.inl rfl⟩; rw [hd2, hd22]
        refine ⟨hcond12.1, hcond12.2.1, Or.inl hcond12.2.2, Or.inl ?_⟩
        rcases hq_1i with rfl | rfl | rfl | rfl <;> simp [Unitary.coe_neg]
      · refine ⟨?_, Or.inr ⟨rfl, hnq1⟩⟩; rw [hd2]
        refine ⟨hcond12.1, hcond12.2.1, Or.inl hcond12.2.2, Or.inl ?_⟩
        rcases hq_1i with rfl | rfl | rfl | rfl <;> simp
    · refine ⟨⟨Or.inl (by simp), Or.inl (by rw [pow_one, coe_dicyclicGen]; simp),
        Or.inl (by simp),
        Or.inl (by rw [dicyclicGen_pow_n hn1]; simp [Unitary.coe_neg])⟩, Or.inl rfl⟩

/-- **Theorem `G(n,a,b,r)sys` (all decompositions `S`)**: Complete classification of all
quaternionic systems of imprimitivity `S` of $G(n, a, b, r)$ ($n \ge 2$,
$[n, a, b, r] \in \Lambda_n$), with canonical double-counting removal ($-1 < \alpha < 1$,
$\alpha \neq 0$ in (c)). -/
theorem quatDicyclicGroup_systems_iff {n a b r : ℕ} (hn : 2 ≤ n)
    (hmem : (a, b, r) ∈ lambdaIndexSet n)
    (S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ]))) :
    IsImprimitivitySystem (quatDicyclicGroup n a b r) S ↔
      S = orthSystem (0 : ℍ[ℝ]) ∨
      ((S = orthSystem (Quaternion.unitJ : ℍ[ℝ]) ∨ S = orthSystem (Quaternion.unitK : ℍ[ℝ])) ∧
        ((a = 1 ∧ b = n ∧ r = 1) ∨
          (Odd n ∧ a = 1 ∧ b = n ∧ r = 2) ∨
          (Even n ∧ a = 1 ∧ b = n / 2 ∧ r = 2) ∨
          (Even n ∧ Odd (n / 2) ∧ a = 2 ∧ b = n / 2 ∧ r = 1))) ∨
      ((S = orthSystem (1 : ℍ[ℝ]) ∨ S = orthSystem (Quaternion.unitI : ℍ[ℝ])) ∧
        ((n = 2 ∧ a = 1 ∧ b = 2 ∧ r = 1) ∨ (n = 2 ∧ a = 1 ∧ b = 1 ∧ r = 2))) ∨
      ((∃ α : ℝ, -1 < α ∧ α < 1 ∧ α ≠ 0 ∧ S = orthSystem (α • (Quaternion.unitK : ℍ[ℝ]))) ∧
        (a = 1 ∧ b = n ∧ r = 1)) := by
  have hneg_orth (u : unitary ℍ[ℝ]) : orthSystem (-(u : ℍ[ℝ])) = orthSystem (u : ℍ[ℝ]) := by
    symm
    rw [doublecountinprop_quat.2.2 (u : ℍ[ℝ]) (-(u : ℍ[ℝ]))]
    · exact Or.inr ⟨(Quaternion.mem_unitary_iff_normSq_eq_one _).mp u.2, rfl⟩
    · exact ((Quaternion.mem_unitary_iff_normSq_eq_one _).mp u.2).le
    · rw [Quaternion.normSq_neg]; exact ((Quaternion.mem_unitary_iff_normSq_eq_one _).mp u.2).le
  constructor
  · intro hS
    have horth := isOrthogonalSystem_of_isIrreducible_unitary_quat
      (isUnitarySubgroup_quatDicyclicGroup n a b r)
      (isIrreducible_quatDicyclicGroup n a b r) hS
    obtain ⟨q, hnq_le, rfl⟩ := doublecountinprop_quat.1 S horth
    by_cases hq0 : q = 0
    · exact Or.inl (by subst hq0; rfl)
    · have hq_sys := (quatDicyclicGroup_orthSystem_iff hn hmem hq0).mp hS
      rcases hq_sys with ⟨hq_jk, hidx⟩ | ⟨hq_1i, hidx⟩ | ⟨⟨α, hα0, rfl⟩, hidx⟩
      · right; left
        refine ⟨?_, hidx⟩
        rcases hq_jk with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inl (hneg_orth Quaternion.unitJ)
        · exact Or.inr rfl
        · exact Or.inr (hneg_orth Quaternion.unitK)
      · right; right; left
        refine ⟨?_, hidx⟩
        rcases hq_1i with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inl (hneg_orth 1)
        · exact Or.inr rfl
        · exact Or.inr (hneg_orth Quaternion.unitI)
      · have hα_le : α * α ≤ 1 := by
          rw [Quaternion.normSq_smul, Quaternion.coe_unitK, Quaternion.normSq_def'] at hnq_le
          nlinarith
        by_cases hsq1 : α * α = 1
        · right; left
          refine ⟨Or.inr ?_, Or.inl hidx⟩
          rcases sq_eq_one_iff.mp (by simpa [sq] using hsq1) with rfl | rfl
          · simp
          · simpa using hneg_orth Quaternion.unitK
        · right; right; right
          have hlt1 : α * α < 1 := lt_of_le_of_ne hα_le hsq1
          exact ⟨⟨α, by nlinarith, by nlinarith, hα0, rfl⟩, hidx⟩
  · rintro (rfl | ⟨(rfl | rfl), hidx⟩ | ⟨(rfl | rfl), hidx⟩ |
      ⟨⟨α, _, _, hα0, rfl⟩, hidx⟩)
    · exact isImprimitivitySystem_imprimitiveReflGroup_orthSystem_zero _ _
    · exact (quatDicyclicGroup_orthSystem_iff hn hmem (fun h ↦ by
        have := congrArg QuaternionAlgebra.imJ h; simp at this)).mpr (Or.inl ⟨Or.inl rfl, hidx⟩)
    · exact (quatDicyclicGroup_orthSystem_iff hn hmem (fun h ↦ by
        have := congrArg QuaternionAlgebra.imK h; simp at this)).mpr
        (Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), hidx⟩)
    · exact (quatDicyclicGroup_orthSystem_iff hn hmem one_ne_zero).mpr
        (Or.inr (Or.inl ⟨Or.inl rfl, hidx⟩))
    · exact (quatDicyclicGroup_orthSystem_iff hn hmem (fun h ↦ by
        have := congrArg QuaternionAlgebra.imI h; simp at this)).mpr
        (Or.inr (Or.inl ⟨Or.inr (Or.inr (Or.inl rfl)), hidx⟩))
    · exact (quatDicyclicGroup_orthSystem_iff hn hmem (fun h ↦ by
        have := congrArg QuaternionAlgebra.imK h; simp [hα0] at this)).mpr
        (Or.inr (Or.inr ⟨⟨α, hα0, rfl⟩, hidx⟩))

private lemma no_additional_systems_of_unitJ_mem_H {L H : Set (unitary ℍ[ℝ])}
    (h1 : (1 : unitary ℍ[ℝ]) ∈ L) (hjL : Quaternion.unitJ ∈ L) (hjH : Quaternion.unitJ ∈ H)
    (S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ]))) :
    IsImprimitivitySystem (imprimitiveReflGroup L H) S ↔ S = orthSystem (0 : ℍ[ℝ]) := by
  have hj_ne1 : (Quaternion.unitJ : ℍ[ℝ]) ≠ 1 := fun h ↦ by
    have := congrArg QuaternionAlgebra.re h; simp at this
  have hj_nem1 : (Quaternion.unitJ : ℍ[ℝ]) ≠ -1 := fun h ↦ by
    have := congrArg QuaternionAlgebra.re h; simp at this
  refine ⟨fun hS ↦ ?_, fun h ↦ h ▸ isImprimitivitySystem_imprimitiveReflGroup_orthSystem_zero L H⟩
  obtain ⟨q, _, rfl⟩ := doublecountinprop_quat.1 S (isOrthogonalSystem_of_isIrreducible_unitary_quat
    (isUnitarySubgroup_imprimitiveReflGroup L H)
    (isIrreducible_imprimitiveReflGroup_of_mem h1 hjL hj_ne1 hj_nem1) hS)
  by_cases hq : q = 0
  · subst hq; rfl
  · exact False.elim (no_additional_orthSystem_of_diag_ne_pm_one hjH hj_ne1 hj_nem1 hq hS)

/-- **Theorem `G(n,a,b,r)sys` (part 2)**: $G(\mathcal{D}_n, \mathcal{D}_n, \mathcal{D}_n)$ has no
additional systems of imprimitivity beyond `orthSystem 0`. -/
theorem quatDicyclicFullGroup_systems_iff {n : ℕ}
    (S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ]))) :
    IsImprimitivitySystem (quatDicyclicFullGroup n) S ↔ S = orthSystem (0 : ℍ[ℝ]) :=
  no_additional_systems_of_unitJ_mem_H (by simp) (by simp) (by simp) S

/-- **Theorem `G(n,a,b,r)sys` (part 3)**: $G(\mathcal{D}_n, \mathcal{D}_n, \mathcal{D}_{n/2})$
has no additional systems of imprimitivity beyond `orthSystem 0`. -/
theorem quatDicyclicHalfGroup_systems_iff {n : ℕ}
    (S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ]))) :
    IsImprimitivitySystem (quatDicyclicHalfGroup n) S ↔ S = orthSystem (0 : ℍ[ℝ]) :=
  no_additional_systems_of_unitJ_mem_H (by simp) (by simp) (by simp) S

end Classification

/-! ### 2. Example `G(n,1,n,1)iscomplex` -/

section ExampleGn1n1

private lemma conjTranspose_dicyclicComplexMat :
    ((Real.sqrt 2)⁻¹ • mat2 (1 : ℍ[ℝ]) Quaternion.unitJ Quaternion.unitJ 1)ᴴ =
      (Real.sqrt 2)⁻¹ • mat2 1 (-(Quaternion.unitJ : ℍ[ℝ])) (-(Quaternion.unitJ : ℍ[ℝ])) 1 := by
  rw [mat2_smul, mat2_conjTranspose, mat2_smul]
  refine mat2_ext ?_ ?_ ?_ ?_ <;> (ext <;> simp)

/-- Unitary change-of-basis matrix
$U = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 & j \\ j & 1 \end{pmatrix} \in \mathrm{GL}_2(\mathbb{H})$
from Example `G(n,1,n,1)iscomplex`. -/
noncomputable def dicyclicComplexConjUnit : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ :=
  unitOfUnitary ((Real.sqrt 2)⁻¹ • mat2 1 (Quaternion.unitJ : ℍ[ℝ]) (Quaternion.unitJ : ℍ[ℝ]) 1)
    (by
      have hsq : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
      rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, conjTranspose_dicyclicComplexMat,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hsq, mat2_mul, mat2_mul, mat2_one]
      refine ⟨mat2_ext ?_ ?_ ?_ ?_, mat2_ext ?_ ?_ ?_ ?_⟩ <;> (ext <;> simp) <;> norm_num)

private lemma dicyclicComplexConjUnit_conj_eq (g : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ) :
    (dicyclicComplexConjUnit⁻¹ * g * dicyclicComplexConjUnit).1 =
      (2 : ℝ)⁻¹ •
        (mat2 1 (-(Quaternion.unitJ : ℍ[ℝ])) (-(Quaternion.unitJ : ℍ[ℝ])) 1 * g.1 *
          mat2 1 (Quaternion.unitJ : ℍ[ℝ]) (Quaternion.unitJ : ℍ[ℝ]) 1) := by
  have hsq : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  rw [dicyclicComplexConjUnit, Units.val_mul, Units.val_mul, val_inv_unitOfUnitary,
    val_unitOfUnitary, conjTranspose_dicyclicComplexMat, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, hsq]

/-- $U^{-1} M_1 U = M_1$. -/
theorem dicyclicComplexConjUnit_conj_swapRefl_one :
    dicyclicComplexConjUnit⁻¹ * swapRefl 1 * dicyclicComplexConjUnit = swapRefl 1 := by
  apply Units.ext
  rw [dicyclicComplexConjUnit_conj_eq (swapRefl 1), val_swapRefl]
  refine mat2_ext ?_ ?_ ?_ ?_ <;> (ext <;> simp) <;> norm_num

/-- $U^{-1} M_{\omega^k} U = M_{\omega^k}$ for every power $\omega^k$. -/
theorem dicyclicComplexConjUnit_conj_swapRefl_gen (n k : ℕ) :
    dicyclicComplexConjUnit⁻¹ * swapRefl (dicyclicGen n ^ k) * dicyclicComplexConjUnit =
      swapRefl (dicyclicGen n ^ k) := by
  apply Units.ext
  rw [dicyclicComplexConjUnit_conj_eq (swapRefl (dicyclicGen n ^ k)), val_swapRefl,
    coe_dicyclicGen_pow]
  refine mat2_ext ?_ ?_ ?_ ?_ <;> (ext <;> simp <;> linarith)

/-- $U^{-1} M_j U = D_{-1}$. -/
theorem dicyclicComplexConjUnit_conj_swapRefl_unitJ :
    dicyclicComplexConjUnit⁻¹ * swapRefl Quaternion.unitJ * dicyclicComplexConjUnit =
      diagRefl (-1) := by
  apply Units.ext
  rw [dicyclicComplexConjUnit_conj_eq (swapRefl Quaternion.unitJ), val_swapRefl, val_diagRefl]
  refine mat2_ext ?_ ?_ ?_ ?_ <;> (ext <;> simp [Unitary.coe_neg]) <;> norm_num

/-- $U^{-1} D_{-1} U = M_{-j}$ (line 1918). -/
theorem dicyclicComplexConjUnit_conj_diagRefl_neg_one :
    dicyclicComplexConjUnit⁻¹ * diagRefl (-1) * dicyclicComplexConjUnit =
      swapRefl (-Quaternion.unitJ) := by
  apply Units.ext
  rw [dicyclicComplexConjUnit_conj_eq (diagRefl (-1)), val_diagRefl, val_swapRefl]
  refine mat2_ext ?_ ?_ ?_ ?_ <;> (ext <;> simp [Unitary.coe_neg]) <;> norm_num

/-- $U^{-1} M_k U = M_k$ (line 1919). -/
theorem dicyclicComplexConjUnit_conj_swapRefl_unitK :
    dicyclicComplexConjUnit⁻¹ * swapRefl Quaternion.unitK * dicyclicComplexConjUnit =
      swapRefl Quaternion.unitK := by
  apply Units.ext
  rw [dicyclicComplexConjUnit_conj_eq (swapRefl Quaternion.unitK), val_swapRefl]
  refine mat2_ext ?_ ?_ ?_ ?_ <;> (ext <;> simp) <;> norm_num

/-- Helper: $M_1 M_j M_1^{-1} = M_{-j}$. -/
private lemma swapRefl_one_conj_unitJ :
    swapRefl (1 : unitary ℍ[ℝ]) * swapRefl Quaternion.unitJ * (swapRefl 1)⁻¹ =
      swapRefl (-Quaternion.unitJ) := by
  rw [swapRefl_conj_swapRefl]
  congr 1
  ext <;> simp [← Unitary.star_eq_inv, Unitary.coe_neg]

/-- **Generator reduction for $G(n, 1, n, 1)$** (Eq. at line 1897):
$G(n, 1, n, 1) = \mathcal{G}(\{1, \omega, j\}, \emptyset)$ for $n \ge 1$. -/
theorem quatDicyclicGroup_n1n1_eq {n : ℕ} (hn : 1 ≤ n) :
    quatDicyclicGroup n 1 n 1 =
      imprimitiveReflGroup {1, dicyclicGen n, Quaternion.unitJ} ∅ := by
  rw [quatDicyclicGroup_def, pow_one, dicyclicGen_pow_n hn, neg_one_mul, Nat.div_one,
    dicyclicGen_pow_two_mul]
  refine le_antisymm ?_ (imprimitiveReflGroup_mono (by
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> simp) (Set.empty_subset _))
  rw [imprimitiveReflGroup_def, Subgroup.closure_le]
  rintro g (⟨β, hβ, rfl⟩ | ⟨h, hh, rfl⟩)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hβ
    rcases hβ with rfl | rfl | rfl | rfl
    · exact Subgroup.subset_closure (Or.inl ⟨1, by simp, rfl⟩)
    · exact Subgroup.subset_closure (Or.inl ⟨dicyclicGen n, by simp, rfl⟩)
    · exact Subgroup.subset_closure (Or.inl ⟨Quaternion.unitJ, by simp, rfl⟩)
    · rw [← swapRefl_one_conj_unitJ]
      exact mul_mem (mul_mem (Subgroup.subset_closure (Or.inl ⟨1, by simp, rfl⟩))
        (Subgroup.subset_closure (Or.inl ⟨Quaternion.unitJ, by simp, rfl⟩)))
        (inv_mem (Subgroup.subset_closure (Or.inl ⟨1, by simp, rfl⟩)))
  · rw [Set.mem_singleton_iff.mp hh, diagRefl_one]; exact one_mem _

/-- **Example `G(n,1,n,1)iscomplex`**: For every $n \ge 1$,
$G(n, 1, n, 1) \cong_{\mathbb{H}} G(2n, n, 2)$ via conjugation by $U^{-1}$. -/
theorem areConjugate_quatDicyclicGroup_n1n1_complexImprimitiveGroup {n : ℕ} (hn : 1 ≤ n) :
    AreConjugate ℍ[ℝ] (quatDicyclicGroup n 1 n 1) (complexImprimitiveGroup (2 * n) n) := by
  refine ⟨dicyclicComplexConjUnit⁻¹, ?_⟩
  rw [quatDicyclicGroup_n1n1_eq hn, imprimitiveReflGroup_def, MonoidHom.map_closure,
    complexImprimitiveGroup_def, rootOfUnity_two_mul, ← dicyclicGen_def, dicyclicGen_pow_n hn,
    imprimitiveReflGroup_def]
  congr 1
  ext g
  simp only [Set.mem_image, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_empty_iff_false, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  constructor
  · rintro ⟨_, (⟨β, rfl | rfl | rfl, rfl⟩ | ⟨_, hfalse, _⟩), rfl⟩
    · rw [dicyclicComplexConjUnit_conj_swapRefl_one]
      exact Or.inl ⟨1, Or.inl rfl, rfl⟩
    · have h := dicyclicComplexConjUnit_conj_swapRefl_gen n 1
      rw [pow_one] at h; rw [h]
      exact Or.inl ⟨dicyclicGen n, Or.inr rfl, rfl⟩
    · rw [dicyclicComplexConjUnit_conj_swapRefl_unitJ]
      exact Or.inr ⟨-1, rfl, rfl⟩
    · exact False.elim hfalse
  · rintro (⟨β, rfl | rfl, rfl⟩ | ⟨h, rfl, rfl⟩)
    · exact ⟨swapRefl 1, Or.inl ⟨1, Or.inl rfl, rfl⟩, dicyclicComplexConjUnit_conj_swapRefl_one⟩
    · refine ⟨swapRefl (dicyclicGen n), Or.inl ⟨dicyclicGen n, Or.inr (Or.inl rfl), rfl⟩, ?_⟩
      simpa using dicyclicComplexConjUnit_conj_swapRefl_gen n 1
    · exact ⟨swapRefl Quaternion.unitJ, Or.inl ⟨Quaternion.unitJ, Or.inr (Or.inr rfl), rfl⟩,
        dicyclicComplexConjUnit_conj_swapRefl_unitJ⟩

/-- Generator description of $G(n, 1, n, 2)$ (line 1913):
$G(n, 1, n, 2) = \mathcal{G}(\{1, \omega, j\}, \{-1\})$. -/
theorem quatDicyclicGroup_n1n2_eq {n : ℕ} (hn : 1 ≤ n) :
    quatDicyclicGroup n 1 n 2 =
      imprimitiveReflGroup {1, dicyclicGen n, Quaternion.unitJ} {-1} := by
  rw [quatDicyclicGroup_def, pow_one, dicyclicGen_pow_n hn, neg_one_mul,
    Nat.mul_div_cancel_left n (by norm_num), dicyclicGen_pow_n hn]
  refine le_antisymm ?_ (imprimitiveReflGroup_mono (by
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> simp) Set.Subset.rfl)
  rw [imprimitiveReflGroup_def, Subgroup.closure_le]
  rintro g (⟨β, hβ, rfl⟩ | ⟨h, hh, rfl⟩)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hβ
    rcases hβ with rfl | rfl | rfl | rfl
    · exact Subgroup.subset_closure (Or.inl ⟨1, by simp, rfl⟩)
    · exact Subgroup.subset_closure (Or.inl ⟨dicyclicGen n, by simp, rfl⟩)
    · exact Subgroup.subset_closure (Or.inl ⟨Quaternion.unitJ, by simp, rfl⟩)
    · rw [← swapRefl_one_conj_unitJ]
      exact mul_mem (mul_mem (Subgroup.subset_closure (Or.inl ⟨1, by simp, rfl⟩))
        (Subgroup.subset_closure (Or.inl ⟨Quaternion.unitJ, by simp, rfl⟩)))
        (inv_mem (Subgroup.subset_closure (Or.inl ⟨1, by simp, rfl⟩)))
  · exact Subgroup.subset_closure (Or.inr ⟨h, hh, rfl⟩)

private lemma dicyclicGen_pow_half_mul_unitJ {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    dicyclicGen n ^ (n / 2) * Quaternion.unitJ = Quaternion.unitK := by
  obtain ⟨m, rfl⟩ := heven
  have hm_pos : 0 < m := by omega
  have harg : (((m + m) / 2 : ℕ) : ℝ) * (Real.pi / ((m + m : ℕ) : ℝ)) = Real.pi / 2 := by
    rw [show (m + m) / 2 = m by omega]; push_cast
    field_simp [Nat.cast_ne_zero.mpr hm_pos.ne']; ring
  apply Subtype.ext
  rw [coe_dicyclicGen_pow_mul_unitJ, harg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ext <;> simp

/-- Generator description of $G(n, 1, n/2, 2)$ for even $n \ge 2$ (line 1914):
$G(n, 1, n/2, 2) = \mathcal{G}(\{1, \omega, j, k\}, \{-1\})$. -/
theorem quatDicyclicGroup_n1nhalf2_eq {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    quatDicyclicGroup n 1 (n / 2) 2 =
      imprimitiveReflGroup {1, dicyclicGen n, Quaternion.unitJ, Quaternion.unitK} {-1} := by
  rw [quatDicyclicGroup_def, pow_one, dicyclicGen_pow_half_mul_unitJ hn heven,
    Nat.mul_div_cancel_left n (by norm_num), dicyclicGen_pow_n (by omega)]

/-- Generator description of $G(n, 2, n/2, 1)$ for even $n \ge 2$ (line 1915):
$G(n, 2, n/2, 1) = \mathcal{G}(\{1, \omega^2, j, k\}, \emptyset)$. -/
theorem quatDicyclicGroup_n2nhalf1_eq {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    quatDicyclicGroup n 2 (n / 2) 1 =
      imprimitiveReflGroup {1, dicyclicGen n ^ 2, Quaternion.unitJ, Quaternion.unitK} ∅ := by
  rw [quatDicyclicGroup_def, dicyclicGen_pow_half_mul_unitJ hn heven, Nat.div_one,
    dicyclicGen_pow_two_mul]
  refine le_antisymm ?_ (imprimitiveReflGroup_mono Set.Subset.rfl (Set.empty_subset _))
  rw [imprimitiveReflGroup_def, Subgroup.closure_le]
  rintro g (⟨β, hβ, rfl⟩ | ⟨h, hh, rfl⟩)
  · exact Subgroup.subset_closure (Or.inl ⟨β, hβ, rfl⟩)
  · rw [Set.mem_singleton_iff.mp hh, diagRefl_one]; exact one_mem _

end ExampleGn1n1

/-! ### 3. Example `KMUBexample` and Line 2295 Unique-System Examples -/

section ExampleKMUB

/-- **Example `KMUBexample` (generator equality 1)**:
$G(2, 1, 1, 2) = \mathcal{G}(\{1, i, j, k\}, \emptyset)$. -/
theorem quatDicyclicGroup_2112_eq_base :
    quatDicyclicGroup 2 1 1 2 =
      imprimitiveReflGroup
        {1, Quaternion.unitI, Quaternion.unitJ, Quaternion.unitK} ∅ := by
  have hi : dicyclicGen 2 ^ 1 = Quaternion.unitI := by
    rw [pow_one]; ext <;> simp [coe_dicyclicGen, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hk : Quaternion.unitI * Quaternion.unitJ = Quaternion.unitK := by ext <;> simp
  have hd : dicyclicGen 2 ^ (2 * 2 / 2) = -1 := dicyclicGen_pow_n (by norm_num)
  rw [quatDicyclicGroup_def, hi, hk, hd]
  refine le_antisymm ?_ (imprimitiveReflGroup_mono Set.Subset.rfl (Set.empty_subset _))
  rw [imprimitiveReflGroup_def, Subgroup.closure_le]
  rintro g (⟨β, hβ, rfl⟩ | ⟨h, hh, rfl⟩)
  · exact Subgroup.subset_closure (Or.inl ⟨β, hβ, rfl⟩)
  · rw [Set.mem_singleton_iff.mp hh]
    have hprod : swapRefl (1 : unitary ℍ[ℝ]) * swapRefl Quaternion.unitI *
        swapRefl Quaternion.unitJ * swapRefl Quaternion.unitK = diagRefl (-1) := by
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, Units.val_mul, val_swapRefl, val_swapRefl, val_swapRefl,
        val_swapRefl, val_diagRefl, mat2_mul, mat2_mul, mat2_mul]
      refine mat2_ext ?_ ?_ ?_ ?_ <;> (ext <;> simp [Unitary.coe_neg])
    rw [← hprod]
    exact mul_mem (mul_mem (mul_mem
      (Subgroup.subset_closure (Or.inl ⟨1, by simp, rfl⟩))
      (Subgroup.subset_closure (Or.inl ⟨Quaternion.unitI, by simp, rfl⟩)))
      (Subgroup.subset_closure (Or.inl ⟨Quaternion.unitJ, by simp, rfl⟩)))
      (Subgroup.subset_closure (Or.inl ⟨Quaternion.unitK, by simp, rfl⟩))

/-- **Example `KMUBexample` (generator equality 2)**:
$G(2, 1, 1, 2) = \mathcal{G}(\{1, i, j, k\}, \{-1\})$. -/
theorem quatDicyclicGroup_2112_eq_neg_one :
    quatDicyclicGroup 2 1 1 2 =
      imprimitiveReflGroup
        {1, Quaternion.unitI, Quaternion.unitJ, Quaternion.unitK} {-1} := by
  have hi : dicyclicGen 2 ^ 1 = Quaternion.unitI := by
    rw [pow_one]; ext <;> simp [coe_dicyclicGen, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hk : Quaternion.unitI * Quaternion.unitJ = Quaternion.unitK := by ext <;> simp
  have hd : dicyclicGen 2 ^ (2 * 2 / 2) = -1 := dicyclicGen_pow_n (by norm_num)
  rw [quatDicyclicGroup_def, hi, hk, hd]

/-- **Example `KMUBexample` (5 systems)**: $G(2, 1, 1, 2)$ has as systems of imprimitivity
precisely the five mutually unbiased orthogonal systems $(1, 0), (1, 1), (1, i), (1, j), (1, k)$.
-/
theorem quatDicyclicGroup_2112_systems (S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ]))) :
    IsImprimitivitySystem (quatDicyclicGroup 2 1 1 2) S ↔
      S ∈ ({orthSystem (0 : ℍ[ℝ]), orthSystem (1 : ℍ[ℝ]),
        orthSystem (Quaternion.unitI : ℍ[ℝ]), orthSystem (Quaternion.unitJ : ℍ[ℝ]),
        orthSystem (Quaternion.unitK : ℍ[ℝ])} :
          Set (Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ])))) := by
  have hmem : (1, 1, 2) ∈ lambdaIndexSet 2 := by
    rw [mem_lambdaIndexSet_iff, mem_omegaIndexSet_iff]
    exact ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
      Or.inl (by norm_num)⟩
  rw [quatDicyclicGroup_systems_iff (by norm_num) hmem S]
  have hidx1 : (1 = 1 ∧ 1 = 2 ∧ 2 = 1) ∨ (Odd 2 ∧ 1 = 1 ∧ 1 = 2 ∧ 2 = 2) ∨
      (Even 2 ∧ 1 = 1 ∧ 1 = 2 / 2 ∧ 2 = 2) ∨ (Even 2 ∧ Odd (2 / 2) ∧ 1 = 2 ∧ 1 = 2 / 2 ∧ 2 = 1) :=
    Or.inr (Or.inr (Or.inl ⟨⟨1, rfl⟩, rfl, rfl, rfl⟩))
  have hidx2 : (2 = 2 ∧ 1 = 1 ∧ 1 = 2 ∧ 2 = 1) ∨ (2 = 2 ∧ 1 = 1 ∧ 1 = 1 ∧ 2 = 2) :=
    Or.inr ⟨rfl, rfl, rfl, rfl⟩
  have hidx3 : ¬ (1 = 1 ∧ 1 = 2 ∧ 2 = 1) := by omega
  constructor
  · rintro (rfl | ⟨hjk, _⟩ | ⟨h1i, _⟩ | ⟨_, h3⟩)
    · simp
    · rcases hjk with rfl | rfl <;> simp
    · rcases h1i with rfl | rfl <;> simp
    · exact absurd h3 hidx3
  · intro hS
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hS
    rcases hS with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl ⟨Or.inl rfl, hidx2⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨Or.inr rfl, hidx2⟩))
    · exact Or.inr (Or.inl ⟨Or.inl rfl, hidx1⟩)
    · exact Or.inr (Or.inl ⟨Or.inr rfl, hidx1⟩)

/-- **Example `KMUBexample` (cardinality 5)**: $G(2, 1, 1, 2)$ has **exactly $5$** distinct systems
of imprimitivity. -/
theorem natCard_quatDicyclicGroup_2112_systems :
    Nat.card {S | IsImprimitivitySystem (quatDicyclicGroup 2 1 1 2) S} = 5 := by
  classical
  let F : Finset (Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ]))) :=
    {orthSystem (0 : ℍ[ℝ]), orthSystem (1 : ℍ[ℝ]), orthSystem (Quaternion.unitI : ℍ[ℝ]),
      orthSystem (Quaternion.unitJ : ℍ[ℝ]), orthSystem (Quaternion.unitK : ℍ[ℝ])}
  have hEq : {S | IsImprimitivitySystem (quatDicyclicGroup 2 1 1 2) S} = (F : Set _) := by
    ext S; simp [F, quatDicyclicGroup_2112_systems]
  rw [hEq, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hne (a b : ℍ[ℝ]) (h1 : a ≠ b) (h2 : star a * b ≠ -1) : orthSystem a ≠ orthSystem b := by
    rw [ne_eq, orthSystem_eq_iff_quat]; push Not; exact ⟨h1.symm, h2⟩
  have hre (a b : ℍ[ℝ]) (h : a.re ≠ b.re) : a ≠ b := fun e ↦ h (congrArg QuaternionAlgebra.re e)
  have himI (a b : ℍ[ℝ]) (h : a.imI ≠ b.imI) : a ≠ b := fun e ↦ h (congrArg QuaternionAlgebra.imI e)
  have himJ (a b : ℍ[ℝ]) (h : a.imJ ≠ b.imJ) : a ≠ b := fun e ↦ h (congrArg QuaternionAlgebra.imJ e)
  have himK (a b : ℍ[ℝ]) (h : a.imK ≠ b.imK) : a ≠ b := fun e ↦ h (congrArg QuaternionAlgebra.imK e)
  dsimp only [F]
  rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact fun h ↦ h.elim (hne _ _ (hre _ _ (by simp)) (by simp)) (fun h ↦ h.elim
        (hne _ _ (himI _ _ (by simp)) (by simp)) (fun h ↦ h.elim
          (hne _ _ (himJ _ _ (by simp)) (by simp)) (hne _ _ (himK _ _ (by simp)) (by simp))))),
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact fun h ↦ h.elim (hne _ _ (hre _ _ (by simp)) (hre _ _ (by simp))) (fun h ↦ h.elim
        (hne _ _ (hre _ _ (by simp)) (hre _ _ (by simp)))
        (hne _ _ (hre _ _ (by simp)) (hre _ _ (by simp))))),
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact fun h ↦ h.elim (hne _ _ (himI _ _ (by simp)) (hre _ _ (by simp)))
        (hne _ _ (himI _ _ (by simp)) (hre _ _ (by simp)))),
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_singleton]
      exact hne _ _ (himJ _ _ (by simp)) (hre _ _ (by simp))),
    Finset.card_singleton]

/-- **Example `KMUBexample` ($G(4, 1, 2, 2)$)**: $G(4, 1, 2, 2)$ has precisely the three systems of
imprimitivity $(1, 0), (1, j), (1, k)$. -/
theorem quatDicyclicGroup_4122_systems (S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ]))) :
    IsImprimitivitySystem (quatDicyclicGroup 4 1 2 2) S ↔
      S ∈ ({orthSystem (0 : ℍ[ℝ]), orthSystem (Quaternion.unitJ : ℍ[ℝ]),
        orthSystem (Quaternion.unitK : ℍ[ℝ])} :
          Set (Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ])))) := by
  have hmem : (1, 2, 2) ∈ lambdaIndexSet 4 := by
    rw [mem_lambdaIndexSet_iff, mem_omegaIndexSet_iff]; exact ⟨by norm_num, Or.inl (by norm_num)⟩
  rw [quatDicyclicGroup_systems_iff (by norm_num) hmem S]
  have hidx1 : (1 = 1 ∧ 2 = 4 ∧ 2 = 1) ∨ (Odd 4 ∧ 1 = 1 ∧ 2 = 4 ∧ 2 = 2) ∨
      (Even 4 ∧ 1 = 1 ∧ 2 = 4 / 2 ∧ 2 = 2) ∨ (Even 4 ∧ Odd (4 / 2) ∧ 1 = 2 ∧ 2 = 4 / 2 ∧ 2 = 1) :=
    Or.inr (Or.inr (Or.inl ⟨⟨2, rfl⟩, rfl, rfl, rfl⟩))
  refine ⟨?_, fun hS ↦ ?_⟩
  · rintro (rfl | ⟨rfl | rfl, _⟩ | ⟨_, h2⟩ | ⟨_, h3⟩)
    · simp
    · simp
    · simp
    · omega
    · omega
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hS
    rcases hS with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨Or.inl rfl, hidx1⟩)
    · exact Or.inr (Or.inl ⟨Or.inr rfl, hidx1⟩)

/-- **Example `KMUBexample` (cardinality 3)**: $G(4, 1, 2, 2)$ has **exactly $3$** distinct systems
of imprimitivity. -/
theorem natCard_quatDicyclicGroup_4122_systems :
    Nat.card {S | IsImprimitivitySystem (quatDicyclicGroup 4 1 2 2) S} = 3 := by
  classical
  let F : Finset (Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ]))) :=
    {orthSystem (0 : ℍ[ℝ]), orthSystem (Quaternion.unitJ : ℍ[ℝ]),
      orthSystem (Quaternion.unitK : ℍ[ℝ])}
  have hEq : {S | IsImprimitivitySystem (quatDicyclicGroup 4 1 2 2) S} = (F : Set _) := by
    ext S; simp [F, quatDicyclicGroup_4122_systems]
  rw [hEq, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hne (a b : ℍ[ℝ]) (h1 : a ≠ b) (h2 : star a * b ≠ -1) : orthSystem a ≠ orthSystem b := by
    rw [ne_eq, orthSystem_eq_iff_quat]; push Not; exact ⟨h1.symm, h2⟩
  dsimp only [F]
  rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact fun h ↦ h.elim
        (hne _ _ (fun e ↦ by have := congrArg QuaternionAlgebra.imJ e; simp at this) (by simp))
        (hne _ _ (fun e ↦ by have := congrArg QuaternionAlgebra.imK e; simp at this) (by simp))),
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_singleton]
      exact hne _ _ (fun e ↦ by have := congrArg QuaternionAlgebra.imJ e; simp at this)
        (fun e ↦ by have := congrArg QuaternionAlgebra.re e; simp at this)),
    Finset.card_singleton]

/-- **Unique-system example $G(12, 3, 4, 1)$** (Section 6, line 2295): $G(12, 3, 4, 1)$ has
uniquely `orthSystem 0` as its system of imprimitivity. -/
theorem quatDicyclicGroup_12_3_4_1_systems_iff
    (S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ]))) :
    IsImprimitivitySystem (quatDicyclicGroup 12 3 4 1) S ↔ S = orthSystem (0 : ℍ[ℝ]) := by
  have hmem : (3, 4, 1) ∈ lambdaIndexSet 12 := by
    rw [mem_lambdaIndexSet_iff, mem_omegaIndexSet_iff]; exact ⟨by norm_num, Or.inl (by norm_num)⟩
  rw [quatDicyclicGroup_systems_iff (by norm_num) hmem S]
  exact ⟨by rintro (h | ⟨_, c⟩ | ⟨_, c⟩ | ⟨_, c⟩) <;> first | exact h | omega, Or.inl⟩

/-- **Unique-system example $G(12, 2, 3, 2)$** (Section 6, line 2295): $G(12, 2, 3, 2)$ has
uniquely `orthSystem 0` as its system of imprimitivity. -/
theorem quatDicyclicGroup_12_2_3_2_systems_iff
    (S : Set (Submodule ℍ[ℝ]ᵐᵒᵖ (Fin 2 → ℍ[ℝ]))) :
    IsImprimitivitySystem (quatDicyclicGroup 12 2 3 2) S ↔ S = orthSystem (0 : ℍ[ℝ]) := by
  have hmem : (2, 3, 2) ∈ lambdaIndexSet 12 := by
    rw [mem_lambdaIndexSet_iff, mem_omegaIndexSet_iff]; exact ⟨by norm_num, Or.inl (by norm_num)⟩
  rw [quatDicyclicGroup_systems_iff (by norm_num) hmem S]
  exact ⟨by rintro (h | ⟨_, c⟩ | ⟨_, c⟩ | ⟨_, c⟩) <;> first | exact h | omega, Or.inl⟩

end ExampleKMUB

/-! ### 4. Final Example: Inclusion Chain $G(2n/a, 2n/a, 2) \le G(2n/a, 2n/(ar), 2) \le G(n,a,b,r)$
-/

section FinalExample

/-- **Final Example** (Section 6, lines 2405–2409): For every $n \ge 1$ and
$[n, a, b, r] \in \Lambda_n$,
$G(2n/a, 2n/a, 2) \le G(2n/a, 2n/(ar), 2) \le G(n, a, b, r)$. -/
theorem complexImprimitiveGroup_le_quatDicyclicGroup_chain {n a b r : ℕ} (hn : 1 ≤ n)
    (hmem : (a, b, r) ∈ lambdaIndexSet n) :
    complexImprimitiveGroup (2 * n / a) (2 * n / a) ≤
      complexImprimitiveGroup (2 * n / a) (2 * n / (a * r)) ∧
    complexImprimitiveGroup (2 * n / a) (2 * n / (a * r)) ≤
      quatDicyclicGroup n a b r := by
  obtain ⟨hab, hr_cases⟩ := mem_lambdaIndexSet_iff.mp hmem
  obtain ⟨ha1, hle, _, ha_dvd, hb_dvd, hcop⟩ := mem_omegaIndexSet_iff.mp hab
  have ha_2n : a ∣ 2 * n := dvd_mul_of_dvd_right ha_dvd 2
  have har_2n : a * r ∣ 2 * n := by
    obtain ⟨k, hk⟩ := hcop.mul_dvd_of_dvd_of_dvd ha_dvd hb_dvd
    have hab_pos : 0 < a * b := Nat.mul_pos ha1 (ha1.trans hle)
    rcases hr_cases with rfl | ⟨_, rfl⟩
    · rw [hk, Nat.mul_div_cancel_left k hab_pos]; exact ⟨2 * b, by ring⟩
    · rw [show 2 * n = (a * b) * (2 * k) by rw [hk]; ring, Nat.mul_div_cancel_left _ hab_pos]
      exact ⟨b, by ring⟩
  have hroot_eq : rootOfUnity (2 * n / a) = dicyclicGen n ^ a := by
    apply Subtype.ext; rw [coe_rootOfUnity, coe_dicyclicGen_pow]
    have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiv : ((2 * n / a : ℕ) : ℝ) = 2 * (n : ℝ) / (a : ℝ) := by
      have hmR : ((2 * n / a : ℕ) : ℝ) * (a : ℝ) = 2 * (n : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel ha_2n
      field_simp [haR]; linarith
    rw [show 2 * Real.pi / ((2 * n / a : ℕ) : ℝ) = (a : ℝ) * (Real.pi / (n : ℝ)) by
      rw [hdiv]; field_simp [haR, hnR]]
  have hroot_self : rootOfUnity (2 * n / a) ^ (2 * n / a) = 1 := by
    rw [hroot_eq, ← pow_mul, mul_comm a, Nat.div_mul_cancel ha_2n, dicyclicGen_pow_two_mul]
  constructor
  · rw [complexImprimitiveGroup_def, complexImprimitiveGroup_def, hroot_self,
      imprimitiveReflGroup_def, Subgroup.closure_le]
    rintro g (⟨β, hβ, rfl⟩ | ⟨h, hh, rfl⟩)
    · exact Subgroup.subset_closure (Or.inl ⟨β, hβ, rfl⟩)
    · rw [Set.mem_singleton_iff.mp hh, diagRefl_one]; exact one_mem _
  · rw [complexImprimitiveGroup_def, hroot_eq, ← pow_mul, quatDicyclicGroup_def]
    have hexp : a * (2 * n / (a * r)) = 2 * n / r := by
      apply Nat.eq_of_mul_eq_mul_right (dicyclic_r_pos_and_dvd hn hmem).1
      calc a * (2 * n / (a * r)) * r = (2 * n / (a * r)) * (a * r) := by ring
        _ = 2 * n := Nat.div_mul_cancel har_2n
        _ = (2 * n / r) * r := (Nat.div_mul_cancel (dvd_of_mul_left_dvd har_2n)).symm
    rw [hexp]
    exact imprimitiveReflGroup_mono
      (by intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
          rcases hx with rfl | rfl <;> simp) Set.Subset.rfl

/-- **$n = 2$ specialization** (Section 6, line 2421):
$G(4, 4, 2) \le G(4, 2, 2) \le G(2, 1, 1, 2)$. -/
theorem complexImprimitiveGroup_44_le_42_le_G2112 :
    complexImprimitiveGroup 4 4 ≤ complexImprimitiveGroup 4 2 ∧
    complexImprimitiveGroup 4 2 ≤ quatDicyclicGroup 2 1 1 2 := by
  have hmem : (1, 1, 2) ∈ lambdaIndexSet 2 := by
    rw [mem_lambdaIndexSet_iff, mem_omegaIndexSet_iff]; exact ⟨by norm_num, Or.inl (by norm_num)⟩
  simpa using complexImprimitiveGroup_le_quatDicyclicGroup_chain (by norm_num) hmem

end FinalExample

/-! ### 5. Example `TGnabr`: Taylor's Standard Copy and Index Bijection -/

section ExampleTGnabr

/-- **Example `TGnabr` (equality case $\kappa \le \nu$, line 1882)**: When $\kappa \le \nu$,
Taylor's standard copy $G(\mathcal{D}_n, \mathcal{C}_r, \psi_c)$ equals $G(n, \kappa, \nu, r)$. -/
theorem taylorDicyclicGroup_eq_quatDicyclicGroup {n r c : ℕ} (hc1 : 1 ≤ c)
    (hcop_nk : Nat.Coprime (taylorNu n r c) (taylorKappa n r c)) :
    taylorDicyclicGroup n r c =
      quatDicyclicGroup n (taylorKappa n r c) (taylorNu n r c) r :=
  taylorDicyclicGroup_eq_imprimitiveReflGroup hc1 hcop_nk

/-- **Example `TGnabr` (conjugate case $\kappa > \nu$, lines 1884–1888)**: Conjugating
$G(\mathcal{D}_n, \mathcal{C}_r, \psi_c)$ by $U = \mathrm{diag}(1, j)$ sends
$\mathrm{diag}(\omega, \omega^c)$ to $\mathrm{diag}(\omega, \omega^{-c})$ and maps
$G(\mathcal{D}_n, \mathcal{C}_r, \psi_c)$ onto both $G(n, \nu, \kappa, r)$ and
$\langle M_1, M_j, D_{\omega^{2n/r}}, \mathrm{diag}(\omega, \omega^{-c}) \rangle$. -/
theorem diagReflRight_unitJ_conj_taylorDicyclicGroup {n r c : ℕ} (hc1 : 1 ≤ c)
    (hcop_nk : Nat.Coprime (taylorNu n r c) (taylorKappa n r c)) :
    let U := diagReflRight Quaternion.unitJ
    U * taylorDiagGen n c * U⁻¹ = taylorDiagInvGen n c ∧
    (taylorDicyclicGroup n r c).map (MulAut.conj U).toMonoidHom =
      Subgroup.closure {swapRefl 1, swapRefl Quaternion.unitJ,
        diagRefl (dicyclicGen n ^ (2 * n / r)), taylorDiagInvGen n c} ∧
    (taylorDicyclicGroup n r c).map (MulAut.conj U).toMonoidHom =
      quatDicyclicGroup n (taylorNu n r c) (taylorKappa n r c) r := by
  intro U
  let negI := diagRefl (-1) * (swapRefl 1 * diagRefl (-1) * swapRefl 1)
  have hU_diag : U * taylorDiagGen n c * U⁻¹ = taylorDiagInvGen n c := by
    dsimp only [U]
    rw [taylorDiagGen_def, taylorDiagInvGen_def, ← mul_assoc (diagReflRight Quaternion.unitJ),
      ← diagRefl_comm_diagReflRight (dicyclicGen n) Quaternion.unitJ,
      mul_assoc (diagRefl (dicyclicGen n)), mul_assoc (diagRefl (dicyclicGen n)),
      diagReflRight_inv, ← diagReflRight_mul, ← diagReflRight_mul,
      show Quaternion.unitJ * dicyclicGen n ^ c * (Quaternion.unitJ)⁻¹ = (dicyclicGen n ^ c)⁻¹ by
        rw [unitJ_mul_dicyclicGen_pow, mul_assoc, mul_inv_cancel, mul_one]]
  have hU_M1 : U * swapRefl 1 * U⁻¹ = swapRefl (-Quaternion.unitJ) := by
    have h := refSys_equiv_right Quaternion.unitJ (-Quaternion.unitJ)
    rwa [show (-Quaternion.unitJ : unitary ℍ[ℝ]) * Quaternion.unitJ = 1 by
      apply Subtype.ext; ext <;> simp [Unitary.coe_neg]] at h
  have hU_Mj : U * swapRefl Quaternion.unitJ * U⁻¹ = swapRefl 1 := by
    simpa using refSys_equiv_right Quaternion.unitJ 1
  have hU_D (u : unitary ℍ[ℝ]) : U * diagRefl u * U⁻¹ = diagRefl u := by
    dsimp only [U]; rw [← diagRefl_comm_diagReflRight, mul_inv_cancel_right]
  have hcomm_neg (b : unitary ℍ[ℝ]) : swapRefl (-b) = swapRefl b * negI := by
    dsimp only [negI]; rw [swapRefl_one_conj_diagRefl]; apply Units.ext
    simp [val_swapRefl, val_diagRefl, val_diagReflRight, mat2_mul, Unitary.coe_neg]
  have hsq_pos : (swapRefl 1 * swapRefl Quaternion.unitJ) ^ 2 = negI := by
    dsimp only [negI]; rw [sq, swapRefl_one_conj_diagRefl]; apply Units.ext
    refine mat2_ext ?_ ?_ ?_ ?_ <;>
      (simp only [Units.val_mul, val_swapRefl, val_diagRefl, val_diagReflRight,
        OneMemClass.coe_one, Unitary.coe_neg, star_one, Quaternion.coe_unitJ,
        mat2_mul, mat2_00, mat2_01, mat2_10, mat2_11]
       ext <;> simp)
  have hsq_neg : (swapRefl 1 * swapRefl (-Quaternion.unitJ)) ^ 2 = negI := by
    dsimp only [negI]; rw [sq, swapRefl_one_conj_diagRefl]; apply Units.ext
    refine mat2_ext ?_ ?_ ?_ ?_ <;>
      (simp only [Units.val_mul, val_swapRefl, val_diagRefl, val_diagReflRight,
        OneMemClass.coe_one, Unitary.coe_neg, star_one, Quaternion.coe_unitJ,
        mat2_mul, mat2_00, mat2_01, mat2_10, mat2_11]
       ext <;> simp)
  refine ⟨hU_diag, ?_, ?_⟩
  · rw [taylorDicyclicGroup_def, MonoidHom.map_closure]
    have himg : ((MulAut.conj U).toMonoidHom '' {swapRefl 1, swapRefl Quaternion.unitJ,
        diagRefl (dicyclicGen n ^ (2 * n / r)), taylorDiagGen n c}) =
        {swapRefl (-Quaternion.unitJ), swapRefl 1,
          diagRefl (dicyclicGen n ^ (2 * n / r)), taylorDiagInvGen n c} := by
      ext x; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff,
        MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      constructor
      · rintro ⟨_, rfl | rfl | rfl | rfl, rfl⟩
        · exact Or.inl hU_M1
        · exact Or.inr (Or.inl hU_Mj)
        · exact Or.inr (Or.inr (Or.inl (hU_D _)))
        · exact Or.inr (Or.inr (Or.inr hU_diag))
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨swapRefl 1, Or.inl rfl, hU_M1⟩
        · exact ⟨swapRefl Quaternion.unitJ, Or.inr (Or.inl rfl), hU_Mj⟩
        · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), hU_D _⟩
        · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), hU_diag⟩
    rw [himg]; refine le_antisymm ?_ ?_ <;> rw [Subgroup.closure_le]
    · rintro g (rfl | rfl | rfl | rfl)
      · rw [hcomm_neg]
        exact mul_mem (Subgroup.subset_closure (by simp))
          (hsq_pos ▸ pow_mem (mul_mem (Subgroup.subset_closure (by simp))
            (Subgroup.subset_closure (by simp))) 2)
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (Or.inr (Or.inr (Or.inl rfl)))
      · exact Subgroup.subset_closure (by simp)
    · rintro g (rfl | rfl | rfl | rfl)
      · exact Subgroup.subset_closure (by simp)
      · have h := hcomm_neg (-Quaternion.unitJ); rw [neg_neg] at h; rw [h]
        exact mul_mem (Subgroup.subset_closure (by simp))
          (hsq_neg ▸ pow_mem (mul_mem (Subgroup.subset_closure (by simp))
            (Subgroup.subset_closure (by simp))) 2)
      · exact Subgroup.subset_closure (Or.inr (Or.inr (Or.inl rfl)))
      · exact Subgroup.subset_closure (by simp)
  · let ν := taylorNu n r c; let κ := taylorKappa n r c; let q := 2 * n / r
    rw [taylorDicyclicGroup_eq_imprimitiveReflGroup hc1 hcop_nk, imprimitiveReflGroup_def,
      MonoidHom.map_closure, quatDicyclicGroup_def, imprimitiveReflGroup_def]
    have hU_Mκ : U * swapRefl (dicyclicGen n ^ κ) * U⁻¹ =
        swapRefl (-(dicyclicGen n ^ κ * Quaternion.unitJ)) := by
      have h := refSys_equiv_right Quaternion.unitJ (-(dicyclicGen n ^ κ * Quaternion.unitJ))
      rwa [show -(dicyclicGen n ^ κ * Quaternion.unitJ) * Quaternion.unitJ = dicyclicGen n ^ κ by
        rw [neg_mul, mul_assoc, show Quaternion.unitJ * Quaternion.unitJ = -1 by
          apply Subtype.ext; ext <;> simp [Unitary.coe_neg], mul_neg, mul_one, neg_neg]] at h
    have hU_Mν : U * swapRefl (dicyclicGen n ^ ν * Quaternion.unitJ) * U⁻¹ =
        swapRefl (dicyclicGen n ^ ν) := refSys_equiv_right Quaternion.unitJ (dicyclicGen n ^ ν)
    refine le_antisymm ?_ ?_ <;> rw [Subgroup.closure_le]
    · rintro g ⟨y, (⟨β, hβ, rfl⟩ | ⟨h, hh, rfl⟩), rfl⟩
      · have hnegI_G : negI ∈ Subgroup.closure (swapRefl ''
            {1, dicyclicGen n ^ ν, Quaternion.unitJ, dicyclicGen n ^ κ * Quaternion.unitJ} ∪
            diagRefl '' {dicyclicGen n ^ q}) :=
          hsq_pos ▸ pow_mem (mul_mem (Subgroup.subset_closure (Or.inl ⟨1, by simp, rfl⟩))
            (Subgroup.subset_closure (Or.inl ⟨_, by simp, rfl⟩))) 2
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hβ
        rcases hβ with rfl | rfl | rfl | rfl
        · rw [hU_M1, hcomm_neg]
          exact mul_mem (Subgroup.subset_closure (Or.inl ⟨_, by simp, rfl⟩)) hnegI_G
        · rw [hU_Mκ, hcomm_neg]
          exact mul_mem (Subgroup.subset_closure (Or.inl ⟨_, by simp [κ], rfl⟩)) hnegI_G
        · rw [hU_Mj]; exact Subgroup.subset_closure (Or.inl ⟨1, by simp, rfl⟩)
        · rw [hU_Mν]; exact Subgroup.subset_closure (Or.inl ⟨_, by simp [ν], rfl⟩)
      · simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        rw [Set.mem_singleton_iff.mp hh, hU_D]
        exact Subgroup.subset_closure (Or.inr ⟨_, by simp, rfl⟩)
    · let M := Subgroup.closure ((MulAut.conj U).toMonoidHom ''
        (swapRefl '' {1, dicyclicGen n ^ κ, Quaternion.unitJ,
          dicyclicGen n ^ ν * Quaternion.unitJ} ∪ diagRefl '' {dicyclicGen n ^ q}))
      have hm1_M : swapRefl 1 ∈ M :=
        Subgroup.subset_closure ⟨swapRefl Quaternion.unitJ, Or.inl ⟨_, by simp, rfl⟩, hU_Mj⟩
      have hmjneg_M : swapRefl (-Quaternion.unitJ) ∈ M :=
        Subgroup.subset_closure ⟨swapRefl 1, Or.inl ⟨1, by simp, rfl⟩, hU_M1⟩
      have hnegI_M : negI ∈ M := hsq_neg ▸ pow_mem (mul_mem hm1_M hmjneg_M) 2
      rintro g (⟨β, hβ, rfl⟩ | ⟨h, hh, rfl⟩)
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hβ
        rcases hβ with rfl | rfl | rfl | rfl
        · exact hm1_M
        · exact Subgroup.subset_closure ⟨_, Or.inl ⟨_, by simp [ν], rfl⟩, hU_Mν⟩
        · have h := hcomm_neg (-Quaternion.unitJ); rw [neg_neg] at h
          rw [h]; exact mul_mem hmjneg_M hnegI_M
        · have h := hcomm_neg (-(dicyclicGen n ^ κ * Quaternion.unitJ)); rw [neg_neg] at h
          rw [h]
          exact mul_mem (Subgroup.subset_closure ⟨_, Or.inl ⟨_, by simp [κ], rfl⟩, hU_Mκ⟩) hnegI_M
      · rw [Set.mem_singleton_iff.mp hh]
        exact Subgroup.subset_closure ⟨_, Or.inr ⟨_, by simp, rfl⟩, hU_D _⟩

private lemma crt_taylor_exists {q ν₀ κ₀ : ℕ} (hq2 : 2 < q) (hν_pos : 0 < ν₀) (hκ_pos : 0 < κ₀)
    (hcop : Nat.Coprime ν₀ κ₀)
    (hq_cases : (Odd q ∧ q = ν₀ * κ₀) ∨ (Even q ∧ q = 2 * (ν₀ * κ₀))) :
    ∃ k : ℕ, 1 ≤ k ∧ k < q ∧ Nat.Coprime k q ∧
      q / Nat.gcd q (k - 1) = ν₀ ∧ q / Nat.gcd q (k + 1) = κ₀ := by
  have hcop_from_dvd {k : ℕ} (hk1 : 1 ≤ k) (hd1 : κ₀ ∣ k - 1) (hd2 : ν₀ ∣ k + 1) :
      Nat.Coprime k (ν₀ * κ₀) := by
    rw [Nat.coprime_mul_iff_right]
    refine ⟨Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp
      ((Nat.dvd_add_right (Nat.gcd_dvd_left k ν₀)).mp
        (dvd_trans (Nat.gcd_dvd_right k ν₀) hd2))),
      Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp ?_)⟩
    have h2 : Nat.gcd k κ₀ ∣ (k - 1) + 1 := by
      rw [Nat.sub_add_cancel hk1]; exact Nat.gcd_dvd_left _ _
    exact (Nat.dvd_add_right (dvd_trans (Nat.gcd_dvd_right k κ₀) hd1)).mp h2
  have hmod_neg1 {m x : ℕ} (hm : 0 < m) (h : x ≡ m - 1 [MOD m]) : m ∣ x + 1 :=
    Nat.modEq_zero_iff_dvd.mp ((Nat.sub_add_cancel hm ▸ h.add_right 1).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_refl m)))
  have hmod_pos1 {m x : ℕ} (hx : 1 ≤ x) (h : x ≡ 1 [MOD m]) : m ∣ x - 1 :=
    Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1
      (by rw [Nat.sub_add_cancel hx, zero_add]; exact h))
  rcases hq_cases with ⟨hq_odd, hq_eq⟩ | ⟨_, hq_eq⟩
  · let cr := Nat.chineseRemainder hcop.symm 1 (ν₀ - 1)
    have hk_lt : cr.val < q := by
      simpa [mul_comm, ← hq_eq] using
        Nat.chineseRemainder_lt_mul hcop.symm 1 (ν₀ - 1) hκ_pos.ne' hν_pos.ne'
    have hk_add_dvd : ν₀ ∣ cr.val + 1 := hmod_neg1 hν_pos cr.prop.2
    have hk1 : 1 ≤ cr.val := by
      rcases Nat.eq_zero_or_pos cr.val with hk0 | hp
      · exfalso
        have hκ1 : κ₀ = 1 := Nat.dvd_one.mp (Nat.modEq_zero_iff_dvd.mp (hk0 ▸ cr.prop.1.symm))
        have hν1 : ν₀ = 1 := Nat.dvd_one.mp (by simpa [hk0] using hk_add_dvd)
        rw [hν1, hκ1] at hq_eq; omega
      · exact hp
    have hk_sub_dvd : κ₀ ∣ cr.val - 1 := hmod_pos1 hk1 cr.prop.1
    have hodd_gcd (d : ℕ) (hd_q : d ∣ q) (hd_2 : d ∣ 2) : d = 1 := by
      obtain ⟨u, hu⟩ := hq_odd.of_dvd_nat hd_q
      have := hu ▸ Nat.le_of_dvd (by norm_num) hd_2; omega
    have hg1 : Nat.gcd q (cr.val - 1) = κ₀ := by
      apply Nat.dvd_antisymm _ (Nat.dvd_gcd ⟨ν₀, by rw [hq_eq, mul_comm]⟩ hk_sub_dvd)
      have hdv : Nat.gcd q (cr.val - 1) ∣ ν₀ * κ₀ := by
        simpa only [← hq_eq] using Nat.gcd_dvd_left q (cr.val - 1)
      refine (Nat.coprime_iff_gcd_eq_one.mpr (hodd_gcd _
        (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) ?_)).dvd_of_dvd_mul_left hdv
      have h2 : Nat.gcd (Nat.gcd q (cr.val - 1)) ν₀ ∣ (cr.val - 1) + 2 := by
        rw [show (cr.val - 1) + 2 = cr.val + 1 by omega]
        exact dvd_trans (Nat.gcd_dvd_right _ _) hk_add_dvd
      exact (Nat.dvd_add_right (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))).mp h2
    have hg2 : Nat.gcd q (cr.val + 1) = ν₀ := by
      apply Nat.dvd_antisymm _ (Nat.dvd_gcd ⟨κ₀, hq_eq⟩ hk_add_dvd)
      have hdv : Nat.gcd q (cr.val + 1) ∣ ν₀ * κ₀ := by
        simpa only [← hq_eq] using Nat.gcd_dvd_left q (cr.val + 1)
      refine (Nat.coprime_iff_gcd_eq_one.mpr (hodd_gcd _
        (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)) ?_)).dvd_of_dvd_mul_right hdv
      have h2 : Nat.gcd (Nat.gcd q (cr.val + 1)) κ₀ ∣ (cr.val - 1) + 2 := by
        rw [show (cr.val - 1) + 2 = cr.val + 1 by omega]
        exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      exact (Nat.dvd_add_right (dvd_trans (Nat.gcd_dvd_right _ _) hk_sub_dvd)).mp h2
    refine ⟨cr.val, hk1, hk_lt, hq_eq ▸ hcop_from_dvd hk1 hk_sub_dvd hk_add_dvd, ?_, ?_⟩
    · rw [hg1, hq_eq, Nat.mul_div_cancel _ hκ_pos]
    · rw [hg2, hq_eq, Nat.mul_div_cancel_left _ hν_pos]
  · have hcop2 : (Odd ν₀ ∧ Nat.Coprime (2 * κ₀) ν₀) ∨ (Odd κ₀ ∧ Nat.Coprime (2 * ν₀) κ₀) := by
      rcases Nat.even_or_odd ν₀ with ⟨u, rfl⟩ | ho
      · rcases Nat.even_or_odd κ₀ with ⟨v, rfl⟩ | ho'
        · exfalso
          have h2 : 2 ∣ Nat.gcd (u + u) (v + v) := Nat.dvd_gcd ⟨u, by ring⟩ ⟨v, by ring⟩
          rw [hcop.gcd_eq_one] at h2; omega
        · exact Or.inr ⟨ho', (Nat.coprime_two_left.mpr ho').mul_left hcop⟩
      · exact Or.inl ⟨ho, (Nat.coprime_two_left.mpr ho).mul_left hcop.symm⟩
    have hex_raw : ∃ k : ℕ, 1 ≤ k ∧ k < q ∧ (2 * κ₀ ∣ k - 1) ∧ (2 * ν₀ ∣ k + 1) := by
      rcases hcop2 with ⟨hν_odd, hcop'⟩ | ⟨hκ_odd, hcop'⟩
      · let cr := Nat.chineseRemainder hcop' 1 (ν₀ - 1)
        have hk_lt : cr.val < q := by
          simpa [show 2 * κ₀ * ν₀ = q by linarith] using
            Nat.chineseRemainder_lt_mul hcop' 1 (ν₀ - 1) (by omega) hν_pos.ne'
        have hk1 : 1 ≤ cr.val := by
          rcases Nat.eq_zero_or_pos cr.val with hk0 | hp
          · exfalso
            have := Nat.le_of_dvd (by norm_num)
              (Nat.modEq_zero_iff_dvd.mp (hk0 ▸ cr.prop.1.symm))
            omega
          · exact hp
        obtain ⟨t, ht⟩ := hmod_pos1 hk1 cr.prop.1
        exact ⟨cr.val, hk1, hk_lt, ⟨t, ht⟩, (Nat.coprime_two_left.mpr hν_odd).mul_dvd_of_dvd_of_dvd
          ⟨κ₀ * t + 1, by rw [mul_assoc] at ht; omega⟩ (hmod_neg1 hν_pos cr.prop.2)⟩
      · let cr := Nat.chineseRemainder hcop' (2 * ν₀ - 1) 1
        have hk_lt : cr.val < q := by
          simpa [show 2 * ν₀ * κ₀ = q by linarith] using
            Nat.chineseRemainder_lt_mul hcop' (2 * ν₀ - 1) 1 (by omega) hκ_pos.ne'
        have hd2 : 2 * ν₀ ∣ cr.val + 1 := hmod_neg1 (by omega) cr.prop.1
        have hk1 : 1 ≤ cr.val := by
          rcases Nat.eq_zero_or_pos cr.val with hk0 | hp
          · exfalso; rw [hk0] at hd2
            have := Nat.le_of_dvd (by norm_num) hd2; omega
          · exact hp
        obtain ⟨s, hs⟩ := hd2
        exact ⟨cr.val, hk1, hk_lt, (Nat.coprime_two_left.mpr hκ_odd).mul_dvd_of_dvd_of_dvd
          ⟨ν₀ * s - 1, by rw [mul_assoc] at hs; omega⟩ (hmod_pos1 hk1 cr.prop.2), ⟨s, hs⟩⟩
    obtain ⟨k, hk1, hk_lt, hd1, hd2⟩ := hex_raw
    have hg_even (m₁ m₂ x y : ℕ) (hm₁ : 0 < m₁) (hqm : q = 2 * m₁ * m₂)
        (hxy : x + 2 = y ∨ y + 2 = x) (hdx : 2 * m₁ ∣ x) (hdy : 2 * m₂ ∣ y) :
        Nat.gcd q x = 2 * m₁ := by
      obtain ⟨u, hu⟩ := Nat.dvd_gcd ⟨m₂, hqm⟩ hdx
      have hu_m₂ : u ∣ m₂ := by
        have h1 : 2 * m₁ * u ∣ 2 * m₁ * m₂ := by rw [← hu, ← hqm]; exact Nat.gcd_dvd_left q x
        exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2 * m₁)).mp h1
      have h2u_x : 2 * u ∣ x := dvd_trans ⟨m₁, by rw [hu]; ring⟩ (Nat.gcd_dvd_right q x)
      have h2u_y : 2 * u ∣ y := dvd_trans (Nat.mul_dvd_mul_left 2 hu_m₂) hdy
      have h2u_2 : 2 * u ∣ 2 := by
        rcases hxy with rfl | rfl
        · exact (Nat.dvd_add_right h2u_x).mp h2u_y
        · exact (Nat.dvd_add_right h2u_y).mp h2u_x
      have hle := Nat.le_of_dvd (by norm_num) h2u_2
      have hpos : 0 < Nat.gcd q x := Nat.gcd_pos_of_pos_left _ (by omega)
      have hu1 : u = 1 := by rcases eq_or_ne u 0 with rfl | _ <;> [simp at hu; skip] <;> omega
      rw [hu, hu1, mul_one]
    have hg1 : Nat.gcd q (k - 1) = 2 * κ₀ :=
      hg_even κ₀ ν₀ (k - 1) (k + 1) hκ_pos (by linarith) (Or.inl (by omega)) hd1 hd2
    have hg2 : Nat.gcd q (k + 1) = 2 * ν₀ :=
      hg_even ν₀ κ₀ (k + 1) (k - 1) hν_pos (by linarith) (Or.inr (by omega)) hd2 hd1
    have hk_odd : Odd k := by obtain ⟨t, ht⟩ := hd1; rw [mul_assoc] at ht; exact ⟨κ₀ * t, by omega⟩
    refine ⟨k, hk1, hk_lt, hq_eq ▸ (Nat.coprime_two_right.mpr hk_odd).mul_right
      (hcop_from_dvd hk1 (dvd_of_mul_left_dvd hd1) (dvd_of_mul_left_dvd hd2)), ?_, ?_⟩
    · rw [hg1, show q = ν₀ * (2 * κ₀) by linarith, Nat.mul_div_cancel _ (by omega)]
    · rw [hg2, show q = κ₀ * (2 * ν₀) by linarith, Nat.mul_div_cancel _ (by omega)]

/-- **Example `TGnabr` (index bijection `[n, a, b, r] ∈ Λ_n ↔ (r, c) ∈ taylorIndexSet n`,
lines 1878–1880)**: Every $[n, a, b, r] \in \Lambda_n$ ($n \ge 1$) arises from a **unique**
$c \in \mathbb{N}$ with $(r, c) \in \mathrm{taylorIndexSet}\ n$ and $\{\nu, \kappa\} = \{a, b\}$. -/
theorem existsUnique_taylorIndexSet_of_mem_lambdaIndexSet {n a b r : ℕ} (hn : 1 ≤ n)
    (hmem : (a, b, r) ∈ lambdaIndexSet n) :
    ∃! c : ℕ, (r, c) ∈ taylorIndexSet n ∧
      min (taylorNu n r c) (taylorKappa n r c) = a ∧
      max (taylorNu n r c) (taylorKappa n r c) = b := by
  obtain ⟨hab, hr_cases⟩ := mem_lambdaIndexSet_iff.mp hmem
  obtain ⟨ha1, hle, _, ha_dvd, hb_dvd, hcop⟩ := mem_omegaIndexSet_iff.mp hab
  obtain ⟨hr1, hr_dvd⟩ := dicyclic_r_pos_and_dvd hn hmem
  have hab_dvd : a * b ∣ n := hcop.mul_dvd_of_dvd_of_dvd ha_dvd hb_dvd
  let q := 2 * n / r
  have hq_mul : q * r = 2 * n := Nat.div_mul_cancel hr_dvd
  have hq_cases : (Odd q ∧ q = a * b) ∨ (Even q ∧ q = 2 * (a * b)) := by
    rcases hr_cases with hr_eq | ⟨hodd_ab, hr_eq⟩
    · have hn_eq : (a * b) * r = n := by rw [hr_eq, mul_comm]; exact Nat.div_mul_cancel hab_dvd
      have hq_eq : q = 2 * (a * b) := Nat.eq_of_mul_eq_mul_right hr1 (by linarith)
      exact Or.inr ⟨⟨a * b, by linarith⟩, hq_eq⟩
    · have h2n_eq : (a * b) * r = 2 * n := by
        rw [hr_eq, mul_comm]; exact Nat.div_mul_cancel (dvd_mul_of_dvd_right hab_dvd 2)
      have hq_eq : q = a * b := Nat.eq_of_mul_eq_mul_right hr1 (hq_mul.trans h2n_eq.symm)
      exact Or.inl ⟨hq_eq ▸ hodd_ab, hq_eq⟩
  have hq_pos : 0 < q := by
    have hab_pos : 0 < a * b := Nat.mul_pos ha1 (ha1.trans hle)
    rcases hq_cases with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hnr_eq : n / r = q / 2 := (div_two_eq_div_of_dvd_two_mul n r).symm
  by_cases hq2 : q ≤ 2
  · have hab1 : a = 1 ∧ b = 1 := by
      have hab_pos : 0 < a * b := Nat.mul_pos ha1 (ha1.trans hle)
      rcases hq_cases with ⟨⟨m, hm⟩, hq_eq⟩ | ⟨_, hq_eq⟩
      · exact mul_eq_one.mp (by omega)
      · exact mul_eq_one.mp (by omega)
    rcases hab1 with ⟨rfl, rfl⟩
    refine ⟨1, ?_, ?_⟩
    · dsimp only
      have hν1 : taylorNu n r 1 = 1 := by
        rw [taylorNu_def]; simp [show 2 * n / r = q by rfl, Nat.div_self hq_pos]
      have hκ1 : taylorKappa n r 1 = 1 := by
        have hg : Nat.gcd q 2 = q := by interval_cases q <;> decide
        rw [taylorKappa_def]; simpa [show 2 * n / r = q by rfl, hg] using Nat.div_self hq_pos
      rw [mem_taylorIndexSet_iff hn, hν1, hκ1]
      exact ⟨⟨hr1, hr_dvd, le_rfl, Or.inl rfl, Nat.coprime_one_left q, Nat.coprime_one_left 1⟩,
        by simp, by simp⟩
    · rintro c' ⟨hc'_mem, _, _⟩
      obtain ⟨_, _, hc'1, hc'_bd, _, _⟩ := (mem_taylorIndexSet_iff hn).mp hc'_mem
      rcases hc'_bd with rfl | hle_nr <;> omega
  · push Not at hq2
    have hq_swap : (Odd q ∧ q = b * a) ∨ (Even q ∧ q = 2 * (b * a)) := by
      rcases hq_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, by rw [h2, mul_comm]⟩
      · exact Or.inr ⟨h1, by rw [h2, mul_comm a b]⟩
    obtain ⟨k, hk1, hk_lt, hcop_kq, hk_ν, hk_κ⟩ :=
      crt_taylor_exists hq2 (ha1.trans hle) ha1 hcop.symm hq_swap
    let c := if k ≤ n / r then k else q - k
    have hc_le_nr : c ≤ n / r := by dsimp only [c]; split_ifs <;> omega
    have hc1 : 1 ≤ c := by dsimp only [c]; split_ifs <;> omega
    have hc_cop : Nat.Coprime c q := by
      dsimp only [c]; split_ifs with h
      · exact hcop_kq
      · refine Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp ?_)
        have hg_q : Nat.gcd (q - k) q ∣ (q - k) + k := by
          rw [Nat.sub_add_cancel hk_lt.le]; exact Nat.gcd_dvd_right _ _
        rw [← hcop_kq.gcd_eq_one]
        exact Nat.dvd_gcd ((Nat.dvd_add_right (Nat.gcd_dvd_left _ _)).mp hg_q)
          (Nat.gcd_dvd_right _ _)
    have hc_vals : (taylorNu n r c = b ∧ taylorKappa n r c = a) ∨
        (taylorNu n r c = a ∧ taylorKappa n r c = b) := by
      dsimp only [c]; split_ifs with h
      · exact Or.inl ⟨hk_ν, hk_κ⟩
      · have hgcd_symm (x y : ℕ) (hxy : x + y = q) : Nat.gcd q x = Nat.gcd q y := by
          rw [← hxy]
          calc Nat.gcd (x + y) x = Nat.gcd y x := by rw [add_comm, Nat.gcd_add_self_left]
            _ = Nat.gcd x y := Nat.gcd_comm y x
            _ = Nat.gcd (x + y) y := (Nat.gcd_add_self_left y x).symm
        exact Or.inr ⟨by
            rw [taylorNu_def]; change q / Nat.gcd q (q - k - 1) = a
            rw [hgcd_symm (q - k - 1) (k + 1) (by omega), hk_κ],
          by
            rw [taylorKappa_def]; change q / Nat.gcd q (q - k + 1) = b
            rw [hgcd_symm (q - k + 1) (k - 1) (by omega), hk_ν]⟩
    have hc_mem : (r, c) ∈ taylorIndexSet n ∧
        min (taylorNu n r c) (taylorKappa n r c) = a ∧
        max (taylorNu n r c) (taylorKappa n r c) = b := by
      rw [mem_taylorIndexSet_iff hn]
      rcases hc_vals with ⟨hν, hκ⟩ | ⟨hν, hκ⟩
      · exact ⟨⟨hr1, hr_dvd, hc1, Or.inr hc_le_nr, hc_cop, by rw [hν, hκ]; exact hcop.symm⟩,
          by rw [hν, hκ, min_comm, min_eq_left hle], by rw [hν, hκ, max_comm, max_eq_right hle]⟩
      · exact ⟨⟨hr1, hr_dvd, hc1, Or.inr hc_le_nr, hc_cop, by rw [hν, hκ]; exact hcop⟩,
          by rw [hν, hκ, min_eq_left hle], by rw [hν, hκ, max_eq_right hle]⟩
    refine ⟨c, hc_mem, fun c' ⟨hc'_mem, hmin', hmax'⟩ ↦ ?_⟩
    obtain ⟨_, _, hc'1, hc'_bd, _, _⟩ := (mem_taylorIndexSet_iff hn).mp hc'_mem
    have hc'_le_nr : c' ≤ n / r := by rcases hc'_bd with rfl | hle' <;> omega
    have hdiv_gcd (x : ℕ) : q / taylorNu n r x ∣ x - 1 ∧ q / taylorKappa n r x ∣ x + 1 :=
      ⟨(Nat.div_div_self (Nat.gcd_dvd_left q (x - 1)) hq_pos.ne') ▸ Nat.gcd_dvd_right q (x - 1),
       (Nat.div_div_self (Nat.gcd_dvd_left q (x + 1)) hq_pos.ne') ▸ Nat.gcd_dvd_right q (x + 1)⟩
    have hcrt_mod {x u v : ℕ} (hx : (r, x) ∈ taylorIndexSet n)
        (h1 : u ≡ v [MOD q / taylorNu n r x]) (h2 : u ≡ v [MOD q / taylorKappa n r x]) :
        u ≡ v [MOD q] := by
      have hcop_x := ((mem_taylorIndexSet_iff hn).mp hx).2.2.2.2.2
      set νx := taylorNu n r x; set κx := taylorKappa n r x
      rcases (taylorIndexSet_to_lambdaIndexSet hn hx).2 with ⟨_, hq_eq⟩ | ⟨_, hq_eq⟩
      · have hq_eq' : q = νx * κx := hq_eq
        have hνp : 0 < νx := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hq_eq'; omega
        have hκp : 0 < κx := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hq_eq'; omega
        rw [show q / νx = κx by rw [hq_eq', Nat.mul_div_cancel_left _ hνp]] at h1
        rw [show q / κx = νx by rw [hq_eq', Nat.mul_div_cancel _ hκp]] at h2
        rw [hq_eq']; exact (Nat.modEq_and_modEq_iff_modEq_mul hcop_x).mp ⟨h2, h1⟩
      · have hq_eq' : q = 2 * (νx * κx) := hq_eq
        have hνp : 0 < νx := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hq_eq'; omega
        have hκp : 0 < κx := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hq_eq'; omega
        have hqν : q / νx = 2 * κx := by
          rw [show q = (2 * κx) * νx by linarith, Nat.mul_div_cancel _ hνp]
        have hqκ : q / κx = 2 * νx := by
          rw [show q = (2 * νx) * κx by linarith, Nat.mul_div_cancel _ hκp]
        rw [hqν] at h1; rw [hqκ] at h2
        rcases Nat.even_or_odd νx with ⟨m, _⟩ | hν_odd
        · have hκ_odd : Odd κx := by
            rcases Nat.even_or_odd κx with ⟨w, _⟩ | ho
            · exfalso
              have h2g : 2 ∣ Nat.gcd νx κx := Nat.dvd_gcd ⟨m, by omega⟩ ⟨w, by omega⟩
              rw [hcop_x.gcd_eq_one] at h2g; omega
            · exact ho
          rw [show q = (2 * νx) * κx by linarith]
          exact (Nat.modEq_and_modEq_iff_modEq_mul
            ((Nat.coprime_two_left.mpr hκ_odd).mul_left hcop_x)).mp
            ⟨h2, h1.of_dvd (dvd_mul_left κx 2)⟩
        · rw [show q = (2 * κx) * νx by linarith]
          exact (Nat.modEq_and_modEq_iff_modEq_mul
            ((Nat.coprime_two_left.mpr hν_odd).mul_left hcop_x.symm)).mp
            ⟨h1, h2.of_dvd (dvd_mul_left νx 2)⟩
    have hsame (hν : taylorNu n r c' = taylorNu n r c)
        (hκ : taylorKappa n r c' = taylorKappa n r c) : c' = c := by
      have ⟨hd1', hd2'⟩ := hdiv_gcd c'; have ⟨hd1, hd2⟩ := hdiv_gcd c
      rw [← hν] at hd1; rw [← hκ] at hd2
      have h1 : c' ≡ c [MOD q / taylorNu n r c'] := by
        have h := (Nat.modEq_zero_iff_dvd.mpr hd1').trans (Nat.modEq_zero_iff_dvd.mpr hd1).symm
        simpa [Nat.sub_add_cancel hc'1, Nat.sub_add_cancel hc1] using h.add_right 1
      have h2 : c' ≡ c [MOD q / taylorKappa n r c'] := Nat.ModEq.add_right_cancel' 1
        ((Nat.modEq_zero_iff_dvd.mpr hd2').trans (Nat.modEq_zero_iff_dvd.mpr hd2).symm)
      simpa [Nat.ModEq, Nat.mod_eq_of_lt (show c' < q by omega),
        Nat.mod_eq_of_lt (show c < q by omega)] using hcrt_mod hc'_mem h1 h2
    have hswap (hν : taylorNu n r c' = taylorKappa n r c)
        (hκ : taylorKappa n r c' = taylorNu n r c) : False := by
      have ⟨hd1', hd2'⟩ := hdiv_gcd c'; have ⟨hd1, hd2⟩ := hdiv_gcd c
      rw [← hν] at hd2; rw [← hκ] at hd1
      have h1 : c' + c ≡ 0 [MOD q / taylorNu n r c'] := Nat.modEq_zero_iff_dvd.mpr (by
        have h := Nat.dvd_add hd1' hd2; rwa [show (c' - 1) + (c + 1) = c' + c by omega] at h)
      have h2 : c' + c ≡ 0 [MOD q / taylorKappa n r c'] := Nat.modEq_zero_iff_dvd.mpr (by
        have h := Nat.dvd_add hd2' hd1; rwa [show (c' + 1) + (c - 1) = c' + c by omega] at h)
      have hsum : q ∣ c' + c := Nat.modEq_zero_iff_dvd.mp (hcrt_mod hc'_mem h1 h2)
      have hsum_eq : c' + c = q := le_antisymm (by omega) (Nat.le_of_dvd (by omega) hsum)
      have hd : c ∣ Nat.gcd c q := Nat.dvd_gcd (dvd_refl c) ⟨2, by omega⟩
      rw [hc_cop.gcd_eq_one] at hd
      have hc_le1 : c ≤ 1 := Nat.le_of_dvd (by norm_num) hd; omega
    have hpair' : (taylorNu n r c' = a ∧ taylorKappa n r c' = b) ∨
        (taylorNu n r c' = b ∧ taylorKappa n r c' = a) := by
      rcases le_total (taylorNu n r c') (taylorKappa n r c') with h | h
      · rw [min_eq_left h] at hmin'; rw [max_eq_right h] at hmax'; exact Or.inl ⟨hmin', hmax'⟩
      · rw [min_eq_right h] at hmin'; rw [max_eq_left h] at hmax'; exact Or.inr ⟨hmax', hmin'⟩
    rcases hc_vals with ⟨hνc, hκc⟩ | ⟨hνc, hκc⟩ <;> rcases hpair' with ⟨hν', hκ'⟩ | ⟨hν', hκ'⟩
    · exact False.elim (hswap (hν'.trans hκc.symm) (hκ'.trans hνc.symm))
    · exact hsame (hν'.trans hνc.symm) (hκ'.trans hκc.symm)
    · exact hsame (hν'.trans hνc.symm) (hκ'.trans hκc.symm)
    · exact False.elim (hswap (hν'.trans hκc.symm) (hκ'.trans hνc.symm))

/-- **Example `TGnabr` (cardinality bijection, line 1878)**: For every $n \ge 1$, the map
$(r, c) \mapsto (\min(\nu, \kappa), \max(\nu, \kappa), r)$ is a bijection from
`taylorIndexSet n` onto `lambdaIndexSet n`, so both index sets have equal cardinality. -/
theorem card_taylorIndexSet_eq_card_lambdaIndexSet {n : ℕ} (hn : 1 ≤ n) :
    (taylorIndexSet n).card = (lambdaIndexSet n).card := by
  refine Finset.card_bij
    (fun p _ ↦ (min (taylorNu n p.1 p.2) (taylorKappa n p.1 p.2),
      max (taylorNu n p.1 p.2) (taylorKappa n p.1 p.2), p.1))
    (fun p hp ↦ (taylorIndexSet_to_lambdaIndexSet hn hp).1) ?_ ?_
  · rintro ⟨r₁, c₁⟩ h₁ ⟨r₂, c₂⟩ h₂ heq
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨hmin, hmax, rfl⟩
    obtain ⟨c₀, _, huniq⟩ := existsUnique_taylorIndexSet_of_mem_lambdaIndexSet hn
      (taylorIndexSet_to_lambdaIndexSet hn h₁).1
    exact Prod.ext rfl ((huniq c₁ ⟨h₁, rfl, rfl⟩).trans (huniq c₂ ⟨h₂, hmin.symm, hmax.symm⟩).symm)
  · rintro ⟨a, b, r⟩ hmem
    obtain ⟨c, ⟨hc, hmin, hmax⟩, _⟩ := existsUnique_taylorIndexSet_of_mem_lambdaIndexSet hn hmem
    exact ⟨(r, c), hc, Prod.ext hmin (Prod.ext hmax rfl)⟩

end ExampleTGnabr

end Papers.arxiv_2601_17075
end
