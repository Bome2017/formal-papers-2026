module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Vinciguerra, "An Operator Approach
   to Register Programs for Catalytic Computing", arXiv:2609.18692,
   https://arxiv.org/abs/2609.18692. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18692.Transgression
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Auxiliary Lemmas for Transgression Uniqueness (Lemma 4.3, Appendix A)

This module provides weight/`c`-degree bookkeeping, injectivity of `A_centered` and `B_centered` on
`potentialSpace`, `x`-coefficient extraction for `T_map` and `K_op`, and the `c`-degree
decomposition `A_centered = A_0 + A_1` used in `TransgressionUniqueKernel` and
`TransgressionUnique`.
-/

public section

namespace Papers.arxiv_2609_18692

open scoped Polynomial

section TransgressionUniqueAux

variable (K : Type*) [Field K] [CharZero K]

/-! ### Weight / `c`-degree bookkeeping and injectivity on `potentialSpace` -/

/-- Total weight contributed by the `c_2, …, c_a` variables (`j ≥ 1`). -/
def cWt {a : ℕ} (m : Fin a →₀ ℕ) : ℕ :=
  ∑ j : Fin a, if j.1 = 0 then 0 else (j.1 + 1) * m j

omit [Field K] [CharZero K] in
theorem cWt_def {a : ℕ} (m : Fin a →₀ ℕ) :
    cWt m = ∑ j : Fin a, if j.1 = 0 then 0 else (j.1 + 1) * m j := by rfl

theorem wtDeg_eq_h_add_cWt {a : ℕ} (ha : 1 ≤ a) (m : Fin a →₀ ℕ) :
    wtDeg m = m ⟨0, by omega⟩ + cWt m := by
  rw [wtDeg_def, cWt_def]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin a))]
  have h0 : ((⟨0, by omega⟩ : Fin a).1 + 1) * m ⟨0, by omega⟩ = m ⟨0, by omega⟩ := by simp
  rw [h0]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin a))]
  simp only [↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hne : j.1 ≠ 0 := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
  simp [hne]

theorem cWt_le_a_mul_cDeg {a : ℕ} (m : Fin a →₀ ℕ) :
    cWt m ≤ a * cDeg m := by
  rw [cWt_def, cDeg_def]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with hj
  · simp
  · exact Nat.mul_le_mul_right (m j) (by omega)

theorem cWt_add {a : ℕ} (m₁ m₂ : Fin a →₀ ℕ) :
    cWt (m₁ + m₂) = cWt m₁ + cWt m₂ := by
  rw [cWt_def, cWt_def, cWt_def]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [mul_add]

theorem cWt_single {a : ℕ} (i : Fin a) (n : ℕ) :
    cWt (Finsupp.single i n) = if i.1 = 0 then 0 else (i.1 + 1) * n := by
  rw [cWt_def]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; split_ifs <;> simp [Finsupp.single_eq_of_ne hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem h_pos_of_wtDeg_cDeg {a : ℕ} (ha : 1 ≤ a) {m : Fin a →₀ ℕ}
    (hw : wtDeg m = 2 * a + 1) (hc : cDeg m ≤ 2) :
    1 ≤ m ⟨0, by omega⟩ := by
  have h1 := wtDeg_eq_h_add_cWt ha m
  have h2 := cWt_le_a_mul_cDeg m
  have h3 : a * cDeg m ≤ 2 * a := by nlinarith
  omega

omit [CharZero K] in
/-- Every polynomial in `potentialSpace K a ha` satisfies `HasWtCDegLe (2 * a + 1) 2`. -/
theorem hasWtCDegLe_of_mem_potentialSpace {a : ℕ} (ha : 2 ≤ a) {Φ : MvPolynomial (Fin a) K}
    (hΦ : Φ ∈ potentialSpace K a ha) :
    HasWtCDegLe (2 * a + 1) 2 Φ := by
  let S : Submodule K (MvPolynomial (Fin a) K) :=
    { carrier := {f | HasWtCDegLe (2 * a + 1) 2 f}
      add_mem' := fun ha' hb' => hasWtCDegLe_add ha' hb'
      zero_mem' := hasWtCDegLe_zero _ _
      smul_mem' := fun c _ hf => hasWtCDegLe_smul c hf }
  have hle : potentialSpace K a ha ≤ S := by
    rw [potentialSpace_def]
    dsimp only
    rw [Submodule.span_le]
    intro p hp
    have hX0 : HasWtCDegLe 1 0 (MvPolynomial.X (⟨0, by omega⟩ : Fin a) :
        MvPolynomial (Fin a) K) := by
      simpa using hasWtCDegLe_X (R := K) (⟨0, by omega⟩ : Fin a)
    rcases hp with ((hp1 | ⟨i, hi, rfl⟩) | ⟨i, j, hi, hij, rfl⟩)
    · rw [Set.mem_singleton_iff] at hp1; subst hp1
      have hp' := hasWtCDegLe_pow hX0 (2 * a + 1)
      simpa [S] using hasWtCDegLe_mono (by omega : 0 ≤ 2) hp'
    · have hXi : HasWtCDegLe (i.1 + 1) 1 (MvPolynomial.X i : MvPolynomial (Fin a) K) := by
        simpa [show i.1 ≠ 0 by omega] using hasWtCDegLe_X (R := K) i
      have hmul := hasWtCDegLe_mul hXi (hasWtCDegLe_pow hX0 (2 * a + 1 - (i.1 + 1)))
      have hw : i.1 + 1 + (2 * a + 1 - (i.1 + 1)) * 1 = 2 * a + 1 := by omega
      rw [hw] at hmul
      exact hasWtCDegLe_mono (by omega : 1 + (2 * a + 1 - (i.1 + 1)) * 0 ≤ 2) hmul
    · have hXi : HasWtCDegLe (i.1 + 1) 1 (MvPolynomial.X i : MvPolynomial (Fin a) K) := by
        simpa [show i.1 ≠ 0 by omega] using hasWtCDegLe_X (R := K) i
      have hXj : HasWtCDegLe (j.1 + 1) 1 (MvPolynomial.X j : MvPolynomial (Fin a) K) := by
        simpa [show j.1 ≠ 0 by omega] using hasWtCDegLe_X (R := K) j
      have hmul := hasWtCDegLe_mul (hasWtCDegLe_mul hXi hXj)
        (hasWtCDegLe_pow hX0 (2 * a + 1 - (i.1 + 1) - (j.1 + 1)))
      have hw : i.1 + 1 + (j.1 + 1) + (2 * a + 1 - (i.1 + 1) - (j.1 + 1)) * 1 = 2 * a + 1 := by
        omega
      rw [hw] at hmul
      exact hasWtCDegLe_mono (by omega : 1 + 1 + (2 * a + 1 - (i.1 + 1) - (j.1 + 1)) * 0 ≤ 2) hmul
  exact hle hΦ

theorem hasWtCDegLe_B_centered {a W C : ℕ} (ha : 1 ≤ a) {f : MvPolynomial (Fin a) K}
    (hf : HasWtCDegLe W C f) :
    HasWtCDegLe (W - 1) C (B_centered K a ha f) := by
  rw [B_centered_eq_pderiv, hasWtCDegLe_iff]
  intro d hd
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hd
  have hmem : d + Finsupp.single ⟨0, by omega⟩ 1 ∈ f.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h0; apply hd; rw [h0, zero_mul]
  obtain ⟨hw, hc⟩ := hasWtCDegLe_iff.mp hf _ hmem
  rw [wtDeg_add, wtDeg_single] at hw
  rw [cDeg_add, cDeg_single] at hc
  simp only [↓reduceIte, zero_add, mul_one, add_zero] at hw hc
  exact ⟨by omega, hc⟩

/-- `B_centered` is injective on `potentialSpace K a ha`. -/
theorem B_centered_injective_on_potentialSpace {a : ℕ} (ha : 2 ≤ a)
    {Φ : MvPolynomial (Fin a) K} (hΦ : Φ ∈ potentialSpace K a ha)
    (hB : B_centered K a (by omega) Φ = 0) : Φ = 0 := by
  have hdeg := hasWtCDegLe_iff.mp (hasWtCDegLe_of_mem_potentialSpace K ha hΦ)
  rw [B_centered_eq_pderiv] at hB
  ext m
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_contra hne
  have hm : m ∈ Φ.support := MvPolynomial.mem_support_iff.mpr hne
  obtain ⟨hw, hc⟩ := hdeg m hm
  have hm0 : 1 ≤ m ⟨0, by omega⟩ := h_pos_of_wtDeg_cDeg (by omega) hw hc
  let m' : Fin a →₀ ℕ := m - Finsupp.single ⟨0, by omega⟩ 1
  have hm_eq : m' + Finsupp.single ⟨0, by omega⟩ 1 = m := by
    ext j
    simp only [m', Finsupp.add_apply, Finsupp.tsub_apply]
    by_cases hj : j = ⟨0, by omega⟩
    · subst hj; simp only [Finsupp.single_eq_same]; omega
    · simp [Finsupp.single_eq_of_ne hj]
  have h0 := congrArg (fun p : MvPolynomial (Fin a) K => p.coeff m') hB
  rw [MvPolynomial.coeff_pderiv, hm_eq, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h0
  have hcast : ((m' ⟨0, by omega⟩ : ℕ) + 1 : K) ≠ 0 := by
    have : m' ⟨0, by omega⟩ + 1 ≠ 0 := by omega
    exact_mod_cast this
  exact mul_ne_zero hne hcast h0

/-- Action of a derivation on a single monomial `monomial m 1`. -/
theorem deriv_monomial_one {a : ℕ}
    (δ : Derivation K (MvPolynomial (Fin a) K) (MvPolynomial (Fin a) K)) (m : Fin a →₀ ℕ) :
    δ (MvPolynomial.monomial m 1) =
      ∑ j : Fin a, (m j : K) • (MvPolynomial.monomial (m - Finsupp.single j 1) 1 *
        δ (MvPolynomial.X j)) := by
  have hprod : MvPolynomial.monomial m (1 : K) =
      ∏ j : Fin a, (MvPolynomial.X j : MvPolynomial (Fin a) K) ^ m j := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype]
    intro j; simp
  rw [hprod]
  have hleib : ∀ (S : Finset (Fin a)),
      δ (∏ j ∈ S, (MvPolynomial.X j : MvPolynomial (Fin a) K) ^ m j) =
        ∑ j ∈ S, (m j : K) • ((∏ k ∈ S.erase j, (MvPolynomial.X k : MvPolynomial (Fin a) K) ^ m k) *
          (MvPolynomial.X j : MvPolynomial (Fin a) K) ^ (m j - 1) * δ (MvPolynomial.X j)) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hjS ih =>
      rw [Finset.prod_insert hjS, δ.leibniz, ih, Finset.sum_insert hjS,
        Finset.erase_insert hjS, Finset.smul_sum]
      have hpow : ∀ n : ℕ, δ ((MvPolynomial.X j : MvPolynomial (Fin a) K) ^ n) =
          (n : K) • ((MvPolynomial.X j : MvPolynomial (Fin a) K) ^ (n - 1) *
            δ (MvPolynomial.X j)) := by
        intro n
        cases n with
        | zero => simp
        | succ k =>
          rw [Derivation.leibniz_pow]
          simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, smul_eq_mul,
            Algebra.smul_def, map_add, map_natCast, map_one, eq_natCast]
      rw [hpow (m j)]
      have h1 : (∏ k ∈ S, (MvPolynomial.X k : MvPolynomial (Fin a) K) ^ m k) •
          ((m j : K) • ((MvPolynomial.X j : MvPolynomial (Fin a) K) ^ (m j - 1) *
            δ (MvPolynomial.X j))) =
          (m j : K) • ((∏ k ∈ S, (MvPolynomial.X k : MvPolynomial (Fin a) K) ^ m k) *
            (MvPolynomial.X j : MvPolynomial (Fin a) K) ^ (m j - 1) * δ (MvPolynomial.X j)) := by
        simp only [smul_eq_mul, Algebra.smul_def]; ring
      rw [h1, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkj : k ≠ j := fun h => hjS (h ▸ hk)
      rw [Finset.erase_insert_of_ne hkj.symm, Finset.prod_insert (by simp [hjS])]
      simp only [smul_eq_mul, Algebra.smul_def]; ring
  rw [hleib Finset.univ]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hmj : m j = 0
  · simp [hmj]
  · congr 1; congr 1
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      mul_comm (MvPolynomial.X j ^ _)]
    congr 1
    · refine Finset.prod_congr rfl fun k hk => ?_
      have hkj : k ≠ j := Finset.ne_of_mem_erase hk
      simp [Finsupp.single_eq_of_ne hkj]
    · simp

/-- `A_centered` is injective on `potentialSpace K a ha`. -/
theorem A_centered_injective_on_potentialSpace {a : ℕ} (ha : 2 ≤ a)
    {Φ : MvPolynomial (Fin a) K} (hΦ : Φ ∈ potentialSpace K a ha)
    (hA : A_centered K a (by omega) Φ = 0) : Φ = 0 := by
  have hdeg := hasWtCDegLe_iff.mp (hasWtCDegLe_of_mem_potentialSpace K ha hΦ)
  by_contra hne
  have hne_supp : Φ.support.Nonempty := MvPolynomial.support_nonempty.mpr hne
  let score : (Fin a →₀ ℕ) → ℕ := fun m => cDeg m * (2 * a + 2) + cWt m
  obtain ⟨mstar, hmstar_mem, hmstar_max⟩ := Finset.exists_max_image Φ.support score hne_supp
  obtain ⟨hw_star, hc_star⟩ := hdeg mstar hmstar_mem
  have hm0_star : 1 ≤ mstar ⟨0, by omega⟩ := h_pos_of_wtDeg_cDeg (by omega) hw_star hc_star
  let e0 : Fin a →₀ ℕ := Finsupp.single ⟨0, by omega⟩ 1
  let target : Fin a →₀ ℕ := mstar - e0
  have htarget_score : score target = score mstar := by
    have hc_eq : cDeg target = cDeg mstar := by
      rw [cDeg_def, cDeg_def]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hj
      · rfl
      · have hne0 : j ≠ ⟨0, by omega⟩ := fun h => hj (congrArg Fin.val h)
        simp [target, e0, Finsupp.single_eq_of_ne hne0]
    have hcw_eq : cWt target = cWt mstar := by
      rw [cWt_def, cWt_def]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hj
      · rfl
      · have hne0 : j ≠ ⟨0, by omega⟩ := fun h => hj (congrArg Fin.val h)
        simp [target, e0, Finsupp.single_eq_of_ne hne0]
    simp only [score, hc_eq, hcw_eq]
  -- Expand `A_centered Φ` over `Φ.support` and evaluate the coefficient of `target`.
  have hcoeff0 : (A_centered K a (by omega) Φ).coeff target = 0 := by
    simp [hA]
  have hexp : Φ = ∑ m ∈ Φ.support, Φ.coeff m • MvPolynomial.monomial m (1 : K) := by
    conv_lhs => rw [Φ.as_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  have hAexp : A_centered K a (by omega) Φ =
      ∑ m ∈ Φ.support, Φ.coeff m • A_centered K a (by omega) (MvPolynomial.monomial m 1) := by
    conv_lhs => rw [hexp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => (A_centered K a (by omega)).map_smul _ _
  rw [hAexp, MvPolynomial.coeff_sum] at hcoeff0
  -- For every `m ∈ Φ.support`, compute the coefficient of `target` in `A_centered (monomial m 1)`.
  have hterm : ∀ m ∈ Φ.support,
      (Φ.coeff m • A_centered K a (by omega) (MvPolynomial.monomial m 1)).coeff target =
        if m = mstar then Φ.coeff mstar * ((mstar ⟨0, by omega⟩ : K) * (-3 : K)) else 0 := by
    intro m hm
    obtain ⟨hw_m, hc_m⟩ := hdeg m hm
    have hm0 : 1 ≤ m ⟨0, by omega⟩ := h_pos_of_wtDeg_cDeg (by omega) hw_m hc_m
    rw [MvPolynomial.coeff_smul, smul_eq_mul, deriv_monomial_one, MvPolynomial.coeff_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin a))]
    have hrest_zero : ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin a),
        ((m j : K) • (MvPolynomial.monomial (m - Finsupp.single j 1) 1 *
          A_centered K a (by omega) (MvPolynomial.X j))).coeff target = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjpos : 1 ≤ j.1 := by
        have hne0 : j ≠ ⟨0, by omega⟩ := Finset.ne_of_mem_erase hj
        have : j.1 ≠ 0 := fun h => hne0 (Fin.ext h)
        omega
      by_cases hmj : m j = 0
      · simp [hmj]
      · rw [MvPolynomial.coeff_smul, smul_eq_mul, A_centered_X_pos K a (by omega) j hjpos,
          mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        -- Neither term can produce `target`, because both have `score < score m ≤ score mstar`.
        have hscore_le : score m ≤ score mstar := hmstar_max m hm
        have hlt_sub : ∀ d : Fin a →₀ ℕ,
            (d = m - Finsupp.single j 1 + Finsupp.single ⟨0, by omega⟩ j.1 ∨
              (∃ h2 : 2 ≤ j.1, d = m - Finsupp.single j 1 + Finsupp.single ⟨j.1 - 1, by omega⟩ 1)) →
            d ≠ target := by
          intro d hd heq
          have hsc_lt : score d < score m := by
            rcases hd with rfl | ⟨h2, rfl⟩
            · have hcd : cDeg (m - Finsupp.single j 1 + Finsupp.single ⟨0, by omega⟩ j.1) + 1 =
                  cDeg m := by
                rw [cDeg_add, cDeg_single]
                simp only [↓reduceIte, add_zero]
                have hadd : (m - Finsupp.single j 1) + Finsupp.single j 1 = m := by
                  ext k; by_cases hkj : k = j
                  · subst hkj; simp only [Finsupp.add_apply, Finsupp.tsub_apply,
                      Finsupp.single_eq_same]; omega
                  · simp [Finsupp.single_eq_of_ne hkj]
                have := congrArg cDeg hadd
                rw [cDeg_add, cDeg_single] at this
                simp only [show j.1 ≠ 0 by omega, ↓reduceIte] at this
                exact this
              have hcw_le : cWt (m - Finsupp.single j 1 + Finsupp.single ⟨0, by omega⟩ j.1) ≤
                  2 * a := by
                have h1 := cWt_le_a_mul_cDeg (m - Finsupp.single j 1 +
                  Finsupp.single ⟨0, by omega⟩ j.1)
                nlinarith
              dsimp only [score]; nlinarith
            · have hcd : cDeg (m - Finsupp.single j 1 + Finsupp.single ⟨j.1 - 1, by omega⟩ 1) =
                  cDeg m := by
                have hadd : (m - Finsupp.single j 1) + Finsupp.single j 1 = m := by
                  ext k; by_cases hkj : k = j
                  · subst hkj; simp only [Finsupp.add_apply, Finsupp.tsub_apply,
                      Finsupp.single_eq_same]; omega
                  · simp [Finsupp.single_eq_of_ne hkj]
                have h1 := congrArg cDeg hadd
                rw [cDeg_add, cDeg_single] at h1 ⊢
                simp only [show j.1 ≠ 0 by omega, show j.1 - 1 ≠ 0 by omega, ↓reduceIte] at h1 ⊢
                omega
              have hcw : cWt (m - Finsupp.single j 1 + Finsupp.single ⟨j.1 - 1, by omega⟩ 1) + 1 =
                  cWt m := by
                have hadd : (m - Finsupp.single j 1) + Finsupp.single j 1 = m := by
                  ext k; by_cases hkj : k = j
                  · subst hkj; simp only [Finsupp.add_apply, Finsupp.tsub_apply,
                      Finsupp.single_eq_same]; omega
                  · simp [Finsupp.single_eq_of_ne hkj]
                have h1 := congrArg cWt hadd
                rw [cWt_add, cWt_single] at h1 ⊢
                simp only [show j.1 ≠ 0 by omega, show j.1 - 1 ≠ 0 by omega, ↓reduceIte] at h1 ⊢
                omega
              dsimp only [score]; rw [hcd]; omega
          rw [heq, htarget_score] at hsc_lt
          omega
        have ht1 : (MvPolynomial.monomial (m - Finsupp.single j 1) (1 : K) *
            (if h2 : 2 ≤ j.1 then
              -((a - j.1 : ℕ) : K) •
                (MvPolynomial.X ⟨j.1 - 1, by omega⟩ : MvPolynomial (Fin a) K)
            else 0)).coeff target = 0 := by
          split_ifs with h2
          · rw [mul_smul_comm, MvPolynomial.coeff_smul, MvPolynomial.X,
              MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial,
              ite_eq_right (hlt_sub _ (Or.inr ⟨h2, rfl⟩)), smul_zero]
          · simp
        have ht2 : (MvPolynomial.monomial (m - Finsupp.single j 1) (1 : K) *
            (((a * (a - 1).choose j.1 : ℕ) : K) •
              (MvPolynomial.X ⟨0, by omega⟩ : MvPolynomial (Fin a) K) ^ j.1)).coeff target = 0 := by
          rw [mul_smul_comm, MvPolynomial.coeff_smul, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial,
            ite_eq_right (hlt_sub _ (Or.inl rfl)), smul_zero]
        rw [ht1, ht2, add_zero, mul_zero]
    rw [hrest_zero, add_zero, A_centered_h, MvPolynomial.coeff_smul, smul_eq_mul,
      mul_comm (MvPolynomial.monomial _ _), ← MvPolynomial.smul_eq_C_mul,
      MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_monomial]
    have hiff : m - e0 = target ↔ m = mstar := by
      constructor
      · intro h
        ext k
        by_cases hk : k = ⟨0, by omega⟩
        · subst hk
          have := congrArg (fun f : Fin a →₀ ℕ => f ⟨0, by omega⟩) h
          simp only [target, e0, Finsupp.tsub_apply, Finsupp.single_eq_same] at this
          omega
        · have := congrArg (fun f : Fin a →₀ ℕ => f k) h
          simp only [target, e0, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hk,
            Nat.sub_zero] at this
          exact this
      · rintro rfl; rfl
    split_ifs with h1 h2 h2
    · rw [hiff.mp h1]; ring
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' Φ.support mstar,
    ite_eq_left hmstar_mem] at hcoeff0
  have h1 : Φ.coeff mstar ≠ 0 := MvPolynomial.mem_support_iff.mp hmstar_mem
  have h2 : (mstar ⟨0, by omega⟩ : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h3 : (-3 : K) ≠ 0 := by norm_num
  exact mul_ne_zero h1 (mul_ne_zero h2 h3) hcoeff0

/-! ### Extracting `x`-coefficients of `T_map` and `K_op` -/

/-- Extract the coefficient of `X ^ n` from a polynomial in `MvPolynomial (Fin a) K[X]`. -/
noncomputable def xCoeff {a : ℕ} (n : ℕ) (f : MvPolynomial (Fin a) K[X]) :
    MvPolynomial (Fin a) K :=
  ∑ m ∈ f.support, MvPolynomial.monomial m ((f.coeff m).coeff n)

omit [CharZero K] in
theorem coeff_xCoeff {a : ℕ} (n : ℕ) (f : MvPolynomial (Fin a) K[X]) (m : Fin a →₀ ℕ) :
    (xCoeff K n f).coeff m = (f.coeff m).coeff n := by
  unfold xCoeff
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ f.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hbm; simp [hbm]
    · intro h; exact absurd hm h
  · rw [MvPolynomial.notMem_support_iff.mp hm, Polynomial.coeff_zero]
    exact Finset.sum_eq_zero fun b hb => by rw [ite_eq_right (fun h : b = m => hm (h ▸ hb))]

omit [CharZero K] in
theorem xCoeff_add {a : ℕ} (n : ℕ) (f g : MvPolynomial (Fin a) K[X]) :
    xCoeff K n (f + g) = xCoeff K n f + xCoeff K n g := by
  ext m; simp [coeff_xCoeff]

omit [CharZero K] in
theorem xCoeff_sub {a : ℕ} (n : ℕ) (f g : MvPolynomial (Fin a) K[X]) :
    xCoeff K n (f - g) = xCoeff K n f - xCoeff K n g := by
  ext m; simp [coeff_xCoeff]

omit [CharZero K] in
theorem xCoeff_neg {a : ℕ} (n : ℕ) (f : MvPolynomial (Fin a) K[X]) :
    xCoeff K n (-f) = -xCoeff K n f := by
  ext m; simp [coeff_xCoeff]

omit [CharZero K] in
theorem xCoeff_zero {a : ℕ} (n : ℕ) :
    xCoeff K n (0 : MvPolynomial (Fin a) K[X]) = 0 := by
  ext m; simp [coeff_xCoeff]

omit [CharZero K] in
theorem xCoeff_sum {a : ℕ} {ι : Type*} (s : Finset ι) (n : ℕ)
    (F : ι → MvPolynomial (Fin a) K[X]) :
    xCoeff K n (∑ i ∈ s, F i) = ∑ i ∈ s, xCoeff K n (F i) := by
  ext m; simp [coeff_xCoeff]

omit [CharZero K] in
theorem xCoeff_map_C {a : ℕ} (n : ℕ) (f : MvPolynomial (Fin a) K) :
    xCoeff K n (MvPolynomial.map Polynomial.C f) = if n = 0 then f else 0 := by
  ext m
  rw [coeff_xCoeff, MvPolynomial.coeff_map, Polynomial.coeff_C]
  split_ifs <;> simp

omit [CharZero K] in
theorem xCoeff_C_monomial_mul_map_C {a : ℕ} (n k : ℕ) (c : K) (f : MvPolynomial (Fin a) K) :
    xCoeff K n (MvPolynomial.C (Polynomial.monomial k c) * MvPolynomial.map Polynomial.C f) =
      if n = k then c • f else 0 := by
  ext m
  rw [coeff_xCoeff, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
    ← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, mul_comm (Polynomial.X ^ k), ← mul_assoc,
    ← map_mul, Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · simp [smul_eq_mul]
  · simp

omit [CharZero K] in
theorem xCoeff_C_X_pow {a : ℕ} (n k : ℕ) :
    xCoeff K n ((MvPolynomial.C Polynomial.X : MvPolynomial (Fin a) K[X]) ^ k) =
      if n = k then 1 else 0 := by
  rw [← map_pow]
  ext m
  rw [coeff_xCoeff, MvPolynomial.coeff_C]
  split_ifs with h1 h2 h2
  · subst h1; simp [Polynomial.coeff_X_pow, h2]
  · subst h1; simp [Polynomial.coeff_X_pow, h2]
  · simp [MvPolynomial.coeff_one, h1]
  · simp

omit [CharZero K] in
private theorem xCoeff_expDerivMvPoly {a : ℕ}
    (δ : Derivation K (MvPolynomial (Fin a) K) (MvPolynomial (Fin a) K))
    (hln : IsLocallyNilpotent δ) (n : ℕ) (f : MvPolynomial (Fin a) K) :
    xCoeff K n (expDerivMvPoly δ hln f) = ((n.factorial : K)⁻¹) • ((δ.toLinearMap ^ n) f) := by
  obtain ⟨N, hN⟩ := hln f
  have hN' : (δ.toLinearMap ^ max N (n + 1)) f = 0 :=
    derivation_pow_eq_zero_of_le δ hN (le_max_left _ _)
  rw [expDerivMvPoly_eq_sum δ hln hN', xCoeff_sum]
  have hterm : ∀ k ∈ Finset.range (max N (n + 1)),
      xCoeff K n (MvPolynomial.C (Polynomial.monomial k ((k.factorial : K)⁻¹)) *
        MvPolynomial.map Polynomial.C ((δ.toLinearMap ^ k) f)) =
      if k = n then ((n.factorial : K)⁻¹) • ((δ.toLinearMap ^ n) f) else 0 := by
    intro k _
    rw [xCoeff_C_monomial_mul_map_C]
    by_cases h : k = n
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ n,
    ite_eq_left (Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_right _ _)))]

private theorem xCoeff_expDerivMvEnd_comp {a : ℕ}
    (δ₁ δ₂ : Derivation K (MvPolynomial (Fin a) K) (MvPolynomial (Fin a) K))
    (hln₁ : IsLocallyNilpotent δ₁) (hln₂ : IsLocallyNilpotent δ₂)
    (n : ℕ) (f : MvPolynomial (Fin a) K) :
    xCoeff K n (expDerivMvEnd K δ₁ hln₁ (expDerivMvPoly δ₂ hln₂ f)) =
      ∑ i ∈ Finset.range (n + 1),
        (((i.factorial : K)⁻¹ * ((n - i).factorial : K)⁻¹) •
          ((δ₁.toLinearMap ^ i) ((δ₂.toLinearMap ^ (n - i)) f))) := by
  obtain ⟨N, hN⟩ := hln₂ f
  have hN' : (δ₂.toLinearMap ^ max N (n + 1)) f = 0 :=
    derivation_pow_eq_zero_of_le δ₂ hN (le_max_left _ _)
  rw [expDerivMvPoly_eq_sum δ₂ hln₂ hN', map_sum, xCoeff_sum]
  have hinner : ∀ k ∈ Finset.range (max N (n + 1)),
      xCoeff K n (expDerivMvEnd K δ₁ hln₁
        (MvPolynomial.C (Polynomial.monomial k ((k.factorial : K)⁻¹)) *
          MvPolynomial.map Polynomial.C ((δ₂.toLinearMap ^ k) f))) =
      if hk : k ≤ n then
        ((((n - k).factorial : K)⁻¹ * (k.factorial : K)⁻¹) •
          ((δ₁.toLinearMap ^ (n - k)) ((δ₂.toLinearMap ^ k) f)))
      else 0 := by
    intro k _
    have hcomm : expDerivMvEnd K δ₁ hln₁
        (MvPolynomial.C (Polynomial.monomial k ((k.factorial : K)⁻¹))) =
        MvPolynomial.C (Polynomial.monomial k ((k.factorial : K)⁻¹)) :=
      (expDerivMvEnd K δ₁ hln₁).commutes _
    rw [map_mul, hcomm, expDerivMvEnd_map_C]
    obtain ⟨M, hM⟩ := hln₁ ((δ₂.toLinearMap ^ k) f)
    have hM' : (δ₁.toLinearMap ^ max M (n + 1)) ((δ₂.toLinearMap ^ k) f) = 0 :=
      derivation_pow_eq_zero_of_le δ₁ hM (le_max_left _ _)
    rw [expDerivMvPoly_eq_sum δ₁ hln₁ hM', Finset.mul_sum, xCoeff_sum]
    have hterm : ∀ j ∈ Finset.range (max M (n + 1)),
        xCoeff K n (MvPolynomial.C (Polynomial.monomial k ((k.factorial : K)⁻¹)) *
          (MvPolynomial.C (Polynomial.monomial j ((j.factorial : K)⁻¹)) *
            MvPolynomial.map Polynomial.C ((δ₁.toLinearMap ^ j) ((δ₂.toLinearMap ^ k) f)))) =
        if n = k + j then
          (((j.factorial : K)⁻¹ * (k.factorial : K)⁻¹) •
            ((δ₁.toLinearMap ^ j) ((δ₂.toLinearMap ^ k) f)))
        else 0 := by
      intro j _
      rw [← mul_assoc, ← map_mul, Polynomial.monomial_mul_monomial, mul_comm ((k.factorial : K)⁻¹),
        xCoeff_C_monomial_mul_map_C]
    rw [Finset.sum_congr rfl hterm]
    split_ifs with hk
    · rw [Finset.sum_eq_single (n - k)]
      · rw [ite_eq_left (by omega)]
      · intro j _ hj; rw [ite_eq_right (by omega)]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · exact Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)
  rw [Finset.sum_congr rfl hinner]
  have hsub : ∑ k ∈ Finset.range (max N (n + 1)),
        (if hk : k ≤ n then
          ((((n - k).factorial : K)⁻¹ * (k.factorial : K)⁻¹) •
            ((δ₁.toLinearMap ^ (n - k)) ((δ₂.toLinearMap ^ k) f)))
        else 0) =
      ∑ k ∈ Finset.range (n + 1),
        (((n - k).factorial : K)⁻¹ * (k.factorial : K)⁻¹) •
          ((δ₁.toLinearMap ^ (n - k)) ((δ₂.toLinearMap ^ k) f)) := by
    rw [← Finset.sum_subset (Finset.range_mono (le_max_right N (n + 1)))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [dite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    · intro k _ hnot
      rw [dite_eq_right (by simp only [Finset.mem_range] at hnot; omega)]
  rw [hsub]
  refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
  · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_range] at hk₁ hk₂; omega
  · intro i hi; simp only [Finset.mem_range] at hi
    exact ⟨n - i, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp [Nat.sub_sub_self hkn]

private theorem xCoeff_expDerivMvEnd_comp3 {a : ℕ}
    (δ₁ δ₂ δ₃ : Derivation K (MvPolynomial (Fin a) K) (MvPolynomial (Fin a) K))
    (hln₁ : IsLocallyNilpotent δ₁) (hln₂ : IsLocallyNilpotent δ₂) (hln₃ : IsLocallyNilpotent δ₃)
    (n : ℕ) (f : MvPolynomial (Fin a) K) :
    xCoeff K n (expDerivMvEnd K δ₁ hln₁ (expDerivMvEnd K δ₂ hln₂ (expDerivMvPoly δ₃ hln₃ f))) =
      ∑ k ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n - k + 1),
        (((i.factorial : K)⁻¹ * ((n - k - i).factorial : K)⁻¹ * (k.factorial : K)⁻¹) •
          ((δ₁.toLinearMap ^ i) ((δ₂.toLinearMap ^ (n - k - i)) ((δ₃.toLinearMap ^ k) f)))) := by
  obtain ⟨N, hN⟩ := hln₃ f
  have hN' : (δ₃.toLinearMap ^ max N (n + 1)) f = 0 :=
    derivation_pow_eq_zero_of_le δ₃ hN (le_max_left _ _)
  rw [expDerivMvPoly_eq_sum δ₃ hln₃ hN', map_sum, map_sum, xCoeff_sum]
  have hinner : ∀ k ∈ Finset.range (max N (n + 1)),
      xCoeff K n (expDerivMvEnd K δ₁ hln₁ (expDerivMvEnd K δ₂ hln₂
        (MvPolynomial.C (Polynomial.monomial k ((k.factorial : K)⁻¹)) *
          MvPolynomial.map Polynomial.C ((δ₃.toLinearMap ^ k) f)))) =
      if hk : k ≤ n then
        ∑ i ∈ Finset.range (n - k + 1),
          (((i.factorial : K)⁻¹ * ((n - k - i).factorial : K)⁻¹ * (k.factorial : K)⁻¹) •
            ((δ₁.toLinearMap ^ i) ((δ₂.toLinearMap ^ (n - k - i)) ((δ₃.toLinearMap ^ k) f))))
      else 0 := by
    intro k _
    have hcomm2 : expDerivMvEnd K δ₂ hln₂
        (MvPolynomial.C (Polynomial.monomial k ((k.factorial : K)⁻¹))) =
        MvPolynomial.C (Polynomial.monomial k ((k.factorial : K)⁻¹)) :=
      (expDerivMvEnd K δ₂ hln₂).commutes _
    have hcomm1 : expDerivMvEnd K δ₁ hln₁
        (MvPolynomial.C (Polynomial.monomial k ((k.factorial : K)⁻¹))) =
        MvPolynomial.C (Polynomial.monomial k ((k.factorial : K)⁻¹)) :=
      (expDerivMvEnd K δ₁ hln₁).commutes _
    rw [map_mul, hcomm2, expDerivMvEnd_map_C, map_mul, hcomm1]
    have hshift : ∀ (g : MvPolynomial (Fin a) K[X]),
        xCoeff K n (MvPolynomial.C (Polynomial.monomial k ((k.factorial : K)⁻¹)) * g) =
          if hk : k ≤ n then ((k.factorial : K)⁻¹) • xCoeff K (n - k) g else 0 := by
      intro g
      ext m
      rw [coeff_xCoeff, MvPolynomial.coeff_C_mul, ← Polynomial.C_mul_X_pow_eq_monomial,
        mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      split_ifs with hk
      · simp [coeff_xCoeff, smul_eq_mul]
      · simp
    rw [hshift]
    split_ifs with hk
    · rw [xCoeff_expDerivMvEnd_comp K δ₁ δ₂ hln₁ hln₂ (n - k), Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]; congr 1; ring
    · rfl
  rw [Finset.sum_congr rfl hinner,
    ← Finset.sum_subset (Finset.range_mono (le_max_right N (n + 1)))]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [dite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  · intro k _ hnot
    rw [dite_eq_right (by simp only [Finset.mem_range] at hnot; omega)]

/-- Transport `expDerivMvEnd` along `centeredEquiv` to express `T_map` in `y`-coordinates. -/
private theorem xCoeff_T_map_y {a : ℕ} (ha : 1 ≤ a) (Φ Ψ : MvPolynomial (Fin a) K) (n : ℕ) :
    let e := centeredEquiv K a ha
    let ΦY := e.symm Φ
    let ΨY := e.symm Ψ
    let eA := expDerivMvEnd K (Ahalf_deriv K a) (Ahalf_deriv_locallyNilpotent K a)
    let eB := expDerivMvEnd K (B_deriv K a) (B_deriv_locallyNilpotent K a)
    e.symm (xCoeff K n (T_map K ha Φ Ψ)) =
      xCoeff K n (expDerivMvPoly (Ahalf_deriv K a) (Ahalf_deriv_locallyNilpotent K a) ΦY) -
        xCoeff K n (MvPolynomial.map Polynomial.C ΦY) +
      (xCoeff K n (eA (expDerivMvPoly (B_deriv K a) (B_deriv_locallyNilpotent K a) ΨY)) -
        xCoeff K n (expDerivMvPoly (Ahalf_deriv K a) (Ahalf_deriv_locallyNilpotent K a) ΨY)) +
      (xCoeff K n (eA (eB (expDerivMvPoly (Ahalf_deriv K a)
          (Ahalf_deriv_locallyNilpotent K a) ΦY))) -
        xCoeff K n (eA (expDerivMvPoly (B_deriv K a) (B_deriv_locallyNilpotent K a) ΦY))) := by
  intro e ΦY ΨY eA eB
  let conv : MvPolynomial (Fin a) K[X] →ₐ[K[X]] MvPolynomial (Fin a) K[X] :=
    MvPolynomial.aeval fun j =>
      MvPolynomial.map Polynomial.C (centeredToYHom K a ha (MvPolynomial.X j))
  have hconv_xCoeff : ∀ f : MvPolynomial (Fin a) K[X],
      e.symm (xCoeff K n f) = xCoeff K n (conv f) := by
    intro f
    have hcomp : ∀ m : Fin a →₀ ℕ,
        e.symm (xCoeff K n (MvPolynomial.monomial m (f.coeff m))) =
          xCoeff K n (conv (MvPolynomial.monomial m (f.coeff m))) := by
      intro m
      have h1 : xCoeff K n (MvPolynomial.monomial m (f.coeff m)) =
          ((f.coeff m).coeff n) • MvPolynomial.monomial m (1 : K) := by
        ext d
        rw [coeff_xCoeff, MvPolynomial.coeff_monomial, MvPolynomial.coeff_smul,
          MvPolynomial.coeff_monomial, smul_eq_mul]
        split_ifs <;> simp
      have h2 : conv (MvPolynomial.monomial m (f.coeff m)) =
          MvPolynomial.C (f.coeff m) * MvPolynomial.map Polynomial.C
            (e.symm (MvPolynomial.monomial m 1)) := by
        rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, conv.commutes,
          MvPolynomial.algebraMap_eq, MvPolynomial.monomial_eq, map_one, one_mul]
        congr 1
        rw [map_finsuppProd, map_finsuppProd, map_finsuppProd]
        refine Finsupp.prod_congr fun j _ => ?_
        rw [map_pow, map_pow, map_pow, MvPolynomial.aeval_X, centeredEquiv_symm_apply]
      rw [h1, map_smul, h2]
      ext d
      rw [MvPolynomial.coeff_smul, smul_eq_mul, coeff_xCoeff, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_map, Polynomial.coeff_mul_C]
    conv_lhs => rw [f.as_sum, xCoeff_sum, map_sum]
    conv_rhs => rw [f.as_sum, map_sum, xCoeff_sum]
    exact Finset.sum_congr rfl fun m _ => hcomp m
  rw [hconv_xCoeff]
  have hconv_P0 :
      ((centeredToMonicPoly K a ha).map (MvPolynomial.map Polynomial.C)).map conv.toRingHom =
        (monicStatePoly K a).map (MvPolynomial.map Polynomial.C) := by
    rw [Polynomial.map_map]
    have hcomp : conv.toRingHom.comp (MvPolynomial.map Polynomial.C) =
        (MvPolynomial.map Polynomial.C).comp (centeredToYHom K a ha).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [conv]
      · intro j; simp [conv]
    have hback : (centeredToMonicPoly K a ha).map (centeredToYHom K a ha).toRingHom =
        monicStatePoly K a := by
      rw [centeredToMonicPoly_def, Polynomial.map_comp, map_centeredStatePoly_centeredToY,
        Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      have hh : centeredToYHom K a ha (MvPolynomial.X ⟨0, by omega⟩) =
          -((a : K)⁻¹) • MvPolynomial.X ⟨0, by omega⟩ := by
        rw [centeredToYHom_def]; simp
      change ((monicStatePoly K a).comp _).comp
        (Polynomial.X - Polynomial.C (centeredToYHom K a ha _)) = _
      rw [hh, Polynomial.comp_assoc]
      simp [Polynomial.add_comp]
    rw [hcomp, ← Polynomial.map_map, hback]
  have hconv_CX : conv (MvPolynomial.C Polynomial.X) = MvPolynomial.C Polynomial.X :=
    conv.commutes Polynomial.X
  have hconv_C2 : conv (algebraMap K (MvPolynomial (Fin a) K[X]) (2 : K)⁻¹) =
      algebraMap K (MvPolynomial (Fin a) K[X]) (2 : K)⁻¹ := by
    change conv (MvPolynomial.C (Polynomial.C (2 : K)⁻¹)) = _
    exact conv.commutes (Polynomial.C (2 : K)⁻¹)
  have hconv_sA : ∀ Q : Polynomial (MvPolynomial (Fin a) K[X]),
      (shiftAhalf K a (MvPolynomial.C Polynomial.X) Q).map conv.toRingHom =
        shiftAhalf K a (MvPolynomial.C Polynomial.X) (Q.map conv.toRingHom) := by
    intro Q
    simp only [shiftAhalf_def, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_comp,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hconv_CX, hconv_C2]
  have hconv_sB : ∀ Q : Polynomial (MvPolynomial (Fin a) K[X]),
      (shiftB (MvPolynomial.C Polynomial.X) Q).map conv.toRingHom =
        shiftB (MvPolynomial.C Polynomial.X) (Q.map conv.toRingHom) := by
    intro Q
    simp only [shiftB_def, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_X,
      Polynomial.map_comp, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hconv_CX]
  have hconv_ev : ∀ (F : MvPolynomial (Fin a) K) (Q : Polynomial (MvPolynomial (Fin a) K[X])),
      conv (evalAtMonicCentered K ha F Q) =
        evalAtMonic K a (e.symm F) (Q.map conv.toRingHom) := by
    intro F Q
    rw [evalAtMonicCentered_def, evalAtMonic_def, evalAtMonic_def]
    have hhom : (conv.restrictScalars K).comp
        (MvPolynomial.aeval (R := K) (fun j : Fin a => Q.coeff (a - 1 - j.1))) =
        MvPolynomial.aeval (R := K)
          (fun j : Fin a => (Q.map conv.toRingHom).coeff (a - 1 - j.1)) := by
      apply MvPolynomial.algHom_ext; intro j
      simp [Polynomial.coeff_map]
    exact AlgHom.congr_fun hhom (e.symm F)
  obtain ⟨hB_st, hA_st, _⟩ := expDerivMvPoly_state_formulas K ha
  let P0Y : Polynomial (MvPolynomial (Fin a) K[X]) :=
    (monicStatePoly K a).map (MvPolynomial.map Polynomial.C)
  have hP0Y : P0Y = monicStatePolyLift K a := by rw [monicStatePolyLift_def]
  have hmap_e : ∀ (δ : Derivation K (MvPolynomial (Fin a) K) (MvPolynomial (Fin a) K))
      (hln : IsLocallyNilpotent δ),
      P0Y.map (expDerivMvEnd K δ hln).toRingHom =
        (monicStatePoly K a).map (expDerivMvPolyHom K δ hln) := by
    intro δ hln
    dsimp only [P0Y]; rw [Polynomial.map_map]
    refine poly_ext fun k => ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_map, RingHom.comp_apply,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, expDerivMvEnd_map_C,
      expDerivMvPolyHom_apply]
  have hP1 : shiftAhalf K a (MvPolynomial.C Polynomial.X) P0Y = P0Y.map eA.toRingHom := by
    rw [hmap_e, hA_st, ← hP0Y]
  have hP2 : shiftB (MvPolynomial.C Polynomial.X)
      (shiftAhalf K a (MvPolynomial.C Polynomial.X) P0Y) = P0Y.map (eA.comp eB).toRingHom := by
    rw [hP1, show (eA.comp eB).toRingHom = eA.toRingHom.comp eB.toRingHom from rfl,
      ← Polynomial.map_map, hmap_e (B_deriv K a), hB_st, ← hP0Y]
    have heA_CX : eA (MvPolynomial.C Polynomial.X) = MvPolynomial.C Polynomial.X :=
      eA.commutes Polynomial.X
    simp only [shiftB_def, Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, heA_CX]
  have hP3 : shiftAhalf K a (MvPolynomial.C Polynomial.X)
      (shiftB (MvPolynomial.C Polynomial.X)
        (shiftAhalf K a (MvPolynomial.C Polynomial.X) P0Y)) =
      P0Y.map ((eA.comp eB).comp eA).toRingHom := by
    rw [hP2, show ((eA.comp eB).comp eA).toRingHom =
      (eA.comp eB).toRingHom.comp eA.toRingHom from rfl,
      ← Polynomial.map_map, hmap_e (Ahalf_deriv K a), hA_st, ← hP0Y]
    have heAB_CX : (eA.comp eB) (MvPolynomial.C Polynomial.X) = MvPolynomial.C Polynomial.X := by
      simp [eA, eB]
    have heAB_C2 : (eA.comp eB) (algebraMap K (MvPolynomial (Fin a) K[X]) (2 : K)⁻¹) =
        algebraMap K (MvPolynomial (Fin a) K[X]) (2 : K)⁻¹ := by
      change (eA.comp eB) (MvPolynomial.C (Polynomial.C (2 : K)⁻¹)) = _
      exact (eA.comp eB).commutes _
    simp only [shiftAhalf_def, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_comp,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, heAB_CX, heAB_C2]
  have hev_P0 : ∀ f : MvPolynomial (Fin a) K,
      evalAtMonic K a f P0Y = MvPolynomial.map Polynomial.C f := by
    intro f
    rw [evalAtMonic_def]
    have h1 : MvPolynomial.aeval (R := K) (fun j : Fin a => P0Y.coeff (a - 1 - j.1)) =
        (MvPolynomial.mapAlgHom (Polynomial.CAlgHom (R := K))).restrictScalars K := by
      apply MvPolynomial.algHom_ext; intro j
      simp [P0Y, Polynomial.coeff_map, coeff_monicStatePoly_sub]
    exact AlgHom.congr_fun h1 f
  have hev_map : ∀ (f : MvPolynomial (Fin a) K)
      (φ : MvPolynomial (Fin a) K[X] →ₐ[K[X]] MvPolynomial (Fin a) K[X]),
      evalAtMonic K a f (P0Y.map φ.toRingHom) = φ (MvPolynomial.map Polynomial.C f) := by
    intro f φ
    rw [evalAtMonic_def]
    have h1 : MvPolynomial.aeval (R := K)
          (fun j : Fin a => (P0Y.map φ.toRingHom).coeff (a - 1 - j.1)) =
        (φ.restrictScalars K).comp
          ((MvPolynomial.mapAlgHom (Polynomial.CAlgHom (R := K))).restrictScalars K) := by
      apply MvPolynomial.algHom_ext; intro j
      simp [P0Y, Polynomial.coeff_map, coeff_monicStatePoly_sub]
    exact AlgHom.congr_fun h1 f
  rw [T_map_def]
  simp only [map_add, map_sub, hconv_ev, stateP1_def, stateP2_def, stateP3_def,
    hconv_sA, hconv_sB, hconv_P0]
  change xCoeff K n (evalAtMonic K a ΦY (shiftAhalf K a (MvPolynomial.C Polynomial.X) P0Y) -
      evalAtMonic K a ΦY P0Y +
      (evalAtMonic K a ΨY (shiftB (MvPolynomial.C Polynomial.X)
        (shiftAhalf K a (MvPolynomial.C Polynomial.X) P0Y)) -
        evalAtMonic K a ΨY (shiftAhalf K a (MvPolynomial.C Polynomial.X) P0Y)) +
      (evalAtMonic K a ΦY (shiftAhalf K a (MvPolynomial.C Polynomial.X)
        (shiftB (MvPolynomial.C Polynomial.X)
          (shiftAhalf K a (MvPolynomial.C Polynomial.X) P0Y))) -
        evalAtMonic K a ΦY (shiftB (MvPolynomial.C Polynomial.X)
          (shiftAhalf K a (MvPolynomial.C Polynomial.X) P0Y)))) = _
  rw [hP3, hP2, hP1, hev_P0, hev_map, hev_map, hev_map, hev_map, hev_map]
  simp only [AlgHom.comp_apply, xCoeff_add, xCoeff_sub]
  dsimp only [eA, eB]
  simp only [expDerivMvEnd_map_C]

/-- `[x^1] T_map Φ Ψ = A_centered Φ + B_centered Ψ`. -/
theorem xCoeff_one_T_map {a : ℕ} (ha : 1 ≤ a) (Φ Ψ : MvPolynomial (Fin a) K) :
    xCoeff K 1 (T_map K ha Φ Ψ) = A_centered K a ha Φ + B_centered K a ha Ψ := by
  let e := centeredEquiv K a ha
  apply e.symm.injective
  rw [xCoeff_T_map_y K ha Φ Ψ 1, map_add]
  have hAe : e.symm (A_centered K a ha Φ) = A_deriv K a (e.symm Φ) := by
    rw [A_centered_apply, AlgEquiv.symm_apply_apply]
  have hBe : e.symm (B_centered K a ha Ψ) = B_deriv K a (e.symm Ψ) := by
    rw [B_centered_apply, AlgEquiv.symm_apply_apply]
  rw [hAe, hBe]
  simp only [xCoeff_expDerivMvPoly, xCoeff_expDerivMvEnd_comp, xCoeff_expDerivMvEnd_comp3,
    xCoeff_map_C, Nat.one_ne_zero, ↓reduceIte, sub_zero, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, Nat.sub_zero, Nat.sub_self, pow_zero, pow_one,
    one_apply_eq_self, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one,
    one_mul, one_smul]
  change (Ahalf_deriv K a) (e.symm Φ) +
      ((B_deriv K a) (e.symm Ψ) + (Ahalf_deriv K a) (e.symm Ψ) - (Ahalf_deriv K a) (e.symm Ψ)) +
      ((B_deriv K a) (e.symm Φ) + (Ahalf_deriv K a) (e.symm Φ) + (Ahalf_deriv K a) (e.symm Φ) -
        ((B_deriv K a) (e.symm Φ) + (Ahalf_deriv K a) (e.symm Φ))) =
    (A_deriv K a) (e.symm Φ) + (B_deriv K a) (e.symm Ψ)
  have hAh : ∀ f, Ahalf_deriv K a f + Ahalf_deriv K a f = A_deriv K a f := by
    intro f
    rw [Ahalf_deriv_apply, ← add_smul]
    have h2 : (2 : K)⁻¹ + (2 : K)⁻¹ = 1 := by field_simp [show (2 : K) ≠ 0 by norm_num]; ring
    rw [h2, one_smul]
  have htot : (Ahalf_deriv K a) (e.symm Φ) +
      ((B_deriv K a) (e.symm Ψ) + (Ahalf_deriv K a) (e.symm Ψ) - (Ahalf_deriv K a) (e.symm Ψ)) +
      ((B_deriv K a) (e.symm Φ) + (Ahalf_deriv K a) (e.symm Φ) + (Ahalf_deriv K a) (e.symm Φ) -
        ((B_deriv K a) (e.symm Φ) + (Ahalf_deriv K a) (e.symm Φ))) =
      ((Ahalf_deriv K a) (e.symm Φ) + (Ahalf_deriv K a) (e.symm Φ)) + (B_deriv K a) (e.symm Ψ) := by
    abel
  rw [htot, hAh]

/-- `[x^3] K_op H = -(1/24) (A^2 + 3 B A + 2 B^2) H` whenever `A Φ = -H` and `B Ψ = H`. -/
theorem xCoeff_three_K_op_of_AB {a : ℕ} (ha : 1 ≤ a) {Φ Ψ H : MvPolynomial (Fin a) K}
    (hB : B_centered K a ha Ψ = H) (hA : A_centered K a ha Φ = -H) :
    xCoeff K 3 (K_op K ha H) =
      -((24 : K)⁻¹) • (A_centered K a ha (A_centered K a ha H) +
        (3 : K) • B_centered K a ha (A_centered K a ha H) +
        (2 : K) • B_centered K a ha (B_centered K a ha H)) := by
  rw [← T_map_eq_K_op K ha hB hA]
  apply (centeredEquiv K a ha).symm.injective
  rw [xCoeff_T_map_y K ha Φ Ψ 3]
  have hA_y : ∀ f, (centeredEquiv K a ha).symm (A_centered K a ha f) =
      (A_deriv K a).toLinearMap ((centeredEquiv K a ha).symm f) := fun f => by
    rw [A_centered_apply, AlgEquiv.symm_apply_apply]; rfl
  have hB_y : ∀ f, (centeredEquiv K a ha).symm (B_centered K a ha f) =
      (B_deriv K a).toLinearMap ((centeredEquiv K a ha).symm f) := fun f => by
    rw [B_centered_apply, AlgEquiv.symm_apply_apply]; rfl
  have hAh_lin : (Ahalf_deriv K a).toLinearMap = (2 : K)⁻¹ • (A_deriv K a).toLinearMap :=
    LinearMap.ext fun f => Ahalf_deriv_apply K a f
  have hAΦ : (A_deriv K a).toLinearMap ((centeredEquiv K a ha).symm Φ) =
      -((centeredEquiv K a ha).symm H) := by
    rw [← hA_y, hA, map_neg]
  have hBΨ : (B_deriv K a).toLinearMap ((centeredEquiv K a ha).symm Ψ) =
      (centeredEquiv K a ha).symm H := by
    rw [← hB_y, hB]
  have hpow2 : ∀ (L : Module.End K (MvPolynomial (Fin a) K)) (f : MvPolynomial (Fin a) K),
      (L ^ 2) f = L (L f) := fun L f => by rw [pow_two, mul_apply_eq_comp]
  have hpow3 : ∀ (L : Module.End K (MvPolynomial (Fin a) K)) (f : MvPolynomial (Fin a) K),
      (L ^ 3) f = L (L (L f)) := fun L f => by rw [pow_succ', mul_apply_eq_comp, hpow2]
  have h2fac : Nat.factorial 2 = 2 := by decide
  have h3fac : Nat.factorial 3 = 6 := by decide
  simp only [xCoeff_expDerivMvPoly, xCoeff_expDerivMvEnd_comp, xCoeff_expDerivMvEnd_comp3,
    xCoeff_map_C, show (3 : ℕ) ≠ 0 by omega, ↓reduceIte, sub_zero,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.sub_zero, Nat.sub_self, show 3 - 1 = 2 by decide, show 3 - 2 = 1 by decide,
    pow_zero, pow_one, one_apply_eq_self, hpow2, hpow3, hAh_lin,
    LinearMap.smul_apply, map_smul, map_add, hA_y, hB_y, hAΦ, hBΨ, map_neg, smul_neg,
    smul_smul, Nat.factorial_zero, Nat.factorial_one, h2fac, h3fac, Nat.cast_one,
    Nat.cast_ofNat]
  module

/-! ### Decomposition by `c`-degree and the quadratic kernel `(A_0 + B_0)(A_0 + 2 B_0) = 0` -/

/-- Homogeneous `c`-degree-`k` component of a centered-coordinate polynomial. -/
noncomputable def cPart {a : ℕ} (k : ℕ) (f : MvPolynomial (Fin a) K) :
    MvPolynomial (Fin a) K :=
  ∑ m ∈ f.support.filter (fun m => cDeg m = k), MvPolynomial.monomial m (f.coeff m)

omit [CharZero K] in
theorem coeff_cPart {a : ℕ} (k : ℕ) (f : MvPolynomial (Fin a) K) (m : Fin a →₀ ℕ) :
    (cPart K k f).coeff m = if cDeg m = k then f.coeff m else 0 := by
  unfold cPart
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ f.support.filter (fun m => cDeg m = k)
  · rw [Finset.sum_eq_single m]
    · simp [(Finset.mem_filter.mp hm).2]
    · intro b _ hbm; simp [hbm]
    · intro h; exact absurd hm h
  · rw [Finset.sum_eq_zero fun b hb => ite_eq_right (fun h : b = m => hm (h ▸ hb))]
    simp only [Finset.mem_filter, MvPolynomial.mem_support_iff, not_and] at hm
    split_ifs with h
    · by_contra hne; exact hm (Ne.symm hne) h
    · rfl

omit [CharZero K] in
theorem cPart_add {a : ℕ} (k : ℕ) (f g : MvPolynomial (Fin a) K) :
    cPart K k (f + g) = cPart K k f + cPart K k g := by
  ext m
  simp only [coeff_cPart, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  split_ifs <;> simp

omit [CharZero K] in
theorem cPart_sub {a : ℕ} (k : ℕ) (f g : MvPolynomial (Fin a) K) :
    cPart K k (f - g) = cPart K k f - cPart K k g := by
  ext m; simp only [coeff_cPart, MvPolynomial.coeff_sub]; split_ifs <;> simp

omit [CharZero K] in
theorem cPart_smul {a : ℕ} (k : ℕ) (c : K) (f : MvPolynomial (Fin a) K) :
    cPart K k (c • f) = c • cPart K k f := by
  ext m; simp only [coeff_cPart, MvPolynomial.coeff_smul, smul_eq_mul]; split_ifs <;> simp

omit [CharZero K] in
theorem cPart_zero {a : ℕ} (k : ℕ) :
    cPart K k (0 : MvPolynomial (Fin a) K) = 0 := by
  ext m; simp [coeff_cPart]

omit [CharZero K] in
theorem sum_cPart_le_two {a W : ℕ} {f : MvPolynomial (Fin a) K}
    (hf : HasWtCDegLe W 2 f) :
    f = cPart K 0 f + cPart K 1 f + cPart K 2 f := by
  ext m
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_cPart]
  by_cases hm : m ∈ f.support
  · have hc := (hasWtCDegLe_iff.mp hf m hm).2
    have hcases : cDeg m = 0 ∨ cDeg m = 1 ∨ cDeg m = 2 := by omega
    rcases hcases with h | h | h <;> simp [h]
  · rw [MvPolynomial.notMem_support_iff.mp hm]; split_ifs <;> simp

omit [CharZero K] in
theorem hasWtCDegLe_cPart {a W C : ℕ} (k : ℕ) {f : MvPolynomial (Fin a) K}
    (hf : HasWtCDegLe W C f) :
    HasWtCDegLe W (min C k) (cPart K k f) := by
  rw [hasWtCDegLe_iff]
  intro m hm
  rw [MvPolynomial.mem_support_iff, coeff_cPart] at hm
  split_ifs at hm with h
  · obtain ⟨hw, hc⟩ := hasWtCDegLe_iff.mp hf m (MvPolynomial.mem_support_iff.mpr hm)
    exact ⟨hw, le_min hc (by omega)⟩
  · exact absurd rfl hm

/-- The `c`-degree-preserving part `A_0` of `A_centered` (eq. (eq:A0-B0-definition)). -/
noncomputable def A0_deriv (a : ℕ) (_ha : 1 ≤ a) :
    Derivation K (MvPolynomial (Fin a) K) (MvPolynomial (Fin a) K) :=
  MvPolynomial.mkDerivation K fun j : Fin a =>
    if j.1 = 0 then MvPolynomial.C (-3 : K)
    else if h2 : 2 ≤ j.1 then -((a - j.1 : ℕ) : K) • MvPolynomial.X ⟨j.1 - 1, by omega⟩
    else 0

omit [CharZero K] in
theorem A0_deriv_X_zero {a : ℕ} (ha : 1 ≤ a) :
    A0_deriv K a ha (MvPolynomial.X ⟨0, by omega⟩) = MvPolynomial.C (-3 : K) := by
  simp [A0_deriv]

omit [CharZero K] in
theorem A0_deriv_X_pos {a : ℕ} (ha : 1 ≤ a) (j : Fin a) (hj : 1 ≤ j.1) :
    A0_deriv K a ha (MvPolynomial.X j) =
      if h2 : 2 ≤ j.1 then -((a - j.1 : ℕ) : K) • MvPolynomial.X ⟨j.1 - 1, by omega⟩ else 0 := by
  simp [A0_deriv, show j.1 ≠ 0 by omega]

/-- The `c`-degree-lowering part `A_1 = A_centered - A_0`. -/
noncomputable def A1_deriv (a : ℕ) (ha : 1 ≤ a) :
    Derivation K (MvPolynomial (Fin a) K) (MvPolynomial (Fin a) K) :=
  A_centered K a ha - A0_deriv K a ha

theorem A_centered_eq_A0_add_A1 {a : ℕ} (ha : 1 ≤ a) (f : MvPolynomial (Fin a) K) :
    A_centered K a ha f = A0_deriv K a ha f + A1_deriv K a ha f := by
  simp [A1_deriv]

theorem A1_deriv_X_zero {a : ℕ} (ha : 1 ≤ a) :
    A1_deriv K a ha (MvPolynomial.X ⟨0, by omega⟩) = 0 := by
  change A_centered K a ha _ - A0_deriv K a ha _ = 0
  rw [A_centered_h, A0_deriv_X_zero, sub_self]

theorem A1_deriv_X_pos {a : ℕ} (ha : 1 ≤ a) (j : Fin a) (hj : 1 ≤ j.1) :
    A1_deriv K a ha (MvPolynomial.X j) =
      ((a * (a - 1).choose j.1 : ℕ) : K) • (MvPolynomial.X ⟨0, by omega⟩) ^ j.1 := by
  change A_centered K a ha _ - A0_deriv K a ha _ = _
  rw [A_centered_X_pos K a ha j hj, A0_deriv_X_pos K ha j hj, add_sub_cancel_left]

theorem A0_B_comm {a : ℕ} (ha : 1 ≤ a) (f : MvPolynomial (Fin a) K) :
    A0_deriv K a ha (B_centered K a ha f) = B_centered K a ha (A0_deriv K a ha f) := by
  have hcomm : ∀ p q,
      A0_deriv K a ha (B_centered K a ha p) = B_centered K a ha (A0_deriv K a ha p) →
      A0_deriv K a ha (B_centered K a ha q) = B_centered K a ha (A0_deriv K a ha q) →
      A0_deriv K a ha (B_centered K a ha (p * q)) =
        B_centered K a ha (A0_deriv K a ha (p * q)) := by
    intro p q hp hq
    simp only [Derivation.leibniz, map_add, smul_eq_mul, hp, hq]
    ring
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p j ih =>
    refine hcomm p (MvPolynomial.X j) ih ?_
    rw [B_centered_eq_pderiv]
    by_cases hj : j.1 = 0
    · have hj' : j = ⟨0, ha⟩ := Fin.ext hj
      subst hj'
      rw [MvPolynomial.pderiv_X_self, A0_deriv_X_zero, Derivation.map_one_eq_zero,
        ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap]
    · have hjpos : 1 ≤ j.1 := by omega
      rw [MvPolynomial.pderiv_X_of_ne (fun h => hj (congrArg Fin.val h)), map_zero,
        A0_deriv_X_pos K ha j hjpos]
      split_ifs with h2
      · rw [Derivation.map_smul, MvPolynomial.pderiv_X_of_ne (fun h => by
          have := congrArg Fin.val h; dsimp at this; omega), smul_zero]
      · simp

theorem cPart_B_centered {a : ℕ} (ha : 1 ≤ a) (k : ℕ) (f : MvPolynomial (Fin a) K) :
    cPart K k (B_centered K a ha f) = B_centered K a ha (cPart K k f) := by
  rw [B_centered_eq_pderiv]
  ext m
  rw [coeff_cPart, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv, coeff_cPart]
  have hc : cDeg (m + Finsupp.single ⟨0, by omega⟩ 1) = cDeg m := by
    rw [cDeg_add, cDeg_single]; simp
  rw [hc]
  split_ifs <;> simp

theorem cPart_A0_deriv {a : ℕ} (ha : 1 ≤ a) (k : ℕ) (f : MvPolynomial (Fin a) K) :
    cPart K k (A0_deriv K a ha f) = A0_deriv K a ha (cPart K k f) := by
  have hmono : ∀ m : Fin a →₀ ℕ,
      cPart K k (A0_deriv K a ha (MvPolynomial.monomial m 1)) =
        A0_deriv K a ha (cPart K k (MvPolynomial.monomial m 1)) := by
    intro m
    have hc_mono : cPart K k (MvPolynomial.monomial m (1 : K)) =
        if cDeg m = k then MvPolynomial.monomial m 1 else 0 := by
      ext d; rw [coeff_cPart, MvPolynomial.coeff_monomial]
      by_cases h1 : cDeg m = k <;> by_cases h2 : m = d <;> simp_all
    rw [hc_mono]
    have hsupp : ∀ d ∈ (A0_deriv K a ha (MvPolynomial.monomial m 1)).support, cDeg d = cDeg m := by
      intro d hd
      rw [deriv_monomial_one] at hd
      have hmem := MvPolynomial.mem_support_iff.mp hd
      rw [MvPolynomial.coeff_sum] at hmem
      obtain ⟨j, _, hjne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmem
      by_cases hmj : m j = 0
      · simp [hmj] at hjne
      · by_cases hj0 : j.1 = 0
        · have hj' : j = ⟨0, ha⟩ := Fin.ext hj0
          subst hj'
          rw [A0_deriv_X_zero, MvPolynomial.coeff_smul, mul_comm, ← MvPolynomial.smul_eq_C_mul,
            MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial] at hjne
          split_ifs at hjne with hdm
          · subst hdm
            have hadd : (m - Finsupp.single ⟨0, by omega⟩ 1) + Finsupp.single ⟨0, by omega⟩ 1 =
              m := by
              ext l; by_cases hl : l = ⟨0, by omega⟩
              · subst hl; simp only [Finsupp.add_apply, Finsupp.tsub_apply,
                  Finsupp.single_eq_same]; omega
              · simp only [Finsupp.add_apply, Finsupp.tsub_apply,
                  Finsupp.single_eq_of_ne hl, Nat.sub_zero, add_zero]
            have := congrArg cDeg hadd
            rw [cDeg_add, cDeg_single] at this; simpa using this
          · simp at hjne
        · rw [A0_deriv_X_pos K ha j (by omega)] at hjne
          split_ifs at hjne with h2
          · rw [mul_smul_comm, smul_smul, MvPolynomial.coeff_smul, MvPolynomial.X,
              MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial] at hjne
            split_ifs at hjne with hdm
            · subst hdm
              have hadd : (m - Finsupp.single j 1) + Finsupp.single j 1 = m := by
                ext l; by_cases hl : l = j
                · subst hl; simp only [Finsupp.add_apply, Finsupp.tsub_apply,
                    Finsupp.single_eq_same]; omega
                · simp only [Finsupp.add_apply, Finsupp.tsub_apply,
                    Finsupp.single_eq_of_ne hl, Nat.sub_zero, add_zero]
              have := congrArg cDeg hadd
              rw [cDeg_add, cDeg_single] at this
              rw [cDeg_add, cDeg_single]
              simp only [show j.1 ≠ 0 by omega, show j.1 - 1 ≠ 0 by omega, ↓reduceIte] at this ⊢
              omega
            · simp at hjne
          · simp at hjne
    ext d
    rw [coeff_cPart]
    split_ifs with h1 h2 h2
    · rfl
    · by_contra hne
      rw [map_zero, AddMonoidAlgebra.coeff_zero] at hne
      have := hsupp d (MvPolynomial.mem_support_iff.mpr hne)
      omega
    · by_contra hne
      have := hsupp d (MvPolynomial.mem_support_iff.mpr (Ne.symm hne))
      omega
    · simp
  conv_lhs => rw [f.as_sum, map_sum]
  conv_rhs => rw [f.as_sum]
  have hsum_c : ∀ (s : Finset (Fin a →₀ ℕ)) (F : (Fin a →₀ ℕ) → MvPolynomial (Fin a) K),
      cPart K k (∑ i ∈ s, F i) = ∑ i ∈ s, cPart K k (F i) := by
    intro s F; ext m; simp only [coeff_cPart, MvPolynomial.coeff_sum]
    split_ifs <;> simp
  rw [hsum_c, hsum_c, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hsm : MvPolynomial.monomial m (f.coeff m) = f.coeff m • MvPolynomial.monomial m 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsm, (A0_deriv K a ha).map_smul, cPart_smul, cPart_smul, (A0_deriv K a ha).map_smul, hmono]

theorem cPart_A1_deriv {a : ℕ} (ha : 1 ≤ a) (k : ℕ) (f : MvPolynomial (Fin a) K) :
    cPart K k (A1_deriv K a ha f) = A1_deriv K a ha (cPart K (k + 1) f) := by
  have hmono : ∀ m : Fin a →₀ ℕ,
      cPart K k (A1_deriv K a ha (MvPolynomial.monomial m 1)) =
        A1_deriv K a ha (cPart K (k + 1) (MvPolynomial.monomial m 1)) := by
    intro m
    have hc_mono : cPart K (k + 1) (MvPolynomial.monomial m (1 : K)) =
        if cDeg m = k + 1 then MvPolynomial.monomial m 1 else 0 := by
      ext d; rw [coeff_cPart, MvPolynomial.coeff_monomial]
      by_cases h1 : cDeg m = k + 1 <;> by_cases h2 : m = d <;> simp_all
    rw [hc_mono]
    have hsupp : ∀ d ∈ (A1_deriv K a ha (MvPolynomial.monomial m 1)).support,
        cDeg d + 1 = cDeg m := by
      intro d hd
      rw [deriv_monomial_one] at hd
      have hmem := MvPolynomial.mem_support_iff.mp hd
      rw [MvPolynomial.coeff_sum] at hmem
      obtain ⟨j, _, hjne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmem
      by_cases hmj : m j = 0
      · simp [hmj] at hjne
      · by_cases hj0 : j.1 = 0
        · have hj' : j = ⟨0, ha⟩ := Fin.ext hj0
          subst hj'; rw [A1_deriv_X_zero] at hjne; simp at hjne
        · rw [A1_deriv_X_pos K ha j (by omega), mul_smul_comm, smul_smul,
            MvPolynomial.coeff_smul, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial] at hjne
          split_ifs at hjne with hdm
          · subst hdm
            have hadd : (m - Finsupp.single j 1) + Finsupp.single j 1 = m := by
              ext l; by_cases hl : l = j
              · subst hl; simp only [Finsupp.add_apply, Finsupp.tsub_apply,
                  Finsupp.single_eq_same]; omega
              · simp only [Finsupp.add_apply, Finsupp.tsub_apply,
                  Finsupp.single_eq_of_ne hl, Nat.sub_zero, add_zero]
            have := congrArg cDeg hadd
            rw [cDeg_add, cDeg_single] at this
            rw [cDeg_add, cDeg_single]
            simp only [show j.1 ≠ 0 by omega, ↓reduceIte, add_zero] at this ⊢
            exact this
          · simp at hjne
    ext d
    rw [coeff_cPart]
    split_ifs with h1 h2 h2
    · rfl
    · by_contra hne
      rw [map_zero, AddMonoidAlgebra.coeff_zero] at hne
      have := hsupp d (MvPolynomial.mem_support_iff.mpr hne)
      omega
    · by_contra hne
      have := hsupp d (MvPolynomial.mem_support_iff.mpr (Ne.symm hne))
      omega
    · simp
  conv_lhs => rw [f.as_sum, map_sum]
  conv_rhs => rw [f.as_sum]
  have hsum_c : ∀ (s : Finset (Fin a →₀ ℕ)) (j : ℕ) (F : (Fin a →₀ ℕ) → MvPolynomial (Fin a) K),
      cPart K j (∑ i ∈ s, F i) = ∑ i ∈ s, cPart K j (F i) := by
    intro s j F; ext m; simp only [coeff_cPart, MvPolynomial.coeff_sum]
    split_ifs <;> simp
  rw [hsum_c, hsum_c, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hsm : MvPolynomial.monomial m (f.coeff m) = f.coeff m • MvPolynomial.monomial m 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsm, (A1_deriv K a ha).map_smul, cPart_smul, cPart_smul, (A1_deriv K a ha).map_smul, hmono]

omit [CharZero K] in
theorem cPart_two_eq_zero_of_le_two {a W : ℕ} (_ha : 1 ≤ a) {f : MvPolynomial (Fin a) K}
    (hf : HasWtCDegLe W 2 f) :
    cPart K 3 f = 0 := by
  ext m
  rw [coeff_cPart, AddMonoidAlgebra.coeff_zero]
  split_ifs with h
  · by_contra hne
    have := (hasWtCDegLe_iff.mp hf m (MvPolynomial.mem_support_iff.mpr hne)).2
    omega
  · rfl

/-- The `cDeg = 2` component of `(A^2 + 3 B A + 2 B^2) Δ` is `(A_0 + B_0)(A_0 + 2 B_0) Δ^{(2)}`. -/
theorem cPart_two_x3_op {a W : ℕ} (ha : 1 ≤ a) (hW : 1 ≤ W) {Δ : MvPolynomial (Fin a) K}
    (hΔ : HasWtCDegLe W 2 Δ) :
    cPart K 2 (A_centered K a ha (A_centered K a ha Δ) +
        (3 : K) • B_centered K a ha (A_centered K a ha Δ) +
        (2 : K) • B_centered K a ha (B_centered K a ha Δ)) =
      (A0_deriv K a ha + B_centered K a ha)
        ((A0_deriv K a ha + (2 : K) • B_centered K a ha) (cPart K 2 Δ)) := by
  have hA_c2 : ∀ f : MvPolynomial (Fin a) K, HasWtCDegLe W 2 f →
      cPart K 2 (A_centered K a ha f) = A0_deriv K a ha (cPart K 2 f) := by
    intro f hf
    rw [A_centered_eq_A0_add_A1, cPart_add, cPart_A0_deriv, cPart_A1_deriv,
      cPart_two_eq_zero_of_le_two K ha hf, map_zero, add_zero]
  have hAΔ_le : HasWtCDegLe (W - 1) 2 (A_centered K a ha Δ) :=
    (hasWtCDegLe_A_centered K ha hΔ).2 hW
  have hA_c2' : cPart K 2 (A_centered K a ha (A_centered K a ha Δ)) =
      A0_deriv K a ha (A0_deriv K a ha (cPart K 2 Δ)) := by
    rw [A_centered_eq_A0_add_A1, cPart_add, cPart_A0_deriv, cPart_A1_deriv,
      cPart_two_eq_zero_of_le_two K ha hAΔ_le, map_zero, add_zero, hA_c2 Δ hΔ]
  rw [cPart_add, cPart_add, cPart_smul, cPart_smul, hA_c2', cPart_B_centered, hA_c2 Δ hΔ,
    cPart_B_centered, cPart_B_centered]
  change A0_deriv K a ha (A0_deriv K a ha (cPart K 2 Δ)) +
      (3 : K) • B_centered K a ha (A0_deriv K a ha (cPart K 2 Δ)) +
      (2 : K) • B_centered K a ha (B_centered K a ha (cPart K 2 Δ)) =
    A0_deriv K a ha (A0_deriv K a ha (cPart K 2 Δ) +
        (2 : K) • B_centered K a ha (cPart K 2 Δ)) +
      B_centered K a ha (A0_deriv K a ha (cPart K 2 Δ) +
        (2 : K) • B_centered K a ha (cPart K 2 Δ))
  simp only [map_add, Derivation.map_smul, A0_B_comm K ha]
  module

end TransgressionUniqueAux

end Papers.arxiv_2609_18692
