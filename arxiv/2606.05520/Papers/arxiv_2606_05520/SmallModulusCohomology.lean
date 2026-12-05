module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Guccione, Juan José Guccione,
   Christian Valqui, "Cohomology of Trivial Linear Cycle Sets", arXiv:2606.05520 (v1),
   https://arxiv.org/abs/2606.05520. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05520.EndomorphismReduction

import Mathlib.Data.Nat.Factorization.Basic

/-!
# Small-Modulus Prime-Power Cohomology (Subsection 2.1)

This module formalizes Subsection 2.1 of `arXiv:2606.05520v1`, computing the second cohomology
group $H^2_{\blackdiamond,\Yleft}(\mathbb{Z}_{p^\eta}, \mathbb{Z}_{p^r})$ and an explicit
complete family of $2$-cocycle representatives modulo coboundaries in the small-modulus regime
$r \le \eta$ (for odd prime $p$) or $r \le \min(2, \eta)$ (for $p = 2$). All declarations are
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_05520.action_subsec21`,
  `Papers.arxiv_2606_05520.fCocycle_subsec21`,
  `Papers.arxiv_2606_05520.fCocycle_subsec21_nat`: binomial action expansion and Spivey
  $2$-cocycle formula in the small-modulus regime.
- `Papers.arxiv_2606_05520.T1Zp_eq_one_sub_mul_subsec21`,
  `Papers.arxiv_2606_05520.T1Zp_eq_subsec21`,
  `Papers.arxiv_2606_05520.SZp_eq_subsec21`,
  `Papers.arxiv_2606_05520.normElem_add_weighted_sum_eq_zero_subsec21`,
  `Papers.arxiv_2606_05520.T2Zp_eq_neg_mul_subsec21`,
  `Papers.arxiv_2606_05520.T2Zp_eq_subsec21`,
  `Papers.arxiv_2606_05520.mem_ker_inf_iff_subsec21`,
  `Papers.arxiv_2606_05520.ker_inf_eq_subsec21`,
  `Papers.arxiv_2606_05520.mem_range_SZp_iff_subsec21`,
  `Papers.arxiv_2606_05520.range_SZp_eq_subsec21`: simplified formulas for $T_1, T_2, S$,
  binomial vanishing of the $f_0$-coefficient of $T_2$, and explicit descriptions of
  $\ker T_1 \cap \ker T_2$ and $\mathrm{Im}(S)$.
- `Papers.arxiv_2606_05520.paramSet21`,
  `Papers.arxiv_2606_05520.mem_paramSet21_iff`,
  `Papers.arxiv_2606_05520.mem_ker_of_mem_paramSet21`,
  `Papers.arxiv_2606_05520.theorem_prop_4_10`: complete irredundant coset representative
  family parameterizing $2$-cocycles modulo coboundaries.
- `Papers.arxiv_2606_05520.remark_reducciones_a_eq_one`,
  `Papers.arxiv_2606_05520.remark_reducciones_a_eq_one_nat`: simplified action and $2$-cocycle
  formulas when $a = 1$.
- `Papers.arxiv_2606_05520.h2ModelZpEquiv_directSum_subsec21`,
  `Papers.arxiv_2606_05520.h2ModelZpEquivSubsec21`,
  `Papers.arxiv_2606_05520.natCard_h2ModelZp_subsec21`: explicit additive isomorphisms
  identifying $H^2$ with
  $\mathbb{Z}/p^{\min(u + 1, \beta)}\mathbb{Z} \times \mathbb{Z}/p^q\mathbb{Z}$ and its
  cardinality.

## Source correspondence

- `cohomology_of_trivial_linear_cycle_sets_03_06_2026.tex`:
  - Subsection 2.1, equation `(2.3)`: `action_subsec21`.
  - Subsection 2.1, equation `(2.4)`: `fCocycle_subsec21`,
    `fCocycle_subsec21_nat`.
  - Subsection 2.1, proof of Theorem `\label{prop 4.10}` and equation `(2.5)`:
    `T1Zp_eq_one_sub_mul_subsec21`, `T1Zp_eq_subsec21`,
    `SZp_eq_subsec21`, `normElem_add_weighted_sum_eq_zero_subsec21`, `T2Zp_eq_neg_mul_subsec21`,
    `T2Zp_eq_subsec21`, `mem_ker_inf_iff_subsec21`, `ker_inf_eq_subsec21`,
    `mem_range_SZp_iff_subsec21`, `range_SZp_eq_subsec21`, `h2ModelZpEquiv_directSum_subsec21`.
  - Theorem `\label{prop 4.10}`: `paramSet21`, `mem_paramSet21_iff`,
    `mem_ker_of_mem_paramSet21`, `theorem_prop_4_10`.
  - Remark `\label{reducciones para f, etc si a=1}`: `remark_reducciones_a_eq_one`,
    `remark_reducciones_a_eq_one_nat`.
  - Remark on $H^2$ group structure (lines 694–698): `h2ModelZpEquivSubsec21`,
    `natCard_h2ModelZp_subsec21`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_05520

/-! ### Action and $2$-cocycle formulas in the small-modulus regime -/

private lemma fCocycle_mulEnd_eq_raw_sum {p η r : ℕ} (a b f₀ : ZMod (p ^ r))
    (h h' : ZMod (p ^ η)) :
    fCocycle (p ^ η) (mulEnd a) (mulEnd b) f₀ h h' =
      (∑ j ∈ Finset.range h.val, a ^ j * f₀ * (h'.val : ZMod (p ^ r))) +
        (∑ j ∈ Finset.range h.val, (j : ZMod (p ^ r)) * b * a ^ j * f₀ *
          (h'.val : ZMod (p ^ r))) := by
  rw [fCocycle_apply, ← cocycle_raw_sum_eq a b f₀ h.val h'.val]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mulEnd_pow, mulEnd_apply, nsmul_eq_mul, Nat.sub_right_comm]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mulEnd_pow, mulEnd_apply, mulEnd_apply, nsmul_eq_mul, Nat.cast_mul]

/-- Binomial action formula in the small-modulus regime: writing $a = 1 + p^{u + 1} s$,
$a^h y = \sum_{i = 0}^h \binom{h}{i} (p^{u + 1} s)^i y$ in $\mathbb{Z}/p^r\mathbb{Z}$. -/
theorem action_subsec21 {p η r : ℕ} [Fact p.Prime] (hreg : IsSubsec21Regime p η r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (h : ℕ) (y : ZMod (p ^ r)) :
    a ^ h * y = ∑ i ∈ Finset.range (h + 1),
      (Nat.choose h i : ZMod (p ^ r)) *
        ((p : ZMod (p ^ r)) ^ (uParam21 p r a + 1) * (sUnit21 p r a : ZMod (p ^ r))) ^ i * y := by
  have ha := (isAdmissiblePrimePowerPair_iff.mp hadm).1
  conv_lhs => rw [a_eq_one_add_pow_uParam21_mul_sUnit21 hreg ha]
  rw [one_add_pow_mul_eq_sum]

/-- Explicit Spivey expansion of the cyclic $2$-cocycle $f_{f_0}(h, h')$ in the small-modulus
regime for $h, h' \in \mathbb{Z}/p^\eta\mathbb{Z}$. -/
theorem fCocycle_subsec21 {p η r : ℕ} [Fact p.Prime] (hreg : IsSubsec21Regime p η r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (f₀ : ZMod (p ^ r)) (h h' : ZMod (p ^ η)) :
    fCocycle (p ^ η) (mulEnd a) (mulEnd b) f₀ h h' =
      (∑ l ∈ Finset.range h.val,
        (Nat.choose h.val (l + 1) : ZMod (p ^ r)) *
          ((p : ZMod (p ^ r)) ^ (uParam21 p r a + 1) * (sUnit21 p r a : ZMod (p ^ r))) ^ l *
          f₀ * (h'.val : ZMod (p ^ r))) +
      (p : ZMod (p ^ r)) ^ betaParam p r b * (kPrimeUnit p r b : ZMod (p ^ r)) *
        ∑ l ∈ Finset.range h.val,
          (((h.val : ZMod (p ^ r)) - 1) * (Nat.choose h.val (l + 1) : ZMod (p ^ r)) -
            (Nat.choose h.val (l + 2) : ZMod (p ^ r))) *
          ((p : ZMod (p ^ r)) ^ (uParam21 p r a + 1) * (sUnit21 p r a : ZMod (p ^ r))) ^ l *
          f₀ * (h'.val : ZMod (p ^ r)) := by
  have ha := (isAdmissiblePrimePowerPair_iff.mp hadm).1
  rw [fCocycle_mulEnd_eq_raw_sum]
  conv_lhs => rw [a_eq_one_add_pow_uParam21_mul_sUnit21 hreg ha]
  rw [spivey_cocycle_sum_eq, b_eq_pow_betaParam_mul_kPrimeUnit]

/-- Natural-number form of the Spivey $2$-cocycle expansion for $0 \le h, h' < p^\eta$. -/
theorem fCocycle_subsec21_nat {p η r : ℕ} [Fact p.Prime] (hreg : IsSubsec21Regime p η r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (f₀ : ZMod (p ^ r)) {h h' : ℕ} (hh : h < p ^ η) (hh' : h' < p ^ η) :
    fCocycle (p ^ η) (mulEnd a) (mulEnd b) f₀ (h : ZMod (p ^ η)) (h' : ZMod (p ^ η)) =
      (∑ l ∈ Finset.range h,
        (Nat.choose h (l + 1) : ZMod (p ^ r)) *
          ((p : ZMod (p ^ r)) ^ (uParam21 p r a + 1) * (sUnit21 p r a : ZMod (p ^ r))) ^ l *
          f₀ * (h' : ZMod (p ^ r))) +
      (p : ZMod (p ^ r)) ^ betaParam p r b * (kPrimeUnit p r b : ZMod (p ^ r)) *
        ∑ l ∈ Finset.range h,
          (((h : ZMod (p ^ r)) - 1) * (Nat.choose h (l + 1) : ZMod (p ^ r)) -
            (Nat.choose h (l + 2) : ZMod (p ^ r))) *
          ((p : ZMod (p ^ r)) ^ (uParam21 p r a + 1) * (sUnit21 p r a : ZMod (p ^ r))) ^ l *
          f₀ * (h' : ZMod (p ^ r)) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ η) := ⟨pow_ne_zero η hp.ne_zero⟩
  simpa only [ZMod.val_natCast_of_lt hh, ZMod.val_natCast_of_lt hh'] using
    fCocycle_subsec21 hreg hadm f₀ (h : ZMod (p ^ η)) (h' : ZMod (p ^ η))

/-! ### Operator simplifications, binomial vanishing, and kernel/image formulas -/

private lemma natCast_pow_eta_eq_zero {p η r : ℕ} (hreg : IsSubsec21Regime p η r) :
    ((p ^ η : ℕ) : ZMod (p ^ r)) = 0 :=
  (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow p hreg.r_le_eta)

/-- In the small-modulus regime ($r \le \eta$), $T_1(\gamma, f_0) = (1 - a)\gamma$. -/
theorem T1Zp_eq_one_sub_mul_subsec21 {p η r : ℕ} (hreg : IsSubsec21Regime p η r)
    (a γ f₀ : ZMod (p ^ r)) :
    T1Zp p η r a (γ, f₀) = (1 - a) * γ := by
  rw [T1Zp_apply, natCast_pow_eta_eq_zero hreg, zero_mul, zero_add]

/-- In the small-modulus regime, $T_1(\gamma, f_0) = -(p^{u + 1} s)\gamma$. -/
theorem T1Zp_eq_subsec21 {p η r : ℕ} [Fact p.Prime] (hreg : IsSubsec21Regime p η r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (γ f₀ : ZMod (p ^ r)) :
    T1Zp p η r a (γ, f₀) =
      -((p : ZMod (p ^ r)) ^ (uParam21 p r a + 1) * (sUnit21 p r a : ZMod (p ^ r))) * γ := by
  have ha := (isAdmissiblePrimePowerPair_iff.mp hadm).1
  rw [T1Zp_eq_one_sub_mul_subsec21 hreg]
  conv_lhs => rw [a_eq_one_add_pow_uParam21_mul_sUnit21 hreg ha]
  ring

/-- In the small-modulus regime, $S(t) = (0, p^q k'' t)$. -/
theorem SZp_eq_subsec21 {p η r : ℕ} [Fact p.Prime] (hreg : IsSubsec21Regime p η r)
    (a b t : ZMod (p ^ r)) :
    SZp p η r a b t =
      (0, (p : ZMod (p ^ r)) ^ qParam p r a b * (kDoublePrimeUnit p r a b : ZMod (p ^ r)) * t) := by
  rw [SZp_apply, natCast_pow_eta_eq_zero hreg, zero_mul, ba_add_a_sub_one_eq]

private lemma add_one_le_two_pow (t : ℕ) : t + 1 ≤ 2 ^ t := by
  induction t with
  | zero => decide
  | succ t ih =>
    have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    rw [pow_succ']
    omega

private lemma choose_prime_pow_mul_pow_eq_zero {p η r l : ℕ} (hp : p.Prime)
    (hrη : r ≤ η) :
    (Nat.choose (p ^ η) (l + 1) : ZMod (p ^ r)) * (p : ZMod (p ^ r)) ^ l = 0 := by
  rcases lt_or_ge l (p ^ η) with hl | hl
  · have hsucc_ne : l + 1 ≠ 0 := Nat.succ_ne_zero l
    set t := (l + 1).factorization p
    set v := ordCompl[p] (l + 1)
    have hw : l + 1 = p ^ t * v := (Nat.ordProj_mul_ordCompl_eq_self (l + 1) p).symm
    have hv : ¬ p ∣ v := Nat.not_dvd_ordCompl hp hsucc_ne
    have hv_pos : 1 ≤ v := Nat.pos_of_ne_zero fun hv0 ↦ hv (hv0 ▸ dvd_zero p)
    have hpt_le : p ^ t ≤ l + 1 := by
      calc p ^ t = p ^ t * 1 := (mul_one _).symm
        _ ≤ p ^ t * v := Nat.mul_le_mul_left _ hv_pos
        _ = l + 1 := hw.symm
    have ht_le_l : t ≤ l := by
      have h2 : t + 1 ≤ 2 ^ t := add_one_le_two_pow t
      have h2p : 2 ^ t ≤ p ^ t := Nat.pow_le_pow_left hp.two_le t
      omega
    have ht_le_eta : t ≤ η := by
      by_contra hlt
      have hgt : η < t := not_le.mp hlt
      have hpow_lt : p ^ η < p ^ t := Nat.pow_lt_pow_right hp.one_lt hgt
      omega
    have hdvd_choose : p ^ (η - t) ∣ Nat.choose (p ^ η) (l + 1) :=
      remark_valuacion_de_p_en_combinatorio hp hw (mul_one (p ^ η)).symm hv hp.not_dvd_one
        ht_le_eta
    have hdvd_prod : p ^ (η - t + l) ∣ Nat.choose (p ^ η) (l + 1) * p ^ l := by
      rw [pow_add]
      exact Nat.mul_dvd_mul_right hdvd_choose (p ^ l)
    have hdvd_r : p ^ r ∣ Nat.choose (p ^ η) (l + 1) * p ^ l :=
      dvd_trans (pow_dvd_pow p (by omega : r ≤ η - t + l)) hdvd_prod
    rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact hdvd_r
  · rw [Nat.choose_eq_zero_of_lt (by omega : p ^ η < l + 1), Nat.cast_zero, zero_mul]

/-- In the small-modulus regime, the $f_0$-coefficient in $T_2$ vanishes identically:
$N(a) + b \sum_{j = 1}^{p^\eta - 1} j a^j = 0$ in $\mathbb{Z}/p^r\mathbb{Z}$. -/
theorem normElem_add_weighted_sum_eq_zero_subsec21 {p η r : ℕ} [Fact p.Prime]
    (hreg : IsSubsec21Regime p η r) {a b : ZMod (p ^ r)}
    (hadm : IsAdmissiblePrimePowerPair p η r a b) :
    normElem p η r a + b * ∑ j ∈ Finset.Ico 1 (p ^ η), (j : ZMod (p ^ r)) * a ^ j = 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨ha, _, hb2⟩ := isAdmissiblePrimePowerPair_iff.mp hadm
  set k : ZMod (p ^ r) :=
    (p : ZMod (p ^ r)) ^ uParam21 p r a * (sUnit21 p r a : ZMod (p ^ r))
  have ha_eq : a = 1 + (p : ZMod (p ^ r)) * k := by
    rw [a_eq_one_add_pow_uParam21_mul_sUnit21 hreg ha]
    dsimp [k]
    rw [pow_succ']
    ring
  have hrew : normElem p η r a + b * ∑ j ∈ Finset.Ico 1 (p ^ η), (j : ZMod (p ^ r)) * a ^ j =
      (∑ j ∈ Finset.range (p ^ η), (1 + (p : ZMod (p ^ r)) * k) ^ j * (1 : ZMod (p ^ r)) *
        ((1 : ℕ) : ZMod (p ^ r))) +
      (∑ j ∈ Finset.range (p ^ η), (j : ZMod (p ^ r)) * b *
        (1 + (p : ZMod (p ^ r)) * k) ^ j * (1 : ZMod (p ^ r)) * ((1 : ℕ) : ZMod (p ^ r))) := by
    rw [normElem_apply, ha_eq]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ by simp
    · have hsum : ∑ j ∈ Finset.Ico 1 (p ^ η), (j : ZMod (p ^ r)) *
          (1 + (p : ZMod (p ^ r)) * k) ^ j =
          ∑ j ∈ Finset.range (p ^ η), (j : ZMod (p ^ r)) * (1 + (p : ZMod (p ^ r)) * k) ^ j := by
        simpa only [nsmul_eq_mul] using
          sum_Ico_one_nsmul_eq_sum_range (p ^ η) (fun j ↦ (1 + (p : ZMod (p ^ r)) * k) ^ j)
      rw [hsum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by simp; ring
  rw [hrew, spivey_cocycle_sum_eq ((p : ZMod (p ^ r)) * k) b 1 (p ^ η) 1]
  have hsum1 : ∑ l ∈ Finset.range (p ^ η),
      (Nat.choose (p ^ η) (l + 1) : ZMod (p ^ r)) *
        ((p : ZMod (p ^ r)) * k) ^ l * 1 * ((1 : ℕ) : ZMod (p ^ r)) = 0 := by
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [mul_pow, Nat.cast_one, mul_one, mul_one, ← mul_assoc,
      choose_prime_pow_mul_pow_eq_zero hp hreg.r_le_eta, zero_mul]
  have hβ1 : 1 ≤ betaParam p r b := one_le_betaParam hp hreg.one_le_r hb2
  have hb_eq : b = (p : ZMod (p ^ r)) ^ (betaParam p r b - 1) *
      (kPrimeUnit p r b : ZMod (p ^ r)) * (p : ZMod (p ^ r)) := by
    conv_lhs => rw [← b_eq_pow_betaParam_mul_kPrimeUnit b]
    calc (p : ZMod (p ^ r)) ^ betaParam p r b * (kPrimeUnit p r b : ZMod (p ^ r))
        = (p : ZMod (p ^ r)) ^ (betaParam p r b - 1 + 1) * (kPrimeUnit p r b : ZMod (p ^ r)) := by
          rw [Nat.sub_add_cancel hβ1]
      _ = (p : ZMod (p ^ r)) ^ (betaParam p r b - 1) * (kPrimeUnit p r b : ZMod (p ^ r)) *
          (p : ZMod (p ^ r)) := by rw [pow_succ]; ring
  have hsum2 : b * ∑ l ∈ Finset.range (p ^ η),
      (((p ^ η : ℕ) - (1 : ZMod (p ^ r))) * (Nat.choose (p ^ η) (l + 1) : ZMod (p ^ r)) -
        (Nat.choose (p ^ η) (l + 2) : ZMod (p ^ r))) *
        ((p : ZMod (p ^ r)) * k) ^ l * 1 * ((1 : ℕ) : ZMod (p ^ r)) = 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have h1 : (Nat.choose (p ^ η) (l + 1) : ZMod (p ^ r)) * (p : ZMod (p ^ r)) ^ l = 0 :=
      choose_prime_pow_mul_pow_eq_zero hp hreg.r_le_eta
    have h2 : (Nat.choose (p ^ η) (l + 2) : ZMod (p ^ r)) * (p : ZMod (p ^ r)) ^ (l + 1) = 0 :=
      choose_prime_pow_mul_pow_eq_zero (l := l + 1) hp hreg.r_le_eta
    have hterm1 : b * (((p ^ η : ℕ) - (1 : ZMod (p ^ r))) *
        (Nat.choose (p ^ η) (l + 1) : ZMod (p ^ r)) * ((p : ZMod (p ^ r)) * k) ^ l) = 0 := by
      rw [mul_pow]
      calc b * (((p ^ η : ℕ) - (1 : ZMod (p ^ r))) * (Nat.choose (p ^ η) (l + 1) : ZMod (p ^ r)) *
            ((p : ZMod (p ^ r)) ^ l * k ^ l))
          = b * (((p ^ η : ℕ) - (1 : ZMod (p ^ r))) * k ^ l) *
            ((Nat.choose (p ^ η) (l + 1) : ZMod (p ^ r)) * (p : ZMod (p ^ r)) ^ l) := by ring
        _ = 0 := by rw [h1, mul_zero]
    have hterm2 : b * ((Nat.choose (p ^ η) (l + 2) : ZMod (p ^ r)) *
        ((p : ZMod (p ^ r)) * k) ^ l) = 0 := by
      rw [mul_pow, hb_eq]
      calc (p : ZMod (p ^ r)) ^ (betaParam p r b - 1) * (kPrimeUnit p r b : ZMod (p ^ r)) *
            (p : ZMod (p ^ r)) *
            ((Nat.choose (p ^ η) (l + 2) : ZMod (p ^ r)) * ((p : ZMod (p ^ r)) ^ l * k ^ l))
          = (p : ZMod (p ^ r)) ^ (betaParam p r b - 1) * (kPrimeUnit p r b : ZMod (p ^ r)) *
            k ^ l * ((Nat.choose (p ^ η) (l + 2) : ZMod (p ^ r)) *
              (p : ZMod (p ^ r)) ^ (l + 1)) := by rw [pow_succ']; ring
        _ = 0 := by rw [h2, mul_zero]
    calc b * ((((p ^ η : ℕ) - (1 : ZMod (p ^ r))) * (Nat.choose (p ^ η) (l + 1) : ZMod (p ^ r)) -
            (Nat.choose (p ^ η) (l + 2) : ZMod (p ^ r))) * ((p : ZMod (p ^ r)) * k) ^ l * 1 *
            ((1 : ℕ) : ZMod (p ^ r)))
        = b * (((p ^ η : ℕ) - (1 : ZMod (p ^ r))) * (Nat.choose (p ^ η) (l + 1) : ZMod (p ^ r)) *
            ((p : ZMod (p ^ r)) * k) ^ l) -
          b * ((Nat.choose (p ^ η) (l + 2) : ZMod (p ^ r)) * ((p : ZMod (p ^ r)) * k) ^ l) := by
          simp only [Nat.cast_one, mul_one]; ring
      _ = 0 := by rw [hterm1, hterm2, sub_self]
  rw [hsum1, hsum2, add_zero]

/-- In the small-modulus regime, $T_2(\gamma, f_0) = -b\gamma$. -/
theorem T2Zp_eq_neg_mul_subsec21 {p η r : ℕ} [Fact p.Prime] (hreg : IsSubsec21Regime p η r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (γ f₀ : ZMod (p ^ r)) :
    T2Zp p η r a b (γ, f₀) = -b * γ := by
  rw [T2Zp_apply]
  have hfac : b * (∑ j ∈ Finset.Ico 1 (p ^ η), (j : ZMod (p ^ r)) * (a ^ j * f₀)) +
      normElem p η r a * f₀ =
      (normElem p η r a + b * ∑ j ∈ Finset.Ico 1 (p ^ η), (j : ZMod (p ^ r)) * a ^ j) * f₀ := by
    rw [add_mul, mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfac, normElem_add_weighted_sum_eq_zero_subsec21 hreg hadm, zero_mul, zero_sub, neg_mul]

/-- In the small-modulus regime, $T_2(\gamma, f_0) = -(p^\beta k')\gamma$. -/
theorem T2Zp_eq_subsec21 {p η r : ℕ} [Fact p.Prime] (hreg : IsSubsec21Regime p η r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (γ f₀ : ZMod (p ^ r)) :
    T2Zp p η r a b (γ, f₀) =
      -((p : ZMod (p ^ r)) ^ betaParam p r b * (kPrimeUnit p r b : ZMod (p ^ r))) * γ := by
  rw [T2Zp_eq_neg_mul_subsec21 hreg hadm, b_eq_pow_betaParam_mul_kPrimeUnit]

private lemma pow_mul_unit_mul_eq_zero_iff {p r e : ℕ} (hp : p.Prime) (he : e ≤ r)
    (u : (ZMod (p ^ r))ˣ) (x : ZMod (p ^ r)) :
    -((p : ZMod (p ^ r)) ^ e * (u : ZMod (p ^ r))) * x = 0 ↔ r - e ≤ ZMod.pVal p r x := by
  have h1 : -((p : ZMod (p ^ r)) ^ e * (u : ZMod (p ^ r))) * x = 0 ↔
      (u : ZMod (p ^ r)) * (((p ^ e : ℕ) : ZMod (p ^ r)) * x) = 0 := by
    rw [neg_mul, neg_eq_zero, Nat.cast_pow]
    exact iff_of_eq (congrArg (· = 0) (by ring))
  rw [h1, u.isUnit.mul_right_eq_zero]
  have hsub : r - (r - e) = e := by omega
  simpa only [hsub] using ZMod.pow_mul_eq_zero_iff_le_pVal hp (Nat.sub_le r e) x

/-- Valuation characterization of $\ker T_1 \cap \ker T_2$ in the small-modulus regime:
$(\gamma, f_0) \in \ker T_1 \cap \ker T_2 \iff
r - \min(u + 1, \beta) \le \mathrm{pVal}_{p, r}(\gamma)$. -/
theorem mem_ker_inf_iff_subsec21 {p η r : ℕ} [Fact p.Prime] (hreg : IsSubsec21Regime p η r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    (x : ZMod (p ^ r) × ZMod (p ^ r)) :
    x ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker ↔
      r - min (uParam21 p r a + 1) (betaParam p r b) ≤ ZMod.pVal p r x.1 := by
  have hp : p.Prime := Fact.out
  have hu_le : uParam21 p r a + 1 ≤ r := by
    have := uParam21_le_r_sub_one hp a
    have := hreg.one_le_r
    omega
  have hβ_le : betaParam p r b ≤ r := betaParam_le_r hp b
  rw [AddSubgroup.mem_inf, AddMonoidHom.mem_ker, AddMonoidHom.mem_ker,
    T1Zp_eq_subsec21 hreg hadm x.1 x.2, T2Zp_eq_subsec21 hreg hadm x.1 x.2,
    pow_mul_unit_mul_eq_zero_iff hp hu_le (sUnit21 p r a) x.1,
    pow_mul_unit_mul_eq_zero_iff hp hβ_le (kPrimeUnit p r b) x.1]
  omega

/-- Subgroup characterization of $\ker T_1 \cap \ker T_2$ in the small-modulus regime:
$\ker T_1 \cap \ker T_2 = p^{r - \min(u + 1, \beta)}\mathbb{Z}/p^r\mathbb{Z} \times
\mathbb{Z}/p^r\mathbb{Z}$. -/
theorem ker_inf_eq_subsec21 {p η r : ℕ} [Fact p.Prime] (hreg : IsSubsec21Regime p η r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b) :
    (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker =
      (AddSubgroup.zmultiples
        ((p ^ (r - min (uParam21 p r a + 1) (betaParam p r b)) : ℕ) : ZMod (p ^ r))).prod ⊤ := by
  have hp : p.Prime := Fact.out
  ext x
  rw [mem_ker_inf_iff_subsec21 hreg hadm, AddSubgroup.mem_prod,
    ZMod.mem_zmultiples_pow_iff_le_pVal hp (Nat.sub_le r _), and_iff_left (AddSubgroup.mem_top _)]

/-- Valuation characterization of $\mathrm{Im}(S)$ in the small-modulus regime:
$(\gamma, f_0) \in \mathrm{Im}(S) \iff \gamma = 0 \wedge q \le \mathrm{pVal}_{p, r}(f_0)$. -/
theorem mem_range_SZp_iff_subsec21 {p η r : ℕ} [Fact p.Prime] (hreg : IsSubsec21Regime p η r)
    (a b : ZMod (p ^ r)) (x : ZMod (p ^ r) × ZMod (p ^ r)) :
    x ∈ (SZp p η r a b).range ↔ x.1 = 0 ∧ qParam p r a b ≤ ZMod.pVal p r x.2 := by
  have hp : p.Prime := Fact.out
  have hq_le : qParam p r a b ≤ r := qParam_le_r hp a b
  rw [AddMonoidHom.mem_range, ← ZMod.pow_dvd_iff_le_pVal hp hq_le x.2]
  constructor
  · rintro ⟨t, ht⟩
    rw [SZp_eq_subsec21 hreg] at ht
    refine ⟨(congrArg Prod.fst ht).symm, (kDoublePrimeUnit p r a b : ZMod (p ^ r)) * t, ?_⟩
    have h2 := (congrArg Prod.snd ht).symm
    rw [h2, Nat.cast_pow, mul_assoc]
  · rintro ⟨hx1, ⟨t', ht'⟩⟩
    refine ⟨((kDoublePrimeUnit p r a b)⁻¹ : (ZMod (p ^ r))ˣ) * t', ?_⟩
    rw [SZp_eq_subsec21 hreg]
    ext
    · exact hx1.symm
    · rw [ht', Nat.cast_pow, mul_assoc, ← mul_assoc (kDoublePrimeUnit p r a b : ZMod (p ^ r)),
        Units.mul_inv, one_mul]

/-- Subgroup characterization of $\mathrm{Im}(S)$ in the small-modulus regime:
$\mathrm{Im}(S) = \{0\} \times p^q \mathbb{Z}/p^r\mathbb{Z}$. -/
theorem range_SZp_eq_subsec21 {p η r : ℕ} [Fact p.Prime] (hreg : IsSubsec21Regime p η r)
    (a b : ZMod (p ^ r)) :
    (SZp p η r a b).range =
      (⊥ : AddSubgroup (ZMod (p ^ r))).prod
        (AddSubgroup.zmultiples ((p ^ qParam p r a b : ℕ) : ZMod (p ^ r))) := by
  have hp : p.Prime := Fact.out
  ext x
  rw [mem_range_SZp_iff_subsec21 hreg, AddSubgroup.mem_prod, AddSubgroup.mem_bot,
    ZMod.mem_zmultiples_pow_iff_le_pVal hp (qParam_le_r hp a b)]

/-! ### Complete coset representative family (Theorem 2.3) -/

/-- Parameter set of pairs $(\gamma, f_0) = (p^{r - \min(u + 1, \beta)} z_1, z_2)$ with
$0 \le z_1 < p^{\min(u + 1, \beta)}$ and $0 \le z_2 < p^q$ in $\mathbb{Z}/p^r\mathbb{Z} \times
\mathbb{Z}/p^r\mathbb{Z}$. -/
def paramSet21 (p r : ℕ) (a b : ZMod (p ^ r)) : Set (ZMod (p ^ r) × ZMod (p ^ r)) :=
  { x | ∃ z₁ z₂ : ℕ,
      z₁ < p ^ min (uParam21 p r a + 1) (betaParam p r b) ∧
      z₂ < p ^ qParam p r a b ∧
      x = ((p : ZMod (p ^ r)) ^ (r - min (uParam21 p r a + 1) (betaParam p r b)) *
            (z₁ : ZMod (p ^ r)), (z₂ : ZMod (p ^ r))) }

/-- Definitional unfolding of `paramSet21`. -/
theorem paramSet21_def (p r : ℕ) (a b : ZMod (p ^ r)) :
    paramSet21 p r a b =
      { x | ∃ z₁ z₂ : ℕ,
          z₁ < p ^ min (uParam21 p r a + 1) (betaParam p r b) ∧
          z₂ < p ^ qParam p r a b ∧
          x = ((p : ZMod (p ^ r)) ^ (r - min (uParam21 p r a + 1) (betaParam p r b)) *
                (z₁ : ZMod (p ^ r)), (z₂ : ZMod (p ^ r))) } := by rfl

/-- Membership characterization for `paramSet21`. -/
@[simp, grind =]
theorem mem_paramSet21_iff {p r : ℕ} {a b : ZMod (p ^ r)} {x : ZMod (p ^ r) × ZMod (p ^ r)} :
    x ∈ paramSet21 p r a b ↔
      ∃ z₁ z₂ : ℕ,
        z₁ < p ^ min (uParam21 p r a + 1) (betaParam p r b) ∧
        z₂ < p ^ qParam p r a b ∧
        x = ((p : ZMod (p ^ r)) ^ (r - min (uParam21 p r a + 1) (betaParam p r b)) *
              (z₁ : ZMod (p ^ r)), (z₂ : ZMod (p ^ r))) := by rfl

/-- Every element of `paramSet21 p r a b` lies in $\ker T_1 \cap \ker T_2$ in the small-modulus
regime. -/
theorem mem_ker_of_mem_paramSet21 {p η r : ℕ} [Fact p.Prime] (hreg : IsSubsec21Regime p η r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b)
    {x : ZMod (p ^ r) × ZMod (p ^ r)} (hx : x ∈ paramSet21 p r a b) :
    x ∈ (T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker := by
  have hp : p.Prime := Fact.out
  obtain ⟨z₁, z₂, _, _, rfl⟩ := hx
  rw [mem_ker_inf_iff_subsec21 hreg hadm, ← ZMod.pow_dvd_iff_le_pVal hp (Nat.sub_le r _)]
  exact ⟨(z₁ : ZMod (p ^ r)), by simp only [Nat.cast_pow]⟩

/-- Complete irredundant family of $2$-cocycle representatives modulo coboundaries in the
small-modulus regime: `paramSet21 p r a b` is a complete set of coset representatives of
$\ker T_1 \cap \ker T_2$ modulo $\mathrm{Im}(S)$. -/
theorem theorem_prop_4_10 {p η r : ℕ} [Fact p.Prime] (hreg : IsSubsec21Regime p η r)
    {a b : ZMod (p ^ r)} (hadm : IsAdmissiblePrimePowerPair p η r a b) :
    IsCompleteCosetRepSet ((T1Zp p η r a).ker ⊓ (T2Zp p η r a b).ker)
      (SZp p η r a b).range (paramSet21 p r a b) := by
  have hp : p.Prime := Fact.out
  set m := min (uParam21 p r a + 1) (betaParam p r b)
  set q := qParam p r a b
  have hm_le : m ≤ r := le_trans (min_le_right _ _) (betaParam_le_r hp b)
  have hq_le : q ≤ r := qParam_le_r hp a b
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have : NeZero (p ^ q) := ⟨pow_ne_zero q hp.ne_zero⟩
  rw [isCompleteCosetRepSet_iff]
  refine ⟨fun x hx ↦ mem_ker_of_mem_paramSet21 hreg hadm hx, ?_, ?_⟩
  · intro r₁ hr₁ r₂ hr₂ hdiff
    rw [mem_range_SZp_iff_subsec21 hreg] at hdiff
    obtain ⟨h1, h2⟩ := hdiff
    obtain ⟨_, z₂, _, hz₂, rfl⟩ := hr₁
    obtain ⟨_, w₂, _, hw₂, rfl⟩ := hr₂
    have hf1 : (p : ZMod (p ^ r)) ^ (r - m) * _ = (p : ZMod (p ^ r)) ^ (r - m) * _ :=
      sub_eq_zero.mp h1
    have hcast0 :
        ZMod.castHom (pow_dvd_pow p hq_le) (ZMod (p ^ q))
          ((z₂ : ZMod (p ^ r)) - (w₂ : ZMod (p ^ r))) = 0 :=
      (ZMod.castHom_eq_zero_iff_le_pVal hp hq_le _).mpr h2
    rw [map_sub, map_natCast, map_natCast, sub_eq_zero] at hcast0
    have hzw : z₂ = w₂ := by
      have hval := congrArg ZMod.val hcast0
      rwa [ZMod.val_natCast_of_lt hz₂, ZMod.val_natCast_of_lt hw₂] at hval
    exact Prod.ext hf1 (by rw [hzw])
  · intro x hx
    rw [mem_ker_inf_iff_subsec21 hreg hadm] at hx
    have hdvd1 : p ^ (r - m) ∣ x.1.val :=
      (ZMod.pow_dvd_val_iff_le_pVal hp (Nat.sub_le r m) x.1).mpr hx
    set z₁ := x.1.val / p ^ (r - m)
    have hz₁_mul : p ^ (r - m) * z₁ = x.1.val := Nat.mul_div_cancel' hdvd1
    have hz₁_lt : z₁ < p ^ m := by
      refine (Nat.mul_lt_mul_left (pow_pos hp.pos (r - m))).mp ?_
      rw [hz₁_mul, ← pow_add, Nat.sub_add_cancel hm_le]
      exact x.1.val_lt
    have hx1_eq : (p : ZMod (p ^ r)) ^ (r - m) * (z₁ : ZMod (p ^ r)) = x.1 := by
      rw [← Nat.cast_pow, ← Nat.cast_mul, hz₁_mul, ZMod.natCast_zmod_val]
    set z₂ := x.2.val % p ^ q
    have hz₂_lt : z₂ < p ^ q := Nat.mod_lt x.2.val (pow_pos hp.pos q)
    refine ⟨((p : ZMod (p ^ r)) ^ (r - m) * (z₁ : ZMod (p ^ r)), (z₂ : ZMod (p ^ r))),
      ⟨z₁, z₂, hz₁_lt, hz₂_lt, rfl⟩, ?_⟩
    rw [mem_range_SZp_iff_subsec21 hreg]
    refine ⟨by simp [hx1_eq], ?_⟩
    rw [← ZMod.castHom_eq_zero_iff_le_pVal hp hq_le]
    simp only [Prod.snd_sub, map_sub, map_natCast]
    have hcast2 : ZMod.castHom (pow_dvd_pow p hq_le) (ZMod (p ^ q)) x.2 =
        (x.2.val : ZMod (p ^ q)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x.2]
      rw [map_natCast]
    rw [hcast2, ZMod.natCast_mod, sub_self]

/-! ### Specialization to $a = 1$ -/

private lemma sum_range_id_eq_choose_two (h : ℕ) :
    ∑ j ∈ Finset.range h, j = Nat.choose h 2 := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- Specialization to $a = 1$: the action is trivial ($1^h y = y$) and
$f_{f_0}(h, h') = f_0 h h' + b f_0 \binom{h}{2} h'$ for $h, h' \in \mathbb{Z}/p^\eta\mathbb{Z}$. -/
theorem remark_reducciones_a_eq_one {p η r : ℕ} (b f₀ y : ZMod (p ^ r))
    (h h' : ZMod (p ^ η)) :
    (1 : ZMod (p ^ r)) ^ h.val * y = y ∧
      fCocycle (p ^ η) (mulEnd (1 : ZMod (p ^ r))) (mulEnd b) f₀ h h' =
        f₀ * (h.val : ZMod (p ^ r)) * (h'.val : ZMod (p ^ r)) +
          b * f₀ * (Nat.choose h.val 2 : ZMod (p ^ r)) * (h'.val : ZMod (p ^ r)) := by
  refine ⟨by simp, ?_⟩
  rw [fCocycle_mulEnd_eq_raw_sum]
  congr 1
  · simp only [one_pow, one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  · calc ∑ j ∈ Finset.range h.val,
          (j : ZMod (p ^ r)) * b * (1 : ZMod (p ^ r)) ^ j * f₀ * (h'.val : ZMod (p ^ r))
        = (∑ j ∈ Finset.range h.val, (j : ZMod (p ^ r))) *
          (b * f₀ * (h'.val : ZMod (p ^ r))) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by simp only [one_pow, mul_one]; ring
      _ = b * f₀ * (Nat.choose h.val 2 : ZMod (p ^ r)) * (h'.val : ZMod (p ^ r)) := by
          rw [← Nat.cast_sum, sum_range_id_eq_choose_two]
          ring

/-- Natural-number form of the $a = 1$ specialization for $0 \le h, h' < p^\eta$. -/
theorem remark_reducciones_a_eq_one_nat {p η r : ℕ} [Fact p.Prime] (b f₀ y : ZMod (p ^ r))
    {h h' : ℕ} (hh : h < p ^ η) (hh' : h' < p ^ η) :
    (1 : ZMod (p ^ r)) ^ h * y = y ∧
      fCocycle (p ^ η) (mulEnd (1 : ZMod (p ^ r))) (mulEnd b) f₀
          (h : ZMod (p ^ η)) (h' : ZMod (p ^ η)) =
        f₀ * (h : ZMod (p ^ r)) * (h' : ZMod (p ^ r)) +
          b * f₀ * (Nat.choose h 2 : ZMod (p ^ r)) * (h' : ZMod (p ^ r)) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ η) := ⟨pow_ne_zero η hp.ne_zero⟩
  simpa only [ZMod.val_natCast_of_lt hh, ZMod.val_natCast_of_lt hh'] using
    remark_reducciones_a_eq_one (p := p) (η := η) (r := r) b f₀ y
      (h : ZMod (p ^ η)) (h' : ZMod (p ^ η))

/-! ### Group structure of $H^2$ in the small-modulus regime -/

private def zmodAddEquivOfEq {n m : ℕ} (h : n = m) : ZMod n ≃+ ZMod m :=
  h ▸ AddEquiv.refl (ZMod n)

/-- Direct-sum decomposition of the second cohomology group in the small-modulus regime:
$(\ker T_1 \cap \ker T_2) / \mathrm{Im}(S) \simeq_+
p^{r - \min(u + 1, \beta)}\mathbb{Z}/p^r\mathbb{Z} \times
(\mathbb{Z}/p^r\mathbb{Z}) / p^q\mathbb{Z}/p^r\mathbb{Z}$. -/
noncomputable def h2ModelZpEquiv_directSum_subsec21 {p η r : ℕ} [Fact p.Prime]
    (hreg : IsSubsec21Regime p η r) {a b : ZMod (p ^ r)}
    (hadm : IsAdmissiblePrimePowerPair p η r a b) :
    H2ModelZp p η r a b ≃+
      AddSubgroup.zmultiples
        ((p ^ (r - min (uParam21 p r a + 1) (betaParam p r b)) : ℕ) : ZMod (p ^ r)) ×
      (ZMod (p ^ r) ⧸
        AddSubgroup.zmultiples ((p ^ qParam p r a b : ℕ) : ZMod (p ^ r))) := by
  set m := min (uParam21 p r a + 1) (betaParam p r b)
  set q := qParam p r a b
  let K := (T1End (p ^ η) (mulEnd a)).ker ⊓ (T2End (p ^ η) (mulEnd a) (mulEnd b)).ker
  let L := (SEnd (p ^ η) (mulEnd a) (mulEnd b)).range
  let I₁ := AddSubgroup.zmultiples ((p ^ (r - m) : ℕ) : ZMod (p ^ r))
  let I₂ := AddSubgroup.zmultiples ((p ^ q : ℕ) : ZMod (p ^ r))
  have hK_eq : K = I₁.prod ⊤ := by
    change (T1End (p ^ η) (mulEnd a)).ker ⊓ (T2End (p ^ η) (mulEnd a) (mulEnd b)).ker = I₁.prod ⊤
    rw [← T1Zp_def, ← T2Zp_def]
    exact ker_inf_eq_subsec21 hreg hadm
  have hL_eq : L = (⊥ : AddSubgroup (ZMod (p ^ r))).prod I₂ := by
    change (SEnd (p ^ η) (mulEnd a) (mulEnd b)).range = (⊥ : AddSubgroup (ZMod (p ^ r))).prod I₂
    rw [← SZp_def]
    exact range_SZp_eq_subsec21 hreg a b
  have hK : ∀ x : ↥K, x.1.1 ∈ I₁ := fun ⟨y, hy⟩ ↦ by
    rw [hK_eq, AddSubgroup.mem_prod] at hy
    exact hy.1
  let φ : ↥K →+ ↥I₁ × (ZMod (p ^ r) ⧸ I₂) :=
    AddMonoidHom.mk' (fun x ↦ (⟨x.1.1, hK x⟩, QuotientAddGroup.mk x.1.2)) fun x y ↦ by
      ext <;> rfl
  have hsurj : Function.Surjective φ := by
    rintro ⟨⟨x₁, hx₁⟩, q₂⟩
    rcases QuotientAddGroup.mk_surjective q₂ with ⟨x₂, rfl⟩
    have hxK : (x₁, x₂) ∈ K := by
      rw [hK_eq, AddSubgroup.mem_prod]
      exact ⟨hx₁, AddSubgroup.mem_top _⟩
    exact ⟨⟨(x₁, x₂), hxK⟩, rfl⟩
  have hker : φ.ker = L.comap K.subtype := by
    ext x
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_comap, AddSubgroup.coe_subtype, hL_eq,
      AddSubgroup.mem_prod, AddSubgroup.mem_bot]
    change ((⟨x.1.1, hK x⟩ : ↥I₁), (QuotientAddGroup.mk x.1.2 : ZMod (p ^ r) ⧸ I₂)) = (0, 0) ↔
      x.1.1 = 0 ∧ x.1.2 ∈ I₂
    rw [Prod.mk.injEq, ← Subtype.coe_inj, AddSubgroup.coe_zero, QuotientAddGroup.eq_zero_iff]
  exact (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj)

/-- Additive group structure of $H^2_{\blackdiamond,\Yleft}(\mathbb{Z}_{p^\eta}, \mathbb{Z}_{p^r})$
in the small-modulus regime:
$H^2 \simeq_+ \mathbb{Z}/p^{\min(u + 1, \beta)}\mathbb{Z} \times \mathbb{Z}/p^q\mathbb{Z}$. -/
noncomputable def h2ModelZpEquivSubsec21 {p η r : ℕ} [Fact p.Prime]
    (hreg : IsSubsec21Regime p η r) {a b : ZMod (p ^ r)}
    (hadm : IsAdmissiblePrimePowerPair p η r a b) :
    H2ModelZp p η r a b ≃+
      ZMod (p ^ min (uParam21 p r a + 1) (betaParam p r b)) × ZMod (p ^ qParam p r a b) := by
  have hp : p.Prime := Fact.out
  set m := min (uParam21 p r a + 1) (betaParam p r b)
  set q := qParam p r a b
  have hm_le : m ≤ r := le_trans (min_le_right _ _) (betaParam_le_r hp b)
  have hq_le : q ≤ r := qParam_le_r hp a b
  have h1 : p ^ (r - min (r - m) r) = p ^ m := congrArg (p ^ ·) (by omega)
  have h2 : p ^ min q r = p ^ q := congrArg (p ^ ·) (min_eq_left hq_le)
  exact (h2ModelZpEquiv_directSum_subsec21 hreg hadm).trans
    (AddEquiv.prodCongr
      ((ZMod.zmultiplesPowAddEquiv (p := p) (r := r) (k := r - m) hp).trans
        (zmodAddEquivOfEq h1))
      ((ZMod.quotientZmultiplesPowAddEquiv (p := p) (r := r) (k := q) hp).trans
        (zmodAddEquivOfEq h2)))

/-- Cardinality of the second cohomology group in the small-modulus regime:
$|H^2| = p^{\min(u + 1, \beta) + q}$. -/
theorem natCard_h2ModelZp_subsec21 {p η r : ℕ} [Fact p.Prime]
    (hreg : IsSubsec21Regime p η r) {a b : ZMod (p ^ r)}
    (hadm : IsAdmissiblePrimePowerPair p η r a b) :
    Nat.card (H2ModelZp p η r a b) =
      p ^ (min (uParam21 p r a + 1) (betaParam p r b) + qParam p r a b) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ min (uParam21 p r a + 1) (betaParam p r b)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : NeZero (p ^ qParam p r a b) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [Nat.card_congr (h2ModelZpEquivSubsec21 hreg hadm).toEquiv, Nat.card_prod,
    Nat.card_zmod, Nat.card_zmod, pow_add]

end Papers.arxiv_2606_05520
