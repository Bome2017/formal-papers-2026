module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hayaki Kudo, Yuto Nogata, "Cyclotomic
   Numbers of Order $q-1$ over $\mathbb{F}_{q^r}$", arXiv:2604.25461,
   https://arxiv.org/abs/2604.25461. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2604_25461.CharacterPrelims
public import Papers.arxiv_2604_25461.Defs

import PaperLib.NumberTheory.MulChar.Orthogonality
import Mathlib.FieldTheory.Finite.GaloisField
import Papers.arxiv_2604_25461.QuadraticExtension

/-!
# Explicit Character-Sum Main Term, Error Bounds, and the $\lceil k / 2 \rceil$ Dichotomy

Decomposition of cyclotomic numbers $(a, b)_{|K|-1}$ over a finite-field extension $L / K$ into
an explicit main term $M_{a,b}$ and a nondegenerate Jacobi-sum error term $E_{a,b}$, exact
evaluation for $|K| = 3$, strict upper bound $(a, b)_{|K|-1} < \lceil k / 2 \rceil$ for
$|K| \ge 4$ and $[L : K] \ge 3$, and the complete $\lceil k / 2 \rceil$ dichotomy across all
$[L : K] \ge 2$ under standard Lean axioms.

## Main declarations

* `cyclotomicCoset_mod`, `cyclotomicNumber_mod`: periodicity of cyclotomic cosets and numbers
  modulo the order $e$.
* `mainTermA`, `mainTermB`, `mainTermC`, `mainTerm`, `errorTerm` (with `_def` lemmas and
  `errorTerm_eq_sum`): the explicit main-term pieces $A_r(a)$, $B(b)$, $C(a, b)$, $M_{a,b}$, and
  error term $E_{a,b}$.
* `cyclotomicNumber_eq_mainTerm_add_errorTerm`, `norm_errorTerm_le`, `norm_errorTerm_le_rpow`:
  explicit decomposition $(a, b)_{|K|-1} = M_{a,b} + E_{a,b}$ and the bound
  $|E_{a,b}| \le \frac{(q-2)(q-3)}{(q-1)^2} q^{r/2}$.
* `cyclotomicNumber_of_card_eq_three`, `cyclotomicNumber_of_card_eq_three_nat`,
  `cyclotomicNumber_le_ceil_half_of_card_eq_three`,
  `cyclotomicNumber_eq_ceil_half_iff_of_card_eq_three`: exact formula and equality
  characterization when $|K| = 3$.
* `cyclotomicNumber_lt_ceil_half_of_four_le_card_of_three_le_finrank`: strict inequality
  $(a, b)_{|K|-1} < \lceil k / 2 \rceil$ for $|K| \ge 4$ and $[L : K] \ge 3$.
* `cyclotomicNumber_half_k_dichotomy`, `cyclotomicNumber_le_ceil_half_of_card_ne_two`,
  `cyclotomicNumber_le_ceil_half_iff`: complete classification of
  $(a, b)_{|K|-1} \le \lceil k / 2 \rceil$ for all $[L : K] \ge 2$.

## Source correspondence

* `arXiv:2604.25461` (`main.tex`, Section 3):
  * `\label{prop:main-term-explicit-general}`: `mainTermA`, `mainTermB`, `mainTermC`, `mainTerm`,
    `errorTerm`, `cyclotomicNumber_eq_mainTerm_add_errorTerm`, `norm_errorTerm_le`,
    `norm_errorTerm_le_rpow`
  * `\label{cor:q-three-exact-general}`: `cyclotomicNumber_of_card_eq_three`,
    `cyclotomicNumber_of_card_eq_three_nat`, `cyclotomicNumber_le_ceil_half_of_card_eq_three`,
    `cyclotomicNumber_eq_ceil_half_iff_of_card_eq_three`
  * `\label{cor:character-sum-half-k-qgefour-rgeqthree}`:
    `cyclotomicNumber_lt_ceil_half_of_four_le_card_of_three_le_finrank`
  * `\label{cor:character-sum-half-k-general}`: `cyclotomicNumber_half_k_dichotomy`,
    `cyclotomicNumber_le_ceil_half_of_card_ne_two`, `cyclotomicNumber_le_ceil_half_iff`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_25461

open scoped Finset

/-! ### 1. Periodicity of Cyclotomic Cosets and Cyclotomic Numbers -/

section Periodicity

variable {F : Type*} [Field F] [Fintype F]

/-- Cyclotomic cosets of order $e$ depend only on the residue class of the index modulo $e$. -/
theorem cyclotomicCoset_mod (ω : Fˣ) (e a : ℕ) :
    cyclotomicCoset ω e (a % e) = cyclotomicCoset ω e a := by
  ext x
  rw [mem_cyclotomicCoset, mem_cyclotomicCoset]
  have hdiv : ω ^ a = (ω ^ e) ^ (a / e) * ω ^ (a % e) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have hmem : (ω ^ e) ^ (a / e) ∈ cyclotomicSubgroup ω e := by
    rw [mem_cyclotomicSubgroup, ← zpow_natCast]
    exact Subgroup.zpow_mem_zpowers (ω ^ e) (a / e : ℤ)
  have hinv_mem : ((ω ^ e) ^ (a / e))⁻¹ ∈ cyclotomicSubgroup ω e :=
    (cyclotomicSubgroup ω e).inv_mem hmem
  have hrel : (ω ^ a)⁻¹ * x = ((ω ^ e) ^ (a / e))⁻¹ * ((ω ^ (a % e))⁻¹ * x) := by
    rw [hdiv, mul_inv, mul_assoc]
  rw [hrel]
  exact ⟨fun hx ↦ (cyclotomicSubgroup ω e).mul_mem hinv_mem hx, fun hx ↦ by
    simpa [mul_assoc] using (cyclotomicSubgroup ω e).mul_mem hmem hx⟩

/-- Cyclotomic numbers of order $e$ depend only on the residue classes of both indices modulo
$e$. -/
theorem cyclotomicNumber_mod (ω : Fˣ) (e a b : ℕ) :
    cyclotomicNumber ω e (a % e) (b % e) = cyclotomicNumber ω e a b := by
  classical
  rw [cyclotomicNumber_eq_card_filter, cyclotomicNumber_eq_card_filter,
    cyclotomicCoset_mod ω e a, cyclotomicCoset_mod ω e b]

end Periodicity

/-! ### 2. Main-Term and Error-Term Definitions -/

section MainAndErrorDefs

/-- First degenerate character-sum contribution $A_r(a)$ arising from pairs $(\chi, 1)$ with
$\chi \neq 1$. -/
def mainTermA (q r a : ℕ) : ℤ :=
  if (Even r ∧ a = 0) ∨ (Odd r ∧ Even q ∧ a = 0) ∨ (Odd r ∧ Odd q ∧ a = (q - 1) / 2) then
    -((q : ℤ) - 2)
  else 1

/-- Definitional unfolding of `mainTermA`. -/
theorem mainTermA_def (q r a : ℕ) :
    mainTermA q r a =
      if (Even r ∧ a = 0) ∨ (Odd r ∧ Even q ∧ a = 0) ∨ (Odd r ∧ Odd q ∧ a = (q - 1) / 2) then
        -((q : ℤ) - 2)
      else 1 := by
  rfl

/-- Second degenerate character-sum contribution $B(b)$ arising from pairs $(1, \psi)$ with
$\psi \neq 1$. -/
def mainTermB (q b : ℕ) : ℤ :=
  if b = 0 then -((q : ℤ) - 2) else 1

/-- Definitional unfolding of `mainTermB`. -/
theorem mainTermB_def (q b : ℕ) :
    mainTermB q b = if b = 0 then -((q : ℤ) - 2) else 1 := by
  rfl

/-- Third degenerate character-sum contribution $C(a, b)$ arising from inverse pairs
$(\chi, \chi^{-1})$ with $\chi \neq 1$. -/
def mainTermC (q a b : ℕ) : ℤ :=
  if a = b then -((q : ℤ) - 2) else 1

/-- Definitional unfolding of `mainTermC`. -/
theorem mainTermC_def (q a b : ℕ) :
    mainTermC q a b = if a = b then -((q : ℤ) - 2) else 1 := by
  rfl

/-- Explicit rational main term
$M_{a,b} := \frac{q^r - 2 + A_r(a) + B(b) + C(a, b)}{(q - 1)^2}$. -/
def mainTerm (q r a b : ℕ) : ℚ :=
  ((q : ℚ) ^ r - 2 + (mainTermA q r a : ℚ) + (mainTermB q b : ℚ) + (mainTermC q a b : ℚ)) /
    ((q : ℚ) - 1) ^ 2

/-- Definitional unfolding of `mainTerm`. -/
theorem mainTerm_def (q r a b : ℕ) :
    mainTerm q r a b =
      ((q : ℚ) ^ r - 2 + (mainTermA q r a : ℚ) + (mainTermB q b : ℚ) + (mainTermC q a b : ℚ)) /
        ((q : ℚ) - 1) ^ 2 := by
  rfl

/-- The nondegenerate Jacobi-sum error term $E_{a,b}$ summing over all pairs
$(\chi, \psi) \in \widehat{K^\times}^2$ with $\chi \neq 1$, $\psi \neq 1$, and
$\chi\psi \neq 1$. -/
noncomputable def errorTerm (K : Type*) {L : Type*} [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] (ω : Lˣ) (a b : ℕ) : ℂ :=
  let _ : DecidableEq (MulChar K ℂ) := Classical.decEq (MulChar K ℂ)
  (((Fintype.card K : ℂ) - 1) ^ 2)⁻¹ *
    ∑ p ∈ (mulCharFinset K ×ˢ mulCharFinset K).filter
      (fun p ↦ p.1 ≠ 1 ∧ p.2 ≠ 1 ∧ p.1 * p.2 ≠ 1),
      p.1 (((normGen K ω ^ a)⁻¹ : Kˣ) : K) * p.2 (((normGen K ω ^ b)⁻¹ : Kˣ) : K) *
        shiftedJacobiSum (p.1.normLift L) (p.2.normLift L)

/-- Definitional unfolding of `errorTerm`. -/
theorem errorTerm_def (K : Type*) {L : Type*} [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] (ω : Lˣ) (a b : ℕ) :
    errorTerm K ω a b =
      let _ : DecidableEq (MulChar K ℂ) := Classical.decEq (MulChar K ℂ)
      (((Fintype.card K : ℂ) - 1) ^ 2)⁻¹ *
        ∑ p ∈ (mulCharFinset K ×ˢ mulCharFinset K).filter
          (fun p ↦ p.1 ≠ 1 ∧ p.2 ≠ 1 ∧ p.1 * p.2 ≠ 1),
          p.1 (((normGen K ω ^ a)⁻¹ : Kˣ) : K) * p.2 (((normGen K ω ^ b)⁻¹ : Kˣ) : K) *
            shiftedJacobiSum (p.1.normLift L) (p.2.normLift L) := by
  rfl

/-- Filtered-sum representation of `errorTerm` independent of the `DecidableEq` instance on
`MulChar K ℂ`. -/
theorem errorTerm_eq_sum (K : Type*) {L : Type*} [Field K] [Fintype K] [Field L] [Fintype L]
    [Algebra K L] [DecidableEq (MulChar K ℂ)] (ω : Lˣ) (a b : ℕ) :
    errorTerm K ω a b =
      (((Fintype.card K : ℂ) - 1) ^ 2)⁻¹ *
        ∑ p ∈ (mulCharFinset K ×ˢ mulCharFinset K).filter
          (fun p ↦ p.1 ≠ 1 ∧ p.2 ≠ 1 ∧ p.1 * p.2 ≠ 1),
          p.1 (((normGen K ω ^ a)⁻¹ : Kˣ) : K) * p.2 (((normGen K ω ^ b)⁻¹ : Kˣ) : K) *
            shiftedJacobiSum (p.1.normLift L) (p.2.normLift L) := by
  rw [errorTerm_def]
  dsimp only
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext p
  simp

end MainAndErrorDefs

/-! ### 3. Explicit Main-Term Decomposition and Error Bound -/

section MainTermDecomposition

private lemma orderOf_normGen {K L : Type*} [Field K] [Fintype K] [Field L] [Finite L]
    [Algebra K L] {ω : Lˣ} (hω : Subgroup.zpowers ω = ⊤) :
    orderOf (normGen K ω) = Fintype.card K - 1 := by
  rw [← Nat.card_zpowers, zpowers_normGen_eq_top hω, Subgroup.card_top, Nat.card_units,
    Nat.card_eq_fintype_card]

private lemma normGen_pow_eq_one_iff {K L : Type*} [Field K] [Fintype K] [Field L] [Finite L]
    [Algebra K L] {ω : Lˣ} (hω : Subgroup.zpowers ω = ⊤) {m : ℕ}
    (hm : m < Fintype.card K - 1) :
    normGen K ω ^ m = 1 ↔ m = 0 := by
  rw [← orderOf_dvd_iff_pow_eq_one, orderOf_normGen hω]
  exact ⟨fun hdvd ↦ Nat.eq_zero_of_dvd_of_lt hdvd hm, fun h0 ↦ h0 ▸ dvd_zero _⟩

private lemma normGen_pow_eq_iff {K L : Type*} [Field K] [Fintype K] [Field L] [Finite L]
    [Algebra K L] {ω : Lˣ} (hω : Subgroup.zpowers ω = ⊤) {a b : ℕ}
    (ha : a < Fintype.card K - 1) (hb : b < Fintype.card K - 1) :
    normGen K ω ^ a = normGen K ω ^ b ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  rcases le_total a b with hab | hba
  · have h1 : normGen K ω ^ (b - a) = 1 := by
      have : normGen K ω ^ a * normGen K ω ^ (b - a) = normGen K ω ^ a * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hab, mul_one, h]
      exact mul_left_cancel this
    have h0 := (normGen_pow_eq_one_iff hω (by omega : b - a < Fintype.card K - 1)).mp h1
    omega
  · have h1 : normGen K ω ^ (a - b) = 1 := by
      have : normGen K ω ^ b * normGen K ω ^ (a - b) = normGen K ω ^ b * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hba, mul_one, h]
      exact mul_left_cancel this
    have h0 := (normGen_pow_eq_one_iff hω (by omega : a - b < Fintype.card K - 1)).mp h1
    omega

private lemma neg_one_eq_one_of_even_card {K : Type*} [Field K] [Fintype K]
    (hq : Even (Fintype.card K)) : (-1 : K) = 1 := by
  classical
  by_contra hne
  have hord : orderOf (-1 : Kˣ) = 2 := by
    refine orderOf_eq_prime (by ext; simp) ?_
    intro h
    exact hne (congrArg Units.val h)
  have hdvd : 2 ∣ Fintype.card K - 1 := by
    rw [← Fintype.card_units, ← hord]
    exact orderOf_dvd_card
  obtain ⟨t, ht⟩ := hq
  have h1 : 1 < Fintype.card K := Fintype.one_lt_card
  omega

private lemma normGen_pow_eq_neg_one_pow_iff {K L : Type*} [Field K] [Fintype K] [Field L]
    [Finite L] [Algebra K L] {ω : Lˣ} (hω : Subgroup.zpowers ω = ⊤) (r : ℕ) {a : ℕ}
    (ha : a < Fintype.card K - 1) :
    normGen K ω ^ a = (-1 : Kˣ) ^ r ↔
      (Even r ∧ a = 0) ∨ (Odd r ∧ Even (Fintype.card K) ∧ a = 0) ∨
        (Odd r ∧ Odd (Fintype.card K) ∧ a = (Fintype.card K - 1) / 2) := by
  rcases Nat.even_or_odd r with hr | hr
  · have h1 : (-1 : Kˣ) ^ r = 1 := hr.neg_one_pow
    rw [h1, normGen_pow_eq_one_iff hω ha]
    have hnot : ¬ Odd r := Nat.not_odd_iff_even.mpr hr
    simp [hr, hnot]
  · have hneg : (-1 : Kˣ) ^ r = -1 := hr.neg_one_pow
    rw [hneg]
    have hnot : ¬ Even r := Nat.not_even_iff_odd.mpr hr
    rcases Nat.even_or_odd (Fintype.card K) with hq | hq
    · have h1 : (-1 : Kˣ) = 1 := Units.ext (neg_one_eq_one_of_even_card hq)
      rw [h1, normGen_pow_eq_one_iff hω ha]
      have hnotq : ¬ Odd (Fintype.card K) := Nat.not_odd_iff_even.mpr hq
      simp [hr, hnot, hq, hnotq]
    · have hhalf : normGen K ω ^ ((Fintype.card K - 1) / 2) = -1 :=
        Units.ext (normGen_pow_eq_neg_one hω hq)
      have hlt : (Fintype.card K - 1) / 2 < Fintype.card K - 1 := by
        have h1 : 1 < Fintype.card K := Fintype.one_lt_card
        omega
      rw [← hhalf, normGen_pow_eq_iff hω ha hlt]
      have hnotq : ¬ Even (Fintype.card K) := Nat.not_even_iff_odd.mpr hq
      simp [hr, hnot, hq, hnotq]

private lemma mulCharFinset_eq_univ_local (K : Type*) [Field K] [Finite K]
    [Fintype (MulChar K ℂ)] :
    mulCharFinset K = Finset.univ := by
  ext χ
  simp

private lemma neg_sum_erase_one_apply_unit {K : Type*} [Field K] [Fintype K]
    [Fintype (MulChar K ℂ)] [DecidableEq (MulChar K ℂ)] [DecidableEq K] (x : Kˣ) :
    -(∑ χ ∈ Finset.univ.erase (1 : MulChar K ℂ), χ (x : K)) =
      if x = 1 then -((Fintype.card K : ℂ) - 2) else 1 := by
  have hsplit := Finset.add_sum_erase Finset.univ (fun χ : MulChar K ℂ ↦ χ (x : K))
    (Finset.mem_univ (1 : MulChar K ℂ))
  have h1 : (1 : MulChar K ℂ) (x : K) = 1 := MulChar.one_apply_coe x
  have hsum := sum_mulChar_eq_ite (x : K)
  rw [mulCharFinset_eq_univ_local] at hsum
  have heq : ∑ χ ∈ Finset.univ.erase (1 : MulChar K ℂ), χ (x : K) =
      (if (x : K) = 1 then (Fintype.card K : ℂ) - 1 else 0) - 1 := by
    linear_combination hsplit + hsum - h1
  rw [heq]
  by_cases hx : x = 1
  · subst hx
    simp
    ring
  · have hxK : (x : K) ≠ 1 := fun h ↦ hx (Units.ext h)
    simp [hx, hxK]

private lemma card_nondegenerate_char_pairs (K : Type*) [Field K] [Fintype K]
    [Fintype (MulChar K ℂ)] [DecidableEq (MulChar K ℂ)] :
    (#((Finset.univ : Finset (MulChar K ℂ × MulChar K ℂ)).filter
      (fun p ↦ p.1 ≠ 1 ∧ p.2 ≠ 1 ∧ p.1 * p.2 ≠ 1)) : ℝ) =
      ((Fintype.card K : ℝ) - 2) * ((Fintype.card K : ℝ) - 3) := by
  let S : Finset (MulChar K ℂ × MulChar K ℂ) :=
    Finset.univ.filter (fun p ↦ p.1 ≠ 1 ∧ p.2 ≠ 1 ∧ p.1 * p.2 ≠ 1)
  have hcard_char : Fintype.card (MulChar K ℂ) = Fintype.card K - 1 := by
    have h := card_mulChar_complex K
    rwa [mulCharFinset_eq_univ_local, Finset.card_univ] at h
  have hcard_erase1 : #(Finset.univ.erase (1 : MulChar K ℂ)) = Fintype.card K - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard_char]
    omega
  have hcard_nat : #S = (Fintype.card K - 2) * (Fintype.card K - 3) := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have houter : ∑ χ : MulChar K ℂ, ∑ ψ : MulChar K ℂ,
          (if χ ≠ 1 ∧ ψ ≠ 1 ∧ χ * ψ ≠ 1 then 1 else 0) =
        ∑ _χ ∈ Finset.univ.erase (1 : MulChar K ℂ), (Fintype.card K - 3) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : MulChar K ℂ))]
      have h1 : (∑ ψ : MulChar K ℂ,
          if (1 : MulChar K ℂ) ≠ 1 ∧ ψ ≠ 1 ∧ 1 * ψ ≠ 1 then 1 else 0) = 0 := by
        simp
      rw [h1, zero_add]
      refine Finset.sum_congr rfl fun χ hχ ↦ ?_
      have hχne : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
      have hfilt : Finset.univ.filter (fun ψ : MulChar K ℂ ↦ χ ≠ 1 ∧ ψ ≠ 1 ∧ χ * ψ ≠ 1) =
          (Finset.univ.erase (1 : MulChar K ℂ)).erase χ⁻¹ := by
        ext ψ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase,
          hχne, ne_eq, not_false_eq_true]
        exact ⟨fun ⟨hψ, hmul⟩ ↦ ⟨fun h ↦ hmul (by rw [h, mul_inv_cancel]), hψ⟩,
          fun ⟨hinv, hψ⟩ ↦ ⟨hψ, fun h1 ↦ hinv (eq_inv_of_mul_eq_one_right h1)⟩⟩
      rw [← Finset.card_filter, hfilt,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨inv_ne_one.mpr hχne, Finset.mem_univ _⟩),
        hcard_erase1]
      omega
    rw [houter, Finset.sum_const, smul_eq_mul, hcard_erase1]
  rw [hcard_nat]
  have h2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  rcases eq_or_ne (Fintype.card K) 2 with hq2 | hq2
  · rw [hq2]; norm_num
  · rcases eq_or_ne (Fintype.card K) 3 with hq3 | hq3
    · rw [hq3]; norm_num
    · have h4 : 4 ≤ Fintype.card K := by omega
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      norm_num

variable {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]

/-- Explicit decomposition of $(a, b)_{|K|-1}$ into the rational main term `mainTerm` and the
nondegenerate Jacobi-sum error term `errorTerm` for $0 \le a, b < |K| - 1$. -/
theorem cyclotomicNumber_eq_mainTerm_add_errorTerm {ω : Lˣ} (hω : Subgroup.zpowers ω = ⊤)
    {a b : ℕ} (ha : a < Fintype.card K - 1) (hb : b < Fintype.card K - 1) :
    (cyclotomicNumber ω (Fintype.card K - 1) a b : ℂ) =
      (mainTerm (Fintype.card K) (Module.finrank K L) a b : ℂ) + errorTerm K ω a b := by
  classical
  let _ : Finite (MulChar K ℂ) := finite_mulChar_complex K
  let _ : Fintype (MulChar K ℂ) := Fintype.ofFinite (MulChar K ℂ)
  set g : Kˣ := normGen K ω
  set q : ℕ := Fintype.card K
  set r : ℕ := Module.finrank K L
  let T : MulChar K ℂ × MulChar K ℂ → ℂ := fun p ↦
    p.1 (((g ^ a)⁻¹ : Kˣ) : K) * p.2 (((g ^ b)⁻¹ : Kˣ) : K) *
      shiftedJacobiSum (p.1.normLift L) (p.2.normLift L)
  let S₁ : Finset (MulChar K ℂ × MulChar K ℂ) := {(1, 1)}
  let S₂ : Finset (MulChar K ℂ × MulChar K ℂ) := Finset.univ.filter fun p ↦ p.1 ≠ 1 ∧ p.2 = 1
  let S₃ : Finset (MulChar K ℂ × MulChar K ℂ) := Finset.univ.filter fun p ↦ p.1 = 1 ∧ p.2 ≠ 1
  let S₄ : Finset (MulChar K ℂ × MulChar K ℂ) :=
    Finset.univ.filter fun p ↦ p.1 ≠ 1 ∧ p.2 ≠ 1 ∧ p.1 * p.2 = 1
  let S₅ : Finset (MulChar K ℂ × MulChar K ℂ) :=
    Finset.univ.filter fun p ↦ p.1 ≠ 1 ∧ p.2 ≠ 1 ∧ p.1 * p.2 ≠ 1
  have hpart : ∑ χ : MulChar K ℂ, ∑ ψ : MulChar K ℂ, T (χ, ψ) =
      (∑ p ∈ S₁, T p) + (∑ p ∈ S₂, T p) + (∑ p ∈ S₃, T p) + (∑ p ∈ S₄, T p) +
        (∑ p ∈ S₅, T p) := by
    rw [← Fintype.sum_prod_type' (fun χ ψ ↦ T (χ, ψ))]
    have hunion : (Finset.univ : Finset (MulChar K ℂ × MulChar K ℂ)) =
        (((S₁ ∪ S₂) ∪ S₃) ∪ S₄) ∪ S₅ := by
      ext ⟨χ, ψ⟩
      simp only [S₁, S₂, S₃, S₄, S₅, Finset.mem_univ, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_filter, Prod.mk.injEq, true_and, true_iff]
      by_cases hχ : χ = 1 <;> by_cases hψ : ψ = 1
      · left; left; left; left; exact ⟨hχ, hψ⟩
      · left; left; right; exact ⟨hχ, hψ⟩
      · left; left; left; right; exact ⟨hχ, hψ⟩
      · by_cases hmul : χ * ψ = 1
        · left; right; exact ⟨hχ, hψ, hmul⟩
        · right; exact ⟨hχ, hψ, hmul⟩
    have hd12 : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [S₁, S₂, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
        at hp1 hp2
      exact hp2.1 (congrArg Prod.fst hp1)
    have hd123 : Disjoint (S₁ ∪ S₂) S₃ := by
      rw [Finset.disjoint_left]; intro p hp12 hp3
      simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and] at hp12 hp3
      rcases hp12 with rfl | h2
      · exact hp3.2 rfl
      · exact h2.1 hp3.1
    have hd1234 : Disjoint ((S₁ ∪ S₂) ∪ S₃) S₄ := by
      rw [Finset.disjoint_left]; intro p hp hp4
      simp only [S₁, S₂, S₃, S₄, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and] at hp hp4
      rcases hp with (rfl | h2) | h3
      · exact hp4.1 rfl
      · exact hp4.2.1 h2.2
      · exact hp4.1 h3.1
    have hd12345 : Disjoint (((S₁ ∪ S₂) ∪ S₃) ∪ S₄) S₅ := by
      rw [Finset.disjoint_left]; intro p hp hp5
      simp only [S₁, S₂, S₃, S₄, S₅, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and] at hp hp5
      rcases hp with ((rfl | h2) | h3) | h4
      · exact hp5.1 rfl
      · exact hp5.2.1 h2.2
      · exact hp5.1 h3.1
      · exact hp5.2.2 h4.2.2
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hd12345, Finset.sum_union hd1234, Finset.sum_union hd123,
      Finset.sum_union hd12]
  have hS₁ : ∑ p ∈ S₁, T p = (q : ℂ) ^ r - 2 := by
    simp only [S₁, T, Finset.sum_singleton, MulChar.one_apply_coe, one_mul,
      shiftedJacobiSum_normLift_one_one, q, r]
  have hS₂ : ∑ p ∈ S₂, T p = (mainTermA q r a : ℂ) := by
    have hbij : ∑ p ∈ S₂, T p =
        -(∑ χ ∈ Finset.univ.erase (1 : MulChar K ℂ),
          χ ((((g ^ a)⁻¹ * (-1 : Kˣ) ^ r : Kˣ) : K))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
        (fun χ hχ ↦ ?_) (fun p hp ↦ ?_)
      · exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hp).2.1, Finset.mem_univ _⟩
      · exact Prod.ext h ((Finset.mem_filter.mp hp₁).2.2.trans (Finset.mem_filter.mp hp₂).2.2.symm)
      · exact ⟨(χ, 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp hχ).1, rfl⟩,
          rfl⟩
      · obtain ⟨_, hχ, hψ⟩ := Finset.mem_filter.mp hp
        have hχL : p.1.normLift L ≠ 1 := MulChar.normLift_ne_one_iff.mpr hχ
        have hneg : p.1.normLift L (-1) = p.1 (((-1 : Kˣ) ^ r : Kˣ) : K) := by
          have h1 : (-1 : L) = algebraMap K L (-1) := by simp
          rw [h1, MulChar.normLift_apply, Algebra.norm_algebraMap]
          simp [r]
        simp only [T, hψ, MulChar.one_apply_coe, mul_one, MulChar.normLift_one,
          shiftedJacobiSum_of_ne_one_one hχL, hneg, mul_neg, Units.val_mul, map_mul]
    rw [hbij, neg_sum_erase_one_apply_unit]
    have hcond : (g ^ a)⁻¹ * (-1 : Kˣ) ^ r = 1 ↔
        (Even r ∧ a = 0) ∨ (Odd r ∧ Even q ∧ a = 0) ∨ (Odd r ∧ Odd q ∧ a = (q - 1) / 2) := by
      rw [inv_mul_eq_one]
      exact normGen_pow_eq_neg_one_pow_iff hω r ha
    rw [mainTermA_def]
    simp only [hcond]
    split_ifs <;> push_cast <;> rfl
  have hS₃ : ∑ p ∈ S₃, T p = (mainTermB q b : ℂ) := by
    have hbij : ∑ p ∈ S₃, T p =
        -(∑ ψ ∈ Finset.univ.erase (1 : MulChar K ℂ), ψ (((g ^ b)⁻¹ : Kˣ) : K)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
        (fun ψ hψ ↦ ?_) (fun p hp ↦ ?_)
      · exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hp).2.2, Finset.mem_univ _⟩
      · exact Prod.ext ((Finset.mem_filter.mp hp₁).2.1.trans (Finset.mem_filter.mp hp₂).2.1.symm) h
      · exact ⟨(1, ψ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, (Finset.mem_erase.mp hψ).1⟩,
          rfl⟩
      · obtain ⟨_, hχ, hψ⟩ := Finset.mem_filter.mp hp
        have hψL : p.2.normLift L ≠ 1 := MulChar.normLift_ne_one_iff.mpr hψ
        simp only [T, hχ, MulChar.one_apply_coe, one_mul, MulChar.normLift_one,
          shiftedJacobiSum_one_of_ne_one hψL, mul_neg_one]
    rw [hbij, neg_sum_erase_one_apply_unit, mainTermB_def]
    have hcond : (g ^ b)⁻¹ = 1 ↔ b = 0 := by
      rw [inv_eq_one]; exact normGen_pow_eq_one_iff hω hb
    simp only [hcond]
    split_ifs <;> push_cast <;> rfl
  have hS₄ : ∑ p ∈ S₄, T p = (mainTermC q a b : ℂ) := by
    have hbij : ∑ p ∈ S₄, T p =
        -(∑ χ ∈ Finset.univ.erase (1 : MulChar K ℂ), χ ((((g ^ a)⁻¹ * g ^ b : Kˣ) : K))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
        (fun χ hχ ↦ ?_) (fun p hp ↦ ?_)
      · exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hp).2.1, Finset.mem_univ _⟩
      · have h1 := eq_inv_of_mul_eq_one_right (Finset.mem_filter.mp hp₁).2.2.2
        have h2 := eq_inv_of_mul_eq_one_right (Finset.mem_filter.mp hp₂).2.2.2
        exact Prod.ext h (h1.trans (h ▸ h2.symm))
      · have hχne : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
        exact ⟨(χ, χ⁻¹), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hχne, inv_ne_one.mpr hχne, mul_inv_cancel χ⟩, rfl⟩
      · obtain ⟨_, hχ, _, hmul⟩ := Finset.mem_filter.mp hp
        have hψ : p.2 = p.1⁻¹ := eq_inv_of_mul_eq_one_right hmul
        have hχL : p.1.normLift L ≠ 1 := MulChar.normLift_ne_one_iff.mpr hχ
        have hmulL : p.1.normLift L * p.2.normLift L = 1 := by
          rw [← MulChar.normLift_mul, hmul, MulChar.normLift_one]
        dsimp only [T]
        rw [shiftedJacobiSum_of_mul_eq_one hχL hmulL, mul_neg_one, hψ,
          MulChar.inv_apply_unit, inv_inv, Units.val_mul, map_mul]
    rw [hbij, neg_sum_erase_one_apply_unit, mainTermC_def]
    have hcond : (g ^ a)⁻¹ * g ^ b = 1 ↔ a = b := by
      rw [inv_mul_eq_one]; exact normGen_pow_eq_iff hω ha hb
    simp only [hcond]
    split_ifs <;> push_cast <;> rfl
  have hM : (mainTerm q r a b : ℂ) =
      (((q : ℂ) - 1) ^ 2)⁻¹ *
        ((q : ℂ) ^ r - 2 + (mainTermA q r a : ℂ) + (mainTermB q b : ℂ) +
          (mainTermC q a b : ℂ)) := by
    rw [mainTerm_def]
    push_cast
    ring
  have hchar := cyclotomicNumber_eq_character_sum (K := K) hω a b
  simp_rw [mulCharFinset_eq_univ_local] at hchar
  have herr := errorTerm_eq_sum K ω a b
  rw [mulCharFinset_eq_univ_local, Finset.univ_product_univ] at herr
  rw [hchar, hpart, hS₁, hS₂, hS₃, hS₄, herr]
  change (((q : ℂ) - 1) ^ 2)⁻¹ * _ =
    (mainTerm q r a b : ℂ) + (((q : ℂ) - 1) ^ 2)⁻¹ * ∑ p ∈ S₅, T p
  rw [hM]
  ring

/-- Upper bound on the modulus of `errorTerm` in terms of `Real.sqrt (Fintype.card K)`. -/
theorem norm_errorTerm_le (ω : Lˣ) (a b : ℕ) :
    ‖errorTerm K ω a b‖ ≤
      (((Fintype.card K : ℝ) - 2) * ((Fintype.card K : ℝ) - 3)) /
        ((Fintype.card K : ℝ) - 1) ^ 2 * Real.sqrt (Fintype.card K) ^ Module.finrank K L := by
  classical
  let _ : Finite (MulChar K ℂ) := finite_mulChar_complex K
  let _ : Fintype (MulChar K ℂ) := Fintype.ofFinite (MulChar K ℂ)
  rw [errorTerm_eq_sum K ω a b, mulCharFinset_eq_univ_local, Finset.univ_product_univ, norm_mul,
    norm_inv, norm_pow]
  have hq1_pos : (0 : ℝ) < (Fintype.card K : ℝ) - 1 := by
    have h1 : 1 < Fintype.card K := Fintype.one_lt_card
    have : (1 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast h1
    linarith
  have hnorm_q1 : ‖((Fintype.card K : ℂ) - 1)‖ = (Fintype.card K : ℝ) - 1 := by
    have hcast : ((Fintype.card K : ℂ) - 1) = (((Fintype.card K : ℝ) - 1 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg hq1_pos.le]
  rw [hnorm_q1]
  have hsum_le :
      ‖∑ p ∈ (Finset.univ : Finset (MulChar K ℂ × MulChar K ℂ)).filter
          (fun p ↦ p.1 ≠ 1 ∧ p.2 ≠ 1 ∧ p.1 * p.2 ≠ 1),
          p.1 (((normGen K ω ^ a)⁻¹ : Kˣ) : K) * p.2 (((normGen K ω ^ b)⁻¹ : Kˣ) : K) *
            shiftedJacobiSum (p.1.normLift L) (p.2.normLift L)‖ ≤
        (((Fintype.card K : ℝ) - 2) * ((Fintype.card K : ℝ) - 3)) *
          Real.sqrt (Fintype.card K) ^ Module.finrank K L := by
    calc
      _ ≤ ∑ p ∈ (Finset.univ : Finset (MulChar K ℂ × MulChar K ℂ)).filter
            (fun p ↦ p.1 ≠ 1 ∧ p.2 ≠ 1 ∧ p.1 * p.2 ≠ 1),
            ‖p.1 (((normGen K ω ^ a)⁻¹ : Kˣ) : K) * p.2 (((normGen K ω ^ b)⁻¹ : Kˣ) : K) *
              shiftedJacobiSum (p.1.normLift L) (p.2.normLift L)‖ := norm_sum_le _ _
      _ = ∑ _p ∈ (Finset.univ : Finset (MulChar K ℂ × MulChar K ℂ)).filter
            (fun p ↦ p.1 ≠ 1 ∧ p.2 ≠ 1 ∧ p.1 * p.2 ≠ 1),
            Real.sqrt (Fintype.card K) ^ Module.finrank K L := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          obtain ⟨_, hχ, hψ, hχψ⟩ := Finset.mem_filter.mp hp
          rw [norm_mul, norm_mul, MulChar.norm_apply_unit p.1 _, MulChar.norm_apply_unit p.2 _,
            one_mul, one_mul, shiftedJacobiSum_normLift_of_ne_one_one (Or.inl hχ), norm_mul,
            norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
            norm_shiftedJacobiSum_eq_sqrt_card hχ hψ hχψ]
      _ = (((Fintype.card K : ℝ) - 2) * ((Fintype.card K : ℝ) - 3)) *
            Real.sqrt (Fintype.card K) ^ Module.finrank K L := by
          rw [Finset.sum_const, nsmul_eq_mul, card_nondegenerate_char_pairs]
  calc
    (((Fintype.card K : ℝ) - 1) ^ 2)⁻¹ * _ ≤
        (((Fintype.card K : ℝ) - 1) ^ 2)⁻¹ *
          ((((Fintype.card K : ℝ) - 2) * ((Fintype.card K : ℝ) - 3)) *
            Real.sqrt (Fintype.card K) ^ Module.finrank K L) :=
      mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (sq_nonneg _))
    _ = (((Fintype.card K : ℝ) - 2) * ((Fintype.card K : ℝ) - 3)) /
          ((Fintype.card K : ℝ) - 1) ^ 2 * Real.sqrt (Fintype.card K) ^ Module.finrank K L := by
      ring

/-- Upper bound on the modulus of `errorTerm` written with real exponent $q^{r / 2}$. -/
theorem norm_errorTerm_le_rpow (ω : Lˣ) (a b : ℕ) :
    ‖errorTerm K ω a b‖ ≤
      (((Fintype.card K : ℝ) - 2) * ((Fintype.card K : ℝ) - 3)) /
        ((Fintype.card K : ℝ) - 1) ^ 2 *
        (Fintype.card K : ℝ) ^ ((Module.finrank K L : ℝ) / 2) := by
  have hpow : Real.sqrt (Fintype.card K) ^ Module.finrank K L =
      (Fintype.card K : ℝ) ^ ((Module.finrank K L : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    ring
  rw [← hpow]
  exact norm_errorTerm_le ω a b

end MainTermDecomposition

/-! ### 4. Exact Formulas and $\lceil k / 2 \rceil$ Characterization for $|K| = 3$ -/

section CardEqThree

variable {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]

/-- Exact rational formula for $(a, b)_2$ when $|K| = 3$ and $0 \le a, b \le 1$. -/
theorem cyclotomicNumber_of_card_eq_three (hq : Fintype.card K = 3) {ω : Lˣ}
    (hω : Subgroup.zpowers ω = ⊤) {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) :
    (cyclotomicNumber ω (Fintype.card K - 1) a b : ℚ) =
      if Odd (Module.finrank K L) then
        if a = 0 ∧ b = 1 then ((3 : ℚ) ^ Module.finrank K L + 1) / 4
        else ((3 : ℚ) ^ Module.finrank K L - 3) / 4
      else
        if a = 0 ∧ b = 0 then ((3 : ℚ) ^ Module.finrank K L - 5) / 4
        else ((3 : ℚ) ^ Module.finrank K L - 1) / 4 := by
  have hE0 : errorTerm K ω a b = 0 := by
    have hle := norm_errorTerm_le (K := K) (L := L) ω a b
    rw [hq] at hle
    norm_num at hle
    exact hle
  have hC := cyclotomicNumber_eq_mainTerm_add_errorTerm (K := K) (L := L) hω
    (by omega : a < Fintype.card K - 1) (by omega : b < Fintype.card K - 1)
  rw [hE0, add_zero] at hC
  have hQ : (cyclotomicNumber ω (Fintype.card K - 1) a b : ℚ) =
      mainTerm 3 (Module.finrank K L) a b := by
    apply Rat.cast_injective (α := ℂ)
    simpa [hq] using hC
  rw [hQ, mainTerm_def, mainTermA_def, mainTermB_def, mainTermC_def]
  have h3odd : Odd 3 := ⟨1, rfl⟩
  have h3neven : ¬ Even 3 := Nat.not_even_iff_odd.mpr h3odd
  rcases Nat.even_or_odd (Module.finrank K L) with hr | hr
  · have hnot : ¬ Odd (Module.finrank K L) := Nat.not_odd_iff_even.mpr hr
    have ha01 : a = 0 ∨ a = 1 := by omega
    have hb01 : b = 0 ∨ b = 1 := by omega
    rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl <;>
      simp [hr, hnot, h3odd, h3neven] <;> ring
  · have hnot : ¬ Even (Module.finrank K L) := Nat.not_even_iff_odd.mpr hr
    have ha01 : a = 0 ∨ a = 1 := by omega
    have hb01 : b = 0 ∨ b = 1 := by omega
    rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl <;>
      simp [hr, hnot, h3odd, h3neven] <;> ring

/-- Cleared-denominator natural-number formula for $4 \cdot (a, b)_2$ when $|K| = 3$ and
$0 \le a, b \le 1$. -/
theorem cyclotomicNumber_of_card_eq_three_nat (hq : Fintype.card K = 3) {ω : Lˣ}
    (hω : Subgroup.zpowers ω = ⊤) {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) :
    4 * cyclotomicNumber ω (Fintype.card K - 1) a b =
      if Odd (Module.finrank K L) then
        if a = 0 ∧ b = 1 then 3 ^ Module.finrank K L + 1
        else 3 ^ Module.finrank K L - 3
      else
        if a = 0 ∧ b = 0 then 3 ^ Module.finrank K L - 5
        else 3 ^ Module.finrank K L - 1 := by
  have hQ := cyclotomicNumber_of_card_eq_three hq hω ha hb
  have hrpos : 1 ≤ Module.finrank K L := Module.finrank_pos
  have hpow3 : 3 ≤ 3 ^ Module.finrank K L := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ 3) hrpos
  apply Nat.cast_injective (R := ℚ)
  rw [Nat.cast_mul, Nat.cast_ofNat, hQ]
  split_ifs with hr h1 h2
  · rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]; ring
  · rw [Nat.cast_sub hpow3, Nat.cast_pow, Nat.cast_ofNat]; ring
  · have hev : Even (Module.finrank K L) := Nat.not_odd_iff_even.mp hr
    obtain ⟨m, hm⟩ := hev
    have hr2 : 2 ≤ Module.finrank K L := by omega
    have hpow9 : 9 ≤ 3 ^ Module.finrank K L := by
      simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 3) hr2
    rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat]; ring
  · rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]; ring

/-- When $|K| = 3$, $(a, b)_2 \le \lceil k / 2 \rceil$ holds for every $a, b \in \mathbb{N}$. -/
theorem cyclotomicNumber_le_ceil_half_of_card_eq_three (hq : Fintype.card K = 3) {ω : Lˣ}
    (hω : Subgroup.zpowers ω = ⊤) (a b : ℕ) :
    cyclotomicNumber ω (Fintype.card K - 1) a b ≤ ⌈(relNormIndex K L : ℚ) / 2⌉₊ := by
  rw [← cyclotomicNumber_mod ω (Fintype.card K - 1) a b]
  have ha : a % (Fintype.card K - 1) ≤ 1 := by
    have := Nat.mod_lt a (by omega : 0 < Fintype.card K - 1); omega
  have hb : b % (Fintype.card K - 1) ≤ 1 := by
    have := Nat.mod_lt b (by omega : 0 < Fintype.card K - 1); omega
  have hnat := cyclotomicNumber_of_card_eq_three_nat hq hω ha hb
  have h3odd : Odd (Fintype.card K) := by rw [hq]; exact ⟨1, rfl⟩
  rcases Nat.even_or_odd (Module.finrank K L) with hr | hr
  · have hceil := mul_ceil_half_relNormIndex_of_odd_card_even_finrank (L := L) h3odd hr
    rw [hq] at hceil
    have hnot : ¬ Odd (Module.finrank K L) := Nat.not_odd_iff_even.mpr hr
    simp only [hnot, ↓reduceIte] at hnat
    split_ifs at hnat <;> omega
  · have hceil := mul_ceil_half_relNormIndex_of_odd_card_odd_finrank (L := L) h3odd hr
    rw [hq] at hceil
    simp only [hr, ↓reduceIte] at hnat
    split_ifs at hnat <;> omega

/-- Exact equality criterion $(a, b)_2 = \lceil k / 2 \rceil$ when $|K| = 3$ and
$0 \le a, b \le 1$. -/
theorem cyclotomicNumber_eq_ceil_half_iff_of_card_eq_three (hq : Fintype.card K = 3) {ω : Lˣ}
    (hω : Subgroup.zpowers ω = ⊤) {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) :
    cyclotomicNumber ω (Fintype.card K - 1) a b = ⌈(relNormIndex K L : ℚ) / 2⌉₊ ↔
      (Odd (Module.finrank K L) ∧ a = 0 ∧ b = 1) ∨
      (Even (Module.finrank K L) ∧ (a ≠ 0 ∨ b ≠ 0)) := by
  have hnat := cyclotomicNumber_of_card_eq_three_nat hq hω ha hb
  have h3odd : Odd (Fintype.card K) := by rw [hq]; exact ⟨1, rfl⟩
  have hrpos : 1 ≤ Module.finrank K L := Module.finrank_pos
  have hpow3 : 3 ≤ 3 ^ Module.finrank K L := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ 3) hrpos
  rcases Nat.even_or_odd (Module.finrank K L) with hr | hr
  · have hceil := mul_ceil_half_relNormIndex_of_odd_card_even_finrank (L := L) h3odd hr
    rw [hq] at hceil
    have hnot : ¬ Odd (Module.finrank K L) := Nat.not_odd_iff_even.mpr hr
    have ⟨m, hm⟩ := hr
    have hpow9 : 9 ≤ 3 ^ Module.finrank K L := by
      simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 3) (by omega : 2 ≤ Module.finrank K L)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)] at hnat
    simp only [hnot, false_and, false_or, hr, true_and]
    by_cases h00 : a = 0 ∧ b = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h00 h)] at hnat
      constructor
      · intro heq; omega
      · rintro (h | h)
        · exact absurd h00.1 h
        · exact absurd h00.2 h
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h00)] at hnat
      exact ⟨fun _ ↦ not_and_or.mp h00, fun _ ↦ by omega⟩
  · have hceil := mul_ceil_half_relNormIndex_of_odd_card_odd_finrank (L := L) h3odd hr
    rw [hq] at hceil
    have hnot : ¬ Even (Module.finrank K L) := Nat.not_even_iff_odd.mpr hr
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr h)] at hnat
    simp only [hr, hnot, false_and, or_false, true_and]
    by_cases h01 : a = 0 ∧ b = 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h01 h)] at hnat
      exact ⟨fun _ ↦ h01, fun _ ↦ by omega⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h01)] at hnat
      exact ⟨fun heq ↦ by omega, fun h ↦ absurd h h01⟩

end CardEqThree

/-! ### 5. Strict Bound for $|K| \ge 4$ and $[L : K] \ge 3$ -/

section LargeFieldBound

variable {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]

private lemma mainTermA_le_one {q : ℕ} (hq : 2 ≤ q) (r a : ℕ) : mainTermA q r a ≤ 1 := by
  rw [mainTermA_def]; split_ifs <;> omega

private lemma mainTermB_le_one {q : ℕ} (hq : 2 ≤ q) (b : ℕ) : mainTermB q b ≤ 1 := by
  rw [mainTermB_def]; split_ifs <;> omega

private lemma mainTermC_le_one {q : ℕ} (hq : 2 ≤ q) (a b : ℕ) : mainTermC q a b ≤ 1 := by
  rw [mainTermC_def]; split_ifs <;> omega

/-- When $|K| \ge 4$ and $[L : K] \ge 3$, $(a, b)_{|K|-1} < \lceil k / 2 \rceil$ holds strictly for
every $a, b \in \mathbb{N}$. -/
theorem cyclotomicNumber_lt_ceil_half_of_four_le_card_of_three_le_finrank
    (hq : 4 ≤ Fintype.card K) (hr : 3 ≤ Module.finrank K L) {ω : Lˣ}
    (hω : Subgroup.zpowers ω = ⊤) (a b : ℕ) :
    cyclotomicNumber ω (Fintype.card K - 1) a b < ⌈(relNormIndex K L : ℚ) / 2⌉₊ := by
  rw [← cyclotomicNumber_mod ω (Fintype.card K - 1) a b]
  set a' : ℕ := a % (Fintype.card K - 1)
  set b' : ℕ := b % (Fintype.card K - 1)
  have ha' : a' < Fintype.card K - 1 := Nat.mod_lt a (by omega)
  have hb' : b' < Fintype.card K - 1 := Nat.mod_lt b (by omega)
  set q : ℝ := (Fintype.card K : ℝ)
  set r : ℕ := Module.finrank K L
  set s : ℝ := Real.sqrt q
  set x : ℝ := s ^ r
  have hq4 : (4 : ℝ) ≤ q := show (4 : ℝ) ≤ (Fintype.card K : ℝ) by exact_mod_cast hq
  have hq1_pos : (0 : ℝ) < q - 1 := by linarith
  have hsq : s ^ 2 = q := Real.sq_sqrt (by positivity)
  have hx_pos : 0 < x := pow_pos (Real.sqrt_pos.mpr (by linarith)) r
  have hx_sq : x ^ 2 = q ^ r := by
    rw [show x ^ 2 = (s ^ 2) ^ r by dsimp [x]; rw [← pow_mul, mul_comm, pow_mul], hsq]
  have hre : ((cyclotomicNumber ω (Fintype.card K - 1) a' b' : ℕ) : ℝ) =
      (mainTerm (Fintype.card K) r a' b' : ℝ) + (errorTerm K ω a' b').re := by
    have hC := congrArg Complex.re (cyclotomicNumber_eq_mainTerm_add_errorTerm hω ha' hb')
    simpa [r] using hC
  have hM_le : (mainTerm (Fintype.card K) r a' b' : ℝ) ≤ (q ^ r + 1) / (q - 1) ^ 2 := by
    rw [mainTerm_def]
    push_cast
    have hA : (mainTermA (Fintype.card K) r a' : ℝ) ≤ 1 := by
      exact_mod_cast mainTermA_le_one (by omega) r a'
    have hB : (mainTermB (Fintype.card K) b' : ℝ) ≤ 1 := by
      exact_mod_cast mainTermB_le_one (by omega) b'
    have hC : (mainTermC (Fintype.card K) a' b' : ℝ) ≤ 1 := by
      exact_mod_cast mainTermC_le_one (by omega) a' b'
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  have hE_le : (errorTerm K ω a' b').re ≤ (q - 2) * (q - 3) / (q - 1) ^ 2 * x :=
    (Complex.re_le_norm _).trans (norm_errorTerm_le ω a' b')
  have hupper : 2 * (q - 1) ^ 2 * ((cyclotomicNumber ω (Fintype.card K - 1) a' b' : ℕ) : ℝ) ≤
      2 * (q ^ r + 1 + (q - 2) * (q - 3) * x) := by
    have hle : ((cyclotomicNumber ω (Fintype.card K - 1) a' b' : ℕ) : ℝ) ≤
        (q ^ r + 1 + (q - 2) * (q - 3) * x) / (q - 1) ^ 2 := by
      have hsum : (q ^ r + 1) / (q - 1) ^ 2 + (q - 2) * (q - 3) / (q - 1) ^ 2 * x =
          (q ^ r + 1 + (q - 2) * (q - 3) * x) / (q - 1) ^ 2 := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hle (show (0 : ℝ) ≤ 2 * (q - 1) ^ 2 by positivity)
    have hden : (q - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hq1_pos.ne'
    have hsimp : 2 * (q - 1) ^ 2 * ((q ^ r + 1 + (q - 2) * (q - 3) * x) / (q - 1) ^ 2) =
        2 * (q ^ r + 1 + (q - 2) * (q - 3) * x) := by field_simp
    linarith
  suffices hstrict :
      2 * (q ^ r + 1 + (q - 2) * (q - 3) * x) <
        2 * (q - 1) ^ 2 * (⌈(relNormIndex K L : ℚ) / 2⌉₊ : ℝ) by
    have hltR : ((cyclotomicNumber ω (Fintype.card K - 1) a' b' : ℕ) : ℝ) <
        (⌈(relNormIndex K L : ℚ) / 2⌉₊ : ℝ) := by
      nlinarith [sq_pos_of_pos hq1_pos]
    exact_mod_cast hltR
  by_cases hcase : Even (Fintype.card K) ∨ Odd r
  · have hceil_nat : 2 * (Fintype.card K - 1) * ⌈(relNormIndex K L : ℚ) / 2⌉₊ =
        Fintype.card K ^ r + Fintype.card K - 2 := by
      rcases hcase with hqe | hro
      · exact mul_ceil_half_relNormIndex_of_even_card hqe
      · rcases Nat.even_or_odd (Fintype.card K) with hqe | hqo
        · exact mul_ceil_half_relNormIndex_of_even_card hqe
        · exact mul_ceil_half_relNormIndex_of_odd_card_odd_finrank hqo hro
    have hceil_R : 2 * (q - 1) * (⌈(relNormIndex K L : ℚ) / 2⌉₊ : ℝ) = q ^ r + q - 2 := by
      have hcast := congrArg (Nat.cast (R := ℝ)) hceil_nat
      have hpow : 1 ≤ Fintype.card K ^ r := Nat.one_le_pow r _ (by omega)
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega), Nat.cast_one,
        Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at hcast
      exact hcast
    have hdiff :
        2 * (q - 1) ^ 2 * (⌈(relNormIndex K L : ℚ) / 2⌉₊ : ℝ) -
          2 * (q ^ r + 1 + (q - 2) * (q - 3) * x) =
        (q - 3) * (x * (x - 2 * (q - 2)) + q) := by
      have hmul : 2 * (q - 1) ^ 2 * (⌈(relNormIndex K L : ℚ) / 2⌉₊ : ℝ) =
          (q - 1) * (q ^ r + q - 2) := by
        calc
          2 * (q - 1) ^ 2 * (⌈(relNormIndex K L : ℚ) / 2⌉₊ : ℝ) =
              (q - 1) * (2 * (q - 1) * (⌈(relNormIndex K L : ℚ) / 2⌉₊ : ℝ)) := by ring
          _ = (q - 1) * (q ^ r + q - 2) := by rw [hceil_R]
      rw [hmul, ← hx_sq]
      ring
    have hq3_le : q ^ 3 ≤ q ^ r := pow_le_pow_right₀ (by linarith) hr
    have hq3_gt : (2 * (q - 2)) ^ 2 < q ^ 3 := by
      have hfac : q ^ 3 - (2 * (q - 2)) ^ 2 = (q - 4) * q ^ 2 + 16 * (q - 1) := by ring
      nlinarith [sq_nonneg q]
    have hx_gt : 2 * (q - 2) < x := by
      have hsq_lt : (2 * (q - 2)) ^ 2 < x ^ 2 := by linarith
      nlinarith
    have hxterm : 0 < x * (x - 2 * (q - 2)) := mul_pos hx_pos (by linarith)
    have hpos : 0 < (q - 3) * (x * (x - 2 * (q - 2)) + q) :=
      mul_pos (by linarith) (by linarith)
    linarith
  · rw [not_or] at hcase
    have hqo : Odd (Fintype.card K) := Nat.not_even_iff_odd.mp hcase.1
    have hre_even : Even r := Nat.not_odd_iff_even.mp hcase.2
    have hq5_nat : 5 ≤ Fintype.card K := by obtain ⟨t, ht⟩ := hqo; omega
    have hr4 : 4 ≤ r := by obtain ⟨t, ht⟩ := hre_even; omega
    have hq5 : (5 : ℝ) ≤ q := show (5 : ℝ) ≤ (Fintype.card K : ℝ) by exact_mod_cast hq5_nat
    have hceil_nat : 2 * (Fintype.card K - 1) * ⌈(relNormIndex K L : ℚ) / 2⌉₊ =
        Fintype.card K ^ r - 1 :=
      mul_ceil_half_relNormIndex_of_odd_card_even_finrank hqo hre_even
    have hceil_R : 2 * (q - 1) * (⌈(relNormIndex K L : ℚ) / 2⌉₊ : ℝ) = q ^ r - 1 := by
      have hcast := congrArg (Nat.cast (R := ℝ)) hceil_nat
      have hpow : 1 ≤ Fintype.card K ^ r := Nat.one_le_pow r _ (by omega)
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega), Nat.cast_one,
        Nat.cast_sub hpow, Nat.cast_pow, Nat.cast_one] at hcast
      exact hcast
    have hdiff :
        2 * (q - 1) ^ 2 * (⌈(relNormIndex K L : ℚ) / 2⌉₊ : ℝ) -
          2 * (q ^ r + 1 + (q - 2) * (q - 3) * x) =
        x * (q - 3) * (x - 2 * (q - 2)) - (q + 1) := by
      have hmul : 2 * (q - 1) ^ 2 * (⌈(relNormIndex K L : ℚ) / 2⌉₊ : ℝ) =
          (q - 1) * (q ^ r - 1) := by
        calc
          2 * (q - 1) ^ 2 * (⌈(relNormIndex K L : ℚ) / 2⌉₊ : ℝ) =
              (q - 1) * (2 * (q - 1) * (⌈(relNormIndex K L : ℚ) / 2⌉₊ : ℝ)) := by ring
          _ = (q - 1) * (q ^ r - 1) := by rw [hceil_R]
      rw [hmul, ← hx_sq]
      ring
    have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr (by linarith)
    have hx_ge : q ^ 2 ≤ x := by
      calc
        q ^ 2 = (s ^ 2) ^ 2 := by rw [hsq]
        _ = s ^ 4 := by ring
        _ ≤ s ^ r := pow_le_pow_right₀ hs1 hr4
    have hx_ge5q : 5 * q ≤ x := by nlinarith
    have hfac : 19 ≤ x - 2 * (q - 2) := by nlinarith
    have hmul_ge : 10 * q ≤ x * (q - 3) := by nlinarith
    have hpos : 0 < x * (q - 3) * (x - 2 * (q - 2)) - (q + 1) := by nlinarith
    linarith

end LargeFieldBound

/-! ### 6. Complete $\lceil k / 2 \rceil$ Dichotomy for $[L : K] \ge 2$ -/

section Dichotomy

variable {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]

/-- Complete three-way classification of $(a, b)_{|K|-1}$ versus $\lceil k / 2 \rceil$ for
$[L : K] \ge 2$ and $0 \le a, b < |K| - 1$. -/
theorem cyclotomicNumber_half_k_dichotomy (hr : 2 ≤ Module.finrank K L) {ω : Lˣ}
    (hω : Subgroup.zpowers ω = ⊤) {a b : ℕ} (ha : a < Fintype.card K - 1)
    (hb : b < Fintype.card K - 1) :
    (Fintype.card K = 2 →
      (Module.finrank K L = 2 → cyclotomicNumber ω 1 0 0 = ⌈(relNormIndex K L : ℚ) / 2⌉₊) ∧
      (3 ≤ Module.finrank K L → ⌈(relNormIndex K L : ℚ) / 2⌉₊ < cyclotomicNumber ω 1 0 0)) ∧
    (Fintype.card K = 3 →
      cyclotomicNumber ω 2 a b ≤ ⌈(relNormIndex K L : ℚ) / 2⌉₊ ∧
      (cyclotomicNumber ω 2 a b = ⌈(relNormIndex K L : ℚ) / 2⌉₊ ↔
        (Odd (Module.finrank K L) ∧ a = 0 ∧ b = 1) ∨
        (Even (Module.finrank K L) ∧ (a ≠ 0 ∨ b ≠ 0)))) ∧
    (4 ≤ Fintype.card K →
      cyclotomicNumber ω (Fintype.card K - 1) a b < ⌈(relNormIndex K L : ℚ) / 2⌉₊) := by
  refine ⟨fun hq2 ↦ ⟨fun hr2 ↦ ?_, fun hr3 ↦ ?_⟩, fun hq3 ↦ ⟨?_, ?_⟩, fun hq4 ↦ ?_⟩
  · simpa [hq2] using cyclotomicNumber_eq_ceil_half_of_card_eq_two hq2 hr2 hω
  · simpa [hq2] using ceil_half_lt_cyclotomicNumber_of_card_eq_two hq2 hr3 hω
  · simpa [hq3] using cyclotomicNumber_le_ceil_half_of_card_eq_three hq3 hω a b
  · simpa [hq3] using cyclotomicNumber_eq_ceil_half_iff_of_card_eq_three hq3 hω
      (by omega) (by omega)
  · rcases eq_or_lt_of_le hr with hr2 | hr3
    · exact cyclotomicNumber_lt_ceil_half_of_four_le_card_of_finrank_two hq4 hr2.symm hω a b
    · exact cyclotomicNumber_lt_ceil_half_of_four_le_card_of_three_le_finrank hq4 hr3 hω a b

/-- Whenever $|K| \neq 2$ and $[L : K] \ge 2$, $(a, b)_{|K|-1} \le \lceil k / 2 \rceil$ holds for
every $a, b \in \mathbb{N}$. -/
theorem cyclotomicNumber_le_ceil_half_of_card_ne_two (hq : Fintype.card K ≠ 2)
    (hr : 2 ≤ Module.finrank K L) {ω : Lˣ} (hω : Subgroup.zpowers ω = ⊤) (a b : ℕ) :
    cyclotomicNumber ω (Fintype.card K - 1) a b ≤ ⌈(relNormIndex K L : ℚ) / 2⌉₊ := by
  have h1 : 1 < Fintype.card K := Fintype.one_lt_card
  rcases eq_or_ne (Fintype.card K) 3 with hq3 | hq3
  · exact cyclotomicNumber_le_ceil_half_of_card_eq_three hq3 hω a b
  · have hq4 : 4 ≤ Fintype.card K := by omega
    rcases eq_or_lt_of_le hr with hr2 | hr3
    · exact (cyclotomicNumber_lt_ceil_half_of_four_le_card_of_finrank_two hq4 hr2.symm hω a b).le
    · exact (cyclotomicNumber_lt_ceil_half_of_four_le_card_of_three_le_finrank hq4 hr3 hω a b).le

/-- Exact validity characterization of $(a, b)_{|K|-1} \le \lceil k / 2 \rceil$ for $[L : K] \ge 2$:
it fails if and only if $|K| = 2$ and $[L : K] \ge 3$. -/
theorem cyclotomicNumber_le_ceil_half_iff (hr : 2 ≤ Module.finrank K L) {ω : Lˣ}
    (hω : Subgroup.zpowers ω = ⊤) (a b : ℕ) :
    cyclotomicNumber ω (Fintype.card K - 1) a b ≤ ⌈(relNormIndex K L : ℚ) / 2⌉₊ ↔
      ¬ (Fintype.card K = 2 ∧ 3 ≤ Module.finrank K L) := by
  by_cases hq2 : Fintype.card K = 2
  · have hmod : cyclotomicNumber ω (Fintype.card K - 1) a b =
        cyclotomicNumber ω (Fintype.card K - 1) 0 0 := by
      rw [← cyclotomicNumber_mod ω (Fintype.card K - 1) a b, hq2]
      simp only [Nat.reduceSub, Nat.mod_one]
    rw [hmod]
    rcases eq_or_lt_of_le hr with hr2 | hr3
    · have heq := cyclotomicNumber_eq_ceil_half_of_card_eq_two hq2 hr2.symm hω
      exact ⟨fun _ h ↦ by omega, fun _ ↦ heq.le⟩
    · have hlt := ceil_half_lt_cyclotomicNumber_of_card_eq_two hq2 hr3 hω
      exact ⟨fun hle _ ↦ (not_le.mpr hlt) hle, fun h ↦ absurd ⟨hq2, hr3⟩ h⟩
  · exact ⟨fun _ h ↦ hq2 h.1, fun _ ↦ cyclotomicNumber_le_ceil_half_of_card_ne_two hq2 hr hω a b⟩

end Dichotomy

/-! ### 7. Concrete Non-Vacuity Witnesses -/

section Examples

private lemma exists_units_generator (F : Type*) [Field F] [Finite F] :
    ∃ ω : Fˣ, Subgroup.zpowers ω = ⊤ := by
  obtain ⟨ω, hω⟩ := IsCyclic.exists_zpow_surjective (G := Fˣ)
  exact ⟨ω, top_unique fun u _ ↦ Subgroup.mem_zpowers_iff.mpr (hω u)⟩

-- Exact $|K| = 3$, $[L : K] = 3$ witness on `GaloisField 3 3 / ZMod 3`.
example :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let _ : Fintype (GaloisField 3 3) := Fintype.ofFinite _
    ∃ ω : (GaloisField 3 3)ˣ, Subgroup.zpowers ω = ⊤ ∧
      ⌈(relNormIndex (ZMod 3) (GaloisField 3 3) : ℚ) / 2⌉₊ = 7 ∧
      cyclotomicNumber ω 2 0 1 = 7 ∧
      cyclotomicNumber ω 2 0 0 = 6 ∧
      cyclotomicNumber ω 2 0 0 < 7 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : Fintype (GaloisField 3 3) := Fintype.ofFinite _
  obtain ⟨ω, hω⟩ := exists_units_generator (GaloisField 3 3)
  have hq : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  have hr : Module.finrank (ZMod 3) (GaloisField 3 3) = 3 := GaloisField.finrank 3 (by decide)
  have hk : relNormIndex (ZMod 3) (GaloisField 3 3) = 13 := by
    rw [relNormIndex_def, Module.card_eq_pow_finrank (K := ZMod 3) (V := GaloisField 3 3), hq, hr]
    norm_num
  have hceil : ⌈(relNormIndex (ZMod 3) (GaloisField 3 3) : ℚ) / 2⌉₊ = 7 := by
    rw [hk, ceil_half_nat_eq]
  have h01 : cyclotomicNumber ω 2 0 1 = 7 := by
    have hnat := cyclotomicNumber_of_card_eq_three_nat (K := ZMod 3) (L := GaloisField 3 3)
      hq hω (a := 0) (b := 1) (by decide) (by decide)
    rw [hq, hr] at hnat
    have hodd : Odd 3 := ⟨1, rfl⟩
    simp only [Nat.reduceSub, hodd, ↓reduceIte, and_self] at hnat
    omega
  have h00 : cyclotomicNumber ω 2 0 0 = 6 := by
    have hnat := cyclotomicNumber_of_card_eq_three_nat (K := ZMod 3) (L := GaloisField 3 3)
      hq hω (a := 0) (b := 0) (by decide) (by decide)
    rw [hq, hr] at hnat
    have hodd : Odd 3 := ⟨1, rfl⟩
    simp only [Nat.reduceSub, hodd, ↓reduceIte, true_and, zero_ne_one] at hnat
    omega
  exact ⟨ω, hω, hceil, h01, h00, by omega⟩

-- Strict large-field witness on `GaloisField 5 3 / ZMod 5` ($k = 31$, $\lceil k/2 \rceil = 16$).
example :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ : Fintype (GaloisField 5 3) := Fintype.ofFinite _
    ∃ ω : (GaloisField 5 3)ˣ, Subgroup.zpowers ω = ⊤ ∧
      relNormIndex (ZMod 5) (GaloisField 5 3) = 31 ∧
      ⌈(relNormIndex (ZMod 5) (GaloisField 5 3) : ℚ) / 2⌉₊ = 16 ∧
      ∀ a b : ℕ, cyclotomicNumber ω 4 a b < 16 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let _ : Fintype (GaloisField 5 3) := Fintype.ofFinite _
  obtain ⟨ω, hω⟩ := exists_units_generator (GaloisField 5 3)
  have hq : Fintype.card (ZMod 5) = 5 := ZMod.card 5
  have hr : Module.finrank (ZMod 5) (GaloisField 5 3) = 3 := GaloisField.finrank 5 (by decide)
  have hk : relNormIndex (ZMod 5) (GaloisField 5 3) = 31 := by
    rw [relNormIndex_def, Module.card_eq_pow_finrank (K := ZMod 5) (V := GaloisField 5 3), hq, hr]
    norm_num
  have hceil : ⌈(relNormIndex (ZMod 5) (GaloisField 5 3) : ℚ) / 2⌉₊ = 16 := by
    rw [hk, ceil_half_nat_eq]
  refine ⟨ω, hω, hk, hceil, fun a b ↦ ?_⟩
  have hlt := cyclotomicNumber_lt_ceil_half_of_four_le_card_of_three_le_finrank
    (K := ZMod 5) (L := GaloisField 5 3) (by omega : 4 ≤ Fintype.card (ZMod 5)) hr.ge hω a b
  rw [hq, hceil] at hlt
  exact hlt

end Examples

end Papers.arxiv_2604_25461
