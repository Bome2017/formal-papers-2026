module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chahat Ahuja, "Visibility of Lattice Points
   across Polynomials", arXiv:2601.15877, https://arxiv.org/abs/2601.15877. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.EulerProduct.MoebiusFactor
public import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2601_15877.Defs

import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Density for the LCM Visibility Criterion

Formalizes the local residue counts, fixed prime valuations, corrected Euler product constant,
explicit counterexample for `P(x) = x^2 + x`, and repaired asymptotic formula for `eCount P N`
from `main.tex` (`arXiv:2601.15877v1`), Theorem 3.7 (lines 437–481).

## Main declarations

- `Papers.arxiv_2601_15877.modRootCount`: number `ρ_P(p)` of solutions `x : ZMod p` to
  `P(x) ≡ 0 (mod p)`.
- `Papers.arxiv_2601_15877.fixedPrimeVal`: minimum `p`-adic valuation `m_p(P)` of `P(t)` over
  positive integers `t ≥ 1`.
- `Papers.arxiv_2601_15877.primePowerModRootCount`, `Papers.arxiv_2601_15877.lcmPrimeDensity`:
  corrected local root count `ρ_P^*(p)` modulo `p ^ (m_p(P) + 1)` and local density
  `δ_P(p) = ρ_P^*(p) / p ^ (m_p(P) + 1)`.
- `Papers.arxiv_2601_15877.naiveConst`, `Papers.arxiv_2601_15877.exactECountConst`,
  `Papers.arxiv_2601_15877.exactECountConst_eq_naiveConst`: naive Euler product `C_P`, corrected
  Euler product `C_P^*`, convergence proofs, and equality when `m_p(P) = 0` for all primes `p`.
- `Papers.arxiv_2601_15877.exactECountConst_quadraticPoly_one_one_eq`,
  `Papers.arxiv_2601_15877.exactECountConst_quadraticPoly_one_one_ne_naiveConst`:
  counterexample `P(x) = x^2 + x` showing `C_P^* = (3/2) C_P ≠ C_P`.
- `Papers.arxiv_2601_15877.eCount_eq_sum_moebius`, `Papers.arxiv_2601_15877.eCount_asymptotic`,
  `Papers.arxiv_2601_15877.hasPolyDensity_coprimeLcmSet`:
  Möbius inversion formula, error bound `|E_P(N) - C_P^* N^2| ≤ C N (log N)^{deg P}`, and
  asymptotic box density `HasPolyDensity (coprimeLcmSet P) (exactECountConst P)`.

## Source correspondence

- `main.tex:437–459`: `modRootCount`, `naiveConst` (Theorem 3.7 statement).
- `main.tex:461–480`: `fixedPrimeVal`, `primePowerModRootCount`, `lcmPrimeDensity`,
  `exactECountConst`, `eCount_asymptotic`, `hasPolyDensity_coprimeLcmSet` (repaired Theorem 3.7).
-/

@[expose] public section

namespace Papers.arxiv_2601_15877

open Filter Finset Polynomial
open scoped Topology ArithmeticFunction.Moebius

section LocalCountsAndValuations

/-- Number of residue classes `x : ZMod p` satisfying `P.eval x.val % p = 0`. -/
noncomputable def modRootCount (P : ℕ[X]) (p : ℕ) : ℕ :=
  if hp : 0 < p then
    have : NeZero p := ⟨hp.ne'⟩
    ((Finset.univ : Finset (ZMod p)).filter fun x ↦ P.eval x.val % p = 0).card
  else 0

theorem modRootCount_def (P : ℕ[X]) (p : ℕ) :
    modRootCount P p =
      if hp : 0 < p then
        have : NeZero p := ⟨hp.ne'⟩
        ((Finset.univ : Finset (ZMod p)).filter fun x ↦ P.eval x.val % p = 0).card
      else 0 := rfl

/-- Minimum `p`-adic valuation `m_p(P) = min_{t ≥ 1} v_p(P(t))` for `P ≠ 0` and prime `p`,
and `0` otherwise. -/
noncomputable def fixedPrimeVal (P : ℕ[X]) (p : ℕ) : ℕ := by
  classical
  exact if P ≠ 0 ∧ p.Prime then
    @Nat.find (fun v ↦ ∃ t ≥ 1, padicValNat p (P.eval t) = v) (Classical.decPred _)
      ⟨padicValNat p (P.eval 1), 1, le_rfl, rfl⟩
  else 0

theorem fixedPrimeVal_def (P : ℕ[X]) (p : ℕ) :
    fixedPrimeVal P p = by
      classical
      exact if P ≠ 0 ∧ p.Prime then
        @Nat.find (fun v ↦ ∃ t ≥ 1, padicValNat p (P.eval t) = v) (Classical.decPred _)
          ⟨padicValNat p (P.eval 1), 1, le_rfl, rfl⟩
      else 0 := rfl

/-- Number `ρ_P^*(p)` of residues `x : ZMod (p ^ (fixedPrimeVal P p + 1))` satisfying
`p ^ (fixedPrimeVal P p + 1) ∣ P.eval x.val`. -/
noncomputable def primePowerModRootCount (P : ℕ[X]) (p : ℕ) : ℕ :=
  if hp : 0 < p then
    have : NeZero (p ^ (fixedPrimeVal P p + 1)) := ⟨(Nat.pow_pos hp).ne'⟩
    ((Finset.univ : Finset (ZMod (p ^ (fixedPrimeVal P p + 1)))).filter
      fun x ↦ p ^ (fixedPrimeVal P p + 1) ∣ P.eval x.val).card
  else 0

theorem primePowerModRootCount_def (P : ℕ[X]) (p : ℕ) :
    primePowerModRootCount P p =
      if hp : 0 < p then
        have : NeZero (p ^ (fixedPrimeVal P p + 1)) := ⟨(Nat.pow_pos hp).ne'⟩
        ((Finset.univ : Finset (ZMod (p ^ (fixedPrimeVal P p + 1)))).filter
          fun x ↦ p ^ (fixedPrimeVal P p + 1) ∣ P.eval x.val).card
      else 0 := rfl

/-- Local prime divisibility density `ρ_P^*(p) / p ^ (fixedPrimeVal P p + 1)`. -/
noncomputable def lcmPrimeDensity (P : ℕ[X]) (p : ℕ) : ℝ :=
  (primePowerModRootCount P p : ℝ) / (p : ℝ) ^ (fixedPrimeVal P p + 1)

theorem lcmPrimeDensity_def (P : ℕ[X]) (p : ℕ) :
    lcmPrimeDensity P p =
      (primePowerModRootCount P p : ℝ) / (p : ℝ) ^ (fixedPrimeVal P p + 1) := rfl

private lemma eval_modEq_eval_of_modEq (P : ℕ[X]) {m x y : ℕ} (hxy : x ≡ y [MOD m]) :
    P.eval x ≡ P.eval y [MOD m] := by
  rw [eval_eq_sum_range, eval_eq_sum_range]
  induction Finset.range (P.natDegree + 1) using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ((hxy.pow a).mul_left (P.coeff a)).add ih

private lemma eval_mod_eq_eval_mod (P : ℕ[X]) (m x : ℕ) :
    P.eval (x % m) % m = P.eval x % m :=
  eval_modEq_eval_of_modEq P (Nat.mod_modEq x m)

private lemma dvd_eval_mod_iff (P : ℕ[X]) (m x : ℕ) :
    m ∣ P.eval (x % m) ↔ m ∣ P.eval x := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, eval_mod_eq_eval_mod]

private lemma card_zmod_filter_eq_range_filter {m : ℕ} (hm : 0 < m) (Q : ℕ → Prop)
    [DecidablePred Q] :
    (have : NeZero m := ⟨hm.ne'⟩;
      ((Finset.univ : Finset (ZMod m)).filter fun x ↦ Q x.val).card) =
      ((Finset.range m).filter Q).card := by
  have : NeZero m := ⟨hm.ne'⟩
  refine Finset.card_bij (fun x _ ↦ x.val) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ ZMod.val_injective m h)
    (fun r hr ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt x), hx⟩
  · simp only [Finset.mem_filter, Finset.mem_range] at hr
    refine ⟨(r : ZMod m), ?_, ZMod.val_natCast_of_lt hr.1⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_natCast_of_lt hr.1]
    exact hr.2

theorem modRootCount_eq_card_range (P : ℕ[X]) {p : ℕ} (hp : 0 < p) :
    modRootCount P p = ((Finset.range p).filter fun x ↦ p ∣ P.eval x).card := by
  rw [modRootCount_def]
  split_ifs
  exact card_zmod_filter_eq_range_filter hp (fun x ↦ P.eval x % p = 0)

theorem primePowerModRootCount_eq_card_range (P : ℕ[X]) {p : ℕ} (hp : 0 < p) :
    primePowerModRootCount P p =
      ((Finset.range (p ^ (fixedPrimeVal P p + 1))).filter
        fun x ↦ p ^ (fixedPrimeVal P p + 1) ∣ P.eval x).card := by
  rw [primePowerModRootCount_def]
  split_ifs
  exact card_zmod_filter_eq_range_filter (Nat.pow_pos hp)
    (fun x ↦ p ^ (fixedPrimeVal P p + 1) ∣ P.eval x)

theorem fixedPrimeVal_le_padicValNat {P : ℕ[X]} (hP : P ≠ 0) {p : ℕ} (hp : p.Prime)
    {t : ℕ} (ht : 1 ≤ t) :
    fixedPrimeVal P p ≤ padicValNat p (P.eval t) := by
  classical
  rw [fixedPrimeVal_def, ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hP, hp⟩ hnot]
  exact @Nat.find_min' (fun v ↦ ∃ s ≥ 1, padicValNat p (P.eval s) = v) (Classical.decPred _)
    ⟨padicValNat p (P.eval 1), 1, le_rfl, rfl⟩ _ ⟨t, ht, rfl⟩

theorem pow_fixedPrimeVal_dvd_eval {P : ℕ[X]} (hP : P ≠ 0) {p : ℕ} (hp : p.Prime)
    {t : ℕ} (ht : 1 ≤ t) :
    p ^ fixedPrimeVal P p ∣ P.eval t := by
  rw [Nat.pow_dvd_iff_le_multiplicity hp.ne_one (eval_pos_of_pos hP ht).ne', ← Nat.padicValNat_def]
  exact fixedPrimeVal_le_padicValNat hP hp ht

theorem exists_mem_Icc_padicValNat_eq_fixedPrimeVal {P : ℕ[X]} (hP : P ≠ 0) {p : ℕ}
    (hp : p.Prime) :
    ∃ t₀ ∈ Finset.Icc 1 (p ^ (fixedPrimeVal P p + 1)),
      padicValNat p (P.eval t₀) = fixedPrimeVal P p := by
  classical
  have hspec : ∃ t ≥ 1, padicValNat p (P.eval t) = fixedPrimeVal P p := by
    rw [fixedPrimeVal_def, ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hP, hp⟩ hnot]
    exact @Nat.find_spec (fun v ↦ ∃ s ≥ 1, padicValNat p (P.eval s) = v) (Classical.decPred _)
      ⟨padicValNat p (P.eval 1), 1, le_rfl, rfl⟩
  rcases hspec with ⟨t₁, ht₁, hv₁⟩
  set v := fixedPrimeVal P p
  set m := p ^ (v + 1)
  have hm_pos : 0 < m := Nat.pow_pos hp.pos
  let t₀ := if t₁ % m = 0 then m else t₁ % m
  have ht₀_mem : t₀ ∈ Finset.Icc 1 m := by
    simp only [t₀, Finset.mem_Icc]
    split_ifs with h0
    · exact ⟨hm_pos, le_rfl⟩
    · exact ⟨Nat.pos_of_ne_zero h0, (Nat.mod_lt t₁ hm_pos).le⟩
  have ht₀_mod : t₀ % m = t₁ % m := by
    simp only [t₀]
    split_ifs with h0
    · rw [Nat.mod_self, h0]
    · exact Nat.mod_eq_of_lt (Nat.mod_lt t₁ hm_pos)
  have hPt₁_ne : P.eval t₁ ≠ 0 := (eval_pos_of_pos hP ht₁).ne'
  have hPt₀_ne : P.eval t₀ ≠ 0 := (eval_pos_of_pos hP (Finset.mem_Icc.mp ht₀_mem).1).ne'
  have hndvd₁ : ¬ (m ∣ P.eval t₁) := by
    rw [Nat.pow_dvd_iff_le_multiplicity hp.ne_one hPt₁_ne, ← Nat.padicValNat_def, hv₁]
    omega
  have hndvd₀ : ¬ (m ∣ P.eval t₀) := by
    rw [Nat.dvd_iff_mod_eq_zero, ← eval_mod_eq_eval_mod, ht₀_mod, eval_mod_eq_eval_mod,
      ← Nat.dvd_iff_mod_eq_zero]
    exact hndvd₁
  have hlt : padicValNat p (P.eval t₀) < v + 1 := by
    by_contra hge
    apply hndvd₀
    rw [Nat.pow_dvd_iff_le_multiplicity hp.ne_one hPt₀_ne, ← Nat.padicValNat_def]
    omega
  have hge : v ≤ padicValNat p (P.eval t₀) :=
    fixedPrimeVal_le_padicValNat hP hp (Finset.mem_Icc.mp ht₀_mem).1
  exact ⟨t₀, ht₀_mem, by omega⟩

theorem pow_succ_fixedPrimeVal_dvd_of_prime_dvd_lcmCrit {P : ℕ[X]} (hP : P ≠ 0) {a p : ℕ}
    (ha : 0 < a) (hp : p.Prime) (hdvd : p ∣ lcmCrit P a) :
    p ^ (fixedPrimeVal P p + 1) ∣ P.eval a := by
  rw [prime_dvd_lcmCrit_iff hP ha hp] at hdvd
  rcases hdvd with ⟨t, ht, hlt⟩
  have ht1 : 1 ≤ t := (Finset.mem_Ico.mp ht).1
  have hv_le : fixedPrimeVal P p ≤ padicValNat p (P.eval t) :=
    fixedPrimeVal_le_padicValNat hP hp ht1
  rw [Nat.pow_dvd_iff_le_multiplicity hp.ne_one (eval_pos_of_pos hP ha).ne', ← Nat.padicValNat_def]
  omega

theorem prime_dvd_lcmCrit_iff_pow_dvd {P : ℕ[X]} (hP : P ≠ 0) {p : ℕ} (hp : p.Prime) {a : ℕ}
    (ha : p ^ (fixedPrimeVal P p + 1) < a) :
    p ∣ lcmCrit P a ↔ p ^ (fixedPrimeVal P p + 1) ∣ P.eval a := by
  have ha_pos : 0 < a := lt_trans (Nat.pow_pos hp.pos) ha
  refine ⟨pow_succ_fixedPrimeVal_dvd_of_prime_dvd_lcmCrit hP ha_pos hp, fun hdvd ↦ ?_⟩
  rw [prime_dvd_lcmCrit_iff hP ha_pos hp]
  rcases exists_mem_Icc_padicValNat_eq_fixedPrimeVal hP hp with ⟨t₀, ht₀, hv₀⟩
  rcases Finset.mem_Icc.mp ht₀ with ⟨ht₀1, ht₀m⟩
  refine ⟨t₀, Finset.mem_Ico.mpr ⟨ht₀1, lt_of_le_of_lt ht₀m ha⟩, ?_⟩
  rw [Nat.pow_dvd_iff_le_multiplicity hp.ne_one (eval_pos_of_pos hP ha_pos).ne',
    ← Nat.padicValNat_def] at hdvd
  omega

private lemma ne_zero_of_prim {P : ℕ[X]}
    (hprim : Finset.gcd (Finset.range (P.natDegree + 1)) P.coeff = 1) : P ≠ 0 := by
  rintro rfl
  simp at hprim

theorem modRootCount_le_natDegree {P : ℕ[X]}
    (hprim : Finset.gcd (Finset.range (P.natDegree + 1)) P.coeff = 1) {p : ℕ} (hp : p.Prime) :
    modRootCount P p ≤ P.natDegree := by
  have : Fact p.Prime := ⟨hp⟩
  let Q : (ZMod p)[X] := P.map (algebraMap ℕ (ZMod p))
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    have hdvd_all : ∀ i ∈ Finset.range (P.natDegree + 1), p ∣ P.coeff i := by
      intro i _
      have hci : Q.coeff i = 0 := by rw [hQ0, coeff_zero]
      rw [coeff_map, eq_natCast, ZMod.natCast_eq_zero_iff] at hci
      exact hci
    have hdvd_gcd : p ∣ Finset.gcd (Finset.range (P.natDegree + 1)) P.coeff :=
      Finset.dvd_gcd hdvd_all
    rw [hprim] at hdvd_gcd
    exact hp.not_dvd_one hdvd_gcd
  rw [modRootCount_def]
  split_ifs
  · let S := (Finset.univ : Finset (ZMod p)).filter fun x ↦ P.eval x.val % p = 0
    have hcard_le : S.card ≤ Q.roots.card := by
      refine Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).mpr fun x hx ↦ ?_)
      have hx' : x ∈ S := Finset.mem_val.mp hx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
      rw [mem_roots hQ_ne, IsRoot, eval_map]
      have hval : ((Polynomial.eval x.val P : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hx')
      have hcast :
          P.eval₂ (algebraMap ℕ (ZMod p)) x = ((Polynomial.eval x.val P : ℕ) : ZMod p) := by
        rw [eval₂_eq_sum_range, eval_eq_sum_range, Nat.cast_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by simp
      rw [hcast, hval]
    exact hcard_le.trans ((card_roots' Q).trans (natDegree_map_le))
  · exact absurd hp.pos ‹_›

theorem fixedPrimeVal_eq_zero_of_natDegree_lt {P : ℕ[X]}
    (hprim : Finset.gcd (Finset.range (P.natDegree + 1)) P.coeff = 1) {p : ℕ} (hp : p.Prime)
    (hlt : P.natDegree < p) :
    fixedPrimeVal P p = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hP : P ≠ 0 := ne_zero_of_prim hprim
  by_contra hne
  have hv_pos : 1 ≤ fixedPrimeVal P p := Nat.one_le_iff_ne_zero.mpr hne
  have hall : ∀ x : ZMod p, P.eval x.val % p = 0 := by
    intro x
    have hx_pos : 0 < x.val + p := by omega
    have hvdvd : p ^ fixedPrimeVal P p ∣ P.eval (x.val + p) :=
      pow_fixedPrimeVal_dvd_eval hP hp hx_pos
    have hpdvd : p ∣ P.eval (x.val + p) := dvd_trans (dvd_pow_self p (by omega)) hvdvd
    rw [← eval_mod_eq_eval_mod P p, ← Nat.add_mod_right x.val p, eval_mod_eq_eval_mod P p]
    exact Nat.mod_eq_zero_of_dvd hpdvd
  have hcard : modRootCount P p = p := by
    rw [modRootCount_eq_card_range P hp.pos]
    have hfilt : ((Finset.range p).filter fun x ↦ p ∣ P.eval x) = Finset.range p := by
      refine Finset.filter_true_of_mem fun x hx ↦ ?_
      have hmod := hall (x : ZMod p)
      rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hx)] at hmod
      exact Nat.dvd_of_mod_eq_zero hmod
    rw [hfilt, Finset.card_range]
  have hle := modRootCount_le_natDegree hprim hp
  omega

theorem primePowerModRootCount_eq_modRootCount {P : ℕ[X]} {p : ℕ} (hv : fixedPrimeVal P p = 0) :
    primePowerModRootCount P p = modRootCount P p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [primePowerModRootCount_def, modRootCount_def]
  rw [primePowerModRootCount_eq_card_range P hp, modRootCount_eq_card_range P hp, hv, zero_add,
    pow_one]

theorem lcmPrimeDensity_nonneg (P : ℕ[X]) (p : ℕ) : 0 ≤ lcmPrimeDensity P p := by
  rw [lcmPrimeDensity_def]
  positivity

theorem lcmPrimeDensity_le_one (P : ℕ[X]) (p : ℕ) : lcmPrimeDensity P p ≤ 1 := by
  rw [lcmPrimeDensity_def]
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [primePowerModRootCount_def]
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ (fixedPrimeVal P p + 1) := by positivity
  rw [div_le_one hp_pos]
  have hcard : primePowerModRootCount P p ≤ p ^ (fixedPrimeVal P p + 1) := by
    rw [primePowerModRootCount_eq_card_range P hp]
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  exact_mod_cast hcard

theorem lcmPrimeDensity_eq_modRootCount_div (P : ℕ[X]) {p : ℕ} (hv : fixedPrimeVal P p = 0) :
    lcmPrimeDensity P p = (modRootCount P p : ℝ) / (p : ℝ) := by
  rw [lcmPrimeDensity_def, primePowerModRootCount_eq_modRootCount hv, hv, zero_add, pow_one]

theorem lcmPrimeDensity_le_div {P : ℕ[X]}
    (hprim : Finset.gcd (Finset.range (P.natDegree + 1)) P.coeff = 1) {p : ℕ} (hp : p.Prime) :
    lcmPrimeDensity P p ≤ (P.natDegree : ℝ) / (p : ℝ) := by
  by_cases hlt : P.natDegree < p
  · rw [lcmPrimeDensity_eq_modRootCount_div P (fixedPrimeVal_eq_zero_of_natDegree_lt hprim hp hlt)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast modRootCount_le_natDegree hprim hp)
      (Nat.cast_nonneg p)
  · have hle : (1 : ℝ) ≤ (P.natDegree : ℝ) / (p : ℝ) := by
      rw [one_le_div (Nat.cast_pos.mpr hp.pos)]
      exact_mod_cast Nat.le_of_not_lt hlt
    exact (lcmPrimeDensity_le_one P p).trans hle

end LocalCountsAndValuations

section EulerConstantsAndCounterexample

/-- Naive Euler product constant `C_P = ∏_p (1 - ρ_P(p) / p^2)` from Theorem 3.7. -/
noncomputable def naiveConst (P : ℕ[X]) : ℝ :=
  ∏' p : Nat.Primes, (1 - (modRootCount P p : ℝ) / (p : ℝ) ^ 2)

theorem naiveConst_def (P : ℕ[X]) :
    naiveConst P = ∏' p : Nat.Primes, (1 - (modRootCount P p : ℝ) / (p : ℝ) ^ 2) := rfl

/-- Repaired Euler product constant `C_P^* = ∏_p (1 - δ_P(p) / p)`. -/
noncomputable def exactECountConst (P : ℕ[X]) : ℝ :=
  ∏' p : Nat.Primes, (1 - lcmPrimeDensity P p / (p : ℝ))

theorem exactECountConst_def (P : ℕ[X]) :
    exactECountConst P = ∏' p : Nat.Primes, (1 - lcmPrimeDensity P p / (p : ℝ)) := rfl

private lemma summable_inv_primes_sq : Summable (fun p : Nat.Primes ↦ 1 / ((p : ℝ) ^ 2)) := by
  have hnat : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).congr fun n ↦ by simp
  exact hnat.comp_injective Subtype.val_injective

theorem summable_modRootCount_div_sq {P : ℕ[X]}
    (hprim : Finset.gcd (Finset.range (P.natDegree + 1)) P.coeff = 1) :
    Summable (fun p : Nat.Primes ↦ ‖(modRootCount P p : ℝ) / (p : ℝ) ^ 2‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
    (summable_inv_primes_sq.mul_left (P.natDegree : ℝ))
  rw [Real.norm_of_nonneg (by positivity), div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast modRootCount_le_natDegree hprim p.2)
    (by positivity)

theorem summable_lcmPrimeDensity_div {P : ℕ[X]}
    (hprim : Finset.gcd (Finset.range (P.natDegree + 1)) P.coeff = 1) :
    Summable (fun p : Nat.Primes ↦ ‖lcmPrimeDensity P p / (p : ℝ)‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
    (summable_inv_primes_sq.mul_left (P.natDegree : ℝ))
  have hnn : 0 ≤ lcmPrimeDensity P p / (p : ℝ) :=
    div_nonneg (lcmPrimeDensity_nonneg P p) (Nat.cast_nonneg _)
  rw [Real.norm_of_nonneg hnn]
  calc
    lcmPrimeDensity P p / (p : ℝ) ≤ ((P.natDegree : ℝ) / (p : ℝ)) / (p : ℝ) :=
      div_le_div_of_nonneg_right (lcmPrimeDensity_le_div hprim p.2) (Nat.cast_nonneg _)
    _ = (P.natDegree : ℝ) * (1 / (p : ℝ) ^ 2) := by ring

theorem multipliable_naiveConst {P : ℕ[X]}
    (hprim : Finset.gcd (Finset.range (P.natDegree + 1)) P.coeff = 1) :
    Multipliable (fun p : Nat.Primes ↦ 1 - (modRootCount P p : ℝ) / (p : ℝ) ^ 2) :=
  multipliable_one_sub_of_summable (summable_modRootCount_div_sq hprim)

theorem multipliable_exactECountConst {P : ℕ[X]}
    (hprim : Finset.gcd (Finset.range (P.natDegree + 1)) P.coeff = 1) :
    Multipliable (fun p : Nat.Primes ↦ 1 - lcmPrimeDensity P p / (p : ℝ)) :=
  multipliable_one_sub_of_summable (summable_lcmPrimeDensity_div hprim)

theorem exactECountConst_eq_naiveConst {P : ℕ[X]}
    (hfixed : ∀ p : ℕ, p.Prime → fixedPrimeVal P p = 0) :
    exactECountConst P = naiveConst P := by
  rw [exactECountConst_def, naiveConst_def]
  congr 1
  ext p
  rw [lcmPrimeDensity_eq_modRootCount_div P (hfixed p p.2)]
  ring

private lemma quadraticPoly_one_one_prim :
    Finset.gcd (Finset.range ((quadraticPoly 1 1).natDegree + 1))
      (quadraticPoly 1 1).coeff = 1 := by
  have hdeg : (quadraticPoly 1 1).natDegree = 2 := quadraticPoly_natDegree_eq Nat.one_pos
  rw [hdeg]
  have hdvd : Finset.gcd (Finset.range 3) (quadraticPoly 1 1).coeff ∣ 1 := by
    have h1 : (quadraticPoly 1 1).coeff 1 = 1 := by
      rw [quadraticPoly_def]
      simp [coeff_X, coeff_X_pow]
    conv_rhs => rw [← h1]
    exact Finset.gcd_dvd (by decide : 1 ∈ Finset.range 3)
  exact Nat.eq_one_of_dvd_one hdvd

theorem fixedPrimeVal_quadraticPoly_one_one_two :
    fixedPrimeVal (quadraticPoly 1 1) 2 = 1 := by
  have hP : quadraticPoly 1 1 ≠ 0 := ne_zero_of_prim quadraticPoly_one_one_prim
  refine le_antisymm ?_ ?_
  · have h1 := fixedPrimeVal_le_padicValNat hP Nat.prime_two le_rfl
    have heval1 : (quadraticPoly 1 1).eval 1 = 2 := by simp
    rw [heval1, Nat.padicValNat_def, Nat.multiplicity_self (by decide : 1 < 2)] at h1
    exact h1
  · classical
    rw [fixedPrimeVal_def, ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hP, Nat.prime_two⟩ hnot]
    rcases @Nat.find_spec (fun v ↦ ∃ t ≥ 1, padicValNat 2 ((quadraticPoly 1 1).eval t) = v)
      (Classical.decPred _)
      ⟨padicValNat 2 ((quadraticPoly 1 1).eval 1), 1, le_rfl, rfl⟩ with ⟨t, ht, hv⟩
    rw [← hv, Nat.padicValNat_def]
    have heven : 2 ∣ (quadraticPoly 1 1).eval t := by
      rw [quadraticPoly_eval]
      rcases Nat.even_or_odd t with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk]; exact ⟨2 * k ^ 2 + k, by ring⟩
      · rw [hk]; exact ⟨2 * k ^ 2 + 3 * k + 1, by ring⟩
    exact one_le_multiplicity_of_dvd (eval_pos_of_pos hP ht).ne' heven

theorem fixedPrimeVal_quadraticPoly_one_one_of_ne_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    fixedPrimeVal (quadraticPoly 1 1) p = 0 := by
  have hP : quadraticPoly 1 1 ≠ 0 := ne_zero_of_prim quadraticPoly_one_one_prim
  have hle := fixedPrimeVal_le_padicValNat hP hp le_rfl
  have heval1 : (quadraticPoly 1 1).eval 1 = 2 := by simp
  rw [heval1, Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd (by
    intro hdvd
    have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hp_ge2 := hp.two_le
    omega)] at hle
  omega

theorem modRootCount_quadraticPoly_one_one_two :
    modRootCount (quadraticPoly 1 1) 2 = 2 := by
  rw [modRootCount_eq_card_range _ Nat.two_pos]
  have hfilt :
      ((Finset.range 2).filter fun x ↦ 2 ∣ (quadraticPoly 1 1).eval x) = Finset.range 2 := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, quadraticPoly_eval]
    refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, ?_⟩⟩
    interval_cases x <;> decide
  rw [hfilt, Finset.card_range]

theorem primePowerModRootCount_quadraticPoly_one_one_two :
    primePowerModRootCount (quadraticPoly 1 1) 2 = 2 := by
  rw [primePowerModRootCount_eq_card_range _ Nat.two_pos, fixedPrimeVal_quadraticPoly_one_one_two]
  have hfilt : ((Finset.range 4).filter fun x ↦ 4 ∣ (quadraticPoly 1 1).eval x) = {0, 3} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
      quadraticPoly_eval]
    constructor
    · rintro ⟨hx, hdvd⟩
      interval_cases x <;> simp_all
    · rintro (rfl | rfl) <;> decide
  rw [show (2 : ℕ) ^ (1 + 1) = 4 by decide, hfilt]
  decide

theorem lcmPrimeDensity_quadraticPoly_one_one_two :
    lcmPrimeDensity (quadraticPoly 1 1) 2 = 1 / 2 := by
  rw [lcmPrimeDensity_def, primePowerModRootCount_quadraticPoly_one_one_two,
    fixedPrimeVal_quadraticPoly_one_one_two]
  norm_num

theorem exactECountConst_quadraticPoly_one_one_eq :
    exactECountConst (quadraticPoly 1 1) = (3 / 2) * naiveConst (quadraticPoly 1 1) := by
  let P := quadraticPoly 1 1
  let p₂ : Nat.Primes := ⟨2, Nat.prime_two⟩
  let h : Nat.Primes → ℝ := fun p ↦ if p = p₂ then 3 / 2 else 1
  have hh_prod : HasProd h (3 / 2) := hasProd_ite_eq p₂ (3 / 2)
  have hg_prod : HasProd (fun p : Nat.Primes ↦ 1 - (modRootCount P p : ℝ) / (p : ℝ) ^ 2)
      (naiveConst P) :=
    (multipliable_naiveConst quadraticPoly_one_one_prim).hasProd
  have hmul : HasProd (fun p : Nat.Primes ↦ h p * (1 - (modRootCount P p : ℝ) / (p : ℝ) ^ 2))
      ((3 / 2) * naiveConst P) :=
    hh_prod.mul hg_prod
  have heq_fun : (fun p : Nat.Primes ↦ 1 - lcmPrimeDensity P p / (p : ℝ)) =
      (fun p : Nat.Primes ↦ h p * (1 - (modRootCount P p : ℝ) / (p : ℝ) ^ 2)) := by
    ext p
    dsimp [h]
    split_ifs with hp2
    · subst hp2
      simp only [P, p₂, lcmPrimeDensity_quadraticPoly_one_one_two,
        modRootCount_quadraticPoly_one_one_two]
      norm_num
    · have hp_ne2 : (p : ℕ) ≠ 2 := fun h2 ↦ hp2 (Subtype.ext h2)
      rw [lcmPrimeDensity_eq_modRootCount_div P
        (fixedPrimeVal_quadraticPoly_one_one_of_ne_two p.2 hp_ne2)]
      ring
  rw [exactECountConst_def, heq_fun]
  exact hmul.tprod_eq

theorem exactECountConst_quadraticPoly_one_one_ne_naiveConst :
    exactECountConst (quadraticPoly 1 1) ≠ naiveConst (quadraticPoly 1 1) := by
  let P := quadraticPoly 1 1
  have hnaive_ne : naiveConst P ≠ 0 := by
    let f : Nat.Primes → ℂ := fun p ↦ (((modRootCount P p : ℝ) / (p : ℝ) ^ 2 : ℝ) : ℂ)
    have hsumC : Summable (fun p : Nat.Primes ↦ ‖f p‖) := by
      refine (summable_modRootCount_div_sq quadraticPoly_one_one_prim).congr fun p ↦ ?_
      dsimp [P, f]
      rw [Complex.norm_real, Real.norm_eq_abs]
    have hne1 : ∀ p : Nat.Primes, f p ≠ 1 := by
      intro p hp1
      have hreal : (modRootCount P p : ℝ) / (p : ℝ) ^ 2 = 1 := by
        have hre := congrArg Complex.re hp1
        simp only [f, Complex.ofReal_re, Complex.one_re] at hre
        exact hre
      by_cases hp2 : (p : ℕ) = 2
      · rw [hp2, modRootCount_quadraticPoly_one_one_two] at hreal; norm_num at hreal
      · have hp3 : 3 ≤ (p : ℕ) := by have := p.2.two_le; omega
        have hm_le : (modRootCount P p : ℝ) ≤ 2 := by
          have := modRootCount_le_natDegree quadraticPoly_one_one_prim p.2
          rw [quadraticPoly_natDegree_eq Nat.one_pos] at this
          exact_mod_cast this
        have hp_sq : (9 : ℝ) ≤ (p : ℝ) ^ 2 := by
          have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
          nlinarith
        have hlt : (modRootCount P p : ℝ) / (p : ℝ) ^ 2 < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        linarith
    have hprod_ne : (∏' p : Nat.Primes, (1 - f p)) ≠ 0 :=
      (EulerProduct.tprod_one_sub_ne_zero_iff_of_summable_norm hsumC).mpr hne1
    have hre_prod : ((naiveConst P : ℝ) : ℂ) = ∏' p : Nat.Primes, (1 - f p) := by
      have hhas := (multipliable_naiveConst quadraticPoly_one_one_prim).hasProd
      have hhasC : HasProd (fun p : Nat.Primes ↦ (1 - f p)) ((naiveConst P : ℝ) : ℂ) := by
        rw [HasProd, naiveConst_def]
        have hcomp := (Complex.continuous_ofReal.tendsto (naiveConst P)).comp hhas
        rw [naiveConst_def] at hcomp
        simpa [Function.comp_def, f, Complex.ofReal_prod] using hcomp
      exact hhasC.tprod_eq.symm
    intro h0
    apply hprod_ne
    rw [← hre_prod, h0, Complex.ofReal_zero]
  rw [exactECountConst_quadraticPoly_one_one_eq]
  intro heq
  apply hnaive_ne
  linarith

end EulerConstantsAndCounterexample

section MoebiusAndAsymptotics

private lemma sum_divisors_moebius_eq_ite (n : ℕ) :
    ∑ d ∈ n.divisors, (μ d : ℤ) = if n = 1 then 1 else 0 := by
  have h1 : (μ * ArithmeticFunction.zeta : ArithmeticFunction ℤ) n =
      ∑ d ∈ n.divisors, (μ d : ℤ) :=
    ArithmeticFunction.coe_mul_zeta_apply
  rw [← h1, ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]

/-- Exact Möbius inversion formula for `eCount P N` (`main.tex:472`). -/
theorem eCount_eq_sum_moebius {P : ℕ[X]} (hP : P ≠ 0) (N : ℕ) :
    (eCount P N : ℤ) =
      ∑ d ∈ Finset.Icc 1 N,
        (μ d : ℤ) * ((N / d : ℕ) : ℤ) *
          (((Finset.Icc 1 N).filter fun a ↦ d ∣ lcmCrit P a).card : ℤ) := by
  rw [eCount_eq_sum, Nat.cast_sum]
  have hinner : ∀ a ∈ Finset.Icc 1 N,
      (((Finset.Icc 1 N).filter fun b ↦ Nat.Coprime b (lcmCrit P a)).card : ℤ) =
        ∑ d ∈ Finset.Icc 1 N,
          if d ∣ lcmCrit P a then (μ d : ℤ) * ((N / d : ℕ) : ℤ) else 0 := by
    intro a ha
    have hL_pos : 0 < lcmCrit P a := lcmCrit_pos (eval_pos_of_pos hP (Finset.mem_Icc.mp ha).1)
    have hcard :
        (((Finset.Icc 1 N).filter fun b ↦ Nat.Coprime b (lcmCrit P a)).card : ℤ) =
          ∑ b ∈ Finset.Icc 1 N, if Nat.Coprime b (lcmCrit P a) then (1 : ℤ) else 0 := by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> simp
    have hb_eq : ∀ b ∈ Finset.Icc 1 N,
        (if Nat.Coprime b (lcmCrit P a) then (1 : ℤ) else 0) =
          ∑ d ∈ Finset.Icc 1 N, if d ∣ b ∧ d ∣ lcmCrit P a then (μ d : ℤ) else 0 := by
      intro b hb
      have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
      have hg_pos : 0 < Nat.gcd b (lcmCrit P a) := Nat.gcd_pos_of_pos_left _ hb1
      simp only [Nat.Coprime, ← sum_divisors_moebius_eq_ite, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext d
      simp only [Nat.mem_divisors, Nat.dvd_gcd_iff, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨⟨hdb, hdL⟩, _⟩ ↦
        ⟨⟨Nat.pos_of_dvd_of_pos hdb hb1, (Nat.le_of_dvd hb1 hdb).trans (Finset.mem_Icc.mp hb).2⟩,
          hdb, hdL⟩, fun ⟨_, hdb, hdL⟩ ↦ ⟨⟨hdb, hdL⟩, hg_pos.ne'⟩⟩
    rw [hcard, Finset.sum_congr rfl hb_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    by_cases hdL : d ∣ lcmCrit P a
    · simp only [hdL, and_true, ↓reduceIte, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hsub : (Finset.Icc 1 N).filter (d ∣ ·) = (Finset.Icc 1 (N / d)).image (d * ·) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        refine ⟨?_, fun ⟨j, ⟨hj1, hjN⟩, hjk⟩ ↦ hjk ▸
          ⟨⟨Nat.mul_pos hd1 hj1, mul_comm d j ▸ (Nat.le_div_iff_mul_le hd1).mp hjN⟩,
            dvd_mul_right d j⟩⟩
        rintro ⟨⟨hk1, hkN⟩, j, rfl⟩
        have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr fun hj0 ↦ by simp [hj0] at hk1
        exact ⟨j, ⟨hj1, (Nat.le_div_iff_mul_le hd1).mpr (mul_comm d j ▸ hkN)⟩, rfl⟩
      rw [hsub, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega)), Nat.card_Icc,
        Nat.add_sub_cancel, mul_comm]
    · simp [hdL]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring

private noncomputable def modOf (P : ℕ[X]) (d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactors, p ^ (fixedPrimeVal P p + 1)

private noncomputable def rootCountOf (P : ℕ[X]) (d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactors, primePowerModRootCount P p

private noncomputable def densityOf (P : ℕ[X]) (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, lcmPrimeDensity P p

private lemma modOf_pos (P : ℕ[X]) (d : ℕ) : 0 < modOf P d :=
  Finset.prod_pos fun _ hp ↦ Nat.pow_pos (Nat.prime_of_mem_primeFactors hp).pos

private lemma densityOf_eq_div (P : ℕ[X]) (d : ℕ) :
    densityOf P d = (rootCountOf P d : ℝ) / (modOf P d : ℝ) := by
  rw [densityOf, rootCountOf, modOf, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [lcmPrimeDensity_def, Nat.cast_pow]

private lemma card_range_mul_coprime {P : ℕ[X]} {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hcop : Nat.Coprime m₁ m₂) :
    ((Finset.range (m₁ * m₂)).filter fun x ↦ m₁ * m₂ ∣ P.eval x).card =
      ((Finset.range m₁).filter fun x ↦ m₁ ∣ P.eval x).card *
        ((Finset.range m₂).filter fun x ↦ m₂ ∣ P.eval x).card := by
  rw [← Finset.card_product]
  refine Finset.card_bij (fun x _ ↦ (x % m₁, x % m₂)) (fun x hx ↦ ?_) (fun x hx y hy heq ↦ ?_)
    (fun ⟨r₁, r₂⟩ hr ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_range] at hx
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x hm₁),
      (dvd_eval_mod_iff P m₁ x).mpr ((dvd_mul_right m₁ m₂).trans hx.2)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x hm₂),
        (dvd_eval_mod_iff P m₂ x).mpr ((dvd_mul_left m₂ m₁).trans hx.2)⟩⟩
  · simp only [Finset.mem_filter, Finset.mem_range] at hx hy
    have hmod : x ≡ y [MOD m₁ * m₂] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
    rw [Nat.ModEq, Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at hmod
    exact hmod
  · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hr
    rcases hr with ⟨⟨hr₁, hd₁⟩, ⟨hr₂, hd₂⟩⟩
    let cr := Nat.chineseRemainder hcop r₁ r₂
    have hmod₁ : (cr.1 % (m₁ * m₂)) % m₁ = r₁ := by
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right m₁ m₂), cr.2.1, Nat.mod_eq_of_lt hr₁]
    have hmod₂ : (cr.1 % (m₁ * m₂)) % m₂ = r₂ := by
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_left m₂ m₁), cr.2.2, Nat.mod_eq_of_lt hr₂]
    refine ⟨cr.1 % (m₁ * m₂), Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hm₁ hm₂)), ?_⟩, Prod.ext hmod₁ hmod₂⟩
    exact hcop.mul_dvd_of_dvd_of_dvd
      ((dvd_eval_mod_iff P m₁ _).mp (hmod₁.symm ▸ hd₁))
      ((dvd_eval_mod_iff P m₂ _).mp (hmod₂.symm ▸ hd₂))

private lemma card_range_modOf_eq_rootCountOf (P : ℕ[X]) (d : ℕ) :
    ((Finset.range (modOf P d)).filter fun x ↦ modOf P d ∣ P.eval x).card = rootCountOf P d := by
  have hgen : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      ((Finset.range (∏ p ∈ s, p ^ (fixedPrimeVal P p + 1))).filter
        fun x ↦ (∏ p ∈ s, p ^ (fixedPrimeVal P p + 1)) ∣ P.eval x).card =
        ∏ p ∈ s, primePowerModRootCount P p := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert p s hps ih =>
      intro hs
      have hp : p.Prime := hs p (Finset.mem_insert_self p s)
      have hs' : ∀ q ∈ s, q.Prime := fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hps, Finset.prod_insert hps]
      have hcop : Nat.Coprime (p ^ (fixedPrimeVal P p + 1))
          (∏ q ∈ s, q ^ (fixedPrimeVal P q + 1)) :=
        Nat.Coprime.prod_right fun q hq ↦ ((hp.coprime_iff_not_dvd.mpr fun hd ↦
          hps (((Nat.prime_dvd_prime_iff_eq hp (hs' q hq)).mp hd) ▸ hq)).pow _ _)
      rw [card_range_mul_coprime (Nat.pow_pos hp.pos)
        (Finset.prod_pos fun q hq ↦ Nat.pow_pos (hs' q hq).pos) hcop, ih hs',
        primePowerModRootCount_eq_card_range P hp.pos]
  exact hgen d.primeFactors fun _ hp ↦ Nat.prime_of_mem_primeFactors hp

private lemma card_Icc_modOf_eq_rootCountOf (P : ℕ[X]) (d : ℕ) :
    ((Finset.Icc 1 (modOf P d)).filter fun a ↦ modOf P d ∣ P.eval a).card = rootCountOf P d := by
  rw [← card_range_modOf_eq_rootCountOf P d]
  set M := modOf P d
  have hM : 0 < M := modOf_pos P d
  refine Finset.card_bij (fun a _ ↦ a % M) (fun a ha ↦ ?_) (fun a ha b hb heq ↦ ?_)
    (fun r hr ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_Icc] at ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a hM),
      (dvd_eval_mod_iff P M a).mpr ha.2⟩
  · simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb
    rcases eq_or_lt_of_le ha.1.2 with rfl | ha_lt <;>
      rcases eq_or_lt_of_le hb.1.2 with rfl | hb_lt
    · rfl
    · rw [Nat.mod_self, Nat.mod_eq_of_lt hb_lt] at heq; omega
    · rw [Nat.mod_self, Nat.mod_eq_of_lt ha_lt] at heq; omega
    · rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at heq; exact heq
  · simp only [Finset.mem_filter, Finset.mem_range] at hr
    by_cases hr0 : r = 0
    · refine ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hM, le_rfl⟩, ?_⟩,
        by rw [Nat.mod_self, hr0]⟩
      rw [← dvd_eval_mod_iff, Nat.mod_self, ← hr0]; exact hr.2
    · exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hr0, hr.1.le⟩, hr.2⟩,
        Nat.mod_eq_of_lt hr.1⟩

private lemma card_Icc_dvd_eval_eq (P : ℕ[X]) (d N : ℕ) :
    ((Finset.Icc 1 N).filter fun a ↦ modOf P d ∣ P.eval a).card =
      (N / modOf P d) * rootCountOf P d +
        ((Finset.Icc 1 (N % modOf P d)).filter fun a ↦ modOf P d ∣ P.eval a).card := by
  set M := modOf P d
  have hM : 0 < M := modOf_pos P d
  set q := N / M
  have hN : q * M + N % M = N := by dsimp [q]; rw [mul_comm]; exact Nat.div_add_mod N M
  have hsplit : Finset.Icc 1 N = Finset.Icc 1 (q * M) ∪ Finset.Icc (q * M + 1) N := by
    ext a; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (q * M)) (Finset.Icc (q * M + 1) N) :=
    Finset.disjoint_left.mpr fun a ha1 ha2 ↦ by simp only [Finset.mem_Icc] at ha1 ha2; omega
  rw [hsplit, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  congr 1
  · have hbi : ((Finset.Icc 1 (q * M)).filter fun a ↦ M ∣ P.eval a).card =
        (Finset.range q ×ˢ ((Finset.Icc 1 M).filter fun s ↦ M ∣ P.eval s)).card := by
      refine Finset.card_bij (fun a _ ↦ ((a - 1) / M, (a - 1) % M + 1))
        (fun a ha ↦ ?_) (fun a ha b hb heq ↦ ?_) (fun ⟨k, s⟩ hks ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_Icc] at ha
        have hlt : (a - 1) / M < q := (Nat.div_lt_iff_lt_mul hM).mpr (by omega)
        have hs1 : 1 ≤ (a - 1) % M + 1 := by omega
        have hsM : (a - 1) % M + 1 ≤ M := by have := Nat.mod_lt (a - 1) hM; omega
        have ha_eq : a = ((a - 1) / M) * M + ((a - 1) % M + 1) := by
          have := Nat.div_add_mod (a - 1) M; rw [mul_comm M] at this; omega
        have hmod_eq : ((a - 1) % M + 1) % M = a % M := by
          conv_rhs => rw [ha_eq]
          rw [Nat.mul_add_mod']
        refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr hlt,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs1, hsM⟩, ?_⟩⟩
        rw [← dvd_eval_mod_iff, hmod_eq, dvd_eval_mod_iff]; exact ha.2
      · simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb
        have h1 : (a - 1) / M = (b - 1) / M := congrArg Prod.fst heq
        have h2 : (a - 1) % M = (b - 1) % M := by have := congrArg Prod.snd heq; omega
        have da := Nat.div_add_mod (a - 1) M
        have db := Nat.div_add_mod (b - 1) M
        rw [h1, h2] at da; omega
      · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hks
        rcases hks with ⟨hk, ⟨hs1, hsM⟩, hdvd⟩
        refine ⟨k * M + s, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩, ?_⟩
        · dsimp [q] at hk ⊢; have hk1 : k + 1 ≤ N / M := hk; nlinarith
        · rw [← dvd_eval_mod_iff, Nat.mul_add_mod', dvd_eval_mod_iff]; exact hdvd
        · have hsub : k * M + s - 1 = M * k + (s - 1) := by
            rw [mul_comm k M, Nat.add_sub_assoc hs1]
          ext <;> dsimp only
          · rw [hsub, Nat.mul_add_div hM, Nat.div_eq_of_lt (by omega), add_zero]
          · rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
    rw [hbi, Finset.card_product, Finset.card_range, card_Icc_modOf_eq_rootCountOf P d]
  · refine Finset.card_bij (fun a _ ↦ a - q * M) (fun a ha ↦ ?_) (fun a ha b hb heq ↦ ?_)
      (fun s hs ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_Icc] at ha
      have hmod : (a - q * M) % M = a % M := by
        conv_rhs => rw [show a = q * M + (a - q * M) by omega]
        rw [Nat.mul_add_mod']
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [← dvd_eval_mod_iff, hmod, dvd_eval_mod_iff]; exact ha.2
    · simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb; omega
    · simp only [Finset.mem_filter, Finset.mem_Icc] at hs
      refine ⟨q * M + s, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩,
        by omega⟩
      rw [← dvd_eval_mod_iff, Nat.mul_add_mod', dvd_eval_mod_iff]; exact hs.2

private lemma prod_dvd_of_pairwise_coprime {s : Finset ℕ} {f : ℕ → ℕ} {m : ℕ}
    (hcop : Set.Pairwise (s : Set ℕ) fun p q ↦ Nat.Coprime (f p) (f q))
    (hdvd : ∀ p ∈ s, f p ∣ m) : (∏ p ∈ s, f p) ∣ m := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : Nat.Coprime (f a) (∏ p ∈ s, f p) :=
      Nat.Coprime.prod_right fun p hp ↦ hcop (Finset.mem_insert_self a s)
        (Finset.mem_insert_of_mem hp) (fun h ↦ ha (h ▸ hp))
    exact h1.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert a s)))
        fun p hp ↦ hdvd p (Finset.mem_insert_of_mem hp))

private lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private lemma abs_card_lcmCrit_sub_mul_densityOf_le {P : ℕ[X]} (hP : P ≠ 0) {d : ℕ}
    (hd_sq : Squarefree d) (N : ℕ) :
    |(((Finset.Icc 1 N).filter fun a ↦ d ∣ lcmCrit P a).card : ℝ) -
        (N : ℝ) * densityOf P d| ≤ 2 * (rootCountOf P d : ℝ) := by
  set M := modOf P d
  set R := rootCountOf P d
  have hM : 0 < M := modOf_pos P d
  have hd_prod : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hd_sq
  have hcop_pair : Set.Pairwise (d.primeFactors : Set ℕ)
      (fun p q ↦ Nat.Coprime (p ^ (fixedPrimeVal P p + 1)) (q ^ (fixedPrimeVal P q + 1))) := by
    intro p hp q hq hpq
    have hp' := Nat.prime_of_mem_primeFactors (Finset.mem_coe.mp hp)
    have hq' := Nat.prime_of_mem_primeFactors (Finset.mem_coe.mp hq)
    exact (hp'.coprime_iff_not_dvd.mpr fun hd ↦
      hpq ((Nat.prime_dvd_prime_iff_eq hp' hq').mp hd)).pow _ _
  have hcop_id : Set.Pairwise (d.primeFactors : Set ℕ) (fun p q ↦ Nat.Coprime p q) := by
    intro p hp q hq hpq
    have hp' := Nat.prime_of_mem_primeFactors (Finset.mem_coe.mp hp)
    have hq' := Nat.prime_of_mem_primeFactors (Finset.mem_coe.mp hq)
    exact hp'.coprime_iff_not_dvd.mpr fun hd ↦ hpq ((Nat.prime_dvd_prime_iff_eq hp' hq').mp hd)
  have hdvd_imp : ∀ a ≥ 1, d ∣ lcmCrit P a → M ∣ P.eval a := by
    intro a ha hdvd
    dsimp [M, modOf]
    exact prod_dvd_of_pairwise_coprime hcop_pair fun p hp ↦
      pow_succ_fixedPrimeVal_dvd_of_prime_dvd_lcmCrit hP ha
        (Nat.prime_of_mem_primeFactors hp) ((Nat.dvd_of_mem_primeFactors hp).trans hdvd)
  have hgt_iff : ∀ a > M, d ∣ lcmCrit P a ↔ M ∣ P.eval a := by
    intro a ha
    refine ⟨hdvd_imp a (by omega), fun hMa ↦ ?_⟩
    rw [← hd_prod]
    refine prod_dvd_of_pairwise_coprime hcop_id fun p hp ↦ ?_
    have hpow_dvd : p ^ (fixedPrimeVal P p + 1) ∣ M := Finset.dvd_prod_of_mem _ hp
    exact (prime_dvd_lcmCrit_iff_pow_dvd hP (Nat.prime_of_mem_primeFactors hp)
      (lt_of_le_of_lt (Nat.le_of_dvd hM hpow_dvd) ha)).mpr (hpow_dvd.trans hMa)
  have hcard_le1 : ((Finset.Icc 1 N).filter fun a ↦ d ∣ lcmCrit P a).card ≤
      ((Finset.Icc 1 N).filter fun a ↦ M ∣ P.eval a).card := by
    refine Finset.card_le_card fun a ha ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha ⊢
    exact ⟨ha.1, hdvd_imp a ha.1.1 ha.2⟩
  have hcard_le2 : ((Finset.Icc 1 N).filter fun a ↦ M ∣ P.eval a).card ≤
      ((Finset.Icc 1 N).filter fun a ↦ d ∣ lcmCrit P a).card + R := by
    dsimp [R]; rw [← card_Icc_modOf_eq_rootCountOf P d]
    refine (Finset.card_le_card (t := ((Finset.Icc 1 N).filter fun a ↦ d ∣ lcmCrit P a) ∪
      ((Finset.Icc 1 M).filter fun a ↦ M ∣ P.eval a)) fun a ha ↦ ?_).trans
      (Finset.card_union_le _ _)
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union] at ha ⊢
    by_cases haM : a ≤ M
    · exact Or.inr ⟨⟨ha.1.1, haM⟩, ha.2⟩
    · exact Or.inl ⟨ha.1, (hgt_iff a (by omega)).mpr ha.2⟩
  have hM_eq : ((Finset.Icc 1 N).filter fun a ↦ M ∣ P.eval a).card =
      (N / M) * R + ((Finset.Icc 1 (N % M)).filter fun a ↦ M ∣ P.eval a).card :=
    card_Icc_dvd_eval_eq P d N
  have hrem_le : ((Finset.Icc 1 (N % M)).filter fun a ↦ M ∣ P.eval a).card ≤ R := by
    dsimp [R]; rw [← card_Icc_modOf_eq_rootCountOf P d]
    exact Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.Icc_subset_Icc_right (Nat.mod_lt N hM).le))
  have hN_real : ((N / M : ℕ) : ℝ) * (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_mul_le_self N M
  have hN_real2 : (N : ℝ) ≤ ((N / M : ℕ) : ℝ) * (M : ℝ) + (M : ℝ) := by
    have : N ≤ (N / M) * M + M := by
      have := Nat.div_add_mod N M; have := Nat.mod_lt N hM; nlinarith
    exact_mod_cast this
  rw [show (N : ℝ) * densityOf P d = ((N : ℝ) / (M : ℝ)) * (R : ℝ) by rw [densityOf_eq_div]; ring,
    abs_le]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have h1 : (((Finset.Icc 1 N).filter fun a ↦ d ∣ lcmCrit P a).card : ℝ) ≤
      ((N / M : ℕ) : ℝ) * (R : ℝ) + (R : ℝ) := by
    exact_mod_cast (by nlinarith : ((Finset.Icc 1 N).filter fun a ↦ d ∣ lcmCrit P a).card ≤
      (N / M) * R + R)
  have h2 : ((N / M : ℕ) : ℝ) * (R : ℝ) ≤
      (((Finset.Icc 1 N).filter fun a ↦ d ∣ lcmCrit P a).card : ℝ) + (R : ℝ) := by
    exact_mod_cast (by nlinarith : (N / M) * R ≤
      ((Finset.Icc 1 N).filter fun a ↦ d ∣ lcmCrit P a).card + R)
  constructor
  · have : (N : ℝ) / (M : ℝ) ≤ ((N / M : ℕ) : ℝ) + 1 := by rw [div_le_iff₀ hM_pos]; linarith
    nlinarith
  · have : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / (M : ℝ) := by rw [le_div_iff₀ hM_pos]; exact hN_real
    nlinarith

private lemma densityOf_le_pow_div {P : ℕ[X]}
    (hprim : Finset.gcd (Finset.range (P.natDegree + 1)) P.coeff = 1) {d : ℕ}
    (hd_sq : Squarefree d) :
    densityOf P d ≤ (P.natDegree : ℝ) ^ d.primeFactors.card / (d : ℝ) := by
  rw [densityOf]
  have hd_prod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd_sq]
  rw [hd_prod, ← Finset.prod_const, ← Finset.prod_div_distrib]
  exact finset_prod_le_prod d.primeFactors (fun p _ ↦ lcmPrimeDensity_nonneg P p) fun p hp ↦
    lcmPrimeDensity_le_div hprim (Nat.prime_of_mem_primeFactors hp)

private lemma densityOf_coprime_mul {P : ℕ[X]} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) :
    densityOf P (m * n) = densityOf P m * densityOf P n := by
  rw [densityOf, densityOf, densityOf, Nat.primeFactors_mul hm.ne' hn.ne',
    Finset.prod_union (Nat.Coprime.disjoint_primeFactors hcop)]

private lemma summable_densityOf_div_mul_moebius {P : ℕ[X]}
    (hprim : Finset.gcd (Finset.range (P.natDegree + 1)) P.coeff = 1) :
    Summable (fun q : ℕ ↦ ‖(densityOf P q / (q : ℝ)) * (μ q : ℝ)‖) := by
  set k := P.natDegree
  let ε : ℝ := 1 / (2 * ((k : ℝ) + 1))
  have hε : 0 < ε := by positivity
  set C₁ := (Nat.divisorRpowBoundConst ε) ^ k
  have hC₁_pos : 0 < C₁ := pow_pos (Nat.divisorRpowBoundConst_pos hε) k
  have hsum_rpow : Summable (fun q : ℕ ↦ C₁ * (1 / ((q : ℝ) * Real.sqrt q))) := by
    have h32 : Summable (fun q : ℕ ↦ 1 / (q : ℝ) ^ (3 / 2 : ℝ)) :=
      (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)).congr fun q ↦ by simp
    refine (h32.mul_left C₁).congr fun q ↦ ?_
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · congr 1
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hq_pos.le (by norm_num)]; norm_num
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ ?_) hsum_rpow
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  by_cases hsq : Squarefree q
  · have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq0)
    have hmu : |(μ q : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have h2pow : (k : ℝ) ^ q.primeFactors.card ≤ (q.divisors.card : ℝ) ^ k := by
      have h2 : (2 : ℝ) ^ q.primeFactors.card ≤ q.divisors.card := by
        exact_mod_cast Nat.two_pow_card_primeFactors_le_card_divisors hq0
      calc
        (k : ℝ) ^ q.primeFactors.card ≤ ((2 : ℝ) ^ k) ^ q.primeFactors.card :=
          pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast Nat.lt_two_pow_self.le) _
        _ = ((2 : ℝ) ^ q.primeFactors.card) ^ k := by rw [← pow_mul, mul_comm, pow_mul]
        _ ≤ (q.divisors.card : ℝ) ^ k := pow_le_pow_left₀ (by positivity) h2 k
    have hdiv_rpow : (q.divisors.card : ℝ) ^ k ≤ C₁ * Real.sqrt q := by
      calc
        (q.divisors.card : ℝ) ^ k ≤ (Nat.divisorRpowBoundConst ε * (q : ℝ) ^ ε) ^ k :=
          pow_le_pow_left₀ (Nat.cast_nonneg _)
            (Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε q) k
        _ = C₁ * (q : ℝ) ^ (ε * (k : ℝ)) := by rw [mul_pow, ← Real.rpow_mul_natCast hq_pos.le]
        _ ≤ C₁ * (q : ℝ) ^ (1 / 2 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
            (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq0) ?_) hC₁_pos.le
          dsimp [ε]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        _ = C₁ * Real.sqrt q := by rw [Real.sqrt_eq_rpow]
    have hdens_nn : 0 ≤ densityOf P q :=
      Finset.prod_nonneg fun p _ ↦ lcmPrimeDensity_nonneg P p
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg hdens_nn,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q)]
    calc
      (densityOf P q / (q : ℝ)) * |(μ q : ℝ)|
        ≤ densityOf P q / (q : ℝ) :=
          mul_le_of_le_one_right (div_nonneg hdens_nn (Nat.cast_nonneg q)) hmu
      _ ≤ ((k : ℝ) ^ q.primeFactors.card / (q : ℝ)) / (q : ℝ) :=
          div_le_div_of_nonneg_right (densityOf_le_pow_div hprim hsq) hq_pos.le
      _ ≤ ((C₁ * Real.sqrt q) / (q : ℝ)) / (q : ℝ) :=
          div_le_div_of_nonneg_right
            (div_le_div_of_nonneg_right (h2pow.trans hdiv_rpow) hq_pos.le) hq_pos.le
      _ = C₁ * (1 / ((q : ℝ) * Real.sqrt q)) := by
          have hsp : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
          field_simp [hq_pos.ne', hsp.ne']; rw [Real.sq_sqrt hq_pos.le]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, Int.cast_zero, mul_zero,
      norm_zero]
    positivity

private lemma tsum_densityOf_div_mul_moebius_eq_exactECountConst {P : ℕ[X]}
    (hprim : Finset.gcd (Finset.range (P.natDegree + 1)) P.coeff = 1) :
    (∑' q : ℕ, (densityOf P q / (q : ℝ)) * (μ q : ℝ)) = exactECountConst P := by
  let G : ℕ → ℂ := fun q ↦ ((densityOf P q / (q : ℝ) : ℝ) : ℂ)
  have hG₁ : G 1 = 1 := by simp [G, densityOf]
  have hGmul : ∀ {m n : ℕ}, 0 < m → 0 < n → m.Coprime n → G (m * n) = G m * G n := by
    intro m n hm hn hcop; dsimp [G]
    rw [densityOf_coprime_mul hm hn hcop, Nat.cast_mul]; push_cast; ring
  have hsumC : Summable (fun q : ℕ ↦ ‖G q * (μ q : ℂ)‖) := by
    refine (summable_densityOf_div_mul_moebius hprim).congr fun q ↦ ?_
    dsimp [G]
    rw [norm_mul, Complex.norm_real, Complex.norm_intCast, Real.norm_eq_abs]
    exact abs_mul (densityOf P q / (q : ℝ)) (μ q : ℝ)
  have hC := EulerProduct.tsum_mul_moebius_eq_tprod hG₁ hGmul hsumC
  have hsum_re : (∑' q : ℕ, G q * (μ q : ℂ)).re =
      ∑' q : ℕ, (densityOf P q / (q : ℝ)) * (μ q : ℝ) := by
    rw [Complex.re_tsum hsumC.of_norm]; exact tsum_congr fun q ↦ by simp [G]
  have hhasR : HasProd (fun p : Nat.Primes ↦ 1 - G p) ((exactECountConst P : ℝ) : ℂ) := by
    have hcomp := (Complex.continuous_ofReal.tendsto (exactECountConst P)).comp
      (multipliable_exactECountConst hprim).hasProd
    rw [exactECountConst_def] at hcomp
    have hfn_eq : (fun s : Finset Nat.Primes ↦ ∏ p ∈ s, (1 - G p)) =
        (Complex.ofReal ∘ fun s : Finset Nat.Primes ↦
          ∏ p ∈ s, (1 - lcmPrimeDensity P p / (p : ℝ))) := by
      ext s
      simp only [Function.comp_def, Complex.ofReal_prod, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_div, Complex.ofReal_natCast, G, densityOf]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [p.2.primeFactors, Finset.prod_singleton]
    rw [HasProd, hfn_eq]; exact hcomp
  rw [← hsum_re, congrArg Complex.re hC, hhasR.tprod_eq, Complex.ofReal_re]

private lemma sum_Icc_densityOf_le {P : ℕ[X]}
    (hprim : Finset.gcd (Finset.range (P.natDegree + 1)) P.coeff = 1) {N : ℕ} (hN : 2 ≤ N) :
    ∑ d ∈ (Finset.Icc 1 N).filter Squarefree, densityOf P d ≤
      Real.exp ((P.natDegree : ℝ) * 6) * (Real.log (N : ℝ)) ^ P.natDegree := by
  set k := P.natDegree
  set Pprod := ∏ p ∈ Nat.primesLE N, p
  have hPprod_ne : Pprod ≠ 0 :=
    (Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primesLE hp).pos).ne'
  have hsub : (Finset.Icc 1 N).filter Squarefree ⊆ Pprod.divisors.filter Squarefree := by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hd ⊢
    rcases hd with ⟨⟨hd1, hdN⟩, hsq⟩
    refine ⟨⟨?_, hPprod_ne⟩, hsq⟩
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    refine Finset.prod_dvd_prod_of_subset _ _ id fun p hp ↦ ?_
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.le_of_dvd hd1 (Nat.dvd_of_mem_primeFactors hp)).trans hdN,
      Nat.prime_of_mem_primeFactors hp⟩
  calc
    ∑ d ∈ (Finset.Icc 1 N).filter Squarefree, densityOf P d
      ≤ ∑ d ∈ Pprod.divisors.filter Squarefree, (k : ℝ) ^ d.primeFactors.card / (d : ℝ) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ ↦
          Finset.prod_nonneg fun p _ ↦ lcmPrimeDensity_nonneg P p).trans
          (Finset.sum_le_sum fun d hd ↦ densityOf_le_pow_div hprim (Finset.mem_filter.mp hd).2)
    _ = ∏ p ∈ Pprod.primeFactors, (1 + (k : ℝ) / (p : ℝ)) :=
        (Nat.prod_primeFactors_one_add_div_eq_sum_filter_squarefree (k : ℝ) hPprod_ne).symm
    _ = ∏ p ∈ Nat.primesLE N, (1 + (k : ℝ) / (p : ℝ)) := by
        congr 1; rw [Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primesLE hp]
    _ ≤ ∏ p ∈ Nat.primesLE N, Real.exp ((k : ℝ) / (p : ℝ)) :=
        finset_prod_le_prod (Nat.primesLE N) (fun _ _ ↦ by positivity) fun p _ ↦ by
          linarith [Real.add_one_le_exp ((k : ℝ) / (p : ℝ))]
    _ = Real.exp (∑ p ∈ Nat.primesLE N, (k : ℝ) / (p : ℝ)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp ((k : ℝ) * (Real.log (Real.log (N : ℝ)) + 6)) := by
        refine Real.exp_le_exp.mpr ?_
        simp_rw [div_eq_mul_inv]; rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Nat.sum_primesLE_inv_le hN) (Nat.cast_nonneg k)
    _ = Real.exp ((k : ℝ) * 6) * (Real.log (N : ℝ)) ^ k := by
        have hlogN : 0 < Real.log (N : ℝ) :=
          Real.log_pos (lt_of_lt_of_le one_lt_two (by exact_mod_cast hN))
        rw [mul_add, Real.exp_add, Real.exp_nat_mul, Real.exp_log hlogN, mul_comm]

private lemma tail_densityOf_div_le {P : ℕ[X]}
    (hprim : Finset.gcd (Finset.range (P.natDegree + 1)) P.coeff = 1) :
    ∃ C_tail > 0, ∀ N : ℕ, 2 ≤ N →
      |∑' q : ℕ, (densityOf P q / (q : ℝ)) * (μ q : ℝ) -
          ∑ d ∈ Finset.Icc 1 N, (densityOf P d / (d : ℝ)) * (μ d : ℝ)| ≤
        C_tail * (Real.log (N : ℝ)) ^ P.natDegree / (N : ℝ) := by
  set k := P.natDegree
  have hsum := summable_densityOf_div_mul_moebius hprim
  set C_S := Real.exp ((k : ℝ) * 6)
  have hC_S : 0 < C_S := Real.exp_pos _
  let m : ℕ := 2 * (k + 1)
  have hm_pos : (0 : ℝ) < m := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C_log : ℝ := (1 + (m : ℝ) / Real.log 2) ^ k
  have hC_log : 0 < C_log := by positivity
  refine ⟨3 * C_S * C_log, by positivity, fun N hN ↦ ?_⟩
  have hlogN_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (lt_of_lt_of_le one_lt_two (by exact_mod_cast hN))
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsum_ite : Summable (fun q : ℕ ↦
      if N < q then (densityOf P q / (q : ℝ)) * (μ q : ℝ) else 0) :=
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun q ↦ by
      split_ifs
      · exact le_rfl
      · rw [norm_zero]; exact norm_nonneg _) hsum)
  have hdiff_eq : (∑' q : ℕ, (densityOf P q / (q : ℝ)) * (μ q : ℝ)) -
      ∑ d ∈ Finset.Icc 1 N, (densityOf P d / (d : ℝ)) * (μ d : ℝ) =
      ∑' q : ℕ, if N < q then (densityOf P q / (q : ℝ)) * (μ q : ℝ) else 0 := by
    have hsplit := hsum.of_norm.sum_add_tsum_nat_add (N + 1)
    have hrange_ins : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext q; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange_ins, Finset.sum_insert (by simp),
      show (densityOf P 0 / ((0 : ℕ) : ℝ)) * (μ 0 : ℝ) = 0 by simp, zero_add] at hsplit
    have hsplit2 := hsum_ite.sum_add_tsum_nat_add (N + 1)
    have hzero2 : ∑ q ∈ Finset.range (N + 1),
        (if N < q then (densityOf P q / (q : ℝ)) * (μ q : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun q hq ↦
        ite_eq_right_iff.mpr fun hgt ↦ absurd (Finset.mem_range.mp hq) (by omega)
    have htail_eq : (∑' i : ℕ, if N < i + (N + 1) then
        (densityOf P (i + (N + 1)) / ((i + (N + 1) : ℕ) : ℝ)) * (μ (i + (N + 1)) : ℝ) else 0) =
        ∑' i : ℕ, (densityOf P (i + (N + 1)) / ((i + (N + 1) : ℕ) : ℝ)) *
          (μ (i + (N + 1)) : ℝ) :=
      tsum_congr fun i ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd (by omega : N < i + (N + 1)) hnot
    rw [hzero2, zero_add, htail_eq] at hsplit2; linarith
  rw [hdiff_eq]
  have hpartial : ∀ M : ℕ,
      |∑ q ∈ Finset.range M, if N < q then (densityOf P q / (q : ℝ)) * (μ q : ℝ) else 0| ≤
        3 * C_S * C_log * (Real.log (N : ℝ)) ^ k / (N : ℝ) := by
    intro M
    by_cases hMN : M ≤ N + 1
    · rw [Finset.sum_eq_zero fun q hq ↦ ite_eq_right_iff.mpr fun hgt ↦
        absurd (Finset.mem_range.mp hq) (by omega), abs_zero]; positivity
    set K := M - 1
    have hKN : N + 1 ≤ K := by omega
    have hrange_eq : (∑ q ∈ Finset.range M,
        if N < q then (densityOf P q / (q : ℝ)) * (μ q : ℝ) else 0) =
        ∑ q ∈ Finset.Icc (N + 1) K, (densityOf P q / (q : ℝ)) * (μ q : ℝ) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext q; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hrange_eq]
    let a : ℕ → ℝ := fun q ↦ if Squarefree q then densityOf P q else 0
    let S : ℕ → ℝ := fun n ↦ ∑ q ∈ Finset.Icc 1 n, a q
    have habs_le : |∑ q ∈ Finset.Icc (N + 1) K, (densityOf P q / (q : ℝ)) * (μ q : ℝ)| ≤
        ∑ q ∈ Finset.Icc (N + 1) K, a q / (q : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
      by_cases hsq : Squarefree q
      · have hdens_nn : 0 ≤ densityOf P q :=
          Finset.prod_nonneg fun p _ ↦ lcmPrimeDensity_nonneg P p
        have hmu : |(μ q : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        simp only [a, hsq, ↓reduceIte, abs_mul, abs_div, abs_of_nonneg hdens_nn,
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q)]
        exact mul_le_of_le_one_right (div_nonneg hdens_nn (Nat.cast_nonneg q)) hmu
      · simp [a, hsq, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    have hS_bound : ∀ n : ℕ, 2 ≤ n → S n ≤ C_S * (Real.log (n : ℝ)) ^ k := by
      intro n hn; dsimp [S, a]; rw [← Finset.sum_filter]; exact sum_Icc_densityOf_le hprim hn
    have hlog_growth : ∀ n : ℕ, N ≤ n →
        (Real.log (n : ℝ)) ^ k ≤ C_log * (Real.log (N : ℝ)) ^ k * (Real.sqrt n / Real.sqrt N) := by
      intro n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hx_ge1 : (1 : ℝ) ≤ (n : ℝ) / (N : ℝ) := (one_le_div hN_pos).mpr (by exact_mod_cast hn)
      set x := (n : ℝ) / (N : ℝ)
      have hx_pos : 0 < x := by positivity
      have hlog_x : Real.log x ≤ (m : ℝ) * x ^ (1 / (m : ℝ)) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (1 / (m : ℝ)))
        rw [Real.log_rpow hx_pos _] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 hm_pos.le
        field_simp [hm_pos.ne'] at h2; nlinarith
      have hlog_n : Real.log (n : ℝ) ≤ (1 + (m : ℝ) / Real.log 2) * Real.log (N : ℝ) *
          x ^ (1 / (m : ℝ)) := by
        have hn_eq : (n : ℝ) = (N : ℝ) * x := by dsimp [x]; field_simp [hN_pos.ne']
        rw [hn_eq, Real.log_mul hN_pos.ne' hx_pos.ne']
        have hlog2_le : Real.log 2 ≤ Real.log (N : ℝ) :=
          Real.log_le_log two_pos (by exact_mod_cast hN)
        have h1_le : Real.log (N : ℝ) ≤ Real.log (N : ℝ) * x ^ (1 / (m : ℝ)) :=
          le_mul_of_one_le_right hlogN_pos.le (Real.one_le_rpow hx_ge1 (by positivity))
        have hlogx_le : Real.log x ≤ ((m : ℝ) / Real.log 2) * Real.log (N : ℝ) *
            x ^ (1 / (m : ℝ)) := by
          calc
            Real.log x ≤ (m : ℝ) * x ^ (1 / (m : ℝ)) := hlog_x
            _ = ((m : ℝ) / Real.log 2) * Real.log 2 * x ^ (1 / (m : ℝ)) := by
              field_simp [hlog2_pos.ne']
            _ ≤ ((m : ℝ) / Real.log 2) * Real.log (N : ℝ) * x ^ (1 / (m : ℝ)) := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlog2_le (by positivity)) (by positivity)
        linarith
      calc
        (Real.log (n : ℝ)) ^ k ≤ ((1 + (m : ℝ) / Real.log 2) * Real.log (N : ℝ) *
            x ^ (1 / (m : ℝ))) ^ k := pow_le_pow_left₀ (Real.log_natCast_nonneg n) hlog_n k
        _ = C_log * (Real.log (N : ℝ)) ^ k * (x ^ (1 / (m : ℝ))) ^ k := by
            dsimp [C_log]; rw [mul_pow, mul_pow]
        _ ≤ C_log * (Real.log (N : ℝ)) ^ k * (Real.sqrt n / Real.sqrt N) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← Real.rpow_mul_natCast hx_pos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
              ← Real.div_rpow hn_pos.le hN_pos.le]
            refine Real.rpow_le_rpow_of_exponent_le hx_ge1 ?_
            dsimp [m]; rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            push_cast; linarith
    have habel : ∀ L : ℕ, N + 1 ≤ L →
        ∑ q ∈ Finset.Icc (N + 1) L, a q / (q : ℝ) =
          S L / (L : ℝ) - S N / ((N + 1 : ℕ) : ℝ) +
            ∑ n ∈ Finset.Ico (N + 1) L, S n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by
      have hS_step : ∀ n : ℕ, S (n + 1) = S n + a (n + 1) := by
        intro n
        have hsub : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        dsimp [S]; rw [hsub, Finset.sum_insert (by simp)]; ring
      intro L hL; induction L, hL using Nat.le_induction with
      | base =>
        rw [Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, add_zero,
          hS_step N]; ring
      | succ L hL ih =>
        have hIcc : Finset.Icc (N + 1) (L + 1) = insert (L + 1) (Finset.Icc (N + 1) L) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih, Finset.sum_Ico_succ_top hL, hS_step L]; ring
    have htele : ∑ n ∈ Finset.Ico (N + 1) K, 1 / ((n : ℝ) * Real.sqrt n) ≤ 2 / Real.sqrt N := by
      have hstep : ∀ n ∈ Finset.Ico (N + 1) K,
          1 / ((n : ℝ) * Real.sqrt n) ≤
            2 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 2 / Real.sqrt (n : ℝ) := by
        intro n hn
        have hn1 : N + 1 ≤ n := (Finset.mem_Ico.mp hn).1
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        set u := Real.sqrt ((n - 1 : ℕ) : ℝ)
        set v := Real.sqrt (n : ℝ)
        have hu : 0 < u := Real.sqrt_pos.mpr hn1_pos
        have hv : 0 < v := Real.sqrt_pos.mpr hn_pos
        have huv : u ≤ v := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n 1)
        have hsq : v ^ 2 - u ^ 2 = 1 := by
          rw [Real.sq_sqrt hn_pos.le, Real.sq_sqrt hn1_pos.le, Nat.cast_sub (by omega : 1 ≤ n),
            Nat.cast_one]; ring
        have hdiff : 2 / u - 2 / v = 2 / (u * v * (v + u)) := by
          field_simp [hu.ne', hv.ne', (by positivity : 0 < v + u).ne']; nlinarith
        rw [hdiff, div_le_div_iff₀ (by positivity) (by positivity)]
        have hv2 : v ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
        nlinarith [mul_le_mul_of_nonneg_right huv hv.le]
      have htele_eq : ∀ L : ℕ, N + 1 ≤ L →
          ∑ n ∈ Finset.Ico (N + 1) L,
            (2 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 2 / Real.sqrt (n : ℝ)) =
            2 / Real.sqrt (N : ℝ) - 2 / Real.sqrt ((L - 1 : ℕ) : ℝ) := by
        intro L hL; induction L, hL using Nat.le_induction with
        | base => simp
        | succ L hL ih =>
          rw [Finset.sum_Ico_succ_top hL, ih]; simp only [Nat.add_sub_cancel]; ring
      linarith [(Finset.sum_le_sum hstep).trans_eq (htele_eq K hKN),
        (by positivity : 0 ≤ 2 / Real.sqrt ((K - 1 : ℕ) : ℝ))]
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
    have hSN_nn : 0 ≤ S N := Finset.sum_nonneg fun q _ ↦ by
      dsimp [a]; split_ifs
      · exact Finset.prod_nonneg fun p _ ↦ lcmPrimeDensity_nonneg P p
      · exact le_rfl
    have hhead : S K / (K : ℝ) ≤ C_S * C_log * (Real.log (N : ℝ)) ^ k / (N : ℝ) := by
      have hSK := (hS_bound K (by omega)).trans
        (mul_le_mul_of_nonneg_left (hlog_growth K (by omega)) hC_S.le)
      have hsqrtK_pos : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK_pos
      have hsqrt_le : Real.sqrt N ≤ Real.sqrt K :=
        Real.sqrt_le_sqrt (by exact_mod_cast (by omega : N ≤ K))
      have hK_sq : Real.sqrt K * Real.sqrt K = (K : ℝ) := Real.mul_self_sqrt hK_pos.le
      have hN_sq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
      calc
        S K / (K : ℝ) ≤ (C_S * (C_log * (Real.log (N : ℝ)) ^ k *
            (Real.sqrt K / Real.sqrt N))) / (K : ℝ) := div_le_div_of_nonneg_right hSK hK_pos.le
        _ = (C_S * C_log * (Real.log (N : ℝ)) ^ k) * (Real.sqrt K / ((K : ℝ) * Real.sqrt N)) := by
            ring
        _ ≤ (C_S * C_log * (Real.log (N : ℝ)) ^ k) * (1 / (N : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_div_iff₀ (by positivity) hN_pos]
            calc
              Real.sqrt K * (N : ℝ) = Real.sqrt K * (Real.sqrt N * Real.sqrt N) := by rw [hN_sq]
              _ = (Real.sqrt K * Real.sqrt N) * Real.sqrt N := by ring
              _ ≤ (Real.sqrt K * Real.sqrt K) * Real.sqrt N :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hsqrt_le hsqrtK_pos.le) (Real.sqrt_nonneg N)
              _ = 1 * ((K : ℝ) * Real.sqrt N) := by rw [hK_sq]; ring
        _ = C_S * C_log * (Real.log (N : ℝ)) ^ k / (N : ℝ) := by ring
    have hmid : ∑ n ∈ Finset.Ico (N + 1) K,
        S n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) ≤
        2 * C_S * C_log * (Real.log (N : ℝ)) ^ k / (N : ℝ) := by
      calc
        ∑ n ∈ Finset.Ico (N + 1) K, S n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ))
          ≤ ∑ n ∈ Finset.Ico (N + 1) K,
              (C_S * C_log * (Real.log (N : ℝ)) ^ k / Real.sqrt N) *
                (1 / ((n : ℝ) * Real.sqrt n)) := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            have hn1 : N + 1 ≤ n := (Finset.mem_Ico.mp hn).1
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
            have hdiff_nn : 0 ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) :=
              sub_nonneg.mpr (one_div_le_one_div_of_le hn_pos (by exact_mod_cast Nat.le_succ n))
            have hSn := (hS_bound n (by omega)).trans
              (mul_le_mul_of_nonneg_left (hlog_growth n (by omega)) hC_S.le)
            have hdiff_le : 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by
              rw [show (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 by push_cast; ring,
                div_sub_div _ _ hn_pos.ne' (by positivity),
                div_le_div_iff₀ (by positivity) (sq_pos_of_pos hn_pos)]; nlinarith
            refine (mul_le_mul hSn hdiff_le hdiff_nn (by positivity)).trans_eq ?_
            field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne',
              (Real.sqrt_pos.mpr hN_pos).ne']
            rw [Real.sq_sqrt hn_pos.le]
        _ = (C_S * C_log * (Real.log (N : ℝ)) ^ k / Real.sqrt N) *
              ∑ n ∈ Finset.Ico (N + 1) K, 1 / ((n : ℝ) * Real.sqrt n) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (C_S * C_log * (Real.log (N : ℝ)) ^ k / Real.sqrt N) * (2 / Real.sqrt N) :=
            mul_le_mul_of_nonneg_left htele (by positivity)
        _ = 2 * C_S * C_log * (Real.log (N : ℝ)) ^ k / (N : ℝ) := by
            field_simp [(Real.sqrt_pos.mpr hN_pos).ne']; rw [Real.sq_sqrt hN_pos.le]
    calc
      |∑ q ∈ Finset.Icc (N + 1) K, (densityOf P q / (q : ℝ)) * (μ q : ℝ)|
        ≤ ∑ q ∈ Finset.Icc (N + 1) K, a q / (q : ℝ) := habs_le
      _ = S K / (K : ℝ) - S N / ((N + 1 : ℕ) : ℝ) +
            ∑ n ∈ Finset.Ico (N + 1) K, S n * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) :=
          habel K hKN
      _ ≤ C_S * C_log * (Real.log (N : ℝ)) ^ k / (N : ℝ) - 0 +
            2 * C_S * C_log * (Real.log (N : ℝ)) ^ k / (N : ℝ) :=
          add_le_add (sub_le_sub hhead (div_nonneg hSN_nn (by positivity))) hmid
      _ = 3 * C_S * C_log * (Real.log (N : ℝ)) ^ k / (N : ℝ) := by ring
  exact le_of_tendsto' (hsum_ite.hasSum.tendsto_sum_nat.abs) hpartial

private lemma rootCountOf_le_const_mul_densityOf {P : ℕ[X]}
    (hprim : Finset.gcd (Finset.range (P.natDegree + 1)) P.coeff = 1) {d : ℕ}
    (hd_sq : Squarefree d) :
    (rootCountOf P d : ℝ) ≤
      (∏ p ∈ Nat.primesLE P.natDegree, (p : ℝ) ^ fixedPrimeVal P p) *
        (d : ℝ) * densityOf P d := by
  set k := P.natDegree
  set K_P : ℝ := ∏ p ∈ Nat.primesLE k, (p : ℝ) ^ fixedPrimeVal P p
  have hmod_le : (modOf P d : ℝ) ≤ K_P * (d : ℝ) := by
    have hd_prod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd_sq]
    have hmod_split : (modOf P d : ℝ) =
        (∏ p ∈ d.primeFactors, (p : ℝ) ^ fixedPrimeVal P p) * (d : ℝ) := by
      rw [modOf, Nat.cast_prod, hd_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun p _ ↦ by rw [Nat.cast_pow, pow_succ]
    rw [hmod_split]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg d)
    have hfilt_eq : ∏ p ∈ d.primeFactors, (p : ℝ) ^ fixedPrimeVal P p =
        ∏ p ∈ Nat.primesLE k,
          if p ∈ d.primeFactors then (p : ℝ) ^ fixedPrimeVal P p else 1 := by
      rw [← Finset.prod_filter]; symm
      refine Finset.prod_subset (fun p hp ↦ (Finset.mem_filter.mp hp).2) (fun p hp hnot ↦ ?_)
      rw [fixedPrimeVal_eq_zero_of_natDegree_lt hprim (Nat.prime_of_mem_primeFactors hp)
        (Nat.lt_of_not_ge fun hle ↦ hnot (Finset.mem_filter.mpr
          ⟨Nat.mem_primesLE.mpr ⟨hle, Nat.prime_of_mem_primeFactors hp⟩, hp⟩)), pow_zero]
    rw [hfilt_eq]
    refine finset_prod_le_prod (Nat.primesLE k) (fun _ _ ↦ by positivity) fun p hp ↦ ?_
    split_ifs
    · exact le_rfl
    · exact_mod_cast Nat.one_le_pow _ _ (Nat.prime_of_mem_primesLE hp).pos
  have hM_pos : (0 : ℝ) < (modOf P d : ℝ) := Nat.cast_pos.mpr (modOf_pos P d)
  have hdens_nn : 0 ≤ densityOf P d := Finset.prod_nonneg fun p _ ↦ lcmPrimeDensity_nonneg P p
  rw [densityOf_eq_div] at hdens_nn ⊢
  calc
    (rootCountOf P d : ℝ) =
        (modOf P d : ℝ) * ((rootCountOf P d : ℝ) / (modOf P d : ℝ)) :=
      (mul_div_cancel₀ _ hM_pos.ne').symm
    _ ≤ (K_P * (d : ℝ)) * ((rootCountOf P d : ℝ) / (modOf P d : ℝ)) :=
      mul_le_mul_of_nonneg_right hmod_le hdens_nn
    _ = K_P * (d : ℝ) * ((rootCountOf P d : ℝ) / (modOf P d : ℝ)) := by ring

private lemma abs_sum_Icc_moebius_mul_le {P : ℕ[X]}
    (hprim : Finset.gcd (Finset.range (P.natDegree + 1)) P.coeff = 1)
    {N : ℕ} (hN : 2 ≤ N) {f : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ d ∈ Finset.Icc 1 N, Squarefree d → |f d| ≤ M * densityOf P d) :
    |∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) * f d| ≤
      M * Real.exp ((P.natDegree : ℝ) * 6) * (Real.log (N : ℝ)) ^ P.natDegree := by
  calc
    |∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) * f d|
      ≤ ∑ d ∈ (Finset.Icc 1 N).filter Squarefree, M * densityOf P d := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.sum_filter]; refine Finset.sum_le_sum fun d hd ↦ ?_
        by_cases hsq : Squarefree d
        · simp only [hsq, ↓reduceIte, abs_mul]
          have hmu : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          exact (mul_le_mul hmu (hf d hd hsq) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        · simp [hsq, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    _ = M * ∑ d ∈ (Finset.Icc 1 N).filter Squarefree, densityOf P d := (Finset.mul_sum _ _ _).symm
    _ ≤ M * (Real.exp ((P.natDegree : ℝ) * 6) * (Real.log (N : ℝ)) ^ P.natDegree) :=
        mul_le_mul le_rfl (sum_Icc_densityOf_le hprim hN)
          (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ lcmPrimeDensity_nonneg P _) hM
    _ = M * Real.exp ((P.natDegree : ℝ) * 6) * (Real.log (N : ℝ)) ^ P.natDegree := by ring

/-- Repaired Theorem 3.7 (`main.tex:437–481`): for any primitive polynomial `P : ℕ[X]` of positive
degree, `eCount P N = exactECountConst P * N^2 + O(N (log N)^{deg P})`. -/
theorem eCount_asymptotic {P : ℕ[X]} (_hdeg : 0 < P.natDegree)
    (hprim : Finset.gcd (Finset.range (P.natDegree + 1)) P.coeff = 1) :
    ∃ C > 0, ∀ N : ℕ, 2 ≤ N →
      |(eCount P N : ℝ) - exactECountConst P * (N : ℝ) ^ 2| ≤
        C * (N : ℝ) * (Real.log (N : ℝ)) ^ P.natDegree := by
  have hP : P ≠ 0 := ne_zero_of_prim hprim
  set k := P.natDegree
  set K_P : ℝ := ∏ p ∈ Nat.primesLE k, (p : ℝ) ^ fixedPrimeVal P p
  have hK_P : 1 ≤ K_P := (Finset.prod_const_one).symm.trans_le
    (finset_prod_le_prod (Nat.primesLE k) (fun _ _ ↦ zero_le_one) fun p hp ↦ by
      exact_mod_cast Nat.one_le_pow _ _ (Nat.prime_of_mem_primesLE hp).pos)
  set C_S := Real.exp ((k : ℝ) * 6)
  have hC_S : 0 < C_S := Real.exp_pos _
  obtain ⟨C_tail, hC_tail, htail⟩ := tail_densityOf_div_le hprim
  refine ⟨(2 * K_P + 1) * C_S + C_tail, by positivity, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let T₀ : ℝ := (eCount P N : ℝ)
  let T₁ : ℝ := ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) * ((N / d : ℕ) : ℝ) * ((N : ℝ) * densityOf P d)
  let T₂ : ℝ := ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) * ((N : ℝ) / (d : ℝ)) * ((N : ℝ) * densityOf P d)
  let T₃ : ℝ := exactECountConst P * (N : ℝ) ^ 2
  have hT₀_eq : T₀ = ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) * ((N / d : ℕ) : ℝ) *
      (((Finset.Icc 1 N).filter fun a ↦ d ∣ lcmCrit P a).card : ℝ) := by
    have hZ := congrArg (Int.cast : ℤ → ℝ) (eCount_eq_sum_moebius hP N)
    push_cast at hZ; exact hZ
  have h01 : |T₀ - T₁| ≤ 2 * K_P * C_S * (N : ℝ) * (Real.log (N : ℝ)) ^ k := by
    have hdiff_eq : T₀ - T₁ = ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) * (((N / d : ℕ) : ℝ) *
        ((((Finset.Icc 1 N).filter fun a ↦ d ∣ lcmCrit P a).card : ℝ) -
          (N : ℝ) * densityOf P d)) := by
      dsimp [T₁]; rw [hT₀_eq, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdiff_eq]
    refine (abs_sum_Icc_moebius_mul_le hprim hN (M := 2 * K_P * (N : ℝ)) (by positivity)
      fun d hd hsq ↦ ?_).trans_eq (by dsimp [C_S, k]; ring)
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hdiv : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]; exact_mod_cast Nat.div_mul_le_self N d
    have herr := (abs_card_lcmCrit_sub_mul_densityOf_le hP hsq N).trans
      (mul_le_mul_of_nonneg_left (rootCountOf_le_const_mul_densityOf hprim hsq) zero_le_two)
    calc
      ((N / d : ℕ) : ℝ) * |(((Finset.Icc 1 N).filter fun a ↦ d ∣ lcmCrit P a).card : ℝ) -
          (N : ℝ) * densityOf P d|
        ≤ ((N : ℝ) / (d : ℝ)) * (2 * (K_P * (d : ℝ) * densityOf P d)) :=
          mul_le_mul hdiv herr (abs_nonneg _) (by positivity)
      _ = 2 * K_P * (N : ℝ) * densityOf P d := by field_simp [hd_pos.ne']
  have h12 : |T₁ - T₂| ≤ C_S * (N : ℝ) * (Real.log (N : ℝ)) ^ k := by
    have hdiff_eq : T₁ - T₂ = ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) *
        ((((N / d : ℕ) : ℝ) - (N : ℝ) / (d : ℝ)) * ((N : ℝ) * densityOf P d)) := by
      dsimp [T₁, T₂]; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdiff_eq]
    refine (abs_sum_Icc_moebius_mul_le hprim hN (M := (N : ℝ)) hN_pos.le
      fun d hd _ ↦ ?_).trans_eq (by dsimp [C_S, k]; ring)
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
    have hdens_nn : 0 ≤ (N : ℝ) * densityOf P d :=
      mul_nonneg hN_pos.le (Finset.prod_nonneg fun p _ ↦ lcmPrimeDensity_nonneg P p)
    have hdiff : |((N / d : ℕ) : ℝ) - (N : ℝ) / (d : ℝ)| ≤ 1 := by
      rw [abs_le]; constructor
      · have : (N : ℝ) / (d : ℝ) ≤ ((N / d : ℕ) : ℝ) + 1 := by
          rw [div_le_iff₀ hd_pos]
          exact_mod_cast (by have := Nat.div_add_mod N d; have := Nat.mod_lt N hd1; nlinarith :
            N ≤ (N / d + 1) * d)
        linarith
      · have : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
          rw [le_div_iff₀ hd_pos]; exact_mod_cast Nat.div_mul_le_self N d
        linarith
    rw [abs_mul, abs_of_nonneg hdens_nn]
    exact (mul_le_mul_of_nonneg_right hdiff hdens_nn).trans_eq (one_mul _)
  have h23 : |T₂ - T₃| ≤ C_tail * (N : ℝ) * (Real.log (N : ℝ)) ^ k := by
    have hT₂_eq :
        T₂ = (N : ℝ) ^ 2 * ∑ d ∈ Finset.Icc 1 N, (densityOf P d / (d : ℝ)) * (μ d : ℝ) := by
      dsimp [T₂]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hT₃_eq : T₃ = (N : ℝ) ^ 2 * ∑' q : ℕ, (densityOf P q / (q : ℝ)) * (μ q : ℝ) := by
      dsimp [T₃]; rw [tsum_densityOf_div_mul_moebius_eq_exactECountConst hprim, mul_comm]
    rw [hT₂_eq, hT₃_eq, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg (N : ℝ)), abs_sub_comm]
    calc
      (N : ℝ) ^ 2 * |∑' q : ℕ, (densityOf P q / (q : ℝ)) * (μ q : ℝ) -
          ∑ d ∈ Finset.Icc 1 N, (densityOf P d / (d : ℝ)) * (μ d : ℝ)|
        ≤ (N : ℝ) ^ 2 * (C_tail * (Real.log (N : ℝ)) ^ k / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (htail N hN) (sq_nonneg (N : ℝ))
      _ = C_tail * (N : ℝ) * (Real.log (N : ℝ)) ^ k := by field_simp [hN_pos.ne']
  have htri : |T₀ - T₃| ≤ |T₀ - T₁| + |T₁ - T₂| + |T₂ - T₃| := by
    linarith [abs_sub_le T₀ T₁ T₃, abs_sub_le T₁ T₂ T₃]
  calc
    |(eCount P N : ℝ) - exactECountConst P * (N : ℝ) ^ 2|
      ≤ |T₀ - T₁| + |T₁ - T₂| + |T₂ - T₃| := by simpa [T₀, T₃] using htri
    _ ≤ 2 * K_P * C_S * (N : ℝ) * (Real.log (N : ℝ)) ^ k +
          C_S * (N : ℝ) * (Real.log (N : ℝ)) ^ k +
          C_tail * (N : ℝ) * (Real.log (N : ℝ)) ^ k := add_le_add (add_le_add h01 h12) h23
    _ = ((2 * K_P + 1) * C_S + C_tail) * (N : ℝ) * (Real.log (N : ℝ)) ^ k := by ring

/-- Asymptotic box density of `coprimeLcmSet P` equals `exactECountConst P` (`main.tex:445`). -/
theorem hasPolyDensity_coprimeLcmSet {P : ℕ[X]} (hdeg : 0 < P.natDegree)
    (hprim : Finset.gcd (Finset.range (P.natDegree + 1)) P.coeff = 1) :
    HasPolyDensity (coprimeLcmSet P) (exactECountConst P) := by
  rw [hasPolyDensity_def]
  obtain ⟨C, hC_pos, hbound⟩ := eCount_asymptotic hdeg hprim
  have hlim_log : Tendsto (fun N : ℕ ↦ C * ((Real.log (N : ℝ)) ^ P.natDegree / (N : ℝ)))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 P.natDegree one_ne_zero).comp
        tendsto_natCast_atTop_atTop).const_mul C
  rw [Metric.tendsto_atTop] at hlim_log ⊢
  intro ε hε; obtain ⟨N₀, hN₀⟩ := hlim_log ε hε
  refine ⟨max N₀ 2, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hdist0 := hN₀ N (le_of_max_le_left hN)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist0
  rw [Real.dist_eq, ← eCount_def,
    show (eCount P N : ℝ) / (N : ℝ) ^ 2 - exactECountConst P =
      ((eCount P N : ℝ) - exactECountConst P * (N : ℝ) ^ 2) / (N : ℝ) ^ 2 by
      field_simp [hN_pos.ne'], abs_div, abs_of_nonneg (sq_nonneg (N : ℝ))]
  exact ((div_le_div_of_nonneg_right (hbound N (le_of_max_le_right hN))
    (sq_nonneg (N : ℝ))).trans_eq (by field_simp [hN_pos.ne'])).trans_lt hdist0

/-- When `fixedPrimeVal P p = 0` for all primes `p`, the asymptotic box density of `coprimeLcmSet P`
equals the naive Euler product constant `naiveConst P`. -/
theorem hasPolyDensity_coprimeLcmSet_eq_naiveConst {P : ℕ[X]} (hdeg : 0 < P.natDegree)
    (hprim : Finset.gcd (Finset.range (P.natDegree + 1)) P.coeff = 1)
    (hfixed : ∀ p : ℕ, p.Prime → fixedPrimeVal P p = 0) :
    HasPolyDensity (coprimeLcmSet P) (naiveConst P) := by
  rw [← exactECountConst_eq_naiveConst hfixed]; exact hasPolyDensity_coprimeLcmSet hdeg hprim

end MoebiusAndAsymptotics

end Papers.arxiv_2601_15877
