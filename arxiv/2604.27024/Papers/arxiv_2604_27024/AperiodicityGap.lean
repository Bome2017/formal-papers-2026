module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madina Bazarova, Faruk Alpay,
   "Finite-Horizon First-Order Rank Profiles of Regular Languages", arXiv:2604.27024,
   https://arxiv.org/abs/2604.27024. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27024.RankProfile
public import Papers.arxiv_2604_27024.Schutzenberger
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The Regular Aperiodicity Gap and Unary Regular Languages

This module formalizes Sections 7, 7.1, 8, and the Pareto lower-bound consequence of Section 9.1 of
Madina Bazarova and Faruk Alpay, *Finite-Horizon First-Order Rank Profiles of Regular Languages*
(`arXiv:2604.27024`).

## Main definitions

* `Papers.arxiv_2604_27024.IsResidueNonconstant`: membership of `r x^k s` in `L` is nonconstant
  on residue classes of `k` modulo `p` for all `k ≥ h`.
* `Papers.arxiv_2604_27024.SyntacticWitness`,
  `Papers.arxiv_2604_27024.syntacticWitnessSet`,
  `Papers.arxiv_2604_27024.witnessLowerBound`: quantitative syntactic witness tuples `Λ_L` and
  explicit lower-bound functions `B_λ(n)` (Section 7.1).
* `Papers.arxiv_2604_27024.modLang`, `Papers.arxiv_2604_27024.evenLang`,
  `Papers.arxiv_2604_27024.thresholdLang`: concrete unary regular language families (Section 8).

## Main results

* `Papers.arxiv_2604_27024.exists_syntactic_cycle_of_not_isAperiodic`: Lemma 7.1
  (`lem:syntactic-extraction`).
* `Papers.arxiv_2604_27024.log_le_rankProfile_of_cycle`: Lemma 7.2 (`lem:cycle-lower`).
* `Papers.arxiv_2604_27024.aperiodicity_gap`: Theorem 7.3 (`thm:aperiodicity-gap`).
* `Papers.arxiv_2604_27024.no_intermediate_regular_rank_growth`: Corollary 7.4
  (`cor:no-intermediate`).
* `Papers.arxiv_2604_27024.witnessLowerBound_le_rankProfile` and
  `Papers.arxiv_2604_27024.witnessLowerBound_asymptotic`: Section 7.1 quantitative lower bounds.
* `Papers.arxiv_2604_27024.isUltimatelyPeriodic_of_isRegular_unary`: ultimate periodicity of
  unary regular languages (Section 8).
* `Papers.arxiv_2604_27024.unary_foDefinable_iff_finite_or_cofinite`: Proposition 8.1
  (`prop:unary-fo`).
* `Papers.arxiv_2604_27024.unary_regular_dichotomy`: Corollary 8.2 (`cor:unary-dichotomy`).
* `Papers.arxiv_2604_27024.modLang_rankProfile_bounds`,
  `Papers.arxiv_2604_27024.evenLang_rankProfile_bounds`, and
  `Papers.arxiv_2604_27024.iSup_thresholdLang_rankProfile_le`: Section 8 explicit bounds.
* `Papers.arxiv_2604_27024.pareto_rank_lower_bound_of_not_isStarFree`: Section 9.1 rank lower
  bound on `𝒫_L(n)` for non-star-free regular languages.
-/

public section

open Asymptotics Filter FirstOrder.Language Cslib.Logic Cslib.Language
open scoped FirstOrder.Language

namespace Papers.arxiv_2604_27024

universe u

section LogBridges

/-- Bridge between `Nat.log 2 m` and `⌊Real.logb 2 m⌋₊` for `m ≥ 1`. -/
theorem log_two_eq_natFloor_logb {m : ℕ} (hm : 1 ≤ m) :
    Nat.log 2 m = ⌊Real.logb 2 (m : ℝ)⌋₊ := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h1lt2 : (1 : ℝ) < 2 := by norm_num
  have hlog_nonneg : 0 ≤ Real.logb 2 (m : ℝ) := Real.logb_nonneg h1lt2 hm1
  refine le_antisymm ?_ ?_
  · rw [Nat.le_floor_iff hlog_nonneg]
    have hpow : (2 : ℝ) ^ (Nat.log 2 m) ≤ (m : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    calc
      (Nat.log 2 m : ℝ) = Real.logb 2 ((2 : ℝ) ^ (Nat.log 2 m)) := by
        rw [Real.logb_pow, Real.logb_self_eq_one h1lt2, mul_one]
      _ ≤ Real.logb 2 (m : ℝ) := Real.logb_le_logb_of_le h1lt2 (by positivity) hpow
  · refine Nat.le_log_of_pow_le (by omega) ?_
    have hfl : (⌊Real.logb 2 (m : ℝ)⌋₊ : ℝ) ≤ Real.logb 2 (m : ℝ) := Nat.floor_le hlog_nonneg
    have hpow : (2 : ℝ) ^ (⌊Real.logb 2 (m : ℝ)⌋₊ : ℝ) ≤ (m : ℝ) := by
      calc
        (2 : ℝ) ^ (⌊Real.logb 2 (m : ℝ)⌋₊ : ℝ) ≤ (2 : ℝ) ^ Real.logb 2 (m : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hfl
        _ = (m : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hm0
    rw [Real.rpow_natCast] at hpow
    exact_mod_cast hpow

/-- For `m ≥ 1`, `log₂ m < Nat.log 2 m + 1`. -/
theorem real_logb_lt_log_add_one {m : ℕ} (hm : 1 ≤ m) :
    Real.logb 2 (m : ℝ) < (Nat.log 2 m : ℝ) + 1 := by
  rw [log_two_eq_natFloor_logb hm]
  exact Nat.lt_floor_add_one (Real.logb 2 (m : ℝ))

/-- For `n ≥ 1`, `Nat.clog 2 n < log₂ n + 1`. -/
theorem clog_lt_real_logb_add_one {n : ℕ} (hn : 1 ≤ n) :
    (Nat.clog 2 n : ℝ) < Real.logb 2 (n : ℝ) + 1 := by
  rw [clog_two_eq_natCeil_logb hn]
  exact Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) (by exact_mod_cast hn))

/-- `log₂ n` is not `O(1)` as `n → ∞`. -/
private theorem not_isBigO_logb_one :
    ¬ ((fun n : ℕ => Real.logb 2 (n : ℝ)) =O[atTop] (fun _ : ℕ => (1 : ℝ))) := by
  intro hO
  rw [isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  rw [eventually_atTop] at hC
  obtain ⟨N, hN⟩ := hC
  obtain ⟨k, hk⟩ := exists_nat_gt C
  set n := max N (2 ^ k)
  have hnN : N ≤ n := le_max_left _ _
  have hnk : 2 ^ k ≤ n := le_max_right _ _
  have hbound := hN n hnN
  simp only [Real.norm_eq_abs, norm_one, mul_one] at hbound
  have h1lt2 : (1 : ℝ) < 2 := by norm_num
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hpow_le : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast hnk
  have hlog_ge : (k : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    calc
      (k : ℝ) = Real.logb 2 ((2 : ℝ) ^ k) := by
        rw [Real.logb_pow, Real.logb_self_eq_one h1lt2, mul_one]
      _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le h1lt2 hpow_pos hpow_le
  have habs : Real.logb 2 (n : ℝ) ≤ |Real.logb 2 (n : ℝ)| := le_abs_self _
  linarith

/-- A function cannot be simultaneously `O(1)` and `log₂ n + O(1)`. -/
private theorem not_isBigO_one_of_sub_logb_isBigO_one {f : ℕ → ℝ}
    (hlog : (fun n : ℕ => f n - Real.logb 2 (n : ℝ)) =O[atTop] (fun _ : ℕ => (1 : ℝ))) :
    ¬ (f =O[atTop] (fun _ : ℕ => (1 : ℝ))) := by
  intro hO
  have hsub : (fun n : ℕ => f n - (f n - Real.logb 2 (n : ℝ))) =O[atTop] (fun _ : ℕ => (1 : ℝ)) :=
    hO.sub hlog
  have heq : (fun n : ℕ => f n - (f n - Real.logb 2 (n : ℝ))) =
      fun n : ℕ => Real.logb 2 (n : ℝ) := by
    ext n; ring
  rw [heq] at hsub
  exact not_isBigO_logb_one hsub

end LogBridges

section RegularAperiodicityGap

/-- Predicate expressing that membership of `r x^k s` in `L` is nonconstant on the residue classes
of `k` modulo `p` for all `k ≥ h` (Lemma 7.2 / Section 7.1). -/
def IsResidueNonconstant {α : Type u} (L : _root_.Language α) (r s x : List α)
    (h p : ℕ) : Prop :=
  ∃ i j : ℕ, i < p ∧ j < p ∧
    (∀ k : ℕ, h ≤ k → k % p = i → r ++ wordPow x k ++ s ∈ L) ∧
    (∀ k : ℕ, h ≤ k → k % p = j → r ++ wordPow x k ++ s ∉ L)

/-- Lemma 7.1 (`lem:syntactic-extraction`): if `L` is regular and `Syn(L)` is not aperiodic,
there exist `r, s ∈ Σ*`, `x ∈ Σ+`, `h ≥ 0`, `p ≥ 2`, and residues `i, j < p` such that
`r x^{h + i + t p} s ∈ L` and `r x^{h + j + t p} s ∉ L` for every `t ≥ 0`. -/
theorem exists_syntactic_cycle_of_not_isAperiodic {α : Type} {L : _root_.Language α}
    (hreg : L.IsRegular) (hnot : ¬ IsAperiodic L.SyntacticMonoid) :
    ∃ (r s x : List α) (h p i j : ℕ),
      x ≠ [] ∧ 2 ≤ p ∧ i < p ∧ j < p ∧
        ∀ t : ℕ, r ++ wordPow x (h + i + t * p) ++ s ∈ L ∧
          r ++ wordPow x (h + j + t * p) ++ s ∉ L := by
  have : Finite L.SyntacticMonoid := (Language.IsRegular.iff_finite_syntacticMonoid L).1 hreg
  rw [isAperiodic_iff_forall_exists_pow_eq_succ] at hnot
  push Not at hnot
  obtain ⟨a, ha⟩ := hnot
  obtain ⟨h₁, h₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => a ^ k)
  wlog hlt : h₁ < h₂ generalizing h₁ h₂
  · exact this h₂ h₁ hne.symm heq.symm (by omega)
  set p := h₂ - h₁
  have hp2 : 2 ≤ p := by
    by_contra hlt2
    have hp1 : p = 1 := by omega
    have h2eq : h₂ = h₁ + 1 := by omega
    rw [h2eq] at heq
    exact ha h₁ heq
  have hper : a ^ (h₁ + p) = a ^ h₁ := by
    have : h₁ + p = h₂ := by omega
    rw [this, heq.symm]
  have hper_ge : ∀ k : ℕ, h₁ ≤ k → a ^ (k + p) = a ^ k := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    calc
      a ^ (h₁ + d + p) = a ^ (h₁ + p) * a ^ d := by
        rw [show h₁ + d + p = h₁ + p + d by omega, pow_add]
      _ = a ^ h₁ * a ^ d := by rw [hper]
      _ = a ^ (h₁ + d) := (pow_add a h₁ d).symm
  have hper_mul : ∀ k t : ℕ, h₁ ≤ k → a ^ (k + t * p) = a ^ k := by
    intro k t hk
    induction t with
    | zero => simp
    | succ t ih =>
      calc
        a ^ (k + (t + 1) * p) = a ^ ((k + t * p) + p) := by
          congr 1; rw [Nat.succ_mul]; omega
        _ = a ^ (k + t * p) := hper_ge (k + t * p) (hk.trans (Nat.le_add_right k _))
        _ = a ^ k := ih
  obtain ⟨xfm, hxfm⟩ := Quotient.exists_rep a
  set x := xfm.toList
  have hαx : L.homSyntacticMonoid (FreeMonoid.ofList x) = a := hxfm
  have hx_ne : x ≠ [] := by
    intro hnil
    have ha1 : a = 1 := by rw [← hαx, hnil]; simp
    exact ha h₁ (by simp [ha1])
  have hne_pow : L.homSyntacticMonoid (FreeMonoid.ofList (wordPow x (h₁ + 0))) ≠
      L.homSyntacticMonoid (FreeMonoid.ofList (wordPow x (h₁ + 1))) := by
    rw [ofList_wordPow, ofList_wordPow, map_pow, map_pow, hαx, Nat.add_zero]
    exact ha h₁
  rw [ne_eq, Language.homSyntacticMonoid_iff_myhillCongruence] at hne_pow
  change ¬ ∀ r s : List α,
    (r ++ wordPow x (h₁ + 0) ++ s ∈ L ↔ r ++ wordPow x (h₁ + 1) ++ s ∈ L) at hne_pow
  push Not at hne_pow
  obtain ⟨r, s, hdiff⟩ := hne_pow
  have hmem_period : ∀ (d t : ℕ),
      r ++ wordPow x (h₁ + d + t * p) ++ s ∈ L ↔ r ++ wordPow x (h₁ + d) ++ s ∈ L := by
    intro d t
    have hEq : L.homSyntacticMonoid (FreeMonoid.ofList (wordPow x (h₁ + d + t * p))) =
        L.homSyntacticMonoid (FreeMonoid.ofList (wordPow x (h₁ + d))) := by
      rw [ofList_wordPow, ofList_wordPow, map_pow, map_pow, hαx]
      exact hper_mul (h₁ + d) t (Nat.le_add_right h₁ d)
    exact (Language.homSyntacticMonoid_iff_myhillCongruence.1 hEq) r s
  rcases hdiff with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · refine ⟨r, s, x, h₁, p, 0, 1, hx_ne, hp2, by omega, by omega, fun t => ?_⟩
    exact ⟨(hmem_period 0 t).2 h0, fun hm => h1 ((hmem_period 1 t).1 hm)⟩
  · refine ⟨r, s, x, h₁, p, 1, 0, hx_ne, hp2, by omega, by omega, fun t => ?_⟩
    exact ⟨(hmem_period 1 t).2 h1, fun hm => h0 ((hmem_period 0 t).1 hm)⟩

/-- Converting the arithmetic-progression output of Lemma 7.1 into `IsResidueNonconstant`. -/
theorem isResidueNonconstant_of_cycle {α : Type u} {L : _root_.Language α}
    {r s x : List α} {h p i j : ℕ} (hi : i < p) (hj : j < p)
    (hcyc : ∀ t : ℕ, r ++ wordPow x (h + i + t * p) ++ s ∈ L ∧
      r ++ wordPow x (h + j + t * p) ++ s ∉ L) :
    IsResidueNonconstant L r s x h p := by
  have hp_pos : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  refine ⟨(h + i) % p, (h + j) % p, Nat.mod_lt _ hp_pos, Nat.mod_lt _ hp_pos, ?_, ?_⟩
  · intro k hk hmod
    have hrem : (k - h) % p = i := by
      have h1 : (h + (k - h)) % p = (h + i) % p := by
        rw [Nat.add_sub_of_le hk]; exact hmod
      have h2 : (h % p + (k - h) % p) % p = (h % p + i % p) % p := by
        simpa [Nat.add_mod] using h1
      have h3 : ((k - h) % p) % p = i % p := by
        have hmod1 : h + (k - h) % p ≡ h + i [MOD p] := by
          change (h + (k - h) % p) % p = (h + i) % p
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod h (k - h), h2, ← Nat.add_mod]
        exact Nat.ModEq.add_left_cancel' h hmod1
      rw [Nat.mod_eq_of_lt (Nat.mod_lt _ hp_pos), Nat.mod_eq_of_lt hi] at h3
      exact h3
    have hkeq : k = h + i + ((k - h) / p) * p := by
      have hdiv := Nat.div_add_mod (k - h) p
      rw [hrem] at hdiv
      have : p * ((k - h) / p) = ((k - h) / p) * p := Nat.mul_comm _ _
      omega
    rw [hkeq]
    exact (hcyc ((k - h) / p)).1
  · intro k hk hmod
    have hrem : (k - h) % p = j := by
      have h1 : (h + (k - h)) % p = (h + j) % p := by
        rw [Nat.add_sub_of_le hk]; exact hmod
      have h2 : (h % p + (k - h) % p) % p = (h % p + j % p) % p := by
        simpa [Nat.add_mod] using h1
      have h3 : ((k - h) % p) % p = j % p := by
        have hmod1 : h + (k - h) % p ≡ h + j [MOD p] := by
          change (h + (k - h) % p) % p = (h + j) % p
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod h (k - h), h2, ← Nat.add_mod]
        exact Nat.ModEq.add_left_cancel' h hmod1
      rw [Nat.mod_eq_of_lt (Nat.mod_lt _ hp_pos), Nat.mod_eq_of_lt hj] at h3
      exact h3
    have hkeq : k = h + j + ((k - h) / p) * p := by
      have hdiv := Nat.div_add_mod (k - h) p
      rw [hrem] at hdiv
      have : p * ((k - h) / p) = ((k - h) / p) * p := Nat.mul_comm _ _
      omega
    rw [hkeq]
    exact (hcyc ((k - h) / p)).2

/-- Any interval of `p` consecutive natural numbers `{a, a + 1, ..., a + p - 1}` contains a
representative of every residue class `r < p`. -/
private theorem exists_mem_interval_mod_eq {a p r : ℕ} (hr : r < p) :
    ∃ k : ℕ, a ≤ k ∧ k < a + p ∧ k % p = r := by
  set d := (r + p - a % p) % p
  have hp_pos : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  have hd : d < p := Nat.mod_lt _ hp_pos
  refine ⟨a + d, Nat.le_add_right a d, by omega, ?_⟩
  have ha_lt : a % p < p := Nat.mod_lt a hp_pos
  have h1 : (a + d) % p = (a % p + (r + p - a % p)) % p := by
    have hadd := Nat.add_mod (a % p) (r + p - a % p) p
    rw [Nat.mod_mod] at hadd
    dsimp only [d]
    rw [Nat.add_mod, Nat.mod_mod, ← hadd]
  calc
    (a + d) % p = (a % p + (r + p - a % p)) % p := h1
    _ = (r + p) % p := by congr 1; omega
    _ = r % p := Nat.add_mod_right r p
    _ = r := Nat.mod_eq_of_lt hr

/-- Lemma 7.2 (`lem:cycle-lower`): a contexted periodic witness `r x^k s` whose membership in `L`
is nonconstant on residue classes modulo `p ≥ 2` for `k ≥ h` forces
`ρ_L(n) ≥ ⌊log₂(K(n) - p + 1)⌋ + 1` whenever `K(n) = ⌊(n - (|r| + |s|)) / |x|⌋` satisfies
`K(n) ≥ p` (i.e. `K(n) - p + 1 ≥ 1`) and `K(n) - p + 1 ≥ h`. -/
theorem log_le_rankProfile_of_cycle {α : Type u} {L : _root_.Language α}
    {r s x : List α} {h p n : ℕ} (hx : x ≠ []) (hp : 2 ≤ p)
    (hnonconst : IsResidueNonconstant L r s x h p)
    (hpK : p ≤ (n - (r.length + s.length)) / x.length)
    (hh : h ≤ (n - (r.length + s.length)) / x.length - p + 1) :
    Nat.log 2 ((n - (r.length + s.length)) / x.length - p + 1) + 1 ≤ rankProfile L n := by
  set C := r.length + s.length
  set ℓ := x.length
  set K := (n - C) / ℓ
  set a := K - p + 1
  have hℓ : 1 ≤ ℓ := List.length_pos_of_ne_nil hx
  have hK_pos : 1 ≤ K := by omega
  have hCn : C ≤ n := by
    by_contra hgt
    have hzero : n - C = 0 := Nat.sub_eq_zero_of_le (by omega)
    have hK0 : K = 0 := by simp [K, hzero]
    omega
  obtain ⟨i, j, hi, hj, hin, hout⟩ := hnonconst
  obtain ⟨k, hka, hkp, hkmod⟩ := exists_mem_interval_mod_eq (a := a) hi
  obtain ⟨k', hk'a, hk'p, hk'mod⟩ := exists_mem_interval_mod_eq (a := a) hj
  have hkK : k ≤ K := by omega
  have hk'K : k' ≤ K := by omega
  have hlen_le : ∀ m : ℕ, m ≤ K → (r ++ wordPow x m ++ s).length ≤ n := by
    intro m hm
    have hmul : ℓ * m ≤ n - C := (Nat.mul_le_mul_left ℓ hm).trans (Nat.mul_div_le (n - C) ℓ)
    have hpow_len : (wordPow x m).length = m * ℓ := length_wordPow x m
    have hcomm : m * ℓ = ℓ * m := Nat.mul_comm m ℓ
    simp only [List.length_append, hpow_len, hcomm]
    omega
  have huL : r ++ wordPow x k ++ s ∈ L := hin k (hh.trans hka) hkmod
  have hvL : r ++ wordPow x k' ++ s ∉ L := hout k' (hh.trans hk'a) hk'mod
  set q := Nat.log 2 a
  have h2q : 2 ^ q ≤ a := Nat.pow_log_le_self 2 (by omega)
  have heq : foEquiv q (r ++ wordPow x k ++ s) (r ++ wordPow x k' ++ s) :=
    foEquiv_context_wordPow_of_two_pow_le r s x (h2q.trans hka) (h2q.trans hk'a)
  by_contra hlt
  have hle : rankProfile L n ≤ q := by omega
  exact (rankProfile_le_iff L n q).1 hle _ _ (hlen_le k hkK) (hlen_le k' hk'K) huL hvL heq

/-- Real-logarithm form of Lemma 7.2 (`lem:cycle-lower`). -/
theorem natFloor_logb_le_rankProfile_of_cycle {α : Type u} {L : _root_.Language α}
    {r s x : List α} {h p n : ℕ} (hx : x ≠ []) (hp : 2 ≤ p)
    (hnonconst : IsResidueNonconstant L r s x h p)
    (hpK : p ≤ (n - (r.length + s.length)) / x.length)
    (hh : h ≤ (n - (r.length + s.length)) / x.length - p + 1) :
    ⌊Real.logb 2 (((n - (r.length + s.length)) / x.length - p + 1 : ℕ) : ℝ)⌋₊ + 1 ≤
      rankProfile L n := by
  rw [← log_two_eq_natFloor_logb (by omega)]
  exact log_le_rankProfile_of_cycle hx hp hnonconst hpK hh

/-- Asymptotic lower-bound helper: from an explicit syntactic lower bound
`Nat.log 2 ((n - C) / ℓ - p + 1) + 1 ≤ ρ_L(n)` for `n ≥ N₀` (where `ℓ ≥ 1`, `p ≥ 2`, and
`p ≤ (n - C) / ℓ` for `n ≥ N₀`), together with the universal upper bound, deduce
`ρ_L(n) = log₂ n + O(1)`. -/
private theorem rankProfile_sub_logb_isBigO_one {α : Type u} (L : _root_.Language α)
    {C ℓ p N₀ : ℕ} (hℓ : 1 ≤ ℓ)
    (hlower : ∀ n : ℕ, N₀ ≤ n →
      p ≤ (n - C) / ℓ ∧ Nat.log 2 ((n - C) / ℓ - p + 1) + 1 ≤ rankProfile L n) :
    (fun n : ℕ => (rankProfile L n : ℝ) - Real.logb 2 (n : ℝ)) =O[atTop]
      (fun _ : ℕ => (1 : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨max 5 (Real.logb 2 (2 * (ℓ : ℝ))), ?_⟩
  rw [eventually_atTop]
  refine ⟨max (max N₀ 1) (2 * (C + ℓ * p) + 1), fun n hn => ?_⟩
  have hnN₀ : N₀ ≤ n := (le_max_left N₀ 1).trans ((le_max_left _ _).trans hn)
  have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans ((le_max_left _ _).trans hn)
  have hnBig : 2 * (C + ℓ * p) + 1 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨hpK, hlb⟩ := hlower n hnN₀
  set K := (n - C) / ℓ
  have h1lt2 : (1 : ℝ) < 2 := by norm_num
  -- Upper bound: `ρ_L(n) - log₂ n ≤ 5`.
  have hup_nat : rankProfile L n ≤ Nat.clog 2 n + 4 := rankProfile_le_clog_add_four L n
  have hclog_lt : (Nat.clog 2 n : ℝ) < Real.logb 2 (n : ℝ) + 1 := clog_lt_real_logb_add_one hn1
  have hup : (rankProfile L n : ℝ) - Real.logb 2 (n : ℝ) ≤ 5 := by
    have hup_r : (rankProfile L n : ℝ) ≤ (Nat.clog 2 n : ℝ) + 4 := by exact_mod_cast hup_nat
    linarith
  -- Lower bound: `log₂ n - ρ_L(n) ≤ log₂ (2 * ℓ)`.
  have hdiv_gt : n - C < ℓ * (K + 1) := by
    have := Nat.lt_mul_div_succ (n - C) (by omega : 0 < ℓ)
    simpa [K, Nat.mul_comm] using this
  have hKp : ℓ * (K - p + 1) = ℓ * (K + 1) - ℓ * p := by
    have h1 : K - p + 1 + p = K + 1 := by omega
    have h2 : ℓ * (K - p + 1) + ℓ * p = ℓ * (K + 1) := by
      rw [← Nat.mul_add, h1]
    omega
  have hmul_ge : n - C - ℓ * p ≤ ℓ * (K - p + 1) := by omega
  have hn_half : (n : ℝ) / (2 * (ℓ : ℝ)) ≤ ((K - p + 1 : ℕ) : ℝ) := by
    have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
    rw [div_le_iff₀ (by positivity)]
    have hmul_r : (n : ℝ) - ((C : ℝ) + (ℓ : ℝ) * (p : ℝ)) ≤
        (ℓ : ℝ) * ((K - p + 1 : ℕ) : ℝ) := by
      have hCn : C + ℓ * p ≤ n := by omega
      have hnat : n - (C + ℓ * p) ≤ ℓ * (K - p + 1) := by omega
      have hcast : ((n - (C + ℓ * p) : ℕ) : ℝ) ≤ ((ℓ * (K - p + 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_sub hCn, Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at hcast
      exact hcast
    have hbig_r : 2 * ((C : ℝ) + (ℓ : ℝ) * (p : ℝ)) ≤ (n : ℝ) := by
      have : 2 * (C + ℓ * p) ≤ n := by omega
      exact_mod_cast this
    linarith
  have hlog_ge : Real.logb 2 (n : ℝ) - Real.logb 2 (2 * (ℓ : ℝ)) ≤
      Real.logb 2 ((K - p + 1 : ℕ) : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have h2ℓ_pos : (0 : ℝ) < 2 * (ℓ : ℝ) := by
      have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
      positivity
    rw [← Real.logb_div hn_pos.ne' h2ℓ_pos.ne']
    exact Real.logb_le_logb_of_le h1lt2 (by positivity) hn_half
  have hlb_r : Real.logb 2 ((K - p + 1 : ℕ) : ℝ) < (rankProfile L n : ℝ) := by
    have h1 := real_logb_lt_log_add_one (m := K - p + 1) (by omega)
    have h2 : (Nat.log 2 (K - p + 1) : ℝ) + 1 ≤ (rankProfile L n : ℝ) := by exact_mod_cast hlb
    linarith
  simp only [Real.norm_eq_abs, norm_one, mul_one]
  rw [abs_le]
  constructor
  · have hmax : Real.logb 2 (2 * (ℓ : ℝ)) ≤ max 5 (Real.logb 2 (2 * (ℓ : ℝ))) := le_max_right _ _
    linarith
  · exact hup.trans (le_max_left _ _)

/-- Theorem 7.3 (`thm:aperiodicity-gap`, finite-horizon aperiodicity gap):
for every regular language `L` over a finite alphabet, exactly one of the following holds:
(i) `Syn(L)` is aperiodic (equivalently `L` is `FO[<]`-definable) and `ρ_L(n) = O(1)`;
(ii) `Syn(L)` is not aperiodic (equivalently `L` is not `FO[<]`-definable),
`ρ_L(n) = log₂ n + O_L(1)`, with explicit constants `C ≥ 0, ℓ ≥ 1, p ≥ 2, N₀ ≥ 1` giving
`ρ_L(n) ≥ ⌊log₂(⌊(n - C) / ℓ⌋ - p + 1)⌋ + 1` for all `n ≥ N₀`, and `ρ_L(n) ≤ ⌈log₂ n⌉ + 4`
for all `n ≥ 1`. -/
theorem aperiodicity_gap {α : Type} [Finite α] {L : _root_.Language α} (hreg : L.IsRegular) :
    let P := IsAperiodic L.SyntacticMonoid ∧ WordMSO.FODefinable L ∧
      (∃ B : ℕ, ∀ n : ℕ, rankProfile L n ≤ B) ∧
      (fun n : ℕ => (rankProfile L n : ℝ)) =O[atTop] (fun _ : ℕ => (1 : ℝ))
    let Q := ¬ IsAperiodic L.SyntacticMonoid ∧ ¬ WordMSO.FODefinable L ∧
      (fun n : ℕ => (rankProfile L n : ℝ) - Real.logb 2 (n : ℝ)) =O[atTop]
        (fun _ : ℕ => (1 : ℝ)) ∧
      (∃ C ℓ p N₀ : ℕ, 1 ≤ ℓ ∧ 2 ≤ p ∧ 1 ≤ N₀ ∧
        ∀ n : ℕ, N₀ ≤ n →
          p ≤ (n - C) / ℓ ∧
            Nat.log 2 ((n - C) / ℓ - p + 1) + 1 ≤ rankProfile L n) ∧
      (∀ n : ℕ, 1 ≤ n → rankProfile L n ≤ ⌈Real.logb 2 (n : ℝ)⌉₊ + 4)
    (P ∧ ¬ Q) ∨ (¬ P ∧ Q) := by
  intro P Q
  by_cases hAper : IsAperiodic L.SyntacticMonoid
  · left
    have hFO : WordMSO.FODefinable L := (foDefinable_iff_isAperiodic_syntacticMonoid hreg).2 hAper
    obtain ⟨B, hB⟩ := (exists_bound_rankProfile_iff_foDefinable L).2 hFO
    have hO : (fun n : ℕ => (rankProfile L n : ℝ)) =O[atTop] (fun _ : ℕ => (1 : ℝ)) := by
      rw [isBigO_iff]
      refine ⟨(B : ℝ), Filter.Eventually.of_forall fun n => ?_⟩
      simp only [Real.norm_eq_abs, norm_one, mul_one,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (rankProfile L n))]
      exact_mod_cast hB n
    exact ⟨⟨hAper, hFO, ⟨B, hB⟩, hO⟩, fun h => h.1 hAper⟩
  · right
    have hNotFO : ¬ WordMSO.FODefinable L :=
      fun hFO => hAper ((foDefinable_iff_isAperiodic_syntacticMonoid hreg).1 hFO)
    obtain ⟨r, s, x, h, p, i, j, hx, hp, hi, hj, hcyc⟩ :=
      exists_syntactic_cycle_of_not_isAperiodic hreg hAper
    have hnonconst := isResidueNonconstant_of_cycle hi hj hcyc
    set C := r.length + s.length
    set ℓ := x.length
    have hℓ : 1 ≤ ℓ := List.length_pos_of_ne_nil hx
    set N₀ := max 1 (C + ℓ * (h + p))
    have hN₀1 : 1 ≤ N₀ := le_max_left _ _
    have hlower : ∀ n : ℕ, N₀ ≤ n →
        p ≤ (n - C) / ℓ ∧ Nat.log 2 ((n - C) / ℓ - p + 1) + 1 ≤ rankProfile L n := by
      intro n hn
      have hCn : C + ℓ * (h + p) ≤ n := (le_max_right _ _).trans hn
      have hK_ge : h + p ≤ (n - C) / ℓ := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < ℓ)]
        have : (h + p) * ℓ = ℓ * (h + p) := Nat.mul_comm _ _
        omega
      have hpK : p ≤ (n - C) / ℓ := by omega
      have hh : h ≤ (n - C) / ℓ - p + 1 := by omega
      exact ⟨hpK, log_le_rankProfile_of_cycle hx hp hnonconst hpK hh⟩
    have hO := rankProfile_sub_logb_isBigO_one L hℓ hlower
    refine ⟨fun h => hAper h.1,
      ⟨hAper, hNotFO, hO, ⟨C, ℓ, p, N₀, hℓ, hp, hN₀1, hlower⟩,
        fun n hn => rankProfile_le_ceil_logb_add_four L hn⟩⟩

/-- Corollary 7.4 (`cor:no-intermediate`): for a regular language `L` over a finite alphabet,
either `ρ_L(n) = O(1)` or `ρ_L(n) = log₂ n + O_L(1)`; the bounded case occurs iff `L` is
star-free, and the logarithmic case occurs iff `L` is not star-free. -/
theorem no_intermediate_regular_rank_growth {α : Type} [Finite α] {L : _root_.Language α}
    (hreg : L.IsRegular) :
    (((fun n : ℕ => (rankProfile L n : ℝ)) =O[atTop] (fun _ : ℕ => (1 : ℝ))) ∨
      ((fun n : ℕ => (rankProfile L n : ℝ) - Real.logb 2 (n : ℝ)) =O[atTop]
        (fun _ : ℕ => (1 : ℝ)))) ∧
    (((fun n : ℕ => (rankProfile L n : ℝ)) =O[atTop] (fun _ : ℕ => (1 : ℝ))) ↔ IsStarFree L) ∧
    (((fun n : ℕ => (rankProfile L n : ℝ) - Real.logb 2 (n : ℝ)) =O[atTop]
      (fun _ : ℕ => (1 : ℝ))) ↔ ¬ IsStarFree L) := by
  rcases aperiodicity_gap hreg with ⟨⟨hAper, _, _, hO⟩, _⟩ | ⟨_, ⟨hNotAper, _, hLog, _, _⟩⟩
  · have hsf : IsStarFree L := (isStarFree_iff_isAperiodic_syntacticMonoid hreg).2 hAper
    have hnotLog : ¬ ((fun n : ℕ => (rankProfile L n : ℝ) - Real.logb 2 (n : ℝ)) =O[atTop]
        (fun _ : ℕ => (1 : ℝ))) := fun hLog => not_isBigO_one_of_sub_logb_isBigO_one hLog hO
    exact ⟨.inl hO, iff_of_true hO hsf, iff_of_false hnotLog (not_not.2 hsf)⟩
  · have hnotsf : ¬ IsStarFree L :=
      fun hsf => hNotAper ((isStarFree_iff_isAperiodic_syntacticMonoid hreg).1 hsf)
    have hnotO : ¬ ((fun n : ℕ => (rankProfile L n : ℝ)) =O[atTop] (fun _ : ℕ => (1 : ℝ))) :=
      not_isBigO_one_of_sub_logb_isBigO_one hLog
    exact ⟨.inr hLog, iff_of_false hnotO hnotsf, iff_of_true hLog hnotsf⟩

end RegularAperiodicityGap

section QuantitativeSyntacticConstants

/-- Section 7.1: a syntactic witness tuple `λ = (C, ℓ, p, h)` encoding context length
`C = |r| + |s|`, block length `ℓ = |x|`, period `p`, and threshold `h`. -/
@[ext]
structure SyntacticWitness where
  /-- Context length `C = |r| + |s|`. -/
  C : ℕ
  /-- Cycle block length `ℓ = |x|`. -/
  ℓ : ℕ
  /-- Cycle period `p`. -/
  p : ℕ
  /-- Power index threshold `h`. -/
  h : ℕ

/-- Section 7.1: the set `Λ_L` of valid syntactic witness tuples `(C, ℓ, p, h)` for `L`. -/
def syntacticWitnessSet {α : Type u} (L : _root_.Language α) : Set SyntacticWitness :=
  {w | 1 ≤ w.ℓ ∧ 2 ≤ w.p ∧
    ∃ r s x : List α,
      r.length + s.length = w.C ∧ x.length = w.ℓ ∧ IsResidueNonconstant L r s x w.h w.p}

/-- Section 7.1: the explicit lower-bound function
`B_λ(n) = ⌊log₂(⌊(n - C) / ℓ⌋ - p + 1)⌋ + 1`. -/
def witnessLowerBound (w : SyntacticWitness) (n : ℕ) : ℕ :=
  Nat.log 2 ((n - w.C) / w.ℓ - w.p + 1) + 1

/-- Section 7.1: every valid syntactic witness `λ ∈ Λ_L` yields `B_λ(n) ≤ ρ_L(n)` whenever the
logarithm argument is defined and above `h`. -/
theorem witnessLowerBound_le_rankProfile {α : Type u} {L : _root_.Language α}
    {w : SyntacticWitness} (hw : w ∈ syntacticWitnessSet L) {n : ℕ}
    (hpK : w.p ≤ (n - w.C) / w.ℓ) (hh : w.h ≤ (n - w.C) / w.ℓ - w.p + 1) :
    witnessLowerBound w n ≤ rankProfile L n := by
  obtain ⟨hℓ, hp, r, s, x, hC, hxlen, hnc⟩ := hw
  have hx : x ≠ [] := by intro hnil; simp [hnil] at hxlen; omega
  rw [witnessLowerBound, ← hC, ← hxlen]
  rw [← hC, ← hxlen] at hpK hh
  exact log_le_rankProfile_of_cycle hx hp hnc hpK hh

/-- Section 7.1: taking the supremum over all witnesses in `Λ_L` defined at horizon `n` yields a
lower bound on `ρ_L(n)`. -/
theorem sSup_witnessLowerBound_le_rankProfile {α : Type u} (L : _root_.Language α) (n : ℕ) :
    sSup {b : ℕ | ∃ w ∈ syntacticWitnessSet L,
      w.p ≤ (n - w.C) / w.ℓ ∧ w.h ≤ (n - w.C) / w.ℓ - w.p + 1 ∧ b = witnessLowerBound w n} ≤
      rankProfile L n := by
  refine csSup_le' ?_
  rintro b ⟨w, hw, hpK, hh, rfl⟩
  exact witnessLowerBound_le_rankProfile hw hpK hh

/-- Section 7.1: for every witness tuple `λ = (C, ℓ, p, h)` with `ℓ ≥ 1` and `p ≥ 2`,
`B_λ(n) = log₂ n - log₂ ℓ + O_λ(1)`. -/
theorem witnessLowerBound_asymptotic {w : SyntacticWitness} (hℓ : 1 ≤ w.ℓ) (hp : 2 ≤ w.p) :
    (fun n : ℕ => (witnessLowerBound w n : ℝ) - (Real.logb 2 (n : ℝ) - Real.logb 2 (w.ℓ : ℝ)))
      =O[atTop] (fun _ : ℕ => (1 : ℝ)) := by
  rw [isBigO_iff]
  refine ⟨1, ?_⟩
  rw [eventually_atTop]
  refine ⟨max 1 (2 * (w.C + w.ℓ * w.p) + 1), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hnBig : 2 * (w.C + w.ℓ * w.p) + 1 ≤ n := (le_max_right _ _).trans hn
  set K := (n - w.C) / w.ℓ
  have h1lt2 : (1 : ℝ) < 2 := by norm_num
  have hℓpos : (0 : ℝ) < (w.ℓ : ℝ) := by exact_mod_cast hℓ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hpK : w.p ≤ K := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < w.ℓ)]
    have : w.p * w.ℓ = w.ℓ * w.p := Nat.mul_comm _ _
    omega
  -- Upper bound: `K - p + 1 ≤ n / ℓ`, so `B_λ(n) ≤ log₂ n - log₂ ℓ + 1`.
  have hle_div : ((K - w.p + 1 : ℕ) : ℝ) ≤ (n : ℝ) / (w.ℓ : ℝ) := by
    rw [le_div_iff₀ hℓpos]
    have hnat : (K - w.p + 1) * w.ℓ ≤ n := by
      have h1 : K - w.p + 1 ≤ K := by omega
      have h2 : K * w.ℓ ≤ n - w.C := by
        simpa [K, Nat.mul_comm] using Nat.mul_div_le (n - w.C) w.ℓ
      exact (Nat.mul_le_mul_right w.ℓ h1).trans (h2.trans (Nat.sub_le n w.C))
    exact_mod_cast hnat
  have hup : (witnessLowerBound w n : ℝ) - (Real.logb 2 (n : ℝ) - Real.logb 2 (w.ℓ : ℝ)) ≤ 1 := by
    have hlog_le : (Nat.log 2 (K - w.p + 1) : ℝ) ≤ Real.logb 2 ((K - w.p + 1 : ℕ) : ℝ) := by
      rw [log_two_eq_natFloor_logb (by omega)]
      exact Nat.floor_le
        (Real.logb_nonneg h1lt2 (by exact_mod_cast (show 1 ≤ K - w.p + 1 by omega)))
    have hlog_div : Real.logb 2 ((K - w.p + 1 : ℕ) : ℝ) ≤
        Real.logb 2 (n : ℝ) - Real.logb 2 (w.ℓ : ℝ) := by
      rw [← Real.logb_div hn_pos.ne' hℓpos.ne']
      exact Real.logb_le_logb_of_le h1lt2
        (by exact_mod_cast (show 0 < K - w.p + 1 by omega)) hle_div
    have hB : (witnessLowerBound w n : ℝ) = (Nat.log 2 (K - w.p + 1) : ℝ) + 1 := by
      simp [witnessLowerBound, K]
    linarith
  -- Lower bound: `n / (2 * ℓ) ≤ K - p + 1`, so `log₂ n - log₂ ℓ - 1 ≤ B_λ(n)`.
  have hdiv_gt : n - w.C < w.ℓ * (K + 1) := by
    have := Nat.lt_mul_div_succ (n - w.C) (by omega : 0 < w.ℓ)
    simpa [K, Nat.mul_comm] using this
  have hKp : w.ℓ * (K - w.p + 1) = w.ℓ * (K + 1) - w.ℓ * w.p := by
    have h1 : K - w.p + 1 + w.p = K + 1 := by omega
    have h2 : w.ℓ * (K - w.p + 1) + w.ℓ * w.p = w.ℓ * (K + 1) := by rw [← Nat.mul_add, h1]
    omega
  have hn_half : (n : ℝ) / (2 * (w.ℓ : ℝ)) ≤ ((K - w.p + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hCn : w.C + w.ℓ * w.p ≤ n := by omega
    have hnat : n - (w.C + w.ℓ * w.p) ≤ w.ℓ * (K - w.p + 1) := by omega
    have hcast : ((n - (w.C + w.ℓ * w.p) : ℕ) : ℝ) ≤ ((w.ℓ * (K - w.p + 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [Nat.cast_sub hCn, Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at hcast
    have hbig_r : 2 * ((w.C : ℝ) + (w.ℓ : ℝ) * (w.p : ℝ)) ≤ (n : ℝ) := by
      have : 2 * (w.C + w.ℓ * w.p) ≤ n := by omega
      exact_mod_cast this
    linarith
  have hlb : (Real.logb 2 (n : ℝ) - Real.logb 2 (w.ℓ : ℝ)) - (witnessLowerBound w n : ℝ) ≤ 1 := by
    have h2ℓ_pos : (0 : ℝ) < 2 * (w.ℓ : ℝ) := by positivity
    have hlog2ℓ : Real.logb 2 (2 * (w.ℓ : ℝ)) = 1 + Real.logb 2 (w.ℓ : ℝ) := by
      rw [Real.logb_mul (by norm_num) hℓpos.ne', Real.logb_self_eq_one h1lt2]
    have hlog_ge : Real.logb 2 (n : ℝ) - Real.logb 2 (w.ℓ : ℝ) - 1 ≤
        Real.logb 2 ((K - w.p + 1 : ℕ) : ℝ) := by
      have hdiv_eq : Real.logb 2 ((n : ℝ) / (2 * (w.ℓ : ℝ))) =
          Real.logb 2 (n : ℝ) - Real.logb 2 (w.ℓ : ℝ) - 1 := by
        rw [Real.logb_div hn_pos.ne' h2ℓ_pos.ne', hlog2ℓ]; ring
      rw [← hdiv_eq]
      exact Real.logb_le_logb_of_le h1lt2 (by positivity) hn_half
    have hlt := real_logb_lt_log_add_one (m := K - w.p + 1) (by omega)
    have hB : (witnessLowerBound w n : ℝ) = (Nat.log 2 (K - w.p + 1) : ℝ) + 1 := by
      simp [witnessLowerBound, K]
    linarith
  simp only [Real.norm_eq_abs, norm_one, mul_one]
  rw [abs_le]
  constructor <;> linarith

/-- Section 9.1 Pareto consequence: for every non-star-free regular language `L`, there exist
`M : ℝ` and `N₀ : ℕ` such that every feasible point `(q, s) ∈ 𝒫_L(n)` at horizon `n ≥ N₀`
satisfies `q ≥ log₂ n - M`. -/
theorem pareto_rank_lower_bound_of_not_isStarFree {α : Type} [Finite α] {L : _root_.Language α}
    (hreg : L.IsRegular) (hnotsf : ¬ IsStarFree L) :
    ∃ (M : ℝ) (N₀ : ℕ), ∀ n : ℕ, N₀ ≤ n → ∀ q s : ℕ, (q, s) ∈ rankSizeFeasible L n →
      Real.logb 2 (n : ℝ) - M ≤ (q : ℝ) := by
  have hLog := (no_intermediate_regular_rank_growth hreg).2.2.2 hnotsf
  rw [isBigO_iff] at hLog
  obtain ⟨M, hM⟩ := hLog
  rw [eventually_atTop] at hM
  obtain ⟨N₀, hN₀⟩ := hM
  refine ⟨M, N₀, fun n hn q s hp => ?_⟩
  have hq : (rankProfile L n : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast rankProfile_le_of_mem_rankSizeFeasible hp
  have hb := hN₀ n hn
  simp only [Real.norm_eq_abs, norm_one, mul_one] at hb
  rw [abs_le] at hb
  linarith

end QuantitativeSyntacticConstants

section UnaryRegularLanguages

/-- Every word over a unary alphabet `[Unique α]` is `List.replicate w.length default`. -/
private theorem eq_replicate_default {α : Type u} [Unique α] (w : List α) :
    w = List.replicate w.length (default : α) :=
  eq_replicate_of_forall_eq fun x _ => Subsingleton.elim x default

/-- Section 8: every unary regular language is ultimately periodic. -/
theorem isUltimatelyPeriodic_of_isRegular_unary {α : Type} [Unique α]
    {L : _root_.Language α} (hreg : L.IsRegular) :
    ∃ (N p : ℕ) (R : Set ℕ), 1 ≤ p ∧ (∀ r ∈ R, r < p) ∧
      ∀ m : ℕ, N ≤ m → (List.replicate m (default : α) ∈ L ↔ m % p ∈ R) := by
  have : Finite L.SyntacticMonoid := (Language.IsRegular.iff_finite_syntacticMonoid L).1 hreg
  set a : L.SyntacticMonoid := L.homSyntacticMonoid (FreeMonoid.of (default : α))
  obtain ⟨h₁, h₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => a ^ k)
  wlog hlt : h₁ < h₂ generalizing h₁ h₂
  · exact this h₂ h₁ hne.symm heq.symm (by omega)
  set p := h₂ - h₁
  have hp1 : 1 ≤ p := by omega
  have hper : a ^ (h₁ + p) = a ^ h₁ := by
    have : h₁ + p = h₂ := by omega
    rw [this, heq.symm]
  have hper_ge : ∀ k : ℕ, h₁ ≤ k → a ^ (k + p) = a ^ k := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    calc
      a ^ (h₁ + d + p) = a ^ (h₁ + p) * a ^ d := by
        rw [show h₁ + d + p = h₁ + p + d by omega, pow_add]
      _ = a ^ h₁ * a ^ d := by rw [hper]
      _ = a ^ (h₁ + d) := (pow_add a h₁ d).symm
  have hper_mul : ∀ k t : ℕ, h₁ ≤ k → a ^ (k + t * p) = a ^ k := by
    intro k t hk
    induction t with
    | zero => simp
    | succ t ih =>
      calc
        a ^ (k + (t + 1) * p) = a ^ ((k + t * p) + p) := by
          congr 1; rw [Nat.succ_mul]; omega
        _ = a ^ (k + t * p) := hper_ge (k + t * p) (hk.trans (Nat.le_add_right k _))
        _ = a ^ k := ih
  have hrep_hom : ∀ m : ℕ,
      L.homSyntacticMonoid (FreeMonoid.ofList (List.replicate m (default : α))) = a ^ m := by
    intro m
    rw [← wordPow_singleton, ofList_wordPow, map_pow]
    rfl
  have hmod_iff : ∀ m₁ m₂ : ℕ, h₁ ≤ m₁ → h₁ ≤ m₂ → m₁ % p = m₂ % p →
      (List.replicate m₁ (default : α) ∈ L ↔ List.replicate m₂ (default : α) ∈ L) := by
    intro m₁ m₂ hm₁ hm₂ hmod
    have hpow_eq : a ^ m₁ = a ^ m₂ := by
      rcases le_total m₁ m₂ with hle | hle
      · have hdvd : p ∣ m₂ - m₁ := by
          have h1 := Nat.div_add_mod m₁ p
          have h2 := Nat.div_add_mod m₂ p
          refine ⟨m₂ / p - m₁ / p, ?_⟩
          rw [Nat.mul_sub]
          omega
        obtain ⟨t, ht⟩ := hdvd
        have hmeq : m₂ = m₁ + t * p := by rw [Nat.mul_comm] at ht; omega
        rw [hmeq, hper_mul m₁ t hm₁]
      · have hdvd : p ∣ m₁ - m₂ := by
          have h1 := Nat.div_add_mod m₁ p
          have h2 := Nat.div_add_mod m₂ p
          refine ⟨m₁ / p - m₂ / p, ?_⟩
          rw [Nat.mul_sub]
          omega
        obtain ⟨t, ht⟩ := hdvd
        have hmeq : m₁ = m₂ + t * p := by rw [Nat.mul_comm] at ht; omega
        rw [hmeq, hper_mul m₂ t hm₂]
    have hcong : L.homSyntacticMonoid (FreeMonoid.ofList (List.replicate m₁ (default : α))) =
        L.homSyntacticMonoid (FreeMonoid.ofList (List.replicate m₂ (default : α))) := by
      rw [hrep_hom, hrep_hom, hpow_eq]
    simpa using (Language.homSyntacticMonoid_iff_myhillCongruence.1 hcong) [] []
  let R : Set ℕ := {r : ℕ | r < p ∧ ∃ k : ℕ, h₁ ≤ k ∧ k % p = r ∧ List.replicate k default ∈ L}
  refine ⟨h₁, p, R, hp1, fun r hr => hr.1, fun m hm => ?_⟩
  constructor
  · intro hmL
    exact ⟨Nat.mod_lt m (by omega), m, hm, rfl, hmL⟩
  · rintro ⟨_, k, hk, hkm, hkL⟩
    exact (hmod_iff m k hm hk hkm.symm).2 hkL

/-- Proposition 8.1 (`prop:unary-fo`): a unary language `L ⊆ {a}*` is `FO[<]`-definable if and
only if `L` is finite or cofinite. -/
theorem unary_foDefinable_iff_finite_or_cofinite {α : Type u} [Unique α]
    (L : _root_.Language α) :
    WordMSO.FODefinable L ↔
      Set.Finite (L : Set (List α)) ∨ Set.Finite (Lᶜ : Set (List α)) := by
  classical
  have hfin_fo : ∀ S : _root_.Language α, Set.Finite (S : Set (List α)) →
      WordMSO.FODefinable S := by
    intro S hfin
    have : Finite {w : List α // w ∈ S} := hfin.to_subtype
    let : Fintype {w : List α // w ∈ S} := Fintype.ofFinite {w : List α // w ∈ S}
    let φ : (WordMSO.wordLanguage α).Sentence :=
      BoundedFormula.iSup fun w : {w : List α // w ∈ S} => exactWordSentence w.1
    refine WordMSO.foDefinable_iff_exists_sentence.2 ⟨φ, ?_⟩
    ext u
    let : (WordMSO.wordLanguage α).Structure (Fin u.length) := WordMSO.wordStructure u
    change BoundedFormula.Realize φ default default ↔ u ∈ S
    simp only [φ, BoundedFormula.realize_iSup, Subtype.exists]
    constructor
    · rintro ⟨w, hwS, hreal⟩
      have huw : u = w := (mem_language_exactWordSentence_iff w u).1 hreal
      exact huw ▸ hwS
    · intro huS
      exact ⟨u, huS, (mem_language_exactWordSentence_iff u u).2 rfl⟩
  constructor
  · intro hFO
    obtain ⟨φ, rfl⟩ := WordMSO.foDefinable_iff_exists_sentence.1 hFO
    set q := FO.quantifierRank φ
    have hbdd_fin : Set.Finite {w : List α | w.length < 2 ^ q} := by
      have hsub : {w : List α | w.length < 2 ^ q} ⊆
          Set.range (fun k : Fin (2 ^ q) => List.replicate k.1 (default : α)) := by
        intro w hw
        exact ⟨⟨w.length, hw⟩, (eq_replicate_default w).symm⟩
      exact (Set.finite_range _).subset hsub
    by_cases hbig : List.replicate (2 ^ q) (default : α) ∈ WordMSO.WordFO.language φ
    · right
      refine hbdd_fin.subset fun w hw => ?_
      change w.length < 2 ^ q
      by_contra hge
      push Not at hge
      have heq : foEquiv q w (List.replicate (2 ^ q) (default : α)) := by
        rw [eq_replicate_default w]
        exact foEquiv_replicate_of_two_pow_le (default : α) hge le_rfl
      exact hw ((heq.mem_language_iff le_rfl).2 hbig)
    · left
      refine hbdd_fin.subset fun w hw => ?_
      change w.length < 2 ^ q
      by_contra hge
      push Not at hge
      have heq : foEquiv q w (List.replicate (2 ^ q) (default : α)) := by
        rw [eq_replicate_default w]
        exact foEquiv_replicate_of_two_pow_le (default : α) hge le_rfl
      exact hbig ((heq.mem_language_iff le_rfl).1 hw)
  · rintro (hfin | hcofin)
    · exact hfin_fo L hfin
    · obtain ⟨φ, hφ⟩ := WordMSO.foDefinable_iff_exists_sentence.1 (hfin_fo Lᶜ hcofin)
      refine WordMSO.foDefinable_iff_exists_sentence.2 ⟨φ.not, ?_⟩
      ext w
      have hw : w ∈ WordMSO.WordFO.language φ.not ↔ w ∉ WordMSO.WordFO.language φ := by
        let : (WordMSO.wordLanguage α).Structure (Fin w.length) := WordMSO.wordStructure w
        change BoundedFormula.Realize φ.not default default ↔
          ¬ BoundedFormula.Realize φ default default
        simp
      rw [hw, hφ]
      change ¬ (w ∉ L) ↔ w ∈ L
      exact not_not

/-- Corollary 8.2 (`cor:unary-dichotomy`): for a unary regular language `L ⊆ {a}*`,
either `L` is finite or cofinite and `ρ_L(n) = O(1)`, or `L` is neither finite nor cofinite and
`ρ_L(n) = log₂ n + O_L(1)`. -/
theorem unary_regular_dichotomy {α : Type} [Unique α] {L : _root_.Language α}
    (hreg : L.IsRegular) :
    let P := (Set.Finite (L : Set (List α)) ∨ Set.Finite (Lᶜ : Set (List α))) ∧
      (fun n : ℕ => (rankProfile L n : ℝ)) =O[atTop] (fun _ : ℕ => (1 : ℝ))
    let Q := ¬ (Set.Finite (L : Set (List α)) ∨ Set.Finite (Lᶜ : Set (List α))) ∧
      (fun n : ℕ => (rankProfile L n : ℝ) - Real.logb 2 (n : ℝ)) =O[atTop]
        (fun _ : ℕ => (1 : ℝ))
    (P ∧ ¬ Q) ∨ (¬ P ∧ Q) := by
  intro P Q
  have hiff := unary_foDefinable_iff_finite_or_cofinite L
  rcases aperiodicity_gap hreg with ⟨⟨_, hFO, _, hO⟩, _⟩ | ⟨_, ⟨_, hNotFO, hLog, _, _⟩⟩
  · have hfc := hiff.1 hFO
    exact .inl ⟨⟨hfc, hO⟩, fun h => h.1 hfc⟩
  · have hnotfc : ¬ (Set.Finite (L : Set (List α)) ∨ Set.Finite (Lᶜ : Set (List α))) :=
      fun h => hNotFO (hiff.2 h)
    exact .inr ⟨fun h => hnotfc h.1, ⟨hnotfc, hLog⟩⟩

/-- Section 8: the modular length language `Mod_{p, R} = {w : |w| mod p ∈ R}` (used over unary
alphabets `[Unique α]`). -/
def modLang {α : Type u} (p : ℕ) (R : Set ℕ) : _root_.Language α :=
  {w : List α | w.length % p ∈ R}

@[simp]
theorem mem_modLang_iff {α : Type u} {p : ℕ} {R : Set ℕ} {w : List α} :
    w ∈ modLang p R ↔ w.length % p ∈ R := by
  rfl

/-- Section 8: explicit bounds
`⌊log₂(n - p + 1)⌋ + 1 ≤ ρ_{Mod_{p, R}}(n) ≤ ⌈log₂ n⌉ + 4` for `p ≥ 2`, nontrivial `R`,
and `n ≥ p`. -/
theorem modLang_rankProfile_bounds {α : Type u} [Unique α] {p : ℕ} (hp : 2 ≤ p)
    {R : Set ℕ} (hne : ∃ r < p, r ∈ R) (hproper : ∃ r < p, r ∉ R) {n : ℕ} (hn : p ≤ n) :
    ⌊Real.logb 2 ((n - p + 1 : ℕ) : ℝ)⌋₊ + 1 ≤ rankProfile (modLang (α := α) p R) n ∧
      rankProfile (modLang (α := α) p R) n ≤ ⌈Real.logb 2 (n : ℝ)⌉₊ + 4 := by
  obtain ⟨r₁, hr₁, hr₁R⟩ := hne
  obtain ⟨r₂, hr₂, hr₂R⟩ := hproper
  have hnc : IsResidueNonconstant (modLang (α := α) p R) [] [] [default] 0 p := by
    refine ⟨r₁, r₂, hr₁, hr₂, fun k _ hk => ?_, fun k _ hk => ?_⟩
    · change ([] ++ wordPow [default] k ++ []).length % p ∈ R
      simpa [length_wordPow, hk] using hr₁R
    · change ([] ++ wordPow [default] k ++ []).length % p ∉ R
      simpa [length_wordPow, hk] using hr₂R
  have hlb := natFloor_logb_le_rankProfile_of_cycle (L := modLang (α := α) p R)
    (r := []) (s := []) (x := [default]) (h := 0) (p := p) (n := n)
    (List.cons_ne_nil _ _) hp hnc (by simpa using hn) (Nat.zero_le _)
  have hlb' : ⌊Real.logb 2 ((n - p + 1 : ℕ) : ℝ)⌋₊ + 1 ≤ rankProfile (modLang (α := α) p R) n := by
    simpa using hlb
  exact ⟨hlb', rankProfile_le_ceil_logb_add_four (modLang (α := α) p R) (by omega)⟩

/-- Section 8: the parity language `Even = {w : Even |w|}` (used over unary alphabets
`[Unique α]`). -/
def evenLang {α : Type u} : _root_.Language α :=
  {w : List α | Even w.length}

@[simp]
theorem mem_evenLang_iff {α : Type u} {w : List α} :
    w ∈ evenLang ↔ Even w.length := by
  rfl

/-- Section 8: explicit bounds
`⌊log₂(n - 1)⌋ + 1 ≤ ρ_{Even}(n) ≤ ⌈log₂ n⌉ + 4` for `n ≥ 2`. -/
theorem evenLang_rankProfile_bounds {α : Type u} [Unique α] {n : ℕ} (hn : 2 ≤ n) :
    ⌊Real.logb 2 ((n - 1 : ℕ) : ℝ)⌋₊ + 1 ≤ rankProfile (evenLang (α := α)) n ∧
      rankProfile (evenLang (α := α)) n ≤ ⌈Real.logb 2 (n : ℝ)⌉₊ + 4 := by
  have hEq : evenLang (α := α) = modLang (α := α) 2 {0} := by
    ext w
    change Even w.length ↔ w.length % 2 = 0
    exact Nat.even_iff
  rw [hEq]
  have hb := modLang_rankProfile_bounds (α := α) (p := 2) (R := {0}) le_rfl
    ⟨0, by omega, Set.mem_singleton 0⟩ ⟨1, by omega, by simp [Set.mem_singleton_iff]⟩ hn
  have hsub : n - 2 + 1 = n - 1 := by omega
  simpa [hsub] using hb

/-- Section 8: the threshold length language `T_t = {w : |w| ≥ t}` (used over unary alphabets
`[Unique α]`). -/
def thresholdLang {α : Type u} (t : ℕ) : _root_.Language α :=
  {w : List α | t ≤ w.length}

@[simp]
theorem mem_thresholdLang_iff {α : Type u} {t : ℕ} {w : List α} :
    w ∈ thresholdLang t ↔ t ≤ w.length := by
  rfl

/-- Section 8: uniform upper bound `ρ_{T_t}(n) ≤ Nat.clog 2 t + 4` for all `t, n : ℕ`. -/
theorem thresholdLang_rankProfile_le_clog {α : Type u} [Unique α] (t n : ℕ) :
    rankProfile (thresholdLang (α := α) t) n ≤ Nat.clog 2 t + 4 := by
  let φ : (WordMSO.wordLanguage α).Sentence :=
    (BoundedFormula.iSup fun m : Fin t => exactWordSentence (List.replicate m.1 (default : α))).not
  have hlang : WordMSO.WordFO.language φ = thresholdLang (α := α) t := by
    ext w
    let : (WordMSO.wordLanguage α).Structure (Fin w.length) := WordMSO.wordStructure w
    change BoundedFormula.Realize φ default default ↔ t ≤ w.length
    simp only [φ, BoundedFormula.realize_not, BoundedFormula.realize_iSup]
    constructor
    · intro hnot
      by_contra hlt
      push Not at hlt
      refine hnot ⟨⟨w.length, hlt⟩, ?_⟩
      exact (mem_language_exactWordSentence_iff (List.replicate w.length default) w).2
        (eq_replicate_default w)
    · rintro hle ⟨m, hreal⟩
      have heq := (mem_language_exactWordSentence_iff (List.replicate m.1 default) w).1 hreal
      have hlen : w.length = m.1 := by simpa using congrArg List.length heq
      omega
  have hqr : FO.quantifierRank φ ≤ Nat.clog 2 t + 4 := by
    dsimp only [φ]
    rw [FO.quantifierRank_not]
    refine FO.quantifierRank_iSup_le fun m => ?_
    cases hm : m.1 with
    | zero =>
      have h1 := quantifierRank_exactWordSentence_nil (α := α)
      rw [List.replicate_zero, h1]
      omega
    | succ k =>
      have hle : k + 1 ≤ t := hm ▸ Nat.le_of_lt m.2
      have h1 := quantifierRank_exactWordSentence_le (w := List.replicate (k + 1) (default : α))
        (by simp)
      simp only [List.length_replicate] at h1
      have hmono : Nat.clog 2 (k + 1) ≤ Nat.clog 2 t := Nat.clog_mono_right 2 hle
      omega
  exact (rankProfile_le_iff_exists_sentence _ n _).2 ⟨φ, hqr, fun w _ => by rw [hlang]⟩

/-- Section 8: `sup_n ρ_{T_t}(n) ≤ ⌈log₂ t⌉ + 4` for every `t ≥ 1`. -/
theorem iSup_thresholdLang_rankProfile_le {α : Type u} [Unique α] {t : ℕ} (ht : 1 ≤ t) :
    (⨆ n : ℕ, (rankProfile (thresholdLang (α := α) t) n : ℕ∞)) ≤
      (⌈Real.logb 2 (t : ℝ)⌉₊ + 4 : ℕ∞) := by
  refine iSup_le fun n => ?_
  rw [← clog_two_eq_natCeil_logb ht]
  exact_mod_cast thresholdLang_rankProfile_le_clog (α := α) t n

end UnaryRegularLanguages

section NonVacuityWitnesses

/-- Any two words are rank-`0` equivalent because `wordLanguage α` has no constants or `0`-ary
relations. -/
private theorem foEquiv_zero_aux {α : Type u} (u v : List α) :
    ∀ (ψ : (WordMSO.wordLanguage α).BoundedFormula Empty 0),
      FO.quantifierRank ψ = 0 →
        ((let := WordMSO.wordStructure u;
            BoundedFormula.Realize ψ (default : Empty → Fin u.length) Fin.elim0) ↔
          (let := WordMSO.wordStructure v;
            BoundedFormula.Realize ψ (default : Empty → Fin v.length) Fin.elim0))
  | .falsum, _ => Iff.rfl
  | .equal t₁ _, _ => by
    cases t₁ with
    | var x => exact x.elim Empty.elim Fin.elim0
    | func f _ => cases f
  | .rel r ts, _ => by
    cases r with
    | lt =>
      cases ts 0 with
      | var x => exact x.elim Empty.elim Fin.elim0
      | func f _ => cases f
    | letter _ =>
      cases ts 0 with
      | var x => exact x.elim Empty.elim Fin.elim0
      | func f _ => cases f
  | .imp ψ₁ ψ₂, hq => by
    rw [FO.quantifierRank_imp, Nat.max_eq_zero_iff] at hq
    exact imp_congr (foEquiv_zero_aux u v ψ₁ hq.1) (foEquiv_zero_aux u v ψ₂ hq.2)
  | .all _, hq => by
    rw [FO.quantifierRank_all] at hq
    exact absurd hq (Nat.succ_ne_zero _)

private theorem foEquiv_zero {α : Type u} (u v : List α) : foEquiv 0 u v := by
  rw [foEquiv_iff]
  intro φ hφ
  have h := foEquiv_zero_aux u v φ (Nat.eq_zero_of_le_zero hφ)
  have hu : (default : Fin 0 → Fin u.length) = Fin.elim0 := Subsingleton.elim _ _
  have hv : (default : Fin 0 → Fin v.length) = Fin.elim0 := Subsingleton.elim _ _
  change (let := WordMSO.wordStructure u; BoundedFormula.Realize φ default default) ↔
    (let := WordMSO.wordStructure v; BoundedFormula.Realize φ default default)
  rwa [hu, hv]

/-- Concrete non-degenerate witness for Case (i) of Theorem 7.3 on the binary alphabet `Bool`:
the language `{w : List Bool | true ∈ w}` is regular, star-free, has an aperiodic syntactic
monoid, is `FO[<]`-definable, and has bounded rank profile `ρ_L(n) ≤ 1` (with `ρ_L(1) = 1`). -/
theorem witness_aperiodic_regular_bool :
    let L : _root_.Language Bool := {w : List Bool | true ∈ w}
    L.IsRegular ∧ IsStarFree L ∧ IsAperiodic L.SyntacticMonoid ∧ WordMSO.FODefinable L ∧
      (∀ n : ℕ, rankProfile L n ≤ 1) ∧ rankProfile L 1 = 1 := by
  intro L
  have hEq : L = (⊤ : _root_.Language Bool) * ({[true]} : _root_.Language Bool) *
      (⊤ : _root_.Language Bool) := by
    ext w
    change true ∈ w ↔ w ∈ (⊤ : _root_.Language Bool) * ({[true]} : _root_.Language Bool) *
      (⊤ : _root_.Language Bool)
    rw [Language.mem_mul]
    constructor
    · intro hmem
      obtain ⟨p, q, rfl⟩ := List.append_of_mem hmem
      exact ⟨p ++ [true], Language.mem_mul.2 ⟨p, trivial, [true], rfl, rfl⟩, q, trivial, by simp⟩
    · rintro ⟨pt, hpt, q, _, rfl⟩
      obtain ⟨p, _, s, hs, rfl⟩ := Language.mem_mul.1 hpt
      have hst : s = [true] := hs
      simp [hst]
  have hsf : IsStarFree L := hEq ▸ (IsStarFree.top.mul (IsStarFree.char true)).mul IsStarFree.top
  have hreg : L.IsRegular := hsf.isRegular
  have hAper : IsAperiodic L.SyntacticMonoid :=
    (isStarFree_iff_isAperiodic_syntacticMonoid hreg).1 hsf
  have hFO : WordMSO.FODefinable L := WordMSO.foDefinable_iff_isStarFree.2 hsf
  let φ : (WordMSO.wordLanguage Bool).Sentence :=
    BoundedFormula.ex
      ((WordMSO.wordLanguage.letterSymb true).boundedFormula₁ (Term.var (Sum.inr (0 : Fin 1))))
  have hφ_lang : WordMSO.WordFO.language φ = L := by
    ext w
    let : (WordMSO.wordLanguage Bool).Structure (Fin w.length) := WordMSO.wordStructure w
    change BoundedFormula.Realize φ default default ↔ true ∈ w
    simp only [φ, BoundedFormula.realize_ex, BoundedFormula.realize_rel₁,
      Term.realize_var, Sum.elim_inr]
    have hrel : ∀ i : Fin w.length,
        (WordMSO.wordStructure w).RelMap (WordMSO.wordLanguage.letterSymb true) ![i] ↔
          w[i] = true :=
      fun i => WordMSO.wordStructure.relMap_letterSymb w true ![i]
    constructor
    · rintro ⟨i, hi⟩
      have hget : w[i] = true := (hrel i).1 hi
      rw [← hget]
      exact List.getElem_mem i.2
    · intro hmem
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
      exact ⟨⟨i, hi⟩, (hrel ⟨i, hi⟩).2 hget⟩
  have hφ_qr : FO.quantifierRank φ = 1 := by
    dsimp only [φ]
    rw [FO.quantifierRank_ex, FO.quantifierRank_relations_boundedFormula₁]
  have hle1 : ∀ n : ℕ, rankProfile L n ≤ 1 := fun n =>
    (rankProfile_le_iff_exists_sentence L n 1).2 ⟨φ, le_of_eq hφ_qr, fun w _ => by rw [hφ_lang]⟩
  have hge1 : 1 ≤ rankProfile L 1 := by
    by_contra hlt
    have h0 : rankProfile L 1 ≤ 0 := by omega
    have hneq := (rankProfile_le_iff L 1 0).1 h0 [true] [] (by simp) (by simp)
      (show true ∈ [true] by simp) (show true ∉ ([] : List Bool) by simp)
    exact hneq (foEquiv_zero [true] [])
  exact ⟨hreg, hsf, hAper, hFO, hle1, le_antisymm (hle1 1) hge1⟩

/-- Regularity of the parity language `{w : List α | Even w.length}` via the 2-element permutation
monoid `Equiv.Perm Bool`. -/
private theorem isRegular_even_length {α : Type} :
    _root_.Language.IsRegular ({w : List α | Even w.length} : _root_.Language α) := by
  let s : Equiv.Perm Bool := Equiv.swap false true
  have hs2 : s * s = 1 := Equiv.swap_mul_self false true
  have hs_ne : s ≠ 1 := by
    intro h
    have := Equiv.congr_fun h false
    simp [s] at this
  have hs_pow : ∀ k : ℕ, s ^ k = 1 ↔ Even k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      by_cases hk : Even k
      · have hkpow : s ^ k = 1 := ih.2 hk
        have hnot : ¬ Even (k + 1) := by rwa [Nat.even_add_one, not_not]
        rw [pow_succ, hkpow, one_mul]
        exact iff_of_false hs_ne hnot
      · have hke : Even (k + 1) := by rwa [Nat.even_add_one]
        obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.1 hk
        have h2m : s ^ (2 * m) = 1 := by
          rw [pow_mul, sq, hs2, one_pow]
        have hpow : s ^ (2 * m + 1 + 1) = 1 := by
          rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega, pow_add, h2m, one_mul, sq, hs2]
        exact iff_of_true hpow hke
  let φ : FreeMonoid α →* Equiv.Perm Bool := FreeMonoid.lift fun _ => s
  have hpre : (φ ∘ FreeMonoid.ofList) ⁻¹' {1} =
      ({w : List α | Even w.length} : _root_.Language α) := by
    ext w
    change φ (FreeMonoid.ofList w) = 1 ↔ Even w.length
    have hφw : φ (FreeMonoid.ofList w) = s ^ w.length := by
      induction w with
      | nil => simp
      | cons a rest ih =>
        simp only [FreeMonoid.ofList_cons, map_mul, List.length_cons, pow_succ', ih, φ,
          FreeMonoid.lift_eval_of]
    rw [hφw]
    exact hs_pow w.length
  rw [← hpre]
  exact Language.IsRegular.of_finite_monoid φ {1}

/-- Concrete non-degenerate witness for Case (ii) of Theorem 7.3, Corollary 7.4, and Section 7.1
on the binary alphabet `Bool`: `L = {w : List Bool | Even w.length}` is regular, non-star-free,
non-aperiodic, has nonempty witness set `Λ_L`, and has logarithmic rank profile. -/
theorem witness_nonaperiodic_regular_bool :
    let L : _root_.Language Bool := {w : List Bool | Even w.length}
    L.IsRegular ∧ ¬ IsStarFree L ∧ ¬ IsAperiodic L.SyntacticMonoid ∧
      (syntacticWitnessSet L).Nonempty ∧
      ((fun n : ℕ => (rankProfile L n : ℝ) - Real.logb 2 (n : ℝ)) =O[atTop]
        (fun _ : ℕ => (1 : ℝ))) := by
  intro L
  have hreg : L.IsRegular := isRegular_even_length
  have hnotFO : ¬ WordMSO.FODefinable L := by
    intro hFO
    obtain ⟨φ, hφ⟩ := WordMSO.foDefinable_iff_exists_sentence.1 hFO
    set q := FO.quantifierRank φ
    set k := 2 ^ (q + 1)
    have heq : foEquiv q (wordPow [true] k) (wordPow [true] (k + 1)) :=
      foEquiv_wordPow_of_two_pow_le [true]
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ q))
        ((Nat.pow_le_pow_right (by omega) (Nat.le_succ q)).trans (Nat.le_succ _))
    have hiff : wordPow [true] k ∈ L ↔ wordPow [true] (k + 1) ∈ L := by
      rw [← hφ]
      exact heq.mem_language_iff le_rfl
    have hk_even : Even (wordPow [true] k).length := by
      rw [length_wordPow]
      simp [k, pow_succ]
    have hk1_not : ¬ Even (wordPow [true] (k + 1)).length := by
      rw [length_wordPow]
      simp only [List.length_singleton, mul_one, Nat.even_add_one, not_not]
      simp [k, pow_succ]
    exact hk1_not (hiff.1 hk_even)
  have hnotSF : ¬ IsStarFree L := fun hsf => hnotFO (WordMSO.foDefinable_iff_isStarFree.2 hsf)
  have hnotAper : ¬ IsAperiodic L.SyntacticMonoid :=
    fun hA => hnotFO ((foDefinable_iff_isAperiodic_syntacticMonoid hreg).2 hA)
  have hLog := (no_intermediate_regular_rank_growth hreg).2.2.2 hnotSF
  have hwit : (syntacticWitnessSet L).Nonempty := by
    refine ⟨⟨0, 1, 2, 0⟩, le_rfl, le_rfl, [], [], [true], rfl, rfl,
      0, 1, by dsimp; omega, by dsimp; omega, fun k _ hk => ?_, fun k _ hk => ?_⟩
    · change Even ([] ++ wordPow [true] k ++ []).length
      simpa [length_wordPow, Nat.even_iff] using hk
    · change ¬ Even ([] ++ wordPow [true] k ++ []).length
      simp [length_wordPow, Nat.even_iff, hk]
  exact ⟨hreg, hnotSF, hnotAper, hwit, hLog⟩

/-- Concrete non-degenerate witness for Corollary 8.2 (`unary_regular_dichotomy`): `evenLang` over
`Unit` is regular and neither finite nor cofinite. -/
theorem witness_unary_even_regular :
    (evenLang (α := Unit)).IsRegular ∧
      ¬ (Set.Finite (evenLang (α := Unit) : Set (List Unit)) ∨
        Set.Finite ((evenLang (α := Unit))ᶜ : Set (List Unit))) := by
  have hreg : (evenLang (α := Unit)).IsRegular := isRegular_even_length
  have hnotFO : ¬ WordMSO.FODefinable (evenLang (α := Unit)) := by
    intro hFO
    obtain ⟨φ, hφ⟩ := WordMSO.foDefinable_iff_exists_sentence.1 hFO
    set q := FO.quantifierRank φ
    set k := 2 ^ (q + 1)
    have heq : foEquiv q (List.replicate k ()) (List.replicate (k + 1) ()) :=
      foEquiv_replicate_of_two_pow_le ()
        (Nat.pow_le_pow_right (by omega) (Nat.le_succ q))
        ((Nat.pow_le_pow_right (by omega) (Nat.le_succ q)).trans (Nat.le_succ _))
    have hiff : List.replicate k () ∈ evenLang (α := Unit) ↔
        List.replicate (k + 1) () ∈ evenLang (α := Unit) := by
      rw [← hφ]
      exact heq.mem_language_iff le_rfl
    have hke : Even (List.replicate k ()).length := by simp [k, pow_succ]
    have hk1 : ¬ Even (List.replicate (k + 1) ()).length := by
      simp [k, pow_succ, Nat.even_add_one]
    exact hk1 (hiff.1 hke)
  exact ⟨hreg, fun h => hnotFO ((unary_foDefinable_iff_finite_or_cofinite _).2 h)⟩

/-- Concrete non-degenerate witness for Definition 5.2 and Theorem 5.3 (`separatorProfile` and
`FOSeparable`) on `Bool`: disjoint nonempty languages `K = {w | true ∈ w}` and `H = {[false]}`
are `FO[<]`-separable with `σ_{K, H}(1) = 1`. -/
theorem witness_separator_bool :
    let K : _root_.Language Bool := {w : List Bool | true ∈ w}
    let H : _root_.Language Bool := {[false]}
    Disjoint K H ∧ K.Nonempty ∧ H.Nonempty ∧ FOSeparable K H ∧ separatorProfile K H 1 = 1 := by
  intro K H
  have hdisj : Disjoint K H := by
    refine Set.disjoint_left.2 fun w hwK hwH => ?_
    have hw : w = [false] := hwH
    subst hw
    simp [K] at hwK
  have hKne : K.Nonempty := ⟨[true], by change true ∈ [true]; simp⟩
  have hHne : H.Nonempty := ⟨[false], rfl⟩
  let φ : (WordMSO.wordLanguage Bool).Sentence :=
    BoundedFormula.ex
      ((WordMSO.wordLanguage.letterSymb true).boundedFormula₁ (Term.var (Sum.inr (0 : Fin 1))))
  have hφ_lang : WordMSO.WordFO.language φ = K := by
    ext w
    let : (WordMSO.wordLanguage Bool).Structure (Fin w.length) := WordMSO.wordStructure w
    change BoundedFormula.Realize φ default default ↔ true ∈ w
    simp only [φ, BoundedFormula.realize_ex, BoundedFormula.realize_rel₁,
      Term.realize_var, Sum.elim_inr]
    have hrel : ∀ i : Fin w.length,
        (WordMSO.wordStructure w).RelMap (WordMSO.wordLanguage.letterSymb true) ![i] ↔
          w[i] = true :=
      fun i => WordMSO.wordStructure.relMap_letterSymb w true ![i]
    constructor
    · rintro ⟨i, hi⟩
      rw [← (hrel i).1 hi]
      exact List.getElem_mem i.2
    · intro hmem
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
      exact ⟨⟨i, hi⟩, (hrel ⟨i, hi⟩).2 hget⟩
  have hφ_qr : FO.quantifierRank φ = 1 := by
    dsimp only [φ]
    rw [FO.quantifierRank_ex, FO.quantifierRank_relations_boundedFormula₁]
  have hsup_le : (⨆ n : ℕ, (separatorProfile K H n : ℕ∞)) ≤ (1 : ℕ∞) := by
    calc
      (⨆ n : ℕ, (separatorProfile K H n : ℕ∞)) =
          ⨅ (ψ : (WordMSO.wordLanguage Bool).Sentence)
            (_ : K ≤ WordMSO.WordFO.language ψ ∧ Disjoint H (WordMSO.WordFO.language ψ)),
            (FO.quantifierRank ψ : ℕ∞) := iSup_separatorProfile_eq_iInf_quantifierRank hdisj
      _ ≤ (FO.quantifierRank φ : ℕ∞) := iInf₂_le φ ⟨hφ_lang ▸ le_rfl, hφ_lang ▸ hdisj.symm⟩
      _ = (1 : ℕ∞) := by rw [hφ_qr]; rfl
  have hsep : FOSeparable K H :=
    (iSup_separatorProfile_lt_top_iff_foSeparable hdisj).1
      (lt_of_le_of_lt hsup_le (ENat.natCast_lt_top 1))
  have hle1 : separatorProfile K H 1 ≤ 1 := by
    have h1 : (separatorProfile K H 1 : ℕ∞) ≤ (1 : ℕ∞) :=
      (le_iSup (fun n => (separatorProfile K H n : ℕ∞)) 1).trans hsup_le
    exact_mod_cast h1
  have hge1 : 1 ≤ separatorProfile K H 1 := by
    by_contra hlt
    have h0 : separatorProfile K H 1 ≤ 0 := by omega
    have hneq := (separatorProfile_le_iff hdisj 1 0).1 h0 [true] (show true ∈ [true] by simp)
      [false] rfl (by simp) (by simp)
    exact hneq (foEquiv_zero [true] [false])
  exact ⟨hdisj, hKne, hHne, hsep, le_antisymm hle1 hge1⟩

end NonVacuityWitnesses

end Papers.arxiv_2604_27024
