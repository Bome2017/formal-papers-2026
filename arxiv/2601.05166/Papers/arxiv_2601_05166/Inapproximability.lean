module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Opler, "Inapproximability of
   Counting Permutation Patterns", arXiv:2601.05166, https://arxiv.org/abs/2601.05166. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.FineGrained
public import CslibFrontier.Computability.Complexity.FineGrained.FunctionRates
public import CslibFrontier.Computability.Complexity.Parameterized.Hardness
public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import Papers.arxiv_2601_05166.GapCorrectness
public import Papers.arxiv_2601_05166.LeftPPM
import CslibFrontier.Computability.Complexity.Parameterized
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inapproximability of Counting Permutation Patterns (Theorems 4.1 & 1.1)

Formalizes the main theorems of Michal Opler, "Inapproximability of Counting Permutation Patterns"
(`arXiv:2601.05166`, `main.tex` lines 218–224 and 463–582):

1. **Theorem 4.1 (`thm:gap-hard`)**: for arbitrary `0 < ε < 1/2`, `(n^(εk), n^((1-ε)k))-GAP #PPM`
   (`GapSPPM`) is `W[1]`-hard (`GapSPPM_wHard`) and cannot be solved in time
   `f(k) * (n + 2)^(o(k / log k))` unless `ETH` fails (`ETH.not_solvedInTimeO_GapSPPM`).
2. **Theorem 1.1 (`thm:inapprox`)**: for arbitrary `0 < ε < 1/2`, an algorithm computing `#π(τ)`
   with `n^((1/2 - ε) * k)`-multiplicative error in time `f(k) * (n + 2)^(o(k / log k))` refutes
   `ETH` (`ETH.not_approxPPM_subexp` for `ℚ`-valued outputs under `encRat`, and
   `ETH.not_approxPPM_nat_subexp` for `ℕ`-valued outputs under `encNat`).
3. **Tightness & one-sided error remarks** (`main.tex` lines 223–224 and 582): `n^(k / 2)`
   multiplicative approximation from exact detection (`trivialSqrtApprox_spec`), and ETH
   inapproximability for one-sided `n^((1 - ε) * k)` multiplicative error (`0 < ε < 1`).
4. **Non-vacuity witnesses**: concrete intended-domain witnesses for `LPPM`, `PSI`, `GapSPPM`,
   and `IsMultApprox`.

## Main definitions

* `IsMultApprox`, `IsMultApproxNat`: two-sided multiplicative approximation (`main.tex` line 189).
* `IsOneSidedUpperApprox`, `IsOneSidedLowerApprox`: one-sided multiplicative approximation
  (`main.tex` line 582).
* `trivialSqrtApprox`: the `n^(k / 2)`-approximation from exact detection (`main.tex` line 224).

## Main results

* `GapSPPM_wHard`, `GapSPPM_wHard_of_solvedBy`: `W[1]`-hardness of `GapSPPM` (`thm:gap-hard`).
* `DecidableInSubexpTime.threeSAT_of_GapSPPM_subexp`, `ETH.not_solvedInTimeO_GapSPPM`: ETH lower
  bound for `GapSPPM` (`thm:gap-hard`).
* `DecidableInSubexpTime.threeSAT_of_approxPPM_subexp`, `ETH.not_approxPPM_subexp`,
  `DecidableInSubexpTime.threeSAT_of_approxPPM_nat_subexp`, `ETH.not_approxPPM_nat_subexp`:
  main inapproximability theorem (`thm:inapprox`).
* `trivialSqrtApprox_spec`, `ETH.not_oneSidedUpperApproxPPM_subexp`,
  `ETH.not_oneSidedLowerApproxPPM_subexp`: tightness and one-sided error remarks.
-/

public section

namespace Papers.arxiv_2601_05166

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Theorem 4.1 (`thm:gap-hard`): `W[1]`-hardness and ETH lower bound for `Gap #PPM` -/

/-- `gapReduction` is computable in FPT time parameterized by pattern length. -/
theorem computableInFPTTime_gapReduction {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ComputableInFPTTime (gapReduction ε hε0 hε1) encPermPair encPermPair PermPair.patternLen := by
  obtain ⟨F, D, hO⟩ := exists_computableInO_gapReduction ε hε0 hε1
  exact hO.computableInFPTTime

/-- **Theorem 4.1 (`thm:gap-hard`, part 1)** (`main.tex` line 470): for arbitrary `0 < ε < 1/2`,
every separator `S` of `(n^(εk), n^((1-ε)k))-GAP #PPM` is `W[1]`-hard parameterized by pattern
length `k`. -/
theorem GapSPPM_wHard {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (S : Set PermPair) (hyes : (GapSPPM ε hε1).yes ⊆ S)
    (hno : Disjoint (GapSPPM ε hε1).no S) :
    WHard 1 encPermPair PermPair.patternLen S := by
  refine LPPM_wHard.trans ⟨gapReduction ε hε0 hε1,
    ⟨computableInFPTTime_gapReduction hε0 hε1,
      fun k => (gapAlpha ε + 1) * k + 2, gapReduction_patternLen_le hε0 hε1⟩, fun p => ?_⟩
  constructor
  · intro hp
    exact hyes (gapReduction_yes hε0 hε1 hp)
  · intro hS
    by_contra hp
    exact Set.disjoint_left.mp hno (gapReduction_no hε0 hε1 hp) hS

/-- Corollary of `GapSPPM_wHard` for any Boolean decider solving the promise problem `GapSPPM`. -/
theorem GapSPPM_wHard_of_solvedBy {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {dec : PermPair → Bool} (hsolve : (GapSPPM ε hε1).SolvedBy dec) :
    WHard 1 encPermPair PermPair.patternLen {p | dec p = true} :=
  GapSPPM_wHard hε0 hε1 {p | dec p = true}
    (fun x hx => hsolve.1 x hx)
    (Set.disjoint_left.mpr fun x hx htrue => by
      have hfalse := hsolve.2 x hx
      rw [Set.mem_ofPred_eq] at htrue
      simp [htrue] at hfalse)

private theorem isLittleOOverLog_scale_sub_one {g : ℕ → ℝ} (hg : IsLittleOOverLog g)
    {M : ℕ} (hM : 2 ≤ M) :
    IsLittleOOverLog (fun k => (M : ℝ) * max (g (M * k - 1)) 0) := by
  intro c hc
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  obtain ⟨k₀, hk₀⟩ := hg (c / ((M : ℝ) * (M : ℝ))) (by positivity)
  refine ⟨max k₀ 2, fun k hk hk2 => ?_⟩
  have hk_ge : k₀ ≤ k := (le_max_left _ _).trans hk
  have hMk_ge_k : k ≤ M * k - 1 := by
    have : 2 * k ≤ M * k := Nat.mul_le_mul_right k hM
    omega
  have hMk_ge_k0 : k₀ ≤ M * k - 1 := hk_ge.trans hMk_ge_k
  have hMk_ge_2 : 2 ≤ M * k - 1 := hk2.trans hMk_ge_k
  have hlog_k_pos : 0 < Real.log (k : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  have hlog_le : Real.log (k : ℝ) ≤ Real.log ((M * k - 1 : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast (show 0 < k by omega)) (by exact_mod_cast hMk_ge_k)
  have hlog_Mk_pos : 0 < Real.log ((M * k - 1 : ℕ) : ℝ) := hlog_k_pos.trans_le hlog_le
  have hnum_le : ((M * k - 1 : ℕ) : ℝ) ≤ (M : ℝ) * (k : ℝ) := by
    exact_mod_cast (Nat.sub_le (M * k) 1)
  have hdiv_le : ((M * k - 1 : ℕ) : ℝ) / Real.log ((M * k - 1 : ℕ) : ℝ) ≤
      (M : ℝ) * ((k : ℝ) / Real.log (k : ℝ)) := by
    rw [mul_div_assoc', div_le_div_iff₀ hlog_Mk_pos hlog_k_pos]
    calc ((M * k - 1 : ℕ) : ℝ) * Real.log (k : ℝ)
        ≤ ((M : ℝ) * (k : ℝ)) * Real.log (k : ℝ) :=
          mul_le_mul_of_nonneg_right hnum_le hlog_k_pos.le
      _ ≤ ((M : ℝ) * (k : ℝ)) * Real.log ((M * k - 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
  have hg_le : g (M * k - 1) ≤ (c / (M : ℝ)) * ((k : ℝ) / Real.log (k : ℝ)) := by
    have h1 := hk₀ (M * k - 1) hMk_ge_k0 hMk_ge_2
    have h2 : (c / ((M : ℝ) * (M : ℝ))) * (((M * k - 1 : ℕ) : ℝ) /
        Real.log ((M * k - 1 : ℕ) : ℝ)) ≤
        (c / ((M : ℝ) * (M : ℝ))) * ((M : ℝ) * ((k : ℝ) / Real.log (k : ℝ))) :=
      mul_le_mul_of_nonneg_left hdiv_le (by positivity)
    have h3 : (c / ((M : ℝ) * (M : ℝ))) * ((M : ℝ) * ((k : ℝ) / Real.log (k : ℝ))) =
        (c / (M : ℝ)) * ((k : ℝ) / Real.log (k : ℝ)) := by
      field_simp
    linarith
  have hmax_le : max (g (M * k - 1)) 0 ≤ (c / (M : ℝ)) * ((k : ℝ) / Real.log (k : ℝ)) :=
    max_le hg_le (by positivity)
  calc (M : ℝ) * max (g (M * k - 1)) 0
      ≤ (M : ℝ) * ((c / (M : ℝ)) * ((k : ℝ) / Real.log (k : ℝ))) :=
        mul_le_mul_of_nonneg_left hmax_le hM_pos.le
    _ = c * ((k : ℝ) / Real.log (k : ℝ)) := by field_simp

private theorem nat_pow_add_two_le_add_two_pow (n m : ℕ) (hm : 1 ≤ m) :
    n ^ m + 2 ≤ (n + 2) ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      have ih' := ih (by omega)
      rw [pow_succ n (m + 1), pow_succ (n + 2) (m + 1)]
      have h1 : n ^ (m + 1) * n ≤ (n ^ (m + 1) + 2) * n := by nlinarith
      have h2 : (n ^ (m + 1) + 2) * n ≤ (n + 2) ^ (m + 1) * n := Nat.mul_le_mul_right n ih'
      have h3 : 1 ≤ (n + 2) ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
      nlinarith

/-- **Theorem 4.1 (`thm:gap-hard`, part 2, transfer)**: any `O(f(k) * (n + 2)^(g(k)))`-time
decider solving `GapSPPM ε hε1` with `g(k) = o(k / log k)` decides `ThreeSAT` in subexponential
time (`main.tex` lines 470–562). -/
theorem DecidableInSubexpTime.threeSAT_of_GapSPPM_subexp
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {f g : ℕ → ℝ} (hg : IsLittleOOverLog g)
    {dec : PermPair → Bool}
    (hsolve : (GapSPPM ε hε1).SolvedBy dec)
    (hdec_time : ComputableInTimeO dec encPermPair encBool
      (fun p => f p.patternLen * ((p.textLen + 2 : ℕ) : ℝ) ^ (g p.patternLen))) :
    DecidableInSubexpTime ThreeSAT encCNF CNF.numVars := by
  obtain ⟨t_dec, c_dec, hdecO, ht_dec⟩ := hdec_time.exists_computableInO
  obtain ⟨F_red, D_red, hredO⟩ := exists_computableInO_gapReduction ε hε0 hε1
  have hcompO := hdecO.comp hredO
  let dec' : PermPair → Bool := dec ∘ gapReduction ε hε0 hε1
  have hdec'_iff : ∀ p : PermPair, p ∈ LPPM ↔ dec' p = true := by
    intro p
    constructor
    · intro hp
      exact hsolve.1 (gapReduction ε hε0 hε1 p) (gapReduction_yes hε0 hε1 hp)
    · intro htrue
      by_contra hp
      have hfalse := hsolve.2 (gapReduction ε hε0 hε1 p) (gapReduction_no hε0 hε1 hp)
      dsimp only [dec', Function.comp_apply] at htrue
      simp [htrue] at hfalse
  let α := gapAlpha ε
  let M := α + 1
  have hα : 5 ≤ α := gapAlpha_ge_five hε0 hε1
  let f_small : ℝ := max (max (f 0) (f 1)) (max (f 2) 1)
  let g_small : ℝ := max (max (g 0) (g 1)) (max (g 2) 0)
  let f' : ℕ → ℝ := fun k =>
    (F_red k : ℝ) + (c_dec : ℝ) + (c_dec : ℝ) * f_small * (4 : ℝ) ^ g_small +
      (c_dec : ℝ) * max (f (M * k - 1)) 0
  let g' : ℕ → ℝ := fun k => (M : ℝ) * max (g (M * k - 1)) 0
  have hg' : IsLittleOOverLog g' := isLittleOOverLog_scale_sub_one hg (M := M) (by dsimp [M]; omega)
  have hcomp_time : ComputableInTimeO dec' encPermPair encBool
      (fun p => f' p.patternLen * ((((encPermPair p).length + 1 : ℕ) : ℝ) ^ D_red +
        ((p.textLen + 2 : ℕ) : ℝ) ^ (g' p.patternLen))) := by
    refine ComputableInTimeO.of_computableInO hcompO ?_
    intro p
    set L : ℕ := (encPermPair p).length
    set q : PermPair := gapReduction ε hε0 hε1 p
    have hL1 : (1 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ L + 1 by omega)
    have hLD_ge1 : (1 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) ^ D_red := one_le_pow₀ hL1
    have hnp_nn : (0 : ℝ) ≤ ((p.textLen + 2 : ℕ) : ℝ) ^ (g' p.patternLen) := by positivity
    have hfs_nn : (0 : ℝ) ≤ f_small :=
      le_trans (by norm_num) ((le_max_right _ _).trans (le_max_right _ _))
    have hTred : ((F_red p.patternLen * (L + 1) ^ D_red : ℕ) : ℝ) =
        (F_red p.patternLen : ℝ) * ((L + 1 : ℕ) : ℝ) ^ D_red := by push_cast; rfl
    have ht_q : (t_dec q : ℝ) ≤
        ((c_dec : ℝ) + (c_dec : ℝ) * f_small * (4 : ℝ) ^ g_small) * ((L + 1 : ℕ) : ℝ) ^ D_red +
        ((c_dec : ℝ) * max (f (M * p.patternLen - 1)) 0) *
          ((p.textLen + 2 : ℕ) : ℝ) ^ (g' p.patternLen) := by
      have h1 := ht_dec q
      have hcdec_le : (c_dec : ℝ) ≤ (c_dec : ℝ) * ((L + 1 : ℕ) : ℝ) ^ D_red :=
        le_mul_of_one_le_right (Nat.cast_nonneg c_dec) hLD_ge1
      by_cases hsmall : p.pattern.len = 0 ∨ p.text.len < gapThreshold ε p.pattern.len
      · have hs := gapReduction_small_sizes hε0 hε1 hsmall
        have hqk : q.patternLen ≤ 2 := hs.1
        have hqn : q.textLen = 2 := hs.2
        have hfq : f q.patternLen ≤ f_small := by
          interval_cases q.patternLen
          · exact (le_max_left _ _).trans (le_max_left _ _)
          · exact (le_max_right _ _).trans (le_max_left _ _)
          · exact (le_max_left _ _).trans (le_max_right _ _)
        have hgq : g q.patternLen ≤ g_small := by
          interval_cases q.patternLen
          · exact (le_max_left _ _).trans (le_max_left _ _)
          · exact (le_max_right _ _).trans (le_max_left _ _)
          · exact (le_max_left _ _).trans (le_max_right _ _)
        have hpow_q : ((q.textLen + 2 : ℕ) : ℝ) ^ (g q.patternLen) ≤ (4 : ℝ) ^ g_small := by
          rw [hqn]
          have h4 : ((2 + 2 : ℕ) : ℝ) = (4 : ℝ) := by norm_num
          rw [h4]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hgq
        have hprod : f q.patternLen * ((q.textLen + 2 : ℕ) : ℝ) ^ (g q.patternLen) ≤
            f_small * (4 : ℝ) ^ g_small :=
          (mul_le_mul_of_nonneg_right hfq (by positivity)).trans
            (mul_le_mul_of_nonneg_left hpow_q hfs_nn)
        have hprod' : (c_dec : ℝ) *
            (f q.patternLen * ((q.textLen + 2 : ℕ) : ℝ) ^ (g q.patternLen)) ≤
            ((c_dec : ℝ) * f_small * (4 : ℝ) ^ g_small) * ((L + 1 : ℕ) : ℝ) ^ D_red := by
          have ha := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg c_dec)
          have hb := le_mul_of_one_le_right
            (by positivity : (0 : ℝ) ≤ (c_dec : ℝ) * f_small * (4 : ℝ) ^ g_small) hLD_ge1
          linarith
        have hterm2 : (0 : ℝ) ≤ ((c_dec : ℝ) * max (f (M * p.patternLen - 1)) 0) *
            ((p.textLen + 2 : ℕ) : ℝ) ^ (g' p.patternLen) := by
          have : (0 : ℝ) ≤ max (f (M * p.patternLen - 1)) 0 := le_max_right _ _
          positivity
        linarith
      · have hqk : q.patternLen = M * p.patternLen - 1 :=
          gapReduction_large_patternLen_eq hε0 hε1 hsmall
        have hqn_le : q.textLen ≤ p.textLen ^ M := (gap_ineq_k_and_n hε0 hε1 hsmall).2.2.1
        have hqn2 : q.textLen + 2 ≤ (p.textLen + 2) ^ M :=
          (Nat.add_le_add_right hqn_le 2).trans
            (nat_pow_add_two_le_add_two_pow p.textLen M (by dsimp [M]; omega))
        have hpow_q : ((q.textLen + 2 : ℕ) : ℝ) ^ (g q.patternLen) ≤
            ((p.textLen + 2 : ℕ) : ℝ) ^ (g' p.patternLen) := by
          rw [hqk]
          have ha : ((q.textLen + 2 : ℕ) : ℝ) ^ (g (M * p.patternLen - 1)) ≤
              ((q.textLen + 2 : ℕ) : ℝ) ^ (max (g (M * p.patternLen - 1)) 0) :=
            Real.rpow_le_rpow_of_exponent_le
              (by exact_mod_cast (show 1 ≤ q.textLen + 2 by omega)) (le_max_left _ _)
          have hb : ((q.textLen + 2 : ℕ) : ℝ) ^ (max (g (M * p.patternLen - 1)) 0) ≤
              (((p.textLen + 2) ^ M : ℕ) : ℝ) ^ (max (g (M * p.patternLen - 1)) 0) :=
            Real.rpow_le_rpow (by positivity) (by exact_mod_cast hqn2) (le_max_right _ _)
          have hc : (((p.textLen + 2) ^ M : ℕ) : ℝ) ^ (max (g (M * p.patternLen - 1)) 0) =
              ((p.textLen + 2 : ℕ) : ℝ) ^ (g' p.patternLen) := by
            rw [Nat.cast_pow, ← Real.rpow_natCast ((p.textLen + 2 : ℕ) : ℝ) M,
              ← Real.rpow_mul (by positivity)]
          exact (ha.trans hb).trans_eq hc
        have hprod : f q.patternLen * ((q.textLen + 2 : ℕ) : ℝ) ^ (g q.patternLen) ≤
            max (f (M * p.patternLen - 1)) 0 * ((p.textLen + 2 : ℕ) : ℝ) ^ (g' p.patternLen) := by
          rw [hqk] at hpow_q ⊢
          exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
            (mul_le_mul_of_nonneg_left hpow_q (le_max_right _ _))
        have hmul := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg c_dec)
        have hterm1 : (0 : ℝ) ≤ ((c_dec : ℝ) * f_small * (4 : ℝ) ^ g_small) *
            ((L + 1 : ℕ) : ℝ) ^ D_red := by positivity
        linarith
    have hcast : ((F_red p.patternLen * (L + 1) ^ D_red + t_dec q : ℕ) : ℝ) =
        (F_red p.patternLen : ℝ) * ((L + 1 : ℕ) : ℝ) ^ D_red + (t_dec q : ℝ) := by
      rw [Nat.cast_add, hTred]
    rw [hcast]
    have hA_nn : (0 : ℝ) ≤ (F_red p.patternLen : ℝ) + (c_dec : ℝ) +
        (c_dec : ℝ) * f_small * (4 : ℝ) ^ g_small := by positivity
    have hB_nn : (0 : ℝ) ≤ (c_dec : ℝ) * max (f (M * p.patternLen - 1)) 0 := by
      have : (0 : ℝ) ≤ max (f (M * p.patternLen - 1)) 0 := le_max_right _ _
      positivity
    have hc1 : (0 : ℝ) ≤ ((F_red p.patternLen : ℝ) + (c_dec : ℝ) +
        (c_dec : ℝ) * f_small * (4 : ℝ) ^ g_small) *
        ((p.textLen + 2 : ℕ) : ℝ) ^ (g' p.patternLen) := mul_nonneg hA_nn hnp_nn
    have hc2 : (0 : ℝ) ≤ ((c_dec : ℝ) * max (f (M * p.patternLen - 1)) 0) *
        ((L + 1 : ℕ) : ℝ) ^ D_red := mul_nonneg hB_nn (by positivity)
    dsimp only [f']
    linarith
  exact DecidableInSubexpTime.threeSAT_of_LPPM_fptSubexp hg' D_red hdec'_iff hcomp_time

/-- **Theorem 4.1 (`thm:gap-hard`, part 2)** (`main.tex` line 470): assuming `ETH`, for arbitrary
`0 < ε < 1/2`, no algorithm solves `(n^(εk), n^((1-ε)k))-GAP #PPM` in time
`O(f(k) * (n + 2)^(g(k)))` for any `f` and any `g(k) = o(k / log k)`. -/
theorem ETH.not_solvedInTimeO_GapSPPM (hETH : ETH)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {f g : ℕ → ℝ} (hg : IsLittleOOverLog g) :
    ¬∃ dec : PermPair → Bool, (GapSPPM ε hε1).SolvedBy dec ∧
      ComputableInTimeO dec encPermPair encBool
        (fun p => f p.patternLen * ((p.textLen + 2 : ℕ) : ℝ) ^ (g p.patternLen)) := by
  rintro ⟨dec, hsolve, htime⟩
  exact ETH_iff_not_decidableInSubexpTime.mp hETH
    (DecidableInSubexpTime.threeSAT_of_GapSPPM_subexp hε0 hε1 hg hsolve htime)

/-! ### Multiplicative approximation definitions and Theorem 1.1 (`thm:inapprox`) -/

/-- A `ℚ`-valued algorithm `alg` achieves `err`-multiplicative error for `#PPM` (`main.tex` lines
189 and 220): for all non-degenerate instances (`n ≥ 2`, `k ≥ 1`),
`#π(τ) / err(π, τ) ≤ alg(π, τ) ≤ err(π, τ) * #π(τ)`. -/
@[expose] def IsMultApprox (alg : PermPair → ℚ) (err : PermPair → ℝ) : Prop :=
  ∀ p : PermPair, 2 ≤ p.text.len → 1 ≤ p.pattern.len →
    (patternCountPair p : ℝ) / err p ≤ (alg p : ℝ) ∧
    (alg p : ℝ) ≤ err p * (patternCountPair p : ℝ)

/-- An `ℕ`-valued algorithm `alg` achieves `err`-multiplicative error for `#PPM`. -/
@[expose] def IsMultApproxNat (alg : PermPair → ℕ) (err : PermPair → ℝ) : Prop :=
  ∀ p : PermPair, 2 ≤ p.text.len → 1 ≤ p.pattern.len →
    (patternCountPair p : ℝ) / err p ≤ (alg p : ℝ) ∧
    (alg p : ℝ) ≤ err p * (patternCountPair p : ℝ)

/-- One-sided upper multiplicative approximation (`#π(τ) ≤ alg(π, τ) ≤ err(π, τ) * #π(τ)`,
`main.tex` line 582). -/
@[expose] def IsOneSidedUpperApprox (alg : PermPair → ℚ) (err : PermPair → ℝ) : Prop :=
  ∀ p : PermPair, 2 ≤ p.text.len → 1 ≤ p.pattern.len →
    (patternCountPair p : ℝ) ≤ (alg p : ℝ) ∧
    (alg p : ℝ) ≤ err p * (patternCountPair p : ℝ)

/-- One-sided lower multiplicative approximation (`#π(τ) / err(π, τ) ≤ alg(π, τ) ≤ #π(τ)`,
`main.tex` line 582). -/
@[expose] def IsOneSidedLowerApprox (alg : PermPair → ℚ) (err : PermPair → ℝ) : Prop :=
  ∀ p : PermPair, 2 ≤ p.text.len → 1 ≤ p.pattern.len →
    (patternCountPair p : ℝ) / err p ≤ (alg p : ℝ) ∧
    (alg p : ℝ) ≤ (patternCountPair p : ℝ)

/-- Exact rational comparison against `n ^ ((a / b) * k)`: tests `q > 0 ∧ n ^ (a * k) < q ^ b`. -/
@[expose] def ratPowThresholdCmp (a b : ℕ) (p : PermPair) (q : ℚ) : Bool :=
  decide ((0 : ℚ) < q) && decide (((p.text.len ^ (a * p.pattern.len) : ℕ) : ℚ) < q ^ b)

private theorem computableInPolyTime_rat_pow_const (b : ℕ) :
    ComputableInPolyTime (fun q : ℚ => q ^ b) encRat encRat := by
  induction b with
  | zero => exact (ComputableInPolyTime.const (encOut := encRat) (1 : ℚ)).of_enc_eq fun _ => by simp
  | succ b ih =>
    exact (ComputableInPolyTime.rat_mul.comp (ih.prod ComputableInPolyTime.id')).of_enc_eq
      fun q => by simp [pow_succ]

private theorem computableInPolyTime_ratPowThresholdCmp (a b : ℕ) :
    ComputableInPolyTime (fun pq : PermPair × ℚ => ratPowThresholdCmp a b pq.1 pq.2)
      (encPair encPermPair encRat) encBool := by
  let encQ := encPair encPermPair encRat
  have hp := ComputableInPolyTime.fst encPermPair encRat
  have hq := ComputableInPolyTime.snd encPermPair encRat
  have hq_pos : ComputableInPolyTime (fun pq : PermPair × ℚ => decide ((0 : ℚ) < pq.2))
      encQ encBool :=
    ComputableInPolyTime.rat_lt.comp ((ComputableInPolyTime.const (0 : ℚ)).prod hq)
  have hn_b : ComputableInPolyTime (fun pq : PermPair × ℚ => pq.1.text.len) encQ encNat :=
    (computableInPolyTime_finPerm_len.comp computableInPolyTime_permPair_text).comp hp
  have hk_u : ComputableInPolyTime (fun pq : PermPair × ℚ => pq.1.pattern.len) encQ encUnary :=
    (computableInPolyTime_finPerm_len_unary.comp computableInPolyTime_permPair_pattern).comp hp
  have hak_u : ComputableInPolyTime (fun pq : PermPair × ℚ => a * pq.1.pattern.len) encQ encUnary :=
    ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const a).prod hk_u)
  have hpow_n : ComputableInPolyTime
      (fun pq : PermPair × ℚ => pq.1.text.len ^ (a * pq.1.pattern.len)) encQ encNat :=
    ComputableInPolyTime.binary_pow' hn_b hak_u
  have hlhs : ComputableInPolyTime
      (fun pq : PermPair × ℚ => ((pq.1.text.len ^ (a * pq.1.pattern.len) : ℕ) : ℚ)) encQ encRat :=
    ComputableInPolyTime.rat_natCast.comp hpow_n
  have hrhs : ComputableInPolyTime (fun pq : PermPair × ℚ => pq.2 ^ b) encQ encRat :=
    (computableInPolyTime_rat_pow_const b).comp hq
  have hlt := ComputableInPolyTime.rat_lt.comp (hlhs.prod hrhs)
  exact (ComputableInPolyTime.bool_and' hq_pos hlt).of_enc_eq fun _ => rfl

private theorem ratPowThresholdCmp_eq_true_iff {a b : ℕ} (hb : 0 < b) {p : PermPair}
    (hn : 1 ≤ p.text.len) (q : ℚ) :
    ratPowThresholdCmp a b p q = true ↔
      (p.text.len : ℝ) ^ (((a : ℝ) / (b : ℝ)) * (p.pattern.len : ℝ)) < (q : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hn_pos : (0 : ℝ) < (p.text.len : ℝ) := by exact_mod_cast hn
  simp only [ratPowThresholdCmp, Bool.and_eq_true, decide_eq_true_eq]
  have hrpow : ((p.text.len : ℝ) ^ (((a : ℝ) / (b : ℝ)) * (p.pattern.len : ℝ))) ^ b =
      ((p.text.len ^ (a * p.pattern.len) : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast _ b, ← Real.rpow_mul hn_pos.le]
    have hexp : ((a : ℝ) / (b : ℝ)) * (p.pattern.len : ℝ) * (b : ℝ) =
        ((a * p.pattern.len : ℕ) : ℝ) := by push_cast; field_simp
    rw [hexp, Real.rpow_natCast, Nat.cast_pow]
  constructor
  · rintro ⟨hq0, hlt⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
    have hlt_r : ((p.text.len ^ (a * p.pattern.len) : ℕ) : ℝ) < (q : ℝ) ^ b := by
      exact_mod_cast hlt
    rw [← hrpow] at hlt_r
    by_contra hle
    have h1 : (q : ℝ) ≤ (p.text.len : ℝ) ^ (((a : ℝ) / (b : ℝ)) * (p.pattern.len : ℝ)) :=
      not_lt.mp hle
    have h2 : (q : ℝ) ^ b ≤
        ((p.text.len : ℝ) ^ (((a : ℝ) / (b : ℝ)) * (p.pattern.len : ℝ))) ^ b :=
      pow_le_pow_left₀ hq_pos.le h1 b
    linarith
  · intro hlt
    have hbase_pos : (0 : ℝ) < (p.text.len : ℝ) ^ (((a : ℝ) / (b : ℝ)) * (p.pattern.len : ℝ)) :=
      by positivity
    have hq_pos : (0 : ℝ) < (q : ℝ) := hbase_pos.trans hlt
    refine ⟨by exact_mod_cast hq_pos, ?_⟩
    have hpow_lt : ((p.text.len : ℝ) ^ (((a : ℝ) / (b : ℝ)) * (p.pattern.len : ℝ))) ^ b <
        (q : ℝ) ^ b := pow_lt_pow_left₀ hlt hbase_pos.le hb.ne'
    rw [hrpow] at hpow_lt
    exact_mod_cast hpow_lt

/-- Composing a `ℚ`-valued algorithm `alg` running in `O(f(k) * (n + 2)^(g(k)))` time with a
polynomial-time postprocessor `cmp : PermPair × ℚ → Bool` yields a Boolean decider running in
`O(f'(k) * (n + 2)^(g'(k)))` time with `IsLittleOOverLog g'`. -/
private theorem computableInTimeO_postprocess_rat {alg : PermPair → ℚ} {cmp : PermPair × ℚ → Bool}
    {f g : ℕ → ℝ} (hg : IsLittleOOverLog g)
    (halg : ComputableInTimeO alg encPermPair encRat
      (fun p => f p.patternLen * ((p.textLen + 2 : ℕ) : ℝ) ^ (g p.patternLen)))
    (hcmp : ComputableInPolyTime cmp (encPair encPermPair encRat) encBool) :
    ∃ (f' g' : ℕ → ℝ), IsLittleOOverLog g' ∧
      ComputableInTimeO (fun p => cmp (p, alg p)) encPermPair encBool
        (fun p => f' p.patternLen * ((p.textLen + 2 : ℕ) : ℝ) ^ (g' p.patternLen)) := by
  obtain ⟨t_a, c_a, halgO, ht_a⟩ := halg.exists_computableInO
  obtain ⟨c_l, hlen_a⟩ := halgO.length_le_time
  obtain ⟨T_c, S_c, hT_c, hS_c, hcmpO⟩ := hcmp.exists_computableInO
  obtain ⟨c_c, d_c, hTc_le⟩ := hT_c.exists_le
  have hidO := ComputableInPolyTime.id' (encIn := encPermPair)
  obtain ⟨T_id, S_id, hT_id, hS_id, hidO'⟩ := hidO.exists_computableInO
  obtain ⟨c_id, d_id, hTid_le⟩ := hT_id.exists_le
  have hpairO := hidO'.prod halgO
  have hcompO := hcmpO.comp hpairO
  let D : ℕ := max 1 (max d_c d_id)
  let F_base : ℕ → ℝ := fun k =>
    12 * ((k + 1 : ℕ) : ℝ) ^ 2 + ((c_l : ℝ) + 1) * (2 * (c_a : ℝ) + 2) * max (f k) 1 + 4
  let g' : ℕ → ℝ := fun k => (D : ℝ) * max (g k) 0 + (2 * D : ℝ)
  let f' : ℕ → ℝ := fun k =>
    (c_id : ℝ) * (6 * ((k + 1 : ℕ) : ℝ) ^ 2) ^ d_id +
      (2 * (c_a : ℝ) + 2) * max (f k) 1 +
      (c_c : ℝ) * (F_base k) ^ d_c
  have hg' : IsLittleOOverLog g' := by
    have h := hg.linear_rescale (A := (D : ℝ)) (B := (2 * D : ℝ)) (by positivity) 1 0 (by omega)
    simpa only [one_mul, add_zero, g'] using h
  refine ⟨f', g', hg', ComputableInTimeO.of_computableInO hcompO ?_⟩
  intro p
  set k := p.patternLen
  set n := p.textLen
  set L := (encPermPair p).length
  have hn2_ge1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 2 by omega)
  have hpow_n_ge1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ (max (g k) 0) :=
    Real.one_le_rpow hn2_ge1 (le_max_right _ _)
  have hfk_ge1 : (1 : ℝ) ≤ max (f k) 1 := le_max_right _ _
  have hL_bound : ((L + 1 : ℕ) : ℝ) ≤ 6 * ((k + 1 : ℕ) : ℝ) ^ 2 * ((n + 2 : ℕ) : ℝ) ^ 2 := by
    have h1 := p.encPermPair_length_le
    have h2 : (n + 1) ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h3 : L + 1 ≤ 6 * (k + 1) ^ 2 * (n + 2) ^ 2 :=
      h1.trans (Nat.mul_le_mul_left _ h2)
    exact_mod_cast h3
  have hta_bound : (t_a p : ℝ) + 1 ≤ (2 * (c_a : ℝ) + 2) * max (f k) 1 *
      ((n + 2 : ℕ) : ℝ) ^ (max (g k) 0) := by
    have h1 := ht_a p
    have hpow : ((n + 2 : ℕ) : ℝ) ^ (g k) ≤ ((n + 2 : ℕ) : ℝ) ^ (max (g k) 0) :=
      Real.rpow_le_rpow_of_exponent_le hn2_ge1 (le_max_left _ _)
    have hprod : f k * ((n + 2 : ℕ) : ℝ) ^ (g k) ≤
        max (f k) 1 * ((n + 2 : ℕ) : ℝ) ^ (max (g k) 0) :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
        (mul_le_mul_of_nonneg_left hpow (by linarith))
    have hmul := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg c_a)
    have hc1 : (c_a : ℝ) + 1 ≤ ((c_a : ℝ) + 2) * max (f k) 1 *
        ((n + 2 : ℕ) : ℝ) ^ (max (g k) 0) := by
      have hge : (1 : ℝ) ≤ max (f k) 1 * ((n + 2 : ℕ) : ℝ) ^ (max (g k) 0) :=
        one_le_mul_of_one_le_of_one_le hfk_ge1 hpow_n_ge1
      nlinarith
    linarith
  have hpair_len : (((encPair encPermPair encRat (p, alg p)).length + 1 : ℕ) : ℝ) ≤
      F_base k * ((n + 2 : ℕ) : ℝ) ^ (max (g k) 0 + 2) := by
    have hlen_pair : (encPair encPermPair encRat (p, alg p)).length =
        2 * L + 1 + (encRat (alg p)).length := length_encPair (p, alg p)
    have hlen_q : ((encRat (alg p)).length : ℝ) ≤ (c_l : ℝ) * ((t_a p : ℝ) + 1) := by
      exact_mod_cast hlen_a p
    have hsq_ge1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ 2 := one_le_pow₀ hn2_ge1
    have hrpow_add : ((n + 2 : ℕ) : ℝ) ^ (max (g k) 0 + 2) =
        ((n + 2 : ℕ) : ℝ) ^ (max (g k) 0) * ((n + 2 : ℕ) : ℝ) ^ 2 := by
      rw [Real.rpow_add (by linarith), Real.rpow_two]
    have h2L : (2 * (L : ℝ) + 2) ≤
        (12 * ((k + 1 : ℕ) : ℝ) ^ 2) * ((n + 2 : ℕ) : ℝ) ^ (max (g k) 0 + 2) := by
      rw [hrpow_add]
      have h2L1 : 2 * (L : ℝ) + 2 = 2 * ((L + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [h2L1]
      have ha : 2 * ((L + 1 : ℕ) : ℝ) ≤
          (12 * ((k + 1 : ℕ) : ℝ) ^ 2) * ((n + 2 : ℕ) : ℝ) ^ 2 := by linarith
      have hb : (12 * ((k + 1 : ℕ) : ℝ) ^ 2) * ((n + 2 : ℕ) : ℝ) ^ 2 ≤
          (12 * ((k + 1 : ℕ) : ℝ) ^ 2) *
            (((n + 2 : ℕ) : ℝ) ^ (max (g k) 0) * ((n + 2 : ℕ) : ℝ) ^ 2) := by
        have hmul1 := mul_le_mul_of_nonneg_right hpow_n_ge1
          (by positivity : (0 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ 2)
        have hmul2 := mul_le_mul_of_nonneg_left hmul1
          (by positivity : (0 : ℝ) ≤ 12 * ((k + 1 : ℕ) : ℝ) ^ 2)
        linarith
      linarith
    have hq_bd : ((encRat (alg p)).length : ℝ) ≤
        (((c_l : ℝ) + 1) * (2 * (c_a : ℝ) + 2) * max (f k) 1) *
          ((n + 2 : ℕ) : ℝ) ^ (max (g k) 0 + 2) := by
      rw [hrpow_add]
      have h1 : (c_l : ℝ) * ((t_a p : ℝ) + 1) ≤
          ((c_l : ℝ) + 1) * ((2 * (c_a : ℝ) + 2) * max (f k) 1 *
            ((n + 2 : ℕ) : ℝ) ^ (max (g k) 0)) := by
        have ha := mul_le_mul_of_nonneg_left hta_bound (Nat.cast_nonneg c_l)
        have hb : (c_l : ℝ) ≤ (c_l : ℝ) + 1 := by linarith
        exact ha.trans (mul_le_mul_of_nonneg_right hb (by positivity))
      have h2 := le_mul_of_one_le_right
        (by positivity : (0 : ℝ) ≤ (((c_l : ℝ) + 1) * (2 * (c_a : ℝ) + 2) * max (f k) 1) *
          ((n + 2 : ℕ) : ℝ) ^ (max (g k) 0)) hsq_ge1
      linarith
    have h4_bd : (4 : ℝ) ≤ 4 * ((n + 2 : ℕ) : ℝ) ^ (max (g k) 0 + 2) := by
      rw [hrpow_add]
      exact le_mul_of_one_le_right (by norm_num) (one_le_mul_of_one_le_of_one_le hpow_n_ge1 hsq_ge1)
    rw [hlen_pair]
    have hcast_p : ((2 * L + 1 + (encRat (alg p)).length + 1 : ℕ) : ℝ) =
        (2 * (L : ℝ) + 2) + ((encRat (alg p)).length : ℝ) := by push_cast; ring
    rw [hcast_p]
    dsimp only [F_base]
    linarith
  have hTid_bd : (T_id p : ℝ) ≤
      ((c_id : ℝ) * (6 * ((k + 1 : ℕ) : ℝ) ^ 2) ^ d_id) * ((n + 2 : ℕ) : ℝ) ^ (g' k) := by
    have h1 : (T_id p : ℝ) ≤ (c_id : ℝ) * ((L + 1 : ℕ) : ℝ) ^ d_id := by
      exact_mod_cast hTid_le p
    have h2 : ((L + 1 : ℕ) : ℝ) ^ d_id ≤
        (6 * ((k + 1 : ℕ) : ℝ) ^ 2) ^ d_id * ((n + 2 : ℕ) : ℝ) ^ (2 * d_id) := by
      calc ((L + 1 : ℕ) : ℝ) ^ d_id
          ≤ (6 * ((k + 1 : ℕ) : ℝ) ^ 2 * ((n + 2 : ℕ) : ℝ) ^ 2) ^ d_id :=
            pow_le_pow_left₀ (by positivity) hL_bound d_id
        _ = (6 * ((k + 1 : ℕ) : ℝ) ^ 2) ^ d_id * ((n + 2 : ℕ) : ℝ) ^ (2 * d_id) := by
            rw [mul_pow, ← pow_mul]
    have h3 : ((n + 2 : ℕ) : ℝ) ^ (2 * d_id) ≤ ((n + 2 : ℕ) : ℝ) ^ (g' k) := by
      rw [← Real.rpow_natCast ((n + 2 : ℕ) : ℝ) (2 * d_id)]
      refine Real.rpow_le_rpow_of_exponent_le hn2_ge1 ?_
      have hd : (d_id : ℝ) ≤ (D : ℝ) := by
        exact_mod_cast (le_max_right d_c d_id).trans (le_max_right 1 _)
      have hm : (0 : ℝ) ≤ (D : ℝ) * max (g k) 0 := mul_nonneg (Nat.cast_nonneg D) (le_max_right _ _)
      push_cast; dsimp only [g']; linarith
    calc (T_id p : ℝ)
        ≤ (c_id : ℝ) * ((L + 1 : ℕ) : ℝ) ^ d_id := h1
      _ ≤ (c_id : ℝ) * ((6 * ((k + 1 : ℕ) : ℝ) ^ 2) ^ d_id * ((n + 2 : ℕ) : ℝ) ^ (2 * d_id)) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg c_id)
      _ ≤ (c_id : ℝ) * ((6 * ((k + 1 : ℕ) : ℝ) ^ 2) ^ d_id * ((n + 2 : ℕ) : ℝ) ^ (g' k)) := by
          gcongr
      _ = ((c_id : ℝ) * (6 * ((k + 1 : ℕ) : ℝ) ^ 2) ^ d_id) * ((n + 2 : ℕ) : ℝ) ^ (g' k) := by
          ring
  have hta_bd2 : (t_a p : ℝ) ≤
      ((2 * (c_a : ℝ) + 2) * max (f k) 1) * ((n + 2 : ℕ) : ℝ) ^ (g' k) := by
    have hexp : max (g k) 0 ≤ g' k := by
      have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast le_max_left 1 (max d_c d_id)
      have hgnn : (0 : ℝ) ≤ max (g k) 0 := le_max_right _ _
      dsimp only [g']
      nlinarith
    have hpow : ((n + 2 : ℕ) : ℝ) ^ (max (g k) 0) ≤ ((n + 2 : ℕ) : ℝ) ^ (g' k) :=
      Real.rpow_le_rpow_of_exponent_le hn2_ge1 hexp
    have h1 : (t_a p : ℝ) ≤ (2 * (c_a : ℝ) + 2) * max (f k) 1 *
        ((n + 2 : ℕ) : ℝ) ^ (max (g k) 0) := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  have hTc_bd : (T_c (p, alg p) : ℝ) ≤
      ((c_c : ℝ) * (F_base k) ^ d_c) * ((n + 2 : ℕ) : ℝ) ^ (g' k) := by
    have h1 : (T_c (p, alg p) : ℝ) ≤
        (c_c : ℝ) * (((encPair encPermPair encRat (p, alg p)).length + 1 : ℕ) : ℝ) ^ d_c := by
      exact_mod_cast hTc_le (p, alg p)
    have h2 : (((encPair encPermPair encRat (p, alg p)).length + 1 : ℕ) : ℝ) ^ d_c ≤
        (F_base k) ^ d_c * ((n + 2 : ℕ) : ℝ) ^ ((d_c : ℝ) * (max (g k) 0 + 2)) := by
      calc (((encPair encPermPair encRat (p, alg p)).length + 1 : ℕ) : ℝ) ^ d_c
          ≤ (F_base k * ((n + 2 : ℕ) : ℝ) ^ (max (g k) 0 + 2)) ^ d_c :=
            pow_le_pow_left₀ (by positivity) hpair_len d_c
        _ = (F_base k) ^ d_c * (((n + 2 : ℕ) : ℝ) ^ (max (g k) 0 + 2)) ^ d_c := mul_pow _ _ _
        _ = (F_base k) ^ d_c * ((n + 2 : ℕ) : ℝ) ^ ((d_c : ℝ) * (max (g k) 0 + 2)) := by
            rw [← Real.rpow_natCast (((n + 2 : ℕ) : ℝ) ^ (max (g k) 0 + 2)) d_c,
              ← Real.rpow_mul (by linarith), mul_comm _ (d_c : ℝ)]
    have h3 : ((n + 2 : ℕ) : ℝ) ^ ((d_c : ℝ) * (max (g k) 0 + 2)) ≤
        ((n + 2 : ℕ) : ℝ) ^ (g' k) := by
      refine Real.rpow_le_rpow_of_exponent_le hn2_ge1 ?_
      have hd : (d_c : ℝ) ≤ (D : ℝ) := by
        exact_mod_cast (le_max_left d_c d_id).trans (le_max_right 1 _)
      have hgnn : (0 : ℝ) ≤ max (g k) 0 := le_max_right _ _
      dsimp only [g']; nlinarith
    calc (T_c (p, alg p) : ℝ)
        ≤ (c_c : ℝ) * (((encPair encPermPair encRat (p, alg p)).length + 1 : ℕ) : ℝ) ^ d_c := h1
      _ ≤ (c_c : ℝ) * ((F_base k) ^ d_c * ((n + 2 : ℕ) : ℝ) ^ ((d_c : ℝ) * (max (g k) 0 + 2))) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg c_c)
      _ ≤ (c_c : ℝ) * ((F_base k) ^ d_c * ((n + 2 : ℕ) : ℝ) ^ (g' k)) := by gcongr
      _ = ((c_c : ℝ) * (F_base k) ^ d_c) * ((n + 2 : ℕ) : ℝ) ^ (g' k) := by ring
  have hcast : ((T_id p + t_a p + T_c (p, alg p) : ℕ) : ℝ) =
      (T_id p : ℝ) + (t_a p : ℝ) + (T_c (p, alg p) : ℝ) := by push_cast; rfl
  rw [hcast]
  dsimp only [f']
  linarith

/-- **Theorem 1.1 (`thm:inapprox`, transfer, `ℚ`-output)** (`main.tex` lines 218–221 & 566–580):
for arbitrary `0 < ε < 1/2`, an algorithm computing `#π(τ)` with `n^((1/2 - ε) * k)`-multiplicative
error in `O(f(k) * (n + 2)^(g(k)))` time with `g(k) = o(k / log k)` decides `ThreeSAT` in
subexponential time. -/
theorem DecidableInSubexpTime.threeSAT_of_approxPPM_subexp
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {f g : ℕ → ℝ} (hg : IsLittleOOverLog g)
    {alg : PermPair → ℚ}
    (happrox : IsMultApprox alg (fun p => (p.text.len : ℝ) ^ ((1 / 2 - ε) * (p.pattern.len : ℝ))))
    (halg_time : ComputableInTimeO alg encPermPair encRat
      (fun p => f p.patternLen * ((p.textLen + 2 : ℕ) : ℝ) ^ (g p.patternLen))) :
    DecidableInSubexpTime ThreeSAT encCNF CNF.numVars := by
  have hε2_0 : 0 < ε / 2 := by linarith
  have hε2_1 : ε / 2 < 1 / 2 := by linarith
  let dec : PermPair → Bool := fun p => ratPowThresholdCmp 1 2 p (alg p)
  have hsolve : (GapSPPM (ε / 2) hε2_1).SolvedBy dec := by
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · rw [mem_GapSPPM_yes] at hp
      rcases hp with ⟨hn, hk, hcnt⟩
      have ha := (happrox p hn hk).1
      have hn1 : (1 : ℝ) < (p.text.len : ℝ) := by exact_mod_cast (show 1 < p.text.len by omega)
      have hk_pos : (0 : ℝ) < (p.pattern.len : ℝ) :=
        by exact_mod_cast (show 0 < p.pattern.len by omega)
      have herr_pos : (0 : ℝ) < (p.text.len : ℝ) ^ ((1 / 2 - ε) * (p.pattern.len : ℝ)) := by
        positivity
      have hlow : (p.text.len : ℝ) ^ ((1 / 2 + ε / 2) * (p.pattern.len : ℝ)) ≤ (alg p : ℝ) := by
        calc (p.text.len : ℝ) ^ ((1 / 2 + ε / 2) * (p.pattern.len : ℝ))
            = (p.text.len : ℝ) ^ ((1 - ε / 2) * (p.pattern.len : ℝ)) /
                (p.text.len : ℝ) ^ ((1 / 2 - ε) * (p.pattern.len : ℝ)) := by
              rw [← Real.rpow_sub (by linarith)]
              congr 1; ring
          _ ≤ (patternCountPair p : ℝ) /
                (p.text.len : ℝ) ^ ((1 / 2 - ε) * (p.pattern.len : ℝ)) :=
              div_le_div_of_nonneg_right hcnt herr_pos.le
          _ ≤ (alg p : ℝ) := ha
      have hlt : (p.text.len : ℝ) ^ (((1 : ℝ) / (2 : ℝ)) * (p.pattern.len : ℝ)) < (alg p : ℝ) := by
        have hstrict : (p.text.len : ℝ) ^ (((1 : ℝ) / (2 : ℝ)) * (p.pattern.len : ℝ)) <
            (p.text.len : ℝ) ^ ((1 / 2 + ε / 2) * (p.pattern.len : ℝ)) :=
          Real.rpow_lt_rpow_of_exponent_lt hn1 (by nlinarith)
        exact hstrict.trans_le hlow
      exact (ratPowThresholdCmp_eq_true_iff (a := 1) (b := 2) (by omega) (by omega) (alg p)).mpr
        (by simpa using hlt)
    · rw [mem_GapSPPM_no] at hp
      rcases hp with ⟨hn, hk, hcnt⟩
      have ha := (happrox p hn hk).2
      have hn1 : (1 : ℝ) < (p.text.len : ℝ) := by exact_mod_cast (show 1 < p.text.len by omega)
      have hk_pos : (0 : ℝ) < (p.pattern.len : ℝ) :=
        by exact_mod_cast (show 0 < p.pattern.len by omega)
      have herr_pos : (0 : ℝ) < (p.text.len : ℝ) ^ ((1 / 2 - ε) * (p.pattern.len : ℝ)) := by
        positivity
      have hup : (alg p : ℝ) ≤ (p.text.len : ℝ) ^ ((1 / 2 - ε / 2) * (p.pattern.len : ℝ)) := by
        calc (alg p : ℝ)
            ≤ (p.text.len : ℝ) ^ ((1 / 2 - ε) * (p.pattern.len : ℝ)) *
                (patternCountPair p : ℝ) := ha
          _ ≤ (p.text.len : ℝ) ^ ((1 / 2 - ε) * (p.pattern.len : ℝ)) *
                (p.text.len : ℝ) ^ (ε / 2 * (p.pattern.len : ℝ)) :=
              mul_le_mul_of_nonneg_left hcnt herr_pos.le
          _ = (p.text.len : ℝ) ^ ((1 / 2 - ε / 2) * (p.pattern.len : ℝ)) := by
              rw [← Real.rpow_add (by linarith)]
              congr 1; ring
      have hlt : (alg p : ℝ) < (p.text.len : ℝ) ^ (((1 : ℝ) / (2 : ℝ)) * (p.pattern.len : ℝ)) := by
        have hstrict : (p.text.len : ℝ) ^ ((1 / 2 - ε / 2) * (p.pattern.len : ℝ)) <
            (p.text.len : ℝ) ^ (((1 : ℝ) / (2 : ℝ)) * (p.pattern.len : ℝ)) :=
          Real.rpow_lt_rpow_of_exponent_lt hn1 (by nlinarith)
        exact hup.trans_lt hstrict
      cases hd : dec p
      · rfl
      · exfalso
        have hgt := (ratPowThresholdCmp_eq_true_iff (a := 1) (b := 2) (by omega)
          (by omega) (alg p)).mp hd
        simp only [Nat.cast_one, Nat.cast_ofNat] at hgt
        linarith
  obtain ⟨f', g', hg', hdec_time⟩ := computableInTimeO_postprocess_rat hg halg_time
    (computableInPolyTime_ratPowThresholdCmp 1 2)
  exact DecidableInSubexpTime.threeSAT_of_GapSPPM_subexp hε2_0 hε2_1 hg' hsolve hdec_time

/-- **Theorem 1.1 (`thm:inapprox`, `ℚ`-output)** (`main.tex` lines 218–221): assuming `ETH`, for
arbitrary `0 < ε < 1/2`, no `O(f(k) * (n + 2)^(g(k)))`-time algorithm with `g(k) = o(k / log k)`
computes `#π(τ)` within `n^((1/2 - ε) * k)`-multiplicative error. -/
theorem ETH.not_approxPPM_subexp (hETH : ETH)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {f g : ℕ → ℝ} (hg : IsLittleOOverLog g) :
    ¬∃ alg : PermPair → ℚ,
      IsMultApprox alg (fun p => (p.text.len : ℝ) ^ ((1 / 2 - ε) * (p.pattern.len : ℝ))) ∧
      ComputableInTimeO alg encPermPair encRat
        (fun p => f p.patternLen * ((p.textLen + 2 : ℕ) : ℝ) ^ (g p.patternLen)) := by
  rintro ⟨alg, happrox, htime⟩
  exact ETH_iff_not_decidableInSubexpTime.mp hETH
    (DecidableInSubexpTime.threeSAT_of_approxPPM_subexp hε0 hε1 hg happrox htime)

/-- **Theorem 1.1 (`thm:inapprox`, transfer, `ℕ`-output)**: `ℕ`-valued variant of
`threeSAT_of_approxPPM_subexp` under binary `encNat`. -/
theorem DecidableInSubexpTime.threeSAT_of_approxPPM_nat_subexp
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {f g : ℕ → ℝ} (hg : IsLittleOOverLog g)
    {alg : PermPair → ℕ}
    (happrox : IsMultApproxNat alg
      (fun p => (p.text.len : ℝ) ^ ((1 / 2 - ε) * (p.pattern.len : ℝ))))
    (halg_time : ComputableInTimeO alg encPermPair encNat
      (fun p => f p.patternLen * ((p.textLen + 2 : ℕ) : ℝ) ^ (g p.patternLen))) :
    DecidableInSubexpTime ThreeSAT encCNF CNF.numVars := by
  -- Cast `alg : PermPair → ℕ` to `ℚ` via `rat_natCast` (linear-size binary cast).
  obtain ⟨t_a, c_a, halgO, ht_a⟩ := halg_time.exists_computableInO
  obtain ⟨c_l, hlen_a⟩ := halgO.length_le_time
  obtain ⟨T_c, S_c, hT_c, hS_c, hcastO⟩ := ComputableInPolyTime.rat_natCast.exists_computableInO
  obtain ⟨c_c, d_c, hTc_le⟩ := hT_c.exists_le
  have hcompO := hcastO.comp halgO
  let D : ℕ := max 1 d_c
  let g' : ℕ → ℝ := fun k => (D : ℝ) * max (g k) 0
  let f' : ℕ → ℝ := fun k =>
    (2 * (c_a : ℝ) + 2) * max (f k) 1 +
      (c_c : ℝ) * (((c_l : ℝ) + 1) * (2 * (c_a : ℝ) + 2) * max (f k) 1) ^ d_c
  have hg' : IsLittleOOverLog g' := by
    have h := hg.linear_rescale (A := (D : ℝ)) (B := 0) (by positivity) 1 0 (by omega)
    simpa only [one_mul, add_zero, g'] using h
  have hq_approx : IsMultApprox (fun p => (alg p : ℚ))
      (fun p => (p.text.len : ℝ) ^ ((1 / 2 - ε) * (p.pattern.len : ℝ))) := fun p hn hk => by
    simpa using happrox p hn hk
  have hq_time : ComputableInTimeO (fun p => (alg p : ℚ)) encPermPair encRat
      (fun p => f' p.patternLen * ((p.textLen + 2 : ℕ) : ℝ) ^ (g' p.patternLen)) := by
    refine ComputableInTimeO.of_computableInO hcompO ?_
    intro p
    set k := p.patternLen
    set n := p.textLen
    have hn2_ge1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 2 by omega)
    have hpow_ge1 : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ (max (g k) 0) :=
      Real.one_le_rpow hn2_ge1 (le_max_right _ _)
    have hfk_ge1 : (1 : ℝ) ≤ max (f k) 1 := le_max_right _ _
    have hta_bd : (t_a p : ℝ) + 1 ≤ (2 * (c_a : ℝ) + 2) * max (f k) 1 *
        ((n + 2 : ℕ) : ℝ) ^ (max (g k) 0) := by
      have h1 := ht_a p
      have hpow : ((n + 2 : ℕ) : ℝ) ^ (g k) ≤ ((n + 2 : ℕ) : ℝ) ^ (max (g k) 0) :=
        Real.rpow_le_rpow_of_exponent_le hn2_ge1 (le_max_left _ _)
      have hprod : f k * ((n + 2 : ℕ) : ℝ) ^ (g k) ≤
          max (f k) 1 * ((n + 2 : ℕ) : ℝ) ^ (max (g k) 0) :=
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
          (mul_le_mul_of_nonneg_left hpow (by linarith))
      have hmul := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg c_a)
      have hc1 : (c_a : ℝ) + 1 ≤ ((c_a : ℝ) + 2) * max (f k) 1 *
          ((n + 2 : ℕ) : ℝ) ^ (max (g k) 0) := by
        have hge := one_le_mul_of_one_le_of_one_le hfk_ge1 hpow_ge1
        nlinarith
      linarith
    have hlen_bd : (((encNat (alg p)).length + 1 : ℕ) : ℝ) ≤
        (((c_l : ℝ) + 1) * (2 * (c_a : ℝ) + 2) * max (f k) 1) *
          ((n + 2 : ℕ) : ℝ) ^ (max (g k) 0) := by
      have h1 : ((encNat (alg p)).length : ℝ) ≤ (c_l : ℝ) * ((t_a p : ℝ) + 1) := by
        exact_mod_cast hlen_a p
      have h2 := mul_le_mul_of_nonneg_left hta_bd (Nat.cast_nonneg c_l)
      have h3 : (1 : ℝ) ≤ (2 * (c_a : ℝ) + 2) * max (f k) 1 *
          ((n + 2 : ℕ) : ℝ) ^ (max (g k) 0) := by
        have hge := one_le_mul_of_one_le_of_one_le hfk_ge1 hpow_ge1
        nlinarith
      have hcast_l : (((encNat (alg p)).length + 1 : ℕ) : ℝ) = ((encNat (alg p)).length : ℝ) + 1 :=
        by push_cast; rfl
      rw [hcast_l]
      linarith
    have hTc_bd : (T_c (alg p) : ℝ) ≤
        ((c_c : ℝ) * (((c_l : ℝ) + 1) * (2 * (c_a : ℝ) + 2) * max (f k) 1) ^ d_c) *
          ((n + 2 : ℕ) : ℝ) ^ (g' k) := by
      have h1 : (T_c (alg p) : ℝ) ≤ (c_c : ℝ) * (((encNat (alg p)).length + 1 : ℕ) : ℝ) ^ d_c := by
        exact_mod_cast hTc_le (alg p)
      have h2 : (((encNat (alg p)).length + 1 : ℕ) : ℝ) ^ d_c ≤
          (((c_l : ℝ) + 1) * (2 * (c_a : ℝ) + 2) * max (f k) 1) ^ d_c *
            ((n + 2 : ℕ) : ℝ) ^ ((d_c : ℝ) * max (g k) 0) := by
        calc (((encNat (alg p)).length + 1 : ℕ) : ℝ) ^ d_c
            ≤ ((((c_l : ℝ) + 1) * (2 * (c_a : ℝ) + 2) * max (f k) 1) *
                ((n + 2 : ℕ) : ℝ) ^ (max (g k) 0)) ^ d_c :=
              pow_le_pow_left₀ (by positivity) hlen_bd d_c
          _ = (((c_l : ℝ) + 1) * (2 * (c_a : ℝ) + 2) * max (f k) 1) ^ d_c *
                (((n + 2 : ℕ) : ℝ) ^ (max (g k) 0)) ^ d_c := mul_pow _ _ _
          _ = (((c_l : ℝ) + 1) * (2 * (c_a : ℝ) + 2) * max (f k) 1) ^ d_c *
                ((n + 2 : ℕ) : ℝ) ^ ((d_c : ℝ) * max (g k) 0) := by
              rw [← Real.rpow_natCast (((n + 2 : ℕ) : ℝ) ^ (max (g k) 0)) d_c,
                ← Real.rpow_mul (by linarith), mul_comm _ (d_c : ℝ)]
      have h3 : ((n + 2 : ℕ) : ℝ) ^ ((d_c : ℝ) * max (g k) 0) ≤ ((n + 2 : ℕ) : ℝ) ^ (g' k) := by
        refine Real.rpow_le_rpow_of_exponent_le hn2_ge1 ?_
        have hd : (d_c : ℝ) ≤ (D : ℝ) := by exact_mod_cast le_max_right 1 d_c
        exact mul_le_mul_of_nonneg_right hd (le_max_right _ _)
      calc (T_c (alg p) : ℝ)
          ≤ (c_c : ℝ) * (((encNat (alg p)).length + 1 : ℕ) : ℝ) ^ d_c := h1
        _ ≤ (c_c : ℝ) * ((((c_l : ℝ) + 1) * (2 * (c_a : ℝ) + 2) * max (f k) 1) ^ d_c *
              ((n + 2 : ℕ) : ℝ) ^ ((d_c : ℝ) * max (g k) 0)) :=
            mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg c_c)
        _ ≤ (c_c : ℝ) * ((((c_l : ℝ) + 1) * (2 * (c_a : ℝ) + 2) * max (f k) 1) ^ d_c *
              ((n + 2 : ℕ) : ℝ) ^ (g' k)) := by gcongr
        _ = ((c_c : ℝ) * (((c_l : ℝ) + 1) * (2 * (c_a : ℝ) + 2) * max (f k) 1) ^ d_c) *
              ((n + 2 : ℕ) : ℝ) ^ (g' k) := by ring
    have hta_bd2 : (t_a p : ℝ) ≤ ((2 * (c_a : ℝ) + 2) * max (f k) 1) *
        ((n + 2 : ℕ) : ℝ) ^ (g' k) := by
      have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast le_max_left 1 d_c
      have hgnn : (0 : ℝ) ≤ max (g k) 0 := le_max_right _ _
      have hexp : max (g k) 0 ≤ g' k := by dsimp only [g']; nlinarith
      have hpow := Real.rpow_le_rpow_of_exponent_le hn2_ge1 hexp
      have h1 : (t_a p : ℝ) ≤ (2 * (c_a : ℝ) + 2) * max (f k) 1 *
          ((n + 2 : ℕ) : ℝ) ^ (max (g k) 0) := by linarith
      exact h1.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
    have hcast : ((t_a p + T_c (alg p) : ℕ) : ℝ) = (t_a p : ℝ) + (T_c (alg p) : ℝ) := by
      push_cast; rfl
    rw [hcast]
    dsimp only [f']
    linarith
  exact DecidableInSubexpTime.threeSAT_of_approxPPM_subexp hε0 hε1 hg' hq_approx hq_time

/-- **Theorem 1.1 (`thm:inapprox`, `ℕ`-output)**: assuming `ETH`, for arbitrary `0 < ε < 1/2`, no
`O(f(k) * (n + 2)^(g(k)))`-time `ℕ`-valued algorithm with `g(k) = o(k / log k)` computes `#π(τ)`
within `n^((1/2 - ε) * k)`-multiplicative error. -/
theorem ETH.not_approxPPM_nat_subexp (hETH : ETH)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {f g : ℕ → ℝ} (hg : IsLittleOOverLog g) :
    ¬∃ alg : PermPair → ℕ,
      IsMultApproxNat alg (fun p => (p.text.len : ℝ) ^ ((1 / 2 - ε) * (p.pattern.len : ℝ))) ∧
      ComputableInTimeO alg encPermPair encNat
        (fun p => f p.patternLen * ((p.textLen + 2 : ℕ) : ℝ) ^ (g p.patternLen)) := by
  rintro ⟨alg, happrox, htime⟩
  exact ETH_iff_not_decidableInSubexpTime.mp hETH
    (DecidableInSubexpTime.threeSAT_of_approxPPM_nat_subexp hε0 hε1 hg happrox htime)

/-! ### Tightness remark (`main.tex` lines 223–224) and one-sided error remark (line 582) -/

/-- The trivial `n^(k / 2)`-approximation from exact pattern detection (`main.tex` line 224):
output `0` if `#π(τ) = 0`, and `n^(k / 2)` otherwise. -/
noncomputable def trivialSqrtApprox (p : PermPair) : ℝ :=
  if patternCountPair p = 0 then 0 else (p.text.len : ℝ) ^ ((p.pattern.len : ℝ) / 2)

/-- **Tightness of the `n^(k / 2)` threshold** (`main.tex` lines 223–224): `trivialSqrtApprox`
always achieves `n^(k / 2)`-multiplicative error for every non-empty text `n ≥ 1`. -/
theorem trivialSqrtApprox_spec (p : PermPair) (hn : 1 ≤ p.text.len) :
    (patternCountPair p : ℝ) / (p.text.len : ℝ) ^ ((p.pattern.len : ℝ) / 2) ≤
      trivialSqrtApprox p ∧
    trivialSqrtApprox p ≤
      (p.text.len : ℝ) ^ ((p.pattern.len : ℝ) / 2) * (patternCountPair p : ℝ) := by
  unfold trivialSqrtApprox
  by_cases h0 : patternCountPair p = 0
  · simp only [h0, Nat.cast_zero, zero_div, mul_zero, ↓reduceIte, le_refl, and_self]
  · simp only [h0, ↓reduceIte]
    have hpos : (1 : ℝ) ≤ (patternCountPair p : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero h0)
    have hn_pos : (0 : ℝ) < (p.text.len : ℝ) := by exact_mod_cast hn
    have hcnt_le : (patternCountPair p : ℝ) ≤ (p.text.len : ℝ) ^ (p.pattern.len : ℝ) := by
      have h1 : patternCountPair p ≤ p.text.len ^ p.pattern.len := by
        rw [patternCountPair_eq]; exact patternCount_le_pow _ _
      rw [Real.rpow_natCast]
      exact_mod_cast h1
    constructor
    · rw [div_le_iff₀ (by positivity), ← Real.rpow_add hn_pos]
      have hhalf : (p.pattern.len : ℝ) / 2 + (p.pattern.len : ℝ) / 2 = (p.pattern.len : ℝ) := by
        ring
      rw [hhalf]
      exact hcnt_le
    · exact le_mul_of_one_le_right (by positivity) hpos

/-- **One-sided upper multiplicative error remark** (`main.tex` line 582): assuming `ETH`, for
arbitrary `0 < ε < 1`, no `O(f(k) * (n + 2)^(g(k)))`-time algorithm with `g(k) = o(k / log k)`
achieves one-sided upper multiplicative error `n^((1 - ε) * k)`. -/
theorem ETH.not_oneSidedUpperApproxPPM_subexp (hETH : ETH)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {f g : ℕ → ℝ} (hg : IsLittleOOverLog g) :
    ¬∃ alg : PermPair → ℚ,
      IsOneSidedUpperApprox alg (fun p => (p.text.len : ℝ) ^ ((1 - ε) * (p.pattern.len : ℝ))) ∧
      ComputableInTimeO alg encPermPair encRat
        (fun p => f p.patternLen * ((p.textLen + 2 : ℕ) : ℝ) ^ (g p.patternLen)) := by
  rintro ⟨alg, happrox, htime⟩
  have hε3_0 : 0 < ε / 3 := by linarith
  have hε3_1 : ε / 3 < 1 / 2 := by linarith
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show 1 - 2 * ε / 3 < 1 - ε / 3 by linarith)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hr_q_pos : (0 : ℚ) < r := by exact_mod_cast hr_pos
  let a : ℕ := r.num.natAbs
  let b : ℕ := r.den
  have hb_pos : 0 < b := r.pos
  have hr_eq : ((a : ℝ) / (b : ℝ)) = (r : ℝ) := by
    have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_q_pos
    have ha_z : (a : ℤ) = r.num := Int.natAbs_of_nonneg hnum_pos.le
    have ha_eq : (a : ℝ) = (r.num : ℝ) := by exact_mod_cast ha_z
    rw [Rat.cast_def, ha_eq]
  let dec : PermPair → Bool := fun p => ratPowThresholdCmp a b p (alg p)
  have hsolve : (GapSPPM (ε / 3) hε3_1).SolvedBy dec := by
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · rw [mem_GapSPPM_yes] at hp
      rcases hp with ⟨hn, hk, hcnt⟩
      have hn1 : (1 : ℝ) < (p.text.len : ℝ) := by exact_mod_cast (show 1 < p.text.len by omega)
      have hk_pos : (0 : ℝ) < (p.pattern.len : ℝ) :=
        by exact_mod_cast (show 0 < p.pattern.len by omega)
      have hlt : (p.text.len : ℝ) ^ (((a : ℝ) / (b : ℝ)) * (p.pattern.len : ℝ)) < (alg p : ℝ) := by
        rw [hr_eq]
        have hstrict := Real.rpow_lt_rpow_of_exponent_lt hn1
          (mul_lt_mul_of_pos_right hr2 hk_pos)
        exact hstrict.trans_le (hcnt.trans (happrox p hn hk).1)
      exact (ratPowThresholdCmp_eq_true_iff hb_pos (by omega) (alg p)).mpr hlt
    · rw [mem_GapSPPM_no] at hp
      rcases hp with ⟨hn, hk, hcnt⟩
      have hn1 : (1 : ℝ) < (p.text.len : ℝ) := by exact_mod_cast (show 1 < p.text.len by omega)
      have hk_pos : (0 : ℝ) < (p.pattern.len : ℝ) :=
        by exact_mod_cast (show 0 < p.pattern.len by omega)
      have hup : (alg p : ℝ) ≤ (p.text.len : ℝ) ^ ((1 - 2 * ε / 3) * (p.pattern.len : ℝ)) := by
        calc (alg p : ℝ)
            ≤ (p.text.len : ℝ) ^ ((1 - ε) * (p.pattern.len : ℝ)) * (patternCountPair p : ℝ) :=
              (happrox p hn hk).2
          _ ≤ (p.text.len : ℝ) ^ ((1 - ε) * (p.pattern.len : ℝ)) *
                (p.text.len : ℝ) ^ (ε / 3 * (p.pattern.len : ℝ)) :=
              mul_le_mul_of_nonneg_left hcnt (by positivity)
          _ = (p.text.len : ℝ) ^ ((1 - 2 * ε / 3) * (p.pattern.len : ℝ)) := by
              rw [← Real.rpow_add (by linarith)]; congr 1; ring
      have hlt : (alg p : ℝ) < (p.text.len : ℝ) ^ (((a : ℝ) / (b : ℝ)) * (p.pattern.len : ℝ)) := by
        rw [hr_eq]
        exact hup.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hn1
          (mul_lt_mul_of_pos_right hr1 hk_pos))
      cases hd : dec p
      · rfl
      · exfalso
        have hgt := (ratPowThresholdCmp_eq_true_iff hb_pos (by omega) (alg p)).mp hd
        linarith
  obtain ⟨f', g', hg', hdec_time⟩ := computableInTimeO_postprocess_rat hg htime
    (computableInPolyTime_ratPowThresholdCmp a b)
  exact ETH_iff_not_decidableInSubexpTime.mp hETH
    (DecidableInSubexpTime.threeSAT_of_GapSPPM_subexp hε3_0 hε3_1 hg' hsolve hdec_time)

/-- **One-sided lower multiplicative error remark** (`main.tex` line 582): assuming `ETH`, for
arbitrary `0 < ε < 1`, no `O(f(k) * (n + 2)^(g(k)))`-time algorithm with `g(k) = o(k / log k)`
achieves one-sided lower multiplicative error `n^((1 - ε) * k)`. -/
theorem ETH.not_oneSidedLowerApproxPPM_subexp (hETH : ETH)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {f g : ℕ → ℝ} (hg : IsLittleOOverLog g) :
    ¬∃ alg : PermPair → ℚ,
      IsOneSidedLowerApprox alg (fun p => (p.text.len : ℝ) ^ ((1 - ε) * (p.pattern.len : ℝ))) ∧
      ComputableInTimeO alg encPermPair encRat
        (fun p => f p.patternLen * ((p.textLen + 2 : ℕ) : ℝ) ^ (g p.patternLen)) := by
  rintro ⟨alg, happrox, htime⟩
  have hε3_0 : 0 < ε / 3 := by linarith
  have hε3_1 : ε / 3 < 1 / 2 := by linarith
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show ε / 3 < 2 * ε / 3 by linarith)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hr_q_pos : (0 : ℚ) < r := by exact_mod_cast hr_pos
  let a : ℕ := r.num.natAbs
  let b : ℕ := r.den
  have hb_pos : 0 < b := r.pos
  have hr_eq : ((a : ℝ) / (b : ℝ)) = (r : ℝ) := by
    have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_q_pos
    have ha_z : (a : ℤ) = r.num := Int.natAbs_of_nonneg hnum_pos.le
    have ha_eq : (a : ℝ) = (r.num : ℝ) := by exact_mod_cast ha_z
    rw [Rat.cast_def, ha_eq]
  let dec : PermPair → Bool := fun p => ratPowThresholdCmp a b p (alg p)
  have hsolve : (GapSPPM (ε / 3) hε3_1).SolvedBy dec := by
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · rw [mem_GapSPPM_yes] at hp
      rcases hp with ⟨hn, hk, hcnt⟩
      have hn1 : (1 : ℝ) < (p.text.len : ℝ) := by exact_mod_cast (show 1 < p.text.len by omega)
      have hk_pos : (0 : ℝ) < (p.pattern.len : ℝ) :=
        by exact_mod_cast (show 0 < p.pattern.len by omega)
      have hlow : (p.text.len : ℝ) ^ ((2 * ε / 3) * (p.pattern.len : ℝ)) ≤ (alg p : ℝ) := by
        calc (p.text.len : ℝ) ^ ((2 * ε / 3) * (p.pattern.len : ℝ))
            = (p.text.len : ℝ) ^ ((1 - ε / 3) * (p.pattern.len : ℝ)) /
                (p.text.len : ℝ) ^ ((1 - ε) * (p.pattern.len : ℝ)) := by
              rw [← Real.rpow_sub (by linarith)]; congr 1; ring
          _ ≤ (patternCountPair p : ℝ) / (p.text.len : ℝ) ^ ((1 - ε) * (p.pattern.len : ℝ)) :=
              div_le_div_of_nonneg_right hcnt (by positivity)
          _ ≤ (alg p : ℝ) := (happrox p hn hk).1
      have hlt : (p.text.len : ℝ) ^ (((a : ℝ) / (b : ℝ)) * (p.pattern.len : ℝ)) < (alg p : ℝ) := by
        rw [hr_eq]
        exact (Real.rpow_lt_rpow_of_exponent_lt hn1
          (mul_lt_mul_of_pos_right hr2 hk_pos)).trans_le hlow
      exact (ratPowThresholdCmp_eq_true_iff hb_pos (by omega) (alg p)).mpr hlt
    · rw [mem_GapSPPM_no] at hp
      rcases hp with ⟨hn, hk, hcnt⟩
      have hn1 : (1 : ℝ) < (p.text.len : ℝ) := by exact_mod_cast (show 1 < p.text.len by omega)
      have hk_pos : (0 : ℝ) < (p.pattern.len : ℝ) :=
        by exact_mod_cast (show 0 < p.pattern.len by omega)
      have hlt : (alg p : ℝ) < (p.text.len : ℝ) ^ (((a : ℝ) / (b : ℝ)) * (p.pattern.len : ℝ)) := by
        rw [hr_eq]
        exact ((happrox p hn hk).2.trans hcnt).trans_lt
          (Real.rpow_lt_rpow_of_exponent_lt hn1 (mul_lt_mul_of_pos_right hr1 hk_pos))
      cases hd : dec p
      · rfl
      · exfalso
        have hgt := (ratPowThresholdCmp_eq_true_iff hb_pos (by omega) (alg p)).mp hd
        linarith
  obtain ⟨f', g', hg', hdec_time⟩ := computableInTimeO_postprocess_rat hg htime
    (computableInPolyTime_ratPowThresholdCmp a b)
  exact ETH_iff_not_decidableInSubexpTime.mp hETH
    (DecidableInSubexpTime.threeSAT_of_GapSPPM_subexp hε3_0 hε3_1 hg' hsolve hdec_time)

/-! ### Non-degenerate intended-domain joint non-vacuity witnesses -/

/-- Concrete non-degenerate `PSI` yes- and no-instances (`k = 2`, `n = 2`), demonstrating joint
non-vacuity of `PSI`, `psiToLPPM`, and `LPPM`. -/
theorem witness_psi_lppm_nonvacuous :
    let xYes : PSIInstance := ⟨2, [(0, 1)], 2, [(0, 1)], [0, 1]⟩
    let xNo : PSIInstance := ⟨2, [(0, 1)], 2, [], [0, 1]⟩
    xYes ∈ PSI ∧ xNo ∉ PSI ∧
    psiToLPPM xYes ∈ LPPM ∧ psiToLPPM xNo ∉ LPPM ∧
    (psiToLPPM xYes).patternLen = 14 := by
  dsimp only
  have hYes : (⟨2, [(0, 1)], 2, [(0, 1)], [0, 1]⟩ : PSIInstance) ∈ PSI := by
    refine ⟨id, fun u => by fin_cases u <;> rfl, fun u v h => h⟩
  have hNo : (⟨2, [(0, 1)], 2, [], [0, 1]⟩ : PSIInstance) ∉ PSI := by
    rintro ⟨φ, _, he⟩
    have h01 : edgeAdj [(0, 1)] (0 : Fin 2).val (1 : Fin 2).val := ⟨by decide, Or.inl (by simp)⟩
    have := he ⟨0, by decide⟩ ⟨1, by decide⟩ h01
    simp [edgeAdj_iff] at this
  have heG : (⟨2, [(0, 1)], 2, [(0, 1)], [0, 1]⟩ : PSIInstance).numEdgesG = 1 := by
    rw [PSIInstance.numEdgesG_eq_card]
    have hset : ((Finset.univ : Finset (Fin 2 × Fin 2)).filter
        fun p => p.1.val < p.2.val ∧ edgeAdj [(0, 1)] p.1.val p.2.val) = {(0, 1)} := by
      ext ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> simp [edgeAdj_iff]
    rw [hset, Finset.card_singleton]
  have hplen : (psiToLPPM ⟨2, [(0, 1)], 2, [(0, 1)], [0, 1]⟩).patternLen = 14 := by
    rw [psiToLPPM_patternLen_eq (by decide), heG]; rfl
  exact ⟨hYes, hNo, (psiToLPPM_mem_LPPM_iff _).mpr hYes,
    fun h => hNo ((psiToLPPM_mem_LPPM_iff _).mp h), hplen⟩

/-- Concrete non-degenerate joint non-vacuity witness for `GapSPPM` (`ε = 1/4`), `LPPM`, and
`IsMultApprox` on intended-domain instances (`n ≥ 2`, `k ≥ 1`). -/
theorem witness_gap_approx_nonvacuous :
    let hε1 : (1 / 4 : ℝ) < 1 / 2 := by norm_num
    gapTrivialYes ∈ (GapSPPM (1 / 4) hε1).yes ∧
    gapTrivialNo ∈ (GapSPPM (1 / 4) hε1).no ∧
    gapTrivialYes ∈ LPPM ∧
    gapTrivialNo ∉ LPPM ∧
    IsMultApprox (fun p => (patternCountPair p : ℚ))
      (fun p => (p.text.len : ℝ) ^ (((1 : ℝ) / 2 - 1 / 4) * (p.pattern.len : ℝ))) := by
  have hε0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hε1 : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  refine ⟨gapTrivialYes_mem_yes hε0 hε1, gapTrivialNo_mem_no hε1, gapTrivialYes_mem_LPPM, ?_, ?_⟩
  · rintro ⟨e, _, _, _⟩
    have hcnt := patternCountPair_gapTrivialNo
    rw [patternCountPair_eq, patternCount_eq_card, Fintype.card_eq_zero_iff] at hcnt
    exact hcnt.false e
  · intro p hn hk
    have hge1 : (1 : ℝ) ≤ (p.text.len : ℝ) ^ (((1 : ℝ) / 2 - 1 / 4) * (p.pattern.len : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast (show 1 ≤ p.text.len by omega)) (by positivity)
    have hnn : (0 : ℝ) ≤ (patternCountPair p : ℝ) := Nat.cast_nonneg _
    simp only [Rat.cast_natCast]
    exact ⟨div_le_self hnn hge1, le_mul_of_one_le_left hnn hge1⟩

end Papers.arxiv_2601_05166
