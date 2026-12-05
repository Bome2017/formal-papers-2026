module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalev Ben-David, M. H. Ebtehaj, "Faux
   Determinism", lipics-ccc-2026-39, DOI: https://doi.org/10.4230/LIPIcs.CCC.2026.39. Original
   paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2026_39.Defs
public import Papers.lipics_ccc_2026_39.ClassicalSecurity
public import Papers.lipics_ccc_2026_39.QuantumSecurity

import Papers.lipics_ccc_2026_39.BasicObservations
import Papers.lipics_ccc_2026_39.TreeOfORs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.Pi
import Mathlib.Probability.ProbabilityMassFunction.Monad

public import Papers.lipics_ccc_2026_39.VerifiableAmplification

/-!
# Faux-Deterministic Algorithms for Verifiable Search Problems

This module completes Section 4 (`Theorem 22`, `Corollary 24`) and `Theorem 5`
(`sec:faux-derand-intro`) of Shalev Ben-David and M. H. Ebtehaj, *Faux Determinism*
(LIPIcs CCC 2026, DOI `10.4230/LIPIcs.CCC.2026.39`), building on
`Papers.lipics_ccc_2026_39.VerifiableAmplification`, on standard Lean axioms.

## Main results

- `theorem_22`: Theorem 22 — simultaneous classical `(2^{√t/4}, 2^{-√t/4})`- and quantum
  `(2^{√t/8 - 1}, 2^{-√t/8})`-faux determinism in depth `(r + v) * t`.
- `cor_24`, `cor_24_quasipoly`: Corollary 24 — `FNP ∩ FBPP` problems admit `(quasi-poly, negl)`
  classical- and quantum-secure `polylog`-depth faux-deterministic algorithms.
- `theorem_5`, `theorem_5_quantitative`: Theorem 5 — faux derandomization for `FNP ∩ FBPP`.
- `findOneOptRel_inFNP_and_inFBPP`, `findOneOptRel_hasVerifierDepth_and_randSolver`: unconditional
  non-total, multi-output promise witnesses for `InFNP ∩ InFBPP` and `Theorem 22` / `Theorem 5`.
-/

public section

namespace Papers.lipics_ccc_2026_39

open Cslib Cslib.BitString Cslib.Quantum QueryComplexity

/-! ### Part 3: Classical Tree-of-ORs security and simultaneous `FIND1` corollary -/

private lemma summable_pmf_toReal {α : Type*} (p : PMF α) :
    Summable fun a => (p a).toReal :=
  ENNReal.summable_toReal (by simp [PMF.tsum_coe])

private lemma tsum_pmf_toReal {α : Type*} (p : PMF α) :
    ∑' a, (p a).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun a => p.apply_ne_top a), PMF.tsum_coe, ENNReal.toReal_one]

private lemma four_mul_add_six_le_two_pow {k : ℕ} (hk : 5 ≤ k) : 4 * k + 6 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; omega

private noncomputable def deterministicFindOne' {n : ℕ} [NeZero n] :
    DTree (Fin n) Bool (Fin n) :=
  DTree.ofAllQueries fun x =>
    by classical exact if h : ∃ i : Fin n, x i = true then Classical.choose h else 0

private lemma deterministicFindOne'_no_adv {n : ℕ} [NeZero n] (x : BitString n) :
    ¬ IsAdversarialInput (findOneRel n) (deterministicFindOne' (n := n)) x := by
  classical
  intro h
  rw [isAdversarialInput_iff] at h
  rcases h with ⟨hx, hnot⟩
  have hwx : n ≤ 2 * BitString.weight x := (mem_dom_findOneRel_iff (NeZero.pos n)).mp hx
  have hpos : 0 < BitString.weight x := by have := NeZero.pos n; omega
  rw [BitString.weight, Finset.card_pos] at hpos
  obtain ⟨i, hi⟩ := hpos
  have hex : ∃ j : Fin n, x j = true := ⟨i, (Finset.mem_filter.mp hi).2⟩
  have heval : (deterministicFindOne' (n := n)).eval x = Classical.choose hex := by
    unfold deterministicFindOne'; rw [DTree.eval_ofAllQueries]; simp [hex]
  apply hnot; rw [heval]; exact ⟨hwx, Classical.choose_spec hex⟩

private lemma ceil_div4_add_two_le_two_pow {s : ℝ} (hs160 : 160 ≤ s) :
    ((Nat.floor (s / 4) + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (s / 16) := by
  let k : ℕ := Nat.floor (s / 16)
  have hk10 : 10 ≤ k := Nat.le_floor (by linarith)
  have hsk : s < 16 * ((k : ℝ) + 1) := by have := Nat.lt_floor_add_one (s / 16); linarith
  have hd_le : ((Nat.floor (s / 4) + 2 : ℕ) : ℝ) ≤ s / 4 + 2 := by
    have := Nat.floor_le (by positivity : 0 ≤ s / 4); push_cast; linarith
  have : ((Nat.floor (s / 4) + 2 : ℕ) : ℝ) < 4 * (k : ℝ) + 6 := by linarith
  have hd_le_2k : ((Nat.floor (s / 4) + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
    have hr : ((4 * k + 6 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
      exact_mod_cast four_mul_add_six_le_two_pow (by omega : 5 ≤ k)
    push_cast at hr; linarith
  have h2k_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (s / 16) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by linarith))
  exact hd_le_2k.trans h2k_le

private lemma findOne_simul_cor : ∃ t₀ : ℕ, 1 ≤ t₀ ∧ ∀ (n : ℕ) [NeZero n] (t : ℕ), t₀ ≤ t →
    ∃ 𝒯 : RandDTree (Fin n) Bool (Fin n),
      𝒯.maxDepth + 1 ≤ t ∧
      IsFauxDet (findOneRel n)
        ((2 : ℝ) ^ (Real.sqrt (t : ℝ) / 4)) ((2 : ℝ) ^ (-(Real.sqrt (t : ℝ) / 4))) 𝒯 ∧
      ∀ (b : ℕ) (enc : Fin n → XorReg b),
        IsQuantumFauxDet (findOneRel n) enc
          ((2 : ℝ) ^ (Real.sqrt (t : ℝ) / 8)) ((2 : ℝ) ^ (-(Real.sqrt (t : ℝ) / 8))) 𝒯 := by
  refine ⟨25600, by omega, fun n _ t ht => ?_⟩
  let s : ℝ := Real.sqrt (t : ℝ)
  have hs160 : 160 ≤ s := by
    have h160 : (160 : ℝ) = Real.sqrt (25600 : ℝ) := by
      rw [show (25600 : ℝ) = 160 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h160]; exact Real.sqrt_le_sqrt (by exact_mod_cast ht)
  have : 0 ≤ s := Real.sqrt_nonneg _
  let w : ℕ := Nat.floor ((7 / 8 : ℝ) * s)
  let d : ℕ := Nat.floor (s / 4) + 2
  have hw_le : (w : ℝ) ≤ (7 / 8 : ℝ) * s := Nat.floor_le (by positivity)
  have hw_gt : (7 / 8 : ℝ) * s - 1 < (w : ℝ) := by
    have := Nat.lt_floor_add_one ((7 / 8 : ℝ) * s); linarith
  have hd_le : (d : ℝ) ≤ s / 4 + 2 := by
    have := Nat.floor_le (by positivity : 0 ≤ s / 4); push_cast [d]; linarith
  have hd_gt : s / 4 + 1 < (d : ℝ) := by
    have := Nat.lt_floor_add_one (s / 4); push_cast [d]; linarith
  have hwd1_le : w * d + 1 ≤ t := by
    have hs_sq : s * s = (t : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg t)
    have hreal : (w : ℝ) * (d : ℝ) + 1 ≤ (t : ℝ) := by
      have h1 : (w : ℝ) * (d : ℝ) ≤ ((7 / 8 : ℝ) * s) * (s / 4 + 2) :=
        mul_le_mul hw_le hd_le (Nat.cast_nonneg d) (by positivity)
      have h2 : ((7 / 8 : ℝ) * s) * (s / 4 + 2) + 1 ≤ s * s := by nlinarith
      linarith
    exact_mod_cast hreal
  by_cases hw : w ≤ n
  · refine ⟨treeOfORsDist n w d hw, le_trans (Nat.add_le_add_right (maxDepth_treeOfORsDist_le hw) 1)
        hwd1_le, ?_, ?_⟩
    · have hcl := theorem_15_sharp (d := d) hw
      have hq_le : (2 : ℝ) ^ (s / 4) ≤ ((2 ^ d - 1 : ℕ) : ℝ) := by
        have hrpow : (2 : ℝ) ^ (s / 4 + 1) ≤ (2 : ℝ) ^ (d : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hd_gt)
        have hge1 : 1 ≤ (2 : ℝ) ^ (s / 4) := Real.one_le_rpow (by norm_num) (by positivity)
        have hadd : (2 : ℝ) ^ (s / 4 + 1) = 2 * (2 : ℝ) ^ (s / 4) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
        have hpow1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by omega)
        rw [Nat.cast_sub hpow1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, ← Real.rpow_natCast]
        linarith
      have hd_pow16 : (d : ℝ) ≤ (2 : ℝ) ^ (s / 16) := ceil_div4_add_two_le_two_pow hs160
      have hε_le : (d : ℝ) * ((2 ^ d - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ w ≤ (2 : ℝ) ^ (-(s / 4)) := by
        have hpow1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by omega)
        have hsub_le : ((2 ^ d - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (d : ℝ) := by
          rw [Nat.cast_sub hpow1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, ← Real.rpow_natCast]
          linarith
        have hhalf_eq : (1 / 2 : ℝ) ^ w = (2 : ℝ) ^ (-(w : ℝ)) := by
          rw [one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ) w, Real.rpow_neg (by norm_num)]
        have h1 : (d : ℝ) * ((2 ^ d - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ w ≤
            (2 : ℝ) ^ (s / 16) * (2 : ℝ) ^ (d : ℝ) * (2 : ℝ) ^ (-(w : ℝ)) := by
          rw [hhalf_eq]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hd_pow16 hsub_le (Nat.cast_nonneg _) (by positivity)) (by positivity)
        have h2 : (2 : ℝ) ^ (s / 16) * (2 : ℝ) ^ (d : ℝ) * (2 : ℝ) ^ (-(w : ℝ)) ≤
            (2 : ℝ) ^ (-(s / 4)) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        exact h1.trans h2
      exact isFauxDet_mono hcl hq_le hε_le
    · intro b enc
      have hqu := (theorem_17 (d := d) hw enc).2
      have hq_le : (2 : ℝ) ^ (s / 8) ≤ ((2 ^ d - 1 : ℕ) : ℝ) := by
        have hrpow : (2 : ℝ) ^ (s / 8 + 1) ≤ (2 : ℝ) ^ (d : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have hge1 : 1 ≤ (2 : ℝ) ^ (s / 8) := Real.one_le_rpow (by norm_num) (by positivity)
        have hadd : (2 : ℝ) ^ (s / 8 + 1) = 2 * (2 : ℝ) ^ (s / 8) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
        have hpow1 : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by omega)
        rw [Nat.cast_sub hpow1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, ← Real.rpow_natCast]
        linarith
      have hsqrt_le : Real.sqrt (d : ℝ) ≤ (2 : ℝ) ^ (s / 32) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (s / 32))]
        apply Real.sqrt_le_sqrt
        refine (ceil_div4_add_two_le_two_pow hs160).trans_eq ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
      have hε_le : Real.sqrt (d : ℝ) * (2 : ℝ) ^ ((d : ℝ) + 2 - (w : ℝ) / 2) ≤
          (2 : ℝ) ^ (-(s / 8)) := by
        have hcomb : (2 : ℝ) ^ (s / 32) * (2 : ℝ) ^ ((d : ℝ) + 2 - (w : ℝ) / 2) ≤
            (2 : ℝ) ^ (-(s / 8)) := by
          rw [← Real.rpow_add (by norm_num)]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        exact (mul_le_mul_of_nonneg_right hsqrt_le (by positivity)).trans hcomb
      exact isQuantumFauxDet_mono hqu hq_le hε_le
  · have : n < w := lt_of_not_ge hw
    have hd1 : 1 ≤ d := by omega
    have hn1_le : n + 1 ≤ t := by
      have : n + 1 ≤ w := by omega
      have h2 : w ≤ w * d := Nat.le_mul_of_pos_right w hd1
      omega
    refine ⟨RandDTree.ofDTree (deterministicFindOne' (n := n)), ?_, ?_, ?_⟩
    · rw [RandDTree.maxDepth_ofDTree]
      have hdep := DTree.depth_ofAllQueries_le (A := Bool) fun x : BitString n =>
        by classical exact if h : ∃ i : Fin n, x i = true then Classical.choose h else 0
      simpa [deterministicFindOne'] using
        (Nat.add_le_add_right (by simpa using hdep) 1).trans hn1_le
    · rw [isFauxDet_iff]; intro A _ _
      have hnot := deterministicFindOne'_no_adv (n := n)
        (A.eval (deterministicFindOne' (n := n)).eval)
      rw [advSuccessProb_eq, RandDTree.dist_ofDTree, PMF.toOuterMeasure_pure_apply]
      rw [Set.mem_ofPred_eq, ite_eq_right hnot, ENNReal.toReal_zero]; positivity
    · intro b enc; rw [isQuantumFauxDet_iff]; intro W _ m _ 𝒬
      rw [qAdvExpectedSuccessProb_eq]
      have hzero : ∀ T : DTree (Fin n) Bool (Fin n),
          ((RandDTree.ofDTree (deterministicFindOne' (n := n))).dist T).toReal *
            qAdvSuccessProb (findOneRel n) enc 𝒬 T = 0 := fun T => by
        by_cases hT : T = deterministicFindOne'
        · subst hT
          have hprob : qAdvSuccessProb (findOneRel n) enc 𝒬 deterministicFindOne' = 0 := by
            rw [qAdvSuccessProb_eq]
            exact Finset.sum_eq_zero fun p _ => by simp [deterministicFindOne'_no_adv p.1]
          simp [hprob]
        · simp [RandDTree.dist_ofDTree, PMF.pure_apply, hT]
      simp_rw [hzero]; simp only [tsum_zero]; positivity

/-! ### Part 4: Theorem 22, Corollary 24, and Theorem 5 -/

/-- **Theorem 22**: there exists `t₀ ≥ 1` such that for any search problem `S` with verifier of
depth `v`, randomized solver `R` of depth `r` and error at most `1/3`, and any `t ≥ t₀`, there
exists a faux-deterministic algorithm `ℱ` of depth at most `(r + v) * t` that is simultaneously:
- `(2^{√t / 4}, 2^{-√t / 4})`-secure against classical adversaries, and
- `(2^{√t / 8 - 1}, 2^{-√t / 8})`-secure against quantum adversaries (for any output encoding). -/
theorem theorem_22 : ∃ t₀ : ℕ, 1 ≤ t₀ ∧
    ∀ (n v r : ℕ) {O : Type*} (S : SearchRel n O) (R : RandDTree (Fin n) Bool O),
      HasVerifierDepth S v → R.maxDepth ≤ r → IsRandSolver S (1 / 3) R →
      ∀ t : ℕ, t₀ ≤ t →
        ∃ ℱ : RandDTree (Fin n) Bool O,
          ℱ.maxDepth ≤ (r + v) * t ∧
          IsFauxDet S ((2 : ℝ) ^ (Real.sqrt (t : ℝ) / 4))
            ((2 : ℝ) ^ (-(Real.sqrt (t : ℝ) / 4))) ℱ ∧
          ∀ (b : ℕ) (enc : O → XorReg b),
            IsQuantumFauxDet S enc ((2 : ℝ) ^ (Real.sqrt (t : ℝ) / 8 - 1))
              ((2 : ℝ) ^ (-(Real.sqrt (t : ℝ) / 8))) ℱ := by
  classical
  obtain ⟨t₀, ht₀_pos, hfind⟩ := findOne_simul_cor
  refine ⟨t₀, ht₀_pos, fun n v r O S R hV hr hR t ht => ?_⟩
  let m : ℕ := 12 * n + 12
  have _ : NeZero m := ⟨by omega⟩
  obtain ⟨Ts, hsupp, hgood⟩ := lemma_23_exists_tuple S R hR
  have hTs_depth : ∀ i : Fin m, (Ts i).depth ≤ r := fun i =>
    le_trans ((RandDTree.maxDepth_le_iff R).mp le_rfl (Ts i) (hsupp i)) hr
  have hV' := hasVerifierDepth_iff.mp hV
  let Vs : O → DTree (Fin n) Bool Bool := fun y => Classical.choose (hV' y)
  have hVs_depth : ∀ y : O, (Vs y).depth ≤ v := fun y => (Classical.choose_spec (hV' y)).1
  have hVs_eval : ∀ y : O, ∀ x ∈ S.dom, (Vs y).eval x = true ↔ S x y := fun y =>
    (Classical.choose_spec (hV' y)).2
  obtain ⟨𝒯₀, h𝒯₀_depth, h𝒯₀_cl, h𝒯₀_qu⟩ := hfind m t ht
  let ℱ := composeRandTree Ts Vs hTs_depth hVs_depth 𝒯₀
  refine ⟨ℱ, ?_, ?_, ?_⟩
  · have h1 := maxDepth_composeRandTree_le Ts Vs hTs_depth hVs_depth 𝒯₀
    have : 𝒯₀.maxDepth * (r + v) + r ≤ (𝒯₀.maxDepth + 1) * (r + v) := by
      calc 𝒯₀.maxDepth * (r + v) + r ≤ 𝒯₀.maxDepth * (r + v) + (r + v) := by omega
        _ = (𝒯₀.maxDepth + 1) * (r + v) := by ring
    have h3 : (𝒯₀.maxDepth + 1) * (r + v) ≤ t * (r + v) := Nat.mul_le_mul_right (r + v) h𝒯₀_depth
    linarith [show t * (r + v) = (r + v) * t by ring]
  · exact theorem_22_classical S Ts Vs hTs_depth hVs_depth hVs_eval hgood 𝒯₀ _ _ h𝒯₀_cl
  · intro b enc
    have hqu := theorem_22_quantum S Ts Vs hTs_depth hVs_depth hVs_eval hgood 𝒯₀ _ _
      (h𝒯₀_qu m (encIdx m)) b enc
    have hdiv : (2 : ℝ) ^ (Real.sqrt (t : ℝ) / 8) / 2 =
        (2 : ℝ) ^ (Real.sqrt (t : ℝ) / 8 - 1) := by
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num),
        Real.rpow_one, div_eq_mul_inv]
    rwa [hdiv] at hqu

private lemma isPolyLog_add_mul {v r t : ℕ → ℕ}
    (hv : IsPolyLog v) (hr : IsPolyLog r) (ht : IsPolyLog t) :
    IsPolyLog (fun n => (r n + v n) * t n) := by
  rw [isPolyLog_iff] at hv hr ht ⊢
  obtain ⟨Cv, kv, hCv0, hv_ev⟩ := hv
  obtain ⟨Cr, kr, hCr0, hr_ev⟩ := hr
  obtain ⟨Ct, kt, hCt0, ht_ev⟩ := ht
  let k : ℕ := max kv kr
  refine ⟨(Cr + Cv) * Ct, k + kt, by positivity, ?_⟩
  have hlog_ge : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ Real.log (n : ℝ) := by
    rw [Filter.eventually_atTop]
    refine ⟨Nat.ceil (Real.exp 1) + 1, fun n hn => ?_⟩
    have hceil : Real.exp 1 ≤ (Nat.ceil (Real.exp 1) : ℝ) := Nat.le_ceil _
    have hn' : (Nat.ceil (Real.exp 1) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith)
  filter_upwards [hv_ev, hr_ev, ht_ev, hlog_ge] with n hvn hrn htn hlog1
  have : 0 ≤ Real.log (n : ℝ) := by linarith
  have hpv : (Real.log (n : ℝ)) ^ kv ≤ (Real.log (n : ℝ)) ^ k :=
    pow_le_pow_right₀ hlog1 (le_max_left _ _)
  have hpr : (Real.log (n : ℝ)) ^ kr ≤ (Real.log (n : ℝ)) ^ k :=
    pow_le_pow_right₀ hlog1 (le_max_right _ _)
  have hsum : ((r n + v n : ℕ) : ℝ) ≤ (Cr + Cv) * (Real.log (n : ℝ)) ^ k := by
    push_cast
    calc (r n : ℝ) + (v n : ℝ)
        ≤ Cr * (Real.log (n : ℝ)) ^ kr + Cv * (Real.log (n : ℝ)) ^ kv := add_le_add hrn hvn
      _ ≤ Cr * (Real.log (n : ℝ)) ^ k + Cv * (Real.log (n : ℝ)) ^ k :=
          add_le_add (mul_le_mul_of_nonneg_left hpr hCr0) (mul_le_mul_of_nonneg_left hpv hCv0)
      _ = (Cr + Cv) * (Real.log (n : ℝ)) ^ k := by ring
  rw [Nat.cast_mul]
  calc ((r n + v n : ℕ) : ℝ) * (t n : ℝ)
      ≤ ((Cr + Cv) * (Real.log (n : ℝ)) ^ k) * (Ct * (Real.log (n : ℝ)) ^ kt) :=
        mul_le_mul hsum htn (Nat.cast_nonneg _) (by positivity)
    _ = (Cr + Cv) * Ct * (Real.log (n : ℝ)) ^ (k + kt) := by rw [pow_add]; ring

private lemma poly_eventually_le_quasiPoly' {q : ℕ → ℝ} (hq : IsQuasiPolyLower q) :
    IsSuperPoly q := by
  rw [isQuasiPolyLower_iff] at hq
  obtain ⟨δ, C, hδ, hC, hq_ev⟩ := hq
  rw [isSuperPoly_iff]; intro p hp
  rw [isPoly_iff] at hp; obtain ⟨C₀, c, _, hp_ev⟩ := hp
  have hlog_top : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hB : Filter.Eventually (fun n : ℕ => ((c : ℝ) + 1) / (C * Real.log 2) ≤
      (Real.log (n : ℝ)) ^ δ) Filter.atTop :=
    ((tendsto_rpow_atTop hδ).comp hlog_top).eventually_ge_atTop _
  filter_upwards [hq_ev, hp_ev, hB, tendsto_natCast_atTop_atTop.eventually_ge_atTop C₀,
    Filter.eventually_ge_atTop 3] with n hqn hpn hBn hC0n hn3
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hClog2 : 0 < C * Real.log 2 := mul_pos hC (Real.log_pos (by norm_num))
  have hexp_le : ((c : ℝ) + 1) * Real.log (n : ℝ) ≤
      (C * (Real.log (n : ℝ)) ^ (1 + δ)) * Real.log 2 := by
    have h1 : (c : ℝ) + 1 ≤ C * Real.log 2 * (Real.log (n : ℝ)) ^ δ :=
      ((div_le_iff₀ hClog2).mp hBn).trans_eq (by ring)
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hlog_pos)
    have hrp : (Real.log (n : ℝ)) ^ (1 + δ) = Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ δ := by
      rw [Real.rpow_add hlog_pos, Real.rpow_one]
    linarith [h2, show (C * (Real.log (n : ℝ)) ^ (1 + δ)) * Real.log 2 =
      (C * Real.log 2 * (Real.log (n : ℝ)) ^ δ) * Real.log (n : ℝ) by rw [hrp]; ring]
  have hpn' : p n ≤ (n : ℝ) ^ (c + 1) := by
    calc p n ≤ C₀ * (n : ℝ) ^ c := hpn
      _ ≤ (n : ℝ) * (n : ℝ) ^ c := mul_le_mul_of_nonneg_right hC0n (by positivity)
      _ = (n : ℝ) ^ (c + 1) := by rw [pow_succ, mul_comm]
  have hn_pow : (n : ℝ) ^ (c + 1) = Real.exp (((c : ℝ) + 1) * Real.log (n : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn_pos]; push_cast; ring_nf
  have h2_pow : (2 : ℝ) ^ (C * (Real.log (n : ℝ)) ^ (1 + δ)) =
      Real.exp ((C * (Real.log (n : ℝ)) ^ (1 + δ)) * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf
  calc p n ≤ (n : ℝ) ^ (c + 1) := hpn'
    _ = Real.exp (((c : ℝ) + 1) * Real.log (n : ℝ)) := hn_pow
    _ ≤ Real.exp ((C * (Real.log (n : ℝ)) ^ (1 + δ)) * Real.log 2) := Real.exp_le_exp.mpr hexp_le
    _ = (2 : ℝ) ^ (C * (Real.log (n : ℝ)) ^ (1 + δ)) := h2_pow.symm
    _ ≤ q n := hqn

/-- **Corollary 24 (Quasi-polynomial / negligible form)**: for every `S ∈ FNP ∩ FBPP` and every
`ε > 0`, there is a `polylog(n)`-depth family `ℱ` that is eventually `(q(n), ε'(n))`-secure both
classically and quantumly (for every output encoding), with `IsQuasiPolyLower q` and
`IsNegligible ε'`. -/
theorem cor_24_quasipoly {O : ℕ → Type*} (S : SearchFamily O) (hFNP : InFNP S) (hFBPP : InFBPP S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ → ℕ) (ℱ : ∀ n, RandDTree (Fin n) Bool (O n)) (q ε' : ℕ → ℝ),
      IsPolyLog d ∧ (∀ n, (ℱ n).maxDepth ≤ d n) ∧
      IsQuasiPolyLower q ∧ IsNegligible ε' ∧
      (∀ᶠ n in Filter.atTop, IsFauxDet (S n) (q n) (ε' n) (ℱ n)) ∧
      (∀ (b : ℕ → ℕ) (enc : ∀ n, O n → XorReg (b n)),
        ∀ᶠ n in Filter.atTop, IsQuantumFauxDet (S n) (enc n) (q n) (ε' n) (ℱ n)) := by
  classical
  obtain ⟨v, hv_poly, hv_depth⟩ := inFNP_iff.mp hFNP
  obtain ⟨r, R, hr_poly, hR_spec⟩ := inFBPP_iff.mp hFBPP
  obtain ⟨t₀, _, h22⟩ := theorem_22
  let t : ℕ → ℕ := fun n => Nat.ceil ((Real.log (n : ℝ)) ^ (2 + ε))
  let d : ℕ → ℕ := fun n => (r n + v n) * t n
  let fallback : ∀ n, O n := fun n =>
    let T₀ := Classical.choose (R n).dist.support_nonempty
    let rec pickLeaf : DTree (Fin n) Bool (O n) → O n
      | .leaf o => o
      | .node _ k => pickLeaf (k false)
    pickLeaf T₀
  let ℱ : ∀ n, RandDTree (Fin n) Bool (O n) := fun n =>
    if h : t₀ ≤ t n then
      Classical.choose (h22 n (v n) (r n) (S n) (R n) (hv_depth n) (hR_spec n).1 (hR_spec n).2
        (t n) h)
    else RandDTree.ofDTree (DTree.leaf (fallback n))
  let q : ℕ → ℝ := fun n => (2 : ℝ) ^ (Real.sqrt (t n : ℝ) / 8 - 1)
  let ε' : ℕ → ℝ := fun n => (2 : ℝ) ^ (-(Real.sqrt (t n : ℝ) / 8))
  have hlog_ge_one : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ Real.log (n : ℝ) := by
    rw [Filter.eventually_atTop]
    refine ⟨Nat.ceil (Real.exp 1) + 1, fun n hn => ?_⟩
    have hceil : Real.exp 1 ≤ (Nat.ceil (Real.exp 1) : ℝ) := Nat.le_ceil _
    have hn' : (Nat.ceil (Real.exp 1) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith)
  have ht_polylog : IsPolyLog t := by
    rw [isPolyLog_iff]; refine ⟨2, Nat.ceil (2 + ε), by norm_num, ?_⟩
    filter_upwards [hlog_ge_one] with n hn
    have hpow_le : (Real.log (n : ℝ)) ^ (2 + ε) ≤ (Real.log (n : ℝ)) ^ (Nat.ceil (2 + ε) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn (Nat.le_ceil _)
    have hceil : (t n : ℝ) < (Real.log (n : ℝ)) ^ (2 + ε) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hpow_ge1 : 1 ≤ (Real.log (n : ℝ)) ^ (Nat.ceil (2 + ε)) := one_le_pow₀ hn
    rw [Real.rpow_natCast] at hpow_le; linarith
  have hd_polylog : IsPolyLog d := isPolyLog_add_mul hv_poly hr_poly ht_polylog
  have hdepth : ∀ n, (ℱ n).maxDepth ≤ d n := fun n => by
    dsimp only [ℱ, d]; split_ifs with h
    · exact (Classical.choose_spec (h22 n (v n) (r n) (S n) (R n) (hv_depth n)
        (hR_spec n).1 (hR_spec n).2 (t n) h)).1
    · simp [RandDTree.maxDepth_ofDTree]
  have hsqrt_t : ∀ᶠ n : ℕ in Filter.atTop,
      (Real.log (n : ℝ)) ^ (1 + ε / 2) ≤ Real.sqrt (t n : ℝ) := by
    filter_upwards [hlog_ge_one] with n hn
    have hlog0 : 0 ≤ Real.log (n : ℝ) := by linarith
    have hsq : ((Real.log (n : ℝ)) ^ (1 + ε / 2)) ^ 2 ≤ (t n : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0]
      have hmul : (1 + ε / 2) * ((2 : ℕ) : ℝ) = 2 + ε := by push_cast; ring
      rw [hmul]; exact Nat.le_ceil _
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (Real.log (n : ℝ)) ^ (1 + ε / 2))]
    exact Real.sqrt_le_sqrt hsq
  have hq_quasi : IsQuasiPolyLower q := by
    rw [isQuasiPolyLower_iff]; refine ⟨ε / 2, 1 / 16, by linarith, by norm_num, ?_⟩
    have hbig : ∀ᶠ n : ℕ in Filter.atTop, 16 ≤ (Real.log (n : ℝ)) ^ (1 + ε / 2) := by
      have hlog_atTop : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      exact ((tendsto_rpow_atTop (by linarith : 0 < 1 + ε / 2)).comp hlog_atTop).eventually_ge_atTop
        16
    filter_upwards [hsqrt_t, hbig] with n hn h16
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have ht_tendsto : Filter.Tendsto t Filter.atTop Filter.atTop := by
    have hlog_atTop : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hrpow_atTop := (tendsto_rpow_atTop (by linarith : 0 < 2 + ε)).comp hlog_atTop
    rw [Filter.tendsto_atTop_atTop] at hrpow_atTop ⊢
    intro b; obtain ⟨N, hN⟩ := hrpow_atTop (b : ℝ)
    exact ⟨N, fun n hn => Nat.cast_le.mp ((hN n hn).trans (Nat.le_ceil _))⟩
  have hε_neg : IsNegligible ε' := by
    rw [isNegligible_iff]; intro c
    have hlog_atTop : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hhalf_atTop := (tendsto_rpow_atTop (by linarith : 0 < ε / 2)).comp hlog_atTop
    have hbig := hhalf_atTop.eventually_ge_atTop (8 * ((c : ℝ) / Real.log 2))
    have hn_pos : ∀ᶠ n : ℕ in Filter.atTop, (0 : ℝ) < (n : ℝ) :=
      Filter.eventually_atTop.mpr ⟨1, fun n hn => by exact_mod_cast hn⟩
    filter_upwards [hlog_ge_one, hsqrt_t, hbig, hn_pos] with n hlog1 hsq hge hn0
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog0 : 0 ≤ Real.log (n : ℝ) := by linarith
    have hexp_ge : ((c : ℝ) / Real.log 2) * Real.log (n : ℝ) ≤ Real.sqrt (t n : ℝ) / 8 := by
      have h1 : 8 * ((c : ℝ) / Real.log 2) * Real.log (n : ℝ) ≤
          (Real.log (n : ℝ)) ^ (ε / 2) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right hge hlog0
      have h2 : (Real.log (n : ℝ)) ^ (ε / 2) * Real.log (n : ℝ) =
          (Real.log (n : ℝ)) ^ (1 + ε / 2) := by
        conv_rhs => rw [add_comm, Real.rpow_add (by linarith), Real.rpow_one]
      linarith
    have hle1 : ε' n ≤ (2 : ℝ) ^ (-(((c : ℝ) / Real.log 2) * Real.log (n : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hrhs : (2 : ℝ) ^ (-(((c : ℝ) / Real.log 2) * Real.log (n : ℝ))) =
        (n : ℝ) ^ (-(c : ℤ)) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      have hmul : Real.log 2 * -((c : ℝ) / Real.log 2 * Real.log (n : ℝ)) =
          Real.log (n : ℝ) * ((-(c : ℤ) : ℤ) : ℝ) := by
        push_cast; field_simp
      rw [hmul, ← Real.rpow_def_of_pos hn0, Real.rpow_intCast]
    exact hle1.trans_eq hrhs
  refine ⟨d, ℱ, q, ε', hd_polylog, hdepth, hq_quasi, hε_neg, ?_, ?_⟩
  · filter_upwards [ht_tendsto.eventually_ge_atTop t₀] with n ht
    dsimp only [ℱ]; simp only [ht, ↓reduceDIte]
    have hspec := (Classical.choose_spec (h22 n (v n) (r n) (S n) (R n) (hv_depth n)
      (hR_spec n).1 (hR_spec n).2 (t n) ht)).2.1
    have hq_le : q n ≤ (2 : ℝ) ^ (Real.sqrt (t n : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith [Real.sqrt_nonneg (t n : ℝ)])
    have hε_le : (2 : ℝ) ^ (-(Real.sqrt (t n : ℝ) / 4)) ≤ ε' n :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith [Real.sqrt_nonneg (t n : ℝ)])
    exact isFauxDet_mono hspec hq_le hε_le
  · intro b enc
    filter_upwards [ht_tendsto.eventually_ge_atTop t₀] with n ht
    dsimp only [ℱ]; simp only [ht, ↓reduceDIte]
    exact (Classical.choose_spec (h22 n (v n) (r n) (S n) (R n) (hv_depth n)
      (hR_spec n).1 (hR_spec n).2 (t n) ht)).2.2 (b n) (enc n)

/-- **Corollary 24**: every search problem `S` in `FNP ∩ FBPP` belongs to both `FauxP` and `QFauxP`
(for any polynomial output encoding). -/
theorem cor_24 {O : ℕ → Type*} (S : SearchFamily O) (hFNP : InFNP S) (hFBPP : InFBPP S) :
    InFauxP S ∧ ∀ (b : ℕ → ℕ) (enc : ∀ n, O n → XorReg (b n)), InQFauxP b enc S := by
  obtain ⟨d, ℱ, q, ε', hd, hdepth, hq, hε, hcl, hqu⟩ :=
    cor_24_quasipoly S hFNP hFBPP (by norm_num : (0 : ℝ) < 1)
  have hsuper := isSuperPoly_iff.mp (poly_eventually_le_quasiPoly' hq)
  refine ⟨inFauxP_iff.mpr ⟨d, ℱ, hd, hdepth, fun p hp => ⟨ε', hε, ?_⟩⟩, fun b enc =>
    inQFauxP_iff.mpr ⟨d, ℱ, hd, hdepth, fun p hp => ⟨ε', hε, ?_⟩⟩⟩
  · filter_upwards [hsuper p hp, hcl] with n hpn hcn
    exact isFauxDet_mono hcn hpn le_rfl
  · filter_upwards [hsuper p hp, hqu b enc] with n hpn hqn
    exact isQuantumFauxDet_mono hqn hpn le_rfl

/-- **Theorem 5 (Faux derandomization)**: every search problem in `FNP ∩ FBPP` has a
classical- and quantum-secure faux-deterministic algorithm (`FNP ∩ FBPP ⊆ FauxP ∩ QFauxP`). -/
theorem theorem_5 {O : ℕ → Type*} (S : SearchFamily O) (hFNP : InFNP S) (hFBPP : InFBPP S) :
    InFauxP S ∧ ∀ (b : ℕ → ℕ) (enc : ∀ n, O n → XorReg (b n)), InQFauxP b enc S :=
  cor_24 S hFNP hFBPP

/-- **Theorem 5 (Quantitative form for all `t : ℕ`)**: there exists a constant `C > 0` such that
for any `S` with verifier depth `v`, randomized solver `R` of depth `r` and error `≤ 1/3`, and any
`t : ℕ`, there is a faux-deterministic algorithm `ℱ` of depth `≤ C * (r + v) * t` that is
`(2^{√t / 4}, 2^{-√t / 4})`-classical-secure and `(2^{√t / 8 - 1}, 2^{-√t / 8})`-quantum-secure.
-/
theorem theorem_5_quantitative : ∃ C : ℕ, 0 < C ∧
    ∀ (n v r : ℕ) {O : Type*} (S : SearchRel n O) (R : RandDTree (Fin n) Bool O),
      HasVerifierDepth S v → R.maxDepth ≤ r → IsRandSolver S (1 / 3) R →
      ∀ t : ℕ,
        ∃ ℱ : RandDTree (Fin n) Bool O,
          ℱ.maxDepth ≤ C * (r + v) * t ∧
          IsFauxDet S ((2 : ℝ) ^ (Real.sqrt (t : ℝ) / 4))
            ((2 : ℝ) ^ (-(Real.sqrt (t : ℝ) / 4))) ℱ ∧
          ∀ (b : ℕ) (enc : O → XorReg b),
            IsQuantumFauxDet S enc ((2 : ℝ) ^ (Real.sqrt (t : ℝ) / 8 - 1))
              ((2 : ℝ) ^ (-(Real.sqrt (t : ℝ) / 8))) ℱ := by
  obtain ⟨t₀, ht₀_pos, h22⟩ := theorem_22
  refine ⟨t₀, ht₀_pos, fun n v r O S R hV hr hR t => ?_⟩
  by_cases ht0 : t = 0
  · subst ht0
    let T₀ := Classical.choose R.dist.support_nonempty
    let rec pickLeaf : DTree (Fin n) Bool O → O
      | .leaf o => o
      | .node _ k => pickLeaf (k false)
    let ℱ : RandDTree (Fin n) Bool O := RandDTree.ofDTree (DTree.leaf (pickLeaf T₀))
    refine ⟨ℱ, by simp [ℱ, RandDTree.maxDepth_ofDTree], ?_, ?_⟩
    · rw [isFauxDet_iff]; intro A _ _; simpa using advSuccessProb_le_one S ℱ A
    · intro b enc; rw [isQuantumFauxDet_iff]; intro W _ m _ 𝒬
      have hprob : qAdvExpectedSuccessProb S enc ℱ 𝒬 ≤ 1 := by
        rw [qAdvExpectedSuccessProb_eq]
        have hs : Summable fun T : DTree (Fin n) Bool O =>
            (ℱ.dist T).toReal * qAdvSuccessProb S enc 𝒬 T :=
          (summable_pmf_toReal ℱ.dist).of_nonneg_of_le
            (fun T => mul_nonneg ENNReal.toReal_nonneg (qAdvSuccessProb_nonneg _ _ _ _))
            (fun T => mul_le_of_le_one_right ENNReal.toReal_nonneg (qAdvSuccessProb_le_one _ _ _ _))
        calc ∑' T : DTree (Fin n) Bool O, (ℱ.dist T).toReal * qAdvSuccessProb S enc 𝒬 T
            ≤ ∑' T : DTree (Fin n) Bool O, (ℱ.dist T).toReal :=
              hs.tsum_le_tsum (fun T => mul_le_of_le_one_right ENNReal.toReal_nonneg
                (qAdvSuccessProb_le_one _ _ _ _)) (summable_pmf_toReal ℱ.dist)
          _ = 1 := tsum_pmf_toReal ℱ.dist
      simpa using hprob
  · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
    have hmul_ge : t₀ ≤ t₀ * t := Nat.le_mul_of_pos_right t₀ ht1
    obtain ⟨ℱ, hdepth, hcl, hqu⟩ := h22 n v r S R hV hr hR (t₀ * t) hmul_ge
    have hsqrt_le : Real.sqrt (t : ℝ) ≤ Real.sqrt ((t₀ * t : ℕ) : ℝ) := by
      apply Real.sqrt_le_sqrt; exact_mod_cast Nat.le_mul_of_pos_left t ht₀_pos
    refine ⟨ℱ, le_trans hdepth (by rw [show (r + v) * (t₀ * t) = t₀ * (r + v) * t by ring]),
      ?_, ?_⟩
    · exact isFauxDet_mono hcl
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    · intro b enc
      exact isQuantumFauxDet_mono (hqu b enc)
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))

/-! ### Part 5: Unconditional witnesses for `InFNP ∩ InFBPP` (`FIND1` and multi-output) -/

/-- The `1`-query verifier for `findOneOptRel n`: accepts `x ∈ dom(findOneOptRel n)` on candidate
`some i` iff `x i = true`, and always rejects `none`. -/
private def findOneOptVerifier (n : ℕ) : Option (Fin n) → DTree (Fin n) Bool Bool
  | none => DTree.leaf false
  | some i => DTree.dictator i

private lemma depth_findOneOptVerifier_le (n : ℕ) (y : Option (Fin n)) :
    (findOneOptVerifier n y).depth ≤ 1 := by
  cases y with
  | none => simp [findOneOptVerifier, DTree.depth_leaf]
  | some i => simp [findOneOptVerifier, DTree.dictator_def, DTree.depth_node, DTree.depth_leaf]

private lemma eval_findOneOptVerifier (n : ℕ) (y : Option (Fin n)) {x : BitString n}
    (hx : x ∈ (findOneOptRel n).dom) :
    (findOneOptVerifier n y).eval x = true ↔ findOneOptRel n x y := by
  cases y with
  | none =>
    simp [findOneOptVerifier, DTree.eval_leaf, findOneOptRel_iff]
  | some i =>
    rw [mem_dom_iff] at hx
    obtain ⟨_, hopt⟩ := hx
    rw [findOneOptRel_iff] at hopt
    obtain ⟨j, rfl, h1⟩ := hopt
    rw [findOneRel_iff] at h1
    simp [findOneOptVerifier, DTree.eval_dictator, findOneOptRel_iff, findOneRel_iff, h1.1]

private def mapOptTree {I A O₁ O₂ : Type*} (g : O₁ → O₂) : DTree I A O₁ → DTree I A O₂
  | .leaf o => .leaf (g o)
  | .node i k => .node i (fun a => mapOptTree g (k a))

private lemma eval_mapOptTree {I A O₁ O₂ : Type*} (g : O₁ → O₂) (T : DTree I A O₁)
    (x : I → A) : (mapOptTree g T).eval x = g (T.eval x) := by
  induction T with
  | leaf _ => rfl
  | node i _ ih => exact ih (x i)

private lemma depth_mapOptTree {I A O₁ O₂ : Type*} [Fintype A] (g : O₁ → O₂)
    (T : DTree I A O₁) : (mapOptTree g T).depth = T.depth := by
  induction T with
  | leaf _ => rfl
  | node i k ih => simp [mapOptTree, DTree.depth_node, ih]

/-- `findOneOptRel` has verifier depth `1` (and hence lies in `FNP`), and also lies in `FBPP`
(via `findOneOptRel_inFauxP` and `inFBPP_of_inFauxP`), providing a canonical non-total,
multi-output promise witness for `Theorem 22`, `Corollary 24`, and `Theorem 5`. -/
theorem findOneOptRel_inFNP_and_inFBPP :
    (∀ n, HasVerifierDepth (findOneOptRel n) 1) ∧
    InFNP findOneOptRel ∧
    InFBPP findOneOptRel ∧
    (∀ n, 1 ≤ n → ∃ x : BitString n, x ∉ (findOneOptRel n).dom) ∧
    (∀ m, 1 ≤ m → ∃ x₁ x₂ : BitString (2 * m),
      x₁ ∈ (findOneOptRel (2 * m)).dom ∧ x₂ ∈ (findOneOptRel (2 * m)).dom ∧
      ∀ y, ¬ (findOneOptRel (2 * m) x₁ y ∧ findOneOptRel (2 * m) x₂ y)) := by
  have hver : ∀ n, HasVerifierDepth (findOneOptRel n) 1 := fun n =>
    hasVerifierDepth_iff.mpr fun y =>
      ⟨findOneOptVerifier n y, depth_findOneOptVerifier_le n y,
        fun x hx => eval_findOneOptVerifier n y hx⟩
  have hpoly1 : IsPolyLog (fun _ => 1) :=
    isPolyLog_iff.mpr ⟨1, 0, zero_le_one, Filter.Eventually.of_forall fun _ => by simp⟩
  refine ⟨hver, inFNP_iff.mpr ⟨fun _ => 1, hpoly1, hver⟩,
    inFBPP_of_inFauxP findOneOptRel_inFauxP, ?_, ?_⟩
  · intro n _
    refine ⟨fun _ => false, ?_⟩
    rw [mem_dom_iff]
    rintro ⟨_, hopt⟩
    rw [findOneOptRel_iff] at hopt
    obtain ⟨i, rfl, hi⟩ := hopt
    rw [findOneRel_iff] at hi
    simp at hi
  · intro m hm
    let x₁ : BitString (2 * m) := fun i => decide (i.1 < m)
    let x₂ : BitString (2 * m) := fun i => !x₁ i
    have hwt1 : BitString.weight x₁ = m := by
      have hS1 : (Finset.univ.filter fun i : Fin (2 * m) => x₁ i = true) =
          Finset.univ.filter fun i : Fin (2 * m) => i.1 < m := by
        ext i; simp [x₁]
      rw [BitString.weight, hS1]
      exact (Finset.card_bij
        (s := Finset.univ.filter fun i : Fin (2 * m) => i.1 < m)
        (t := (Finset.univ : Finset (Fin m)))
        (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩,
          rfl⟩)).trans (by simp)
    have hwt2 : BitString.weight x₂ = m := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 * m)))) (p := fun i => x₁ i = true)
      have hneg : (Finset.univ.filter fun i : Fin (2 * m) => ¬ x₁ i = true) =
          Finset.univ.filter fun i : Fin (2 * m) => x₂ i = true := by
        ext i; simp [x₂]
      have hsum : BitString.weight x₁ + BitString.weight x₂ = 2 * m := by
        rw [BitString.weight, BitString.weight, ← hneg]
        simpa [Finset.card_fin] using hpart
      omega
    have hx₁_dom : x₁ ∈ (findOneOptRel (2 * m)).dom := by
      rw [mem_dom_iff]
      refine ⟨some ⟨0, by omega⟩, ?_⟩
      rw [findOneOptRel_iff]
      refine ⟨⟨0, by omega⟩, rfl, ?_⟩
      rw [findOneRel_iff]
      exact ⟨by omega, by simp [x₁]; omega⟩
    have hx₂_dom : x₂ ∈ (findOneOptRel (2 * m)).dom := by
      rw [mem_dom_iff]
      refine ⟨some ⟨m, by omega⟩, ?_⟩
      rw [findOneOptRel_iff]
      refine ⟨⟨m, by omega⟩, rfl, ?_⟩
      rw [findOneRel_iff]
      exact ⟨by omega, by simp [x₂, x₁]⟩
    refine ⟨x₁, x₂, hx₁_dom, hx₂_dom, ?_⟩
    intro y ⟨h1, h2⟩
    rw [findOneOptRel_iff] at h1 h2
    rcases h1 with ⟨i, rfl, hi⟩
    rcases h2 with ⟨j, hij, hj⟩
    cases hij
    rw [findOneRel_iff] at hi hj
    have : x₂ i = !x₁ i := rfl
    rw [hi.2, hj.2] at this
    cases this

/-- Unconditional non-total, multi-output promise witness for `Theorem 22` and
`theorem_5_quantitative` via `findOneOptRel 4` (`HasVerifierDepth` 1 and `2`-query randomized
solver with error `1/4 ≤ 1/3`). -/
theorem findOneOptRel_hasVerifierDepth_and_randSolver :
    ∃ (R : RandDTree (Fin 4) Bool (Option (Fin 4))),
      (∃ x : BitString 4, x ∉ (findOneOptRel 4).dom) ∧
      (∃ x₁ x₂ : BitString 4,
        x₁ ∈ (findOneOptRel 4).dom ∧ x₂ ∈ (findOneOptRel 4).dom ∧
        ∀ y, ¬ (findOneOptRel 4 x₁ y ∧ findOneOptRel 4 x₂ y)) ∧
      HasVerifierDepth (findOneOptRel 4) 1 ∧
      R.maxDepth ≤ 2 ∧
      IsRandSolver (findOneOptRel 4) (1 / 3) R := by
  let _ : NeZero 4 := ⟨by omega⟩
  let f : DTree (Fin 4) Bool (Fin 4) → DTree (Fin 4) Bool (Option (Fin 4)) := mapOptTree some
  let R : RandDTree (Fin 4) Bool (Option (Fin 4)) :=
    { dist := PMF.map f (findOneRandSampler 4 2).dist
      bddDepth := ⟨2, by
        rintro _ ⟨T, hT, rfl⟩
        rw [PMF.support_map] at hT
        obtain ⟨T', hT', rfl⟩ := hT
        change (mapOptTree some T').depth ≤ 2
        rw [depth_mapOptTree]
        exact le_trans ((RandDTree.maxDepth_le_iff _).mp le_rfl T' hT')
          (maxDepth_findOneRandSampler_le 4 2)⟩ }
  obtain ⟨hver, _, _, hntot, hdisj⟩ := findOneOptRel_inFNP_and_inFBPP
  refine ⟨R, hntot 4 (by omega), hdisj 2 (by omega), hver 4, ?_, ?_⟩
  · rw [RandDTree.maxDepth_le_iff]
    intro T hT
    change T ∈ (PMF.map f (findOneRandSampler 4 2).dist).support at hT
    rw [PMF.support_map] at hT
    obtain ⟨T', hT', rfl⟩ := hT
    change (mapOptTree some T').depth ≤ 2
    rw [depth_mapOptTree]
    exact le_trans ((RandDTree.maxDepth_le_iff _).mp le_rfl T' hT')
      (maxDepth_findOneRandSampler_le 4 2)
  · rw [isRandSolver_iff]
    intro x hx
    rw [mem_dom_iff] at hx
    obtain ⟨_, hxrel⟩ := hx
    rw [findOneOptRel_iff] at hxrel
    obtain ⟨i, rfl, hi⟩ := hxrel
    rw [findOneRel_iff] at hi
    have hx_dom : x ∈ (findOneRel 4).dom := (mem_dom_findOneRel_iff (by omega)).mpr hi.1
    have hrand := isRandSolver_iff.mp (isRandSolver_findOneRandSampler 4 2) x hx_dom
    rw [RandDTree.errorProb_def] at hrand ⊢
    change ((PMF.map f (findOneRandSampler 4 2).dist).toOuterMeasure
      { T : DTree (Fin 4) Bool (Option (Fin 4)) | ¬ findOneOptRel 4 x (T.eval x) }).toReal ≤ 1 / 3
    rw [PMF.toOuterMeasure_map_apply]
    have hpre : f ⁻¹' { T : DTree (Fin 4) Bool (Option (Fin 4)) | ¬ findOneOptRel 4 x (T.eval x) } ⊆
        { T' : DTree (Fin 4) Bool (Fin 4) | ¬ findOneRel 4 x (T'.eval x) } := by
      intro T' hT' hrel
      apply hT'
      rw [findOneOptRel_iff]
      exact ⟨T'.eval x, eval_mapOptTree some T' x, hrel⟩
    have hmono :
        ((findOneRandSampler 4 2).dist.toOuterMeasure
          (f ⁻¹' { T : DTree (Fin 4) Bool (Option (Fin 4)) |
            ¬ findOneOptRel 4 x (T.eval x) })).toReal ≤
        ((findOneRandSampler 4 2).dist.toOuterMeasure
          { T' : DTree (Fin 4) Bool (Fin 4) | ¬ findOneRel 4 x (T'.eval x) }).toReal :=
      ENNReal.toReal_mono (by
        have h1 : (findOneRandSampler 4 2).dist.toOuterMeasure
            { T' : DTree (Fin 4) Bool (Fin 4) | ¬ findOneRel 4 x (T'.eval x) } ≤ 1 :=
          ((findOneRandSampler 4 2).dist.toOuterMeasure.mono (Set.subset_univ _)).trans_eq
            (by simp [PMF.toOuterMeasure_apply, PMF.tsum_coe])
        exact ne_top_of_le_ne_top ENNReal.one_ne_top h1)
        ((findOneRandSampler 4 2).dist.toOuterMeasure.mono hpre)
    exact hmono.trans (hrand.trans (by norm_num))

end Papers.lipics_ccc_2026_39

end

