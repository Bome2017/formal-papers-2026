module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Prashant Gokhale, Sarvagya
   Jain, Adam Kieżun, "Asymptotic Behavior of Iterated Sets of Remainders", arXiv:2609.24412,
   https://arxiv.org/abs/2609.24412. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2609_24412.CongruenceCriteria
public import Papers.arxiv_2609_24412.LengthCriteria

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Positivity

/-!
# Uniform Lower Bounds for Pierce and Engel Length Functions

Formalizes the factorial index $K(n) = \max\{k \ge 1 : k! < n\}$, the singleton tuple sets
$\mathcal{D}_P(j, j+1) = \{(2; 3, \ldots, j+1)\}$ and
$\mathcal{D}_E(j, 2) = \{(2; 2, \ldots, 2)\}$, and the uniform lower bounds on the Pierce and
Engel length functions $\mathcal{P}(n)$ and $\mathcal{E}(n)$ using standard Lean axioms.

## Main declarations

- **Factorial index $K(n)$**:
  - `Papers.arxiv_2609_24412.pierceFactorialIndex`,
    `Papers.arxiv_2609_24412.pierceFactorialIndex_def`,
    `Papers.arxiv_2609_24412.pierceFactorialIndex_eq_zero`,
    `Papers.arxiv_2609_24412.pierceFactorialIndex_zero`,
    `Papers.arxiv_2609_24412.pierceFactorialIndex_one`,
    `Papers.arxiv_2609_24412.one_le_pierceFactorialIndex`,
    `Papers.arxiv_2609_24412.factorial_pierceFactorialIndex_lt`,
    `Papers.arxiv_2609_24412.le_factorial_pierceFactorialIndex_succ`,
    `Papers.arxiv_2609_24412.le_pierceFactorialIndex_iff`,
    `Papers.arxiv_2609_24412.pierceFactorialIndex_mono`,
    `Papers.arxiv_2609_24412.five_le_pierceFactorialIndex`,
    `Papers.arxiv_2609_24412.tendsto_pierceFactorialIndex_atTop`.
- **Pierce length lower bounds**:
  - `Papers.arxiv_2609_24412.pierceData_succ_eq_singleton`,
    `Papers.arxiv_2609_24412.tupleMod_range'_two`,
    `Papers.arxiv_2609_24412.pierceLength_ge_of_factorial_lt`,
    `Papers.arxiv_2609_24412.pierceFactorialIndex_sub_one_le_pierceLength`,
    `Papers.arxiv_2609_24412.tendsto_pierceFactorialIndex_sub_one_div`,
    `Papers.arxiv_2609_24412.eventually_pierceLength_ge_asymptotic`,
    `Papers.arxiv_2609_24412.exists_isLittleO_pierceLength_ge`.
- **Engel length lower bounds**:
  - `Papers.arxiv_2609_24412.engelData_two_eq_singleton`,
    `Papers.arxiv_2609_24412.tupleMod_replicate_two`,
    `Papers.arxiv_2609_24412.engelLength_ge_of_pow_lt`,
    `Papers.arxiv_2609_24412.engelLength_ge_floor_log_two`,
    `Papers.arxiv_2609_24412.log_two_sub_two_le_floor_log_two`.
- **Combined lower-bound theorem**:
  - `Papers.arxiv_2609_24412.lower_bounds_length_functions`.

## Source correspondence

Corresponds to `paper_draft_limit_nonexistence.tex`:
- Section 1 and Section 6:
  `Papers.arxiv_2609_24412.pierceFactorialIndex`,
  `Papers.arxiv_2609_24412.pierceData_succ_eq_singleton`,
  `Papers.arxiv_2609_24412.pierceLength_ge_of_factorial_lt`,
  `Papers.arxiv_2609_24412.pierceFactorialIndex_sub_one_le_pierceLength`,
  `Papers.arxiv_2609_24412.tendsto_pierceFactorialIndex_sub_one_div`,
  `Papers.arxiv_2609_24412.eventually_pierceLength_ge_asymptotic`,
  `Papers.arxiv_2609_24412.exists_isLittleO_pierceLength_ge`,
  `Papers.arxiv_2609_24412.engelData_two_eq_singleton`,
  `Papers.arxiv_2609_24412.engelLength_ge_of_pow_lt`,
  `Papers.arxiv_2609_24412.engelLength_ge_floor_log_two`,
  `Papers.arxiv_2609_24412.log_two_sub_two_le_floor_log_two`,
  `Papers.arxiv_2609_24412.lower_bounds_length_functions`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_24412

open Asymptotics Filter Topology

/-!
### Factorial index $K(n)$
-/

/-- The factorial index $K(n) = \max \{k \ge 1 : k! < n\}$ for $n \ge 2$,
and $0$ for $n \le 1$. -/
def pierceFactorialIndex (n : ℕ) : ℕ :=
  if h : ((Finset.Icc 1 n).filter (fun k ↦ k.factorial < n)).Nonempty then
    ((Finset.Icc 1 n).filter (fun k ↦ k.factorial < n)).max' h
  else 0

/-- Definitional unfolding of `Papers.arxiv_2609_24412.pierceFactorialIndex`. -/
theorem pierceFactorialIndex_def (n : ℕ) :
    pierceFactorialIndex n =
      if h : ((Finset.Icc 1 n).filter (fun k ↦ k.factorial < n)).Nonempty then
        ((Finset.Icc 1 n).filter (fun k ↦ k.factorial < n)).max' h
      else 0 := by
  rfl

/-- For `n ≤ 1`, `pierceFactorialIndex n = 0`. -/
theorem pierceFactorialIndex_eq_zero {n : ℕ} (hn : n ≤ 1) : pierceFactorialIndex n = 0 := by
  rw [pierceFactorialIndex_def]
  split_ifs with h
  · exfalso
    obtain ⟨k, hk⟩ := h
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    have hfac : 1 ≤ k.factorial := Nat.factorial_pos k
    omega
  · rfl

/-- Evaluating `pierceFactorialIndex` at `0` gives `0`. -/
@[simp, grind =]
theorem pierceFactorialIndex_zero : pierceFactorialIndex 0 = 0 :=
  pierceFactorialIndex_eq_zero (by omega)

/-- Evaluating `pierceFactorialIndex` at `1` gives `0`. -/
@[simp, grind =]
theorem pierceFactorialIndex_one : pierceFactorialIndex 1 = 0 :=
  pierceFactorialIndex_eq_zero (by omega)

private theorem pierceFactorialSet_nonempty {n : ℕ} (hn : 2 ≤ n) :
    ((Finset.Icc 1 n).filter (fun k ↦ k.factorial < n)).Nonempty :=
  ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by simp; omega⟩⟩

/-- For `2 ≤ n`, `1 ≤ pierceFactorialIndex n`. -/
theorem one_le_pierceFactorialIndex {n : ℕ} (hn : 2 ≤ n) : 1 ≤ pierceFactorialIndex n := by
  rw [pierceFactorialIndex_def]
  split_ifs with h
  · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.max'_mem _ h)).1).1
  · exact absurd (pierceFactorialSet_nonempty hn) h

/-- For `2 ≤ n`, `(pierceFactorialIndex n)! < n`. -/
theorem factorial_pierceFactorialIndex_lt {n : ℕ} (hn : 2 ≤ n) :
    (pierceFactorialIndex n).factorial < n := by
  rw [pierceFactorialIndex_def]
  split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.max'_mem _ h)).2
  · exact absurd (pierceFactorialSet_nonempty hn) h

/-- For `2 ≤ n` and `1 ≤ k`, `k ≤ pierceFactorialIndex n` if and only if `k! < n`. -/
theorem le_pierceFactorialIndex_iff {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    k ≤ pierceFactorialIndex n ↔ k.factorial < n := by
  constructor
  · intro hle
    exact (Nat.factorial_le hle).trans_lt (factorial_pierceFactorialIndex_lt hn)
  · intro hlt
    rw [pierceFactorialIndex_def]
    split_ifs with h
    · refine Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk, ?_⟩, hlt⟩)
      exact (Nat.self_le_factorial k).trans hlt.le
    · exact absurd (pierceFactorialSet_nonempty hn) h

/-- For `2 ≤ n`, `n ≤ (pierceFactorialIndex n + 1)!`. -/
theorem le_factorial_pierceFactorialIndex_succ {n : ℕ} (hn : 2 ≤ n) :
    n ≤ (pierceFactorialIndex n + 1).factorial := by
  by_contra hlt
  have hle : pierceFactorialIndex n + 1 ≤ pierceFactorialIndex n :=
    (le_pierceFactorialIndex_iff hn (by omega)).mpr (not_le.mp hlt)
  omega

/-- `pierceFactorialIndex` is monotone. -/
theorem pierceFactorialIndex_mono : Monotone pierceFactorialIndex := by
  intro m n hmn
  by_cases hm : m ≤ 1
  · rw [pierceFactorialIndex_eq_zero hm]
    exact Nat.zero_le _
  · have hm2 : 2 ≤ m := by omega
    have hn2 : 2 ≤ n := hm2.trans hmn
    exact (le_pierceFactorialIndex_iff hn2 (one_le_pierceFactorialIndex hm2)).mpr
      ((factorial_pierceFactorialIndex_lt hm2).trans_le hmn)

/-- For `121 ≤ n`, `5 ≤ pierceFactorialIndex n`. -/
theorem five_le_pierceFactorialIndex {n : ℕ} (hn : 121 ≤ n) : 5 ≤ pierceFactorialIndex n := by
  refine (le_pierceFactorialIndex_iff (by omega) (by omega)).mpr ?_
  have h5 : Nat.factorial 5 = 120 := by decide
  omega

/-- `pierceFactorialIndex n → ∞` as `n → ∞`. -/
theorem tendsto_pierceFactorialIndex_atTop :
    Tendsto pierceFactorialIndex atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨(b + 1).factorial + 1, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := by
    have : 1 ≤ (b + 1).factorial := Nat.factorial_pos (b + 1)
    omega
  have hle : b + 1 ≤ pierceFactorialIndex n :=
    (le_pierceFactorialIndex_iff hn2 (by omega)).mpr (by omega)
  omega

/-!
### Pierce length lower bound
-/

private theorem getElem_add_sub_le_of_isChain_lt {L : List ℕ} (hchain : List.IsChain (· < ·) L)
    {i k : ℕ} (hik : i ≤ k) (hk : k < L.length) : L[i]'(hik.trans_lt hk) + (k - i) ≤ L[k]'hk := by
  induction k with
  | zero =>
    have hi : i = 0 := by omega
    subst hi
    simp
  | succ k ih =>
    rcases eq_or_lt_of_le hik with rfl | hlt
    · simp
    · have hik' : i ≤ k := Nat.le_of_lt_succ hlt
      have hk' : k < L.length := Nat.lt_of_succ_lt hk
      have h1 := ih hik' hk'
      have hstep : L[k]'hk' < L[k + 1]'hk := List.isChain_iff_getElem.mp hchain k hk
      omega

/-- For `1 ≤ j`, $\mathcal{D}_P(j, j+1)$ consists of the single tuple $(2; 3, 4, \ldots, j+1)$. -/
theorem pierceData_succ_eq_singleton {j : ℕ} (hj : 1 ≤ j) :
    pierceData j (j + 1) = {(2, List.range' 3 (j - 1))} := by
  ext ⟨p, qs⟩
  rw [mem_pierceData_iff hj, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨hp, hlen, hchain, hle⟩
    have hLlen : (p :: qs).length = j := by simp [hlen]; omega
    have hget : ∀ i (hi : i < (p :: qs).length), (p :: qs)[i]'hi = 2 + i := fun i hi ↦ by
      have hlo := getElem_add_sub_le_of_isChain_lt hchain (Nat.zero_le i) hi
      have hhi := getElem_add_sub_le_of_isChain_lt hchain (i := i) (k := j - 1)
        (by omega) (by omega)
      have hlast : (p :: qs)[j - 1]'(by omega) ≤ j + 1 := hle _ (List.getElem_mem _)
      have hp2 : 2 ≤ p := hp.two_le
      simp only [List.getElem_cons_zero, Nat.sub_zero] at hlo
      omega
    refine ⟨?_, ?_⟩
    · have h0 := hget 0 (by omega)
      simp only [List.getElem_cons_zero, Nat.add_zero] at h0
      exact h0
    · apply List.ext_getElem
      · simp [hlen]
      · intro k hk1 hk2
        have hk3 : k + 1 < (p :: qs).length := by simp; omega
        have := hget (k + 1) hk3
        simp only [List.getElem_cons_succ] at this
        rw [List.getElem_range']
        omega
  · rintro ⟨rfl, rfl⟩
    refine ⟨Nat.prime_two, by simp, ?_, ?_⟩
    · rw [List.isChain_iff_getElem]
      intro i hi
      rcases i with _ | i
      · simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getElem_range']
        omega
      · simp only [List.getElem_cons_succ, List.getElem_range']
        omega
    · intro q hq
      simp only [List.mem_cons, List.mem_range'] at hq
      rcases hq with rfl | ⟨k, hk, rfl⟩
      · omega
      · omega

/-- For `1 ≤ j`, the tuple modulus of $(2; 3, \ldots, j+1)$ equals $(j + 1)!$. -/
theorem tupleMod_range'_two {j : ℕ} (hj : 1 ≤ j) :
    tupleMod (2, List.range' 3 (j - 1)) = (j + 1).factorial := by
  induction j, hj using Nat.le_induction with
  | base => simp [Nat.factorial]
  | succ j hj ih =>
    have hsub : j + 1 - 1 = (j - 1) + 1 := by omega
    rw [hsub, List.range'_concat, tupleMod_concat, ih]
    have hadd : 3 + (j - 1) = j + 2 := by omega
    rw [one_mul, hadd, Nat.factorial_succ (j + 1), mul_comm]

/-- Uniform Pierce lower bound: if $j \ge 2$ and $(j + 3)! < n$, then
$\mathcal{P}(n) \ge j + 2$. -/
theorem pierceLength_ge_of_factorial_lt {j n : ℕ} (hj : 2 ≤ j) (hn : (j + 3).factorial < n) :
    j + 2 ≤ pierceLength n := by
  have hj1 : 1 ≤ j := by omega
  let d : ℕ × List ℕ := (2, List.range' 3 (j - 1))
  have hd_mem : d ∈ pierceData j (j + 1) := by
    rw [pierceData_succ_eq_singleton hj1, Finset.mem_singleton]
  have hmod_d : tupleMod d = (j + 1).factorial := tupleMod_range'_two hj1
  have hM_pos : 0 < tupleMod d := by
    rw [hmod_d]
    exact Nat.factorial_pos (j + 1)
  have hfac_eq : (j + 1).factorial * ((j + 2) * (j + 3)) = (j + 3).factorial := by
    rw [Nat.factorial_succ (j + 2), Nat.factorial_succ (j + 1)]
    ring
  have hlen_real :
      (tupleMod d : ℝ) < (n : ℝ) / ((((j + 1 : ℕ) : ℝ) + 1) * (((j + 1 : ℕ) : ℝ) + 2)) := by
    rw [hmod_d]
    have hden : (0 : ℝ) < (((j + 1 : ℕ) : ℝ) + 1) * (((j + 1 : ℕ) : ℝ) + 2) := by positivity
    rw [lt_div_iff₀ hden]
    have hmul : ((j + 1).factorial : ℝ) *
        ((((j + 1 : ℕ) : ℝ) + 1) * (((j + 1 : ℕ) : ℝ) + 2)) = ((j + 3).factorial : ℝ) := by
      have : (((j + 1 : ℕ) : ℝ) + 1) * (((j + 1 : ℕ) : ℝ) + 2) =
          (((j + 2) * (j + 3) : ℕ) : ℝ) := by
        push_cast
        ring
      rw [this, ← Nat.cast_mul, hfac_eq]
    rw [hmul]
    exact_mod_cast hn
  obtain ⟨r, hr_band, hr_mod⟩ :=
    exists_mem_pierceBandOpen_modEq (n := n) (t := j + 1) hM_pos hlen_real (pierceCoeff d * n)
  have hn_band : (j + 1) * (j + 1 + 2) ≤ n := by
    have h1 : j + 1 ≤ (j + 1).factorial := Nat.self_le_factorial (j + 1)
    have h2 : (j + 1) * (j + 3) ≤ (j + 1).factorial * ((j + 2) * (j + 3)) := by
      calc
        (j + 1) * (j + 3) = (j + 1) * (1 * (j + 3)) := by ring
        _ ≤ (j + 1).factorial * ((j + 2) * (j + 3)) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul_right (j + 3) (by omega))
    have h3 : (j + 1) * (j + 1 + 2) = (j + 1) * (j + 3) := by ring
    rw [hfac_eq] at h2
    omega
  have hr_S : r ∈ pierceRemainderSet n j :=
    (mem_pierceRemainderSet_iff_of_mem_pierceBandOpen hj1 le_rfl hn_band hr_band).mpr
      ⟨d, hd_mem, hr_mod⟩
  have hn_ge3 : 3 ≤ n := by
    have h5 : 120 ≤ (j + 3).factorial := by
      have h5' : Nat.factorial 5 = 120 := by decide
      rw [← h5']
      exact Nat.factorial_le (by omega)
    omega
  have hr_pos : 0 < r := by
    have hlo := (mem_pierceBandOpen_iff.mp hr_band).1
    by_contra hr0
    have hr' : r = 0 := by omega
    subst hr'
    simp at hlo
  exact pierceRemainderSet_nonempty_pos_imp_pierceLength_gt hn_ge3 hj1 ⟨r, hr_S, hr_pos⟩

/-- Explicit Pierce lower bound: for `121 ≤ n`, $K(n) - 1 \le \mathcal{P}(n)$. -/
theorem pierceFactorialIndex_sub_one_le_pierceLength {n : ℕ} (hn : 121 ≤ n) :
    pierceFactorialIndex n - 1 ≤ pierceLength n := by
  have h5 : 5 ≤ pierceFactorialIndex n := five_le_pierceFactorialIndex hn
  have hfac : (pierceFactorialIndex n - 3 + 3).factorial < n := by
    rw [Nat.sub_add_cancel (by omega)]
    exact factorial_pierceFactorialIndex_lt (by omega)
  have hge := pierceLength_ge_of_factorial_lt (j := pierceFactorialIndex n - 3) (by omega) hfac
  omega

/-!
### Elementary asymptotic analysis of $K(n) - 1$
-/

private theorem tendsto_log_div_self_atTop :
    Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) := by
  have hupper : Tendsto (fun x : ℝ ↦ 2 / Real.sqrt x) atTop (nhds 0) := by
    have hsqrt : Tendsto Real.sqrt atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨max 0 b ^ 2, fun x hx ↦ ?_⟩
      have hb : 0 ≤ max 0 b := le_max_left 0 b
      have h1 : max 0 b ≤ Real.sqrt x := by
        rw [← Real.sqrt_sq hb]
        exact Real.sqrt_le_sqrt hx
      exact (le_max_right 0 b).trans h1
    simpa using tendsto_const_nhds.div_atTop hsqrt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_nonneg (Real.log_nonneg hx) (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    have hlog : Real.log x ≤ 2 * Real.sqrt x := by
      have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs_pos
      rw [Real.log_sqrt hx_pos.le] at h1
      linarith
    have hdiv : Real.log x / x ≤ (2 * Real.sqrt x) / x :=
      div_le_div_of_nonneg_right hlog hx_pos.le
    have heq : (2 * Real.sqrt x) / x = 2 / Real.sqrt x := by
      have hs_ne : Real.sqrt x ≠ 0 := hs_pos.ne'
      rw [div_eq_div_iff hx_pos.ne' hs_ne]
      calc
        2 * Real.sqrt x * Real.sqrt x = 2 * (Real.sqrt x * Real.sqrt x) := by ring
        _ = 2 * x := by rw [Real.mul_self_sqrt hx_pos.le]
    rwa [heq] at hdiv

private theorem tendsto_log_div_log_add_one :
    Tendsto (fun x : ℝ ↦ Real.log x / Real.log (x + 1)) atTop (nhds 1) := by
  have hlower : Tendsto (fun x : ℝ ↦ 1 - 1 / x) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hlog1 : 1 ≤ Real.log x := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (he.le.trans hx)
    have hlogx1_ge1 : 1 ≤ Real.log (x + 1) :=
      hlog1.trans (Real.log_le_log hx_pos (by linarith))
    have hdiff : Real.log (x + 1) - Real.log x ≤ 1 / x := by
      rw [← Real.log_div (by linarith) hx_pos.ne']
      have h1 : (x + 1) / x = 1 + 1 / x := by field_simp
      rw [h1]
      have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / x by positivity)
      linarith
    have hfrac : (Real.log (x + 1) - Real.log x) / Real.log (x + 1) ≤ 1 / x := by
      calc
        (Real.log (x + 1) - Real.log x) / Real.log (x + 1)
            ≤ (1 / x) / Real.log (x + 1) := div_le_div_of_nonneg_right hdiff (by linarith)
        _ ≤ (1 / x) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hlogx1_ge1
        _ = 1 / x := div_one _
    have hsub : 1 - Real.log x / Real.log (x + 1) =
        (Real.log (x + 1) - Real.log x) / Real.log (x + 1) := by
      have hne : Real.log (x + 1) ≠ 0 := by linarith
      field_simp
    linarith
  · filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hlog_pos : 0 < Real.log (x + 1) := Real.log_pos (by linarith)
    exact (div_le_one hlog_pos).mpr (Real.log_le_log hx_pos (by linarith))

private theorem log_factorial_bounds {n : ℕ} (hn : 2 ≤ n) :
    let K : ℕ := pierceFactorialIndex n
    (K : ℝ) * (Real.log (K : ℝ) - 1) < Real.log (n : ℝ) ∧
      Real.log (n : ℝ) ≤ ((K : ℝ) + 1) * Real.log ((K : ℝ) + 1) := by
  intro K
  have hK1 : 1 ≤ K := one_le_pierceFactorialIndex hn
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
  have hfac_lt : K.factorial < n := factorial_pierceFactorialIndex_lt hn
  have hle_fac : n ≤ (K + 1).factorial := le_factorial_pierceFactorialIndex_succ hn
  constructor
  · have hexp : (K : ℝ) ^ K / (K.factorial : ℝ) ≤ Real.exp (K : ℝ) :=
      Real.pow_div_factorial_le_exp (K : ℝ) hK_pos.le K
    have hfac_pos : (0 : ℝ) < (K.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos K)
    have hpow_le : (K : ℝ) ^ K ≤ Real.exp (K : ℝ) * (K.factorial : ℝ) :=
      (div_le_iff₀ hfac_pos).mp hexp
    have hlog_le : Real.log ((K : ℝ) ^ K) ≤ Real.log (Real.exp (K : ℝ) * (K.factorial : ℝ)) :=
      Real.log_le_log (pow_pos hK_pos K) hpow_le
    rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hfac_pos.ne', Real.log_exp] at hlog_le
    have hlog_lt : Real.log (K.factorial : ℝ) < Real.log (n : ℝ) :=
      Real.log_lt_log hfac_pos (by exact_mod_cast hfac_lt)
    linarith
  · have hpow : n ≤ (K + 1) ^ (K + 1) := hle_fac.trans (Nat.factorial_le_pow (K + 1))
    have hpow_real : (n : ℝ) ≤ ((K : ℝ) + 1) ^ (K + 1) := by exact_mod_cast hpow
    have hlog := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hpow_real
    rw [Real.log_pow] at hlog
    simpa [Nat.cast_add, Nat.cast_one] using hlog

private theorem log_factorial_gt_nine_bounds {n : ℕ} (hn : 2 ≤ n)
    (hK : 9 ≤ pierceFactorialIndex n) :
    let K : ℕ := pierceFactorialIndex n
    let L : ℝ := Real.log (n : ℝ)
    2 < Real.log (K : ℝ) ∧ (K : ℝ) < L ∧ 9 < L ∧
      L ≤ ((K : ℝ) + 1) * Real.log (L + 1) := by
  intro K L
  have hbnd := log_factorial_bounds hn
  have he2 : Real.exp 2 < 9 := by
    have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    calc
      Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      _ < 3 * 3 := mul_lt_mul he he.le (Real.exp_pos 1) (by norm_num)
      _ = 9 := by norm_num
  have hK_real : (9 : ℝ) ≤ K := Nat.ofNat_le_cast.mpr hK
  have hlogK_gt2 : 2 < Real.log (K : ℝ) := by
    rw [← Real.log_exp 2]
    exact Real.log_lt_log (Real.exp_pos 2) (he2.trans_le hK_real)
  have hK_lt_L : (K : ℝ) < L := by
    have h1 : (K : ℝ) * 1 < (K : ℝ) * (Real.log (K : ℝ) - 1) :=
      mul_lt_mul_of_pos_left (by linarith) (by linarith)
    linarith [hbnd.1]
  have hL_gt9 : 9 < L := hK_real.trans_lt hK_lt_L
  have hL_le : L ≤ ((K : ℝ) + 1) * Real.log (L + 1) :=
    hbnd.2.trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by linarith) (by linarith)) (by linarith))
  exact ⟨hlogK_gt2, hK_lt_L, hL_gt9, hL_le⟩

/-- Asymptotic equivalence $(K(n) - 1) / (\log n / \log \log n) \to 1$ as $n \to \infty$. -/
theorem tendsto_pierceFactorialIndex_sub_one_div :
    Tendsto
      (fun n : ℕ ↦ ((pierceFactorialIndex n - 1 : ℕ) : ℝ) /
        (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))))
      atTop (nhds 1) := by
  let L : ℕ → ℝ := fun n ↦ Real.log (n : ℝ)
  let LL : ℕ → ℝ := fun n ↦ Real.log (L n)
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLL : Tendsto LL atTop atTop := Real.tendsto_log_atTop.comp hL
  have hlow_lim :
      Tendsto (fun n : ℕ ↦ LL n / Real.log (L n + 1) - 2 * (LL n / L n)) atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ LL n / Real.log (L n + 1)) atTop (nhds 1) :=
      tendsto_log_div_log_add_one.comp hL
    have h2 : Tendsto (fun n : ℕ ↦ 2 * (LL n / L n)) atTop (nhds 0) := by
      simpa using (tendsto_log_div_self_atTop.comp hL).const_mul (2 : ℝ)
    simpa using h1.sub h2
  have hhi_err :
      Tendsto (fun n : ℕ ↦ (Real.log (LL n) + Real.log 4 + 1) / LL n) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.log (LL n) / LL n) atTop (nhds 0) :=
      tendsto_log_div_self_atTop.comp hLL
    have h2 : Tendsto (fun n : ℕ ↦ (Real.log 4 + 1) / LL n) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hLL
    have heq : (fun n : ℕ ↦ (Real.log (LL n) + Real.log 4 + 1) / LL n) =
        fun n : ℕ ↦ Real.log (LL n) / LL n + (Real.log 4 + 1) / LL n := by
      ext n
      ring
    rw [heq]
    simpa using h1.add h2
  have hhi_lim :
      Tendsto (fun n : ℕ ↦ (1 - (Real.log (LL n) + Real.log 4 + 1) / LL n)⁻¹) atTop (nhds 1) := by
    have hsub : Tendsto (fun n : ℕ ↦ 1 - (Real.log (LL n) + Real.log 4 + 1) / LL n)
        atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hhi_err
    simpa using hsub.inv₀ one_ne_zero
  have hK9 : ∀ᶠ n : ℕ in atTop, 9 ≤ pierceFactorialIndex n :=
    tendsto_pierceFactorialIndex_atTop.eventually (eventually_ge_atTop 9)
  have herr_lt : ∀ᶠ n : ℕ in atTop, (Real.log (LL n) + Real.log 4 + 1) / LL n < 1 :=
    hhi_err.eventually (Iio_mem_nhds zero_lt_one)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhi_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 2, hK9] with n hn2 hK
    set K : ℕ := pierceFactorialIndex n
    obtain ⟨_, _, hL_gt9, hL_le⟩ := log_factorial_gt_nine_bounds hn2 hK
    have hLL_pos : 0 < LL n := Real.log_pos (by linarith)
    have hlogL1_pos : 0 < Real.log (L n + 1) := Real.log_pos (by linarith)
    have hK1_ge : L n / Real.log (L n + 1) ≤ (K : ℝ) + 1 := (div_le_iff₀ hlogL1_pos).mpr hL_le
    have hKm1_coe : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hKm1_ge : L n / Real.log (L n + 1) - 2 ≤ ((K - 1 : ℕ) : ℝ) := by linarith
    have hden_pos : 0 < L n / LL n := div_pos (by linarith) hLL_pos
    have hdiv := div_le_div_of_nonneg_right hKm1_ge hden_pos.le
    have hsimp : (L n / Real.log (L n + 1) - 2) / (L n / LL n) =
        LL n / Real.log (L n + 1) - 2 * (LL n / L n) := by
      have hL_ne : L n ≠ 0 := by linarith
      have hLL_ne : LL n ≠ 0 := hLL_pos.ne'
      have hlogL1_ne : Real.log (L n + 1) ≠ 0 := hlogL1_pos.ne'
      field_simp
    rwa [hsimp] at hdiv
  · filter_upwards [eventually_ge_atTop 2, hK9, herr_lt] with n hn2 hK herr
    have hbnd := log_factorial_bounds hn2
    set K : ℕ := pierceFactorialIndex n
    obtain ⟨hlogK_gt2, _, hL_gt9, hL_le⟩ := log_factorial_gt_nine_bounds hn2 hK
    have hK_real : (9 : ℝ) ≤ K := Nat.ofNat_le_cast.mpr hK
    have hLL_pos : 0 < LL n := Real.log_pos (by linarith)
    have hlogL1_pos : 0 < Real.log (L n + 1) := Real.log_pos (by linarith)
    have hL1_le_sq : L n + 1 ≤ L n ^ 2 := by nlinarith
    have hlogL1_le : Real.log (L n + 1) ≤ 2 * LL n := by
      have h1 := Real.log_le_log (by linarith) hL1_le_sq
      rw [Real.log_pow] at h1
      simpa using h1
    have hK_ge : L n / (4 * LL n) ≤ (K : ℝ) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * LL n)]
      have hK1_le_2K : (K : ℝ) + 1 ≤ 2 * (K : ℝ) := by linarith
      calc
        L n ≤ ((K : ℝ) + 1) * Real.log (L n + 1) := hL_le
        _ ≤ (2 * (K : ℝ)) * (2 * LL n) :=
          mul_le_mul hK1_le_2K hlogL1_le hlogL1_pos.le (by linarith)
        _ = (K : ℝ) * (4 * LL n) := by ring
    have hlogK_ge : LL n - Real.log 4 - Real.log (LL n) ≤ Real.log (K : ℝ) := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < L n / (4 * LL n)) hK_ge
      rw [Real.log_div (by linarith) (by positivity),
        Real.log_mul (by norm_num) hLL_pos.ne'] at h1
      linarith
    have hdenom_pos : 0 < 1 - (Real.log (LL n) + Real.log 4 + 1) / LL n := by linarith
    have hlogK_sub_ge :
        LL n * (1 - (Real.log (LL n) + Real.log 4 + 1) / LL n) ≤ Real.log (K : ℝ) - 1 := by
      have heq : LL n * (1 - (Real.log (LL n) + Real.log 4 + 1) / LL n) =
          LL n - Real.log 4 - Real.log (LL n) - 1 := by
        have hne : LL n ≠ 0 := hLL_pos.ne'
        field_simp
        ring
      linarith
    have hKm1_le_K : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      linarith
    have hK_le : (K : ℝ) ≤ L n / (Real.log (K : ℝ) - 1) :=
      (le_div_iff₀ (by linarith)).mpr hbnd.1.le
    have hden_pos : 0 < L n / LL n := div_pos (by linarith) hLL_pos
    calc
      ((K - 1 : ℕ) : ℝ) / (L n / LL n)
          ≤ (K : ℝ) / (L n / LL n) := div_le_div_of_nonneg_right hKm1_le_K hden_pos.le
      _ ≤ (L n / (Real.log (K : ℝ) - 1)) / (L n / LL n) :=
          div_le_div_of_nonneg_right hK_le hden_pos.le
      _ = LL n / (Real.log (K : ℝ) - 1) := by
          have hL_ne : L n ≠ 0 := by linarith
          have hLL_ne : LL n ≠ 0 := hLL_pos.ne'
          have hlogK_ne : Real.log (K : ℝ) - 1 ≠ 0 := by linarith
          field_simp
      _ ≤ LL n / (LL n * (1 - (Real.log (LL n) + Real.log 4 + 1) / LL n)) :=
          div_le_div_of_nonneg_left hLL_pos.le (mul_pos hLL_pos hdenom_pos) hlogK_sub_ge
      _ = (1 - (Real.log (LL n) + Real.log 4 + 1) / LL n)⁻¹ := by
          have hLL_ne : LL n ≠ 0 := hLL_pos.ne'
          have hd_ne : 1 - (Real.log (LL n) + Real.log 4 + 1) / LL n ≠ 0 := hdenom_pos.ne'
          field_simp

/-- Asymptotic Pierce lower bound in $\varepsilon$-form: for every $\varepsilon > 0$ and all
sufficiently large $n$,
$(1 - \varepsilon)\log n / \log \log n \le K(n) - 1 \le \mathcal{P}(n)$. -/
theorem eventually_pierceLength_ge_asymptotic :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (1 - ε) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ≤
        ((pierceFactorialIndex n - 1 : ℕ) : ℝ) ∧
      ((pierceFactorialIndex n - 1 : ℕ) : ℝ) ≤ (pierceLength n : ℝ) := by
  intro ε hε
  have hlim := tendsto_pierceFactorialIndex_sub_one_div.eventually
    (Ioi_mem_nhds (show 1 - ε < 1 by linarith))
  have hLL : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hLL_pos : ∀ᶠ n : ℕ in atTop, 0 < Real.log (Real.log (n : ℝ)) :=
    hLL.eventually (eventually_gt_atTop 0)
  filter_upwards [eventually_ge_atTop 121, hlim, hLL_pos] with n hn121 hgt hll
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hden_pos : 0 < Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) := div_pos hlog_pos hll
  refine ⟨(le_div_iff₀ hden_pos).mp hgt.le, ?_⟩
  exact_mod_cast pierceFactorialIndex_sub_one_le_pierceLength hn121

/-- Asymptotic Pierce lower bound in little-$o$ form: there exists $o(1)$ such that for all
sufficiently large $n$, $(1 - o(n))\log n / \log \log n \le K(n) - 1 \le \mathcal{P}(n)$. -/
theorem exists_isLittleO_pierceLength_ge :
    ∃ o : ℕ → ℝ, o =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ᶠ n : ℕ in atTop,
        (1 - o n) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ≤
          ((pierceFactorialIndex n - 1 : ℕ) : ℝ) ∧
        ((pierceFactorialIndex n - 1 : ℕ) : ℝ) ≤ (pierceLength n : ℝ) := by
  refine ⟨fun n ↦ 1 - ((pierceFactorialIndex n - 1 : ℕ) : ℝ) /
      (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))), ?_, ?_⟩
  · rw [Asymptotics.isLittleO_one_iff]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_pierceFactorialIndex_sub_one_div
  · have hLL : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hLL_pos : ∀ᶠ n : ℕ in atTop, 0 < Real.log (Real.log (n : ℝ)) :=
      hLL.eventually (eventually_gt_atTop 0)
    filter_upwards [eventually_ge_atTop 121, hLL_pos] with n hn121 hll
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hden_ne : Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ≠ 0 :=
      (div_pos hlog_pos hll).ne'
    refine ⟨?_, by exact_mod_cast pierceFactorialIndex_sub_one_le_pierceLength hn121⟩
    have heq : (1 - (1 - ((pierceFactorialIndex n - 1 : ℕ) : ℝ) /
        (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))))) *
        (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) =
        ((pierceFactorialIndex n - 1 : ℕ) : ℝ) := by
      field_simp
      ring
    exact heq.le

/-!
### Engel length lower bound
-/

/-- For `1 ≤ j`, $\mathcal{D}_E(j, 2)$ consists of the single tuple $(2; 2, \ldots, 2)$. -/
theorem engelData_two_eq_singleton {j : ℕ} (hj : 1 ≤ j) :
    engelData j 2 = {(2, List.replicate (j - 1) 2)} := by
  ext ⟨p, qs⟩
  rw [mem_engelData_iff hj, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨hp, hlen, hchain, hle⟩
    have hp2 : p = 2 := le_antisymm (hle p (by simp)) hp.two_le
    subst hp2
    refine ⟨rfl, List.eq_replicate_iff.mpr ⟨hlen, fun q hq ↦ ?_⟩⟩
    have hq_le : q ≤ 2 := hle q (List.mem_cons_of_mem 2 hq)
    have hq_ge : 2 ≤ q := (List.pairwise_cons.mp (List.isChain_iff_pairwise.mp hchain)).1 q hq
    omega
  · rintro ⟨rfl, rfl⟩
    refine ⟨Nat.prime_two, List.length_replicate, ?_, ?_⟩
    · rw [List.isChain_iff_getElem]
      intro i hi
      rcases i with _ | i <;> simp
    · intro q hq
      simp only [List.mem_cons, List.mem_replicate] at hq
      rcases hq with rfl | ⟨_, rfl⟩ <;> omega

/-- For `1 ≤ j`, the tuple modulus of $(2; 2, \ldots, 2)$ equals $2^j$. -/
theorem tupleMod_replicate_two {j : ℕ} (hj : 1 ≤ j) :
    tupleMod (2, List.replicate (j - 1) 2) = 2 ^ j := by
  rw [tupleMod_def, List.prod_replicate, ← pow_succ', Nat.sub_add_cancel hj]

/-- Uniform Engel lower bound: if $j \ge 2$ and $2^{j+1} < n$, then $\mathcal{E}(n) \ge j + 1$. -/
theorem engelLength_ge_of_pow_lt {j n : ℕ} (hj : 2 ≤ j) (hn : 2 ^ (j + 1) < n) :
    j + 1 ≤ engelLength n := by
  have hj1 : 1 ≤ j := by omega
  let e : ℕ × List ℕ := (2, List.replicate (j - 1) 2)
  have he_mem : e ∈ engelData j 2 := by
    rw [engelData_two_eq_singleton hj1, Finset.mem_singleton]
  have hmod_e : tupleMod e = 2 ^ j := tupleMod_replicate_two hj1
  have hM_pos : 0 < tupleMod e := by
    rw [hmod_e]
    positivity
  have hlen_real : (tupleMod e : ℝ) < (n : ℝ) / ((2 : ℝ) * ((2 : ℝ) - 1)) := by
    rw [hmod_e]
    have hpow : (2 : ℝ) ^ j * ((2 : ℝ) * ((2 : ℝ) - 1)) = ((2 ^ (j + 1) : ℕ) : ℝ) := by
      rw [pow_succ]
      push_cast
      ring
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < (2 : ℝ) * ((2 : ℝ) - 1))]
    rw [show ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j by push_cast; rfl, hpow]
    exact_mod_cast hn
  obtain ⟨r, hr_band, hr_mod⟩ :=
    exists_mem_engelBandOpen_modEq (n := n) (t := 2) le_rfl hM_pos hlen_real (engelCoeff e * n)
  have hn1 : 1 ≤ n := by
    have hpow_pos : 0 < 2 ^ (j + 1) := by positivity
    omega
  have hr_T : r ∈ engelRemainderSet n j :=
    (mem_engelRemainderSet_iff_of_mem_engelBandOpen hj1 le_rfl hn1 hr_band).mpr
      ⟨e, he_mem, hr_mod⟩
  have hr_pos : 0 < r := by
    have hlo := (mem_engelBandOpen_iff le_rfl).mp hr_band |>.1
    by_contra hr0
    have hr' : r = 0 := by omega
    subst hr'
    simp at hlo
  exact engelRemainderSet_nonempty_pos_imp_engelLength_gt ⟨r, hr_T, hr_pos⟩

/-- Explicit Engel lower bound: for `9 ≤ n`,
$\lfloor \log(n - 1) / \log 2 \rfloor \le \mathcal{E}(n)$. -/
theorem engelLength_ge_floor_log_two {n : ℕ} (hn : 9 ≤ n) :
    Nat.floor (Real.log ((n : ℝ) - 1) / Real.log 2) ≤ engelLength n := by
  set m : ℕ := Nat.floor (Real.log ((n : ℝ) - 1) / Real.log 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn1_ge8 : (8 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (9 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have hm3 : 3 ≤ m := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hlog2_pos]
    have h8 : ((3 : ℕ) : ℝ) * Real.log 2 = Real.log 8 := by
      rw [← Real.log_pow]
      norm_num
    rw [h8]
    exact Real.log_le_log (by norm_num) hn1_ge8
  have hpow_lt : 2 ^ m < n := by
    have hfloor_le : (m : ℝ) ≤ Real.log ((n : ℝ) - 1) / Real.log 2 :=
      Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le)
    have hmul : (m : ℝ) * Real.log 2 ≤ Real.log ((n : ℝ) - 1) :=
      (le_div_iff₀ hlog2_pos).mp hfloor_le
    rw [← Real.log_pow] at hmul
    have hle_sub : (2 : ℝ) ^ m ≤ (n : ℝ) - 1 :=
      (Real.log_le_log_iff (by positivity) (by linarith)).mp hmul
    have hlt_real : ((2 ^ m : ℕ) : ℝ) < (n : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hlt_real
  have hge := engelLength_ge_of_pow_lt (j := m - 1) (n := n) (by omega)
    (by rwa [Nat.sub_add_cancel (by omega)])
  omega

/-- Elementary comparison between $\log n / \log 2 - 2$ and
$\lfloor \log(n - 1) / \log 2 \rfloor$ for `2 ≤ n`. -/
theorem log_two_sub_two_le_floor_log_two {n : ℕ} (hn : 2 ≤ n) :
    Real.log (n : ℝ) / Real.log 2 - 2 ≤
      (Nat.floor (Real.log ((n : ℝ) - 1) / Real.log 2) : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn_real : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hle : (n : ℝ) ≤ 2 * ((n : ℝ) - 1) := by linarith
  have hlog_le : Real.log (n : ℝ) ≤ Real.log 2 + Real.log ((n : ℝ) - 1) := by
    calc
      Real.log (n : ℝ) ≤ Real.log (2 * ((n : ℝ) - 1)) := Real.log_le_log (by linarith) hle
      _ = Real.log 2 + Real.log ((n : ℝ) - 1) := Real.log_mul (by norm_num) (by linarith)
  have hdiv : Real.log (n : ℝ) / Real.log 2 - 1 ≤ Real.log ((n : ℝ) - 1) / Real.log 2 := by
    have h1 := div_le_div_of_nonneg_right hlog_le hlog2_pos.le
    rw [add_div, div_self hlog2_pos.ne'] at h1
    linarith
  have hlt_floor : Real.log ((n : ℝ) - 1) / Real.log 2 <
      (Nat.floor (Real.log ((n : ℝ) - 1) / Real.log 2) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  linarith

/-!
### Combined lower bounds for length functions
-/

/-- Uniform asymptotic and explicit lower bounds for the Pierce and Engel length functions:
for all sufficiently large $n$,
$\mathcal{P}(n) \ge K(n) - 1 \ge (1 - o(1)) \log n / \log \log n$ and
$\mathcal{E}(n) \ge \lfloor \log(n - 1) / \log 2 \rfloor \ge \log n / \log 2 - 2$. -/
theorem lower_bounds_length_functions :
    (∃ o : ℕ → ℝ, o =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ᶠ n : ℕ in atTop,
        (1 - o n) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) ≤
          ((pierceFactorialIndex n - 1 : ℕ) : ℝ) ∧
        ((pierceFactorialIndex n - 1 : ℕ) : ℝ) ≤ (pierceLength n : ℝ)) ∧
    (∀ᶠ n : ℕ in atTop,
      Real.log (n : ℝ) / Real.log 2 - 2 ≤
        (Nat.floor (Real.log ((n : ℝ) - 1) / Real.log 2) : ℝ) ∧
      (Nat.floor (Real.log ((n : ℝ) - 1) / Real.log 2) : ℝ) ≤ (engelLength n : ℝ)) := by
  refine ⟨exists_isLittleO_pierceLength_ge, ?_⟩
  filter_upwards [eventually_ge_atTop 9] with n hn
  exact ⟨log_two_sub_two_le_floor_log_two (by omega),
    by exact_mod_cast engelLength_ge_floor_log_two hn⟩

end Papers.arxiv_2609_24412
