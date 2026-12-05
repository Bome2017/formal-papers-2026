module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesper Larsson Träff, "Two Efficient
   Message-passing Exclusive Scan Algorithms", arXiv:2604.25667,
   https://arxiv.org/abs/2604.25667. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2604_25667.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Bitwise

/-!
# Algorithm 2: The Roughly Halving Exclusive Scan Algorithm

This module formalizes the roughly halving skip sequence, Algorithm 2 (`alg:adjustedexscan`), and
Proposition 2 (`thm:exscanadjusted`) from Section 3 of Jesper Larsson Träff, *"Two Efficient
Message-passing Exclusive Scan Algorithms"* (`arXiv:2604.25667`).

## Main definitions

* `Papers.arxiv_2604_25667.halvingSkip`: backward-recursive roughly halving skips `s_q = p`,
  `s_k = ⌈s_{k+1} / 2⌉` (`main.tex:720-722`).
* `Papers.arxiv_2604_25667.alg2RoundSpec`, `alg2Specs`, `alg2Run`: exact one-ported synchronous
  round schedule and execution of Algorithm 2 (`alg:adjustedexscan`, `main.tex:756-805`).

## Main results

* `Papers.arxiv_2604_25667.halvingSkip_eq_shiftRight`: bit-shift identity
  `s_k = ((p - 1) >>> (q - k)) + 1` (`main.tex:751`).
* `Papers.arxiv_2604_25667.halvingSkip_succ_of_odd`, `halvingSkip_succ_of_even`: parity
  recurrences (`main.tex:741-747`).
* `Papers.arxiv_2604_25667.card_even_halvingSkip`: the count of even skips `s_{k+1}` for
  `1 ≤ k < q` equals `popcnt(p - 1) - 1` (`main.tex:828-829`).
* `Papers.arxiv_2604_25667.proposition_2` (`thm:exscanadjusted`, `main.tex:807-815`): for all
  `p ≥ 3`, Algorithm 2 solves the exclusive scan problem in `⌈log₂ p⌉` communication rounds with
  at most `⌈log₂ p⌉ + popcnt(p - 1) - 2 - even(p)` operator applications per processor (in both
  `ℕ` without underflow and `ℤ`).
* `Papers.arxiv_2604_25667.alg2Run_correct_all`: correctness and exact `0`-op bound for all
  `p ≥ 1` (covering the `p = 1, 2` boundary cases).
* `Papers.arxiv_2604_25667.proposition_2_opBound_counterexample_p2`,
  `proposition_2_opBound_counterexample_p1`: concrete counterexamples showing the integer
  expression `q + popcnt(p - 1) - 2 - even(p)` evaluates to `-1` at `p = 2` and `-2` at `p = 1`,
  strictly below the actual operator count `0`.
-/

public section

namespace Papers.arxiv_2604_25667

/-! ### Roughly Halving Skip Sequence (`main.tex:720-754`) -/

/-- Roughly halving skip `s_k` defined recursively backwards from `s_q = p` (`q = ⌈log₂ p⌉`) by
`s_k = ⌈s_{k+1} / 2⌉ = (s_{k+1} + 1) / 2` (`main.tex:720-722`). -/
def halvingSkip (p k : ℕ) : ℕ :=
  if h : k < Nat.clog 2 p then
    (halvingSkip p (k + 1) + 1) / 2
  else
    p
termination_by Nat.clog 2 p - k

@[simp]
theorem halvingSkip_clog (p : ℕ) : halvingSkip p (Nat.clog 2 p) = p := by
  unfold halvingSkip
  simp

/-- Recursive step equation `s_k = ⌈s_{k+1} / 2⌉` for `k < ⌈log₂ p⌉`. -/
theorem halvingSkip_lt {p k : ℕ} (hk : k < Nat.clog 2 p) :
    halvingSkip p k = (halvingSkip p (k + 1) + 1) / 2 := by
  conv_lhs => unfold halvingSkip
  simp [hk]

/-- Bit-shift closed form `s_k = ((p - 1) >>> (q - k)) + 1` (`main.tex:751`). -/
theorem halvingSkip_eq_shiftRight {p k : ℕ} (hp : 1 ≤ p) (hk : k ≤ Nat.clog 2 p) :
    halvingSkip p k = ((p - 1) >>> (Nat.clog 2 p - k)) + 1 := by
  generalize hd : Nat.clog 2 p - k = d
  induction d generalizing k with
  | zero =>
    have hkq : k = Nat.clog 2 p := by omega
    subst hkq
    rw [halvingSkip_clog, Nat.shiftRight_zero]
    omega
  | succ d ih =>
    have hlt : k < Nat.clog 2 p := by omega
    have hnext := ih (k := k + 1) (by omega) (by omega)
    rw [halvingSkip_lt hlt, hnext, Nat.shiftRight_succ]
    omega

/-- For `p ≥ 1`, the initial skip is `s_0 = 1`. -/
theorem halvingSkip_zero {p : ℕ} (hp : 1 ≤ p) : halvingSkip p 0 = 1 := by
  rw [halvingSkip_eq_shiftRight hp (Nat.zero_le _), Nat.sub_zero, Nat.shiftRight_eq_div_pow]
  have hpow : p ≤ 2 ^ Nat.clog 2 p := Nat.le_pow_clog Nat.one_lt_two p
  have hdiv : (p - 1) / 2 ^ Nat.clog 2 p = 0 := Nat.div_eq_of_lt (by omega)
  omega

/-- For `p ≥ 2`, the second skip is `s_1 = 2`. -/
theorem halvingSkip_one {p : ℕ} (hp : 2 ≤ p) : halvingSkip p 1 = 2 := by
  have hq : 1 ≤ Nat.clog 2 p := by
    have : 0 < Nat.clog 2 p := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by omega)
    omega
  rw [halvingSkip_eq_shiftRight (by omega) hq, Nat.shiftRight_eq_div_pow]
  have hpow_ge : p ≤ 2 ^ Nat.clog 2 p := Nat.le_pow_clog Nat.one_lt_two p
  have hpow_lt : 2 ^ (Nat.clog 2 p - 1) < p :=
    (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp (by omega)
  have hpow_eq : 2 ^ Nat.clog 2 p = 2 * 2 ^ (Nat.clog 2 p - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hq]
  have hdiv : (p - 1) / 2 ^ (Nat.clog 2 p - 1) = 1 := by
    have hpos : 0 < 2 ^ (Nat.clog 2 p - 1) := Nat.two_pow_pos _
    have h1 : 1 * 2 ^ (Nat.clog 2 p - 1) ≤ p - 1 := by omega
    have h2 : p - 1 < 2 * 2 ^ (Nat.clog 2 p - 1) := by omega
    have hge1 : 1 ≤ (p - 1) / 2 ^ (Nat.clog 2 p - 1) := (Nat.le_div_iff_mul_le hpos).mpr h1
    have hlt2 : (p - 1) / 2 ^ (Nat.clog 2 p - 1) < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr h2
    omega
  omega

/-- Every skip `s_k` with `1 ≤ k ≤ ⌈log₂ p⌉` satisfies `2 ≤ s_k` when `p ≥ 2`. -/
theorem two_le_halvingSkip {p k : ℕ} (hp : 2 ≤ p) (hk1 : 1 ≤ k) (hk : k ≤ Nat.clog 2 p) :
    2 ≤ halvingSkip p k := by
  have hq : 1 ≤ Nat.clog 2 p := by
    have : 0 < Nat.clog 2 p := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by omega)
    omega
  rw [halvingSkip_eq_shiftRight (by omega) hk, Nat.shiftRight_eq_div_pow]
  have hpow_lt : 2 ^ (Nat.clog 2 p - 1) < p :=
    (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mp (by omega)
  have hpow_mono : 2 ^ (Nat.clog 2 p - k) ≤ 2 ^ (Nat.clog 2 p - 1) :=
    Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  have hpos : 0 < 2 ^ (Nat.clog 2 p - k) := Nat.two_pow_pos _
  have hge1 : 1 ≤ (p - 1) / 2 ^ (Nat.clog 2 p - k) :=
    (Nat.le_div_iff_mul_le hpos).mpr (by omega)
  omega

/-- Every skip `s_k` with `k < ⌈log₂ p⌉` is strictly less than `p` when `p ≥ 2`
(ensuring `t = s_k < p` at processor `r = 0` in `alg:adjustedexscan` line 800). -/
theorem halvingSkip_lt_p {p k : ℕ} (hp : 2 ≤ p) (hk : k < Nat.clog 2 p) :
    halvingSkip p k < p := by
  rw [halvingSkip_eq_shiftRight (by omega) (by omega), Nat.shiftRight_eq_div_pow]
  have h2le : 2 ≤ 2 ^ (Nat.clog 2 p - k) := by
    have : 2 ^ 1 ≤ 2 ^ (Nat.clog 2 p - k) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    omega
  have hdiv : (p - 1) / 2 ^ (Nat.clog 2 p - k) ≤ (p - 1) / 2 :=
    Nat.div_le_div_left h2le Nat.zero_lt_two
  omega

/-- Odd case of the skip parity recurrence (`main.tex:741-747`): if `s_{k+1}` is odd, then
`s_{k+1} = 2 * s_k - 1` and `s_{k+1} - 1 = (s_k - 1) + (s_k - 1)`. -/
theorem halvingSkip_succ_of_odd {p k : ℕ} (hp : 1 ≤ p) (hk : k < Nat.clog 2 p)
    (hodd : Odd (halvingSkip p (k + 1))) :
    halvingSkip p (k + 1) = 2 * halvingSkip p k - 1 ∧
    halvingSkip p (k + 1) - 1 = (halvingSkip p k - 1) + (halvingSkip p k - 1) := by
  have hrec := halvingSkip_lt hk
  have h1 : 1 ≤ halvingSkip p k := by
    rw [halvingSkip_eq_shiftRight hp (by omega)]
    exact Nat.succ_le_succ (Nat.zero_le _)
  obtain ⟨m, hm⟩ := hodd
  omega

/-- Even case of the skip parity recurrence (`main.tex:741-747`): if `s_{k+1}` is even, then
`s_{k+1} = 2 * s_k` and `s_{k+1} - 1 = (s_k - 1) + (s_k - 1) + 1`. -/
theorem halvingSkip_succ_of_even {p k : ℕ} (hp : 1 ≤ p) (hk : k < Nat.clog 2 p)
    (heven : Even (halvingSkip p (k + 1))) :
    halvingSkip p (k + 1) = 2 * halvingSkip p k ∧
    halvingSkip p (k + 1) - 1 = (halvingSkip p k - 1) + (halvingSkip p k - 1) + 1 := by
  have hrec := halvingSkip_lt hk
  have h1 : 1 ≤ halvingSkip p k := by
    rw [halvingSkip_eq_shiftRight hp (by omega)]
    exact Nat.succ_le_succ (Nat.zero_le _)
  obtain ⟨m, hm⟩ := heven
  omega

/-- Parity of `s_{k+1}` corresponds to bit `q - k - 1` of `p - 1`. -/
theorem even_halvingSkip_iff_testBit {p k : ℕ} (hp : 1 ≤ p) (hk : k < Nat.clog 2 p) :
    Even (halvingSkip p (k + 1)) ↔ (p - 1).testBit (Nat.clog 2 p - (k + 1)) = true := by
  rw [halvingSkip_eq_shiftRight hp (by omega), Nat.testBit, Nat.and_comm, Nat.and_one_is_mod,
    Nat.even_iff]
  have hmod := Nat.mod_lt ((p - 1) >>> (Nat.clog 2 p - (k + 1))) Nat.zero_lt_two
  constructor
  · intro h
    have : ((p - 1) >>> (Nat.clog 2 p - (k + 1))) % 2 = 1 := by omega
    simp [this]
  · intro h
    have : ((p - 1) >>> (Nat.clog 2 p - (k + 1))) % 2 ≠ 0 := by
      simpa using h
    omega

/-- The number of rounds `k ∈ {1, ..., ⌈log₂ p⌉ - 1}` for which `s_{k+1}` is even equals
`popcnt(p - 1) - 1` (`main.tex:828-829`, for `k + 1 ∈ {2, ..., q}`). -/
theorem sum_even_halvingSkip {p : ℕ} (hp : 2 ≤ p) :
    ∑ k ∈ Finset.Ico 1 (Nat.clog 2 p), (if Even (halvingSkip p (k + 1)) then 1 else 0) =
      popcnt (p - 1) - 1 := by
  set q := Nat.clog 2 p with hq_def
  have hq : 1 ≤ q := by
    have : 0 < q := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by omega)
    omega
  have hpow : p - 1 < 2 ^ q := by
    have hle : p ≤ 2 ^ q := by rw [hq_def]; exact Nat.le_pow_clog Nat.one_lt_two p
    omega
  have hpop := popcnt_eq_sum_testBit hpow
  have hq_eq : q = (q - 1) + 1 := by omega
  rw [hq_eq, Finset.sum_range_succ] at hpop
  have htop : (p - 1).testBit (q - 1) = true := by
    have h1 := halvingSkip_one hp
    have h2 : Even (halvingSkip p 1) := by rw [h1]; exact ⟨1, rfl⟩
    have hiff := even_halvingSkip_iff_testBit (p := p) (k := 0) (by omega) (by omega)
    rw [← hq_def] at hiff
    exact hiff.mp h2
  simp only [htop, ↓reduceIte] at hpop
  have hsum_eq :
      ∑ k ∈ Finset.Ico 1 q, (if Even (halvingSkip p (k + 1)) then 1 else 0) =
        ∑ j ∈ Finset.range (q - 1), (if (p - 1).testBit j then 1 else 0) := by
    refine Finset.sum_nbij' (fun k ↦ q - (k + 1)) (fun j ↦ q - 1 - j) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      simp only [Finset.mem_range]
      omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      simp only [Finset.mem_Ico]
      omega
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      omega
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      have hiff := even_halvingSkip_iff_testBit (p := p) (k := k) (by omega)
        (by rw [← hq_def]; exact hk.2)
      rw [← hq_def] at hiff
      simp only [hiff]
  rw [hsum_eq]
  omega

/-- Equivalent cardinality form of `sum_even_halvingSkip`. -/
theorem card_even_halvingSkip {p : ℕ} (hp : 2 ≤ p) :
    ((Finset.Ico 1 (Nat.clog 2 p)).filter (fun k ↦ Even (halvingSkip p (k + 1)))).card =
      popcnt (p - 1) - 1 := by
  rw [← sum_even_halvingSkip hp, ← Finset.sum_filter, Finset.sum_const_nat (fun _ _ ↦ rfl),
    mul_one]

/-! ### Algorithm 2 (`alg:adjustedexscan`, `main.tex:756-805`) -/

/-- Round `k` (`1 ≤ k < ⌈log₂ p⌉`) of Algorithm 2 (`alg:adjustedexscan`, `main.tex:780-802`):
if `s_{k+1}` is odd (`ε = 1`), runs an exclusive-phase round with skip `s_k - 1` (`minSrc = 1`);
if `s_{k+1}` is even (`ε = 0`), runs an inclusive-phase round with skip `s_k` (`minSrc = 0`). -/
def alg2RoundSpec (p k : ℕ) (α : Type*) [Semigroup α] : OnePortRoundSpec p α :=
  if Odd (halvingSkip p (k + 1)) then
    exclusiveExScanSpec p (halvingSkip p k - 1) α
  else
    inclusiveExScanSpec p (halvingSkip p k) α

/-- Full one-ported round schedule of Algorithm 2 (`alg:adjustedexscan`, `main.tex:756-805`):
`0` rounds for `p ≤ 1`, and Round 0 (`s_0 = 1`) followed by rounds `k = 1, ..., ⌈log₂ p⌉ - 1`
for `p ≥ 2`. -/
def alg2Specs (p : ℕ) (α : Type*) [Semigroup α] : List (OnePortRoundSpec p α) :=
  if p ≤ 1 then
    []
  else
    roundZeroSpec p α ::
      ((List.range (Nat.clog 2 p - 1)).map (fun i ↦ alg2RoundSpec p (i + 1) α))

/-- Execution of Algorithm 2 (`alg:adjustedexscan`, `main.tex:756-805`) on input vector `V`.
For `p = 1`, copies `V_0` into `W_0` with `0` communication rounds and `0` operator applications
(`main.tex:768-771`); for `p ≥ 2`, runs `alg2Specs p α` from `initScanState p α`. -/
def alg2Run {p : ℕ} {α : Type*} [Semigroup α] (V : Fin p → α) : ScanState p α :=
  if p = 1 then
    initInclusiveState V
  else
    execRounds (alg2Specs p α) V (initScanState p α)

/-- Algorithm 2 executes exactly `⌈log₂ p⌉` send-receive communication rounds for every `p`. -/
theorem alg2Specs_length (p : ℕ) (α : Type*) [Semigroup α] :
    (alg2Specs p α).length = Nat.clog 2 p := by
  unfold alg2Specs
  split_ifs with hp
  · have : Nat.clog 2 p = 0 := Nat.clog_of_right_le_one hp 2
    simp [this]
  · have hq : 1 ≤ Nat.clog 2 p := by
      have : 0 < Nat.clog 2 p := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by omega)
      omega
    simp only [List.length_cons, List.length_map, List.length_range]
    omega

/-- For `p ≠ 1`, `alg2Run` executes `alg2Specs` from `initScanState`. -/
theorem alg2Run_of_ne_one {p : ℕ} {α : Type*} [Semigroup α] (hp : p ≠ 1) (V : Fin p → α) :
    alg2Run V = execRounds (alg2Specs p α) V (initScanState p α) := by
  unfold alg2Run
  simp [hp]

/-- Per-round operator-count upper bound in round `k` (`1 ≤ k < ⌈log₂ p⌉`) of Algorithm 2. -/
private def alg2RoundOpBound (p k : ℕ) : ℕ :=
  if Even (halvingSkip p (k + 1)) then
    if k + 1 = Nat.clog 2 p then 1 else 2
  else
    1

private theorem execOnePortRound_alg2Round_opCount_le {p k : ℕ} {α : Type*} [Semigroup α]
    (hp : 2 ≤ p) (hk : k < Nat.clog 2 p) (V : Fin p → α) (st : ScanState p α) (r : Fin p) :
    (execOnePortRound (alg2RoundSpec p k α) V st).opCount r ≤
      st.opCount r + alg2RoundOpBound p k := by
  unfold alg2RoundSpec alg2RoundOpBound
  by_cases hodd : Odd (halvingSkip p (k + 1))
  · have hneven : ¬ Even (halvingSkip p (k + 1)) := Nat.not_even_iff_odd.mpr hodd
    simp only [hodd, ↓reduceIte, hneven]
    exact execOnePortRound_exclusiveExScan_opCount_le V st r
  · have heven : Even (halvingSkip p (k + 1)) := Nat.not_odd_iff_even.mp hodd
    simp only [hodd, ↓reduceIte, heven]
    split_ifs with hlast
    · have h2s : p ≤ 2 * halvingSkip p k := by
        have hrec := (halvingSkip_succ_of_even (by omega) hk heven).1
        rw [hlast, halvingSkip_clog] at hrec
        omega
      exact execOnePortRound_inclusiveExScan_opCount_le_one h2s V st r
    · exact execOnePortRound_inclusiveExScan_opCount_le V st r

private theorem execRounds_alg2_inv {p : ℕ} {α : Type*} [Semigroup α]
    (hp : 2 ≤ p) (V : Fin p → α) (m : ℕ) (hm : m ≤ Nat.clog 2 p - 1) :
    let st0 := execOnePortRound (roundZeroSpec p α) V (initScanState p α)
    let st := execRounds ((List.range m).map (fun i ↦ alg2RoundSpec p (i + 1) α)) V st0
    (∀ r : Fin p, (hr : 0 < r.1) →
      st.buf r = some (rangeProd V (r.1 + 1 - halvingSkip p (m + 1)) (r.1 - 1)
        (by
          have hq : 1 ≤ Nat.clog 2 p := by
            have : 0 < Nat.clog 2 p := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by omega)
            omega
          have := two_le_halvingSkip hp (by omega) (by omega : m + 1 ≤ Nat.clog 2 p)
          omega)
        (by omega))) ∧
    (∀ r : Fin p, st.opCount r ≤ ∑ i ∈ Finset.range m, alg2RoundOpBound p (i + 1)) := by
  have hq : 1 ≤ Nat.clog 2 p := by
    have : 0 < Nat.clog 2 p := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by omega)
    omega
  induction m with
  | zero =>
    constructor
    · intro r hr
      simp only [List.range_zero, List.map_nil, execRounds_nil, execOnePortRound_roundZero_buf, hr,
        ↓reduceDIte, Nat.zero_add]
      congr 1
      have hs1 : halvingSkip p 1 = 2 := halvingSkip_one hp
      have hlo : r.1 + 1 - halvingSkip p 1 = r.1 - 1 := by rw [hs1]; omega
      rw [rangeProd_congr_bounds V hlo rfl (by omega) (by omega) le_rfl (by omega), rangeProd_self]
    · intro r
      simp [execOnePortRound_roundZero_opCount]
  | succ m ih =>
    dsimp only at ih ⊢
    obtain ⟨ihBuf, ihOps⟩ := ih (by omega)
    rw [List.range_succ, List.map_append, List.map_singleton, execRounds_append, execRounds_cons,
      execRounds_nil]
    have hkm : m + 1 < Nat.clog 2 p := by omega
    have hs2 : 2 ≤ halvingSkip p (m + 1) := two_le_halvingSkip hp (by omega) (by omega)
    constructor
    · intro r hr
      by_cases hodd : Odd (halvingSkip p (m + 1 + 1))
      · have hspec : alg2RoundSpec p (m + 1) α =
            exclusiveExScanSpec p (halvingSkip p (m + 1) - 1) α := by
          unfold alg2RoundSpec
          simp [hodd]
        rw [hspec]
        have hrec := (halvingSkip_succ_of_odd (by omega) hkm hodd).1
        have hpre : ∀ u : Fin p, (hu : 0 < u.1) →
            (execRounds ((List.range m).map (fun i ↦ alg2RoundSpec p (i + 1) α)) V
              (execOnePortRound (roundZeroSpec p α) V (initScanState p α))).buf u =
              some (rangeProd V (u.1 - (halvingSkip p (m + 1) - 1)) (u.1 - 1)
                (by omega) (by omega)) := by
          intro u hu
          rw [ihBuf u hu]
          congr 1
          exact rangeProd_congr_bounds V (by omega) rfl (by omega) (by omega) (by omega) (by omega)
        have hstep := execOnePortRound_exclusiveExScan_inv (by omega) V _ hpre r hr
        rw [hstep]
        congr 1
        exact rangeProd_congr_bounds V (by omega) rfl (by omega) (by omega) (by omega) (by omega)
      · have heven : Even (halvingSkip p (m + 1 + 1)) := Nat.not_odd_iff_even.mp hodd
        have hspec : alg2RoundSpec p (m + 1) α =
            inclusiveExScanSpec p (halvingSkip p (m + 1)) α := by
          unfold alg2RoundSpec
          simp [hodd]
        rw [hspec]
        have hrec := (halvingSkip_succ_of_even (by omega) hkm heven).1
        have hstep := execOnePortRound_inclusiveExScan_inv hs2 V _ ihBuf r hr
        rw [hstep]
        congr 1
        exact rangeProd_congr_bounds V (by omega) rfl (by omega) (by omega) (by omega) (by omega)
    · intro r
      rw [Finset.sum_range_succ]
      have hstep := execOnePortRound_alg2Round_opCount_le hp hkm V
        (execRounds ((List.range m).map (fun i ↦ alg2RoundSpec p (i + 1) α)) V
          (execOnePortRound (roundZeroSpec p α) V (initScanState p α))) r
      have hprev := ihOps r
      omega

/-- Exact evaluation of the summed operator bound over rounds `k = 1, ..., ⌈log₂ p⌉ - 1` for
`p ≥ 3`. -/
private theorem sum_alg2RoundOpBound {p : ℕ} (hp : 3 ≤ p) :
    ∑ i ∈ Finset.range (Nat.clog 2 p - 1), alg2RoundOpBound p (i + 1) =
      Nat.clog 2 p + popcnt (p - 1) - 2 - if Even p then 1 else 0 := by
  set q := Nat.clog 2 p with hq_def
  have hq2 : 2 ≤ q := by
    have hlt : 1 < q := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by change 2 < p; omega)
    omega
  have hreindex :
      ∑ i ∈ Finset.range (q - 1), alg2RoundOpBound p (i + 1) =
        ∑ k ∈ Finset.Ico 1 q, alg2RoundOpBound p k := by
    refine Finset.sum_nbij' (fun i ↦ i + 1) (fun k ↦ k - 1) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_range] at hi
      simp only [Finset.mem_Ico]
      omega
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      simp only [Finset.mem_range]
      omega
    · intro i _
      omega
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      omega
    · intro i _
      rfl
  rw [hreindex]
  have hsplit :
      ∑ k ∈ Finset.Ico 1 q, alg2RoundOpBound p k + (if Even p then 1 else 0) =
        ∑ k ∈ Finset.Ico 1 q, (1 + if Even (halvingSkip p (k + 1)) then 1 else 0) := by
    have hmem : q - 1 ∈ Finset.Ico 1 q := by simp only [Finset.mem_Ico]; omega
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
    have hrest :
        ∑ k ∈ (Finset.Ico 1 q).erase (q - 1), alg2RoundOpBound p k =
          ∑ k ∈ (Finset.Ico 1 q).erase (q - 1),
            (1 + if Even (halvingSkip p (k + 1)) then 1 else 0) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hne : k ≠ q - 1 := (Finset.mem_erase.mp hk).1
      have hmemk := Finset.mem_Ico.mp (Finset.mem_erase.mp hk).2
      have hnotlast : k + 1 ≠ q := by omega
      simp only [alg2RoundOpBound, ← hq_def]
      by_cases he : Even (halvingSkip p (k + 1))
      · simp [he, hnotlast]
      · simp [he]
    rw [hrest]
    have hlast_eq : q - 1 + 1 = q := by omega
    have hlast_term :
        alg2RoundOpBound p (q - 1) + (if Even p then 1 else 0) =
          1 + if Even (halvingSkip p (q - 1 + 1)) then 1 else 0 := by
      simp only [alg2RoundOpBound, ← hq_def, hlast_eq]
      rw [hq_def, halvingSkip_clog]
      by_cases he : Even p <;> simp [he]
    omega
  rw [Finset.sum_add_distrib, Finset.sum_const_nat (fun _ _ ↦ rfl), Nat.card_Ico, mul_one,
    hq_def, sum_even_halvingSkip (by omega), ← hq_def] at hsplit
  have hpop_pos : 1 ≤ popcnt (p - 1) := popcnt_pos_of_pos (by omega)
  omega

/-- No natural subtraction underflow in Proposition 2's operator bound whenever `p ≥ 3`. -/
theorem proposition_2_opBound_nonneg {p : ℕ} (hp : 3 ≤ p) :
    2 + (if Even p then 1 else 0) ≤ Nat.clog 2 p + popcnt (p - 1) := by
  have hq2 : 2 ≤ Nat.clog 2 p := by
    have : 1 < Nat.clog 2 p := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by change 2 < p; omega)
    omega
  by_cases he : Even p
  · simp only [he, ↓reduceIte]
    obtain ⟨m, hm⟩ := he
    have hodd : Odd (p - 1) := ⟨m - 1, by omega⟩
    have hpop2 : 2 ≤ popcnt (p - 1) := two_le_popcnt_of_odd_of_three_le hodd (by omega)
    omega
  · simp only [he, ↓reduceIte]
    have hpop1 : 1 ≤ popcnt (p - 1) := popcnt_pos_of_pos (by omega)
    omega

/-! ### Proposition 2 (`thm:exscanadjusted`, `main.tex:807-815`) -/

/-- **Proposition 2 (`thm:exscanadjusted`, `main.tex:807-815`)**: For all `p ≥ 3` and any
associative binary operator `[Semigroup α]`, Algorithm 2 (`alg:adjustedexscan`) solves the
exclusive scan problem in `q = ⌈log₂ p⌉` simultaneous one-ported send-receive communication rounds
using the roughly halving skip sequence `s_k = ⌈s_{k+1}/2⌉ = ((p - 1) >>> (q - k)) + 1`, with at
most `q + popcnt(p - 1) - 2 - even(p)` applications of `⊕` by any processor (stated in both `ℕ`
with no underflow and `ℤ`). -/
theorem proposition_2 {p : ℕ} {α : Type*} [Semigroup α] (hp : 3 ≤ p) (V : Fin p → α) :
    let q := Nat.clog 2 p
    (alg2Specs p α).length = q ∧
    (∀ k ≤ q, halvingSkip p k = ((p - 1) >>> (q - k)) + 1) ∧
    (∀ r : Fin p, (hr : 0 < r.1) → (alg2Run V).buf r = some (exclusiveScan V r hr)) ∧
    2 + (if Even p then 1 else 0) ≤ q + popcnt (p - 1) ∧
    (∀ r : Fin p, (alg2Run V).opCount r ≤ q + popcnt (p - 1) - 2 - if Even p then 1 else 0) ∧
    (∀ r : Fin p, ((alg2Run V).opCount r : ℤ) ≤
      (q : ℤ) + (popcnt (p - 1) : ℤ) - 2 - if Even p then 1 else 0) := by
  dsimp only
  have hq : 1 ≤ Nat.clog 2 p := by
    have : 0 < Nat.clog 2 p := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by omega)
    omega
  have hinv := execRounds_alg2_inv (by omega : 2 ≤ p) V (Nat.clog 2 p - 1) le_rfl
  have hrun : alg2Run V =
      execRounds ((List.range (Nat.clog 2 p - 1)).map (fun i ↦ alg2RoundSpec p (i + 1) α)) V
        (execOnePortRound (roundZeroSpec p α) V (initScanState p α)) := by
    have hp1 : p ≠ 1 := by omega
    have hnotle : ¬ (p ≤ 1) := by omega
    simp only [alg2Run, hp1, ↓reduceIte, alg2Specs, hnotle, execRounds_cons]
  have hnonneg := proposition_2_opBound_nonneg hp
  have hnat_bound : ∀ r : Fin p,
      (alg2Run V).opCount r ≤ Nat.clog 2 p + popcnt (p - 1) - 2 - if Even p then 1 else 0 := by
    intro r
    rw [hrun]
    have h1 := hinv.2 r
    rw [sum_alg2RoundOpBound hp] at h1
    exact h1
  refine ⟨alg2Specs_length p α, fun k hk ↦ halvingSkip_eq_shiftRight (by omega) hk, ?_, hnonneg,
    hnat_bound, ?_⟩
  · intro r hr
    rw [hrun, hinv.1 r hr, exclusiveScan_eq_rangeProd]
    congr 1
    have hlast : Nat.clog 2 p - 1 + 1 = Nat.clog 2 p := Nat.sub_add_cancel hq
    have hskip : halvingSkip p (Nat.clog 2 p - 1 + 1) = p := by rw [hlast, halvingSkip_clog]
    exact rangeProd_congr_bounds V (by rw [hskip]; omega) rfl (by omega) (by omega)
      (Nat.zero_le _) (by omega)
  · intro r
    have hnat := hnat_bound r
    by_cases he : Even p
    · simp only [he, ↓reduceIte] at hnat hnonneg ⊢
      omega
    · simp only [he, ↓reduceIte] at hnat hnonneg ⊢
      omega

/-- Unified correctness and operator-count theorem for Algorithm 2 covering all `p ≥ 1`, including
the `p = 1` and `p = 2` edge cases where `0` operator applications are performed. -/
theorem alg2Run_correct_all {p : ℕ} {α : Type*} [Semigroup α] (hp : 1 ≤ p) (V : Fin p → α) :
    (alg2Specs p α).length = Nat.clog 2 p ∧
    (∀ r : Fin p, (hr : 0 < r.1) → (alg2Run V).buf r = some (exclusiveScan V r hr)) ∧
    (∀ r : Fin p, (alg2Run V).opCount r ≤
      if p ≤ 2 then 0 else Nat.clog 2 p + popcnt (p - 1) - 2 - if Even p then 1 else 0) := by
  by_cases hp1 : p = 1
  · subst hp1
    refine ⟨alg2Specs_length 1 α, fun r hr ↦ by omega, fun r ↦ ?_⟩
    simp [alg2Run]
  · by_cases hp2 : p = 2
    · subst hp2
      have hclog2 : Nat.clog 2 2 = 1 := by decide
      have hrun : alg2Run V = execOnePortRound (roundZeroSpec 2 α) V (initScanState 2 α) := by
        simp [alg2Run, alg2Specs, hclog2]
      refine ⟨alg2Specs_length 2 α, ?_, ?_⟩
      · intro r hr
        rw [hrun, execOnePortRound_roundZero_buf, exclusiveScan_eq_rangeProd]
        simp only [hr, ↓reduceDIte]
        congr 1
        have h1 : r.1 = 1 := by omega
        have hlo : r.1 - 1 = 0 := by omega
        rw [rangeProd_congr_bounds V rfl hlo (Nat.zero_le _) (by omega) le_rfl (by omega),
          rangeProd_self]
        congr 1
        ext
        omega
      · intro r
        rw [hrun, execOnePortRound_roundZero_opCount]
        simp
    · have hp3 : 3 ≤ p := by omega
      have hprop := proposition_2 hp3 V
      refine ⟨hprop.1, hprop.2.2.1, fun r ↦ ?_⟩
      have hnotle : ¬ (p ≤ 2) := by omega
      simp only [hnotle, ↓reduceIte]
      exact hprop.2.2.2.2.1 r

/-- Formalization Note (`thm:exscanadjusted`, `main.tex:807-815`): at `p = 2`, `q = ⌈log₂ 2⌉ = 1`,
`popcnt(1) = 1`, and `even(2) = 1`, so the literal integer formula
`q + popcnt(p - 1) - 2 - even(p)` evaluates to `-1 < 0`, whereas Algorithm 2 performs `0`
applications of `⊕`. -/
theorem proposition_2_opBound_counterexample_p2 {α : Type*} [Semigroup α] (V : Fin 2 → α)
    (r : Fin 2) :
    (Nat.clog 2 2 : ℤ) + (popcnt (2 - 1) : ℤ) - 2 - (if Even (2 : ℕ) then 1 else 0) = -1 ∧
    ((alg2Run V).opCount r : ℤ) = 0 ∧
    ¬ (((alg2Run V).opCount r : ℤ) ≤
      (Nat.clog 2 2 : ℤ) + (popcnt (2 - 1) : ℤ) - 2 - (if Even (2 : ℕ) then 1 else 0)) := by
  have hclog2 : Nat.clog 2 2 = 1 := by decide
  have heven2 : Even (2 : ℕ) := ⟨1, rfl⟩
  have hpop : popcnt (2 - 1) = 1 := popcnt_one
  have hrun0 : (alg2Run V).opCount r = 0 := by
    have h := (alg2Run_correct_all (p := 2) (by omega) V).2.2 r
    simp only [le_refl, ↓reduceIte, Nat.le_zero] at h
    exact h
  simp only [hclog2, hpop, heven2, ↓reduceIte, hrun0, Nat.cast_zero, Nat.cast_one]
  refine ⟨by omega, trivial, by omega⟩

/-- Formalization Note (`thm:exscanadjusted`, `main.tex:807-815`): at `p = 1`, `q = ⌈log₂ 1⌉ = 0`,
`popcnt(0) = 0`, and `even(1) = 0`, so the literal integer formula
`q + popcnt(p - 1) - 2 - even(p)` evaluates to `-2 < 0`, whereas Algorithm 2 performs `0`
applications of `⊕`. -/
theorem proposition_2_opBound_counterexample_p1 {α : Type*} [Semigroup α] (V : Fin 1 → α)
    (r : Fin 1) :
    (Nat.clog 2 1 : ℤ) + (popcnt (1 - 1) : ℤ) - 2 - (if Even (1 : ℕ) then 1 else 0) = -2 ∧
    ((alg2Run V).opCount r : ℤ) = 0 ∧
    ¬ (((alg2Run V).opCount r : ℤ) ≤
      (Nat.clog 2 1 : ℤ) + (popcnt (1 - 1) : ℤ) - 2 - (if Even (1 : ℕ) then 1 else 0)) := by
  have hclog1 : Nat.clog 2 1 = 0 := by decide
  have hneven1 : ¬ Even (1 : ℕ) := by decide
  have hpop : popcnt (1 - 1) = 0 := popcnt_zero
  have hrun0 : (alg2Run V).opCount r = 0 := by
    simp [alg2Run]
  simp only [hclog1, hpop, hneven1, ↓reduceIte, hrun0, Nat.cast_zero]
  refine ⟨by omega, trivial, by omega⟩

end Papers.arxiv_2604_25667
