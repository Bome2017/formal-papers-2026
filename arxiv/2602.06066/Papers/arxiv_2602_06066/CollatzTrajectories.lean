module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Madhav Dhiman, Rohan Pandey,
   "Non-Definability of Reachability in Büchi Arithmetic for a Family of Generalized Collatz
   Maps", arXiv:2602.06066 (v2), https://arxiv.org/abs/2602.06066. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06066.Defs
public import PaperLib.NumberTheory.Collatz.Basic

/-!
# Generalized Collatz Trajectories and Terminal Cycle Structure

Trajectory analysis for the generalized Collatz family `T_{q, d}` under `q + d = 2 ^ s`
(`arXiv:2602.06066v2`, Sections 4–5 and Subsection 5.1).

## Main results

* `Papers.«arxiv-2602.06066».collatzGen_three_one` and
  `Papers.«arxiv-2602.06066».two_le_exp_of_collatzFamily`: agreement with `Nat.collatzStep`
  and the standing exponent bound `2 ≤ s`.
* `Papers.«arxiv-2602.06066».iterate_collatzGen_one_mem_terminalCycle` and
  `Papers.«arxiv-2602.06066».mem_terminalCycle_iff_reachable_from_one` (Lemma 2): exact
  characterization of the terminal halving cycle `C = {1, 2, ..., 2 ^ (s - 1)}`.
* `Papers.«arxiv-2602.06066».single_visit_transient`,
  `Papers.«arxiv-2602.06066».single_visit_unique`,
  `Papers.«arxiv-2602.06066».single_visit_existsUnique_of_reachable`, and
  `Papers.«arxiv-2602.06066».not_singleVisit_literal_of_mem_compl` (Lemma 3): eventual
  periodicity on `C`, unique visits outside `C`, and the literal counterexample `7 ∉ C` at
  `x = 2` for `(q, d) = (3, 1)`.
* `Papers.«arxiv-2602.06066».reachable_one_of_mem_powersOfTwo`,
  `Papers.«arxiv-2602.06066».even_of_reachable_pow_two_ne_one`, and
  `Papers.«arxiv-2602.06066».reachableFloor_one_of_mem_powersOfTwo` (Lemma 4):
  forward orbits of powers of `2`.
* `Papers.«arxiv-2602.06066».exists_odd_gt_one_reachableFloor_of_not_pow_two`
  (Lemma 5): odd reachable floor `m > 1` for non-powers of `2` reaching `1`.
* `Papers.«arxiv-2602.06066».three_not_mem_powersOfTwo`,
  `Papers.«arxiv-2602.06066».reachable_five_one_three_iff`, and
  `Papers.«arxiv-2602.06066».extractionPred_five_one_three`: the `(q, d) = (5, 1)` obstruction
  counterexample at `x = 3`.
-/

public section

namespace Papers.arxiv_2602_06066

open PaperLib

/-! ### Classical Link and Standing Exponent Bound -/

/-- For `(q, d) = (3, 1)`, `collatzGen 3 1` equals `Nat.collatzStep`. -/
theorem collatzGen_three_one : collatzGen 3 1 = Nat.collatzStep := by
  ext n
  rw [collatzGen_def, Nat.collatzStep_def]

/-- Under `3 ≤ q`, `1 ≤ d`, and `q + d = 2 ^ s`, the exponent `s` satisfies `2 ≤ s`. -/
theorem two_le_exp_of_collatzFamily {q d s : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d)
    (hpow : q + d = 2 ^ s) : 2 ≤ s := by
  by_contra hs
  have h4 : 4 ≤ 2 ^ s := by omega
  match s with
  | 0 => norm_num at h4
  | 1 => norm_num at h4
  | _ + 2 => omega

/-! ### Terminal Halving Cycle -/

/-- Under `1 ≤ s` and `q + d = 2 ^ s`, one step from `1` reaches `2 ^ (s - 1)`. -/
theorem collatzGen_one_eq {q d s : ℕ} (hs : 1 ≤ s) (hpow : q + d = 2 ^ s) :
    collatzGen q d 1 = 2 ^ (s - 1) := by
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, (Nat.sub_add_cancel hs).symm⟩
  rw [collatzGen_of_odd q d (by decide), mul_one, hpow, Nat.add_sub_cancel]
  have h2 : 2 ^ (s' + 1) = 2 * 2 ^ s' := by ring
  rw [h2]
  omega

/-- Halving any positive power of `2` under `collatzGen q d` lowers the exponent by `1`. -/
theorem collatzGen_two_pow_succ (q d j : ℕ) : collatzGen q d (2 ^ (j + 1)) = 2 ^ j := by
  have hev : Even (2 ^ (j + 1)) := ⟨2 ^ j, by ring⟩
  rw [collatzGen_of_even q d hev]
  have h2 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
  rw [h2]
  omega

/-- Iterated halving along powers of `2`: for `k ≤ j`,
`(collatzGen q d)^[k] (2 ^ j) = 2 ^ (j - k)`. -/
theorem iterate_collatzGen_two_pow_sub {q d j : ℕ} (k : ℕ) (hk : k ≤ j) :
    (collatzGen q d)^[k] (2 ^ j) = 2 ^ (j - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkj : k ≤ j := Nat.le_of_succ_le hk
    have hsub : j - k = (j - (k + 1)) + 1 := by omega
    rw [Function.iterate_succ_apply', ih hkj, hsub, collatzGen_two_pow_succ]

/-- For `2 ≤ s`, `q + d = 2 ^ s`, and `1 ≤ k ≤ s`, `(collatzGen q d)^[k] 1 = 2 ^ (s - k)`. -/
theorem iterate_collatzGen_one_of_le {q d s k : ℕ} (hs : 2 ≤ s) (hpow : q + d = 2 ^ s)
    (hk1 : 1 ≤ k) (hks : k ≤ s) : (collatzGen q d)^[k] 1 = 2 ^ (s - k) := by
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
  rw [hk_eq, Function.iterate_succ_apply, collatzGen_one_eq (by omega) hpow,
    iterate_collatzGen_two_pow_sub (k - 1) (by omega)]
  congr 1
  omega

/-- Under `3 ≤ q`, `1 ≤ d`, and `q + d = 2 ^ s`, `1` returns to itself after `s` steps. -/
theorem iterate_collatzGen_one_exp {q d s : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d)
    (hpow : q + d = 2 ^ s) : (collatzGen q d)^[s] 1 = 1 := by
  have hs : 2 ≤ s := two_le_exp_of_collatzFamily hq hd hpow
  rw [iterate_collatzGen_one_of_le hs hpow (by omega) le_rfl, Nat.sub_self, pow_zero]

private theorem iterate_collatzGen_one_mul {q d s : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d)
    (hpow : q + d = 2 ^ s) (m : ℕ) : (collatzGen q d)^[s * m] 1 = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply,
      iterate_collatzGen_one_exp hq hd hpow, ih]

/-- Every forward iterate of `1` remains in `terminalCycle s`. -/
theorem iterate_collatzGen_one_mem_terminalCycle {q d s : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d)
    (hpow : q + d = 2 ^ s) (k : ℕ) : (collatzGen q d)^[k] 1 ∈ terminalCycle s := by
  have hs : 2 ≤ s := two_le_exp_of_collatzFamily hq hd hpow
  have hsplit : k = k % s + s * (k / s) := (Nat.mod_add_div k s).symm
  rw [hsplit, Function.iterate_add_apply, iterate_collatzGen_one_mul hq hd hpow,
    mem_terminalCycle_iff]
  have hmod : k % s < s := Nat.mod_lt k (by omega)
  rcases Nat.eq_zero_or_pos (k % s) with hr0 | hrpos
  · rw [hr0, Function.iterate_zero_apply]
    exact ⟨0, by omega, by simp⟩
  · refine ⟨s - k % s, by omega, ?_⟩
    exact iterate_collatzGen_one_of_le hs hpow hrpos (Nat.le_of_lt hmod)

/-- An integer belongs to `terminalCycle s` if and only if it is reachable from `1`. -/
theorem mem_terminalCycle_iff_reachable_from_one {q d s n : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d)
    (hpow : q + d = 2 ^ s) : n ∈ terminalCycle s ↔ Reachable q d 1 n := by
  have hs : 2 ≤ s := two_le_exp_of_collatzFamily hq hd hpow
  constructor
  · intro hn
    rw [mem_terminalCycle_iff] at hn
    obtain ⟨j, hjs, rfl⟩ := hn
    rw [reachable_iff]
    refine ⟨by omega, pow_pos (by omega : 0 < 2) j, s - j, ?_⟩
    rw [iterate_collatzGen_one_of_le hs hpow (by omega) (by omega)]
    congr 1
    omega
  · intro h1n
    rw [reachable_iff] at h1n
    obtain ⟨_, _, k, rfl⟩ := h1n
    exact iterate_collatzGen_one_mem_terminalCycle hq hd hpow k

/-- Every element of `terminalCycle s` is a power of `2`. -/
theorem mem_powersOfTwo_of_mem_terminalCycle {s n : ℕ} (hn : n ∈ terminalCycle s) :
    n ∈ powersOfTwo := by
  rw [mem_terminalCycle_iff] at hn
  obtain ⟨j, -, rfl⟩ := hn
  rw [mem_powersOfTwo_iff]
  exact ⟨j, rfl⟩

/-- The only odd element of `terminalCycle s` is `1`. -/
theorem eq_one_of_mem_terminalCycle_of_odd {s n : ℕ} (hn : n ∈ terminalCycle s)
    (hodd : Odd n) : n = 1 := by
  rw [mem_terminalCycle_iff] at hn
  obtain ⟨j, -, rfl⟩ := hn
  rcases j with _ | j
  · rfl
  · exfalso
    have hev : Even (2 ^ (j + 1)) := ⟨2 ^ j, by ring⟩
    exact (Nat.not_even_iff_odd.mpr hodd) hev

/-! ### Single Visit Property and Literal Counterexample -/

/-- If `x` reaches `1`, then from some step `K` onward its forward orbit hits `1`, stays in
`terminalCycle s`, and is `s`-periodic. -/
theorem single_visit_transient {q d s x : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d)
    (hpow : q + d = 2 ^ s) (hx1 : Reachable q d x 1) :
    ∃ K : ℕ, (collatzGen q d)^[K] x = 1 ∧
      (∀ n : ℕ, K ≤ n → (collatzGen q d)^[n] x ∈ terminalCycle s) ∧
      (∀ n : ℕ, K ≤ n → (collatzGen q d)^[n + s] x = (collatzGen q d)^[n] x) := by
  rw [reachable_iff] at hx1
  obtain ⟨_, _, K, hK⟩ := hx1
  refine ⟨K, hK, ?_, ?_⟩
  · intro n hKn
    have hsplit : n = (n - K) + K := by omega
    rw [hsplit, Function.iterate_add_apply, hK]
    exact iterate_collatzGen_one_mem_terminalCycle hq hd hpow (n - K)
  · intro n hKn
    have hsplit : n = (n - K) + K := by omega
    have hsplit_s : n + s = ((n - K) + s) + K := by omega
    calc (collatzGen q d)^[n + s] x
        = (collatzGen q d)^[(n - K) + s] ((collatzGen q d)^[K] x) := by
            rw [hsplit_s, Function.iterate_add_apply]
      _ = (collatzGen q d)^[n - K] ((collatzGen q d)^[s] 1) := by
            rw [hK, Function.iterate_add_apply]
      _ = (collatzGen q d)^[n - K] ((collatzGen q d)^[K] x) := by
            rw [iterate_collatzGen_one_exp hq hd hpow, hK]
      _ = (collatzGen q d)^[n] x := by
            rw [← Function.iterate_add_apply, ← hsplit]

private theorem iterate_add_mul_of_iterate_add {α : Type*} (f : α → α) (x : α)
    {i p : ℕ} (h : f^[i + p] x = f^[i] x) (m : ℕ) : f^[i + m * p] x = f^[i] x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have heq : i + (m + 1) * p = m * p + (i + p) := by ring
    rw [heq, Function.iterate_add_apply, h, ← Function.iterate_add_apply,
      Nat.add_comm (m * p) i, ih]

/-- Every value along a terminating orbit that lies outside `terminalCycle s` occurs at a unique
time step. -/
theorem single_visit_unique {q d s x i j : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d)
    (hpow : q + d = 2 ^ s) (hx1 : Reachable q d x 1)
    (hnc : (collatzGen q d)^[i] x ∉ terminalCycle s)
    (heq : (collatzGen q d)^[i] x = (collatzGen q d)^[j] x) : i = j := by
  obtain ⟨K, -, hC, -⟩ := single_visit_transient hq hd hpow hx1
  rcases lt_trichotomy i j with hij | rfl | hji
  · exfalso
    have hper : (collatzGen q d)^[i + (j - i)] x = (collatzGen q d)^[i] x := by
      have hji' : i + (j - i) = j := by omega
      rw [hji', heq.symm]
    have hmul := iterate_add_mul_of_iterate_add (collatzGen q d) x hper K
    have hK : K ≤ K * (j - i) := Nat.le_mul_of_pos_right K (by omega)
    have hge : K ≤ i + K * (j - i) := by omega
    rw [← hmul] at hnc
    exact hnc (hC (i + K * (j - i)) hge)
  · rfl
  · exfalso
    have hper : (collatzGen q d)^[j + (i - j)] x = (collatzGen q d)^[j] x := by
      have hij' : j + (i - j) = i := by omega
      rw [hij', heq]
    have hmul := iterate_add_mul_of_iterate_add (collatzGen q d) x hper K
    have hK : K ≤ K * (i - j) := Nat.le_mul_of_pos_right K (by omega)
    have hge : K ≤ j + K * (i - j) := by omega
    rw [heq, ← hmul] at hnc
    exact hnc (hC (j + K * (i - j)) hge)

/-- Sharp single-visit property: every value `v ∉ terminalCycle s` reachable from `x` occurs at a
unique iterate index. -/
theorem single_visit_existsUnique_of_reachable {q d s x v : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d)
    (hpow : q + d = 2 ^ s) (hx1 : Reachable q d x 1) (hxv : Reachable q d x v)
    (hvC : v ∉ terminalCycle s) : ∃! i : ℕ, (collatzGen q d)^[i] x = v := by
  rw [reachable_iff] at hxv
  obtain ⟨_, _, i, hi⟩ := hxv
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  have hnc : (collatzGen q d)^[j] x ∉ terminalCycle s := hj ▸ hvC
  exact single_visit_unique hq hd hpow hx1 hnc (hj.trans hi.symm)

/-- Literal counterexample to the single-visit claim when reachability of `v` is omitted:
`2` reaches `1` under `collatzGen 3 1`, while `7 ∉ terminalCycle 2` never appears in the orbit
of `2`. -/
theorem not_singleVisit_literal_of_mem_compl :
    Reachable 3 1 2 1 ∧ 7 ∉ terminalCycle 2 ∧ ∀ i : ℕ, (collatzGen 3 1)^[i] 2 ≠ 7 := by
  have h21 : collatzGen 3 1 2 = 1 := by
    rw [collatzGen_of_even 3 1 (by decide)]
  refine ⟨(reachable_iff 3 1 2 1).mpr ⟨by omega, by omega, 1, h21⟩, ?_, ?_⟩
  · rw [mem_terminalCycle_iff]
    rintro ⟨j, hj, h7⟩
    match j with
    | 0 | 1 => norm_num at h7
    | _ + 2 => omega
  · intro i hi
    have hmem : (collatzGen 3 1)^[i] 2 ∈ terminalCycle 2 := by
      cases i with
      | zero =>
        rw [Function.iterate_zero_apply, mem_terminalCycle_iff]
        exact ⟨1, by omega, by norm_num⟩
      | succ i =>
        rw [Function.iterate_succ_apply, h21]
        exact iterate_collatzGen_one_mem_terminalCycle (q := 3) (d := 1) (s := 2)
          (by omega) (by omega) (by norm_num) i
    rw [hi, mem_terminalCycle_iff] at hmem
    obtain ⟨j, hj, h7⟩ := hmem
    match j with
    | 0 | 1 => norm_num at h7
    | _ + 2 => omega

/-! ### Orbits of Powers of 2 and Non-Powers of 2 -/

/-- Iterating `collatzGen q d` `k` times from `2 ^ k` reaches `1`. -/
theorem iterate_collatzGen_two_pow (q d k : ℕ) : (collatzGen q d)^[k] (2 ^ k) = 1 := by
  rw [iterate_collatzGen_two_pow_sub k le_rfl, Nat.sub_self, pow_zero]

/-- Every power of `2` reaches `1`. -/
theorem reachable_one_of_mem_powersOfTwo {q d x : ℕ} (hx : x ∈ powersOfTwo) :
    Reachable q d x 1 := by
  rw [mem_powersOfTwo_iff] at hx
  obtain ⟨k, rfl⟩ := hx
  rw [reachable_iff]
  exact ⟨pow_pos (by omega : 0 < 2) k, by omega, k, iterate_collatzGen_two_pow q d k⟩

/-- Every value reachable from `2 ^ k` is a power of `2`. -/
theorem mem_powersOfTwo_of_reachable_pow_two {q d s k z : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d)
    (hpow : q + d = 2 ^ s) (hz : Reachable q d (2 ^ k) z) : z ∈ powersOfTwo := by
  rw [reachable_iff] at hz
  obtain ⟨_, _, m, rfl⟩ := hz
  rcases le_or_gt m k with hmk | hkm
  · rw [iterate_collatzGen_two_pow_sub m hmk, mem_powersOfTwo_iff]
    exact ⟨k - m, rfl⟩
  · have hsplit : m = (m - k) + k := by omega
    rw [hsplit, Function.iterate_add_apply, iterate_collatzGen_two_pow]
    exact mem_powersOfTwo_of_mem_terminalCycle
      (iterate_collatzGen_one_mem_terminalCycle hq hd hpow (m - k))

/-- Every integer `z ≠ 1` reachable from `2 ^ k` is even. -/
theorem even_of_reachable_pow_two_ne_one {q d s k z : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d)
    (hpow : q + d = 2 ^ s) (hz : Reachable q d (2 ^ k) z) (hne : z ≠ 1) : Even z := by
  have hp : z ∈ powersOfTwo := mem_powersOfTwo_of_reachable_pow_two hq hd hpow hz
  rw [mem_powersOfTwo_iff] at hp
  obtain ⟨j, rfl⟩ := hp
  rcases j with _ | j
  · exact absurd rfl hne
  · exact ⟨2 ^ j, by ring⟩

/-- Every power of `2` satisfies `ReachableFloor (Reachable q d) x 1`. -/
theorem reachableFloor_one_of_mem_powersOfTwo {q d x : ℕ} (hx : x ∈ powersOfTwo) :
    ReachableFloor (Reachable q d) x 1 := by
  rw [reachableFloor_iff]
  refine ⟨reachable_one_of_mem_powersOfTwo hx, fun z hxz _ ↦ ?_⟩
  rw [reachable_iff] at hxz
  exact hxz.2.1

private theorem exists_pow_two_mul_odd :
    ∀ x : ℕ, 0 < x → ∃ a m : ℕ, Odd m ∧ x = 2 ^ a * m := by
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro hxpos
    rcases Nat.even_or_odd x with hx_even | hx_odd
    · obtain ⟨y, rfl⟩ := hx_even
      have hypos : 0 < y := by omega
      have hylt : y < y + y := by omega
      obtain ⟨a, m, hm_odd, hy_eq⟩ := ih y hylt hypos
      refine ⟨a + 1, m, hm_odd, ?_⟩
      calc y + y = 2 * y := by ring
        _ = 2 * (2 ^ a * m) := by rw [hy_eq]
        _ = 2 ^ (a + 1) * m := by ring
    · exact ⟨0, x, hx_odd, by simp⟩

private theorem iterate_collatzGen_two_pow_mul {q d a m : ℕ} :
    ∀ i : ℕ, i ≤ a → (collatzGen q d)^[i] (2 ^ a * m) = 2 ^ (a - i) * m := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hia
    have hsub : a - i = (a - (i + 1)) + 1 := by omega
    have hev : Even (2 ^ (a - i) * m) := ⟨2 ^ (a - (i + 1)) * m, by rw [hsub]; ring⟩
    rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hia), collatzGen_of_even q d hev,
      hsub]
    have hdiv : 2 ^ (a - (i + 1) + 1) * m = 2 * (2 ^ (a - (i + 1)) * m) := by ring
    rw [hdiv]
    omega

/-- Every positive non-power of `2` reaching `1` admits an odd reachable floor `m > 1`. -/
theorem exists_odd_gt_one_reachableFloor_of_not_pow_two {q d s x : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d)
    (hpow : q + d = 2 ^ s) (hxpos : 0 < x) (hxnot : x ∉ powersOfTwo)
    (hx1 : Reachable q d x 1) :
    ∃ m : ℕ, Odd m ∧ 1 < m ∧ ReachableFloor (Reachable q d) x m := by
  obtain ⟨a, m, hm_odd, hx_eq⟩ := exists_pow_two_mul_odd x hxpos
  have hm_pos : 0 < m := by
    obtain ⟨k, rfl⟩ := hm_odd
    omega
  have hm_ne_one : m ≠ 1 := by
    rintro rfl
    rw [mem_powersOfTwo_iff] at hxnot
    exact hxnot ⟨a, by simpa using hx_eq⟩
  have hm_gt_one : 1 < m := by omega
  have ha_eq : (collatzGen q d)^[a] x = m := by
    rw [hx_eq, iterate_collatzGen_two_pow_mul a le_rfl, Nat.sub_self, pow_zero, one_mul]
  have hxm : Reachable q d x m := (reachable_iff q d x m).mpr ⟨hxpos, hm_pos, a, ha_eq⟩
  have hm_nc : m ∉ terminalCycle s := fun hmC ↦
    hm_ne_one (eq_one_of_mem_terminalCycle_of_odd hmC hm_odd)
  refine ⟨m, hm_odd, hm_gt_one, ?_⟩
  rw [reachableFloor_iff]
  refine ⟨hxm, fun z hxz hzm ↦ ?_⟩
  rw [reachable_iff] at hxz hzm
  obtain ⟨_, _, i, hi⟩ := hxz
  obtain ⟨_, _, j, hj⟩ := hzm
  have hji_eq : (collatzGen q d)^[j + i] x = (collatzGen q d)^[a] x := by
    rw [Function.iterate_add_apply, hi, hj, ha_eq]
  have hia : a = j + i := by
    have hanc : (collatzGen q d)^[a] x ∉ terminalCycle s := by
      rw [ha_eq]
      exact hm_nc
    exact single_visit_unique hq hd hpow hx1 hanc hji_eq.symm
  have hile : i ≤ a := by omega
  have hz_eq : z = 2 ^ (a - i) * m := by
    rw [← hi, hx_eq, iterate_collatzGen_two_pow_mul i hile]
  have hpow_pos : 1 ≤ 2 ^ (a - i) := pow_pos (by omega : 0 < 2) (a - i)
  rw [hz_eq]
  exact Nat.le_mul_of_pos_left m hpow_pos

/-! ### Obstruction Counterexample at `q = 5, d = 1` -/

/-- `3` is not a power of `2`. -/
theorem three_not_mem_powersOfTwo : (3 : ℕ) ∉ powersOfTwo := by
  rw [mem_powersOfTwo_iff]
  rintro ⟨k, hk⟩
  match k with
  | 0 | 1 => norm_num at hk
  | k + 2 =>
    have h4 : 4 ≤ 2 ^ (k + 2) := by
      have : 2 ^ 2 ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      norm_num at this
      exact this
    omega

private theorem collatzGen_five_one_three : collatzGen 5 1 3 = 8 := by
  rw [collatzGen_of_odd 5 1 (by decide)]

private theorem collatzGen_five_one_eight : collatzGen 5 1 8 = 4 := by
  rw [collatzGen_of_even 5 1 (by decide)]

private theorem collatzGen_five_one_four : collatzGen 5 1 4 = 2 := by
  rw [collatzGen_of_even 5 1 (by decide)]

private theorem collatzGen_five_one_two : collatzGen 5 1 2 = 1 := by
  rw [collatzGen_of_even 5 1 (by decide)]

private theorem collatzGen_five_one_one : collatzGen 5 1 1 = 3 := by
  rw [collatzGen_of_odd 5 1 (by decide)]

private theorem iterate_five_one_five_three : (collatzGen 5 1)^[5] 3 = 3 := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply,
    collatzGen_five_one_three, collatzGen_five_one_eight, collatzGen_five_one_four,
    collatzGen_five_one_two, collatzGen_five_one_one]

private theorem iterate_five_one_mod_five (k : ℕ) :
    (collatzGen 5 1)^[k] 3 = (collatzGen 5 1)^[k % 5] 3 := by
  have hmul : ∀ m : ℕ, (collatzGen 5 1)^[5 * m] 3 = 3 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, iterate_five_one_five_three, ih]
  have hsplit : k = k % 5 + 5 * (k / 5) := (Nat.mod_add_div k 5).symm
  conv_lhs => rw [hsplit, Function.iterate_add_apply, hmul]

private theorem iterate_five_one_one_three : (collatzGen 5 1)^[1] 3 = 8 := by
  simpa using collatzGen_five_one_three

private theorem iterate_five_one_two_three : (collatzGen 5 1)^[2] 3 = 4 := by
  rw [Function.iterate_succ_apply', iterate_five_one_one_three]
  exact collatzGen_five_one_eight

private theorem iterate_five_one_three_three : (collatzGen 5 1)^[3] 3 = 2 := by
  rw [Function.iterate_succ_apply', iterate_five_one_two_three]
  exact collatzGen_five_one_four

private theorem iterate_five_one_four_three : (collatzGen 5 1)^[4] 3 = 1 := by
  rw [Function.iterate_succ_apply', iterate_five_one_three_three]
  exact collatzGen_five_one_two

/-- Under `collatzGen 5 1`, the integers reachable from `3` form the cycle `{3, 8, 4, 2, 1}`. -/
theorem reachable_five_one_three_iff (z : ℕ) :
    Reachable 5 1 3 z ↔ z ∈ ({3, 8, 4, 2, 1} : Set ℕ) := by
  constructor
  · intro hz
    rw [reachable_iff] at hz
    obtain ⟨_, _, k, rfl⟩ := hz
    rw [iterate_five_one_mod_five]
    set r : ℕ := k % 5
    have hr : r < 5 := Nat.mod_lt k (by omega)
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
    rcases hcases with h0 | h1 | h2 | h3 | h4
    · rw [h0, Function.iterate_zero_apply]
      simp
    · rw [h1, iterate_five_one_one_three]
      simp
    · rw [h2, iterate_five_one_two_three]
      simp
    · rw [h3, iterate_five_one_three_three]
      simp
    · rw [h4, iterate_five_one_four_three]
      simp
  · intro hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact reachable_refl (by omega)
    · exact (reachable_iff 5 1 3 8).mpr ⟨by omega, by omega, 1, iterate_five_one_one_three⟩
    · exact (reachable_iff 5 1 3 4).mpr ⟨by omega, by omega, 2, iterate_five_one_two_three⟩
    · exact (reachable_iff 5 1 3 2).mpr ⟨by omega, by omega, 3, iterate_five_one_three_three⟩
    · exact (reachable_iff 5 1 3 1).mpr ⟨by omega, by omega, 4, iterate_five_one_four_three⟩

/-- For `(q, d) = (5, 1)`, `extractionPred (Reachable 5 1) 3` holds even though `3` is not a
power of `2`. -/
theorem extractionPred_five_one_three : extractionPred (Reachable 5 1) 3 := by
  rw [extractionPred_iff]
  refine ⟨?_, ?_⟩
  · rw [reachableFloor_iff]
    refine ⟨(reachable_five_one_three_iff 1).mpr (by simp), fun z h3z _ ↦ ?_⟩
    rw [reachable_iff] at h3z
    exact h3z.2.1
  · intro u hu hu1
    rw [reachableFloor_iff] at hu
    have hu_mem : u ∈ ({3, 8, 4, 2, 1} : Set ℕ) :=
      (reachable_five_one_three_iff u).mp hu.1
    have h13 : Reachable 5 1 1 3 :=
      (reachable_iff 5 1 1 3).mpr ⟨by omega, by omega, 1, collatzGen_five_one_one⟩
    have h31 : Reachable 5 1 3 1 := (reachable_five_one_three_iff 1).mpr (by simp)
    have h1u : Reachable 5 1 1 u := reachable_trans h13 hu.1
    have hu_le : u ≤ 1 := hu.2 1 h31 h1u
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu_mem
    rcases hu_mem with rfl | rfl | rfl | rfl | rfl <;> omega

end Papers.arxiv_2602_06066
