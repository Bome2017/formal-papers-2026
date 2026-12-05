module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Nicol, "Further Remarks on Separating
   Words", arXiv:2608.30928, https://arxiv.org/abs/2608.30928. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_30928.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Rotate
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Runs of Differences and Conjugate Words

Formalization of Sections 2 and 3 of John W. Nicol, "Further Remarks on Separating Words"
(`arXiv:2608.30928`).

## Main results

* `thm_few_runs` (`thm:few-runs`, `main.tex:116-122`): `sep w x = O(d log n)` for equal-length
  distinct binary words whose difference word has `d` runs.
* `cor_hamming_dist`, `cor_single_run`: Hamming-distance and single-run corollaries
  (`main.tex:147-151`).
* `prop_conjugate_lower` (`prop:conjugate-lower`, `main.tex:189-192`): `S(g) ≤ R(n, k)`.
* `prop_conjugate_gcd_upper` (`prop:conjugate-gcd-upper`, `main.tex:208-211`):
  `R(n, k) = O(g log^2 (n / g))`.
* `prop_small_shift` (`prop:small-shift`, `main.tex:243-246`): `R(n, k) ≤ 2 min(k, n - k) + 1`.
* `thm_conjugates` (`thm:conjugates`, `main.tex:173-182`): combined bounds for conjugate words.
-/

public section

namespace Papers.arxiv_2608_30928

/-! ### Section 2: Hamming distance and runs of differences (`thm:few-runs`) -/

/-- Parity fingerprint `a_{p, c}(u) = ∑_{j ≡ c (mod p)} u_j (mod 2)` in `ZMod 2`. -/
private def parityFingerprint (p : ℕ) (c : ZMod p) (u : List Bool) : ZMod 2 :=
  ∑ j ∈ Finset.range u.length, if (j : ZMod p) = c ∧ u[j]?.getD false = true then 1 else 0

private theorem parityFingerprint_nil (p : ℕ) (c : ZMod p) :
    parityFingerprint p c [] = 0 := by
  simp [parityFingerprint]

private theorem parityFingerprint_append_singleton (p : ℕ) (c : ZMod p) (u : List Bool) (a : Bool) :
    parityFingerprint p c (u ++ [a]) =
      if (u.length : ZMod p) = c ∧ a = true then
        parityFingerprint p c u + 1
      else parityFingerprint p c u := by
  unfold parityFingerprint
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
  have hpref :
      ∑ j ∈ Finset.range u.length,
        (if (j : ZMod p) = c ∧ (u ++ [a])[j]?.getD false = true then (1 : ZMod 2) else 0) =
      ∑ j ∈ Finset.range u.length,
        (if (j : ZMod p) = c ∧ u[j]?.getD false = true then (1 : ZMod 2) else 0) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [List.getElem?_append_left (Finset.mem_range.mp hj)]
  rw [hpref, List.getElem?_append_right (le_refl u.length), Nat.sub_self, List.getElem?_cons_zero]
  simp only [Option.getD_some]
  split_ifs <;> simp

private theorem parityFingerprint_diffWord (p : ℕ) (c : ZMod p) {w x : List Bool}
    (hlen : w.length = x.length) :
    parityFingerprint p c (diffWord w x) =
      parityFingerprint p c w + parityFingerprint p c x := by
  unfold parityFingerprint
  rw [diffWord_length, hlen, min_self, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hjx : j < x.length := Finset.mem_range.mp hj
  have hjw : j < w.length := hlen ▸ hjx
  have hjd : j < (diffWord w x).length := by rw [diffWord_length, hlen, min_self]; exact hjx
  rw [List.getElem?_eq_getElem hjd, List.getElem?_eq_getElem hjw, List.getElem?_eq_getElem hjx,
    Option.getD_some, Option.getD_some, Option.getD_some, diffWord_getElem hjd]
  by_cases hmod : (j : ZMod p) = c
  · simp only [hmod, true_and]
    cases w[j]'hjw <;> cases x[j]'hjx <;> decide
  · simp [hmod]

private theorem boundary_parity_eq_sum_fingerprints (p : ℕ) (b : ℕ) (Δ : List Bool) :
    (∑ i ∈ boundarySet Δ, if (i : ZMod p) = (b : ZMod p) then (1 : ZMod 2) else 0) =
      parityFingerprint p ((b : ZMod p) - 1) Δ + parityFingerprint p (b : ZMod p) Δ := by
  have hfilter :
      (∑ i ∈ boundarySet Δ, if (i : ZMod p) = (b : ZMod p) then (1 : ZMod 2) else 0) =
      ∑ i ∈ Finset.range (Δ.length + 1),
        if (i : ZMod p) = (b : ZMod p) ∧ isBoundary Δ i then (1 : ZMod 2) else 0 := by
    rw [boundarySet_eq_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h1 : isBoundary Δ i <;> by_cases h2 : (i : ZMod p) = (b : ZMod p) <;> simp [h1, h2]
  rw [hfilter]
  have hsplit : ∀ i : ℕ,
      (if (i : ZMod p) = (b : ZMod p) ∧ isBoundary Δ i then (1 : ZMod 2) else 0) =
      (if (i : ZMod p) = (b : ZMod p) ∧ prevBit Δ i = true then (1 : ZMod 2) else 0) +
      (if (i : ZMod p) = (b : ZMod p) ∧ Δ[i]?.getD false = true then (1 : ZMod 2) else 0) := by
    intro i
    by_cases hmod : (i : ZMod p) = (b : ZMod p)
    · simp only [hmod, true_and, isBoundary_iff]
      cases prevBit Δ i <;> cases Δ[i]?.getD false <;> decide
    · simp [hmod]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_range_succ']
    simp only [prevBit_zero, prevBit_succ, Bool.false_eq_true, and_false, ↓reduceIte, add_zero]
    unfold parityFingerprint
    apply Finset.sum_congr rfl
    intro j _
    have hiff : (j : ZMod p) + 1 = (b : ZMod p) ↔ (j : ZMod p) = (b : ZMod p) - 1 := by
      constructor <;> intro h
      · exact eq_sub_of_add_eq h
      · rw [h, sub_add_cancel]
    simp [hiff]
  · rw [Finset.sum_range_succ]
    simp [parityFingerprint]

/-- The `2p`-state DFA computing `parityFingerprint p c u`. -/
private def parityDFA (p : ℕ) (c : ZMod p) (target : ZMod 2) :
    DFA Bool (ZMod 2 × ZMod p) where
  step s bit := (if s.2 = c ∧ bit = true then s.1 + 1 else s.1, s.2 + 1)
  start := (0, 0)
  accept := {s | s.1 = target}

private theorem parityDFA_eval (p : ℕ) (c : ZMod p) (target : ZMod 2) (u : List Bool) :
    (parityDFA p c target).eval u = (parityFingerprint p c u, (u.length : ZMod p)) := by
  induction u using List.reverseRecOn with
  | nil =>
    simp [parityDFA, parityFingerprint_nil]
  | append_singleton u a ih =>
    rw [DFA.eval_append_singleton, ih, parityFingerprint_append_singleton]
    by_cases h : (u.length : ZMod p) = c ∧ a = true <;>
      simp [parityDFA, h, List.length_append]

/-- Explicit prime-based separation bound for Theorem 1 (`thm:few-runs`). -/
private theorem sep_le_two_mul_prime_of_unique_boundary {w x : List Bool} {p b : ℕ}
    (hlen : w.length = x.length) (hp : p.Prime)
    (hb : b ∈ boundarySet (diffWord w x))
    (huniq : ∀ i ∈ boundarySet (diffWord w x), (i : ZMod p) = (b : ZMod p) → i = b) :
    sep w x ≤ 2 * p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hsum_one :
      (∑ i ∈ boundarySet (diffWord w x),
        if (i : ZMod p) = (b : ZMod p) then (1 : ZMod 2) else 0) = 1 := by
    rw [Finset.sum_eq_single b]
    · simp
    · intro i hi hne
      have hne_mod : (i : ZMod p) ≠ (b : ZMod p) := fun h ↦ hne (huniq i hi h)
      simp [hne_mod]
    · intro hnot
      exact False.elim (hnot hb)
  rw [boundary_parity_eq_sum_fingerprints] at hsum_one
  have hc : ∃ c : ZMod p, parityFingerprint p c (diffWord w x) ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 := hall ((b : ZMod p) - 1)
    have h1 := hall (b : ZMod p)
    rw [h0, h1, zero_add] at hsum_one
    exact zero_ne_one hsum_one
  rcases hc with ⟨c, hc⟩
  rw [parityFingerprint_diffWord p c hlen] at hc
  have hne_fp : parityFingerprint p c w ≠ parityFingerprint p c x := by
    intro heq
    rw [heq] at hc
    exact hc (CharTwo.add_self_eq_zero _)
  let M := parityDFA p c (parityFingerprint p c w)
  have hsep : DFASeparates M w x := by
    rw [dfaSeparates_iff, DFA.mem_accepts, DFA.mem_accepts]
    dsimp only [M]
    rw [parityDFA_eval, parityDFA_eval]
    simp only [parityDFA, Set.mem_ofPred_eq]
    intro heq
    exact hne_fp (Eq.mp heq trivial).symm
  have hcard := sep_le_card hsep
  simpa [Fintype.card_prod, ZMod.card] using hcard

/-- **Theorem 1** (`thm:few-runs`, `main.tex:116-122`): if `w ≠ x` are binary words of length
`n ≥ 2` whose difference word has `d` runs, then `sep w x = O(d log n)`. -/
theorem thm_few_runs :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (w x : List Bool), 2 ≤ n → w.length = n → x.length = n → w ≠ x →
      (sep w x : ℝ) ≤ C * (diffRuns w x : ℝ) * Real.logb 2 n := by
  obtain ⟨C₀, hC₀_pos, hprime⟩ := exists_prime_not_dvd_bound
  refine ⟨8 * C₀, by positivity, fun n w x hn hw hx hne ↦ ?_⟩
  have hlen : w.length = x.length := hw.trans hx.symm
  let Δ := diffWord w x
  have hΔlen : Δ.length = n := by simp [Δ, diffWord_length, hw, hx]
  have hd_pos : 0 < diffRuns w x := diffRuns_pos_of_ne hlen hne
  have hBcard : (boundarySet Δ).card = 2 * diffRuns w x :=
    card_boundarySet_diffWord w x
  have hBnonempty : (boundarySet Δ).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨b, hb⟩ := hBnonempty
  let M : ℕ := ∏ i ∈ (boundarySet Δ).erase b, Int.natAbs ((i : ℤ) - (b : ℤ))
  have hM_pos : 0 < M := by
    apply Finset.prod_pos
    intro i hi
    have hne_ib : i ≠ b := (Finset.mem_erase.mp hi).1
    exact Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne_ib))
  have hM_le : M ≤ (n + 1) ^ (2 * diffRuns w x - 1) := by
    have hcard_erase : ((boundarySet Δ).erase b).card = 2 * diffRuns w x - 1 := by
      rw [Finset.card_erase_of_mem hb, hBcard]
    calc M ≤ ∏ _i ∈ (boundarySet Δ).erase b, (n + 1) := by
          refine Finset.prod_le_prod fun i hi ↦ ?_
          have hi_lt : i < n + 1 :=
            hΔlen ▸ (mem_boundarySet_iff.mp (Finset.mem_erase.mp hi).2).1
          have hb_lt : b < n + 1 :=
            hΔlen ▸ (mem_boundarySet_iff.mp hb).1
          omega
      _ = (n + 1) ^ ((boundarySet Δ).erase b).card := Finset.prod_const _
      _ = (n + 1) ^ (2 * diffRuns w x - 1) := by rw [hcard_erase]
  have hlog_ge_one : (1 : ℝ) ≤ Real.logb 2 n := by
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 n := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2
  have hlog_n1 : Real.logb 2 (n + 1 : ℕ) ≤ 2 * Real.logb 2 n := by
    have hle_sq : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : n + 1 ≤ n * n := by nlinarith
      have hcast : ((n + 1 : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast this
      simpa [sq] using hcast
    calc Real.logb 2 (n + 1 : ℕ) ≤ Real.logb 2 ((n : ℝ) ^ 2) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hle_sq
      _ = 2 * Real.logb 2 n := by rw [Real.logb_pow]; norm_num
  have hlogM_le : Real.logb 2 M ≤ 4 * (diffRuns w x : ℝ) * Real.logb 2 n := by
    have hM_le_r : (M : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (2 * diffRuns w x - 1) := by
      exact_mod_cast hM_le
    calc Real.logb 2 M ≤ Real.logb 2 (((n + 1 : ℕ) : ℝ) ^ (2 * diffRuns w x - 1)) :=
          Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hM_pos) hM_le_r
      _ = ((2 * diffRuns w x - 1 : ℕ) : ℝ) * Real.logb 2 (n + 1 : ℕ) := Real.logb_pow _ _ _
      _ ≤ (2 * (diffRuns w x : ℝ)) * (2 * Real.logb 2 n) := by
          have hcoef : ((2 * diffRuns w x - 1 : ℕ) : ℝ) ≤ 2 * (diffRuns w x : ℝ) := by
            have : 2 * diffRuns w x - 1 ≤ 2 * diffRuns w x := Nat.sub_le _ _
            exact_mod_cast this
          have hlog_nn : 0 ≤ Real.logb 2 (n + 1 : ℕ) :=
            Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n + 1))
          exact mul_le_mul hcoef hlog_n1 hlog_nn (by positivity)
      _ = 4 * (diffRuns w x : ℝ) * Real.logb 2 n := by ring
  have hx_ge : (1 : ℝ) ≤ 4 * (diffRuns w x : ℝ) * Real.logb 2 n := by
    have hd1 : (1 : ℝ) ≤ (diffRuns w x : ℝ) := by exact_mod_cast hd_pos
    nlinarith
  obtain ⟨p, hp, hndvd, hp_le⟩ := hprime M hM_pos _ hx_ge hlogM_le
  have huniq : ∀ i ∈ boundarySet Δ, (i : ZMod p) = (b : ZMod p) → i = b := by
    intro i hi hmod
    by_contra hne_ib
    have hi_er : i ∈ (boundarySet Δ).erase b := Finset.mem_erase.mpr ⟨hne_ib, hi⟩
    have hdvd_diff : p ∣ Int.natAbs ((i : ℤ) - (b : ℤ)) := by
      rw [← Int.natCast_dvd]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd ((i : ℤ) - (b : ℤ)) p).mp (by
        push_cast; exact sub_eq_zero.mpr hmod)
    exact hndvd (dvd_trans hdvd_diff (Finset.dvd_prod_of_mem _ hi_er))
  have hsep : sep w x ≤ 2 * p := sep_le_two_mul_prime_of_unique_boundary hlen hp hb huniq
  calc (sep w x : ℝ) ≤ (2 * p : ℕ) := by exact_mod_cast hsep
    _ = 2 * (p : ℝ) := by push_cast; ring
    _ ≤ 2 * (C₀ * (4 * (diffRuns w x : ℝ) * Real.logb 2 n)) := by linarith
    _ = (8 * C₀) * (diffRuns w x : ℝ) * Real.logb 2 n := by ring

/-- Hamming-distance corollary (`main.tex:147`): if `w ≠ x` have length `n ≥ 2` and Hamming
distance `h`, then `sep w x = O(h log n)`. -/
theorem cor_hamming_dist :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (w x : List Bool), 2 ≤ n → w.length = n → x.length = n → w ≠ x →
      (sep w x : ℝ) ≤ C * (listHammingDist w x : ℝ) * Real.logb 2 n := by
  obtain ⟨C, hC_pos, hthm⟩ := thm_few_runs
  refine ⟨C, hC_pos, fun n w x hn hw hx hne ↦ ?_⟩
  have hlog_nn : 0 ≤ Real.logb 2 n :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
  have hd_le : (diffRuns w x : ℝ) ≤ (listHammingDist w x : ℝ) := by
    exact_mod_cast diffRuns_le_listHammingDist w x
  calc (sep w x : ℝ) ≤ C * (diffRuns w x : ℝ) * Real.logb 2 n := hthm n w x hn hw hx hne
    _ ≤ C * (listHammingDist w x : ℝ) * Real.logb 2 n := by
        have h1 : C * (diffRuns w x : ℝ) ≤ C * (listHammingDist w x : ℝ) :=
          mul_le_mul_of_nonneg_left hd_le hC_pos.le
        exact mul_le_mul_of_nonneg_right h1 hlog_nn

/-- Single-run corollary (`main.tex:149-151`): words differing on a single complemented interval
(`diffRuns w x = 1`) are separated with `O(log n)` states. -/
theorem cor_single_run :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (w x : List Bool), 2 ≤ n → w.length = n → x.length = n → w ≠ x →
      diffRuns w x = 1 → (sep w x : ℝ) ≤ C * Real.logb 2 n := by
  obtain ⟨C, hC_pos, hthm⟩ := thm_few_runs
  refine ⟨C, hC_pos, fun n w x hn hw hx hne h1 ↦ ?_⟩
  simpa [h1] using hthm n w x hn hw hx hne

/-! ### Section 3: Conjugate words (`thm:conjugates`) -/

/-- Repeating a word `m` times by concatenation. -/
private def wordPow {α : Type*} (w : List α) (m : ℕ) : List α :=
  (List.replicate m w).flatten

private theorem wordPow_length {α : Type*} (w : List α) (m : ℕ) :
    (wordPow w m).length = m * w.length := by
  simp [wordPow, List.length_flatten]

private theorem wordPow_succ {α : Type*} (w : List α) (m : ℕ) :
    wordPow w (m + 1) = w ++ wordPow w m := by
  simp [wordPow, List.replicate_succ]

private theorem dfa_evalFrom_wordPow_eq {α σ : Type*} (M : DFA α σ) {x y : List α}
    (hxy : ∀ q : σ, M.evalFrom q x = M.evalFrom q y) (m : ℕ) (q : σ) :
    M.evalFrom q (wordPow x m) = M.evalFrom q (wordPow y m) := by
  induction m generalizing q with
  | zero => simp [wordPow]
  | succ m ih =>
    rw [wordPow_succ, wordPow_succ, DFA.evalFrom_of_append, DFA.evalFrom_of_append, hxy q, ih]

private theorem wordPow_append {α : Type*} (w : List α) (r s : ℕ) :
    wordPow w r ++ wordPow w s = wordPow w (r + s) := by
  induction r with
  | zero => simp [wordPow]
  | succ r ih =>
    rw [wordPow_succ, List.append_assoc, ih, Nat.succ_add, wordPow_succ]

/-- **Proposition 3** (`prop:conjugate-lower`, `main.tex:189-192`): `S(gcd(n, k)) ≤ R(n, k)`. -/
theorem prop_conjugate_lower {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    S (Nat.gcd n k) ≤ R n k := by
  set g := Nat.gcd n k
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right n hk
  have hg_dvd_k : g ∣ k := Nat.gcd_dvd_right n k
  have hg_dvd_n : g ∣ n := Nat.gcd_dvd_left n k
  set r := k / g
  set s := (n - k) / g
  have hrg : r * g = k := Nat.div_mul_cancel hg_dvd_k
  have hsg : s * g = n - k := Nat.div_mul_cancel (Nat.dvd_sub hg_dvd_n hg_dvd_k)
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hrg; omega
  have hs_pos : 0 < s := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hsg; omega
  apply S_le
  intro x y hx hy hxy
  let W := wordPow x r ++ wordPow y s
  have hWlen : W.length = n := by
    simp only [W, List.length_append, wordPow_length, hx, hy]
    omega
  have hrot : W.rotate k = wordPow y s ++ wordPow x r := by
    have hk_eq : k = (wordPow x r).length := by rw [wordPow_length, hx]; exact hrg.symm
    rw [hk_eq]
    exact List.rotate_append_length_eq (wordPow x r) (wordPow y s)
  have hWne : W ≠ W.rotate k := by
    intro heq
    rw [hrot] at heq
    have htake := congrArg (List.take g) heq
    have hr1 : wordPow x r = x ++ wordPow x (r - 1) := by
      have : r = (r - 1) + 1 := by omega
      conv_lhs => rw [this, wordPow_succ]
    have hs1 : wordPow y s = y ++ wordPow y (s - 1) := by
      have : s = (s - 1) + 1 := by omega
      conv_lhs => rw [this, wordPow_succ]
    simp only [W, hr1, hs1, List.append_assoc] at htake
    rw [List.take_left' hx, List.take_left' hy] at htake
    exact hxy htake
  have hsep_le : sep x y ≤ sep W (W.rotate k) := by
    obtain ⟨M, hM⟩ := exists_dfa_separating hWne
    have hex_q : ∃ q : Fin (sep W (W.rotate k)), M.evalFrom q x ≠ M.evalFrom q y := by
      by_contra hall
      push Not at hall
      have hW_eq : M.eval W = M.eval (W.rotate k) := by
        calc M.eval W = M.evalFrom M.start (wordPow x r ++ wordPow y s) := rfl
          _ = M.evalFrom (M.evalFrom M.start (wordPow x r)) (wordPow y s) :=
              M.evalFrom_of_append M.start _ _
          _ = M.evalFrom (M.evalFrom M.start (wordPow y r)) (wordPow y s) := by
              rw [dfa_evalFrom_wordPow_eq M hall r M.start]
          _ = M.evalFrom M.start (wordPow y (r + s)) := by
              rw [← M.evalFrom_of_append, wordPow_append]
          _ = M.evalFrom M.start (wordPow y s ++ wordPow y r) := by
              rw [Nat.add_comm, ← wordPow_append]
          _ = M.evalFrom (M.evalFrom M.start (wordPow y s)) (wordPow y r) :=
              M.evalFrom_of_append M.start _ _
          _ = M.evalFrom (M.evalFrom M.start (wordPow y s)) (wordPow x r) :=
              (dfa_evalFrom_wordPow_eq M hall r _).symm
          _ = M.eval (wordPow y s ++ wordPow x r) := (M.evalFrom_of_append M.start _ _).symm
          _ = M.eval (W.rotate k) := congrArg M.eval hrot.symm
      exact (dfaSeparates_iff.mp hM) (by simp [DFA.mem_accepts, hW_eq])
    rcases hex_q with ⟨q, hq⟩
    let M' : DFA Bool (Fin (sep W (W.rotate k))) :=
      { step := M.step, start := q, accept := {M.evalFrom q x} }
    have hM' : DFASeparates M' x y := dfaSeparates_of_eval_ne M' hq
    simpa using sep_le_card hM'
  exact le_trans hsep_le (sep_rotate_le_R hWlen hWne)

/-- Modular counter DFA tracking position modulo `g * p` and counting `true` bits in residue
class `r₀` modulo `p`. -/
private def modCountDFA (g p : ℕ) (r₀ : ZMod (g * p)) (target : ZMod p) :
    DFA Bool (ZMod (g * p) × ZMod p) where
  step s bit := (s.1 + 1, if s.1 = r₀ ∧ bit = true then s.2 + 1 else s.2)
  start := (0, 0)
  accept := {s | s.2 = target}

private def modCount (g p : ℕ) (r₀ : ZMod (g * p)) (u : List Bool) : ZMod p :=
  ∑ i ∈ Finset.range u.length, if (i : ZMod (g * p)) = r₀ ∧ u[i]?.getD false = true then 1 else 0

private theorem modCountDFA_eval (g p : ℕ) (r₀ : ZMod (g * p)) (target : ZMod p) (u : List Bool) :
    (modCountDFA g p r₀ target).eval u = ((u.length : ZMod (g * p)), modCount g p r₀ u) := by
  induction u using List.reverseRecOn with
  | nil =>
    simp [modCountDFA, modCount]
  | append_singleton u a ih =>
    rw [DFA.eval_append_singleton, ih]
    simp only [modCountDFA, modCount, List.length_append, List.length_singleton, Nat.cast_add,
      Nat.cast_one, Finset.sum_range_succ]
    have hpref :
        ∑ i ∈ Finset.range u.length,
          (if (i : ZMod (g * p)) = r₀ ∧ (u ++ [a])[i]?.getD false = true then (1 : ZMod p)
           else 0) =
        ∑ i ∈ Finset.range u.length,
          (if (i : ZMod (g * p)) = r₀ ∧ u[i]?.getD false = true then (1 : ZMod p) else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [List.getElem?_append_left (Finset.mem_range.mp hi)]
    rw [hpref, List.getElem?_append_right (le_refl u.length), Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some]
    split_ifs <;> simp

private theorem mul_add_lt_mul {a b c d : ℕ} (ha : a < b) (hc : c < d) :
    a * d + c < b * d := by
  have h1 : (a + 1) * d ≤ b * d := Nat.mul_le_mul_right d ha
  rw [add_mul, one_mul] at h1
  omega

private theorem mul_add_mod_mul_eq {a b c d : ℕ} (hb : 0 < b) (hc : c < d) :
    (a * d + c) % (b * d) = (a % b) * d + c := by
  have hlt : (a % b) * d + c < b * d := mul_add_lt_mul (Nat.mod_lt a hb) hc
  have hdiv : a = b * (a / b) + a % b := (Nat.div_add_mod a b).symm
  have heq : a * d + c = (a / b) * (b * d) + ((a % b) * d + c) := by
    calc a * d + c = (b * (a / b) + a % b) * d + c := by rw [← hdiv]
      _ = (a / b) * (b * d) + ((a % b) * d + c) := by ring
  rw [heq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]

/-- **Proposition 4** (`prop:conjugate-gcd-upper`, `main.tex:208-211`):
`R(n, k) = O(g log^2(n / g))` where `g = gcd(n, k)`. -/
theorem prop_conjugate_gcd_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ (n k : ℕ), 0 < k → k < n →
      (R n k : ℝ) ≤
        C * (Nat.gcd n k : ℝ) * (Real.logb 2 ((n / Nat.gcd n k : ℕ) : ℝ)) ^ 2 := by
  obtain ⟨C₀, hC₀_pos, hprime⟩ := exists_prime_not_dvd_bound
  refine ⟨(2 * C₀) ^ 2, by positivity, fun n k hk hkn ↦ ?_⟩
  set g := Nat.gcd n k
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right n hk
  have hg_dvd_k : g ∣ k := Nat.gcd_dvd_right n k
  have hg_dvd_n : g ∣ n := Nat.gcd_dvd_left n k
  set r := k / g
  set l := (n - k) / g
  set m := n / g
  have hrg : r * g = k := Nat.div_mul_cancel hg_dvd_k
  have hlg : l * g = n - k := Nat.div_mul_cancel (Nat.dvd_sub hg_dvd_n hg_dvd_k)
  have hmg : m * g = n := Nat.div_mul_cancel hg_dvd_n
  have hm_eq : r + l = m := by
    have : (r + l) * g = m * g := by rw [add_mul, hrg, hlg, hmg]; omega
    exact Nat.eq_of_mul_eq_mul_right hg_pos this
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hrg; omega
  have hl_pos : 0 < l := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hlg; omega
  have hm_ge2 : 2 ≤ m := by omega
  have hcop_rl : Nat.Coprime r l := by
    have hcop_rm : Nat.Coprime r m := by
      have := Nat.coprime_div_gcd_div_gcd hg_pos (m := n) (n := k)
      exact this.symm
    rw [← hm_eq] at hcop_rm
    simpa [Nat.coprime_add_self_left] using hcop_rm
  have hlogm_ge1 : (1 : ℝ) ≤ Real.logb 2 (m : ℝ) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (m : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hm_ge2)
  have hbound_R : ∀ W : List Bool, W.length = n → W ≠ W.rotate k →
      (sep W (W.rotate k) : ℝ) ≤ (2 * C₀) ^ 2 * (g : ℝ) * (Real.logb 2 (m : ℝ)) ^ 2 := by
    intro W hWlen hWne
    let V := W.rotate k
    have hVlen : V.length = n := by simp [V, hWlen]
    -- Find a residue class `t < g` whose subword `j ↦ W[j * g + t]` is nonconstant.
    have hex_t : ∃ t < g, ∃ j₁ < m, ∃ j₂ < m,
        W[j₁ * g + t]?.getD false ≠ W[j₂ * g + t]?.getD false := by
      by_contra hall
      push Not at hall
      apply hWne
      apply List.ext_getElem (by rw [hWlen, hVlen])
      intro i hiW hiV
      let t := i % g
      let j := i / g
      have ht : t < g := Nat.mod_lt i hg_pos
      have hij : j * g + t = i := by
        dsimp only [j, t]
        rw [mul_comm]
        exact Nat.div_add_mod i g
      have hj : j < m := by
        have hlt : j * g < m * g := by omega
        exact Nat.lt_of_mul_lt_mul_right hlt
      let j' := (j + r) % m
      have hj' : j' < m := Nat.mod_lt _ (by omega)
      have hidx : (i + k) % n = j' * g + t := by
        have h1 : i + k = (j + r) * g + t := by
          calc i + k = (j * g + t) + r * g := by rw [hij, hrg]
            _ = (j + r) * g + t := by ring
        rw [h1, ← hmg]
        exact mul_add_mod_mul_eq (by omega) ht
      have hVi : V[i]'hiV = W[(i + k) % n]'(by rw [hWlen]; exact Nat.mod_lt _ (by omega)) := by
        simp only [V, List.getElem_rotate, hWlen]
      have hEq := hall t ht j hj j' hj'
      have hlt1 : j * g + t < W.length := by rw [hij]; exact hiW
      have hlt2 : j' * g + t < W.length := by rw [← hidx, hWlen]; exact Nat.mod_lt _ (by omega)
      rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2, Option.getD_some,
        Option.getD_some] at hEq
      rw [hVi]
      simpa [hij, hidx] using hEq
    rcases hex_t with ⟨t, ht, j₁, hj₁, j₂, hj₂, hnonconst⟩
    let u : ℕ → Bool := fun j ↦ W[j * g + t]?.getD false
    let v : ℕ → Bool := fun j ↦ V[j * g + t]?.getD false
    have hv_eq : ∀ j < m, v j = u ((j + r) % m) := by
      intro j hj
      have hltV : j * g + t < V.length := by
        rw [hVlen, ← hmg]
        exact mul_add_lt_mul hj ht
      have hltW : ((j + r) % m) * g + t < W.length := by
        rw [hWlen, ← hmg]
        exact mul_add_lt_mul (Nat.mod_lt _ (by omega)) ht
      have hidx : (j * g + t + k) % n = ((j + r) % m) * g + t := by
        have h1 : j * g + t + k = (j + r) * g + t := by
          calc j * g + t + k = j * g + t + r * g := by rw [hrg]
            _ = (j + r) * g + t := by ring
        rw [h1, ← hmg]
        exact mul_add_mod_mul_eq (by omega) ht
      simp only [u, v, List.getElem?_eq_getElem hltV, List.getElem?_eq_getElem hltW,
        Option.getD_some, V, List.getElem_rotate, hWlen, hidx]
    -- Count wrapping (`b`) and non-wrapping (`a`) `1`s in `u`.
    let a : ℕ := ((Finset.Ico r m).filter (fun i ↦ u i = true)).card
    let b : ℕ := ((Finset.range r).filter (fun i ↦ u i = true)).card
    have ha_le : a ≤ l := by
      calc a ≤ (Finset.Ico r m).card := Finset.card_filter_le _ _
        _ = m - r := Nat.card_Ico r m
        _ = l := by omega
    have hb_le : b ≤ r := by
      calc b ≤ (Finset.range r).card := Finset.card_filter_le _ _
        _ = r := Finset.card_range r
    let Δ : ℤ := (l : ℤ) * (b : ℤ) - (r : ℤ) * (a : ℤ)
    have hΔ_eq :
        (∑ j ∈ Finset.range m, (j : ℤ) * (if v j then 1 else 0)) -
        (∑ i ∈ Finset.range m, (i : ℤ) * (if u i then 1 else 0)) = Δ := by
      have hv_split :
          ∑ j ∈ Finset.range m, (j : ℤ) * (if v j then 1 else 0) =
          (∑ j ∈ Finset.range l, (j : ℤ) * (if u (j + r) then 1 else 0)) +
          (∑ j ∈ Finset.Ico l m, (j : ℤ) * (if u (j - l) then 1 else 0)) := by
        rw [← Finset.sum_range_add_sum_Ico _ (show l ≤ m by omega)]
        congr 1
        · apply Finset.sum_congr rfl
          intro j hj
          have hjl : j < l := Finset.mem_range.mp hj
          rw [hv_eq j (by omega), Nat.mod_eq_of_lt (by omega)]
        · apply Finset.sum_congr rfl
          intro j hj
          have hjm := Finset.mem_Ico.mp hj
          rw [hv_eq j hjm.2]
          have hmod : (j + r) % m = j - l := by
            have h1 : j + r = m + (j - l) := by omega
            rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
      have hu_split :
          ∑ i ∈ Finset.range m, (i : ℤ) * (if u i then 1 else 0) =
          (∑ i ∈ Finset.range r, (i : ℤ) * (if u i then 1 else 0)) +
          (∑ i ∈ Finset.Ico r m, (i : ℤ) * (if u i then 1 else 0)) :=
        (Finset.sum_range_add_sum_Ico _ (show r ≤ m by omega)).symm
      have hshift1 :
          ∑ j ∈ Finset.range l, (j : ℤ) * (if u (j + r) then 1 else 0) =
          ∑ i ∈ Finset.Ico r m, ((i : ℤ) - (r : ℤ)) * (if u i then 1 else 0) := by
        refine Finset.sum_bij (fun j _ ↦ j + r) ?_ ?_ ?_ ?_
        · intro j hj
          have hjl := Finset.mem_range.mp hj
          simp only [Finset.mem_Ico]
          omega
        · intro j₁ _ j₂ _ h; omega
        · intro i hi
          have him := Finset.mem_Ico.mp hi
          exact ⟨i - r, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j _
          push_cast
          ring
      have hshift2 :
          ∑ j ∈ Finset.Ico l m, (j : ℤ) * (if u (j - l) then 1 else 0) =
          ∑ i ∈ Finset.range r, ((i : ℤ) + (l : ℤ)) * (if u i then 1 else 0) := by
        refine Finset.sum_bij (fun j _ ↦ j - l) ?_ ?_ ?_ ?_
        · intro j hj
          have hjm := Finset.mem_Ico.mp hj
          exact Finset.mem_range.mpr (by omega)
        · intro j₁ hj₁ j₂ hj₂ h
          have h1 := (Finset.mem_Ico.mp hj₁).1
          have h2 := (Finset.mem_Ico.mp hj₂).1
          omega
        · intro i hi
          have hir := Finset.mem_range.mp hi
          exact ⟨i + l, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj
          have hjl := (Finset.mem_Ico.mp hj).1
          have hsub : ((j - l : ℕ) : ℤ) + (l : ℤ) = (j : ℤ) := by omega
          rw [hsub]
      have ha_sum : ∑ i ∈ Finset.Ico r m, (if u i then (1 : ℤ) else 0) = (a : ℤ) := by
        simp [a, Finset.sum_boole]
      have hb_sum : ∑ i ∈ Finset.range r, (if u i then (1 : ℤ) else 0) = (b : ℤ) := by
        simp [b, Finset.sum_boole]
      rw [hv_split, hu_split, hshift1, hshift2]
      simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ha_sum, hb_sum]
      ring
    have hΔ_ne : Δ ≠ 0 := by
      intro h0
      have hlb : l * b = r * a := by
        have : (l : ℤ) * (b : ℤ) = (r : ℤ) * (a : ℤ) := sub_eq_zero.mp h0
        exact_mod_cast this
      have hl_dvd_a : l ∣ a := hcop_rl.symm.dvd_of_dvd_mul_left ⟨b, hlb.symm⟩
      have hr_dvd_b : r ∣ b := hcop_rl.dvd_of_dvd_mul_left ⟨a, hlb⟩
      have ha_cases : a = 0 ∨ a = l := by
        rcases hl_dvd_a with ⟨q, hq⟩
        rcases q with _ | _ | q
        · left; omega
        · right; omega
        · exfalso
          have h2l : 2 * l ≤ a := by
            rw [hq]
            have : l * 2 ≤ l * (q + 2) := Nat.mul_le_mul_left l (by omega)
            linarith
          omega
      rcases ha_cases with ha0 | hal
      · have hb0 : b = 0 := by
          rw [ha0, mul_zero] at hlb
          exact (Nat.mul_eq_zero.mp hlb).resolve_left hl_pos.ne'
        have hu_false : ∀ j < m, u j = false := by
          intro j hj
          by_cases hjr : j < r
          · by_contra htrue
            have ht' : u j = true := by cases h : u j <;> simp_all
            have hmem : j ∈ (Finset.range r).filter (fun i ↦ u i = true) :=
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjr, ht'⟩
            have := Finset.card_pos.mpr ⟨j, hmem⟩
            omega
          · by_contra htrue
            have ht' : u j = true := by cases h : u j <;> simp_all
            have hmem : j ∈ (Finset.Ico r m).filter (fun i ↦ u i = true) :=
              Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hj⟩, ht'⟩
            have := Finset.card_pos.mpr ⟨j, hmem⟩
            omega
        exact hnonconst ((hu_false j₁ hj₁).trans (hu_false j₂ hj₂).symm)
      · have hbr : b = r :=
          Nat.eq_of_mul_eq_mul_left hl_pos (by rw [hlb, hal, mul_comm])
        have hu_true : ∀ j < m, u j = true := by
          intro j hj
          by_cases hjr : j < r
          · have hfilt : (Finset.range r).filter (fun i ↦ u i = true) = Finset.range r :=
              Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
                (by rw [Finset.card_range]; exact hbr.ge)
            have hmem : j ∈ (Finset.range r).filter (fun i ↦ u i = true) := by
              rw [hfilt]; exact Finset.mem_range.mpr hjr
            exact (Finset.mem_filter.mp hmem).2
          · have hfilt : (Finset.Ico r m).filter (fun i ↦ u i = true) = Finset.Ico r m :=
              Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
                (by rw [Nat.card_Ico]; omega)
            have hmem : j ∈ (Finset.Ico r m).filter (fun i ↦ u i = true) := by
              rw [hfilt]; exact Finset.mem_Ico.mpr ⟨by omega, hj⟩
            exact (Finset.mem_filter.mp hmem).2
        exact hnonconst ((hu_true j₁ hj₁).trans (hu_true j₂ hj₂).symm)
    let M : ℕ := Δ.natAbs
    have hM_pos : 0 < M := Int.natAbs_pos.mpr hΔ_ne
    have hM_lt : M < m ^ 2 := by
      have h1 : (l : ℤ) * (b : ℤ) ≤ (l : ℤ) * (r : ℤ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hb_le) (Int.natCast_nonneg l)
      have h2 : (r : ℤ) * (a : ℤ) ≤ (r : ℤ) * (l : ℤ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast ha_le) (Int.natCast_nonneg r)
      have hlb_nn : 0 ≤ (l : ℤ) * (b : ℤ) := by positivity
      have hra_nn : 0 ≤ (r : ℤ) * (a : ℤ) := by positivity
      have habs : |Δ| ≤ (r : ℤ) * (l : ℤ) := by
        rw [abs_le]
        dsimp only [Δ]
        constructor <;> linarith [show (l : ℤ) * (r : ℤ) = (r : ℤ) * (l : ℤ) from mul_comm _ _]
      have hM_le_rl : M ≤ r * l := by
        have : (M : ℤ) = |Δ| := Int.natCast_natAbs Δ
        have : (M : ℤ) ≤ (r : ℤ) * (l : ℤ) := this ▸ habs
        exact_mod_cast this
      have hrl_lt : r * l < m * m := by
        calc r * l < r * m := Nat.mul_lt_mul_of_pos_left (by omega) hr_pos
          _ < m * m := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      rw [sq]
      omega
    have hlogM_le : Real.logb 2 M ≤ 2 * Real.logb 2 (m : ℝ) := by
      calc Real.logb 2 M ≤ Real.logb 2 ((m : ℝ) ^ 2) :=
            Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hM_pos)
              (by exact_mod_cast hM_lt.le)
        _ = 2 * Real.logb 2 (m : ℝ) := by rw [Real.logb_pow]; norm_num
    obtain ⟨p, hp, hndvd, hp_le⟩ :=
      hprime M hM_pos (2 * Real.logb 2 (m : ℝ)) (by linarith) hlogM_le
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero (g * p) := ⟨Nat.mul_ne_zero hg_pos.ne' hp.ne_zero⟩
    have hΔ_mod : (Δ : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : (p : ℤ) ∣ Δ := (ZMod.intCast_zmod_eq_zero_iff_dvd Δ p).mp h0
      exact hndvd (Int.natCast_dvd.mp hdvd)
    -- Some residue class `c : ZMod p` has different counts of `1`s mod `p` in `v` vs `u`.
    have hex_c : ∃ c : ZMod p,
        (∑ j ∈ Finset.range m, if (j : ZMod p) = c ∧ v j = true then (1 : ZMod p) else 0) ≠
        (∑ j ∈ Finset.range m, if (j : ZMod p) = c ∧ u j = true then (1 : ZMod p) else 0) := by
      by_contra hall
      push Not at hall
      apply hΔ_mod
      rw [← hΔ_eq]
      push_cast
      have hgroup : ∀ f : ℕ → Bool,
          (∑ j ∈ Finset.range m, (j : ZMod p) * (if f j then (1 : ZMod p) else 0)) =
          ∑ c : ZMod p, c *
            (∑ j ∈ Finset.range m, if (j : ZMod p) = c ∧ f j = true then (1 : ZMod p) else 0) := by
        intro f
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_eq_single (j : ZMod p)]
        · by_cases hf : f j = true <;> simp [hf]
        · intro c _ hne_c
          simp [hne_c.symm]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ _))
      rw [hgroup v, hgroup u]
      have heq_sum :
          (∑ c : ZMod p, c *
            ∑ j ∈ Finset.range m, if (j : ZMod p) = c ∧ v j = true then (1 : ZMod p) else 0) =
          (∑ c : ZMod p, c *
            ∑ j ∈ Finset.range m, if (j : ZMod p) = c ∧ u j = true then (1 : ZMod p) else 0) := by
        apply Finset.sum_congr rfl
        intro c _
        rw [hall c]
      rw [heq_sum, sub_self]
    rcases hex_c with ⟨c, hc⟩
    let r₀ : ZMod (g * p) := ((c.val * g + t : ℕ) : ZMod (g * p))
    have hcount_eq : ∀ X : List Bool, X.length = n →
        modCount g p r₀ X =
          ∑ j ∈ Finset.range m,
            if (j : ZMod p) = c ∧ X[j * g + t]?.getD false = true then (1 : ZMod p) else 0 := by
      intro X hXlen
      unfold modCount
      rw [hXlen]
      have hbi :
          ∑ i ∈ Finset.range n,
            (if (i : ZMod (g * p)) = r₀ ∧ X[i]?.getD false = true then (1 : ZMod p) else 0) =
          ∑ i ∈ (Finset.range n).filter (fun i ↦ i % g = t),
            (if (i : ZMod (g * p)) = r₀ ∧ X[i]?.getD false = true then (1 : ZMod p) else 0) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        split_ifs with h1 h2
        · rfl
        · exfalso
          apply h2
          have hmod_gp : i % (g * p) = c.val * g + t := by
            have hlt_gp : c.val * g + t < g * p := by
              rw [mul_comm g p]
              exact mul_add_lt_mul c.val_lt ht
            have heq_val : ((i : ZMod (g * p))).val = r₀.val := congrArg ZMod.val h1.1
            rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt_gp] at heq_val
            exact heq_val
          have hdvd_g : g ∣ g * p := dvd_mul_right g p
          calc i % g = (i % (g * p)) % g := (Nat.mod_mod_of_dvd i hdvd_g).symm
            _ = (c.val * g + t) % g := by rw [hmod_gp]
            _ = t % g := by rw [Nat.mul_add_mod_self_right]
            _ = t := Nat.mod_eq_of_lt ht
        · rfl
        · rfl
      rw [hbi]
      refine (Finset.sum_bij (fun j _ ↦ j * g + t) ?_ ?_ ?_ ?_).symm
      · intro j hj
        have hjm := Finset.mem_range.mp hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
        · rw [← hmg]
          exact mul_add_lt_mul hjm ht
        · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ht]
      · intro j₁ _ j₂ _ h
        exact Nat.eq_of_mul_eq_mul_right hg_pos (by omega)
      · intro i hi
        have ⟨hin, himod⟩ := Finset.mem_filter.mp hi
        have hin' := Finset.mem_range.mp hin
        have hdiv : (i / g) * g + t = i := by
          rw [← himod, mul_comm]
          exact Nat.div_add_mod i g
        refine ⟨i / g, Finset.mem_range.mpr ?_, hdiv⟩
        exact Nat.lt_of_mul_lt_mul_right (show (i / g) * g < m * g by omega)
      · intro j _
        have hmod_iff : ((j * g + t : ℕ) : ZMod (g * p)) = r₀ ↔ (j : ZMod p) = c := by
          have hlt_gp : c.val * g + t < g * p := by
            rw [mul_comm g p]
            exact mul_add_lt_mul c.val_lt ht
          have hmod_val : (j * g + t) % (g * p) = (j % p) * g + t := by
            rw [mul_comm g p]
            exact mul_add_mod_mul_eq hp.pos ht
          constructor
          · intro h
            have hval := congrArg ZMod.val h
            rw [ZMod.val_natCast, ZMod.val_natCast, hmod_val, Nat.mod_eq_of_lt hlt_gp] at hval
            have hjmod : j % p = c.val := Nat.eq_of_mul_eq_mul_right hg_pos (by omega)
            apply ZMod.val_injective p
            rw [ZMod.val_natCast, hjmod]
          · intro h
            have hjmod : j % p = c.val := by
              have := congrArg ZMod.val h
              rwa [ZMod.val_natCast] at this
            apply ZMod.val_injective (g * p)
            rw [ZMod.val_natCast, ZMod.val_natCast, hmod_val, Nat.mod_eq_of_lt hlt_gp, hjmod]
        simp only [hmod_iff]
    have hmod_ne : modCount g p r₀ V ≠ modCount g p r₀ W := by
      rw [hcount_eq V hVlen, hcount_eq W hWlen]
      exact hc
    let D := modCountDFA g p r₀ (modCount g p r₀ W)
    have hsep : DFASeparates D W V := by
      rw [dfaSeparates_iff, DFA.mem_accepts, DFA.mem_accepts]
      dsimp only [D]
      rw [modCountDFA_eval, modCountDFA_eval]
      simp only [modCountDFA, Set.mem_ofPred_eq]
      intro heq
      exact hmod_ne (by simpa using heq)
    have hcard := sep_le_card hsep
    have hcard' : sep W V ≤ g * p * p := by
      simpa [Fintype.card_prod, ZMod.card, mul_assoc] using hcard
    calc (sep W V : ℝ) ≤ (g * p * p : ℕ) := by exact_mod_cast hcard'
      _ = (g : ℝ) * (p : ℝ) ^ 2 := by push_cast; ring
      _ ≤ (g : ℝ) * (C₀ * (2 * Real.logb 2 (m : ℝ))) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg g)
          exact pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le 2
      _ = (2 * C₀) ^ 2 * (g : ℝ) * (Real.logb 2 (m : ℝ)) ^ 2 := by ring
  have hR_le_nat :
      R n k ≤ Nat.floor ((2 * C₀) ^ 2 * (g : ℝ) * (Real.logb 2 (m : ℝ)) ^ 2) := by
    apply R_le
    intro W hWlen hWne
    exact Nat.le_floor (hbound_R W hWlen hWne)
  exact le_trans (by exact_mod_cast hR_le_nat) (Nat.floor_le (by positivity))

/-- Symmetry of conjugate separation: `R(n, k) = R(n, n - k)` for `k ≤ n`. -/
theorem R_symm {n k : ℕ} (hkn : k ≤ n) : R n k = R n (n - k) := by
  have hle : ∀ a b : ℕ, a + b = n → R n a ≤ R n b := by
    intro a b hab
    apply R_le
    intro W hWlen hWne
    let V := W.rotate a
    have hVlen : V.length = n := by simp [V, hWlen]
    have hVrot : V.rotate b = W := by
      rw [List.rotate_rotate, hab, ← hWlen, List.rotate_length]
    have hVne : V ≠ V.rotate b := by rw [hVrot]; exact hWne.symm
    calc sep W (W.rotate a) = sep V W := sep_symm W V
      _ = sep V (V.rotate b) := by rw [hVrot]
      _ ≤ R n b := sep_rotate_le_R hVlen hVne
  exact le_antisymm (hle k (n - k) (by omega)) (hle (n - k) k (by omega))

/-- Periodic-prefix-plus-cycle DFA of size `2k + 1` from `prop:small-shift` (`main.tex:274-281`). -/
private def smallShiftDFA {n k : ℕ} (W : List Bool) (hk : 0 < k) (hkn : k < n)
    (hWlen : W.length = n) : DFA Bool (Fin k ⊕ Fin (k + 1)) where
  step s b :=
    match s with
    | Sum.inl j =>
      if b = W[j.val]'(by omega) then Sum.inl ⟨(j.val + 1) % k, Nat.mod_lt _ hk⟩
      else Sum.inr ⟨0, Nat.succ_pos k⟩
    | Sum.inr r => Sum.inr ⟨(r.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
  start := Sum.inl ⟨0, hk⟩
  accept := {Sum.inl ⟨0, hk⟩}

private theorem smallShiftDFA_eval_inr {n k : ℕ} (W : List Bool) (hk : 0 < k) (hkn : k < n)
    (hWlen : W.length = n) (r : Fin (k + 1)) (u : List Bool) :
    (smallShiftDFA W hk hkn hWlen).evalFrom (Sum.inr r) u =
      Sum.inr ⟨(r.val + u.length) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ := by
  induction u generalizing r with
  | nil =>
    simp [Nat.mod_eq_of_lt r.isLt]
  | cons a u ih =>
    rw [DFA.evalFrom_cons]
    change (smallShiftDFA W hk hkn hWlen).evalFrom
      (Sum.inr ⟨(r.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩) u = _
    rw [ih]
    congr 1
    apply Fin.ext
    simp only [List.length_cons]
    rw [Nat.mod_add_mod, add_assoc, add_comm 1 u.length]

private theorem smallShiftDFA_eval_agree {n k : ℕ} (W : List Bool) (hk : 0 < k) (hkn : k < n)
    (hWlen : W.length = n) (u : List Bool)
    (hagree : ∀ i (hi : i < u.length), u[i]'hi = W[i % k]'(by have := Nat.mod_lt i hk; omega)) :
    (smallShiftDFA W hk hkn hWlen).eval u =
      Sum.inl ⟨u.length % k, Nat.mod_lt _ hk⟩ := by
  induction u using List.reverseRecOn with
  | nil =>
    simp [smallShiftDFA]
  | append_singleton u a ih =>
    rw [DFA.eval_append_singleton, ih]
    · have ha : a = W[u.length % k]'(by have := Nat.mod_lt u.length hk; omega) := by
        have h := hagree u.length (by simp)
        simpa using h
      dsimp only [smallShiftDFA]
      simp only [ha, ↓reduceIte, List.length_append, List.length_singleton]
      congr 1
      apply Fin.ext
      simp [Nat.mod_add_mod]
    · intro i hi
      have h := hagree i (by simp; omega)
      simpa [List.getElem_append_left hi] using h

private theorem smallShiftDFA_eval_first_diff {n k : ℕ} (W : List Bool) (hk : 0 < k) (hkn : k < n)
    (hWlen : W.length = n) (u : List Bool) {L : ℕ} (hL : L < u.length)
    (hagree : ∀ i (hi : i < L), u[i]'(by omega) = W[i % k]'(by have := Nat.mod_lt i hk; omega))
    (hdiff : u[L]'hL ≠ W[L % k]'(by have := Nat.mod_lt L hk; omega)) :
    (smallShiftDFA W hk hkn hWlen).eval u =
      Sum.inr ⟨(u.length - 1 - L) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ := by
  have hsplit : u = u.take L ++ [u[L]'hL] ++ u.drop (L + 1) := by
    calc u = u.take L ++ u.drop L := (List.take_append_drop L u).symm
      _ = u.take L ++ (u[L]'hL :: u.drop (L + 1)) := by rw [List.drop_eq_getElem_cons hL]
      _ = u.take L ++ [u[L]'hL] ++ u.drop (L + 1) := by simp
  conv_lhs => rw [hsplit]
  rw [DFA.eval, DFA.evalFrom_of_append, DFA.evalFrom_of_append]
  have hpref : (smallShiftDFA W hk hkn hWlen).evalFrom (smallShiftDFA W hk hkn hWlen).start
      (u.take L) = Sum.inl ⟨L % k, Nat.mod_lt _ hk⟩ := by
    have hlen_take : (u.take L).length = L := List.length_take_of_le (by omega)
    have h := smallShiftDFA_eval_agree W hk hkn hWlen (u.take L) (by
      intro i hi
      have hi' : i < L := by omega
      simpa [List.getElem_take] using hagree i hi')
    simpa [DFA.eval, hlen_take] using h
  rw [hpref, DFA.evalFrom_singleton]
  have hstep : (smallShiftDFA W hk hkn hWlen).step (Sum.inl ⟨L % k, Nat.mod_lt _ hk⟩) (u[L]'hL) =
      Sum.inr ⟨0, Nat.succ_pos k⟩ := by
    dsimp only [smallShiftDFA]
    simp [hdiff]
  rw [hstep, smallShiftDFA_eval_inr]
  congr 1
  apply Fin.ext
  simp only [List.length_drop, zero_add]
  congr 1
  omega

/-- Explicit upper bound `R(n, k) ≤ 2k + 1` (`main.tex:252`). -/
theorem R_le_two_mul_add_one {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    R n k ≤ 2 * k + 1 := by
  apply R_le
  intro W hWlen hWne
  set V := W.rotate k
  have hVlen : V.length = n := by simp [V, hWlen]
  let M := smallShiftDFA W hk hkn hWlen
  have heval_ne : M.eval W ≠ M.eval V := by
    by_cases hWagree : ∀ i (hi : i < W.length),
        W[i]'hi = W[i % k]'(by have := Nat.mod_lt i hk; omega)
    · have hVdiff_ex : ∃ j : ℕ, ∃ hj : j < V.length,
          V[j]'hj ≠ W[j % k]'(by have := Nat.mod_lt j hk; omega) := by
        by_contra hall
        push Not at hall
        apply hWne
        apply List.ext_getElem (by rw [hWlen, hVlen])
        intro i hiW hiV
        rw [hWagree i hiW]
        exact (hall i hiV).symm
      classical
      set LV := Nat.find hVdiff_ex
      have hLV_spec := Nat.find_spec hVdiff_ex
      have hLV_lt : LV < V.length := hLV_spec.1
      have hLV_diff : V[LV]'hLV_lt ≠ W[LV % k]'(by have := Nat.mod_lt LV hk; omega) := hLV_spec.2
      have hLV_min : ∀ i (hi : i < LV),
          V[i]'(by omega) = W[i % k]'(by have := Nat.mod_lt i hk; omega) := by
        intro i hi
        by_contra hne
        exact Nat.find_min hVdiff_ex hi ⟨by omega, hne⟩
      rw [smallShiftDFA_eval_agree W hk hkn hWlen W hWagree,
        smallShiftDFA_eval_first_diff W hk hkn hWlen V hLV_lt hLV_min hLV_diff]
      simp
    · push Not at hWagree
      classical
      set L := Nat.find hWagree
      have hL_spec := Nat.find_spec hWagree
      have hL_lt : L < W.length := hL_spec.1
      have hL_diff : W[L]'hL_lt ≠ W[L % k]'(by have := Nat.mod_lt L hk; omega) := hL_spec.2
      have hL_min : ∀ i (hi : i < L),
          W[i]'(by omega) = W[i % k]'(by have := Nat.mod_lt i hk; omega) := by
        intro i hi
        by_contra hne
        exact Nat.find_min hWagree hi ⟨by omega, hne⟩
      have hL_ge_k : k ≤ L := by
        by_contra hlt
        have hmod : L % k = L := Nat.mod_eq_of_lt (by omega)
        apply hL_diff
        congr 1
        exact hmod.symm
      have hLV_lt : L - k < V.length := by omega
      have hV_get : ∀ i (hi : i ≤ L - k),
          V[i]'(by omega) = W[i + k]'(by omega) := by
        intro i hi
        have hmod : (i + k) % n = i + k := Nat.mod_eq_of_lt (by omega)
        simp only [V, List.getElem_rotate, hWlen, hmod]
      have hLV_min : ∀ i (hi : i < L - k),
          V[i]'(by omega) = W[i % k]'(by have := Nat.mod_lt i hk; omega) := by
        intro i hi
        rw [hV_get i (by omega), hL_min (i + k) (by omega)]
        congr 1
        exact Nat.add_mod_right i k
      have hLV_diff :
          V[L - k]'hLV_lt ≠ W[(L - k) % k]'(by have := Nat.mod_lt (L - k) hk; omega) := by
        rw [hV_get (L - k) (le_refl _)]
        have hadd : L - k + k = L := by omega
        have hmod : (L - k) % k = L % k := by
          conv_rhs => rw [← hadd, Nat.add_mod_right]
        simpa [hadd, hmod] using hL_diff
      rw [smallShiftDFA_eval_first_diff W hk hkn hWlen W hL_lt hL_min hL_diff,
        smallShiftDFA_eval_first_diff W hk hkn hWlen V hLV_lt hLV_min hLV_diff]
      intro heq
      have hval : (W.length - 1 - L) % (k + 1) = (V.length - 1 - (L - k)) % (k + 1) :=
        congrArg Fin.val (Sum.inr.inj heq)
      have hsub : V.length - 1 - (L - k) = (W.length - 1 - L) + k := by omega
      rw [hsub] at hval
      have hdvd : k + 1 ∣ k := by
        have hz : ((W.length - 1 - L : ℕ) : ZMod (k + 1)) + (k : ZMod (k + 1)) =
            ((W.length - 1 - L : ℕ) : ZMod (k + 1)) + 0 := by
          apply ZMod.val_injective (k + 1)
          rw [← Nat.cast_add, ZMod.val_natCast, add_zero, ZMod.val_natCast]
          exact hval.symm
        have hk0 : (k : ZMod (k + 1)) = 0 := add_left_cancel hz
        exact (ZMod.natCast_eq_zero_iff k (k + 1)).mp hk0
      have hle := Nat.le_of_dvd hk hdvd
      omega
  have hcard := sep_le_card (dfaSeparates_of_eval_ne M heval_ne)
  have hcard_eq : Fintype.card (Fin k ⊕ Fin (k + 1)) = 2 * k + 1 := by
    simp [Fintype.card_sum]
    omega
  simpa [V, hcard_eq] using hcard

/-- **Proposition 5** (`prop:small-shift`, `main.tex:243-246`, explicit form `main.tex:284`):
`R(n, k) ≤ 2 min(k, n - k) + 1`. -/
theorem prop_small_shift_explicit {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    R n k ≤ 2 * min k (n - k) + 1 := by
  rcases le_total k (n - k) with h | h
  · rw [min_eq_left h]
    exact R_le_two_mul_add_one hk hkn
  · rw [min_eq_right h, R_symm hkn.le]
    exact R_le_two_mul_add_one (by omega) (by omega)

/-- **Proposition 5** (`prop:small-shift`, `main.tex:243-246`, asymptotic form):
`R(n, k) = O(min(k, n - k))`. -/
theorem prop_small_shift :
    ∃ C : ℝ, 0 < C ∧ ∀ (n k : ℕ), 0 < k → k < n →
      (R n k : ℝ) ≤ C * (min k (n - k) : ℕ) := by
  refine ⟨3, by norm_num, fun n k hk hkn ↦ ?_⟩
  have h1 := prop_small_shift_explicit hk hkn
  have hmin : 1 ≤ min k (n - k) := by omega
  have hle : R n k ≤ 3 * min k (n - k) := by omega
  exact_mod_cast hle

/-- **Theorem 2** (`thm:conjugates`, `main.tex:173-182`): for every `0 < k < n` with
`g = gcd(n, k)`, `S(g) ≤ R(n, k)` and `R(n, k) = O(min { g log^2(n / g), k, n - k })`. -/
theorem thm_conjugates :
    (∀ (n k : ℕ), 0 < k → k < n → S (Nat.gcd n k) ≤ R n k) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (n k : ℕ), 0 < k → k < n →
      (R n k : ℝ) ≤
        C * min (min ((Nat.gcd n k : ℝ) * (Real.logb 2 ((n / Nat.gcd n k : ℕ) : ℝ)) ^ 2) (k : ℝ))
          ((n - k : ℕ) : ℝ)) := by
  refine ⟨fun n k hk hkn ↦ prop_conjugate_lower hk hkn, ?_⟩
  obtain ⟨C₁, hC₁_pos, hgcd⟩ := prop_conjugate_gcd_upper
  obtain ⟨C₂, hC₂_pos, hsmall⟩ := prop_small_shift
  refine ⟨max C₁ C₂, by positivity, fun n k hk hkn ↦ ?_⟩
  have h1 : (R n k : ℝ) ≤
      max C₁ C₂ * ((Nat.gcd n k : ℝ) * (Real.logb 2 ((n / Nat.gcd n k : ℕ) : ℝ)) ^ 2) := by
    have hnn : 0 ≤ (Nat.gcd n k : ℝ) * (Real.logb 2 ((n / Nat.gcd n k : ℕ) : ℝ)) ^ 2 := by
      positivity
    calc (R n k : ℝ)
        ≤ C₁ * (Nat.gcd n k : ℝ) * (Real.logb 2 ((n / Nat.gcd n k : ℕ) : ℝ)) ^ 2 :=
          hgcd n k hk hkn
      _ = C₁ * ((Nat.gcd n k : ℝ) * (Real.logb 2 ((n / Nat.gcd n k : ℕ) : ℝ)) ^ 2) := by ring
      _ ≤ max C₁ C₂ * ((Nat.gcd n k : ℝ) * (Real.logb 2 ((n / Nat.gcd n k : ℕ) : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
  have h2 : (R n k : ℝ) ≤ max C₁ C₂ * (k : ℝ) := by
    have hmin_le : ((min k (n - k) : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast min_le_left k (n - k)
    calc (R n k : ℝ) ≤ C₂ * (min k (n - k) : ℕ) := hsmall n k hk hkn
      _ ≤ max C₁ C₂ * (min k (n - k) : ℕ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
      _ ≤ max C₁ C₂ * (k : ℝ) := mul_le_mul_of_nonneg_left hmin_le (by positivity)
  have h3 : (R n k : ℝ) ≤ max C₁ C₂ * ((n - k : ℕ) : ℝ) := by
    have hmin_le : ((min k (n - k) : ℕ) : ℝ) ≤ ((n - k : ℕ) : ℝ) := by
      exact_mod_cast min_le_right k (n - k)
    calc (R n k : ℝ) ≤ C₂ * (min k (n - k) : ℕ) := hsmall n k hk hkn
      _ ≤ max C₁ C₂ * (min k (n - k) : ℕ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
      _ ≤ max C₁ C₂ * ((n - k : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hmin_le (by positivity)
  rw [mul_min_of_nonneg _ _ (by positivity), mul_min_of_nonneg _ _ (by positivity)]
  exact le_min (le_min h1 h2) h3

end Papers.arxiv_2608_30928

end
