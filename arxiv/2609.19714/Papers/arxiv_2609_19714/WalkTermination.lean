module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan J. Altschuler, "Improved Algorithms
   for Beck--Fiala with Bounded Sets", arXiv:2609.19714 (v1), https://arxiv.org/abs/2609.19714.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19714.WalkStep

/-!
# Walk Invariant Preservation, Deterministic Termination, and Walk Error Bound

This module completes the deterministic analysis of Algorithm 1 (`alg:partial`) in Section 3.2 of
Dylan J. Altschuler's paper *"Improved Algorithms for Beck--Fiala with Bounded Sets"*:

1. **Invariant preservation (`walkBatchUpdate_invariant_and_sq_norm`)**: shows that every step
   supported by `walkCovPMF` preserves `WalkInvariant` and `FrozenNonBInvariant` and increases
   `‖st.x‖₂²` by `ε²`.
2. **Deterministic termination (`walkDetSteps`, `iterWalkPMF_support_alive_le_hundred`)**: proves
   that after `walkDetSteps n eps = ⌈n / ε²⌉ + 1` steps, every reachable state has
   `st.alive.card ≤ 100`.
3. **Final rounding and discrepancy (`walkFinalX`, `walkFinalPMF`, `walkFinalPMF_spec`)**:
   rounds remaining non-exceptional coordinates to `±1` and establishes the signed discrepancy bound
   (`eq:walk-error`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2609_19714

open scoped Matrix

/-! ### Non-Exceptional Freezing Invariant and Step Preservation -/

section WalkInvariantPreservation

/-- Invariant tracking that every coordinate frozen outside `st.frozenB` lies within `eps` of
`±1` (`1 - eps ≤ |st.x j|`). -/
def FrozenNonBInvariant {m n : ℕ} (eps : ℝ) (st : WalkState m n) : Prop :=
  ∀ j : Fin n, j ∉ st.alive → j ∉ st.frozenB → 1 - eps ≤ |st.x j|

/-- Definitional formula for `FrozenNonBInvariant`. -/
theorem frozenNonBInvariant_def {m n : ℕ} (eps : ℝ) (st : WalkState m n) :
    FrozenNonBInvariant eps st =
      (∀ j : Fin n, j ∉ st.alive → j ∉ st.frozenB → 1 - eps ≤ |st.x j|) := by rfl

/-- Logical equivalence for `FrozenNonBInvariant`. -/
theorem frozenNonBInvariant_iff {m n : ℕ} (eps : ℝ) (st : WalkState m n) :
    FrozenNonBInvariant eps st ↔
      ∀ j : Fin n, j ∉ st.alive → j ∉ st.frozenB → 1 - eps ≤ |st.x j| := Iff.rfl

/-- `initWalkState` satisfies `FrozenNonBInvariant`. -/
theorem frozenNonBInvariant_initWalkState {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (z : Fin n → ℝ) (eps : ℝ) :
    FrozenNonBInvariant eps (initWalkState A z eps) := by
  intro j hnot _
  rw [mem_initWalkState_alive_iff, not_lt] at hnot
  simpa using hnot

/-- `WalkInvariant` together with parameter assumptions and `100 < st.alive.card` implies
`WalkCovPrecond`. -/
theorem walkCovPrecond_of_walkInvariant {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b : ℝ} {z : Fin n → ℝ} {eps : ℝ} {st : WalkState m n}
    (hd : 0 < d) (hb : 0 < b) (hbd : b ≤ d) (hd_col : ∀ j : Fin n, absColSum A j ≤ d)
    (halive : 100 < st.alive.card) (hinv : WalkInvariant A d b z eps st) :
    WalkCovPrecond A d b st := by
  rw [walkCovPrecond_def]
  exact ⟨hd, hb, hbd, hd_col, halive, hinv.col_budget⟩

private lemma rowPotential_x_add_lt {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b eps : ℝ} {z : Fin n → ℝ} {st : WalkState m n}
    (hd : 0 < d) (hb : 0 < b) (hbd : b ≤ d) (heps : 0 ≤ eps)
    (hA : ∀ r c, |A r c| ≤ 1) (hinv : WalkInvariant A d b z eps st)
    {i : Fin (2 * m)} (hiM : i ∈ mediumRows A d b st (st.level i))
    {v : Fin n → ℝ} (hv_supp : ∀ j ∉ st.alive, v j = 0) (hv_unit : v ⬝ᵥ v = 1) :
    rowPotential A d b { st with x := st.x + eps • v } i <
      2 * walkB b (st.level i) + 2 * eps * √(walkH d (st.level i)) := by
  have hi_mem := (mem_mediumRows_iff A d b st (st.level i) i).mp hiM
  have hpot_before : rowPotential A d b st i < 2 * walkB b (st.level i) :=
    hinv.medium_potential_lt (st.level i) i hiM
  have hadd := rowPotential_add_eq A d b eps st hv_supp i
  have hdot : |rowGrad A d b st i ⬝ᵥ v| ≤ 2 * √(walkH d (st.level i)) :=
    abs_dotProduct_rowGrad_le hd hb hbd hA hinv.x_abs_le_one hi_mem.2.2.2 hv_unit.le
  have hlin : eps * (rowGrad A d b st i ⬝ᵥ v) ≤ 2 * eps * √(walkH d (st.level i)) := by
    calc eps * (rowGrad A d b st i ⬝ᵥ v)
        ≤ eps * |rowGrad A d b st i ⬝ᵥ v| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) heps
      _ ≤ eps * (2 * √(walkH d (st.level i))) := mul_le_mul_of_nonneg_left hdot heps
      _ = 2 * eps * √(walkH d (st.level i)) := by ring
  have hquad_nonneg : 0 ≤ walkBeta d b (min (st.level i) (walkL d b)) * eps ^ 2 *
      ∑ j ∈ st.alive, (signedRows A i j) ^ 2 * (v j) ^ 2 :=
    mul_nonneg (mul_nonneg (walkBeta_nonneg hd.le hb.le _) (sq_nonneg eps))
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
  linarith

private lemma rowSum_add_sub_init_le_of_medium_or_large {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b eps : ℝ} {z : Fin n → ℝ} {st : WalkState m n}
    (hd : 0 < d) (hb : 0 < b) (hbd : b ≤ d) (heps : 0 ≤ eps)
    (hA : ∀ r c, |A r c| ≤ 1) (hinv : WalkInvariant A d b z eps st)
    {v : Fin n → ℝ} (hv_supp : ∀ j ∉ st.alive, v j = 0) (hv_unit : v ⬝ᵥ v = 1)
    (hv_orth_H : ∀ i ∈ largeRows A d b st, signedRows A i ⬝ᵥ v = 0)
    (hv_orth_T : ∀ i ∈ terminalRows A d b st, rowGrad A d b st i ⬝ᵥ v = 0)
    (hx'_le : ∀ j : Fin n, |(st.x + eps • v) j| ≤ 1)
    {i : Fin (2 * m)} (hbig : b < rowSize A st.alive i) :
    (∑ j : Fin n, signedRows A i j * (st.x + eps • v) j) -
        (∑ j : Fin n, signedRows A i j * z j) ≤
      ∑ l ∈ Finset.range (min (st.level i) (walkL d b) + 1),
        (2 * walkB b l + 2 * eps * √(walkH d l)) := by
  have hterm_nonneg : ∀ l : ℕ, 0 ≤ 2 * walkB b l + 2 * eps * √(walkH d l) := fun l ↦
    add_nonneg (mul_nonneg (by norm_num) (walkB_nonneg hb.le l))
      (mul_nonneg (mul_nonneg (by norm_num) heps) (Real.sqrt_nonneg _))
  have hdot_eq : ∑ j : Fin n, signedRows A i j * (st.x + eps • v) j =
      (∑ j : Fin n, signedRows A i j * st.x j) + eps * (signedRows A i ⬝ᵥ v) := by
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  by_cases hl : st.level i ≤ walkL d b
  · rw [min_eq_left hl]
    by_cases hlarge : walkH d (st.level i) < rowSize A st.alive i
    · have hiL : i ∈ largeRows A d b st := (mem_largeRows_iff A d b st i).mpr ⟨hl, hlarge⟩
      rw [hdot_eq, hv_orth_H i hiL, mul_zero, add_zero]
      refine (hinv.large_rowSum_sub_le i hiL).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ _))
        fun l _ _ ↦ hterm_nonneg l
    · rw [not_lt] at hlarge
      have hiM : i ∈ mediumRows A d b st (st.level i) :=
        (mem_mediumRows_iff A d b st (st.level i) i).mpr ⟨rfl, hl, hbig, hlarge⟩
      have hpot := (rowSum_sub_recSum_le_rowPotential A hd.le hb.le { st with x := st.x + eps • v }
        hx'_le i).trans_lt (rowPotential_x_add_lt hd hb hbd heps hA hinv hiM hv_supp hv_unit)
      have hrec := hinv.recSum_sub_le i
      rw [min_eq_left hl] at hrec
      rw [Finset.sum_range_succ]
      dsimp only at hpot
      linarith
  · have hlt_eq : st.level i = walkL d b + 1 := by have hle := hinv.level_le i; omega
    have hmin : min (st.level i) (walkL d b) = walkL d b := by rw [hlt_eq]; omega
    rw [hmin]
    have hiT : i ∈ terminalRows A d b st := (mem_terminalRows_iff A d b st i).mpr ⟨hlt_eq, hbig⟩
    have hadd := rowPotential_add_eq A d b eps st hv_supp i
    rw [hv_orth_T i hiT, mul_zero, zero_sub] at hadd
    have hquad_nonneg : 0 ≤ walkBeta d b (min (st.level i) (walkL d b)) * eps ^ 2 *
        ∑ j ∈ st.alive, (signedRows A i j) ^ 2 * (v j) ^ 2 :=
      mul_nonneg (mul_nonneg (walkBeta_nonneg hd.le hb.le _) (sq_nonneg eps))
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hpot_le : rowPotential A d b { st with x := st.x + eps • v } i <
        2 * walkB b (walkL d b) + 2 * eps * √(walkH d (walkL d b)) :=
      lt_of_le_of_lt (by linarith) (hinv.terminal_potential_lt i hiT)
    have hsum_le := (rowSum_sub_recSum_le_rowPotential A hd.le hb.le
      { st with x := st.x + eps • v } hx'_le i).trans_lt hpot_le
    have hrec := hinv.recSum_sub_le i
    rw [hmin] at hrec
    rw [Finset.sum_range_succ]
    dsimp only at hsum_le
    linarith

/-- One step of Algorithm 1 along any direction `v ∈ (walkCovPMF A d b st).support` preserves
`WalkInvariant` and `FrozenNonBInvariant`, and increases `∑ j, (st.x j) ^ 2` by `eps ^ 2`. -/
theorem walkBatchUpdate_invariant_and_sq_norm {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b : ℝ} {z : Fin n → ℝ} {eps : ℝ} {st : WalkState m n}
    (hA : ∀ r c, |A r c| ≤ 1) (hd : 0 < d) (hb : 0 < b) (hbd : b ≤ d)
    (hd_col : ∀ j : Fin n, absColSum A j ≤ d) (heps : 0 ≤ eps) (halive : 100 < st.alive.card)
    (hinv : WalkInvariant A d b z eps st) (hfrz : FrozenNonBInvariant eps st)
    {v : Fin n → ℝ} (hv : v ∈ (walkCovPMF A d b st).support) :
    WalkInvariant A d b z eps (walkBatchUpdate A d b eps st v) ∧
      FrozenNonBInvariant eps (walkBatchUpdate A d b eps st v) ∧
      ∑ j : Fin n, ((walkBatchUpdate A d b eps st v).x j) ^ 2 =
        ∑ j : Fin n, (st.x j) ^ 2 + eps ^ 2 := by
  have hpre : WalkCovPrecond A d b st :=
    walkCovPrecond_of_walkInvariant hd hb hbd hd_col halive hinv
  have hv_supp : ∀ j ∉ st.alive, v j = 0 := walkCovPMF_notMem_alive A d b st v hv
  have hv_unit : v ⬝ᵥ v = 1 := walkCovPMF_unit_norm hpre v hv
  have hv_abs : ∀ j : Fin n, |v j| ≤ 1 := walkCovPMF_abs_le_one hpre v hv
  have hv_orth_x : st.x ⬝ᵥ v = 0 := walkCovPMF_orth_x hpre v hv
  have hv_orth_H : ∀ i ∈ largeRows A d b st, signedRows A i ⬝ᵥ v = 0 :=
    walkCovPMF_orth_largeRows hpre v hv
  have hv_orth_T : ∀ i ∈ terminalRows A d b st, rowGrad A d b st i ⬝ᵥ v = 0 :=
    walkCovPMF_orth_terminalRows hpre v hv
  set st' := walkBatchUpdate A d b eps st v
  have hx_add_le : ∀ j : Fin n, |(st.x + eps • v) j| ≤ 1 := by
    intro j
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j ∈ st.alive
    · have h1 := hinv.alive_lt_one_sub j hj
      have h2 := hv_abs j
      have hle : |st.x j + eps * v j| ≤ |st.x j| + eps * |v j| := by
        calc |st.x j + eps * v j| ≤ |st.x j| + |eps * v j| := abs_add_le _ _
          _ = |st.x j| + eps * |v j| := by rw [abs_mul, abs_of_nonneg heps]
      linarith [mul_le_mul_of_nonneg_left h2 heps]
    · rw [hv_supp j hj, mul_zero, add_zero]
      exact hinv.x_abs_le_one j
  have hx'_le : ∀ j : Fin n, |st'.x j| ≤ 1 := by
    intro j
    rw [show st'.x = (walkBatchUpdate A d b eps st v).x from rfl, walkBatchUpdate_x]
    exact hx_add_le j
  have hterm_nonneg : ∀ l : ℕ, 0 ≤ 2 * walkB b l + 2 * eps * √(walkH d l) := fun l ↦
    add_nonneg (mul_nonneg (by norm_num) (walkB_nonneg hb.le l))
      (mul_nonneg (mul_nonneg (by norm_num) heps) (Real.sqrt_nonneg _))
  have hsq_norm : ∑ j : Fin n, (st'.x j) ^ 2 = ∑ j : Fin n, (st.x j) ^ 2 + eps ^ 2 := by
    have hdot : ∑ j : Fin n, st.x j * v j = 0 := by simpa [dotProduct] using hv_orth_x
    have hvsq : ∑ j : Fin n, (v j) ^ 2 = 1 := by simpa [dotProduct, sq] using hv_unit
    calc ∑ j : Fin n, (st'.x j) ^ 2
        = ∑ j : Fin n, ((st.x j) ^ 2 + 2 * eps * (st.x j * v j) + eps ^ 2 * (v j) ^ 2) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [show st'.x = (walkBatchUpdate A d b eps st v).x from rfl,
            walkBatchUpdate_x, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
      _ = (∑ j : Fin n, (st.x j) ^ 2) + 2 * eps * (∑ j : Fin n, st.x j * v j) +
            eps ^ 2 * (∑ j : Fin n, (v j) ^ 2) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = ∑ j : Fin n, (st.x j) ^ 2 + eps ^ 2 := by rw [hdot, hvsq]; ring
  have hfrz' : FrozenNonBInvariant eps st' := by
    intro j hjS' hjB'
    by_cases hjS : j ∈ st.alive
    · have hj_not_viol : j ∉ violatingCols A d b st'.level st.alive := fun hv_col ↦
        hjB' ((mem_walkBatchUpdate_frozenB_iff A d b eps st v j).mpr (Or.inr hv_col))
      have hj_cond := (mem_walkBatchUpdate_alive_iff A d b eps st v j).not.mp hjS'
      rw [show st'.x = (walkBatchUpdate A d b eps st v).x from rfl, walkBatchUpdate_x]
      exact not_lt.mp fun hlt ↦ hj_cond ⟨hjS, hj_not_viol, hlt⟩
    · have hjB : j ∉ st.frozenB := fun hm ↦
        hjB' ((mem_walkBatchUpdate_frozenB_iff A d b eps st v j).mpr (Or.inl hm))
      rw [show st'.x = (walkBatchUpdate A d b eps st v).x from rfl, walkBatchUpdate_x,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv_supp j hjS, mul_zero, add_zero]
      exact hfrz j hjS hjB
  rw [walkInvariant_iff]
  refine ⟨⟨hx'_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hfrz', hsq_norm⟩
  · intro j hj
    rw [show st'.x = (walkBatchUpdate A d b eps st v).x from rfl, walkBatchUpdate_x]
    exact ((mem_walkBatchUpdate_alive_iff A d b eps st v j).mp hj).2.2
  · rw [Finset.disjoint_left]
    intro j hjS' hjB'
    have hjS : j ∈ st.alive := walkBatchUpdate_alive_subset A d b eps st v hjS'
    have hnot_viol : j ∉ violatingCols A d b st'.level st.alive :=
      ((mem_walkBatchUpdate_alive_iff A d b eps st v j).mp hjS').2.1
    rcases (mem_walkBatchUpdate_frozenB_iff A d b eps st v j).mp hjB' with hjB | hjv
    · exact (Finset.disjoint_left.mp hinv.disjoint_alive_frozenB) hjS hjB
    · exact hnot_viol hjv
  · intro j hj l hl1 hlL
    have hjS : j ∈ st.alive := walkBatchUpdate_alive_subset A d b eps st v hj
    have hnot_viol : j ∉ violatingCols A d b st'.level st.alive :=
      ((mem_walkBatchUpdate_alive_iff A d b eps st v j).mp hj).2.1
    rw [mem_violatingCols_iff] at hnot_viol
    by_contra hlt
    exact hnot_viol ⟨hjS, l, hl1, hlL, not_le.mp hlt⟩
  · intro j hj
    rcases (mem_walkBatchUpdate_frozenB_iff A d b eps st v j).mp hj with hjB | hjv
    · obtain ⟨l, hlL, hlt⟩ := hinv.frozenB_budget j hjB
      refine ⟨l, hlL, hlt.trans_le ?_⟩
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) (fun _ _ _ ↦ abs_nonneg _)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.trans (walkBatchUpdate_level_ge A d b eps st v i)
    · rw [mem_violatingCols_iff] at hjv
      rcases hjv with ⟨_, l, hl1, hlL, hlt⟩
      refine ⟨l - 1, by omega, ?_⟩
      rwa [Nat.sub_add_cancel hl1]
  · intro i
    rw [walkBatchUpdate_level]
    split_ifs with hQ
    · have hiM := ((mem_crossingRows_iff A d b eps st v i).mp hQ).1
      have hlL := ((mem_mediumRows_iff A d b st (st.level i) i).mp hiM).2.1
      omega
    · exact hinv.level_le i
  · intro i
    rw [walkBatchUpdate_recSum]
    split_ifs with hnew
    · rcases hnew with ⟨l₀, hiM', hiM⟩
      have hi'_mem := (mem_mediumRows_iff A d b st' l₀ i).mp hiM'
      have hbig : b < rowSize A st.alive i :=
        hi'_mem.2.2.1.trans_le (rowSize_mono A (walkBatchUpdate_alive_subset A d b eps st v) i)
      by_cases hQ : i ∈ crossingRows A d b eps st v
      · have hiM_prev := ((mem_crossingRows_iff A d b eps st v i).mp hQ).1
        have hlv_prev := ((mem_mediumRows_iff A d b st (st.level i) i).mp hiM_prev).1
        have hlv' : st'.level i = st.level i + 1 := by simp [st', hQ]
        have hmin_eq : min (st'.level i) (walkL d b) = min (st.level i) (walkL d b) + 1 := by
          have hl₀_le : l₀ ≤ walkL d b := hi'_mem.2.1
          have hst'eq : st'.level i = l₀ := hi'_mem.1
          omega
        rw [hmin_eq]
        exact rowSum_add_sub_init_le_of_medium_or_large hd hb hbd heps hA hinv hv_supp hv_unit
          hv_orth_H hv_orth_T hx_add_le hbig
      · have hlv' : st'.level i = st.level i := by simp [st', hQ]
        have hiL : i ∈ largeRows A d b st := by
          rw [mem_largeRows_iff]
          refine ⟨hlv'.symm ▸ hi'_mem.1 ▸ hi'_mem.2.1, ?_⟩
          by_contra hle
          rw [not_lt] at hle
          exact hiM ((mem_mediumRows_iff A d b st l₀ i).mpr
            ⟨hlv'.symm.trans hi'_mem.1, hi'_mem.2.1, hbig,
              (hlv'.symm.trans hi'_mem.1) ▸ hle⟩)
        have hdot_eq : ∑ j : Fin n, signedRows A i j * (st.x + eps • v) j =
            ∑ j : Fin n, signedRows A i j * st.x j := by
          have hdiff : ∑ j : Fin n, signedRows A i j * (st.x + eps • v) j -
              ∑ j : Fin n, signedRows A i j * st.x j = eps * (signedRows A i ⬝ᵥ v) := by
            simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hv_orth_H i hiL, mul_zero] at hdiff
          linarith
        rw [hdot_eq, hlv', min_eq_left (hlv'.symm ▸ hi'_mem.1 ▸ hi'_mem.2.1)]
        exact hinv.large_rowSum_sub_le i hiL
    · refine (hinv.recSum_sub_le i).trans ?_
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ?_) fun l _ _ ↦ hterm_nonneg l
      exact min_le_min_right _ (walkBatchUpdate_level_ge A d b eps st v i)
  · intro i hiL'
    rw [mem_largeRows_iff] at hiL'
    have hbig : walkH d (st'.level i) < rowSize A st.alive i :=
      hiL'.2.trans_le (rowSize_mono A (walkBatchUpdate_alive_subset A d b eps st v) i)
    by_cases hQ : i ∈ crossingRows A d b eps st v
    · have hiM_prev := ((mem_crossingRows_iff A d b eps st v i).mp hQ).1
      have hl_prev : st.level i ≤ walkL d b :=
        ((mem_mediumRows_iff A d b st (st.level i) i).mp hiM_prev).2.1
      have hlv' : st'.level i = st.level i + 1 := by simp [st', hQ]
      have hb_big : b < rowSize A st.alive i :=
        ((mem_mediumRows_iff A d b st (st.level i) i).mp hiM_prev).2.2.1
      have hsum := rowSum_add_sub_init_le_of_medium_or_large hd hb hbd heps hA hinv hv_supp hv_unit
        hv_orth_H hv_orth_T hx_add_le hb_big
      rw [min_eq_left hl_prev] at hsum
      rw [walkBatchUpdate_x, hlv']
      exact hsum
    · have hlv' : st'.level i = st.level i := by simp [st', hQ]
      have hiL : i ∈ largeRows A d b st :=
        (mem_largeRows_iff A d b st i).mpr ⟨hlv' ▸ hiL'.1, hlv' ▸ hbig⟩
      have hdot_eq : ∑ j : Fin n, signedRows A i j * st'.x j =
          ∑ j : Fin n, signedRows A i j * st.x j := by
        have hdiff : ∑ j : Fin n, signedRows A i j * st'.x j -
            ∑ j : Fin n, signedRows A i j * st.x j = eps * (signedRows A i ⬝ᵥ v) := by
          rw [show st'.x = (walkBatchUpdate A d b eps st v).x from rfl, walkBatchUpdate_x]
          simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hv_orth_H i hiL, mul_zero] at hdiff
        linarith
      rw [hdot_eq, hlv']
      exact hinv.large_rowSum_sub_le i hiL
  · intro l i hiM'
    have hi'_mem := (mem_mediumRows_iff A d b st' l i).mp hiM'
    by_cases hiM : i ∈ mediumRows A d b st l
    · have hi_mem := (mem_mediumRows_iff A d b st l i).mp hiM
      have hQ : i ∉ crossingRows A d b eps st v := by
        intro hq
        have hlv' : st'.level i = st.level i + 1 := by simp [st', hq]
        have h1 := hi'_mem.1
        have h2 := hi_mem.1
        omega
      have hrec' : st'.recSum i = st.recSum i := by
        rw [show st'.recSum i = (walkBatchUpdate A d b eps st v).recSum i from rfl,
          walkBatchUpdate_recSum]
        split_ifs with hnew
        · exfalso
          rcases hnew with ⟨l₀, hl₀', hl₀⟩
          have hl₀_eq : st'.level i = l₀ := ((mem_mediumRows_iff A d b st' l₀ i).mp hl₀').1
          have hl_eq : l₀ = l := hl₀_eq.symm.trans hi'_mem.1
          exact hl₀ (hl_eq ▸ hiM)
        · rfl
      have hst'_eq : rowPotential A d b st' i =
          rowPotential A d b { { st with x := st.x + eps • v } with alive := st'.alive } i := by
        rw [rowPotential_def, rowPotential_def]
        dsimp only
        have hlv_eq : st'.level i = st.level i := by simp [st', hQ]
        rw [show st'.x = (walkBatchUpdate A d b eps st v).x from rfl, walkBatchUpdate_x, hrec',
          hlv_eq]
      have hmono := rowPotential_mono_alive A hd.le hb.le { st with x := st.x + eps • v }
        hx_add_le (walkBatchUpdate_alive_subset A d b eps st v) i
      have hcross := (mem_crossingRows_iff A d b eps st v i).not.mp hQ
      have hlt_pot : rowPotential A d b { st with x := st.x + eps • v } i < 2 * walkB b l := by
        rw [not_and_or, not_le] at hcross
        rcases hcross with hnotM | hlt
        · exact absurd (hi_mem.1 ▸ hiM) hnotM
        · exact hi_mem.1 ▸ hlt
      linarith
    · have hrec' : st'.recSum i = ∑ j : Fin n, signedRows A i j * st'.x j := by
        rw [show st'.recSum i = (walkBatchUpdate A d b eps st v).recSum i from rfl,
          walkBatchUpdate_recSum]
        split_ifs with hnew
        · rw [show st'.x = (walkBatchUpdate A d b eps st v).x from rfl, walkBatchUpdate_x]
        · exact absurd ⟨l, hiM', hiM⟩ hnew
      have hpot := rowPotential_le_walkB_of_recSum_eq hd hb.le hA hi'_mem.1 hi'_mem.2.1
        hi'_mem.2.2.2 hrec'
      linarith [walkB_pos hb l]
  · intro i hiT'
    have hi'_mem := (mem_terminalRows_iff A d b st' i).mp hiT'
    have hbig : b < rowSize A st.alive i :=
      hi'_mem.2.trans_le (rowSize_mono A (walkBatchUpdate_alive_subset A d b eps st v) i)
    have hrec' : st'.recSum i = st.recSum i := by
      rw [show st'.recSum i = (walkBatchUpdate A d b eps st v).recSum i from rfl,
        walkBatchUpdate_recSum]
      split_ifs with hnew
      · exfalso
        rcases hnew with ⟨l₀, hl₀', _⟩
        have hl₀_eq := (mem_mediumRows_iff A d b st' l₀ i).mp hl₀'
        have hlv' := hi'_mem.1
        omega
      · rfl
    by_cases hQ : i ∈ crossingRows A d b eps st v
    · have hiM_prev := ((mem_crossingRows_iff A d b eps st v i).mp hQ).1
      have hlv' : st'.level i = st.level i + 1 := by simp [st', hQ]
      have hlv_eq : st.level i = walkL d b := by have := hi'_mem.1; omega
      have hmin_eq : min (st'.level i) (walkL d b) = min (st.level i) (walkL d b) := by
        rw [hi'_mem.1, hlv_eq]; simp
      have hst'_eq : rowPotential A d b st' i =
          rowPotential A d b { { st with x := st.x + eps • v } with alive := st'.alive } i := by
        rw [rowPotential_def, rowPotential_def]
        dsimp only
        rw [show st'.x = (walkBatchUpdate A d b eps st v).x from rfl, walkBatchUpdate_x, hrec',
          hmin_eq]
      have hmono := rowPotential_mono_alive A hd.le hb.le { st with x := st.x + eps • v }
        hx_add_le (walkBatchUpdate_alive_subset A d b eps st v) i
      have hlt := rowPotential_x_add_lt hd hb hbd heps hA hinv hiM_prev hv_supp hv_unit
      rw [hlv_eq] at hlt
      linarith
    · have hlv' : st'.level i = st.level i := by simp [st', hQ]
      have hiT : i ∈ terminalRows A d b st :=
        (mem_terminalRows_iff A d b st i).mpr ⟨hlv'.symm.trans hi'_mem.1, hbig⟩
      have hst'_eq : rowPotential A d b st' i =
          rowPotential A d b { { st with x := st.x + eps • v } with alive := st'.alive } i := by
        rw [rowPotential_def, rowPotential_def]
        dsimp only
        rw [show st'.x = (walkBatchUpdate A d b eps st v).x from rfl, walkBatchUpdate_x, hrec',
          hlv']
      have hmono := rowPotential_mono_alive A hd.le hb.le { st with x := st.x + eps • v }
        hx_add_le (walkBatchUpdate_alive_subset A d b eps st v) i
      have hadd := rowPotential_add_eq A d b eps st hv_supp i
      rw [hv_orth_T i hiT, mul_zero, zero_sub] at hadd
      have hquad_nonneg : 0 ≤ walkBeta d b (min (st.level i) (walkL d b)) * eps ^ 2 *
          ∑ j ∈ st.alive, (signedRows A i j) ^ 2 * (v j) ^ 2 :=
        mul_nonneg (mul_nonneg (walkBeta_nonneg hd.le hb.le _) (sq_nonneg eps))
          (Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      have hlt := hinv.terminal_potential_lt i hiT
      linarith
  · intro i hsmall'
    by_cases hsmall : rowSize A st.alive i ≤ b
    · obtain ⟨S₀, hS₀_sub, hS₀_size, x₀, hx₀, hagree, hbound⟩ :=
        hinv.small_row_witness i hsmall
      refine ⟨S₀, (walkBatchUpdate_alive_subset A d b eps st v).trans hS₀_sub, hS₀_size,
        x₀, hx₀, ?_, hbound⟩
      intro j hjS₀
      have hjS : j ∉ st.alive := fun hm ↦ hjS₀ (hS₀_sub hm)
      rw [show st'.x = (walkBatchUpdate A d b eps st v).x from rfl, walkBatchUpdate_x,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv_supp j hjS, mul_zero, add_zero]
      exact hagree j hjS₀
    · rw [not_le] at hsmall
      refine ⟨st'.alive, Finset.Subset.rfl, hsmall', st'.x, hx'_le, fun _ _ ↦ rfl, ?_⟩
      have hsum := rowSum_add_sub_init_le_of_medium_or_large hd hb hbd heps hA hinv hv_supp
        hv_unit hv_orth_H hv_orth_T hx_add_le hsmall
      have hsub_le : ∑ l ∈ Finset.range (min (st.level i) (walkL d b) + 1),
            (2 * walkB b l + 2 * eps * √(walkH d l)) ≤
          ∑ l ∈ Finset.range (walkL d b + 1), (2 * walkB b l + 2 * eps * √(walkH d l)) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.succ_le_succ (min_le_right _ _))) fun l _ _ ↦ hterm_nonneg l
      rw [show st'.x = (walkBatchUpdate A d b eps st v).x from rfl, walkBatchUpdate_x]
      exact hsum.trans hsub_le

end WalkInvariantPreservation

/-! ### Deterministic Termination, Final Rounding, and Walk Discrepancy Bound -/

section WalkTerminationAndRounding

/-- Invariant preservation along `iterWalkPMF` for every `t : ℕ`, together with quadratic norm
growth `∑ j, (z j)^2 + t * eps^2 ≤ ∑ j, (st.x j)^2` whenever the walk has not yet terminated. -/
theorem iterWalkPMF_support_invariant {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b : ℝ} {z : Fin n → ℝ} {eps : ℝ}
    (hA : ∀ r c, |A r c| ≤ 1) (hz : ∀ j : Fin n, |z j| ≤ 1)
    (hd : 0 < d) (hb : 0 < b) (hbd : b ≤ d) (hd_col : ∀ j : Fin n, absColSum A j ≤ d)
    (heps : 0 ≤ eps) :
    ∀ t : ℕ, ∀ st ∈ (iterWalkPMF A d b eps z t).support,
      WalkInvariant A d b z eps st ∧
        FrozenNonBInvariant eps st ∧
        (100 < st.alive.card →
          ∑ j : Fin n, (z j) ^ 2 + (t : ℝ) * eps ^ 2 ≤ ∑ j : Fin n, (st.x j) ^ 2) := by
  intro t
  induction t with
  | zero =>
    intro st hst
    rw [iterWalkPMF_zero, PMF.mem_support_pure_iff] at hst
    subst hst
    refine ⟨walkInvariant_initWalkState hA hz hd hb heps,
      frozenNonBInvariant_initWalkState A z eps, fun _ ↦ by simp⟩
  | succ t ih =>
    intro st' hst'
    rw [iterWalkPMF_succ, PMF.mem_support_bind_iff] at hst'
    rcases hst' with ⟨st, hst, hstep⟩
    obtain ⟨hinv, hfrz, hnorm⟩ := ih st hst
    rw [walkStepPMF_def] at hstep
    split_ifs at hstep with halive
    · rw [PMF.mem_support_map_iff] at hstep
      rcases hstep with ⟨v, hv, rfl⟩
      obtain ⟨hinv', hfrz', hsq⟩ := walkBatchUpdate_invariant_and_sq_norm hA hd hb hbd
        hd_col heps halive hinv hfrz hv
      refine ⟨hinv', hfrz', fun _ ↦ ?_⟩
      have hprev := hnorm halive
      rw [Nat.cast_add, Nat.cast_one]
      linarith
    · rw [PMF.mem_support_pure_iff] at hstep
      subst hstep
      exact ⟨hinv, hfrz, fun hlt ↦ absurd hlt halive⟩

/-- Deterministic step-count upper bound `walkDetSteps n eps = ⌈n / eps ^ 2⌉₊ + 1` after which
the while loop of Algorithm 1 has necessarily terminated. -/
noncomputable def walkDetSteps (n : ℕ) (eps : ℝ) : ℕ := Nat.ceil ((n : ℝ) / eps ^ 2) + 1

/-- Definitional formula for `walkDetSteps`. -/
theorem walkDetSteps_def (n : ℕ) (eps : ℝ) :
    walkDetSteps n eps = Nat.ceil ((n : ℝ) / eps ^ 2) + 1 := by rfl

/-- At any time `t ≥ walkDetSteps n eps`, every state in `(iterWalkPMF A d b eps z t).support`
has at most `100` alive coordinates. -/
theorem iterWalkPMF_support_alive_le_hundred {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b : ℝ} {z : Fin n → ℝ} {eps : ℝ}
    (hA : ∀ r c, |A r c| ≤ 1) (hz : ∀ j : Fin n, |z j| ≤ 1)
    (hd : 0 < d) (hb : 0 < b) (hbd : b ≤ d) (hd_col : ∀ j : Fin n, absColSum A j ≤ d)
    (heps : 0 < eps) {t : ℕ} (ht : walkDetSteps n eps ≤ t)
    {st : WalkState m n} (hst : st ∈ (iterWalkPMF A d b eps z t).support) :
    st.alive.card ≤ 100 := by
  by_contra! hgt
  obtain ⟨hinv, _, hnorm⟩ :=
    iterWalkPMF_support_invariant hA hz hd hb hbd hd_col heps.le t st hst
  have hlb := hnorm hgt
  have hz_nonneg : 0 ≤ ∑ j : Fin n, (z j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hst_ub : ∑ j : Fin n, (st.x j) ^ 2 ≤ (n : ℝ) := by
    calc ∑ j : Fin n, (st.x j) ^ 2
        ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          rw [← sq_abs (st.x j)]
          nlinarith [hinv.x_abs_le_one j, abs_nonneg (st.x j)]
      _ = (n : ℝ) := by simp
  have hceil : (n : ℝ) / eps ^ 2 < (walkDetSteps n eps : ℝ) := by
    rw [walkDetSteps_def, Nat.cast_add, Nat.cast_one]
    linarith [Nat.le_ceil ((n : ℝ) / eps ^ 2)]
  have ht_ge : (walkDetSteps n eps : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hmul : (n : ℝ) < (t : ℝ) * eps ^ 2 := by
    calc (n : ℝ) = ((n : ℝ) / eps ^ 2) * eps ^ 2 := by field_simp [(pow_pos heps 2).ne']
      _ < (walkDetSteps n eps : ℝ) * eps ^ 2 :=
        mul_lt_mul_of_pos_right hceil (pow_pos heps 2)
      _ ≤ (t : ℝ) * eps ^ 2 := mul_le_mul_of_nonneg_right ht_ge (sq_nonneg eps)
  linarith

/-- After `walkDetSteps n eps` iterations, `iterWalkPMF` is stationary. -/
theorem iterWalkPMF_succ_of_ge_walkDetSteps {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b : ℝ} {z : Fin n → ℝ} {eps : ℝ}
    (hA : ∀ r c, |A r c| ≤ 1) (hz : ∀ j : Fin n, |z j| ≤ 1)
    (hd : 0 < d) (hb : 0 < b) (hbd : b ≤ d) (hd_col : ∀ j : Fin n, absColSum A j ≤ d)
    (heps : 0 < eps) {t : ℕ} (ht : walkDetSteps n eps ≤ t) :
    iterWalkPMF A d b eps z (t + 1) = iterWalkPMF A d b eps z t := by
  classical
  rw [iterWalkPMF_succ]
  ext st'
  rw [PMF.bind_apply]
  have hterm : ∀ st : WalkState m n,
      iterWalkPMF A d b eps z t st * walkStepPMF A d b eps st st' =
        if st = st' then iterWalkPMF A d b eps z t st' else 0 := by
    intro st
    by_cases hst : st ∈ (iterWalkPMF A d b eps z t).support
    · have halive : st.alive.card ≤ 100 :=
        iterWalkPMF_support_alive_le_hundred hA hz hd hb hbd hd_col heps ht hst
      have hnot : ¬ (100 < st.alive.card) := not_lt_of_ge halive
      rw [walkStepPMF_def]
      simp only [hnot, ↓reduceIte, PMF.pure_apply]
      by_cases h : st = st'
      · subst h; simp
      · simp [h, Ne.symm h]
    · rw [PMF.mem_support_iff, not_not] at hst
      rw [hst, zero_mul]
      by_cases h : st = st'
      · subst h; simp [hst]
      · simp [h]
  simp_rw [hterm]
  rw [tsum_eq_single st' fun st hne ↦ by simp only [hne, ↓reduceIte]]
  simp

/-- Nearest sign function rounding `y ≥ 0` to `1` and `y < 0` to `-1`. -/
noncomputable def nearestSign (y : ℝ) : ℝ := if 0 ≤ y then 1 else -1

/-- Definitional formula for `nearestSign`. -/
theorem nearestSign_def (y : ℝ) : nearestSign y = if 0 ≤ y then 1 else -1 := by rfl

/-- `nearestSign y` is always `1` or `-1`. -/
theorem nearestSign_eq_one_or_neg_one (y : ℝ) : nearestSign y = 1 ∨ nearestSign y = -1 := by
  rw [nearestSign_def]
  split_ifs <;> simp

/-- `|nearestSign y| = 1` for every `y : ℝ`. -/
theorem abs_nearestSign (y : ℝ) : |nearestSign y| = 1 := by
  rcases nearestSign_eq_one_or_neg_one y with h | h <;> simp [h]

/-- If `|y| ≤ 1` and `1 - eps ≤ |y|`, then `|nearestSign y - y| ≤ eps`. -/
theorem abs_nearestSign_sub_le {y eps : ℝ} (hy : |y| ≤ 1) (heps : 1 - eps ≤ |y|) :
    |nearestSign y - y| ≤ eps := by
  rw [nearestSign_def]
  split_ifs with h0
  · rw [abs_of_nonneg h0] at hy heps
    rw [abs_of_nonneg (sub_nonneg.mpr hy)]
    linarith
  · rw [not_le] at h0
    rw [abs_of_neg h0] at hy heps
    have hnonpos : -1 - y ≤ 0 := by linarith
    rw [abs_of_nonpos hnonpos]
    linarith

/-- Final rounding vector produced by lines 15–16 of Algorithm 1: coordinates remaining in
`st.alive` are rounded arbitrarily to `1`, coordinates in `st.frozenB` are left unchanged, and
remaining non-exceptional coordinates are rounded to `nearestSign (st.x j)`. -/
noncomputable def walkFinalX {m n : ℕ} (st : WalkState m n) : Fin n → ℝ := fun j ↦
  if j ∈ st.alive then 1 else if j ∈ st.frozenB then st.x j else nearestSign (st.x j)

/-- Definitional formula for `walkFinalX`. -/
theorem walkFinalX_def {m n : ℕ} (st : WalkState m n) :
    walkFinalX st = fun j ↦
      if j ∈ st.alive then 1 else if j ∈ st.frozenB then st.x j else nearestSign (st.x j) := by
  rfl

/-- Entrywise evaluation of `walkFinalX`. -/
@[simp]
theorem walkFinalX_apply {m n : ℕ} (st : WalkState m n) (j : Fin n) :
    walkFinalX st j =
      if j ∈ st.alive then 1 else if j ∈ st.frozenB then st.x j else nearestSign (st.x j) := by
  rfl

/-- Every coordinate of `walkFinalX st` lies in `[-1, 1]` whenever `|st.x j| ≤ 1`. -/
theorem walkFinalX_abs_le_one {m n : ℕ} {st : WalkState m n} (hx : ∀ j : Fin n, |st.x j| ≤ 1)
    (j : Fin n) : |walkFinalX st j| ≤ 1 := by
  rw [walkFinalX_apply]
  split_ifs
  · norm_num
  · exact hx j
  · rw [abs_nearestSign]

/-- Every coordinate outside `st.frozenB` is rounded to `1` or `-1` under `walkFinalX`. -/
theorem walkFinalX_eq_sign_of_notMem_frozenB {m n : ℕ} {st : WalkState m n}
    {j : Fin n} (hjB : j ∉ st.frozenB) :
    walkFinalX st j = 1 ∨ walkFinalX st j = -1 := by
  rw [walkFinalX_apply]
  split_ifs with hjS
  · exact Or.inl rfl
  · exact nearestSign_eq_one_or_neg_one (st.x j)

/-- Final discrepancy bound (`eq:walk-error`) for `walkFinalX st`:
`‖A *ᵥ (walkFinalX st - z)‖ ≤ 14 * b + 40 * eps * √(2 * d) + 200 + n * eps`. -/
theorem walkFinalX_norm_mulVec_sub_le {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b eps : ℝ} {z : Fin n → ℝ} {st : WalkState m n}
    (hA : ∀ r c, |A r c| ≤ 1) (hd : 0 ≤ d) (hb : 0 ≤ b) (heps : 0 ≤ eps)
    (hinv : WalkInvariant A d b z eps st) (hfrz : FrozenNonBInvariant eps st)
    (halive : st.alive.card ≤ 100) :
    ‖A *ᵥ (walkFinalX st - z)‖ ≤ 14 * b + 40 * eps * √(2 * d) + 200 + (n : ℝ) * eps := by
  have hB_nonneg : 0 ≤ 14 * b + 40 * eps * √(2 * d) + 200 + (n : ℝ) * eps := by positivity
  refine norm_mulVec_sub_le_of_signedRows_le (fun i ↦ ?_) hB_nonneg
  have hwalk := rowSum_sub_init_le_explicit_of_walkInvariant hd hb heps hinv i
  have hterm : ∀ j : Fin n, signedRows A i j * (walkFinalX st j - st.x j) ≤
      (if j ∈ st.alive then (2 : ℝ) else 0) + eps := by
    intro j
    have ha : |signedRows A i j| ≤ 1 := abs_signedRows_le_one hA i j
    by_cases hjS : j ∈ st.alive
    · have hdiff : |walkFinalX st j - st.x j| ≤ 2 := by
        calc |walkFinalX st j - st.x j| ≤ |walkFinalX st j| + |st.x j| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (walkFinalX_abs_le_one hinv.x_abs_le_one j) (hinv.x_abs_le_one j)
          _ = 2 := by norm_num
      have hmul : |signedRows A i j * (walkFinalX st j - st.x j)| ≤ 2 := by
        rw [abs_mul]
        calc |signedRows A i j| * |walkFinalX st j - st.x j| ≤ 1 * 2 :=
              mul_le_mul ha hdiff (abs_nonneg _) zero_le_one
          _ = 2 := by norm_num
      simp only [hjS, ↓reduceIte]
      linarith [(abs_le.mp hmul).2]
    · by_cases hjB : j ∈ st.frozenB
      · have hfx : walkFinalX st j = st.x j := by
          rw [walkFinalX_apply]
          simp only [hjS, hjB, ↓reduceIte]
        rw [hfx, sub_self, mul_zero]
        simp only [hjS, ↓reduceIte, zero_add]
        exact heps
      · have hfx : walkFinalX st j = nearestSign (st.x j) := by
          rw [walkFinalX_apply]
          simp only [hjS, hjB, ↓reduceIte]
        have hdiff := abs_nearestSign_sub_le (hinv.x_abs_le_one j) (hfrz j hjS hjB)
        have hmul : |signedRows A i j * (walkFinalX st j - st.x j)| ≤ eps := by
          rw [hfx, abs_mul]
          calc |signedRows A i j| * |nearestSign (st.x j) - st.x j| ≤ 1 * eps :=
                mul_le_mul ha hdiff (abs_nonneg _) zero_le_one
            _ = eps := one_mul eps
        simp only [hjS, ↓reduceIte, zero_add]
        exact (abs_le.mp hmul).2
  have hround : (∑ j : Fin n, signedRows A i j * walkFinalX st j) -
      (∑ j : Fin n, signedRows A i j * st.x j) ≤ 200 + (n : ℝ) * eps := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]
    calc ∑ j : Fin n, signedRows A i j * (walkFinalX st j - st.x j)
        ≤ ∑ j : Fin n, ((if j ∈ st.alive then (2 : ℝ) else 0) + eps) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (∑ j : Fin n, if j ∈ st.alive then (2 : ℝ) else 0) + ∑ _j : Fin n, eps :=
          Finset.sum_add_distrib
      _ = 2 * (st.alive.card : ℝ) + (n : ℝ) * eps := by
          simp [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ 2 * (100 : ℝ) + (n : ℝ) * eps := by
          gcongr; exact_mod_cast halive
      _ = 200 + (n : ℝ) * eps := by norm_num
  have hmul_sub : (signedRows A *ᵥ (walkFinalX st - z)) i =
      (∑ j : Fin n, signedRows A i j * walkFinalX st j) -
        (∑ j : Fin n, signedRows A i j * z j) := by
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  linarith

/-- Explicit constant-factor version of `walkFinalX_norm_mulVec_sub_le`: under `d₀_val ≤ d`,
`C_val * √d ≤ b`, `0 ≤ eps ≤ 1`, and `n * eps ≤ b`, the signed discrepancy is at most
`C_val * b`. -/
theorem walkFinalX_norm_mulVec_sub_le_C_mul {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b eps : ℝ} {z : Fin n → ℝ} {st : WalkState m n}
    (hA : ∀ r c, |A r c| ≤ 1) (hd : d₀_val ≤ d) (hb_low : C_val * √d ≤ b)
    (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1) (hneps : (n : ℝ) * eps ≤ b)
    (hinv : WalkInvariant A d b z eps st) (hfrz : FrozenNonBInvariant eps st)
    (halive : st.alive.card ≤ 100) :
    ‖A *ᵥ (walkFinalX st - z)‖ ≤ C_val * b := by
  rw [d₀_val_def] at hd
  rw [C_val_def] at hb_low ⊢
  have hd0 : 0 ≤ d := by linarith
  have hb0 : 0 ≤ b := le_trans (mul_nonneg (by norm_num) (Real.sqrt_nonneg d)) hb_low
  have hbase := walkFinalX_norm_mulVec_sub_le hA hd0 hb0 heps0 hinv hfrz halive
  have hsqrt100 : (100 : ℝ) ≤ √d := (Real.le_sqrt (by norm_num) hd0).mpr (by linarith)
  have hb_ge_200 : (200 : ℝ) ≤ b := by linarith
  have hsqrt2 : √2 ≤ 2 := (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  have h40 : 40 * eps * √(2 * d) ≤ b := by
    rw [Real.sqrt_mul (by norm_num) d]
    calc 40 * eps * (√2 * √d)
        ≤ 40 * 1 * (2 * √d) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left heps1 (by norm_num))
            (mul_le_mul_of_nonneg_right hsqrt2 (Real.sqrt_nonneg d)) (by positivity) (by norm_num)
      _ = 80 * √d := by ring
      _ ≤ 250 * √d := by nlinarith [Real.sqrt_nonneg d]
      _ ≤ b := hb_low
  linarith

/-- Output distribution `(x, B)` of Algorithm 1 after `walkDetSteps n eps` steps followed by the
final rounding step `walkFinalX`. -/
noncomputable def walkFinalPMF {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (z : Fin n → ℝ) : PMF ((Fin n → ℝ) × Finset (Fin n)) :=
  (iterWalkPMF A d b eps z (walkDetSteps n eps)).map fun st ↦ (walkFinalX st, st.frozenB)

/-- Definitional formula for `walkFinalPMF`. -/
theorem walkFinalPMF_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (z : Fin n → ℝ) :
    walkFinalPMF A d b eps z =
      (iterWalkPMF A d b eps z (walkDetSteps n eps)).map fun st ↦ (walkFinalX st, st.frozenB) := by
  rfl

/-- `walkFinalPMF` always has finite support. -/
theorem walkFinalPMF_support_finite {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (z : Fin n → ℝ) :
    (walkFinalPMF A d b eps z).support.Finite := by
  rw [walkFinalPMF_def, PMF.support_map]
  exact (iterWalkPMF_support_finite A d b eps z (walkDetSteps n eps)).image _

/-- Every pair `(x, B)` in `(walkFinalPMF A d b eps z).support` satisfies `x ∈ [-1, 1]^n`,
integrality outside `B`, and the explicit walk discrepancy bound `eq:walk-error`. -/
theorem walkFinalPMF_spec {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b eps : ℝ} {z : Fin n → ℝ}
    (hA : ∀ r c, |A r c| ≤ 1) (hz : ∀ j : Fin n, |z j| ≤ 1)
    (hd : 0 < d) (hb : 0 < b) (hbd : b ≤ d) (hd_col : ∀ j : Fin n, absColSum A j ≤ d)
    (heps : 0 < eps) :
    ∀ p ∈ (walkFinalPMF A d b eps z).support,
      (∀ j : Fin n, |p.1 j| ≤ 1) ∧
        (∀ j ∉ p.2, p.1 j = 1 ∨ p.1 j = -1) ∧
        ‖A *ᵥ (p.1 - z)‖ ≤ 14 * b + 40 * eps * √(2 * d) + 200 + (n : ℝ) * eps := by
  intro p hp
  rw [walkFinalPMF_def, PMF.mem_support_map_iff] at hp
  rcases hp with ⟨st, hst, rfl⟩
  obtain ⟨hinv, hfrz, _⟩ :=
    iterWalkPMF_support_invariant hA hz hd hb hbd hd_col heps.le (walkDetSteps n eps) st hst
  have halive :=
    iterWalkPMF_support_alive_le_hundred hA hz hd hb hbd hd_col heps le_rfl hst
  exact ⟨walkFinalX_abs_le_one hinv.x_abs_le_one,
    fun j hj ↦ walkFinalX_eq_sign_of_notMem_frozenB hj,
    walkFinalX_norm_mulVec_sub_le hA hd.le hb.le heps.le hinv hfrz halive⟩

/-- `C_val * b` form of `walkFinalPMF_spec` under Proposition `prop:partial` parameters and
`n * eps ≤ b`. -/
theorem walkFinalPMF_spec_C_mul {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {d b eps : ℝ} {z : Fin n → ℝ}
    (hA : ∀ r c, |A r c| ≤ 1) (hz : ∀ j : Fin n, |z j| ≤ 1)
    (hd : d₀_val ≤ d) (hb_low : C_val * √d ≤ b) (hbd : b ≤ c₀_val * d)
    (hd_col : ∀ j : Fin n, absColSum A j ≤ d)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hneps : (n : ℝ) * eps ≤ b) :
    ∀ p ∈ (walkFinalPMF A d b eps z).support,
      (∀ j : Fin n, |p.1 j| ≤ 1) ∧
        (∀ j ∉ p.2, p.1 j = 1 ∨ p.1 j = -1) ∧
        ‖A *ᵥ (p.1 - z)‖ ≤ C_val * b := by
  have hd_pos : 0 < d := by rw [d₀_val_def] at hd; linarith
  have hb_pos : 0 < b := by
    rw [C_val_def] at hb_low
    exact lt_of_lt_of_le (mul_pos (by norm_num) (Real.sqrt_pos.mpr hd_pos)) hb_low
  have hbd' : b ≤ d := by rw [c₀_val_def, one_mul] at hbd; exact hbd
  intro p hp
  rw [walkFinalPMF_def, PMF.mem_support_map_iff] at hp
  rcases hp with ⟨st, hst, rfl⟩
  obtain ⟨hinv, hfrz, _⟩ :=
    iterWalkPMF_support_invariant hA hz hd_pos hb_pos hbd' hd_col heps0.le
      (walkDetSteps n eps) st hst
  have halive :=
    iterWalkPMF_support_alive_le_hundred hA hz hd_pos hb_pos hbd' hd_col heps0 le_rfl hst
  exact ⟨walkFinalX_abs_le_one hinv.x_abs_le_one,
    fun j hj ↦ walkFinalX_eq_sign_of_notMem_frozenB hj,
    walkFinalX_norm_mulVec_sub_le_C_mul hA hd hb_low heps0.le heps1 hneps hinv hfrz halive⟩

/-- The outer measure of `{p | R ⊆ p.2}` under `walkFinalPMF` equals the outer measure of
`{st | R ⊆ st.frozenB}` under `iterWalkPMF A d b eps z (walkDetSteps n eps)`. -/
theorem walkFinalPMF_toOuterMeasure_subset_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d b eps : ℝ) (z : Fin n → ℝ) (R : Finset (Fin n)) :
    (walkFinalPMF A d b eps z).toOuterMeasure {p | R ⊆ p.2} =
      (iterWalkPMF A d b eps z (walkDetSteps n eps)).toOuterMeasure {st | R ⊆ st.frozenB} := by
  rw [walkFinalPMF_def, PMF.toOuterMeasure_map_apply]
  rfl

end WalkTerminationAndRounding

end Papers.arxiv_2609_19714

