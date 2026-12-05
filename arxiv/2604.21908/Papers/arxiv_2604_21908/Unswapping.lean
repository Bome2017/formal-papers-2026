module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kremer, Nicolas Dupuis, "Efficient
   Classical Simulation of Heuristic Peaked Quantum Circuits", arXiv:2604.21908,
   https://arxiv.org/abs/2604.21908. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_21908.SwapLocality

import Mathlib.Tactic.FinCases

/-!
# Greedy and Parallel Unswapping Algorithms and Rewiring Invariance

This module formalizes the unswapping algorithms and rewiring stage of Kremer and Dupuis,
*"Efficient Classical Simulation of Heuristic Peaked Quantum Circuits"* (`arXiv:2604.21908`,
Sections 2.2.2–2.2.3, Eq. (1), Algorithm 1 lines 130–152, Appendix A.1):

- **Algorithm 1 greedy unswapping (`greedyUnswap`)**: well-founded termination via lexicographic
  measure `(totalEpsBondDim M ε, A.card)`, exact Eq. (1) decomposition `M = P_L * M̃ * P_R`
  (`greedyUnswap_decomp`), monotonicity of total bond dimension (`totalEpsBondDim_greedyUnswap_le`),
  and exact local-minimum irreducibility (`greedyUnswap_irreducible`).
- **Exact completeness on pure permutations (`greedyUnswap_permOp_eq_one`)** and **necessity of
  the `both` swap option** (`both_side_necessary_rev3`).
- **Appendix A.1 parallel 6-phase unswapping (`parallelUnswap`)**: well-founded termination, exact
  Eq. (1) decomposition, local irreducibility, and exact completeness on pure permutations.
- **Section 2.2.3 rewiring invariance**: `rewire_identity`, `rewire_transpile_identity`, and
  `rewire_apply_allZeroKet`.
-/

public section

namespace Papers.arxiv_2604_21908

open Cslib.Quantum Matrix Finset

/-! ### Algorithm 1 Greedy Unswapping: Termination, Eq. (1), and Irreducibility -/

/-- Neighboring bonds `{i - 1, i + 1}` of bond `i` (Algorithm 1 line 143). -/
@[expose] def neighbors {N : ℕ} (i : Fin (N - 1)) : Finset (Fin (N - 1)) :=
  Finset.univ.filter fun j ↦ Int.natAbs ((i.val : ℤ) - j.val) = 1

/-- Total `ε`-cutoff bond dimension summed across all `N - 1` cuts. -/
noncomputable def totalEpsBondDim {N : ℕ}
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (ε : ℝ) : ℕ :=
  ∑ j : Fin (N - 1), epsBondDim M ε j

/-- `totalEpsBondDim M ε` equals the sum of `epsBondDim M ε j` over all `N - 1` cuts. -/
theorem totalEpsBondDim_eq_sum {N : ℕ}
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (ε : ℝ) :
    totalEpsBondDim M ε = ∑ j : Fin (N - 1), epsBondDim M ε j := by rfl

/-- A bond `i` is reducible under cutoff `ε` if at least one of `{left, right, both}` strictly
reduces `epsBondDim M ε i`. -/
@[expose] def IsBondReducible {N : ℕ}
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (ε : ℝ) (i : Fin (N - 1)) : Prop :=
  ∃ s : SwapSide, s ≠ .none ∧ epsBondDim (applySwapSide M i s) ε i < epsBondDim M ε i

private def pickMinSide (d0 dL dR dB : ℕ) : SwapSide :=
  let m := min dL (min dR dB)
  if m < d0 then
    if dL = m then .left else if dR = m then .right else .both
  else .none

private theorem pickMinSide_ne_none_iff (d0 dL dR dB : ℕ) :
    pickMinSide d0 dL dR dB ≠ .none ↔ dL < d0 ∨ dR < d0 ∨ dB < d0 := by
  unfold pickMinSide
  dsimp only
  by_cases hm : min dL (min dR dB) < d0
  · simp only [hm, ↓reduceIte]
    constructor
    · intro _; omega
    · intro _; split_ifs <;> decide
  · simp only [hm, ↓reduceIte, ne_eq, not_true_eq_false, false_iff]
    omega

private theorem pickMinSide_val (d0 dL dR dB : ℕ) (h : pickMinSide d0 dL dR dB ≠ .none) :
    (match pickMinSide d0 dL dR dB with
      | .none => d0
      | .left => dL
      | .right => dR
      | .both => dB) = min dL (min dR dB) ∧
    min dL (min dR dB) < d0 := by
  have hlt : min dL (min dR dB) < d0 := by
    have hdisj := (pickMinSide_ne_none_iff d0 dL dR dB).mp h
    omega
  refine ⟨?_, hlt⟩
  unfold pickMinSide
  dsimp only
  simp only [hlt, ↓reduceIte]
  by_cases hL : dL = min dL (min dR dB)
  · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hL)]
    exact hL
  · rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (hL hp)]
    by_cases hR : dR = min dL (min dR dB)
    · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hR)]
      exact hR
    · rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (hR hp)]
      dsimp only
      omega

/-- Best candidate swap side at bond `i` (Algorithm 1 lines 135–140): picks the side in
`{left, right, both}` minimizing `epsBondDim` whenever it strictly reduces the bond dimension,
or `.none` otherwise. -/
noncomputable def bestSwapSide {N : ℕ}
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (ε : ℝ) (i : Fin (N - 1)) : SwapSide :=
  pickMinSide (epsBondDim M ε i)
    (epsBondDim (applySwapSide M i .left) ε i)
    (epsBondDim (applySwapSide M i .right) ε i)
    (epsBondDim (applySwapSide M i .both) ε i)

/-- `bestSwapSide` returns a non-`.none` side iff bond `i` is reducible. -/
theorem bestSwapSide_ne_none_iff {N : ℕ}
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (ε : ℝ) (i : Fin (N - 1)) :
    bestSwapSide M ε i ≠ .none ↔ IsBondReducible M ε i := by
  unfold bestSwapSide IsBondReducible
  rw [pickMinSide_ne_none_iff]
  constructor
  · rintro (h | h | h)
    · exact ⟨.left, by decide, h⟩
    · exact ⟨.right, by decide, h⟩
    · exact ⟨.both, by decide, h⟩
  · rintro ⟨s, hs, hlt⟩
    cases s with
    | none => exact False.elim (hs rfl)
    | left => exact Or.inl hlt
    | right => exact Or.inr (Or.inl hlt)
    | both => exact Or.inr (Or.inr hlt)

/-- Applying `.none` leaves an operator unchanged. -/
theorem applySwapSide_none {N : ℕ}
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (i : Fin (N - 1)) :
    applySwapSide M i .none = M := by
  rw [applySwapSide_eq, swapSideLeftPerm_none, swapSideRightPerm_none, permOp_matrix_one,
    Matrix.one_mul, Matrix.mul_one]

/-- When `bestSwapSide` accepts a swap, it strictly reduces `epsBondDim` at bond `i` and attains
the minimum across all three nontrivial swap sides. -/
theorem epsBondDim_bestSwapSide_min {N : ℕ}
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (ε : ℝ) (i : Fin (N - 1))
    (h : bestSwapSide M ε i ≠ .none) :
    epsBondDim (applySwapSide M i (bestSwapSide M ε i)) ε i < epsBondDim M ε i ∧
      ∀ s : SwapSide, s ≠ .none →
        epsBondDim (applySwapSide M i (bestSwapSide M ε i)) ε i ≤
          epsBondDim (applySwapSide M i s) ε i := by
  rcases pickMinSide_val (epsBondDim M ε i)
      (epsBondDim (applySwapSide M i .left) ε i)
      (epsBondDim (applySwapSide M i .right) ε i)
      (epsBondDim (applySwapSide M i .both) ε i) h with ⟨hval, hlt⟩
  have heq : epsBondDim (applySwapSide M i (bestSwapSide M ε i)) ε i =
      min (epsBondDim (applySwapSide M i .left) ε i)
        (min (epsBondDim (applySwapSide M i .right) ε i)
          (epsBondDim (applySwapSide M i .both) ε i)) := by
    have hmatch : epsBondDim (applySwapSide M i (bestSwapSide M ε i)) ε i =
        match bestSwapSide M ε i with
        | .none => epsBondDim M ε i
        | .left => epsBondDim (applySwapSide M i .left) ε i
        | .right => epsBondDim (applySwapSide M i .right) ε i
        | .both => epsBondDim (applySwapSide M i .both) ε i := by
      cases hs : bestSwapSide M ε i <;> simp [applySwapSide_none]
    exact hmatch.trans hval
  rw [heq]
  refine ⟨hlt, fun s hs ↦ ?_⟩
  cases s with
  | none => exact False.elim (hs rfl)
  | left => exact min_le_left _ _
  | right => exact (min_le_right _ _).trans (min_le_left _ _)
  | both => exact (min_le_right _ _).trans (min_le_right _ _)

/-- Accepting a swap that strictly reduces bond `i` strictly decreases `totalEpsBondDim`. -/
theorem totalEpsBondDim_applySwapSide_lt {N : ℕ}
    {M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ} {ε : ℝ} {i : Fin (N - 1)} {s : SwapSide}
    (h : epsBondDim (applySwapSide M i s) ε i < epsBondDim M ε i) :
    totalEpsBondDim (applySwapSide M i s) ε < totalEpsBondDim M ε := by
  unfold totalEpsBondDim
  refine Finset.sum_lt_sum ?_ ⟨i, Finset.mem_univ i, h⟩
  intro j _
  by_cases hji : j = i
  · subst hji; exact le_of_lt h
  · rw [epsBondDim_applySwapSide_ne M ε (Ne.symm hji) s]

/-- Immediately after applying `bestSwapSide` at bond `i`, bond `i` is irreducible (by closure of
the Klein four-group `{none, left, right, both}`). -/
theorem not_isBondReducible_after_bestSwapSide {N : ℕ}
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (ε : ℝ) (i : Fin (N - 1))
    (h : bestSwapSide M ε i ≠ .none) :
    ¬IsBondReducible (applySwapSide M i (bestSwapSide M ε i)) ε i := by
  rcases epsBondDim_bestSwapSide_min M ε i h with ⟨hlt, hmin⟩
  rintro ⟨t, _ht, hred⟩
  rw [applySwapSide_applySwapSide_same] at hred
  cases hst : (bestSwapSide M ε i).xor t with
  | none =>
    rw [hst, applySwapSide_none] at hred
    omega
  | left =>
    have := hmin .left (by decide)
    rw [hst] at hred
    omega
  | right =>
    have := hmin .right (by decide)
    rw [hst] at hred
    omega
  | both =>
    have := hmin .both (by decide)
    rw [hst] at hred
    omega

/-- Applying a swap at bond `i` leaves the reducibility status of every non-neighboring bond
`j` (`j ≠ i`, `j ∉ neighbors i`) strictly unchanged. -/
theorem isBondReducible_applySwapSide_of_nonAdj {N : ℕ}
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (ε : ℝ) {i j : Fin (N - 1)}
    (hne : j ≠ i) (hnot : j ∉ neighbors i) (s : SwapSide) :
    IsBondReducible (applySwapSide M i s) ε j ↔ IsBondReducible M ε j := by
  have hdist : 2 ≤ Int.natAbs ((i.val : ℤ) - j.val) := by
    simp only [neighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    have hv : i.val ≠ j.val := fun h ↦ hne (Fin.ext h.symm)
    omega
  unfold IsBondReducible
  constructor <;> rintro ⟨t, ht, hlt⟩ <;> refine ⟨t, ht, ?_⟩
  · rw [applySwapSide_comm_of_nonAdj M hdist s t,
      epsBondDim_applySwapSide_ne _ ε hne.symm s,
      epsBondDim_applySwapSide_ne _ ε hne.symm s] at hlt
    exact hlt
  · rw [applySwapSide_comm_of_nonAdj M hdist s t,
      epsBondDim_applySwapSide_ne _ ε hne.symm s,
      epsBondDim_applySwapSide_ne _ ε hne.symm s]
    exact hlt

/-- Largest-bond selector `arg max_{j ∈ A} bond_dim(M, j)` (Algorithm 1 line 134). -/
noncomputable def selectLargestBond {N : ℕ}
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (ε : ℝ)
    (A : Finset (Fin (N - 1))) (hA : A.Nonempty) : Fin (N - 1) :=
  Classical.choose (Finset.exists_max_image A (epsBondDim M ε) hA)

/-- The selected largest bond belongs to the available set `A`. -/
theorem selectLargestBond_mem {N : ℕ}
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (ε : ℝ)
    (A : Finset (Fin (N - 1))) (hA : A.Nonempty) :
    selectLargestBond M ε A hA ∈ A :=
  (Classical.choose_spec (Finset.exists_max_image A (epsBondDim M ε) hA)).1

/-- The selected largest bond attains the maximum `ε`-bond dimension over `A`. -/
theorem selectLargestBond_max {N : ℕ}
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (ε : ℝ)
    (A : Finset (Fin (N - 1))) (hA : A.Nonempty) (j : Fin (N - 1)) (hj : j ∈ A) :
    epsBondDim M ε j ≤ epsBondDim M ε (selectLargestBond M ε A hA) :=
  (Classical.choose_spec (Finset.exists_max_image A (epsBondDim M ε) hA)).2 j hj

/-- Output of the unswapping procedure: reduced operator `op` and extracted permutations
`permL, permR` satisfying Eq. (1) `M = P_L * op * P_R`. -/
@[ext] structure UnswapResult (N : ℕ) where
  /-- Reduced central operator `M̃`. -/
  op : Matrix (Fin N → Bool) (Fin N → Bool) ℂ
  /-- Accumulated left permutation `P_L`. -/
  permL : Equiv.Perm (Fin N)
  /-- Accumulated right permutation `P_R`. -/
  permR : Equiv.Perm (Fin N)

/-- Well-founded inner loop of Algorithm 1's greedy unswapping procedure (lines 133–147),
terminating strictly via the lexicographic measure `(totalEpsBondDim M ε, A.card)`. -/
noncomputable def greedyUnswapLoop {N : ℕ} (ε : ℝ)
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (πL πR : Equiv.Perm (Fin N))
    (A : Finset (Fin (N - 1))) : UnswapResult N :=
  if hA : A.Nonempty then
    let i := selectLargestBond M ε A hA
    let s := bestSwapSide M ε i
    if s ≠ .none then
      greedyUnswapLoop ε
        (applySwapSide M i s)
        (πL * swapSideLeftPerm i s)
        (swapSideRightPerm i s * πR)
        ((A.erase i) ∪ neighbors i)
    else
      greedyUnswapLoop ε M πL πR (A.erase i)
  else
    ⟨M, πL, πR⟩
termination_by (totalEpsBondDim M ε, A.card)
decreasing_by
  · exact Prod.Lex.left _ _
      (totalEpsBondDim_applySwapSide_lt (epsBondDim_bestSwapSide_min M ε i ‹_›).1)
  · exact Prod.Lex.right _ (Finset.card_erase_lt_of_mem (selectLargestBond_mem M ε A hA))

/-- Algorithm 1 greedy unswapping (lines 130–147): extracts left/right permutations `P_L, P_R`
and a reduced operator `M̃` from `M` under SVD cutoff `ε`. -/
noncomputable def greedyUnswap {N : ℕ} (ε : ℝ)
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) : UnswapResult N :=
  greedyUnswapLoop ε M 1 1 Finset.univ

private theorem greedyUnswapLoop_spec {N : ℕ} (ε : ℝ)
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (πL πR : Equiv.Perm (Fin N)) (A : Finset (Fin (N - 1)))
    (hinv : ∀ j ∉ A, ¬IsBondReducible M ε j) :
    let res := greedyUnswapLoop ε M πL πR A
    (permOp πL : Matrix _ _ ℂ) * M * (permOp πR : Matrix _ _ ℂ) =
      (permOp res.permL : Matrix _ _ ℂ) * res.op * (permOp res.permR : Matrix _ _ ℂ) ∧
    totalEpsBondDim res.op ε ≤ totalEpsBondDim M ε ∧
    (∀ j : Fin (N - 1), ¬IsBondReducible res.op ε j) := by
  induction ht : totalEpsBondDim M ε using Nat.strong_induction_on generalizing M πL πR A with
  | ind t iht =>
    induction hc : A.card using Nat.strong_induction_on generalizing A with
    | ind c ihc =>
      rw [greedyUnswapLoop]
      by_cases hA : A.Nonempty
      · simp only [hA, ↓reduceDIte]
        set i := selectLargestBond M ε A hA
        set s := bestSwapSide M ε i
        let resBranch : UnswapResult N :=
          if s ≠ .none then
            greedyUnswapLoop ε (applySwapSide M i s)
              (πL * swapSideLeftPerm i s) (swapSideRightPerm i s * πR)
              ((A.erase i) ∪ neighbors i)
          else greedyUnswapLoop ε M πL πR (A.erase i)
        change (permOp πL : Matrix _ _ ℂ) * M * (permOp πR : Matrix _ _ ℂ) =
            (permOp resBranch.permL : Matrix _ _ ℂ) * resBranch.op *
              (permOp resBranch.permR : Matrix _ _ ℂ) ∧
          totalEpsBondDim resBranch.op ε ≤ t ∧
          (∀ j : Fin (N - 1), ¬IsBondReducible resBranch.op ε j)
        by_cases hs : s ≠ .none
        · have hres : resBranch = greedyUnswapLoop ε (applySwapSide M i s)
              (πL * swapSideLeftPerm i s) (swapSideRightPerm i s * πR)
              ((A.erase i) ∪ neighbors i) :=
            ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hs)
          rw [hres]
          have hlt : totalEpsBondDim (applySwapSide M i s) ε < t := by
            rw [← ht]
            exact totalEpsBondDim_applySwapSide_lt (epsBondDim_bestSwapSide_min M ε i hs).1
          have hinv' : ∀ j ∉ (A.erase i) ∪ neighbors i,
              ¬IsBondReducible (applySwapSide M i s) ε j := by
            intro j hj
            simp only [Finset.mem_union, Finset.mem_erase, not_or, not_and] at hj
            by_cases hji : j = i
            · rw [hji]
              exact not_isBondReducible_after_bestSwapSide M ε i hs
            · have hjA : j ∉ A := hj.1 hji
              rw [isBondReducible_applySwapSide_of_nonAdj M ε hji hj.2 s]
              exact hinv j hjA
          rcases iht _ hlt (applySwapSide M i s) (πL * swapSideLeftPerm i s)
              (swapSideRightPerm i s * πR) ((A.erase i) ∪ neighbors i) hinv' rfl with
            ⟨hdec, hmono, hirr⟩
          refine ⟨?_, ?_, hirr⟩
          · calc
              (permOp πL : Matrix _ _ ℂ) * M * (permOp πR : Matrix _ _ ℂ)
                = (permOp πL : Matrix _ _ ℂ) *
                    ((permOp (swapSideLeftPerm i s) : Matrix _ _ ℂ) * applySwapSide M i s *
                      (permOp (swapSideRightPerm i s) : Matrix _ _ ℂ)) *
                    (permOp πR : Matrix _ _ ℂ) := by rw [← applySwapSide_eq_decomp M i s]
              _ = (permOp (πL * swapSideLeftPerm i s) : Matrix _ _ ℂ) * applySwapSide M i s *
                    (permOp (swapSideRightPerm i s * πR) : Matrix _ _ ℂ) := by
                    rw [← permOp_matrix_mul, ← permOp_matrix_mul]
                    simp [Matrix.mul_assoc]
              _ = _ := hdec
          · exact hmono.trans (le_of_lt hlt)
        · have hres : resBranch = greedyUnswapLoop ε M πL πR (A.erase i) :=
            ite_eq_right_iff.mpr fun hp ↦ False.elim (hs hp)
          rw [hres]
          have hs_eq : s = .none := Classical.not_not.mp hs
          have hinv' : ∀ j ∉ A.erase i, ¬IsBondReducible M ε j := by
            intro j hj
            by_cases hji : j = i
            · rw [hji]
              exact fun hred ↦ ((bestSwapSide_ne_none_iff M ε i).mpr hred) hs_eq
            · exact hinv j (fun hmem ↦ hj (Finset.mem_erase.mpr ⟨hji, hmem⟩))
          exact ihc (A.erase i).card
            (hc ▸ Finset.card_erase_lt_of_mem (selectLargestBond_mem M ε A hA))
            (A.erase i) hinv' rfl
      · simp only [hA, ↓reduceDIte]
        exact ⟨trivial, ht ▸ le_rfl, fun j ↦ hinv j (fun hj ↦ hA ⟨j, hj⟩)⟩

/-- **Eq. (1) Exact Decomposition**: greedy unswapping satisfies
`M = P_L * M̃ * P_R` identically (Algorithm 1 lines 130–147, Eq. (1)). -/
theorem greedyUnswap_decomp {N : ℕ} (ε : ℝ)
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    M = (permOp (greedyUnswap ε M).permL : Matrix _ _ ℂ) * (greedyUnswap ε M).op *
      (permOp (greedyUnswap ε M).permR : Matrix _ _ ℂ) := by
  have h := (greedyUnswapLoop_spec ε M 1 1 Finset.univ
    (fun _ hj ↦ False.elim (hj (Finset.mem_univ _)))).1
  simpa [greedyUnswap, permOp_matrix_one] using h

/-- Greedy unswapping never increases total `ε`-bond dimension. -/
theorem totalEpsBondDim_greedyUnswap_le {N : ℕ} (ε : ℝ)
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    totalEpsBondDim (greedyUnswap ε M).op ε ≤ totalEpsBondDim M ε :=
  (greedyUnswapLoop_spec ε M 1 1 Finset.univ
    (fun _ hj ↦ False.elim (hj (Finset.mem_univ _)))).2.1

/-- **Exact Local-Minimum Guarantee**: upon termination of Algorithm 1's greedy unswapping with
the neighbor re-enabling rule `A ← (A \ {i}) ∪ neighbors(i)`, **no** bond in the reduced operator
is reducible under any swap option `{left, right, both}`. -/
theorem greedyUnswap_irreducible {N : ℕ} (ε : ℝ)
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (j : Fin (N - 1)) :
    ¬IsBondReducible (greedyUnswap ε M).op ε j :=
  (greedyUnswapLoop_spec ε M 1 1 Finset.univ
    (fun _ hj ↦ False.elim (hj (Finset.mem_univ _)))).2.2 j

/-- If every bond of `M` is already irreducible under cutoff `ε`, greedy unswapping returns `M`
unchanged. -/
theorem greedyUnswap_eq_self_of_irreducible {N : ℕ} (ε : ℝ)
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (hirr : ∀ j : Fin (N - 1), ¬IsBondReducible M ε j) :
    (greedyUnswap ε M).op = M := by
  have hloop : ∀ A : Finset (Fin (N - 1)), (greedyUnswapLoop ε M 1 1 A).op = M := by
    intro A
    induction hcard : A.card using Nat.strong_induction_on generalizing A with
    | ind n ih =>
      rw [greedyUnswapLoop]
      by_cases hA : A.Nonempty
      · simp only [hA, ↓reduceDIte]
        have hnone : bestSwapSide M ε (selectLargestBond M ε A hA) = .none := by
          by_contra hne
          exact hirr _ ((bestSwapSide_ne_none_iff M ε _).mp hne)
        simp only [hnone, ne_eq, not_true_eq_false, ↓reduceIte]
        exact ih (A.erase _).card
          (hcard ▸ Finset.card_erase_lt_of_mem (selectLargestBond_mem M ε A hA))
          (A.erase _) rfl
      · simp [hA]
  exact hloop Finset.univ

/-! ### Exact Completeness on Pure Permutations and Necessity of the `both` Side -/

/-- Cut-indexed crossing count `c(π, k) = |{q < k | π(q) ≥ k}|` for `0 ≤ k ≤ N`. -/
private def cutCross {N : ℕ} (π : Equiv.Perm (Fin N)) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun q : Fin N ↦ q.val < k ∧ k ≤ (π q).val).card

private theorem cutCross_zero {N : ℕ} (π : Equiv.Perm (Fin N)) : cutCross π 0 = 0 := by
  simp [cutCross]

private theorem cutCross_self {N : ℕ} (π : Equiv.Perm (Fin N)) : cutCross π N = 0 := by
  unfold cutCross
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro q _
  have := (π q).isLt
  omega

private theorem cutCross_succ_eq_crossingCount {N : ℕ} (π : Equiv.Perm (Fin N)) (i : Fin (N - 1)) :
    cutCross π (i.val + 1) = crossingCount π i := rfl

private theorem cutCross_step {N : ℕ} (π : Equiv.Perm (Fin N)) {k : ℕ} (hk : k < N) :
    cutCross π (k + 1) + (if (π.symm ⟨k, hk⟩).val < k then 1 else 0) =
      cutCross π k + (if k < (π ⟨k, hk⟩).val then 1 else 0) := by
  let S0 : Finset (Fin N) := Finset.univ.filter fun q ↦ q.val < k ∧ k ≤ (π q).val
  let S1 : Finset (Fin N) := Finset.univ.filter fun q ↦ q.val < k + 1 ∧ k + 1 ≤ (π q).val
  let SI : Finset (Fin N) := Finset.univ.filter fun q ↦ q.val < k ∧ k + 1 ≤ (π q).val
  let B : Finset (Fin N) := Finset.univ.filter fun q ↦ q.val < k ∧ (π q).val = k
  let A : Finset (Fin N) := Finset.univ.filter fun q ↦ q.val = k ∧ k + 1 ≤ (π q).val
  have hS0 : S0 = SI ∪ B := by
    ext q; simp only [S0, SI, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hS1 : S1 = SI ∪ A := by
    ext q; simp only [S1, SI, A, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hdB : Disjoint SI B := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [SI, B, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hdA : Disjoint SI A := by
    rw [Finset.disjoint_left]
    intro q h1 h2
    simp only [SI, A, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hBcard : B.card = if (π.symm ⟨k, hk⟩).val < k then 1 else 0 := by
    by_cases h : (π.symm ⟨k, hk⟩).val < k
    · have hBeq : B = {π.symm ⟨k, hk⟩} := by
        ext q
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hπ⟩
          exact (Equiv.eq_symm_apply π).mpr (Fin.ext hπ)
        · rintro rfl
          exact ⟨h, by simp⟩
      simp [h, hBeq]
    · have hBeq : B = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro q hq
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        have hqs : q = π.symm ⟨k, hk⟩ := (Equiv.eq_symm_apply π).mpr (Fin.ext hq.2)
        exact h (hqs ▸ hq.1)
      simp [h, hBeq]
  have hAcard : A.card = if k < (π ⟨k, hk⟩).val then 1 else 0 := by
    by_cases h : k < (π ⟨k, hk⟩).val
    · have hAeq : A = {⟨k, hk⟩} := by
        ext q
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hq, _⟩; exact Fin.ext hq
        · rintro rfl; exact ⟨rfl, by omega⟩
      simp [h, hAeq]
    · have hAeq : A = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro q hq
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        have hqk : q = ⟨k, hk⟩ := Fin.ext hq.1
        rw [hqk] at hq
        omega
      simp [h, hAeq]
  change S1.card + (if (π.symm ⟨k, hk⟩).val < k then 1 else 0) =
    S0.card + (if k < (π ⟨k, hk⟩).val then 1 else 0)
  rw [hS0, hS1, Finset.card_union_of_disjoint hdB, Finset.card_union_of_disjoint hdA,
    hBcard, hAcard]
  omega

/-- **Existence of a Reducing Local Swap for Every Non-Identity Permutation**: every permutation
`π ≠ 1` admits a bond `i` and side `s ∈ {left, right, both}` that strictly reduces
`crossingCount · i`. -/
theorem exists_reducing_swap_of_perm_ne_one {N : ℕ} {π : Equiv.Perm (Fin N)} (hπ : π ≠ 1) :
    ∃ (i : Fin (N - 1)) (s : SwapSide), s ≠ .none ∧
      crossingCount (swapSideLeftPerm i s * π * swapSideRightPerm i s) i < crossingCount π i := by
  have hex_pos : ∃ k ∈ Finset.range (N + 1), 0 < cutCross π k := by
    by_contra hall
    push Not at hall
    have h1 : ∀ i : Fin (N - 1), opSchmidtRank (permOp π : Matrix _ _ ℂ) i = 1 := by
      intro i
      rw [opSchmidtRank_permOp, ← cutCross_succ_eq_crossingCount]
      have h0 : cutCross π (i.val + 1) = 0 :=
        Nat.eq_zero_of_le_zero (hall (i.val + 1) (Finset.mem_range.mpr (by omega)))
      simp [h0]
    exact hπ ((opSchmidtRank_permOp_eq_one_iff π).mp h1)
  rcases Finset.exists_max_image (Finset.range (N + 1)) (cutCross π)
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N)) with ⟨k0, hk0, hmax0⟩
  set M := cutCross π k0
  have hMpos : 0 < M := by
    rcases hex_pos with ⟨k, hk, hpos⟩
    exact lt_of_lt_of_le hpos (hmax0 k hk)
  let maxSet := (Finset.range (N + 1)).filter fun k ↦ cutCross π k = M
  have hmaxNonempty : maxSet.Nonempty := ⟨k0, Finset.mem_filter.mpr ⟨hk0, rfl⟩⟩
  let m := maxSet.max' hmaxNonempty
  have hm_mem : m ∈ maxSet := Finset.max'_mem maxSet hmaxNonempty
  have hm_lt : m < N + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
  have hm_eq : cutCross π m = M := (Finset.mem_filter.mp hm_mem).2
  have hm_ne_zero : m ≠ 0 := fun h0 ↦ by rw [h0, cutCross_zero] at hm_eq; omega
  have hm_ne_N : m ≠ N := fun hN ↦ by rw [hN, cutCross_self] at hm_eq; omega
  have hm_ge1 : 1 ≤ m := by omega
  have hm_ltN : m < N := by omega
  have hsucc_lt : cutCross π (m + 1) < M := by
    have hle : cutCross π (m + 1) ≤ M := hmax0 (m + 1) (Finset.mem_range.mpr (by omega))
    have hne : cutCross π (m + 1) ≠ M := by
      intro heq
      have hmem : m + 1 ∈ maxSet :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq⟩
      have := Finset.le_max' maxSet (m + 1) hmem
      omega
    omega
  have hpred_le : cutCross π (m - 1) ≤ M := hmax0 (m - 1) (Finset.mem_range.mpr (by omega))
  have hstep_m := cutCross_step π hm_ltN
  have hstep_p := cutCross_step π (k := m - 1) (by omega)
  have hsub_add : m - 1 + 1 = m := by omega
  rw [hsub_add] at hstep_p
  have hm_symm_lt : (π.symm ⟨m, hm_ltN⟩).val < m := by
    by_contra h
    simp only [h, ↓reduceIte, add_zero] at hstep_m
    split_ifs at hstep_m <;> omega
  have hm_not_gt : ¬m < (π ⟨m, hm_ltN⟩).val := by
    intro h
    simp only [h, ↓reduceIte, hm_symm_lt] at hstep_m
    omega
  have hm_val_lt : (π ⟨m, hm_ltN⟩).val < m := by
    have hne : π ⟨m, hm_ltN⟩ ≠ ⟨m, hm_ltN⟩ := by
      intro heq
      have hs : π.symm ⟨m, hm_ltN⟩ = ⟨m, hm_ltN⟩ := (Equiv.symm_apply_eq π).mpr heq.symm
      rw [hs] at hm_symm_lt
      exact lt_irrefl _ hm_symm_lt
    have hv : (π ⟨m, hm_ltN⟩).val ≠ m := fun h ↦ hne (Fin.ext h)
    omega
  let i : Fin (N - 1) := ⟨m - 1, by omega⟩
  have hLsite : leftSite i = ⟨m - 1, by omega⟩ := rfl
  have hRsite : rightSite i = ⟨m, hm_ltN⟩ := Fin.ext (by simp only [rightSite_val, i]; omega)
  by_cases hcase1 : m - 1 < (π ⟨m - 1, by omega⟩).val
  · refine ⟨i, .right, by decide, ?_⟩
    simp only [swapSideLeftPerm_right, swapSideRightPerm_right, one_mul, crossingCount_eq_card]
    have hsub : crossingLeft (π * Equiv.swap (leftSite i) (rightSite i)) i ⊆
        (crossingLeft π i).erase (leftSite i) := by
      intro q hq
      have hq' := (mem_crossingLeft_iff _ i q).mp hq
      simp only [Equiv.Perm.coe_mul, Function.comp_apply] at hq'
      have hneL : q ≠ leftSite i := by
        intro heq
        subst heq
        rw [Equiv.swap_apply_left, hRsite] at hq'
        have := hq'.2
        simp only [i] at this
        omega
      have hneR : q ≠ rightSite i := by
        intro heq
        subst heq
        have := hq'.1
        simp only [rightSite_val, i] at this
        omega
      rw [Equiv.swap_apply_of_ne_of_ne hneL hneR] at hq'
      exact Finset.mem_erase.mpr ⟨hneL, (mem_crossingLeft_iff π i q).mpr hq'⟩
    have hmem : leftSite i ∈ crossingLeft π i := by
      rw [mem_crossingLeft_iff]
      simp only [hLsite, i]
      exact ⟨le_rfl, hcase1⟩
    exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hmem)
  · have hp_not_lt : ¬(π.symm ⟨m - 1, by omega⟩).val < m - 1 := by
      intro h
      simp only [h, ↓reduceIte, hcase1] at hstep_p
      omega
    by_cases hcase2 : m - 1 < (π.symm ⟨m - 1, by omega⟩).val
    · refine ⟨i, .left, by decide, ?_⟩
      simp only [swapSideLeftPerm_left, swapSideRightPerm_left, mul_one, crossingCount_eq_card]
      let q0 := π.symm (rightSite i)
      have hq0_mem : q0 ∈ crossingLeft π i := by
        rw [mem_crossingLeft_iff]
        simp only [q0, hRsite, Equiv.apply_symm_apply, i]
        exact ⟨by omega, by omega⟩
      have hsub : crossingLeft (Equiv.swap (leftSite i) (rightSite i) * π) i ⊆
          (crossingLeft π i).erase q0 := by
        intro q hq
        have hq' := (mem_crossingLeft_iff _ i q).mp hq
        simp only [Equiv.Perm.coe_mul, Function.comp_apply] at hq'
        have hne1 : π q ≠ leftSite i := by
          intro heq
          have hqeq : q = π.symm (leftSite i) := (Equiv.eq_symm_apply π).mpr heq
          rw [hqeq, hLsite] at hq'
          have := hq'.1
          simp only [i] at this
          omega
        have hne2 : π q ≠ rightSite i := by
          intro heq
          rw [heq, Equiv.swap_apply_right] at hq'
          have := hq'.2
          simp only [leftSite_val, i] at this
          omega
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2] at hq'
        have hneq0 : q ≠ q0 := fun heq ↦ hne2 (by simp [heq, q0])
        exact Finset.mem_erase.mpr ⟨hneq0, (mem_crossingLeft_iff π i q).mpr hq'⟩
      exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hq0_mem)
    · have hfix : π (leftSite i) = leftSite i := by
        have hval : (π.symm (leftSite i)).val = (leftSite i).val := by
          change (π.symm ⟨m - 1, by omega⟩).val = m - 1
          omega
        exact ((Equiv.symm_apply_eq π).mp (Fin.ext hval)).symm
      refine ⟨i, .both, by decide, ?_⟩
      simp only [swapSideLeftPerm_both, swapSideRightPerm_both, crossingCount_eq_card]
      let q0 := π.symm (rightSite i)
      have hq0_mem : q0 ∈ crossingLeft π i := by
        rw [mem_crossingLeft_iff]
        simp only [q0, hRsite, Equiv.apply_symm_apply, i]
        exact ⟨by omega, by omega⟩
      have hsub : crossingLeft (Equiv.swap (leftSite i) (rightSite i) * π *
          Equiv.swap (leftSite i) (rightSite i)) i ⊆ (crossingLeft π i).erase q0 := by
        intro q hq
        have hq' := (mem_crossingLeft_iff _ i q).mp hq
        simp only [Equiv.Perm.coe_mul, Function.comp_apply] at hq'
        have hneR : q ≠ rightSite i := by
          intro heq; subst heq; have := hq'.1; simp only [rightSite_val, i] at this; omega
        have hneL : q ≠ leftSite i := by
          intro heq
          subst heq
          rw [Equiv.swap_apply_left] at hq'
          have hπR_neL : π (rightSite i) ≠ leftSite i := by
            intro h; exact leftSite_ne_rightSite i (π.injective (hfix.trans h.symm))
          have hπR_neR : π (rightSite i) ≠ rightSite i := by
            intro h
            have hv := congrArg Fin.val h
            rw [hRsite] at hv
            dsimp at hv
            omega
          rw [Equiv.swap_apply_of_ne_of_ne hπR_neL hπR_neR, hRsite] at hq'
          have := hq'.2
          simp only [i] at this
          omega
        rw [Equiv.swap_apply_of_ne_of_ne hneL hneR] at hq'
        have hπq_neL : π q ≠ leftSite i := fun h ↦ hneL (π.injective (h.trans hfix.symm))
        have hπq_neR : π q ≠ rightSite i := by
          intro h
          rw [h, Equiv.swap_apply_right] at hq'
          have := hq'.2
          simp only [leftSite_val, i] at this
          omega
        rw [Equiv.swap_apply_of_ne_of_ne hπq_neL hπq_neR] at hq'
        have hneq0 : q ≠ q0 := fun heq ↦ hπq_neR (by simp [heq, q0])
        exact Finset.mem_erase.mpr ⟨hneq0, (mem_crossingLeft_iff π i q).mpr hq'⟩
      exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hq0_mem)

private theorem permOp_eq_one_of_irreducible {N : ℕ} (π : Equiv.Perm (Fin N))
    (res : UnswapResult N)
    (hdec : (permOp π : Matrix _ _ ℂ) =
      (permOp res.permL : Matrix _ _ ℂ) * res.op * (permOp res.permR : Matrix _ _ ℂ))
    (hirr : ∀ j : Fin (N - 1), ¬IsBondReducible res.op 0 j) :
    res.op = 1 ∧ π = res.permL * res.permR := by
  let σ : Equiv.Perm (Fin N) := res.permL⁻¹ * π * res.permR⁻¹
  have hop : res.op = (permOp σ : Matrix _ _ ℂ) := by
    have h1 : (permOp res.permL⁻¹ : Matrix _ _ ℂ) * (permOp π : Matrix _ _ ℂ) *
        (permOp res.permR⁻¹ : Matrix _ _ ℂ) = res.op := by
      calc
        (permOp res.permL⁻¹ : Matrix _ _ ℂ) * (permOp π : Matrix _ _ ℂ) *
            (permOp res.permR⁻¹ : Matrix _ _ ℂ)
          = (permOp res.permL⁻¹ : Matrix _ _ ℂ) *
              ((permOp res.permL : Matrix _ _ ℂ) * res.op *
                (permOp res.permR : Matrix _ _ ℂ)) *
              (permOp res.permR⁻¹ : Matrix _ _ ℂ) := by rw [← hdec]
        _ = ((permOp res.permL⁻¹ : Matrix _ _ ℂ) * (permOp res.permL : Matrix _ _ ℂ)) *
              res.op *
              ((permOp res.permR : Matrix _ _ ℂ) * (permOp res.permR⁻¹ : Matrix _ _ ℂ)) := by
              simp [Matrix.mul_assoc]
        _ = res.op := by
              rw [permOp_matrix_mul, permOp_matrix_mul, inv_mul_cancel, mul_inv_cancel,
                permOp_matrix_one, Matrix.one_mul, Matrix.mul_one]
    rw [← h1, permOp_matrix_mul, permOp_matrix_mul]
  have hσ1 : σ = 1 := by
    by_contra hne
    rcases exists_reducing_swap_of_perm_ne_one hne with ⟨i, s, hs, hlt⟩
    have hred : IsBondReducible res.op 0 i := by
      refine ⟨s, hs, ?_⟩
      rw [hop, epsBondDim_zero_eq_opSchmidtRank, epsBondDim_zero_eq_opSchmidtRank]
      have hsw : applySwapSide (permOp σ : Matrix _ _ ℂ) i s =
          (permOp (swapSideLeftPerm i s * σ * swapSideRightPerm i s) : Matrix _ _ ℂ) := by
        rw [applySwapSide_eq, permOp_matrix_mul, permOp_matrix_mul]
      rw [hsw, opSchmidtRank_permOp, opSchmidtRank_permOp]
      exact Nat.pow_lt_pow_right (by omega) hlt
    exact hirr i hred
  refine ⟨?_, ?_⟩
  · rw [hop, hσ1, permOp_matrix_one]
  · have hmul : res.permL * σ * res.permR = π := by simp [σ, mul_assoc]
    rw [hσ1, mul_one] at hmul
    exact hmul.symm

/-- **Exact Completeness of Algorithm 1 Greedy Unswapping on Pure Permutations**: for every
`N`-qubit permutation `π`, running `greedyUnswap` at cutoff `ε = 0` completely unswaps `permOp π`
to the identity operator `1` (bond dimension `1` at every cut), extracting `π = permL * permR`. -/
theorem greedyUnswap_permOp_eq_one {N : ℕ} (π : Equiv.Perm (Fin N)) :
    (greedyUnswap 0 (permOp π).1).op = 1 ∧
      π = (greedyUnswap 0 (permOp π).1).permL *
        (greedyUnswap 0 (permOp π).1).permR :=
  permOp_eq_one_of_irreducible π (greedyUnswap 0 (permOp π).1)
    (greedyUnswap_decomp 0 (permOp π).1)
    (greedyUnswap_irreducible 0 (permOp π).1)

/-- **Necessity of the `both` Swap Option (Algorithm 1 line 135)**: on 3 qubits, the reversal
permutation `Equiv.swap 0 2` is a strict local minimum if only `left` and `right` swaps are
allowed (every single-sided swap keeps bond dimension `4`), whereas `both` at bond `0` strictly
reduces the bond dimension from `4` to `1`. -/
theorem both_side_necessary_rev3 :
    let rev3 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    (∀ i : Fin 2,
      opSchmidtRank (applySwapSide (permOp rev3).1 i .left) i =
        opSchmidtRank (permOp rev3).1 i ∧
      opSchmidtRank (applySwapSide (permOp rev3).1 i .right) i =
        opSchmidtRank (permOp rev3).1 i) ∧
    opSchmidtRank (applySwapSide (permOp rev3).1 0 .both) 0 = 1 ∧
    opSchmidtRank (permOp rev3).1 0 = 4 := by
  intro rev3
  have hsw : ∀ (i : Fin 2) (s : SwapSide),
      opSchmidtRank (applySwapSide (permOp rev3).1 i s) i =
        4 ^ crossingCount (swapSideLeftPerm i s * rev3 * swapSideRightPerm i s) i := by
    intro i s
    have heq : applySwapSide (permOp rev3).1 i s =
        (permOp (swapSideLeftPerm i s * rev3 * swapSideRightPerm i s)).1 := by
      rw [applySwapSide_eq, permOp_matrix_mul, permOp_matrix_mul]
    rw [heq, opSchmidtRank_permOp]
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · fin_cases i
    · constructor
      · rw [hsw, opSchmidtRank_permOp]; decide
      · rw [hsw, opSchmidtRank_permOp]; decide
    · constructor
      · rw [hsw, opSchmidtRank_permOp]; decide
      · rw [hsw, opSchmidtRank_permOp]; decide
  · rw [hsw]; decide
  · rw [opSchmidtRank_permOp]; decide

/-! ### Appendix A.1 Parallel 6-Phase Unswapping -/

/-- One parallel batch step on a non-overlapping bond set `S` and fixed `side` (Appendix A.1):
simultaneously retains all bonds `i ∈ S` that strictly reduce `epsBondDim`. -/
noncomputable def parallelBatchStep {N : ℕ} (ε : ℝ)
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (πL πR : Equiv.Perm (Fin N)) (S : Finset (Fin (N - 1))) (side : SwapSide) :
    UnswapResult N :=
  let choice : Fin (N - 1) → SwapSide := fun i ↦
    if epsBondDim (applySwapSide M i side) ε i < epsBondDim M ε i then side else .none
  let SL := S.filter fun j ↦ choice j = .left ∨ choice j = .both
  let SR := S.filter fun j ↦ choice j = .right ∨ choice j = .both
  ⟨applyBatchChoice M S choice, πL * batchSwapPerm SL, batchSwapPerm SR * πR⟩

private theorem parallelBatchStep_spec {N : ℕ} (ε : ℝ)
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (πL πR : Equiv.Perm (Fin N)) {S : Finset (Fin (N - 1))} (hS : IsNonOverlapping S)
    (side : SwapSide) :
    let res := parallelBatchStep ε M πL πR S side
    (permOp πL : Matrix _ _ ℂ) * M * (permOp πR : Matrix _ _ ℂ) =
      (permOp res.permL : Matrix _ _ ℂ) * res.op * (permOp res.permR : Matrix _ _ ℂ) ∧
    totalEpsBondDim res.op ε ≤ totalEpsBondDim M ε ∧
    ((∃ i ∈ S, epsBondDim (applySwapSide M i side) ε i < epsBondDim M ε i) →
      totalEpsBondDim res.op ε < totalEpsBondDim M ε) := by
  dsimp only [parallelBatchStep]
  set choice : Fin (N - 1) → SwapSide := fun i ↦
    if epsBondDim (applySwapSide M i side) ε i < epsBondDim M ε i then side else .none
  set SL := S.filter fun j ↦ choice j = .left ∨ choice j = .both
  set SR := S.filter fun j ↦ choice j = .right ∨ choice j = .both
  have hSL : IsNonOverlapping SL := hS.subset (Finset.filter_subset _ S)
  have hSR : IsNonOverlapping SR := hS.subset (Finset.filter_subset _ S)
  have hdec : (permOp πL : Matrix _ _ ℂ) * M * (permOp πR : Matrix _ _ ℂ) =
      (permOp (πL * batchSwapPerm SL) : Matrix _ _ ℂ) * applyBatchChoice M S choice *
        (permOp (batchSwapPerm SR * πR) : Matrix _ _ ℂ) := by
    rw [applyBatchChoice_eq]
    have hL2 : (permOp (batchSwapPerm SL)).1 * (permOp (batchSwapPerm SL)).1 = 1 := by
      rw [permOp_matrix_mul, batchSwapPerm_mul_self hSL, permOp_matrix_one]
    have hR2 : (permOp (batchSwapPerm SR)).1 * (permOp (batchSwapPerm SR)).1 = 1 := by
      rw [permOp_matrix_mul, batchSwapPerm_mul_self hSR, permOp_matrix_one]
    calc
      (permOp πL : Matrix _ _ ℂ) * M * (permOp πR : Matrix _ _ ℂ)
        = (permOp πL : Matrix _ _ ℂ) *
            ((permOp (batchSwapPerm SL) : Matrix _ _ ℂ) *
              (permOp (batchSwapPerm SL) : Matrix _ _ ℂ)) *
            M *
            ((permOp (batchSwapPerm SR) : Matrix _ _ ℂ) *
              (permOp (batchSwapPerm SR) : Matrix _ _ ℂ)) *
            (permOp πR : Matrix _ _ ℂ) := by rw [hL2, hR2, Matrix.mul_one, Matrix.mul_one]
      _ = _ := by
            rw [← permOp_matrix_mul, ← permOp_matrix_mul]
            simp only [Matrix.mul_assoc]
            rfl
  have hle_each : ∀ i : Fin (N - 1),
      epsBondDim (applyBatchChoice M S choice) ε i ≤ epsBondDim M ε i := by
    intro i
    rw [epsBondDim_applyBatchChoice M ε hS choice i]
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]
      by_cases hred : epsBondDim (applySwapSide M i side) ε i < epsBondDim M ε i
      · have hc : choice i = side := ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hred)
        rw [hc]
        exact le_of_lt hred
      · have hc : choice i = .none := ite_eq_right_iff.mpr fun hp ↦ False.elim (hred hp)
        rw [hc, applySwapSide_none]
    · simp [hi]
  refine ⟨hdec, Finset.sum_le_sum fun i _ ↦ hle_each i, ?_⟩
  rintro ⟨i, hi, hred⟩
  refine Finset.sum_lt_sum (fun j _ ↦ hle_each j) ⟨i, Finset.mem_univ i, ?_⟩
  rw [epsBondDim_applyBatchChoice M ε hS choice i]
  have hc : choice i = side := ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hred)
  simp only [hi, ↓reduceIte, hc]
  exact hred

/-- One full 6-phase parallel sweep cycling through `(both, even)`, `(both, odd)`, `(left, even)`,
`(left, odd)`, `(right, even)`, `(right, odd)` (Appendix A.1 line 302). -/
noncomputable def parallelSixPhaseStep {N : ℕ} (ε : ℝ)
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (πL πR : Equiv.Perm (Fin N)) : UnswapResult N :=
  let r1 := parallelBatchStep ε M πL πR (evenBonds N) .both
  let r2 := parallelBatchStep ε r1.op r1.permL r1.permR (oddBonds N) .both
  let r3 := parallelBatchStep ε r2.op r2.permL r2.permR (evenBonds N) .left
  let r4 := parallelBatchStep ε r3.op r3.permL r3.permR (oddBonds N) .left
  let r5 := parallelBatchStep ε r4.op r4.permL r4.permR (evenBonds N) .right
  parallelBatchStep ε r5.op r5.permL r5.permR (oddBonds N) .right

private theorem parallelBatchStep_noop_of_eq {N : ℕ} (ε : ℝ)
    (X : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (pL pR : Equiv.Perm (Fin N)) {S : Finset (Fin (N - 1))} (hS : IsNonOverlapping S)
    (sd : SwapSide)
    (htot : totalEpsBondDim (parallelBatchStep ε X pL pR S sd).op ε = totalEpsBondDim X ε) :
    (parallelBatchStep ε X pL pR S sd).op = X ∧
      ∀ j ∈ S, ¬(epsBondDim (applySwapSide X j sd) ε j < epsBondDim X ε j) := by
  have hsp := parallelBatchStep_spec ε X pL pR hS sd
  have hnone : ∀ j ∈ S, ¬(epsBondDim (applySwapSide X j sd) ε j < epsBondDim X ε j) :=
    fun j hj hlt ↦ (ne_of_lt (hsp.2.2 ⟨j, hj, hlt⟩)) htot
  refine ⟨?_, hnone⟩
  have hSL : (S.filter fun j ↦
      (if epsBondDim (applySwapSide X j sd) ε j < epsBondDim X ε j then sd else .none) = .left ∨
      (if epsBondDim (applySwapSide X j sd) ε j < epsBondDim X ε j then sd else .none) = .both) =
      ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro j hj
    have hnot := hnone j hj
    simp [hnot]
  have hSR : (S.filter fun j ↦
      (if epsBondDim (applySwapSide X j sd) ε j < epsBondDim X ε j then sd else .none) = .right ∨
      (if epsBondDim (applySwapSide X j sd) ε j < epsBondDim X ε j then sd else .none) = .both) =
      ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro j hj
    have hnot := hnone j hj
    simp [hnot]
  dsimp only [parallelBatchStep]
  rw [applyBatchChoice_eq, hSL, hSR, batchSwapPerm_empty, permOp_matrix_one,
    Matrix.one_mul, Matrix.mul_one]

private theorem parallelSixPhaseStep_spec {N : ℕ} (ε : ℝ)
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (πL πR : Equiv.Perm (Fin N)) :
    let res := parallelSixPhaseStep ε M πL πR
    (permOp πL : Matrix _ _ ℂ) * M * (permOp πR : Matrix _ _ ℂ) =
      (permOp res.permL : Matrix _ _ ℂ) * res.op * (permOp res.permR : Matrix _ _ ℂ) ∧
    totalEpsBondDim res.op ε ≤ totalEpsBondDim M ε ∧
    (totalEpsBondDim res.op ε = totalEpsBondDim M ε →
      ∀ j : Fin (N - 1), ¬IsBondReducible res.op ε j) := by
  dsimp only [parallelSixPhaseStep]
  let r1 := parallelBatchStep ε M πL πR (evenBonds N) .both
  let r2 := parallelBatchStep ε r1.op r1.permL r1.permR (oddBonds N) .both
  let r3 := parallelBatchStep ε r2.op r2.permL r2.permR (evenBonds N) .left
  let r4 := parallelBatchStep ε r3.op r3.permL r3.permR (oddBonds N) .left
  let r5 := parallelBatchStep ε r4.op r4.permL r4.permR (evenBonds N) .right
  let r6 := parallelBatchStep ε r5.op r5.permL r5.permR (oddBonds N) .right
  have h1 := parallelBatchStep_spec ε M πL πR (isNonOverlapping_evenBonds N) .both
  have h2 := parallelBatchStep_spec ε r1.op r1.permL r1.permR (isNonOverlapping_oddBonds N) .both
  have h3 := parallelBatchStep_spec ε r2.op r2.permL r2.permR (isNonOverlapping_evenBonds N) .left
  have h4 := parallelBatchStep_spec ε r3.op r3.permL r3.permR (isNonOverlapping_oddBonds N) .left
  have h5 := parallelBatchStep_spec ε r4.op r4.permL r4.permR (isNonOverlapping_evenBonds N) .right
  have h6 := parallelBatchStep_spec ε r5.op r5.permL r5.permR (isNonOverlapping_oddBonds N) .right
  have hm1 : totalEpsBondDim r1.op ε ≤ totalEpsBondDim M ε := h1.2.1
  have hm2 : totalEpsBondDim r2.op ε ≤ totalEpsBondDim r1.op ε := h2.2.1
  have hm3 : totalEpsBondDim r3.op ε ≤ totalEpsBondDim r2.op ε := h3.2.1
  have hm4 : totalEpsBondDim r4.op ε ≤ totalEpsBondDim r3.op ε := h4.2.1
  have hm5 : totalEpsBondDim r5.op ε ≤ totalEpsBondDim r4.op ε := h5.2.1
  have hm6 : totalEpsBondDim r6.op ε ≤ totalEpsBondDim r5.op ε := h6.2.1
  refine ⟨h1.1.trans (h2.1.trans (h3.1.trans (h4.1.trans (h5.1.trans h6.1)))),
    hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))), ?_⟩
  intro heq
  have heq0 : totalEpsBondDim r6.op ε = totalEpsBondDim M ε := heq
  have heq1 : totalEpsBondDim r1.op ε = totalEpsBondDim M ε := by omega
  have heq2 : totalEpsBondDim r2.op ε = totalEpsBondDim r1.op ε := by omega
  have heq3 : totalEpsBondDim r3.op ε = totalEpsBondDim r2.op ε := by omega
  have heq4 : totalEpsBondDim r4.op ε = totalEpsBondDim r3.op ε := by omega
  have heq5 : totalEpsBondDim r5.op ε = totalEpsBondDim r4.op ε := by omega
  have heq6 : totalEpsBondDim r6.op ε = totalEpsBondDim r5.op ε := by omega
  rcases parallelBatchStep_noop_of_eq ε M πL πR (isNonOverlapping_evenBonds N) .both heq1 with
    ⟨hr1, hn1⟩
  rcases parallelBatchStep_noop_of_eq ε r1.op r1.permL r1.permR (isNonOverlapping_oddBonds N) .both
      heq2 with ⟨hr2, hn2⟩
  rcases parallelBatchStep_noop_of_eq ε r2.op r2.permL r2.permR (isNonOverlapping_evenBonds N) .left
      heq3 with ⟨hr3, hn3⟩
  rcases parallelBatchStep_noop_of_eq ε r3.op r3.permL r3.permR (isNonOverlapping_oddBonds N) .left
      heq4 with ⟨hr4, hn4⟩
  rcases parallelBatchStep_noop_of_eq ε r4.op r4.permL r4.permR (isNonOverlapping_evenBonds N)
      .right heq5 with ⟨hr5, hn5⟩
  rcases parallelBatchStep_noop_of_eq ε r5.op r5.permL r5.permR (isNonOverlapping_oddBonds N) .right
      heq6 with ⟨hr6, hn6⟩
  have hall : r6.op = M := hr6.trans (hr5.trans (hr4.trans (hr3.trans (hr2.trans hr1))))
  intro j
  rintro ⟨s, hs, hlt⟩
  change epsBondDim (applySwapSide r6.op j s) ε j < epsBondDim r6.op ε j at hlt
  rw [hall] at hlt
  have hpart : j ∈ evenBonds N ∨ j ∈ oddBonds N := by
    have hmem : j ∈ evenBonds N ∪ oddBonds N := by
      rw [evenBonds_union_oddBonds]; exact Finset.mem_univ j
    exact Finset.mem_union.mp hmem
  cases s with
  | none => exact hs rfl
  | both =>
    rcases hpart with hj | hj
    · exact hn1 j hj hlt
    · exact hn2 j hj (by rw [hr1]; exact hlt)
  | left =>
    rcases hpart with hj | hj
    · exact hn3 j hj (by rw [hr2, hr1]; exact hlt)
    · exact hn4 j hj (by rw [hr3, hr2, hr1]; exact hlt)
  | right =>
    rcases hpart with hj | hj
    · exact hn5 j hj (by rw [hr4, hr3, hr2, hr1]; exact hlt)
    · exact hn6 j hj (by rw [hr5, hr4, hr3, hr2, hr1]; exact hlt)

/-- Well-founded outer loop of Appendix A.1's parallel 6-phase unswapping procedure, terminating
when a full 6-phase cycle yields no bond reduction. -/
noncomputable def parallelUnswapLoop {N : ℕ} (ε : ℝ)
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (πL πR : Equiv.Perm (Fin N)) : UnswapResult N :=
  let next := parallelSixPhaseStep ε M πL πR
  if totalEpsBondDim next.op ε < totalEpsBondDim M ε then
    parallelUnswapLoop ε next.op next.permL next.permR
  else
    next
termination_by totalEpsBondDim M ε

/-- Appendix A.1 parallel 6-phase unswapping procedure. -/
noncomputable def parallelUnswap {N : ℕ} (ε : ℝ)
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) : UnswapResult N :=
  parallelUnswapLoop ε M 1 1

private theorem parallelUnswapLoop_spec {N : ℕ} (ε : ℝ)
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (πL πR : Equiv.Perm (Fin N)) :
    let res := parallelUnswapLoop ε M πL πR
    (permOp πL : Matrix _ _ ℂ) * M * (permOp πR : Matrix _ _ ℂ) =
      (permOp res.permL : Matrix _ _ ℂ) * res.op * (permOp res.permR : Matrix _ _ ℂ) ∧
    totalEpsBondDim res.op ε ≤ totalEpsBondDim M ε ∧
    (∀ j : Fin (N - 1), ¬IsBondReducible res.op ε j) := by
  induction ht : totalEpsBondDim M ε using Nat.strong_induction_on generalizing M πL πR with
  | ind t iht =>
    rw [parallelUnswapLoop]
    set next := parallelSixPhaseStep ε M πL πR
    have hsp := parallelSixPhaseStep_spec ε M πL πR
    by_cases hlt : totalEpsBondDim next.op ε < totalEpsBondDim M ε
    · simp only [hlt, ↓reduceIte]
      rcases iht _ (ht ▸ hlt) next.op next.permL next.permR rfl with ⟨hdec, hmono, hirr⟩
      exact ⟨hsp.1.trans hdec, hmono.trans (ht ▸ hsp.2.1), hirr⟩
    · simp only [hlt, ↓reduceIte]
      have heq : totalEpsBondDim next.op ε = totalEpsBondDim M ε :=
        le_antisymm hsp.2.1 (Nat.le_of_not_lt hlt)
      exact ⟨hsp.1, ht ▸ hsp.2.1, hsp.2.2 heq⟩

/-- Appendix A.1 parallel 6-phase unswapping preserves the exact Eq. (1) decomposition and
terminates at a locally irreducible operator. -/
theorem parallelUnswap_decomp_and_irreducible {N : ℕ} (ε : ℝ)
    (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    M = (permOp (parallelUnswap ε M).permL : Matrix _ _ ℂ) * (parallelUnswap ε M).op *
        (permOp (parallelUnswap ε M).permR : Matrix _ _ ℂ) ∧
      ∀ j : Fin (N - 1), ¬IsBondReducible (parallelUnswap ε M).op ε j := by
  have h := parallelUnswapLoop_spec ε M 1 1
  exact ⟨by simpa [parallelUnswap, permOp_matrix_one] using h.1, h.2.2⟩

/-- Appendix A.1 parallel 6-phase unswapping is also exact and complete on every pure permutation
at cutoff `ε = 0`. -/
theorem parallelUnswap_permOp_eq_one {N : ℕ} (π : Equiv.Perm (Fin N)) :
    (parallelUnswap 0 (permOp π).1).op = 1 ∧
      π = (parallelUnswap 0 (permOp π).1).permL *
        (parallelUnswap 0 (permOp π).1).permR :=
  permOp_eq_one_of_irreducible π (parallelUnswap 0 (permOp π).1)
    (parallelUnswap_decomp_and_irreducible 0 (permOp π).1).1
    (parallelUnswap_decomp_and_irreducible 0 (permOp π).1).2

/-! ### Section 2.2.3 Rewiring Exact Invariance -/

/-- **Section 2.2.3 Rewiring Algebraic Identity**: given `M = P_L * M̃ * P_R`, pushing `P_L` into
`C_L` via `reindexCircuit πL⁻¹` and `P_R` into `C_R` via `reindexCircuit πR` preserves the exact
full circuit operator up to outer permutations `P_L` and `P_R`. -/
theorem rewire_identity {N : ℕ} (C_L C_R : Circuit N)
    (M M' : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (πL πR : Equiv.Perm (Fin N))
    (hdec : M = (permOp πL : Matrix _ _ ℂ) * M' * (permOp πR : Matrix _ _ ℂ)) :
    (C_L.matrix : Matrix _ _ ℂ) * M * (C_R.matrix : Matrix _ _ ℂ) =
      (permOp πL : Matrix _ _ ℂ) * ((reindexCircuit πL⁻¹ C_L).matrix : Matrix _ _ ℂ) * M' *
        ((reindexCircuit πR C_R).matrix : Matrix _ _ ℂ) * (permOp πR : Matrix _ _ ℂ) := by
  have hL : C_L.matrix.1 * (permOp πL).1 =
      (permOp πL).1 * (reindexCircuit πL⁻¹ C_L).matrix.1 := by
    have h := congrArg Subtype.val (matrix_reindexCircuit πL⁻¹ C_L)
    change (reindexCircuit πL⁻¹ C_L).matrix.1 =
      (permOp πL⁻¹).1 * C_L.matrix.1 * ((permOp πL⁻¹)⁻¹).1 at h
    rw [h, ← permOp_inv, inv_inv]
    have hmul : (permOp πL).1 * (permOp πL⁻¹).1 = 1 := by
      rw [permOp_matrix_mul, mul_inv_cancel, permOp_matrix_one]
    calc
      C_L.matrix.1 * (permOp πL).1
        = 1 * (C_L.matrix.1 * (permOp πL).1) := by rw [Matrix.one_mul]
      _ = ((permOp πL).1 * (permOp πL⁻¹).1) * (C_L.matrix.1 * (permOp πL).1) := by rw [hmul]
      _ = _ := by simp [Matrix.mul_assoc]
  have hR : (permOp πR).1 * C_R.matrix.1 =
      (reindexCircuit πR C_R).matrix.1 * (permOp πR).1 := by
    have h := congrArg Subtype.val (matrix_reindexCircuit πR C_R)
    change (reindexCircuit πR C_R).matrix.1 =
      (permOp πR).1 * C_R.matrix.1 * ((permOp πR)⁻¹).1 at h
    rw [h]
    have hmul : ((permOp πR)⁻¹).1 * (permOp πR).1 = 1 := by
      rw [← permOp_inv, permOp_matrix_mul, inv_mul_cancel, permOp_matrix_one]
    calc
      (permOp πR).1 * C_R.matrix.1
        = ((permOp πR).1 * C_R.matrix.1) * 1 := by rw [Matrix.mul_one]
      _ = ((permOp πR).1 * C_R.matrix.1) * (((permOp πR)⁻¹).1 * (permOp πR).1) := by rw [hmul]
      _ = _ := by simp [Matrix.mul_assoc]
  calc
    C_L.matrix.1 * M * C_R.matrix.1
      = (C_L.matrix.1 * (permOp πL).1) * M' * ((permOp πR).1 * C_R.matrix.1) := by
            rw [hdec]; simp [Matrix.mul_assoc]
    _ = ((permOp πL).1 * (reindexCircuit πL⁻¹ C_L).matrix.1) * M' *
          ((reindexCircuit πR C_R).matrix.1 * (permOp πR).1) := by
            rw [hL, hR]
    _ = _ := by simp [Matrix.mul_assoc]

/-- Rewiring combined with linear re-transpilation (Section 2.2.3 steps 1–3, Algorithm 1
lines 149–152) preserves the exact full circuit operator. -/
theorem rewire_transpile_identity {N : ℕ} (C_L C_R : Circuit N)
    (M M' : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (πL πR : Equiv.Perm (Fin N))
    (hdec : M = (permOp πL : Matrix _ _ ℂ) * M' * (permOp πR : Matrix _ _ ℂ)) :
    (C_L.matrix : Matrix _ _ ℂ) * M * (C_R.matrix : Matrix _ _ ℂ) =
      (permOp πL : Matrix _ _ ℂ) *
        ((transpileLinear (reindexCircuit πL⁻¹ C_L)).matrix : Matrix _ _ ℂ) * M' *
        ((transpileLinear (reindexCircuit πR C_R)).matrix : Matrix _ _ ℂ) *
        (permOp πR : Matrix _ _ ℂ) := by
  rw [matrix_transpileLinear, matrix_transpileLinear]
  exact rewire_identity C_L C_R M M' πL πR hdec

/-- Acting on the all-zero state `|0⟩^{⊗ N}`, the right extracted permutation `P_R` drops out
identically (`P_R |0⟩^{⊗ N} = |0⟩^{⊗ N}`), while the left permutation `P_L` acts solely on the
final output statevector. -/
theorem rewire_apply_allZeroKet {N : ℕ} (C_L C_R : Circuit N)
    (M M' : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (πL πR : Equiv.Perm (Fin N))
    (hdec : M = (permOp πL : Matrix _ _ ℂ) * M' * (permOp πR : Matrix _ _ ℂ)) :
    ((C_L.matrix : Matrix _ _ ℂ) * M * (C_R.matrix : Matrix _ _ ℂ)) *ᵥ (allZeroKet N).ofLp =
      (permOp πL : Matrix _ _ ℂ) *ᵥ
        ((((reindexCircuit πL⁻¹ C_L).matrix : Matrix _ _ ℂ) * M' *
          ((reindexCircuit πR C_R).matrix : Matrix _ _ ℂ)) *ᵥ (allZeroKet N).ofLp) := by
  rw [rewire_identity C_L C_R M M' πL πR hdec, ← Matrix.mulVec_mulVec, permOp_mulVec_allZero]
  simp [Matrix.mul_assoc, Matrix.mulVec_mulVec]

end Papers.arxiv_2604_21908
