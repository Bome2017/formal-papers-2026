module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Aurora Hiveley and Doron Zeilberger,
"The Combinatorics of Multi-Lane Merging", arXiv:2607.26334 (v1),
https://arxiv.org/abs/2607.26334.
Original paper copyright (c) 2026 Aurora Hiveley and Doron Zeilberger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors is implied.
See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2607_26334.ClosedForm

/-!
# Explicit Two-Lane Parity Bijection and Recursive Multi-Lane Bijection

This module formalizes Section 5 (`\label{sec:map}`, `main.tex:510-567`) and the recursive
multi-lane bijection construction (`main.tex:457-458, 565-566`) of Aurora Hiveley and Doron
Zeilberger, *"The Combinatorics of Multi-Lane Merging"*, `arXiv:2607.26334v1`.

1. **Two-lane parity bijection (`twoLaneEquiv`)**: Following Bardenova, Clair, Tiefenbruck, and
   Zeilberger (`\cite{bard}`, Section 3), for any 2-lane arrival sequence `A : Fin n → Fin 2` we
   define the bounce-parity vector `parityVec A` (`parityVec A 0 = 0`, flipping modulo 2 after each
   car bounce) and `twoLanePhi A t = A t + parityVec A t`. We prove that `twoLanePhi` is a
   computable involution-style bijection (`twoLaneEquiv`) preserving the intermediate Young diagram
   at every step and hence preserving both the resolved standard Young tableau and end state. We
   verify Example 5 (`A = 12221222`, `P = 11122221`, `C = 12212112`, Figure 4).
2. **General `k`-lane recursive bijection (`tableauFiberEquiv`, `multiLaneEquiv`)**: By matching
   valid corner preferences `validFinalPrefs` and valid final candidates `validFinalCandidates` of
   equal size `β(c)` via canonical order-preserving bijections at each corner deletion step, we
   inductively construct an explicit fiber bijection `arrivalFiber k T ≃ votingFiber k T` and
   assemble a global tableau- and end-state-preserving equivalence `ArrivalSeq n k ≃ VotingSeq n k`.

## Main declarations

- `Papers.arxiv_2607_26334.parityAt`, `Papers.arxiv_2607_26334.parityVec`: cumulative bounce
  parity in `Fin 2` for 2-lane arrival sequences.
- `Papers.arxiv_2607_26334.twoLanePhi`, `Papers.arxiv_2607_26334.twoLanePhiInv`,
  `Papers.arxiv_2607_26334.twoLaneEquiv`: explicit computable 2-lane bijection and its inverse.
- `Papers.arxiv_2607_26334.votingTableau_twoLanePhi`,
  `Papers.arxiv_2607_26334.votingEndState_twoLanePhi`: tableau and end-state preservation of
  `twoLanePhi`.
- `Papers.arxiv_2607_26334.example5ArrivalSeq`,
  `Papers.arxiv_2607_26334.example5_bounces_parity_and_image`: Example 5 and
  Figure 4 verification on `12221222`.
- `Papers.arxiv_2607_26334.tableauFiberEquiv`, `Papers.arxiv_2607_26334.multiLaneEquiv`,
  `Papers.arxiv_2607_26334.votingTableau_multiLaneEquiv`,
  `Papers.arxiv_2607_26334.votingEndState_multiLaneEquiv`: general-`k` recursive tableau- and
  end-state-preserving bijection between `ArrivalSeq n k` and `VotingSeq n k`.

## Source correspondence

Source file: `main.tex` (`arXiv:2607.26334v1`)

- Definition of `φ` and parity vector `P` (`main.tex:513-526`):
  `Papers.arxiv_2607_26334.parityAt`, `Papers.arxiv_2607_26334.parityVec`,
  `Papers.arxiv_2607_26334.twoLanePhi`, `Papers.arxiv_2607_26334.twoLaneEquiv`,
  `Papers.arxiv_2607_26334.votingTableau_twoLanePhi`.
- Figure 4 & Example 5 (`\label{ex:bij}`, `main.tex:530-563`):
  `Papers.arxiv_2607_26334.example5ArrivalSeq`,
  `Papers.arxiv_2607_26334.example5_bounces_parity_and_image`.
- Recursive general-`k` bijection (`main.tex:457-458, 565-566`):
  `Papers.arxiv_2607_26334.tableauFiberEquiv`, `Papers.arxiv_2607_26334.multiLaneEquiv`,
  `Papers.arxiv_2607_26334.votingTableau_multiLaneEquiv`,
  `Papers.arxiv_2607_26334.votingEndState_multiLaneEquiv`.
-/

@[expose] public section

namespace Papers.arxiv_2607_26334

open YoungDiagram TauCeti

/-! ### Arithmetic Helpers on `Fin 2` -/

private theorem fin2_add_cancel_right (a b : Fin 2) : a + b + b = a := by
  fin_cases a
  · fin_cases b
    · decide
    · decide
  · fin_cases b
    · decide
    · decide

private theorem fin2_add_one_ne_self (p : Fin 2) : p + 1 ≠ p := by
  fin_cases p
  · decide
  · decide

private theorem fin2_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem fin2_zero_add (a : Fin 2) : 0 + a = a := by
  fin_cases a
  · decide
  · decide

private theorem fin2_one_add (a : Fin 2) : 1 + a = a + 1 := by
  fin_cases a
  · decide
  · decide

/-! ### Explicit Two-Lane Parity Bijection (`main.tex:513-526`) -/

/-- Cumulative bounce parity `parityAt A s : Fin 2` after resolving the first `s` cars of a 2-lane
arrival sequence `A : Fin n → Fin 2` (`0` corresponds to 1-indexed `1`, flipping by `+ 1` whenever a
car bounces). -/
def parityAt {n : ℕ} (A : Fin n → Fin 2) (s : Fin (n + 1)) : Fin 2 :=
  Fin.induction 0 (fun t p ↦ if IsBounce A t then p + 1 else p) s

@[simp]
theorem parityAt_zero {n : ℕ} (A : Fin n → Fin 2) :
    parityAt A 0 = 0 :=
  rfl

@[simp]
theorem parityAt_succ {n : ℕ} (A : Fin n → Fin 2) (t : Fin n) :
    parityAt A t.succ =
      if IsBounce A t then parityAt A t.castSucc + 1 else parityAt A t.castSucc := by
  simp only [parityAt, Fin.induction_succ]

/-- The **parity vector** `P : Fin n → Fin 2` of a 2-lane arrival sequence `A` (`main.tex:516-521`),
recording the cumulative bounce parity prior to each car `t`. -/
def parityVec {n : ℕ} (A : Fin n → Fin 2) (t : Fin n) : Fin 2 :=
  parityAt A t.castSucc

@[simp]
theorem parityVec_zero {n : ℕ} (A : Fin (n + 1) → Fin 2) :
    parityVec A 0 = 0 :=
  rfl

theorem parityVec_succ {n : ℕ} (A : Fin (n + 1) → Fin 2) (t : Fin n) :
    parityVec A t.succ =
      if IsBounce A t.castSucc then parityVec A t.castSucc + 1 else parityVec A t.castSucc := by
  rw [parityVec, ← Fin.succ_castSucc, parityAt_succ]
  rfl

/-- **Two-lane parity map `φ` (`main.tex:514-525`)**: maps a 2-lane arrival sequence `A` to the
2-candidate voting sequence `C t = A t + parityVec A t` in `Fin 2`. -/
def twoLanePhi {n : ℕ} (A : Fin n → Fin 2) (t : Fin n) : Fin 2 :=
  A t + parityVec A t

@[simp]
theorem twoLanePhi_apply {n : ℕ} (A : Fin n → Fin 2) (t : Fin n) :
    twoLanePhi A t = A t + parityAt A t.castSucc :=
  rfl

/-- Bounce characterization for 2-lane arrival sequences: car `t` bounces iff `A t = 1` and the two
lanes have equal length prior to car `t`. -/
theorem isBounce_two_iff {n : ℕ} (A : Fin n → Fin 2) (t : Fin n) :
    IsBounce A t ↔
      A t = 1 ∧ arrivalLengthsAt A t.castSucc 0 = arrivalLengthsAt A t.castSucc 1 := by
  rw [isBounce_iff_exists_tie]
  rcases fin2_eq_zero_or_one (A t) with h0 | h1
  · rw [h0]
    refine ⟨fun ⟨hlt, _⟩ ↦ absurd hlt (Nat.not_lt_zero 0), fun ⟨h01, _⟩ ↦ absurd h01 (by decide)⟩
  · rw [h1]
    constructor
    · rintro ⟨_, l, hl, htie⟩
      have hl0 : l = 0 := by
        rcases fin2_eq_zero_or_one l with rfl | rfl
        · rfl
        · exact absurd hl (lt_irrefl _)
      exact ⟨rfl, hl0 ▸ htie⟩
    · rintro ⟨_, htie⟩
      exact ⟨by decide, 0, by decide, htie⟩

/-- **Fundamental Step Invariant of `twoLanePhi`**: after `s` steps, candidate `parityAt A s` holds
`arrivalLengthsAt A s 0` votes (the right-lane occupancy) and the opposite candidate
`parityAt A s + 1` holds `arrivalLengthsAt A s 1` votes (the left-lane occupancy). -/
theorem voteCountsAt_twoLanePhi {n : ℕ} (A : Fin n → Fin 2) (s : Fin (n + 1)) :
    voteCountsAt (twoLanePhi A) s (parityAt A s) = arrivalLengthsAt A s 0 ∧
      voteCountsAt (twoLanePhi A) s (parityAt A s + 1) = arrivalLengthsAt A s 1 := by
  induction s using Fin.induction with
  | zero =>
    simp only [voteCountsAt_zero, arrivalLengthsAt_zero, and_self]
  | succ t ih =>
    obtain ⟨ih0, ih1⟩ := ih
    rw [voteCountsAt_succ, arrivalLengthsAt_succ, parityAt_succ]
    set p := parityAt A t.castSucc
    have hne : p + 1 ≠ p := fin2_add_one_ne_self p
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    by_cases hb : IsBounce A t
    · rw [ite_eq_left hb]
      obtain ⟨hAt1, htie⟩ := (isBounce_two_iff A t).mp hb
      have hchosen : arrivalStep (arrivalLengthsAt A t.castSucc) (A t) = 0 := by
        have hlt : arrivalStep (arrivalLengthsAt A t.castSucc) (A t) < A t := hb
        rcases fin2_eq_zero_or_one (arrivalStep (arrivalLengthsAt A t.castSucc) (A t)) with h0 | h1
        · exact h0
        · rw [h1, hAt1] at hlt
          exact absurd hlt (lt_irrefl _)
      have hCt : twoLanePhi A t = p + 1 := by
        rw [twoLanePhi_apply, hAt1]
        exact fin2_one_add p
      rw [hCt, fin2_add_cancel_right p 1]
      simp only [voteNextCounts_apply, arrivalNextLengths_apply, hchosen, ↓reduceIte,
        ite_eq_right hne.symm, ite_eq_right h10, ih1, ih0, htie, and_self]
    · rw [ite_eq_right hb]
      have hchosen : arrivalStep (arrivalLengthsAt A t.castSucc) (A t) = A t := by
        apply le_antisymm (arrivalStep_le _ _)
        by_contra hgt
        exact hb (lt_of_not_ge hgt)
      rcases fin2_eq_zero_or_one (A t) with hAt0 | hAt1
      · have hCt : twoLanePhi A t = p := by
          rw [twoLanePhi_apply, hAt0]
          exact fin2_zero_add p
        simp only [voteNextCounts_apply, arrivalNextLengths_apply]
        rw [hCt, hchosen, hAt0]
        simp only [↓reduceIte, ite_eq_right hne, ite_eq_right h10, ih0, ih1, and_self]
      · have hCt : twoLanePhi A t = p + 1 := by
          rw [twoLanePhi_apply, hAt1]
          exact fin2_one_add p
        simp only [voteNextCounts_apply, arrivalNextLengths_apply]
        rw [hCt, hchosen, hAt1]
        simp only [↓reduceIte, ite_eq_right hne.symm, ite_eq_right h01, ih0, ih1, and_self]

/-- At every step `s`, the popularity-sorted voting state of `twoLanePhi A` equals the lane-length
state of `A`. -/
theorem votingStateAt_twoLanePhi {n : ℕ} (A : Fin n → Fin 2) (s : Fin (n + 1)) :
    votingStateAt (twoLanePhi A) s = arrivalLengthsAt A s := by
  change sortCountsDesc (voteCountsAt (twoLanePhi A) s) = arrivalLengthsAt A s
  rw [sortCountsDesc_eq_iff (arrivalLengthsAt_antitone A s)]
  obtain ⟨h0, h1⟩ := voteCountsAt_twoLanePhi A s
  have hofFn : ∀ f : Fin 2 → ℕ, (List.ofFn f : Multiset ℕ) = f 0 ::ₘ {f 1} := fun _ ↦ rfl
  rw [hofFn, hofFn]
  rcases fin2_eq_zero_or_one (parityAt A s) with hp0 | hp1
  · have hp0' : parityAt A s + 1 = 1 := by
      rw [hp0]
      decide
    rw [hp0] at h0
    rw [hp0'] at h1
    rw [h0, h1]
  · have hp1' : parityAt A s + 1 = 0 := by
      rw [hp1]
      decide
    rw [hp1] at h0
    rw [hp1'] at h1
    rw [h0, h1]
    exact Multiset.pair_comm _ _

/-- At every step `s`, `twoLanePhi A` and `A` have the exact same prefix Young diagram. -/
@[simp]
theorem votingDiagramAt_twoLanePhi {n : ℕ} (A : Fin n → Fin 2) (s : Fin (n + 1)) :
    votingDiagramAt (twoLanePhi A) s = arrivalDiagramAt A s := by
  ext c
  change c ∈ diagramCells (votingStateAt (twoLanePhi A) s) ↔
    c ∈ diagramCells (arrivalLengthsAt A s)
  rw [votingStateAt_twoLanePhi]

/-- `twoLanePhi` preserves end states: `votingEndState (twoLanePhi A) = arrivalEndState A`. -/
@[simp]
theorem votingEndState_twoLanePhi {n : ℕ} (A : Fin n → Fin 2) :
    votingEndState (twoLanePhi A) = arrivalEndState A :=
  votingStateAt_twoLanePhi A (Fin.last n)

/-- `twoLanePhi` preserves final Young diagrams. -/
@[simp]
theorem votingDiagram_twoLanePhi {n : ℕ} (A : Fin n → Fin 2) :
    votingDiagram (twoLanePhi A) = arrivalDiagram A :=
  votingDiagramAt_twoLanePhi A (Fin.last n)

/-- **Tableau Preservation of `twoLanePhi` (`main.tex:528, 558`)**: `twoLanePhi A` resolves as a
majority voting sequence to the exact same standard Young tableau to which `A` resolves as a 2-lane
arrival sequence. -/
theorem votingTableau_twoLanePhi {n : ℕ} (A : Fin n → Fin 2) :
    (⟨votingDiagram (twoLanePhi A), votingTableau (twoLanePhi A)⟩ : Sigma StandardYoungTableau) =
      ⟨arrivalDiagram A, arrivalTableau A⟩ := by
  rw [sigma_standardYoungTableau_eq_iff]
  refine ⟨congrArg YoungDiagram.card (votingDiagram_twoLanePhi A), fun s ↦ ?_⟩
  rw [subdiagramAt_votingTableau, subdiagramAt_arrivalTableau, Fin.cast_cast,
    votingDiagramAt_twoLanePhi]

/-- Computable inverse parity reconstruction from a 2-candidate voting sequence
`C : Fin n → Fin 2`. -/
def invParityAt {n : ℕ} (C : Fin n → Fin 2) (s : Fin (n + 1)) : Fin 2 :=
  Fin.induction 0
    (fun t p ↦
      if C t + p = 1 ∧ voteCountsAt C t.castSucc 0 = voteCountsAt C t.castSucc 1 then p + 1 else p)
    s

/-- Explicit computable inverse `φ⁻¹ : (Fin n → Fin 2) → (Fin n → Fin 2)` of `twoLanePhi`. -/
def twoLanePhiInv {n : ℕ} (C : Fin n → Fin 2) (t : Fin n) : Fin 2 :=
  C t + invParityAt C t.castSucc

private theorem invParityAt_twoLanePhi {n : ℕ} (A : Fin n → Fin 2) (s : Fin (n + 1)) :
    invParityAt (twoLanePhi A) s = parityAt A s := by
  induction s using Fin.induction with
  | zero =>
    rfl
  | succ t ih =>
    simp only [invParityAt, Fin.induction_succ] at ih ⊢
    rw [ih, parityAt_succ, twoLanePhi_apply, fin2_add_cancel_right]
    obtain ⟨h0, h1⟩ := voteCountsAt_twoLanePhi A t.castSucc
    have htie_iff :
        voteCountsAt (twoLanePhi A) t.castSucc 0 = voteCountsAt (twoLanePhi A) t.castSucc 1 ↔
          arrivalLengthsAt A t.castSucc 0 = arrivalLengthsAt A t.castSucc 1 := by
      rcases fin2_eq_zero_or_one (parityAt A t.castSucc) with hp0 | hp1
      · have hp0' : parityAt A t.castSucc + 1 = 1 := by
          rw [hp0]
          decide
        rw [hp0] at h0
        rw [hp0'] at h1
        rw [h0, h1]
      · have hp1' : parityAt A t.castSucc + 1 = 0 := by
          rw [hp1]
          decide
        rw [hp1] at h0
        rw [hp1'] at h1
        rw [h0, h1, eq_comm]
    have hcond :
        (A t = 1 ∧
            voteCountsAt (twoLanePhi A) t.castSucc 0 =
              voteCountsAt (twoLanePhi A) t.castSucc 1) ↔
          IsBounce A t := by
      rw [htie_iff, isBounce_two_iff]
    by_cases hb : IsBounce A t
    · rw [ite_eq_left (hcond.mpr hb), ite_eq_left hb]
    · have hnot :
          ¬ (A t = 1 ∧
              voteCountsAt (twoLanePhi A) t.castSucc 0 =
                voteCountsAt (twoLanePhi A) t.castSucc 1) :=
        fun hc ↦ hb (hcond.mp hc)
      rw [ite_eq_right hnot, ite_eq_right hb]

/-- `twoLanePhiInv` is a left inverse to `twoLanePhi`. -/
@[simp]
theorem twoLanePhiInv_twoLanePhi {n : ℕ} (A : Fin n → Fin 2) :
    twoLanePhiInv (twoLanePhi A) = A := by
  ext t
  rw [twoLanePhiInv, invParityAt_twoLanePhi, twoLanePhi_apply, fin2_add_cancel_right]

/-- `twoLanePhiInv` is a right inverse to `twoLanePhi`. -/
@[simp]
theorem twoLanePhi_twoLanePhiInv {n : ℕ} (C : Fin n → Fin 2) :
    twoLanePhi (twoLanePhiInv C) = C := by
  have hinj : Function.Injective (twoLanePhi (n := n)) :=
    Function.LeftInverse.injective twoLanePhiInv_twoLanePhi
  have hsurj : Function.Surjective (twoLanePhi (n := n)) :=
    (Finite.injective_iff_bijective.mp hinj).2
  obtain ⟨A, rfl⟩ := hsurj C
  rw [twoLanePhiInv_twoLanePhi]

/-- **Two-Lane Parity Equivalence (`main.tex:513-526`)**: explicit computable bijection
`φ : TwoLaneArrivalSeq n ≃ VotingSeq n 2`. -/
def twoLaneEquiv (n : ℕ) : TwoLaneArrivalSeq n ≃ VotingSeq n 2 where
  toFun := twoLanePhi
  invFun := twoLanePhiInv
  left_inv := twoLanePhiInv_twoLanePhi
  right_inv := twoLanePhi_twoLanePhiInv

@[simp]
theorem twoLaneEquiv_apply {n : ℕ} (A : TwoLaneArrivalSeq n) :
    twoLaneEquiv n A = twoLanePhi A :=
  rfl

@[simp]
theorem twoLaneEquiv_symm_apply {n : ℕ} (C : VotingSeq n 2) :
    (twoLaneEquiv n).symm C = twoLanePhiInv C :=
  rfl

/-! ### Example 5 and Figure 4 (`\label{fig:bijsyt}`, `main.tex:530-563`) -/

/-- The 8-car 2-lane arrival sequence `A = 12221222` from Example 5, represented
in 0-indexed coordinates as `![0, 1, 1, 1, 0, 1, 1, 1]`. -/
def example5ArrivalSeq : TwoLaneArrivalSeq 8 :=
  ![0, 1, 1, 1, 0, 1, 1, 1]

/-- Fast computable evaluation of `parityAt` via `arrivalLengthsList` and
`arrivalChosenLane_eq_list`. -/
private def parityListAux {n : ℕ} (A : Fin n → Fin 2) : ℕ → Fin 2
  | 0 => 0
  | m + 1 =>
    if h : m < n then
      let t : Fin n := ⟨m, h⟩
      let chosen :=
        arrivalStep (fun l : Fin 2 ↦ (arrivalLengthsList A m).getD l.val 0) (A t)
      if chosen < A t then parityListAux A m + 1 else parityListAux A m
    else parityListAux A m

private theorem parityAt_eq_parityListAux {n : ℕ} (A : Fin n → Fin 2) (s : Fin (n + 1)) :
    parityAt A s = parityListAux A s.val := by
  induction s using Fin.induction with
  | zero =>
    rfl
  | succ t ih =>
    rw [parityAt_succ, Fin.val_succ, parityListAux, dite_eq_left t.isLt]
    rw [Fin.val_castSucc] at ih
    rw [ih]
    have hb :
        IsBounce A t ↔
          arrivalStep (fun l : Fin 2 ↦ (arrivalLengthsList A t.val).getD l.val 0) (A t) < A t := by
      rw [isBounce_iff, arrivalChosenLane_eq_list]
    by_cases h : IsBounce A t
    · rw [ite_eq_left h, ite_eq_left (hb.mp h)]
    · rw [ite_eq_right h, ite_eq_right (fun hc ↦ h (hb.mpr hc))]

/-- Complete verification of Example 5 and Figure 4 (`\label{fig:bijsyt}`,
`main.tex:530-563`) on `A = 12221222`:
1. Bounces occur precisely at cars 3 and 7 (0-indexed `[2, 6]`);
2. The parity vector is `P = 11122221` (`![0, 0, 0, 1, 1, 1, 1, 0]`);
3. `φ(A) = 12212112` (`![0, 1, 1, 0, 1, 0, 0, 1]`);
4. Right and left lanes hold cars `[1, 3, 5, 7]` and `[2, 4, 6, 8]` (rows 1 and 2 of Figure 4),
   and both `A` and `φ(A)` resolve to end state `(4, 4)`. -/
theorem example5_bounces_parity_and_image :
    (((List.finRange 8).filter fun t ↦ decide (IsBounce example5ArrivalSeq t)).map
        (fun t ↦ t.val + 1) = [3, 7]) ∧
      parityVec example5ArrivalSeq = ![0, 0, 0, 1, 1, 1, 1, 0] ∧
      twoLanePhi example5ArrivalSeq = ![0, 1, 1, 0, 1, 0, 0, 1] ∧
      (arrivalLaneCars example5ArrivalSeq 0).map (fun c ↦ c.val + 1) = [1, 3, 5, 7] ∧
      (arrivalLaneCars example5ArrivalSeq 1).map (fun c ↦ c.val + 1) = [2, 4, 6, 8] ∧
      votingEndState (twoLanePhi example5ArrivalSeq) = ![4, 4] := by
  have hbounces :
      ((List.finRange 8).filter fun t ↦ decide (IsBounce example5ArrivalSeq t)) =
        (List.finRange 8).filter fun t ↦
          decide
            (arrivalStep
              (fun l : Fin 2 ↦ (arrivalLengthsList example5ArrivalSeq t.val).getD l.val 0)
              (example5ArrivalSeq t) < example5ArrivalSeq t) := by
    refine List.filter_congr fun t _ ↦ decide_eq_decide.mpr ?_
    rw [isBounce_iff, arrivalChosenLane_eq_list]
  have hpar : parityVec example5ArrivalSeq = ![0, 0, 0, 1, 1, 1, 1, 0] := by
    funext t
    rw [parityVec, parityAt_eq_parityListAux]
    fin_cases t
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  have hphi : twoLanePhi example5ArrivalSeq = ![0, 1, 1, 0, 1, 0, 0, 1] := by
    funext t
    change example5ArrivalSeq t + parityVec example5ArrivalSeq t = _
    rw [hpar]
    fin_cases t
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
  have hlane0 :
      arrivalLaneCars example5ArrivalSeq 0 =
        (List.finRange 8).filter fun t ↦
          decide
            (arrivalStep
              (fun l : Fin 2 ↦ (arrivalLengthsList example5ArrivalSeq t.val).getD l.val 0)
              (example5ArrivalSeq t) = 0) := by
    refine List.filter_congr fun t _ ↦ ?_
    rw [arrivalChosenLane_eq_list]
  have hlane1 :
      arrivalLaneCars example5ArrivalSeq 1 =
        (List.finRange 8).filter fun t ↦
          decide
            (arrivalStep
              (fun l : Fin 2 ↦ (arrivalLengthsList example5ArrivalSeq t.val).getD l.val 0)
              (example5ArrivalSeq t) = 1) := by
    refine List.filter_congr fun t _ ↦ ?_
    rw [arrivalChosenLane_eq_list]
  have hend : votingEndState (twoLanePhi example5ArrivalSeq) = ![4, 4] := by
    rw [votingEndState_twoLanePhi]
    ext j
    rw [arrivalEndState_apply_eq_list]
    fin_cases j
    · decide
    · decide
  refine ⟨?_, hpar, hphi, ?_, ?_, hend⟩
  · rw [hbounces]
    decide
  · rw [hlane0]
    decide
  · rw [hlane1]
    decide

/-! ### Recursive General-`k` Tableau-Preserving Bijection (`main.tex:457-458, 565-566`) -/

/-- Canonical order-preserving bijection at corner `c = T.maxCell hμ` matching the `β(c)` valid
final-car lane preferences with the `β(c)` valid final-voter candidates (`main.tex:457-458`). -/
def cornerChoiceEquiv {k : ℕ} {μ : YoungDiagram} (hμ : 0 < μ.card) (T : StandardYoungTableau μ)
    (V' :
      { V' : Fin (μ.erase (T.maxCell hμ)).card → Fin k //
          VotingResolvesTo V' (T.restrict (T.isCorner_maxCell hμ) (T.apply_maxCell hμ)) }) :
    { p : Fin k // p ∈ validFinalPrefs k μ (T.maxCell hμ) } ≃
      { v : Fin k // v ∈ validFinalCandidates V'.1 (T.maxCell hμ) } :=
  (((validFinalPrefs k μ (T.maxCell hμ)).orderIsoOfFin rfl).symm.trans
    ((validFinalCandidates V'.1 (T.maxCell hμ)).orderIsoOfFin
      (card_validFinalCandidates_eq_validFinalPrefs hμ T V'.2))).toEquiv

/-- **Recursive Tableau-Fiber Bijection (`main.tex:457-458, 565-566`)**: inductively peels corners
from `T` to construct an explicit bijection between `k`-lane arrival sequences resolving to `T` and
`k`-candidate majority voting sequences resolving to `T`. -/
noncomputable def tableauFiberEquiv (k : ℕ) :
    ∀ (m : ℕ) {μ : YoungDiagram} (T : StandardYoungTableau μ),
      μ.card = m →
        { A : Fin μ.card → Fin k // ArrivalResolvesTo A T } ≃
          { V : Fin μ.card → Fin k // VotingResolvesTo V T }
  | 0, μ, T, hm =>
    have hbot : μ = ⊥ := by
      have hempty : μ.cells = ∅ := Finset.card_eq_zero.mp hm
      ext c
      rw [hempty, YoungDiagram.cells_bot]
    have harr_all : ∀ A : Fin μ.card → Fin k, ArrivalResolvesTo A T := by
      intro A
      rw [arrivalResolvesTo_iff_subdiagramAt]
      refine ⟨rfl, fun s ↦ ?_⟩
      have hs0 : s = 0 := Fin.ext (by
        have hs_lt := s.isLt
        omega)
      subst hs0
      simp only [Fin.cast_zero, arrivalDiagramAt_zero, StandardYoungTableau.subdiagramAt_zero]
    have hvot_all : ∀ V : Fin μ.card → Fin k, VotingResolvesTo V T := by
      intro V
      rw [votingResolvesTo_iff_subdiagramAt]
      refine ⟨rfl, fun s ↦ ?_⟩
      have hs0 : s = 0 := Fin.ext (by
        have hs_lt := s.isLt
        omega)
      subst hs0
      simp only [Fin.cast_zero, votingDiagramAt_zero, StandardYoungTableau.subdiagramAt_zero]
    { toFun := fun _ ↦ ⟨fun i ↦ Fin.elim0 (i.cast hm), hvot_all _⟩
      invFun := fun _ ↦ ⟨fun i ↦ Fin.elim0 (i.cast hm), harr_all _⟩
      left_inv := fun A ↦ Subtype.ext (funext fun i ↦ Fin.elim0 (i.cast hm))
      right_inv := fun V ↦ Subtype.ext (funext fun i ↦ Fin.elim0 (i.cast hm)) }
  | m + 1, μ, T, hm =>
    have hμ : 0 < μ.card := by omega
    let hc := T.isCorner_maxCell hμ
    let T' := T.restrict hc (T.apply_maxCell hμ)
    have hcard' : (μ.erase (T.maxCell hμ)).card = m := by
      have hce := hc.card_erase
      omega
    let ihEquiv := tableauFiberEquiv k m T' hcard'
    (arrivalFiberCornerEquiv k hμ T).trans
      (((Equiv.prodCongr ihEquiv (Equiv.refl _)).trans (Equiv.sigmaEquivProd _ _).symm).trans
        ((Equiv.sigmaCongrRight fun V' ↦ cornerChoiceEquiv hμ T V').trans
          (votingFiberCornerEquiv k hμ T).symm))

/-- Transport of `ArrivalResolvesTo` along `Fin.cast`. -/
theorem arrivalResolvesTo_comp_cast {n m k : ℕ} (A : Fin n → Fin k) (hm : m = n)
    {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    ArrivalResolvesTo (A ∘ Fin.cast hm) T ↔ ArrivalResolvesTo A T := by
  subst hm
  rfl

/-- Transport of `VotingResolvesTo` along `Fin.cast`. -/
theorem votingResolvesTo_comp_cast {n m k : ℕ} (V : Fin n → Fin k) (hm : m = n)
    {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    VotingResolvesTo (V ∘ Fin.cast hm) T ↔ VotingResolvesTo V T := by
  subst hm
  rfl

/-- Auxiliary forward transport along a resolved tableau identity. -/
noncomputable def multiLaneFwdAux {n k : ℕ} (A : Fin n → Fin k)
    (p : Sigma StandardYoungTableau)
    (hp : (⟨arrivalDiagram A, arrivalTableau A⟩ : Sigma StandardYoungTableau) = p) :
    Fin n → Fin k :=
  have hcard : p.1.card = n :=
    (congrArg (fun q : Sigma StandardYoungTableau ↦ q.1.card) hp).symm.trans
      (card_arrivalDiagram A)
  have hres : ArrivalResolvesTo (A ∘ Fin.cast hcard) p.2 :=
    (arrivalResolvesTo_comp_cast A hcard p.2).mpr hp
  (tableauFiberEquiv k p.1.card p.2 rfl ⟨A ∘ Fin.cast hcard, hres⟩).1 ∘ Fin.cast hcard.symm

/-- Auxiliary inverse transport along a resolved tableau identity. -/
noncomputable def multiLaneInvAux {n k : ℕ} (V : Fin n → Fin k)
    (p : Sigma StandardYoungTableau)
    (hp : (⟨votingDiagram V, votingTableau V⟩ : Sigma StandardYoungTableau) = p) :
    Fin n → Fin k :=
  have hcard : p.1.card = n :=
    (congrArg (fun q : Sigma StandardYoungTableau ↦ q.1.card) hp).symm.trans
      (card_votingDiagram V)
  have hres : VotingResolvesTo (V ∘ Fin.cast hcard) p.2 :=
    (votingResolvesTo_comp_cast V hcard p.2).mpr hp
  ((tableauFiberEquiv k p.1.card p.2 rfl).symm ⟨V ∘ Fin.cast hcard, hres⟩).1 ∘ Fin.cast hcard.symm

private theorem multiLaneFwdAux_eq {n k : ℕ} (A : Fin n → Fin k)
    (p : Sigma StandardYoungTableau)
    (hp : (⟨arrivalDiagram A, arrivalTableau A⟩ : Sigma StandardYoungTableau) = p) :
    multiLaneFwdAux A ⟨arrivalDiagram A, arrivalTableau A⟩ rfl = multiLaneFwdAux A p hp := by
  cases hp
  rfl

private theorem multiLaneInvAux_eq {n k : ℕ} (V : Fin n → Fin k)
    (p : Sigma StandardYoungTableau)
    (hp : (⟨votingDiagram V, votingTableau V⟩ : Sigma StandardYoungTableau) = p) :
    multiLaneInvAux V ⟨votingDiagram V, votingTableau V⟩ rfl = multiLaneInvAux V p hp := by
  cases hp
  rfl

/-- **General Multi-Lane Tableau-Preserving Bijection (`main.tex:565-566`)**: explicit recursive
bijection between `k`-lane arrival sequences of length `n` and `k`-candidate majority voting
sequences of length `n` preserving the resolved standard Young tableau and end state. -/
noncomputable def multiLaneEquiv (n k : ℕ) : ArrivalSeq n k ≃ VotingSeq n k where
  toFun A := multiLaneFwdAux A ⟨arrivalDiagram A, arrivalTableau A⟩ rfl
  invFun V := multiLaneInvAux V ⟨votingDiagram V, votingTableau V⟩ rfl
  left_inv A := by
    let p : Sigma StandardYoungTableau := ⟨arrivalDiagram A, arrivalTableau A⟩
    have hcard : p.1.card = n := card_arrivalDiagram A
    have hresA : ArrivalResolvesTo (A ∘ Fin.cast hcard) p.2 :=
      (arrivalResolvesTo_comp_cast A hcard p.2).mpr rfl
    set V' := tableauFiberEquiv k p.1.card p.2 rfl ⟨A ∘ Fin.cast hcard, hresA⟩
    let V : Fin n → Fin k := V'.1 ∘ Fin.cast hcard.symm
    have hV_res : (⟨votingDiagram V, votingTableau V⟩ : Sigma StandardYoungTableau) = p :=
      (votingResolvesTo_comp_cast V'.1 hcard.symm p.2).mpr V'.2
    change multiLaneInvAux V ⟨votingDiagram V, votingTableau V⟩ rfl = A
    rw [multiLaneInvAux_eq V p hV_res]
    dsimp only [multiLaneInvAux]
    have hV_cast : (V ∘ Fin.cast hcard) = V'.1 := by
      ext i
      simp only [V, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]
    have hsub_eq :
        (⟨V ∘ Fin.cast hcard, (votingResolvesTo_comp_cast V hcard p.2).mpr hV_res⟩ :
            { W : Fin p.1.card → Fin k // VotingResolvesTo W p.2 }) = V' :=
      Subtype.ext hV_cast
    rw [hsub_eq, Equiv.symm_apply_apply]
    ext i
    simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]
  right_inv V := by
    let p : Sigma StandardYoungTableau := ⟨votingDiagram V, votingTableau V⟩
    have hcard : p.1.card = n := card_votingDiagram V
    have hresV : VotingResolvesTo (V ∘ Fin.cast hcard) p.2 :=
      (votingResolvesTo_comp_cast V hcard p.2).mpr rfl
    set A' := (tableauFiberEquiv k p.1.card p.2 rfl).symm ⟨V ∘ Fin.cast hcard, hresV⟩
    let A : Fin n → Fin k := A'.1 ∘ Fin.cast hcard.symm
    have hA_res : (⟨arrivalDiagram A, arrivalTableau A⟩ : Sigma StandardYoungTableau) = p :=
      (arrivalResolvesTo_comp_cast A'.1 hcard.symm p.2).mpr A'.2
    change multiLaneFwdAux A ⟨arrivalDiagram A, arrivalTableau A⟩ rfl = V
    rw [multiLaneFwdAux_eq A p hA_res]
    dsimp only [multiLaneFwdAux]
    have hA_cast : (A ∘ Fin.cast hcard) = A'.1 := by
      ext i
      simp only [A, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]
    have hsub_eq :
        (⟨A ∘ Fin.cast hcard, (arrivalResolvesTo_comp_cast A hcard p.2).mpr hA_res⟩ :
            { B : Fin p.1.card → Fin k // ArrivalResolvesTo B p.2 }) = A' :=
      Subtype.ext hA_cast
    rw [hsub_eq, Equiv.apply_symm_apply]
    ext i
    simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]

/-- `multiLaneEquiv` preserves the resolved standard Young tableau of every `k`-lane arrival
sequence. -/
theorem votingTableau_multiLaneEquiv (n k : ℕ) (A : ArrivalSeq n k) :
    (⟨votingDiagram (multiLaneEquiv n k A), votingTableau (multiLaneEquiv n k A)⟩ :
        Sigma StandardYoungTableau) =
      ⟨arrivalDiagram A, arrivalTableau A⟩ := by
  let p : Sigma StandardYoungTableau := ⟨arrivalDiagram A, arrivalTableau A⟩
  have hcard : p.1.card = n := card_arrivalDiagram A
  have hresA : ArrivalResolvesTo (A ∘ Fin.cast hcard) p.2 :=
    (arrivalResolvesTo_comp_cast A hcard p.2).mpr rfl
  set V' := tableauFiberEquiv k p.1.card p.2 rfl ⟨A ∘ Fin.cast hcard, hresA⟩
  change VotingResolvesTo (V'.1 ∘ Fin.cast hcard.symm) p.2
  exact (votingResolvesTo_comp_cast V'.1 hcard.symm p.2).mpr V'.2

/-- `multiLaneEquiv` preserves final Young diagrams. -/
@[simp]
theorem votingDiagram_multiLaneEquiv (n k : ℕ) (A : ArrivalSeq n k) :
    votingDiagram (multiLaneEquiv n k A) = arrivalDiagram A :=
  congrArg Sigma.fst (votingTableau_multiLaneEquiv n k A)

/-- `multiLaneEquiv` preserves end states: the popularity-sorted voting end state of
`multiLaneEquiv n k A` equals `arrivalEndState A`. -/
@[simp]
theorem votingEndState_multiLaneEquiv (n k : ℕ) (A : ArrivalSeq n k) :
    votingEndState (multiLaneEquiv n k A) = arrivalEndState A := by
  ext i
  rw [← rowLen_votingDiagram (multiLaneEquiv n k A) i, votingDiagram_multiLaneEquiv,
    rowLen_arrivalDiagram A i]

end Papers.arxiv_2607_26334
