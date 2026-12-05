module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaikumar Radhakrishnan, Chaitanya Reddy, and
   Rakesh Venkat, "Optimal Two－Round Communication Lower Bound for Graph Connectivity via Pointer
   Chasing", lipics-itcs-2026-110, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.110. Original
   paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_itcs_2026_110.Problems

import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Three-Round Protocol Decomposition, Yao Minimax, and Parallel Amplification

This module provides structural tools for 3-round Bob-starting `Protocol`s:
1. Canonical 3-round normal form (`threeRoundDecomp`): any deterministic `Protocol X Y Z` with
   `roundsStartingWith .bob p ≤ 3` splits into Bob's round-1 message `m₁ : Y → Fin (2 ^ d)`,
   Alice's round-2 message `m₂ : X → Fin (2 ^ d) → Fin (2 ^ d)`, and Bob's final output function
   `out : Y → Fin (2 ^ d) → Fin (2 ^ d) → Z`.
2. Round-bounded easy direction of Yao's minimax principle
   (`exists_det_threeRound_distributionalError_le`).
3. Round-preserving parallel plurality amplification (`parallelAmplifyThreeRound`,
   `pubEcomplexityRoundsFrom_three_amplification`), reducing error from any constant `δ ∈ [0, 1/2)`
   to any target `ε₀ > 0` while preserving `roundsStartingWith .bob ≤ 3` and multiplying
   communication by a constant `4 * r` (plus `⌈log₂ |Z|⌉`).
-/

public section

namespace Papers.lipics_itcs_2026_110

open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

section Decomp

variable {X Y Z : Type*}

/-- Number of leaves in Bob's initial contiguous speaking block. -/
def bobLeafCount : Protocol X Y Z → ℕ
  | .bob _ p₀ p₁ => bobLeafCount p₀ + bobLeafCount p₁
  | _ => 1

theorem bobLeafCount_pos (p : Protocol X Y Z) : 0 < bobLeafCount p := by
  induction p with
  | output _ | alice _ _ _ => exact Nat.zero_lt_one
  | bob _ p₀ p₁ ih₀ _ => simp only [bobLeafCount]; omega

theorem bobLeafCount_le_two_pow (p : Protocol X Y Z) : bobLeafCount p ≤ 2 ^ p.depth := by
  induction p with
  | output _ | alice _ _ _ =>
      simp only [bobLeafCount]
      exact Nat.one_le_two_pow
  | bob _ p₀ p₁ ih₀ ih₁ =>
      simp only [bobLeafCount, Protocol.depth_bob]
      have h0 : bobLeafCount p₀ ≤ 2 ^ max p₀.depth p₁.depth :=
        ih₀.trans (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
      have h1 : bobLeafCount p₁ ≤ 2 ^ max p₀.depth p₁.depth :=
        ih₁.trans (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
      calc bobLeafCount p₀ + bobLeafCount p₁
          ≤ 2 ^ max p₀.depth p₁.depth + 2 ^ max p₀.depth p₁.depth := Nat.add_le_add h0 h1
        _ = 2 ^ (max p₀.depth p₁.depth + 1) := by ring

/-- Index of the branch chosen by Bob in his initial contiguous speaking block. -/
def bobStage : (p : Protocol X Y Z) → Y → Fin (bobLeafCount p)
  | .output _, _ => ⟨0, bobLeafCount_pos _⟩
  | .alice _ _ _, _ => ⟨0, bobLeafCount_pos _⟩
  | .bob send p₀ p₁, y =>
      if send y then Fin.natAdd (bobLeafCount p₀) (bobStage p₁ y)
      else Fin.castAdd (bobLeafCount p₁) (bobStage p₀ y)

/-- Sub-protocol remaining after Bob finishes his initial speaking block. -/
def bobResidual : (p : Protocol X Y Z) → Fin (bobLeafCount p) → Protocol X Y Z
  | .output z, _ => .output z
  | .alice send p₀ p₁, _ => .alice send p₀ p₁
  | .bob _ p₀ p₁, m =>
      if h : m.1 < bobLeafCount p₀ then bobResidual p₀ ⟨m.1, h⟩
      else bobResidual p₁ ⟨m.1 - bobLeafCount p₀, by
        have hm := m.isLt
        simp only [bobLeafCount] at hm
        omega⟩

theorem bobResidual_run (p : Protocol X Y Z) (x : X) (y : Y) :
    (bobResidual p (bobStage p y)).run x y = p.run x y := by
  induction p with
  | output _ | alice _ _ _ => rfl
  | bob send p₀ p₁ ih₀ ih₁ =>
      by_cases hsy : send y = true
      · have hst : bobStage (.bob send p₀ p₁) y = Fin.natAdd (bobLeafCount p₀) (bobStage p₁ y) :=
          ite_eq_left hsy
        rw [hst, Protocol.run_bob, hsy, Bool.cond_true]
        dsimp only [bobResidual]
        split_ifs with h
        · exfalso; simp only [Fin.val_natAdd] at h; omega
        · convert ih₁ using 3; ext; simp
      · have hst : bobStage (.bob send p₀ p₁) y = Fin.castAdd (bobLeafCount p₁) (bobStage p₀ y) :=
          ite_eq_right hsy
        have hf : send y = false := Bool.eq_false_iff.mpr hsy
        rw [hst, Protocol.run_bob, hf, Bool.cond_false]
        dsimp only [bobResidual]
        split_ifs with h
        · convert ih₀ using 3; ext; rfl
        · exfalso; have := (bobStage p₀ y).isLt; simp only [Fin.val_castAdd] at h; omega

theorem bobResidual_depth_le (p : Protocol X Y Z) (m : Fin (bobLeafCount p)) :
    (bobResidual p m).depth ≤ p.depth := by
  induction p with
  | output _ | alice _ _ _ => exact le_rfl
  | bob _ p₀ p₁ ih₀ ih₁ =>
      simp only [bobResidual, Protocol.depth_bob]
      split_ifs with h
      · exact (ih₀ _).trans (by omega)
      · exact (ih₁ _).trans (by omega)

theorem bobResidual_rounds_alice_le_two {p : Protocol X Y Z}
    (hr : roundsStartingWith .bob p ≤ 3) (m : Fin (bobLeafCount p)) :
    roundsStartingWith .alice (bobResidual p m) ≤ 2 := by
  induction p with
  | output _ => simp [bobResidual]
  | alice _ _ _ =>
      simp only [roundsStartingWith_bob_alice] at hr
      simp only [bobResidual, roundsStartingWith_alice_alice]
      omega
  | bob _ p₀ p₁ ih₀ ih₁ =>
      simp only [roundsStartingWith_bob_bob] at hr
      simp only [bobResidual]
      split_ifs with h
      · exact ih₀ (by omega) _
      · exact ih₁ (by omega) _

/-- Number of leaves in Alice's initial contiguous speaking block. -/
def aliceLeafCount : Protocol X Y Z → ℕ
  | .alice _ p₀ p₁ => aliceLeafCount p₀ + aliceLeafCount p₁
  | _ => 1

theorem aliceLeafCount_pos (p : Protocol X Y Z) : 0 < aliceLeafCount p := by
  induction p with
  | output _ | bob _ _ _ => exact Nat.zero_lt_one
  | alice _ p₀ p₁ ih₀ _ => simp only [aliceLeafCount]; omega

theorem aliceLeafCount_le_two_pow (p : Protocol X Y Z) : aliceLeafCount p ≤ 2 ^ p.depth := by
  induction p with
  | output _ | bob _ _ _ =>
      simp only [aliceLeafCount]
      exact Nat.one_le_two_pow
  | alice _ p₀ p₁ ih₀ ih₁ =>
      simp only [aliceLeafCount, Protocol.depth_alice]
      have h0 : aliceLeafCount p₀ ≤ 2 ^ max p₀.depth p₁.depth :=
        ih₀.trans (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
      have h1 : aliceLeafCount p₁ ≤ 2 ^ max p₀.depth p₁.depth :=
        ih₁.trans (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
      calc aliceLeafCount p₀ + aliceLeafCount p₁
          ≤ 2 ^ max p₀.depth p₁.depth + 2 ^ max p₀.depth p₁.depth := Nat.add_le_add h0 h1
        _ = 2 ^ (max p₀.depth p₁.depth + 1) := by ring

/-- Index of the branch chosen by Alice in her initial contiguous speaking block. -/
def aliceStage : (p : Protocol X Y Z) → X → Fin (aliceLeafCount p)
  | .output _, _ => ⟨0, aliceLeafCount_pos _⟩
  | .bob _ _ _, _ => ⟨0, aliceLeafCount_pos _⟩
  | .alice send p₀ p₁, x =>
      if send x then Fin.natAdd (aliceLeafCount p₀) (aliceStage p₁ x)
      else Fin.castAdd (aliceLeafCount p₁) (aliceStage p₀ x)

/-- Sub-protocol remaining after Alice finishes her initial speaking block. -/
def aliceResidual : (p : Protocol X Y Z) → Fin (aliceLeafCount p) → Protocol X Y Z
  | .output z, _ => .output z
  | .bob send p₀ p₁, _ => .bob send p₀ p₁
  | .alice _ p₀ p₁, m =>
      if h : m.1 < aliceLeafCount p₀ then aliceResidual p₀ ⟨m.1, h⟩
      else aliceResidual p₁ ⟨m.1 - aliceLeafCount p₀, by
        have hm := m.isLt
        simp only [aliceLeafCount] at hm
        omega⟩

theorem aliceResidual_run (p : Protocol X Y Z) (x : X) (y : Y) :
    (aliceResidual p (aliceStage p x)).run x y = p.run x y := by
  induction p with
  | output _ | bob _ _ _ => rfl
  | alice send p₀ p₁ ih₀ ih₁ =>
      by_cases hsx : send x = true
      · have hst : aliceStage (.alice send p₀ p₁) x =
            Fin.natAdd (aliceLeafCount p₀) (aliceStage p₁ x) := ite_eq_left hsx
        rw [hst, Protocol.run_alice, hsx, Bool.cond_true]
        dsimp only [aliceResidual]
        split_ifs with h
        · exfalso; simp only [Fin.val_natAdd] at h; omega
        · convert ih₁ using 3; ext; simp
      · have hst : aliceStage (.alice send p₀ p₁) x =
            Fin.castAdd (aliceLeafCount p₁) (aliceStage p₀ x) := ite_eq_right hsx
        have hf : send x = false := Bool.eq_false_iff.mpr hsx
        rw [hst, Protocol.run_alice, hf, Bool.cond_false]
        dsimp only [aliceResidual]
        split_ifs with h
        · convert ih₀ using 3; ext; rfl
        · exfalso; have := (aliceStage p₀ x).isLt; simp only [Fin.val_castAdd] at h; omega

/-- Predicate asserting a protocol contains no Alice decision nodes. -/
@[expose] def HasNoAlice : Protocol X Y Z → Prop
  | .output _ => True
  | .bob _ p₀ p₁ => HasNoAlice p₀ ∧ HasNoAlice p₁
  | .alice _ _ _ => False

theorem hasNoAlice_of_rounds_bob_le_one {p : Protocol X Y Z}
    (hr : roundsStartingWith .bob p ≤ 1) : HasNoAlice p := by
  induction p with
  | output _ => exact trivial
  | alice _ _ _ =>
      simp only [roundsStartingWith_bob_alice] at hr
      omega
  | bob _ p₀ p₁ ih₀ ih₁ =>
      simp only [roundsStartingWith_bob_bob] at hr
      exact ⟨ih₀ (by omega), ih₁ (by omega)⟩

theorem aliceResidual_hasNoAlice {q : Protocol X Y Z}
    (hr : roundsStartingWith .alice q ≤ 2) (m : Fin (aliceLeafCount q)) :
    HasNoAlice (aliceResidual q m) := by
  induction q with
  | output _ => exact trivial
  | bob _ p₀ p₁ =>
      simp only [roundsStartingWith_alice_bob] at hr
      exact ⟨hasNoAlice_of_rounds_bob_le_one (by omega),
        hasNoAlice_of_rounds_bob_le_one (by omega)⟩
  | alice _ p₀ p₁ ih₀ ih₁ =>
      simp only [roundsStartingWith_alice_alice] at hr
      simp only [aliceResidual]
      split_ifs with h
      · exact ih₀ (by omega) _
      · exact ih₁ (by omega) _

/-- Evaluate a protocol ignoring any Alice nodes (agrees with `run` when `HasNoAlice`). -/
def bobEval : Protocol X Y Z → Y → Z
  | .output z, _ => z
  | .bob send p₀ p₁, y => cond (send y) (bobEval p₁ y) (bobEval p₀ y)
  | .alice _ p₀ _, y => bobEval p₀ y

theorem run_eq_bobEval_of_hasNoAlice {r : Protocol X Y Z} (hr : HasNoAlice r) (x : X) (y : Y) :
    r.run x y = bobEval r y := by
  induction r with
  | output _ => rfl
  | alice _ _ _ => exact False.elim hr
  | bob send p₀ p₁ ih₀ ih₁ =>
      simp only [Protocol.run_bob, bobEval]
      cases send y <;> simp [ih₀ hr.1, ih₁ hr.2]

/-- Canonical 3-round decomposition of any Bob-first protocol `p` of depth `≤ d` and
`roundsStartingWith .bob p ≤ 3`. -/
structure ThreeRoundNormalForm (X Y Z : Type*) (d : ℕ) where
  /-- Bob's first-round message of length at most `d` bits. -/
  m1 : Y → Fin (2 ^ d)
  /-- Alice's second-round message of length at most `d` bits. -/
  m2 : X → Fin (2 ^ d) → Fin (2 ^ d)
  /-- Bob's final output given his input and the two messages. -/
  out : Y → Fin (2 ^ d) → Fin (2 ^ d) → Z

/-- Extract the 3-round normal form of any deterministic protocol `p` with
`p.depth ≤ d` and `roundsStartingWith .bob p ≤ 3`. -/
def threeRoundDecomp {p : Protocol X Y Z} {d : ℕ} (hd : p.depth ≤ d)
    (_hr : roundsStartingWith .bob p ≤ 3) : ThreeRoundNormalForm X Y Z d where
  m1 y := Fin.castLE ((bobLeafCount_le_two_pow p).trans (Nat.pow_le_pow_right (by norm_num) hd))
    (bobStage p y)
  m2 x u :=
    if hu : u.1 < bobLeafCount p then
      let q := bobResidual p ⟨u.1, hu⟩
      have hqd : q.depth ≤ d := (bobResidual_depth_le p ⟨u.1, hu⟩).trans hd
      Fin.castLE ((aliceLeafCount_le_two_pow q).trans (Nat.pow_le_pow_right (by norm_num) hqd))
        (aliceStage q x)
    else ⟨0, Nat.two_pow_pos d⟩
  out y u v :=
    if hu : u.1 < bobLeafCount p then
      let q := bobResidual p ⟨u.1, hu⟩
      if hv : v.1 < aliceLeafCount q then
        bobEval (aliceResidual q ⟨v.1, hv⟩) y
      else bobEval q y
    else bobEval p y

theorem threeRoundDecomp_run {p : Protocol X Y Z} {d : ℕ} (hd : p.depth ≤ d)
    (hr : roundsStartingWith .bob p ≤ 3) (x : X) (y : Y) :
    let nf := threeRoundDecomp hd hr
    nf.out y (nf.m1 y) (nf.m2 x (nf.m1 y)) = p.run x y := by
  dsimp only [threeRoundDecomp]
  have hu : (bobStage p y).1 < bobLeafCount p := (bobStage p y).isLt
  let q := bobResidual p ⟨(bobStage p y).1, hu⟩
  have hv : (aliceStage q x).1 < aliceLeafCount q := (aliceStage q x).isLt
  simp only [Fin.val_castLE, dite_eq_left hu]
  change (if h : (aliceStage q x).1 < aliceLeafCount q then
      bobEval (aliceResidual q ⟨(aliceStage q x).1, h⟩) y else bobEval q y) = p.run x y
  rw [dite_eq_left hv]
  have hno : HasNoAlice (aliceResidual q ⟨(aliceStage q x).1, hv⟩) :=
    aliceResidual_hasNoAlice (bobResidual_rounds_alice_le_two hr ⟨(bobStage p y).1, hu⟩) _
  rw [← run_eq_bobEval_of_hasNoAlice hno x y]
  change (aliceResidual q (aliceStage q x)).run x y = p.run x y
  rw [aliceResidual_run]
  exact bobResidual_run p x y

end Decomp

section RoundYao

variable {X Y Z : Type*}

/-- Round-bounded easy direction of Yao's minimax principle: if a 3-round Bob-first public-coin
protocol `μ` solves `f` with worst-case error `≤ ε` and depth `≤ d`, then for any input distribution
`ν` on `X × Y` there is a deterministic 3-round Bob-first protocol `p` with `p.depth ≤ d` and
distributional error `≤ ε` under `ν`. -/
theorem exists_det_threeRound_distributionalError_le {first : Player} {r : ℕ} {ε : ℝ}
    {f : X → Y → Z} {μ : PublicCoin X Y Z}
    (hsol : μ.Solves ε (fun x y z => f x y = z) Set.univ Set.univ)
    (hrounds : ∀ p ∈ μ.support, roundsStartingWith first p ≤ r)
    (ν : PMF (X × Y)) :
    ∃ p : Protocol X Y Z,
      (p.depth : ℕ∞) ≤ μ.depth ∧
      roundsStartingWith first p ≤ r ∧
      p.distributionalError ν (fun x y z => f x y = z) ≤ ε := by
  obtain ⟨p, hp, herr⟩ := hsol.exists_distributionalError_le ν fun _ _ => ⟨trivial, trivial⟩
  exact ⟨p, PublicCoin.depth_le_depth hp, hrounds p hp, herr⟩

end RoundYao

section ParallelAmplify

variable {X Y Z : Type*}

/-- Plurality vote on a `k`-tuple of outputs in `[Fintype Z] [Nonempty Z]`. -/
noncomputable def pluralityVote [DecidableEq Z] [Fintype Z] [Nonempty Z]
    {k : ℕ} (v : Fin k → Z) : Z :=
  (Finset.univ.exists_max_image
    (fun z : Z => (Finset.univ.filter fun i : Fin k => v i = z).card) Finset.univ_nonempty).choose

theorem pluralityVote_eq_of_gt_half [DecidableEq Z] [Fintype Z] [Nonempty Z]
    {k : ℕ} (v : Fin k → Z) {z₀ : Z}
    (hmaj : k / 2 < (Finset.univ.filter fun i : Fin k => v i = z₀).card) :
    pluralityVote v = z₀ := by
  let count : Z → ℕ := fun z => (Finset.univ.filter fun i : Fin k => v i = z).card
  have hspec := (Finset.univ.exists_max_image count Finset.univ_nonempty).choose_spec.2
    z₀ (Finset.mem_univ z₀)
  change count z₀ ≤ count (pluralityVote v) at hspec
  by_contra hne
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin k => v i = pluralityVote v)
      (Finset.univ.filter fun i : Fin k => v i = z₀) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    exact hne (hi1.symm.trans hi2)
  have hsum : count (pluralityVote v) + count z₀ ≤ k := by
    calc count (pluralityVote v) + count z₀
        = ((Finset.univ.filter fun i : Fin k => v i = pluralityVote v) ∪
            (Finset.univ.filter fun i : Fin k => v i = z₀)).card :=
          (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
      _ = k := Fintype.card_fin k
  dsimp only [count] at hspec hsum
  omega

private def finHalf {d : ℕ} (u : Fin (2 ^ (d + 1))) : Fin (2 ^ d) :=
  ⟨u.1 / 2, by have hu := u.isLt; have hpow := Nat.pow_succ 2 d; omega⟩

private def finDouble0 {d : ℕ} (u : Fin (2 ^ d)) : Fin (2 ^ (d + 1)) :=
  ⟨2 * u.1, by have hu := u.isLt; have hpow := Nat.pow_succ 2 d; omega⟩

private def finDouble1 {d : ℕ} (u : Fin (2 ^ d)) : Fin (2 ^ (d + 1)) :=
  ⟨2 * u.1 + 1, by have hu := u.isLt; have hpow := Nat.pow_succ 2 d; omega⟩

/-- Have Bob transmit a `d`-bit value `f y : Fin (2 ^ d)` and continue with `cont`. -/
def bobSendBits : (d : ℕ) → (Y → Fin (2 ^ d)) → (Fin (2 ^ d) → Protocol X Y Z) → Protocol X Y Z
  | 0, _, cont => cont ⟨0, by norm_num⟩
  | d + 1, f, cont =>
      .bob (fun y => decide ((f y).1 % 2 = 1))
        (bobSendBits d (fun y => finHalf (f y)) (fun hi => cont (finDouble0 hi)))
        (bobSendBits d (fun y => finHalf (f y)) (fun hi => cont (finDouble1 hi)))

theorem bobSendBits_run (d : ℕ) (f : Y → Fin (2 ^ d)) (cont : Fin (2 ^ d) → Protocol X Y Z)
    (x : X) (y : Y) :
    (bobSendBits d f cont).run x y = (cont (f y)).run x y := by
  induction d with
  | zero =>
      simp only [bobSendBits]
      have h0 : f y = ⟨0, by norm_num⟩ := Fin.ext (by have := (f y).isLt; norm_num at this; omega)
      rw [h0]
  | succ d ih =>
      simp only [bobSendBits, Protocol.run_bob]
      by_cases hpar : (f y).1 % 2 = 1
      · have hdec : decide ((f y).1 % 2 = 1) = true := decide_eq_true hpar
        rw [hdec, Bool.cond_true, ih]
        refine congrArg (fun v => (cont v).run x y) (Fin.ext ?_)
        dsimp [finHalf, finDouble1]
        omega
      · have hdec : decide ((f y).1 % 2 = 1) = false := decide_eq_false hpar
        rw [hdec, Bool.cond_false, ih]
        refine congrArg (fun v => (cont v).run x y) (Fin.ext ?_)
        dsimp [finHalf, finDouble0]
        omega

theorem bobSendBits_depth_le (d : ℕ) (f : Y → Fin (2 ^ d))
    (cont : Fin (2 ^ d) → Protocol X Y Z) (D : ℕ) (hD : ∀ u, (cont u).depth ≤ D) :
    (bobSendBits d f cont).depth ≤ d + D := by
  induction d with
  | zero => simp [bobSendBits, hD]
  | succ d ih =>
      simp only [bobSendBits, Protocol.depth_bob]
      have h0 := ih (fun y => finHalf (f y)) (fun hi => cont (finDouble0 hi)) (fun hi => hD _)
      have h1 := ih (fun y => finHalf (f y)) (fun hi => cont (finDouble1 hi)) (fun hi => hD _)
      omega

theorem bobSendBits_rounds_bob_le (d : ℕ) (f : Y → Fin (2 ^ d))
    (cont : Fin (2 ^ d) → Protocol X Y Z) (r : ℕ) (hr1 : 1 ≤ r)
    (hr : ∀ u, roundsStartingWith .bob (cont u) ≤ r) :
    roundsStartingWith .bob (bobSendBits d f cont) ≤ r := by
  induction d with
  | zero => exact hr _
  | succ d ih =>
      simp only [bobSendBits, roundsStartingWith_bob_bob]
      have h0 := ih (fun y => finHalf (f y)) (fun hi => cont (finDouble0 hi)) (fun _ => hr _)
      have h1 := ih (fun y => finHalf (f y)) (fun hi => cont (finDouble1 hi)) (fun _ => hr _)
      omega

theorem bobSendBits_rounds_alice_le (d : ℕ) (f : Y → Fin (2 ^ d))
    (cont : Fin (2 ^ d) → Protocol X Y Z) (r : ℕ) (hr1 : 1 ≤ r)
    (hr : ∀ u, roundsStartingWith .bob (cont u) ≤ r) :
    roundsStartingWith .alice (bobSendBits d f cont) ≤ 1 + r := by
  rcases d with _ | d
  · simp only [bobSendBits]
    have hb := hr ⟨0, by norm_num⟩
    cases hq : cont ⟨0, by norm_num⟩ <;>
      simp only [hq, roundsStartingWith_output, roundsStartingWith_alice_alice,
        roundsStartingWith_alice_bob, roundsStartingWith_bob_alice,
        roundsStartingWith_bob_bob] at hb ⊢ <;> omega
  · simp only [bobSendBits, roundsStartingWith_alice_bob]
    have h0 := bobSendBits_rounds_bob_le d (fun y => finHalf (f y))
      (fun hi => cont (finDouble0 hi)) r hr1 (fun _ => hr _)
    have h1 := bobSendBits_rounds_bob_le d (fun y => finHalf (f y))
      (fun hi => cont (finDouble1 hi)) r hr1 (fun _ => hr _)
    omega

/-- Have Alice transmit a `d`-bit value `f x : Fin (2 ^ d)` and continue with `cont`. -/
def aliceSendBits : (d : ℕ) → (X → Fin (2 ^ d)) → (Fin (2 ^ d) → Protocol X Y Z) → Protocol X Y Z
  | 0, _, cont => cont ⟨0, by norm_num⟩
  | d + 1, f, cont =>
      .alice (fun x => decide ((f x).1 % 2 = 1))
        (aliceSendBits d (fun x => finHalf (f x)) (fun hi => cont (finDouble0 hi)))
        (aliceSendBits d (fun x => finHalf (f x)) (fun hi => cont (finDouble1 hi)))

theorem aliceSendBits_run (d : ℕ) (f : X → Fin (2 ^ d)) (cont : Fin (2 ^ d) → Protocol X Y Z)
    (x : X) (y : Y) :
    (aliceSendBits d f cont).run x y = (cont (f x)).run x y := by
  induction d with
  | zero =>
      simp only [aliceSendBits]
      have h0 : f x = ⟨0, by norm_num⟩ := Fin.ext (by have := (f x).isLt; norm_num at this; omega)
      rw [h0]
  | succ d ih =>
      simp only [aliceSendBits, Protocol.run_alice]
      by_cases hpar : (f x).1 % 2 = 1
      · have hdec : decide ((f x).1 % 2 = 1) = true := decide_eq_true hpar
        rw [hdec, Bool.cond_true, ih]
        refine congrArg (fun v => (cont v).run x y) (Fin.ext ?_)
        dsimp [finHalf, finDouble1]
        omega
      · have hdec : decide ((f x).1 % 2 = 1) = false := decide_eq_false hpar
        rw [hdec, Bool.cond_false, ih]
        refine congrArg (fun v => (cont v).run x y) (Fin.ext ?_)
        dsimp [finHalf, finDouble0]
        omega

theorem aliceSendBits_depth_le (d : ℕ) (f : X → Fin (2 ^ d))
    (cont : Fin (2 ^ d) → Protocol X Y Z) (D : ℕ) (hD : ∀ u, (cont u).depth ≤ D) :
    (aliceSendBits d f cont).depth ≤ d + D := by
  induction d with
  | zero => simp [aliceSendBits, hD]
  | succ d ih =>
      simp only [aliceSendBits, Protocol.depth_alice]
      have h0 := ih (fun x => finHalf (f x)) (fun hi => cont (finDouble0 hi)) (fun hi => hD _)
      have h1 := ih (fun x => finHalf (f x)) (fun hi => cont (finDouble1 hi)) (fun hi => hD _)
      omega

theorem aliceSendBits_rounds_alice_le (d : ℕ) (f : X → Fin (2 ^ d))
    (cont : Fin (2 ^ d) → Protocol X Y Z) (r : ℕ) (hr1 : 1 ≤ r)
    (hr : ∀ u, roundsStartingWith .alice (cont u) ≤ r) :
    roundsStartingWith .alice (aliceSendBits d f cont) ≤ r := by
  induction d with
  | zero => exact hr _
  | succ d ih =>
      simp only [aliceSendBits, roundsStartingWith_alice_alice]
      have h0 := ih (fun x => finHalf (f x)) (fun hi => cont (finDouble0 hi)) (fun _ => hr _)
      have h1 := ih (fun x => finHalf (f x)) (fun hi => cont (finDouble1 hi)) (fun _ => hr _)
      omega

theorem aliceSendBits_rounds_bob_le (d : ℕ) (f : X → Fin (2 ^ d))
    (cont : Fin (2 ^ d) → Protocol X Y Z) (r : ℕ) (hr1 : 1 ≤ r)
    (hr : ∀ u, roundsStartingWith .alice (cont u) ≤ r) :
    roundsStartingWith .bob (aliceSendBits d f cont) ≤ 1 + r := by
  rcases d with _ | d
  · simp only [aliceSendBits]
    have ha := hr ⟨0, by norm_num⟩
    cases hq : cont ⟨0, by norm_num⟩ <;>
      simp only [hq, roundsStartingWith_output, roundsStartingWith_alice_alice,
        roundsStartingWith_alice_bob, roundsStartingWith_bob_alice,
        roundsStartingWith_bob_bob] at ha ⊢ <;> omega
  · simp only [aliceSendBits, roundsStartingWith_bob_alice]
    have h0 := aliceSendBits_rounds_alice_le d (fun x => finHalf (f x))
      (fun hi => cont (finDouble0 hi)) r hr1 (fun _ => hr _)
    have h1 := aliceSendBits_rounds_alice_le d (fun x => finHalf (f x))
      (fun hi => cont (finDouble1 hi)) r hr1 (fun _ => hr _)
    omega

/-- Have Bob transmit a tuple of `k` values in `Fin (2 ^ d)` sequentially within his turn. -/
def bobSendVec : (k : ℕ) → (d : ℕ) → (Y → Fin k → Fin (2 ^ d)) →
    ((Fin k → Fin (2 ^ d)) → Protocol X Y Z) → Protocol X Y Z
  | 0, _, _, cont => cont Fin.elim0
  | k + 1, d, f, cont =>
      bobSendBits d (fun y => f y 0) fun head =>
        bobSendVec k d (fun y j => f y j.succ) fun tail =>
          cont (Fin.cons head tail)

theorem bobSendVec_run (k d : ℕ) (f : Y → Fin k → Fin (2 ^ d))
    (cont : (Fin k → Fin (2 ^ d)) → Protocol X Y Z) (x : X) (y : Y) :
    (bobSendVec k d f cont).run x y = (cont (f y)).run x y := by
  induction k with
  | zero =>
      simp only [bobSendVec]
      have h0 : f y = Fin.elim0 := funext fun j => j.elim0
      rw [h0]
  | succ k ih =>
      simp only [bobSendVec, bobSendBits_run, ih]
      refine congrArg (fun v => (cont v).run x y) ?_
      funext j
      exact Fin.cases rfl (fun _ => rfl) j

theorem bobSendVec_depth_le (k d : ℕ) (f : Y → Fin k → Fin (2 ^ d))
    (cont : (Fin k → Fin (2 ^ d)) → Protocol X Y Z) (D : ℕ) (hD : ∀ v, (cont v).depth ≤ D) :
    (bobSendVec k d f cont).depth ≤ k * d + D := by
  induction k with
  | zero => simp [bobSendVec, hD]
  | succ k ih =>
      simp only [bobSendVec]
      refine (bobSendBits_depth_le d _ _ (k * d + D) fun head =>
        ih _ _ (fun tail => hD _)).trans_eq ?_
      ring

theorem bobSendVec_rounds_bob_le (k d : ℕ) (f : Y → Fin k → Fin (2 ^ d))
    (cont : (Fin k → Fin (2 ^ d)) → Protocol X Y Z) (r : ℕ) (hr1 : 1 ≤ r)
    (hr : ∀ v, roundsStartingWith .bob (cont v) ≤ r) :
    roundsStartingWith .bob (bobSendVec k d f cont) ≤ r := by
  induction k with
  | zero => exact hr _
  | succ k ih =>
      exact bobSendBits_rounds_bob_le d _ _ r hr1 fun _ => ih _ _ fun _ => hr _

/-- Have Alice transmit a tuple of `k` values in `Fin (2 ^ d)` sequentially within her turn. -/
def aliceSendVec : (k : ℕ) → (d : ℕ) → (X → Fin k → Fin (2 ^ d)) →
    ((Fin k → Fin (2 ^ d)) → Protocol X Y Z) → Protocol X Y Z
  | 0, _, _, cont => cont Fin.elim0
  | k + 1, d, f, cont =>
      aliceSendBits d (fun x => f x 0) fun head =>
        aliceSendVec k d (fun x j => f x j.succ) fun tail =>
          cont (Fin.cons head tail)

theorem aliceSendVec_run (k d : ℕ) (f : X → Fin k → Fin (2 ^ d))
    (cont : (Fin k → Fin (2 ^ d)) → Protocol X Y Z) (x : X) (y : Y) :
    (aliceSendVec k d f cont).run x y = (cont (f x)).run x y := by
  induction k with
  | zero =>
      simp only [aliceSendVec]
      have h0 : f x = Fin.elim0 := funext fun j => j.elim0
      rw [h0]
  | succ k ih =>
      simp only [aliceSendVec, aliceSendBits_run, ih]
      refine congrArg (fun v => (cont v).run x y) ?_
      funext j
      exact Fin.cases rfl (fun _ => rfl) j

theorem aliceSendVec_depth_le (k d : ℕ) (f : X → Fin k → Fin (2 ^ d))
    (cont : (Fin k → Fin (2 ^ d)) → Protocol X Y Z) (D : ℕ) (hD : ∀ v, (cont v).depth ≤ D) :
    (aliceSendVec k d f cont).depth ≤ k * d + D := by
  induction k with
  | zero => simp [aliceSendVec, hD]
  | succ k ih =>
      simp only [aliceSendVec]
      refine (aliceSendBits_depth_le d _ _ (k * d + D) fun head =>
        ih _ _ (fun tail => hD _)).trans_eq ?_
      ring

theorem aliceSendVec_rounds_alice_le (k d : ℕ) (f : X → Fin k → Fin (2 ^ d))
    (cont : (Fin k → Fin (2 ^ d)) → Protocol X Y Z) (r : ℕ) (hr1 : 1 ≤ r)
    (hr : ∀ v, roundsStartingWith .alice (cont v) ≤ r) :
    roundsStartingWith .alice (aliceSendVec k d f cont) ≤ r := by
  induction k with
  | zero => exact hr _
  | succ k ih =>
      exact aliceSendBits_rounds_alice_le d _ _ r hr1 fun _ => ih _ _ fun _ => hr _

/-- Have Bob transmit an element of `[Fintype Z] [Nonempty Z]` and output it to both players,
using `Nat.clog 2 (Fintype.card Z)` bits in at most 1 Bob-round. -/
noncomputable def bobSendOutput [Fintype Z] [Nonempty Z] (f : Y → Z) : Protocol X Y Z :=
  let b := Nat.clog 2 (Fintype.card Z)
  let eqv := Fintype.equivFin Z
  let fBits : Y → Fin (2 ^ b) :=
    Fin.castLE (Nat.le_pow_clog (by norm_num) (Fintype.card Z)) ∘ eqv ∘ f
  bobSendBits b fBits fun u =>
    if hu : u.1 < Fintype.card Z then .output (eqv.symm ⟨u.1, hu⟩)
    else .output (Classical.arbitrary Z)

theorem bobSendOutput_run [Fintype Z] [Nonempty Z] (f : Y → Z) (x : X) (y : Y) :
    (bobSendOutput f).run x y = f y := by
  classical
  simp only [bobSendOutput, bobSendBits_run]
  have hlt : ((Fintype.equivFin Z) (f y)).1 < Fintype.card Z :=
    ((Fintype.equivFin Z) (f y)).isLt
  simp [Function.comp_apply, hlt]

theorem bobSendOutput_depth_le [Fintype Z] [Nonempty Z] (f : Y → Z) :
    (bobSendOutput (X := X) f).depth ≤ Nat.clog 2 (Fintype.card Z) := by
  refine (bobSendBits_depth_le _ _ _ 0 fun u => ?_).trans_eq (add_zero _)
  split_ifs <;> simp

theorem bobSendOutput_rounds_alice_le [Fintype Z] [Nonempty Z] (f : Y → Z) :
    roundsStartingWith .alice (bobSendOutput (X := X) f) ≤ 2 := by
  refine bobSendBits_rounds_alice_le _ _ _ 1 le_rfl fun u => ?_
  split_ifs <;> simp

private lemma roundsStartingWith_bob_le_succ_alice (q : Protocol X Y Z)
    (h : roundsStartingWith .alice q ≤ 2) :
    roundsStartingWith .bob q ≤ 3 := by
  cases q with
  | output _ => simp
  | alice _ _ _ => simp at h ⊢; omega
  | bob _ _ _ => simp at h ⊢; omega

/-- Run `k` Bob-first 3-round protocols `ps : Fin k → Protocol X Y Z` (each of depth `≤ d`) in
parallel in 3 rounds, returning their plurality vote. -/
noncomputable def parallelAmplifyThreeRound [DecidableEq Z] [Fintype Z] [Nonempty Z]
    {k : ℕ} (d : ℕ) (ps : Fin k → Protocol X Y Z) : Protocol X Y Z :=
  let nfs := fun i : Fin k =>
    if h : (ps i).depth ≤ d ∧ roundsStartingWith .bob (ps i) ≤ 3 then
      some (threeRoundDecomp h.1 h.2)
    else none
  bobSendVec k d (fun y i => match nfs i with | some nf => nf.m1 y | none => ⟨0, Nat.two_pow_pos d⟩)
    fun m1s =>
      aliceSendVec k d
        (fun x i => match nfs i with | some nf => nf.m2 x (m1s i) | none => ⟨0, Nat.two_pow_pos d⟩)
        fun m2s =>
          bobSendOutput fun y =>
            pluralityVote fun i =>
              match nfs i with
              | some nf => nf.out y (m1s i) (m2s i)
              | none => Classical.arbitrary Z

theorem parallelAmplifyThreeRound_run [DecidableEq Z] [Fintype Z] [Nonempty Z]
    {k : ℕ} (d : ℕ) {ps : Fin k → Protocol X Y Z}
    (hd : ∀ i, (ps i).depth ≤ d) (hr : ∀ i, roundsStartingWith .bob (ps i) ≤ 3)
    (x : X) (y : Y) :
    (parallelAmplifyThreeRound d ps).run x y = pluralityVote (fun i => (ps i).run x y) := by
  simp only [parallelAmplifyThreeRound, bobSendVec_run, aliceSendVec_run, bobSendOutput_run]
  congr 1
  funext i
  have hcond : (ps i).depth ≤ d ∧ roundsStartingWith .bob (ps i) ≤ 3 := ⟨hd i, hr i⟩
  rw [dite_eq_left hcond]
  exact threeRoundDecomp_run (hd i) (hr i) x y

theorem parallelAmplifyThreeRound_depth_le [DecidableEq Z] [Fintype Z] [Nonempty Z]
    {k : ℕ} (d : ℕ) (ps : Fin k → Protocol X Y Z) :
    (parallelAmplifyThreeRound d ps).depth ≤ 2 * k * d + Nat.clog 2 (Fintype.card Z) := by
  refine (bobSendVec_depth_le k d _ _ (k * d + Nat.clog 2 (Fintype.card Z)) fun _ =>
    aliceSendVec_depth_le k d _ _ (Nat.clog 2 (Fintype.card Z)) fun _ =>
      bobSendOutput_depth_le _).trans_eq ?_
  ring

theorem parallelAmplifyThreeRound_rounds_le [DecidableEq Z] [Fintype Z] [Nonempty Z]
    {k : ℕ} (d : ℕ) (ps : Fin k → Protocol X Y Z) :
    roundsStartingWith .bob (parallelAmplifyThreeRound d ps) ≤ 3 := by
  refine bobSendVec_rounds_bob_le k d _ _ 3 (by omega) fun _ => ?_
  rcases k with _ | k
  · simp only [aliceSendVec]
    exact roundsStartingWith_bob_le_succ_alice _ (bobSendOutput_rounds_alice_le _)
  · simp only [aliceSendVec]
    refine aliceSendBits_rounds_bob_le d _ _ 2 (by omega) fun _ => ?_
    exact aliceSendVec_rounds_alice_le k d _ _ 2 (by omega) fun _ =>
      bobSendOutput_rounds_alice_le _

/-- **Parallel 3-round error amplification**: any 3-round Bob-first public-coin protocol solving
`f` with constant error `δ ∈ [0, 1 / 2)` and depth `≤ d` amplifies to a 3-round Bob-first
public-coin protocol with error `≤ ε₀` (for any `ε₀ > 0`) and depth
`≤ 4 * r * d + Nat.clog 2 (Fintype.card Z)`, where `(4 * δ * (1 - δ)) ^ r ≤ ε₀`. -/
theorem pubEcomplexityRoundsFrom_three_amplification_of_le [Fintype Z] [Nonempty Z]
    {δ ε₀ : ℝ} (hδ1 : δ ≤ 1 / 2) {r : ℕ} (hr : (4 * δ * (1 - δ)) ^ r ≤ ε₀) (f : X → Y → Z) :
    ∀ μ : PublicCoin X Y Z,
      μ.Solves δ (fun x y z => f x y = z) Set.univ Set.univ →
      (∀ p ∈ μ.support, roundsStartingWith .bob p ≤ 3) →
      ∀ d : ℕ, μ.depth ≤ d →
      ∃ μ' : PublicCoin X Y Z,
        μ'.Solves ε₀ (fun x y z => f x y = z) Set.univ Set.univ ∧
        (∀ p ∈ μ'.support, roundsStartingWith .bob p ≤ 3) ∧
        μ'.depth ≤ (4 * r * d + Nat.clog 2 (Fintype.card Z) : ℕ) := by
  classical
  intro μ hsol hrounds d hdepth
  let μ' : PublicCoin X Y Z := (iid μ (2 * r)).map (parallelAmplifyThreeRound d)
  refine ⟨μ', fun x _ y _ => ?_, fun q hq => ?_, ?_⟩
  · have hq_def : μ'.errorProb (fun x y z => f x y = z) x y =
        ((iid μ (2 * r)).toOuterMeasure
          {ps | f x y ≠ (parallelAmplifyThreeRound d ps).run x y}).toReal := by
      simp only [μ', PublicCoin.errorProb, PMF.errorProb, PMF.toOuterMeasure_map_apply]
      rfl
    rw [hq_def]
    let bad : Protocol X Y Z → Bool := fun p => decide (f x y ≠ p.run x y)
    have hbad_prob : ((μ.map bad) true).toReal ≤ δ := by
      have hsub := hsol x trivial y trivial
      have heq_err : ((μ.map bad) true).toReal =
          μ.errorProb (fun x y z => f x y = z) x y := by
        rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
        congr 1
        congr 1
        ext p
        by_cases h : f x y = p.run x y <;> simp [bad, h]
      exact heq_err.symm ▸ hsub
    have hiid := iid_card_ge_le hbad_prob hδ1 r
    rw [iid_map, PMF.toOuterMeasure_map_apply] at hiid
    have hmono : ((iid μ (2 * r)).toOuterMeasure
          {ps | f x y ≠ (parallelAmplifyThreeRound d ps).run x y}).toReal ≤
        ((iid μ (2 * r)).toOuterMeasure ((fun ps i => bad (ps i)) ⁻¹'
          {v | r ≤ (Finset.univ.filter fun i => v i = true).card})).toReal := by
      refine ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) ?_
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
      refine tsum_le_tsum fun ps => ?_
      by_cases hps : ps ∈ (iid μ (2 * r)).support
      · have hpi : ∀ i, ps i ∈ μ.support := (mem_support_iid_iff μ ps).mp hps
        have hpd : ∀ i, (ps i).depth ≤ d := fun i => by
          have := (PublicCoin.depth_le_depth (hpi i)).trans hdepth
          exact_mod_cast this
        have hpr : ∀ i, roundsStartingWith .bob (ps i) ≤ 3 := fun i => hrounds (ps i) (hpi i)
        by_cases herr : f x y ≠ (parallelAmplifyThreeRound d ps).run x y
        · have herr' : f x y ≠ pluralityVote (fun i => (ps i).run x y) := by
            simpa [parallelAmplifyThreeRound_run d hpd hpr x y] using herr
          have hnot_maj : ¬ (2 * r) / 2 <
              (Finset.univ.filter fun i : Fin (2 * r) => (ps i).run x y = f x y).card := by
            intro hlt
            exact herr' (pluralityVote_eq_of_gt_half _ hlt).symm
          have hsum_card := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin (2 * r))))
            (fun i => (ps i).run x y = f x y)
          rw [Finset.card_univ, Fintype.card_fin] at hsum_card
          have hbad_mem : ps ∈ (fun ps i => bad (ps i)) ⁻¹'
              {v | r ≤ (Finset.univ.filter fun i => v i = true).card} := by
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, bad, decide_eq_true_eq]
            have heq_f : (Finset.univ.filter fun i => f x y ≠ (ps i).run x y) =
                Finset.univ.filter fun i => ¬ (ps i).run x y = f x y := by
              ext i; simp [ne_comm]
            rw [heq_f]
            omega
          rw [Set.indicator_of_mem herr, Set.indicator_of_mem hbad_mem]
        · rw [Set.indicator_of_notMem herr]
          exact zero_le
      · have hz : (iid μ (2 * r)) ps = 0 := (PMF.apply_eq_zero_iff _ _).mpr hps
        simp [Set.indicator_apply, hz]
    exact hmono.trans (hiid.trans hr)
  · rw [PMF.mem_support_map_iff] at hq
    rcases hq with ⟨ps, _, rfl⟩
    exact parallelAmplifyThreeRound_rounds_le d ps
  · refine PublicCoin.depth_le_iff.mpr fun q hq => ?_
    rw [PMF.mem_support_map_iff] at hq
    rcases hq with ⟨ps, _, rfl⟩
    have hdp : (parallelAmplifyThreeRound d ps).depth ≤
        4 * r * d + Nat.clog 2 (Fintype.card Z) :=
      (parallelAmplifyThreeRound_depth_le d ps).trans_eq (by ring)
    exact_mod_cast hdp

/-- **Parallel 3-round error amplification**: any 3-round Bob-first public-coin protocol solving
`f` with constant error `δ ∈ [0, 1 / 2)` and depth `≤ d` amplifies to a 3-round Bob-first
public-coin protocol with error `≤ ε₀` (for any `ε₀ > 0`) and depth
`≤ 4 * r * d + Nat.clog 2 (Fintype.card Z)`, where `(4 * δ * (1 - δ)) ^ r ≤ ε₀`. -/
theorem pubEcomplexityRoundsFrom_three_amplification [Fintype Z] [Nonempty Z]
    {δ ε₀ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) (hε₀ : 0 < ε₀) (f : X → Y → Z) :
    ∃ r : ℕ, (4 * δ * (1 - δ)) ^ r ≤ ε₀ ∧
      ∀ μ : PublicCoin X Y Z,
        μ.Solves δ (fun x y z => f x y = z) Set.univ Set.univ →
        (∀ p ∈ μ.support, roundsStartingWith .bob p ≤ 3) →
        ∀ d : ℕ, μ.depth ≤ d →
        ∃ μ' : PublicCoin X Y Z,
          μ'.Solves ε₀ (fun x y z => f x y = z) Set.univ Set.univ ∧
          (∀ p ∈ μ'.support, roundsStartingWith .bob p ≤ 3) ∧
          μ'.depth ≤ (4 * r * d + Nat.clog 2 (Fintype.card Z) : ℕ) := by
  have hbase_nonneg : 0 ≤ 4 * δ * (1 - δ) := by nlinarith
  have hbase_lt : 4 * δ * (1 - δ) < 1 := by nlinarith
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hε₀ hbase_lt
  exact ⟨r, hr.le, pubEcomplexityRoundsFrom_three_amplification_of_le hδ1.le hr.le f⟩

end ParallelAmplify

end Papers.lipics_itcs_2026_110
