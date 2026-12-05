module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lijie Chen, Yang Hu, and Hanlin Ren, "New
   Algebrization Barriers to Circuit Lower Bounds via Communication Complexity of Missing-String",
   lipics-itcs-2026-37, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.37. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2026_37.Defs

import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_itcs_2026_37.OracleSliceCircuits
import Papers.lipics_itcs_2026_37.PostBPPCommunication

/-!
# Win-Win Pseudodeterministic BPP Communication Lower Bound (Theorem 6)

This module proves **Theorem 6** (Sections 1.2 and 1.4): in the multi-instance win-win model where
`t` randomized list-solver protocols `Q_0, ..., Q_{t-1}` each receive all `t` instances
`(X_0, ..., X_{t-1})` (Alice) and `(Y_0, ..., Y_{t-1})` (Bob) and `Q_i` aims to solve
`XOR-Missing-String(n_i, m_i)` on `(X_i, Y_i)` with list size at most `L_i`, if the communication
complexity of each `Q_i` is sufficiently small relative to `m_i`, then there exists a joint input
`(X, Y)` on which EVERY `Q_i` fails (no valid solution appears with probability `≥ 2 / 3`).

## Main definitions and results

- `RandListProtocol`: public-coin randomized list-solver communication protocol with list size
  bound `L` and hit probability `hitProb`.
- `winwin_list_lower_bound`: gap-induction proof (threshold `θ_t = 2 / 3 - 1 / (12 * (t + 1))`)
  reducing the `t`-protocol win-win lower bound to the list-solver PostBPP lower bound
  `theorem4_postBPP_list_lower_bound`.
- `theorem6_winwin_bpp_lower_bound`: specialization to single-output (`L_i = 1`) pseudodeterministic
  BPP protocols (Theorem 6).
-/

public section

namespace Papers.lipics_itcs_2026_37

open Cslib Cslib.BitString Cslib.Communication Cslib.Probability Finset

/-! ### Randomized List-Solver Communication Protocols -/

/-- A public-coin randomized list-solver communication protocol over `X × Y` outputting lists of
at most `L` candidate elements of `O`. -/
structure RandListProtocol (X Y O : Type*) (L : ℕ) where
  /-- Number of public random bits. -/
  randBits : ℕ
  /-- Upper bound on deterministic communication depth for each coin string. -/
  commBits : ℕ
  /-- Deterministic protocol selected by public coins `r`, outputting a candidate list. -/
  proto : BitString randBits → Protocol X Y (List O)
  /-- Depth bound for each coin string. -/
  depth_le : ∀ r, (proto r).depth ≤ commBits
  /-- Output list length bound `≤ L`. -/
  length_le : ∀ r x y, ((proto r).run x y).length ≤ L

/-- Total communication complexity `randBits + commBits` of a `RandListProtocol`. -/
@[expose]
def RandListProtocol.complexity {X Y O : Type*} {L : ℕ} (Q : RandListProtocol X Y O L) : ℕ :=
  Q.randBits + Q.commBits

theorem RandListProtocol.complexity_eq_add {X Y O : Type*} {L : ℕ}
    (Q : RandListProtocol X Y O L) : Q.complexity = Q.randBits + Q.commBits := rfl

/-- Probability over uniform public coins `r` that `s : O` appears in `(Q.proto r).run x y`. -/
@[expose]
noncomputable def RandListProtocol.hitProb {X Y O : Type*} {L : ℕ}
    (Q : RandListProtocol X Y O L) (x : X) (y : Y) (s : O) : ℝ := by
  classical
  exact ((Finset.univ.filter fun r : BitString Q.randBits =>
    s ∈ (Q.proto r).run x y).card : ℝ) / (2 : ℝ) ^ Q.randBits

theorem RandListProtocol.hitProb_eq_card_div {X Y O : Type*} {L : ℕ}
    (Q : RandListProtocol X Y O L) (x : X) (y : Y) (s : O)
    [DecidablePred fun r : BitString Q.randBits => s ∈ (Q.proto r).run x y] :
    Q.hitProb x y s =
      ((Finset.univ.filter fun r : BitString Q.randBits =>
        s ∈ (Q.proto r).run x y).card : ℝ) / (2 : ℝ) ^ Q.randBits := by
  unfold RandListProtocol.hitProb
  congr 1; apply congrArg Nat.cast
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-- Joint Alice (or Bob) input tuple across `t` instances of `XOR-Missing-String(n i, m i)`. -/
abbrev MultiXorInput {t : ℕ} (n m : Fin t → ℕ) : Type :=
  ∀ i : Fin t, XorList (n i) (m i)

/-- Gap threshold `θ_t = 2 / 3 - 1 / (12 * (t + 1))`, strictly increasing from `7 / 12` toward
`2 / 3`. -/
noncomputable def winWinThreshold (t : ℕ) : ℝ :=
  (2 : ℝ) / 3 - (1 : ℝ) / (12 * ((t : ℝ) + 1))

theorem winWinThreshold_lt_two_thirds (t : ℕ) : winWinThreshold t < (2 : ℝ) / 3 := by
  unfold winWinThreshold
  have hpos : (0 : ℝ) < 1 / (12 * ((t : ℝ) + 1)) := by positivity
  linarith

theorem seven_twelfths_le_winWinThreshold (t : ℕ) : (7 : ℝ) / 12 ≤ winWinThreshold t := by
  unfold winWinThreshold
  have h1 : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) t]
  have hle : (1 : ℝ) / (12 * ((t : ℝ) + 1)) ≤ (1 : ℝ) / 12 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

theorem winWinThreshold_gap (t : ℕ) :
    winWinThreshold (t + 1) - winWinThreshold t =
      (1 : ℝ) / (12 * ((t : ℝ) + 1) * ((t : ℝ) + 2)) := by
  unfold winWinThreshold
  push_cast
  have h1 : (t : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (t : ℝ) + 1 + 1 ≠ 0 := by positivity
  field_simp
  ring

/-! ### Helper Combinatorics for Heavy-Hitter List Extraction -/

/-- Given `K` lists of length `≤ L`, the list of all strings `s : BitString n` appearing in strictly
more than `K / 2` of the lists has length at most `2 * L`. -/
private noncomputable def heavyHitters {n K : ℕ} (lists : Fin K → List (BitString n)) :
    List (BitString n) := by
  classical
  exact (Finset.univ.filter fun s : BitString n =>
    K < 2 * (Finset.univ.filter fun j : Fin K => s ∈ lists j).card).toList

private theorem mem_heavyHitters_iff {n K : ℕ} (lists : Fin K → List (BitString n))
    (s : BitString n) :
    s ∈ heavyHitters lists ↔
      K < 2 * (Finset.univ.filter fun j : Fin K => s ∈ lists j).card := by
  classical
  unfold heavyHitters
  simp

private theorem length_heavyHitters_le {n K L : ℕ} (hK : 1 ≤ K)
    (lists : Fin K → List (BitString n)) (hlen : ∀ j, (lists j).length ≤ L) :
    (heavyHitters lists).length ≤ 2 * L := by
  classical
  unfold heavyHitters
  rw [Finset.length_toList]
  let H := Finset.univ.filter fun s : BitString n =>
    K < 2 * (Finset.univ.filter fun j : Fin K => s ∈ lists j).card
  have hlow : H.card * K ≤ 2 * ∑ s ∈ H, (Finset.univ.filter fun j : Fin K => s ∈ lists j).card := by
    calc H.card * K = ∑ _s ∈ H, K := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ s ∈ H, 2 * (Finset.univ.filter fun j : Fin K => s ∈ lists j).card :=
          Finset.sum_le_sum fun s hs => le_of_lt (Finset.mem_filter.mp hs).2
      _ = 2 * ∑ s ∈ H, (Finset.univ.filter fun j : Fin K => s ∈ lists j).card :=
          (Finset.mul_sum _ _ _).symm
  have hup : ∑ s ∈ H, (Finset.univ.filter fun j : Fin K => s ∈ lists j).card ≤ K * L := by
    have h1 : ∑ s ∈ H, (Finset.univ.filter fun j : Fin K => s ∈ lists j).card =
        ∑ s ∈ H, ∑ j : Fin K, if s ∈ lists j then 1 else 0 := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.card_filter]
    rw [h1, Finset.sum_comm]
    calc ∑ j : Fin K, ∑ s ∈ H, (if s ∈ lists j then (1 : ℕ) else 0)
        ≤ ∑ j : Fin K, (lists j).toFinset.card := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← Finset.card_filter]
          refine Finset.card_le_card fun s hs => ?_
          exact List.mem_toFinset.mpr (Finset.mem_filter.mp hs).2
      _ ≤ ∑ j : Fin K, (lists j).length :=
          Finset.sum_le_sum fun j _ => List.toFinset_card_le (lists j)
      _ ≤ ∑ _j : Fin K, L := Finset.sum_le_sum fun j _ => hlen j
      _ = K * L := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hmul : H.card * K ≤ (2 * L) * K := by nlinarith
  exact Nat.le_of_mul_le_mul_right hmul (by omega)

/-- Bit-size of all previous instances `j < i`. -/
@[expose]
def winWinPrevBits {t : ℕ} (n m : Fin t → ℕ) (i : Fin t) : ℕ :=
  ∑ j ∈ Finset.univ.filter fun j : Fin t => j < i, 2 * n j * m j

/-- Sum of `n j` over all previous instances `j < i`. -/
@[expose]
def winWinPrevN {t : ℕ} (n : Fin t → ℕ) (i : Fin t) : ℕ :=
  ∑ j ∈ Finset.univ.filter fun j : Fin t => j < i, n j

/-- Sum of protocol complexities over all previous protocols `j < i`. -/
@[expose]
def winWinPrevComp {t : ℕ} {n m L : Fin t → ℕ}
    (Q : ∀ j : Fin t,
      RandListProtocol (MultiXorInput n m) (MultiXorInput n m) (BitString (n j)) (L j))
    (i : Fin t) : ℕ :=
  ∑ j ∈ Finset.univ.filter fun j : Fin t => j < i, (Q j).complexity

/-- Number of test repetitions for each previous protocol at stage `i`. -/
@[expose]
def winWinTestReps {t : ℕ} (n m L : Fin t → ℕ) (i : Fin t) : ℕ :=
  1152 * (i.val + 1) ^ 2 * (i.val + 2) ^ 2 *
    (winWinPrevBits n m i + 10 * L i * n i + winWinPrevN n i + 5)

/-- Number of output repetitions for protocol `i`. -/
@[expose]
def winWinOutReps {t : ℕ} (n L : Fin t → ℕ) (i : Fin t) : ℕ :=
  72 * (10 * L i * n i + 3)

theorem winWinPrevBits_eq_sum {t : ℕ} (n m : Fin t → ℕ) (i : Fin t) :
    winWinPrevBits n m i = ∑ j ∈ Finset.univ.filter fun j : Fin t => j < i, 2 * n j * m j := rfl

theorem winWinPrevN_eq_sum {t : ℕ} (n : Fin t → ℕ) (i : Fin t) :
    winWinPrevN n i = ∑ j ∈ Finset.univ.filter fun j : Fin t => j < i, n j := rfl

theorem winWinPrevComp_eq_sum {t : ℕ} {n m L : Fin t → ℕ}
    (Q : ∀ j : Fin t,
      RandListProtocol (MultiXorInput n m) (MultiXorInput n m) (BitString (n j)) (L j))
    (i : Fin t) :
    winWinPrevComp Q i = ∑ j ∈ Finset.univ.filter fun j : Fin t => j < i, (Q j).complexity := rfl

theorem winWinTestReps_eq {t : ℕ} (n m L : Fin t → ℕ) (i : Fin t) :
    winWinTestReps n m L i =
      1152 * (i.val + 1) ^ 2 * (i.val + 2) ^ 2 *
        (winWinPrevBits n m i + 10 * L i * n i + winWinPrevN n i + 5) := rfl

theorem winWinOutReps_eq {t : ℕ} (n L : Fin t → ℕ) (i : Fin t) :
    winWinOutReps n L i = 72 * (10 * L i * n i + 3) := rfl

/-! ### Encoding `MultiXorInput` Bijectively as a `BitString` -/

/-- Exact bit-length of a `MultiXorInput n m`. -/
private def totalHalfBits {t : ℕ} (n m : Fin t → ℕ) : ℕ :=
  ∑ i : Fin t, n i * m i

private theorem card_multiXorInput {t : ℕ} (n m : Fin t → ℕ) :
    Fintype.card (MultiXorInput n m) = 2 ^ totalHalfBits n m := by
  unfold MultiXorInput totalHalfBits
  rw [Fintype.card_pi]
  have hterm : ∀ i : Fin t, Fintype.card (XorList (n i) (m i)) = 2 ^ (n i * m i) := fun i =>
    XorList.card (n i) (m i)
  simp_rw [hterm]
  rw [Finset.prod_pow_eq_pow_sum]

/-- Bijection between `BitString (2 * totalHalfBits n m)` and
`MultiXorInput n m × MultiXorInput n m`. -/
private noncomputable def equivMultiXorPair {t : ℕ} (n m : Fin t → ℕ) :
    BitString (2 * totalHalfBits n m) ≃ MultiXorInput n m × MultiXorInput n m := by
  classical
  refine Fintype.equivOfCardEq ?_
  rw [BitString.card, Fintype.card_prod, card_multiXorInput, ← Nat.pow_add, two_mul]

/-- Bijection between `BitString (∑ i : Fin t, k i)` and `∀ i : Fin t, BitString (k i)`. -/
private noncomputable def equivSumBitString {t : ℕ} (k : Fin t → ℕ) :
    BitString (∑ i : Fin t, k i) ≃ (∀ i : Fin t, BitString (k i)) := by
  classical
  refine Fintype.equivOfCardEq ?_
  rw [BitString.card, Fintype.card_pi]
  simp_rw [BitString.card]
  rw [Finset.prod_pow_eq_pow_sum]

/-- Bijection between `BitString (K * b)` and `Fin K → BitString b`. -/
private noncomputable def equivMulBitString (K b : ℕ) :
    BitString (K * b) ≃ (Fin K → BitString b) := by
  classical
  refine Fintype.equivOfCardEq ?_
  rw [BitString.card, Fintype.card_fun, BitString.card, Fintype.card_fin, ← Nat.pow_mul, mul_comm]

private theorem pmf_pi_uniform_toReal {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Nonempty α] (s : Finset (ι → α)) :
    ((PMF.pi fun _ : ι => PMF.uniformOfFintype α).toOuterMeasure (s : Set (ι → α))).toReal =
      (s.card : ℝ) / (Fintype.card (ι → α) : ℝ) := by
  rw [PMF.pi_uniformOfFintype, PMF.toOuterMeasure_apply_finset]
  simp only [PMF.uniformOfFintype_apply, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_inv, div_eq_mul_inv]

private theorem pmf_toOuterMeasure_ne_top {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top
    ((p.toOuterMeasure.mono (Set.subset_univ _)).trans_eq
      ((PMF.toOuterMeasure_apply_eq_one_iff (p := p) (s := Set.univ)).mpr (Set.subset_univ _)))

private def piCoordSplit {ι : Type*} [DecidableEq ι] (α : ι → Type*) (i : ι) :
    (∀ j : ι, α j) ≃ α i × (∀ j : {j : ι // j ≠ i}, α j.1) where
  toFun r := (r i, fun j => r j.1)
  invFun p j := if h : j = i then h ▸ p.1 else p.2 ⟨j, h⟩
  left_inv r := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  right_inv := fun ⟨r0, rest⟩ => by
    refine Prod.ext (by simp) ?_
    funext j
    simp [j.2]

private theorem bool_hoeffding_upper {α : Type*} [Fintype α] [Nonempty α]
    (f : α → Bool) (K : ℕ) {p μ δ : ℝ} (S : Finset (Fin K → α))
    (hδ : 0 ≤ δ)
    (hmean_le :
      ((Finset.univ.filter fun a : α => f a = true).card : ℝ) / (Fintype.card α : ℝ) ≤ p)
    (hgap : p + δ ≤ μ)
    (hS : ∀ row ∈ S,
      μ * (K : ℝ) ≤ ((Finset.univ.filter fun j : Fin K => f (row j) = true).card : ℝ)) :
    (S.card : ℝ) / (Fintype.card (Fin K → α) : ℝ) ≤ Real.exp (-2 * (K : ℝ) * δ ^ 2) := by
  let u := PMF.uniformOfFintype α
  let score : α → ℝ := fun a => if f a = true then 1 else 0
  have hmean : ∑ a : α, (u a).toReal * score a =
      ((Finset.univ.filter fun a : α => f a = true).card : ℝ) / (Fintype.card α : ℝ) := by
    simp_rw [u, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ← Finset.mul_sum, inv_mul_eq_div]
    congr 1
    dsimp only [score]
    rw [Finset.sum_boole]
  have hhoeff := PMF.pi_sum_ge_mean_add_card_mul (fun _ : Fin K => u) (fun _ => score)
    (fun _ a _ => by dsimp only [score]; split_ifs <;> constructor <;> norm_num)
    (γ := δ) hδ
  have hsub : (S : Set (Fin K → α)) ⊆
      {row | (∑ _j : Fin K, ∑ a : α, (u a).toReal * score a) +
          (Fintype.card (Fin K) : ℝ) * δ ≤ ∑ j : Fin K, score (row j)} := by
    intro row hrow
    have hge := hS row hrow
    have hsc : ∑ j : Fin K, score (row j) =
        ((Finset.univ.filter fun j : Fin K => f (row j) = true).card : ℝ) := by
      dsimp only [score]; rw [Finset.sum_boole]
    have hK : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    simp only [Set.mem_ofPred_eq, hmean, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [hsc]
    nlinarith
  have h1 := (ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
    ((PMF.pi fun _ : Fin K => u).toOuterMeasure.mono hsub)).trans hhoeff
  change ((PMF.pi fun _ : Fin K => PMF.uniformOfFintype α).toOuterMeasure
    (S : Set (Fin K → α))).toReal ≤ _ at h1
  rw [pmf_pi_uniform_toReal S] at h1
  simpa only [Fintype.card_fin] using h1

private theorem bool_hoeffding_lower {α : Type*} [Fintype α] [Nonempty α]
    (f : α → Bool) (K : ℕ) {q μ δ : ℝ} (S : Finset (Fin K → α))
    (hδ : 0 ≤ δ)
    (hmean_ge :
      q ≤ ((Finset.univ.filter fun a : α => f a = true).card : ℝ) / (Fintype.card α : ℝ))
    (hgap : μ ≤ q - δ)
    (hS : ∀ row ∈ S,
      ((Finset.univ.filter fun j : Fin K => f (row j) = true).card : ℝ) ≤ μ * (K : ℝ)) :
    (S.card : ℝ) / (Fintype.card (Fin K → α) : ℝ) ≤ Real.exp (-2 * (K : ℝ) * δ ^ 2) := by
  let u := PMF.uniformOfFintype α
  let score : α → ℝ := fun a => if f a = true then 1 else 0
  have hmean : ∑ a : α, (u a).toReal * score a =
      ((Finset.univ.filter fun a : α => f a = true).card : ℝ) / (Fintype.card α : ℝ) := by
    simp_rw [u, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ← Finset.mul_sum, inv_mul_eq_div]
    congr 1
    dsimp only [score]
    rw [Finset.sum_boole]
  have hhoeff := PMF.pi_sum_le_mean_sub_card_mul (fun _ : Fin K => u) (fun _ => score)
    (fun _ a _ => by dsimp only [score]; split_ifs <;> constructor <;> norm_num)
    (γ := δ) hδ
  have hsub : (S : Set (Fin K → α)) ⊆
      {row | ∑ j : Fin K, score (row j) ≤
          (∑ _j : Fin K, ∑ a : α, (u a).toReal * score a) -
            (Fintype.card (Fin K) : ℝ) * δ} := by
    intro row hrow
    have hle := hS row hrow
    have hsc : ∑ j : Fin K, score (row j) =
        ((Finset.univ.filter fun j : Fin K => f (row j) = true).card : ℝ) := by
      dsimp only [score]; rw [Finset.sum_boole]
    have hK : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    simp only [Set.mem_ofPred_eq, hmean, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [hsc]
    nlinarith
  have h1 := (ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
    ((PMF.pi fun _ : Fin K => u).toOuterMeasure.mono hsub)).trans hhoeff
  change ((PMF.pi fun _ : Fin K => PMF.uniformOfFintype α).toOuterMeasure
    (S : Set (Fin K → α))).toReal ≤ _ at h1
  rw [pmf_pi_uniform_toReal S] at h1
  simpa only [Fintype.card_fin] using h1

private theorem pi_coord_hoeffding_upper {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ j, Fintype (α j)] [∀ j, Nonempty (α j)]
    (i : ι) (f : α i → Bool) (K : ℕ) {p μ δ : ℝ}
    (hδ : 0 ≤ δ)
    (hmean_le :
      ((Finset.univ.filter fun a : α i => f a = true).card : ℝ) /
        (Fintype.card (α i) : ℝ) ≤ p)
    (hgap : p + δ ≤ μ)
    (S : Finset (∀ j : ι, Fin K → α j))
    (hS : ∀ r ∈ S,
      μ * (K : ℝ) ≤ ((Finset.univ.filter fun j : Fin K => f (r i j) = true).card : ℝ)) :
    (S.card : ℝ) / (Fintype.card (∀ j : ι, Fin K → α j) : ℝ) ≤
      Real.exp (-2 * (K : ℝ) * δ ^ 2) := by
  classical
  let badRow : Finset (Fin K → α i) :=
    Finset.univ.filter fun row =>
      μ * (K : ℝ) ≤ ((Finset.univ.filter fun j : Fin K => f (row j) = true).card : ℝ)
  have hrow_prob : (badRow.card : ℝ) / (Fintype.card (Fin K → α i) : ℝ) ≤
      Real.exp (-2 * (K : ℝ) * δ ^ 2) :=
    bool_hoeffding_upper f K (p := p) (μ := μ) (δ := δ) badRow hδ hmean_le hgap fun row hrow =>
      (Finset.mem_filter.mp hrow).2
  let splitTC := piCoordSplit (fun j : ι => Fin K → α j) i
  let Rest := ∀ j : {j : ι // j ≠ i}, Fin K → α j.1
  have hcard_tc : Fintype.card (∀ j : ι, Fin K → α j) =
      Fintype.card (Fin K → α i) * Fintype.card Rest := by
    rw [Fintype.card_congr splitTC, Fintype.card_prod]
  have hS_le : S.card ≤ badRow.card * Fintype.card Rest := by
    rw [← Finset.card_univ (α := Rest), ← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun r => splitTC r) (fun r hr => ?_)
      (fun _ _ _ _ h => splitTC.injective h)
    refine Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS r (Finset.mem_coe.mp hr)⟩,
       Finset.mem_univ _⟩)
  have hSR : (S.card : ℝ) ≤ (badRow.card : ℝ) * (Fintype.card Rest : ℝ) := by exact_mod_cast hS_le
  have htcR : (Fintype.card (∀ j : ι, Fin K → α j) : ℝ) =
      (Fintype.card (Fin K → α i) : ℝ) * (Fintype.card Rest : ℝ) := by exact_mod_cast hcard_tc
  have hRest_pos : (0 : ℝ) < (Fintype.card Rest : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [htcR]
  calc (S.card : ℝ) / ((Fintype.card (Fin K → α i) : ℝ) * (Fintype.card Rest : ℝ))
      ≤ ((badRow.card : ℝ) * (Fintype.card Rest : ℝ)) /
          ((Fintype.card (Fin K → α i) : ℝ) * (Fintype.card Rest : ℝ)) :=
        div_le_div_of_nonneg_right hSR (by positivity)
    _ = (badRow.card : ℝ) / (Fintype.card (Fin K → α i) : ℝ) :=
        mul_div_mul_right _ _ hRest_pos.ne'
    _ ≤ Real.exp (-2 * (K : ℝ) * δ ^ 2) := hrow_prob

private theorem pi_coord_hoeffding_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ j, Fintype (α j)] [∀ j, Nonempty (α j)]
    (i : ι) (f : α i → Bool) (K : ℕ) {q μ δ : ℝ}
    (hδ : 0 ≤ δ)
    (hmean_ge :
      q ≤ ((Finset.univ.filter fun a : α i => f a = true).card : ℝ) /
        (Fintype.card (α i) : ℝ))
    (hgap : μ ≤ q - δ)
    (S : Finset (∀ j : ι, Fin K → α j))
    (hS : ∀ r ∈ S,
      ((Finset.univ.filter fun j : Fin K => f (r i j) = true).card : ℝ) ≤ μ * (K : ℝ)) :
    (S.card : ℝ) / (Fintype.card (∀ j : ι, Fin K → α j) : ℝ) ≤
      Real.exp (-2 * (K : ℝ) * δ ^ 2) := by
  classical
  let lowRow : Finset (Fin K → α i) :=
    Finset.univ.filter fun row =>
      ((Finset.univ.filter fun j : Fin K => f (row j) = true).card : ℝ) ≤ μ * (K : ℝ)
  have hrow_prob : (lowRow.card : ℝ) / (Fintype.card (Fin K → α i) : ℝ) ≤
      Real.exp (-2 * (K : ℝ) * δ ^ 2) :=
    bool_hoeffding_lower f K (q := q) (μ := μ) (δ := δ) lowRow hδ hmean_ge hgap fun row hrow =>
      (Finset.mem_filter.mp hrow).2
  let splitTC := piCoordSplit (fun j : ι => Fin K → α j) i
  let Rest := ∀ j : {j : ι // j ≠ i}, Fin K → α j.1
  have hcard_tc : Fintype.card (∀ j : ι, Fin K → α j) =
      Fintype.card (Fin K → α i) * Fintype.card Rest := by
    rw [Fintype.card_congr splitTC, Fintype.card_prod]
  have hS_le : S.card ≤ lowRow.card * Fintype.card Rest := by
    rw [← Finset.card_univ (α := Rest), ← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun r => splitTC r) (fun r hr => ?_)
      (fun _ _ _ _ h => splitTC.injective h)
    refine Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS r (Finset.mem_coe.mp hr)⟩,
       Finset.mem_univ _⟩)
  have hSR : (S.card : ℝ) ≤ (lowRow.card : ℝ) * (Fintype.card Rest : ℝ) := by exact_mod_cast hS_le
  have htcR : (Fintype.card (∀ j : ι, Fin K → α j) : ℝ) =
      (Fintype.card (Fin K → α i) : ℝ) * (Fintype.card Rest : ℝ) := by exact_mod_cast hcard_tc
  have hRest_pos : (0 : ℝ) < (Fintype.card Rest : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [htcR]
  calc (S.card : ℝ) / ((Fintype.card (Fin K → α i) : ℝ) * (Fintype.card Rest : ℝ))
      ≤ ((lowRow.card : ℝ) * (Fintype.card Rest : ℝ)) /
          ((Fintype.card (Fin K → α i) : ℝ) * (Fintype.card Rest : ℝ)) :=
        div_le_div_of_nonneg_right hSR (by positivity)
    _ = (lowRow.card : ℝ) / (Fintype.card (Fin K → α i) : ℝ) :=
        mul_div_mul_right _ _ hRest_pos.ne'
    _ ≤ Real.exp (-2 * (K : ℝ) * δ ^ 2) := hrow_prob

/-! ### Modular Inductive Step for Gap Induction -/

section WinWinStep

variable {t : ℕ} (n m L : Fin (t + 1) → ℕ)
  (Q : ∀ i : Fin (t + 1),
    RandListProtocol (MultiXorInput n m) (MultiXorInput n m) (BitString (n i)) (L i))

private abbrev wwPrefN : Fin t → ℕ := fun i => n i.castSucc
private abbrev wwPrefM : Fin t → ℕ := fun i => m i.castSucc
private abbrev wwPrefL : Fin t → ℕ := fun i => L i.castSucc

private def wwSnoc (X' : MultiXorInput (wwPrefN n) (wwPrefM m))
    (Xt : XorList (n (Fin.last t)) (m (Fin.last t))) : MultiXorInput n m :=
  Fin.lastCases Xt X'

private theorem wwSnoc_cast (X' : MultiXorInput (wwPrefN n) (wwPrefM m))
    (Xt : XorList (n (Fin.last t)) (m (Fin.last t))) (i : Fin t) :
    wwSnoc n m X' Xt i.castSucc = X' i :=
  Fin.lastCases_castSucc i

private theorem wwSnoc_last (X' : MultiXorInput (wwPrefN n) (wwPrefM m))
    (Xt : XorList (n (Fin.last t)) (m (Fin.last t))) :
    wwSnoc n m X' Xt (Fin.last t) = Xt :=
  Fin.lastCases_last

private theorem wwFilt_last :
    (Finset.univ.filter fun j : Fin (t + 1) => j < Fin.last t) =
      Finset.univ.map Fin.castSuccEmb := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castSuccEmb_apply]
  constructor
  · intro hj; exact ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
  · rintro ⟨j', rfl⟩; exact j'.isLt

private abbrev wwPrefSpace : Type :=
  MultiXorInput (wwPrefN n) (wwPrefM m) × MultiXorInput (wwPrefN n) (wwPrefM m)

private abbrev wwTestCoins : Type :=
  ∀ i : Fin t, Fin (winWinTestReps n m L (Fin.last t)) → BitString (Q i.castSucc).randBits

private abbrev wwOutCoins : Type :=
  Fin (winWinOutReps n L (Fin.last t)) → BitString (Q (Fin.last t)).randBits

private def wwTestRandTot : ℕ :=
  ∑ i : Fin t, winWinTestReps n m L (Fin.last t) * (Q i.castSucc).randBits

private def wwOutRandTot : ℕ :=
  winWinOutReps n L (Fin.last t) * (Q (Fin.last t)).randBits

private noncomputable def wwCoinsEquiv :
    BitString ((2 * totalHalfBits (wwPrefN n) (wwPrefM m) + wwTestRandTot n m L Q) +
        wwOutRandTot n m L Q) ≃
      (wwPrefSpace n m × wwTestCoins n m L Q) × wwOutCoins n m L Q :=
  let ePref := equivMultiXorPair (wwPrefN n) (wwPrefM m)
  let eTest : BitString (wwTestRandTot n m L Q) ≃ wwTestCoins n m L Q :=
    (equivSumBitString fun i : Fin t =>
        winWinTestReps n m L (Fin.last t) * (Q i.castSucc).randBits).trans
      (Equiv.piCongrRight fun i =>
        equivMulBitString (winWinTestReps n m L (Fin.last t)) (Q i.castSucc).randBits)
  let eOut : BitString (wwOutRandTot n m L Q) ≃ wwOutCoins n m L Q :=
    equivMulBitString (winWinOutReps n L (Fin.last t)) (Q (Fin.last t)).randBits
  { toFun := fun R =>
      ((ePref (BitString.fstBits (BitString.fstBits R)),
        eTest (BitString.sndBits (BitString.fstBits R))),
       eOut (BitString.sndBits R))
    invFun := fun p =>
      Fin.append (Fin.append (ePref.symm p.1.1) (eTest.symm p.1.2)) (eOut.symm p.2)
    left_inv := fun R => by
      conv_rhs => rw [← BitString.append_fstBits_sndBits R]
      dsimp only
      congr 1
      · rw [ePref.symm_apply_apply, eTest.symm_apply_apply, BitString.append_fstBits_sndBits]
      · exact eOut.symm_apply_apply _
    right_inv := fun ⟨⟨_, _⟩, _⟩ => by
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · simp only [BitString.fstBits_append, Equiv.apply_symm_apply]
      · simp only [BitString.fstBits_append, BitString.sndBits_append, Equiv.apply_symm_apply]
      · simp only [BitString.sndBits_append, Equiv.apply_symm_apply] }

private noncomputable def wwMid (t : ℕ) : ℝ :=
  (winWinThreshold t + winWinThreshold (t + 1)) / 2

private noncomputable def wwDelta (t : ℕ) : ℝ :=
  (winWinThreshold (t + 1) - winWinThreshold t) / 2

private theorem wwDelta_eq (t : ℕ) :
    wwDelta t = (1 : ℝ) / (24 * ((t : ℝ) + 1) * ((t : ℝ) + 2)) := by
  unfold wwDelta
  rw [winWinThreshold_gap t]
  field_simp
  ring

private theorem wwDelta_pos (t : ℕ) : 0 < wwDelta t := by
  rw [wwDelta_eq]
  positivity

private theorem wwKtest_exp :
    (winWinPrevBits n m (Fin.last t) : ℝ) +
      10 * (L (Fin.last t) : ℝ) * (n (Fin.last t) : ℝ) +
      (winWinPrevN n (Fin.last t) : ℝ) + 5 ≤
      2 * (winWinTestReps n m L (Fin.last t) : ℝ) * (wwDelta t) ^ 2 := by
  rw [wwDelta_eq]
  unfold winWinTestReps
  push_cast
  have h1 : (0 : ℝ) < ((t : ℝ) + 1) := by positivity
  have h2 : (0 : ℝ) < ((t : ℝ) + 2) := by positivity
  have hdenom : 2 * (1152 * ((t : ℝ) + 1) ^ 2 * ((t : ℝ) + 2) ^ 2) *
      ((1 : ℝ) / (24 * ((t : ℝ) + 1) * ((t : ℝ) + 2))) ^ 2 = 4 := by
    field_simp; ring
  have hnn : (0 : ℝ) ≤ (winWinPrevBits n m (Fin.last t) : ℝ) +
      10 * (L (Fin.last t) : ℝ) * (n (Fin.last t) : ℝ) +
      (winWinPrevN n (Fin.last t) : ℝ) + 5 := by positivity
  calc (winWinPrevBits n m (Fin.last t) : ℝ) +
        10 * (L (Fin.last t) : ℝ) * (n (Fin.last t) : ℝ) +
        (winWinPrevN n (Fin.last t) : ℝ) + 5
      ≤ 4 * ((winWinPrevBits n m (Fin.last t) : ℝ) +
          10 * (L (Fin.last t) : ℝ) * (n (Fin.last t) : ℝ) +
          (winWinPrevN n (Fin.last t) : ℝ) + 5) := by linarith only [hnn]
    _ = 2 * (1152 * ((t : ℝ) + 1) ^ 2 * ((t : ℝ) + 2) ^ 2 *
          ((winWinPrevBits n m (Fin.last t) : ℝ) +
            10 * (L (Fin.last t) : ℝ) * (n (Fin.last t) : ℝ) +
            (winWinPrevN n (Fin.last t) : ℝ) + 5)) *
          ((1 : ℝ) / (24 * ((t : ℝ) + 1) * ((t : ℝ) + 2))) ^ 2 := by
        rw [← hdenom]; ring

private def wwTestPass (Xt Yt : XorList (n (Fin.last t)) (m (Fin.last t)))
    (pref : wwPrefSpace n m) (rTest : wwTestCoins n m L Q) : Prop := by
  classical
  exact ∀ (i : Fin t) (s : BitString (wwPrefN n i)),
    (xorMissingString (wwPrefN n i) (wwPrefM m i)).rel (pref.1 i) (pref.2 i) s →
    ((Finset.univ.filter fun j : Fin (winWinTestReps n m L (Fin.last t)) =>
        s ∈ ((Q i.castSucc).proto (rTest i j)).run (wwSnoc n m pref.1 Xt)
          (wwSnoc n m pref.2 Yt)).card : ℝ) ≤
      wwMid t * (winWinTestReps n m L (Fin.last t) : ℝ)

private noncomputable def wwPassSet
    (Xt Yt : XorList (n (Fin.last t)) (m (Fin.last t)))
    (pref : wwPrefSpace n m) : Finset (wwTestCoins n m L Q) := by
  classical
  exact Finset.univ.filter fun rTest => wwTestPass n m L Q Xt Yt pref rTest

private noncomputable def wwGoodOut
    (Xt Yt : XorList (n (Fin.last t)) (m (Fin.last t)))
    (pref : wwPrefSpace n m) : Finset (wwOutCoins n m L Q) := by
  classical
  exact Finset.univ.filter fun rOut =>
    ((xorMissingString (n (Fin.last t)) (m (Fin.last t))).listSearch
      (2 * L (Fin.last t))).rel Xt Yt
      (heavyHitters fun j : Fin (winWinOutReps n L (Fin.last t)) =>
        ((Q (Fin.last t)).proto (rOut j)).run (wwSnoc n m pref.1 Xt) (wwSnoc n m pref.2 Yt))

private noncomputable def wwStepProto :
    PostBPPProtocol (XorList (n (Fin.last t)) (m (Fin.last t)))
      (XorList (n (Fin.last t)) (m (Fin.last t)))
      (List (BitString (n (Fin.last t)))) := by
  classical
  let Ktest := winWinTestReps n m L (Fin.last t)
  let Kout := winWinOutReps n L (Fin.last t)
  let Qt := Q (Fin.last t)
  exact
    { randBits := (2 * totalHalfBits (wwPrefN n) (wwPrefM m) + wwTestRandTot n m L Q) +
        wwOutRandTot n m L Q
      commBits := (∑ i : Fin t, Ktest * (Q i.castSucc).commBits) + Kout * Qt.commBits
      proto := fun R =>
        let p := wwCoinsEquiv n m L Q R
        let pref := p.1.1
        let rTest := p.1.2
        let rOut := p.2
        let runAllTests := Protocol.runAll
          (fun i : Fin t =>
            (Protocol.runAll
              (fun j : Fin Ktest =>
                ((Q i.castSucc).proto (rTest i j)).comap (wwSnoc n m pref.1) (wwSnoc n m pref.2))
              id).map fun lists =>
                decide (∀ s : BitString (wwPrefN n i),
                  (xorMissingString (wwPrefN n i) (wwPrefM m i)).rel (pref.1 i) (pref.2 i) s →
                  ((Finset.univ.filter fun j : Fin Ktest => s ∈ lists j).card : ℝ) ≤
                    wwMid t * (Ktest : ℝ)))
          (fun bs => decide (∀ i : Fin t, bs i = true))
        let runOut := Protocol.runAll
          (fun j : Fin Kout =>
            (Qt.proto (rOut j)).comap (wwSnoc n m pref.1) (wwSnoc n m pref.2))
          heavyHitters
        runAllTests.bind fun ok => if ok then runOut.map some else Protocol.output none
      depth_le := fun R => by
        refine (Protocol.depth_bind_le (d := Kout * Qt.commBits) ?_).trans ?_
        · intro ok
          split_ifs
          · rw [Protocol.depth_map]
            exact Protocol.depth_runAll_le fun j => by simpa using Qt.depth_le _
          · simp
        · refine Nat.add_le_add_right ?_ _
          refine (depth_runAll_sum_le _ _).trans ?_
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Protocol.depth_map]
          exact Protocol.depth_runAll_le fun j => by simpa using (Q i.castSucc).depth_le _ }

private noncomputable def wwStepCoinsEquiv :
    BitString (wwStepProto n m L Q).randBits ≃
      (wwPrefSpace n m × wwTestCoins n m L Q) × wwOutCoins n m L Q :=
  wwCoinsEquiv n m L Q

private theorem wwStepProto_run_of_pass
    (R : BitString (wwStepProto n m L Q).randBits)
    (Xt Yt : XorList (n (Fin.last t)) (m (Fin.last t)))
    (hp : wwTestPass n m L Q Xt Yt
      (wwStepCoinsEquiv n m L Q R).1.1 (wwStepCoinsEquiv n m L Q R).1.2) :
    let p := wwStepCoinsEquiv n m L Q R
    ((wwStepProto n m L Q).proto R).run Xt Yt =
      some (heavyHitters fun j : Fin (winWinOutReps n L (Fin.last t)) =>
        ((Q (Fin.last t)).proto (p.2 j)).run (wwSnoc n m p.1.1.1 Xt) (wwSnoc n m p.1.1.2 Yt)) := by
  classical
  dsimp only [wwStepProto, wwStepCoinsEquiv] at hp ⊢
  rw [Protocol.run_bind]
  have htest :
      (Protocol.runAll
        (fun i : Fin t =>
          (Protocol.runAll
            (fun j : Fin (winWinTestReps n m L (Fin.last t)) =>
              ((Q i.castSucc).proto ((wwCoinsEquiv n m L Q R).1.2 i j)).comap
                (wwSnoc n m (wwCoinsEquiv n m L Q R).1.1.1)
                (wwSnoc n m (wwCoinsEquiv n m L Q R).1.1.2))
            id).map fun lists =>
              decide (∀ s : BitString (wwPrefN n i),
                (xorMissingString (wwPrefN n i) (wwPrefM m i)).rel
                  ((wwCoinsEquiv n m L Q R).1.1.1 i) ((wwCoinsEquiv n m L Q R).1.1.2 i) s →
                ((Finset.univ.filter fun j => s ∈ lists j).card : ℝ) ≤
                  wwMid t * (winWinTestReps n m L (Fin.last t) : ℝ)))
        (fun bs => decide (∀ i : Fin t, bs i = true))).run Xt Yt = true := by
    rw [Protocol.run_runAll]
    simp only [Protocol.run_map, Protocol.run_runAll, Protocol.run_comap, id_eq, decide_eq_true_eq]
    exact hp
  rw [htest]
  simp only [↓reduceIte, Protocol.run_map, Protocol.run_runAll, Protocol.run_comap]
  rfl

private theorem wwStepProto_run_of_not_pass
    (R : BitString (wwStepProto n m L Q).randBits)
    (Xt Yt : XorList (n (Fin.last t)) (m (Fin.last t)))
    (hp : ¬wwTestPass n m L Q Xt Yt
      (wwStepCoinsEquiv n m L Q R).1.1 (wwStepCoinsEquiv n m L Q R).1.2) :
    ((wwStepProto n m L Q).proto R).run Xt Yt = none := by
  classical
  dsimp only [wwStepProto, wwStepCoinsEquiv] at hp ⊢
  rw [Protocol.run_bind]
  have htest :
      (Protocol.runAll
        (fun i : Fin t =>
          (Protocol.runAll
            (fun j : Fin (winWinTestReps n m L (Fin.last t)) =>
              ((Q i.castSucc).proto ((wwCoinsEquiv n m L Q R).1.2 i j)).comap
                (wwSnoc n m (wwCoinsEquiv n m L Q R).1.1.1)
                (wwSnoc n m (wwCoinsEquiv n m L Q R).1.1.2))
            id).map fun lists =>
              decide (∀ s : BitString (wwPrefN n i),
                (xorMissingString (wwPrefN n i) (wwPrefM m i)).rel
                  ((wwCoinsEquiv n m L Q R).1.1.1 i) ((wwCoinsEquiv n m L Q R).1.1.2 i) s →
                ((Finset.univ.filter fun j => s ∈ lists j).card : ℝ) ≤
                  wwMid t * (winWinTestReps n m L (Fin.last t) : ℝ)))
        (fun bs => decide (∀ i : Fin t, bs i = true))).run Xt Yt = false := by
    rw [Protocol.run_runAll]
    simp only [Protocol.run_map, Protocol.run_runAll, Protocol.run_comap, id_eq,
      decide_eq_false_iff_not, decide_eq_true_eq]
    exact hp
  rw [htest]
  simp only [Bool.false_eq_true, ↓reduceIte, Protocol.run_output]

private theorem wwStepProto_complexity :
    (wwStepProto n m L Q).complexity =
      winWinPrevBits n m (Fin.last t) +
      winWinTestReps n m L (Fin.last t) * winWinPrevComp Q (Fin.last t) +
      winWinOutReps n L (Fin.last t) * (Q (Fin.last t)).complexity := by
  have hBprev : winWinPrevBits n m (Fin.last t) = 2 * totalHalfBits (wwPrefN n) (wwPrefM m) := by
    unfold winWinPrevBits totalHalfBits
    rw [wwFilt_last, Finset.sum_map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by
      dsimp only [wwPrefN, wwPrefM, Fin.castSuccEmb_apply]; ring
  have hCprev : winWinPrevComp Q (Fin.last t) = ∑ i : Fin t, (Q i.castSucc).complexity := by
    unfold winWinPrevComp
    rw [wwFilt_last, Finset.sum_map]
    rfl
  rw [PostBPPProtocol.complexity_eq_add]
  unfold wwStepProto wwTestRandTot wwOutRandTot RandListProtocol.complexity
  dsimp only
  rw [hBprev, hCprev, Finset.mul_sum]
  have hsum_add :
      (∑ i : Fin t, winWinTestReps n m L (Fin.last t) * (Q i.castSucc).randBits) +
      (∑ i : Fin t, winWinTestReps n m L (Fin.last t) * (Q i.castSucc).commBits) =
      ∑ i : Fin t, winWinTestReps n m L (Fin.last t) *
        ((Q i.castSucc).randBits + (Q i.castSucc).commBits) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (Nat.mul_add _ _ _).symm
  unfold RandListProtocol.complexity
  linarith only [hsum_add]

private theorem wwStep_star_pass
    (hn : ∀ i, 1 ≤ n i)
    (Xt Yt : XorList (n (Fin.last t)) (m (Fin.last t)))
    (Xstar Ystar : MultiXorInput (wwPrefN n) (wwPrefM m))
    (hstar : ∀ (i : Fin t) (s : BitString (wwPrefN n i)),
      (xorMissingString (wwPrefN n i) (wwPrefM m i)).rel (Xstar i) (Ystar i) s →
      (Q i.castSucc).hitProb (wwSnoc n m Xstar Xt) (wwSnoc n m Ystar Yt) s ≤ winWinThreshold t) :
    (1 : ℝ) / 2 * (Fintype.card (wwTestCoins n m L Q) : ℝ) ≤
      ((wwPassSet n m L Q Xt Yt (Xstar, Ystar)).card : ℝ) := by
  classical
  let Ktest := winWinTestReps n m L (Fin.last t)
  let Nprev := winWinPrevN n (Fin.last t)
  have hNprev : Nprev = ∑ i : Fin t, wwPrefN n i := by
    dsimp only [Nprev]; unfold winWinPrevN; rw [wwFilt_last, Finset.sum_map]; rfl
  let failAt (i : Fin t) (s : BitString (wwPrefN n i)) : Finset (wwTestCoins n m L Q) :=
    Finset.univ.filter fun rTest =>
      (xorMissingString (wwPrefN n i) (wwPrefM m i)).rel (Xstar i) (Ystar i) s ∧
      wwMid t * (Ktest : ℝ) <
        ((Finset.univ.filter fun j : Fin Ktest =>
          s ∈ ((Q i.castSucc).proto (rTest i j)).run (wwSnoc n m Xstar Xt)
            (wwSnoc n m Ystar Yt)).card : ℝ)
  have hfail_each : ∀ (i : Fin t) (s : BitString (wwPrefN n i)),
      ((failAt i s).card : ℝ) / (Fintype.card (wwTestCoins n m L Q) : ℝ) ≤
        Real.exp (-2 * (Ktest : ℝ) * (wwDelta t) ^ 2) := by
    intro i s
    by_cases hrel : (xorMissingString (wwPrefN n i) (wwPrefM m i)).rel (Xstar i) (Ystar i) s
    · let f : BitString (Q i.castSucc).randBits → Bool := fun r =>
        decide (s ∈ ((Q i.castSucc).proto r).run (wwSnoc n m Xstar Xt) (wwSnoc n m Ystar Yt))
      have hf_mean : ((Finset.univ.filter fun r => f r = true).card : ℝ) /
          (Fintype.card (BitString (Q i.castSucc).randBits) : ℝ) ≤ winWinThreshold t := by
        have heq : ((Finset.univ.filter fun r => f r = true).card : ℝ) /
            (Fintype.card (BitString (Q i.castSucc).randBits) : ℝ) =
            (Q i.castSucc).hitProb (wwSnoc n m Xstar Xt) (wwSnoc n m Ystar Yt) s := by
          unfold RandListProtocol.hitProb; rw [BitString.card]
          congr 1
          · apply congrArg Nat.cast
            apply congrArg Finset.card
            ext r; simp [f]
          · push_cast; rfl
        rw [heq]; exact hstar i s hrel
      exact pi_coord_hoeffding_upper (α := fun j : Fin t => BitString (Q j.castSucc).randBits)
        i f Ktest (μ := wwMid t) (δ := wwDelta t) (wwDelta_pos t).le hf_mean
        (le_of_eq (by unfold wwMid wwDelta; ring))
        (failAt i s) fun rTest hr => by
          have hgt := (Finset.mem_filter.mp hr).2.2
          have hceq : (Finset.univ.filter fun j : Fin Ktest => f (rTest i j) = true).card =
              (Finset.univ.filter fun j : Fin Ktest =>
                s ∈ ((Q i.castSucc).proto (rTest i j)).run (wwSnoc n m Xstar Xt)
                  (wwSnoc n m Ystar Yt)).card := by
            apply congrArg Finset.card; ext j; simp [f]
          rw [hceq]; exact hgt.le
    · have hempty : failAt i s = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro _ _ h; exact hrel h.1
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]; positivity
  let allFail : Finset (wwTestCoins n m L Q) :=
    Finset.univ.filter fun rTest => ¬wwTestPass n m L Q Xt Yt (Xstar, Ystar) rTest
  have hallFail_sub :
      allFail ⊆ (Finset.univ : Finset (Σ i : Fin t, BitString (wwPrefN n i))).biUnion
        fun p => failAt p.1 p.2 := by
    intro rTest hr
    have hnot := (Finset.mem_filter.mp hr).2
    unfold wwTestPass at hnot
    push Not at hnot
    obtain ⟨i, s, hrel, hgt⟩ := hnot
    refine Finset.mem_biUnion.mpr ⟨⟨i, s⟩, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrel, ?_⟩⟩
    exact hgt
  have hTest_pos : (0 : ℝ) < (Fintype.card (wwTestCoins n m L Q) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hallFail_prob :
      (allFail.card : ℝ) / (Fintype.card (wwTestCoins n m L Q) : ℝ) ≤ (1 : ℝ) / 2 := by
    have h1 : (allFail.card : ℝ) ≤
        ∑ p : Σ i : Fin t, BitString (wwPrefN n i), ((failAt p.1 p.2).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hallFail_sub).trans Finset.card_biUnion_le
    have h2 : (allFail.card : ℝ) / (Fintype.card (wwTestCoins n m L Q) : ℝ) ≤
        (Fintype.card (Σ i : Fin t, BitString (wwPrefN n i)) : ℝ) *
          Real.exp (-2 * (Ktest : ℝ) * (wwDelta t) ^ 2) := by
      calc (allFail.card : ℝ) / (Fintype.card (wwTestCoins n m L Q) : ℝ)
          ≤ (∑ p : Σ i : Fin t, BitString (wwPrefN n i), ((failAt p.1 p.2).card : ℝ)) /
              (Fintype.card (wwTestCoins n m L Q) : ℝ) :=
            div_le_div_of_nonneg_right h1 hTest_pos.le
        _ = ∑ p : Σ i : Fin t, BitString (wwPrefN n i),
              ((failAt p.1 p.2).card : ℝ) / (Fintype.card (wwTestCoins n m L Q) : ℝ) :=
            Finset.sum_div _ _ _
        _ ≤ ∑ _p : Σ i : Fin t, BitString (wwPrefN n i),
              Real.exp (-2 * (Ktest : ℝ) * (wwDelta t) ^ 2) :=
            Finset.sum_le_sum fun p _ => hfail_each p.1 p.2
        _ = (Fintype.card (Σ i : Fin t, BitString (wwPrefN n i)) : ℝ) *
              Real.exp (-2 * (Ktest : ℝ) * (wwDelta t) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hsig_le : Fintype.card (Σ i : Fin t, BitString (wwPrefN n i)) ≤ 2 ^ (Nprev + 1) := by
      rw [Fintype.card_sigma]
      simp_rw [BitString.card]
      have hsum_le_pow : ∀ (s : Finset (Fin t)),
          (∑ i ∈ s, 2 ^ wwPrefN n i) ≤ 2 ^ (∑ i ∈ s, wwPrefN n i) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s' ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons]
          by_cases hs' : s' = ∅
          · subst hs'; simp
          · rw [Nat.pow_add]
            have ha2 : 2 ≤ 2 ^ wwPrefN n a := by
              calc 2 = 2 ^ 1 := by decide
                _ ≤ 2 ^ wwPrefN n a := Nat.pow_le_pow_right (by decide) (hn a.castSucc)
            obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hs'
            have hsum_pos : 1 ≤ ∑ i ∈ s', wwPrefN n i :=
              le_trans (hn b.castSucc) (Finset.single_le_sum (f := wwPrefN n)
                (fun _ _ => Nat.zero_le _) hb)
            have hs2 : 2 ≤ 2 ^ (∑ i ∈ s', wwPrefN n i) := by
              calc 2 = 2 ^ 1 := by decide
                _ ≤ 2 ^ (∑ i ∈ s', wwPrefN n i) := Nat.pow_le_pow_right (by decide) hsum_pos
            nlinarith
      calc ∑ i : Fin t, 2 ^ wwPrefN n i ≤ 2 ^ (∑ i : Fin t, wwPrefN n i) := hsum_le_pow Finset.univ
        _ = 2 ^ Nprev := by rw [hNprev]
        _ ≤ 2 ^ (Nprev + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    have hexp_le : Real.exp (-2 * (Ktest : ℝ) * (wwDelta t) ^ 2) ≤
        (2 : ℝ) ^ (-((Nprev + 2 : ℕ) : ℝ)) := by
      have hK := wwKtest_exp n m L
      have hle : -2 * (Ktest : ℝ) * (wwDelta t) ^ 2 ≤ -((Nprev + 2 : ℕ) : ℝ) := by
        push_cast
        have hnn1 : (0 : ℝ) ≤ (winWinPrevBits n m (Fin.last t) : ℝ) := Nat.cast_nonneg _
        have hnn2 : (0 : ℝ) ≤ 10 * (L (Fin.last t) : ℝ) * (n (Fin.last t) : ℝ) := by positivity
        linarith only [hK, hnn1, hnn2]
      exact (Real.exp_le_exp.mpr hle).trans (exp_neg_le_two_rpow_neg (Nat.cast_nonneg _))
    have hsigR : (Fintype.card (Σ i : Fin t, BitString (wwPrefN n i)) : ℝ) ≤
        (2 : ℝ) ^ (Nprev + 1) := by exact_mod_cast hsig_le
    calc (allFail.card : ℝ) / (Fintype.card (wwTestCoins n m L Q) : ℝ)
        ≤ (2 : ℝ) ^ (Nprev + 1) * (2 : ℝ) ^ (-((Nprev + 2 : ℕ) : ℝ)) :=
          h2.trans (mul_le_mul hsigR hexp_le (by positivity) (by positivity))
      _ = (1 : ℝ) / 2 := by
          have hpow : (2 : ℝ) ^ (Nprev + 2) = (2 : ℝ) ^ (Nprev + 1) * 2 := by rw [pow_succ]
          rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, hpow]
          have hne : (2 : ℝ) ^ (Nprev + 1) ≠ 0 := by positivity
          field_simp
  have hcomp_card :
      (Finset.univ.filter fun rTest : wwTestCoins n m L Q =>
        wwTestPass n m L Q Xt Yt (Xstar, Ystar) rTest).card + allFail.card =
        Fintype.card (wwTestCoins n m L Q) := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (wwTestCoins n m L Q)))
      (p := fun r => wwTestPass n m L Q Xt Yt (Xstar, Ystar) r)
    simpa only [allFail, Finset.card_univ] using h
  have hcompR :
      ((Finset.univ.filter fun rTest : wwTestCoins n m L Q =>
        wwTestPass n m L Q Xt Yt (Xstar, Ystar) rTest).card : ℝ) + (allFail.card : ℝ) =
        (Fintype.card (wwTestCoins n m L Q) : ℝ) := by exact_mod_cast hcomp_card
  have hfail_mul : (allFail.card : ℝ) ≤ (1 : ℝ) / 2 * (Fintype.card (wwTestCoins n m L Q) : ℝ) :=
    (div_le_iff₀ hTest_pos).mp hallFail_prob
  have hpass_eq :
      (Finset.univ.filter fun rTest : wwTestCoins n m L Q =>
        wwTestPass n m L Q Xt Yt (Xstar, Ystar) rTest).card =
      (wwPassSet n m L Q Xt Yt (Xstar, Ystar)).card := by
    unfold wwPassSet; apply congrArg Finset.card; ext r; simp
  rw [← hpass_eq]
  linarith only [hcompR, hfail_mul]

private theorem wwStep_badPref_pass
    (Xt Yt : XorList (n (Fin.last t)) (m (Fin.last t)))
    (pref : wwPrefSpace n m)
    (hbad : ∃ (i : Fin t) (s : BitString (wwPrefN n i)),
      (xorMissingString (wwPrefN n i) (wwPrefM m i)).rel (pref.1 i) (pref.2 i) s ∧
      winWinThreshold (t + 1) <
        (Q i.castSucc).hitProb (wwSnoc n m pref.1 Xt) (wwSnoc n m pref.2 Yt) s) :
    ((wwPassSet n m L Q Xt Yt pref).card : ℝ) ≤
      Real.exp (-2 * (winWinTestReps n m L (Fin.last t) : ℝ) * (wwDelta t) ^ 2) *
        (Fintype.card (wwTestCoins n m L Q) : ℝ) := by
  classical
  let Ktest := winWinTestReps n m L (Fin.last t)
  obtain ⟨i, s, hrel, hhit_gt⟩ := hbad
  let f : BitString (Q i.castSucc).randBits → Bool := fun r =>
    decide (s ∈ ((Q i.castSucc).proto r).run (wwSnoc n m pref.1 Xt) (wwSnoc n m pref.2 Yt))
  have hf_mean : winWinThreshold (t + 1) ≤
      ((Finset.univ.filter fun r => f r = true).card : ℝ) /
        (Fintype.card (BitString (Q i.castSucc).randBits) : ℝ) := by
    have heq : ((Finset.univ.filter fun r => f r = true).card : ℝ) /
        (Fintype.card (BitString (Q i.castSucc).randBits) : ℝ) =
        (Q i.castSucc).hitProb (wwSnoc n m pref.1 Xt) (wwSnoc n m pref.2 Yt) s := by
      unfold RandListProtocol.hitProb; rw [BitString.card]
      congr 1
      · apply congrArg Nat.cast
        apply congrArg Finset.card
        ext r; simp [f]
      · push_cast; rfl
    rw [heq]; exact hhit_gt.le
  have hprob := pi_coord_hoeffding_lower (α := fun j : Fin t => BitString (Q j.castSucc).randBits)
    i f Ktest (μ := wwMid t) (δ := wwDelta t) (wwDelta_pos t).le hf_mean
    (le_of_eq (by unfold wwMid wwDelta; ring))
    (wwPassSet n m L Q Xt Yt pref) fun rTest hr => by
      unfold wwPassSet at hr
      have hp := (Finset.mem_filter.mp hr).2
      have hpi := hp i s hrel
      have hceq : (Finset.univ.filter fun j : Fin Ktest => f (rTest i j) = true).card =
          (Finset.univ.filter fun j : Fin Ktest =>
            s ∈ ((Q i.castSucc).proto (rTest i j)).run (wwSnoc n m pref.1 Xt)
              (wwSnoc n m pref.2 Yt)).card := by
        apply congrArg Finset.card; ext j; simp [f]
      rw [hceq]; exact hpi
  exact (div_le_iff₀ (by exact_mod_cast Fintype.card_pos)).mp hprob

private theorem wwStep_goodPref_out
    (Xt Yt : XorList (n (Fin.last t)) (m (Fin.last t)))
    (pref : wwPrefSpace n m)
    (sStar : BitString (n (Fin.last t)))
    (hrel_star : (xorMissingString (n (Fin.last t)) (m (Fin.last t))).rel Xt Yt sStar)
    (hgt_hit : winWinThreshold (t + 1) <
      (Q (Fin.last t)).hitProb (wwSnoc n m pref.1 Xt) (wwSnoc n m pref.2 Yt) sStar) :
    (1 - (1 : ℝ) / 2 * (2 : ℝ) ^ (-(5 * (2 * L (Fin.last t)) * n (Fin.last t) : ℤ))) *
        (Fintype.card (wwOutCoins n m L Q) : ℝ) ≤
      ((wwGoodOut n m L Q Xt Yt pref).card : ℝ) := by
  classical
  let Kout := winWinOutReps n L (Fin.last t)
  let Lt := L (Fin.last t)
  let nt := n (Fin.last t)
  let mt := m (Fin.last t)
  let Qt := Q (Fin.last t)
  have hKout_pos : 1 ≤ Kout := by
    have h0 : 0 < Kout := by dsimp only [Kout]; unfold winWinOutReps; positivity
    omega
  have hhit_ge : (7 : ℝ) / 12 ≤ Qt.hitProb (wwSnoc n m pref.1 Xt) (wwSnoc n m pref.2 Yt) sStar :=
    (seven_twelfths_le_winWinThreshold (t + 1)).trans hgt_hit.le
  let f : BitString Qt.randBits → Bool := fun r =>
    decide (sStar ∈ (Qt.proto r).run (wwSnoc n m pref.1 Xt) (wwSnoc n m pref.2 Yt))
  let badOut : Finset (wwOutCoins n m L Q) := Finset.univ.filter fun rOut =>
    2 * (Finset.univ.filter fun j : Fin Kout =>
      sStar ∈ (Qt.proto (rOut j)).run (wwSnoc n m pref.1 Xt) (wwSnoc n m pref.2 Yt)).card ≤ Kout
  have hf_mean : (7 : ℝ) / 12 ≤
      ((Finset.univ.filter fun r => f r = true).card : ℝ) /
        (Fintype.card (BitString Qt.randBits) : ℝ) := by
    have heq : ((Finset.univ.filter fun r => f r = true).card : ℝ) /
        (Fintype.card (BitString Qt.randBits) : ℝ) =
        Qt.hitProb (wwSnoc n m pref.1 Xt) (wwSnoc n m pref.2 Yt) sStar := by
      unfold RandListProtocol.hitProb; rw [BitString.card]
      congr 1
      · congr 2; ext r; simp [f]
      · push_cast; rfl
    rw [heq]; exact hhit_ge
  have hbadOut_prob : (badOut.card : ℝ) / (Fintype.card (wwOutCoins n m L Q) : ℝ) ≤
      (1 : ℝ) / 2 * (2 : ℝ) ^ (-(5 * (2 * Lt) * nt : ℤ)) := by
    have h1 : (badOut.card : ℝ) / (Fintype.card (wwOutCoins n m L Q) : ℝ) ≤
        Real.exp (-2 * (Kout : ℝ) * ((1 : ℝ) / 12) ^ 2) :=
      bool_hoeffding_lower f Kout (μ := (1 : ℝ) / 2) (δ := (1 : ℝ) / 12) badOut (by norm_num)
        hf_mean (by norm_num) fun rOut hr => by
          have hle := (Finset.mem_filter.mp hr).2
          have hceq : (Finset.univ.filter fun j : Fin Kout => f (rOut j) = true).card =
              (Finset.univ.filter fun j : Fin Kout =>
                sStar ∈ (Qt.proto (rOut j)).run (wwSnoc n m pref.1 Xt)
                  (wwSnoc n m pref.2 Yt)).card := by
            apply congrArg Finset.card; ext j; simp [f]
          rw [hceq]
          have hR : (2 : ℝ) * ((Finset.univ.filter fun j : Fin Kout =>
              sStar ∈ (Qt.proto (rOut j)).run (wwSnoc n m pref.1 Xt)
                (wwSnoc n m pref.2 Yt)).card : ℝ) ≤ (Kout : ℝ) := by exact_mod_cast hle
          linarith only [hR]
    have hexp_eq : -2 * (Kout : ℝ) * ((1 : ℝ) / 12) ^ 2 = -((10 * Lt * nt + 3 : ℕ) : ℝ) := by
      dsimp only [Kout]; unfold winWinOutReps; dsimp only [Lt, nt]; push_cast; ring
    rw [hexp_eq] at h1
    have h2 := exp_neg_le_two_rpow_neg (x := ((10 * Lt * nt + 3 : ℕ) : ℝ)) (Nat.cast_nonneg _)
    have h3 : (2 : ℝ) ^ (-((10 * Lt * nt + 3 : ℕ) : ℝ)) ≤
        (1 : ℝ) / 2 * (2 : ℝ) ^ (-(5 * (2 * Lt) * nt : ℤ)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
      have hz : -(5 * (2 * Lt) * nt : ℤ) = -((10 * Lt * nt : ℕ) : ℤ) := by push_cast; ring
      rw [hz, zpow_neg, zpow_natCast]
      have hp : (2 : ℝ) ^ (10 * Lt * nt + 3) = 8 * (2 : ℝ) ^ (10 * Lt * nt) := by
        rw [pow_add]; norm_num; ring
      rw [hp, mul_inv, show (1 : ℝ) / 2 = (2 : ℝ)⁻¹ by norm_num]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    exact (h1.trans h2).trans h3
  let goodOut : Finset (wwOutCoins n m L Q) :=
    Finset.univ.filter fun rOut =>
      ((xorMissingString nt mt).listSearch (2 * Lt)).rel Xt Yt
        (heavyHitters fun j : Fin Kout =>
          (Qt.proto (rOut j)).run (wwSnoc n m pref.1 Xt) (wwSnoc n m pref.2 Yt))
  have hcomp_sub :
      (Finset.univ.filter fun rOut : wwOutCoins n m L Q => rOut ∉ badOut) ⊆ goodOut := by
    intro rOut hr
    have hnot := (Finset.mem_filter.mp hr).2
    have hgt : Kout < 2 * (Finset.univ.filter fun j : Fin Kout =>
        sStar ∈ (Qt.proto (rOut j)).run (wwSnoc n m pref.1 Xt) (wwSnoc n m pref.2 Yt)).card := by
      by_contra hle
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle⟩)
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, sStar, ?_, hrel_star⟩
    · exact length_heavyHitters_le hKout_pos _ fun j => Qt.length_le (rOut j) _ _
    · exact (mem_heavyHitters_iff _ sStar).mpr hgt
  have hcard_ge : Fintype.card (wwOutCoins n m L Q) - badOut.card ≤ goodOut.card := by
    have hc := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (wwOutCoins n m L Q))) (p := fun r => r ∈ badOut)
    have h1 : (Finset.univ.filter fun r : wwOutCoins n m L Q => r ∈ badOut) = badOut := by
      ext r; simp
    rw [h1, Finset.card_univ] at hc
    have hle := Finset.card_le_card hcomp_sub
    omega
  have hbad_le_tot : badOut.card ≤ Fintype.card (wwOutCoins n m L Q) := Finset.card_le_univ _
  have hgoodR :
      (Fintype.card (wwOutCoins n m L Q) : ℝ) - (badOut.card : ℝ) ≤ (goodOut.card : ℝ) := by
    have h1 : ((Fintype.card (wwOutCoins n m L Q) - badOut.card : ℕ) : ℝ) ≤ (goodOut.card : ℝ) := by
      exact_mod_cast hcard_ge
    rwa [Nat.cast_sub hbad_le_tot] at h1
  have hOut_pos : (0 : ℝ) < (Fintype.card (wwOutCoins n m L Q) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hbad_mul : (badOut.card : ℝ) ≤
      (1 : ℝ) / 2 * (2 : ℝ) ^ (-(5 * (2 * Lt) * nt : ℤ)) *
        (Fintype.card (wwOutCoins n m L Q) : ℝ) :=
    (div_le_iff₀ hOut_pos).mp hbadOut_prob
  have hgood_eq : (wwGoodOut n m L Q Xt Yt pref).card = goodOut.card := by
    unfold wwGoodOut; apply congrArg Finset.card; ext r
    simp only [goodOut, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  rw [hgood_eq]
  linarith only [hgoodR, hbad_mul]

private theorem wwStep_solves
    (hn : ∀ i, 1 ≤ n i)
    (hIH : ∀ (Xt Yt : XorList (n (Fin.last t)) (m (Fin.last t))),
      ∃ (X' Y' : MultiXorInput (wwPrefN n) (wwPrefM m)),
        ∀ (i : Fin t) (s : BitString (wwPrefN n i)),
          (xorMissingString (wwPrefN n i) (wwPrefM m i)).rel (X' i) (Y' i) s →
          (Q i.castSucc).hitProb (wwSnoc n m X' Xt) (wwSnoc n m Y' Yt) s ≤ winWinThreshold t)
    (hall : ∀ (X Y : MultiXorInput n m),
      ∃ (i : Fin (t + 1)) (s : BitString (n i)),
        (xorMissingString (n i) (m i)).rel (X i) (Y i) s ∧
        winWinThreshold (t + 1) < (Q i).hitProb X Y s) :
    (wwStepProto n m L Q).Solves
      ((xorMissingString (n (Fin.last t)) (m (Fin.last t))).listSearch (2 * L (Fin.last t)))
      ((2 : ℝ) ^ (-(5 * (2 * L (Fin.last t)) * n (Fin.last t) : ℤ))) := by
  classical
  intro Xt Yt
  let P := wwStepProto n m L Q
  let Ktest := winWinTestReps n m L (Fin.last t)
  let Kout := winWinOutReps n L (Fin.last t)
  let Lt := L (Fin.last t)
  let nt := n (Fin.last t)
  let mt := m (Fin.last t)
  let Bprev := winWinPrevBits n m (Fin.last t)
  let eCoins := wwStepCoinsEquiv n m L Q
  let passSet (pref : wwPrefSpace n m) : Finset (wwTestCoins n m L Q) :=
    wwPassSet n m L Q Xt Yt pref
  let totalPass : ℕ := ∑ pref : wwPrefSpace n m, (passSet pref).card
  have hnb_eq : P.nonBotCount Xt Yt = totalPass * Fintype.card (wwOutCoins n m L Q) := by
    have h0 : P.nonBotCount Xt Yt =
        (Finset.univ.filter fun R : BitString P.randBits => (P.proto R).run Xt Yt ≠ none).card :=
      P.nonBotCount_eq_card Xt Yt
    rw [h0]
    have hcard := Finset.card_bij (fun R _ => eCoins R)
      (s := Finset.univ.filter fun R : BitString P.randBits => (P.proto R).run Xt Yt ≠ none)
      (t := (Finset.univ.filter fun q : wwPrefSpace n m × wwTestCoins n m L Q =>
          wwTestPass n m L Q Xt Yt q.1 q.2) ×ˢ (Finset.univ : Finset (wwOutCoins n m L Q)))
      (fun R hR => by
        have hne := (Finset.mem_filter.mp hR).2
        have hp : wwTestPass n m L Q Xt Yt (eCoins R).1.1 (eCoins R).1.2 := by
          by_contra h
          exact hne (wwStepProto_run_of_not_pass n m L Q R Xt Yt h)
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => eCoins.injective h)
      (fun q hq => ⟨eCoins.symm q, by
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        have hp : wwTestPass n m L Q Xt Yt
            (eCoins (eCoins.symm q)).1.1 (eCoins (eCoins.symm q)).1.2 := by
          rw [eCoins.apply_symm_apply]
          exact (Finset.mem_filter.mp (Finset.mem_product.mp hq).1).2
        rw [wwStepProto_run_of_pass n m L Q (eCoins.symm q) Xt Yt hp]
        exact Option.some_ne_none _,
        eCoins.apply_symm_apply q⟩)
    rw [hcard, Finset.card_product, Finset.card_univ]
    congr 1
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun pref _ => by
      dsimp only [passSet]; unfold wwPassSet; rw [Finset.card_filter]
  -- Step A: lower bound `totalPass`.
  obtain ⟨Xstar, Ystar, hstar⟩ := hIH Xt Yt
  have hTest_pos : (0 : ℝ) < (Fintype.card (wwTestCoins n m L Q) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hOut_pos : (0 : ℝ) < (Fintype.card (wwOutCoins n m L Q) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hstar_pass :
      (1 : ℝ) / 2 * (Fintype.card (wwTestCoins n m L Q) : ℝ) ≤
        ((passSet (Xstar, Ystar)).card : ℝ) :=
    wwStep_star_pass n m L Q hn Xt Yt Xstar Ystar hstar
  have htotalPass_ge :
      (1 : ℝ) / 2 * (Fintype.card (wwTestCoins n m L Q) : ℝ) ≤ (totalPass : ℝ) := by
    have hsingle : (passSet (Xstar, Ystar)).card ≤ totalPass :=
      Finset.single_le_sum (f := fun pref : wwPrefSpace n m => (passSet pref).card)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Xstar, Ystar))
    exact hstar_pass.trans (by exact_mod_cast hsingle)
  have htotalPass_pos : 0 < totalPass := by
    have : (0 : ℝ) < (totalPass : ℝ) := lt_of_lt_of_le (by positivity) htotalPass_ge
    exact_mod_cast this
  refine ⟨by rw [hnb_eq]; exact Nat.mul_pos htotalPass_pos Fintype.card_pos, ?_⟩
  -- Step B: partition `PrefSpace` and bound `badPrefs`.
  let isBadPref (pref : wwPrefSpace n m) : Prop :=
    ∃ (i : Fin t) (s : BitString (wwPrefN n i)),
      (xorMissingString (wwPrefN n i) (wwPrefM m i)).rel (pref.1 i) (pref.2 i) s ∧
      winWinThreshold (t + 1) <
        (Q i.castSucc).hitProb (wwSnoc n m pref.1 Xt) (wwSnoc n m pref.2 Yt) s
  let badPrefs : Finset (wwPrefSpace n m) := Finset.univ.filter isBadPref
  let goodPrefs : Finset (wwPrefSpace n m) := Finset.univ.filter fun pref => ¬isBadPref pref
  have hbadPrefs_sum :
      ((∑ pref ∈ badPrefs, (passSet pref).card : ℕ) : ℝ) ≤
        (1 : ℝ) / 2 * (2 : ℝ) ^ (-(5 * (2 * Lt) * nt : ℤ)) * (totalPass : ℝ) := by
    rw [Nat.cast_sum]
    have hBprev_eq : Bprev = 2 * totalHalfBits (wwPrefN n) (wwPrefM m) := by
      dsimp only [Bprev]; unfold winWinPrevBits totalHalfBits
      rw [wwFilt_last, Finset.sum_map, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        dsimp only [wwPrefN, wwPrefM, Fin.castSuccEmb_apply]; ring
    have hpref_card : (Fintype.card (wwPrefSpace n m) : ℝ) = (2 : ℝ) ^ Bprev := by
      have hc : Fintype.card (wwPrefSpace n m) = 2 ^ Bprev := by
        rw [hBprev_eq, ← BitString.card (n := 2 * totalHalfBits (wwPrefN n) (wwPrefM m))]
        exact (Fintype.card_congr (equivMultiXorPair (wwPrefN n) (wwPrefM m))).symm
      exact_mod_cast hc
    have h1 : ∑ pref ∈ badPrefs, ((passSet pref).card : ℝ) ≤
        (2 : ℝ) ^ Bprev * (Real.exp (-2 * (Ktest : ℝ) * (wwDelta t) ^ 2) *
          (Fintype.card (wwTestCoins n m L Q) : ℝ)) := by
      calc ∑ pref ∈ badPrefs, ((passSet pref).card : ℝ)
          ≤ ∑ _pref ∈ badPrefs, Real.exp (-2 * (Ktest : ℝ) * (wwDelta t) ^ 2) *
              (Fintype.card (wwTestCoins n m L Q) : ℝ) :=
            Finset.sum_le_sum fun pref hpref =>
              wwStep_badPref_pass n m L Q Xt Yt pref (Finset.mem_filter.mp hpref).2
        _ = (badPrefs.card : ℝ) * (Real.exp (-2 * (Ktest : ℝ) * (wwDelta t) ^ 2) *
              (Fintype.card (wwTestCoins n m L Q) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Fintype.card (wwPrefSpace n m) : ℝ) * (Real.exp (-2 * (Ktest : ℝ) * (wwDelta t) ^ 2) *
              (Fintype.card (wwTestCoins n m L Q) : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast Finset.card_le_univ badPrefs
        _ = _ := by rw [hpref_card]
    have hexp_bound : Real.exp (-2 * (Ktest : ℝ) * (wwDelta t) ^ 2) ≤
        (2 : ℝ) ^ (-((Bprev + 10 * Lt * nt + 2 : ℕ) : ℝ)) := by
      have hK := wwKtest_exp n m L
      have hle : -2 * (Ktest : ℝ) * (wwDelta t) ^ 2 ≤ -((Bprev + 10 * Lt * nt + 2 : ℕ) : ℝ) := by
        push_cast
        have hN_nn : (0 : ℝ) ≤ (winWinPrevN n (Fin.last t) : ℝ) := Nat.cast_nonneg _
        linarith only [hK, hN_nn]
      exact (Real.exp_le_exp.mpr hle).trans (exp_neg_le_two_rpow_neg (Nat.cast_nonneg _))
    have h2 : (2 : ℝ) ^ Bprev * Real.exp (-2 * (Ktest : ℝ) * (wwDelta t) ^ 2) ≤
        (1 : ℝ) / 4 * (2 : ℝ) ^ (-(5 * (2 * Lt) * nt : ℤ)) := by
      calc (2 : ℝ) ^ Bprev * Real.exp (-2 * (Ktest : ℝ) * (wwDelta t) ^ 2)
          ≤ (2 : ℝ) ^ Bprev * (2 : ℝ) ^ (-((Bprev + 10 * Lt * nt + 2 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hexp_bound (by positivity)
        _ = (1 : ℝ) / 4 * (2 : ℝ) ^ (-(5 * (2 * Lt) * nt : ℤ)) := by
            rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
            have hz : -(5 * (2 * Lt) * nt : ℤ) = -((10 * Lt * nt : ℕ) : ℤ) := by push_cast; ring
            rw [hz, zpow_neg, zpow_natCast]
            have hp : (2 : ℝ) ^ (Bprev + 10 * Lt * nt + 2) =
                4 * (2 : ℝ) ^ Bprev * (2 : ℝ) ^ (10 * Lt * nt) := by
              rw [pow_add, pow_add]; norm_num; ring
            rw [hp]
            have hne1 : (2 : ℝ) ^ Bprev ≠ 0 := by positivity
            have hne2 : (2 : ℝ) ^ (10 * Lt * nt) ≠ 0 := by positivity
            field_simp
    calc ∑ pref ∈ badPrefs, ((passSet pref).card : ℝ)
        ≤ ((2 : ℝ) ^ Bprev * Real.exp (-2 * (Ktest : ℝ) * (wwDelta t) ^ 2)) *
            (Fintype.card (wwTestCoins n m L Q) : ℝ) := by linarith only [h1]
      _ ≤ ((1 : ℝ) / 4 * (2 : ℝ) ^ (-(5 * (2 * Lt) * nt : ℤ))) *
            (Fintype.card (wwTestCoins n m L Q) : ℝ) :=
          mul_le_mul_of_nonneg_right h2 hTest_pos.le
      _ = (1 : ℝ) / 2 * (2 : ℝ) ^ (-(5 * (2 * Lt) * nt : ℤ)) *
            ((1 : ℝ) / 2 * (Fintype.card (wwTestCoins n m L Q) : ℝ)) := by ring
      _ ≤ (1 : ℝ) / 2 * (2 : ℝ) ^ (-(5 * (2 * Lt) * nt : ℤ)) * (totalPass : ℝ) :=
          mul_le_mul_of_nonneg_left htotalPass_ge (by positivity)
  -- Step C: lower bound `goodOut pref` for `pref ∈ goodPrefs`.
  let goodOut (pref : wwPrefSpace n m) : Finset (wwOutCoins n m L Q) :=
    wwGoodOut n m L Q Xt Yt pref
  have hgoodPref_out : ∀ pref ∈ goodPrefs,
      (1 - (1 : ℝ) / 2 * (2 : ℝ) ^ (-(5 * (2 * Lt) * nt : ℤ))) *
          (Fintype.card (wwOutCoins n m L Q) : ℝ) ≤ ((goodOut pref).card : ℝ) := by
    intro pref hpref
    have hnotBad : ¬isBadPref pref := (Finset.mem_filter.mp hpref).2
    obtain ⟨i_hit, sStar, hrel_hit, hgt_hit⟩ := hall (wwSnoc n m pref.1 Xt) (wwSnoc n m pref.2 Yt)
    have hi_last : i_hit = Fin.last t := by
      by_contra hne
      have hlt : i_hit.val < t := by
        have := i_hit.isLt
        have : i_hit.val ≠ t := fun h => hne (Fin.ext h)
        omega
      let j : Fin t := ⟨i_hit.val, hlt⟩
      have haux : ∀ (i : Fin (t + 1)) (s : BitString (n i)), i = j.castSucc →
          (xorMissingString (n i) (m i)).rel (wwSnoc n m pref.1 Xt i)
            (wwSnoc n m pref.2 Yt i) s →
          winWinThreshold (t + 1) <
            (Q i).hitProb (wwSnoc n m pref.1 Xt) (wwSnoc n m pref.2 Yt) s → False := by
        rintro _ s rfl hr hg
        exact hnotBad ⟨j, s, by simpa [wwSnoc_cast] using hr, hg⟩
      exact haux i_hit sStar (Fin.ext rfl) hrel_hit hgt_hit
    subst hi_last
    have hrel_star : (xorMissingString nt mt).rel Xt Yt sStar := by
      simpa [wwSnoc_last] using hrel_hit
    exact wwStep_goodPref_out n m L Q Xt Yt pref sStar hrel_star hgt_hit
  -- Step D: combine `goodPrefs` and `badPrefs`.
  have hvalid_ge :
      ∑ pref ∈ goodPrefs, (passSet pref).card * (goodOut pref).card ≤
        P.validCount ((xorMissingString nt mt).listSearch (2 * Lt)) Xt Yt := by
    have hv0 : P.validCount ((xorMissingString nt mt).listSearch (2 * Lt)) Xt Yt =
        (Finset.univ.filter fun R : BitString P.randBits =>
          ∃ s, (P.proto R).run Xt Yt = some s ∧
            ((xorMissingString nt mt).listSearch (2 * Lt)).rel Xt Yt s).card :=
      P.validCount_eq_card _ Xt Yt
    rw [hv0]
    let G : Finset ((wwPrefSpace n m × wwTestCoins n m L Q) × wwOutCoins n m L Q) :=
      Finset.univ.filter fun q =>
        q.1.1 ∈ goodPrefs ∧ q.1.2 ∈ passSet q.1.1 ∧ q.2 ∈ goodOut q.1.1
    have hG_card : G.card = ∑ pref ∈ goodPrefs, (passSet pref).card * (goodOut pref).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
      dsimp only
      trans (∑ pref : wwPrefSpace n m,
          if pref ∈ goodPrefs then (passSet pref).card * (goodOut pref).card else 0)
      · refine Finset.sum_congr rfl fun pref _ => ?_
        by_cases hpg : pref ∈ goodPrefs
        · simp only [hpg, true_and, ite_true]
          trans (∑ rTest : wwTestCoins n m L Q,
              if rTest ∈ passSet pref then (goodOut pref).card else 0)
          · refine Finset.sum_congr rfl fun rTest _ => ?_
            by_cases hr : rTest ∈ passSet pref
            · simp [hr]
            · simp [hr]
          · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
            congr 2; ext r; simp
        · simp [hpg]
      · rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [← hG_card]
    refine Finset.card_le_card_of_injOn (fun q => eCoins.symm q) (fun q hq => ?_)
      (fun _ _ _ _ h => eCoins.symm.injective h)
    obtain ⟨_, _, hpass, hout⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _,
      heavyHitters (fun j : Fin Kout =>
        ((Q (Fin.last t)).proto (q.2 j)).run (wwSnoc n m q.1.1.1 Xt) (wwSnoc n m q.1.1.2 Yt)),
      ?_, ?_⟩
    · have hqeq : wwStepCoinsEquiv n m L Q (eCoins.symm q) = q := eCoins.apply_symm_apply q
      have hp : wwTestPass n m L Q Xt Yt
          (wwStepCoinsEquiv n m L Q (eCoins.symm q)).1.1
          (wwStepCoinsEquiv n m L Q (eCoins.symm q)).1.2 := by
        rw [hqeq]
        dsimp only [passSet] at hpass
        unfold wwPassSet at hpass
        exact (Finset.mem_filter.mp hpass).2
      have hrun := wwStepProto_run_of_pass n m L Q (eCoins.symm q) Xt Yt hp
      dsimp only at hrun
      rw [hqeq] at hrun
      exact hrun
    · dsimp only [goodOut] at hout
      unfold wwGoodOut at hout
      exact (Finset.mem_filter.mp hout).2
  have htot_split :
      (totalPass : ℝ) =
        ((∑ pref ∈ badPrefs, (passSet pref).card : ℕ) : ℝ) +
        ((∑ pref ∈ goodPrefs, (passSet pref).card : ℕ) : ℝ) := by
    have hnat : totalPass =
        (∑ pref ∈ badPrefs, (passSet pref).card) + (∑ pref ∈ goodPrefs, (passSet pref).card) := by
      dsimp only [totalPass, badPrefs, goodPrefs]
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ isBadPref
        (fun pref => (passSet pref).card)).symm
    exact_mod_cast hnat
  have hgoodPass_ge :
      (1 - (1 : ℝ) / 2 * (2 : ℝ) ^ (-(5 * (2 * Lt) * nt : ℤ))) * (totalPass : ℝ) ≤
        ((∑ pref ∈ goodPrefs, (passSet pref).card : ℕ) : ℝ) := by
    linarith only [htot_split, hbadPrefs_sum]
  have hfac_nn : (0 : ℝ) ≤ 1 - (1 : ℝ) / 2 * (2 : ℝ) ^ (-(5 * (2 * Lt) * nt : ℤ)) := by
    have hle1 : (2 : ℝ) ^ (-(5 * (2 * Lt) * nt : ℤ)) ≤ 1 := by
      have hz : -(5 * (2 * Lt) * nt : ℤ) = -((10 * Lt * nt : ℕ) : ℤ) := by push_cast; ring
      rw [hz, zpow_neg, zpow_natCast]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    linarith only [hle1]
  have hsum_ge :
      (1 - (1 : ℝ) / 2 * (2 : ℝ) ^ (-(5 * (2 * Lt) * nt : ℤ))) *
        (Fintype.card (wwOutCoins n m L Q) : ℝ) *
        ((∑ pref ∈ goodPrefs, (passSet pref).card : ℕ) : ℝ) ≤
        ((∑ pref ∈ goodPrefs, (passSet pref).card * (goodOut pref).card : ℕ) : ℝ) := by
    rw [Nat.cast_sum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun pref hpref => ?_
    rw [Nat.cast_mul]
    have hgo := hgoodPref_out pref hpref
    have hp_nn : (0 : ℝ) ≤ ((passSet pref).card : ℝ) := Nat.cast_nonneg _
    nlinarith only [hgo, hp_nn]
  have hvalR :
      ((1 - (1 : ℝ) / 2 * (2 : ℝ) ^ (-(5 * (2 * Lt) * nt : ℤ))) *
        (1 - (1 : ℝ) / 2 * (2 : ℝ) ^ (-(5 * (2 * Lt) * nt : ℤ)))) *
        ((totalPass : ℝ) * (Fintype.card (wwOutCoins n m L Q) : ℝ)) ≤
        (P.validCount ((xorMissingString nt mt).listSearch (2 * Lt)) Xt Yt : ℝ) := by
    have hstep1 :
        ((1 - (1 : ℝ) / 2 * (2 : ℝ) ^ (-(5 * (2 * Lt) * nt : ℤ))) *
          (1 - (1 : ℝ) / 2 * (2 : ℝ) ^ (-(5 * (2 * Lt) * nt : ℤ)))) *
          ((totalPass : ℝ) * (Fintype.card (wwOutCoins n m L Q) : ℝ)) ≤
          (1 - (1 : ℝ) / 2 * (2 : ℝ) ^ (-(5 * (2 * Lt) * nt : ℤ))) *
            (Fintype.card (wwOutCoins n m L Q) : ℝ) *
            ((∑ pref ∈ goodPrefs, (passSet pref).card : ℕ) : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hgoodPass_ge (mul_nonneg hfac_nn hOut_pos.le)
      linarith only [hm]
    exact (hstep1.trans hsum_ge).trans (by exact_mod_cast hvalid_ge)
  have hnbR : (P.nonBotCount Xt Yt : ℝ) =
      (totalPass : ℝ) * (Fintype.card (wwOutCoins n m L Q) : ℝ) := by exact_mod_cast hnb_eq
  rw [hnbR]
  have hsq : ∀ e : ℝ, 1 - e ≤ (1 - (1 : ℝ) / 2 * e) * (1 - (1 : ℝ) / 2 * e) := fun e => by
    nlinarith only [sq_nonneg ((1 : ℝ) / 2 * e)]
  exact (mul_le_mul_of_nonneg_right (hsq _)
    (mul_nonneg (Nat.cast_nonneg _) hOut_pos.le)).trans hvalR

end WinWinStep

/-! ### Core Gap Induction Proof of Theorem 6 (List-Solver Version) -/

/-- **Win-Win List-Solver Lower Bound** (Gap Induction for Theorems 5 and 6):
given `t` randomized list-solver protocols `Q_0, ..., Q_{t-1}` sharing all `t` instances
`(X_0, ..., X_{t-1})` and `(Y_0, ..., Y_{t-1})`, if each `m_i` dominates `40 * L_i * n_i` and
four times the inductive PostBPP simulation cost at stage `i`, then there exists a joint input
`(X, Y)` on which EVERY `Q_i` hits every valid solution to `XOR-Missing-String(n_i, m_i)` with
probability at most `winWinThreshold t = 2 / 3 - 1 / (12 * (t + 1))` (strictly less than
`2 / 3`). -/
theorem winwin_list_lower_bound :
    ∀ {t : ℕ} (n m L : Fin t → ℕ)
      (Q : ∀ i : Fin t,
        RandListProtocol (MultiXorInput n m) (MultiXorInput n m) (BitString (n i)) (L i)),
      (∀ i, 1 ≤ n i) →
      (∀ i, 1 ≤ L i) →
      (∀ i, 40 * L i * n i ≤ m i) →
      (∀ i, winWinPrevBits n m i +
          winWinTestReps n m L i * winWinPrevComp Q i +
          winWinOutReps n L i * (Q i).complexity ≤ m i / 4) →
      ∃ (X Y : MultiXorInput n m),
        ∀ (i : Fin t) (s : BitString (n i)),
          (xorMissingString (n i) (m i)).rel (X i) (Y i) s →
          (Q i).hitProb X Y s ≤ winWinThreshold t
  | 0, _, _, _, _, _, _, _, _ =>
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | t + 1, n, m, L, Q, hn, hL, hm, hcomp => by
    classical
    have hfilt_cast : ∀ i : Fin t,
        (Finset.univ.filter fun j : Fin (t + 1) => j < i.castSucc) =
          (Finset.univ.filter fun j : Fin t => j < i).map Fin.castSuccEmb := by
      intro i
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.castSuccEmb_apply]
      constructor
      · intro hj; exact ⟨⟨j.val, lt_trans hj i.isLt⟩, hj, Fin.ext rfl⟩
      · rintro ⟨j', hj', rfl⟩; exact hj'
    let Qfix (Xt Yt : XorList (n (Fin.last t)) (m (Fin.last t))) (i : Fin t) :
        RandListProtocol (MultiXorInput (wwPrefN n) (wwPrefM m))
          (MultiXorInput (wwPrefN n) (wwPrefM m)) (BitString (wwPrefN n i)) (wwPrefL L i) :=
      { randBits := (Q i.castSucc).randBits
        commBits := (Q i.castSucc).commBits
        proto := fun r => ((Q i.castSucc).proto r).comap (fun X' => wwSnoc n m X' Xt)
          (fun Y' => wwSnoc n m Y' Yt)
        depth_le := fun r => by simpa using (Q i.castSucc).depth_le r
        length_le := fun r X' Y' => by simpa using (Q i.castSucc).length_le r _ _ }
    have hIH : ∀ (Xt Yt : XorList (n (Fin.last t)) (m (Fin.last t))),
        ∃ (X' Y' : MultiXorInput (wwPrefN n) (wwPrefM m)),
          ∀ (i : Fin t) (s : BitString (wwPrefN n i)),
            (xorMissingString (wwPrefN n i) (wwPrefM m i)).rel (X' i) (Y' i) s →
            (Q i.castSucc).hitProb (wwSnoc n m X' Xt) (wwSnoc n m Y' Yt) s ≤
              winWinThreshold t := by
      intro Xt Yt
      have hcomp' : ∀ i : Fin t,
          winWinPrevBits (wwPrefN n) (wwPrefM m) i +
            winWinTestReps (wwPrefN n) (wwPrefM m) (wwPrefL L) i * winWinPrevComp (Qfix Xt Yt) i +
            winWinOutReps (wwPrefN n) (wwPrefL L) i * (Qfix Xt Yt i).complexity ≤
              wwPrefM m i / 4 := by
        intro i
        have hb : winWinPrevBits (wwPrefN n) (wwPrefM m) i = winWinPrevBits n m i.castSucc := by
          unfold winWinPrevBits; rw [hfilt_cast i, Finset.sum_map]; rfl
        have hN : winWinPrevN (wwPrefN n) i = winWinPrevN n i.castSucc := by
          unfold winWinPrevN; rw [hfilt_cast i, Finset.sum_map]; rfl
        have hC : winWinPrevComp (Qfix Xt Yt) i = winWinPrevComp Q i.castSucc := by
          unfold winWinPrevComp; rw [hfilt_cast i, Finset.sum_map]; rfl
        have htr : winWinTestReps (wwPrefN n) (wwPrefM m) (wwPrefL L) i =
            winWinTestReps n m L i.castSucc := by
          unfold winWinTestReps; rw [hb, hN]; rfl
        rw [hb, hC, htr]
        exact hcomp i.castSucc
      obtain ⟨X', Y', hX'Y'⟩ := winwin_list_lower_bound (wwPrefN n) (wwPrefM m) (wwPrefL L)
        (Qfix Xt Yt) (fun i => hn i.castSucc) (fun i => hL i.castSucc) (fun i => hm i.castSucc)
        hcomp'
      refine ⟨X', Y', fun i s hrel => ?_⟩
      have h := hX'Y' i s hrel
      have hhit : (Qfix Xt Yt i).hitProb X' Y' s =
          (Q i.castSucc).hitProb (wwSnoc n m X' Xt) (wwSnoc n m Y' Yt) s := by
        unfold RandListProtocol.hitProb; congr 3; ext r; simp [Qfix]
      rwa [hhit] at h
    by_contra hall
    push Not at hall
    have hP_solves := wwStep_solves n m L Q hn hIH hall
    have hP_comp : (wwStepProto n m L Q).complexity ≤ m (Fin.last t) / 4 := by
      rw [wwStepProto_complexity]; exact hcomp (Fin.last t)
    have hL2 : 1 ≤ 2 * L (Fin.last t) := by have := hL (Fin.last t); omega
    have hm2 : 20 * (2 * L (Fin.last t)) * n (Fin.last t) ≤ m (Fin.last t) := by
      rw [show 20 * (2 * L (Fin.last t)) * n (Fin.last t) =
        40 * L (Fin.last t) * n (Fin.last t) by ring]
      exact hm (Fin.last t)
    have hgt := theorem4_postBPP_list_lower_bound (hn (Fin.last t)) hL2 hm2
      (wwStepProto n m L Q) hP_solves
    omega

/-- **Theorem 6** (Sections 1.2 and 1.4, single-output pseudodeterministic BPP specialization):
for any `t` randomized single-output communication protocols `Q_0, ..., Q_{t-1}` sharing all `t`
instances of `XOR-Missing-String(n_i, m_i)` whose complexities satisfy the inductive growth bound,
there exists a joint input `(X, Y)` on which NO `Q_i` outputs any valid solution to
`XOR-Missing-String(n_i, m_i)` with probability `≥ 2 / 3`. -/
theorem theorem6_winwin_bpp_lower_bound {t : ℕ} (n m : Fin t → ℕ)
    (Q : ∀ i : Fin t,
      RandListProtocol (MultiXorInput n m) (MultiXorInput n m) (BitString (n i)) 1)
    (hn : ∀ i, 1 ≤ n i)
    (hm : ∀ i, 40 * n i ≤ m i)
    (hcomp : ∀ i, winWinPrevBits n m i +
      winWinTestReps n m (fun _ => 1) i * winWinPrevComp Q i +
      winWinOutReps n (fun _ => 1) i * (Q i).complexity ≤ m i / 4) :
    ∃ (X Y : MultiXorInput n m),
      ∀ (i : Fin t) (s : BitString (n i)),
        (xorMissingString (n i) (m i)).rel (X i) (Y i) s →
        (Q i).hitProb X Y s < (2 : ℝ) / 3 := by
  obtain ⟨X, Y, hXY⟩ := winwin_list_lower_bound n m (fun _ => 1) Q hn (fun _ => le_rfl)
    (fun i => by simpa using hm i) hcomp
  exact ⟨X, Y, fun i s hrel => lt_of_le_of_lt (hXY i s hrel) (winWinThreshold_lt_two_thirds t)⟩

end Papers.lipics_itcs_2026_37
