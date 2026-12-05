module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dildar Ali, Abishek Salaria, Ansh Jasrotia,
   Suman Banerjee, "Tag-specific Regret Minimization Problem in Outdoor Advertising",
   arXiv:2603.06405, https://arxiv.org/abs/2603.06405. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.PCP.Approximation.SetCover.ApproxReduction
public import Papers.arxiv_2603_06405.Model
public import Papers.arxiv_2603_06405.N3DMHardness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# NP-Hardness and Inapproximability of TRMOA (Theorem 1)

This module formalizes Section 3.3 (**Theorem 1**, `main.tex:333–346`) of
Dildar Ali, Abishek Salaria, Ansh Jasrotia, and Suman Banerjee,
*Tag-specific Regret Minimization Problem in Outdoor Advertising* (`arXiv:2603.06405`):
TRMOA is unconditionally `NP`-hard and `NP`-hard to approximate within any factor (in particular,
any constant factor `τ`), proved by an exact polynomial-time reduction from `N3DM` using the paper's
base-3 offset construction `c + w_i, 3c + w_j, 9c + w_k` and target `σ = b + 13c`.

## Main definitions

* `Papers.arxiv_2603_06405.TRMOAInstance`, `encTRMOA`, `TRMOAAlloc`, `encTRMOAAlloc`:
  computational representation and binary/unary encoding of finite rational TRMOA instances and
  slot allocations, wired directly to `TRMOAModel` from `Model.lean`.
* `Papers.arxiv_2603_06405.minTRMOA`: `Cslib.Complexity.MinOptProblem` view of TRMOA.
* `Papers.arxiv_2603_06405.TRMOAZeroRegret`, `TRMOADecision`, `trmoaZeroPosGap`:
  zero-regret decision problem, rational-threshold decision problem, and zero-vs-positive gap
  promise problem for TRMOA.
* `Papers.arxiv_2603_06405.n3dmToTRMOA`: polynomial-time reduction from `N3DM` to TRMOA.
* `Papers.arxiv_2603_06405.n3dmUnscaledModel`: literal unscaled disjoint-user realization from
  Theorem 1 Step 3.

## Main results

* `Papers.arxiv_2603_06405.base3_matching_uniqueness`: base-3 coefficient dominance forcing each
  advertiser to select exactly one slot from each of `D_1, D_2, D_3`.
* `Papers.arxiv_2603_06405.n3dmToTRMOA_zeroRegret_iff`:
  `x ∈ N3DM ↔ n3dmToTRMOA x ∈ TRMOAZeroRegret`.
* `Papers.arxiv_2603_06405.trmoaZeroRegret_npHard`, `trmoaDecision_npHard`, and
  `trmoaZeroPosGap_npHard`: TRMOA decision and zero-vs-positive gap hardness (Theorem 1).
-/

public section

namespace Papers.arxiv_2603_06405

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Finset

private theorem list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-! ## Base-3 Coefficient Dominance (Theorem 1 Core Combinatorial Lemma) -/

/-- Base-3 coefficient dominance across `n` advertisers: if nonnegative slot counts
`a1 i, a2 i, a3 i` satisfy `a1 i + 3 * a2 i + 9 * a3 i = 13` for each advertiser `i : Fin n` and
the first two pools `D_1, D_2` each have total supply at most `n`, then every advertiser takes
exactly one slot from each of `D_1, D_2, D_3`. -/
theorem base3_matching_uniqueness {n : ℕ} {a1 a2 a3 : Fin n → ℕ}
    (heq : ∀ i : Fin n, a1 i + 3 * a2 i + 9 * a3 i = 13)
    (h1 : ∑ i : Fin n, a1 i ≤ n)
    (h2 : ∑ i : Fin n, a2 i ≤ n) :
    ∀ i : Fin n, a1 i = 1 ∧ a2 i = 1 ∧ a3 i = 1 := by
  have ha1_ge : ∀ i : Fin n, 1 ≤ a1 i := fun i => by
    have := heq i; omega
  have ha1_eq : ∀ i : Fin n, a1 i = 1 := by
    have hsum_ge : n ≤ ∑ i : Fin n, a1 i := by
      calc n = ∑ _i : Fin n, (1 : ℕ) := by simp
        _ ≤ ∑ i : Fin n, a1 i := Finset.sum_le_sum fun i _ => ha1_ge i
    have hsum_eq : ∑ i : Fin n, a1 i = ∑ _i : Fin n, (1 : ℕ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      omega
    intro i
    by_contra hne
    have hgt : 1 < a1 i := by have := ha1_ge i; omega
    have hlt : ∑ _j : Fin n, (1 : ℕ) < ∑ j : Fin n, a1 j :=
      Finset.sum_lt_sum (fun j _ => ha1_ge j) ⟨i, Finset.mem_univ i, hgt⟩
    omega
  have ha2_ge : ∀ i : Fin n, 1 ≤ a2 i := fun i => by
    have := heq i; have := ha1_eq i; omega
  have ha2_eq : ∀ i : Fin n, a2 i = 1 := by
    have hsum_ge : n ≤ ∑ i : Fin n, a2 i := by
      calc n = ∑ _i : Fin n, (1 : ℕ) := by simp
        _ ≤ ∑ i : Fin n, a2 i := Finset.sum_le_sum fun i _ => ha2_ge i
    have hsum_eq : ∑ i : Fin n, a2 i = ∑ _i : Fin n, (1 : ℕ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      omega
    intro i
    by_contra hne
    have hgt : 1 < a2 i := by have := ha2_ge i; omega
    have hlt : ∑ _j : Fin n, (1 : ℕ) < ∑ j : Fin n, a2 j :=
      Finset.sum_lt_sum (fun j _ => ha2_ge j) ⟨i, Finset.mem_univ i, hgt⟩
    omega
  intro i
  have h1i := ha1_eq i
  have h2i := ha2_eq i
  have hi := heq i
  exact ⟨h1i, h2i, by omega⟩

/-! ## Computational TRMOA Instance, Encoding, and `MinOptProblem` -/

/-- A finite rational computational instance of the **TRMOA** problem (Definitions 1–7):
`numSlots` billboard slots, `numUsers` distinct users, `numTags` tags, sparse rational user-slot-tag
influence probabilities `probEntries` of the form `((u, b), (t, p))`, advertiser tag lists
`advTags`, advertiser influence demands `demands`, advertiser payments `payments`, and unsatisfied
penalty ratio `delta`. -/
@[ext]
structure TRMOAInstance where
  /-- Number of billboard slots `|ℬ𝒮|`. -/
  numSlots : ℕ
  /-- Number of distinct users `|𝒰|`. -/
  numUsers : ℕ
  /-- Number of tags `|𝒯|`. -/
  numTags : ℕ
  /-- Sparse table of nonzero probabilities `((u, b), (t, p))` representing `Pr(u, b | t) = p`. -/
  probEntries : List ((ℕ × ℕ) × (ℕ × ℚ))
  /-- Tag list `𝒯_i` of each advertiser `a_i`. -/
  advTags : List (List ℕ)
  /-- Influence demand `σ_i` of each advertiser `a_i`. -/
  demands : List ℚ
  /-- Payment `L_i` of each advertiser `a_i`. -/
  payments : List ℚ
  /-- Unsatisfied penalty ratio `δ`. -/
  delta : ℚ
  deriving DecidableEq, Repr

/-- Tuple representation of a `TRMOAInstance` for bitstring encoding. -/
def TRMOAInstance.toTuple (x : TRMOAInstance) :
    ℕ × (ℕ × (ℕ × (List ((ℕ × ℕ) × (ℕ × ℚ)) × (List (List ℕ) × (List ℚ × (List ℚ × ℚ)))))) :=
  (x.numSlots, (x.numUsers, (x.numTags, (x.probEntries,
    (x.advTags, (x.demands, (x.payments, x.delta)))))))

/-- Inverse of `TRMOAInstance.toTuple`. -/
def TRMOAInstance.ofTuple
    (p : ℕ × (ℕ × (ℕ × (List ((ℕ × ℕ) × (ℕ × ℚ)) × (List (List ℕ) × (List ℚ × (List ℚ × ℚ))))))) :
    TRMOAInstance :=
  ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2⟩

/-- Bitstring encoding of `TRMOAInstance` (unary slot/user/tag counts and indices, binary rational
probabilities, demands, payments, and penalty ratio). -/
def encTRMOA : TRMOAInstance ↪ List Bool :=
  let encProb := encList (encPair (encPair encUnary encUnary) (encPair encUnary encRat))
  let encTup :=
    encPair encUnary (encPair encUnary (encPair encUnary
      (encPair encProb (encPair (encList (encList encUnary))
        (encPair (encList encRat) (encPair (encList encRat) encRat))))))
  ⟨fun x => encTup x.toTuple, fun x y h => by
    have h' := encTup.injective h
    cases x; cases y
    simp only [TRMOAInstance.toTuple, Prod.mk.injEq] at h'
    rcases h' with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    rw [h1, h2, h3, h4, h5, h6, h7, h8]⟩

/-- A computational slot allocation assigns to each advertiser a list of billboard slot indices. -/
abbrev TRMOAAlloc : Type := List (List ℕ)

/-- Bitstring encoding of `TRMOAAlloc`. -/
def encTRMOAAlloc : TRMOAAlloc ↪ List Bool :=
  encList (encList encUnary)

/-- Sparse table lookup for `Pr(u, b | t)` (returning the first matching entry, or `0`). -/
def probLookup (entries : List ((ℕ × ℕ) × (ℕ × ℚ))) (u b t : ℕ) : ℚ :=
  match entries with
  | [] => 0
  | ((u', b'), (t', p)) :: rest =>
    if u' = u ∧ b' = b ∧ t' = t then p else probLookup rest u b t

/-- Interpret any computational `TRMOAInstance` directly as a `TRMOAModel` from `Model.lean`,
combining single-tag probabilities via Definition 2 (`unionProb`). -/
def TRMOAInstance.toModel (x : TRMOAInstance) :
    TRMOAModel (Fin x.numUsers) (Fin x.numSlots) (Fin x.numTags) (Fin x.demands.length) where
  users := Finset.univ
  slots := Finset.univ
  advertisers := Finset.univ
  prob u b T' := unionProb (fun t : Fin x.numTags => (probLookup x.probEntries u.1 b.1 t.1 : ℝ)) T'
  advTags a :=
    ((x.advTags.getD a.1 []).filterMap fun t =>
      if h : t < x.numTags then some ⟨t, h⟩ else none).toFinset
  demand a := (x.demands[a] : ℝ)
  payment a := (x.payments.getD a.1 0 : ℝ)
  delta := (x.delta : ℝ)

/-- Validity predicate for `TRMOAInstance`: matching advertiser list lengths and `IsWellPosed`
probabilities, positive demands, positive payments, and `δ ∈ [0, 1]`. -/
def TRMOAInstance.IsValid (x : TRMOAInstance) : Prop :=
  x.payments.length = x.demands.length ∧
    x.advTags.length = x.demands.length ∧
    x.toModel.IsWellPosed

/-- Convert a computational allocation `alloc : TRMOAAlloc` into a Finset allocation for
`x.toModel`. -/
def TRMOAInstance.allocToFinset (x : TRMOAInstance) (alloc : TRMOAAlloc) :
    Fin x.demands.length → Finset (Fin x.numSlots) := fun a =>
  ((alloc.getD a.1 []).filterMap fun s =>
    if h : s < x.numSlots then some ⟨s, h⟩ else none).toFinset

/-- Feasibility predicate for `TRMOAAlloc`: one list per advertiser, all slot indices in bounds,
and pairwise disjoint across distinct advertisers. -/
def TRMOAInstance.IsValidAlloc (x : TRMOAInstance) (alloc : TRMOAAlloc) : Prop :=
  ∃ hlen : alloc.length = x.demands.length,
    (∀ a : Fin x.demands.length, ∀ s ∈ alloc[a.1]'(by rw [hlen]; exact a.2), s < x.numSlots) ∧
    (∀ a₁ a₂ : Fin x.demands.length, a₁ ≠ a₂ →
      ∀ s, s ∈ alloc[a₁.1]'(by rw [hlen]; exact a₁.2) →
        s ∉ alloc[a₂.1]'(by rw [hlen]; exact a₂.2))

/-- Total regret of a computational allocation `alloc` on `x` (Definition 6). -/
noncomputable def TRMOAInstance.allocRegret (x : TRMOAInstance) (alloc : TRMOAAlloc) : ℝ :=
  x.toModel.totalRegret (x.allocToFinset alloc)

/-- Optimal total regret of `x` over all pairwise-disjoint allocations (Definition 7). -/
noncomputable def TRMOAInstance.optRegret (x : TRMOAInstance) : ℝ :=
  x.toModel.optRegret

/-- Every feasible `TRMOAAlloc` induces a pairwise-disjoint allocation in `x.toModel`. -/
theorem TRMOAInstance.isDisjointAllocation_allocToFinset {x : TRMOAInstance} {alloc : TRMOAAlloc}
    (h : x.IsValidAlloc alloc) :
    x.toModel.IsDisjointAllocation (x.allocToFinset alloc) := by
  obtain ⟨hlen, -, hdisj⟩ := h
  refine (TRMOAModel.isDisjointAllocation_iff _ _).mpr
    ⟨fun _ _ => Finset.subset_univ _, fun a₁ _ a₂ _ hne => ?_⟩
  dsimp only
  rw [Finset.disjoint_left]
  intro s hs1 hs2
  simp only [TRMOAInstance.allocToFinset, List.mem_toFinset, List.mem_filterMap,
    Option.dite_none_right_eq_some, Option.some.injEq] at hs1 hs2
  obtain ⟨s₁, hs₁_mem, _, hs₁_eq⟩ := hs1
  obtain ⟨s₂, hs₂_mem, _, hs₂_eq⟩ := hs2
  have h1 : s₁ = s.1 := congrArg Fin.val hs₁_eq
  have h2 : s₂ = s.1 := congrArg Fin.val hs₂_eq
  rw [list_getD_eq_getElem _ _ (by rw [hlen]; exact a₁.2)] at hs₁_mem
  rw [list_getD_eq_getElem _ _ (by rw [hlen]; exact a₂.2)] at hs₂_mem
  exact hdisj a₁ a₂ hne s.1 (h1 ▸ hs₁_mem) (h2 ▸ hs₂_mem)

/-- Every pairwise-disjoint Finset allocation on `x.toModel` is represented by a valid
`TRMOAAlloc` with identical slot sets. -/
theorem TRMOAInstance.exists_validAlloc_of_disjoint {x : TRMOAInstance}
    {W : Fin x.demands.length → Finset (Fin x.numSlots)}
    (hW : x.toModel.IsDisjointAllocation W) :
    ∃ alloc : TRMOAAlloc, x.IsValidAlloc alloc ∧ x.allocToFinset alloc = W := by
  have hW' := (TRMOAModel.isDisjointAllocation_iff _ _).mp hW
  let alloc : TRMOAAlloc :=
    (List.finRange x.demands.length).map fun a => (W a).toList.map Fin.val
  have hlen : alloc.length = x.demands.length := by simp [alloc]
  have hget : ∀ a : Fin x.demands.length,
      alloc[a.1]'(by rw [hlen]; exact a.2) = (W a).toList.map Fin.val := fun a => by
    simp [alloc]
  have hvalid : x.IsValidAlloc alloc := by
    refine ⟨hlen, fun a s hs => ?_, fun a₁ a₂ hne s hs1 hs2 => ?_⟩
    · rw [hget a, List.mem_map] at hs
      obtain ⟨s', -, rfl⟩ := hs
      exact s'.2
    · rw [hget a₁, List.mem_map] at hs1
      rw [hget a₂, List.mem_map] at hs2
      obtain ⟨s₁, hs₁, rfl⟩ := hs1
      obtain ⟨s₂, hs₂, heq⟩ := hs2
      have hs_eq : s₁ = s₂ := Fin.ext heq.symm
      subst hs_eq
      exact Finset.disjoint_left.mp (hW'.2 (Finset.mem_univ a₁) (Finset.mem_univ a₂) hne)
        (Finset.mem_toList.mp hs₁) (Finset.mem_toList.mp hs₂)
  refine ⟨alloc, hvalid, funext fun a => Finset.ext fun s => ?_⟩
  simp only [TRMOAInstance.allocToFinset, List.mem_toFinset, List.mem_filterMap,
    Option.dite_none_right_eq_some, Option.some.injEq]
  rw [list_getD_eq_getElem _ _ (by rw [hlen]; exact a.2), hget a]
  constructor
  · rintro ⟨s₀, hs, _, heq1⟩
    rw [List.mem_map] at hs
    obtain ⟨s', hs', heq2⟩ := hs
    have heq' : s' = s := Fin.ext (heq2.trans (by simpa using congrArg Fin.val heq1))
    exact heq' ▸ Finset.mem_toList.mp hs'
  · intro hs
    exact ⟨s.1, List.mem_map.mpr ⟨s, Finset.mem_toList.mpr hs, rfl⟩, s.2, rfl⟩

/-- `Cslib.Complexity.MinOptProblem` formulation of TRMOA (Definition 7). -/
noncomputable def minTRMOA : MinOptProblem TRMOAInstance TRMOAAlloc where
  IsValid := TRMOAInstance.IsValid
  Feasible := TRMOAInstance.IsValidAlloc
  cost := TRMOAInstance.allocRegret
  opt := TRMOAInstance.optRegret
  opt_le x alloc _ hfeas :=
    x.toModel.optRegret_le (x.isDisjointAllocation_allocToFinset hfeas)
  exists_opt x _ := by
    obtain ⟨W, hW, hopt⟩ := x.toModel.exists_optimal_allocation
    obtain ⟨alloc, hvalid, heq⟩ := x.exists_validAlloc_of_disjoint hW
    exact ⟨alloc, hvalid, by
      simp [TRMOAInstance.allocRegret, TRMOAInstance.optRegret, heq, hopt.1]⟩

/-- Zero-regret decision problem for TRMOA: well-posed instances admitting a zero-regret
pairwise-disjoint allocation. -/
def TRMOAZeroRegret : Set TRMOAInstance :=
  {x | x.IsValid ∧ x.optRegret = 0}

/-- Threshold decision problem for TRMOA: well-posed instances `(x, B)` admitting a
pairwise-disjoint allocation of total regret at most `B`. -/
def TRMOADecision : Set (TRMOAInstance × ℚ) :=
  {p | p.1.IsValid ∧ p.1.optRegret ≤ (p.2 : ℝ)}

/-- Zero-vs-positive optimal-regret promise problem for TRMOA: `yes` instances have `optRegret = 0`,
while `no` instances have strictly positive `optRegret > 0`. -/
noncomputable def trmoaZeroPosGap : PromiseProblem TRMOAInstance where
  yes := {x | x.IsValid ∧ x.optRegret = 0}
  no := {x | x.IsValid ∧ 0 < x.optRegret}
  disjoint := Set.disjoint_left.mpr fun _ h1 h2 => by linarith [h1.2, h2.2]

/-! ## Polynomial-Time Reduction `N3DM → TRMOA` (Theorem 1) -/

/-- Syntax and necessary-sum check on an `N3DMInstance`: `|Y| = |X|`, `|Z| = |X|`, and
`∑ X + ∑ Y + ∑ Z = |X| * target`. -/
def validN3DM (x : N3DMInstance) : Bool :=
  (x.ys.length == x.xs.length) &&
    (x.zs.length == x.xs.length) &&
    (x.xs.sum + x.ys.sum + x.zs.sum == x.xs.length * x.target)

/-- Base-3 offset constant `c = ∑ X + ∑ Y + ∑ Z + 1` in Theorem 1 (`main.tex:338`). -/
def n3dmConst (x : N3DMInstance) : ℕ :=
  x.xs.sum + x.ys.sum + x.zs.sum + 1

/-- Unscaled integer weight of slot `s ∈ {0, …, 3n - 1}` in Theorem 1 (`main.tex:338`):
`c + x_i` on `D_1 = [0, n)`, `3c + y_j` on `D_2 = [n, 2n)`, and `9c + z_k` on `D_3 = [2n, 3n)`. -/
def n3dmSlotWeight (x : N3DMInstance) (s : ℕ) : ℕ :=
  let n := x.xs.length
  let c := n3dmConst x
  if s < n then c + x.xs.getD s 0
  else if s < 2 * n then 3 * c + x.ys.getD (s - n) 0
  else 9 * c + x.zs.getD (s - 2 * n) 0

/-- Fixed valid negative TRMOA instance (`0` slots, `1` advertiser with demand `1`, payment `1`,
`δ = 1/2`), whose optimal regret is strictly positive (`1`). -/
def trmoaNoInstance : TRMOAInstance :=
  ⟨0, 0, 1, [], [[0]], [1], [1], 1 / 2⟩

/-- Polynomial-time reduction from `N3DM` to `TRMOA` (Theorem 1): valid instances map to `3n`
billboard slots with `3n` disjoint unit-slot users having scaled rational probabilities
`n3dmSlotWeight x s / (10 * c) ∈ (0, 1)`, `n` identical advertisers with demand
`(13 * c + x.target) / (10 * c)`, payment `1`, and `δ = 1/2`. -/
def n3dmToTRMOA (x : N3DMInstance) : TRMOAInstance :=
  if validN3DM x then
    let n := x.xs.length
    let c := n3dmConst x
    let M : ℚ := ((10 * c : ℕ) : ℚ)
    let probs := (List.range (3 * n)).map fun s =>
      ((s, s), (0, (n3dmSlotWeight x s : ℚ) / M))
    let tags := List.replicate n [0]
    let targetQ : ℚ := ((13 * c + x.target : ℕ) : ℚ) / M
    let demands := List.replicate n targetQ
    let payments := List.replicate n (1 : ℚ)
    ⟨3 * n, 3 * n, 1, probs, tags, demands, payments, 1 / 2⟩
  else
    trmoaNoInstance

/-! ### Polynomial-time computability of `n3dmToTRMOA` -/

private theorem computableInPolyTime_ofTupleTRMOA :
    ComputableInPolyTime TRMOAInstance.ofTuple
      (encPair encUnary (encPair encUnary (encPair encUnary
        (encPair (encList (encPair (encPair encUnary encUnary) (encPair encUnary encRat)))
          (encPair (encList (encList encUnary))
            (encPair (encList encRat) (encPair (encList encRat) encRat)))))))
      encTRMOA :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Validity of `validN3DM` is computable in multi-tape polynomial time. -/
theorem computableInPolyTime_validN3DM :
    ComputableInPolyTime validN3DM encN3DM encBool := by
  have hnx : ComputableInPolyTime (fun x : N3DMInstance => x.xs.length) encN3DM encUnary := by
    fun_prop
  have hny : ComputableInPolyTime (fun x : N3DMInstance => x.ys.length) encN3DM encUnary := by
    fun_prop
  have hnz : ComputableInPolyTime (fun x : N3DMInstance => x.zs.length) encN3DM encUnary := by
    fun_prop
  have hlen1 : ComputableInPolyTime (fun x : N3DMInstance => x.ys.length == x.xs.length)
      encN3DM encBool := ComputableInPolyTime.unary_beq hny hnx
  have hlen2 : ComputableInPolyTime (fun x : N3DMInstance => x.zs.length == x.xs.length)
      encN3DM encBool := ComputableInPolyTime.unary_beq hnz hnx
  have hsx : ComputableInPolyTime (fun x : N3DMInstance => x.xs.sum) encN3DM encNat :=
    ComputableInPolyTime.binary_sum.comp computableInPolyTime_xsN3DM
  have hsy : ComputableInPolyTime (fun x : N3DMInstance => x.ys.sum) encN3DM encNat :=
    ComputableInPolyTime.binary_sum.comp computableInPolyTime_ysN3DM
  have hsz : ComputableInPolyTime (fun x : N3DMInstance => x.zs.sum) encN3DM encNat :=
    ComputableInPolyTime.binary_sum.comp computableInPolyTime_zsN3DM
  have hsum : ComputableInPolyTime (fun x : N3DMInstance => x.xs.sum + x.ys.sum + x.zs.sum)
      encN3DM encNat :=
    ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_add' hsx hsy) hsz
  have hnx_bin : ComputableInPolyTime (fun x : N3DMInstance => x.xs.length) encN3DM encNat :=
    ComputableInPolyTime.unary_to_binary.comp hnx
  have hrhs : ComputableInPolyTime (fun x : N3DMInstance => x.xs.length * x.target)
      encN3DM encNat :=
    ComputableInPolyTime.binary_mul' hnx_bin computableInPolyTime_targetN3DM
  have hsum_eq : ComputableInPolyTime
      (fun x : N3DMInstance => x.xs.sum + x.ys.sum + x.zs.sum == x.xs.length * x.target)
      encN3DM encBool :=
    ComputableInPolyTime.beq hsum hrhs
  unfold validN3DM
  fun_prop

/-- `n3dmConst` is computable in multi-tape polynomial time. -/
theorem computableInPolyTime_n3dmConst :
    ComputableInPolyTime n3dmConst encN3DM encNat := by
  have hsx : ComputableInPolyTime (fun x : N3DMInstance => x.xs.sum) encN3DM encNat :=
    ComputableInPolyTime.binary_sum.comp computableInPolyTime_xsN3DM
  have hsy : ComputableInPolyTime (fun x : N3DMInstance => x.ys.sum) encN3DM encNat :=
    ComputableInPolyTime.binary_sum.comp computableInPolyTime_ysN3DM
  have hsz : ComputableInPolyTime (fun x : N3DMInstance => x.zs.sum) encN3DM encNat :=
    ComputableInPolyTime.binary_sum.comp computableInPolyTime_zsN3DM
  unfold n3dmConst
  exact ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_add' hsx hsy) hsz) (.const 1)

/-- `n3dmSlotWeight` is computable in multi-tape polynomial time. -/
theorem computableInPolyTime_n3dmSlotWeight :
    ComputableInPolyTime (fun p : N3DMInstance × ℕ => n3dmSlotWeight p.1 p.2)
      (encPair encN3DM encUnary) encNat := by
  have hc : ComputableInPolyTime (fun p : N3DMInstance × ℕ => n3dmConst p.1)
      (encPair encN3DM encUnary) encNat :=
    computableInPolyTime_n3dmConst.comp (ComputableInPolyTime.fst _ _)
  have hxs : ComputableInPolyTime (fun p : N3DMInstance × ℕ => p.1.xs)
      (encPair encN3DM encUnary) (encList encNat) :=
    computableInPolyTime_xsN3DM.comp (ComputableInPolyTime.fst _ _)
  have hys : ComputableInPolyTime (fun p : N3DMInstance × ℕ => p.1.ys)
      (encPair encN3DM encUnary) (encList encNat) :=
    computableInPolyTime_ysN3DM.comp (ComputableInPolyTime.fst _ _)
  have hzs : ComputableInPolyTime (fun p : N3DMInstance × ℕ => p.1.zs)
      (encPair encN3DM encUnary) (encList encNat) :=
    computableInPolyTime_zsN3DM.comp (ComputableInPolyTime.fst _ _)
  have hn : ComputableInPolyTime (fun p : N3DMInstance × ℕ => p.1.xs.length)
      (encPair encN3DM encUnary) encUnary := by fun_prop
  have hs : ComputableInPolyTime (fun p : N3DMInstance × ℕ => p.2)
      (encPair encN3DM encUnary) encUnary := ComputableInPolyTime.snd _ _
  have hcond1 : ComputableInPolyTime (fun p : N3DMInstance × ℕ => decide (p.2 < p.1.xs.length))
      (encPair encN3DM encUnary) encBool :=
    ComputableInPolyTime.unary_lt' hs hn
  have hcond2 : ComputableInPolyTime (fun p : N3DMInstance × ℕ => decide (p.2 < 2 * p.1.xs.length))
      (encPair encN3DM encUnary) encBool :=
    ComputableInPolyTime.unary_lt' hs (by fun_prop)
  have hget1 : ComputableInPolyTime (fun p : N3DMInstance × ℕ => p.1.xs.getD p.2 0)
      (encPair encN3DM encUnary) encNat :=
    ComputableInPolyTime.listGetDWithInput hxs hs 0
  have hget2 : ComputableInPolyTime
      (fun p : N3DMInstance × ℕ => p.1.ys.getD (p.2 - p.1.xs.length) 0)
      (encPair encN3DM encUnary) encNat :=
    ComputableInPolyTime.listGetDWithInput hys (ComputableInPolyTime.unary_sub' hs hn) 0
  have hget3 : ComputableInPolyTime
      (fun p : N3DMInstance × ℕ => p.1.zs.getD (p.2 - 2 * p.1.xs.length) 0)
      (encPair encN3DM encUnary) encNat :=
    ComputableInPolyTime.listGetDWithInput hzs (ComputableInPolyTime.unary_sub' hs (by fun_prop)) 0
  have hb1 := ComputableInPolyTime.binary_add' hc hget1
  have hb2 := ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (.const 3) hc) hget2
  have hb3 := ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (.const 9) hc) hget3
  have hinner := ComputableInPolyTime.ite' hcond2 hb2 hb3
  unfold n3dmSlotWeight
  simpa only [decide_eq_true_eq] using ComputableInPolyTime.ite' hcond1 hb1 hinner

/-- The reduction `n3dmToTRMOA` is computable in multi-tape polynomial time. -/
theorem computableInPolyTime_n3dmToTRMOA :
    ComputableInPolyTime n3dmToTRMOA encN3DM encTRMOA := by
  have hn : ComputableInPolyTime (fun x : N3DMInstance => x.xs.length) encN3DM encUnary := by
    fun_prop
  have h3n : ComputableInPolyTime (fun x : N3DMInstance => 3 * x.xs.length) encN3DM encUnary := by
    fun_prop
  have hrange3n : ComputableInPolyTime (fun x : N3DMInstance => List.range (3 * x.xs.length))
      encN3DM (encList encUnary) := by fun_prop
  have hM : ComputableInPolyTime (fun x : N3DMInstance => ((10 * n3dmConst x : ℕ) : ℚ))
      encN3DM encRat :=
    ComputableInPolyTime.rat_natCast.comp
      (ComputableInPolyTime.binary_mul' (.const 10) computableInPolyTime_n3dmConst)
  have hM_P : ComputableInPolyTime
      (fun p : N3DMInstance × ℕ => ((10 * n3dmConst p.1 : ℕ) : ℚ))
      (encPair encN3DM encUnary) encRat :=
    hM.comp (ComputableInPolyTime.fst _ _)
  have hwQ : ComputableInPolyTime
      (fun p : N3DMInstance × ℕ => (n3dmSlotWeight p.1 p.2 : ℚ) / ((10 * n3dmConst p.1 : ℕ) : ℚ))
      (encPair encN3DM encUnary) encRat :=
    ComputableInPolyTime.rat_div'
      (ComputableInPolyTime.rat_natCast.comp computableInPolyTime_n3dmSlotWeight) hM_P
  have hs_P : ComputableInPolyTime (fun p : N3DMInstance × ℕ => p.2)
      (encPair encN3DM encUnary) encUnary := ComputableInPolyTime.snd _ _
  have h0_P : ComputableInPolyTime (fun _ : N3DMInstance × ℕ => (0 : ℕ))
      (encPair encN3DM encUnary) encUnary := ComputableInPolyTime.const 0
  have hentry : ComputableInPolyTime
      (fun p : N3DMInstance × ℕ =>
        ((p.2, p.2), (0, (n3dmSlotWeight p.1 p.2 : ℚ) / ((10 * n3dmConst p.1 : ℕ) : ℚ))))
      (encPair encN3DM encUnary)
      (encPair (encPair encUnary encUnary) (encPair encUnary encRat)) :=
    (hs_P.prod hs_P).prod (h0_P.prod hwQ)
  have hprobs := ComputableInPolyTime.mapWithInput
    (f := fun (x : N3DMInstance) (s : ℕ) =>
      ((s, s), (0, (n3dmSlotWeight x s : ℚ) / ((10 * n3dmConst x : ℕ) : ℚ))))
    hrange3n hentry
  have htags : ComputableInPolyTime (fun x : N3DMInstance => List.replicate x.xs.length [0])
      encN3DM (encList (encList encUnary)) :=
    ComputableInPolyTime.replicate hn (.const [0])
  have htargetNum : ComputableInPolyTime
      (fun x : N3DMInstance => 13 * n3dmConst x + x.target) encN3DM encNat :=
    ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' (.const 13) computableInPolyTime_n3dmConst)
      computableInPolyTime_targetN3DM
  have htargetQ : ComputableInPolyTime
      (fun x : N3DMInstance =>
        ((13 * n3dmConst x + x.target : ℕ) : ℚ) / ((10 * n3dmConst x : ℕ) : ℚ))
      encN3DM encRat :=
    ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_natCast.comp htargetNum) hM
  have hdemands : ComputableInPolyTime
      (fun x : N3DMInstance =>
        List.replicate x.xs.length
          (((13 * n3dmConst x + x.target : ℕ) : ℚ) / ((10 * n3dmConst x : ℕ) : ℚ)))
      encN3DM (encList encRat) :=
    ComputableInPolyTime.replicate hn htargetQ
  have hpayments : ComputableInPolyTime
      (fun x : N3DMInstance => List.replicate x.xs.length (1 : ℚ))
      encN3DM (encList encRat) :=
    ComputableInPolyTime.replicate hn (.const 1)
  have h1_u : ComputableInPolyTime (fun _ : N3DMInstance => (1 : ℕ)) encN3DM encUnary :=
    ComputableInPolyTime.const 1
  have hhalf : ComputableInPolyTime (fun _ : N3DMInstance => (1 / 2 : ℚ)) encN3DM encRat :=
    ComputableInPolyTime.const (1 / 2 : ℚ)
  have htup := h3n.prod (h3n.prod (h1_u.prod
    (hprobs.prod (htags.prod (hdemands.prod (hpayments.prod hhalf))))))
  have hmain := computableInPolyTime_ofTupleTRMOA.comp htup
  unfold n3dmToTRMOA
  simpa only [Function.comp_apply, TRMOAInstance.ofTuple] using
    ComputableInPolyTime.ite' computableInPolyTime_validN3DM hmain (.const trmoaNoInstance)

/-! ### Correctness of `n3dmToTRMOA` -/

private theorem probLookup_map_diag {m : ℕ} (f : ℕ → ℚ) (u b t : ℕ) :
    probLookup ((List.range m).map fun s => ((s, s), (0, f s))) u b t =
      if u = b ∧ t = 0 ∧ u < m then f u else 0 := by
  have haux : ∀ L : List ℕ,
      probLookup (L.map fun s => ((s, s), (0, f s))) u b t =
        if u = b ∧ t = 0 ∧ u ∈ L then f u else 0 := by
    intro L
    induction L with
    | nil => simp [probLookup]
    | cons a rest ih =>
      simp only [List.map_cons, probLookup, ih, List.mem_cons]
      by_cases ha : a = u ∧ a = b ∧ 0 = t
      · rcases ha with ⟨rfl, rfl, rfl⟩
        simp
      · rw [ite_eq_right ha]
        by_cases h1 : u = b ∧ t = 0 ∧ (u = a ∨ u ∈ rest)
        · rcases h1 with ⟨rfl, rfl, hmem⟩
          rcases hmem with rfl | hrest
          · exact absurd ⟨rfl, rfl, rfl⟩ ha
          · simp [hrest]
        · rw [ite_eq_right h1]
          rw [ite_eq_right]
          rintro ⟨rfl, rfl, hrest⟩
          exact h1 ⟨rfl, rfl, Or.inr hrest⟩
  simpa [List.mem_range] using haux (List.range m)

/-- Every positive `N3DM` instance satisfies `validN3DM x = true`. -/
theorem validN3DM_of_mem {x : N3DMInstance} (hx : x ∈ N3DM) : validN3DM x = true := by
  obtain ⟨hy, hz, hsum⟩ := N3DM.sum_eq hx
  simp [validN3DM, hy, hz, hsum]

/-- `n3dmConst x` is always strictly positive (`≥ 1`). -/
theorem n3dmConst_pos (x : N3DMInstance) : 0 < n3dmConst x := by
  unfold n3dmConst; omega

private theorem n3dmSlotWeight_lt_ten_mul_const {x : N3DMInstance}
    (hv : validN3DM x = true) {s : ℕ} (hs : s < 3 * x.xs.length) :
    0 < n3dmSlotWeight x s ∧ n3dmSlotWeight x s < 10 * n3dmConst x := by
  have hv' := hv
  simp only [validN3DM, Bool.and_eq_true, beq_iff_eq] at hv'
  obtain ⟨⟨hy, hz⟩, _⟩ := hv'
  unfold n3dmSlotWeight n3dmConst
  dsimp only
  split_ifs with h1 h2
  · have hmem : x.xs.getD s 0 ∈ x.xs := by
      rw [list_getD_eq_getElem _ _ h1]; exact List.getElem_mem h1
    have hle : x.xs.getD s 0 ≤ x.xs.sum := List.le_sum_of_mem hmem
    omega
  · have hidx : s - x.xs.length < x.ys.length := by omega
    have hmem : x.ys.getD (s - x.xs.length) 0 ∈ x.ys := by
      rw [list_getD_eq_getElem _ _ hidx]; exact List.getElem_mem hidx
    have hle : x.ys.getD (s - x.xs.length) 0 ≤ x.ys.sum := List.le_sum_of_mem hmem
    omega
  · have hidx : s - 2 * x.xs.length < x.zs.length := by omega
    have hmem : x.zs.getD (s - 2 * x.xs.length) 0 ∈ x.zs := by
      rw [list_getD_eq_getElem _ _ hidx]; exact List.getElem_mem hidx
    have hle : x.zs.getD (s - 2 * x.xs.length) 0 ≤ x.zs.sum := List.le_sum_of_mem hmem
    omega

/-- `trmoaNoInstance` is a valid TRMOA instance whose optimal total regret equals `1`. -/
theorem trmoaNoInstance_isValid : trmoaNoInstance.IsValid := by
  refine ⟨rfl, rfl, (TRMOAModel.isWellPosed_iff _).mpr ⟨fun u _ _ _ _ _ => Fin.elim0 u,
    fun a _ => ?_, fun a _ => ?_,
    by simp only [TRMOAInstance.toModel, trmoaNoInstance]; norm_num,
    by simp only [TRMOAInstance.toModel, trmoaNoInstance]; norm_num⟩⟩
  · fin_cases a; simp only [TRMOAInstance.toModel, trmoaNoInstance]; norm_num
  · fin_cases a; simp only [TRMOAInstance.toModel, trmoaNoInstance]; norm_num

/-- Every pairwise-disjoint allocation on `trmoaNoInstance` has total regret `1`, so
`trmoaNoInstance.optRegret = 1`. -/
theorem trmoaNoInstance_optRegret : trmoaNoInstance.optRegret = 1 := by
  have hall : ∀ W : Fin trmoaNoInstance.demands.length → Finset (Fin trmoaNoInstance.numSlots),
      trmoaNoInstance.toModel.totalRegret W = 1 := by
    intro W
    have hu : trmoaNoInstance.toModel.users = ∅ := by ext u; exact Fin.elim0 u
    have hinf : trmoaNoInstance.toModel.advInfluence ⟨0, by decide⟩ (W ⟨0, by decide⟩) = 0 := by
      rw [TRMOAModel.advInfluence_eq, tagSlotInfluence_eq, hu, Finset.sum_empty]
    rw [TRMOAModel.totalRegret_eq]
    have hsum1 : ∑ a ∈ trmoaNoInstance.toModel.advertisers,
        trmoaNoInstance.toModel.advRegret a (W a) =
        trmoaNoInstance.toModel.advRegret ⟨0, by decide⟩ (W ⟨0, by decide⟩) := by
      change ∑ a : Fin 1, trmoaNoInstance.toModel.advRegret a (W a) = _
      exact Fin.sum_univ_one _
    have hpay : trmoaNoInstance.toModel.payment ⟨0, by decide⟩ = 1 := by
      simp [TRMOAInstance.toModel, trmoaNoInstance]
    have hdem : trmoaNoInstance.toModel.demand ⟨0, by decide⟩ = 1 := by
      simp [TRMOAInstance.toModel, trmoaNoInstance]
    have hdel : trmoaNoInstance.toModel.delta = 1 / 2 := by
      simp [TRMOAInstance.toModel, trmoaNoInstance]
    rw [hsum1, TRMOAModel.advRegret_eq, hpay, hdem, hdel, hinf,
      advertiserRegret_of_lt (by norm_num : (0 : ℝ) < 1)]
    norm_num
  obtain ⟨W, _, hopt⟩ := trmoaNoInstance.toModel.exists_optimal_allocation
  rw [TRMOAInstance.optRegret, ← hopt.1]
  exact hall W

/-- Every instance `n3dmToTRMOA x` produced by the Theorem 1 reduction is well-posed. -/
theorem n3dmToTRMOA_isValid (x : N3DMInstance) : (n3dmToTRMOA x).IsValid := by
  by_cases hv : validN3DM x = true
  · let inst : TRMOAInstance :=
      ⟨3 * x.xs.length, 3 * x.xs.length, 1,
        (List.range (3 * x.xs.length)).map fun s =>
          ((s, s), (0, (n3dmSlotWeight x s : ℚ) / ((10 * n3dmConst x : ℕ) : ℚ))),
        List.replicate x.xs.length [0],
        List.replicate x.xs.length
          (((13 * n3dmConst x + x.target : ℕ) : ℚ) / ((10 * n3dmConst x : ℕ) : ℚ)),
        List.replicate x.xs.length (1 : ℚ), 1 / 2⟩
    have heq : n3dmToTRMOA x = inst := by simp [n3dmToTRMOA, hv, inst]
    rw [heq]
    refine ⟨by simp [inst], by simp [inst],
      (TRMOAModel.isWellPosed_iff _).mpr ⟨fun u _ b _ a _ => ?_,
        fun a _ => ?_, fun a _ => ?_,
        by simp only [TRMOAInstance.toModel, inst]; norm_num,
        by simp only [TRMOAInstance.toModel, inst]; norm_num⟩⟩
    · simp only [TRMOAInstance.toModel, inst]
      have hp_bnd : ∀ t : Fin 1,
          0 ≤ (probLookup ((List.range (3 * x.xs.length)).map fun s =>
                ((s, s), (0, (n3dmSlotWeight x s : ℚ) / ((10 * n3dmConst x : ℕ) : ℚ))))
                u.1 b.1 t.1 : ℝ) ∧
          (probLookup ((List.range (3 * x.xs.length)).map fun s =>
                ((s, s), (0, (n3dmSlotWeight x s : ℚ) / ((10 * n3dmConst x : ℕ) : ℚ))))
                u.1 b.1 t.1 : ℝ) ≤ 1 := fun t => by
        rw [probLookup_map_diag]
        split_ifs with h
        · have hlt := n3dmSlotWeight_lt_ten_mul_const hv h.2.2
          have hcpos : (0 : ℝ) < (n3dmConst x : ℝ) := by
            exact_mod_cast n3dmConst_pos x
          constructor
          · push_cast; positivity
          · push_cast
            rw [div_le_one (by positivity)]
            exact_mod_cast le_of_lt hlt.2
        · norm_num
      exact ⟨unionProb_nonneg (fun t => (hp_bnd t).1) (fun t => (hp_bnd t).2) _,
        unionProb_le_one (fun t => (hp_bnd t).2) _⟩
    · simp only [TRMOAInstance.toModel, inst, Fin.getElem_fin, List.getElem_replicate]
      have hcpos : (0 : ℝ) < (n3dmConst x : ℝ) := by exact_mod_cast n3dmConst_pos x
      push_cast; positivity
    · simp only [TRMOAInstance.toModel, inst]
      have ha_lt : a.1 < (List.replicate x.xs.length (1 : ℚ)).length := by
        have := a.2; simp only [inst, List.length_replicate] at this ⊢; exact this
      rw [list_getD_eq_getElem _ _ ha_lt, List.getElem_replicate]
      norm_num
  · simp only [n3dmToTRMOA, hv, Bool.false_eq_true, ↓reduceIte]
    exact trmoaNoInstance_isValid

/-- Closed-form additive influence of any slot subset `S` in `(n3dmToTRMOA x).toModel`:
`I(S | T_a) = (∑ s ∈ S, n3dmSlotWeight x s) / (10 * n3dmConst x)`. -/
theorem n3dmToTRMOA_advInfluence {x : N3DMInstance} (hv : validN3DM x = true)
    (a : Fin (n3dmToTRMOA x).demands.length) (S : Finset (Fin (n3dmToTRMOA x).numSlots)) :
    (n3dmToTRMOA x).toModel.advInfluence a S =
      (∑ s ∈ S, (n3dmSlotWeight x s.1 : ℝ)) / ((10 * n3dmConst x : ℕ) : ℝ) := by
  have hslots : (n3dmToTRMOA x).numSlots = 3 * x.xs.length := by simp [n3dmToTRMOA, hv]
  have husers : (n3dmToTRMOA x).numUsers = 3 * x.xs.length := by simp [n3dmToTRMOA, hv]
  have htags : (n3dmToTRMOA x).numTags = 1 := by simp [n3dmToTRMOA, hv]
  have hdem : (n3dmToTRMOA x).demands.length = x.xs.length := by simp [n3dmToTRMOA, hv]
  have hadv : (n3dmToTRMOA x).advTags = List.replicate x.xs.length [0] := by simp [n3dmToTRMOA, hv]
  have htag_eq : (n3dmToTRMOA x).toModel.advTags a = {⟨0, by omega⟩} := by
    ext t
    have ha_lt : a.1 < (List.replicate x.xs.length ([0] : List ℕ)).length := by
      have := a.2; simp only [List.length_replicate]; omega
    simp only [TRMOAInstance.toModel, hadv, list_getD_eq_getElem _ _ ha_lt,
      List.getElem_replicate, List.filterMap_cons, List.filterMap_nil,
      show (0 : ℕ) < (n3dmToTRMOA x).numTags by omega, ↓reduceDIte, List.toFinset_cons,
      List.toFinset_nil, insert_empty_eq, Finset.mem_singleton]
  have hprob_eq : ∀ (u : Fin (n3dmToTRMOA x).numUsers) (b : Fin (n3dmToTRMOA x).numSlots),
      (n3dmToTRMOA x).toModel.prob u b ((n3dmToTRMOA x).toModel.advTags a) =
        if u.1 = b.1 then ((n3dmSlotWeight x b.1 : ℝ) / ((10 * n3dmConst x : ℕ) : ℝ)) else 0 := by
    intro u b
    have hu_lt : u.1 < 3 * x.xs.length := by have := u.2; omega
    rw [htag_eq]
    simp only [TRMOAInstance.toModel, unionProb_singleton]
    have hpl : (n3dmToTRMOA x).probEntries =
        (List.range (3 * x.xs.length)).map fun s =>
          ((s, s), (0, (n3dmSlotWeight x s : ℚ) / ((10 * n3dmConst x : ℕ) : ℚ))) := by
      simp [n3dmToTRMOA, hv]
    rw [hpl, probLookup_map_diag]
    simp only [hu_lt, and_true]
    split_ifs with heq
    · rw [heq]; push_cast; rfl
    · norm_num
  have hadd := tagSlotInfluence_eq_sum_of_disjoint_users
    (n3dmToTRMOA x).toModel.users (n3dmToTRMOA x).toModel.prob
    ((n3dmToTRMOA x).toModel.advTags a)
    (fun u : Fin (n3dmToTRMOA x).numUsers => (⟨u.1, by omega⟩ : Fin (n3dmToTRMOA x).numSlots))
    (fun u _ b hne => by
      rw [hprob_eq]
      exact ite_eq_right fun h => hne (Fin.ext h.symm))
    S
  rw [TRMOAModel.advInfluence_eq, hadd, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [tagSlotInfluence_singleton]
  change ∑ u : Fin (n3dmToTRMOA x).numUsers,
      (n3dmToTRMOA x).toModel.prob u b ((n3dmToTRMOA x).toModel.advTags a) = _
  rw [Finset.sum_eq_single (⟨b.1, by omega⟩ : Fin (n3dmToTRMOA x).numUsers)]
  · rw [hprob_eq]; simp
  · intro u _ hne
    rw [hprob_eq, ite_eq_right]
    intro hval
    exact hne (Fin.ext hval)
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

/-- Exact zero-regret characterization for a pairwise-disjoint allocation on `n3dmToTRMOA x`:
total regret is `0` iff every advertiser's slot weights sum to `13 * c + x.target`. -/
theorem n3dmToTRMOA_totalRegret_eq_zero_iff {x : N3DMInstance} (hv : validN3DM x = true)
    {W : Fin (n3dmToTRMOA x).demands.length → Finset (Fin (n3dmToTRMOA x).numSlots)}
    (hW : (n3dmToTRMOA x).toModel.IsDisjointAllocation W) :
    (n3dmToTRMOA x).toModel.totalRegret W = 0 ↔
      ∀ a : Fin (n3dmToTRMOA x).demands.length,
        ∑ s ∈ W a, n3dmSlotWeight x s.1 = 13 * n3dmConst x + x.target := by
  have hwp := (n3dmToTRMOA_isValid x).2.2
  rw [TRMOAModel.totalRegret_eq_zero_iff _ hwp hW]
  have hMpos : (0 : ℝ) < ((10 * n3dmConst x : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 10 * n3dmConst x by unfold n3dmConst; omega)
  have hdem_all : ∀ a : Fin (n3dmToTRMOA x).demands.length,
      (n3dmToTRMOA x).toModel.demand a =
        ((13 * n3dmConst x + x.target : ℕ) : ℝ) / ((10 * n3dmConst x : ℕ) : ℝ) := fun a => by
    simp only [TRMOAInstance.toModel, n3dmToTRMOA, hv, ↓reduceIte, Fin.getElem_fin,
      List.getElem_replicate]
    push_cast; rfl
  constructor
  · intro h a
    have ha := h a (Finset.mem_univ a)
    rw [n3dmToTRMOA_advInfluence hv a (W a), hdem_all a] at ha
    have hmul := (div_left_inj₀ (ne_of_gt hMpos)).mp ha
    exact_mod_cast hmul
  · intro h a _
    rw [n3dmToTRMOA_advInfluence hv a (W a), hdem_all a]
    congr 1
    exact_mod_cast h a

/-- Base-3 extraction theorem: if a pairwise-disjoint allocation of `3n` slots to `n` advertisers
gives every advertiser weight sum `13 * c + x.target`, then `x ∈ N3DM`. -/
theorem mem_N3DM_of_slotWeight_sum {x : N3DMInstance} (hv : validN3DM x = true)
    {W : Fin x.xs.length → Finset (Fin (3 * x.xs.length))}
    (hdisj : ∀ i j : Fin x.xs.length, i ≠ j → Disjoint (W i) (W j))
    (hsum : ∀ i : Fin x.xs.length,
      ∑ s ∈ W i, n3dmSlotWeight x s.1 = 13 * n3dmConst x + x.target) :
    x ∈ N3DM := by
  classical
  let n := x.xs.length
  let c := n3dmConst x
  have hv' := hv
  simp only [validN3DM, Bool.and_eq_true, beq_iff_eq] at hv'
  obtain ⟨⟨hy, hz⟩, htot_sum⟩ := hv'
  by_cases hn0 : n = 0
  · rw [mem_N3DM_iff]
    refine ⟨hy, hz, Equiv.refl _, Equiv.refl _, fun i => ?_⟩
    have := i.2; omega
  have htarget_lt : x.target < c := by
    have hle : x.target ≤ x.xs.length * x.target := Nat.le_mul_of_pos_left _ (by omega)
    dsimp only [c]; unfold n3dmConst; omega
  -- Split each advertiser's slot set `W i` into its intersections with `D₁, D₂, D₃`.
  let D1 (i : Fin n) : Finset (Fin (3 * n)) := (W i).filter fun s => s.1 < n
  let D2 (i : Fin n) : Finset (Fin (3 * n)) := (W i).filter fun s => n ≤ s.1 ∧ s.1 < 2 * n
  let D3 (i : Fin n) : Finset (Fin (3 * n)) := (W i).filter fun s => 2 * n ≤ s.1
  have hpart : ∀ i : Fin n, W i = D1 i ∪ (D2 i ∪ D3 i) := fun i => by
    ext s
    simp only [D1, D2, D3, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hs; by_cases h1 : s.1 < n
      · exact Or.inl ⟨hs, h1⟩
      · by_cases h2 : s.1 < 2 * n
        · exact Or.inr (Or.inl ⟨hs, by omega, h2⟩)
        · exact Or.inr (Or.inr ⟨hs, by omega⟩)
    · rintro (⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
  have hdj1 : ∀ i : Fin n, Disjoint (D1 i) (D2 i ∪ D3 i) := fun i => by
    rw [Finset.disjoint_left]; intro s h1 h2
    simp only [D1, D2, D3, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
  have hdj2 : ∀ i : Fin n, Disjoint (D2 i) (D3 i) := fun i => by
    rw [Finset.disjoint_left]; intro s h1 h2
    simp only [D2, D3, Finset.mem_filter] at h1 h2; omega
  -- Total disjointness of `D1, D2` across advertisers gives `∑ #Dk i ≤ n`.
  have hcard_D1 : ∑ i : Fin n, (D1 i).card ≤ n := by
    rw [← Finset.card_biUnion (fun i _ j _ hne =>
      Finset.disjoint_left.mpr fun s hs1 hs2 =>
        Finset.disjoint_left.mp (hdisj i j hne)
          (Finset.mem_filter.mp hs1).1 (Finset.mem_filter.mp hs2).1)]
    calc #(Finset.univ.biUnion D1)
        ≤ #(Finset.univ.filter fun s : Fin (3 * n) => s.1 < n) :=
          Finset.card_le_card fun s hs => by
            obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hs
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      _ = #(Finset.univ : Finset (Fin n)) :=
          Finset.card_bij (fun s hs => (⟨s.1, (Finset.mem_filter.mp hs).2⟩ : Fin n))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun a _ => ⟨⟨a.1, by omega⟩, by simp, Fin.ext rfl⟩)
      _ = n := by simp
  have hcard_D2 : ∑ i : Fin n, (D2 i).card ≤ n := by
    rw [← Finset.card_biUnion (fun i _ j _ hne =>
      Finset.disjoint_left.mpr fun s hs1 hs2 =>
        Finset.disjoint_left.mp (hdisj i j hne)
          (Finset.mem_filter.mp hs1).1 (Finset.mem_filter.mp hs2).1)]
    calc #(Finset.univ.biUnion D2)
        ≤ #(Finset.univ.filter fun s : Fin (3 * n) => n ≤ s.1 ∧ s.1 < 2 * n) :=
          Finset.card_le_card fun s hs => by
            obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hs
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      _ = #(Finset.univ : Finset (Fin n)) :=
          Finset.card_bij
            (fun s hs => (⟨s.1 - n, by have := (Finset.mem_filter.mp hs).2; omega⟩ : Fin n))
            (fun _ _ => Finset.mem_univ _)
            (fun s₁ hs₁ s₂ hs₂ h => by
              have h1 := (Finset.mem_filter.mp hs₁).2
              have h2 := (Finset.mem_filter.mp hs₂).2
              have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega))
            (fun a _ => ⟨⟨n + a.1, by omega⟩, by simp; omega, Fin.ext (by simp)⟩)
      _ = n := by simp
  -- Express each weight sum as `(a1 + 3*a2 + 9*a3) * c + rem i` with `rem i < c`.
  let rem (i : Fin n) : ℕ :=
    (∑ s ∈ D1 i, x.xs.getD s.1 0) +
    (∑ s ∈ D2 i, x.ys.getD (s.1 - n) 0) +
    (∑ s ∈ D3 i, x.zs.getD (s.1 - 2 * n) 0)
  have hdecomp : ∀ i : Fin n,
      ∑ s ∈ W i, n3dmSlotWeight x s.1 =
        ((D1 i).card + 3 * (D2 i).card + 9 * (D3 i).card) * c + rem i := fun i => by
    rw [hpart i, Finset.sum_union (hdj1 i), Finset.sum_union (hdj2 i)]
    have hS1 : ∑ s ∈ D1 i, n3dmSlotWeight x s.1 =
        (D1 i).card * c + ∑ s ∈ D1 i, x.xs.getD s.1 0 := by
      have : ∀ s ∈ D1 i, n3dmSlotWeight x s.1 = c + x.xs.getD s.1 0 := fun s hs => by
        have hlt := (Finset.mem_filter.mp hs).2
        simp [n3dmSlotWeight, c, n, hlt]
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hS2 : ∑ s ∈ D2 i, n3dmSlotWeight x s.1 =
        3 * (D2 i).card * c + ∑ s ∈ D2 i, x.ys.getD (s.1 - n) 0 := by
      have : ∀ s ∈ D2 i, n3dmSlotWeight x s.1 = 3 * c + x.ys.getD (s.1 - n) 0 := fun s hs => by
        have hb := (Finset.mem_filter.mp hs).2
        have hnot : ¬ s.1 < n := by omega
        simp [n3dmSlotWeight, c, n, hnot, hb.2]
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      ring
    have hS3 : ∑ s ∈ D3 i, n3dmSlotWeight x s.1 =
        9 * (D3 i).card * c + ∑ s ∈ D3 i, x.zs.getD (s.1 - 2 * n) 0 := by
      have : ∀ s ∈ D3 i, n3dmSlotWeight x s.1 = 9 * c + x.zs.getD (s.1 - 2 * n) 0 := fun s hs => by
        have hb := (Finset.mem_filter.mp hs).2
        have hnot1 : ¬ s.1 < n := by omega
        have hnot2 : ¬ s.1 < 2 * n := by omega
        simp [n3dmSlotWeight, c, n, hnot1, hnot2]
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      ring
    rw [hS1, hS2, hS3]; dsimp only [rem]; ring
  -- Bound `rem i < c` by comparing each partial sum to `xs.sum`, `ys.sum`, `zs.sum`.
  have hrem_lt : ∀ i : Fin n, rem i < c := fun i => by
    have hblk : ∀ (L : List ℕ) (off : ℕ) (S : Finset (Fin (3 * n))),
        off + L.length ≤ 3 * n →
        (∀ s ∈ S, off ≤ s.1 ∧ s.1 < off + L.length) →
        ∑ s ∈ S, L.getD (s.1 - off) 0 ≤ L.sum := by
      intro L off S hlen hS
      let img : Finset (Fin L.length) :=
        Finset.univ.filter fun j => (⟨off + j.1, by omega⟩ : Fin (3 * n)) ∈ S
      have hbij : ∑ s ∈ S, L.getD (s.1 - off) 0 = ∑ j ∈ img, L[j] :=
        Finset.sum_bij
          (fun s hs => ⟨s.1 - off, by have := hS s hs; omega⟩)
          (fun s hs => by
            have := hS s hs
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have heq : (⟨off + (s.1 - off), by omega⟩ : Fin (3 * n)) = s :=
              Fin.ext (by dsimp only; omega)
            rwa [heq])
          (fun s₁ hs₁ s₂ hs₂ h => by
            have := hS s₁ hs₁; have := hS s₂ hs₂
            have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega))
          (fun j hj => ⟨⟨off + j.1, by omega⟩, (Finset.mem_filter.mp hj).2, Fin.ext (by simp)⟩)
          (fun s hs => by have := hS s hs; rw [list_getD_eq_getElem _ _ (by omega)]; rfl)
      rw [hbij, ← Fin.sum_univ_getElem]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have h1 : ∑ s ∈ D1 i, x.xs.getD s.1 0 ≤ x.xs.sum := by
      simpa using hblk x.xs 0 (D1 i) (by omega) fun s hs => by
        have := (Finset.mem_filter.mp hs).2; omega
    have h2 : ∑ s ∈ D2 i, x.ys.getD (s.1 - n) 0 ≤ x.ys.sum :=
      hblk x.ys n (D2 i) (by omega) fun s hs => by
        have := (Finset.mem_filter.mp hs).2; omega
    have h3 : ∑ s ∈ D3 i, x.zs.getD (s.1 - 2 * n) 0 ≤ x.zs.sum :=
      hblk x.zs (2 * n) (D3 i) (by omega) fun s hs => by
        have := (Finset.mem_filter.mp hs).2; have := s.2; omega
    unfold rem c n3dmConst; omega
  -- Deduce `a1 + 3*a2 + 9*a3 = 13` and `rem i = x.target` by Euclidean division by `c`!
  have hcoeff_rem : ∀ i : Fin n,
      (D1 i).card + 3 * (D2 i).card + 9 * (D3 i).card = 13 ∧ rem i = x.target := fun i => by
    have heq := (hdecomp i).symm.trans (hsum i)
    have hrem := hrem_lt i
    have hcpos : 0 < c := n3dmConst_pos x
    have hdiv := congrArg (· / c) heq
    rw [Nat.mul_comm _ c, Nat.mul_comm 13 c, Nat.mul_add_div hcpos, Nat.mul_add_div hcpos,
      Nat.div_eq_of_lt hrem, Nat.div_eq_of_lt htarget_lt] at hdiv
    have hmod := congrArg (· % c) heq
    rw [Nat.mul_comm _ c, Nat.mul_comm 13 c, Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hrem, Nat.mod_eq_of_lt htarget_lt] at hmod
    exact ⟨by omega, hmod⟩
  -- Apply base-3 coefficient dominance!
  have hcards := base3_matching_uniqueness (fun i => (hcoeff_rem i).1) hcard_D1 hcard_D2
  -- Extract the unique element from each of `D1 i`, `D2 i`, `D3 i` and build permutations!
  have hex1 : ∀ i : Fin n, ∃ s : Fin (3 * n), D1 i = {s} := fun i =>
    Finset.card_eq_one.mp (hcards i).1
  have hex2 : ∀ i : Fin n, ∃ s : Fin (3 * n), D2 i = {s} := fun i =>
    Finset.card_eq_one.mp (hcards i).2.1
  have hex3 : ∀ i : Fin n, ∃ s : Fin (3 * n), D3 i = {s} := fun i =>
    Finset.card_eq_one.mp (hcards i).2.2
  choose s1 hs1 using hex1
  choose s2 hs2 using hex2
  choose s3 hs3 using hex3
  have hs1_mem : ∀ i, s1 i ∈ D1 i := fun i => by rw [hs1 i]; exact Finset.mem_singleton_self _
  have hs2_mem : ∀ i, s2 i ∈ D2 i := fun i => by rw [hs2 i]; exact Finset.mem_singleton_self _
  have hs3_mem : ∀ i, s3 i ∈ D3 i := fun i => by rw [hs3 i]; exact Finset.mem_singleton_self _
  let f1 : Fin n → Fin n := fun i => ⟨(s1 i).1, (Finset.mem_filter.mp (hs1_mem i)).2⟩
  let f2 : Fin n → Fin n := fun i =>
    ⟨(s2 i).1 - n, by have := (Finset.mem_filter.mp (hs2_mem i)).2; omega⟩
  let f3 : Fin n → Fin n := fun i =>
    ⟨(s3 i).1 - 2 * n, by have := (Finset.mem_filter.mp (hs3_mem i)).2; omega⟩
  have hf1_inj : Function.Injective f1 := fun i j h => by
    by_contra hne
    have hv := congrArg Fin.val h; dsimp only [f1] at hv
    have hs_eq : s1 i = s1 j := Fin.ext hv
    exact Finset.disjoint_left.mp (hdisj i j hne)
      (Finset.mem_filter.mp (hs1_mem i)).1 (hs_eq ▸ (Finset.mem_filter.mp (hs1_mem j)).1)
  have hf2_inj : Function.Injective f2 := fun i j h => by
    by_contra hne
    have hbi := (Finset.mem_filter.mp (hs2_mem i)).2
    have hbj := (Finset.mem_filter.mp (hs2_mem j)).2
    have hv := congrArg Fin.val h; dsimp only [f2] at hv
    have hs_eq : s2 i = s2 j := Fin.ext (by omega)
    exact Finset.disjoint_left.mp (hdisj i j hne)
      (Finset.mem_filter.mp (hs2_mem i)).1 (hs_eq ▸ (Finset.mem_filter.mp (hs2_mem j)).1)
  have hf3_inj : Function.Injective f3 := fun i j h => by
    by_contra hne
    have hbi := (Finset.mem_filter.mp (hs3_mem i)).2
    have hbj := (Finset.mem_filter.mp (hs3_mem j)).2
    have hv := congrArg Fin.val h; dsimp only [f3] at hv
    have hs_eq : s3 i = s3 j := Fin.ext (by omega)
    exact Finset.disjoint_left.mp (hdisj i j hne)
      (Finset.mem_filter.mp (hs3_mem i)).1 (hs_eq ▸ (Finset.mem_filter.mp (hs3_mem j)).1)
  let e1 : Equiv.Perm (Fin n) := Equiv.ofBijective f1 (Finite.injective_iff_bijective.mp hf1_inj)
  let e2 : Equiv.Perm (Fin n) := Equiv.ofBijective f2 (Finite.injective_iff_bijective.mp hf2_inj)
  let e3 : Equiv.Perm (Fin n) := Equiv.ofBijective f3 (Finite.injective_iff_bijective.mp hf3_inj)
  rw [mem_N3DM_iff]
  refine ⟨hy, hz, e1.symm.trans e2, e1.symm.trans e3, fun k => ?_⟩
  let i := e1.symm k
  have hrem_i := (hcoeff_rem i).2
  simp only [rem, hs1 i, hs2 i, hs3 i, Finset.sum_singleton] at hrem_i
  have h1_idx : (s1 i).1 = k.1 := by
    have := e1.apply_symm_apply k
    exact congrArg Fin.val this
  have h2_idx : (s2 i).1 - n = ((e1.symm.trans e2) k).1 := rfl
  have h3_idx : (s3 i).1 - 2 * n = ((e1.symm.trans e3) k).1 := rfl
  rw [list_getD_eq_getElem _ _ (by omega),
    list_getD_eq_getElem _ _ (by rw [hy]; exact ((e1.symm.trans e2) k).2),
    list_getD_eq_getElem _ _ (by rw [hz]; exact ((e1.symm.trans e3) k).2)] at hrem_i
  simpa only [h1_idx, h2_idx, h3_idx, Fin.getElem_fin] using hrem_i

/-- **Exact bidirectional correctness of Theorem 1's `N3DM → TRMOA` reduction**:
`x ∈ N3DM` if and only if `n3dmToTRMOA x` achieves zero optimal regret. -/
theorem n3dmToTRMOA_zeroRegret_iff (x : N3DMInstance) :
    n3dmToTRMOA x ∈ TRMOAZeroRegret ↔ x ∈ N3DM := by
  by_cases hv : validN3DM x = true
  · constructor
    · rintro ⟨_, hopt⟩
      obtain ⟨W, hW, hWopt⟩ := (n3dmToTRMOA x).toModel.exists_optimal_allocation
      have hW' := (TRMOAModel.isDisjointAllocation_iff _ _).mp hW
      have hzero : (n3dmToTRMOA x).toModel.totalRegret W = 0 := hWopt.1.trans hopt
      have hsums := (n3dmToTRMOA_totalRegret_eq_zero_iff hv hW).mp hzero
      have hdem : (n3dmToTRMOA x).demands.length = x.xs.length := by simp [n3dmToTRMOA, hv]
      have hslots : (n3dmToTRMOA x).numSlots = 3 * x.xs.length := by simp [n3dmToTRMOA, hv]
      let W' : Fin x.xs.length → Finset (Fin (3 * x.xs.length)) := fun i =>
        (W ⟨i.1, by omega⟩).map
          ⟨fun s => ⟨s.1, by omega⟩, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      refine mem_N3DM_of_slotWeight_sum hv (W := W') (fun i j hne => ?_) (fun i => ?_)
      · rw [Finset.disjoint_left]
        intro s hs1 hs2
        obtain ⟨s₁, hs₁, heq1⟩ := Finset.mem_map.mp hs1
        obtain ⟨s₂, hs₂, heq2⟩ := Finset.mem_map.mp hs2
        have hseq : s₁ = s₂ := Fin.ext ((congrArg Fin.val heq1).trans (congrArg Fin.val heq2).symm)
        subst hseq
        exact Finset.disjoint_left.mp
          (hW'.2 (Finset.mem_univ ⟨i.1, by omega⟩) (Finset.mem_univ ⟨j.1, by omega⟩)
            (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))) hs₁ hs₂
      · rw [Finset.sum_map]
        exact hsums ⟨i.1, by omega⟩
    · intro hx
      refine ⟨n3dmToTRMOA_isValid x, ?_⟩
      obtain ⟨hy, hz, πY, πZ, hsum⟩ := mem_N3DM_iff.mp hx
      have hdem : (n3dmToTRMOA x).demands.length = x.xs.length := by simp [n3dmToTRMOA, hv]
      have hslots : (n3dmToTRMOA x).numSlots = 3 * x.xs.length := by simp [n3dmToTRMOA, hv]
      let n := x.xs.length
      let W : Fin (n3dmToTRMOA x).demands.length → Finset (Fin (n3dmToTRMOA x).numSlots) :=
        fun a =>
          let i : Fin n := ⟨a.1, by omega⟩
          {⟨i.1, by omega⟩, ⟨n + (πY i).1, by omega⟩, ⟨2 * n + (πZ i).1, by omega⟩}
      have hWdisj : (n3dmToTRMOA x).toModel.IsDisjointAllocation W := by
        refine (TRMOAModel.isDisjointAllocation_iff _ _).mpr
          ⟨fun _ _ => Finset.subset_univ _, fun a₁ _ a₂ _ hne => ?_⟩
        dsimp only
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        simp only [W, Finset.mem_insert, Finset.mem_singleton] at hs1 hs2
        have h1 : a₁.1 ≠ a₂.1 := fun h => hne (Fin.ext h)
        rcases hs1 with rfl | rfl | rfl <;> rcases hs2 with h | h | h
        · exact h1 (by simpa using congrArg Fin.val h)
        · have := congrArg Fin.val h; dsimp only at this; omega
        · have := congrArg Fin.val h; dsimp only at this; omega
        · have := congrArg Fin.val h; dsimp only at this; omega
        · have hval := congrArg Fin.val h; dsimp only at hval
          have heq : πY ⟨a₁.1, by omega⟩ = πY ⟨a₂.1, by omega⟩ := Fin.ext (by omega)
          exact h1 (by simpa using congrArg Fin.val (πY.injective heq))
        · have := congrArg Fin.val h; dsimp only at this; omega
        · have := congrArg Fin.val h; dsimp only at this; omega
        · have := congrArg Fin.val h; dsimp only at this; omega
        · have hval := congrArg Fin.val h; dsimp only at hval
          have heq : πZ ⟨a₁.1, by omega⟩ = πZ ⟨a₂.1, by omega⟩ := Fin.ext (by omega)
          exact h1 (by simpa using congrArg Fin.val (πZ.injective heq))
      have hWzero : (n3dmToTRMOA x).toModel.totalRegret W = 0 := by
        rw [n3dmToTRMOA_totalRegret_eq_zero_iff hv hWdisj]
        intro a
        let i : Fin n := ⟨a.1, by omega⟩
        dsimp only [W]
        rw [Finset.sum_insert (by
              simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega),
          Finset.sum_insert (by simp only [Finset.mem_singleton, Fin.ext_iff]; omega),
          Finset.sum_singleton]
        have hw1 : n3dmSlotWeight x i.1 = n3dmConst x + x.xs[i] := by
          unfold n3dmSlotWeight
          have hi : i.1 < x.xs.length := i.2
          simp only [hi, ↓reduceIte, list_getD_eq_getElem _ _ hi]; rfl
        have hw2 : n3dmSlotWeight x (n + (πY i).1) =
            3 * n3dmConst x + x.ys[(πY i).1]'(by rw [hy]; exact (πY i).2) := by
          unfold n3dmSlotWeight
          have hnot : ¬ n + (πY i).1 < x.xs.length := by omega
          have hlt : n + (πY i).1 < 2 * x.xs.length := by omega
          have hsub : n + (πY i).1 - x.xs.length = (πY i).1 := by omega
          simp only [hnot, hlt, ↓reduceIte, hsub,
            list_getD_eq_getElem _ _ (by rw [hy]; exact (πY i).2)]
        have hw3 : n3dmSlotWeight x (2 * n + (πZ i).1) =
            9 * n3dmConst x + x.zs[(πZ i).1]'(by rw [hz]; exact (πZ i).2) := by
          unfold n3dmSlotWeight
          have hnot1 : ¬ 2 * n + (πZ i).1 < x.xs.length := by omega
          have hnot2 : ¬ 2 * n + (πZ i).1 < 2 * x.xs.length := by omega
          have hsub : 2 * n + (πZ i).1 - 2 * x.xs.length = (πZ i).1 := by omega
          simp only [hnot1, hnot2, ↓reduceIte, hsub,
            list_getD_eq_getElem _ _ (by rw [hz]; exact (πZ i).2)]
        rw [hw1, hw2, hw3]
        have hi_sum := hsum i
        omega
      have hge : 0 ≤ (n3dmToTRMOA x).optRegret :=
        (n3dmToTRMOA x).toModel.optRegret_nonneg (n3dmToTRMOA_isValid x).2.2
      have hle : (n3dmToTRMOA x).optRegret ≤ 0 := by
        rw [← hWzero]
        exact (n3dmToTRMOA x).toModel.optRegret_le hWdisj
      linarith
  · refine iff_of_false ?_ fun hx => hv (validN3DM_of_mem hx)
    simp only [TRMOAZeroRegret, Set.mem_ofPred_eq, n3dmToTRMOA, hv, Bool.false_eq_true, ↓reduceIte,
      trmoaNoInstance_optRegret]
    norm_num

/-! ## Theorem 1: NP-Hardness and Unconditional Inapproximability -/

/-- `N3DM` reduces in polynomial time to `TRMOAZeroRegret`. -/
theorem polyTimeReducible_n3dm_trmoaZeroRegret :
    PolyTimeReducible encN3DM encTRMOA N3DM TRMOAZeroRegret :=
  ⟨n3dmToTRMOA, computableInPolyTime_n3dmToTRMOA,
    fun x => (n3dmToTRMOA_zeroRegret_iff x).symm⟩

/-- **Theorem 1 (Decision Hardness, Zero-Regret)**: deciding whether a well-posed TRMOA instance
admits a zero-regret allocation is `NP`-hard unconditionally under standard Lean axioms. -/
theorem trmoaZeroRegret_npHard : NPHard encTRMOA TRMOAZeroRegret :=
  n3dm_npHard.trans polyTimeReducible_n3dm_trmoaZeroRegret

/-- **Theorem 1 (Decision Hardness, Threshold Form)**: deciding whether a well-posed TRMOA instance
admits a pairwise-disjoint allocation of total regret at most a rational budget `B` is `NP`-hard. -/
theorem trmoaDecision_npHard : NPHard (encPair encTRMOA encRat) TRMOADecision := by
  refine trmoaZeroRegret_npHard.trans ⟨fun x => (x, 0), ?_, fun x => ?_⟩
  · exact ComputableInPolyTime.prod (by fun_prop) (.const (0 : ℚ))
  · simp only [TRMOAZeroRegret, TRMOADecision, Set.mem_ofPred_eq, Rat.cast_zero]
    constructor
    · rintro ⟨hv, h0⟩; exact ⟨hv, le_of_eq h0⟩
    · rintro ⟨hv, hle⟩
      exact ⟨hv, le_antisymm hle (x.toModel.optRegret_nonneg hv.2.2)⟩

/-- **Theorem 1 (Gap Hardness)**: the zero-vs-positive optimal-regret promise problem
`trmoaZeroPosGap` is `PromiseProblem.NPHard` unconditionally under standard Lean axioms. -/
theorem trmoaZeroPosGap_npHard : PromiseProblem.NPHard encTRMOA trmoaZeroPosGap := by
  have h1 : PromiseProblem.NPHard encN3DM (PromiseProblem.ofSet N3DM) :=
    PromiseProblem.npHard_ofSet_iff.mpr n3dm_npHard
  refine h1.trans ⟨n3dmToTRMOA, computableInPolyTime_n3dmToTRMOA, fun x hx => ?_, fun x hx => ?_⟩
  · exact (n3dmToTRMOA_zeroRegret_iff x).mpr hx
  · have hval := n3dmToTRMOA_isValid x
    have hge := (n3dmToTRMOA x).toModel.optRegret_nonneg hval.2.2
    have hne : (n3dmToTRMOA x).optRegret ≠ 0 := fun h0 =>
      hx ((n3dmToTRMOA_zeroRegret_iff x).mp ⟨hval, h0⟩)
    exact ⟨hval, lt_of_le_of_ne hge hne.symm⟩

/-! ### Cross-Module API for Inapproximability and Unscaled Model Realization -/

/-- A valid `TRMOAInstance` induces a well-posed `TRMOAModel`. -/
theorem TRMOAInstance.isValid_isWellPosed {x : TRMOAInstance} (h : x.IsValid) :
    x.toModel.IsWellPosed :=
  h.2.2

/-- Expansion of `TRMOAInstance.IsValidAlloc`. -/
theorem TRMOAInstance.isValidAlloc_iff (x : TRMOAInstance) (alloc : TRMOAAlloc) :
    x.IsValidAlloc alloc ↔
      ∃ hlen : alloc.length = x.demands.length,
        (∀ a : Fin x.demands.length, ∀ s ∈ alloc[a.1]'(by rw [hlen]; exact a.2), s < x.numSlots) ∧
        (∀ a₁ a₂ : Fin x.demands.length, a₁ ≠ a₂ →
          ∀ s, s ∈ alloc[a₁.1]'(by rw [hlen]; exact a₁.2) →
            s ∉ alloc[a₂.1]'(by rw [hlen]; exact a₂.2)) := by
  rfl

/-- Expansion of `TRMOAInstance.allocRegret`. -/
theorem TRMOAInstance.allocRegret_eq (x : TRMOAInstance) (alloc : TRMOAAlloc) :
    x.allocRegret alloc = x.toModel.totalRegret (x.allocToFinset alloc) := by
  rfl

/-- Expansion of `TRMOAInstance.optRegret`. -/
theorem TRMOAInstance.optRegret_eq (x : TRMOAInstance) :
    x.optRegret = x.toModel.optRegret := by
  rfl

/-- Membership in `x.allocToFinset alloc a` when `a.1 < alloc.length`. -/
theorem TRMOAInstance.mem_allocToFinset_iff {x : TRMOAInstance} {alloc : TRMOAAlloc}
    {a : Fin x.demands.length} (ha : a.1 < alloc.length) (s : Fin x.numSlots) :
    s ∈ x.allocToFinset alloc a ↔ s.1 ∈ alloc[a.1]'ha := by
  simp only [TRMOAInstance.allocToFinset, List.mem_toFinset, List.mem_filterMap,
    Option.dite_none_right_eq_some, Option.some.injEq, list_getD_eq_getElem _ _ ha]
  constructor
  · rintro ⟨s', hs', _, heq⟩
    have hval : s' = s.1 := by simpa using congrArg Fin.val heq
    exact hval ▸ hs'
  · intro hs
    exact ⟨s.1, hs, s.2, Fin.ext rfl⟩

/-- Unpacking `minTRMOA.IsApprox τ A` on a valid TRMOA instance. -/
theorem minTRMOA_isApprox_spec {τ : TRMOAInstance → ℝ} {A : TRMOAInstance → TRMOAAlloc}
    (happrox : minTRMOA.IsApprox τ A) {x : TRMOAInstance} (hx : x.IsValid) :
    x.IsValidAlloc (A x) ∧ x.allocRegret (A x) ≤ τ x * x.optRegret :=
  happrox x hx

/-- `TRMOAZeroRegret` membership characterization. -/
theorem mem_TRMOAZeroRegret_iff (x : TRMOAInstance) :
    x ∈ TRMOAZeroRegret ↔ x.IsValid ∧ x.optRegret = 0 := by
  rfl

/-- Advertiser count of `n3dmToTRMOA x` on valid `N3DM` inputs. -/
theorem n3dmToTRMOA_demands_length {x : N3DMInstance} (hv : validN3DM x = true) :
    (n3dmToTRMOA x).demands.length = x.xs.length := by
  simp [n3dmToTRMOA, hv]

/-- Slot count of `n3dmToTRMOA x` on valid `N3DM` inputs. -/
theorem n3dmToTRMOA_numSlots {x : N3DMInstance} (hv : validN3DM x = true) :
    (n3dmToTRMOA x).numSlots = 3 * x.xs.length := by
  simp [n3dmToTRMOA, hv]

/-- Advertiser demand of `n3dmToTRMOA x` on valid `N3DM` inputs. -/
theorem n3dmToTRMOA_demand {x : N3DMInstance} (hv : validN3DM x = true)
    (a : Fin (n3dmToTRMOA x).demands.length) :
    (n3dmToTRMOA x).toModel.demand a =
      ((13 * n3dmConst x + x.target : ℕ) : ℝ) / ((10 * n3dmConst x : ℕ) : ℝ) := by
  simp only [TRMOAInstance.toModel, n3dmToTRMOA, hv, ↓reduceIte, Fin.getElem_fin,
    List.getElem_replicate]
  push_cast; rfl

/-- Advertiser payment of `n3dmToTRMOA x` on valid `N3DM` inputs. -/
theorem n3dmToTRMOA_payment {x : N3DMInstance} (hv : validN3DM x = true)
    (a : Fin (n3dmToTRMOA x).demands.length) :
    (n3dmToTRMOA x).toModel.payment a = 1 := by
  have hdem := n3dmToTRMOA_demands_length hv
  have ha : a.1 < (List.replicate x.xs.length (1 : ℚ)).length := by
    have := a.2; simp only [List.length_replicate]; omega
  simp only [TRMOAInstance.toModel, n3dmToTRMOA, hv, ↓reduceIte]
  rw [list_getD_eq_getElem _ _ ha, List.getElem_replicate]; norm_num

/-- Unsatisfied-demand penalty ratio `δ = 1 / 2` of `n3dmToTRMOA x`. -/
theorem n3dmToTRMOA_delta {x : N3DMInstance} (hv : validN3DM x = true) :
    (n3dmToTRMOA x).toModel.delta = 1 / 2 := by
  simp [TRMOAInstance.toModel, n3dmToTRMOA, hv]

/-- Identity map from `encTRMOAAlloc` to `encList (encList encUnary)` is computable in poly-time. -/
theorem computableInPolyTime_id_trmoaAlloc :
    ComputableInPolyTime (fun a : TRMOAAlloc => a) encTRMOAAlloc (encList (encList encUnary)) := by
  exact ComputableInPolyTime.of_eq fun _ => rfl

/-- Advertiser set of `(n3dmToTRMOA x).toModel` is `Finset.univ`. -/
theorem n3dmToTRMOA_advertisers (x : N3DMInstance) :
    (n3dmToTRMOA x).toModel.advertisers = Finset.univ := by
  rfl

end Papers.arxiv_2603_06405
