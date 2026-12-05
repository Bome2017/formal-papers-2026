module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Snellman, "On the directions occurring
   in lattice-line coverings of the integer plane", arXiv:2608.22550,
   https://arxiv.org/abs/2608.22550. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22550.Defs
public import Papers.arxiv_2608_22550.Basic
public import Papers.arxiv_2608_22550.Splitting
public import Papers.arxiv_2608_22550.Steering
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Denumerable
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recursive Coset-Reservation Construction

This module formalizes the recursive coset-splitting and reservation construction from the proof of
Theorem `thm:main`, Remark `rem:choices`, the dense irrational rotation target sequence, and the
origin-reservation counterexample in *On the directions occurring in lattice-line coverings of the
integer plane* (`arXiv:2608.22550`), building on `Defs`, `Basic`, `Splitting`, and `Steering`
under standard Lean axioms.

## Main declarations

- `CosetState`, `CosetState.region`, `baseState`, `baseState_region`: state data for rank-2
  cosets `R(n₁, n₂, x₀, y₀)` with `0 < n₁, n₂` and `gcd(n₁, n₂) = 1`.
- `lexLeast`, `resCandidates`, `resIdx`, `gradedPredecessors_finite`,
  `lex_infinite_predecessors`: computable lexicographic sub-coset reservation rule and the
  order-type dichotomy `ω` vs `ω²` (`rem:choices`).
- `denseRange_nsmul_coe_of_irrational`, `targetAngle`, `dense_range_targetAngle`, `zEnum`,
  `zEnum_surjective`: dense irrational rotation sequence and enumeration of `ℤ × ℤ`.
- `stepState`, `stateSeq`, `sAt`, `tAt`, `stAt_spec`, `achievedDir`, `regionSeq`, `claimsSeq`,
  `coverage_invariant`, `coverage_eq_univ`, `iInter_regionSeq_eq_empty`, `claims_disjoint`,
  `n1_step_double`, `n1_strictMono`: recursive construction and its invariants (`thm:main`,
  `eq:main-coverage-invariant`, `eq:main-coverage`).
- `always_reserve_origin_counterexample`: sharpness counterexample showing nesting alone does not
  exhaust `ℤ × ℤ` when `(0, 0)` is reserved at every stage.

## Source correspondence

- Proof of `thm:main` (setup and recursion): `CosetState`, `baseState`, `baseState_region`,
  `targetAngle`, `dense_range_targetAngle`, `zEnum`, `zEnum_surjective`, `stepState`, `stateSeq`,
  `sAt`, `tAt`, `stAt_spec`, `achievedDir`, `regionSeq`, `claimsSeq`.
- `eq:main-coverage-invariant`, `eq:main-coverage`: `coverage_invariant`, `coverage_eq_univ`,
  `iInter_regionSeq_eq_empty`, `claims_disjoint`, `n1_step_double`, `n1_strictMono`.
- `rem:choices`: `lexLeast`, `resCandidates`, `resIdx`, `gradedPredecessors_finite`,
  `lex_infinite_predecessors`.
- Origin-reservation remark in `thm:main`: `always_reserve_origin_counterexample`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_22550

open scoped Topology

/-! ## Rank-2 coset states (`thm:main` setup) -/

/-- State of the recursive construction: a rank-2 coset `R(n₁, n₂, x₀, y₀)` with `0 < n₁`,
`0 < n₂`, and `gcd(n₁, n₂) = 1`. -/
@[ext]
structure CosetState where
  /-- Horizontal modulus `n₁ > 0`. -/
  n₁ : ℤ
  /-- Vertical modulus `n₂ > 0`. -/
  n₂ : ℤ
  /-- Horizontal base residue `x₀`. -/
  x₀ : ℤ
  /-- Vertical base residue `y₀`. -/
  y₀ : ℤ
  /-- Positivity of `n₁`. -/
  hn₁ : 0 < n₁
  /-- Positivity of `n₂`. -/
  hn₂ : 0 < n₂
  /-- Coprimality of the two moduli. -/
  hcop : Int.gcd n₁ n₂ = 1

/-- The set of lattice points belonging to the rank-2 coset of `S`. -/
def CosetState.region (S : CosetState) : Set (ℤ × ℤ) :=
  rank2Coset S.n₁ S.n₂ S.x₀ S.y₀

theorem CosetState.region_def (S : CosetState) :
    S.region = rank2Coset S.n₁ S.n₂ S.x₀ S.y₀ := by rfl

@[simp]
theorem CosetState.mem_region_iff (S : CosetState) (z : ℤ × ℤ) :
    z ∈ S.region ↔ z.1 ≡ S.x₀ [ZMOD S.n₁] ∧ z.2 ≡ S.y₀ [ZMOD S.n₂] := by
  rw [CosetState.region_def, mem_rank2Coset_iff]

/-- Initial coset state `(n₁, n₂, x₀, y₀) = (1, 1, 0, 0)` representing `R₀ = ℤ × ℤ`. -/
def baseState : CosetState where
  n₁ := 1
  n₂ := 1
  x₀ := 0
  y₀ := 0
  hn₁ := by decide
  hn₂ := by decide
  hcop := by decide

@[simp]
theorem baseState_n₁ : baseState.n₁ = 1 := by rfl

@[simp]
theorem baseState_n₂ : baseState.n₂ = 1 := by rfl

@[simp]
theorem baseState_x₀ : baseState.x₀ = 0 := by rfl

@[simp]
theorem baseState_y₀ : baseState.y₀ = 0 := by rfl

@[simp]
theorem baseState_region : baseState.region = Set.univ := by
  rw [CosetState.region_def, baseState_n₁, baseState_n₂, baseState_x₀, baseState_y₀]
  exact rank2Coset_one_one 0 0

/-! ## Reservation rule and order-type dichotomy (`rem:choices`) -/

/-- The lexicographically least pair in a finite subset of `ℤ × ℤ` (or `(0, 0)` if empty). -/
def lexLeast (G : Finset (ℤ × ℤ)) : ℤ × ℤ :=
  if h : G.Nonempty then ofLex ((G.image toLex).min' (h.image toLex)) else (0, 0)

theorem lexLeast_mem {G : Finset (ℤ × ℤ)} (hG : G.Nonempty) : lexLeast G ∈ G := by
  rw [lexLeast]
  split_ifs
  have hmem : (G.image toLex).min' (hG.image toLex) ∈ G.image toLex :=
    Finset.min'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨p, hpG, hp⟩
  have hpeq : ofLex ((G.image toLex).min' (hG.image toLex)) = p := by
    rw [← hp, ofLex_toLex]
  rwa [hpeq]

theorem lexLeast_le {G : Finset (ℤ × ℤ)} {p : ℤ × ℤ} (hp : p ∈ G) :
    toLex (lexLeast G) ≤ toLex p := by
  have hG : G.Nonempty := ⟨p, hp⟩
  rw [lexLeast]
  split_ifs
  rw [toLex_ofLex]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem toLex hp)

/-- Residue indices in `residueBox s t` whose sub-coset avoids `z k`.
When `z k ∉ S.region`, this condition is vacuous and equals `residueBox s t`. -/
def resCandidates (z : ℕ → ℤ × ℤ) (k : ℕ) (S : CosetState) (s t : ℤ) : Finset (ℤ × ℤ) :=
  (residueBox s t).filter fun p ↦
    ¬ ((z k).1 ≡ S.x₀ + S.n₁ * p.1 [ZMOD S.n₁ * |s|] ∧
       (z k).2 ≡ S.y₀ + S.n₂ * p.2 [ZMOD S.n₂ * |t|])

@[simp]
theorem mem_resCandidates_iff (z : ℕ → ℤ × ℤ) (k : ℕ) (S : CosetState) (s t : ℤ)
    (p : ℤ × ℤ) :
    p ∈ resCandidates z k S s t ↔
      p ∈ residueBox s t ∧ z k ∉ subCoset S.n₁ S.n₂ S.x₀ S.y₀ s t p.1 p.2 := by
  rw [resCandidates, Finset.mem_filter, subCoset_eq_rank2Coset, mem_rank2Coset_iff]

theorem resCandidates_eq_residueBox_of_notMem (z : ℕ → ℤ × ℤ) (k : ℕ) (S : CosetState)
    (s t : ℤ) (hz : z k ∉ S.region) :
    resCandidates z k S s t = residueBox s t := by
  ext p
  rw [mem_resCandidates_iff, and_iff_left_iff_imp]
  intro _ hmem
  exact hz (CosetState.region_def S ▸ subCoset_subset_rank2Coset _ _ _ _ _ _ _ _ hmem)

theorem resCandidates_nonempty (z : ℕ → ℤ × ℤ) (k : ℕ) (S : CosetState) {s t : ℤ}
    (hs : 2 ≤ |s|) (ht : 2 ≤ |t|) :
    (resCandidates z k S s t).Nonempty := by
  have h00 : (0, 0) ∈ residueBox s t := by
    rw [mem_residueBox_iff]
    exact ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩
  have h01 : (0, 1) ∈ residueBox s t := by
    rw [mem_residueBox_iff]
    exact ⟨⟨le_rfl, by linarith⟩, ⟨by decide, by linarith⟩⟩
  have hdisj := subCoset_disjoint_of_ne S.hn₁ S.hn₂ S.x₀ S.y₀ h00 h01 (by decide)
  by_cases hmem : z k ∈ subCoset S.n₁ S.n₂ S.x₀ S.y₀ s t 0 0
  · refine ⟨(0, 1), (mem_resCandidates_iff z k S s t (0, 1)).mpr ⟨h01, ?_⟩⟩
    exact Set.disjoint_left.mp hdisj hmem
  · exact ⟨(0, 0), (mem_resCandidates_iff z k S s t (0, 0)).mpr ⟨h00, hmem⟩⟩

/-- The lexicographically least residue pair in `residueBox s t` whose sub-coset avoids `z k`
(`rem:choices`). -/
def resIdx (z : ℕ → ℤ × ℤ) (k : ℕ) (S : CosetState) (s t : ℤ) : ℤ × ℤ :=
  lexLeast (resCandidates z k S s t)

theorem resIdx_def (z : ℕ → ℤ × ℤ) (k : ℕ) (S : CosetState) (s t : ℤ) :
    resIdx z k S s t = lexLeast (resCandidates z k S s t) := by rfl

theorem resIdx_mem_resCandidates (z : ℕ → ℤ × ℤ) (k : ℕ) (S : CosetState) {s t : ℤ}
    (hs : 2 ≤ |s|) (ht : 2 ≤ |t|) :
    resIdx z k S s t ∈ resCandidates z k S s t :=
  lexLeast_mem (resCandidates_nonempty z k S hs ht)

theorem resIdx_mem_residueBox (z : ℕ → ℤ × ℤ) (k : ℕ) (S : CosetState) {s t : ℤ}
    (hs : 2 ≤ |s|) (ht : 2 ≤ |t|) :
    resIdx z k S s t ∈ residueBox s t :=
  ((mem_resCandidates_iff z k S s t _).mp (resIdx_mem_resCandidates z k S hs ht)).1

theorem resIdx_avoids (z : ℕ → ℤ × ℤ) (k : ℕ) (S : CosetState) {s t : ℤ}
    (hs : 2 ≤ |s|) (ht : 2 ≤ |t|) :
    z k ∉ subCoset S.n₁ S.n₂ S.x₀ S.y₀ s t (resIdx z k S s t).1 (resIdx z k S s t).2 :=
  ((mem_resCandidates_iff z k S s t _).mp (resIdx_mem_resCandidates z k S hs ht)).2

theorem resIdx_le (z : ℕ → ℤ × ℤ) (k : ℕ) (S : CosetState) {s t : ℤ} {p : ℤ × ℤ}
    (hp : p ∈ resCandidates z k S s t) :
    toLex (resIdx z k S s t) ≤ toLex p :=
  lexLeast_le hp

/-- Under the graded bound `|q.1| + |q.2| ≤ |p.1| + |p.2|`, every pair in `ℤ × ℤ` has only
finitely many predecessors (`rem:choices`: order type `ω`). -/
theorem gradedPredecessors_finite :
    ∀ p : ℤ × ℤ, {q : ℤ × ℤ | |q.1| + |q.2| ≤ |p.1| + |p.2|}.Finite := by
  intro p
  set N : ℤ := |p.1| + |p.2|
  refine ((Set.finite_Icc (-N) N).prod (Set.finite_Icc (-N) N)).subset ?_
  intro q hq
  rw [Set.mem_ofPred_eq] at hq
  have h1 : |q.1| ≤ N := by linarith [abs_nonneg q.2]
  have h2 : |q.2| ≤ N := by linarith [abs_nonneg q.1]
  rw [Set.mem_prod, Set.mem_Icc, Set.mem_Icc]
  exact ⟨abs_le.mp h1, abs_le.mp h2⟩

/-- In the lexicographic product `ℕ ×ₗ ℕ`, `(1, 0)` has infinitely many predecessors
(`rem:choices`: order type `ω²`). -/
theorem lex_infinite_predecessors :
    {q : ℕ ×ₗ ℕ | q < toLex (1, 0)}.Infinite := by
  refine (Set.infinite_range_of_injective (f := fun b : ℕ ↦ toLex (0, b)) ?_).mono ?_
  · intro a b hab
    exact (Prod.ext_iff.mp (toLex.injective hab)).2
  · rintro _ ⟨b, rfl⟩
    rw [Set.mem_ofPred_eq, Prod.Lex.toLex_lt_toLex]
    exact Or.inl Nat.zero_lt_one

/-! ## Dense irrational rotation and lattice enumeration -/

/-- Forward integer multiples `k • a` of an irrational multiple of `p` are dense in
`AddCircle p`. -/
theorem denseRange_nsmul_coe_of_irrational {p a : ℝ} (hp : 0 < p) (hirr : Irrational (a / p)) :
    Dense (Set.range fun k : ℕ ↦ ((k : ℝ) * a : AddCircle p)) := by
  have : Fact (0 < p) := ⟨hp⟩
  have hz : DenseRange (fun k : ℤ ↦ k • (a : AddCircle p)) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr hirr
  have hn : DenseRange (fun k : ℕ ↦ k • (a : AddCircle p)) :=
    denseRange_zsmul_iff_nsmul.mp hz
  have hfun : (fun k : ℕ ↦ k • (a : AddCircle p)) =
      fun k : ℕ ↦ ((k : ℝ) * a : AddCircle p) := by
    funext k
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  simpa [DenseRange, hfun] using hn

/-- The explicit dense target angle sequence `θ_k = k (π √2) mod π` in `AddCircle Real.pi`. -/
noncomputable def targetAngle (k : ℕ) : AddCircle Real.pi :=
  ((k : ℝ) * (Real.pi * √2) : AddCircle Real.pi)

theorem targetAngle_apply (k : ℕ) :
    targetAngle k = ((k : ℝ) * (Real.pi * √2) : AddCircle Real.pi) := by rfl

/-- The target sequence `targetAngle` has dense range in `AddCircle Real.pi`. -/
theorem dense_range_targetAngle : Dense (Set.range targetAngle) := by
  have hirr : Irrational ((Real.pi * √2) / Real.pi) := by
    rw [mul_div_cancel_left₀ _ Real.pi_ne_zero]
    exact irrational_sqrt_two
  have h : targetAngle = fun k : ℕ ↦ ((k : ℝ) * (Real.pi * √2) : AddCircle Real.pi) :=
    funext targetAngle_apply
  rw [h]
  exact denseRange_nsmul_coe_of_irrational Real.pi_pos hirr

/-- Explicit enumeration of `ℤ × ℤ` via `Denumerable (ℤ × ℤ)`. -/
def zEnum : ℕ → ℤ × ℤ :=
  (Denumerable.eqv (ℤ × ℤ)).symm

theorem zEnum_apply (k : ℕ) : zEnum k = (Denumerable.eqv (ℤ × ℤ)).symm k := by rfl

theorem zEnum_surjective : Function.Surjective zEnum :=
  (Denumerable.eqv (ℤ × ℤ)).symm.surjective

/-! ## Recursive coset-splitting construction (`thm:main`) -/

private lemma exists_steerPair (S : CosetState) (k : ℕ) :
    ∃ p : ℤ × ℤ, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ 2 ≤ |p.1| ∧ 2 ≤ |p.2| ∧
      Int.gcd p.1 S.n₂ = 1 ∧ Int.gcd p.2 S.n₁ = 1 ∧ Int.gcd p.1 p.2 = 1 ∧
      ∃ hcop : Int.gcd (S.n₁ * p.1) (S.n₂ * p.2) = 1,
        dist (dirAngle ⟨S.n₁ * p.1, S.n₂ * p.2, hcop⟩) (targetAngle k) < 1 / ((k : ℝ) + 1) := by
  obtain ⟨s, t, hs0, ht0, hs2, ht2, hsn2, htn1, hst, hcop, hdist⟩ :=
    steering_addCircle S.n₁ S.n₂ S.hn₁ S.hn₂ S.hcop (targetAngle k) (1 / ((k : ℝ) + 1))
      (by positivity)
  exact ⟨(s, t), hs0, ht0, hs2, ht2, hsn2, htn1, hst, hcop, hdist⟩

private noncomputable def steerPair (S : CosetState) (k : ℕ) : ℤ × ℤ :=
  Classical.choose (exists_steerPair S k)

private lemma steerPair_spec (S : CosetState) (k : ℕ) :
    let p := steerPair S k
    p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ 2 ≤ |p.1| ∧ 2 ≤ |p.2| ∧
      Int.gcd p.1 S.n₂ = 1 ∧ Int.gcd p.2 S.n₁ = 1 ∧ Int.gcd p.1 p.2 = 1 ∧
      ∃ hcop : Int.gcd (S.n₁ * p.1) (S.n₂ * p.2) = 1,
        dist (dirAngle ⟨S.n₁ * p.1, S.n₂ * p.2, hcop⟩) (targetAngle k) < 1 / ((k : ℝ) + 1) :=
  Classical.choose_spec (exists_steerPair S k)

/-- Single step of the coset-reservation recursion for arbitrary admissible `(s, t)`:
updates `(n₁, n₂, x₀, y₀)` to `(n₁ |s|, n₂ |t|, x₀ + n₁ u₀, y₀ + n₂ w₀)` where
`(u₀, w₀) = resIdx z k S s t`. -/
def stepState (z : ℕ → ℤ × ℤ) (k : ℕ) (S : CosetState) (s t : ℤ)
    (hs0 : s ≠ 0) (ht0 : t ≠ 0)
    (hs₂ : Int.gcd s S.n₂ = 1) (ht₁ : Int.gcd t S.n₁ = 1) (hst : Int.gcd s t = 1) :
    CosetState where
  n₁ := S.n₁ * |s|
  n₂ := S.n₂ * |t|
  x₀ := S.x₀ + S.n₁ * (resIdx z k S s t).1
  y₀ := S.y₀ + S.n₂ * (resIdx z k S s t).2
  hn₁ := mul_pos S.hn₁ (abs_pos.mpr hs0)
  hn₂ := mul_pos S.hn₂ (abs_pos.mpr ht0)
  hcop := by
    have hgcd : Int.gcd (S.n₁ * |s|) (S.n₂ * |t|) = Int.gcd (S.n₁ * s) (S.n₂ * t) := by
      simp only [Int.gcd_def, Int.natAbs_mul, Int.natAbs_abs]
    rw [hgcd]
    exact splitting_primitivity S.hcop hs₂ ht₁ hst

@[simp]
theorem stepState_n₁ (z : ℕ → ℤ × ℤ) (k : ℕ) (S : CosetState) (s t : ℤ)
    (hs0 : s ≠ 0) (ht0 : t ≠ 0)
    (hs₂ : Int.gcd s S.n₂ = 1) (ht₁ : Int.gcd t S.n₁ = 1) (hst : Int.gcd s t = 1) :
    (stepState z k S s t hs0 ht0 hs₂ ht₁ hst).n₁ = S.n₁ * |s| := by rfl

@[simp]
theorem stepState_n₂ (z : ℕ → ℤ × ℤ) (k : ℕ) (S : CosetState) (s t : ℤ)
    (hs0 : s ≠ 0) (ht0 : t ≠ 0)
    (hs₂ : Int.gcd s S.n₂ = 1) (ht₁ : Int.gcd t S.n₁ = 1) (hst : Int.gcd s t = 1) :
    (stepState z k S s t hs0 ht0 hs₂ ht₁ hst).n₂ = S.n₂ * |t| := by rfl

@[simp]
theorem stepState_x₀ (z : ℕ → ℤ × ℤ) (k : ℕ) (S : CosetState) (s t : ℤ)
    (hs0 : s ≠ 0) (ht0 : t ≠ 0)
    (hs₂ : Int.gcd s S.n₂ = 1) (ht₁ : Int.gcd t S.n₁ = 1) (hst : Int.gcd s t = 1) :
    (stepState z k S s t hs0 ht0 hs₂ ht₁ hst).x₀ = S.x₀ + S.n₁ * (resIdx z k S s t).1 := by
  rfl

@[simp]
theorem stepState_y₀ (z : ℕ → ℤ × ℤ) (k : ℕ) (S : CosetState) (s t : ℤ)
    (hs0 : s ≠ 0) (ht0 : t ≠ 0)
    (hs₂ : Int.gcd s S.n₂ = 1) (ht₁ : Int.gcd t S.n₁ = 1) (hst : Int.gcd s t = 1) :
    (stepState z k S s t hs0 ht0 hs₂ ht₁ hst).y₀ = S.y₀ + S.n₂ * (resIdx z k S s t).2 := by
  rfl

theorem stepState_region (z : ℕ → ℤ × ℤ) (k : ℕ) (S : CosetState) (s t : ℤ)
    (hs0 : s ≠ 0) (ht0 : t ≠ 0)
    (hs₂ : Int.gcd s S.n₂ = 1) (ht₁ : Int.gcd t S.n₁ = 1) (hst : Int.gcd s t = 1) :
    (stepState z k S s t hs0 ht0 hs₂ ht₁ hst).region =
      subCoset S.n₁ S.n₂ S.x₀ S.y₀ s t (resIdx z k S s t).1 (resIdx z k S s t).2 := by
  rw [CosetState.region_def, stepState_n₁, stepState_n₂, stepState_x₀, stepState_y₀,
    subCoset_eq_rank2Coset]

theorem stepState_region_subset (z : ℕ → ℤ × ℤ) (k : ℕ) (S : CosetState) (s t : ℤ)
    (hs0 : s ≠ 0) (ht0 : t ≠ 0)
    (hs₂ : Int.gcd s S.n₂ = 1) (ht₁ : Int.gcd t S.n₁ = 1) (hst : Int.gcd s t = 1) :
    (stepState z k S s t hs0 ht0 hs₂ ht₁ hst).region ⊆ S.region := by
  rw [stepState_region, CosetState.region_def]
  exact subCoset_subset_rank2Coset _ _ _ _ _ _ _ _

theorem notMem_stepState_region (z : ℕ → ℤ × ℤ) (k : ℕ) (S : CosetState) {s t : ℤ}
    (hs0 : s ≠ 0) (ht0 : t ≠ 0) (hs : 2 ≤ |s|) (ht : 2 ≤ |t|)
    (hs₂ : Int.gcd s S.n₂ = 1) (ht₁ : Int.gcd t S.n₁ = 1) (hst : Int.gcd s t = 1) :
    z k ∉ (stepState z k S s t hs0 ht0 hs₂ ht₁ hst).region := by
  rw [stepState_region]
  exact resIdx_avoids z k S hs ht

/-- Recursive sequence of coset states `(R_k)_{k ≥ 0}` starting from `baseState` (`R_0 = ℤ²`). -/
noncomputable def stateSeq (z : ℕ → ℤ × ℤ) : ℕ → CosetState
  | 0 => baseState
  | k + 1 =>
      let S := stateSeq z k
      let p := steerPair S k
      let hp := steerPair_spec S k
      stepState z k S p.1 p.2 hp.1 hp.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1

theorem stateSeq_zero (z : ℕ → ℤ × ℤ) : stateSeq z 0 = baseState := by rfl

/-- The steering parameter `s` selected at stage `k`. -/
noncomputable def sAt (z : ℕ → ℤ × ℤ) (k : ℕ) : ℤ :=
  (steerPair (stateSeq z k) k).1

/-- The steering parameter `t` selected at stage `k`. -/
noncomputable def tAt (z : ℕ → ℤ × ℤ) (k : ℕ) : ℤ :=
  (steerPair (stateSeq z k) k).2

/-- The primitive direction `(P_k, Q_k) = (n₁ s, n₂ t)` realized at stage `k`. -/
noncomputable def achievedDir (z : ℕ → ℤ × ℤ) (k : ℕ) : PrimitiveDir :=
  splittingDir (stateSeq z k).hcop
    (steerPair_spec (stateSeq z k) k).2.2.2.2.1
    (steerPair_spec (stateSeq z k) k).2.2.2.2.2.1
    (steerPair_spec (stateSeq z k) k).2.2.2.2.2.2.1

@[simp]
theorem achievedDir_p (z : ℕ → ℤ × ℤ) (k : ℕ) :
    (achievedDir z k).p = (stateSeq z k).n₁ * sAt z k := by
  rw [achievedDir, splittingDir_p]
  rfl

@[simp]
theorem achievedDir_q (z : ℕ → ℤ × ℤ) (k : ℕ) :
    (achievedDir z k).q = (stateSeq z k).n₂ * tAt z k := by
  rw [achievedDir, splittingDir_q]
  rfl

theorem achievedDir_eq_splittingDir (z : ℕ → ℤ × ℤ) (k : ℕ)
    {hs₂ : Int.gcd (sAt z k) (stateSeq z k).n₂ = 1}
    {ht₁ : Int.gcd (tAt z k) (stateSeq z k).n₁ = 1}
    {hst : Int.gcd (sAt z k) (tAt z k) = 1} :
    achievedDir z k = splittingDir (stateSeq z k).hcop hs₂ ht₁ hst := by
  ext <;> simp

/-- Full specification of `(sAt z k, tAt z k)` and `achievedDir z k` from `lem:steering`. -/
theorem stAt_spec (z : ℕ → ℤ × ℤ) (k : ℕ) :
    sAt z k ≠ 0 ∧ tAt z k ≠ 0 ∧ 2 ≤ |sAt z k| ∧ 2 ≤ |tAt z k| ∧
      Int.gcd (sAt z k) (stateSeq z k).n₂ = 1 ∧
      Int.gcd (tAt z k) (stateSeq z k).n₁ = 1 ∧
      Int.gcd (sAt z k) (tAt z k) = 1 ∧
      dist (dirAngle (achievedDir z k)) (targetAngle k) < 1 / ((k : ℝ) + 1) := by
  have hp := steerPair_spec (stateSeq z k) k
  refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.1, ?_⟩
  obtain ⟨hcop, hdist⟩ := hp.2.2.2.2.2.2.2
  have hdir : (⟨(stateSeq z k).n₁ * (steerPair (stateSeq z k) k).1,
      (stateSeq z k).n₂ * (steerPair (stateSeq z k) k).2, hcop⟩ : PrimitiveDir) =
      achievedDir z k := by
    ext <;> simp [sAt, tAt]
  rwa [← hdir]

theorem stateSeq_succ (z : ℕ → ℤ × ℤ) (k : ℕ) :
    stateSeq z (k + 1) =
      stepState z k (stateSeq z k) (sAt z k) (tAt z k)
        (stAt_spec z k).1 (stAt_spec z k).2.1
        (stAt_spec z k).2.2.2.2.1 (stAt_spec z k).2.2.2.2.2.1
        (stAt_spec z k).2.2.2.2.2.2.1 := by rfl

/-- The reserved coset region `R_k` at stage `k`. -/
noncomputable def regionSeq (z : ℕ → ℤ × ℤ) (k : ℕ) : Set (ℤ × ℤ) :=
  (stateSeq z k).region

theorem regionSeq_def (z : ℕ → ℤ × ℤ) (k : ℕ) :
    regionSeq z k = (stateSeq z k).region := by rfl

theorem regionSeq_eq_rank2Coset (z : ℕ → ℤ × ℤ) (k : ℕ) :
    regionSeq z k =
      rank2Coset (stateSeq z k).n₁ (stateSeq z k).n₂ (stateSeq z k).x₀ (stateSeq z k).y₀ := by
  rw [regionSeq_def, CosetState.region_def]

theorem regionSeq_succ_eq_subCoset (z : ℕ → ℤ × ℤ) (k : ℕ) :
    regionSeq z (k + 1) =
      subCoset (stateSeq z k).n₁ (stateSeq z k).n₂ (stateSeq z k).x₀ (stateSeq z k).y₀
        (sAt z k) (tAt z k)
        (resIdx z k (stateSeq z k) (sAt z k) (tAt z k)).1
        (resIdx z k (stateSeq z k) (sAt z k) (tAt z k)).2 := by
  rw [regionSeq_def, stateSeq_succ, stepState_region]

/-- The lattice points claimed at stage `k`, namely `R_k \ R_{k+1}`. -/
noncomputable def claimsSeq (z : ℕ → ℤ × ℤ) (k : ℕ) : Set (ℤ × ℤ) :=
  regionSeq z k \ regionSeq z (k + 1)

theorem claimsSeq_def (z : ℕ → ℤ × ℤ) (k : ℕ) :
    claimsSeq z k = regionSeq z k \ regionSeq z (k + 1) := by rfl

@[simp]
theorem mem_claimsSeq_iff (z : ℕ → ℤ × ℤ) (k : ℕ) (w : ℤ × ℤ) :
    w ∈ claimsSeq z k ↔ w ∈ regionSeq z k ∧ w ∉ regionSeq z (k + 1) := by rfl

theorem claimsSeq_subset_regionSeq (z : ℕ → ℤ × ℤ) (k : ℕ) :
    claimsSeq z k ⊆ regionSeq z k := by
  intro w hw
  exact ((mem_claimsSeq_iff z k w).mp hw).1

theorem regionSeq_zero (z : ℕ → ℤ × ℤ) : regionSeq z 0 = Set.univ := by
  rw [regionSeq_def, stateSeq_zero, baseState_region]

theorem regionSeq_succ_subset (z : ℕ → ℤ × ℤ) (k : ℕ) :
    regionSeq z (k + 1) ⊆ regionSeq z k := by
  rw [regionSeq_def, stateSeq_succ]
  exact stepState_region_subset _ _ _ _ _ _ _ _ _ _

theorem regionSeq_anti (z : ℕ → ℤ × ℤ) {i j : ℕ} (hij : i ≤ j) :
    regionSeq z j ⊆ regionSeq z i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction d with
  | zero => exact Set.Subset.rfl
  | succ d ih => exact (regionSeq_succ_subset z (i + d)).trans ih

/-- **Coverage invariant (`eq:main-coverage-invariant`)**: a lattice point lies outside `R_k`
precisely when some earlier stage `i < k` claimed it. -/
theorem coverage_invariant (z : ℕ → ℤ × ℤ) (k : ℕ) :
    Set.univ \ regionSeq z k = ⋃ i ∈ Finset.range k, claimsSeq z i := by
  induction k with
  | zero => simp [regionSeq_zero]
  | succ k ih =>
      have hsub := regionSeq_succ_subset z k
      have hsplit : Set.univ \ regionSeq z (k + 1) =
          (Set.univ \ regionSeq z k) ∪ claimsSeq z k := by
        ext w
        simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_union, mem_claimsSeq_iff]
        exact ⟨fun hw ↦ by by_cases hwk : w ∈ regionSeq z k <;> simp_all,
          by rintro (hwk | ⟨_, hw1⟩); exacts [fun h1 ↦ hwk (hsub h1), hw1]⟩
      rw [hsplit, ih, Finset.range_add_one]
      ext w
      simp [or_comm]

/-- **Coverage (`eq:main-coverage`)**: when `z` enumerates `ℤ × ℤ` surjectively, every lattice
point is claimed at some finite stage. -/
theorem coverage_eq_univ (z : ℕ → ℤ × ℤ) (hz : Function.Surjective z) :
    (⋃ k : ℕ, claimsSeq z k) = Set.univ := by
  ext w
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨k, hk⟩ := hz w
  by_cases hwk : w ∈ regionSeq z k
  · refine ⟨k, (mem_claimsSeq_iff z k w).mpr ⟨hwk, ?_⟩⟩
    rw [regionSeq_succ_eq_subCoset, ← hk]
    exact resIdx_avoids z k (stateSeq z k) (stAt_spec z k).2.2.1 (stAt_spec z k).2.2.2.1
  · have hcov : w ∈ ⋃ i ∈ Finset.range k, claimsSeq z i := by
      rw [← coverage_invariant z k]
      exact ⟨Set.mem_univ w, hwk⟩
    simp only [Set.mem_iUnion, exists_prop] at hcov
    obtain ⟨i, -, hwi⟩ := hcov
    exact ⟨i, hwi⟩

/-- Whenever `z` is surjective, the intersection of all reserved regions `R_k` is empty. -/
theorem iInter_regionSeq_eq_empty (z : ℕ → ℤ × ℤ) (hz : Function.Surjective z) :
    (⋂ k : ℕ, regionSeq z k) = ∅ := by
  ext w
  simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
  intro hw
  have hcov : w ∈ ⋃ k : ℕ, claimsSeq z k := by
    rw [coverage_eq_univ z hz]
    exact Set.mem_univ w
  simp only [Set.mem_iUnion, mem_claimsSeq_iff] at hcov
  obtain ⟨k, -, hnot⟩ := hcov
  exact hnot (hw (k + 1))

/-- Stage-claimed sets are pairwise disjoint (`claimsSeq z k` and `claimsSeq z j` are disjoint
for `k < j`). -/
theorem claims_disjoint (z : ℕ → ℤ × ℤ) {k j : ℕ} (hkj : k < j) :
    Disjoint (claimsSeq z k) (claimsSeq z j) := by
  rw [Set.disjoint_left]
  intro w hwk hwj
  have h1 : w ∉ regionSeq z (k + 1) := ((mem_claimsSeq_iff z k w).mp hwk).2
  have h2 : w ∈ regionSeq z j := claimsSeq_subset_regionSeq z j hwj
  exact h1 (regionSeq_anti z hkj h2)

/-- At each stage `k`, `n₁` at least doubles: `2 * n₁^(k) ≤ n₁^(k+1)`. -/
theorem n1_step_double (z : ℕ → ℤ × ℤ) (k : ℕ) :
    2 * (stateSeq z k).n₁ ≤ (stateSeq z (k + 1)).n₁ := by
  rw [stateSeq_succ, stepState_n₁]
  have hs : 2 ≤ |sAt z k| := (stAt_spec z k).2.2.1
  have hn : 0 < (stateSeq z k).n₁ := (stateSeq z k).hn₁
  nlinarith

/-- The sequence `k ↦ (stateSeq z k).n₁` is strictly increasing (`thm:main`). -/
theorem n1_strictMono (z : ℕ → ℤ × ℤ) :
    StrictMono fun k : ℕ ↦ (stateSeq z k).n₁ := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hd := n1_step_double z k
  have hn : 0 < (stateSeq z k).n₁ := (stateSeq z k).hn₁
  linarith

/-- The absolute value of `(achievedDir z k).p` equals `(stateSeq z (k + 1)).n₁`. -/
theorem abs_achievedDir_p (z : ℕ → ℤ × ℤ) (k : ℕ) :
    |(achievedDir z k).p| = (stateSeq z (k + 1)).n₁ := by
  rw [achievedDir_p, stateSeq_succ, stepState_n₁, abs_mul,
    abs_of_pos (stateSeq z k).hn₁]

/-! ## Sharpness counterexample for the reservation rule -/

/-- Reserving the sub-coset containing `(0, 0)` at every stage with `(s, t) = (2, 3)` produces a
strictly decreasing chain `R'_k = rank2Coset (2^k) (3^k) 0 0` with `gcd(2^k, 3^k) = 1` and
density `1 / (2^k * 3^k) → 0`, yet retains `(0, 0)` in `⋂ k, R'_k`. -/
theorem always_reserve_origin_counterexample :
    let R' : ℕ → Set (ℤ × ℤ) := fun k ↦ rank2Coset ((2 : ℤ) ^ k) ((3 : ℤ) ^ k) 0 0
    R' 0 = Set.univ ∧
    (∀ k : ℕ, Int.gcd ((2 : ℤ) ^ k) ((3 : ℤ) ^ k) = 1) ∧
    (∀ k : ℕ, R' (k + 1) = subCoset ((2 : ℤ) ^ k) ((3 : ℤ) ^ k) 0 0 2 3 0 0) ∧
    (∀ k : ℕ, R' (k + 1) ⊂ R' k) ∧
    ((0, 0) ∈ ⋂ k : ℕ, R' k) ∧
    Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((2 : ℝ) ^ k * (3 : ℝ) ^ k))
      Filter.atTop (nhds 0) := by
  intro R'
  have hstep : ∀ k : ℕ,
      R' (k + 1) = subCoset ((2 : ℤ) ^ k) ((3 : ℤ) ^ k) 0 0 2 3 0 0 := by
    intro k
    dsimp [R']
    rw [subCoset_eq_rank2Coset]
    have hpow2 : (2 : ℤ) ^ (k + 1) = (2 : ℤ) ^ k * |(2 : ℤ)| := by
      rw [pow_succ, abs_of_pos (by decide)]
    have hpow3 : (3 : ℤ) ^ (k + 1) = (3 : ℤ) ^ k * |(3 : ℤ)| := by
      rw [pow_succ, abs_of_pos (by decide)]
    simp [hpow2, hpow3]
  refine ⟨?_, ?_, hstep, ?_, ?_, ?_⟩
  · simp [R', rank2Coset_one_one]
  · intro k
    rw [Int.gcd_def, Int.natAbs_pow, Int.natAbs_pow]
    exact Nat.Coprime.pow k k (by decide)
  · intro k
    rw [Set.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · rw [hstep k]
      exact subCoset_subset_rank2Coset _ _ _ _ _ _ _ _
    · intro heq
      have hmem : ((2 : ℤ) ^ k, (0 : ℤ)) ∈ R' k := by
        rw [mem_rank2Coset_iff, Int.modEq_zero_iff_dvd, Int.modEq_zero_iff_dvd]
        exact ⟨dvd_rfl, dvd_zero _⟩
      rw [← heq, mem_rank2Coset_iff, Int.modEq_zero_iff_dvd] at hmem
      have hpos : (0 : ℤ) < (2 : ℤ) ^ k := pow_pos (by decide) k
      have hle : (2 : ℤ) ^ (k + 1) ≤ (2 : ℤ) ^ k := Int.le_of_dvd hpos hmem.1
      have hlt : (2 : ℤ) ^ k < (2 : ℤ) ^ (k + 1) := by rw [pow_succ]; linarith
      exact not_lt_of_ge hle hlt
  · rw [Set.mem_iInter]
    intro k
    rw [mem_rank2Coset_iff]
    exact ⟨Int.ModEq.refl 0, Int.ModEq.refl 0⟩
  · have hfun : (fun k : ℕ ↦ (1 : ℝ) / ((2 : ℝ) ^ k * (3 : ℝ) ^ k)) =
        fun k : ℕ ↦ ((1 / 6 : ℝ) ^ k) := by
      funext k
      rw [← mul_pow, one_div_pow]
      norm_num
    rw [hfun]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

end Papers.arxiv_2608_22550
