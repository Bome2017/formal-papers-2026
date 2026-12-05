module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Treisman, "Loop content of bond
   percolation on hyperbolic triangulations: an exact identity and a $1/\lambda$ expansion",
   arXiv:2609.30347 (v1), https://arxiv.org/abs/2609.30347v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2609_30347.BulkExpansion
public import Papers.arxiv_2609_30347.TriangulatedDisk

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Wheel Bond-Percolation Model and Renewal Limit

Formalizes the finite Bernoulli bond-percolation wheel model from Section 4.3 of
`arXiv:2609.30347v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

An $r$-cycle of ring vertices `some i` (`i : Fin r`) is attached to a contracted interior hub
vertex `none`. Each rim edge between `i` and `(i + 1) mod r` is open with probability $p$, and
each ring vertex lacks an open inward spoke to `none` with probability $s$. Decomposing the
connected components distinct from `none` into maximal spoke-free runs (`fullCycle`, `longRun`,
`shortRun`) yields an exact formula for the expected number of new components matching
`expectedWheelComponents r p s`, and per-vertex convergence to `wheelIntegrand α p` as
$r \to \infty$. We also formalize the two-type wheel percolation model (`twoTypeWheelSpokeAbsent`,
`twoTypeWheelOutcomeProb`, `expected_twoTypeWheelNewComponentCount`) with random vertex types
(`.vType` with probability $\alpha$, `.eType` with probability $1 - \alpha$) and link `cEff p`
to the finite wheel percolation model at `(effRimProb p, 1 - p)`.

## Main declarations

* `wheelPercolationGraph`, `wheelNewComponentCount`, `wheelNewComponentCount_eq_card_ne`: finite
  wheel percolation graph and count of connected components not containing the interior hub.
* `wheelOutcomeProb`, `wheelOutcomeProb_nonneg`, `sum_wheelOutcomeProb_eq_one`: product Bernoulli
  probability distribution over rim and inward-spoke configurations.
* `fullCycle`, `longRun`, `shortRun`, `wheelComponentRunEquiv`,
  `wheelNewComponentCount_eq_run_sum`: explicit bijection between non-hub connected components and
  maximal spoke-free runs for $r \ge 3$.
* `expected_wheelNewComponentCount`, `tendsto_expected_wheelNewComponentCount_div`: exact finite
  expectation identity `= expectedWheelComponents r p s` and infinite-ring per-vertex convergence
  to `wheelIntegrand α p`.
* `twoTypeWheelSpokeAbsent`, `twoTypeWheelOutcomeProb`, `twoType_spokeAbsent_prob`,
  `expected_twoTypeWheelNewComponentCount`, `tendsto_expected_twoTypeWheelNewComponentCount_div`:
  two-type wheel percolation model with independent vertex types and convergence to
  `wheelIntegrand α p`.
* `tendsto_expected_wheelNewComponentCount_cEff_div`: per-vertex convergence of
  `wheelPercolationGraph` at effective rim probability `effRimProb p` and spoke-absent probability
  `1 - p` to `cEff p`.

## Source correspondence

* `curvature-percolation-homology.tex`, Section 4.3.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_30347

open Filter Topology

/-! ### 1. Finite Wheel Percolation Graph -/

/-- The bond-percolation graph on a finite wheel of ring size $r$:
`none` represents the contracted interior hub, `some i` (`i : Fin r`) are the $r$ ring vertices,
`none` is adjacent to `some i` iff `noSpoke i = false`, and consecutive ring vertices `some i`,
`some ((i + 1) mod r)` are adjacent iff `rim i = true`. -/
def wheelPercolationGraph (r : ℕ) (rim noSpoke : Fin r → Bool) :
    SimpleGraph (Option (Fin r)) where
  Adj
    | none, none => False
    | none, some i => noSpoke i = false
    | some i, none => noSpoke i = false
    | some i, some j =>
      i ≠ j ∧
        ((j.1 = (i.1 + 1) % r ∧ rim i = true) ∨ (i.1 = (j.1 + 1) % r ∧ rim j = true))
  symm := ⟨by
    rintro (_ | i) (_ | j) h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (_ | i) h
    · exact h
    · exact h.1 rfl⟩

theorem wheelPercolationGraph_adj_none_none (r : ℕ) (rim noSpoke : Fin r → Bool) :
    ¬ (wheelPercolationGraph r rim noSpoke).Adj none none := by
  unfold wheelPercolationGraph; exact id

@[simp]
theorem wheelPercolationGraph_adj_none_some (r : ℕ) (rim noSpoke : Fin r → Bool) (i : Fin r) :
    (wheelPercolationGraph r rim noSpoke).Adj none (some i) ↔ noSpoke i = false := by
  unfold wheelPercolationGraph; exact Iff.rfl

@[simp]
theorem wheelPercolationGraph_adj_some_none (r : ℕ) (rim noSpoke : Fin r → Bool) (i : Fin r) :
    (wheelPercolationGraph r rim noSpoke).Adj (some i) none ↔ noSpoke i = false := by
  unfold wheelPercolationGraph; exact Iff.rfl

@[simp]
theorem wheelPercolationGraph_adj_some_some (r : ℕ) (rim noSpoke : Fin r → Bool) (i j : Fin r) :
    (wheelPercolationGraph r rim noSpoke).Adj (some i) (some j) ↔
      i ≠ j ∧
        ((j.1 = (i.1 + 1) % r ∧ rim i = true) ∨ (i.1 = (j.1 + 1) % r ∧ rim j = true)) := by
  unfold wheelPercolationGraph; exact Iff.rfl

/-- Number of new connected components contributed by the outer wheel ring beyond the interior
hub component. -/
noncomputable def wheelNewComponentCount (r : ℕ) (rim noSpoke : Fin r → Bool) : ℕ :=
  Nat.card (wheelPercolationGraph r rim noSpoke).ConnectedComponent - 1

theorem wheelNewComponentCount_def (r : ℕ) (rim noSpoke : Fin r → Bool) :
    wheelNewComponentCount r rim noSpoke =
      Nat.card (wheelPercolationGraph r rim noSpoke).ConnectedComponent - 1 := by
  unfold wheelNewComponentCount; rfl

/-- The new component count equals the number of connected components distinct from the interior
hub component `connectedComponentMk none`. -/
theorem wheelNewComponentCount_eq_card_ne (r : ℕ) (rim noSpoke : Fin r → Bool) :
    wheelNewComponentCount r rim noSpoke =
      Nat.card
        { C : (wheelPercolationGraph r rim noSpoke).ConnectedComponent //
          C ≠ (wheelPercolationGraph r rim noSpoke).connectedComponentMk none } := by
  classical
  let G := wheelPercolationGraph r rim noSpoke
  let e : G.ConnectedComponent ≃
      Unit ⊕ { C : G.ConnectedComponent // C ≠ G.connectedComponentMk none } :=
    { toFun := fun C ↦
        if h : C = G.connectedComponentMk none then Sum.inl () else Sum.inr ⟨C, h⟩
      invFun := fun
        | Sum.inl () => G.connectedComponentMk none
        | Sum.inr ⟨C, _⟩ => C
      left_inv := fun C ↦ by by_cases h : C = G.connectedComponentMk none <;> simp [h]
      right_inv := fun x ↦ by
        cases x with
        | inl _ => simp
        | inr C => simp [C.2] }
  have hcard : Nat.card (wheelPercolationGraph r rim noSpoke).ConnectedComponent =
      1 + Nat.card { C : (wheelPercolationGraph r rim noSpoke).ConnectedComponent //
        C ≠ (wheelPercolationGraph r rim noSpoke).connectedComponentMk none } := by
    change Nat.card G.ConnectedComponent =
      1 + Nat.card { C : G.ConnectedComponent // C ≠ G.connectedComponentMk none }
    rw [Nat.card_congr e, Nat.card_sum, Nat.card_unique]
  rw [wheelNewComponentCount_def, hcard, Nat.add_sub_cancel_left]

/-! ### 2. Product Bernoulli Measure on Wheel Configurations -/

/-- Probability weight of a rim/spoke outcome `ω = (rim, noSpoke)` under independent Bernoulli
bond percolation with rim-open probability $p$ and spoke-absent probability $s$. -/
noncomputable def wheelOutcomeProb (r : ℕ) (p s : ℝ) (ω : (Fin r → Bool) × (Fin r → Bool)) : ℝ :=
  (∏ i : Fin r, if ω.1 i then p else 1 - p) * (∏ i : Fin r, if ω.2 i then s else 1 - s)

@[simp]
theorem wheelOutcomeProb_apply (r : ℕ) (p s : ℝ) (ω : (Fin r → Bool) × (Fin r → Bool)) :
    wheelOutcomeProb r p s ω =
      (∏ i : Fin r, if ω.1 i then p else 1 - p) * (∏ i : Fin r, if ω.2 i then s else 1 - s) := by
  unfold wheelOutcomeProb; rfl

theorem wheelOutcomeProb_nonneg {r : ℕ} {p s : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (ω : (Fin r → Bool) × (Fin r → Bool)) :
    0 ≤ wheelOutcomeProb r p s ω := by
  rw [wheelOutcomeProb_apply]
  refine mul_nonneg (Finset.prod_nonneg fun i _ ↦ ?_) (Finset.prod_nonneg fun i _ ↦ ?_)
  · split_ifs <;> linarith [hp.1, hp.2]
  · split_ifs <;> linarith [hs.1, hs.2]

theorem sum_wheelOutcomeProb_eq_one (r : ℕ) (p s : ℝ) :
    ∑ ω : (Fin r → Bool) × (Fin r → Bool), wheelOutcomeProb r p s ω = 1 := by
  have hprod : ∀ q : ℝ, ∑ u : Fin r → Bool, (∏ i : Fin r, if u i then q else 1 - q) = 1 := by
    intro q
    rw [← Fintype.prod_sum (fun (_ : Fin r) (b : Bool) ↦ if b then q else 1 - q)]
    simp
  simp_rw [wheelOutcomeProb_apply]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ u : Fin r → Bool,
      (∑ v : Fin r → Bool,
        (∏ i : Fin r, if u i then p else 1 - p) * (∏ i : Fin r, if v i then s else 1 - s)) =
      (∏ i : Fin r, if u i then p else 1 - p) *
        (∑ v : Fin r → Bool, ∏ i : Fin r, if v i then s else 1 - s) :=
    fun _ ↦ (Finset.mul_sum Finset.univ _ _).symm
  simp_rw [h1]
  rw [← Finset.sum_mul, hprod p, hprod s, mul_one]

/-! ### 3. Deterministic Run Decomposition of Non-Hub Components -/

/-- Event that every rim edge is open and every inward spoke is absent, yielding a single
spoke-free cycle component detached from the hub. -/
def fullCycle {r : ℕ} (rim noSpoke : Fin r → Bool) : Prop :=
  (∀ i, rim i = true) ∧ (∀ i, noSpoke i = true)

theorem fullCycle_iff {r : ℕ} (rim noSpoke : Fin r → Bool) :
    fullCycle rim noSpoke ↔ (∀ i, rim i = true) ∧ (∀ i, noSpoke i = true) := by
  unfold fullCycle; exact Iff.rfl

instance instDecidableFullCycle {r : ℕ} (rim noSpoke : Fin r → Bool) :
    Decidable (fullCycle rim noSpoke) :=
  decidable_of_iff ((∀ i, rim i = true) ∧ (∀ i, noSpoke i = true))
    (fullCycle_iff rim noSpoke).symm

/-- Event that a maximal spoke-free run spans all $r$ ring vertices starting at `i`, with only
the rim edge preceding `i` absent. -/
def longRun {r : ℕ} (rim noSpoke : Fin r → Bool) (i : Fin r) : Prop :=
  rim (cyclicPrev i.pos i) = false ∧
    (∀ m : Fin (r - 1), rim ⟨(i.1 + m.1) % r, Nat.mod_lt _ i.pos⟩ = true) ∧
    (∀ j, noSpoke j = true)

theorem longRun_iff {r : ℕ} (rim noSpoke : Fin r → Bool) (i : Fin r) :
    longRun rim noSpoke i ↔
      rim (cyclicPrev i.pos i) = false ∧
        (∀ m : Fin (r - 1), rim ⟨(i.1 + m.1) % r, Nat.mod_lt _ i.pos⟩ = true) ∧
        (∀ j, noSpoke j = true) := by
  unfold longRun; exact Iff.rfl

instance instDecidableLongRun {r : ℕ} (rim noSpoke : Fin r → Bool) (i : Fin r) :
    Decidable (longRun rim noSpoke i) :=
  decidable_of_iff
    (rim (cyclicPrev i.pos i) = false ∧
      (∀ m : Fin (r - 1), rim ⟨(i.1 + m.1) % r, Nat.mod_lt _ i.pos⟩ = true) ∧
      (∀ j, noSpoke j = true))
    (longRun_iff rim noSpoke i).symm

/-- Event that a maximal spoke-free run of $k$ vertices starts at `i` and terminates at
`(i + k - 1) mod r`. -/
def shortRun {r : ℕ} (rim noSpoke : Fin r → Bool) (i : Fin r) (k : ℕ) : Prop :=
  rim (cyclicPrev i.pos i) = false ∧
    (∀ m : ℕ, m < k - 1 → rim ⟨(i.1 + m) % r, Nat.mod_lt _ i.pos⟩ = true) ∧
    rim ⟨(i.1 + (k - 1)) % r, Nat.mod_lt _ i.pos⟩ = false ∧
    (∀ m : ℕ, m < k → noSpoke ⟨(i.1 + m) % r, Nat.mod_lt _ i.pos⟩ = true)

theorem shortRun_iff {r : ℕ} (rim noSpoke : Fin r → Bool) (i : Fin r) (k : ℕ) :
    shortRun rim noSpoke i k ↔
      rim (cyclicPrev i.pos i) = false ∧
        (∀ m : ℕ, m < k - 1 → rim ⟨(i.1 + m) % r, Nat.mod_lt _ i.pos⟩ = true) ∧
        rim ⟨(i.1 + (k - 1)) % r, Nat.mod_lt _ i.pos⟩ = false ∧
        (∀ m : ℕ, m < k → noSpoke ⟨(i.1 + m) % r, Nat.mod_lt _ i.pos⟩ = true) := by
  unfold shortRun; exact Iff.rfl

instance instDecidableShortRun {r : ℕ} (rim noSpoke : Fin r → Bool) (i : Fin r) (k : ℕ) :
    Decidable (shortRun rim noSpoke i k) :=
  decidable_of_iff
    (rim (cyclicPrev i.pos i) = false ∧
      (∀ m : ℕ, m < k - 1 → rim ⟨(i.1 + m) % r, Nat.mod_lt _ i.pos⟩ = true) ∧
      rim ⟨(i.1 + (k - 1)) % r, Nat.mod_lt _ i.pos⟩ = false ∧
      (∀ m : ℕ, m < k → noSpoke ⟨(i.1 + m) % r, Nat.mod_lt _ i.pos⟩ = true))
    (shortRun_iff rim noSpoke i k).symm

private def ringShift {r : ℕ} (i : Fin r) (m : ℕ) : Fin r :=
  ⟨(i.1 + m) % r, Nat.mod_lt _ i.pos⟩

private lemma ringShift_zero {r : ℕ} (i : Fin r) : ringShift i 0 = i := by
  ext; simp [ringShift, Nat.mod_eq_of_lt i.2]

private lemma ringShift_succ {r : ℕ} (i : Fin r) (m : ℕ) :
    ringShift i (m + 1) = cyclicNext i.pos (ringShift i m) := by
  ext; simp only [ringShift, cyclicNext_val, Nat.mod_add_mod, add_assoc]

private lemma ringShift_add {r : ℕ} (i : Fin r) (m n : ℕ) :
    ringShift (ringShift i m) n = ringShift i (m + n) := by
  ext; simp [ringShift, Nat.mod_add_mod, add_assoc]

private lemma ringShift_pred_one {r : ℕ} (i : Fin r) :
    ringShift i (r - 1) = cyclicPrev i.pos i := by
  ext; rw [cyclicPrev_val]; rfl

private lemma cyclicPrev_ringShift_succ {r : ℕ} (hr : 1 ≤ r) (i : Fin r) (m : ℕ) :
    cyclicPrev i.pos (ringShift i (m + 1)) = ringShift i m := by
  rw [ringShift_succ, cyclicPrev_cyclicNext hr]

private lemma ringShift_inj {r : ℕ} (i : Fin r) {m₁ m₂ : ℕ} (hm₁ : m₁ < r) (hm₂ : m₂ < r)
    (h : ringShift i m₁ = ringShift i m₂) : m₁ = m₂ := by
  have hval : (i.1 + m₁) % r = (i.1 + m₂) % r := congrArg Fin.val h
  have hi : i.1 < r := i.2
  have hmod : ∀ m < r, (i.1 + m) % r = if i.1 + m < r then i.1 + m else i.1 + m - r := by
    intro m hm
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have hle : i.1 + m - r < r := by omega
      conv_lhs => rw [show i.1 + m = (i.1 + m - r) + r by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hle]
  rw [hmod m₁ hm₁, hmod m₂ hm₂] at hval
  split_ifs at hval <;> omega

private lemma exists_ringShift_eq {r : ℕ} (i j : Fin r) :
    ∃ m : ℕ, m < r ∧ ringShift i m = j := by
  refine ⟨(j.1 + r - i.1) % r, Nat.mod_lt _ i.pos, ?_⟩
  ext
  have hi : i.1 < r := i.2
  have hj : j.1 < r := j.2
  simp only [ringShift]
  rw [Nat.add_mod_mod, show i.1 + (j.1 + r - i.1) = j.1 + r by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hj]

private lemma ringShift_ne_cyclicPrev {r : ℕ} (i : Fin r) {m : ℕ} (hm : m < r - 1) :
    ringShift i m ≠ cyclicPrev i.pos i := by
  rw [← ringShift_pred_one]
  intro h
  have := ringShift_inj i (by omega) (by omega) h
  omega

private lemma reachable_invariant {V : Type*} {G : SimpleGraph V} (P : V → Prop)
    (hstep : ∀ u v, P u → G.Adj u v → P v) {u v : V} (h : G.Reachable u v) :
    P u → P v := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact id
  | cons hadj _ ih => intro hu; exact ih (hstep _ _ hu hadj)

private lemma adj_cyclicNext_of_rim {r : ℕ} (hr : 2 ≤ r) {rim noSpoke : Fin r → Bool}
    {i : Fin r} (h : rim i = true) :
    (wheelPercolationGraph r rim noSpoke).Adj (some i) (some (cyclicNext i.pos i)) := by
  rw [wheelPercolationGraph_adj_some_some]
  exact ⟨(cyclicNext_ne_self hr i).symm, Or.inl ⟨rfl, h⟩⟩

private lemma adj_some_some_iff {r : ℕ} (hr : 2 ≤ r) {rim noSpoke : Fin r → Bool}
    {i j : Fin r} :
    (wheelPercolationGraph r rim noSpoke).Adj (some i) (some j) ↔
      (j = cyclicNext i.pos i ∧ rim i = true) ∨ (i = cyclicNext j.pos j ∧ rim j = true) := by
  rw [wheelPercolationGraph_adj_some_some]
  constructor
  · rintro ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact Or.inl ⟨Fin.ext h1, h2⟩
    · exact Or.inr ⟨Fin.ext h1, h2⟩
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact ⟨(cyclicNext_ne_self hr i).symm, Or.inl ⟨rfl, h⟩⟩
    · exact ⟨cyclicNext_ne_self hr j, Or.inr ⟨rfl, h⟩⟩

private lemma reachable_ringShift_of_rim_open {r : ℕ} (hr : 2 ≤ r)
    {rim noSpoke : Fin r → Bool} (i : Fin r) (k : ℕ)
    (h : ∀ m < k, rim (ringShift i m) = true) :
    (wheelPercolationGraph r rim noSpoke).Reachable (some i) (some (ringShift i k)) := by
  induction k with
  | zero => rw [ringShift_zero]
  | succ k ih =>
    rw [ringShift_succ]
    exact (ih fun m hm ↦ h m (by omega)).trans
      (adj_cyclicNext_of_rim hr (h k (by omega))).reachable

private lemma not_reachable_none_of_all_noSpoke {r : ℕ} {rim noSpoke : Fin r → Bool}
    (hspoke : ∀ j, noSpoke j = true) (i : Fin r) :
    (wheelPercolationGraph r rim noSpoke).connectedComponentMk (some i) ≠
      (wheelPercolationGraph r rim noSpoke).connectedComponentMk none := by
  intro heq
  have hreach := SimpleGraph.ConnectedComponent.exact heq
  have hinv : (fun v : Option (Fin r) ↦ v.isSome) none := by
    refine reachable_invariant (fun v ↦ v.isSome) ?_ hreach rfl
    rintro (_ | u) (_ | v) hu hadj
    · exact Bool.noConfusion hu
    · exact Bool.noConfusion hu
    · rw [wheelPercolationGraph_adj_some_none, hspoke u] at hadj
      exact Bool.noConfusion hadj
    · rfl
  exact Bool.noConfusion hinv

private lemma shortRun_reachable_iff {r : ℕ} (hr : 3 ≤ r) {rim noSpoke : Fin r → Bool}
    {i : Fin r} {k : ℕ} (hk1 : 1 ≤ k) (hshort : shortRun rim noSpoke i k)
    (v : Option (Fin r)) :
    (wheelPercolationGraph r rim noSpoke).Reachable (some i) v ↔
      ∃ m < k, v = some (ringShift i m) := by
  rw [shortRun_iff] at hshort
  rcases hshort with ⟨hprev, hmid, hlast, hspoke⟩
  constructor
  · intro hreach
    refine reachable_invariant (fun w ↦ ∃ m < k, w = some (ringShift i m)) ?_ hreach
      ⟨0, hk1, by rw [ringShift_zero]⟩
    rintro u w ⟨m, hm, rfl⟩ hadj
    rcases w with _ | j
    · rw [wheelPercolationGraph_adj_some_none] at hadj
      have hs := hspoke m hm
      change noSpoke (ringShift i m) = true at hs
      rw [hs] at hadj
      exact Bool.noConfusion hadj
    · rw [adj_some_some_iff (by omega)] at hadj
      rcases hadj with ⟨rfl, hrim⟩ | ⟨hnext, hrim⟩
      · have hm_ne : m ≠ k - 1 := by
          intro heq
          subst heq
          change rim (ringShift i (k - 1)) = true at hrim
          change rim (ringShift i (k - 1)) = false at hlast
          rw [hlast] at hrim
          exact Bool.noConfusion hrim
        refine ⟨m + 1, by omega, ?_⟩
        rw [ringShift_succ]
      · have hm0 : m ≠ 0 := by
          intro heq
          subst heq
          rw [ringShift_zero] at hnext
          have hj : j = cyclicPrev i.pos i := by
            have := congrArg (cyclicPrev j.pos) hnext
            simpa [cyclicPrev_cyclicNext (by omega : 1 ≤ r)] using this.symm
          rw [hj, hprev] at hrim
          exact Bool.noConfusion hrim
        refine ⟨m - 1, by omega, ?_⟩
        have hstep : ringShift i m = cyclicNext j.pos (ringShift i (m - 1)) := by
          rw [← ringShift_succ, show m - 1 + 1 = m by omega]
        rw [hstep] at hnext
        exact congrArg some (cyclicNext_inj (by omega) hnext).symm
  · rintro ⟨m, hm, rfl⟩
    refine reachable_ringShift_of_rim_open (by omega) i m fun n hn ↦ hmid n (by omega)

private lemma shortRun_ne_none {r : ℕ} (hr : 3 ≤ r) {rim noSpoke : Fin r → Bool}
    {i : Fin r} {k : ℕ} (hk1 : 1 ≤ k) (hshort : shortRun rim noSpoke i k) :
    (wheelPercolationGraph r rim noSpoke).connectedComponentMk (some i) ≠
      (wheelPercolationGraph r rim noSpoke).connectedComponentMk none := by
  intro heq
  obtain ⟨_, _, hm⟩ :=
    (shortRun_reachable_iff hr hk1 hshort none).mp (SimpleGraph.ConnectedComponent.exact heq)
  cases hm

private lemma shortRun_not_all_reachable {r : ℕ} (hr : 3 ≤ r) {rim noSpoke : Fin r → Bool}
    {i : Fin r} {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ r - 1) (hshort : shortRun rim noSpoke i k) :
    ¬ (wheelPercolationGraph r rim noSpoke).Reachable (some i) (some (cyclicPrev i.pos i)) := by
  intro hreach
  obtain ⟨m, hm, hm_eq⟩ :=
    (shortRun_reachable_iff hr hk1 hshort (some (cyclicPrev i.pos i))).mp hreach
  exact ringShift_ne_cyclicPrev i (by omega) (Option.some.inj hm_eq).symm

private lemma find_run_start_backwards {r : ℕ} (hr : 1 ≤ r) {rim : Fin r → Bool}
    (hex : ∃ b : Fin r, rim b = false) (x : Fin r) :
    ∃ (i : Fin r) (d : ℕ), d < r ∧
      rim (cyclicPrev i.pos i) = false ∧
      ringShift i d = x ∧
      (∀ m < d, rim (ringShift i m) = true) := by
  have hex_d : ∃ d : ℕ, d < r ∧ rim (cyclicPrev x.pos (ringShift x (r - d))) = false := by
    obtain ⟨b, hb⟩ := hex
    obtain ⟨u, hu, rfl⟩ := exists_ringShift_eq x b
    refine ⟨r - 1 - u, by omega, ?_⟩
    have hprev : cyclicPrev x.pos (ringShift x (r - (r - 1 - u))) = ringShift x u := by
      rw [← ringShift_pred_one, ringShift_add]
      ext
      simp only [ringShift]
      have hsum : x.1 + (r - (r - 1 - u) + (r - 1)) = (x.1 + u) + r := by omega
      rw [hsum, Nat.add_mod_right]
    rw [hprev]
    exact hb
  let d₀ : ℕ := Nat.find hex_d
  have hd₀_spec : d₀ < r ∧ rim (cyclicPrev x.pos (ringShift x (r - d₀))) = false :=
    Nat.find_spec hex_d
  refine ⟨ringShift x (r - d₀), d₀, hd₀_spec.1, hd₀_spec.2, ?_, ?_⟩
  · rw [ringShift_add, show r - d₀ + d₀ = r by omega]
    ext
    simp [ringShift, Nat.add_mod_right, Nat.mod_eq_of_lt x.2]
  · intro m hm
    let d' : ℕ := d₀ - 1 - m
    have hnot : ¬ (d' < r ∧ rim (cyclicPrev x.pos (ringShift x (r - d'))) = false) :=
      Nat.find_min hex_d (by omega : d' < d₀)
    have hshift : ringShift (ringShift x (r - d₀)) m =
        cyclicPrev x.pos (ringShift x (r - d')) := by
      rw [ringShift_add, ← ringShift_pred_one, ringShift_add]
      ext
      simp only [ringShift]
      have hsum : x.1 + (r - d' + (r - 1)) = (x.1 + (r - d₀ + m)) + r := by omega
      rw [hsum, Nat.add_mod_right]
    rw [hshift]
    cases hval : rim (cyclicPrev x.pos (ringShift x (r - d')))
    · exact absurd ⟨by omega, hval⟩ hnot
    · rfl

private lemma all_ring_reachable_of_rim_open {r : ℕ} (hr : 2 ≤ r)
    {rim noSpoke : Fin r → Bool} (hrim : ∀ b : Fin r, rim b = true) (i j : Fin r) :
    (wheelPercolationGraph r rim noSpoke).Reachable (some i) (some j) := by
  obtain ⟨m, _, rfl⟩ := exists_ringShift_eq i j
  exact reachable_ringShift_of_rim_open hr i m fun n _ ↦ hrim _

private lemma longRun_all_ring_reachable {r : ℕ} (hr : 2 ≤ r) {rim noSpoke : Fin r → Bool}
    {i : Fin r} (hlong : longRun rim noSpoke i) (j : Fin r) :
    (wheelPercolationGraph r rim noSpoke).Reachable (some i) (some j) := by
  rw [longRun_iff] at hlong
  obtain ⟨m, hm, rfl⟩ := exists_ringShift_eq i j
  exact reachable_ringShift_of_rim_open hr i m fun n hn ↦ hlong.2.1 ⟨n, by omega⟩

private noncomputable def wheelRunToComponent {r : ℕ} (hr : 3 ≤ r) (rim noSpoke : Fin r → Bool)
    (t : { _u : Unit // fullCycle rim noSpoke } ⊕
      ({ i : Fin r // longRun rim noSpoke i } ⊕
        { p : Fin r × Finset.Icc 1 (r - 1) // shortRun rim noSpoke p.1 p.2.1 })) :
    { C : (wheelPercolationGraph r rim noSpoke).ConnectedComponent //
      C ≠ (wheelPercolationGraph r rim noSpoke).connectedComponentMk none } :=
  let G := wheelPercolationGraph r rim noSpoke
  match t with
  | Sum.inl ⟨(), h⟩ =>
    ⟨G.connectedComponentMk (some ⟨0, by omega⟩),
      not_reachable_none_of_all_noSpoke ((fullCycle_iff _ _).mp h).2 ⟨0, by omega⟩⟩
  | Sum.inr (Sum.inl ⟨i, h⟩) =>
    ⟨G.connectedComponentMk (some i),
      not_reachable_none_of_all_noSpoke ((longRun_iff _ _ _).mp h).2.2 i⟩
  | Sum.inr (Sum.inr ⟨⟨i, ⟨k, hk⟩⟩, h⟩) =>
    ⟨G.connectedComponentMk (some i),
      shortRun_ne_none hr (Finset.mem_Icc.mp hk).1 h⟩

private lemma wheelRunToComponent_injective {r : ℕ} (hr : 3 ≤ r) (rim noSpoke : Fin r → Bool) :
    Function.Injective (wheelRunToComponent hr rim noSpoke) := by
  rintro (⟨⟨⟩, hfull₁⟩ | ⟨⟨i₁, hlong₁⟩ | ⟨⟨i₁, ⟨k₁, hk₁⟩⟩, hshort₁⟩⟩)
    (⟨⟨⟩, hfull₂⟩ | ⟨⟨i₂, hlong₂⟩ | ⟨⟨i₂, ⟨k₂, hk₂⟩⟩, hshort₂⟩⟩) heq
  · rfl
  · rw [fullCycle_iff] at hfull₁; rw [longRun_iff] at hlong₂
    have h1 := hfull₁.1 (cyclicPrev i₂.pos i₂)
    rw [hlong₂.1] at h1
    exact Bool.noConfusion h1
  · rw [fullCycle_iff] at hfull₁
    have hk₂' := Finset.mem_Icc.mp hk₂
    have hcomp := SimpleGraph.ConnectedComponent.exact (congrArg Subtype.val heq)
    exact absurd (hcomp.symm.trans (all_ring_reachable_of_rim_open (by omega) hfull₁.1 _ _))
      (shortRun_not_all_reachable hr hk₂'.1 hk₂'.2 hshort₂)
  · rw [fullCycle_iff] at hfull₂; rw [longRun_iff] at hlong₁
    have h1 := hfull₂.1 (cyclicPrev i₁.pos i₁)
    rw [hlong₁.1] at h1
    exact Bool.noConfusion h1
  · refine congrArg Sum.inr (congrArg Sum.inl (Subtype.ext ?_))
    rw [longRun_iff] at hlong₁ hlong₂
    by_contra hne
    have hprev_ne : cyclicPrev i₁.pos i₁ ≠ cyclicPrev i₂.pos i₂ :=
      fun h ↦ hne (cyclicPrev_inj (by omega) h)
    obtain ⟨m, hm, hm_eq⟩ := exists_ringShift_eq i₁ (cyclicPrev i₂.pos i₂)
    have hm_ne : m ≠ r - 1 := fun h ↦ by
      subst h; rw [ringShift_pred_one] at hm_eq; exact hprev_ne hm_eq
    have htrue := hlong₁.2.1 ⟨m, by omega⟩
    change rim (ringShift i₁ m) = true at htrue
    rw [hm_eq, hlong₂.1] at htrue
    exact Bool.noConfusion htrue
  · have hk₂' := Finset.mem_Icc.mp hk₂
    have hcomp := SimpleGraph.ConnectedComponent.exact (congrArg Subtype.val heq)
    exact absurd (hcomp.symm.trans (longRun_all_ring_reachable (by omega) hlong₁ _))
      (shortRun_not_all_reachable hr hk₂'.1 hk₂'.2 hshort₂)
  · rw [fullCycle_iff] at hfull₂
    have hk₁' := Finset.mem_Icc.mp hk₁
    have hcomp := SimpleGraph.ConnectedComponent.exact (congrArg Subtype.val heq)
    exact absurd (hcomp.trans (all_ring_reachable_of_rim_open (by omega) hfull₂.1 _ _))
      (shortRun_not_all_reachable hr hk₁'.1 hk₁'.2 hshort₁)
  · have hk₁' := Finset.mem_Icc.mp hk₁
    have hcomp := SimpleGraph.ConnectedComponent.exact (congrArg Subtype.val heq)
    exact absurd (hcomp.trans (longRun_all_ring_reachable (by omega) hlong₂ _))
      (shortRun_not_all_reachable hr hk₁'.1 hk₁'.2 hshort₁)
  · dsimp only at hshort₁ hshort₂
    have hk₁' := Finset.mem_Icc.mp hk₁
    have hk₂' := Finset.mem_Icc.mp hk₂
    have hcomp := SimpleGraph.ConnectedComponent.exact (congrArg Subtype.val heq)
    obtain ⟨m, hm, hm_eq⟩ :=
      (shortRun_reachable_iff hr hk₁'.1 hshort₁ (some i₂)).mp hcomp
    have hi₂_eq : i₂ = ringShift i₁ m := Option.some.inj hm_eq
    rw [shortRun_iff] at hshort₁ hshort₂
    have hm0 : m = 0 := by
      by_contra hm_nz
      have htrue := hshort₁.2.1 (m - 1) (by omega)
      change rim (ringShift i₁ (m - 1)) = true at htrue
      rw [← cyclicPrev_ringShift_succ (by omega : 1 ≤ r) i₁ (m - 1),
        show m - 1 + 1 = m by omega, ← hi₂_eq, hshort₂.1] at htrue
      exact Bool.noConfusion htrue
    have hi_eq : i₁ = i₂ := by rw [hi₂_eq, hm0, ringShift_zero]
    subst hi_eq
    have hk_eq : k₁ = k₂ := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · have htrue := hshort₂.2.1 (k₁ - 1) (by omega)
        change rim (ringShift i₁ (k₁ - 1)) = true at htrue
        rw [show rim (ringShift i₁ (k₁ - 1)) = false from hshort₁.2.2.1] at htrue
        exact Bool.noConfusion htrue
      · have htrue := hshort₁.2.1 (k₂ - 1) (by omega)
        change rim (ringShift i₁ (k₂ - 1)) = true at htrue
        rw [show rim (ringShift i₁ (k₂ - 1)) = false from hshort₂.2.2.1] at htrue
        exact Bool.noConfusion htrue
    subst hk_eq
    rfl

private lemma noSpoke_eq_true_of_reach {r : ℕ} {rim noSpoke : Fin r → Bool}
    {C : (wheelPercolationGraph r rim noSpoke).ConnectedComponent}
    (hC : C ≠ (wheelPercolationGraph r rim noSpoke).connectedComponentMk none)
    {x j : Fin r}
    (hcomp : (wheelPercolationGraph r rim noSpoke).connectedComponentMk (some x) = C)
    (hreach : (wheelPercolationGraph r rim noSpoke).Reachable (some x) (some j)) :
    noSpoke j = true := by
  by_contra hj
  have hadj : (wheelPercolationGraph r rim noSpoke).Adj none (some j) :=
    (wheelPercolationGraph_adj_none_some _ _ _ _).mpr (Bool.eq_false_iff.mpr hj)
  exact hC (hcomp.symm.trans ((SimpleGraph.ConnectedComponent.sound hreach).trans
    (SimpleGraph.ConnectedComponent.sound hadj.reachable.symm)))

private lemma wheelRunToComponent_surjective {r : ℕ} (hr : 3 ≤ r) (rim noSpoke : Fin r → Bool) :
    Function.Surjective (wheelRunToComponent hr rim noSpoke) := by
  rintro ⟨C, hC⟩
  obtain ⟨v, hv⟩ := Quot.exists_rep C
  rcases v with _ | x
  · exact absurd hv.symm hC
  · by_cases hrim : ∀ b : Fin r, rim b = true
    · have hspoke : ∀ j, noSpoke j = true := fun j ↦
        noSpoke_eq_true_of_reach hC hv
          (all_ring_reachable_of_rim_open (by omega) hrim x j)
      refine ⟨Sum.inl ⟨(), (fullCycle_iff _ _).mpr ⟨hrim, hspoke⟩⟩, Subtype.ext ?_⟩
      change (wheelPercolationGraph r rim noSpoke).connectedComponentMk (some ⟨0, by omega⟩) = C
      exact (SimpleGraph.ConnectedComponent.sound
        (all_ring_reachable_of_rim_open (by omega) hrim _ x)).trans hv
    · push Not at hrim
      obtain ⟨b, hb⟩ := hrim
      obtain ⟨i, d₀, _, hprev, hshift_x, hmid⟩ :=
        find_run_start_backwards (by omega) ⟨b, Bool.eq_false_iff.mpr hb⟩ x
      have hreach_ix : (wheelPercolationGraph r rim noSpoke).Reachable (some i) (some x) := by
        rw [← hshift_x]
        exact reachable_ringShift_of_rim_open (by omega) i d₀ hmid
      have hcomp_i : (wheelPercolationGraph r rim noSpoke).connectedComponentMk (some i) = C :=
        (SimpleGraph.ConnectedComponent.sound hreach_ix).trans hv
      by_cases hlong : ∀ m : Fin (r - 1), rim ⟨(i.1 + m.1) % r, Nat.mod_lt _ i.pos⟩ = true
      · have hspoke : ∀ j, noSpoke j = true := fun j ↦ by
          obtain ⟨m, hm, rfl⟩ := exists_ringShift_eq i j
          exact noSpoke_eq_true_of_reach hC hcomp_i
            (reachable_ringShift_of_rim_open (by omega) i m fun n hn ↦ hlong ⟨n, by omega⟩)
        refine ⟨Sum.inr (Sum.inl ⟨i, (longRun_iff _ _ _).mpr ⟨hprev, hlong, hspoke⟩⟩),
          Subtype.ext hcomp_i⟩
      · push Not at hlong
        have hex_m : ∃ m : ℕ, m < r - 1 ∧ rim (ringShift i m) = false := by
          obtain ⟨m, hm⟩ := hlong
          exact ⟨m.1, m.2, Bool.eq_false_iff.mpr hm⟩
        let m₀ : ℕ := Nat.find hex_m
        have hm₀_spec := Nat.find_spec hex_m
        let k : ℕ := m₀ + 1
        have hk_mem : k ∈ Finset.Icc 1 (r - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hrim_mid : ∀ m < k - 1, rim (ringShift i m) = true := by
          intro m hm
          have hnot := Nat.find_min hex_m (by omega : m < m₀)
          cases hval : rim (ringShift i m)
          · exact absurd ⟨by omega, hval⟩ hnot
          · rfl
        have hrim_last : rim (ringShift i (k - 1)) = false := by simpa [k] using hm₀_spec.2
        have hspoke_run : ∀ m < k, noSpoke (ringShift i m) = true := fun m hm ↦
          noSpoke_eq_true_of_reach hC hcomp_i
            (reachable_ringShift_of_rim_open (by omega) i m fun n hn ↦ hrim_mid n (by omega))
        refine ⟨Sum.inr (Sum.inr ⟨⟨i, ⟨k, hk_mem⟩⟩,
          (shortRun_iff _ _ _ _).mpr ⟨hprev, hrim_mid, hrim_last, hspoke_run⟩⟩),
          Subtype.ext hcomp_i⟩

/-- Explicit bijection between connected components not containing `none` and the disjoint
union of full-cycle, long-run, and short-run configurations for $r \ge 3$. -/
noncomputable def wheelComponentRunEquiv {r : ℕ} (hr : 3 ≤ r) (rim noSpoke : Fin r → Bool) :
    { C : (wheelPercolationGraph r rim noSpoke).ConnectedComponent //
        C ≠ (wheelPercolationGraph r rim noSpoke).connectedComponentMk none } ≃
      { _u : Unit // fullCycle rim noSpoke } ⊕
        ({ i : Fin r // longRun rim noSpoke i } ⊕
          { p : Fin r × Finset.Icc 1 (r - 1) // shortRun rim noSpoke p.1 p.2.1 }) :=
  (Equiv.ofBijective (wheelRunToComponent hr rim noSpoke)
    ⟨wheelRunToComponent_injective hr rim noSpoke,
      wheelRunToComponent_surjective hr rim noSpoke⟩).symm

/-- Exact deterministic decomposition of `wheelNewComponentCount` as a sum of run indicators for
$r \ge 3$. -/
theorem wheelNewComponentCount_eq_run_sum {r : ℕ} (hr : 3 ≤ r) (rim noSpoke : Fin r → Bool) :
    wheelNewComponentCount r rim noSpoke =
      (∑ i : Fin r, ∑ k ∈ Finset.Icc 1 (r - 1),
        if shortRun rim noSpoke i k then 1 else 0) +
      (∑ i : Fin r, if longRun rim noSpoke i then 1 else 0) +
      (if fullCycle rim noSpoke then 1 else 0) := by
  let e := wheelComponentRunEquiv hr rim noSpoke
  have h1 : Nat.card { _u : Unit // fullCycle rim noSpoke } =
      if fullCycle rim noSpoke then 1 else 0 := by
    by_cases h : fullCycle rim noSpoke
    · have e1 : { _u : Unit // fullCycle rim noSpoke } ≃ Unit :=
        ⟨fun _ ↦ (), fun _ ↦ ⟨(), h⟩, fun ⟨⟨⟩, _⟩ ↦ rfl, fun ⟨⟩ ↦ rfl⟩
      rw [Nat.card_congr e1, Nat.card_unique]
      simp [h]
    · have : IsEmpty { _u : Unit // fullCycle rim noSpoke } := ⟨fun ⟨_, hu⟩ ↦ h hu⟩
      rw [Nat.card_of_isEmpty]
      simp [h]
  have h2 : Nat.card { i : Fin r // longRun rim noSpoke i } =
      ∑ i : Fin r, if longRun rim noSpoke i then 1 else 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  have h3 : Nat.card { p : Fin r × Finset.Icc 1 (r - 1) // shortRun rim noSpoke p.1 p.2.1 } =
      ∑ i : Fin r, ∑ k ∈ Finset.Icc 1 (r - 1), if shortRun rim noSpoke i k then 1 else 0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Finset.sum_coe_sort (Finset.Icc 1 (r - 1)) fun k ↦
      if shortRun rim noSpoke i k then 1 else 0
  rw [wheelNewComponentCount_eq_card_ne, Nat.card_congr e, Nat.card_sum, Nat.card_sum, h1, h2, h3]
  omega

/-! ### 4. Bernoulli Marginal Expectations and Infinite-Ring Limit -/

private lemma sum_bernoulli_cylinder (r : ℕ) (q : ℝ) (A : Finset (Fin r)) (f : Fin r → Bool) :
    ∑ u : Fin r → Bool,
        (∏ i : Fin r, if u i then q else 1 - q) * (if ∀ a ∈ A, u a = f a then (1 : ℝ) else 0) =
      ∏ a ∈ A, if f a then q else 1 - q := by
  classical
  have hind : ∀ u : Fin r → Bool,
      (if ∀ a ∈ A, u a = f a then (1 : ℝ) else 0) =
        ∏ i : Fin r, if i ∈ A then (if u i = f i then (1 : ℝ) else 0) else 1 := by
    intro u
    split_ifs with h
    · refine (Finset.prod_eq_one fun i _ ↦ ?_).symm
      split_ifs with hi heq
      · rfl
      · exact absurd (h i hi) heq
      · rfl
    · push Not at h
      obtain ⟨a, haA, hne⟩ := h
      refine (Finset.prod_eq_zero (Finset.mem_univ a) ?_).symm
      simp [haA, hne]
  have hfactor : ∀ u : Fin r → Bool,
      (∏ i : Fin r, if u i then q else 1 - q) * (if ∀ a ∈ A, u a = f a then (1 : ℝ) else 0) =
        ∏ i : Fin r,
          if i ∈ A then (if u i = f i then (if u i then q else 1 - q) else 0)
          else (if u i then q else 1 - q) := by
    intro u
    rw [hind u, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ A <;> by_cases heq : u i = f i <;> simp [hi, heq]
  simp_rw [hfactor]
  rw [← Fintype.prod_sum (fun i (b : Bool) ↦
    if i ∈ A then (if b = f i then (if b then q else 1 - q) else 0)
    else (if b then q else 1 - q))]
  have hsum_i : ∀ i : Fin r,
      (∑ b : Bool,
        if i ∈ A then (if b = f i then (if b then q else 1 - q) else 0)
        else (if b then q else 1 - q)) =
        if i ∈ A then (if f i then q else 1 - q) else 1 := by
    intro i
    rw [Fintype.sum_bool]
    by_cases hi : i ∈ A
    · cases f i <;> simp [hi]
    · simp [hi]
  simp_rw [hsum_i]
  rw [Finset.prod_ite_mem, Finset.univ_inter]

private lemma indicator_congr_iff {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1 : ℝ) else 0) = if Q then 1 else 0 := by
  by_cases hp : P
  · simp [hp, h.mp hp]
  · have hq : ¬ Q := fun hq ↦ hp (h.mpr hq)
    simp [hp, hq]

private lemma sum_wheelOutcomeProb_cylinder (r : ℕ) (p s : ℝ) (A B : Finset (Fin r))
    (f g : Fin r → Bool) :
    ∑ ω : (Fin r → Bool) × (Fin r → Bool),
        wheelOutcomeProb r p s ω *
          (if (∀ a ∈ A, ω.1 a = f a) ∧ (∀ b ∈ B, ω.2 b = g b) then (1 : ℝ) else 0) =
      (∏ a ∈ A, if f a then p else 1 - p) * (∏ b ∈ B, if g b then s else 1 - s) := by
  classical
  let P : (Fin r → Bool) → ℝ := fun u ↦
    (∏ i, if u i then p else 1 - p) * (if ∀ a ∈ A, u a = f a then 1 else 0)
  let Q : (Fin r → Bool) → ℝ := fun v ↦
    (∏ i, if v i then s else 1 - s) * (if ∀ b ∈ B, v b = g b then 1 else 0)
  have hind : ∀ ω : (Fin r → Bool) × (Fin r → Bool),
      wheelOutcomeProb r p s ω *
          (if (∀ a ∈ A, ω.1 a = f a) ∧ (∀ b ∈ B, ω.2 b = g b) then (1 : ℝ) else 0) =
        P ω.1 * Q ω.2 := by
    intro ω
    dsimp only [P, Q]
    rw [wheelOutcomeProb_apply]
    by_cases hA : ∀ a ∈ A, ω.1 a = f a <;> by_cases hB : ∀ b ∈ B, ω.2 b = g b
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hA, hB⟩)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hA)),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h hB))]
      ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hB h.2)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hB h))]
      ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hA h.1)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hA h))]
      ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hA h.1)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hA h)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hB h))]
      ring
  simp_rw [hind]
  rw [Fintype.sum_prod_type]
  have hmul : ∀ u, (∑ v : Fin r → Bool, P u * Q v) = P u * ∑ v : Fin r → Bool, Q v :=
    fun _ ↦ (Finset.mul_sum Finset.univ _ _).symm
  simp_rw [hmul, ← Finset.sum_mul]
  dsimp only [P, Q]
  rw [sum_bernoulli_cylinder r p A f, sum_bernoulli_cylinder r s B g]

private lemma sum_wheelOutcomeProb_fullCycle (r : ℕ) (p s : ℝ) :
    ∑ ω : (Fin r → Bool) × (Fin r → Bool),
        wheelOutcomeProb r p s ω * (if fullCycle ω.1 ω.2 then (1 : ℝ) else 0) =
      p ^ r * s ^ r := by
  classical
  have hiff : ∀ ω : (Fin r → Bool) × (Fin r → Bool),
      fullCycle ω.1 ω.2 ↔
        (∀ a ∈ (Finset.univ : Finset (Fin r)), ω.1 a = true) ∧
        (∀ b ∈ (Finset.univ : Finset (Fin r)), ω.2 b = true) := fun ω ↦ by
    simp [fullCycle_iff]
  simp_rw [fun ω ↦ indicator_congr_iff (hiff ω)]
  rw [sum_wheelOutcomeProb_cylinder]
  simp

private lemma sum_wheelOutcomeProb_longRun {r : ℕ} (hr : 3 ≤ r) (p s : ℝ) (i : Fin r) :
    ∑ ω : (Fin r → Bool) × (Fin r → Bool),
        wheelOutcomeProb r p s ω * (if longRun ω.1 ω.2 i then (1 : ℝ) else 0) =
      (1 - p) * p ^ (r - 1) * s ^ r := by
  classical
  let f : Fin r → Bool := fun x ↦ if x = cyclicPrev i.pos i then false else true
  have hiff : ∀ ω : (Fin r → Bool) × (Fin r → Bool),
      longRun ω.1 ω.2 i ↔
        (∀ a ∈ (Finset.univ : Finset (Fin r)), ω.1 a = f a) ∧
        (∀ b ∈ (Finset.univ : Finset (Fin r)), ω.2 b = true) := by
    intro ω
    rw [longRun_iff]
    constructor
    · rintro ⟨hprev, hmid, hspoke⟩
      refine ⟨fun a _ ↦ ?_, fun b _ ↦ hspoke b⟩
      dsimp only [f]
      split_ifs with ha
      · subst ha; exact hprev
      · obtain ⟨m, hm, rfl⟩ := exists_ringShift_eq i a
        have hm_ne : m ≠ r - 1 := fun h ↦ by
          subst h; rw [ringShift_pred_one] at ha; exact ha rfl
        exact hmid ⟨m, by omega⟩
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_, fun j ↦ h2 j (Finset.mem_univ j)⟩
      · have hprev := h1 (cyclicPrev i.pos i) (Finset.mem_univ _)
        simpa [f] using hprev
      · intro m
        have hm := h1 (ringShift i m.1) (Finset.mem_univ _)
        have hf : f (ringShift i m.1) = true := by simp [f, ringShift_ne_cyclicPrev i m.2]
        rw [hf] at hm
        exact hm
  simp_rw [fun ω ↦ indicator_congr_iff (hiff ω)]
  rw [sum_wheelOutcomeProb_cylinder]
  have hprod1 : (∏ a : Fin r, if f a then p else 1 - p) = (1 - p) * p ^ (r - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun a ↦ if f a then p else 1 - p)
      (Finset.mem_univ (cyclicPrev i.pos i))]
    have hhead : (if f (cyclicPrev i.pos i) then p else 1 - p) = 1 - p := by simp [f]
    have hconst : ∀ a ∈ Finset.univ.erase (cyclicPrev i.pos i),
        (if f a then p else 1 - p) = p := fun a ha ↦ by simp [f, (Finset.mem_erase.mp ha).1]
    rw [hhead, Finset.prod_congr rfl hconst, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hprod2 : (∏ _b : Fin r, if true then s else 1 - s) = s ^ r := by simp
  rw [hprod1, hprod2]

private lemma card_image_ringShift {r : ℕ} (i : Fin r) {m : ℕ} (hm : m ≤ r) :
    ((Finset.range m).image (ringShift i)).card = m := by
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro m₁ hm₁ m₂ hm₂ h
  rw [Finset.coe_range, Set.mem_Iio] at hm₁ hm₂
  exact ringShift_inj i (by omega) (by omega) h

private lemma sum_wheelOutcomeProb_shortRun {r : ℕ} (hr : 3 ≤ r) (p s : ℝ) (i : Fin r)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 (r - 1)) :
    ∑ ω : (Fin r → Bool) × (Fin r → Bool),
        wheelOutcomeProb r p s ω * (if shortRun ω.1 ω.2 i k then (1 : ℝ) else 0) =
      (1 - p) ^ 2 * p ^ (k - 1) * s ^ k := by
  classical
  have hk' := Finset.mem_Icc.mp hk
  let S : Finset (Fin r) := (Finset.range (k - 1)).image (ringShift i)
  let A : Finset (Fin r) := insert (cyclicPrev i.pos i) (insert (ringShift i (k - 1)) S)
  let B : Finset (Fin r) := (Finset.range k).image (ringShift i)
  let f : Fin r → Bool := fun x ↦
    if x = cyclicPrev i.pos i ∨ x = ringShift i (k - 1) then false else true
  have hlast_not_mem : ringShift i (k - 1) ∉ S := fun hmem ↦ by
    obtain ⟨m, hm, hm_eq⟩ := Finset.mem_image.mp hmem
    rw [Finset.mem_range] at hm
    have := ringShift_inj i (by omega) (by omega) hm_eq
    omega
  have hprev_ne_last : cyclicPrev i.pos i ≠ ringShift i (k - 1) :=
    (ringShift_ne_cyclicPrev i (by omega : k - 1 < r - 1)).symm
  have hprev_not_mem_S : cyclicPrev i.pos i ∉ S := fun hmem ↦ by
    obtain ⟨m, hm, hm_eq⟩ := Finset.mem_image.mp hmem
    rw [Finset.mem_range] at hm
    exact ringShift_ne_cyclicPrev i (by omega : m < r - 1) hm_eq
  have hprev_not_mem : cyclicPrev i.pos i ∉ insert (ringShift i (k - 1)) S := by
    rw [Finset.mem_insert]
    exact fun h ↦ h.elim hprev_ne_last hprev_not_mem_S
  have hS_card : S.card = k - 1 := card_image_ringShift i (by omega)
  have hB_card : B.card = k := card_image_ringShift i (by omega)
  have hf_mid : ∀ m < k - 1, f (ringShift i m) = true := fun m hm ↦ by
    have hne1 := ringShift_ne_cyclicPrev i (by omega : m < r - 1)
    have hne2 : ringShift i m ≠ ringShift i (k - 1) := fun h ↦ by
      have := ringShift_inj i (by omega) (by omega) h; omega
    simp [f, hne1, hne2]
  have hiff : ∀ ω : (Fin r → Bool) × (Fin r → Bool),
      shortRun ω.1 ω.2 i k ↔
        (∀ a ∈ A, ω.1 a = f a) ∧ (∀ b ∈ B, ω.2 b = true) := by
    intro ω
    rw [shortRun_iff]
    constructor
    · rintro ⟨hprev, hmid, hlast, hspoke⟩
      refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
      · simp only [A, Finset.mem_insert] at ha
        rcases ha with rfl | rfl | haS
        · simpa [f] using hprev
        · have hf : f (ringShift i (k - 1)) = false := by simp [f]
          rw [hf]
          exact hlast
        · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp haS
          rw [Finset.mem_range] at hm
          rw [hf_mid m hm]
          exact hmid m hm
      · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hb
        rw [Finset.mem_range] at hm
        exact hspoke m hm
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [f] using h1 (cyclicPrev i.pos i) (Finset.mem_insert_self _ _)
      · intro m hm
        have hmA : ringShift i m ∈ A := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, rfl⟩))
        have hm1 := h1 (ringShift i m) hmA
        rw [hf_mid m hm] at hm1
        exact hm1
      · have hl :=
          h1 (ringShift i (k - 1)) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        have hf : f (ringShift i (k - 1)) = false := by simp [f]
        rw [hf] at hl
        exact hl
      · intro m hm
        exact h2 (ringShift i m) (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, rfl⟩)
  simp_rw [fun ω ↦ indicator_congr_iff (hiff ω)]
  rw [sum_wheelOutcomeProb_cylinder]
  have hprod1 : (∏ a ∈ A, if f a then p else 1 - p) = (1 - p) ^ 2 * p ^ (k - 1) := by
    rw [show A = insert (cyclicPrev i.pos i) (insert (ringShift i (k - 1)) S) from rfl,
      Finset.prod_insert hprev_not_mem, Finset.prod_insert hlast_not_mem]
    have hhead1 : (if f (cyclicPrev i.pos i) then p else 1 - p) = 1 - p := by simp [f]
    have hhead2 : (if f (ringShift i (k - 1)) then p else 1 - p) = 1 - p := by simp [f]
    have hconst : ∀ a ∈ S, (if f a then p else 1 - p) = p := fun a ha ↦ by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp ha
      rw [Finset.mem_range] at hm
      simp [hf_mid m hm]
    rw [hhead1, hhead2, Finset.prod_congr rfl hconst, Finset.prod_const, hS_card]
    ring
  have hprod2 : (∏ _b ∈ B, if true then s else 1 - s) = s ^ k := by simp [hB_card]
  rw [hprod1, hprod2]

/-- Exact finite-ring expectation identity: for $r \ge 3$ and all
$p, s \in \mathbb{R}$, the expectation of `wheelNewComponentCount` under the product Bernoulli
measure `wheelOutcomeProb` equals `expectedWheelComponents r p s`. -/
theorem expected_wheelNewComponentCount {r : ℕ} (hr : 3 ≤ r) (p s : ℝ) :
    ∑ ω : (Fin r → Bool) × (Fin r → Bool),
        wheelOutcomeProb r p s ω * (wheelNewComponentCount r ω.1 ω.2 : ℝ) =
      expectedWheelComponents r p s := by
  have hexpand : ∀ ω : (Fin r → Bool) × (Fin r → Bool),
      wheelOutcomeProb r p s ω * (wheelNewComponentCount r ω.1 ω.2 : ℝ) =
        (∑ i : Fin r, ∑ k ∈ Finset.Icc 1 (r - 1),
          wheelOutcomeProb r p s ω * (if shortRun ω.1 ω.2 i k then (1 : ℝ) else 0)) +
        (∑ i : Fin r,
          wheelOutcomeProb r p s ω * (if longRun ω.1 ω.2 i then (1 : ℝ) else 0)) +
        wheelOutcomeProb r p s ω * (if fullCycle ω.1 ω.2 then (1 : ℝ) else 0) := by
    intro ω
    rw [wheelNewComponentCount_eq_run_sum hr]
    push_cast
    simp_rw [mul_add, Finset.mul_sum]
  simp_rw [hexpand, Finset.sum_add_distrib]
  have hshort :
      (∑ ω : (Fin r → Bool) × (Fin r → Bool), ∑ i : Fin r, ∑ k ∈ Finset.Icc 1 (r - 1),
        wheelOutcomeProb r p s ω * (if shortRun ω.1 ω.2 i k then (1 : ℝ) else 0)) =
        (r : ℝ) * ∑ k ∈ Finset.Icc 1 (r - 1), (1 - p) ^ 2 * p ^ (k - 1) * s ^ k := by
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin r,
        (∑ ω : (Fin r → Bool) × (Fin r → Bool), ∑ k ∈ Finset.Icc 1 (r - 1),
          wheelOutcomeProb r p s ω * (if shortRun ω.1 ω.2 i k then (1 : ℝ) else 0)) =
          ∑ k ∈ Finset.Icc 1 (r - 1), (1 - p) ^ 2 * p ^ (k - 1) * s ^ k := fun i ↦ by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k hk ↦ sum_wheelOutcomeProb_shortRun hr p s i hk
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hlong :
      (∑ ω : (Fin r → Bool) × (Fin r → Bool), ∑ i : Fin r,
        wheelOutcomeProb r p s ω * (if longRun ω.1 ω.2 i then (1 : ℝ) else 0)) =
        (r : ℝ) * (1 - p) * p ^ (r - 1) * s ^ r := by
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin r,
        (∑ ω : (Fin r → Bool) × (Fin r → Bool),
          wheelOutcomeProb r p s ω * (if longRun ω.1 ω.2 i then (1 : ℝ) else 0)) =
          (1 - p) * p ^ (r - 1) * s ^ r :=
      fun i ↦ sum_wheelOutcomeProb_longRun hr p s i
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hshort, hlong, sum_wheelOutcomeProb_fullCycle, expectedWheelComponents_apply]

/-- Infinite-ring per-vertex convergence of the finite wheel percolation model: for $p \in [0,
1)$ and $\alpha \in [0, 1]$, with
$s = (1 - p)(1 - \alpha p)$, the expected number of new components per ring vertex converges to
`wheelIntegrand α p` as $r \to \infty$. -/
theorem tendsto_expected_wheelNewComponentCount_div {p α : ℝ}
    (hp : p ∈ Set.Ico (0 : ℝ) 1) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto
      (fun r : ℕ ↦
        (∑ ω : (Fin r → Bool) × (Fin r → Bool),
          wheelOutcomeProb r p ((1 - p) * (1 - α * p)) ω *
            (wheelNewComponentCount r ω.1 ω.2 : ℝ)) / (r : ℝ))
      atTop (𝓝 (wheelIntegrand α p)) := by
  refine Filter.Tendsto.congr' ?_
    (tendsto_expectedWheelComponents_div hp.1 hp.2 hα.1 hα.2)
  filter_upwards [eventually_ge_atTop 3] with r hr
  rw [expected_wheelNewComponentCount hr]

/-! ### 5. Two-Type Wheel Percolation Model -/

/-- Local finite type instance for `RingVertexType`. -/
local instance instFintypeRingVertexType : Fintype RingVertexType where
  elems := {.eType, .vType}
  complete x := by cases x <;> simp

/-- Spoke-absence indicator for a ring with vertex types `vtype` and independent inward spoke
absence draws `spokes : Fin r → Bool × Bool` (`\label{sec:bulk}`, lines 178–184): an `.eType`
vertex has one inward spoke (absent iff `spokes i |>.1 = true`), while a `.vType` vertex has
two independent inward spokes (absent iff both `spokes i |>.1 = true` and
`spokes i |>.2 = true`). -/
@[expose]
def twoTypeWheelSpokeAbsent {r : ℕ} (vtype : Fin r → RingVertexType)
    (spokes : Fin r → Bool × Bool) (i : Fin r) : Bool :=
  match vtype i with
  | .eType => (spokes i).1
  | .vType => (spokes i).1 && (spokes i).2

@[simp]
theorem twoTypeWheelSpokeAbsent_eType {r : ℕ} (vtype : Fin r → RingVertexType)
    (spokes : Fin r → Bool × Bool) {i : Fin r} (h : vtype i = .eType) :
    twoTypeWheelSpokeAbsent vtype spokes i = (spokes i).1 := by
  simp [twoTypeWheelSpokeAbsent, h]

@[simp]
theorem twoTypeWheelSpokeAbsent_vType {r : ℕ} (vtype : Fin r → RingVertexType)
    (spokes : Fin r → Bool × Bool) {i : Fin r} (h : vtype i = .vType) :
    twoTypeWheelSpokeAbsent vtype spokes i = ((spokes i).1 && (spokes i).2) := by
  simp [twoTypeWheelSpokeAbsent, h]

/-- Product probability weight on `(vtype, rim, spokes)` in the two-type wheel percolation model
(`\label{sec:bulk}`, lines 178–184): each vertex has type `.vType` with probability $\alpha$ and
`.eType` with probability $1 - \alpha$, each rim edge is open with probability $p$, and each
inward spoke is absent with probability $1 - p$. -/
noncomputable def twoTypeWheelOutcomeProb (r : ℕ) (p α : ℝ)
    (ω : (Fin r → RingVertexType) × (Fin r → Bool) × (Fin r → Bool × Bool)) : ℝ :=
  (∏ i : Fin r, match ω.1 i with | .vType => α | .eType => 1 - α) *
    (∏ i : Fin r, if ω.2.1 i then p else 1 - p) *
    (∏ i : Fin r,
      (if (ω.2.2 i).1 then 1 - p else p) * (if (ω.2.2 i).2 then 1 - p else p))

@[simp]
theorem twoTypeWheelOutcomeProb_apply (r : ℕ) (p α : ℝ)
    (ω : (Fin r → RingVertexType) × (Fin r → Bool) × (Fin r → Bool × Bool)) :
    twoTypeWheelOutcomeProb r p α ω =
      (∏ i : Fin r, match ω.1 i with | .vType => α | .eType => 1 - α) *
        (∏ i : Fin r, if ω.2.1 i then p else 1 - p) *
        (∏ i : Fin r,
          (if (ω.2.2 i).1 then 1 - p else p) * (if (ω.2.2 i).2 then 1 - p else p)) := by
  unfold twoTypeWheelOutcomeProb; rfl

theorem twoTypeWheelOutcomeProb_nonneg {r : ℕ} {p α : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (ω : (Fin r → RingVertexType) × (Fin r → Bool) × (Fin r → Bool × Bool)) :
    0 ≤ twoTypeWheelOutcomeProb r p α ω := by
  rw [twoTypeWheelOutcomeProb_apply]
  refine mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ ↦ ?_)
    (Finset.prod_nonneg fun i _ ↦ ?_)) (Finset.prod_nonneg fun i _ ↦ ?_)
  · cases ω.1 i <;> simp <;> linarith [hα.1, hα.2]
  · split_ifs <;> linarith [hp.1, hp.2]
  · refine mul_nonneg ?_ ?_ <;> split_ifs <;> linarith [hp.1, hp.2]

theorem sum_twoTypeWheelOutcomeProb_eq_one (r : ℕ) (p α : ℝ) :
    ∑ ω : (Fin r → RingVertexType) × (Fin r → Bool) × (Fin r → Bool × Bool),
      twoTypeWheelOutcomeProb r p α ω = 1 := by
  have h1 : (∑ v : Fin r → RingVertexType,
      ∏ i : Fin r, match v i with | .vType => α | .eType => 1 - α) = 1 := by
    have hps : (∑ v : Fin r → RingVertexType,
        ∏ i : Fin r, match v i with | .vType => α | .eType => 1 - α) =
        ∏ _i : Fin r, ∑ t : RingVertexType, match t with | .vType => α | .eType => 1 - α :=
      (Fintype.prod_sum
        (fun (_ : Fin r) (t : RingVertexType) ↦ match t with | .vType => α | .eType => 1 - α)).symm
    have hc : (∑ t : RingVertexType, match t with | .vType => α | .eType => 1 - α) = 1 := by
      have hu : (Finset.univ : Finset RingVertexType) = {.vType, .eType} := by
        ext t; cases t <;> simp
      rw [hu, Finset.sum_pair (by decide)]
      ring
    rw [hps]
    simp [hc]
  have h2 : (∑ rim : Fin r → Bool, ∏ i : Fin r, if rim i then p else 1 - p) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin r) (b : Bool) ↦ if b then p else 1 - p)]
    simp
  have h3 : (∑ sp : Fin r → Bool × Bool,
      ∏ i : Fin r, (if (sp i).1 then 1 - p else p) * (if (sp i).2 then 1 - p else p)) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin r) (b : Bool × Bool) ↦
      (if b.1 then 1 - p else p) * (if b.2 then 1 - p else p))]
    have hc : (∑ b : Bool × Bool,
        (if b.1 then 1 - p else p) * (if b.2 then 1 - p else p)) = 1 := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
      ring
    simp only [hc, Finset.prod_const_one]
  simp_rw [twoTypeWheelOutcomeProb_apply, mul_assoc]
  rw [Fintype.sum_prod_type]
  have hf : ∀ v : Fin r → RingVertexType,
      (∑ x : (Fin r → Bool) × (Fin r → Bool × Bool),
        (∏ i : Fin r, match v i with | .vType => α | .eType => 1 - α) *
          ((∏ i : Fin r, if x.1 i then p else 1 - p) *
            (∏ i : Fin r,
              (if (x.2 i).1 then 1 - p else p) * (if (x.2 i).2 then 1 - p else p)))) =
      (∏ i : Fin r, match v i with | .vType => α | .eType => 1 - α) := by
    intro v
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    have hin : ∀ rim : Fin r → Bool,
        (∑ sp : Fin r → Bool × Bool,
          (∏ i : Fin r, if rim i then p else 1 - p) *
            (∏ i : Fin r,
              (if (sp i).1 then 1 - p else p) * (if (sp i).2 then 1 - p else p))) =
        (∏ i : Fin r, if rim i then p else 1 - p) := fun rim ↦ by
      rw [← Finset.mul_sum, h3, mul_one]
    simp_rw [hin]
    rw [h2, mul_one]
  refine (Finset.sum_congr rfl fun v _ ↦ hf v).trans h1

/-- Marginal probability that a vertex with type probability $\alpha$ has no open inward spoke
(`\label{sec:bulk}`, lines 178–184):
$$(1 - \alpha)(1 - p) + \alpha(1 - p)^2 = (1 - p)(1 - \alpha p).$$ -/
theorem twoType_spokeAbsent_prob (p α : ℝ) :
    (1 - α) * (1 - p) + α * (1 - p) ^ 2 = (1 - p) * (1 - α * p) := by
  ring

private lemma twoType_local_marginal (p α : ℝ) (b : Bool) :
    (∑ t : RingVertexType, ∑ sp : Bool × Bool,
      (match t with | .vType => α | .eType => 1 - α) *
        ((if sp.1 then 1 - p else p) * (if sp.2 then 1 - p else p)) *
        (if (match t with | .eType => sp.1 | .vType => sp.1 && sp.2) = b then (1 : ℝ) else 0)) =
      if b then (1 - p) * (1 - α * p) else 1 - (1 - p) * (1 - α * p) := by
  have huniv : (Finset.univ : Finset RingVertexType) = {.vType, .eType} := by
    ext t; cases t <;> simp
  rw [huniv, Finset.sum_pair (by decide)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  cases b <;> simp <;> ring

private lemma twoType_spokeAbsent_marginal {r : ℕ} (p α : ℝ) (noSpoke : Fin r → Bool) :
    (∑ v : Fin r → RingVertexType, ∑ sp : Fin r → Bool × Bool,
      (∏ i : Fin r, match v i with | .vType => α | .eType => 1 - α) *
        (∏ i : Fin r, (if (sp i).1 then 1 - p else p) * (if (sp i).2 then 1 - p else p)) *
        (if twoTypeWheelSpokeAbsent v sp = noSpoke then (1 : ℝ) else 0)) =
      ∏ i : Fin r, if noSpoke i then (1 - p) * (1 - α * p)
        else 1 - (1 - p) * (1 - α * p) := by
  classical
  have hind : ∀ (v : Fin r → RingVertexType) (sp : Fin r → Bool × Bool),
      (if twoTypeWheelSpokeAbsent v sp = noSpoke then (1 : ℝ) else 0) =
        ∏ i : Fin r,
          if (match v i with | .eType => (sp i).1 | .vType => (sp i).1 && (sp i).2) = noSpoke i
          then (1 : ℝ) else 0 := by
    intro v sp
    by_cases h : twoTypeWheelSpokeAbsent v sp = noSpoke
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]
      refine (Finset.prod_eq_one fun i _ ↦ ?_).symm
      exact ite_eq_left_iff.mpr (fun hn ↦ absurd (congrArg (fun f ↦ f i) h) hn)
    · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp h)]
      have hex : ∃ i : Fin r,
          (match v i with | .eType => (sp i).1 | .vType => (sp i).1 && (sp i).2) ≠ noSpoke i := by
        by_contra hall
        push Not at hall
        exact h (funext fun i ↦ hall i)
      obtain ⟨i, hi⟩ := hex
      exact (Finset.prod_eq_zero (Finset.mem_univ i)
        (ite_eq_right_iff.mpr (fun hp ↦ absurd hp hi))).symm
  let F : Fin r → RingVertexType → Bool × Bool → ℝ := fun i t sp ↦
    (match t with | .vType => α | .eType => 1 - α) *
      ((if sp.1 then 1 - p else p) * (if sp.2 then 1 - p else p)) *
      (if (match t with | .eType => sp.1 | .vType => sp.1 && sp.2) = noSpoke i
      then (1 : ℝ) else 0)
  have hprod : ∀ (v : Fin r → RingVertexType) (sp : Fin r → Bool × Bool),
      (∏ i : Fin r, match v i with | .vType => α | .eType => 1 - α) *
        (∏ i : Fin r, (if (sp i).1 then 1 - p else p) * (if (sp i).2 then 1 - p else p)) *
        (if twoTypeWheelSpokeAbsent v sp = noSpoke then (1 : ℝ) else 0) =
      ∏ i : Fin r, F i (v i) (sp i) := by
    intro v sp
    rw [hind v sp, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  simp_rw [hprod]
  let e : ((Fin r → RingVertexType) × (Fin r → Bool × Bool)) ≃
      (Fin r → RingVertexType × Bool × Bool) :=
    { toFun := fun p i ↦ (p.1 i, p.2 i)
      invFun := fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have h1 : (∑ v : Fin r → RingVertexType, ∑ sp : Fin r → Bool × Bool,
      ∏ i : Fin r, F i (v i) (sp i)) =
      ∑ y : (Fin r → RingVertexType) × (Fin r → Bool × Bool),
        ∏ i : Fin r, F i (y.1 i) (y.2 i) :=
    (Fintype.sum_prod_type (fun y : (Fin r → RingVertexType) × (Fin r → Bool × Bool) ↦
      ∏ i : Fin r, F i (y.1 i) (y.2 i))).symm
  have h2 : (∑ y : (Fin r → RingVertexType) × (Fin r → Bool × Bool),
      ∏ i : Fin r, F i (y.1 i) (y.2 i)) =
      ∑ x : Fin r → RingVertexType × Bool × Bool, ∏ i : Fin r, F i (x i).1 (x i).2 :=
    Fintype.sum_equiv e _ (fun x ↦ ∏ i : Fin r, F i (x i).1 (x i).2) (fun _ ↦ rfl)
  rw [h1, h2]
  rw [← Fintype.prod_sum (fun i (x : RingVertexType × Bool × Bool) ↦ F i x.1 x.2)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_prod_type]
  exact twoType_local_marginal p α (noSpoke i)

/-- Exact finite-ring expectation of `wheelNewComponentCount` in the two-type wheel percolation
model (`\label{sec:bulk}`, lines 178–184): marginalizing over independent vertex types and inward
spokes reduces the expectation for $r \ge 3$ to
`expectedWheelComponents r p ((1 - p) * (1 - α * p))`. -/
theorem expected_twoTypeWheelNewComponentCount {r : ℕ} (hr : 3 ≤ r) (p α : ℝ) :
    ∑ ω : (Fin r → RingVertexType) × (Fin r → Bool) × (Fin r → Bool × Bool),
        twoTypeWheelOutcomeProb r p α ω *
          (wheelNewComponentCount r ω.2.1 (twoTypeWheelSpokeAbsent ω.1 ω.2.2) : ℝ) =
      expectedWheelComponents r p ((1 - p) * (1 - α * p)) := by
  classical
  set s : ℝ := (1 - p) * (1 - α * p)
  rw [← expected_wheelNewComponentCount hr p s]
  let A : (Fin r → RingVertexType) → ℝ := fun v ↦
    ∏ i : Fin r, match v i with | .vType => α | .eType => 1 - α
  let B : (Fin r → Bool × Bool) → ℝ := fun sp ↦
    ∏ i : Fin r, (if (sp i).1 then 1 - p else p) * (if (sp i).2 then 1 - p else p)
  let R : (Fin r → Bool) → ℝ := fun rim ↦ ∏ i : Fin r, if rim i then p else 1 - p
  let G : (Fin r → Bool) → (Fin r → Bool) → ℝ := fun rim noSpoke ↦
    R rim * (wheelNewComponentCount r rim noSpoke : ℝ)
  have hinner : ∀ rim : Fin r → Bool,
      (∑ v : Fin r → RingVertexType, ∑ sp : Fin r → Bool × Bool,
        twoTypeWheelOutcomeProb r p α (v, rim, sp) *
          (wheelNewComponentCount r rim (twoTypeWheelSpokeAbsent v sp) : ℝ)) =
      ∑ noSpoke : Fin r → Bool,
        wheelOutcomeProb r p s (rim, noSpoke) * (wheelNewComponentCount r rim noSpoke : ℝ) := by
    intro rim
    have hpt : ∀ (v : Fin r → RingVertexType) (sp : Fin r → Bool × Bool),
        twoTypeWheelOutcomeProb r p α (v, rim, sp) *
            (wheelNewComponentCount r rim (twoTypeWheelSpokeAbsent v sp) : ℝ) =
          ∑ noSpoke : Fin r → Bool,
            (A v * B sp * (if twoTypeWheelSpokeAbsent v sp = noSpoke then (1 : ℝ) else 0)) *
              G rim noSpoke := by
      intro v sp
      have hite : (∑ noSpoke : Fin r → Bool,
          (A v * B sp * (if twoTypeWheelSpokeAbsent v sp = noSpoke then (1 : ℝ) else 0)) *
            G rim noSpoke) = A v * B sp * G rim (twoTypeWheelSpokeAbsent v sp) := by
        have hcongr : ∀ noSpoke : Fin r → Bool,
            (A v * B sp * (if twoTypeWheelSpokeAbsent v sp = noSpoke then (1 : ℝ) else 0)) *
              G rim noSpoke =
            if twoTypeWheelSpokeAbsent v sp = noSpoke then A v * B sp * G rim noSpoke else 0 := by
          intro noSpoke
          by_cases h : twoTypeWheelSpokeAbsent v sp = noSpoke
          · simp [h]
          · simp [h]
        simp_rw [hcongr]
        exact Fintype.sum_ite_eq (twoTypeWheelSpokeAbsent v sp)
          (fun noSpoke ↦ A v * B sp * G rim noSpoke)
      rw [hite, twoTypeWheelOutcomeProb_apply]
      dsimp only [A, B, G, R]
      rw [mul_assoc _ (R rim), mul_comm (R rim), ← mul_assoc, ← mul_assoc]
      rfl
    simp_rw [hpt]
    have hcomm1 : (∑ v : Fin r → RingVertexType, ∑ sp : Fin r → Bool × Bool, ∑ noSpoke : Fin r →
      Bool,
        (A v * B sp * (if twoTypeWheelSpokeAbsent v sp = noSpoke then (1 : ℝ) else 0)) *
          G rim noSpoke) =
        ∑ noSpoke : Fin r → Bool, ∑ v : Fin r → RingVertexType, ∑ sp : Fin r → Bool × Bool,
          (A v * B sp * (if twoTypeWheelSpokeAbsent v sp = noSpoke then (1 : ℝ) else 0)) *
            G rim noSpoke := by
      have hstep : ∀ v : Fin r → RingVertexType,
          (∑ sp : Fin r → Bool × Bool, ∑ noSpoke : Fin r → Bool,
            (A v * B sp * (if twoTypeWheelSpokeAbsent v sp = noSpoke then (1 : ℝ) else 0)) *
              G rim noSpoke) =
          ∑ noSpoke : Fin r → Bool, ∑ sp : Fin r → Bool × Bool,
            (A v * B sp * (if twoTypeWheelSpokeAbsent v sp = noSpoke then (1 : ℝ) else 0)) *
              G rim noSpoke := fun _ ↦ Finset.sum_comm
      simp_rw [hstep]
      exact Finset.sum_comm
    rw [hcomm1]
    have hswap : ∀ noSpoke : Fin r → Bool,
        (∑ v : Fin r → RingVertexType, ∑ sp : Fin r → Bool × Bool,
          (A v * B sp * (if twoTypeWheelSpokeAbsent v sp = noSpoke then (1 : ℝ) else 0)) *
            G rim noSpoke) =
        wheelOutcomeProb r p s (rim, noSpoke) * (wheelNewComponentCount r rim noSpoke : ℝ) := by
      intro noSpoke
      have hfac : ∀ v : Fin r → RingVertexType,
          (∑ sp : Fin r → Bool × Bool,
            (A v * B sp * (if twoTypeWheelSpokeAbsent v sp = noSpoke then (1 : ℝ) else 0)) *
              G rim noSpoke) =
          (∑ sp : Fin r → Bool × Bool,
            A v * B sp * (if twoTypeWheelSpokeAbsent v sp = noSpoke then (1 : ℝ) else 0)) *
            G rim noSpoke := fun v ↦ (Finset.sum_mul _ _ _).symm
      simp_rw [hfac, ← Finset.sum_mul]
      rw [twoType_spokeAbsent_marginal p α noSpoke, wheelOutcomeProb_apply]
      dsimp only [G, R]
      ring
    exact Finset.sum_congr rfl fun noSpoke _ ↦ hswap noSpoke
  have hlhs :
      (∑ ω : (Fin r → RingVertexType) × (Fin r → Bool) × (Fin r → Bool × Bool),
        twoTypeWheelOutcomeProb r p α ω *
          (wheelNewComponentCount r ω.2.1 (twoTypeWheelSpokeAbsent ω.1 ω.2.2) : ℝ)) =
      ∑ rim : Fin r → Bool, ∑ v : Fin r → RingVertexType, ∑ sp : Fin r → Bool × Bool,
        twoTypeWheelOutcomeProb r p α (v, rim, sp) *
          (wheelNewComponentCount r rim (twoTypeWheelSpokeAbsent v sp) : ℝ) := by
    rw [Fintype.sum_prod_type]
    have hsub : ∀ v : Fin r → RingVertexType,
        (∑ x : (Fin r → Bool) × (Fin r → Bool × Bool),
          twoTypeWheelOutcomeProb r p α (v, x) *
            (wheelNewComponentCount r x.1 (twoTypeWheelSpokeAbsent v x.2) : ℝ)) =
        ∑ rim : Fin r → Bool, ∑ sp : Fin r → Bool × Bool,
          twoTypeWheelOutcomeProb r p α (v, rim, sp) *
            (wheelNewComponentCount r rim (twoTypeWheelSpokeAbsent v sp) : ℝ) :=
      fun _ ↦ Fintype.sum_prod_type _
    simp_rw [hsub]
    exact Finset.sum_comm
  rw [hlhs]
  simp_rw [hinner]
  exact (Fintype.sum_prod_type (fun ω : (Fin r → Bool) × (Fin r → Bool) ↦
    wheelOutcomeProb r p s ω * (wheelNewComponentCount r ω.1 ω.2 : ℝ))).symm

/-- Infinite-ring per-vertex convergence of the two-type wheel percolation model: for $p \in [0,
1)$ and $\alpha \in [0, 1]$, the expected number of new
components per ring vertex under `twoTypeWheelOutcomeProb` converges to `wheelIntegrand α p` as
$r \to \infty$. -/
theorem tendsto_expected_twoTypeWheelNewComponentCount_div {p α : ℝ}
    (hp : p ∈ Set.Ico (0 : ℝ) 1) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto
      (fun r : ℕ ↦
        (∑ ω : (Fin r → RingVertexType) × (Fin r → Bool) × (Fin r → Bool × Bool),
          twoTypeWheelOutcomeProb r p α ω *
            (wheelNewComponentCount r ω.2.1 (twoTypeWheelSpokeAbsent ω.1 ω.2.2) : ℝ)) /
          (r : ℝ))
      atTop (𝓝 (wheelIntegrand α p)) := by
  refine Filter.Tendsto.congr' ?_
    (tendsto_expectedWheelComponents_div hp.1 hp.2 hα.1 hα.2)
  filter_upwards [eventually_ge_atTop 3] with r hr
  rw [expected_twoTypeWheelNewComponentCount hr]

/-! ### 6. Effective-Rim Wheel Percolation Convergence to `cEff` -/

/-- For $p \in [0, 1)$, the effective rim connectivity $p_{\mathrm{eff}}(p)$ satisfies
$0 \le p_{\mathrm{eff}}(p) < 1$ (`\label{sec:bulk}`, line 196). -/
theorem effRimProb_mem_Ico {p : ℝ} (hp : p ∈ Set.Ico (0 : ℝ) 1) :
    effRimProb p ∈ Set.Ico (0 : ℝ) 1 := by
  rcases hp with ⟨hp₀, hp₁⟩
  rw [effRimProb_apply, bridgingProb_apply]
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp₁
  have hden_pos : 0 < 1 - p + p ^ 2 := by nlinarith [sq_nonneg p]
  have hbeta_nonneg : 0 ≤ (p / (1 - p + p ^ 2)) ^ 2 := sq_nonneg _
  have hge : 0 ≤ p + (1 - p) * (p / (1 - p + p ^ 2)) ^ 2 := by positivity
  have hlt : p + (1 - p) * (p / (1 - p + p ^ 2)) ^ 2 < 1 := by
    have hsub : 1 - (p + (1 - p) * (p / (1 - p + p ^ 2)) ^ 2) =
        (1 - p) * (1 - p + p ^ 2 - p) * (1 - p + p ^ 2 + p) / (1 - p + p ^ 2) ^ 2 := by
      have hden_ne : 1 - p + p ^ 2 ≠ 0 := ne_of_gt hden_pos
      field_simp [hden_ne]
      ring
    have hf1 : 0 < 1 - p + p ^ 2 - p := by nlinarith [sq_nonneg (1 - p)]
    have hf2 : 0 < 1 - p + p ^ 2 + p := by positivity
    have hpos_sub : 0 < 1 - (p + (1 - p) * (p / (1 - p + p ^ 2)) ^ 2) := by
      rw [hsub]
      positivity
    linarith
  exact ⟨hge, hlt⟩

private lemma tendsto_expectedWheelComponents_div_of_mem_Icc {q s : ℝ}
    (hq₀ : 0 ≤ q) (hq₁ : q < 1) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    Tendsto (fun r : ℕ ↦ expectedWheelComponents r q s / (r : ℝ))
      atTop (𝓝 ((1 - q) ^ 2 * s / (1 - q * s))) := by
  have hqs_nonneg : 0 ≤ q * s := mul_nonneg hq₀ hs₀
  have hqs_lt : q * s < 1 := by
    calc q * s ≤ q * 1 := mul_le_mul_of_nonneg_left hs₁ hq₀
      _ = q := mul_one q
      _ < 1 := hq₁
  have hden : 1 - q * s ≠ 0 := ne_of_gt (sub_pos.mpr hqs_lt)
  have hpow : Tendsto (fun r : ℕ ↦ (q * s) ^ r) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hqs_nonneg hqs_lt
  have hinv : Tendsto (fun r : ℕ ↦ ((r : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hdiv : Tendsto (fun r : ℕ ↦ (q * s) ^ r / (r : ℝ)) atTop (𝓝 (0 * 0)) := by
    simpa only [div_eq_mul_inv] using hpow.mul hinv
  have hlim :
      Tendsto (fun r : ℕ ↦
        ((1 - q) ^ 2 * s + (1 - q) * (1 - s) * (q * s) ^ r) / (1 - q * s) +
          (q * s) ^ r / (r : ℝ))
        atTop (𝓝 (((1 - q) ^ 2 * s + (1 - q) * (1 - s) * 0) / (1 - q * s) + 0 * 0)) :=
    ((tendsto_const_nhds.add (tendsto_const_nhds.mul hpow)).div_const (1 - q * s)).add hdiv
  rw [show ((1 - q) ^ 2 * s + (1 - q) * (1 - s) * 0) / (1 - q * s) + 0 * 0 =
      (1 - q) ^ 2 * s / (1 - q * s) by ring] at hlim
  refine Filter.Tendsto.congr' ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with r hr
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hgeom : (1 - q * s) * (∑ j ∈ Finset.range m, (q * s) ^ j) = 1 - (q * s) ^ m := by
    clear hr hm1
    induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have hsum : (∑ k ∈ Finset.Icc 1 m, (1 - q) ^ 2 * q ^ (k - 1) * s ^ k) =
      (1 - q) ^ 2 * s * (∑ j ∈ Finset.range m, (q * s) ^ j) := by
    have hbij : ∑ k ∈ Finset.Icc 1 m, (1 - q) ^ 2 * q ^ (k - 1) * s ^ k =
        ∑ j ∈ Finset.range m, (1 - q) ^ 2 * q ^ j * s ^ (j + 1) := by
      refine Finset.sum_bij (fun k _ ↦ k - 1)
        (fun k hk ↦ Finset.mem_range.mpr (by simp only [Finset.mem_Icc] at hk; omega))
        (fun k₁ hk₁ k₂ hk₂ h ↦ by simp only [Finset.mem_Icc] at hk₁ hk₂; omega)
        (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hj⟩, by omega⟩)
        (fun k hk ↦ by simp only [Finset.mem_Icc] at hk; rw [show k - 1 + 1 = k by omega])
    rw [hbij, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [expectedWheelComponents_apply, Nat.succ_sub_one, hsum]
  have hid : (((m + 1 : ℕ) : ℝ) * ((1 - q) ^ 2 * s * (∑ j ∈ Finset.range m, (q * s) ^ j)) +
      ((m + 1 : ℕ) : ℝ) * (1 - q) * q ^ m * s ^ (m + 1) +
      q ^ (m + 1) * s ^ (m + 1)) / ((m + 1 : ℕ) : ℝ) =
      ((1 - q) ^ 2 * s * (∑ j ∈ Finset.range m, (q * s) ^ j) +
        (1 - q) * (q * s) ^ m * s) + (q * s) ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := by
    rw [mul_pow q s (m + 1), pow_succ s m, mul_pow q s m]
    field_simp [hm1]
  have hnum : (1 - q * s) *
      ((1 - q) ^ 2 * s * (∑ j ∈ Finset.range m, (q * s) ^ j) + (1 - q) * (q * s) ^ m * s) =
      (1 - q) ^ 2 * s + (1 - q) * (1 - s) * (q * s) ^ (m + 1) := by
    calc (1 - q * s) *
          ((1 - q) ^ 2 * s * (∑ j ∈ Finset.range m, (q * s) ^ j) + (1 - q) * (q * s) ^ m * s)
        = (1 - q) ^ 2 * s * ((1 - q * s) * (∑ j ∈ Finset.range m, (q * s) ^ j)) +
            (1 - q * s) * (1 - q) * (q * s) ^ m * s := by ring
      _ = (1 - q) ^ 2 * s * (1 - (q * s) ^ m) + (1 - q * s) * (1 - q) * (q * s) ^ m * s := by
            rw [hgeom]
      _ = (1 - q) ^ 2 * s + (1 - q) * (1 - s) * ((q * s) ^ m * (q * s)) := by ring
      _ = (1 - q) ^ 2 * s + (1 - q) * (1 - s) * (q * s) ^ (m + 1) := by rw [← pow_succ]
  rw [hid, show (m.succ : ℕ) = m + 1 from rfl, ← mul_left_inj' hden]
  have hrhs_eq : (((1 - q) ^ 2 * s + (1 - q) * (1 - s) * (q * s) ^ (m + 1)) / (1 - q * s) +
      (q * s) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) * (1 - q * s) =
      ((1 - q) ^ 2 * s + (1 - q) * (1 - s) * (q * s) ^ (m + 1)) +
        ((q * s) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) * (1 - q * s) := by
    rw [add_mul, div_mul_cancel₀ _ hden]
  have hlhs_eq : (((1 - q) ^ 2 * s * (∑ j ∈ Finset.range m, (q * s) ^ j) +
      (1 - q) * (q * s) ^ m * s) + (q * s) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) * (1 - q * s) =
      (1 - q * s) * ((1 - q) ^ 2 * s * (∑ j ∈ Finset.range m, (q * s) ^ j) +
        (1 - q) * (q * s) ^ m * s) + ((q * s) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) * (1 - q * s) := by
    ring
  rw [hrhs_eq, hlhs_eq, hnum]

/-- Infinite-ring per-vertex convergence of the finite wheel percolation model with effective rim
probability $p_{\mathrm{eff}}(p)$ and spoke-absent probability $1 - p$ to $c_{\mathrm{eff}}(p)$
(`\label{sec:bulk}`, lines 196–199). -/
theorem tendsto_expected_wheelNewComponentCount_cEff_div {p : ℝ}
    (hp : p ∈ Set.Ico (0 : ℝ) 1) :
    Tendsto
      (fun r : ℕ ↦
        (∑ ω : (Fin r → Bool) × (Fin r → Bool),
          wheelOutcomeProb r (effRimProb p) (1 - p) ω *
            (wheelNewComponentCount r ω.1 ω.2 : ℝ)) / (r : ℝ))
      atTop (𝓝 (cEff p)) := by
  have hpeff := effRimProb_mem_Ico hp
  have hlim := tendsto_expectedWheelComponents_div_of_mem_Icc hpeff.1 hpeff.2
    (sub_nonneg.mpr (le_of_lt hp.2)) (by linarith [hp.1])
  rw [← cEff_apply] at hlim
  refine Filter.Tendsto.congr' ?_ hlim
  filter_upwards [eventually_ge_atTop 3] with r hr
  rw [expected_wheelNewComponentCount hr]

end Papers.arxiv_2609_30347
