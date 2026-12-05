module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabel Fernandez Abad, Sophie Klumper,
   Guido Schäfer, "Beyond Stability: Improved Efficiency Guarantees for $α$-Stable Matchings",
   arXiv:2607.17949, https://arxiv.org/abs/2607.17949. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.PEquiv
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries for $\alpha$-Stable Matchings

Core definitions for cardinal two-sided matching markets with ties and incomplete preference lists
($\alpha$-SMCTI), following Section 2 of *Beyond Stability: Improved Efficiency Guarantees for
$\alpha$-Stable Matchings* (`arXiv:2607.17949`, `main.tex:290-363`).

Matchings are represented by partial bijections `L ≃. R`, directly matching
`Cslib.Algorithms.Lean.StableMatching.PartialMatching m n` (`Fin m ≃. Fin n`).

## Main definitions

* `PreferenceGraph`: bipartite preference graph with nonnegative cardinal valuations `v` and `w`.
* `PreferenceGraph.IsCompatible`, `PreferenceGraph.NonemptyEdges`, `PreferenceGraph.IsComplete`:
  compatible edge set $E(\mathrm{PG})$ and completeness.
* `PreferenceGraph.IsMatching`, `PreferenceGraph.IsMaximal`, `PreferenceGraph.IsPerfect`,
  `PreferenceGraph.IsNonemptyMatching`: matching predicates on `L ≃. R`.
* `PreferenceGraph.leftVal`, `PreferenceGraph.rightVal`: agent valuations under a matching
  (returning `0` when lonely).
* `PreferenceGraph.IsAlphaBlocking`, `PreferenceGraph.IsAlphaStable`, `PreferenceGraph.IsStable`:
  Definition 1 ($\alpha$-stability, `main.tex:321-326`) and weak stability ($1$-stability).
* `PreferenceGraph.socialWelfare`, `PreferenceGraph.IsOptimalMatching`: social welfare $SW(M)$
  and optimal matchings $M^*$.
* `PreferenceGraph.IsGammaEfficient`, `PreferenceGraph.IsAtLeastGammaEfficient`: Definition 2
  ($\gamma$-efficiency, `main.tex:344-346`) and $\rho$-approximation lower bounds.
* `PreferenceGraph.IsMuBounded`: $\mu$-boundedness of valuations (`main.tex:352-353`).

## Main results

* `PreferenceGraph.isStable_iff_isAlphaStable_one`: $1$-stability coincides with weak stability.
* `PreferenceGraph.IsAlphaStable.mono`: $\alpha$-stability implies $\alpha'$-stability for
  $\alpha' \le \alpha$.
* `PreferenceGraph.IsAlphaStable.isMaximal`: every $\alpha$-stable matching ($\alpha > 0$) is
  inclusion-wise maximal.
* `PreferenceGraph.IsAlphaStable.isPerfect_of_isComplete`: on equal-sized complete preference
  graphs, every $\alpha$-stable matching is perfect.
* `PreferenceGraph.exists_isOptimalMatching`: every finite preference graph has a social-welfare
  optimal matching.
-/

public section

namespace Papers.arxiv_2607_17949

open Finset

/-- A cardinal preference graph $\mathrm{PG}(L \cup R, (v_{ij}), (w_{ji}))$ with nonnegative
valuations `v i j` for $i \in L$ over $j \in R$ and `w j i` for $j \in R$ over $i \in L$
(`main.tex:293-308`). -/
@[ext]
structure PreferenceGraph (L R : Type*) where
  /-- Nonnegative valuation assigned by left agent `i` to right agent `j`. -/
  v : L → R → ℝ
  /-- Nonnegative valuation assigned by right agent `j` to left agent `i`. -/
  w : R → L → ℝ
  /-- Left agents' valuations are nonnegative. -/
  v_nonneg : ∀ i j, 0 ≤ v i j
  /-- Right agents' valuations are nonnegative. -/
  w_nonneg : ∀ j i, 0 ≤ w j i

namespace PreferenceGraph

variable {L R : Type*} (G : PreferenceGraph L R)

/-- A pair `(i, j)` is compatible (`(i, j) ∈ E(PG)`) if both valuations are nonzero, i.e., strictly
positive (`main.tex:302-307`). -/
def IsCompatible (i : L) (j : R) : Prop :=
  G.v i j ≠ 0 ∧ G.w j i ≠ 0

/-- Characterization of compatibility in terms of nonzero valuations. -/
theorem isCompatible_iff {i : L} {j : R} :
    G.IsCompatible i j ↔ G.v i j ≠ 0 ∧ G.w j i ≠ 0 := Iff.rfl

/-- Compatibility is equivalent to both valuations being strictly positive. -/
theorem isCompatible_iff_pos {i : L} {j : R} :
    G.IsCompatible i j ↔ 0 < G.v i j ∧ 0 < G.w j i := by
  constructor
  · rintro ⟨hv, hw⟩
    exact ⟨lt_of_le_of_ne (G.v_nonneg i j) (Ne.symm hv),
      lt_of_le_of_ne (G.w_nonneg j i) (Ne.symm hw)⟩
  · rintro ⟨hv, hw⟩
    exact ⟨hv.ne', hw.ne'⟩

/-- The preference graph has at least one compatible pair (`E(PG) ≠ ∅`, `main.tex:308`). -/
def NonemptyEdges : Prop :=
  ∃ i j, G.IsCompatible i j

/-- Characterization of `NonemptyEdges`. -/
theorem nonemptyEdges_iff : G.NonemptyEdges ↔ ∃ i j, G.IsCompatible i j := Iff.rfl

/-- Every pair `(i, j)` is compatible (complete preference lists, SMCT, `main.tex:557`). -/
def IsComplete : Prop :=
  ∀ i j, G.IsCompatible i j

/-- Characterization of `IsComplete`. -/
theorem isComplete_iff : G.IsComplete ↔ ∀ i j, G.IsCompatible i j := Iff.rfl

/-- A partial bijection `M : L ≃. R` is a matching for `G` when every matched pair belongs to
`E(PG)` (`main.tex:313-316`). -/
def IsMatching (M : L ≃. R) : Prop :=
  ∀ i j, M i = some j → G.IsCompatible i j

/-- Characterization of `IsMatching`. -/
theorem isMatching_iff {M : L ≃. R} :
    G.IsMatching M ↔ ∀ i j, M i = some j → G.IsCompatible i j := Iff.rfl

/-- A matching is nonempty when it matches at least one pair (`main.tex:314`). -/
def IsNonemptyMatching (M : L ≃. R) : Prop :=
  G.IsMatching M ∧ ∃ i j, M i = some j

/-- Characterization of `IsNonemptyMatching`. -/
theorem isNonemptyMatching_iff {M : L ≃. R} :
    G.IsNonemptyMatching M ↔ G.IsMatching M ∧ ∃ i j, M i = some j := Iff.rfl

/-- A matching `M` for `G` is inclusion-wise maximal when no compatible pair `(i, j)` has both
endpoints lonely under `M` (`main.tex:316`). -/
def IsMaximal (M : L ≃. R) : Prop :=
  G.IsMatching M ∧ ∀ i j, G.IsCompatible i j → M i = none → M.symm j = none → False

/-- Characterization of `IsMaximal`. -/
theorem isMaximal_iff {M : L ≃. R} :
    G.IsMaximal M ↔
      G.IsMatching M ∧ ∀ i j, G.IsCompatible i j → M i = none → M.symm j = none → False :=
  Iff.rfl

/-- A matching `M` covers the right side when every `j ∈ R` is matched. -/
def CoversRight (M : L ≃. R) : Prop :=
  ∀ j : R, (M.symm j).isSome

/-- Characterization of `CoversRight`. -/
theorem coversRight_iff {M : L ≃. R} : CoversRight M ↔ ∀ j : R, (M.symm j).isSome := by rfl

/-- A matching `M` is perfect when every left agent and every right agent is matched. -/
def IsPerfect (M : L ≃. R) : Prop :=
  G.IsMatching M ∧ (∀ i : L, (M i).isSome) ∧ (∀ j : R, (M.symm j).isSome)

/-- Characterization of `IsPerfect`. -/
theorem isPerfect_iff {M : L ≃. R} :
    G.IsPerfect M ↔ G.IsMatching M ∧ (∀ i : L, (M i).isSome) ∧ (∀ j : R, (M.symm j).isSome) :=
  Iff.rfl

/-- The empty partial bijection `⊥ : L ≃. R` is a matching for `G`. -/
theorem isMatching_bot : G.IsMatching (⊥ : L ≃. R) := by
  intro i j h
  simp at h

/-- A single compatible edge `(i₀, j₀)` forms a matching `PEquiv.single i₀ j₀`. -/
theorem isMatching_single [DecidableEq L] [DecidableEq R] {i₀ : L} {j₀ : R}
    (h : G.IsCompatible i₀ j₀) : G.IsMatching (PEquiv.single i₀ j₀) := by
  intro i j hij
  by_cases hi : i = i₀
  · subst hi
    rw [PEquiv.single_apply] at hij
    obtain rfl := Option.some.inj hij
    exact h
  · rw [PEquiv.single_apply_of_ne (Ne.symm hi)] at hij
    cases hij

/-- Left agent `i`'s valuation under matching `M` (`v_{i M(i)}`, or `0` if lonely,
`main.tex:315`). -/
def leftVal (M : L ≃. R) (i : L) : ℝ :=
  match M i with
  | some j => G.v i j
  | none => 0

/-- Right agent `j`'s valuation under matching `M` (`w_{j M(j)}`, or `0` if lonely,
`main.tex:315`). -/
def rightVal (M : L ≃. R) (j : R) : ℝ :=
  match M.symm j with
  | some i => G.w j i
  | none => 0

@[simp]
theorem leftVal_of_eq_some {M : L ≃. R} {i : L} {j : R} (h : M i = some j) :
    G.leftVal M i = G.v i j := by
  simp [leftVal, h]

@[simp]
theorem leftVal_of_eq_none {M : L ≃. R} {i : L} (h : M i = none) :
    G.leftVal M i = 0 := by
  simp [leftVal, h]

@[simp]
theorem rightVal_of_eq_some {M : L ≃. R} {i : L} {j : R} (h : M.symm j = some i) :
    G.rightVal M j = G.w j i := by
  simp [rightVal, h]

@[simp]
theorem rightVal_of_eq_none {M : L ≃. R} {j : R} (h : M.symm j = none) :
    G.rightVal M j = 0 := by
  simp [rightVal, h]

theorem leftVal_nonneg (M : L ≃. R) (i : L) : 0 ≤ G.leftVal M i := by
  unfold leftVal
  cases M i with
  | none => exact le_rfl
  | some j => exact G.v_nonneg i j

theorem rightVal_nonneg (M : L ≃. R) (j : R) : 0 ≤ G.rightVal M j := by
  unfold rightVal
  cases M.symm j with
  | none => exact le_rfl
  | some i => exact G.w_nonneg j i

/-- For a valid matching `M`, `leftVal M i = 0` iff `i` is lonely under `M`. -/
theorem leftVal_eq_zero_of_isMatching_iff {M : L ≃. R} (hM : G.IsMatching M) {i : L} :
    G.leftVal M i = 0 ↔ M i = none := by
  cases h : M i with
  | none => simp [h]
  | some j =>
    have hpos := (G.isCompatible_iff_pos.mp (hM i j h)).1
    simp [h, hpos.ne']

/-- For a valid matching `M`, `rightVal M j = 0` iff `j` is lonely under `M`. -/
theorem rightVal_eq_zero_of_isMatching_iff {M : L ≃. R} (hM : G.IsMatching M) {j : R} :
    G.rightVal M j = 0 ↔ M.symm j = none := by
  cases h : M.symm j with
  | none => simp [h]
  | some i =>
    have hpos := (G.isCompatible_iff_pos.mp (hM i j (M.eq_some_iff.mp h))).2
    simp [h, hpos.ne']

/-- **Definition 1 ($\alpha$-blocking pair, `main.tex:321-326`)**: a compatible pair `(i, j)` is
$\alpha$-blocking for `M` if `v_{i M(i)} < α v_{ij}` and `w_{j M(j)} < α w_{ji}`. -/
def IsAlphaBlocking (α : ℝ) (M : L ≃. R) (i : L) (j : R) : Prop :=
  G.IsCompatible i j ∧ G.leftVal M i < α * G.v i j ∧ G.rightVal M j < α * G.w j i

/-- Characterization of `IsAlphaBlocking`. -/
theorem isAlphaBlocking_iff {α : ℝ} {M : L ≃. R} {i : L} {j : R} :
    G.IsAlphaBlocking α M i j ↔
      G.IsCompatible i j ∧ G.leftVal M i < α * G.v i j ∧ G.rightVal M j < α * G.w j i :=
  Iff.rfl

/-- **Definition 1 ($\alpha$-stability, `main.tex:321-326`)**: `M` is $\alpha$-stable for `G` if it
is a matching for `G` and admits no $\alpha$-blocking pair. -/
def IsAlphaStable (α : ℝ) (M : L ≃. R) : Prop :=
  G.IsMatching M ∧ ∀ i j, ¬ G.IsAlphaBlocking α M i j

/-- Characterization of `IsAlphaStable`. -/
theorem isAlphaStable_iff {α : ℝ} {M : L ≃. R} :
    G.IsAlphaStable α M ↔ G.IsMatching M ∧ ∀ i j, ¬ G.IsAlphaBlocking α M i j := Iff.rfl

/-- Weak stability (`main.tex:317`): `M` is stable if it is a matching and no compatible pair
strictly prefers each other to their current matches (or being lonely). -/
def IsStable (M : L ≃. R) : Prop :=
  G.IsMatching M ∧
    ∀ i j, G.IsCompatible i j → ¬ (G.leftVal M i < G.v i j ∧ G.rightVal M j < G.w j i)

/-- Characterization of `IsStable`. -/
theorem isStable_iff {M : L ≃. R} :
    G.IsStable M ↔
      G.IsMatching M ∧
        ∀ i j, G.IsCompatible i j → ¬ (G.leftVal M i < G.v i j ∧ G.rightVal M j < G.w j i) :=
  Iff.rfl

/-- Stability coincides with $1$-stability (`main.tex:328`). -/
theorem isStable_iff_isAlphaStable_one (M : L ≃. R) :
    G.IsStable M ↔ G.IsAlphaStable 1 M := by
  simp only [IsStable, IsAlphaStable, IsAlphaBlocking, one_mul, not_and]

/-- Monotonicity of $\alpha$-stability (`main.tex:329`): every $\alpha$-stable matching is also
$\alpha'$-stable for any $\alpha' \le \alpha$. -/
theorem IsAlphaStable.mono {G : PreferenceGraph L R} {α α' : ℝ} {M : L ≃. R}
    (hM : G.IsAlphaStable α M) (hα : α' ≤ α) : G.IsAlphaStable α' M := by
  refine ⟨hM.1, fun i j ⟨hcomp, hv, hw⟩ => hM.2 i j ⟨hcomp, ?_, ?_⟩⟩
  · exact lt_of_lt_of_le hv (mul_le_mul_of_nonneg_right hα (G.v_nonneg i j))
  · exact lt_of_lt_of_le hw (mul_le_mul_of_nonneg_right hα (G.w_nonneg j i))

/-- Every $\alpha$-stable matching ($\alpha > 0$) is inclusion-wise maximal (`main.tex:332`). -/
theorem IsAlphaStable.isMaximal {G : PreferenceGraph L R} {α : ℝ} {M : L ≃. R}
    (hα : 0 < α) (hM : G.IsAlphaStable α M) : G.IsMaximal M := by
  refine ⟨hM.1, fun i j hcomp hi hj => hM.2 i j ⟨hcomp, ?_, ?_⟩⟩
  · rw [G.leftVal_of_eq_none hi]
    exact mul_pos hα (G.isCompatible_iff_pos.mp hcomp).1
  · rw [G.rightVal_of_eq_none hj]
    exact mul_pos hα (G.isCompatible_iff_pos.mp hcomp).2

/-- On a preference graph with at least one compatible edge, every maximal matching is nonempty. -/
theorem IsMaximal.isNonemptyMatching {G : PreferenceGraph L R} {M : L ≃. R}
    (hM : G.IsMaximal M) (hE : G.NonemptyEdges) : G.IsNonemptyMatching M := by
  refine ⟨hM.1, ?_⟩
  obtain ⟨i, j, hcomp⟩ := hE
  cases hi : M i with
  | some j' => exact ⟨i, j', hi⟩
  | none =>
    cases hj : M.symm j with
    | some i' => exact ⟨i', j, M.eq_some_iff.mp hj⟩
    | none => exact False.elim (hM.2 i j hcomp hi hj)

/-- On a preference graph with at least one compatible edge, every $\alpha$-stable matching
($\alpha > 0$) is nonempty. -/
theorem IsAlphaStable.isNonemptyMatching {G : PreferenceGraph L R} {α : ℝ} {M : L ≃. R}
    (hα : 0 < α) (hM : G.IsAlphaStable α M) (hE : G.NonemptyEdges) : G.IsNonemptyMatching M :=
  (hM.isMaximal hα).isNonemptyMatching hE

/-- An edge already in `M` cannot be $\alpha$-blocking when $\alpha \le 1$. -/
theorem not_isAlphaBlocking_of_mem {α : ℝ} {M : L ≃. R} {i : L} {j : R}
    (hα : α ≤ 1) (hij : M i = some j) : ¬ G.IsAlphaBlocking α M i j := by
  rintro ⟨_, hv, _⟩
  rw [G.leftVal_of_eq_some hij] at hv
  have hle : α * G.v i j ≤ 1 * G.v i j := mul_le_mul_of_nonneg_right hα (G.v_nonneg i j)
  linarith

/-- On a complete equal-sized preference graph, every maximal matching is perfect. -/
theorem IsMaximal.isPerfect_of_isComplete {G : PreferenceGraph L R} [Fintype L] [Fintype R]
    (hcard : Fintype.card L = Fintype.card R) (hcomp : G.IsComplete)
    {M : L ≃. R} (hM : G.IsMaximal M) : G.IsPerfect M := by
  classical
  have hcard_eq : (Finset.univ.filter fun i : L => (M i).isSome).card =
      (Finset.univ.filter fun j : R => (M.symm j).isSome).card := by
    refine Finset.card_bij
      (fun i hi => (M i).get (by simpa using hi))
      (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have hget := Option.some_get hi
        have hsym := M.eq_some_iff.mpr hget.symm
        simp [hsym])
      (fun i₁ hi₁ i₂ hi₂ heq => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        have h1 : M i₁ = some ((M i₁).get hi₁) := (Option.some_get hi₁).symm
        have h2 : M i₂ = some ((M i₁).get hi₁) := by rw [heq]; exact (Option.some_get hi₂).symm
        exact M.inj h1 h2)
      (fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hj
        have hmi : M i = some j := M.eq_some_iff.mp hi
        exact ⟨i, by simp [hmi], by simp [hmi]⟩)
  have hleft : ∀ i : L, (M i).isSome := by
    intro i
    by_contra hi
    have hnone : M i = none := by cases h : M i <;> simp_all
    have hlt : (Finset.univ.filter fun x : L => (M x).isSome).card < Fintype.card L := by
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
      have : i ∈ Finset.univ.filter (fun x : L => (M x).isSome) := by
        rw [heq]; exact Finset.mem_univ i
      simp [hnone] at this
    rw [hcard_eq, hcard] at hlt
    have hex : ∃ j : R, M.symm j = none := by
      by_contra hall
      push Not at hall
      have heq : (Finset.univ.filter fun j : R => (M.symm j).isSome) = Finset.univ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases h : M.symm j with
        | none => exact absurd h (hall j)
        | some _ => rfl
      rw [heq, Finset.card_univ] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨j, hj⟩ := hex
    exact hM.2 i j (hcomp i j) hnone hj
  refine ⟨hM.1, hleft, fun j => ?_⟩
  have hfullL : (Finset.univ.filter fun i : L => (M i).isSome).card = Fintype.card L := by
    have heq : (Finset.univ.filter fun i : L => (M i).isSome) = Finset.univ := by
      ext i; simp [hleft i]
    rw [heq, Finset.card_univ]
  have hfullR : (Finset.univ.filter fun r : R => (M.symm r).isSome).card = Fintype.card R := by
    rw [← hcard_eq, hfullL, hcard]
  have heqR : (Finset.univ.filter fun r : R => (M.symm r).isSome) = Finset.univ :=
    Finset.eq_univ_of_card _ hfullR
  have : j ∈ Finset.univ.filter (fun r : R => (M.symm r).isSome) := by
    rw [heqR]; exact Finset.mem_univ j
  simpa using this

/-- On a complete equal-sized preference graph, every $\alpha$-stable matching ($\alpha > 0$)
is perfect (`main.tex:609`). -/
theorem IsAlphaStable.isPerfect_of_isComplete {G : PreferenceGraph L R} [Fintype L] [Fintype R]
    (hcard : Fintype.card L = Fintype.card R) (hcomp : G.IsComplete)
    {α : ℝ} (hα : 0 < α) {M : L ≃. R} (hM : G.IsAlphaStable α M) : G.IsPerfect M :=
  (hM.isMaximal hα).isPerfect_of_isComplete hcard hcomp

/-- The set of matched pairs `(i, j)` of `M` as a `Finset (L × R)`. -/
def edgeFinset [Fintype L] [Fintype R] [DecidableEq R] (M : L ≃. R) : Finset (L × R) :=
  Finset.univ.filter fun e => M e.1 = some e.2

theorem mem_edgeFinset [Fintype L] [Fintype R] [DecidableEq R] {M : L ≃. R} {e : L × R} :
    e ∈ edgeFinset M ↔ M e.1 = some e.2 := by
  simp [edgeFinset]

/-- Social welfare of a matching `M`: $SW(M) = \sum_{(i, j) \in M} (v_{ij} + w_{ji})$
(`main.tex:339`). -/
def socialWelfare [Fintype L] (M : L ≃. R) : ℝ :=
  ∑ i : L, match M i with
    | some j => G.v i j + G.w j i
    | none => 0

/-- Social welfare expressed as a sum over left agents. -/
theorem socialWelfare_eq_sum_left [Fintype L] (M : L ≃. R) :
    G.socialWelfare M = ∑ i : L, match M i with | some j => G.v i j + G.w j i | none => 0 := by
  rfl

/-- Social welfare expressed as the sum over matched edges `(i, j) ∈ edgeFinset M`. -/
theorem socialWelfare_eq_sum_edgeFinset [Fintype L] [Fintype R] [DecidableEq R] (M : L ≃. R) :
    G.socialWelfare M = ∑ e ∈ edgeFinset M, (G.v e.1 e.2 + G.w e.2 e.1) := by
  unfold socialWelfare
  rw [← Finset.sum_subset (Finset.filter_subset (fun i : L => (M i).isSome) Finset.univ)]
  · symm
    refine Finset.sum_bij (fun e _ => e.1) (fun e he => ?_) (fun e₁ he₁ e₂ he₂ h => ?_)
      (fun i hi => ?_) (fun e he => ?_)
    · rw [mem_edgeFinset] at he
      simp [he]
    · rw [mem_edgeFinset] at he₁ he₂
      have h2 : some e₁.2 = some e₂.2 := by rw [← he₁, h, he₂]
      exact Prod.ext h (Option.some.inj h2)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hi
      exact ⟨(i, j), mem_edgeFinset.mpr hj, rfl⟩
    · rw [mem_edgeFinset] at he
      simp [he]
  · intro i _ hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    cases h : M i with
    | none => rfl
    | some j => simp [h] at hi

/-- Social welfare decomposes into the sum of left valuations plus the sum of right valuations. -/
theorem socialWelfare_eq_sum_leftVal_add_rightVal [Fintype L] [Fintype R] (M : L ≃. R) :
    G.socialWelfare M = (∑ i : L, G.leftVal M i) + (∑ j : R, G.rightVal M j) := by
  classical
  unfold socialWelfare
  have hsplit : (∑ i : L, match M i with | some j => G.v i j + G.w j i | none => 0) =
      (∑ i : L, G.leftVal M i) +
      (∑ i : L, match M i with | some j => G.w j i | none => 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases h : M i <;> simp [leftVal, h]
  rw [hsplit]
  congr 1
  rw [← Finset.sum_subset (Finset.filter_subset (fun i : L => (M i).isSome) Finset.univ),
      ← Finset.sum_subset (Finset.filter_subset (fun j : R => (M.symm j).isSome) Finset.univ)]
  · refine Finset.sum_bij (fun i hi => (M i).get (by simpa using hi))
      (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have hsym := M.eq_some_iff.mpr (Option.some_get hi).symm
        simp [hsym])
      (fun i₁ hi₁ i₂ hi₂ heq => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        exact M.inj (Option.some_get hi₁).symm (heq ▸ (Option.some_get hi₂).symm))
      (fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hj
        have hmi : M i = some j := M.eq_some_iff.mp hi
        exact ⟨i, by simp [hmi], by simp [hmi]⟩)
      (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hi
        have hsym := M.eq_some_iff.mpr hj
        simp [hj, rightVal, hsym])
  · intro j _ hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    cases h : M.symm j with
    | none => simp [rightVal, h]
    | some _ => simp [h] at hj
  · intro i _ hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    cases h : M i with
    | none => rfl
    | some _ => simp [h] at hi

/-- Social welfare of any matching is nonnegative. -/
theorem socialWelfare_nonneg [Fintype L] (M : L ≃. R) : 0 ≤ G.socialWelfare M := by
  refine Finset.sum_nonneg fun i _ => ?_
  cases M i with
  | none => exact le_rfl
  | some j => exact add_nonneg (G.v_nonneg i j) (G.w_nonneg j i)

@[simp]
theorem socialWelfare_bot [Fintype L] : G.socialWelfare (⊥ : L ≃. R) = 0 := by
  unfold socialWelfare
  exact Finset.sum_eq_zero fun _ _ => rfl

/-- Social welfare of a single-edge matching `PEquiv.single i₀ j₀` is `v i₀ j₀ + w j₀ i₀`. -/
theorem socialWelfare_single [Fintype L] [DecidableEq L] [DecidableEq R] (i₀ : L) (j₀ : R) :
    G.socialWelfare (PEquiv.single i₀ j₀) = G.v i₀ j₀ + G.w j₀ i₀ := by
  unfold socialWelfare
  rw [Finset.sum_eq_single i₀]
  · simp [PEquiv.single_apply]
  · intro i _ hi
    simp [PEquiv.single_apply_of_ne (Ne.symm hi)]
  · intro h
    exact absurd (Finset.mem_univ i₀) h

/-- An optimal matching $M^*$ maximizes social welfare among all matchings for `G`
(`main.tex:341`). -/
def IsOptimalMatching [Fintype L] (M : L ≃. R) : Prop :=
  G.IsMatching M ∧ ∀ M' : L ≃. R, G.IsMatching M' → G.socialWelfare M' ≤ G.socialWelfare M

/-- Characterization of `IsOptimalMatching`. -/
theorem isOptimalMatching_iff [Fintype L] {M : L ≃. R} :
    G.IsOptimalMatching M ↔
      G.IsMatching M ∧ ∀ M' : L ≃. R, G.IsMatching M' → G.socialWelfare M' ≤ G.socialWelfare M :=
  Iff.rfl

/-- Every two optimal matchings achieve the same social welfare. -/
theorem IsOptimalMatching.socialWelfare_eq {G : PreferenceGraph L R} [Fintype L] {M₁ M₂ : L ≃. R}
    (h₁ : G.IsOptimalMatching M₁) (h₂ : G.IsOptimalMatching M₂) :
    G.socialWelfare M₁ = G.socialWelfare M₂ :=
  le_antisymm (h₂.2 M₁ h₁.1) (h₁.2 M₂ h₂.1)

/-- Every finite preference graph admits a social-welfare optimal matching. -/
theorem exists_isOptimalMatching [Fintype L] [Finite R] :
    ∃ M : L ≃. R, G.IsOptimalMatching M := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  have hfin : Finite (L ≃. R) :=
    Finite.of_injective (fun M : L ≃. R => (M : L → Option R)) fun _ _ h =>
      PEquiv.ext (congrFun h)
  let _ : Fintype (L ≃. R) := Fintype.ofFinite (L ≃. R)
  let S : Finset (L ≃. R) := Finset.univ.filter (fun M => G.IsMatching M)
  have hne : S.Nonempty := ⟨⊥, by simp [S, G.isMatching_bot]⟩
  obtain ⟨M, hMS, hmax⟩ := Finset.exists_max_image S G.socialWelfare hne
  refine ⟨M, (Finset.mem_filter.mp hMS).2, fun M' hM' => ?_⟩
  exact hmax M' (Finset.mem_filter.mpr ⟨Finset.mem_univ M', hM'⟩)

/-- If `G` has at least one compatible edge, every optimal matching has strictly positive social
welfare (`main.tex:399`). -/
theorem IsOptimalMatching.socialWelfare_pos {G : PreferenceGraph L R} [Fintype L] {M : L ≃. R}
    (hM : G.IsOptimalMatching M) (hE : G.NonemptyEdges) : 0 < G.socialWelfare M := by
  classical
  obtain ⟨i, j, hcomp⟩ := hE
  have hpos : 0 < G.v i j + G.w j i :=
    add_pos (G.isCompatible_iff_pos.mp hcomp).1 (G.isCompatible_iff_pos.mp hcomp).2
  calc
    0 < G.v i j + G.w j i := hpos
    _ = G.socialWelfare (PEquiv.single i j) := (G.socialWelfare_single i j).symm
    _ ≤ G.socialWelfare M := hM.2 (PEquiv.single i j) (G.isMatching_single hcomp)

/-- **Definition 2 ($\gamma$-efficiency, `main.tex:344-346`)**: matching `M` is $\gamma$-efficient
if $SW(M) = \gamma \cdot SW(M^*)$ for every optimal matching $M^*$. -/
def IsGammaEfficient [Fintype L] (γ : ℝ) (M : L ≃. R) : Prop :=
  G.IsMatching M ∧ ∀ Mopt : L ≃. R, G.IsOptimalMatching Mopt →
    G.socialWelfare M = γ * G.socialWelfare Mopt

/-- Characterization of `IsGammaEfficient`. -/
theorem isGammaEfficient_iff [Fintype L] {γ : ℝ} {M : L ≃. R} :
    G.IsGammaEfficient γ M ↔
      G.IsMatching M ∧ ∀ Mopt : L ≃. R, G.IsOptimalMatching Mopt →
        G.socialWelfare M = γ * G.socialWelfare Mopt :=
  Iff.rfl

/-- A matching `M` is at least $\gamma$-efficient if $SW(M) \ge \gamma \cdot SW(M^*)$ for every
optimal matching $M^*$ (`main.tex:362`). -/
def IsAtLeastGammaEfficient [Fintype L] (γ : ℝ) (M : L ≃. R) : Prop :=
  G.IsMatching M ∧ ∀ Mopt : L ≃. R, G.IsOptimalMatching Mopt →
    γ * G.socialWelfare Mopt ≤ G.socialWelfare M

/-- Characterization of `IsAtLeastGammaEfficient`. -/
theorem isAtLeastGammaEfficient_iff [Fintype L] {γ : ℝ} {M : L ≃. R} :
    G.IsAtLeastGammaEfficient γ M ↔
      G.IsMatching M ∧ ∀ Mopt : L ≃. R, G.IsOptimalMatching Mopt →
        γ * G.socialWelfare Mopt ≤ G.socialWelfare M :=
  Iff.rfl

/-- Every optimal matching is $1$-efficient. -/
theorem IsOptimalMatching.isGammaEfficient_one {G : PreferenceGraph L R} [Fintype L] {M : L ≃. R}
    (hM : G.IsOptimalMatching M) : G.IsGammaEfficient 1 M :=
  ⟨hM.1, fun M' hM' => by rw [one_mul, hM.socialWelfare_eq hM']⟩

/-- A $\gamma$-efficient matching is at least $\gamma$-efficient. -/
theorem IsGammaEfficient.isAtLeastGammaEfficient {G : PreferenceGraph L R} [Fintype L] {γ : ℝ}
    {M : L ≃. R} (hM : G.IsGammaEfficient γ M) : G.IsAtLeastGammaEfficient γ M :=
  ⟨hM.1, fun Mopt hMopt => (hM.2 Mopt hMopt).ge⟩

/-- Valuations of `G` are $\mu$-bounded ($\mu \in (0, 1]$) if
$\mu w_{ji} \le v_{ij} \le w_{ji} / \mu$ for every compatible pair `(i, j)`
(`main.tex:352-353`). -/
def IsMuBounded (μ : ℝ) : Prop :=
  ∀ i j, G.IsCompatible i j → μ * G.w j i ≤ G.v i j ∧ G.v i j ≤ G.w j i / μ

/-- Characterization of `IsMuBounded`. -/
theorem isMuBounded_iff {μ : ℝ} :
    G.IsMuBounded μ ↔
      ∀ i j, G.IsCompatible i j → μ * G.w j i ≤ G.v i j ∧ G.v i j ≤ G.w j i / μ :=
  Iff.rfl

/-- For a $\mu$-bounded preference graph with $\mu > 0$, `w j i ≤ v i j / μ` on every compatible
pair. -/
theorem IsMuBounded.w_le_v_div {G : PreferenceGraph L R} {μ : ℝ} (hμ : 0 < μ)
    (hb : G.IsMuBounded μ) {i : L} {j : R} (hcomp : G.IsCompatible i j) :
    G.w j i ≤ G.v i j / μ := by
  rw [le_div_iff₀ hμ, mul_comm]
  exact (hb i j hcomp).1

/-- For a $\mu$-bounded preference graph with $\mu > 0$, `v i j + w j i ≤ ((μ + 1) / μ) * v i j`
on every compatible pair. -/
theorem IsMuBounded.sum_le_mul_v {G : PreferenceGraph L R} {μ : ℝ} (hμ : 0 < μ)
    (hb : G.IsMuBounded μ) {i : L} {j : R} (hcomp : G.IsCompatible i j) :
    G.v i j + G.w j i ≤ (μ + 1) / μ * G.v i j := by
  have hw := hb.w_le_v_div hμ hcomp
  have h1 : (μ + 1) / μ * G.v i j = G.v i j + G.v i j / μ := by
    field_simp [hμ.ne']
  linarith

/-- For a $\mu$-bounded preference graph with $\mu > 0$, `v i j + w j i ≤ ((μ + 1) / μ) * w j i`
on every compatible pair. -/
theorem IsMuBounded.sum_le_mul_w {G : PreferenceGraph L R} {μ : ℝ} (hμ : 0 < μ)
    (hb : G.IsMuBounded μ) {i : L} {j : R} (hcomp : G.IsCompatible i j) :
    G.v i j + G.w j i ≤ (μ + 1) / μ * G.w j i := by
  have hv := (hb i j hcomp).2
  have h1 : (μ + 1) / μ * G.w j i = G.w j i / μ + G.w j i := by
    field_simp [hμ.ne']
    ring
  linarith

end PreferenceGraph

end Papers.arxiv_2607_17949
