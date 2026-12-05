module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sichen Wang, "A Tight Fractional Version of Generalized Tuza's Conjecture", arXiv:2609.35836,
https://arxiv.org/abs/2609.35836. Original paper copyright (c) 2026 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2609_35836/README.md. -/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Papers.arxiv_2609_35836.Basic

import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

/-!
# Fractional Codimension-One Matchings, Transversals, and LP Duality

Fractional $(r - 1)$-transversals ($\tau^*(H)$), fractional $(r - 1)$-matchings ($\nu^*(H)$),
linear programming strong duality $\tau^*(H) = \nu^*(H)$, and the integral–fractional sandwich
$\nu(H) \le \tau^*(H) \le \tau(H)$ on finite $r$-uniform hypergraphs.

## Main declarations

- `Papers.arxiv_2609_35836.IsFracCodimOneTransversal`,
  `Papers.arxiv_2609_35836.fracCodimOneTransversalWeight`,
  `Papers.arxiv_2609_35836.fracCodimOneTransversalNum`: fractional $(r - 1)$-transversals and
  $\tau^*(H)$.
- `Papers.arxiv_2609_35836.IsFracCodimOneMatching`,
  `Papers.arxiv_2609_35836.fracCodimOneMatchingWeight`,
  `Papers.arxiv_2609_35836.fracCodimOneMatchingNum`: fractional $(r - 1)$-matchings and
  $\nu^*(H)$.
- `Papers.arxiv_2609_35836.exists_optimal_fracCodimOneTransversal_and_matching`,
  `Papers.arxiv_2609_35836.fracCodimOneTransversalNum_eq_fracCodimOneMatchingNum`: LP strong
  duality $\tau^*(H) = \nu^*(H)$ via
  `LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible`.
- `Papers.arxiv_2609_35836.codimOneMatchingNum_le_fracCodimOneTransversalNum`,
  `Papers.arxiv_2609_35836.fracCodimOneTransversalNum_le_codimOneTransversalNum`: the
  inequalities $\nu(H) \le \tau^*(H) \le \tau(H)$.

## Source correspondence

- `fractional-tuza.tex` (`arXiv:2609.35836`):
  - Paragraph 2 (lines 35–36): `IsFracCodimOneTransversal`, `fracCodimOneTransversalWeight`,
    `fracCodimOneTransversalNum`, `IsFracCodimOneMatching`, `fracCodimOneMatchingWeight`,
    `fracCodimOneMatchingNum`, `fracCodimOneTransversalNum_eq_fracCodimOneMatchingNum`,
    `codimOneMatchingNum_le_fracCodimOneTransversalNum`,
    `fracCodimOneTransversalNum_le_codimOneTransversalNum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_35836

open Finset
open TauCeti (UniformHypergraph)

section FractionalRelaxation

variable {r : ℕ} {V : Type*}

/-- A weight function `x : Finset V → ℝ` is a **fractional $(r - 1)$-transversal** of `H` if it is
nonnegative on `(r - 1)`-sets and the `(r - 1)`-subsets of every edge of `H` receive total weight
at least `1`. -/
def IsFracCodimOneTransversal (H : UniformHypergraph r V) (x : Finset V → ℝ) : Prop :=
  (∀ s : Finset V, s.card = r - 1 → 0 ≤ x s) ∧
    ∀ e ∈ H.edges, 1 ≤ ∑ s ∈ e.powersetCard (r - 1), x s

/-- Definitional unfolding of `IsFracCodimOneTransversal`. -/
lemma isFracCodimOneTransversal_def (H : UniformHypergraph r V) (x : Finset V → ℝ) :
    IsFracCodimOneTransversal H x ↔
      (∀ s : Finset V, s.card = r - 1 → 0 ≤ x s) ∧
        ∀ e ∈ H.edges, 1 ≤ ∑ s ∈ e.powersetCard (r - 1), x s := Iff.rfl

/-- Characterization of `IsFracCodimOneTransversal`. -/
@[grind =]
theorem isFracCodimOneTransversal_iff {H : UniformHypergraph r V} {x : Finset V → ℝ} :
    IsFracCodimOneTransversal H x ↔
      (∀ s : Finset V, s.card = r - 1 → 0 ≤ x s) ∧
        ∀ e ∈ H.edges, 1 ≤ ∑ s ∈ e.powersetCard (r - 1), x s := Iff.rfl

/-- Every fractional $(r - 1)$-transversal is nonnegative on `(r - 1)`-sets. -/
theorem IsFracCodimOneTransversal.nonneg {H : UniformHypergraph r V} {x : Finset V → ℝ}
    (hx : IsFracCodimOneTransversal H x) {s : Finset V} (hs : s.card = r - 1) : 0 ≤ x s :=
  hx.1 s hs

/-- Every edge receives total weight at least `1` from a fractional $(r - 1)$-transversal. -/
theorem IsFracCodimOneTransversal.one_le_sum {H : UniformHypergraph r V} {x : Finset V → ℝ}
    (hx : IsFracCodimOneTransversal H x) {e : Finset V} (he : e ∈ H.edges) :
    1 ≤ ∑ s ∈ e.powersetCard (r - 1), x s :=
  hx.2 e he

/-- The total weight of `x` over all `(r - 1)`-subsets of `V`. -/
def fracCodimOneTransversalWeight [Fintype V] (r : ℕ) (x : Finset V → ℝ) : ℝ :=
  ∑ s ∈ (univ : Finset V).powersetCard (r - 1), x s

/-- Definitional unfolding of `fracCodimOneTransversalWeight`. -/
lemma fracCodimOneTransversalWeight_def [Fintype V] (r : ℕ) (x : Finset V → ℝ) :
    fracCodimOneTransversalWeight r x =
      ∑ s ∈ (univ : Finset V).powersetCard (r - 1), x s := by rfl

/-- The **fractional $(r - 1)$-transversal number** `τ*(H)`: the minimum total weight of a
fractional $(r - 1)$-transversal of `H`. -/
noncomputable def fracCodimOneTransversalNum [Fintype V] (H : UniformHypergraph r V) : ℝ :=
  sInf (fracCodimOneTransversalWeight r ''
    {x : Finset V → ℝ | IsFracCodimOneTransversal H x})

/-- Definitional unfolding of `fracCodimOneTransversalNum`. -/
lemma fracCodimOneTransversalNum_def [Fintype V] (H : UniformHypergraph r V) :
    fracCodimOneTransversalNum H =
      sInf (fracCodimOneTransversalWeight r ''
        {x : Finset V → ℝ | IsFracCodimOneTransversal H x}) := by rfl

/-- The constant weight `1` is always a fractional $(r - 1)$-transversal. -/
theorem isFracCodimOneTransversal_one (H : UniformHypergraph r V) :
    IsFracCodimOneTransversal H (fun _ ↦ 1) := by
  refine ⟨fun _ _ ↦ zero_le_one, fun e he ↦ ?_⟩
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powersetCard, H.edge_card e he]
  have hpos : 0 < r.choose (r - 1) := Nat.choose_pos (Nat.sub_le r 1)
  exact_mod_cast hpos

/-- Every integral $(r - 1)$-transversal `T` induces a `{0, 1}`-valued fractional
$(r - 1)$-transversal with total weight `T.card`. -/
theorem IsCodimOneTransversal.isFracCodimOneTransversal_indicator [DecidableEq V] [Fintype V]
    {H : UniformHypergraph r V} {T : Finset (Finset V)} (hT : IsCodimOneTransversal H T) :
    IsFracCodimOneTransversal H (fun s ↦ if s ∈ T then 1 else 0) ∧
      fracCodimOneTransversalWeight r (fun s ↦ if s ∈ T then 1 else 0) = (T.card : ℝ) := by
  refine ⟨⟨fun s _ ↦ by dsimp only; split_ifs <;> norm_num, fun e he ↦ ?_⟩, ?_⟩
  · obtain ⟨s, hsT, hse⟩ := hT.exists_subset he
    have hsmem : s ∈ e.powersetCard (r - 1) :=
      Finset.mem_powersetCard.mpr ⟨hse, hT.card_eq hsT⟩
    calc
      (1 : ℝ) = if s ∈ T then 1 else 0 := by simp [hsT]
      _ ≤ ∑ t ∈ e.powersetCard (r - 1), (if t ∈ T then (1 : ℝ) else 0) :=
        Finset.single_le_sum (f := fun t ↦ if t ∈ T then (1 : ℝ) else 0)
          (fun t _ ↦ by split_ifs <;> norm_num) hsmem
  · have hTsub : T ⊆ (univ : Finset V).powersetCard (r - 1) :=
      fun s hsT ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hT.card_eq hsT⟩
    rw [fracCodimOneTransversalWeight_def, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hTsub]
    simp

/-- A weight function `y : Finset V → ℝ` is a **fractional $(r - 1)$-matching** of `H` if it
assigns nonnegative weights to every edge of `H` such that the edges containing any `(r - 1)`-set
have total weight at most `1`. -/
def IsFracCodimOneMatching (H : UniformHypergraph r V) (y : Finset V → ℝ) : Prop :=
  (∀ f ∈ H.edges, 0 ≤ y f) ∧
    ∀ s : Finset V, s.card = r - 1 →
      (let _ := Classical.decPred (s ⊆ ·); ∑ f ∈ H.edges.filter (s ⊆ ·), y f) ≤ 1

/-- Definitional unfolding of `IsFracCodimOneMatching`. -/
lemma isFracCodimOneMatching_def (H : UniformHypergraph r V) (y : Finset V → ℝ) :
    IsFracCodimOneMatching H y ↔
      (∀ f ∈ H.edges, 0 ≤ y f) ∧
        ∀ s : Finset V, s.card = r - 1 →
          (let _ := Classical.decPred (s ⊆ ·); ∑ f ∈ H.edges.filter (s ⊆ ·), y f) ≤ 1 := Iff.rfl

/-- Characterization of `IsFracCodimOneMatching` when vertex equality is decidable. -/
theorem isFracCodimOneMatching_iff_filter [DecidableEq V] {H : UniformHypergraph r V}
    {y : Finset V → ℝ} :
    IsFracCodimOneMatching H y ↔
      (∀ f ∈ H.edges, 0 ≤ y f) ∧
        ∀ s : Finset V, s.card = r - 1 → ∑ f ∈ H.edges.filter (s ⊆ ·), y f ≤ 1 := by
  rw [isFracCodimOneMatching_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun s _ ↦ ?_
  convert Iff.rfl

/-- Every fractional $(r - 1)$-matching assigns nonnegative weight to each edge. -/
theorem IsFracCodimOneMatching.nonneg {H : UniformHypergraph r V} {y : Finset V → ℝ}
    (hy : IsFracCodimOneMatching H y) {f : Finset V} (hf : f ∈ H.edges) : 0 ≤ y f :=
  hy.1 f hf

/-- In any fractional $(r - 1)$-matching `y`, the edges containing a given `(r - 1)`-set `s` have
total weight at most `1`. -/
theorem IsFracCodimOneMatching.sum_filter_le_one [DecidableEq V] {H : UniformHypergraph r V}
    {y : Finset V → ℝ} (hy : IsFracCodimOneMatching H y) {s : Finset V} (hs : s.card = r - 1) :
    ∑ f ∈ H.edges.filter (s ⊆ ·), y f ≤ 1 :=
  (isFracCodimOneMatching_iff_filter.mp hy).2 s hs

/-- The zero weight function is always a fractional $(r - 1)$-matching. -/
@[simp]
theorem isFracCodimOneMatching_zero (H : UniformHypergraph r V) :
    IsFracCodimOneMatching H (fun _ ↦ 0) :=
  ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ by simp⟩

/-- Every integral $(r - 1)$-matching `M` induces a `{0, 1}`-valued fractional $(r - 1)$-matching
of weight `M.card`. -/
theorem IsCodimOneMatching.isFracCodimOneMatching_indicator [DecidableEq V]
    {H : UniformHypergraph r V} {M : Finset (Finset V)} (hM : IsCodimOneMatching H M) :
    IsFracCodimOneMatching H (fun f ↦ if f ∈ M then 1 else 0) ∧
      ∑ f ∈ H.edges, (if f ∈ M then (1 : ℝ) else 0) = (M.card : ℝ) := by
  rw [isFracCodimOneMatching_iff_filter]
  refine ⟨⟨fun _ _ ↦ by split_ifs <;> norm_num, fun s hs ↦ ?_⟩, ?_⟩
  · rw [← Finset.sum_filter, Finset.filter_comm]
    have hinter : H.edges.filter (· ∈ M) = M := by
      ext f
      simp only [Finset.mem_filter]
      exact ⟨fun h ↦ h.2, fun hf ↦ ⟨hM.subset_edges hf, hf⟩⟩
    rw [hinter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hM.card_filter_le_one hs
  · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hM.subset_edges]
    simp

/-- The total weight `y(H) = ∑ f ∈ H.edges, y f` of a fractional $(r - 1)$-matching. -/
def fracCodimOneMatchingWeight (H : UniformHypergraph r V) (y : Finset V → ℝ) : ℝ :=
  ∑ f ∈ H.edges, y f

/-- Definitional unfolding of `fracCodimOneMatchingWeight`. -/
lemma fracCodimOneMatchingWeight_def (H : UniformHypergraph r V) (y : Finset V → ℝ) :
    fracCodimOneMatchingWeight H y = ∑ f ∈ H.edges, y f := by rfl

/-- The **fractional $(r - 1)$-matching number** `ν*(H)`: the supremum of total weights of
fractional $(r - 1)$-matchings of `H`. -/
noncomputable def fracCodimOneMatchingNum (H : UniformHypergraph r V) : ℝ :=
  sSup (fracCodimOneMatchingWeight H '' {y : Finset V → ℝ | IsFracCodimOneMatching H y})

/-- Definitional unfolding of `fracCodimOneMatchingNum`. -/
lemma fracCodimOneMatchingNum_def (H : UniformHypergraph r V) :
    fracCodimOneMatchingNum H =
      sSup (fracCodimOneMatchingWeight H ''
        {y : Finset V → ℝ | IsFracCodimOneMatching H y}) := by rfl

section Duality

variable [Fintype V]

/-- **Weak fractional LP duality**: for any fractional $(r - 1)$-matching `y` and fractional
$(r - 1)$-transversal `x` of `H`, `y(H) ≤ ∑ s, x s`. -/
theorem IsFracCodimOneMatching.weight_le_transversalWeight (H : UniformHypergraph r V)
    {x y : Finset V → ℝ} (hx : IsFracCodimOneTransversal H x) (hy : IsFracCodimOneMatching H y) :
    fracCodimOneMatchingWeight H y ≤ fracCodimOneTransversalWeight r x := by
  classical
  let S : Finset (Finset V) := (univ : Finset V).powersetCard (r - 1)
  calc
    fracCodimOneMatchingWeight H y
        = ∑ f ∈ H.edges, y f * 1 := by simp [fracCodimOneMatchingWeight_def]
    _ ≤ ∑ f ∈ H.edges, y f * ∑ s ∈ f.powersetCard (r - 1), x s := by
      refine Finset.sum_le_sum fun f hf ↦ ?_
      exact mul_le_mul_of_nonneg_left (hx.one_le_sum hf) (hy.nonneg hf)
    _ = ∑ f ∈ H.edges, ∑ s ∈ S, (if s ⊆ f then y f * x s else 0) := by
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have hfilt : S.filter (· ⊆ f) = f.powersetCard (r - 1) := by
        ext s
        simp only [Finset.mem_filter, S, Finset.mem_powersetCard]
        exact ⟨fun ⟨⟨_, hcard⟩, hsf⟩ ↦ ⟨hsf, hcard⟩,
          fun ⟨hsf, hcard⟩ ↦ ⟨⟨Finset.subset_univ _, hcard⟩, hsf⟩⟩
      rw [hfilt]
    _ = ∑ s ∈ S, ∑ f ∈ H.edges, (if s ⊆ f then y f * x s else 0) := Finset.sum_comm
    _ = ∑ s ∈ S, (∑ f ∈ H.edges.filter (s ⊆ ·), y f) * x s := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_mul, ← Finset.sum_filter]
    _ ≤ ∑ s ∈ S, 1 * x s := by
      refine Finset.sum_le_sum fun s hs ↦ ?_
      have hscard : s.card = r - 1 := (Finset.mem_powersetCard.mp hs).2
      exact mul_le_mul_of_nonneg_right (hy.sum_filter_le_one hscard) (hx.nonneg hscard)
    _ = fracCodimOneTransversalWeight r x := by
      simp [fracCodimOneTransversalWeight_def, S]

/-- **Strong LP duality for fractional $(r - 1)$-transversals and matchings**: there exist an
optimal fractional $(r - 1)$-transversal `x` and an optimal fractional $(r - 1)$-matching `y`
attaining `τ*(H) = ν*(H)`. -/
theorem exists_optimal_fracCodimOneTransversal_and_matching (H : UniformHypergraph r V) :
    ∃ x y : Finset V → ℝ,
      IsFracCodimOneTransversal H x ∧ IsFracCodimOneMatching H y ∧
        fracCodimOneTransversalWeight r x = fracCodimOneMatchingWeight H y ∧
        fracCodimOneTransversalWeight r x = fracCodimOneTransversalNum H ∧
        fracCodimOneMatchingWeight H y = fracCodimOneMatchingNum H := by
  classical
  let E : Type _ := {f : Finset V // f ∈ H.edges}
  let S : Type _ := {s : Finset V // s ∈ (univ : Finset V).powersetCard (r - 1)}
  let A : Matrix E S ℝ := Matrix.of fun f s ↦ if s.1 ⊆ f.1 then 1 else 0
  let b : E → ℝ := fun _ ↦ 1
  let c : S → ℝ := fun _ ↦ 1
  have hP : ∃ x : S → ℝ, LinearProgramming.IsIneqPrimalFeasible A b x := by
    refine ⟨fun _ ↦ 1, fun f ↦ ?_, fun _ ↦ zero_le_one⟩
    simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_one]
    have hsum_eq : (∑ s : S, if s.1 ⊆ f.1 then (1 : ℝ) else 0) =
        ((f.1.powersetCard (r - 1)).card : ℝ) := by
      rw [Finset.sum_boole]
      congr 1
      refine Finset.card_bij (fun s _ ↦ s.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
      · intro s hs
        rw [Finset.mem_filter] at hs
        exact Finset.mem_powersetCard.mpr ⟨hs.2, (Finset.mem_powersetCard.mp s.2).2⟩
      · intro s hs
        rcases Finset.mem_powersetCard.mp hs with ⟨hsf, hscard⟩
        exact ⟨⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hscard⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsf⟩, rfl⟩
    rw [hsum_eq]
    have h1 : 1 ≤ (f.1.powersetCard (r - 1)).card := by
      rw [Finset.card_powersetCard, H.edge_card f.1 f.2]
      exact Nat.choose_pos (Nat.sub_le r 1)
    exact_mod_cast h1
  have hD : ∃ y : E → ℝ, LinearProgramming.IsIneqDualFeasible A c y :=
    ⟨fun _ ↦ 0, fun _ ↦ by simp [Matrix.mulVec, dotProduct, c], fun _ ↦ le_rfl⟩
  obtain ⟨x₀, y₀, hx₀, hy₀, hEq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP hD
  let x : Finset V → ℝ :=
    fun s ↦ if hs : s ∈ (univ : Finset V).powersetCard (r - 1) then x₀ ⟨s, hs⟩ else 0
  let y : Finset V → ℝ := fun f ↦ if hf : f ∈ H.edges then y₀ ⟨f, hf⟩ else 0
  have hx_eq : ∀ s : S, x s.1 = x₀ s := fun s ↦ by
    dsimp [x]
    split_ifs with h
    · rfl
    · exact absurd s.2 h
  have hy_eq : ∀ f : E, y f.1 = y₀ f := fun f ↦ by
    dsimp [y]
    split_ifs with h
    · rfl
    · exact absurd f.2 h
  have hx_feas : IsFracCodimOneTransversal H x := by
    refine ⟨fun s hs ↦ ?_, fun e he ↦ ?_⟩
    · have hsm : s ∈ (univ : Finset V).powersetCard (r - 1) :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs⟩
      rw [hx_eq ⟨s, hsm⟩]
      exact hx₀.isIneqPrimalFeasible.nonneg ⟨s, hsm⟩
    · have hmul := hx₀.isIneqPrimalFeasible.le_mulVec ⟨e, he⟩
      simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul,
        zero_mul] at hmul
      have hsum : ∑ s ∈ e.powersetCard (r - 1), x s =
          ∑ s : S, if s.1 ⊆ e then x₀ s else 0 := by
        rw [← Finset.sum_filter]
        symm
        refine Finset.sum_bij (fun s _ ↦ s.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ ?_
        · intro s hs
          rw [Finset.mem_filter] at hs
          exact Finset.mem_powersetCard.mpr ⟨hs.2, (Finset.mem_powersetCard.mp s.2).2⟩
        · intro s hs
          rcases Finset.mem_powersetCard.mp hs with ⟨hse, hscard⟩
          exact ⟨⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hscard⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hse⟩, rfl⟩
        · intro s _
          exact (hx_eq s).symm
      linarith
  have hy_feas : IsFracCodimOneMatching H y := by
    rw [isFracCodimOneMatching_iff_filter]
    refine ⟨fun f hf ↦ ?_, fun s hs ↦ ?_⟩
    · rw [hy_eq ⟨f, hf⟩]
      exact hy₀.isIneqDualFeasible.nonneg ⟨f, hf⟩
    · have hsm : s ∈ (univ : Finset V).powersetCard (r - 1) :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs⟩
      have hmul := hy₀.isIneqDualFeasible.le ⟨s, hsm⟩
      simp only [A, c, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        ite_mul, one_mul, zero_mul] at hmul
      have hsum : ∑ f ∈ H.edges.filter (s ⊆ ·), y f =
          ∑ f : E, if s ⊆ f.1 then y₀ f else 0 := by
        symm
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun f _ ↦ f.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ ?_
        · intro f hf
          rw [Finset.mem_filter] at hf
          exact Finset.mem_filter.mpr ⟨f.2, hf.2⟩
        · intro f hf
          rcases Finset.mem_filter.mp hf with ⟨hfH, hsf⟩
          exact ⟨⟨f, hfH⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsf⟩, rfl⟩
        · intro f _
          exact (hy_eq f).symm
      linarith
  have hx_wt : fracCodimOneTransversalWeight r x = c ⬝ᵥ x₀ := by
    rw [fracCodimOneTransversalWeight_def]
    simp only [c, dotProduct, one_mul]
    symm
    refine Finset.sum_bij (fun s _ ↦ s.1) (fun s _ ↦ s.2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun s hs ↦ ⟨⟨s, hs⟩, Finset.mem_univ _, rfl⟩)
      (fun s _ ↦ (hx_eq s).symm)
  have hy_wt : fracCodimOneMatchingWeight H y = b ⬝ᵥ y₀ := by
    rw [fracCodimOneMatchingWeight_def]
    simp only [b, dotProduct, one_mul]
    symm
    refine Finset.sum_bij (fun f _ ↦ f.1) (fun f _ ↦ f.2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun f hf ↦ ⟨⟨f, hf⟩, Finset.mem_univ _, rfl⟩)
      (fun f _ ↦ (hy_eq f).symm)
  have hwt_eq : fracCodimOneTransversalWeight r x = fracCodimOneMatchingWeight H y := by
    rw [hx_wt, hy_wt, hEq]
  have hbdd_trans : BddBelow (fracCodimOneTransversalWeight r ''
      {x : Finset V → ℝ | IsFracCodimOneTransversal H x}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x', hx', rfl⟩
    exact Finset.sum_nonneg fun s hs ↦ hx'.nonneg (Finset.mem_powersetCard.mp hs).2
  have hne_trans : (fracCodimOneTransversalWeight r ''
      {x : Finset V → ℝ | IsFracCodimOneTransversal H x}).Nonempty :=
    ⟨_, _, isFracCodimOneTransversal_one H, rfl⟩
  have hbdd_match : BddAbove (fracCodimOneMatchingWeight H ''
      {y : Finset V → ℝ | IsFracCodimOneMatching H y}) := by
    refine ⟨fracCodimOneTransversalWeight (V := V) r (fun _ ↦ 1), ?_⟩
    rintro _ ⟨y', hy', rfl⟩
    exact hy'.weight_le_transversalWeight H (isFracCodimOneTransversal_one H)
  have hne_match : (fracCodimOneMatchingWeight H ''
      {y : Finset V → ℝ | IsFracCodimOneMatching H y}).Nonempty :=
    ⟨_, _, isFracCodimOneMatching_zero H, rfl⟩
  have hx_opt : fracCodimOneTransversalWeight r x = fracCodimOneTransversalNum H := by
    refine le_antisymm ?_ (csInf_le hbdd_trans ⟨x, hx_feas, rfl⟩)
    refine le_csInf hne_trans ?_
    rintro _ ⟨x', hx', rfl⟩
    rw [hwt_eq]
    exact hy_feas.weight_le_transversalWeight H hx'
  have hy_opt : fracCodimOneMatchingWeight H y = fracCodimOneMatchingNum H := by
    refine le_antisymm (le_csSup hbdd_match ⟨y, hy_feas, rfl⟩) ?_
    refine csSup_le hne_match ?_
    rintro _ ⟨y', hy', rfl⟩
    rw [← hwt_eq]
    exact hy'.weight_le_transversalWeight H hx_feas
  exact ⟨x, y, hx_feas, hy_feas, hwt_eq, hx_opt, hy_opt⟩

/-- **Linear programming duality (`τ*(H) = ν*(H)`)**: the fractional $(r - 1)$-transversal number
equals the maximum total weight of a fractional $(r - 1)$-matching. -/
theorem fracCodimOneTransversalNum_eq_fracCodimOneMatchingNum (H : UniformHypergraph r V) :
    fracCodimOneTransversalNum H = fracCodimOneMatchingNum H := by
  obtain ⟨_, _, _, _, hEq, hx, hy⟩ := exists_optimal_fracCodimOneTransversal_and_matching H
  rw [← hx, ← hy, hEq]

/-- Every fractional $(r - 1)$-matching `y` satisfies `y(H) ≤ τ*(H)`. -/
theorem IsFracCodimOneMatching.weight_le_fracCodimOneTransversalNum {H : UniformHypergraph r V}
    {y : Finset V → ℝ} (hy : IsFracCodimOneMatching H y) :
    fracCodimOneMatchingWeight H y ≤ fracCodimOneTransversalNum H := by
  obtain ⟨x, _, hx_feas, _, _, hx_opt, _⟩ :=
    exists_optimal_fracCodimOneTransversal_and_matching H
  rw [← hx_opt]
  exact hy.weight_le_transversalWeight H hx_feas

/-- Every fractional $(r - 1)$-transversal `x` satisfies `τ*(H) ≤ ∑ s, x s`. -/
theorem fracCodimOneTransversalNum_le_weight {H : UniformHypergraph r V} {x : Finset V → ℝ}
    (hx : IsFracCodimOneTransversal H x) :
    fracCodimOneTransversalNum H ≤ fracCodimOneTransversalWeight r x := by
  obtain ⟨_, y, _, hy_feas, _, _, hy_opt⟩ :=
    exists_optimal_fracCodimOneTransversal_and_matching H
  rw [fracCodimOneTransversalNum_eq_fracCodimOneMatchingNum H, ← hy_opt]
  exact hy_feas.weight_le_transversalWeight H hx

/-- If every fractional $(r - 1)$-matching `y` of `H` satisfies `y(H) ≤ B`, then `τ*(H) ≤ B`. -/
theorem fracCodimOneTransversalNum_le_of_forall_isFracCodimOneMatching
    (H : UniformHypergraph r V) {B : ℝ}
    (hB : ∀ y : Finset V → ℝ, IsFracCodimOneMatching H y → fracCodimOneMatchingWeight H y ≤ B) :
    fracCodimOneTransversalNum H ≤ B := by
  obtain ⟨_, y, _, hy_feas, hEq, hx_opt, _⟩ :=
    exists_optimal_fracCodimOneTransversal_and_matching H
  rw [← hx_opt, hEq]
  exact hB y hy_feas

/-- **Lower bound `ν(H) ≤ τ*(H)`**: the integral $(r - 1)$-matching number is at most `τ*(H)`. -/
theorem codimOneMatchingNum_le_fracCodimOneTransversalNum (H : UniformHypergraph r V) :
    (codimOneMatchingNum H : ℝ) ≤ fracCodimOneTransversalNum H := by
  classical
  obtain ⟨M, hM, hMcard⟩ := exists_isCodimOneMatching_card_eq H
  obtain ⟨hy, hwt⟩ := hM.isFracCodimOneMatching_indicator
  rw [← hMcard, ← hwt]
  exact hy.weight_le_fracCodimOneTransversalNum

/-- **Upper bound `τ*(H) ≤ τ(H)`**: the fractional $(r - 1)$-transversal number is at most the
integral $(r - 1)$-transversal number. -/
theorem fracCodimOneTransversalNum_le_codimOneTransversalNum (H : UniformHypergraph r V) :
    fracCodimOneTransversalNum H ≤ (codimOneTransversalNum H : ℝ) := by
  classical
  obtain ⟨T, hT, hTcard⟩ := exists_isCodimOneTransversal_card_eq H
  obtain ⟨hx, hwt⟩ := hT.isFracCodimOneTransversal_indicator
  rw [← hTcard, ← hwt]
  exact fracCodimOneTransversalNum_le_weight hx

end Duality

end FractionalRelaxation

end Papers.arxiv_2609_35836
