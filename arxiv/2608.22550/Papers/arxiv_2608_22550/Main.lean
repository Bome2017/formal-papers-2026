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
public import Papers.arxiv_2608_22550.Construction

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Basic.Countable.Defs
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Covering-Family Assembly, Theorem, and Invariants

This module completes the formalization of *On the directions occurring in lattice-line coverings
of the integer plane* (`arXiv:2608.22550`), assembling the recursive construction into the valid
covering family `coveringFamily`, proving the main density theorem (`thm:main`) in both
`AddCircle Real.pi` and `[0, π)` metric forms, verifying the nesting illustration (`fig:nesting`),
proving order-transversality of dense sequences in `[0, π)` (`rem:order-transverse`), and
formalizing the `stageOf` and `hitOf` invariants.

## Main declarations

- `stageLevel`, `coveringFamilyOf`, `coveringFamily`, `stageLine_subset_claims`,
  `mem_claims_exists_line`, `mem_coveringFamilyOf_dir_eq`, `coveringFamilyOf_isCovering`,
  `coveringFamilyOf_isValid`, `coveringFamilyOf_realizedDirections_dense`: assembly of the
  covering family and verification of covering, validity, and direction density (`thm:main`).
- `main_theorem`, `main_theorem_metric`: existence of a valid covering family whose realized
  directions are dense in `AddCircle Real.pi` (`thm:main`, `eq:RP-metric`).
- `nesting_example_fig`: two-stage worked illustration of the reservation rule (`fig:nesting`).
- `not_dense_Ico_of_strictMono`, `not_dense_Ico_of_strictAnti`: strictly monotone sequences in
  `[0, π)` cannot have dense image in `AddCircle Real.pi` (`rem:order-transverse`).
- `existsUnique_stageOf`, `stageOf`, `stageOf_spec`, `exists_coveringFamily_enum`, `hitOf`,
  `hitOf_mem`, `hitOf_min`, `hitOf_spec`: unique stage index and minimum hitting-line index
  invariants.

## Source correspondence

- `thm:main`: `stageLevel`, `coveringFamilyOf`, `coveringFamily`, `stageLine_subset_claims`,
  `mem_claims_exists_line`, `mem_coveringFamilyOf_dir_eq`, `coveringFamilyOf_isCovering`,
  `coveringFamilyOf_isValid`, `coveringFamilyOf_realizedDirections_dense`, `main_theorem`.
- `eq:RP-metric`: `main_theorem_metric`.
- `fig:nesting`: `nesting_example_fig`.
- `rem:order-transverse`: `not_dense_Ico_of_strictMono`, `not_dense_Ico_of_strictAnti`.
- Stage and hitting invariants: `existsUnique_stageOf`, `stageOf`, `stageOf_spec`,
  `exists_coveringFamily_enum`, `hitOf`, `hitOf_mem`, `hitOf_min`, `hitOf_spec`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_22550

open scoped Topology

/-! ## Covering-family assembly (`thm:main`) -/

/-- The lattice-line level `c₀ + P * Q * m` at stage `k` for sub-coset residue `(u₀, w₀)`
and line index `m ∈ ℤ`, where `P = n₁ * sAt z k` and `Q = n₂ * tAt z k`
(`eq:splitting-coset-conclusion`). -/
noncomputable def stageLevel (z : ℕ → ℤ × ℤ) (k : ℕ) (u₀ w₀ m : ℤ) : ℤ :=
  (((stateSeq z k).n₂ * tAt z k) * ((stateSeq z k).x₀ + (stateSeq z k).n₁ * u₀) -
    ((stateSeq z k).n₁ * sAt z k) * ((stateSeq z k).y₀ + (stateSeq z k).n₂ * w₀)) +
    ((stateSeq z k).n₁ * sAt z k) * ((stateSeq z k).n₂ * tAt z k) * m

theorem stageLevel_def (z : ℕ → ℤ × ℤ) (k : ℕ) (u₀ w₀ m : ℤ) :
    stageLevel z k u₀ w₀ m =
      (((stateSeq z k).n₂ * tAt z k) * ((stateSeq z k).x₀ + (stateSeq z k).n₁ * u₀) -
        ((stateSeq z k).n₁ * sAt z k) * ((stateSeq z k).y₀ + (stateSeq z k).n₂ * w₀)) +
        ((stateSeq z k).n₁ * sAt z k) * ((stateSeq z k).n₂ * tAt z k) * m := by
  rfl

/-- The family of lattice lines produced at all stages `k` by claiming all unreserved
sub-cosets of `stateSeq z k` (`thm:main`). -/
def coveringFamilyOf (z : ℕ → ℤ × ℤ) : Set LatticeLine :=
  {L | ∃ k : ℕ, ∃ u ∈ residueBox (sAt z k) (tAt z k),
    u ≠ resIdx z k (stateSeq z k) (sAt z k) (tAt z k) ∧
    ∃ m : ℤ, L = LatticeLine.mk (achievedDir z k) (stageLevel z k u.1 u.2 m)}

theorem coveringFamilyOf_def (z : ℕ → ℤ × ℤ) :
    coveringFamilyOf z =
      {L | ∃ k : ℕ, ∃ u ∈ residueBox (sAt z k) (tAt z k),
        u ≠ resIdx z k (stateSeq z k) (sAt z k) (tAt z k) ∧
        ∃ m : ℤ, L = LatticeLine.mk (achievedDir z k) (stageLevel z k u.1 u.2 m)} := by
  rfl

@[simp]
theorem mem_coveringFamilyOf_iff (z : ℕ → ℤ × ℤ) (L : LatticeLine) :
    L ∈ coveringFamilyOf z ↔
      ∃ k : ℕ, ∃ u ∈ residueBox (sAt z k) (tAt z k),
        u ≠ resIdx z k (stateSeq z k) (sAt z k) (tAt z k) ∧
        ∃ m : ℤ, L = LatticeLine.mk (achievedDir z k) (stageLevel z k u.1 u.2 m) := by
  rfl

/-- The canonical covering family constructed from the enumeration `zEnum` of `ℤ × ℤ`. -/
def coveringFamily : Set LatticeLine :=
  coveringFamilyOf zEnum

theorem coveringFamily_def : coveringFamily = coveringFamilyOf zEnum := by rfl

private lemma stage_iUnion_lineSet_eq_subCoset (z : ℕ → ℤ × ℤ) (k : ℕ) (u₀ w₀ : ℤ) :
    (⋃ m : ℤ, (LatticeLine.mk (achievedDir z k) (stageLevel z k u₀ w₀ m)).lineSet) =
      subCoset (stateSeq z k).n₁ (stateSeq z k).n₂ (stateSeq z k).x₀ (stateSeq z k).y₀
        (sAt z k) (tAt z k) u₀ w₀ := by
  have hsp := stAt_spec z k
  have hdir : achievedDir z k =
      splittingDir (stateSeq z k).hcop hsp.2.2.2.2.1 hsp.2.2.2.2.2.1 hsp.2.2.2.2.2.2.1 :=
    achievedDir_eq_splittingDir z k
  simp_rw [hdir, stageLevel_def]
  exact splitting_coset_eq (stateSeq z k).hn₁ (stateSeq z k).hn₂ (stateSeq z k).hcop
    hsp.2.2.2.2.1 hsp.2.2.2.2.2.1 hsp.2.2.2.2.2.2.1
    (stateSeq z k).x₀ (stateSeq z k).y₀ u₀ w₀

/-- Every line added at stage `k` has all its lattice points contained in `claimsSeq z k`. -/
theorem stageLine_subset_claims (z : ℕ → ℤ × ℤ) {k : ℕ} {u : ℤ × ℤ}
    (hu : u ∈ residueBox (sAt z k) (tAt z k))
    (hne : u ≠ resIdx z k (stateSeq z k) (sAt z k) (tAt z k)) (m : ℤ) :
    (LatticeLine.mk (achievedDir z k) (stageLevel z k u.1 u.2 m)).lineSet ⊆ claimsSeq z k := by
  intro w hw
  have hsp := stAt_spec z k
  have hsub : w ∈ subCoset (stateSeq z k).n₁ (stateSeq z k).n₂
      (stateSeq z k).x₀ (stateSeq z k).y₀ (sAt z k) (tAt z k) u.1 u.2 := by
    rw [← stage_iUnion_lineSet_eq_subCoset z k u.1 u.2]
    exact Set.mem_iUnion.mpr ⟨m, hw⟩
  refine (mem_claimsSeq_iff z k w).mpr ⟨?_, ?_⟩
  · rw [regionSeq_eq_rank2Coset]
    exact subCoset_subset_rank2Coset _ _ _ _ _ _ _ _ hsub
  · rw [regionSeq_succ_eq_subCoset]
    have hres := resIdx_mem_residueBox z k (stateSeq z k) hsp.2.2.1 hsp.2.2.2.1
    have hdisj := subCoset_disjoint_of_ne (stateSeq z k).hn₁ (stateSeq z k).hn₂
      (stateSeq z k).x₀ (stateSeq z k).y₀ hu hres hne
    exact Set.disjoint_left.mp hdisj hsub

/-- Every lattice point in `claimsSeq z k` lies on some line in `coveringFamilyOf z`. -/
theorem mem_claims_exists_line (z : ℕ → ℤ × ℤ) {k : ℕ} {w : ℤ × ℤ} (hw : w ∈ claimsSeq z k) :
    ∃ L ∈ coveringFamilyOf z, w ∈ L.lineSet := by
  have hsp := stAt_spec z k
  obtain ⟨hwk, hw1⟩ := (mem_claimsSeq_iff z k w).mp hw
  rw [regionSeq_eq_rank2Coset] at hwk
  obtain ⟨u, ⟨hu_box, hu_sub⟩, -⟩ := splitting_partition_unique
    (stateSeq z k).hn₁ (stateSeq z k).hn₂ hsp.1 hsp.2.1
    (stateSeq z k).x₀ (stateSeq z k).y₀ w hwk
  have hne : u ≠ resIdx z k (stateSeq z k) (sAt z k) (tAt z k) := by
    intro heq
    apply hw1
    rw [regionSeq_succ_eq_subCoset, ← heq]
    exact hu_sub
  rw [← stage_iUnion_lineSet_eq_subCoset z k u.1 u.2, Set.mem_iUnion] at hu_sub
  obtain ⟨m, hm⟩ := hu_sub
  refine ⟨LatticeLine.mk (achievedDir z k) (stageLevel z k u.1 u.2 m), ?_, hm⟩
  exact (mem_coveringFamilyOf_iff z _).mpr ⟨k, u, hu_box, hne, m, rfl⟩

/-- Every line in `coveringFamilyOf z` has direction equal to `achievedDir z k` for some
stage `k`. -/
theorem mem_coveringFamilyOf_dir_eq (z : ℕ → ℤ × ℤ) {L : LatticeLine}
    (hL : L ∈ coveringFamilyOf z) :
    ∃ k : ℕ, L.d = achievedDir z k := by
  rcases (mem_coveringFamilyOf_iff z L).mp hL with ⟨k, -, -, -, -, -, rfl⟩
  exact ⟨k, rfl⟩

/-- When `z` surjects onto `ℤ × ℤ`, `coveringFamilyOf z` covers `ℤ × ℤ` (`thm:main`). -/
theorem coveringFamilyOf_isCovering (z : ℕ → ℤ × ℤ) (hz : Function.Surjective z) :
    IsCoveringFamily (coveringFamilyOf z) := by
  rw [isCoveringFamily_iff]
  intro w
  have hw : w ∈ ⋃ k : ℕ, claimsSeq z k := by
    rw [coverage_eq_univ z hz]
    exact Set.mem_univ w
  obtain ⟨k, hwk⟩ := Set.mem_iUnion.mp hw
  exact mem_claims_exists_line z hwk

/-- When `z` surjects onto `ℤ × ℤ`, `coveringFamilyOf z` is a valid covering family
(`thm:main`). -/
theorem coveringFamilyOf_isValid (z : ℕ → ℤ × ℤ) (hz : Function.Surjective z) :
    IsValidCoveringFamily (coveringFamilyOf z) := by
  rw [isValidCoveringFamily_iff]
  refine ⟨coveringFamilyOf_isCovering z hz, ?_⟩
  intro L₁ hL₁ L₂ hL₂ hdir
  rcases (mem_coveringFamilyOf_iff z L₁).mp hL₁ with ⟨k₁, u₁, hu₁, hne₁, m₁, rfl⟩
  rcases (mem_coveringFamilyOf_iff z L₂).mp hL₂ with ⟨k₂, u₂, hu₂, hne₂, m₂, rfl⟩
  have hsub₁ := stageLine_subset_claims z hu₁ hne₁ m₁
  have hsub₂ := stageLine_subset_claims z hu₂ hne₂ m₂
  rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
  · exact Set.disjoint_of_subset hsub₁ hsub₂ (claims_disjoint z hlt)
  · rw [heq] at hdir
    exact False.elim (hdir (sameDirection_refl _))
  · exact Set.disjoint_of_subset hsub₁ hsub₂ (claims_disjoint z hgt).symm

/-- For every `z : ℕ → ℤ × ℤ`, the directions realized in `coveringFamilyOf z` are dense in
`AddCircle Real.pi` (`thm:main`). -/
theorem coveringFamilyOf_realizedDirections_dense (z : ℕ → ℤ × ℤ) :
    Dense (realizedDirections (coveringFamilyOf z)) := by
  rw [Metric.dense_iff]
  intro θ ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
  have htail : Dense (Set.range fun j : ℕ ↦ targetAngle (N + j)) :=
    dense_tail_range_addCircle targetAngle dense_range_targetAngle N
  obtain ⟨y, hy_ball, ⟨j, hj⟩⟩ :=
    Metric.dense_iff.mp htail θ (ε / 2) (half_pos hε)
  set k : ℕ := N + j
  have hsp := stAt_spec z k
  have hbox : 4 ≤ (residueBox (sAt z k) (tAt z k)).card :=
    four_le_card_residueBox hsp.2.2.1 hsp.2.2.2.1
  have hlt1 : 1 < (residueBox (sAt z k) (tAt z k)).card := by omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hlt1
  have hmem_dir : dirAngle (achievedDir z k) ∈ realizedDirections (coveringFamilyOf z) := by
    rw [mem_realizedDirections_iff]
    by_cases hur : u = resIdx z k (stateSeq z k) (sAt z k) (tAt z k)
    · have hvr : v ≠ resIdx z k (stateSeq z k) (sAt z k) (tAt z k) := by
        rw [← hur]; exact huv.symm
      refine ⟨LatticeLine.mk (achievedDir z k) (stageLevel z k v.1 v.2 0), ?_, rfl⟩
      exact (mem_coveringFamilyOf_iff z _).mpr ⟨k, v, hv, hvr, 0, rfl⟩
    · refine ⟨LatticeLine.mk (achievedDir z k) (stageLevel z k u.1 u.2 0), ?_, rfl⟩
      exact (mem_coveringFamilyOf_iff z _).mpr ⟨k, u, hu, hur, 0, rfl⟩
  refine ⟨dirAngle (achievedDir z k), ?_, hmem_dir⟩
  rw [Metric.mem_ball] at hy_ball ⊢
  have hdist₁ : dist (dirAngle (achievedDir z k)) (targetAngle k) < ε / 2 := by
    have hk_le : ((N : ℝ) + 1) ≤ ((k : ℝ) + 1) := by
      have : N ≤ k := Nat.le_add_right N j
      exact_mod_cast Nat.add_le_add_right this 1
    have hdiv : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hk_le
    exact lt_of_lt_of_le hsp.2.2.2.2.2.2.2 (hdiv.trans hN.le)
  have hdist₂ : dist (targetAngle k) θ < ε / 2 := by
    dsimp only at hj
    dsimp [k]
    rw [hj]
    exact hy_ball
  calc dist (dirAngle (achievedDir z k)) θ
      ≤ dist (dirAngle (achievedDir z k)) (targetAngle k) + dist (targetAngle k) θ :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdist₁ hdist₂
    _ = ε := add_halves ε

/-- The canonical covering family `coveringFamily` is a valid covering family (`thm:main`). -/
theorem coveringFamily_isValid : IsValidCoveringFamily coveringFamily :=
  coveringFamilyOf_isValid zEnum zEnum_surjective

/-- The realized directions of `coveringFamily` are dense in `AddCircle Real.pi` (`thm:main`). -/
theorem coveringFamily_realizedDirections_dense :
    Dense (realizedDirections coveringFamily) :=
  coveringFamilyOf_realizedDirections_dense zEnum

/-- **Main theorem (`thm:main`)**: there exists a valid covering family of lattice lines whose
realized directions are dense in `AddCircle Real.pi`. -/
theorem main_theorem :
    ∃ ℱ : Set LatticeLine, IsValidCoveringFamily ℱ ∧ Dense (realizedDirections ℱ) :=
  ⟨coveringFamily, coveringFamily_isValid, coveringFamily_realizedDirections_dense⟩

/-- **Main theorem in `[0, π)` metric form (`thm:main`, `eq:RP-metric`)**: there exists a valid
covering family whose realized directions approximate every `θ ∈ [0, π)` arbitrarily closely in
`min |α - θ| (π - |α - θ|)`. -/
theorem main_theorem_metric :
    ∃ ℱ : Set LatticeLine, IsValidCoveringFamily ℱ ∧
      ∀ θ ∈ Set.Ico 0 Real.pi, ∀ ε > 0, ∃ L ∈ ℱ, ∃ α ∈ Set.Ico 0 Real.pi,
        (α : AddCircle Real.pi) = dirAngle L.d ∧
          min |α - θ| (Real.pi - |α - θ|) < ε := by
  obtain ⟨ℱ, hval, hdense⟩ := main_theorem
  refine ⟨ℱ, hval, fun θ hθ ε hε ↦ ?_⟩
  obtain ⟨ψ, hball, hψ⟩ := Metric.dense_iff.mp hdense (θ : AddCircle Real.pi) ε hε
  obtain ⟨L, hL, rfl⟩ := (mem_realizedDirections_iff ℱ ψ).mp hψ
  have : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  have hsurj : ((↑) : ℝ → AddCircle Real.pi) '' Set.Ico 0 Real.pi = Set.univ := by
    simpa using AddCircle.coe_image_Ico_eq Real.pi (0 : ℝ)
  have hmem : dirAngle L.d ∈ ((↑) : ℝ → AddCircle Real.pi) '' Set.Ico 0 Real.pi := by
    rw [hsurj]
    exact Set.mem_univ _
  rcases hmem with ⟨α, hα, hαeq⟩
  refine ⟨L, hL, α, hα, hαeq, ?_⟩
  rw [← dist_coe_Ico_pi hα hθ, hαeq]
  exact Metric.mem_ball.mp hball

/-! ## Worked two-stage nesting illustration (`fig:nesting`) -/

/-- Verification of the two-stage nesting example (`fig:nesting`): for `z 0 = (0, 0)` and
`z 1 ∉ subCoset 2 3 0 1 2 3 0 0` with `(s, t) = (2, 3)` at both stages, stage 1 reserves `(0, 1)`
instead of `(0, 0)` giving `R₁ = R(2, 3, 0, 1)`, and stage 2 reserves `(0, 0)` giving
`R₂ = R(4, 9, 0, 1)`. -/
theorem nesting_example_fig (z : ℕ → ℤ × ℤ) (hz0 : z 0 = (0, 0))
    (hz1 : z 1 ∉ subCoset 2 3 0 1 2 3 0 0) :
    let S₁ := stepState z 0 baseState 2 3
      (by decide) (by decide) (by rw [baseState_n₂]; decide)
      (by rw [baseState_n₁]; decide) (by decide)
    let S₂ := stepState z 1 S₁ 2 3
      (by decide) (by decide)
      (by dsimp [S₁]; rw [stepState_n₂, baseState_n₂]; decide)
      (by dsimp [S₁]; rw [stepState_n₁, baseState_n₁]; decide) (by decide)
    resIdx z 0 baseState 2 3 = (0, 1) ∧
    S₁.n₁ = 2 ∧ S₁.n₂ = 3 ∧ S₁.x₀ = 0 ∧ S₁.y₀ = 1 ∧
    S₁.region = rank2Coset 2 3 0 1 ∧
    (0, 0) ∉ S₁.region ∧
    resIdx z 1 S₁ 2 3 = (0, 0) ∧
    S₂.n₁ = 4 ∧ S₂.n₂ = 9 ∧ S₂.x₀ = 0 ∧ S₂.y₀ = 1 ∧
    S₂.region = rank2Coset 4 9 0 1 ∧
    S₂.region ⊆ S₁.region ∧ S₁.region ⊆ baseState.region := by
  intro S₁ S₂
  have h01_box : (0, 1) ∈ residueBox 2 3 := by
    rw [mem_residueBox_iff]
    decide
  have h01_cand : (0, 1) ∈ resCandidates z 0 baseState 2 3 := by
    rw [mem_resCandidates_iff]
    refine ⟨h01_box, ?_⟩
    rw [hz0, mem_subCoset_iff]
    rintro ⟨u, w, _, hy, -, hw⟩
    rw [baseState_y₀, baseState_n₂] at hy
    have hw0 : w = 0 := by omega
    subst hw0
    norm_num [Int.ModEq] at hw
  have h00_not_cand : (0, 0) ∉ resCandidates z 0 baseState 2 3 := by
    rw [mem_resCandidates_iff, not_and_or]
    right
    rw [not_not, hz0, mem_subCoset_iff]
    exact ⟨0, 0, by simp, by simp, Int.ModEq.refl 0, Int.ModEq.refl 0⟩
  have hres1 : resIdx z 0 baseState 2 3 = (0, 1) := by
    have hmem := resIdx_mem_resCandidates z 0 baseState (s := 2) (t := 3)
      (by decide) (by decide)
    have hle1 : toLex (resIdx z 0 baseState 2 3) ≤ toLex (0, 1) :=
      resIdx_le z 0 baseState h01_cand
    have hbox := ((mem_resCandidates_iff z 0 baseState 2 3 _).mp hmem).1
    rw [mem_residueBox_iff] at hbox
    have hne : resIdx z 0 baseState 2 3 ≠ (0, 0) := by
      intro heq
      rw [heq] at hmem
      exact h00_not_cand hmem
    have hle2 : toLex (0, 1) ≤ toLex (resIdx z 0 baseState 2 3) := by
      rcases eq_or_lt_of_le hbox.1.1 with h0 | hpos
      · have h1le : 1 ≤ (resIdx z 0 baseState 2 3).2 := by
          by_contra! hlt
          have hz : (resIdx z 0 baseState 2 3).2 = 0 := by omega
          exact hne (Prod.ext h0.symm hz)
        exact Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨h0, h1le⟩)
      · exact Prod.Lex.toLex_le_toLex.mpr (Or.inl hpos)
    exact toLex.injective (le_antisymm hle1 hle2)
  have hS1_n1 : S₁.n₁ = 2 := by dsimp [S₁]; rw [stepState_n₁, baseState_n₁]; decide
  have hS1_n2 : S₁.n₂ = 3 := by dsimp [S₁]; rw [stepState_n₂, baseState_n₂]; decide
  have hS1_x0 : S₁.x₀ = 0 := by
    dsimp [S₁]; rw [stepState_x₀, baseState_x₀, baseState_n₁, hres1]; decide
  have hS1_y0 : S₁.y₀ = 1 := by
    dsimp [S₁]; rw [stepState_y₀, baseState_y₀, baseState_n₂, hres1]; decide
  have hS1_reg : S₁.region = rank2Coset 2 3 0 1 := by
    rw [CosetState.region_def, hS1_n1, hS1_n2, hS1_x0, hS1_y0]
  have h00_not_S1 : (0, 0) ∉ S₁.region := by
    rw [hS1_reg, mem_rank2Coset_iff]
    intro ⟨_, hy⟩
    norm_num [Int.ModEq] at hy
  have h00_box : (0, 0) ∈ residueBox 2 3 := by
    rw [mem_residueBox_iff]
    decide
  have h00_cand : (0, 0) ∈ resCandidates z 1 S₁ 2 3 := by
    rw [mem_resCandidates_iff]
    refine ⟨h00_box, ?_⟩
    rwa [hS1_n1, hS1_n2, hS1_x0, hS1_y0]
  have hres2 : resIdx z 1 S₁ 2 3 = (0, 0) := by
    have hmem := resIdx_mem_residueBox z 1 S₁ (s := 2) (t := 3) (by decide) (by decide)
    rw [mem_residueBox_iff] at hmem
    have hle1 : toLex (resIdx z 1 S₁ 2 3) ≤ toLex (0, 0) :=
      resIdx_le z 1 S₁ h00_cand
    have hle2 : toLex (0, 0) ≤ toLex (resIdx z 1 S₁ 2 3) := by
      rcases eq_or_lt_of_le hmem.1.1 with h0 | hpos
      · exact Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨h0, hmem.2.1⟩)
      · exact Prod.Lex.toLex_le_toLex.mpr (Or.inl hpos)
    exact toLex.injective (le_antisymm hle1 hle2)
  have hS2_n1 : S₂.n₁ = 4 := by dsimp [S₂]; rw [stepState_n₁, hS1_n1]; decide
  have hS2_n2 : S₂.n₂ = 9 := by dsimp [S₂]; rw [stepState_n₂, hS1_n2]; decide
  have hS2_x0 : S₂.x₀ = 0 := by dsimp [S₂]; rw [stepState_x₀, hS1_x0, hS1_n1, hres2]; decide
  have hS2_y0 : S₂.y₀ = 1 := by dsimp [S₂]; rw [stepState_y₀, hS1_y0, hS1_n2, hres2]; decide
  have hS2_reg : S₂.region = rank2Coset 4 9 0 1 := by
    rw [CosetState.region_def, hS2_n1, hS2_n2, hS2_x0, hS2_y0]
  exact ⟨hres1, hS1_n1, hS1_n2, hS1_x0, hS1_y0, hS1_reg, h00_not_S1, hres2,
    hS2_n1, hS2_n2, hS2_x0, hS2_y0, hS2_reg,
    stepState_region_subset _ _ _ _ _ _ _ _ _ _,
    stepState_region_subset _ _ _ _ _ _ _ _ _ _⟩

/-- Concrete non-vacuity witness for `nesting_example_fig` with `z 1 = (1, 0)`. -/
theorem nesting_example_fig_witness :
    ((1, 0) : ℤ × ℤ) ∉ subCoset 2 3 0 1 2 3 0 0 := by
  rw [subCoset_eq_rank2Coset, mem_rank2Coset_iff]
  intro ⟨hx, _⟩
  norm_num [Int.ModEq] at hx

/-! ## Order transversality (`rem:order-transverse`) -/

/-- A strictly increasing sequence `θ : ℕ → ℝ` taking values in `[0, π)` misses the nonempty
open interval `(θ 0, θ 1)` and fails to have dense image in `AddCircle Real.pi`
(`rem:order-transverse`). -/
theorem not_dense_Ico_of_strictMono {θ : ℕ → ℝ} (hIco : ∀ k, θ k ∈ Set.Ico 0 Real.pi)
    (hmono : StrictMono θ) :
    (Set.Ioo (θ 0) (θ 1)).Nonempty ∧
    Disjoint (Set.range θ) (Set.Ioo (θ 0) (θ 1)) ∧
    ¬ Dense (Set.range fun k ↦ (θ k : AddCircle Real.pi)) := by
  have h01 : θ 0 < θ 1 := hmono Nat.zero_lt_one
  set c : ℝ := (θ 0 + θ 1) / 2
  set r : ℝ := (θ 1 - θ 0) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hc_Ico : c ∈ Set.Ico 0 Real.pi := by
    refine ⟨?_, ?_⟩ <;> dsimp [c] <;> linarith [(hIco 0).1, (hIco 1).1, (hIco 0).2, (hIco 1).2]
  have hc_mem : c ∈ Set.Ioo (θ 0) (θ 1) := by
    dsimp [c]; constructor <;> linarith
  refine ⟨⟨c, hc_mem⟩, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ hk
    rcases k with _ | k
    · exact lt_irrefl _ hk.1
    · have hle : θ 1 ≤ θ (k + 1) := hmono.monotone (Nat.succ_le_succ (Nat.zero_le k))
      linarith [hk.2]
  · intro hdense
    obtain ⟨y, hy_ball, ⟨k, hk⟩⟩ :=
      Metric.dense_iff.mp hdense (c : AddCircle Real.pi) r hr
    rw [Metric.mem_ball, ← hk, dist_coe_Ico_pi (hIco k) hc_Ico] at hy_ball
    have hge1 : r ≤ |θ k - c| := by
      rcases k with _ | k
      · have heq : θ 0 - c = -r := by dsimp [c, r]; ring
        rw [heq, abs_neg, abs_of_pos hr]
      · have hle : θ 1 ≤ θ (k + 1) := hmono.monotone (Nat.succ_le_succ (Nat.zero_le k))
        have hpos : r ≤ θ (k + 1) - c := by dsimp [c, r]; linarith
        exact le_trans hpos (le_abs_self _)
    have hge2 : r ≤ Real.pi - |θ k - c| := by
      have habs : |θ k - c| ≤ Real.pi - r := by
        rw [abs_le]
        dsimp [c, r]
        constructor <;> linarith [(hIco 0).1, (hIco 1).2, (hIco k).1, (hIco k).2]
      linarith
    have hle_min : r ≤ min |θ k - c| (Real.pi - |θ k - c|) := le_min hge1 hge2
    linarith

/-- A strictly decreasing sequence `θ : ℕ → ℝ` taking values in `[0, π)` misses the nonempty
open interval `(θ 1, θ 0)` and fails to have dense image in `AddCircle Real.pi`
(`rem:order-transverse`). -/
theorem not_dense_Ico_of_strictAnti {θ : ℕ → ℝ} (hIco : ∀ k, θ k ∈ Set.Ico 0 Real.pi)
    (hanti : StrictAnti θ) :
    (Set.Ioo (θ 1) (θ 0)).Nonempty ∧
    Disjoint (Set.range θ) (Set.Ioo (θ 1) (θ 0)) ∧
    ¬ Dense (Set.range fun k ↦ (θ k : AddCircle Real.pi)) := by
  have h10 : θ 1 < θ 0 := hanti Nat.zero_lt_one
  set c : ℝ := (θ 1 + θ 0) / 2
  set r : ℝ := (θ 0 - θ 1) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hc_Ico : c ∈ Set.Ico 0 Real.pi := by
    refine ⟨?_, ?_⟩ <;> dsimp [c] <;> linarith [(hIco 0).1, (hIco 1).1, (hIco 0).2, (hIco 1).2]
  have hc_mem : c ∈ Set.Ioo (θ 1) (θ 0) := by
    dsimp [c]; constructor <;> linarith
  refine ⟨⟨c, hc_mem⟩, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ hk
    rcases k with _ | k
    · exact lt_irrefl _ hk.2
    · have hle : θ (k + 1) ≤ θ 1 := hanti.antitone (Nat.succ_le_succ (Nat.zero_le k))
      linarith [hk.1]
  · intro hdense
    obtain ⟨y, hy_ball, ⟨k, hk⟩⟩ :=
      Metric.dense_iff.mp hdense (c : AddCircle Real.pi) r hr
    rw [Metric.mem_ball, ← hk, dist_coe_Ico_pi (hIco k) hc_Ico] at hy_ball
    have hge1 : r ≤ |θ k - c| := by
      rcases k with _ | k
      · have heq : θ 0 - c = r := by dsimp [c, r]; ring
        rw [heq, abs_of_pos hr]
      · have hle : θ (k + 1) ≤ θ 1 := hanti.antitone (Nat.succ_le_succ (Nat.zero_le k))
        have hpos : r ≤ c - θ (k + 1) := by dsimp [c, r]; linarith
        rw [abs_sub_comm]
        exact le_trans hpos (le_abs_self _)
    have hge2 : r ≤ Real.pi - |θ k - c| := by
      have habs : |θ k - c| ≤ Real.pi - r := by
        rw [abs_le]
        dsimp [c, r]
        constructor <;> linarith [(hIco 0).2, (hIco 1).1, (hIco k).1, (hIco k).2]
      linarith
    have hle_min : r ≤ min |θ k - c| (Real.pi - |θ k - c|) := le_min hge1 hge2
    linarith

/-! ## Stage and line-hitting invariants (`stageOf`, `hitOf`) -/

/-- Every lattice point `u ∈ ℤ × ℤ` is claimed at a unique stage `k : ℕ` of the canonical
construction driven by `zEnum`. -/
theorem existsUnique_stageOf (u : ℤ × ℤ) :
    ∃! k : ℕ, u ∈ claimsSeq zEnum k := by
  have hu : u ∈ ⋃ k : ℕ, claimsSeq zEnum k := by
    rw [coverage_eq_univ zEnum zEnum_surjective]
    exact Set.mem_univ u
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hu
  refine ⟨k, hk, fun j hj ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Set.disjoint_left.mp (claims_disjoint zEnum hlt) hj hk
  · exact Set.disjoint_left.mp (claims_disjoint zEnum hgt) hk hj

/-- The unique stage `k` at which `u ∈ ℤ × ℤ` leaves the nested coset chain (`stage(u, v)`). -/
noncomputable def stageOf (u : ℤ × ℤ) : ℕ :=
  Classical.choose (existsUnique_stageOf u).exists

/-- `stageOf u` is the unique stage `k` with `u ∈ claimsSeq zEnum k`. -/
theorem stageOf_spec (u : ℤ × ℤ) :
    u ∈ claimsSeq zEnum (stageOf u) ∧ ∀ k : ℕ, u ∈ claimsSeq zEnum k → k = stageOf u := by
  have hmem : u ∈ claimsSeq zEnum (stageOf u) :=
    Classical.choose_spec (existsUnique_stageOf u).exists
  refine ⟨hmem, fun k hk ↦ ?_⟩
  obtain ⟨m, -, hm⟩ := existsUnique_stageOf u
  exact (hm k hk).trans (hm (stageOf u) hmem).symm

/-- `coveringFamily` is countable and nonempty, hence admits an enumeration `ℕ → LatticeLine`. -/
theorem exists_coveringFamily_enum :
    ∃ lineEnum : ℕ → LatticeLine, Set.range lineEnum = coveringFamily := by
  have hcount_type : Countable LatticeLine := by
    refine Function.Injective.countable
      (f := fun L : LatticeLine ↦ ((L.d.p, L.d.q), L.c)) ?_
    intro L₁ L₂ h
    have hp : L₁.d.p = L₂.d.p := congrArg (fun x ↦ x.1.1) h
    have hq : L₁.d.q = L₂.d.q := congrArg (fun x ↦ x.1.2) h
    have hc : L₁.c = L₂.c := congrArg Prod.snd h
    exact LatticeLine.ext (PrimitiveDir.ext hp hq) hc
  have hcount : coveringFamily.Countable := Set.to_countable coveringFamily
  have hne : coveringFamily.Nonempty := by
    obtain ⟨L, hL, -⟩ :=
      (isCoveringFamily_iff _).mp (coveringFamilyOf_isCovering zEnum zEnum_surjective) (0, 0)
    exact ⟨L, hL⟩
  obtain ⟨lineEnum, heq⟩ := hcount.exists_eq_range hne
  exact ⟨lineEnum, heq.symm⟩

private lemma exists_hitOf (lineEnum : ℕ → LatticeLine)
    (hcov : Set.range lineEnum = coveringFamily) (u : ℤ × ℤ) :
    ∃ j : ℕ, u ∈ (lineEnum j).lineSet := by
  obtain ⟨L, hL, hu⟩ :=
    (isCoveringFamily_iff _).mp (coveringFamilyOf_isCovering zEnum zEnum_surjective) u
  rw [← coveringFamily_def, ← hcov] at hL
  rcases hL with ⟨j, rfl⟩
  exact ⟨j, hu⟩

/-- The minimum index `j : ℕ` in an enumeration `lineEnum` of `coveringFamily` whose line
contains `u ∈ ℤ × ℤ` (`hit(u, v)`). -/
noncomputable def hitOf (lineEnum : ℕ → LatticeLine)
    (hcov : Set.range lineEnum = coveringFamily) (u : ℤ × ℤ) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_hitOf lineEnum hcov u)

/-- The line `lineEnum (hitOf lineEnum hcov u)` contains `u`. -/
theorem hitOf_mem (lineEnum : ℕ → LatticeLine)
    (hcov : Set.range lineEnum = coveringFamily) (u : ℤ × ℤ) :
    u ∈ (lineEnum (hitOf lineEnum hcov u)).lineSet :=
  @Nat.find_spec _ (Classical.decPred _) (exists_hitOf lineEnum hcov u)

/-- `hitOf lineEnum hcov u` is the least index `j` with `u ∈ (lineEnum j).lineSet`. -/
theorem hitOf_min (lineEnum : ℕ → LatticeLine)
    (hcov : Set.range lineEnum = coveringFamily) (u : ℤ × ℤ) {j : ℕ}
    (hj : u ∈ (lineEnum j).lineSet) :
    hitOf lineEnum hcov u ≤ j :=
  @Nat.find_min' _ (Classical.decPred _) (exists_hitOf lineEnum hcov u) j hj

/-- Combined specification of `hitOf` (`hitOf_mem` and `hitOf_min`). -/
theorem hitOf_spec (lineEnum : ℕ → LatticeLine)
    (hcov : Set.range lineEnum = coveringFamily) (u : ℤ × ℤ) :
    u ∈ (lineEnum (hitOf lineEnum hcov u)).lineSet ∧
    ∀ j : ℕ, u ∈ (lineEnum j).lineSet → hitOf lineEnum hcov u ≤ j :=
  ⟨hitOf_mem lineEnum hcov u, fun _ hj ↦ hitOf_min lineEnum hcov u hj⟩

end Papers.arxiv_2608_22550
