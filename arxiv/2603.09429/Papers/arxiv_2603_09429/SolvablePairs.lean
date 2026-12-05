module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eigil Fjeldgren Rischel, "Convex Duality
   Made Difficult", arXiv:2603.09429 (v1), https://arxiv.org/abs/2603.09429, DOI:
   https://doi.org/10.4204/EPTCS.442.1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09429.StrongDuality

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Solvable Pairs and Open Affine Surjection Descent

This module formalizes the solvable pairs framework from Section 5 (`Definition efr-002T`,
`Proposition efr-002V`, duality symmetry, and the open-map case of `Proposition efr-002W`) of
Eigil Fjeldgren Rischel, *Convex Duality Made Difficult* (`arXiv:2603.09429v1`), under standard
Lean axioms. `IsSolvablePair.of_open_affine_surjection` proves the open-map case directly via
the pushforward `f_! L` (used for the open coordinate projection $\Delta^n \to [0, 1]$ in
`MinimaxSeparating.lean`), while the full `Proposition efr-002W`
(`IsSolvablePair.of_affine_surjection`) without `(hf_open : IsOpenMap f)` is proved in
`MinimaxSeparating.lean` via `Corollary efr-002Y`.

## Main declarations

* `Papers.«arxiv-2603.09429».IsSolvablePair` and
  `Papers.«arxiv-2603.09429».isSolvablePair_symm`: Solvable pairs of topological convex spaces
  (`Definition efr-002T`) and duality symmetry.
* `Papers.«arxiv-2603.09429».isSolvablePair_unitInterval`: Base case $([0, 1], [0, 1])$ proved via
  Brouwer's fixed-point theorem (`Proposition efr-002V`).
* `Papers.«arxiv-2603.09429».isConvexSet_affine_fiber`,
  `Papers.«arxiv-2603.09429».fiberConvexSpace`,
  `Papers.«arxiv-2603.09429».fiberTopConvexSpace`, and
  `Papers.«arxiv-2603.09429».IsSolvablePair.of_open_affine_surjection`: Fiber convex spaces and
  direct pushforward `f_! L` descent for open continuous affine surjections.

## Source correspondence

* Definition `efr-002T` (`convex.tex`, line 212): `IsSolvablePair`.
* Proposition `efr-002V` (`convex.tex`, line 212): `isSolvablePair_unitInterval`.
* Proposition `efr-002W` (`convex.tex`, line 218), open-map case:
  `IsSolvablePair.of_open_affine_surjection` (the full statement
  `IsSolvablePair.of_affine_surjection` without `IsOpenMap f` is proved in
  `MinimaxSeparating.lean`).

## Formalization notes

`IsSolvablePair.of_open_affine_surjection` proves the open-map case of `Proposition efr-002W`
directly via continuity of the pushforward `f_! L` (used for the open coordinate projection
$\Delta^n \to [0, 1]$ in `MinimaxSeparating.lean`), whereas the full `Proposition efr-002W`
(`IsSolvablePair.of_affine_surjection`) without `(hf_open : IsOpenMap f)` is proved in
`MinimaxSeparating.lean` via `Corollary efr-002Y`. The false openness claim in
`convex.tex:224`'s proof is documented in `FormalizationNotes.lean` and `README.md`
(`## Formalization Notes`).
-/

@[expose] public section

open Convexity Filter Topology

namespace Papers.arxiv_2603_09429

open scoped Papers.arxiv_2603_09429

section SolvablePairs

/-- A pair of topological convex spaces $(X, A)$ is *solvable* if every continuous minmax problem
$L : X \times A \to \mathbb{R}$ satisfies strong duality (Definition `efr-002T`). -/
def IsSolvablePair (X A : Type*) [ConvexSpace ℝ X] [TopologicalSpace X]
    [ConvexSpace ℝ A] [TopologicalSpace A] : Prop :=
  ∀ (L : MinmaxProblem X A), Continuous L.payoff → L.HasStrongDuality

/-- Duality symmetry of solvable pairs: $(X, A)$ is solvable iff $(A, X)$ is solvable
(Corollary `efr-002Y`). -/
theorem isSolvablePair_symm {X A : Type*} [ConvexSpace ℝ X] [TopologicalSpace X]
    [ConvexSpace ℝ A] [TopologicalSpace A]
    (h : IsSolvablePair X A) : IsSolvablePair A X := by
  intro L hcont
  have hcont' : Continuous L.flipDual.payoff :=
    continuous_neg.comp (hcont.comp continuous_swap)
  exact L.hasStrongDuality_flipDual_iff.mp (h L.flipDual hcont')

private abbrev UnitInt := Set.Icc (0 : ℝ) 1

private noncomputable def clampUnitInt (t : ℝ) : UnitInt :=
  ⟨max 0 (min 1 t), le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩

private lemma continuous_clampUnitInt : Continuous clampUnitInt :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

private lemma clampUnitInt_fixed (t : UnitInt) (δ : ℝ)
    (h : clampUnitInt (t.1 + δ) = t) :
    (t.1 = 0 ∧ δ ≤ 0) ∨ (t.1 = 1 ∧ 0 ≤ δ) ∨ δ = 0 := by
  have hval : max 0 (min 1 (t.1 + δ)) = t.1 := congrArg Subtype.val h
  rcases lt_trichotomy δ 0 with hneg | rfl | hpos
  · have hlt1 : t.1 + δ < 1 := by linarith [t.2.2]
    rw [min_eq_right hlt1.le] at hval
    rcases le_total (t.1 + δ) 0 with hle0 | hge0
    · rw [max_eq_left hle0] at hval
      exact Or.inl ⟨hval.symm, hneg.le⟩
    · rw [max_eq_right hge0] at hval
      linarith
  · exact Or.inr (Or.inr rfl)
  · have hgt0 : 0 < t.1 + δ := by linarith [t.2.1]
    rcases le_total 1 (t.1 + δ) with hge1 | hle1
    · rw [min_eq_left hge1, max_eq_right zero_le_one] at hval
      exact Or.inr (Or.inl ⟨hval.symm, hpos.le⟩)
    · rw [min_eq_right hle1, max_eq_right hgt0.le] at hval
      linarith

private lemma exists_horizontal_pos_path (L : MinmaxProblem UnitInt UnitInt)
    (hcont : Continuous L.payoff) (hpos_row : ∀ s : UnitInt, ∃ θ : UnitInt, 0 < L.payoff (s, θ)) :
    ∃ γ : C(UnitInt, UnitInt × UnitInt),
      (γ ⟨(0 : ℝ), le_rfl, zero_le_one⟩).1 = ⟨(0 : ℝ), le_rfl, zero_le_one⟩ ∧
      (γ ⟨(1 : ℝ), zero_le_one, le_rfl⟩).1 = ⟨(1 : ℝ), zero_le_one, le_rfl⟩ ∧
      ∀ t : UnitInt, 0 < L.payoff (γ t) := by
  have hopen : ∀ s : UnitInt, ∃ (θ : UnitInt) (δ : ℝ), 0 < δ ∧
      ∀ s' : UnitInt, dist s' s < δ → 0 < L.payoff (s', θ) := by
    intro s
    obtain ⟨θ, hθ⟩ := hpos_row s
    have hcont_s : Continuous fun s' : UnitInt ↦ L.payoff (s', θ) :=
      hcont.comp (continuous_id.prodMk continuous_const)
    have hnhds : {s' : UnitInt | 0 < L.payoff (s', θ)} ∈ nhds s :=
      (isOpen_lt continuous_const hcont_s).mem_nhds hθ
    obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp hnhds
    exact ⟨θ, δ, hδ, fun s' hs' ↦ hball hs'⟩
  choose θ_of δ_of hδ_pos hball_pos using hopen
  obtain ⟨δ₀, hδ₀_pos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun s ↦ Metric.isOpen_ball (x := s) (ε := δ_of s))
    (fun s _ ↦ Set.mem_iUnion.mpr ⟨s, Metric.mem_ball_self (hδ_pos s)⟩)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / δ₀)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    subst hN0
    have : 0 < 1 / δ₀ := div_pos zero_lt_one hδ₀_pos
    linarith
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hstep_lt : 1 / (N : ℝ) < δ₀ := (div_lt_iff₀ hN_real_pos).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ hδ₀_pos).mp hN_gt)
  have hseg_cov : ∀ k : Fin N, ∃ θ : UnitInt, ∀ s : UnitInt,
      (k.1 : ℝ) / N ≤ s.1 → s.1 ≤ ((k.1 + 1 : ℕ) : ℝ) / N → 0 < L.payoff (s, θ) := by
    intro k
    let mid : UnitInt := ⟨((k.1 : ℝ) + 1 / 2) / N, by
      refine div_nonneg (by positivity) hN_real_pos.le, by
      rw [div_le_one hN_real_pos]
      have hk1 : (k.1 + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast k.2
      linarith⟩
    obtain ⟨c, hc⟩ := hleb mid (Set.mem_univ mid)
    refine ⟨θ_of c, fun s hlo hhi ↦ hball_pos c s (hc ?_)⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    have hlo' : (k.1 : ℝ) / N ≤ s.1 := hlo
    have hhi' : s.1 ≤ ((k.1 : ℝ) + 1) / N := by push_cast at hhi; exact hhi
    have hhalf : (1 / 2 : ℝ) / N < δ₀ :=
      lt_of_lt_of_le (div_lt_div_of_pos_right (by norm_num) hN_real_pos) hstep_lt.le
    have hmid1 : ((k.1 : ℝ) + 1 / 2) / N - (k.1 : ℝ) / N = (1 / 2 : ℝ) / N := by ring
    have hmid2 : ((k.1 : ℝ) + 1) / N - ((k.1 : ℝ) + 1 / 2) / N = (1 / 2 : ℝ) / N := by ring
    dsimp [mid]
    constructor <;> linarith
  choose θ_seg hθ_seg using hseg_cov
  -- Join the `N` horizontal segments `[k/N, (k+1)/N] × {θ_seg k}` with vertical segments at `k/N`:
  -- reparametrize `[0, 1]` into `2*N - 1` equal intervals of length `1 / (2*N - 1)`.
  let M : ℕ := 2 * N - 1
  have hM_pos : 0 < M := by omega
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  let f : ℝ → UnitInt × UnitInt := fun t ↦
    let u := t * (M : ℝ)
    let j := min (M - 1) (Nat.floor u)
    let α := max 0 (min 1 (u - (j : ℝ)))
    let k := j / 2
    if hk : k < N then
      if j % 2 = 0 then
        let s_val := ((k : ℝ) + α) / (N : ℝ)
        (⟨max 0 (min 1 s_val), le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩,
          θ_seg ⟨k, hk⟩)
      else
        if hk1 : k + 1 < N then
          let s_val := ((k + 1 : ℝ)) / (N : ℝ)
          let θ₀ := (θ_seg ⟨k, hk⟩).1
          let θ₁ := (θ_seg ⟨k + 1, hk1⟩).1
          let θ_val := (1 - α) * θ₀ + α * θ₁
          (⟨max 0 (min 1 s_val), le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩,
            ⟨max 0 (min 1 θ_val), le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩)
        else
          (⟨1, zero_le_one, le_rfl⟩, θ_seg ⟨N - 1, Nat.sub_lt hN_pos zero_lt_one⟩)
    else
      (⟨1, zero_le_one, le_rfl⟩, θ_seg ⟨N - 1, Nat.sub_lt hN_pos zero_lt_one⟩)
  -- Continuous piecewise-linear interpolation on the `2N - 1` subintervals `[j/M, (j+1)/M]`:
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := by
    have hcov : Set.Icc (0 : ℝ) 1 ⊆
        ⋃ j : Fin M, Set.Icc ((j.1 : ℝ) / M) (((j.1 + 1 : ℕ) : ℝ) / M) := by
      intro t ht
      by_cases ht1 : t = 1
      · subst ht1
        refine Set.mem_iUnion.mpr ⟨⟨M - 1, Nat.sub_lt hM_pos zero_lt_one⟩, ?_, ?_⟩
        · exact div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le M 1) hM_real_pos.le
        · have hM1 : ((M - 1 + 1 : ℕ) : ℝ) = (M : ℝ) := by
            have : M - 1 + 1 = M := Nat.sub_add_cancel hM_pos
            rw [this]
          rw [hM1, div_self hM_real_pos.ne']
      · have ht_lt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
        have hu_nonneg : 0 ≤ t * (M : ℝ) := mul_nonneg ht.1 hM_real_pos.le
        have hu_lt : t * (M : ℝ) < (M : ℝ) := by nlinarith
        have hj_lt : Nat.floor (t * (M : ℝ)) < M :=
          (Nat.floor_lt hu_nonneg).mpr (by exact_mod_cast hu_lt)
        refine Set.mem_iUnion.mpr ⟨⟨Nat.floor (t * (M : ℝ)), hj_lt⟩, ?_, ?_⟩
        · rw [div_le_iff₀ hM_real_pos]
          exact Nat.floor_le hu_nonneg
        · rw [le_div_iff₀ hM_real_pos]
          push_cast
          exact (Nat.lt_floor_add_one (t * (M : ℝ))).le
    have hpiece : ∀ j : Fin M,
        ContinuousOn f (Set.Icc ((j.1 : ℝ) / M) (((j.1 + 1 : ℕ) : ℝ) / M)) := by
      intro j
      have hjM : j.1 < M := j.2
      have hM_def : M = 2 * N - 1 := rfl
      -- On `[j/M, (j+1)/M]`, `f t` agrees with a single explicit affine formula:
      let k := j.1 / 2
      have hk : k < N := by omega
      by_cases heven : j.1 % 2 = 0
      · let g_even : ℝ → UnitInt × UnitInt := fun t ↦
          let α := max 0 (min 1 (t * (M : ℝ) - (j.1 : ℝ)))
          let s_val := ((k : ℝ) + α) / (N : ℝ)
          (⟨max 0 (min 1 s_val), le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩,
            θ_seg ⟨k, hk⟩)
        have hg_cont : Continuous g_even := by
          refine Continuous.prodMk ?_ continuous_const
          refine Continuous.subtype_mk ?_ _
          have hα : Continuous fun t : ℝ ↦ max 0 (min 1 (t * (M : ℝ) - (j.1 : ℝ))) :=
            continuous_const.max (continuous_const.min
              ((continuous_id.mul continuous_const).sub continuous_const))
          exact continuous_const.max (continuous_const.min
            ((continuous_const.add hα).div_const _))
        refine hg_cont.continuousOn.congr fun t ht ↦ ?_
        have hlo : (j.1 : ℝ) ≤ t * (M : ℝ) := (div_le_iff₀ hM_real_pos).mp ht.1
        have hhi : t * (M : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) := (le_div_iff₀ hM_real_pos).mp ht.2
        push_cast at hhi
        rcases eq_or_lt_of_le hhi with heq_end | hlt_end
        · -- Right endpoint `t * M = j + 1`:
          have hfl : Nat.floor (t * (M : ℝ)) = j.1 + 1 := by
            rw [heq_end]
            exact_mod_cast Nat.floor_natCast (j.1 + 1)
          by_cases hj1_eq_M : j.1 + 1 = M
          · have hmin_eq : min (M - 1) (Nat.floor (t * (M : ℝ))) = j.1 := by
              rw [hfl]
              generalize j.1 = jv at hj1_eq_M ⊢
              omega
            dsimp [f, g_even]
            rw [hmin_eq]
            change (if hk' : j.1 / 2 < N then _ else _) = _
            split_ifs with h1 <;> [rfl; exact absurd hk h1]
          · have hj1_lt_M : j.1 + 1 < M := by omega
            have hmin_eq : min (M - 1) (Nat.floor (t * (M : ℝ))) = j.1 + 1 := by
              rw [hfl]
              exact min_eq_right (by omega)
            have hdiv2 : (j.1 + 1) / 2 = k := by omega
            have hmod2 : (j.1 + 1) % 2 ≠ 0 := by omega
            have hk1 : k + 1 < N := by
              have hlt' : j.1 + 1 < 2 * N - 1 := by simpa [hM_def] using hj1_lt_M
              dsimp [k]
              omega
            dsimp [f, g_even]
            rw [hmin_eq, hdiv2]
            simp only [hk, hmod2, hk1, dite_true, ite_false]
            have hα1 : max 0 (min 1 (t * (M : ℝ) - (j.1 : ℝ))) = 1 := by
              rw [heq_end]
              norm_num
            have hα0 : max 0 (min 1 (t * (M : ℝ) - ((j.1 + 1 : ℕ) : ℝ))) = 0 := by
              push_cast
              rw [heq_end]
              norm_num
            rw [hα1, hα0]
            ext <;> simp [min_eq_right (θ_seg ⟨k, hk⟩).2.2,
              max_eq_right (θ_seg ⟨k, hk⟩).2.1]
        · -- Interior / left endpoint `j ≤ t * M < j + 1`:
          have hfl : Nat.floor (t * (M : ℝ)) = j.1 :=
            (Nat.floor_eq_iff (by linarith)).mpr ⟨hlo, by linarith⟩
          have hmin_eq : min (M - 1) (Nat.floor (t * (M : ℝ))) = j.1 := by
            rw [hfl]
            exact min_eq_right (by omega)
          dsimp [f, g_even]
          rw [hmin_eq]
          change (if hk' : j.1 / 2 < N then _ else _) = _
          split_ifs with h1 <;> [rfl; exact absurd hk h1]
      · have hk1 : k + 1 < N := by omega
        let g_odd : ℝ → UnitInt × UnitInt := fun t ↦
          let α := max 0 (min 1 (t * (M : ℝ) - (j.1 : ℝ)))
          let s_val := ((k + 1 : ℝ)) / (N : ℝ)
          let θ₀ := (θ_seg ⟨k, hk⟩).1
          let θ₁ := (θ_seg ⟨k + 1, hk1⟩).1
          let θ_val := (1 - α) * θ₀ + α * θ₁
          (⟨max 0 (min 1 s_val), le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩,
            ⟨max 0 (min 1 θ_val), le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩)
        have hg_cont : Continuous g_odd := by
          have hα : Continuous fun t : ℝ ↦ max 0 (min 1 (t * (M : ℝ) - (j.1 : ℝ))) :=
            continuous_const.max (continuous_const.min
              ((continuous_id.mul continuous_const).sub continuous_const))
          refine Continuous.prodMk continuous_const ?_
          refine Continuous.subtype_mk ?_ _
          exact continuous_const.max (continuous_const.min
            (((continuous_const.sub hα).mul continuous_const).add (hα.mul continuous_const)))
        refine hg_cont.continuousOn.congr fun t ht ↦ ?_
        have hlo : (j.1 : ℝ) ≤ t * (M : ℝ) := (div_le_iff₀ hM_real_pos).mp ht.1
        have hhi : t * (M : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) := (le_div_iff₀ hM_real_pos).mp ht.2
        push_cast at hhi
        rcases eq_or_lt_of_le hhi with heq_end | hlt_end
        · have hfl : Nat.floor (t * (M : ℝ)) = j.1 + 1 := by
            rw [heq_end]
            exact_mod_cast Nat.floor_natCast (j.1 + 1)
          have hmin_eq : min (M - 1) (Nat.floor (t * (M : ℝ))) = j.1 + 1 := by
            rw [hfl]
            exact min_eq_right (by omega)
          have hdiv2 : (j.1 + 1) / 2 = k + 1 := by omega
          have hmod2 : (j.1 + 1) % 2 = 0 := by omega
          dsimp [f, g_odd]
          rw [hmin_eq, hdiv2]
          simp only [hk1, hmod2, dite_true, ite_true]
          have hα1 : max 0 (min 1 (t * (M : ℝ) - (j.1 : ℝ))) = 1 := by
            rw [heq_end]
            norm_num
          have hα0 : max 0 (min 1 (t * (M : ℝ) - ((j.1 + 1 : ℕ) : ℝ))) = 0 := by
            push_cast
            rw [heq_end]
            norm_num
          rw [hα1, hα0]
          ext <;> simp [min_eq_right (θ_seg ⟨k + 1, hk1⟩).2.2,
            max_eq_right (θ_seg ⟨k + 1, hk1⟩).2.1]
        · have hfl : Nat.floor (t * (M : ℝ)) = j.1 :=
            (Nat.floor_eq_iff (by linarith)).mpr ⟨hlo, by linarith⟩
          have hmin_eq : min (M - 1) (Nat.floor (t * (M : ℝ))) = j.1 := by
            rw [hfl]
            exact min_eq_right (by omega)
          dsimp [f, g_odd]
          rw [hmin_eq]
          change (if hk' : j.1 / 2 < N then _ else _) = _
          split_ifs with h1 <;> [rfl; exact absurd hk h1]
    have hprefix : ∀ (m : ℕ) (hm : m ≤ M),
        IsClosed (⋃ (j : Fin M) (_ : j.1 < m), Set.Icc ((j.1 : ℝ) / M) (((j.1 + 1 : ℕ) : ℝ) / M)) ∧
        ContinuousOn f
          (⋃ (j : Fin M) (_ : j.1 < m), Set.Icc ((j.1 : ℝ) / M) (((j.1 + 1 : ℕ) : ℝ) / M)) := by
      intro m
      induction m with
      | zero =>
        intro _
        have hemp : (⋃ (j : Fin M) (_ : j.1 < 0),
            Set.Icc ((j.1 : ℝ) / M) (((j.1 + 1 : ℕ) : ℝ) / M)) = ∅ := by
          ext x
          simp
        rw [hemp]
        exact ⟨isClosed_empty, continuousOn_empty f⟩
      | succ m ih =>
        intro hm
        obtain ⟨hcl_prev, hcont_prev⟩ := ih (Nat.le_of_succ_le hm)
        let jm : Fin M := ⟨m, hm⟩
        have hstep : (⋃ (j : Fin M) (_ : j.1 < m + 1),
            Set.Icc ((j.1 : ℝ) / M) (((j.1 + 1 : ℕ) : ℝ) / M)) =
            (⋃ (j : Fin M) (_ : j.1 < m), Set.Icc ((j.1 : ℝ) / M) (((j.1 + 1 : ℕ) : ℝ) / M)) ∪
              Set.Icc ((jm.1 : ℝ) / M) (((jm.1 + 1 : ℕ) : ℝ) / M) := by
          ext x
          simp only [Set.mem_iUnion, Set.mem_union]
          constructor
          · rintro ⟨j, hj, hx⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · exact Or.inl ⟨j, hlt, hx⟩
            · exact Or.inr hx
          · rintro (⟨j, hj, hx⟩ | hx)
            · exact ⟨j, Nat.lt_succ_of_lt hj, hx⟩
            · exact ⟨jm, Nat.lt_succ_self m, hx⟩
        rw [hstep]
        exact ⟨hcl_prev.union isClosed_Icc,
          hcont_prev.union_of_isClosed (hpiece jm) hcl_prev isClosed_Icc⟩
    have hcov' : Set.Icc (0 : ℝ) 1 ⊆
        ⋃ (j : Fin M) (_ : j.1 < M), Set.Icc ((j.1 : ℝ) / M) (((j.1 + 1 : ℕ) : ℝ) / M) := by
      intro t ht
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov ht)
      exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨j.2, hj⟩⟩
    exact (hprefix M le_rfl).2.mono hcov'
  refine ⟨⟨fun t : UnitInt ↦ f t.1, hf_cont.domRestrict⟩, ?_, ?_, ?_⟩
  · change (f 0).1 = ⟨(0 : ℝ), le_rfl, zero_le_one⟩
    dsimp [f]
    have hfl0 : Nat.floor ((0 : ℝ) * (M : ℝ)) = 0 := by simp
    rw [hfl0, min_eq_right (Nat.zero_le _), Nat.zero_div]
    simp only [hN_pos, dite_true, ite_true]
    apply Subtype.ext
    simp
  · change (f 1).1 = ⟨(1 : ℝ), zero_le_one, le_rfl⟩
    dsimp [f]
    have hfl1 : Nat.floor ((1 : ℝ) * (M : ℝ)) = M := by
      rw [one_mul]
      exact Nat.floor_natCast M
    rw [hfl1, min_eq_left (Nat.sub_le M 1)]
    have hdiv_end : (M - 1) / 2 = N - 1 := by omega
    have hmod_end : (M - 1) % 2 = 0 := by omega
    have hk_end : N - 1 < N := Nat.sub_lt hN_pos zero_lt_one
    rw [hdiv_end]
    simp only [hk_end, hmod_end, dite_true, ite_true]
    apply Subtype.ext
    have hα_end : max 0 (min 1 ((1 : ℝ) * (M : ℝ) - ((M - 1 : ℕ) : ℝ))) = 1 := by
      have hM1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
        rw [Nat.cast_sub hM_pos]
        simp
      rw [one_mul, hM1]
      norm_num
    rw [hα_end]
    have hN_cast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
      rw [Nat.cast_sub hN_pos]
      ring
    simp [hN_cast, div_self hN_real_pos.ne']
  · intro t
    change 0 < L.payoff (f t.1)
    dsimp [f]
    set j := min (M - 1) (Nat.floor (t.1 * (M : ℝ)))
    set α := max 0 (min 1 (t.1 * (M : ℝ) - (j : ℝ)))
    have hα0 : 0 ≤ α := le_max_left 0 _
    have hα1 : α ≤ 1 := max_le zero_le_one (min_le_left 1 _)
    have hj_lt_M : j < M := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hM_pos zero_lt_one)
    have hk : j / 2 < N := by omega
    change 0 < L.payoff (if hk' : j / 2 < N then _ else _)
    simp only [hk, dite_true]
    split_ifs with heven hk1
    · have hs_lo : ((j / 2 : ℕ) : ℝ) / N ≤ ((j / 2 : ℕ) : ℝ) / N + α / N :=
        le_add_of_nonneg_right (div_nonneg hα0 hN_real_pos.le)
      have hs_hi : ((j / 2 : ℕ) : ℝ) / N + α / N ≤ (((j / 2 + 1 : ℕ) : ℝ)) / N := by
        push_cast
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hN_real_pos.le
      have hs_0 : 0 ≤ (((j / 2 : ℕ) : ℝ) + α) / N :=
        div_nonneg (by positivity) hN_real_pos.le
      have hs_1 : (((j / 2 : ℕ) : ℝ) + α) / N ≤ 1 := by
        rw [← add_div] at hs_hi
        exact hs_hi.trans ((div_le_one hN_real_pos).mpr (by exact_mod_cast hk))
      have hs_eq : (⟨max 0 (min 1 ((((j / 2 : ℕ) : ℝ) + α) / N)),
          le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩ : UnitInt) =
          ⟨(((j / 2 : ℕ) : ℝ) + α) / N, hs_0, hs_1⟩ := by
        apply Subtype.ext
        simp [min_eq_right hs_1, max_eq_right hs_0]
      rw [hs_eq]
      refine hθ_seg ⟨j / 2, hk⟩ _ ?_ ?_
      · dsimp; rw [add_div]; exact hs_lo
      · dsimp; rw [add_div]; exact hs_hi
    · let s_pt : UnitInt := ⟨(((j / 2 : ℕ) : ℝ) + 1) / N,
        div_nonneg (by positivity) hN_real_pos.le,
        (div_le_one hN_real_pos).mpr (by exact_mod_cast hk1.le)⟩
      have hs_eq : (⟨max 0 (min 1 ((((j / 2 : ℕ) : ℝ) + 1) / N)),
          le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩ : UnitInt) = s_pt := by
        apply Subtype.ext
        simp [s_pt, min_eq_right s_pt.2.2, max_eq_right s_pt.2.1]
      have hθ0_pos : 0 < L.payoff (s_pt, θ_seg ⟨j / 2, hk⟩) :=
        hθ_seg ⟨j / 2, hk⟩ s_pt
          ((div_le_div_iff_of_pos_right hN_real_pos).mpr (by dsimp; linarith))
          (by dsimp [s_pt]; push_cast; exact le_rfl)
      have hθ1_pos : 0 < L.payoff (s_pt, θ_seg ⟨j / 2 + 1, hk1⟩) :=
        hθ_seg ⟨j / 2 + 1, hk1⟩ s_pt
          (by dsimp [s_pt]; push_cast; exact le_rfl)
          ((div_le_div_iff_of_pos_right hN_real_pos).mpr (by exact_mod_cast Nat.le_add_right _ 1))
      have hθ_comb : (⟨max 0 (min 1 ((1 - α) * (θ_seg ⟨j / 2, hk⟩).1 +
          α * (θ_seg ⟨j / 2 + 1, hk1⟩).1)),
          le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩ : UnitInt) =
          convexCombPair (1 - α) α (sub_nonneg.mpr hα1) hα0 (sub_add_cancel 1 α)
            (θ_seg ⟨j / 2, hk⟩) (θ_seg ⟨j / 2 + 1, hk1⟩) := by
        apply Subtype.ext
        let _ : ConvexSpace ℝ ℝ := ConvexSpace.ofModule
        let _ : IsModuleConvexSpace ℝ ℝ := IsModuleConvexSpace.of_module
        have hval := isAffineMap_subtypeVal (Set.Icc (0 : ℝ) 1)
          (IsConvexSet.of_convexCombPair_mem (K := ℝ) fun a b ha hb hab u hu v hv ↦ by
            rw [convexCombPair_eq_sum]
            exact convex_Icc (0 : ℝ) 1 hu hv ha hb hab)
        rw [hval.map_convexCombPair, convexCombPair_eq_sum]
        simp only [smul_eq_mul]
        have hmem := (convex_Icc (0 : ℝ) 1) (θ_seg ⟨j / 2, hk⟩).2
          (θ_seg ⟨j / 2 + 1, hk1⟩).2 (sub_nonneg.mpr hα1) hα0 (sub_add_cancel 1 α)
        simp only [smul_eq_mul] at hmem
        simp [min_eq_right hmem.2, max_eq_right hmem.1]
      rw [hs_eq, hθ_comb]
      have hconc := (isConcaveFn_iff _).mp (L.concave_right s_pt)
        (θ_seg ⟨j / 2, hk⟩) (θ_seg ⟨j / 2 + 1, hk1⟩)
        (1 - α) (sub_nonneg.mpr hα1) (sub_le_self 1 hα0)
      have h1α : 1 - (1 - α) = α := sub_sub_cancel 1 α
      simp only [h1α] at hconc
      have hpos_comb : 0 < (1 - α) * L.payoff (s_pt, θ_seg ⟨j / 2, hk⟩) +
          α * L.payoff (s_pt, θ_seg ⟨j / 2 + 1, hk1⟩) := by
        rcases eq_or_lt_of_le hα0 with hα_eq | hα_pos
        · rw [← hα_eq]
          simp [hθ0_pos]
        · have hterm2 : 0 < α * L.payoff (s_pt, θ_seg ⟨j / 2 + 1, hk1⟩) :=
            mul_pos hα_pos hθ1_pos
          have hterm1 : 0 ≤ (1 - α) * L.payoff (s_pt, θ_seg ⟨j / 2, hk⟩) :=
            mul_nonneg (sub_nonneg.mpr hα1) hθ0_pos.le
          linarith
      exact lt_of_lt_of_le hpos_comb hconc
    · omega

/-- **Proposition `efr-002V`**: The pair $([0, 1], [0, 1])$ is solvable. -/
theorem isSolvablePair_unitInterval :
    IsSolvablePair (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) := by
  intro L hcont
  by_contra hnot
  have hlt : L.dualOptVal < L.primalOptVal :=
    lt_of_le_of_ne L.weak_duality (Ne.symm hnot)
  obtain ⟨m_min, _, hm_ge⟩ :=
    isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  obtain ⟨M_max, _, hM_le⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
  have hdual_ne_bot : L.dualOptVal ≠ ⊥ := by
    have h0 : (L.payoff m_min : EReal) ≤ L.dualVal ⟨(0 : ℝ), le_rfl, zero_le_one⟩ :=
      le_iInf fun s ↦ EReal.coe_le_coe_iff.mpr (hm_ge (Set.mem_univ _))
    exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _)
      (h0.trans (le_iSup (fun θ ↦ L.dualVal θ) ⟨(0 : ℝ), le_rfl, zero_le_one⟩)))
  have hprimal_ne_top : L.primalOptVal ≠ ⊤ := by
    have h0 : L.primalVal ⟨(0 : ℝ), le_rfl, zero_le_one⟩ ≤ (L.payoff M_max : EReal) :=
      iSup_le fun θ ↦ EReal.coe_le_coe_iff.mpr (hM_le (Set.mem_univ _))
    exact ne_of_lt (lt_of_le_of_lt
      ((iInf_le (fun s ↦ L.primalVal s) ⟨(0 : ℝ), le_rfl, zero_le_one⟩).trans h0)
      (EReal.coe_lt_top _))
  have hdual_ne_top : L.dualOptVal ≠ ⊤ := ne_of_lt (lt_of_lt_of_le hlt (le_top))
  have hprimal_ne_bot : L.primalOptVal ≠ ⊥ := ne_of_gt (lt_of_le_of_lt bot_le hlt)
  lift L.dualOptVal to ℝ using ⟨hdual_ne_top, hdual_ne_bot⟩ with d_val hd_val
  lift L.primalOptVal to ℝ using ⟨hprimal_ne_top, hprimal_ne_bot⟩ with p_val hp_val
  have hdp : d_val < p_val := by exact_mod_cast hlt
  let c : ℝ := -(d_val + p_val) / 2
  let L' := L.addConst c
  have hcont' : Continuous L'.payoff := hcont.add continuous_const
  have hdual' : L'.dualOptVal < 0 := by
    rw [L.addConst_dualOptVal c, ← hd_val]
    have : d_val + c < 0 := by dsimp [c]; linarith
    exact_mod_cast this
  have hprimal' : (0 : EReal) < L'.primalOptVal := by
    rw [L.addConst_primalOptVal c, ← hp_val]
    have : 0 < p_val + c := by dsimp [c]; linarith
    exact_mod_cast this
  have hpos_row : ∀ s : UnitInt, ∃ θ : UnitInt, 0 < L'.payoff (s, θ) := by
    intro s
    by_contra! hall
    have hle0 : L'.primalVal s ≤ 0 := iSup_le fun θ ↦ by exact_mod_cast hall θ
    have hle' : L'.primalOptVal ≤ 0 := (iInf_le (fun s' ↦ L'.primalVal s') s).trans hle0
    exact not_lt_of_ge hle' hprimal'
  have hneg_col : ∀ θ : UnitInt, ∃ s : UnitInt, 0 < L'.flipDual.payoff (θ, s) := by
    intro θ
    by_contra! hall
    have hge0 : (0 : EReal) ≤ L'.dualVal θ := le_iInf fun s ↦ by
      have hs : 0 ≤ L'.payoff (s, θ) := by
        have h := hall s
        rw [MinmaxProblem.flipDual_payoff] at h
        linarith
      exact_mod_cast hs
    have hge' : (0 : EReal) ≤ L'.dualOptVal := hge0.trans (le_iSup (fun θ' ↦ L'.dualVal θ') θ)
    exact not_lt_of_ge hge' hdual'
  obtain ⟨γ₁, hγ₁_0, hγ₁_1, hγ₁_pos⟩ := exists_horizontal_pos_path L' hcont' hpos_row
  have hcont_dual' : Continuous L'.flipDual.payoff :=
    continuous_neg.comp (hcont'.comp continuous_swap)
  obtain ⟨γ₂, hγ₂_0, hγ₂_1, hγ₂_pos⟩ :=
    exists_horizontal_pos_path L'.flipDual hcont_dual' hneg_col
  let box : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hbox_comp : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have hbox_conv : Convex ℝ box := (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)
  have hbox_ne : box.Nonempty := ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  let Φ : C(box, box) :=
    { toFun := fun p ↦
        let t : UnitInt := ⟨p.1.1, p.2.1⟩
        let u : UnitInt := ⟨p.1.2, p.2.2⟩
        let t' := clampUnitInt (t.1 + ((γ₂ u).2.1 - (γ₁ t).1.1))
        let u' := clampUnitInt (u.1 + ((γ₁ t).2.1 - (γ₂ u).1.1))
        ⟨(t'.1, u'.1), t'.2, u'.2⟩
      continuous_toFun := by
        have ht_cont : Continuous fun p : box ↦ (⟨p.1.1, p.2.1⟩ : UnitInt) :=
          (continuous_fst.comp continuous_subtype_val).subtype_mk _
        have hu_cont : Continuous fun p : box ↦ (⟨p.1.2, p.2.2⟩ : UnitInt) :=
          (continuous_snd.comp continuous_subtype_val).subtype_mk _
        refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
        · refine continuous_subtype_val.comp (continuous_clampUnitInt.comp ?_)
          exact (continuous_subtype_val.comp ht_cont).add
            ((continuous_subtype_val.comp (continuous_snd.comp (γ₂.continuous.comp hu_cont))).sub
              (continuous_subtype_val.comp (continuous_fst.comp (γ₁.continuous.comp ht_cont))))
        · refine continuous_subtype_val.comp (continuous_clampUnitInt.comp ?_)
          exact (continuous_subtype_val.comp hu_cont).add
            ((continuous_subtype_val.comp (continuous_snd.comp (γ₁.continuous.comp ht_cont))).sub
              (continuous_subtype_val.comp (continuous_fst.comp (γ₂.continuous.comp hu_cont)))) }
  obtain ⟨pStar, hpStar⟩ := TauCeti.brouwerFixedPoint_compactConvex hbox_comp hbox_conv hbox_ne Φ
  let tStar : UnitInt := ⟨pStar.1.1, pStar.2.1⟩
  let uStar : UnitInt := ⟨pStar.1.2, pStar.2.2⟩
  have hfix1 : clampUnitInt (tStar.1 + ((γ₂ uStar).2.1 - (γ₁ tStar).1.1)) = tStar := by
    apply Subtype.ext
    exact congrArg (fun q : box ↦ q.1.1) hpStar
  have hfix2 : clampUnitInt (uStar.1 + ((γ₁ tStar).2.1 - (γ₂ uStar).1.1)) = uStar := by
    apply Subtype.ext
    exact congrArg (fun q : box ↦ q.1.2) hpStar
  have heq_fst : (γ₁ tStar).1 = (γ₂ uStar).2 := by
    apply Subtype.ext
    rcases clampUnitInt_fixed tStar _ hfix1 with ⟨ht0, hle0⟩ | ⟨ht1, hge0⟩ | h0
    · have ht_eq : tStar = ⟨(0 : ℝ), le_rfl, zero_le_one⟩ := Subtype.ext ht0
      have hγ1 : ((γ₁ tStar).1 : ℝ) = 0 := by
        rw [ht_eq]
        exact congrArg Subtype.val hγ₁_0
      have hγ2_nonneg : 0 ≤ ((γ₂ uStar).2 : ℝ) := (γ₂ uStar).2.2.1
      linarith
    · have ht_eq : tStar = ⟨(1 : ℝ), zero_le_one, le_rfl⟩ := Subtype.ext ht1
      have hγ1 : ((γ₁ tStar).1 : ℝ) = 1 := by
        rw [ht_eq]
        exact congrArg Subtype.val hγ₁_1
      have hγ2_le1 : ((γ₂ uStar).2 : ℝ) ≤ 1 := (γ₂ uStar).2.2.2
      linarith
    · linarith
  have heq_snd : (γ₁ tStar).2 = (γ₂ uStar).1 := by
    apply Subtype.ext
    rcases clampUnitInt_fixed uStar _ hfix2 with ⟨hu0, hle0⟩ | ⟨hu1, hge0⟩ | h0
    · have hu_eq : uStar = ⟨(0 : ℝ), le_rfl, zero_le_one⟩ := Subtype.ext hu0
      have hγ2 : ((γ₂ uStar).1 : ℝ) = 0 := by
        rw [hu_eq]
        exact congrArg Subtype.val hγ₂_0
      have hγ1_nonneg : 0 ≤ ((γ₁ tStar).2 : ℝ) := (γ₁ tStar).2.2.1
      linarith
    · have hu_eq : uStar = ⟨(1 : ℝ), zero_le_one, le_rfl⟩ := Subtype.ext hu1
      have hγ2 : ((γ₂ uStar).1 : ℝ) = 1 := by
        rw [hu_eq]
        exact congrArg Subtype.val hγ₂_1
      have hγ1_le1 : ((γ₁ tStar).2 : ℝ) ≤ 1 := (γ₁ tStar).2.2.2
      linarith
    · linarith
  have hpos_val : 0 < L'.payoff (γ₁ tStar) := hγ₁_pos tStar
  have hneg_val : 0 < L'.flipDual.payoff (γ₂ uStar) := hγ₂_pos uStar
  have hpt_eq : γ₁ tStar = ((γ₂ uStar).2, (γ₂ uStar).1) := Prod.ext heq_fst heq_snd
  rw [hpt_eq] at hpos_val
  rw [MinmaxProblem.flipDual_payoff] at hneg_val
  linarith

/-- Every fiber `f ⁻¹' {b}` of an affine map `f : E → B` is a convex subset of `E`. -/
lemma isConvexSet_affine_fiber {E B : Type*} [ConvexSpace ℝ E] [ConvexSpace ℝ B]
    (f : ConvexSpace.AffineMap ℝ E B) (b : B) : IsConvexSet ℝ {e : E | f e = b} :=
  IsConvexSet.of_convexCombPair_mem fun a c ha hc hac u hu v hv ↦ by
    change f (convexCombPair a c ha hc hac u v) = b
    rw [f.isAffineMap.map_convexCombPair, hu, hv]
    exact ((ConvexSpace.AffineMap.const (R := ℝ) (X := Unit) b).isAffineMap.map_convexCombPair
      ha hc hac () ()).symm

/-- Convex space structure on a fiber `f ⁻¹' {b}` of an affine map `f : E → B`. -/
@[instance_reducible]
noncomputable def fiberConvexSpace {E B : Type*} [ConvexSpace ℝ E] [ConvexSpace ℝ B]
    (f : ConvexSpace.AffineMap ℝ E B) (b : B) : ConvexSpace ℝ {e : E // f e = b} :=
  ConvexSpace.subtype {e : E | f e = b} (isConvexSet_affine_fiber f b)

/-- Topological convex space structure on a fiber `f ⁻¹' {b}` of an affine map `f : E → B`. -/
lemma fiberTopConvexSpace {E B : Type*} [ConvexSpace ℝ E] [TopologicalSpace E] [TopConvexSpace E]
    [ConvexSpace ℝ B] (f : ConvexSpace.AffineMap ℝ E B) (b : B) :
    @TopConvexSpace {e : E // f e = b} _ (fiberConvexSpace f b) := by
  let _ : ConvexSpace ℝ {e : E // f e = b} := fiberConvexSpace f b
  refine ⟨fun n g ↦ ?_⟩
  let incl : ConvexSpace.AffineMap ℝ {e : E // f e = b} E :=
    ⟨Subtype.val, isAffineMap_subtypeVal {e : E | f e = b} (isConvexSet_affine_fiber f b)⟩
  have hg : Continuous ((Subtype.val : {e : E // f e = b} → E) ∘ g) :=
    ‹TopConvexSpace E›.continuous_affine_simplex n (incl.comp g)
  exact hg.subtype_mk _

/-- **Open-map case of Proposition `efr-002W`**: If $f : E \to B$ is an open continuous affine
surjection between compact Hausdorff topological convex spaces, $(B, A)$ is solvable, and
$(E_b, A)$ is solvable for every fiber $E_b = f^{-1}(b)$, then $(E, A)$ is solvable. Proved
directly via continuity of the pushforward $f_! L$ (used for the open coordinate projection
$\Delta^n \to [0, 1]$ in `MinimaxSeparating.lean`); the full Proposition `efr-002W` without
`(hf_open : IsOpenMap f)` (`IsSolvablePair.of_affine_surjection`) is proved in
`MinimaxSeparating.lean` via Corollary `efr-002Y`. -/
theorem IsSolvablePair.of_open_affine_surjection {E B A : Type*}
    [ConvexSpace ℝ E] [TopologicalSpace E] [CompactSpace E]
    [ConvexSpace ℝ B] [TopologicalSpace B] [T2Space B]
    [ConvexSpace ℝ A] [TopologicalSpace A]
    (f : ConvexSpace.AffineMap ℝ E B) (hf_cont : Continuous f) (hf_open : IsOpenMap f)
    (hf_surj : Function.Surjective f)
    (hBA : IsSolvablePair B A)
    (hfib : ∀ b : B, @IsSolvablePair {e : E // f e = b} A
      (fiberConvexSpace f b) _ _ _) :
    IsSolvablePair E A := by
  intro L hL_cont
  have hfib_ne : ∀ b : B, Nonempty {e : E // f e = b} := fun b ↦ by
    obtain ⟨e, he⟩ := hf_surj b
    exact ⟨⟨e, he⟩⟩
  have hfib_closed : ∀ b : B, IsClosed {e : E | f e = b} :=
    fun b ↦ isClosed_singleton.preimage hf_cont
  have hfib_comp : ∀ b : B, CompactSpace {e : E // f e = b} :=
    fun b ↦ isCompact_iff_compactSpace.mp (hfib_closed b).isCompact
  let pushVal : B × A → ℝ := fun ⟨b, a⟩ ↦ ⨅ e : {e : E // f e = b}, L.payoff (e.1, a)
  have hpush_bdd : ∀ (b : B) (a : A),
      BddBelow (Set.range fun e : {e : E // f e = b} ↦ L.payoff (e.1, a)) := by
    intro b a
    let _ := hfib_comp b
    exact (isCompact_range (hL_cont.comp
      ((continuous_subtype_val).prodMk continuous_const))).bddBelow
  have hpush_attained : ∀ (b : B) (a : A),
      ∃ e : {e : E // f e = b}, L.payoff (e.1, a) = pushVal (b, a) := by
    intro b a
    let _ := hfib_ne b
    let _ := hfib_comp b
    obtain ⟨e₀, _, he₀⟩ := isCompact_univ.exists_isMinOn
      (Set.univ_nonempty (α := {e : E // f e = b}))
      (hL_cont.comp (continuous_subtype_val.prodMk continuous_const)).continuousOn
    refine ⟨e₀, le_antisymm ?_ (ciInf_le (hpush_bdd b a) e₀)⟩
    exact le_ciInf fun e ↦ he₀ (Set.mem_univ e)
  have hpush_convex : ∀ a : A, IsConvexFn (fun b : B ↦ pushVal (b, a)) := by
    intro a b₁ b₂ θ h0 h1
    dsimp only
    let comb_b := convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) b₁ b₂
    obtain ⟨e₁, he₁⟩ := hpush_attained b₁ a
    obtain ⟨e₂, he₂⟩ := hpush_attained b₂ a
    let comb_e := convexCombPair θ (1 - θ) h0 (sub_nonneg.mpr h1) (add_sub_cancel θ 1) e₁.1 e₂.1
    have hcomb_fib : f comb_e = comb_b := by
      rw [f.isAffineMap.map_convexCombPair, e₁.2, e₂.2]
    have hle_inf : pushVal (comb_b, a) ≤ L.payoff (comb_e, a) :=
      ciInf_le (hpush_bdd comb_b a) ⟨comb_e, hcomb_fib⟩
    have hconv_L := L.convex_left a e₁.1 e₂.1 θ h0 h1
    rw [← he₁, ← he₂]
    exact hle_inf.trans hconv_L
  have hpush_concave : ∀ b : B, IsConcaveFn (fun a : A ↦ pushVal (b, a)) := by
    intro b
    rw [isConcaveFn_iff]
    intro a₁ a₂ θ h0 h1
    let _ := hfib_ne b
    refine le_ciInf fun e ↦ ?_
    have hconc_L := (isConcaveFn_iff _).mp (L.concave_right e.1) a₁ a₂ θ h0 h1
    have hle1 : pushVal (b, a₁) ≤ L.payoff (e.1, a₁) := ciInf_le (hpush_bdd b a₁) e
    have hle2 : pushVal (b, a₂) ≤ L.payoff (e.1, a₂) := ciInf_le (hpush_bdd b a₂) e
    have hmul1 : θ * pushVal (b, a₁) ≤ θ * L.payoff (e.1, a₁) := mul_le_mul_of_nonneg_left hle1 h0
    have hmul2 : (1 - θ) * pushVal (b, a₂) ≤ (1 - θ) * L.payoff (e.1, a₂) :=
      mul_le_mul_of_nonneg_left hle2 (sub_nonneg.mpr h1)
    linarith
  let fL : MinmaxProblem B A :=
    { payoff := pushVal
      convex_left := hpush_convex
      concave_right := hpush_concave }
  have open_nhd_of_fiber_subset : ∀ {b : B} {V : Set E}, IsOpen V →
      {e : E | f e = b} ⊆ V →
      ∃ W : Set B, IsOpen W ∧ b ∈ W ∧ ∀ b' ∈ W, {e : E | f e = b'} ⊆ V := by
    intro b V hV hsub
    have hcl : IsClosed (f '' Vᶜ) :=
      ((isClosed_compl_iff.mpr hV).isCompact.image hf_cont).isClosed
    refine ⟨(f '' Vᶜ)ᶜ, hcl.isOpen_compl, ?_, ?_⟩
    · rintro ⟨e, heV, rfl⟩
      exact heV (hsub rfl)
    · intro b' hb' e' he'
      by_contra he'V
      exact hb' ⟨e', he'V, he'⟩
  have hfL_cont : Continuous fL.payoff := by
    rw [continuous_def]
    intro U hU
    rw [isOpen_iff_mem_nhds]
    rintro ⟨b, a⟩ hba
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU (pushVal (b, a)) hba
    obtain ⟨e₀, he₀⟩ := hpush_attained b a
    have hlt_up : L.payoff (e₀.1, a) < pushVal (b, a) + ε := by linarith
    have hnhds_up : {p : E × A | L.payoff p < pushVal (b, a) + ε} ∈ nhds (e₀.1, a) :=
      (isOpen_lt hL_cont continuous_const).mem_nhds hlt_up
    obtain ⟨V_up, U_up, hV_open, he₀V, hU_open, haU, hVU_up⟩ := mem_nhds_prod_iff'.mp hnhds_up
    have hmap_open : IsOpen ((Prod.map f id) '' (V_up ×ˢ U_up)) :=
      (hf_open.prodMap IsOpenMap.id) _ (hV_open.prod hU_open)
    have hmem_up : (b, a) ∈ (Prod.map f id) '' (V_up ×ˢ U_up) :=
      ⟨(e₀.1, a), ⟨he₀V, haU⟩, Prod.ext e₀.2 rfl⟩
    have hcov_lo : ∀ e : {e : E // f e = b}, ∃ (V_e : Set E) (U_e : Set A),
        IsOpen V_e ∧ e.1 ∈ V_e ∧ IsOpen U_e ∧ a ∈ U_e ∧
        ∀ e' ∈ V_e, ∀ a' ∈ U_e, pushVal (b, a) - ε < L.payoff (e', a') := by
      intro e
      have hgt_e : pushVal (b, a) - ε < L.payoff (e.1, a) := by
        have hle_e : pushVal (b, a) ≤ L.payoff (e.1, a) := ciInf_le (hpush_bdd b a) e
        linarith
      have hnhds_e : {p : E × A | pushVal (b, a) - ε < L.payoff p} ∈ nhds (e.1, a) :=
        (isOpen_lt continuous_const hL_cont).mem_nhds hgt_e
      obtain ⟨Ve, Ue, hVe, heVe, hUe, haUe, hVUe⟩ := mem_nhds_prod_iff'.mp hnhds_e
      exact ⟨Ve, Ue, hVe, heVe, hUe, haUe, fun e' he' a' ha' ↦ hVUe ⟨he', ha'⟩⟩
    choose V_e U_e hVe_open heVe hUe_open haUe hVUe using hcov_lo
    let _ := hfib_comp b
    obtain ⟨s_fin, hs_cov⟩ := isCompact_univ.elim_finite_subcover
      (fun e : {e : E // f e = b} ↦ Subtype.val ⁻¹' V_e e)
      (fun e ↦ (hVe_open e).preimage continuous_subtype_val)
      (fun e _ ↦ Set.mem_iUnion.mpr ⟨e, heVe e⟩)
    let V_lo : Set E := ⋃ e ∈ s_fin, V_e e
    let U_lo : Set A := ⋂ e ∈ s_fin, U_e e
    have hV_lo_open : IsOpen V_lo := isOpen_biUnion fun e _ ↦ hVe_open e
    have hU_lo_open : IsOpen U_lo := s_fin.finite_toSet.isOpen_biInter fun e _ ↦ hUe_open e
    have haU_lo : a ∈ U_lo := Set.mem_iInter₂.mpr fun e _ ↦ haUe e
    have hfib_sub : {e : E | f e = b} ⊆ V_lo := by
      intro e he
      have hmem := hs_cov (Set.mem_univ (⟨e, he⟩ : {e : E // f e = b}))
      simp only [Set.mem_iUnion, Set.mem_preimage] at hmem
      obtain ⟨e', he's, he'V⟩ := hmem
      exact Set.mem_iUnion₂.mpr ⟨e', he's, he'V⟩
    obtain ⟨W_lo, hW_lo_open, hbW_lo, hW_lo_sub⟩ := open_nhd_of_fiber_subset hV_lo_open hfib_sub
    have hnhds_prod : (((Prod.map f id) '' (V_up ×ˢ U_up)) ∩ (W_lo ×ˢ U_lo)) ∈ nhds (b, a) :=
      (hmap_open.inter (hW_lo_open.prod hU_lo_open)).mem_nhds ⟨hmem_up, hbW_lo, haU_lo⟩
    refine Filter.mem_of_superset hnhds_prod ?_
    rintro ⟨b', a'⟩ ⟨⟨⟨e_up, a_up⟩, ⟨he_upV, ha_upU⟩, hmap_eq⟩, hb'W, ha'U_lo⟩
    simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at hmap_eq
    rcases hmap_eq with ⟨rfl, rfl⟩
    have hup_lt : pushVal (f e_up, a_up) < pushVal (b, a) + ε := by
      have hle1 : pushVal (f e_up, a_up) ≤ L.payoff (e_up, a_up) :=
        ciInf_le (hpush_bdd (f e_up) a_up) ⟨e_up, rfl⟩
      have hlt2 : L.payoff (e_up, a_up) < pushVal (b, a) + ε := hVU_up ⟨he_upV, ha_upU⟩
      linarith
    obtain ⟨e_lo, he_lo_eq⟩ := hpush_attained (f e_up) a_up
    have he_lo_mem : e_lo.1 ∈ V_lo := hW_lo_sub (f e_up) hb'W e_lo.2
    simp only [V_lo, Set.mem_iUnion] at he_lo_mem
    obtain ⟨e_idx, he_idx_s, he_lo_V⟩ := he_lo_mem
    have ha_up_Ue : a_up ∈ U_e e_idx := Set.mem_iInter₂.mp ha'U_lo e_idx he_idx_s
    have hlo_gt : pushVal (b, a) - ε < pushVal (f e_up, a_up) := by
      rw [← he_lo_eq]
      exact hVUe e_idx e_lo.1 he_lo_V a_up ha_up_Ue
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hBA_sd : fL.HasStrongDuality := hBA fL hfL_cont
  have hfib_sd : ∀ b : B,
      (⨅ e : {e : E // f e = b}, L.primalVal e.1) =
        ⨆ a : A, (⨅ e : {e : E // f e = b}, (L.payoff (e.1, a) : EReal)) := by
    intro b
    let _ : ConvexSpace ℝ {e : E // f e = b} := fiberConvexSpace f b
    let Lb : MinmaxProblem {e : E // f e = b} A :=
      { payoff := fun p ↦ L.payoff (p.1.1, p.2)
        convex_left := fun a ↦ (L.convex_left a).comp_affine
          (isAffineMap_subtypeVal {e : E | f e = b} (isConvexSet_affine_fiber f b))
        concave_right := fun e ↦ L.concave_right e.1 }
    have hLb_cont : Continuous Lb.payoff :=
      hL_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    exact hfib b Lb hLb_cont
  have h_primal_eq : L.primalOptVal = fL.primalOptVal := by
    rw [MinmaxProblem.primalOptVal_def, MinmaxProblem.primalOptVal_def]
    refine le_antisymm ?_ ?_
    · refine le_iInf fun b ↦ ?_
      have hfib_b := hfib_sd b
      have h_inf_le : (⨅ e : E, L.primalVal e) ≤ ⨅ e : {e : E // f e = b}, L.primalVal e.1 :=
        le_iInf fun e ↦ iInf_le (fun e' : E ↦ L.primalVal e') e.1
      rw [hfib_b] at h_inf_le
      refine h_inf_le.trans (iSup_le fun a ↦ ?_)
      have hfL_a : (fL.payoff (b, a) : EReal) ≤ fL.primalVal b :=
        le_iSup (fun a' : A ↦ (fL.payoff (b, a') : EReal)) a
      refine le_trans ?_ hfL_a
      obtain ⟨e₀, he₀⟩ := hpush_attained b a
      dsimp [fL]
      rw [← he₀]
      exact iInf_le (fun e : {e : E // f e = b} ↦ (L.payoff (e.1, a) : EReal)) e₀
    · refine le_iInf fun e ↦ ?_
      refine (iInf_le (fun b : B ↦ fL.primalVal b) (f e)).trans (iSup_le fun a ↦ ?_)
      have hle_a : (fL.payoff (f e, a) : EReal) ≤ (L.payoff (e, a) : EReal) :=
        EReal.coe_le_coe_iff.mpr (ciInf_le (hpush_bdd (f e) a) ⟨e, rfl⟩)
      exact hle_a.trans (le_iSup (fun a' : A ↦ (L.payoff (e, a') : EReal)) a)
  have h_dual_eq : L.dualOptVal = fL.dualOptVal := by
    rw [MinmaxProblem.dualOptVal_def, MinmaxProblem.dualOptVal_def]
    refine iSup_congr fun a ↦ ?_
    rw [MinmaxProblem.dualVal_def, MinmaxProblem.dualVal_def]
    dsimp [fL]
    refine le_antisymm ?_ ?_
    · refine le_iInf fun b ↦ ?_
      obtain ⟨e₀, he₀⟩ := hpush_attained b a
      rw [← he₀]
      exact iInf_le (fun e : E ↦ (L.payoff (e, a) : EReal)) e₀.1
    · refine le_iInf fun e ↦ ?_
      refine (iInf_le (fun b : B ↦ (pushVal (b, a) : EReal)) (f e)).trans ?_
      exact EReal.coe_le_coe_iff.mpr (ciInf_le (hpush_bdd (f e) a) ⟨e, rfl⟩)
  rw [MinmaxProblem.hasStrongDuality_def, h_primal_eq, h_dual_eq,
    ← MinmaxProblem.hasStrongDuality_def]
  exact hBA_sd

end SolvablePairs

end Papers.arxiv_2603_09429
