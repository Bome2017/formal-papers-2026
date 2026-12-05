module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramachandran Anantharaman, Renato Vizuete,
   Julien M. Hendrickx and Alexandre Mauroy, "Identification of Nonlinear Acyclic Networks in
   Continuous Time from Nonzero Initial Conditions and Full Excitations", arXiv:2603.03943,
   https://arxiv.org/abs/2603.03943. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_03943.NetworkDynamics

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Identifiability Conditions for Directed Path Graphs and Oriented Trees

This module formalizes the identifiability theory for directed path graphs and oriented trees in
continuous time from `main.tex`:

1. **Sources and sinks in finite nonempty DAGs** (`exists_isSource_and_isSink_of_isAcyclic`):
   every finite nonempty directed acyclic graph possesses at least one source and at least one sink.
2. **Path-graph identifiability**: on `Digraph.orientedPath (n + 2)` in the
   zero-vanishing entire real-analytic class `IsZeroAnalytic`, measuring the unique sink
   `Fin.last (n + 1)` is necessary and sufficient for full network identifiability, both under
   zero initial conditions with constant excitations
   (`isNetworkIdentifiableZeroICConstInput_orientedPath`,
   `isNetworkIdentifiableZeroICConstInput_orientedPath_iff`), under multiple initial conditions with
   zero excitations (`isNetworkIdentifiableMultiICZeroInput_orientedPath`,
   `isNetworkIdentifiableMultiICZeroInput_orientedPath_iff`), and for general excitations
   (`isNetworkIdentifiable_orientedPath`, `isNetworkIdentifiable_orientedPath_iff`).
3. **Oriented-tree identifiability**: by isolating a sink-terminating directed
   path containing a given arc and setting initial conditions and inputs off the path to zero,
   path-graph identifiability transfers to any finite oriented tree `D` whenever every sink of `D`
   is measured (`isNetworkIdentifiableZeroICConstInput_of_isOrientedTree`,
   `isNetworkIdentifiableMultiICZeroInput_of_isOrientedTree`,
   `isNetworkIdentifiable_of_isOrientedTree`). For nontrivial finite oriented trees, measuring all
   sinks is both necessary and sufficient across all three modes
   (`isNetworkIdentifiableZeroICConstInput_isOrientedTree_iff`,
   `isNetworkIdentifiableMultiICZeroInput_isOrientedTree_iff`,
   `isNetworkIdentifiable_isOrientedTree_iff`).
4. **Concrete non-vacuity and benchmark examples**: the 3-node numerical path example
   `ex1TreeEdges` (`f_{2,1}(x) = -2x + 1.25x^2`, `f_{3,2}(x) = -x + 0.7x^2 - 0.6x^3`) and the
   non-path branching tree `Digraph.inStar 2` on `Fin 3`, with positive identifiability and
   unmeasured-sink non-identifiability witnesses.

## Main declarations

- `Papers.arxiv_2603_03943.exists_isSource_and_isSink_of_isAcyclic`
- `Papers.arxiv_2603_03943.isNetworkIdentifiableZeroICConstInput_orientedPath`,
  `Papers.arxiv_2603_03943.isNetworkIdentifiableMultiICZeroInput_orientedPath`,
  `Papers.arxiv_2603_03943.isNetworkIdentifiable_orientedPath`
- `Papers.arxiv_2603_03943.isNetworkIdentifiableZeroICConstInput_orientedPath_iff`,
  `Papers.arxiv_2603_03943.isNetworkIdentifiableMultiICZeroInput_orientedPath_iff`,
  `Papers.arxiv_2603_03943.isNetworkIdentifiable_orientedPath_iff`
- `Papers.arxiv_2603_03943.networkTrajectory_orientedPath_eq_of_isOrientedTree`,
  `Papers.arxiv_2603_03943.isNetworkIdentifiableZeroICConstInput_of_isOrientedTree`,
  `Papers.arxiv_2603_03943.isNetworkIdentifiableMultiICZeroInput_of_isOrientedTree`,
  `Papers.arxiv_2603_03943.isNetworkIdentifiable_of_isOrientedTree`
- `Papers.arxiv_2603_03943.isNetworkIdentifiableZeroICConstInput_isOrientedTree_iff`,
  `Papers.arxiv_2603_03943.isNetworkIdentifiableMultiICZeroInput_isOrientedTree_iff`,
  `Papers.arxiv_2603_03943.isNetworkIdentifiable_isOrientedTree_iff`
- `Papers.arxiv_2603_03943.ex1TreeEdges`,
  `Papers.arxiv_2603_03943.isValidEdgeFamily_ex1TreeEdges`,
  `Papers.arxiv_2603_03943.isNetworkIdentifiable_ex1TreeEdges`,
  `Papers.arxiv_2603_03943.not_isNetworkIdentifiable_ex1TreeEdges_nonSinks`
- `Papers.arxiv_2603_03943.inStar2Edges`,
  `Papers.arxiv_2603_03943.isValidEdgeFamily_inStar2Edges`,
  `Papers.arxiv_2603_03943.isNetworkIdentifiable_inStar2`,
  `Papers.arxiv_2603_03943.not_isNetworkIdentifiable_inStar2_empty`

## Source correspondence

- `main.tex`:
  - Section `\label{sec:trees}` (ll. 306–309): `exists_isSource_and_isSink_of_isAcyclic`.
  - Proposition `\label{prop:paths}` (ll. 316–395):
    `isNetworkIdentifiableZeroICConstInput_orientedPath`,
    `isNetworkIdentifiableMultiICZeroInput_orientedPath`,
    `isNetworkIdentifiable_orientedPath`, and `_iff` characterizations.
  - Theorem `\label{th:Trees}` (ll. 400–410):
    `networkTrajectory_orientedPath_eq_of_isOrientedTree`,
    `isNetworkIdentifiable*_of_isOrientedTree`, and
    `isNetworkIdentifiable*_isOrientedTree_iff`.
  - Section `\label{sec:algo}` numerical example for trees (ll. 808–813):
    `ex1TreeEdges` and non-path branching witness on `Digraph.inStar 2`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_03943

open MeasureTheory Set Filter Topology
open scoped Interval

section SourceAndSink

/-- Every finite nonempty directed acyclic graph possesses at least one source and at least one
sink. -/
theorem exists_isSource_and_isSink_of_isAcyclic {V : Type*} [Finite V] [Nonempty V]
    {D : Digraph V} (hD : D.IsAcyclic) : (∃ s : V, D.IsSource s) ∧ ∃ t : V, D.IsSink t :=
  ⟨hD.exists_isSource, hD.exists_isSink⟩

end SourceAndSink

section PathIdentifiability

private lemma eq_of_integral_zero_eq {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h)
    (heq : ∀ t : ℝ, (∫ τ in (0 : ℝ)..t, g τ) = ∫ τ in (0 : ℝ)..t, h τ) (t : ℝ) :
    g t = h t := by
  have hG : HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, g τ) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hH : HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, h τ) (h t) t :=
    intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable 0 t)
      hh.aestronglyMeasurable.stronglyMeasurableAtFilter hh.continuousAt
  rw [show (fun s ↦ ∫ τ in (0 : ℝ)..s, h τ) = (fun s ↦ ∫ τ in (0 : ℝ)..s, g τ) from
    (funext heq).symm] at hH
  exact hG.unique hH

private lemma continuous_edge_of_valid {V : Type*} {D : Digraph V}
    {f : V → V → ℝ → ℝ} (hf : IsValidEdgeFamily D IsZeroAnalytic f) :
    ∀ a b, D.Adj b a → Continuous (f a b) :=
  fun _ _ hab ↦ (hf.mem_class hab).continuous

private lemma map_zero_of_valid {V : Type*} {D : Digraph V}
    {f : V → V → ℝ → ℝ} (hf : IsValidEdgeFamily D IsZeroAnalytic f) :
    ∀ a b, D.Adj a b → f b a 0 = 0 :=
  fun _ _ hab ↦ (hf.mem_class hab).map_zero

private lemma analyticOnNhd_of_valid {V : Type*} {D : Digraph V}
    {f : V → V → ℝ → ℝ} (hf : IsValidEdgeFamily D IsZeroAnalytic f) :
    ∀ a b, D.Adj b a → AnalyticOnNhd ℝ (f a b) Set.univ :=
  fun _ _ hab ↦ (hf.mem_class hab).analyticOnNhd

private lemma val_lt_of_transGen_orientedPath {n : ℕ} {w v : Fin n}
    (hwv : Relation.TransGen (Digraph.orientedPath n).Adj w v) : w.val < v.val := by
  induction hwv with
  | single hadj =>
    rw [Digraph.orientedPath_adj] at hadj
    omega
  | tail _ hadj ih =>
    rw [Digraph.orientedPath_adj] at hadj
    omega

private lemma orientedPath_edge_eq_and_traj_zeroICConstInput (n : ℕ)
    {measured : Set (Fin (n + 2))} (hsink : Fin.last (n + 1) ∈ measured)
    {f f' : Fin (n + 2) → Fin (n + 2) → ℝ → ℝ}
    (hf : IsValidEdgeFamily (Digraph.orientedPath (n + 2)) IsZeroAnalytic f)
    (hf' : IsValidEdgeFamily (Digraph.orientedPath (n + 2)) IsZeroAnalytic f')
    (hmeas : MeasuredZeroICConstInputEq (Digraph.orientedPath (n + 2))
      (isAcyclic_orientedPath (n + 2)) measured f f') :
    ∀ m : ℕ, m ≤ n + 1 →
      (∀ (u_c : Fin (n + 2) → ℝ) (t : ℝ),
        networkTrajectory (Digraph.orientedPath (n + 2)) (isAcyclic_orientedPath (n + 2))
          f 0 (fun _ ↦ u_c) ⟨n + 1 - m, by omega⟩ t =
        networkTrajectory (Digraph.orientedPath (n + 2)) (isAcyclic_orientedPath (n + 2))
          f' 0 (fun _ ↦ u_c) ⟨n + 1 - m, by omega⟩ t) ∧
      (∀ k : ℕ, n + 1 - m ≤ k → ∀ hk : k < n + 1,
        f ⟨k + 1, by omega⟩ ⟨k, by omega⟩ = f' ⟨k + 1, by omega⟩ ⟨k, by omega⟩) := by
  let D := Digraph.orientedPath (n + 2)
  let hD := isAcyclic_orientedPath (n + 2)
  have hfc := continuous_edge_of_valid hf
  have hfc' := continuous_edge_of_valid hf'
  have hf0 := map_zero_of_valid hf
  have hf'0 := map_zero_of_valid hf'
  have hfa := analyticOnNhd_of_valid hf
  have hfa' := analyticOnNhd_of_valid hf'
  intro m hm
  induction m with
  | zero =>
    refine ⟨fun u_c t ↦ ?_, fun k hk1 hk2 ↦ ?_⟩
    · have hlast : (⟨n + 1 - 0, by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) := by
        ext; simp
      rw [hlast]
      exact hmeas u_c (Fin.last (n + 1)) hsink t
    · simp only [Nat.sub_zero] at hk1
      omega
  | succ m ih =>
    obtain ⟨ih_traj, ih_edge⟩ := ih (by omega)
    let k : Fin (n + 1) := ⟨n - m, by omega⟩
    have hsucc_eq : k.succ = (⟨n + 1 - m, by omega⟩ : Fin (n + 2)) := by
      ext; simp only [Fin.val_succ, k]; omega
    have hcast_eq : k.castSucc = (⟨n + 1 - (m + 1), by omega⟩ : Fin (n + 2)) := by
      ext; simp only [Fin.val_castSucc, k]; omega
    have hadj : D.Adj k.castSucc k.succ := by
      rw [Digraph.orientedPath_adj, Fin.val_castSucc, Fin.val_succ]
    have hed_eq : ∀ (u_c : Fin (n + 2) → ℝ) (t : ℝ),
        edgeIntegralPart D hD f 0 (fun _ ↦ u_c) k.succ t =
          edgeIntegralPart D hD f' 0 (fun _ ↦ u_c) k.succ t := by
      intro u_c t
      have htr := ih_traj u_c t
      rw [← hsucc_eq] at htr
      rw [edgeIntegralPart_eq_sub_constInput hD hfc,
        edgeIntegralPart_eq_sub_constInput hD hfc', htr]
    have hed_int : ∀ (u_c : Fin (n + 2) → ℝ) (t : ℝ),
        (∫ τ in (0 : ℝ)..t,
            f k.succ k.castSucc (networkTrajectory D hD f 0 (fun _ ↦ u_c) k.castSucc τ)) =
          ∫ τ in (0 : ℝ)..t,
            f' k.succ k.castSucc (networkTrajectory D hD f' 0 (fun _ ↦ u_c) k.castSucc τ) := by
      intro u_c t
      have h := hed_eq u_c t
      rw [edgeIntegralPart_def, edgeIntegralPart_def] at h
      simpa [D, inNeighborFinset_orientedPath_succ (n + 1) k] using h
    have hedge : f k.succ k.castSucc = f' k.succ k.castSucc := by
      ext r
      let u_c : Fin (n + 2) → ℝ := Function.update 0 k.castSucc r
      have hstrict : ∀ w : Fin (n + 2), Relation.TransGen D.Adj w k.castSucc → u_c w = 0 := by
        intro w hw
        have hlt := val_lt_of_transGen_orientedPath hw
        exact Function.update_of_ne (Fin.ne_of_lt hlt) r (0 : Fin (n + 2) → ℝ)
      have hint_r : ∀ t : ℝ,
          (∫ τ in (0 : ℝ)..t, f k.succ k.castSucc (r * τ)) =
            ∫ τ in (0 : ℝ)..t, f' k.succ k.castSucc (r * τ) := by
        intro t
        have h := hed_int u_c t
        have htraj_f : ∀ τ, networkTrajectory D hD f 0 (fun _ ↦ u_c) k.castSucc τ = r * τ := by
          intro τ
          rw [networkTrajectory_eq_constInput_of_strictAncestors_zero hD hf0 (x₀ := 0)
            (fun _ _ ↦ rfl) hstrict τ]
          simp [u_c]
        have htraj_f' : ∀ τ, networkTrajectory D hD f' 0 (fun _ ↦ u_c) k.castSucc τ = r * τ := by
          intro τ
          rw [networkTrajectory_eq_constInput_of_strictAncestors_zero hD hf'0 (x₀ := 0)
            (fun _ _ ↦ rfl) hstrict τ]
          simp [u_c]
        simpa [htraj_f, htraj_f'] using h
      have hc1 : Continuous (fun τ ↦ f k.succ k.castSucc (r * τ)) :=
        (hfc k.succ k.castSucc hadj).comp (continuous_const.mul continuous_id)
      have hc2 : Continuous (fun τ ↦ f' k.succ k.castSucc (r * τ)) :=
        (hfc' k.succ k.castSucc hadj).comp (continuous_const.mul continuous_id)
      simpa using eq_of_integral_zero_eq hc1 hc2 hint_r 1
    have hcomp_eq : ∀ (u : ℝ) (u_c : Fin (n + 2) → ℝ) (t : ℝ), 0 ≤ t →
        f k.succ k.castSucc (edgeIntegralPart D hD f 0 (fun _ ↦ u_c) k.castSucc t + u * t) =
          f k.succ k.castSucc (edgeIntegralPart D hD f' 0 (fun _ ↦ u_c) k.castSucc t + u * t) := by
      intro u u_c t _
      let u_u : Fin (n + 2) → ℝ := Function.update u_c k.castSucc u
      have hint_u : ∀ s : ℝ,
          (∫ τ in (0 : ℝ)..s,
              f k.succ k.castSucc (networkTrajectory D hD f 0 (fun _ ↦ u_u) k.castSucc τ)) =
            ∫ τ in (0 : ℝ)..s,
              f k.succ k.castSucc (networkTrajectory D hD f' 0 (fun _ ↦ u_u) k.castSucc τ) := by
        intro s
        have h := hed_int u_u s
        rwa [← hedge] at h
      have hc1 : Continuous (fun τ ↦
          f k.succ k.castSucc (networkTrajectory D hD f 0 (fun _ ↦ u_u) k.castSucc τ)) :=
        (hfc k.succ k.castSucc hadj).comp (continuous_networkTrajectory hD hfc 0 continuous_const _)
      have hc2 : Continuous (fun τ ↦
          f k.succ k.castSucc (networkTrajectory D hD f' 0 (fun _ ↦ u_u) k.castSucc τ)) :=
        (hfc k.succ k.castSucc hadj).comp
          (continuous_networkTrajectory hD hfc' 0 continuous_const _)
      have hderiv := eq_of_integral_zero_eq hc1 hc2 hint_u t
      rw [networkTrajectory_constInput_eq hD hfc, networkTrajectory_constInput_eq hD hfc'] at hderiv
      simpa [u_u, edgeIntegralPart_update_input_self] using hderiv
    have hnonneg : ∀ (u_c : Fin (n + 2) → ℝ) (t : ℝ), 0 ≤ t →
        edgeIntegralPart D hD f 0 (fun _ ↦ u_c) k.castSucc t =
          edgeIntegralPart D hD f' 0 (fun _ ↦ u_c) k.castSucc t := by
      have hdich := eq_of_comp_add_mul_eq_nonneg
        (g := fun u_c t ↦ edgeIntegralPart D hD f 0 (fun _ ↦ u_c) k.castSucc t)
        (g' := fun u_c t ↦ edgeIntegralPart D hD f' 0 (fun _ ↦ u_c) k.castSucc t)
        (fun u_c ↦ continuous_edgeIntegralPart hD hfc 0 continuous_const k.castSucc)
        (fun u_c ↦ continuous_edgeIntegralPart hD hfc' 0 continuous_const k.castSucc)
        (fun u_c ↦ by simp)
        hcomp_eq
      rcases hdich with h | hconst
      · exact h
      · exact False.elim ((hf.mem_class hadj).not_const_of_ne_zero (hf.ne_zero hadj) hconst)
    have htraj_step : ∀ (u_c : Fin (n + 2) → ℝ) (t : ℝ),
        networkTrajectory D hD f 0 (fun _ ↦ u_c) k.castSucc t =
          networkTrajectory D hD f' 0 (fun _ ↦ u_c) k.castSucc t := by
      intro u_c t
      have ha1 : AnalyticOnNhd ℝ (fun s ↦ edgeIntegralPart D hD f 0 (fun _ ↦ u_c) k.castSucc s)
          Set.univ := analyticOnNhd_edgeIntegralPart hD hfa 0 u_c k.castSucc
      have ha2 : AnalyticOnNhd ℝ (fun s ↦ edgeIntegralPart D hD f' 0 (fun _ ↦ u_c) k.castSucc s)
          Set.univ := analyticOnNhd_edgeIntegralPart hD hfa' 0 u_c k.castSucc
      have hev : (fun s ↦ edgeIntegralPart D hD f 0 (fun _ ↦ u_c) k.castSucc s) =ᶠ[𝓝 (1 : ℝ)]
          fun s ↦ edgeIntegralPart D hD f' 0 (fun _ ↦ u_c) k.castSucc s :=
        Filter.eventually_of_mem (Ici_mem_nhds one_pos) fun s hs ↦ hnonneg u_c s hs
      have hed_all : edgeIntegralPart D hD f 0 (fun _ ↦ u_c) k.castSucc t =
          edgeIntegralPart D hD f' 0 (fun _ ↦ u_c) k.castSucc t :=
        ha1.eqOn_of_preconnected_of_eventuallyEq ha2 isPreconnected_univ (Set.mem_univ 1) hev
          (Set.mem_univ t)
      rw [networkTrajectory_constInput_eq hD hfc, networkTrajectory_constInput_eq hD hfc', hed_all]
    refine ⟨fun u_c t ↦ ?_, fun j hj1 hj2 ↦ ?_⟩
    · rw [← hcast_eq]
      exact htraj_step u_c t
    · by_cases hj : j = k.1
      · subst hj
        have h1 : (⟨k.1 + 1, by omega⟩ : Fin (n + 2)) = k.succ := by
          ext; simp [k]
        have h2 : (⟨k.1, by omega⟩ : Fin (n + 2)) = k.castSucc := by
          ext; simp [k]
        rw [h1, h2]
        exact hedge
      · exact ih_edge j (by simp only [k] at hj ⊢; omega) hj2

private lemma orientedPath_edge_eq_and_traj_multiICZeroInput (n : ℕ)
    {measured : Set (Fin (n + 2))} (hsink : Fin.last (n + 1) ∈ measured)
    {f f' : Fin (n + 2) → Fin (n + 2) → ℝ → ℝ}
    (hf : IsValidEdgeFamily (Digraph.orientedPath (n + 2)) IsZeroAnalytic f)
    (hf' : IsValidEdgeFamily (Digraph.orientedPath (n + 2)) IsZeroAnalytic f')
    (hmeas : MeasuredMultiICZeroInputEq (Digraph.orientedPath (n + 2))
      (isAcyclic_orientedPath (n + 2)) measured f f') :
    ∀ m : ℕ, m ≤ n + 1 →
      (∀ (x₀ : Fin (n + 2) → ℝ) (t : ℝ),
        networkTrajectory (Digraph.orientedPath (n + 2)) (isAcyclic_orientedPath (n + 2))
          f x₀ 0 ⟨n + 1 - m, by omega⟩ t =
        networkTrajectory (Digraph.orientedPath (n + 2)) (isAcyclic_orientedPath (n + 2))
          f' x₀ 0 ⟨n + 1 - m, by omega⟩ t) ∧
      (∀ k : ℕ, n + 1 - m ≤ k → ∀ hk : k < n + 1,
        f ⟨k + 1, by omega⟩ ⟨k, by omega⟩ = f' ⟨k + 1, by omega⟩ ⟨k, by omega⟩) := by
  let D := Digraph.orientedPath (n + 2)
  let hD := isAcyclic_orientedPath (n + 2)
  have hfc := continuous_edge_of_valid hf
  have hfc' := continuous_edge_of_valid hf'
  have hzero_u : (0 : ℝ → Fin (n + 2) → ℝ) = fun _ ↦ (0 : Fin (n + 2) → ℝ) := rfl
  intro m hm
  induction m with
  | zero =>
    refine ⟨fun x₀ t ↦ ?_, fun k hk1 hk2 ↦ ?_⟩
    · have hlast : (⟨n + 1 - 0, by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) := by
        ext; simp
      rw [hlast]
      exact hmeas x₀ (Fin.last (n + 1)) hsink t
    · simp only [Nat.sub_zero] at hk1
      omega
  | succ m ih =>
    obtain ⟨ih_traj, ih_edge⟩ := ih (by omega)
    let k : Fin (n + 1) := ⟨n - m, by omega⟩
    have hsucc_eq : k.succ = (⟨n + 1 - m, by omega⟩ : Fin (n + 2)) := by
      ext; simp only [Fin.val_succ, k]; omega
    have hcast_eq : k.castSucc = (⟨n + 1 - (m + 1), by omega⟩ : Fin (n + 2)) := by
      ext; simp only [Fin.val_castSucc, k]; omega
    have hadj : D.Adj k.castSucc k.succ := by
      rw [Digraph.orientedPath_adj, Fin.val_castSucc, Fin.val_succ]
    have hedge : f k.succ k.castSucc = f' k.succ k.castSucc := by
      ext r
      let x₀ : Fin (n + 2) → ℝ := Function.update 0 k.castSucc r
      have htraj_eq : networkTrajectory D hD f x₀ 0 k.succ =
          networkTrajectory D hD f' x₀ 0 k.succ := by
        ext t
        rw [hsucc_eq]
        exact ih_traj x₀ t
      have hd1 := hasDerivAt_networkTrajectory hD hfc x₀ (u := 0) continuous_const k.succ 0
      have hd2 := hasDerivAt_networkTrajectory hD hfc' x₀ (u := 0) continuous_const k.succ 0
      rw [htraj_eq] at hd1
      have heq := hd1.unique hd2
      simpa [D, inNeighborFinset_orientedPath_succ (n + 1) k, x₀] using heq
    have hed_int : ∀ (x₀ : Fin (n + 2) → ℝ) (t : ℝ),
        (∫ τ in (0 : ℝ)..t,
            f k.succ k.castSucc (networkTrajectory D hD f x₀ (fun _ ↦ 0) k.castSucc τ)) =
          ∫ τ in (0 : ℝ)..t,
            f k.succ k.castSucc (networkTrajectory D hD f' x₀ (fun _ ↦ 0) k.castSucc τ) := by
      intro x₀ t
      have htr := ih_traj x₀ t
      rw [← hsucc_eq, hzero_u] at htr
      have hed : edgeIntegralPart D hD f x₀ (fun _ ↦ 0) k.succ t =
          edgeIntegralPart D hD f' x₀ (fun _ ↦ 0) k.succ t := by
        rw [edgeIntegralPart_eq_sub_constInput hD hfc, edgeIntegralPart_eq_sub_constInput hD hfc',
          htr]
      rw [edgeIntegralPart_def, edgeIntegralPart_def] at hed
      simpa [D, inNeighborFinset_orientedPath_succ (n + 1) k, hedge] using hed
    have htraj_step : ∀ (x₀ : Fin (n + 2) → ℝ) (t : ℝ),
        networkTrajectory D hD f x₀ 0 k.castSucc t =
          networkTrajectory D hD f' x₀ 0 k.castSucc t := by
      intro x₀ t
      have hcomp_eq : ∀ (r : ℝ), ∀ s ∈ (Set.univ : Set ℝ),
          f k.succ k.castSucc (r + edgeIntegralPart D hD f x₀ (fun _ ↦ 0) k.castSucc s) =
            f k.succ k.castSucc (r + edgeIntegralPart D hD f' x₀ (fun _ ↦ 0) k.castSucc s) := by
        intro r s _
        let x_r : Fin (n + 2) → ℝ := Function.update x₀ k.castSucc r
        have hc1 : Continuous (fun τ ↦
            f k.succ k.castSucc (networkTrajectory D hD f x_r (fun _ ↦ 0) k.castSucc τ)) :=
          (hfc k.succ k.castSucc hadj).comp
            (continuous_networkTrajectory hD hfc x_r continuous_const _)
        have hc2 : Continuous (fun τ ↦
            f k.succ k.castSucc (networkTrajectory D hD f' x_r (fun _ ↦ 0) k.castSucc τ)) :=
          (hfc k.succ k.castSucc hadj).comp
            (continuous_networkTrajectory hD hfc' x_r continuous_const _)
        have hderiv := eq_of_integral_zero_eq hc1 hc2 (hed_int x_r) s
        rw [networkTrajectory_constInput_eq hD hfc,
          networkTrajectory_constInput_eq hD hfc'] at hderiv
        simpa [x_r, edgeIntegralPart_update_init_self, add_comm r] using hderiv
      have hdich := eqOn_of_comp_add_eq (S := Set.univ) isPreconnected_univ (Set.mem_univ (0 : ℝ))
        (continuous_edgeIntegralPart hD hfc x₀ continuous_const k.castSucc).continuousOn
        (continuous_edgeIntegralPart hD hfc' x₀ continuous_const k.castSucc).continuousOn
        (by simp) hcomp_eq
      rcases hdich with hed_all | hconst
      · have hed_t := hed_all t (Set.mem_univ t)
        rw [hzero_u, networkTrajectory_constInput_eq hD hfc,
          networkTrajectory_constInput_eq hD hfc', hed_t]
      · exact False.elim ((hf.mem_class hadj).not_const_of_ne_zero (hf.ne_zero hadj) hconst)
    refine ⟨fun x₀ t ↦ ?_, fun j hj1 hj2 ↦ ?_⟩
    · rw [← hcast_eq]
      exact htraj_step x₀ t
    · by_cases hj : j = k.1
      · subst hj
        have h1 : (⟨k.1 + 1, by omega⟩ : Fin (n + 2)) = k.succ := by
          ext; simp [k]
        have h2 : (⟨k.1, by omega⟩ : Fin (n + 2)) = k.castSucc := by
          ext; simp [k]
        rw [h1, h2]
        exact hedge
      · exact ih_edge j (by simp only [k] at hj ⊢; omega) hj2

/-- **Proposition 1 (`\label{prop:paths}`, Case 1)**: on the directed path graph
`Digraph.orientedPath (n + 2)`, measuring the sink `Fin.last (n + 1)` suffices for network
identifiability in `IsZeroAnalytic` using only zero initial conditions and constant excitations. -/
theorem isNetworkIdentifiableZeroICConstInput_orientedPath (n : ℕ)
    {measured : Set (Fin (n + 2))} (hsink : Fin.last (n + 1) ∈ measured) :
    IsNetworkIdentifiableZeroICConstInput (Digraph.orientedPath (n + 2))
      (isAcyclic_orientedPath (n + 2)) IsZeroAnalytic measured := by
  intro f f' hf hf' hmeas i j hji
  rw [Digraph.orientedPath_adj] at hji
  have hedge :=
    (orientedPath_edge_eq_and_traj_zeroICConstInput n hsink hf hf' hmeas (n + 1) le_rfl).2
      j.1 (by omega) (by omega)
  have hi : i = ⟨j.1 + 1, by omega⟩ := Fin.ext hji.symm
  rw [hi]
  exact hedge

/-- **Proposition 1 (`\label{prop:paths}`, Case 2)**: on the directed path graph
`Digraph.orientedPath (n + 2)`, measuring the sink `Fin.last (n + 1)` suffices for network
identifiability in `IsZeroAnalytic` using multiple initial conditions and zero excitations. -/
theorem isNetworkIdentifiableMultiICZeroInput_orientedPath (n : ℕ)
    {measured : Set (Fin (n + 2))} (hsink : Fin.last (n + 1) ∈ measured) :
    IsNetworkIdentifiableMultiICZeroInput (Digraph.orientedPath (n + 2))
      (isAcyclic_orientedPath (n + 2)) IsZeroAnalytic measured := by
  intro f f' hf hf' hmeas i j hji
  rw [Digraph.orientedPath_adj] at hji
  have hedge :=
    (orientedPath_edge_eq_and_traj_multiICZeroInput n hsink hf hf' hmeas (n + 1) le_rfl).2
      j.1 (by omega) (by omega)
  have hi : i = ⟨j.1 + 1, by omega⟩ := Fin.ext hji.symm
  rw [hi]
  exact hedge

/-- **Proposition 1 (`\label{prop:paths}`, general excitations)**: on
`Digraph.orientedPath (n + 2)`, measuring the sink `Fin.last (n + 1)` suffices for full network
identifiability in `IsZeroAnalytic`. -/
theorem isNetworkIdentifiable_orientedPath (n : ℕ) {measured : Set (Fin (n + 2))}
    (hsink : Fin.last (n + 1) ∈ measured) :
    IsNetworkIdentifiable (Digraph.orientedPath (n + 2))
      (isAcyclic_orientedPath (n + 2)) IsZeroAnalytic measured :=
  isNetworkIdentifiable_of_zeroICConstInput
    (isNetworkIdentifiableZeroICConstInput_orientedPath n hsink)

private lemma isValidEdgeFamily_sq {V : Type*} (D : Digraph V) :
    IsValidEdgeFamily D IsZeroAnalytic (fun _ _ (x : ℝ) ↦ x ^ 2) := by
  intro _ _ _
  refine ⟨isZeroAnalytic_pow_succ 1, fun h0 ↦ ?_⟩
  have h1 := congrFun h0 1
  norm_num at h1

/-- On `Digraph.orientedPath (n + 2)`, zero-IC constant-input identifiability in `IsZeroAnalytic`
holds if and only if the sink `Fin.last (n + 1)` is measured. -/
theorem isNetworkIdentifiableZeroICConstInput_orientedPath_iff (n : ℕ)
    (measured : Set (Fin (n + 2))) :
    IsNetworkIdentifiableZeroICConstInput (Digraph.orientedPath (n + 2))
      (isAcyclic_orientedPath (n + 2)) IsZeroAnalytic measured ↔
      Fin.last (n + 1) ∈ measured := by
  refine ⟨fun hid ↦ ?_, isNetworkIdentifiableZeroICConstInput_orientedPath n⟩
  by_contra hsink
  exact not_isNetworkIdentifiableZeroICConstInput_of_unmeasured_sink
    (isAcyclic_orientedPath (n + 2)) (connected_orientedPath (by omega))
    (fun _ hg ↦ hg.const_mul 2) (isSink_orientedPath_last (n + 1)) hsink
    (isValidEdgeFamily_sq (Digraph.orientedPath (n + 2))) hid

/-- On `Digraph.orientedPath (n + 2)`, multi-IC zero-input identifiability in `IsZeroAnalytic`
holds if and only if the sink `Fin.last (n + 1)` is measured. -/
theorem isNetworkIdentifiableMultiICZeroInput_orientedPath_iff (n : ℕ)
    (measured : Set (Fin (n + 2))) :
    IsNetworkIdentifiableMultiICZeroInput (Digraph.orientedPath (n + 2))
      (isAcyclic_orientedPath (n + 2)) IsZeroAnalytic measured ↔
      Fin.last (n + 1) ∈ measured := by
  refine ⟨fun hid ↦ ?_, isNetworkIdentifiableMultiICZeroInput_orientedPath n⟩
  by_contra hsink
  exact not_isNetworkIdentifiableMultiICZeroInput_of_unmeasured_sink
    (isAcyclic_orientedPath (n + 2)) (connected_orientedPath (by omega))
    (fun _ hg ↦ hg.const_mul 2) (isSink_orientedPath_last (n + 1)) hsink
    (isValidEdgeFamily_sq (Digraph.orientedPath (n + 2))) hid

/-- On `Digraph.orientedPath (n + 2)`, full network identifiability in `IsZeroAnalytic` holds if
and only if the sink `Fin.last (n + 1)` is measured. -/
theorem isNetworkIdentifiable_orientedPath_iff (n : ℕ) (measured : Set (Fin (n + 2))) :
    IsNetworkIdentifiable (Digraph.orientedPath (n + 2))
      (isAcyclic_orientedPath (n + 2)) IsZeroAnalytic measured ↔
      Fin.last (n + 1) ∈ measured := by
  refine ⟨fun hid ↦ ?_, isNetworkIdentifiable_orientedPath n⟩
  by_contra hsink
  exact not_isNetworkIdentifiable_of_unmeasured_sink
    (isAcyclic_orientedPath (n + 2)) (connected_orientedPath (by omega))
    (fun _ hg ↦ hg.const_mul 2) (isSink_orientedPath_last (n + 1)) hsink
    (isValidEdgeFamily_sq (Digraph.orientedPath (n + 2))) hid

end PathIdentifiability

section TreeIdentifiability

private lemma isValidEdgeFamily_pullback_path {V : Type*} {D : Digraph V} {n : ℕ}
    {P : List V} (hP : D.IsDirectedPath P) (hlen : P.length = n + 2)
    {f : V → V → ℝ → ℝ} (hf : IsValidEdgeFamily D IsZeroAnalytic f) :
    IsValidEdgeFamily (Digraph.orientedPath (n + 2)) IsZeroAnalytic
      (fun i j ↦ f (P[i.1]'(i.2.trans_eq hlen.symm)) (P[j.1]'(j.2.trans_eq hlen.symm))) := by
  intro i j hji
  rw [Digraph.orientedPath_adj] at hji
  have hadj : D.Adj (P[j.1]'(j.2.trans_eq hlen.symm)) (P[i.1]'(i.2.trans_eq hlen.symm)) := by
    have hch := List.isChain_iff_getElem.mp hP.isChain j.1 (by omega)
    simpa [hji] using hch
  exact hf _ _ hadj

/-- **Path-isolation trajectory bridge for oriented trees**: given a directed path `P` of length
`n + 2` in a finite oriented tree `D`, if `x₀` and `u_c` vanish outside `P` and all edge functions
vanish at `0`, then the trajectory of `D` at vertex `P[k]` agrees with the trajectory of the
isolated path graph `Digraph.orientedPath (n + 2)` at `k`. -/
theorem networkTrajectory_orientedPath_eq_of_isOrientedTree {V : Type*} [Fintype V]
    {D : Digraph V} (htree : D.IsOrientedTree) {n : ℕ} {P : List V} (hP : D.IsDirectedPath P)
    (hlen : P.length = n + 2) {f : V → V → ℝ → ℝ} (hf0 : ∀ a b, D.Adj a b → f b a 0 = 0)
    {x₀ u_c : V → ℝ} (hx₀ : ∀ w, w ∉ P → x₀ w = 0) (hu : ∀ w, w ∉ P → u_c w = 0)
    (k : Fin (n + 2)) (t : ℝ) :
    networkTrajectory D htree.isAcyclic f x₀ (fun _ ↦ u_c)
        (P[k.1]'(k.2.trans_eq hlen.symm)) t =
      networkTrajectory (Digraph.orientedPath (n + 2)) (isAcyclic_orientedPath (n + 2))
        (fun i j ↦ f (P[i.1]'(i.2.trans_eq hlen.symm)) (P[j.1]'(j.2.trans_eq hlen.symm)))
        (fun i ↦ x₀ (P[i.1]'(i.2.trans_eq hlen.symm)))
        (fun _ i ↦ u_c (P[i.1]'(i.2.trans_eq hlen.symm))) k t := by
  classical
  have hmain : ∀ (m : ℕ) (hm : m < n + 2) (τ : ℝ),
      networkTrajectory D htree.isAcyclic f x₀ (fun _ ↦ u_c)
          (P[m]'(hm.trans_eq hlen.symm)) τ =
        networkTrajectory (Digraph.orientedPath (n + 2)) (isAcyclic_orientedPath (n + 2))
          (fun i j ↦ f (P[i.1]'(i.2.trans_eq hlen.symm)) (P[j.1]'(j.2.trans_eq hlen.symm)))
          (fun i ↦ x₀ (P[i.1]'(i.2.trans_eq hlen.symm)))
          (fun _ i ↦ u_c (P[i.1]'(i.2.trans_eq hlen.symm))) ⟨m, hm⟩ τ := by
    intro m
    induction m with
    | zero =>
      intro hm τ
      rw [networkTrajectory_eq, networkTrajectory_eq]
      have hzero_D : ∀ s : ℝ,
          ∑ j ∈ inNeighborFinset D (P[0]'(hm.trans_eq hlen.symm)),
            f (P[0]'(hm.trans_eq hlen.symm)) j
              (networkTrajectory D htree.isAcyclic f x₀ (fun _ ↦ u_c) j s) = 0 := by
        intro s
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjv : D.Adj j (P[0]'(hm.trans_eq hlen.symm)) := mem_inNeighborFinset_iff.mp hj
        have hj_not : j ∉ P := by
          intro hjP
          have hpos := (isOrientedTree_mem_path_adj_unique htree hP
            (List.getElem?_eq_getElem (hm.trans_eq hlen.symm)) hjP hjv).1
          omega
        have htraj0 : networkTrajectory D htree.isAcyclic f x₀ (fun _ ↦ u_c) j s = 0 := by
          refine networkTrajectory_eq_zero_of_ancestors htree.isAcyclic hf0 (fun w hwj ↦ ?_)
            (fun w hwj _ ↦ ?_) s
          · exact hx₀ w fun hwP ↦ isOrientedTree_not_reflTransGen_offPath htree hP
              (List.getElem_mem (hm.trans_eq hlen.symm)) hjv hj_not hwP hwj
          · exact hu w fun hwP ↦ isOrientedTree_not_reflTransGen_offPath htree hP
              (List.getElem_mem (hm.trans_eq hlen.symm)) hjv hj_not hwP hwj
        rw [htraj0, hf0 j _ hjv]
      have h0_fin : (⟨0, hm⟩ : Fin (n + 2)) = 0 := rfl
      simp_rw [hzero_D, h0_fin, inNeighborFinset_orientedPath_zero, Finset.sum_empty]
    | succ m ih =>
      intro hm τ
      rw [networkTrajectory_eq, networkTrajectory_eq]
      congr 1
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      congr 1
      let v : V := P[m + 1]'(hm.trans_eq hlen.symm)
      let u_prev : V := P[m]'(by omega)
      have hprev_adj : D.Adj u_prev v := List.isChain_iff_getElem.mp hP.isChain m (by omega)
      have hprev_mem : u_prev ∈ inNeighborFinset D v := mem_inNeighborFinset_iff.mpr hprev_adj
      have hsum_D :
          ∑ j ∈ inNeighborFinset D v,
            f v j (networkTrajectory D htree.isAcyclic f x₀ (fun _ ↦ u_c) j s) =
            f v u_prev (networkTrajectory D htree.isAcyclic f x₀ (fun _ ↦ u_c) u_prev s) := by
        refine Finset.sum_eq_single u_prev (fun j hj hne ↦ ?_) (fun h ↦ (h hprev_mem).elim)
        have hjv : D.Adj j v := mem_inNeighborFinset_iff.mp hj
        have hj_not : j ∉ P := by
          intro hjP
          have hprev_opt := (isOrientedTree_mem_path_adj_unique htree hP
            (List.getElem?_eq_getElem (hm.trans_eq hlen.symm)) hjP hjv).2
          rw [Nat.add_sub_cancel, List.getElem?_eq_getElem (by omega)] at hprev_opt
          exact hne (Option.some.inj hprev_opt).symm
        have htraj0 : networkTrajectory D htree.isAcyclic f x₀ (fun _ ↦ u_c) j s = 0 := by
          refine networkTrajectory_eq_zero_of_ancestors htree.isAcyclic hf0 (fun w hwj ↦ ?_)
            (fun w hwj _ ↦ ?_) s
          · exact hx₀ w fun hwP ↦ isOrientedTree_not_reflTransGen_offPath htree hP
              (List.getElem_mem (hm.trans_eq hlen.symm)) hjv hj_not hwP hwj
          · exact hu w fun hwP ↦ isOrientedTree_not_reflTransGen_offPath htree hP
              (List.getElem_mem (hm.trans_eq hlen.symm)) hjv hj_not hwP hwj
        rw [htraj0, hf0 j v hjv]
      have hsucc_eq : (⟨m + 1, hm⟩ : Fin (n + 2)) = Fin.succ ⟨m, by omega⟩ := by
        ext; simp
      have hcast_eq : (Fin.castSucc ⟨m, by omega⟩ : Fin (n + 2)) = ⟨m, by omega⟩ := by
        ext; simp
      rw [hsum_D, hsucc_eq, inNeighborFinset_orientedPath_succ, Finset.sum_singleton, hcast_eq]
      congr 1
      exact ih (by omega) s
  exact hmain k.1 k.2 t

private noncomputable def pathLift {V : Type*} {n : ℕ} (P : List V) (hlen : P.length = n + 2)
    (g : Fin (n + 2) → ℝ) (w : V) : ℝ := by
  classical
  exact ∑ k : Fin (n + 2), if w = P[k.1]'(k.2.trans_eq hlen.symm) then g k else 0

private lemma pathLift_getElem {V : Type*} {n : ℕ} {P : List V} (hnd : P.Nodup)
    (hlen : P.length = n + 2) (g : Fin (n + 2) → ℝ) (j : Fin (n + 2)) :
    pathLift P hlen g (P[j.1]'(j.2.trans_eq hlen.symm)) = g j := by
  classical
  have hinj : ∀ k : Fin (n + 2),
      (P[j.1]'(j.2.trans_eq hlen.symm)) = P[k.1]'(k.2.trans_eq hlen.symm) ↔ k = j := by
    intro k
    constructor
    · intro h
      have hidx := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨k.1, k.2.trans_eq hlen.symm⟩)
        (a₂ := ⟨j.1, j.2.trans_eq hlen.symm⟩) h.symm
      exact Fin.ext (Fin.mk.inj hidx)
    · rintro rfl; rfl
  simp only [pathLift]
  simp_rw [hinj]
  simp

private lemma pathLift_of_notMem {V : Type*} {n : ℕ} {P : List V} (hlen : P.length = n + 2)
    (g : Fin (n + 2) → ℝ) {w : V} (hw : w ∉ P) : pathLift P hlen g w = 0 := by
  classical
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hne : w ≠ P[k.1]'(k.2.trans_eq hlen.symm) :=
    fun h ↦ hw (h ▸ List.getElem_mem (k.2.trans_eq hlen.symm))
  simp [hne]

private lemma getElem_last_of_directedPathFromTo {V : Type*} {D : Digraph V} {n : ℕ}
    {P : List V} {a s : V} (hfromto : D.IsDirectedPathFromTo P a s) (hlen : P.length = n + 2) :
    P[(Fin.last (n + 1)).1]'(Fin.isLt (Fin.last (n + 1)) |>.trans_eq hlen.symm) = s := by
  have hgl := List.getLast?_eq_some_getLast hfromto.isDirectedPath.ne_nil
  rw [hfromto.getLast?_eq, Option.some.injEq] at hgl
  rw [hgl, List.getLast_eq_getElem]
  congr 1
  simp [hlen]

/-- **Theorem 1 (`\label{th:Trees}`, Case 1)**: any finite oriented tree `D` is network-identifiable
in `IsZeroAnalytic` from zero initial conditions and constant excitations whenever all sinks of `D`
are measured. -/
theorem isNetworkIdentifiableZeroICConstInput_of_isOrientedTree {V : Type*} [Fintype V]
    {D : Digraph V} (htree : D.IsOrientedTree) {measured : Set V}
    (hsinks : ∀ s : V, D.IsSink s → s ∈ measured) :
    IsNetworkIdentifiableZeroICConstInput D htree.isAcyclic IsZeroAnalytic measured := by
  intro f f' hf hf' hmeas b a hab
  obtain ⟨s, P, hs, hfromto, rest, hPeq⟩ := exists_directedPathFromTo_sink_of_adj htree hab
  set n : ℕ := rest.length
  have hlen : P.length = n + 2 := by rw [hPeq]; simp [n]
  let f_P : Fin (n + 2) → Fin (n + 2) → ℝ → ℝ :=
    fun i j ↦ f (P[i.1]'(i.2.trans_eq hlen.symm)) (P[j.1]'(j.2.trans_eq hlen.symm))
  let f'_P : Fin (n + 2) → Fin (n + 2) → ℝ → ℝ :=
    fun i j ↦ f' (P[i.1]'(i.2.trans_eq hlen.symm)) (P[j.1]'(j.2.trans_eq hlen.symm))
  have hf_P := isValidEdgeFamily_pullback_path hfromto.isDirectedPath hlen hf
  have hf'_P := isValidEdgeFamily_pullback_path hfromto.isDirectedPath hlen hf'
  have hmeas_P : MeasuredZeroICConstInputEq (Digraph.orientedPath (n + 2))
      (isAcyclic_orientedPath (n + 2)) {Fin.last (n + 1)} f_P f'_P := by
    intro u_P i hi t
    rw [Set.mem_singleton_iff] at hi
    subst hi
    let u_c : V → ℝ := pathLift P hlen u_P
    have hlast_eq := getElem_last_of_directedPathFromTo hfromto hlen
    have h_lift : (fun j : Fin (n + 2) ↦ u_c (P[j.1]'(j.2.trans_eq hlen.symm))) = u_P :=
      funext fun j ↦ pathLift_getElem hfromto.isDirectedPath.nodup hlen u_P j
    have h1 := networkTrajectory_orientedPath_eq_of_isOrientedTree htree hfromto.isDirectedPath hlen
      (map_zero_of_valid hf) (fun _ _ ↦ rfl)
      (fun _ hw ↦ pathLift_of_notMem hlen u_P hw) (Fin.last (n + 1)) t
    have h2 := networkTrajectory_orientedPath_eq_of_isOrientedTree htree hfromto.isDirectedPath hlen
      (map_zero_of_valid hf') (fun _ _ ↦ rfl)
      (fun _ hw ↦ pathLift_of_notMem hlen u_P hw) (Fin.last (n + 1)) t
    have hm_s := hmeas u_c s (hsinks s hs) t
    rw [hlast_eq] at h1 h2
    rw [h_lift] at h1 h2
    exact h1.symm.trans (hm_s.trans h2)
  have hedge_P := isNetworkIdentifiableZeroICConstInput_orientedPath n (Set.mem_singleton _)
    f_P f'_P hf_P hf'_P hmeas_P 1 0 (by rw [Digraph.orientedPath_adj]; simp)
  have hP0 : P[(0 : Fin (n + 2)).1]'((0 : Fin (n + 2)).2.trans_eq hlen.symm) = a := by
    simp [hPeq]
  have hP1 : P[(1 : Fin (n + 2)).1]'((1 : Fin (n + 2)).2.trans_eq hlen.symm) = b := by
    simp [hPeq]
  change f (P[(1 : Fin (n + 2)).1]'_) (P[(0 : Fin (n + 2)).1]'_) =
      f' (P[(1 : Fin (n + 2)).1]'_) (P[(0 : Fin (n + 2)).1]'_) at hedge_P
  rwa [hP0, hP1] at hedge_P

/-- **Theorem 1 (`\label{th:Trees}`, Case 2)**: any finite oriented tree `D` is network-identifiable
in `IsZeroAnalytic` from multiple initial conditions and zero excitations whenever all sinks of `D`
are measured. -/
theorem isNetworkIdentifiableMultiICZeroInput_of_isOrientedTree {V : Type*} [Fintype V]
    {D : Digraph V} (htree : D.IsOrientedTree) {measured : Set V}
    (hsinks : ∀ s : V, D.IsSink s → s ∈ measured) :
    IsNetworkIdentifiableMultiICZeroInput D htree.isAcyclic IsZeroAnalytic measured := by
  intro f f' hf hf' hmeas b a hab
  obtain ⟨s, P, hs, hfromto, rest, hPeq⟩ := exists_directedPathFromTo_sink_of_adj htree hab
  set n : ℕ := rest.length
  have hlen : P.length = n + 2 := by rw [hPeq]; simp [n]
  let f_P : Fin (n + 2) → Fin (n + 2) → ℝ → ℝ :=
    fun i j ↦ f (P[i.1]'(i.2.trans_eq hlen.symm)) (P[j.1]'(j.2.trans_eq hlen.symm))
  let f'_P : Fin (n + 2) → Fin (n + 2) → ℝ → ℝ :=
    fun i j ↦ f' (P[i.1]'(i.2.trans_eq hlen.symm)) (P[j.1]'(j.2.trans_eq hlen.symm))
  have hf_P := isValidEdgeFamily_pullback_path hfromto.isDirectedPath hlen hf
  have hf'_P := isValidEdgeFamily_pullback_path hfromto.isDirectedPath hlen hf'
  have hmeas_P : MeasuredMultiICZeroInputEq (Digraph.orientedPath (n + 2))
      (isAcyclic_orientedPath (n + 2)) {Fin.last (n + 1)} f_P f'_P := by
    intro x₀_P i hi t
    rw [Set.mem_singleton_iff] at hi
    subst hi
    let x₀ : V → ℝ := pathLift P hlen x₀_P
    have hlast_eq := getElem_last_of_directedPathFromTo hfromto hlen
    have h_lift : (fun j : Fin (n + 2) ↦ x₀ (P[j.1]'(j.2.trans_eq hlen.symm))) = x₀_P :=
      funext fun j ↦ pathLift_getElem hfromto.isDirectedPath.nodup hlen x₀_P j
    have h1 := networkTrajectory_orientedPath_eq_of_isOrientedTree htree hfromto.isDirectedPath hlen
      (map_zero_of_valid hf) (fun _ hw ↦ pathLift_of_notMem hlen x₀_P hw)
      (fun _ _ ↦ rfl) (Fin.last (n + 1)) t
    have h2 := networkTrajectory_orientedPath_eq_of_isOrientedTree htree hfromto.isDirectedPath hlen
      (map_zero_of_valid hf') (fun _ hw ↦ pathLift_of_notMem hlen x₀_P hw)
      (fun _ _ ↦ rfl) (Fin.last (n + 1)) t
    have hm_s := hmeas x₀ s (hsinks s hs) t
    rw [hlast_eq] at h1 h2
    rw [h_lift] at h1 h2
    change networkTrajectory D htree.isAcyclic f x₀ 0 s t = _ at hm_s
    change networkTrajectory D htree.isAcyclic f x₀ 0 s t =
      networkTrajectory (Digraph.orientedPath (n + 2)) (isAcyclic_orientedPath (n + 2)) f_P x₀_P
        0 (Fin.last (n + 1)) t at h1
    change networkTrajectory D htree.isAcyclic f' x₀ 0 s t =
      networkTrajectory (Digraph.orientedPath (n + 2)) (isAcyclic_orientedPath (n + 2)) f'_P x₀_P
        0 (Fin.last (n + 1)) t at h2
    exact h1.symm.trans (hm_s.trans h2)
  have hedge_P := isNetworkIdentifiableMultiICZeroInput_orientedPath n (Set.mem_singleton _)
    f_P f'_P hf_P hf'_P hmeas_P 1 0 (by rw [Digraph.orientedPath_adj]; simp)
  have hP0 : P[(0 : Fin (n + 2)).1]'((0 : Fin (n + 2)).2.trans_eq hlen.symm) = a := by
    simp [hPeq]
  have hP1 : P[(1 : Fin (n + 2)).1]'((1 : Fin (n + 2)).2.trans_eq hlen.symm) = b := by
    simp [hPeq]
  change f (P[(1 : Fin (n + 2)).1]'_) (P[(0 : Fin (n + 2)).1]'_) =
      f' (P[(1 : Fin (n + 2)).1]'_) (P[(0 : Fin (n + 2)).1]'_) at hedge_P
  rwa [hP0, hP1] at hedge_P

/-- **Theorem 1 (`\label{th:Trees}`, general excitations)**: any finite oriented tree `D` is
network-identifiable in `IsZeroAnalytic` whenever all sinks of `D` are measured. -/
theorem isNetworkIdentifiable_of_isOrientedTree {V : Type*} [Fintype V]
    {D : Digraph V} (htree : D.IsOrientedTree) {measured : Set V}
    (hsinks : ∀ s : V, D.IsSink s → s ∈ measured) :
    IsNetworkIdentifiable D htree.isAcyclic IsZeroAnalytic measured :=
  isNetworkIdentifiable_of_zeroICConstInput
    (isNetworkIdentifiableZeroICConstInput_of_isOrientedTree htree hsinks)

/-- **Theorem 1 (`\label{th:Trees}`, Case 1 iff)**: on a nontrivial finite oriented tree `D`,
zero-IC constant-input identifiability in `IsZeroAnalytic` holds if and only if all sinks of `D`
are measured. -/
theorem isNetworkIdentifiableZeroICConstInput_isOrientedTree_iff {V : Type*} [Fintype V]
    [Nontrivial V] {D : Digraph V} (htree : D.IsOrientedTree) (measured : Set V) :
    IsNetworkIdentifiableZeroICConstInput D htree.isAcyclic IsZeroAnalytic measured ↔
      ∀ s : V, D.IsSink s → s ∈ measured := by
  refine ⟨fun hid s hs ↦ ?_, isNetworkIdentifiableZeroICConstInput_of_isOrientedTree htree⟩
  by_contra hsm
  exact not_isNetworkIdentifiableZeroICConstInput_of_unmeasured_sink
    htree.isAcyclic htree.connected_toSimpleGraphInclusive
    (fun _ hg ↦ hg.const_mul 2) hs hsm (isValidEdgeFamily_sq D) hid

/-- **Theorem 1 (`\label{th:Trees}`, Case 2 iff)**: on a nontrivial finite oriented tree `D`,
multi-IC zero-input identifiability in `IsZeroAnalytic` holds if and only if all sinks of `D`
are measured. -/
theorem isNetworkIdentifiableMultiICZeroInput_isOrientedTree_iff {V : Type*} [Fintype V]
    [Nontrivial V] {D : Digraph V} (htree : D.IsOrientedTree) (measured : Set V) :
    IsNetworkIdentifiableMultiICZeroInput D htree.isAcyclic IsZeroAnalytic measured ↔
      ∀ s : V, D.IsSink s → s ∈ measured := by
  refine ⟨fun hid s hs ↦ ?_, isNetworkIdentifiableMultiICZeroInput_of_isOrientedTree htree⟩
  by_contra hsm
  exact not_isNetworkIdentifiableMultiICZeroInput_of_unmeasured_sink
    htree.isAcyclic htree.connected_toSimpleGraphInclusive
    (fun _ hg ↦ hg.const_mul 2) hs hsm (isValidEdgeFamily_sq D) hid

/-- **Theorem 1 (`\label{th:Trees}`, full iff)**: on a nontrivial finite oriented tree `D`,
network identifiability in `IsZeroAnalytic` holds if and only if all sinks of `D` are measured. -/
theorem isNetworkIdentifiable_isOrientedTree_iff {V : Type*} [Fintype V]
    [Nontrivial V] {D : Digraph V} (htree : D.IsOrientedTree) (measured : Set V) :
    IsNetworkIdentifiable D htree.isAcyclic IsZeroAnalytic measured ↔
      ∀ s : V, D.IsSink s → s ∈ measured := by
  refine ⟨fun hid s hs ↦ ?_, isNetworkIdentifiable_of_isOrientedTree htree⟩
  by_contra hsm
  exact not_isNetworkIdentifiable_of_unmeasured_sink
    htree.isAcyclic htree.connected_toSimpleGraphInclusive
    (fun _ hg ↦ hg.const_mul 2) hs hsm (isValidEdgeFamily_sq D) hid

end TreeIdentifiability

section ExamplesAndWitnesses

/-- Concrete edge family for the 3-node path benchmark:
$f_{2,1}(x) = -2x + 1.25 x^2$ and $f_{3,2}(x) = -x + 0.7 x^2 - 0.6 x^3$ on `Digraph.orientedPath 3`.
-/
def ex1TreeEdges : Fin 3 → Fin 3 → ℝ → ℝ
  | 1, 0, x => -2 * x + 1.25 * x ^ 2
  | 2, 1, x => -x + 0.7 * x ^ 2 - 0.6 * x ^ 3
  | _, _, _ => 0

/-- Definitional unfolding of `ex1TreeEdges` at arc `(0, 1)`. -/
@[simp]
lemma ex1TreeEdges_one_zero (x : ℝ) : ex1TreeEdges 1 0 x = -2 * x + 1.25 * x ^ 2 := rfl

/-- Definitional unfolding of `ex1TreeEdges` at arc `(1, 2)`. -/
@[simp]
lemma ex1TreeEdges_two_one (x : ℝ) : ex1TreeEdges 2 1 x = -x + 0.7 * x ^ 2 - 0.6 * x ^ 3 := rfl

/-- Definitional unfolding of `ex1TreeEdges`. -/
lemma ex1TreeEdges_def (i j : Fin 3) (x : ℝ) :
    ex1TreeEdges i j x = match i, j with
      | 1, 0 => -2 * x + 1.25 * x ^ 2
      | 2, 1 => -x + 0.7 * x ^ 2 - 0.6 * x ^ 3
      | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Non-vacuity check: `ex1TreeEdges` is a valid edge family on `Digraph.orientedPath 3` in
`IsZeroAnalytic`. -/
theorem isValidEdgeFamily_ex1TreeEdges :
    IsValidEdgeFamily (Digraph.orientedPath 3) IsZeroAnalytic ex1TreeEdges := by
  have h10 : IsZeroAnalytic (ex1TreeEdges 1 0) := by
    rw [show ex1TreeEdges 1 0 = (fun x ↦ -2 * id x) + (fun x ↦ 1.25 * x ^ (1 + 1)) by
      ext x; simp]
    exact (isZeroAnalytic_id.const_mul (-2)).add ((isZeroAnalytic_pow_succ 1).const_mul 1.25)
  have h21 : IsZeroAnalytic (ex1TreeEdges 2 1) := by
    rw [show ex1TreeEdges 2 1 = (-id + fun x ↦ 0.7 * x ^ (1 + 1)) - fun x ↦ 0.6 * x ^ (2 + 1) by
      ext x; simp]
    exact ((isZeroAnalytic_id.neg).add ((isZeroAnalytic_pow_succ 1).const_mul 0.7)).sub
      ((isZeroAnalytic_pow_succ 2).const_mul 0.6)
  intro i j hji
  rw [Digraph.orientedPath_adj] at hji
  have hcases : (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) := by
    rw [Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]
    omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨h10, fun h0 ↦ ?_⟩
    have h1 := congrFun h0 1
    simp only [ex1TreeEdges_one_zero, Pi.zero_apply] at h1
    norm_num at h1
  · refine ⟨h21, fun h0 ↦ ?_⟩
    have h1 := congrFun h0 1
    simp only [ex1TreeEdges_two_one, Pi.zero_apply] at h1
    norm_num at h1

/-- Positive benchmark for the 3-node path example: measuring `{2}` identifies the network. -/
theorem isNetworkIdentifiable_ex1TreeEdges :
    IsNetworkIdentifiable (Digraph.orientedPath 3) (isAcyclic_orientedPath 3)
      IsZeroAnalytic ({2} : Set (Fin 3)) :=
  isNetworkIdentifiable_orientedPath 1 (Set.mem_singleton 2)

/-- Negative sharpness witness for the 3-node path example: measuring only `{0, 1}` fails to
identify `ex1TreeEdges`. -/
theorem not_isNetworkIdentifiable_ex1TreeEdges_nonSinks :
    ¬ IsNetworkIdentifiable (Digraph.orientedPath 3) (isAcyclic_orientedPath 3)
      IsZeroAnalytic ({0, 1} : Set (Fin 3)) :=
  not_isNetworkIdentifiable_of_unmeasured_sink (isAcyclic_orientedPath 3)
    (connected_orientedPath (by omega)) (fun _ hg ↦ hg.const_mul 2)
    (isSink_orientedPath_last 2) (by simp) isValidEdgeFamily_ex1TreeEdges

/-- Concrete edge family on the non-path branching oriented tree `Digraph.inStar 2` on `Fin 3`,
with two converging branches `1 → 0` and `2 → 0`. -/
def inStar2Edges : Fin 3 → Fin 3 → ℝ → ℝ
  | 0, 1, x => x ^ 2
  | 0, 2, x => x ^ 3
  | _, _, _ => 0

/-- Definitional unfolding of `inStar2Edges` at arc `(1, 0)`. -/
@[simp]
lemma inStar2Edges_zero_one (x : ℝ) : inStar2Edges 0 1 x = x ^ 2 := rfl

/-- Definitional unfolding of `inStar2Edges` at arc `(2, 0)`. -/
@[simp]
lemma inStar2Edges_zero_two (x : ℝ) : inStar2Edges 0 2 x = x ^ 3 := rfl

/-- Definitional unfolding of `inStar2Edges`. -/
lemma inStar2Edges_def (i j : Fin 3) (x : ℝ) :
    inStar2Edges i j x = match i, j with
      | 0, 1 => x ^ 2
      | 0, 2 => x ^ 3
      | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Non-vacuity check: `inStar2Edges` is a valid edge family on `Digraph.inStar 2` in
`IsZeroAnalytic`. -/
theorem isValidEdgeFamily_inStar2Edges :
    IsValidEdgeFamily (Digraph.inStar 2) IsZeroAnalytic inStar2Edges := by
  have h01 : IsZeroAnalytic (inStar2Edges 0 1) := by
    rw [show inStar2Edges 0 1 = fun x : ℝ ↦ x ^ (1 + 1) by ext x; simp]
    exact isZeroAnalytic_pow_succ 1
  have h02 : IsZeroAnalytic (inStar2Edges 0 2) := by
    rw [show inStar2Edges 0 2 = fun x : ℝ ↦ x ^ (2 + 1) by ext x; simp]
    exact isZeroAnalytic_pow_succ 2
  intro i j hji
  rw [Digraph.inStar_adj] at hji
  have hcases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) := by
    have hj0 : j.val ≠ 0 := fun h ↦ hji.1 (Fin.ext h)
    have hi0 : i.val = 0 := congrArg Fin.val hji.2
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]
    omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨h01, fun h0 ↦ ?_⟩
    have h1 := congrFun h0 1
    simp only [inStar2Edges_zero_one, Pi.zero_apply] at h1
    norm_num at h1
  · refine ⟨h02, fun h0 ↦ ?_⟩
    have h1 := congrFun h0 1
    simp only [inStar2Edges_zero_two, Pi.zero_apply] at h1
    norm_num at h1

/-- Positive benchmark for the non-path branching oriented tree `Digraph.inStar 2`: measuring the
unique sink `{0}` suffices for network identifiability. -/
theorem isNetworkIdentifiable_inStar2 :
    IsNetworkIdentifiable (Digraph.inStar 2) (Digraph.isOrientedTree_inStar 2).isAcyclic
      IsZeroAnalytic ({0} : Set (Fin 3)) := by
  refine isNetworkIdentifiable_of_isOrientedTree (Digraph.isOrientedTree_inStar 2) fun s hs ↦ ?_
  rw [Set.mem_singleton_iff]
  by_contra hs0
  exact hs 0 ((Digraph.inStar_adj 2 s 0).mpr ⟨hs0, rfl⟩)

/-- Negative sharpness witness for `Digraph.inStar 2`: measuring `∅` fails to identify
`inStar2Edges`. -/
theorem not_isNetworkIdentifiable_inStar2_empty :
    ¬ IsNetworkIdentifiable (Digraph.inStar 2) (Digraph.isOrientedTree_inStar 2).isAcyclic
      IsZeroAnalytic (∅ : Set (Fin 3)) :=
  not_isNetworkIdentifiable_of_unmeasured_sink (Digraph.isOrientedTree_inStar 2).isAcyclic
    (Digraph.isOrientedTree_inStar 2).connected_toSimpleGraphInclusive
    (fun _ hg ↦ hg.const_mul 2) (fun _ hw ↦ hw.1 rfl)
    (Set.notMem_empty 0) isValidEdgeFamily_inStar2Edges

end ExamplesAndWitnesses

end Papers.arxiv_2603_03943
