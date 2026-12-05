module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Abdelkader, David M. Mount, "Convex
   Approximation and the Hilbert Geometry", arXiv:2607.28885, https://arxiv.org/abs/2607.28885,
   DOI: https://doi.org/10.1137/1.9781611977936.2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28885.APMQuery
public import Papers.arxiv_2607_28885.EllipsoidRounding

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Module

/-!
# Constructive APM Preprocessing (Lemma 4.5)

This module formalizes Stage 3 and Lemma 4.5 (`apm-construction.lem`) of Abdelkader and Mount,
*"Convex Approximation and the Hilbert Geometry"* (`arXiv:2607.28885`), assembling Stages 1–3
into a fully constructive preprocessing algorithm for the APM data structure:

1. **Stage 1 (`HalfspacePruner`)**: cube-facet bucketing reduces `n` input halfspaces to
   `M = O_d(1 / ε^{d-1})` unit-normal halfspaces defining `K'` with `(1 - ε / (4γ)) • K ⊆ K' ⊆ K`
   and `d_{K'}(p, q) ≤ d_K(p, q) + log (8 / 7)` on `K_ε`.
2. **Stage 2 (`EllipsoidRounding`)**: symmetric two-sided cut rounding computes a `2√d`-approximate
   ellipsoid `E(A_x, x)` for each selected Delone center `x ∈ K'_{ε'}` in `O(d^3 M log (1 / ε))`
   operations.
3. **Stage 3 (`Construction`)**: greedy selection on a fine Euclidean grid inside `K'_{ε'}` yields
   a `2√d`-approximate Delone set `X ⊆ K'_{ε'}` containing `0`, and `Cslib.Algorithms.Ellipsoid.run`
   constructs the bounded-degree intersection graph `G` on `X` in total preprocessing work
   `O_{d,γ}(n + (1 / ε)^{2d})`.

## Main definitions

* `Papers.arxiv_2607_28885.APMDataStructure`
* `Papers.arxiv_2607_28885.constructAPM`

## Main results

* `Papers.arxiv_2607_28885.apm_construction` (**Lemma 4.5**, `apm-construction.lem`)
-/

public section

namespace Papers.arxiv_2607_28885

open Metric Set Topology Matrix
open scoped Pointwise

/-! ### Constructive Parameters and Greedy Grid Delone Packing -/

/-- Packing parameter `λ_p' = 1 / (512 d)` for `2√d`-rounded Macbeath ellipsoids. -/
noncomputable abbrev approxLamP (d : ℕ) : ℝ := 1 / (512 * (d : ℝ))

/-- Marking radius `λ_mark = 1 / (64 √d)` used during greedy grid selection. -/
noncomputable abbrev approxLamMark (d : ℕ) : ℝ := 1 / (64 * Real.sqrt d)

/-- Covering radius `λ_c' = 1 / 2` for the constructed APM graph. -/
noncomputable abbrev approxLamC : ℝ := 1 / 2

/-- Inflated ellipsoid radius `5 / 8` used by the `Cslib.Algorithms.Ellipsoid` edge builder. -/
noncomputable abbrev approxLamTest : ℝ := 5 / 8

/-- Grid point indexed by `idx : Fin d → Fin (m + 1)` with spacing `h_step` on `[-1/2, 1/2]ᵈ`. -/
private noncomputable def gridPoint {d m : ℕ} (h_step : ℝ)
    (idx : Fin d → Fin (m + 1)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j => -(1 / 2 : ℝ) + ((idx j : ℕ) : ℝ) * h_step

/-- Candidate list on `[-1/2, 1/2]ᵈ` with spacing `h_step`, always starting at the origin `0`. -/
private noncomputable def gridCandidates (d : ℕ) (h_step : ℝ) :
    List (EuclideanSpace ℝ (Fin d)) :=
  let m := Nat.ceil (1 / h_step)
  0 :: (Finset.univ : Finset (Fin d → Fin (m + 1))).toList.map (gridPoint h_step)

private theorem gridCandidates_length (d : ℕ) (h_step : ℝ) :
    (gridCandidates d h_step).length = 1 + (Nat.ceil (1 / h_step) + 1) ^ d := by
  unfold gridCandidates
  simp [Finset.length_toList]
  omega

/-- Every point `y' ∈ [-1/2, 1/2]ᵈ` is within Euclidean distance `√d * h_step` of some candidate
in `gridCandidates d h_step`. -/
private theorem exists_gridCandidate_near {d : ℕ} {h_step : ℝ} (hh : 0 < h_step)
    {y' : EuclideanSpace ℝ (Fin d)} (hy' : ∀ j : Fin d, |y'.ofLp j| ≤ 1 / 2) :
    ∃ g ∈ gridCandidates d h_step, ‖y' - g‖ ≤ Real.sqrt d * h_step := by
  set m := Nat.ceil (1 / h_step)
  have hm_ge : 1 / h_step ≤ (m : ℝ) := Nat.le_ceil _
  let idx : Fin d → Fin (m + 1) := fun j =>
    ⟨min m (Nat.floor ((y'.ofLp j + 1 / 2) / h_step)), Nat.lt_succ_of_le (min_le_left _ _)⟩
  refine ⟨gridPoint h_step idx, ?_, ?_⟩
  · unfold gridCandidates
    apply List.mem_cons_of_mem
    exact List.mem_map.2 ⟨idx, Finset.mem_toList.2 (Finset.mem_univ idx), rfl⟩
  · have hcoord : ∀ j : Fin d, |y'.ofLp j - (gridPoint h_step idx).ofLp j| ≤ h_step := by
      intro j
      have hlo : -(1 / 2 : ℝ) ≤ y'.ofLp j := (abs_le.1 (hy' j)).1
      have hhi : y'.ofLp j ≤ 1 / 2 := (abs_le.1 (hy' j)).2
      have hq_nn : 0 ≤ (y'.ofLp j + 1 / 2) / h_step := div_nonneg (by linarith) hh.le
      have hq_le : (y'.ofLp j + 1 / 2) / h_step ≤ (m : ℝ) :=
        (div_le_div_of_nonneg_right (by linarith) hh.le).trans hm_ge
      have hfl_le : Nat.floor ((y'.ofLp j + 1 / 2) / h_step) ≤ m := Nat.floor_le_of_le hq_le
      set q := Nat.floor ((y'.ofLp j + 1 / 2) / h_step)
      have hidx_val : ((idx j : ℕ) : ℝ) = (q : ℝ) := by
        dsimp [idx, q]; rw [min_eq_right hfl_le]
      have hge : (q : ℝ) ≤ (y'.ofLp j + 1 / 2) / h_step := Nat.floor_le hq_nn
      have hlt : (y'.ofLp j + 1 / 2) / h_step < (q : ℝ) + 1 := Nat.lt_floor_add_one _
      have h1 : (q : ℝ) * h_step ≤ y'.ofLp j + 1 / 2 := (le_div_iff₀ hh).1 hge
      have h2 : y'.ofLp j + 1 / 2 < ((q : ℝ) + 1) * h_step := (div_lt_iff₀ hh).1 hlt
      change |y'.ofLp j - (-(1 / 2 : ℝ) + ((idx j : ℕ) : ℝ) * h_step)| ≤ h_step
      rw [hidx_val, abs_le]
      constructor <;> linarith
    have hsq : ‖y' - gridPoint h_step idx‖ ^ 2 ≤ (Real.sqrt d * h_step) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      calc ∑ j : Fin d, ‖(y' - gridPoint h_step idx).ofLp j‖ ^ 2
          ≤ ∑ _j : Fin d, h_step ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hj : ‖(y' - gridPoint h_step idx).ofLp j‖ =
                |y'.ofLp j - (gridPoint h_step idx).ofLp j| := rfl
            rw [hj]
            exact pow_le_pow_left₀ (abs_nonneg _) (hcoord j) 2
        _ = (d : ℝ) * h_step ^ 2 := by simp [Finset.sum_const]
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hrt

/-- Greedy Delone selection scanning `cands`: retains `g` when `g ∈ (1 - 2 ε' / γ') • K'`
and `g` lies outside the `approxLamMark d`-scaled rounded ellipsoid of every already-selected
center `p ∈ acc`. Returns `(center, A)` pairs with `A = (roundMacbeath H' center N_round).1`. -/
noncomputable def greedyPack {d : ℕ} (H' : List (Halfspace d)) (γ' ε' : ℝ) (N_round : ℕ)
    (cands : List (EuclideanSpace ℝ (Fin d))) :
    List (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) := by
  classical
  let scale : ℝ := (approxLamMark d) ^ 2 * (4 * (d : ℝ))⁻¹
  exact cands.foldl (fun acc g =>
    if (∀ h ∈ H', inner ℝ h.normal g ≤ (1 - 2 * ε' / γ') * h.offset) ∧
       (∀ p ∈ acc,
         1 < (g.ofLp - p.1.ofLp) ⬝ᵥ ((scale • p.2)⁻¹ *ᵥ (g.ofLp - p.1.ofLp))) then
      acc ++ [(g, (roundMacbeath H' g N_round).1)]
    else acc) []

/-- Exact halfspace characterization of `erosion γ' ε' K'` when `K' = polytopeOfHalfspaces H'`. -/
private theorem mem_erosion_iff_halfspaces {d : ℕ} {γ' ε' : ℝ}
    {K' : ConvexBody (EuclideanSpace ℝ (Fin d))} {H' : List (Halfspace d)}
    (hK'H' : (K' : Set _) = polytopeOfHalfspaces H')
    (hγ' : 0 < γ') (hε' : 2 * ε' < γ') (g : EuclideanSpace ℝ (Fin d)) :
    g ∈ erosion γ' ε' K' ↔ ∀ h ∈ H', inner ℝ h.normal g ≤ (1 - 2 * ε' / γ') * h.offset := by
  have hc_pos : 0 < 1 - 2 * ε' / γ' := by rw [sub_pos, div_lt_one hγ']; exact hε'
  rw [mem_erosion_iff]
  constructor
  · rintro ⟨y, hyK', rfl⟩ h hh
    rw [hK'H', mem_polytopeOfHalfspaces_iff] at hyK'
    rw [real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left (hyK' h hh) hc_pos.le
  · intro hall
    refine ⟨(1 - 2 * ε' / γ')⁻¹ • g, ?_,
      by rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]⟩
    rw [hK'H', mem_polytopeOfHalfspaces_iff]
    intro h hh
    rw [real_inner_smul_right]
    have h1 := mul_le_mul_of_nonneg_left (hall h hh) (inv_nonneg.2 hc_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at h1
    exact h1

/-- Structural invariants of `greedyPack`: every entry lies in `erosion γ' ε' K'` with
`p.2 = (roundMacbeath H' p.1 N_round).1`, earlier entries exclude later entries from their
`approxLamMark d`-ellipsoid, every `g ∈ cands ∩ erosion γ' ε' K'` is covered by some entry's
`approxLamMark d`-ellipsoid, and if `0` is the head of `cands` then `0` is selected. -/
private theorem greedyPack_invariants {d : ℕ} {γ' ε' : ℝ}
    {K' : ConvexBody (EuclideanSpace ℝ (Fin d))} {H' : List (Halfspace d)}
    (hK' : IsCanonicalForm γ' K') (hK'H' : (K' : Set _) = polytopeOfHalfspaces H')
    (hε' : 2 * ε' < γ') (N_round : ℕ)
    (cands : List (EuclideanSpace ℝ (Fin d))) :
    let scale : ℝ := (approxLamMark d) ^ 2 * (4 * (d : ℝ))⁻¹
    let res := greedyPack H' γ' ε' N_round cands
    (∀ p ∈ res, p.1 ∈ erosion γ' ε' K' ∧ p.2 = (roundMacbeath H' p.1 N_round).1) ∧
    (res.Pairwise (fun p q =>
      p.1 ≠ q.1 ∧ q.1.ofLp ∉ Matrix.ellipsoid (scale • p.2) p.1.ofLp)) ∧
    (∀ g ∈ cands, g ∈ erosion γ' ε' K' →
      ∃ p ∈ res, g.ofLp ∈ Matrix.ellipsoid (scale • p.2) p.1.ofLp) ∧
    (cands.head? = some 0 → ∃ p ∈ res, p.1 = 0) := by
  classical
  set scale : ℝ := (approxLamMark d) ^ 2 * (4 * (d : ℝ))⁻¹
  let step : List (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) →
      EuclideanSpace ℝ (Fin d) →
      List (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) :=
    fun acc g =>
      if (∀ h ∈ H', inner ℝ h.normal g ≤ (1 - 2 * ε' / γ') * h.offset) ∧
         (∀ p ∈ acc,
           1 < (g.ofLp - p.1.ofLp) ⬝ᵥ ((scale • p.2)⁻¹ *ᵥ (g.ofLp - p.1.ofLp))) then
        acc ++ [(g, (roundMacbeath H' g N_round).1)]
      else acc
  have hfold_inv :
      ∀ (l : List (EuclideanSpace ℝ (Fin d)))
        (acc : List (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ)),
        (∀ p ∈ acc, p.1 ∈ erosion γ' ε' K' ∧ p.2 = (roundMacbeath H' p.1 N_round).1) →
        acc.Pairwise (fun p q =>
          p.1 ≠ q.1 ∧ q.1.ofLp ∉ Matrix.ellipsoid (scale • p.2) p.1.ofLp) →
        let out := l.foldl step acc
        (∀ p ∈ acc, p ∈ out) ∧
        (∀ p ∈ out, p.1 ∈ erosion γ' ε' K' ∧ p.2 = (roundMacbeath H' p.1 N_round).1) ∧
        (out.Pairwise (fun p q =>
          p.1 ≠ q.1 ∧ q.1.ofLp ∉ Matrix.ellipsoid (scale • p.2) p.1.ofLp)) ∧
        (∀ g ∈ l, g ∈ erosion γ' ε' K' →
          ∃ p ∈ out, g.ofLp ∈ Matrix.ellipsoid (scale • p.2) p.1.ofLp) := by
    intro l
    induction l with
    | nil =>
      intro acc h1 h2
      exact ⟨fun _ hp => hp, h1, h2, fun _ hg => by simp at hg⟩
    | cons g gs ih =>
      intro acc h1 h2
      simp only [List.foldl_cons]
      have hstep_sub : ∀ p ∈ acc, p ∈ step acc g := by
        intro p hp; dsimp only [step]; split_ifs
        · exact List.mem_append_left _ hp
        · exact hp
      have hstep_1 : ∀ p ∈ step acc g,
          p.1 ∈ erosion γ' ε' K' ∧ p.2 = (roundMacbeath H' p.1 N_round).1 := by
        intro p hp; dsimp only [step] at hp; split_ifs at hp with hcond
        · rcases List.mem_append.1 hp with ha | hb
          · exact h1 p ha
          · simp only [List.mem_singleton] at hb
            subst hb
            exact ⟨(mem_erosion_iff_halfspaces hK'H' hK'.γ_pos hε' g).2 hcond.1, rfl⟩
        · exact h1 p hp
      have hstep_2 : (step acc g).Pairwise (fun p q =>
          p.1 ≠ q.1 ∧ q.1.ofLp ∉ Matrix.ellipsoid (scale • p.2) p.1.ofLp) := by
        dsimp only [step]; split_ifs with hcond
        · rw [List.pairwise_append]
          refine ⟨h2, List.pairwise_singleton _ _, fun p hp q hq => ?_⟩
          simp only [List.mem_singleton] at hq
          subst hq
          have hgt := hcond.2 p hp
          have hnot_mem : g.ofLp ∉ Matrix.ellipsoid (scale • p.2) p.1.ofLp := by
            rw [Matrix.mem_ellipsoid]; exact not_le.2 hgt
          have hne : p.1 ≠ g := by
            rintro rfl
            exact hnot_mem (Matrix.center_mem_ellipsoid _ _)
          exact ⟨hne, hnot_mem⟩
        · exact h2
      obtain ⟨hsub_gs, hout1, hout2, hcov_gs⟩ := ih (step acc g) hstep_1 hstep_2
      refine ⟨fun p hp => hsub_gs p (hstep_sub p hp), hout1, hout2, fun x hx hx_er => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx_gs
      · by_cases hall : ∀ p ∈ acc,
            1 < (x.ofLp - p.1.ofLp) ⬝ᵥ ((scale • p.2)⁻¹ *ᵥ (x.ofLp - p.1.ofLp))
        · have hx_in_step : (x, (roundMacbeath H' x N_round).1) ∈ step acc x := by
            dsimp only [step]
            have hcond : (∀ h ∈ H', inner ℝ h.normal x ≤ (1 - 2 * ε' / γ') * h.offset) ∧
                ∀ p ∈ acc, 1 < (x.ofLp - p.1.ofLp) ⬝ᵥ ((scale • p.2)⁻¹ *ᵥ (x.ofLp - p.1.ofLp)) :=
              ⟨(mem_erosion_iff_halfspaces hK'H' hK'.γ_pos hε' x).1 hx_er, hall⟩
            rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
            exact List.mem_append_right _ (List.mem_singleton_self _)
          exact ⟨(x, (roundMacbeath H' x N_round).1), hsub_gs _ hx_in_step,
            Matrix.center_mem_ellipsoid _ _⟩
        · push Not at hall
          obtain ⟨p, hp_acc, hp_le⟩ := hall
          exact ⟨p, hsub_gs p (hstep_sub p hp_acc), Matrix.mem_ellipsoid.2 hp_le⟩
      · exact hcov_gs x hx_gs hx_er
  have hgreedy_eq : greedyPack H' γ' ε' N_round cands = cands.foldl step [] := by
    unfold greedyPack
    congr 1
  rw [hgreedy_eq]
  obtain ⟨_, h1, h2, h3⟩ := hfold_inv cands [] (by simp) List.Pairwise.nil
  refine ⟨h1, h2, h3, ?_⟩
  intro hhead
  cases cands with
  | nil => simp at hhead
  | cons c cs =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    simp only [List.foldl_cons]
    have h0_er : (0 : EuclideanSpace ℝ (Fin d)) ∈ erosion γ' ε' K' :=
      zero_mem_erosion hK'.zero_mem
    have hstep0 : step [] 0 = [(0, (roundMacbeath H' 0 N_round).1)] := by
      dsimp only [step]
      have hcond : (∀ h ∈ H', inner ℝ h.normal (0 : EuclideanSpace ℝ (Fin d)) ≤
          (1 - 2 * ε' / γ') * h.offset) ∧
          ∀ p ∈ ([] : List (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ)),
            1 < ((0 : EuclideanSpace ℝ (Fin d)).ofLp - p.1.ofLp) ⬝ᵥ
              ((scale • p.2)⁻¹ *ᵥ ((0 : EuclideanSpace ℝ (Fin d)).ofLp - p.1.ofLp)) :=
        ⟨(mem_erosion_iff_halfspaces hK'H' hK'.γ_pos hε' 0).1 h0_er, by simp⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), List.nil_append]
    rw [hstep0]
    have h1' : ∀ p ∈ [(0, (roundMacbeath H' 0 N_round).1)],
        p.1 ∈ erosion γ' ε' K' ∧ p.2 = (roundMacbeath H' p.1 N_round).1 := by
      intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact ⟨h0_er, rfl⟩
    obtain ⟨hsub, _, _, _⟩ := hfold_inv cs [(0, (roundMacbeath H' 0 N_round).1)] h1'
      (List.pairwise_singleton _ _)
    exact ⟨(0, (roundMacbeath H' 0 N_round).1), hsub _ (List.mem_singleton_self _), rfl⟩

/-! ### Constructive APM Data Structure Packaging -/

/-- Explicit APM data structure produced by Stage 1–3 preprocessing:
stores a finite center set `centers ⊆ K`, root vertex `root`, positive-definite covering ellipsoid
matrix `covMatrix x` at each center, adjacency graph `graph`, exact real-RAM construction operation
count `constructionOps`, and storage word count `spaceWords`. -/
structure APMDataStructure (d : ℕ) where
  /-- Finite set of approximate Delone centers inside `K`. -/
  centers : Finset (EuclideanSpace ℝ (Fin d))
  /-- Distinguished root vertex covering the origin. -/
  root : { x // x ∈ centers }
  /-- Positive-definite matrix defining the covering ellipsoid centered at each vertex. -/
  covMatrix : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ
  /-- Bounded-degree intersection graph on `centers`. -/
  graph : SimpleGraph { x // x ∈ centers }
  /-- Exact real-RAM preprocessing operation count across Stages 1–3. -/
  constructionOps : ℕ

/-- The covering ellipsoid `E_cov(x) = Matrix.ellipsoid (ds.covMatrix x) x` at vertex `x`. -/
def APMDataStructure.covEllipsoid {d : ℕ} (ds : APMDataStructure d)
    (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  WithLp.toLp 2 '' Matrix.ellipsoid (ds.covMatrix x) x.ofLp

/-- Every vertex `x` lies in its own covering ellipsoid `ds.covEllipsoid x`. -/
theorem APMDataStructure.self_mem_covEllipsoid {d : ℕ} (ds : APMDataStructure d)
    (x : EuclideanSpace ℝ (Fin d)) : x ∈ ds.covEllipsoid x :=
  ⟨x.ofLp, by simp [Matrix.mem_ellipsoid], rfl⟩

/-- Storage size (real-RAM words) of `ds`: centers + ellipsoid matrices + adjacency lists. -/
noncomputable def APMDataStructure.spaceWords {d : ℕ} (ds : APMDataStructure d) : ℕ := by
  classical
  exact apmStorageSize ds.graph

/-- Maximum degree of `ds.graph`. -/
noncomputable def APMDataStructure.maxDegree {d : ℕ} (ds : APMDataStructure d) : ℕ := by
  classical
  exact ds.graph.maxDegree

/-- Standard APM query for `q ∈ ℝᵈ` starting from `0` at `ds.root`. -/
noncomputable def APMDataStructure.query {d : ℕ} (ds : APMDataStructure d)
    (q : EuclideanSpace ℝ (Fin d)) : APMSearchResult ds.centers :=
  apmSearch ds.covEllipsoid ds.centers 0 q ds.root

/-- Finger-search APM query for `q` starting from `p` at `finger`. -/
noncomputable def APMDataStructure.fingerQuery {d : ℕ} (ds : APMDataStructure d)
    (p q : EuclideanSpace ℝ (Fin d)) (finger : { x // x ∈ ds.centers }) :
    APMSearchResult ds.centers :=
  apmSearch ds.covEllipsoid ds.centers p q finger

/-- **Constructive Stage 1–3 APM Builder (`constructAPM`)**:
given `1 ≤ d`, `γ`, `ε`, and halfspace list `H`, runs:
1. `H' := pruneHalfspaces hd γ ε H`
2. `pairs := greedyPack H' γ' ε' N_round (gridCandidates d h_step)`
3. `graph` edges via `Cslib.Algorithms.Ellipsoid`-backed `ellipsoidsIntersectTest` on
   `5 / 8`-inflated rounded ellipsoids for `N_edge` steps. -/
noncomputable def constructAPM {d : ℕ} (hd : 1 ≤ d) (γ ε : ℝ)
    (H : List (Halfspace d)) : APMDataStructure d := by
  classical
  let γ' : ℝ := (7 / 8 : ℝ) * γ
  let ε' : ℝ := (7 / 16 : ℝ) * ε
  let H' := pruneHalfspaces hd γ ε H
  let N_round : ℕ := Nat.ceil (2 * (d : ℝ) * Real.log (1 / ε') / Real.log (4 / 3)) + 1
  let h_step : ℝ := (γ' * ε') / (512 * (d : ℝ))
  let cands := gridCandidates d h_step
  let pairs := greedyPack H' γ' ε' N_round cands
  let rawX : Finset (EuclideanSpace ℝ (Fin d)) := (pairs.map Prod.fst).toFinset
  let X : Finset (EuclideanSpace ℝ (Fin d)) := insert 0 rawX
  let root : { x // x ∈ X } := ⟨0, Finset.mem_insert_self 0 rawX⟩
  let A_of : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun x => (roundMacbeath H' x N_round).1
  let covMat : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun x => ((approxLamC ^ 2) * (4 * (d : ℝ))⁻¹) • A_of x
  let testMat : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun x => ((approxLamTest ^ 2) * (4 * (d : ℝ))⁻¹) • A_of x
  let N_edge : ℕ :=
    Nat.ceil (2 * (d : ℝ) * ((d : ℝ) + 1) * Real.log (8 * Real.sqrt d / ε')) + 1
  let G : SimpleGraph { x // x ∈ X } :=
    { Adj := fun u v =>
        u ≠ v ∧
          (ellipsoidsIntersectTest (testMat u.1) u.1.ofLp (testMat v.1) v.1.ofLp N_edge = true ∨
           ellipsoidsIntersectTest (testMat v.1) v.1.ofLp (testMat u.1) u.1.ofLp N_edge = true)
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  -- Explicit real-RAM operation count across Stages 1, 2, and 3:
  let stage1Ops : ℕ :=
    H.length * d + 2 * d * (Nat.ceil (2 / (ε / (16 * (d : ℝ)))) + 1) ^ (d - 1)
  let stage2And3aOps : ℕ :=
    cands.length * (H'.length * d + X.card * (d * d)) +
      X.card * N_round * H'.length * (d * d)
  let stage3bOps : ℕ := X.card * X.card * N_edge * (d * d)
  exact { centers := X
          root := root
          covMatrix := covMat
          graph := G
          constructionOps := stage1Ops + stage2And3aOps + stage3bOps }

/-- The root vertex of `constructAPM` is always the origin `0`. -/
theorem constructAPM_root_val {d : ℕ} (hd : 1 ≤ d) (γ ε : ℝ) (H : List (Halfspace d)) :
    (constructAPM hd γ ε H).root.1 = 0 := by rfl

private theorem constructAPM_constructionOps {d : ℕ} (hd : 1 ≤ d) (γ ε : ℝ)
    (H : List (Halfspace d)) :
    let γ' : ℝ := (7 / 8 : ℝ) * γ
    let ε' : ℝ := (7 / 16 : ℝ) * ε
    let H' := pruneHalfspaces hd γ ε H
    let N_round : ℕ := Nat.ceil (2 * (d : ℝ) * Real.log (1 / ε') / Real.log (4 / 3)) + 1
    let h_step : ℝ := (γ' * ε') / (512 * (d : ℝ))
    let cands := gridCandidates d h_step
    let N_edge : ℕ :=
      Nat.ceil (2 * (d : ℝ) * ((d : ℝ) + 1) * Real.log (8 * Real.sqrt d / ε')) + 1
    let ds := constructAPM hd γ ε H
    ds.constructionOps =
      (H.length * d + 2 * d * (Nat.ceil (2 / (ε / (16 * (d : ℝ)))) + 1) ^ (d - 1)) +
      (cands.length * (H'.length * d + ds.centers.card * (d * d)) +
        ds.centers.card * N_round * H'.length * (d * d)) +
      ds.centers.card * ds.centers.card * N_edge * (d * d) := rfl

/-! ### Elementary Growth Bounds for Preprocessing Analysis -/

private theorem log_le_self_of_one_le {u : ℝ} (hu : 1 ≤ u) : Real.log u ≤ u :=
  (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)

/-! ### Factored Sub-Lemmas for Lemma 4.5 -/

/-- Pairwise disjointness of the `approxLamP d`-scaled rounded ellipsoids at centers selected by
`greedyPack`. -/
private theorem constructAPM_pairwiseDisjoint {d : ℕ} (hd1 : 1 ≤ d) {γ' ε' : ℝ}
    {K' : ConvexBody (EuclideanSpace ℝ (Fin d))} {H' : List (Halfspace d)}
    (hK' : IsCanonicalForm γ' K') (hε'0 : 0 < ε') (hε' : 2 * ε' < γ')
    {N_round : ℕ}
    {pairs : List (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ)}
    (hp_inv : ∀ p ∈ pairs, p.1 ∈ erosion γ' ε' K' ∧ p.2 = (roundMacbeath H' p.1 N_round).1)
    (hp_pair : pairs.Pairwise (fun p q =>
      p.1 ≠ q.1 ∧ q.1.ofLp ∉
        Matrix.ellipsoid (((approxLamMark d) ^ 2 * (4 * (d : ℝ))⁻¹) • p.2) p.1.ofLp))
    {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hX_eq : X = (pairs.map Prod.fst).toFinset)
    (L : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)))
    (hL_sub : ∀ x ∈ erosion γ' ε' K', ∀ r : ℝ, 0 ≤ r →
      (fun u => x + r • L x u) '' Metric.closedBall 0 1 ⊆ macbeathRegion K' r x)
    (hL_sup : ∀ x ∈ erosion γ' ε' K', ∀ r : ℝ, 0 ≤ r →
      macbeathRegion K' r x ⊆
        (fun u => x + (r * (2 * Real.sqrt d)) • L x u) '' Metric.closedBall 0 1)
    (hL_ell : ∀ x ∈ erosion γ' ε' K', ∀ r : ℝ, 0 < r →
      (fun u => x + r • L x u) '' Metric.closedBall 0 1 =
        WithLp.toLp 2 ''
          Matrix.ellipsoid (((r ^ 2) * (4 * (d : ℝ))⁻¹) • (roundMacbeath H' x N_round).1)
            x.ofLp) :
    (X : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint
      (fun x => (fun u => x + approxLamP d • L x u) '' Metric.closedBall 0 1) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd1
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.2 hd_pos
  have hγ'0 : 0 < γ' := hK'.γ_pos
  have hlamP0 : 0 < approxLamP d := by dsimp [approxLamP]; positivity
  have hlamP5 : approxLamP d ≤ 1 / 5 := by
    dsimp [approxLamP]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    linarith
  have hlamP1 : approxLamP d < 1 := lt_of_le_of_lt hlamP5 (by norm_num)
  have hr_cov_pos : 0 < approxLamMark d := by dsimp [approxLamMark]; positivity
  have hX_sub_er : ∀ x ∈ X, x ∈ erosion γ' ε' K' := by
    intro x hx
    rw [hX_eq] at hx
    rcases List.mem_map.1 (List.mem_toFinset.1 hx) with ⟨p, hp, rfl⟩
    exact (hp_inv p hp).1
  have hnot_mark : ∀ a b : EuclideanSpace ℝ (Fin d),
      a ∈ erosion γ' ε' K' → b ∈ erosion γ' ε' K' →
      (∃ w, w ∈ (fun u => a + approxLamP d • L a u) '' Metric.closedBall 0 1 ∧
            w ∈ (fun u => b + approxLamP d • L b u) '' Metric.closedBall 0 1) →
      b.ofLp ∈ Matrix.ellipsoid
        (((approxLamMark d) ^ 2 * (4 * (d : ℝ))⁻¹) • (roundMacbeath H' a N_round).1) a.ofLp := by
    intro a b ha_er hb_er ⟨w, hwa, hwb⟩
    have ha_K' := erosion_subset hK'.zero_mem hγ'0 hε'0.le hε'.le ha_er
    have hb_K' := erosion_subset hK'.zero_mem hγ'0 hε'0.le hε'.le hb_er
    have hinter : (macbeathRegion K' (approxLamP d) a ∩
        macbeathRegion K' (approxLamP d) b).Nonempty :=
      ⟨w, hL_sub a ha_er (approxLamP d) hlamP0.le hwa,
        hL_sub b hb_er (approxLamP d) hlamP0.le hwb⟩
    have hexp := expansion_containment hlamP0 hlamP1 ha_K' hinter (α := 0) le_rfl
    have hb_M0 : b ∈ macbeathRegion K' 0 b := center_mem_macbeathRegion hb_K' 0
    have hb_M := hexp (by simpa using hb_M0)
    have h1m : 0 < 1 - approxLamP d := by linarith
    set β_rad : ℝ := (2 + 0 * (1 + approxLamP d)) / (1 - approxLamP d) * approxLamP d
    have hβ_nn : 0 ≤ β_rad := by dsimp [β_rad]; positivity
    have hβ_le : β_rad * (2 * Real.sqrt d) ≤ approxLamMark d := by
      have hdiv : 2 / (1 - approxLamP d) ≤ 4 := by rw [div_le_iff₀ h1m]; linarith
      have hcalc : 4 * approxLamP d * (2 * Real.sqrt d) = approxLamMark d := by
        dsimp [approxLamP, approxLamMark]
        have hsq : Real.sqrt d * Real.sqrt d = (d : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg d)
        field_simp [hd_pos.ne', hsd_pos.ne']
        nlinarith
      have h0 : β_rad * (2 * Real.sqrt d) =
          (2 / (1 - approxLamP d)) * (approxLamP d * (2 * Real.sqrt d)) := by dsimp [β_rad]; ring
      rw [h0]
      calc (2 / (1 - approxLamP d)) * (approxLamP d * (2 * Real.sqrt d))
          ≤ 4 * (approxLamP d * (2 * Real.sqrt d)) := by gcongr
        _ = approxLamMark d := by linarith
    have hb_E := hL_sup a ha_er β_rad hβ_nn hb_M
    have hb_mark : b ∈ (fun u => a + approxLamMark d • L a u) '' Metric.closedBall 0 1 := by
      rcases hb_E with ⟨u, hu, hueq⟩
      set ratio : ℝ := (β_rad * (2 * Real.sqrt d)) / approxLamMark d
      have hr_le1 : ratio ≤ 1 := (div_le_one hr_cov_pos).2 hβ_le
      have hr_nn : 0 ≤ ratio := div_nonneg (by positivity) hr_cov_pos.le
      refine ⟨ratio • u, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
        rw [norm_smul, Real.norm_of_nonneg hr_nn]
        nlinarith [norm_nonneg u]
      · dsimp only
        rw [map_smul, smul_smul, mul_div_cancel₀ _ hr_cov_pos.ne']
        exact hueq
    rw [hL_ell a ha_er (approxLamMark d) hr_cov_pos] at hb_mark
    rcases hb_mark with ⟨v, hv, hveq⟩
    have : b.ofLp = v := congrArg WithLp.ofLp hveq.symm
    rwa [this]
  have hord : ∀ {R : (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) →
        (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ) → Prop}
      {l : List (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ)},
      l.Pairwise R → ∀ {a b}, a ∈ l → b ∈ l → a ≠ b → R a b ∨ R b a := by
    intro R l hl
    induction hl with
    | nil => intro _ _ ha; simp at ha
    | cons h1 _ ih =>
      intro a b ha hb hab
      rcases List.mem_cons.1 ha with rfl | ha'
      · rcases List.mem_cons.1 hb with rfl | hb'
        · exact absurd rfl hab
        · exact Or.inl (h1 b hb')
      · rcases List.mem_cons.1 hb with rfl | hb'
        · exact Or.inr (h1 a ha')
        · exact ih ha' hb' hab
  intro x hx y hy hxy
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro z hzx hzy
  have hx_er : x ∈ erosion γ' ε' K' := hX_sub_er x hx
  have hy_er : y ∈ erosion γ' ε' K' := hX_sub_er y hy
  have hx_raw : x ∈ (pairs.map Prod.fst).toFinset := by rwa [← hX_eq]
  have hy_raw : y ∈ (pairs.map Prod.fst).toFinset := by rwa [← hX_eq]
  rcases List.mem_map.1 (List.mem_toFinset.1 hx_raw) with ⟨px, hpx, hpx_eq⟩
  rcases List.mem_map.1 (List.mem_toFinset.1 hy_raw) with ⟨py, hpy, hpy_eq⟩
  have hpx_ne_py : px ≠ py := fun heq => hxy (by rw [← hpx_eq, ← hpy_eq, heq])
  rcases hord hp_pair hpx hpy hpx_ne_py with h1 | h2
  · have hpx2 : px.2 = (roundMacbeath H' x N_round).1 := by
      rw [← hpx_eq]; exact (hp_inv px hpx).2
    rw [hpx_eq, hpy_eq, hpx2] at h1
    exact h1.2 (hnot_mark x y hx_er hy_er ⟨z, hzx, hzy⟩)
  · have hpy2 : py.2 = (roundMacbeath H' y N_round).1 := by
      rw [← hpy_eq]; exact (hp_inv py hpy).2
    rw [hpx_eq, hpy_eq, hpy2] at h2
    exact h2.2 (hnot_mark y x hy_er hx_er ⟨z, hzy, hzx⟩)

/-- Hilbert-ball covering of `erosion γ' ε' K'` by the `approxLamC`-scaled rounded ellipsoids of
centers selected by `greedyPack` on the fine grid `gridCandidates d h_step`. -/
private theorem constructAPM_ball_covering {d : ℕ} (hd1 : 1 ≤ d) {γ' ε' : ℝ}
    {K' : ConvexBody (EuclideanSpace ℝ (Fin d))} {H' : List (Halfspace d)}
    (hK' : IsCanonicalForm γ' K') (hε'0 : 0 < ε') (hε' : 2 * ε' < γ')
    (h2ε'_lt : 2 * ε' / γ' < 1 / 2)
    {N_round : ℕ}
    {pairs : List (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ)}
    (hp_inv : ∀ p ∈ pairs, p.1 ∈ erosion γ' ε' K' ∧ p.2 = (roundMacbeath H' p.1 N_round).1)
    (hp_cov : ∀ g ∈ gridCandidates d ((γ' * ε') / (512 * (d : ℝ))), g ∈ erosion γ' ε' K' →
      ∃ p ∈ pairs, g.ofLp ∈
        Matrix.ellipsoid (((approxLamMark d) ^ 2 * (4 * (d : ℝ))⁻¹) • p.2) p.1.ofLp)
    {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hX_eq : X = (pairs.map Prod.fst).toFinset)
    (L : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)))
    (hL_sub : ∀ x ∈ erosion γ' ε' K', ∀ r : ℝ, 0 ≤ r →
      (fun u => x + r • L x u) '' Metric.closedBall 0 1 ⊆ macbeathRegion K' r x)
    (hL_sup : ∀ x ∈ erosion γ' ε' K', ∀ r : ℝ, 0 ≤ r →
      macbeathRegion K' r x ⊆
        (fun u => x + (r * (2 * Real.sqrt d)) • L x u) '' Metric.closedBall 0 1)
    (hL_ell : ∀ x ∈ erosion γ' ε' K', ∀ r : ℝ, 0 < r →
      (fun u => x + r • L x u) '' Metric.closedBall 0 1 =
        WithLp.toLp 2 ''
          Matrix.ellipsoid (((r ^ 2) * (4 * (d : ℝ))⁻¹) • (roundMacbeath H' x N_round).1)
            x.ofLp) :
    ∀ y ∈ erosion γ' ε' K', ∃ w ∈ X,
      hilbertBall K' y ((1 / 2) * Real.log (1 + approxLamMark d)) ⊆
        (fun u => w + approxLamC • L w u) '' Metric.closedBall 0 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd1
  have hsd_ge1 : (1 : ℝ) ≤ Real.sqrt d := by
    rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg d)]
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    linarith
  have hsd_pos : 0 < Real.sqrt d := by linarith
  have hγ'0 : 0 < γ' := hK'.γ_pos
  have hγ'1 : γ' ≤ 1 := hK'.γ_le_one
  set κ : ℝ := 2 * Real.sqrt d
  set r_cov : ℝ := approxLamMark d
  have hr_cov_pos : 0 < r_cov := by dsimp [r_cov, approxLamMark]; positivity
  have hr_cov_lt1 : r_cov < 1 := by
    dsimp [r_cov, approxLamMark]; rw [div_lt_one (by positivity)]; linarith
  set c_step : ℝ := (1 / 2) * Real.log (1 + r_cov)
  set h_step : ℝ := (γ' * ε') / (512 * (d : ℝ))
  have hh_step_pos : 0 < h_step := by dsimp [h_step]; positivity
  intro y hy
  rcases mem_erosion_iff.1 hy with ⟨k, hkK', hy_eq⟩
  set s_in : ℝ := ε' / (128 * Real.sqrt d)
  have hs_in_pos : 0 < s_in := by dsimp [s_in]; positivity
  have hs_in_lt1 : s_in < 1 := by
    dsimp [s_in]; rw [div_lt_one (by positivity)]; linarith
  set y' : EuclideanSpace ℝ (Fin d) := (1 - s_in) • y
  have hy'_box : ∀ j : Fin d, |y'.ofLp j| ≤ 1 / 2 := by
    have hy_K' : y ∈ (K' : Set _) := erosion_subset hK'.zero_mem hγ'0 hε'0.le hε'.le hy
    have hy_norm : ‖y‖ ≤ 1 / 2 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hK'.subset_closedBall hy_K'
    have hy'_norm : ‖y'‖ ≤ 1 / 2 := by
      dsimp [y']; rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith [norm_nonneg y]
    intro j
    have hsq : (y'.ofLp j) ^ 2 ≤ ‖y'‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq y']
      simpa [Real.norm_eq_abs, sq_abs] using
        Finset.single_le_sum (f := fun i => ‖y'.ofLp i‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg y')] at hrt
    linarith
  obtain ⟨g, hg_cands, hgy'_dist⟩ := exists_gridCandidate_near hh_step_pos hy'_box
  have hg_er : g ∈ erosion γ' ε' K' := by
    set c_er' : ℝ := 1 - 2 * ε' / γ'
    have hc_er'_gt_half : (1 / 2 : ℝ) < c_er' := by dsimp [c_er']; linarith
    have hc_er'_pos : 0 < c_er' := by linarith
    set u := g - y'
    have hu_norm : ‖u‖ ≤ (γ' / 4) * s_in := by
      have h1 : ‖u‖ = ‖y' - g‖ := by dsimp [u]; rw [norm_sub_rev]
      rw [h1]
      have h2 : Real.sqrt d * h_step = (γ' / 4) * s_in := by
        dsimp [h_step, s_in]
        have hsq : Real.sqrt d * Real.sqrt d = (d : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg d)
        field_simp [hd_pos.ne', hsd_pos.ne']
        nlinarith
      linarith
    have hball_u : ((s_in * c_er')⁻¹ • u) ∈ (K' : Set _) := by
      apply hK'.closedBall_subset
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (mul_pos hs_in_pos hc_er'_pos).le)]
      calc (s_in * c_er')⁻¹ * ‖u‖
          ≤ (s_in * c_er')⁻¹ * ((γ' / 4) * s_in) :=
            mul_le_mul_of_nonneg_left hu_norm (inv_nonneg.2 (mul_pos hs_in_pos hc_er'_pos).le)
        _ = γ' / (4 * c_er') := by field_simp [hs_in_pos.ne', hc_er'_pos.ne']
        _ ≤ γ' / 2 := div_le_div_of_nonneg_left hγ'0.le zero_lt_two (by linarith)
    have hcomb_K' : (1 - s_in) • k + s_in • ((s_in * c_er')⁻¹ • u) ∈ (K' : Set _) :=
      K'.convex hkK' hball_u (sub_nonneg.2 hs_in_lt1.le) hs_in_pos.le (by ring)
    refine mem_erosion_iff.2 ⟨_, hcomb_K', ?_⟩
    change c_er' • ((1 - s_in) • k + s_in • ((s_in * c_er')⁻¹ • u)) = g
    rw [smul_add, smul_smul, smul_smul, smul_smul]
    have h1 : c_er' * (1 - s_in) = (1 - s_in) * c_er' := mul_comm _ _
    have h2 : c_er' * s_in * (s_in * c_er')⁻¹ = 1 := by
      field_simp [hs_in_pos.ne', hc_er'_pos.ne']
    rw [h1, ← smul_smul, hy_eq, h2, one_smul]
    dsimp [y', u]; abel
  have hy_Mg : y ∈ macbeathRegion K' r_cov g := by
    have hy_K' : y ∈ (K' : Set _) := erosion_subset hK'.zero_mem hγ'0 hε'0.le hε'.le hy
    have hy_norm : ‖y‖ ≤ 1 / 2 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hK'.subset_closedBall hy_K'
    have hy_g_dist : ‖y - g‖ ≤ r_cov * ε' := by
      have htri : ‖y - g‖ ≤ ‖y - y'‖ + ‖y' - g‖ := by
        have : y - g = (y - y') + (y' - g) := by abel
        rw [this]; exact norm_add_le _ _
      have h1 : ‖y - y'‖ ≤ s_in / 2 := by
        have : y - y' = s_in • y := by dsimp [y']; module
        rw [this, norm_smul, Real.norm_of_nonneg hs_in_pos.le]
        nlinarith
      have h2 : Real.sqrt d * h_step ≤ s_in / 4 := by
        have hsq : Real.sqrt d * Real.sqrt d = (d : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg d)
        have heq : Real.sqrt d * h_step = (γ' / 4) * s_in := by
          dsimp [h_step, s_in]; field_simp [hd_pos.ne', hsd_pos.ne']; nlinarith
        nlinarith
      have h3 : s_in / 2 + s_in / 4 ≤ r_cov * ε' := by
        dsimp [s_in, r_cov, approxLamMark]
        have : 0 < ε' / Real.sqrt d := div_pos hε'0 hsd_pos
        have ha : ε' / (128 * Real.sqrt d) / 2 + ε' / (128 * Real.sqrt d) / 4 =
            (3 / 512) * (ε' / Real.sqrt d) := by ring
        have hb : 1 / (64 * Real.sqrt d) * ε' = (8 / 512) * (ε' / Real.sqrt d) := by ring
        linarith
      linarith
    have hball_g := closedBall_subset_macbeathRegion_of_erosion hK' hε'0 hε' hg_er
    have hmem1 : g + r_cov⁻¹ • (y - g) ∈ macbeathRegion K' 1 g := by
      apply hball_g
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hr_cov_pos.le)]
      exact (inv_mul_le_iff₀ hr_cov_pos).2 hy_g_dist
    rcases mem_macbeathRegion_iff.1 hmem1 with ⟨v, hv1, hv2, hveq⟩
    have hv_eq : r_cov⁻¹ • (y - g) = v := by simpa using hveq
    refine mem_macbeathRegion_iff.2 ⟨v, hv1, hv2, ?_⟩
    rw [← hv_eq, smul_smul, mul_inv_cancel₀ hr_cov_pos.ne', one_smul]; abel
  obtain ⟨p, hp_mem, hg_Ep⟩ := hp_cov g hg_cands hg_er
  set w := p.1
  have hw_X : w ∈ X := by
    rw [hX_eq]; exact List.mem_toFinset.2 (List.mem_map.2 ⟨p, hp_mem, rfl⟩)
  have hw_er : w ∈ erosion γ' ε' K' := (hp_inv p hp_mem).1
  have hp2 : p.2 = (roundMacbeath H' w N_round).1 := (hp_inv p hp_mem).2
  have hg_Ew : g ∈ (fun u => w + r_cov • L w u) '' Metric.closedBall 0 1 := by
    rw [hL_ell w hw_er r_cov hr_cov_pos, ← hp2]
    exact ⟨g.ofLp, hg_Ep, rfl⟩
  have hg_Mw : g ∈ macbeathRegion K' r_cov w := hL_sub w hw_er r_cov hr_cov_pos.le hg_Ew
  have hw_K' := erosion_subset hK'.zero_mem hγ'0 hε'0.le hε'.le hw_er
  have hg_K' := erosion_subset hK'.zero_mem hγ'0 hε'0.le hε'.le hg_er
  have hy_K' := erosion_subset hK'.zero_mem hγ'0 hε'0.le hε'.le hy
  have hy_Mw4 : y ∈ macbeathRegion K' (4 * r_cov) w := by
    have hinter1 : (macbeathRegion K' r_cov w ∩ macbeathRegion K' r_cov g).Nonempty :=
      ⟨g, hg_Mw, center_mem_macbeathRegion hg_K' _⟩
    have hexp1 := expansion_containment hr_cov_pos hr_cov_lt1 hw_K' hinter1
      (α := 1) zero_le_one
    simp only [one_mul] at hexp1
    have hlm : r_cov ≤ 1 / 64 := by
      dsimp [r_cov, approxLamMark]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h1m : 0 < 1 - r_cov := by linarith
    have hβ1_le : (2 + (1 + r_cov)) / (1 - r_cov) * r_cov ≤ 4 * r_cov := by
      have hfrac : (2 + (1 + r_cov)) / (1 - r_cov) ≤ 4 := by rw [div_le_iff₀ h1m]; linarith
      exact mul_le_mul_of_nonneg_right hfrac hr_cov_pos.le
    have hβ1_nn : 0 ≤ (2 + (1 + r_cov)) / (1 - r_cov) * r_cov := by positivity
    exact macbeathRegion_mono hβ1_nn hβ1_le hw_K' (hexp1 hy_Mg)
  have hMy_sub : macbeathRegion K' r_cov y ⊆
      (fun u => w + approxLamC • L w u) '' Metric.closedBall 0 1 := by
    set lam4 : ℝ := 4 * r_cov
    have hlam4_pos : 0 < lam4 := by dsimp [lam4]; positivity
    have hlam4_le : lam4 ≤ 1 / 16 := by
      dsimp [lam4, r_cov, approxLamMark]
      have : 1 / (64 * Real.sqrt d) ≤ 1 / 64 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hlam4_lt1 : lam4 < 1 := lt_of_le_of_lt hlam4_le (by norm_num)
    have hinter2 : (macbeathRegion K' lam4 w ∩ macbeathRegion K' lam4 y).Nonempty :=
      ⟨y, hy_Mw4, center_mem_macbeathRegion hy_K' _⟩
    have hexp2 := expansion_containment hlam4_pos hlam4_lt1 hw_K' hinter2
      (α := 1 / 4) (by norm_num)
    have hα_eq : (1 / 4 : ℝ) * lam4 = r_cov := by dsimp [lam4]; ring
    rw [hα_eq] at hexp2
    have h1m : 0 < 1 - lam4 := by linarith
    have hβ2_le : (2 + (1 / 4 : ℝ) * (1 + lam4)) / (1 - lam4) * lam4 ≤ 3 * lam4 := by
      have hfrac : (2 + (1 / 4 : ℝ) * (1 + lam4)) / (1 - lam4) ≤ 3 := by
        rw [div_le_iff₀ h1m]; linarith
      exact mul_le_mul_of_nonneg_right hfrac hlam4_pos.le
    have hβ2_nn : 0 ≤ (2 + (1 / 4 : ℝ) * (1 + lam4)) / (1 - lam4) * lam4 := by positivity
    have hsubM : macbeathRegion K' r_cov y ⊆ macbeathRegion K' (3 * lam4) w :=
      hexp2.trans (macbeathRegion_mono hβ2_nn hβ2_le hw_K')
    have hsubE := hsubM.trans (hL_sup w hw_er (3 * lam4) (by positivity))
    have h3lam4_κ : 3 * lam4 * (2 * Real.sqrt d) = 3 / 8 := by
      dsimp [lam4, r_cov, approxLamMark]; field_simp [hsd_pos.ne']; ring
    rw [h3lam4_κ] at hsubE
    refine hsubE.trans ?_
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨(3 / 4 : ℝ) • u, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right] at hu ⊢
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
    · dsimp only
      rw [map_smul, smul_smul]; dsimp [approxLamC]; norm_num
  refine ⟨w, hw_X, ?_⟩
  have hy_int' : y ∈ interior (K' : Set _) :=
    erosion_subset_interior hK'.zero_mem_interior hγ'0 hε'0 hε' hy
  have hball_M : hilbertBall K' y c_step ⊆ macbeathRegion K' r_cov y := by
    have h1 := hilbertBall_subset_macbeathRegion hy_int' c_step
    have hexp_eq : Real.exp (2 * c_step) - 1 = r_cov := by
      dsimp [c_step]
      have h2 : 2 * ((1 / 2 : ℝ) * Real.log (1 + r_cov)) = Real.log (1 + r_cov) := by ring
      rw [h2, Real.exp_log (by linarith)]
      ring
    rwa [hexp_eq] at h1
  exact hball_M.trans hMy_sub

/-- Sandwich property for the Stage-3b `Cslib.Algorithms.Ellipsoid`-built adjacency graph:
every edge of the `1 / 2`-covering intersection graph is present, and every edge of `ds.graph`
witnesses a nonempty intersection of `5 / 8`-inflated rounded ellipsoids. -/
private theorem constructAPM_graph_edges {d : ℕ} (hd1 : 1 ≤ d) {γ ε : ℝ}
    {K' : ConvexBody (EuclideanSpace ℝ (Fin d))} {H : List (Halfspace d)}
    (hK' : IsCanonicalForm ((7 / 8 : ℝ) * γ) K') (hε0 : 0 < ε) (hε : 2 * ε < γ)
    (hX_sub_er : ((constructAPM hd1 γ ε H).centers : Set (EuclideanSpace ℝ (Fin d))) ⊆
      erosion ((7 / 8 : ℝ) * γ) ((7 / 16 : ℝ) * ε) K')
    (hA_pos : ∀ x ∈ erosion ((7 / 8 : ℝ) * γ) ((7 / 16 : ℝ) * ε) K',
      (roundMacbeath (pruneHalfspaces hd1 γ ε H) x
        (Nat.ceil (2 * (d : ℝ) * Real.log (1 / ((7 / 16 : ℝ) * ε)) /
          Real.log (4 / 3)) + 1)).1.PosDef)
    (L : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)))
    (hL_sub : ∀ x ∈ erosion ((7 / 8 : ℝ) * γ) ((7 / 16 : ℝ) * ε) K', ∀ r : ℝ, 0 ≤ r →
      (fun u => x + r • L x u) '' Metric.closedBall 0 1 ⊆ macbeathRegion K' r x)
    (hL_sup : ∀ x ∈ erosion ((7 / 8 : ℝ) * γ) ((7 / 16 : ℝ) * ε) K', ∀ r : ℝ, 0 ≤ r →
      macbeathRegion K' r x ⊆
        (fun u => x + (r * (2 * Real.sqrt d)) • L x u) '' Metric.closedBall 0 1)
    (hL_ell : ∀ x ∈ erosion ((7 / 8 : ℝ) * γ) ((7 / 16 : ℝ) * ε) K', ∀ r : ℝ, 0 < r →
      (fun u => x + r • L x u) '' Metric.closedBall 0 1 =
        WithLp.toLp 2 ''
          Matrix.ellipsoid (((r ^ 2) * (4 * (d : ℝ))⁻¹) •
            (roundMacbeath (pruneHalfspaces hd1 γ ε H) x
              (Nat.ceil (2 * (d : ℝ) * Real.log (1 / ((7 / 16 : ℝ) * ε)) /
                Real.log (4 / 3)) + 1)).1) x.ofLp) :
    let ds := constructAPM hd1 γ ε H
    (∀ u v, (apmGraph ds.covEllipsoid ds.centers).Adj u v → ds.graph.Adj u v) ∧
    (∀ u v, ds.graph.Adj u v →
      (apmGraph (fun x => (fun t => x + approxLamTest • L x t) '' Metric.closedBall 0 1)
        ds.centers).Adj u v) := by
  set ds := constructAPM hd1 γ ε H
  set γ' : ℝ := (7 / 8 : ℝ) * γ
  set ε' : ℝ := (7 / 16 : ℝ) * ε
  have hγ'0 : 0 < γ' := hK'.γ_pos
  have hε'0 : 0 < ε' := mul_pos (by norm_num) hε0
  have hε' : 2 * ε' < γ' := by dsimp [ε', γ']; linarith
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd1
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.2 hd_pos
  set H' := pruneHalfspaces hd1 γ ε H
  set N_round : ℕ := Nat.ceil (2 * (d : ℝ) * Real.log (1 / ε') / Real.log (4 / 3)) + 1
  set A_of : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun x => (roundMacbeath H' x N_round).1
  set testMat : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun x => ((approxLamTest ^ 2) * (4 * (d : ℝ))⁻¹) • A_of x
  have hcov_eq : ∀ x ∈ ds.centers,
      ds.covEllipsoid x = (fun u => x + approxLamC • L x u) '' Metric.closedBall 0 1 := by
    intro x hx
    exact (hL_ell x (hX_sub_er hx) approxLamC (by norm_num)).symm
  constructor
  · intro u v hadj
    rw [apmGraph_adj_iff] at hadj
    refine ⟨hadj.1, Or.inl ?_⟩
    obtain ⟨z, hzu, hzv⟩ := hadj.2
    rw [hcov_eq u.1 u.2] at hzu
    rw [hcov_eq v.1 v.2] at hzv
    have htu_pos : (testMat u.1).PosDef :=
      posDef_smul_real (hA_pos u.1 (hX_sub_er u.2)) (by dsimp [approxLamTest]; positivity)
    have htv_pos : (testMat v.1).PosDef :=
      posDef_smul_real (hA_pos v.1 (hX_sub_er v.2)) (by dsimp [approxLamTest]; positivity)
    set r_ball : ℝ := ε' / (16 * Real.sqrt d)
    have hr_ball_pos : 0 < r_ball := by dsimp [r_ball]; positivity
    have hball_in_test : ∀ x ∈ ds.centers,
        z ∈ (fun w => x + approxLamC • L x w) '' Metric.closedBall 0 1 →
        { w | (w - z.ofLp) ⬝ᵥ (w - z.ofLp) ≤ r_ball ^ 2 } ⊆
          Matrix.ellipsoid (testMat x) x.ofLp := by
      intro x hx hzE w hw
      have hx_er : x ∈ erosion γ' ε' K' := hX_sub_er hx
      have hdiff_norm : ‖WithLp.toLp 2 w - z‖ ≤ r_ball := by
        have hsq : ‖WithLp.toLp 2 w - z‖ ^ 2 ≤ r_ball ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
          simpa [star_trivial] using hw
        have hrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hr_ball_pos.le] at hrt
      have hball_M1 := closedBall_subset_macbeathRegion_of_erosion hK' hε'0 hε' hx_er
      have hdiff_in_M : x + (WithLp.toLp 2 w - z) ∈
          macbeathRegion K' (1 / (16 * Real.sqrt d)) x := by
        have h1 : x + (16 * Real.sqrt d) • (WithLp.toLp 2 w - z) ∈ macbeathRegion K' 1 x := by
          apply hball_M1
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (by positivity)]
          have hcalc : (16 * Real.sqrt d) * r_ball = ε' := by
            dsimp [r_ball]; field_simp [hsd_pos.ne']
          nlinarith
        rcases mem_macbeathRegion_iff.1 h1 with ⟨v0, hv1, hv2, hveq⟩
        have hv0_eq : (16 * Real.sqrt d) • (WithLp.toLp 2 w - z) = v0 := by simpa using hveq
        refine mem_macbeathRegion_iff.2 ⟨v0, hv1, hv2, ?_⟩
        rw [← hv0_eq, smul_smul, one_div_mul_cancel (by positivity), one_smul]
      have hdiff_in_E : x + (WithLp.toLp 2 w - z) ∈
          (fun t => x + (1 / 8 : ℝ) • L x t) '' Metric.closedBall 0 1 := by
        have h1 := hL_sup x hx_er (1 / (16 * Real.sqrt d)) (by positivity) hdiff_in_M
        have heq : 1 / (16 * Real.sqrt d) * (2 * Real.sqrt d) = 1 / 8 := by
          field_simp [hsd_pos.ne']; ring
        rwa [heq] at h1
      rcases hzE with ⟨u1, hu1, hu1_eq⟩
      rcases hdiff_in_E with ⟨u2, hu2, hu2_eq⟩
      have hdiff_eq : WithLp.toLp 2 w - z = (1 / 8 : ℝ) • L x u2 := by simpa using hu2_eq.symm
      have hw_in_58 : WithLp.toLp 2 w ∈
          (fun t => x + approxLamTest • L x t) '' Metric.closedBall 0 1 := by
        refine ⟨(4 / 5 : ℝ) • u1 + (1 / 5 : ℝ) • u2, ?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_zero_right] at hu1 hu2 ⊢
          calc ‖(4 / 5 : ℝ) • u1 + (1 / 5 : ℝ) • u2‖
              ≤ ‖(4 / 5 : ℝ) • u1‖ + ‖(1 / 5 : ℝ) • u2‖ := norm_add_le _ _
            _ = (4 / 5 : ℝ) * ‖u1‖ + (1 / 5 : ℝ) * ‖u2‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
                  Real.norm_of_nonneg (by norm_num)]
            _ ≤ 1 := by linarith
        · dsimp only
          have hw_eq : WithLp.toLp 2 w = z + (WithLp.toLp 2 w - z) := by abel
          rw [hw_eq, hdiff_eq, ← hu1_eq]
          dsimp only
          rw [map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul]
          dsimp [approxLamC, approxLamTest]; module
      rw [hL_ell x hx_er approxLamTest (by norm_num)] at hw_in_58
      rcases hw_in_58 with ⟨w', hw', hw'_eq⟩
      have : w = w' := congrArg WithLp.ofLp hw'_eq.symm
      rwa [this]
    have hsub_ball : { w | (w - z.ofLp) ⬝ᵥ (w - z.ofLp) ≤ r_ball ^ 2 } ⊆
        Matrix.ellipsoid (testMat u.1) u.1.ofLp ∩ Matrix.ellipsoid (testMat v.1) v.1.ofLp :=
      fun _ hw => ⟨hball_in_test u.1 u.2 hzu hw, hball_in_test v.1 v.2 hzv hw⟩
    have hinter_sub_half :
        Matrix.ellipsoid (testMat u.1) u.1.ofLp ∩ Matrix.ellipsoid (testMat v.1) v.1.ofLp ⊆
          { w | (w - 0) ⬝ᵥ (w - 0) ≤ (1 / 2 : ℝ) ^ 2 } := by
      intro w hw
      have hw_E : WithLp.toLp 2 w ∈
          (fun t => u.1 + approxLamTest • L u.1 t) '' Metric.closedBall 0 1 := by
        rw [hL_ell u.1 (hX_sub_er u.2) approxLamTest (by norm_num)]
        exact ⟨w, hw.1, rfl⟩
      have hw_K' : WithLp.toLp 2 w ∈ (K' : Set _) :=
        macbeathRegion_subset (by norm_num) (by norm_num)
          (erosion_subset hK'.zero_mem hγ'0 hε'0.le hε'.le (hX_sub_er u.2))
          (hL_sub u.1 (hX_sub_er u.2) approxLamTest (by norm_num) hw_E)
      have hnorm : ‖WithLp.toLp 2 w‖ ≤ 1 / 2 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hK'.subset_closedBall hw_K'
      change (w - 0) ⬝ᵥ (w - 0) ≤ (1 / 2 : ℝ) ^ 2
      rw [sub_zero]
      have hdot : w ⬝ᵥ w = ‖WithLp.toLp 2 w‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
        simp [star_trivial]
      rw [hdot]
      nlinarith [norm_nonneg (WithLp.toLp 2 w)]
    have hN_edge : 2 * (d : ℝ) * ((d : ℝ) + 1) * Real.log ((1 / 2 : ℝ) / r_ball) <
        ((Nat.ceil (2 * (d : ℝ) * ((d : ℝ) + 1) * Real.log (8 * Real.sqrt d / ε')) + 1 : ℕ) :
          ℝ) := by
      have hratio : (1 / 2 : ℝ) / r_ball = 8 * Real.sqrt d / ε' := by
        dsimp [r_ball]; field_simp [hε'0.ne', hsd_pos.ne']; ring
      rw [hratio]
      have h1 := Nat.le_ceil (2 * (d : ℝ) * ((d : ℝ) + 1) * Real.log (8 * Real.sqrt d / ε'))
      push_cast; linarith
    exact ellipsoidsIntersectTest_complete htu_pos htv_pos hr_ball_pos hsub_ball
      hinter_sub_half hN_edge
  · intro u v hadj
    rw [apmGraph_adj_iff]
    refine ⟨hadj.1, ?_⟩
    have htu_pos : (testMat u.1).PosDef :=
      posDef_smul_real (hA_pos u.1 (hX_sub_er u.2)) (by dsimp [approxLamTest]; positivity)
    have htv_pos : (testMat v.1).PosDef :=
      posDef_smul_real (hA_pos v.1 (hX_sub_er v.2)) (by dsimp [approxLamTest]; positivity)
    have hinter_mat :
        (Matrix.ellipsoid (testMat u.1) u.1.ofLp ∩
          Matrix.ellipsoid (testMat v.1) v.1.ofLp).Nonempty := by
      rcases hadj.2 with h1 | h2
      · exact ellipsoidsIntersectTest_sound htu_pos htv_pos h1
      · have := ellipsoidsIntersectTest_sound htv_pos htu_pos h2
        rwa [Set.inter_comm] at this
    rcases hinter_mat with ⟨w, hwu, hwv⟩
    refine ⟨WithLp.toLp 2 w, ?_, ?_⟩
    · rw [hL_ell u.1 (hX_sub_er u.2) approxLamTest (by norm_num)]; exact ⟨w, hwu, rfl⟩
    · rw [hL_ell v.1 (hX_sub_er v.2) approxLamTest (by norm_num)]; exact ⟨w, hwv, rfl⟩

/-- Component bounds for `constructAPM_ops_bound`: bounds `H'.length`, `cands.length`, `N_round`,
`N_edge`, and the Stage-1 bucket tail in terms of `1 / ε` without mentioning `constructAPM`. -/
private theorem constructAPM_ops_components {d : ℕ} (hd : 2 ≤ d) {γ ε : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hε0 : 0 < ε) (hε : 2 * ε < γ) (H : List (Halfspace d)) :
    let hd1 : 1 ≤ d := by omega
    let γ' : ℝ := (7 / 8 : ℝ) * γ
    let ε' : ℝ := (7 / 16 : ℝ) * ε
    let K_M : ℝ := 2 * (d : ℝ) + 2 * (d : ℝ) * (34 * (d : ℝ)) ^ (d - 1)
    let K_G : ℝ := 1 + (1 + 2048 * (d : ℝ) / γ') ^ d
    let K_Nr : ℝ := 2 * (d : ℝ) / Real.log (4 / 3) * (16 / 7) + 2
    let K_Ne : ℝ := 2 * (d : ℝ) * ((d : ℝ) + 1) * (128 * Real.sqrt d / 7) + 2
    ((pruneHalfspaces hd1 γ ε H).length : ℝ) ≤ K_M * (1 / ε) ^ (d - 1) ∧
    ((gridCandidates d ((γ' * ε') / (512 * (d : ℝ)))).length : ℝ) ≤ K_G * (1 / ε) ^ d ∧
    ((Nat.ceil (2 * (d : ℝ) * Real.log (1 / ε') / Real.log (4 / 3)) + 1 : ℕ) : ℝ) ≤
      K_Nr * (1 / ε) ∧
    ((Nat.ceil (2 * (d : ℝ) * ((d : ℝ) + 1) * Real.log (8 * Real.sqrt d / ε')) + 1 : ℕ) : ℝ) ≤
      K_Ne * (1 / ε) ∧
    (2 * (d : ℝ) * ((Nat.ceil (2 / (ε / (16 * (d : ℝ)))) : ℝ) + 1) ^ (d - 1)) ≤
      K_M * (1 / ε) ^ (d - 1) := by
  intro hd1 γ' ε' K_M K_G K_Nr K_Ne
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd1
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hsd_ge1 : (1 : ℝ) ≤ Real.sqrt d := by
    rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg d)]; linarith
  have hγ'0 : 0 < γ' := mul_pos (by norm_num) hγ0
  have hγ'1 : γ' ≤ 1 := by dsimp [γ']; linarith
  have hε'0 : 0 < ε' := mul_pos (by norm_num) hε0
  have hε' : 2 * ε' < γ' := by dsimp [ε', γ']; linarith
  have hε_lt_half : ε < 1 / 2 := by linarith
  have hinv_ε_gt2 : (2 : ℝ) < 1 / ε := by rw [lt_div_iff₀ hε0]; linarith
  have hinv_ε_ge1 : (1 : ℝ) ≤ 1 / ε := by linarith
  have hlog43 : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hceil_M : (Nat.ceil (2 / (ε / (16 * (d : ℝ)))) : ℝ) + 1 ≤ 34 * (d : ℝ) * (1 / ε) := by
    have h1 : (Nat.ceil (2 / (ε / (16 * (d : ℝ)))) : ℝ) < 2 / (ε / (16 * (d : ℝ))) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h2 : 2 / (ε / (16 * (d : ℝ))) = 32 * (d : ℝ) * (1 / ε) := by
      field_simp [hε0.ne']; ring
    have h3 : (2 : ℝ) ≤ 2 * (d : ℝ) * (1 / ε) := by nlinarith
    linarith
  have hpow_M : ((Nat.ceil (2 / (ε / (16 * (d : ℝ)))) : ℝ) + 1) ^ (d - 1) ≤
      (34 * (d : ℝ)) ^ (d - 1) * (1 / ε) ^ (d - 1) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hceil_M (d - 1)
  have h1_le_dm1 : (1 : ℝ) ≤ (1 / ε) ^ (d - 1) := one_le_pow₀ hinv_ε_ge1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hlen := pruneHalfspaces_length_le hd1 (γ := γ) (ε := ε) H
    have hlen_r : ((pruneHalfspaces hd1 γ ε H).length : ℝ) ≤
        2 * (d : ℝ) + 2 * (d : ℝ) *
          ((Nat.ceil (2 / (ε / (16 * (d : ℝ)))) : ℝ) + 1) ^ (d - 1) := by
      have : ((pruneHalfspaces hd1 γ ε H).length : ℝ) ≤
          ((2 * d + 2 * d * (Nat.ceil (2 / (ε / (16 * (d : ℝ)))) + 1) ^ (d - 1) : ℕ) : ℝ) := by
        exact_mod_cast hlen
      push_cast at this; exact this
    have h1 : 2 * (d : ℝ) ≤ 2 * (d : ℝ) * (1 / ε) ^ (d - 1) :=
      le_mul_of_one_le_right (by positivity) h1_le_dm1
    have h2 : 2 * (d : ℝ) * ((Nat.ceil (2 / (ε / (16 * (d : ℝ)))) : ℝ) + 1) ^ (d - 1) ≤
        2 * (d : ℝ) * ((34 * (d : ℝ)) ^ (d - 1) * (1 / ε) ^ (d - 1)) :=
      mul_le_mul_of_nonneg_left hpow_M (by positivity)
    calc ((pruneHalfspaces hd1 γ ε H).length : ℝ)
        ≤ 2 * (d : ℝ) * (1 / ε) ^ (d - 1) +
            2 * (d : ℝ) * ((34 * (d : ℝ)) ^ (d - 1) * (1 / ε) ^ (d - 1)) := by linarith
      _ = K_M * (1 / ε) ^ (d - 1) := by dsimp [K_M]; ring
  · set h_step : ℝ := (γ' * ε') / (512 * (d : ℝ))
    have hh_step_pos : 0 < h_step := by dsimp [h_step]; positivity
    have hlen : (gridCandidates d h_step).length = 1 + (Nat.ceil (1 / h_step) + 1) ^ d :=
      gridCandidates_length d h_step
    have hceil_le : (Nat.ceil (1 / h_step) : ℝ) + 1 ≤ (1 + 2048 * (d : ℝ) / γ') * (1 / ε) := by
      have h1 : (Nat.ceil (1 / h_step) : ℝ) < 1 / h_step + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : 1 / h_step = (512 * (d : ℝ) * (16 / 7) / γ') * (1 / ε) := by
        dsimp [h_step, ε']; field_simp [hγ'0.ne', hε0.ne', hd_pos.ne']
      have h3 : 512 * (d : ℝ) * (16 / 7) / γ' ≤ 2048 * (d : ℝ) / γ' := by
        apply div_le_div_of_nonneg_right _ hγ'0.le; linarith
      have h4 : (512 * (d : ℝ) * (16 / 7) / γ') * (1 / ε) ≤ (2048 * (d : ℝ) / γ') * (1 / ε) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
      linarith
    have hpow_le : ((Nat.ceil (1 / h_step) : ℝ) + 1) ^ d ≤
        (1 + 2048 * (d : ℝ) / γ') ^ d * (1 / ε) ^ d := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hceil_le d
    have h1_le_pow : (1 : ℝ) ≤ (1 / ε) ^ d := one_le_pow₀ hinv_ε_ge1
    rw [hlen]; push_cast
    calc (1 : ℝ) + ((Nat.ceil (1 / h_step) : ℝ) + 1) ^ d
        ≤ (1 / ε) ^ d + (1 + 2048 * (d : ℝ) / γ') ^ d * (1 / ε) ^ d := add_le_add h1_le_pow hpow_le
      _ = K_G * (1 / ε) ^ d := by dsimp [K_G]; ring
  · have hge1 : (1 : ℝ) ≤ 1 / ε' := (one_le_div hε'0).2 (by linarith)
    have h1 : (Nat.ceil (2 * (d : ℝ) * Real.log (1 / ε') / Real.log (4 / 3)) : ℝ) <
        2 * (d : ℝ) * Real.log (1 / ε') / Real.log (4 / 3) + 1 :=
      Nat.ceil_lt_add_one (by have := Real.log_nonneg hge1; positivity)
    have hlog_le : Real.log (1 / ε') ≤ (16 / 7 : ℝ) * (1 / ε) := by
      calc Real.log (1 / ε') ≤ 1 / ε' := log_le_self_of_one_le hge1
        _ = (16 / 7 : ℝ) * (1 / ε) := by dsimp [ε']; field_simp [hε0.ne']
    have hmul : 2 * (d : ℝ) * Real.log (1 / ε') / Real.log (4 / 3) ≤
        2 * (d : ℝ) / Real.log (4 / 3) * (16 / 7) * (1 / ε) := by
      calc 2 * (d : ℝ) * Real.log (1 / ε') / Real.log (4 / 3)
          = 2 * (d : ℝ) / Real.log (4 / 3) * Real.log (1 / ε') := by ring
        _ ≤ 2 * (d : ℝ) / Real.log (4 / 3) * ((16 / 7 : ℝ) * (1 / ε)) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = 2 * (d : ℝ) / Real.log (4 / 3) * (16 / 7) * (1 / ε) := by ring
    dsimp [K_Nr]; push_cast
    linarith
  · have harg_ge1 : (1 : ℝ) ≤ 8 * Real.sqrt d / ε' := by rw [one_le_div hε'0]; linarith
    have h1 : (Nat.ceil (2 * (d : ℝ) * ((d : ℝ) + 1) * Real.log (8 * Real.sqrt d / ε')) : ℝ) <
        2 * (d : ℝ) * ((d : ℝ) + 1) * Real.log (8 * Real.sqrt d / ε') + 1 :=
      Nat.ceil_lt_add_one (by have := Real.log_nonneg harg_ge1; positivity)
    have hlog_le : Real.log (8 * Real.sqrt d / ε') ≤ (128 * Real.sqrt d / 7) * (1 / ε) := by
      calc Real.log (8 * Real.sqrt d / ε') ≤ 8 * Real.sqrt d / ε' := log_le_self_of_one_le harg_ge1
        _ = (128 * Real.sqrt d / 7) * (1 / ε) := by dsimp [ε']; field_simp [hε0.ne']; norm_num
    have hmul : 2 * (d : ℝ) * ((d : ℝ) + 1) * Real.log (8 * Real.sqrt d / ε') ≤
        2 * (d : ℝ) * ((d : ℝ) + 1) * (128 * Real.sqrt d / 7) * (1 / ε) := by
      calc 2 * (d : ℝ) * ((d : ℝ) + 1) * Real.log (8 * Real.sqrt d / ε')
          ≤ 2 * (d : ℝ) * ((d : ℝ) + 1) * ((128 * Real.sqrt d / 7) * (1 / ε)) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = 2 * (d : ℝ) * ((d : ℝ) + 1) * (128 * Real.sqrt d / 7) * (1 / ε) := by ring
    dsimp [K_Ne]; push_cast
    linarith
  · calc 2 * (d : ℝ) * ((Nat.ceil (2 / (ε / (16 * (d : ℝ)))) : ℝ) + 1) ^ (d - 1)
        ≤ 2 * (d : ℝ) * ((34 * (d : ℝ)) ^ (d - 1) * (1 / ε) ^ (d - 1)) :=
          mul_le_mul_of_nonneg_left hpow_M (by positivity)
      _ = (2 * (d : ℝ) * (34 * (d : ℝ)) ^ (d - 1)) * (1 / ε) ^ (d - 1) := by ring
      _ ≤ K_M * (1 / ε) ^ (d - 1) := by
          have hle_KM : 2 * (d : ℝ) * (34 * (d : ℝ)) ^ (d - 1) ≤ K_M := by dsimp [K_M]; linarith
          exact mul_le_mul_of_nonneg_right hle_KM (pow_nonneg (by positivity) (d - 1))

/-- Pure polynomial combination helper for Stage 1–3 operation counts. -/
private theorem ops_poly_combine {d : ℕ} (hd : 2 ≤ d)
    {nH tail Mr Gr Xr Nrr Ner inv_e K_M K_G K_Nr K_Ne C_X C_build : ℝ}
    (hnH : 0 ≤ nH) (hMr_nn : 0 ≤ Mr) (hXr_nn : 0 ≤ Xr)
    (hNrr_nn : 0 ≤ Nrr) (hNer_nn : 0 ≤ Ner) (hinv_ge1 : 1 ≤ inv_e)
    (hKM_nn : 0 ≤ K_M) (hKG_nn : 0 ≤ K_G) (hKNr_nn : 0 ≤ K_Nr) (hKNe_nn : 0 ≤ K_Ne)
    (hCX_nn : 0 ≤ C_X)
    (htail : tail ≤ K_M * inv_e ^ (d - 1))
    (hM_le : Mr ≤ K_M * inv_e ^ (d - 1))
    (hG_le : Gr ≤ K_G * inv_e ^ d)
    (hX_le : Xr ≤ C_X * inv_e ^ (d - 1))
    (hNr_le : Nrr ≤ K_Nr * inv_e)
    (hNe_le : Ner ≤ K_Ne * inv_e)
    (hC1 : (d : ℝ) ≤ C_build)
    (hC2 : K_M + K_G * (K_M * (d : ℝ) + C_X * ((d : ℝ) * (d : ℝ))) +
      C_X * K_Nr * K_M * ((d : ℝ) * (d : ℝ)) +
      C_X * C_X * K_Ne * ((d : ℝ) * (d : ℝ)) ≤ C_build) :
    nH * (d : ℝ) + tail + Gr * (Mr * (d : ℝ) + Xr * ((d : ℝ) * (d : ℝ))) +
        Xr * Nrr * Mr * ((d : ℝ) * (d : ℝ)) + Xr * Xr * Ner * ((d : ℝ) * (d : ℝ)) ≤
      C_build * (nH + inv_e ^ (2 * d)) := by
  have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hinv_nn : 0 ≤ inv_e := by linarith
  have hp_dm1 : inv_e ^ (d - 1) ≤ inv_e ^ (2 * d) := pow_le_pow_right₀ hinv_ge1 (by omega)
  have hp_2dm1 : inv_e ^ d * inv_e ^ (d - 1) ≤ inv_e ^ (2 * d) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hinv_ge1 (by omega)
  have hp_XNrM : inv_e ^ (d - 1) * inv_e * inv_e ^ (d - 1) ≤ inv_e ^ (2 * d) := by
    rw [← pow_succ, ← pow_add]; exact pow_le_pow_right₀ hinv_ge1 (by omega)
  have hp_X2Ne : inv_e ^ (d - 1) * inv_e ^ (d - 1) * inv_e ≤ inv_e ^ (2 * d) := by
    rw [← pow_add, ← pow_succ]; exact pow_le_pow_right₀ hinv_ge1 (by omega)
  have ht0 : tail ≤ K_M * inv_e ^ (2 * d) :=
    htail.trans (mul_le_mul_of_nonneg_left hp_dm1 hKM_nn)
  have ht1 : Gr * (Mr * (d : ℝ) + Xr * ((d : ℝ) * (d : ℝ))) ≤
      K_G * (K_M * (d : ℝ) + C_X * ((d : ℝ) * (d : ℝ))) * inv_e ^ (2 * d) := by
    have hinner : Mr * (d : ℝ) + Xr * ((d : ℝ) * (d : ℝ)) ≤
        (K_M * (d : ℝ) + C_X * ((d : ℝ) * (d : ℝ))) * inv_e ^ (d - 1) := by
      calc Mr * (d : ℝ) + Xr * ((d : ℝ) * (d : ℝ))
          ≤ (K_M * inv_e ^ (d - 1)) * (d : ℝ) +
              (C_X * inv_e ^ (d - 1)) * ((d : ℝ) * (d : ℝ)) := by gcongr
        _ = (K_M * (d : ℝ) + C_X * ((d : ℝ) * (d : ℝ))) * inv_e ^ (d - 1) := by ring
    calc Gr * (Mr * (d : ℝ) + Xr * ((d : ℝ) * (d : ℝ)))
        ≤ (K_G * inv_e ^ d) *
            ((K_M * (d : ℝ) + C_X * ((d : ℝ) * (d : ℝ))) * inv_e ^ (d - 1)) :=
          mul_le_mul hG_le hinner (by positivity) (by positivity)
      _ = K_G * (K_M * (d : ℝ) + C_X * ((d : ℝ) * (d : ℝ))) * (inv_e ^ d * inv_e ^ (d - 1)) := by
          ring
      _ ≤ K_G * (K_M * (d : ℝ) + C_X * ((d : ℝ) * (d : ℝ))) * inv_e ^ (2 * d) := by gcongr
  have ht2 : Xr * Nrr * Mr * ((d : ℝ) * (d : ℝ)) ≤
      C_X * K_Nr * K_M * ((d : ℝ) * (d : ℝ)) * inv_e ^ (2 * d) := by
    calc Xr * Nrr * Mr * ((d : ℝ) * (d : ℝ))
        ≤ (C_X * inv_e ^ (d - 1)) * (K_Nr * inv_e) * (K_M * inv_e ^ (d - 1)) *
            ((d : ℝ) * (d : ℝ)) := by gcongr
      _ = C_X * K_Nr * K_M * ((d : ℝ) * (d : ℝ)) *
            (inv_e ^ (d - 1) * inv_e * inv_e ^ (d - 1)) := by ring
      _ ≤ C_X * K_Nr * K_M * ((d : ℝ) * (d : ℝ)) * inv_e ^ (2 * d) := by gcongr
  have ht3 : Xr * Xr * Ner * ((d : ℝ) * (d : ℝ)) ≤
      C_X * C_X * K_Ne * ((d : ℝ) * (d : ℝ)) * inv_e ^ (2 * d) := by
    calc Xr * Xr * Ner * ((d : ℝ) * (d : ℝ))
        ≤ (C_X * inv_e ^ (d - 1)) * (C_X * inv_e ^ (d - 1)) * (K_Ne * inv_e) *
            ((d : ℝ) * (d : ℝ)) := by gcongr
      _ = C_X * C_X * K_Ne * ((d : ℝ) * (d : ℝ)) *
            (inv_e ^ (d - 1) * inv_e ^ (d - 1) * inv_e) := by ring
      _ ≤ C_X * C_X * K_Ne * ((d : ℝ) * (d : ℝ)) * inv_e ^ (2 * d) := by gcongr
  have htermA : nH * (d : ℝ) ≤ C_build * nH := by
    rw [mul_comm C_build nH]; exact mul_le_mul_of_nonneg_left hC1 hnH
  have htermB :
      (K_M + K_G * (K_M * (d : ℝ) + C_X * ((d : ℝ) * (d : ℝ))) +
        C_X * K_Nr * K_M * ((d : ℝ) * (d : ℝ)) +
        C_X * C_X * K_Ne * ((d : ℝ) * (d : ℝ))) * inv_e ^ (2 * d) ≤
      C_build * inv_e ^ (2 * d) :=
    mul_le_mul_of_nonneg_right hC2 (pow_nonneg hinv_nn (2 * d))
  calc nH * (d : ℝ) + tail + Gr * (Mr * (d : ℝ) + Xr * ((d : ℝ) * (d : ℝ))) +
        Xr * Nrr * Mr * ((d : ℝ) * (d : ℝ)) + Xr * Xr * Ner * ((d : ℝ) * (d : ℝ))
      ≤ nH * (d : ℝ) +
          (K_M + K_G * (K_M * (d : ℝ) + C_X * ((d : ℝ) * (d : ℝ))) +
            C_X * K_Nr * K_M * ((d : ℝ) * (d : ℝ)) +
            C_X * C_X * K_Ne * ((d : ℝ) * (d : ℝ))) * inv_e ^ (2 * d) := by linarith
    _ ≤ C_build * nH + C_build * inv_e ^ (2 * d) := add_le_add htermA htermB
    _ = C_build * (nH + inv_e ^ (2 * d)) := by ring

/-- Preprocessing operation count bound for `constructAPM`:
`ds.constructionOps ≤ C_build * (H.length + (1 / ε) ^ (2 * d))`. -/
private theorem constructAPM_ops_bound {d : ℕ} (hd : 2 ≤ d) {γ ε C_X : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hε0 : 0 < ε) (hε : 2 * ε < γ) (hC_X_pos : 0 < C_X)
    (H : List (Halfspace d))
    (hX_card_le : ((constructAPM (by omega) γ ε H).centers.card : ℝ) ≤
      C_X * (1 / ε) ^ (((d : ℝ) - 1) / 2)) :
    let γ' : ℝ := (7 / 8 : ℝ) * γ
    let K_M : ℝ := 2 * (d : ℝ) + 2 * (d : ℝ) * (34 * (d : ℝ)) ^ (d - 1)
    let K_G : ℝ := 1 + (1 + 2048 * (d : ℝ) / γ') ^ d
    let K_Nr : ℝ := 2 * (d : ℝ) / Real.log (4 / 3) * (16 / 7) + 2
    let K_Ne : ℝ := 2 * (d : ℝ) * ((d : ℝ) + 1) * (128 * Real.sqrt d / 7) + 2
    let C_build : ℝ :=
      max (d : ℝ)
        (K_M + K_G * (K_M * (d : ℝ) + C_X * ((d : ℝ) * (d : ℝ))) +
          C_X * K_Nr * K_M * ((d : ℝ) * (d : ℝ)) +
          C_X * C_X * K_Ne * ((d : ℝ) * (d : ℝ)))
    ((constructAPM (by omega) γ ε H).constructionOps : ℝ) ≤
      C_build * ((H.length : ℝ) + (1 / ε) ^ (2 * d)) := by
  intro γ' K_M K_G K_Nr K_Ne C_build
  have hd1 : 1 ≤ d := by omega
  have hγ'0 : 0 < γ' := mul_pos (by norm_num) hγ0
  have hlog43 : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hinv_ge1 : (1 : ℝ) ≤ 1 / ε := (one_le_div hε0).2 (by linarith)
  obtain ⟨hM_le, hG_le, hNr_le, hNe_le, htail⟩ := constructAPM_ops_components hd hγ0 hγ1 hε0 hε H
  have hX_pow_le : (1 / ε) ^ (((d : ℝ) - 1) / 2) ≤ (1 / ε) ^ (d - 1) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hinv_ge1 ?_
    rw [Nat.cast_sub hd1]; push_cast
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hX_le : ((constructAPM hd1 γ ε H).centers.card : ℝ) ≤ C_X * (1 / ε) ^ (d - 1) :=
    hX_card_le.trans (mul_le_mul_of_nonneg_left hX_pow_le hC_X_pos.le)
  have hnat := constructAPM_constructionOps hd1 γ ε H
  dsimp only at hnat
  have hops_eq : ((constructAPM hd1 γ ε H).constructionOps : ℝ) =
      (H.length : ℝ) * (d : ℝ) +
        (2 * (d : ℝ) * ((Nat.ceil (2 / (ε / (16 * (d : ℝ)))) : ℝ) + 1) ^ (d - 1)) +
        ((gridCandidates d (((7 / 8 : ℝ) * γ * ((7 / 16 : ℝ) * ε)) / (512 * (d : ℝ)))).length :
          ℝ) *
          (((pruneHalfspaces hd1 γ ε H).length : ℝ) * (d : ℝ) +
            ((constructAPM hd1 γ ε H).centers.card : ℝ) * ((d : ℝ) * (d : ℝ))) +
        ((constructAPM hd1 γ ε H).centers.card : ℝ) *
          ((Nat.ceil (2 * (d : ℝ) * Real.log (1 / ((7 / 16 : ℝ) * ε)) /
            Real.log (4 / 3)) + 1 : ℕ) : ℝ) *
          ((pruneHalfspaces hd1 γ ε H).length : ℝ) * ((d : ℝ) * (d : ℝ)) +
        ((constructAPM hd1 γ ε H).centers.card : ℝ) *
          ((constructAPM hd1 γ ε H).centers.card : ℝ) *
          ((Nat.ceil (2 * (d : ℝ) * ((d : ℝ) + 1) *
            Real.log (8 * Real.sqrt d / ((7 / 16 : ℝ) * ε))) + 1 : ℕ) : ℝ) *
          ((d : ℝ) * (d : ℝ)) := by
    rw [hnat]
    push_cast [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    ring
  rw [hops_eq]
  have hKM_nn : 0 ≤ K_M := by dsimp [K_M]; positivity
  have hKG_nn : 0 ≤ K_G := by dsimp [K_G]; positivity
  have hKNr_nn : 0 ≤ K_Nr := by dsimp [K_Nr]; positivity
  have hKNe_nn : 0 ≤ K_Ne := by dsimp [K_Ne]; positivity
  exact ops_poly_combine hd (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hinv_ge1 hKM_nn hKG_nn hKNr_nn hKNe_nn hC_X_pos.le
    htail hM_le hG_le hX_le hNr_le hNe_le (le_max_left _ _) (le_max_right _ _)

/-! ### Lemma 4.5 (`apm-construction.lem`): Constructive APM Graph in `O(n + 1 / ε^{2d})` Time -/

/-- **Lemma 4.5 (`apm-construction.lem`, Constructive APM Preprocessing, `d ≥ 2`)**:
For every dimension `d ≥ 2` and `γ ∈ (0, 1]`, there exist positive constants
`C_space, C_query, C_finger, C_build` depending only on `d` and `γ` such that for any
`γ`-canonical convex polytope `K = polytopeOfHalfspaces H` (`n = H.length` halfspaces) and any
`0 < ε < γ / 2`, the concrete constructor `ds := constructAPM (by omega) γ ε H` produces an
APM graph data structure satisfying:
1. **Preprocessing time**: `ds.constructionOps ≤ C_build * (n + (1 / ε) ^ (2 * d))`
   (universal exponent `2 * d`, with exponent constant `2` independent of `ε` and `d`);
2. **Space**: `ds.spaceWords ≤ C_space * (1 / ε) ^ ((d - 1) / 2)`;
3. **Worst-case query (`ε`-APM)**: for all `q ∈ ℝᵈ`, `q ∈ K_ε → (ds.query q).answer = true`,
   `(ds.query q).answer = true → q ∈ K`, and work `≤ C_query * (1 + log (1 / ε))`;
4. **Finger search**: for all `p, q ∈ K_ε` and `finger` covering `p`,
   `ds.fingerQuery p q finger` answers `true` with `q ∈ E_cov(finalVertex)` in work
   `≤ C_finger * (1 + d_K(p, q))`;
5. **Graph fidelity**: every edge of `apmGraph ds.covEllipsoid ds.centers` is present in
   `ds.graph`, and `ds.graph.maxDegree ≤ O_d(1)`. -/
theorem apm_construction {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ C_space C_query C_finger C_build : ℝ,
      0 < C_space ∧ 0 < C_query ∧ 0 < C_finger ∧ 0 < C_build ∧
      ∀ {ε : ℝ} {K : ConvexBody (EuclideanSpace ℝ (Fin d))} {H : List (Halfspace d)},
        IsCanonicalForm γ K → (K : Set _) = polytopeOfHalfspaces H → 0 < ε → 2 * ε < γ →
        let ds := constructAPM (by omega) γ ε H
        (ds.constructionOps : ℝ) ≤ C_build * ((H.length : ℝ) + (1 / ε) ^ (2 * d)) ∧
        (ds.spaceWords : ℝ) ≤ C_space * (1 / ε) ^ (((d : ℝ) - 1) / 2) ∧
        (∀ u v, (apmGraph ds.covEllipsoid ds.centers).Adj u v → ds.graph.Adj u v) ∧
        (∀ q : EuclideanSpace ℝ (Fin d),
          let res := ds.query q
          (q ∈ erosion γ ε K → res.answer = true) ∧
          (res.answer = true → q ∈ (K : Set _)) ∧
          ((res.steps * (ds.maxDegree + 1) : ℕ) : ℝ) ≤ C_query * (1 + Real.log (1 / ε))) ∧
        (∀ {p q : EuclideanSpace ℝ (Fin d)}, p ∈ erosion γ ε K → q ∈ erosion γ ε K →
          ∀ (finger : { x // x ∈ ds.centers }), p ∈ ds.covEllipsoid finger.1 →
            let res := ds.fingerQuery p q finger
            res.answer = true ∧ q ∈ ds.covEllipsoid res.finalVertex.1 ∧
              ((res.steps * (ds.maxDegree + 1) : ℕ) : ℝ) ≤
                C_finger * (1 + hilbertDist K p q)) := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd1
  have hsd_ge1 : (1 : ℝ) ≤ Real.sqrt d := by
    rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg d)]
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    linarith
  set γ' : ℝ := (7 / 8 : ℝ) * γ
  have hγ'0 : 0 < γ' := mul_pos (by norm_num) hγ0
  have hγ'1 : γ' ≤ 1 := by dsimp [γ']; linarith
  set κ : ℝ := 2 * Real.sqrt d
  have hκ_ge1 : 1 ≤ κ := by dsimp [κ]; linarith
  have hlamP0 : 0 < approxLamP d := by dsimp [approxLamP]; positivity
  have hlamP5 : approxLamP d ≤ 1 / 5 := by
    dsimp [approxLamP]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    linarith
  set r_cov : ℝ := approxLamMark d
  have hr_cov_pos : 0 < r_cov := by dsimp [r_cov, approxLamMark]; positivity
  set c_step : ℝ := (1 / 2) * Real.log (1 + r_cov)
  have hc_step_pos : 0 < c_step := by
    dsimp [c_step]; exact mul_pos (by norm_num) (Real.log_pos (by linarith))
  obtain ⟨C_sz', hC_sz'_pos, hC_sz'⟩ :=
    delone_size_bound_approx hd hγ'0 hγ'1 hκ_ge1 hlamP0 hlamP5
  obtain ⟨C_q', hC_q'_pos, hC_q'⟩ :=
    apm_query_time_parametric (d := d) hγ'0 hγ'1 hκ_ge1 hlamP0
      (by norm_num : (0 : ℝ) < approxLamC) (by norm_num : approxLamC < 1) hc_step_pos
  set lam0_t : ℝ :=
    ((2 + (approxLamP d / approxLamTest) * (1 + approxLamTest)) / (1 - approxLamTest)) *
      κ * approxLamTest
  set D_max : ℝ := (lam0_t / approxLamP d) ^ (2 * d)
  have hlam0_pos : 0 < lam0_t := by dsimp [lam0_t, approxLamTest, κ]; positivity
  have hD_max_nn : 0 ≤ D_max := by dsimp [D_max]; positivity
  set W_vert : ℝ := (d : ℝ) + (d : ℝ) * (d : ℝ) + D_max
  have hW_pos : 0 < W_vert := by dsimp [W_vert]; positivity
  set C_X : ℝ := C_sz' * (16 / 7 : ℝ) ^ (((d : ℝ) - 1) / 2)
  have hC_X_pos : 0 < C_X := by dsimp [C_X]; positivity
  set C_space : ℝ := C_X * W_vert
  have hC_space_pos : 0 < C_space := mul_pos hC_X_pos hW_pos
  set C_query : ℝ := C_q' * (1 + Real.log (16 / 7)) * (D_max + 1)
  have hlog167 : 0 < Real.log (16 / 7 : ℝ) := Real.log_pos (by norm_num)
  have hC_query_pos : 0 < C_query := by dsimp [C_query]; positivity
  set C_finger : ℝ :=
    max ((2 + Real.log (8 / 7) / c_step) * (D_max + 1)) ((D_max + 1) / c_step)
  have hC_finger_pos : 0 < C_finger := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  set K_M : ℝ := 2 * (d : ℝ) + 2 * (d : ℝ) * (34 * (d : ℝ)) ^ (d - 1)
  set K_G : ℝ := 1 + (1 + 2048 * (d : ℝ) / γ') ^ d
  set K_Nr : ℝ := 2 * (d : ℝ) / Real.log (4 / 3) * (16 / 7) + 2
  set K_Ne : ℝ := 2 * (d : ℝ) * ((d : ℝ) + 1) * (128 * Real.sqrt d / 7) + 2
  set C_build : ℝ :=
    max (d : ℝ)
      (K_M + K_G * (K_M * (d : ℝ) + C_X * ((d : ℝ) * (d : ℝ))) +
        C_X * K_Nr * K_M * ((d : ℝ) * (d : ℝ)) +
        C_X * C_X * K_Ne * ((d : ℝ) * (d : ℝ)))
  have hC_build_pos : 0 < C_build := lt_of_lt_of_le hd_pos (le_max_left _ _)
  refine ⟨C_space, C_query, C_finger, C_build, hC_space_pos, hC_query_pos, hC_finger_pos,
    hC_build_pos, fun {ε K H} hK hKH hε0 hε => ?_⟩
  classical
  set ε' : ℝ := (7 / 16 : ℝ) * ε
  have hε'0 : 0 < ε' := mul_pos (by norm_num) hε0
  have hε' : 2 * ε' < γ' := by dsimp [ε', γ']; linarith
  have hinv_ε_ge1 : (1 : ℝ) ≤ 1 / ε := (one_le_div hε0).2 (by linarith [hK.γ_le_one])
  set H' := pruneHalfspaces hd1 γ ε H
  set K' := prunedConvexBody hd1 hK hKH hε0 hε
  have hK' : IsCanonicalForm γ' K' := isCanonicalForm_prunedConvexBody hd1 hK hKH hε0 hε
  have hK'H' : (K' : Set (EuclideanSpace ℝ (Fin d))) = polytopeOfHalfspaces H' :=
    coe_prunedConvexBody hd1 hK hKH hε0 hε
  have hH'_unit : ∀ h ∈ H', ‖h.normal‖ = 1 := fun _ hh => pruneHalfspaces_norm_eq_one hd1 hh
  have her_sub : erosion γ ε K ⊆ erosion γ' ε' K' :=
    erosion_subset_prunedConvexBody_erosion hd1 hK hKH hε0 hε
  have hK'_sub_K :
      (K' : Set (EuclideanSpace ℝ (Fin d))) ⊆ (K : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [hK'H']; exact polytopeOfHalfspaces_pruned_subset hd1 hK hKH hε0 hε
  set N_round : ℕ := Nat.ceil (2 * (d : ℝ) * Real.log (1 / ε') / Real.log (4 / 3)) + 1
  have hN_round : 2 * (d : ℝ) * Real.log (1 / ε') / Real.log (4 / 3) < (N_round : ℝ) := by
    have h1 := Nat.le_ceil (2 * (d : ℝ) * Real.log (1 / ε') / Real.log (4 / 3))
    dsimp [N_round]; push_cast; linarith
  set h_step : ℝ := (γ' * ε') / (512 * (d : ℝ))
  set cands := gridCandidates d h_step
  set pairs := greedyPack H' γ' ε' N_round cands
  obtain ⟨hp_inv, hp_pair, hp_cov, hp_zero⟩ :=
    greedyPack_invariants hK' hK'H' hε' N_round cands
  set rawX : Finset (EuclideanSpace ℝ (Fin d)) := (pairs.map Prod.fst).toFinset
  have h0_rawX : (0 : EuclideanSpace ℝ (Fin d)) ∈ rawX := by
    rcases hp_zero rfl with ⟨p, hp, hp0⟩
    exact List.mem_toFinset.2 (List.mem_map.2 ⟨p, hp, hp0⟩)
  set ds := constructAPM hd1 γ ε H
  have hds_X : ds.centers = rawX := Finset.insert_eq_of_mem h0_rawX
  have hX_sub_er : (ds.centers : Set (EuclideanSpace ℝ (Fin d))) ⊆ erosion γ' ε' K' := by
    intro x hx; rw [hds_X] at hx
    rcases List.mem_map.1 (List.mem_toFinset.1 hx) with ⟨p, hp, rfl⟩
    exact (hp_inv p hp).1
  have hA_pos : ∀ x ∈ erosion γ' ε' K', (roundMacbeath H' x N_round).1.PosDef := fun x hx =>
    (roundMacbeath_spec hd1 hK' hK'H' hH'_unit hε'0 hε' hx hN_round).1
  have hA_in_pos : ∀ x ∈ erosion γ' ε' K',
      ((4 * (d : ℝ))⁻¹ • (roundMacbeath H' x N_round).1).PosDef := fun x hx =>
    posDef_smul_real (hA_pos x hx) (inv_pos.2 (mul_pos (by norm_num) hd_pos))
  let L : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) := fun x =>
    if hx : x ∈ erosion γ' ε' K' then posDefEquiv (hA_in_pos x hx)
    else ContinuousLinearEquiv.refl ℝ _
  have hL_sub : ∀ x ∈ erosion γ' ε' K', ∀ r : ℝ, 0 ≤ r →
      (fun u => x + r • L x u) '' Metric.closedBall 0 1 ⊆ macbeathRegion K' r x := by
    intro x hx r hr
    simpa [L, hx] using
      (roundMacbeath_cle_sandwich hd1 hK' hK'H' hH'_unit hε'0 hε' hx hN_round).1 r hr
  have hL_sup : ∀ x ∈ erosion γ' ε' K', ∀ r : ℝ, 0 ≤ r →
      macbeathRegion K' r x ⊆ (fun u => x + (r * κ) • L x u) '' Metric.closedBall 0 1 := by
    intro x hx r hr
    simpa [L, hx, κ] using
      (roundMacbeath_cle_sandwich hd1 hK' hK'H' hH'_unit hε'0 hε' hx hN_round).2 r hr
  have hL_ell : ∀ x ∈ erosion γ' ε' K', ∀ r : ℝ, 0 < r →
      (fun u => x + r • L x u) '' Metric.closedBall 0 1 =
        WithLp.toLp 2 ''
          Matrix.ellipsoid (((r ^ 2) * (4 * (d : ℝ))⁻¹) • (roundMacbeath H' x N_round).1)
            x.ofLp := by
    intro x hx r hr
    have h1 := image_posDefEquiv_eq_ellipsoid (hA_in_pos x hx) x hr
    rw [smul_smul] at h1
    simpa [L, hx] using h1
  have hX_disj := constructAPM_pairwiseDisjoint hd1 hK' hε'0 hε' hp_inv hp_pair hds_X
    L hL_sub hL_sup hL_ell
  have hX_card_le : (ds.centers.card : ℝ) ≤ C_X * (1 / ε) ^ (((d : ℝ) - 1) / 2) := by
    have h1 := hC_sz' K' hK' ε' hε'0 hε' L hL_sub hL_sup ds.centers hX_sub_er hX_disj
    have hpow : (1 / ε') ^ (((d : ℝ) - 1) / 2) =
        (16 / 7 : ℝ) ^ (((d : ℝ) - 1) / 2) * (1 / ε) ^ (((d : ℝ) - 1) / 2) := by
      have : 1 / ε' = (16 / 7 : ℝ) * (1 / ε) := by dsimp [ε']; field_simp [hε0.ne']
      rw [this, Real.mul_rpow (by norm_num) (by positivity)]
    rw [hpow] at h1
    dsimp [C_X]; linarith
  have h2ε'_lt : 2 * ε' / γ' < 1 / 2 := by
    have hrew : 2 * ε' / γ' = ε / γ := by dsimp [ε', γ']; field_simp [hγ0.ne']; ring
    rw [hrew, div_lt_div_iff₀ hγ0 (by norm_num)]; linarith
  have hball_cov : ∀ y ∈ erosion γ' ε' K', ∃ w ∈ ds.centers,
      hilbertBall K' y c_step ⊆ (fun u => w + approxLamC • L w u) '' Metric.closedBall 0 1 :=
    constructAPM_ball_covering hd1 hK' hε'0 hε' h2ε'_lt hp_inv hp_cov hds_X L hL_sub hL_sup hL_ell
  have hcov_eq : ∀ x ∈ ds.centers,
      ds.covEllipsoid x = (fun u => x + approxLamC • L x u) '' Metric.closedBall 0 1 :=
    fun x hx => (hL_ell x (hX_sub_er hx) approxLamC (by norm_num)).symm
  obtain ⟨hgraph_sup, hgraph_sub⟩ :=
    constructAPM_graph_edges hd1 hK' hε0 hε hX_sub_er hA_pos L hL_sub hL_sup hL_ell
  have hdeg_le : ∀ u : { x // x ∈ ds.centers }, (ds.graph.degree u : ℝ) ≤ D_max := by
    intro u
    let G_t := apmGraph (fun x => (fun t => x + approxLamTest • L x t) '' Metric.closedBall 0 1)
      ds.centers
    have hle_nat : ds.graph.degree u ≤ G_t.degree u := by
      apply Finset.card_le_card
      intro v hv
      rw [SimpleGraph.mem_neighborFinset] at hv ⊢
      exact hgraph_sub u v hv
    have hGt_bd := apm_overlap_bound_approx (K := K') hκ_ge1 hlamP0
      (by norm_num : (0 : ℝ) < approxLamTest) (by norm_num : approxLamTest < 1) L
      (fun x hx => erosion_subset_interior hK'.zero_mem_interior hγ'0 hε'0 hε' (hX_sub_er hx))
      (fun x hx => hL_sub x (hX_sub_er hx))
      (fun x hx => hL_sup x (hX_sub_er hx))
      hX_disj u
    exact (Nat.cast_le.2 hle_nat).trans hGt_bd
  have hmaxdeg_le : (ds.maxDegree : ℝ) ≤ D_max := by
    have : Nonempty { x // x ∈ ds.centers } := ⟨ds.root⟩
    obtain ⟨u, hu⟩ := ds.graph.exists_maximal_degree_vertex
    have hrew : ds.maxDegree = ds.graph.degree u := by
      dsimp [APMDataStructure.maxDegree]; rw [hu]
    rw [hrew]; exact hdeg_le u
  refine ⟨constructAPM_ops_bound hd hγ0 hγ1 hε0 hε hC_X_pos H hX_card_le,
    ?_, hgraph_sup, ?_, ?_⟩
  · have hsum_le : (ds.spaceWords : ℝ) ≤ (ds.centers.card : ℝ) * W_vert := by
      dsimp [APMDataStructure.spaceWords]
      rw [apmStorageSize_eq]
      push_cast
      calc ∑ v : { x // x ∈ ds.centers },
              ((d : ℝ) + (d : ℝ) * (d : ℝ) + (ds.graph.degree v : ℝ))
          ≤ ∑ _v : { x // x ∈ ds.centers }, W_vert := by
            refine Finset.sum_le_sum fun v _ => ?_
            have := hdeg_le v; dsimp [W_vert]; linarith
        _ = (ds.centers.card : ℝ) * W_vert := by simp [Finset.sum_const]
    calc (ds.spaceWords : ℝ) ≤ (ds.centers.card : ℝ) * W_vert := hsum_le
      _ ≤ (C_X * (1 / ε) ^ (((d : ℝ) - 1) / 2)) * W_vert :=
          mul_le_mul_of_nonneg_right hX_card_le hW_pos.le
      _ = C_space * (1 / ε) ^ (((d : ℝ) - 1) / 2) := by dsimp [C_space]; ring
  · intro q
    have hroot_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈
        (fun u => ds.root.1 + approxLamC • L ds.root.1 u) '' Metric.closedBall 0 1 := by
      have hroot0 : ds.root.1 = 0 := rfl
      rw [hroot0]
      exact ⟨0, Metric.mem_closedBall_self zero_le_one, by simp⟩
    obtain ⟨hq_comp, hq_sound, hq_steps⟩ :=
      hC_q' hK' hε'0 hε' L hX_sub_er
        (fun x hx => hL_sub x (hX_sub_er hx))
        (fun x hx => hL_sup x (hX_sub_er hx))
        hX_disj hball_cov ds.root hroot_mem q
    have hsearch_eq : ds.query q =
        apmSearch (fun x => (fun u => x + approxLamC • L x u) '' Metric.closedBall 0 1)
          ds.centers 0 q ds.root :=
      apmSearch_congr hcov_eq
    rw [hsearch_eq]
    have hlog_ε'_le : 1 + Real.log (1 / ε') ≤ (1 + Real.log (16 / 7)) * (1 + Real.log (1 / ε)) := by
      have hsplit : Real.log (1 / ε') = Real.log (16 / 7 : ℝ) + Real.log (1 / ε) := by
        have : 1 / ε' = (16 / 7 : ℝ) * (1 / ε) := by dsimp [ε']; field_simp [hε0.ne']
        rw [this, Real.log_mul (by norm_num) (by positivity)]
      have hlog_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg hinv_ε_ge1
      rw [hsplit]; nlinarith
    refine ⟨fun hq_er => hq_comp (her_sub hq_er), fun hans => hK'_sub_K (hq_sound hans), ?_⟩
    push_cast
    have hD_le : (ds.maxDegree : ℝ) + 1 ≤ D_max + 1 := by linarith
    have hge1' : (1 : ℝ) ≤ 1 / ε' := (one_le_div hε'0).2 (by linarith [hK'.γ_le_one])
    have hlog'_nn : 0 ≤ 1 + Real.log (1 / ε') := by have := Real.log_nonneg hge1'; linarith
    calc ((apmSearch (fun x => (fun u => x + approxLamC • L x u) '' Metric.closedBall 0 1)
            ds.centers 0 q ds.root).steps : ℝ) * ((ds.maxDegree : ℝ) + 1)
        ≤ (C_q' * (1 + Real.log (1 / ε'))) * (D_max + 1) :=
          mul_le_mul hq_steps hD_le (by positivity) (by positivity)
      _ ≤ (C_q' * ((1 + Real.log (16 / 7)) * (1 + Real.log (1 / ε)))) * (D_max + 1) := by
          gcongr
      _ = C_query * (1 + Real.log (1 / ε)) := by dsimp [C_query]; ring
  · intro p q hp hq finger hfinger
    have hcomp : ∀ x, IsCompact ((fun u => x + approxLamC • L x u) '' Metric.closedBall 0 1) :=
      fun x => (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).image
        (continuous_const.add (continuous_const_smul approxLamC |>.comp (L x).continuous))
    have hfinger' : p ∈
        (fun u => finger.1 + approxLamC • L finger.1 u) '' Metric.closedBall 0 1 := by
      rwa [← hcov_eq finger.1 finger.2]
    obtain ⟨hans, hq_cov', hsteps⟩ :=
      apm_finger_search_parametric hK' hε'0 hε' hc_step_pos hcomp hball_cov
        (her_sub hp) (her_sub hq) hfinger'
    have hsearch_eq : ds.fingerQuery p q finger =
        apmSearch (fun x => (fun u => x + approxLamC • L x u) '' Metric.closedBall 0 1)
          ds.centers p q finger :=
      apmSearch_congr hcov_eq
    rw [hsearch_eq]
    have hdist_stab : hilbertDist K' p q ≤ hilbertDist K p q + Real.log (8 / 7) :=
      hilbertDist_prunedConvexBody_le hd1 hK hKH hε0 hε hp hq
    have hnn_hd : 0 ≤ hilbertDist K p q :=
      hilbertDist_nonneg (erosion_subset_interior hK.zero_mem_interior hγ0 hε0 hε hp)
        (erosion_subset_interior hK.zero_mem_interior hγ0 hε0 hε hq)
    refine ⟨hans, by rw [hcov_eq _ (apmSearch _ _ _ _ _).finalVertex.2]; exact hq_cov', ?_⟩
    push_cast
    have hD_le : (ds.maxDegree : ℝ) + 1 ≤ D_max + 1 := by linarith
    have h1 : (2 + Real.log (8 / 7) / c_step) * (D_max + 1) ≤ C_finger := le_max_left _ _
    have h2 : (D_max + 1) / c_step ≤ C_finger := le_max_right _ _
    calc ((apmSearch (fun x => (fun u => x + approxLamC • L x u) '' Metric.closedBall 0 1)
            ds.centers p q finger).steps : ℝ) * ((ds.maxDegree : ℝ) + 1)
        ≤ (2 + hilbertDist K' p q / c_step) * (D_max + 1) :=
          mul_le_mul hsteps hD_le (by positivity) (by
            have := hilbertDist_nonneg
              (erosion_subset_interior hK'.zero_mem_interior hγ'0 hε'0 hε' (her_sub hp))
              (erosion_subset_interior hK'.zero_mem_interior hγ'0 hε'0 hε' (her_sub hq))
            positivity)
      _ ≤ (2 + (hilbertDist K p q + Real.log (8 / 7)) / c_step) * (D_max + 1) := by gcongr
      _ = (2 + Real.log (8 / 7) / c_step) * (D_max + 1) +
            ((D_max + 1) / c_step) * hilbertDist K p q := by ring
      _ ≤ C_finger + C_finger * hilbertDist K p q := by nlinarith
      _ = C_finger * (1 + hilbertDist K p q) := by ring

end Papers.arxiv_2607_28885
