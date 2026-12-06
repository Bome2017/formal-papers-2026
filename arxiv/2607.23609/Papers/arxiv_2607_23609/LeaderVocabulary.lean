module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristiano Tamborrino, "Random Indexing for
   Image Change Detection: A Distance-Threshold Vocabulary Approach", arXiv:2607.23609 (v1),
   https://arxiv.org/abs/2607.23609v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Data.List.Basic
import Mathlib.Topology.MetricSpace.Basic

/-! # Distance-Threshold (Leader) Vocabulary Construction and Stability Radius

Formalizes the greedy distance-threshold (leader) clustering rule for visual vocabulary
construction on pseudo-metric and normed feature spaces, its simultaneous covering and packing
guarantees, and its stability radius under bounded inter-date radiometric perturbations.

## Main declarations

- `leaderClusterStep`, `leaderCluster`: greedy distance-threshold leader clustering on a finite
  list of feature vectors, creating a new prototype whenever no existing prototype lies within
  distance `ε`.
- `leaderCluster_covering`: every processed point lies within distance `ε` of at least one
  prototype in the resulting vocabulary.
- `leaderCluster_packing`: any two distinct prototypes in the resulting vocabulary are separated
  by distance strictly greater than `ε`.
- `IsNearestPrototype`, `exists_isNearestPrototype`: nearest-prototype assignment predicate and
  existence on nonempty prototype lists.
- `stability_radius`, `leaderCluster_stability_radius`: if `c` is a prototype with `dist x c ≤ ε`
  and `x'` satisfies `dist x' x ≤ δ` with `δ < ε / 2 - dist x c`, then `c` remains the unique
  nearest prototype to `x'`.
- `leaderClusterStrict`, `leaderClusterStrict_covering`, `leaderClusterStrict_packing`: strict
  threshold variant (`dist < ε`) used in cross-validation comparisons.
- `norm_sub_sq_eq_inner`: expanded squared-norm identity in a real inner product space.
- `lloydRecenter`: one Lloyd-style refinement pass re-centering each prototype to the mean of its
  nearest-prototype assigned points.
- `leaderCluster_order_sensitive`, `lloyd_recentering_violates_packing`: explicit counterexamples
  showing visitation-order dependence and showing that Lloyd re-centering can break `ε`-packing.

## Source correspondence

- `arXiv:2607.23609v1`, Section 3.2.2: `leaderClusterStep`,
  `leaderCluster`, `IsNearestPrototype`.
- `arXiv:2607.23609v1`, Section 3.4, Proposition 3:
  `leaderCluster_covering`, `leaderCluster_packing`, `stability_radius`,
  `leaderCluster_stability_radius`.
- `arXiv:2607.23609v1`, Section 5.4: `leaderCluster_order_sensitive`, `lloydRecenter`,
  `lloyd_recentering_violates_packing`.
- `arXiv:2607.23609v1`, Section 5.8: `leaderClusterStrict`,
  `leaderClusterStrict_covering`, `leaderClusterStrict_packing`, `norm_sub_sq_eq_inner`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_23609

section LeaderClustering

variable {X : Type*} [PseudoMetricSpace X]

/-- Single greedy step of distance-threshold (leader) clustering: if `z` lies within closed
distance `ε` of some existing prototype in `acc`, `acc` is preserved; otherwise `z` is appended
as a new prototype. -/
noncomputable def leaderClusterStep (ε : ℝ) (acc : List X) (z : X) : List X := by
  classical
  exact if ∃ c ∈ acc, dist z c ≤ ε then acc else acc ++ [z]

/-- Greedy distance-threshold (leader) vocabulary construction over a finite ordered sequence `xs`
of points in a pseudo-metric space with threshold `ε`. -/
noncomputable def leaderCluster (ε : ℝ) (xs : List X) : List X :=
  xs.foldl (leaderClusterStep ε) []

lemma leaderClusterStep_def (ε : ℝ) (acc : List X) (z : X) :
    leaderClusterStep ε acc z =
      by classical exact if ∃ c ∈ acc, dist z c ≤ ε then acc else acc ++ [z] := by
  rfl

lemma leaderCluster_def (ε : ℝ) (xs : List X) :
    leaderCluster ε xs = xs.foldl (leaderClusterStep ε) [] := by
  rfl

@[simp]
theorem leaderCluster_nil (ε : ℝ) : leaderCluster ε ([] : List X) = [] := by
  rfl

private lemma foldl_leaderClusterStep_prefix (ε : ℝ) (acc xs : List X) :
    ∃ suf : List X, xs.foldl (leaderClusterStep ε) acc = acc ++ suf := by
  induction xs generalizing acc with
  | nil =>
    exact ⟨[], by simp⟩
  | cons z zs ih =>
    simp only [List.foldl_cons]
    by_cases h : ∃ c ∈ acc, dist z c ≤ ε
    · have hstep : leaderClusterStep ε acc z = acc := by
        classical
        simp only [leaderClusterStep_def, h, ↓reduceIte]
      rw [hstep]
      exact ih acc
    · have hstep : leaderClusterStep ε acc z = acc ++ [z] := by
        classical
        simp only [leaderClusterStep_def, h, ↓reduceIte]
      rw [hstep]
      obtain ⟨suf, hsuf⟩ := ih (acc ++ [z])
      exact ⟨z :: suf, by simpa [List.append_assoc] using hsuf⟩

private lemma foldl_leaderClusterStep_subset_append (ε : ℝ) (acc xs : List X) :
    ∀ c ∈ xs.foldl (leaderClusterStep ε) acc, c ∈ acc ∨ c ∈ xs := by
  induction xs generalizing acc with
  | nil =>
    intro c hc
    exact Or.inl hc
  | cons z zs ih =>
    intro c hc
    simp only [List.foldl_cons] at hc
    by_cases h : ∃ u ∈ acc, dist z u ≤ ε
    · have hstep : leaderClusterStep ε acc z = acc := by
        classical
        simp only [leaderClusterStep_def, h, ↓reduceIte]
      rw [hstep] at hc
      rcases ih acc c hc with hc_acc | hc_zs
      · exact Or.inl hc_acc
      · exact Or.inr (List.mem_cons_of_mem z hc_zs)
    · have hstep : leaderClusterStep ε acc z = acc ++ [z] := by
        classical
        simp only [leaderClusterStep_def, h, ↓reduceIte]
      rw [hstep] at hc
      rcases ih (acc ++ [z]) c hc with hc_acc_z | hc_zs
      · simp only [List.mem_append, List.mem_singleton] at hc_acc_z
        rcases hc_acc_z with hc_acc | rfl
        · exact Or.inl hc_acc
        · exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem z hc_zs)

/-- Every prototype returned by `leaderCluster` belongs to the input sequence `xs`. -/
theorem mem_leaderCluster_mem {ε : ℝ} {xs : List X} {c : X} (hc : c ∈ leaderCluster ε xs) :
    c ∈ xs := by
  rcases foldl_leaderClusterStep_subset_append ε [] xs c hc with hnil | hmem
  · simp at hnil
  · exact hmem

/-- Leader clustering on a nonempty input sequence produces a nonempty prototype list. -/
theorem leaderCluster_ne_nil {ε : ℝ} {xs : List X} (hxs : xs ≠ []) :
    leaderCluster ε xs ≠ [] := by
  cases xs with
  | nil => exact absurd rfl hxs
  | cons z zs =>
    simp only [leaderCluster_def, List.foldl_cons]
    have hstep : leaderClusterStep ε [] z = [z] := by
      classical
      simp [leaderClusterStep_def]
    rw [hstep]
    obtain ⟨suf, hsuf⟩ := foldl_leaderClusterStep_prefix ε [z] zs
    rw [hsuf]
    simp

private lemma foldl_leaderClusterStep_covering (ε : ℝ) (hε : 0 ≤ ε) (acc xs : List X)
    (hacc : ∀ c ∈ acc, ∃ u ∈ acc, dist c u ≤ ε) :
    ∀ z ∈ acc ++ xs, ∃ c ∈ xs.foldl (leaderClusterStep ε) acc, dist z c ≤ ε := by
  induction xs generalizing acc with
  | nil =>
    simpa using hacc
  | cons w ws ih =>
    intro z hz
    simp only [List.foldl_cons]
    by_cases h : ∃ u ∈ acc, dist w u ≤ ε
    · have hstep : leaderClusterStep ε acc w = acc := by
        classical
        simp only [leaderClusterStep_def, h, ↓reduceIte]
      rw [hstep]
      simp only [List.mem_append, List.mem_cons] at hz
      rcases hz with h1 | rfl | h2
      · exact ih acc hacc z (List.mem_append_left ws h1)
      · obtain ⟨u, hu, hwu⟩ := h
        obtain ⟨suf, hsuf⟩ := foldl_leaderClusterStep_prefix ε acc ws
        rw [hsuf]
        exact ⟨u, List.mem_append_left suf hu, hwu⟩
      · exact ih acc hacc z (List.mem_append_right acc h2)
    · have hstep : leaderClusterStep ε acc w = acc ++ [w] := by
        classical
        simp only [leaderClusterStep_def, h, ↓reduceIte]
      rw [hstep]
      have hacc' : ∀ c ∈ acc ++ [w], ∃ u ∈ acc ++ [w], dist c u ≤ ε := by
        intro c hc
        simp only [List.mem_append, List.mem_singleton] at hc ⊢
        rcases hc with hc_acc | rfl
        · obtain ⟨u, hu, hcu⟩ := hacc c hc_acc
          exact ⟨u, Or.inl hu, hcu⟩
        · exact ⟨c, Or.inr rfl, by simpa using hε⟩
      have hz' : z ∈ (acc ++ [w]) ++ ws := by
        simpa [List.append_assoc] using hz
      exact ih (acc ++ [w]) hacc' z hz'

/-- **Covering property of leader clustering**: for `0 ≤ ε`, every point `z ∈ xs` lies within
distance `ε` of at least one prototype `c ∈ leaderCluster ε xs`. -/
theorem leaderCluster_covering {ε : ℝ} (hε : 0 ≤ ε) {xs : List X} {z : X} (hz : z ∈ xs) :
    ∃ c ∈ leaderCluster ε xs, dist z c ≤ ε :=
  foldl_leaderClusterStep_covering ε hε [] xs (by simp) z (by simpa using hz)

private def IsSeparatedList (ε : ℝ) (l : List X) : Prop :=
  ∀ i : Fin l.length, ∀ j : Fin l.length, i ≠ j → ε < dist (l[i]) (l[j])

private lemma isSeparatedList_append_singleton {ε : ℝ} {acc : List X} {z : X}
    (hacc : IsSeparatedList ε acc) (hz : ∀ c ∈ acc, ε < dist c z) :
    IsSeparatedList ε (acc ++ [z]) := by
  intro i j hij
  have hi : i.val < acc.length + 1 := by simpa using i.isLt
  have hj : j.val < acc.length + 1 := by simpa using j.isLt
  by_cases hi_end : i.val = acc.length
  · have hj_lt : j.val < acc.length := by
      have : j.val ≠ acc.length := fun h ↦ hij (Fin.ext (hi_end.trans h.symm))
      omega
    have hget_i : (acc ++ [z])[i] = z := by
      simp [hi_end]
    have hget_j : (acc ++ [z])[j] = acc[j.val] := by
      simp [List.getElem_append_left hj_lt]
    rw [hget_i, hget_j, dist_comm]
    exact hz (acc[j.val]) (List.getElem_mem hj_lt)
  · have hi_lt : i.val < acc.length := by omega
    by_cases hj_end : j.val = acc.length
    · have hget_i : (acc ++ [z])[i] = acc[i.val] := by
        simp [List.getElem_append_left hi_lt]
      have hget_j : (acc ++ [z])[j] = z := by
        simp [hj_end]
      rw [hget_i, hget_j]
      exact hz (acc[i.val]) (List.getElem_mem hi_lt)
    · have hj_lt : j.val < acc.length := by omega
      have hget_i : (acc ++ [z])[i] = acc[i.val] := by
        simp [List.getElem_append_left hi_lt]
      have hget_j : (acc ++ [z])[j] = acc[j.val] := by
        simp [List.getElem_append_left hj_lt]
      rw [hget_i, hget_j]
      refine hacc ⟨i.val, hi_lt⟩ ⟨j.val, hj_lt⟩ (fun h ↦ hij (Fin.ext ?_))
      exact congrArg (Fin.val : Fin acc.length → ℕ) h

private lemma foldl_leaderClusterStep_separated (ε : ℝ) (acc xs : List X)
    (hacc : IsSeparatedList ε acc) :
    IsSeparatedList ε (xs.foldl (leaderClusterStep ε) acc) := by
  induction xs generalizing acc with
  | nil =>
    exact hacc
  | cons z zs ih =>
    simp only [List.foldl_cons]
    by_cases h : ∃ c ∈ acc, dist z c ≤ ε
    · have hstep : leaderClusterStep ε acc z = acc := by
        classical
        simp only [leaderClusterStep_def, h, ↓reduceIte]
      rw [hstep]
      exact ih acc hacc
    · have hstep : leaderClusterStep ε acc z = acc ++ [z] := by
        classical
        simp only [leaderClusterStep_def, h, ↓reduceIte]
      rw [hstep]
      push Not at h
      refine ih (acc ++ [z]) (isSeparatedList_append_singleton hacc ?_)
      intro c hc
      rw [dist_comm]
      exact h c hc

/-- **Packing property of leader clustering**: any two distinct prototypes `c, c'` in
`leaderCluster ε xs` satisfy `ε < dist c c'`. -/
theorem leaderCluster_packing {ε : ℝ} {xs : List X} {c c' : X}
    (hc : c ∈ leaderCluster ε xs) (hc' : c' ∈ leaderCluster ε xs) (hne : c ≠ c') :
    ε < dist c c' := by
  have hsep : IsSeparatedList ε (leaderCluster ε xs) :=
    foldl_leaderClusterStep_separated ε [] xs (by intro i; exact Fin.elim0 i)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc'
  have hij : (⟨i, hi⟩ : Fin (leaderCluster ε xs).length) ≠ ⟨j, hj⟩ := by
    intro h
    apply hne
    cases h
    rfl
  exact hsep ⟨i, hi⟩ ⟨j, hj⟩ hij

/-- For `0 ≤ ε`, the prototype list `leaderCluster ε xs` contains no duplicates. -/
theorem leaderCluster_nodup {ε : ℝ} (hε : 0 ≤ ε) (xs : List X) :
    (leaderCluster ε xs).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  by_contra hne
  have hlt : ε < dist ((leaderCluster ε xs)[i]) ((leaderCluster ε xs)[j]) :=
    foldl_leaderClusterStep_separated ε [] xs (by intro k; exact Fin.elim0 k) i j hne
  have heq : (leaderCluster ε xs)[i] = (leaderCluster ε xs)[j] := hij
  rw [heq, dist_self] at hlt
  linarith

/-- Predicate stating that `c` is a nearest prototype to `x` among the vocabulary `C`. -/
def IsNearestPrototype (C : List X) (x c : X) : Prop :=
  c ∈ C ∧ ∀ c' ∈ C, dist x c ≤ dist x c'

lemma isNearestPrototype_iff (C : List X) (x c : X) :
    IsNearestPrototype C x c ↔ c ∈ C ∧ ∀ c' ∈ C, dist x c ≤ dist x c' :=
  Iff.rfl

/-- Every nonempty prototype vocabulary admits at least one nearest prototype to any point `x`. -/
theorem exists_isNearestPrototype {C : List X} (hC : C ≠ []) (x : X) :
    ∃ c, IsNearestPrototype C x c := by
  induction C with
  | nil => exact absurd rfl hC
  | cons a tl ih =>
    cases tl with
    | nil =>
      refine ⟨a, List.mem_cons_self, ?_⟩
      intro c' hc'
      simp only [List.mem_singleton] at hc'
      subst hc'
      exact le_rfl
    | cons b bs =>
      obtain ⟨c₀, hc₀_mem, hc₀_min⟩ := ih (List.cons_ne_nil b bs)
      by_cases ha : dist x a ≤ dist x c₀
      · refine ⟨a, List.mem_cons_self, ?_⟩
        intro c' hc'
        rcases List.mem_cons.mp hc' with rfl | hc'_tl
        · exact le_rfl
        · exact ha.trans (hc₀_min c' hc'_tl)
      · push Not at ha
        refine ⟨c₀, List.mem_cons_of_mem a hc₀_mem, ?_⟩
        intro c' hc'
        rcases List.mem_cons.mp hc' with rfl | hc'_tl
        · exact ha.le
        · exact hc₀_min c' hc'_tl

/-- **Stability radius of an `ε`-separated prototype set**: if `c ∈ C` is separated by strictly
more than `ε` from every other `c' ∈ C`, `dist x c ≤ ρ`, and `dist x' x ≤ δ` with
`δ < ε / 2 - ρ`, then `dist x' c < dist x' c'` for all `c' ∈ C` with `c' ≠ c`; in particular, `c`
is the unique nearest prototype to `x'`. -/
theorem stability_radius {C : List X} {ε ρ δ : ℝ}
    (hpack : ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ε < dist c c')
    {c x x' : X} (hc : c ∈ C) (hρ : dist x c ≤ ρ) (hδ : dist x' x ≤ δ)
    (hrad : δ < ε / 2 - ρ) :
    (∀ c' ∈ C, c' ≠ c → dist x' c < dist x' c') ∧
      IsNearestPrototype C x' c ∧
      (∀ c' : X, IsNearestPrototype C x' c' → c' = c) := by
  have hstrict : ∀ c' ∈ C, c' ≠ c → dist x' c < dist x' c' := by
    intro c' hc' hne
    have hxc : dist x' c ≤ δ + ρ :=
      (dist_triangle x' x c).trans (add_le_add hδ hρ)
    have hcc' : ε < dist c c' := hpack c hc c' hc' hne.symm
    have htri : dist c c' ≤ dist x' c + dist x' c' := by
      rw [dist_comm x' c]
      exact dist_triangle c x' c'
    linarith
  have hnearest : IsNearestPrototype C x' c := by
    refine ⟨hc, fun c' hc' ↦ ?_⟩
    by_cases hne : c' = c
    · subst hne
      exact le_rfl
    · exact (hstrict c' hc' hne).le
  have huniq : ∀ c' : X, IsNearestPrototype C x' c' → c' = c := by
    intro c' ⟨hc'_mem, hc'_min⟩
    by_contra hne
    have hlt := hstrict c' hc'_mem hne
    have hle := hc'_min c hc
    linarith
  exact ⟨hstrict, hnearest, huniq⟩

/-- **Stability radius of the leader-clustering vocabulary**: if `c ∈ leaderCluster ε xs` has
`ρ := dist x c ≤ ε` and `x'` satisfies `dist x' x ≤ δ` with `δ < ε / 2 - ρ`, then `c` remains
the unique nearest prototype to `x'` in `leaderCluster ε xs`. -/
theorem leaderCluster_stability_radius {ε δ : ℝ} {xs : List X}
    {c x x' : X} (hc : c ∈ leaderCluster ε xs) (hδ : dist x' x ≤ δ)
    (hrad : δ < ε / 2 - dist x c) :
    IsNearestPrototype (leaderCluster ε xs) x' c ∧
      (∀ c' : X, IsNearestPrototype (leaderCluster ε xs) x' c' → c' = c) := by
  obtain ⟨_, hnearest, huniq⟩ :=
    stability_radius (fun u hu v hv huv ↦ leaderCluster_packing hu hv huv)
      hc le_rfl hδ hrad
  exact ⟨hnearest, huniq⟩

/-- Normed-space specialization of `leaderCluster_stability_radius` for an additive perturbation
`x' = x + η` with `‖η‖ ≤ δ < ε / 2 - ‖x - c‖`. -/
theorem leaderCluster_stability_radius_add {E : Type*} [NormedAddCommGroup E]
    {ε δ : ℝ} {xs : List E} {c x η : E} (hc : c ∈ leaderCluster ε xs)
    (hη : ‖η‖ ≤ δ) (hrad : δ < ε / 2 - ‖x - c‖) :
    IsNearestPrototype (leaderCluster ε xs) (x + η) c ∧
      (∀ c' : E, IsNearestPrototype (leaderCluster ε xs) (x + η) c' → c' = c) := by
  have hδ : dist (x + η) x ≤ δ := by
    simpa [dist_eq_norm, add_sub_cancel_left] using hη
  have hrad' : δ < ε / 2 - dist x c := by
    simpa [dist_eq_norm] using hrad
  exact leaderCluster_stability_radius hc hδ hrad'

end LeaderClustering

section CrossValidationVariants

variable {X : Type*} [PseudoMetricSpace X]

/-- Strict-threshold variant of `leaderClusterStep`, assigning `z` to an existing prototype only
when `dist z c < ε` and creating a new prototype whenever `ε ≤ dist z c` for all existing
prototypes. -/
noncomputable def leaderClusterStrictStep (ε : ℝ) (acc : List X) (z : X) : List X := by
  classical
  exact if ∃ c ∈ acc, dist z c < ε then acc else acc ++ [z]

/-- Strict-threshold leader clustering over a finite sequence `xs`. -/
noncomputable def leaderClusterStrict (ε : ℝ) (xs : List X) : List X :=
  xs.foldl (leaderClusterStrictStep ε) []

lemma leaderClusterStrictStep_def (ε : ℝ) (acc : List X) (z : X) :
    leaderClusterStrictStep ε acc z =
      by classical exact if ∃ c ∈ acc, dist z c < ε then acc else acc ++ [z] := by
  rfl

lemma leaderClusterStrict_def (ε : ℝ) (xs : List X) :
    leaderClusterStrict ε xs = xs.foldl (leaderClusterStrictStep ε) [] := by
  rfl

private lemma foldl_leaderClusterStrictStep_prefix (ε : ℝ) (acc xs : List X) :
    ∃ suf : List X, xs.foldl (leaderClusterStrictStep ε) acc = acc ++ suf := by
  induction xs generalizing acc with
  | nil => exact ⟨[], by simp⟩
  | cons z zs ih =>
    simp only [List.foldl_cons]
    by_cases h : ∃ c ∈ acc, dist z c < ε
    · have hstep : leaderClusterStrictStep ε acc z = acc := by
        classical
        simp only [leaderClusterStrictStep_def, h, ↓reduceIte]
      rw [hstep]
      exact ih acc
    · have hstep : leaderClusterStrictStep ε acc z = acc ++ [z] := by
        classical
        simp only [leaderClusterStrictStep_def, h, ↓reduceIte]
      rw [hstep]
      obtain ⟨suf, hsuf⟩ := ih (acc ++ [z])
      exact ⟨z :: suf, by simpa [List.append_assoc] using hsuf⟩

private lemma foldl_leaderClusterStrictStep_covering (ε : ℝ) (hε : 0 < ε) (acc xs : List X)
    (hacc : ∀ c ∈ acc, ∃ u ∈ acc, dist c u < ε) :
    ∀ z ∈ acc ++ xs, ∃ c ∈ xs.foldl (leaderClusterStrictStep ε) acc, dist z c < ε := by
  induction xs generalizing acc with
  | nil => simpa using hacc
  | cons w ws ih =>
    intro z hz
    simp only [List.foldl_cons]
    by_cases h : ∃ u ∈ acc, dist w u < ε
    · have hstep : leaderClusterStrictStep ε acc w = acc := by
        classical
        simp only [leaderClusterStrictStep_def, h, ↓reduceIte]
      rw [hstep]
      simp only [List.mem_append, List.mem_cons] at hz
      rcases hz with h1 | rfl | h2
      · exact ih acc hacc z (List.mem_append_left ws h1)
      · obtain ⟨u, hu, hwu⟩ := h
        obtain ⟨suf, hsuf⟩ := foldl_leaderClusterStrictStep_prefix ε acc ws
        rw [hsuf]
        exact ⟨u, List.mem_append_left suf hu, hwu⟩
      · exact ih acc hacc z (List.mem_append_right acc h2)
    · have hstep : leaderClusterStrictStep ε acc w = acc ++ [w] := by
        classical
        simp only [leaderClusterStrictStep_def, h, ↓reduceIte]
      rw [hstep]
      have hacc' : ∀ c ∈ acc ++ [w], ∃ u ∈ acc ++ [w], dist c u < ε := by
        intro c hc
        simp only [List.mem_append, List.mem_singleton] at hc ⊢
        rcases hc with hc_acc | rfl
        · obtain ⟨u, hu, hcu⟩ := hacc c hc_acc
          exact ⟨u, Or.inl hu, hcu⟩
        · exact ⟨c, Or.inr rfl, by simpa using hε⟩
      exact ih (acc ++ [w]) hacc' z (by simpa [List.append_assoc] using hz)

/-- Open covering property of strict-threshold leader clustering for `0 < ε`. -/
theorem leaderClusterStrict_covering {ε : ℝ} (hε : 0 < ε) {xs : List X} {z : X} (hz : z ∈ xs) :
    ∃ c ∈ leaderClusterStrict ε xs, dist z c < ε :=
  foldl_leaderClusterStrictStep_covering ε hε [] xs (by simp) z (by simpa using hz)

private def IsWeaklySeparatedList (ε : ℝ) (l : List X) : Prop :=
  ∀ i : Fin l.length, ∀ j : Fin l.length, i ≠ j → ε ≤ dist (l[i]) (l[j])

private lemma isWeaklySeparatedList_append_singleton {ε : ℝ} {acc : List X} {z : X}
    (hacc : IsWeaklySeparatedList ε acc) (hz : ∀ c ∈ acc, ε ≤ dist c z) :
    IsWeaklySeparatedList ε (acc ++ [z]) := by
  intro i j hij
  have hi : i.val < acc.length + 1 := by simpa using i.isLt
  have hj : j.val < acc.length + 1 := by simpa using j.isLt
  by_cases hi_end : i.val = acc.length
  · have hj_lt : j.val < acc.length := by
      have : j.val ≠ acc.length := fun h ↦ hij (Fin.ext (hi_end.trans h.symm))
      omega
    have hget_i : (acc ++ [z])[i] = z := by simp [hi_end]
    have hget_j : (acc ++ [z])[j] = acc[j.val] := by simp [List.getElem_append_left hj_lt]
    rw [hget_i, hget_j, dist_comm]
    exact hz (acc[j.val]) (List.getElem_mem hj_lt)
  · have hi_lt : i.val < acc.length := by omega
    by_cases hj_end : j.val = acc.length
    · have hget_i : (acc ++ [z])[i] = acc[i.val] := by simp [List.getElem_append_left hi_lt]
      have hget_j : (acc ++ [z])[j] = z := by simp [hj_end]
      rw [hget_i, hget_j]
      exact hz (acc[i.val]) (List.getElem_mem hi_lt)
    · have hj_lt : j.val < acc.length := by omega
      have hget_i : (acc ++ [z])[i] = acc[i.val] := by simp [List.getElem_append_left hi_lt]
      have hget_j : (acc ++ [z])[j] = acc[j.val] := by simp [List.getElem_append_left hj_lt]
      rw [hget_i, hget_j]
      refine hacc ⟨i.val, hi_lt⟩ ⟨j.val, hj_lt⟩ (fun h ↦ hij (Fin.ext ?_))
      exact congrArg (Fin.val : Fin acc.length → ℕ) h

private lemma foldl_leaderClusterStrictStep_separated (ε : ℝ) (acc xs : List X)
    (hacc : IsWeaklySeparatedList ε acc) :
    IsWeaklySeparatedList ε (xs.foldl (leaderClusterStrictStep ε) acc) := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons z zs ih =>
    simp only [List.foldl_cons]
    by_cases h : ∃ c ∈ acc, dist z c < ε
    · have hstep : leaderClusterStrictStep ε acc z = acc := by
        classical
        simp only [leaderClusterStrictStep_def, h, ↓reduceIte]
      rw [hstep]
      exact ih acc hacc
    · have hstep : leaderClusterStrictStep ε acc z = acc ++ [z] := by
        classical
        simp only [leaderClusterStrictStep_def, h, ↓reduceIte]
      rw [hstep]
      push Not at h
      refine ih (acc ++ [z]) (isWeaklySeparatedList_append_singleton hacc ?_)
      intro c hc
      rw [dist_comm]
      exact h c hc

/-- Closed packing property of strict-threshold leader clustering: distinct prototypes in
`leaderClusterStrict ε xs` have distance `≥ ε`. -/
theorem leaderClusterStrict_packing {ε : ℝ} {xs : List X} {c c' : X}
    (hc : c ∈ leaderClusterStrict ε xs) (hc' : c' ∈ leaderClusterStrict ε xs) (hne : c ≠ c') :
    ε ≤ dist c c' := by
  have hsep : IsWeaklySeparatedList ε (leaderClusterStrict ε xs) :=
    foldl_leaderClusterStrictStep_separated ε [] xs (by intro i; exact Fin.elim0 i)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc'
  have hij : (⟨i, hi⟩ : Fin (leaderClusterStrict ε xs).length) ≠ ⟨j, hj⟩ := by
    intro h
    apply hne
    cases h
    rfl
  exact hsep ⟨i, hi⟩ ⟨j, hj⟩ hij

/-- Expanded squared-norm identity `‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * ⟪a, b⟫` in a real
inner product space, used in fast distance-matrix implementations. -/
theorem norm_sub_sq_eq_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) :
    ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * inner ℝ a b := by
  rw [norm_sub_sq_real]
  ring

/-- Visitation-order sensitivity of leader clustering: permuting the input sequence `[0, 1, 2]`
to `[1, 0, 2]` with threshold `ε = 1` changes the discovered prototype set from `[0, 2]` (2
prototypes) to `[1]` (1 prototype). -/
theorem leaderCluster_order_sensitive :
    leaderCluster (1 : ℝ) ([0, 1, 2] : List ℝ) = [0, 2] ∧
      leaderCluster (1 : ℝ) ([1, 0, 2] : List ℝ) = [1] := by
  constructor
  · simp only [leaderCluster_def, List.foldl_cons, List.foldl_nil]
    have h0 : leaderClusterStep (1 : ℝ) [] (0 : ℝ) = [0] := by
      classical
      simp [leaderClusterStep_def]
    have h1 : leaderClusterStep (1 : ℝ) [0] (1 : ℝ) = [0] := by
      classical
      have hex : ∃ c ∈ ([0] : List ℝ), dist (1 : ℝ) c ≤ 1 :=
        ⟨0, by simp, by rw [Real.dist_eq]; norm_num⟩
      simp only [leaderClusterStep_def, hex, ↓reduceIte]
    have h2 : leaderClusterStep (1 : ℝ) [0] (2 : ℝ) = [0, 2] := by
      classical
      have hnex : ¬∃ c ∈ ([0] : List ℝ), dist (2 : ℝ) c ≤ 1 := by
        simp only [List.mem_singleton, exists_eq_left, Real.dist_eq]
        norm_num
      simp only [leaderClusterStep_def, hnex, ↓reduceIte, List.singleton_append]
    rw [h0, h1, h2]
  · simp only [leaderCluster_def, List.foldl_cons, List.foldl_nil]
    have h1 : leaderClusterStep (1 : ℝ) [] (1 : ℝ) = [1] := by
      classical
      simp [leaderClusterStep_def]
    have h0 : leaderClusterStep (1 : ℝ) [1] (0 : ℝ) = [1] := by
      classical
      have hex : ∃ c ∈ ([1] : List ℝ), dist (0 : ℝ) c ≤ 1 :=
        ⟨1, by simp, by rw [Real.dist_eq]; norm_num⟩
      simp only [leaderClusterStep_def, hex, ↓reduceIte]
    have h2 : leaderClusterStep (1 : ℝ) [1] (2 : ℝ) = [1] := by
      classical
      have hex : ∃ c ∈ ([1] : List ℝ), dist (2 : ℝ) c ≤ 1 :=
        ⟨1, by simp, by rw [Real.dist_eq]; norm_num⟩
      simp only [leaderClusterStep_def, hex, ↓reduceIte]
    rw [h1, h0, h2]

/-- One Lloyd-style refinement pass over prototype list `C` and point sequence `xs` under a
nearest-prototype assignment `assign : E → E`: each prototype `c ∈ C` is re-centered to the
mean of the points in `xs` assigned to `c` (remaining `c` if its assigned cluster in `xs` is
empty). -/
noncomputable def lloydRecenter {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (C xs : List E) (assign : E → E) : List E := by
  classical
  exact C.map fun c ↦
    let pts := xs.filter (fun x ↦ decide (assign x = c))
    if pts.isEmpty then c else (pts.length : ℝ)⁻¹ • pts.sum

lemma lloydRecenter_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (C xs : List E) (assign : E → E) :
    lloydRecenter C xs assign =
      by classical
         exact C.map fun c ↦
           let pts := xs.filter (fun x ↦ decide (assign x = c))
           if pts.isEmpty then c else (pts.length : ℝ)⁻¹ • pts.sum := by
  rfl

/-- Lloyd-style re-centering of leader prototypes to cluster means can violate the `ε`-packing
property: on `xs = [0, 3 / 2, 7 / 10, 4 / 5]` with `ε = 1`, `leaderCluster ε xs = [0, 3 / 2]`
satisfies `ε`-packing (`1 < dist 0 (3 / 2)`), yet for every nearest-prototype assignment `assign` on
`xs`, `lloydRecenter (leaderCluster ε xs) xs assign` yields `[7 / 20, 23 / 20]`, whose distinct
prototypes satisfy `dist (7 / 20) (23 / 20) = 4 / 5 ≤ 1 = ε`. -/
theorem lloyd_recentering_violates_packing :
    let ε : ℝ := 1
    let xs : List ℝ := [0, 3 / 2, 7 / 10, 4 / 5]
    let C := leaderCluster ε xs
    C = [0, 3 / 2] ∧
      (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ε < dist c c') ∧
      (∃ assign : ℝ → ℝ, ∀ x ∈ xs, IsNearestPrototype C x (assign x)) ∧
      (∀ assign : ℝ → ℝ, (∀ x ∈ xs, IsNearestPrototype C x (assign x)) →
        lloydRecenter C xs assign = [7 / 20, 23 / 20] ∧
          ∃ m₁ ∈ lloydRecenter C xs assign, ∃ m₂ ∈ lloydRecenter C xs assign,
            m₁ ≠ m₂ ∧ dist m₁ m₂ ≤ ε) := by
  dsimp only
  have hC : leaderCluster (1 : ℝ) ([0, 3 / 2, 7 / 10, 4 / 5] : List ℝ) = [0, 3 / 2] := by
    simp only [leaderCluster_def, List.foldl_cons, List.foldl_nil]
    have h0 : leaderClusterStep (1 : ℝ) [] (0 : ℝ) = [0] := by
      classical
      simp [leaderClusterStep_def]
    have h32 : leaderClusterStep (1 : ℝ) [0] (3 / 2 : ℝ) = [0, 3 / 2] := by
      classical
      have hnex : ¬∃ c ∈ ([0] : List ℝ), dist (3 / 2 : ℝ) c ≤ 1 := by
        simp only [List.mem_singleton, exists_eq_left, Real.dist_eq]
        norm_num
      simp only [leaderClusterStep_def, hnex, ↓reduceIte, List.singleton_append]
    have h710 : leaderClusterStep (1 : ℝ) [0, 3 / 2] (7 / 10 : ℝ) = [0, 3 / 2] := by
      classical
      have hex : ∃ c ∈ ([0, 3 / 2] : List ℝ), dist (7 / 10 : ℝ) c ≤ 1 :=
        ⟨0, by simp, by rw [Real.dist_eq]; norm_num⟩
      simp only [leaderClusterStep_def, hex, ↓reduceIte]
    have h45 : leaderClusterStep (1 : ℝ) [0, 3 / 2] (4 / 5 : ℝ) = [0, 3 / 2] := by
      classical
      have hex : ∃ c ∈ ([0, 3 / 2] : List ℝ), dist (4 / 5 : ℝ) c ≤ 1 :=
        ⟨0, by simp, by rw [Real.dist_eq]; norm_num⟩
      simp only [leaderClusterStep_def, hex, ↓reduceIte]
    rw [h0, h32, h710, h45]
  refine ⟨hC, fun _ hc _ hc' hne ↦ leaderCluster_packing hc hc' hne, ?_, ?_⟩
  · refine ⟨fun x ↦ if dist x (0 : ℝ) ≤ dist x (3 / 2) then 0 else 3 / 2, fun x _ ↦ ?_⟩
    rw [hC]
    dsimp only
    split_ifs with hx
    · refine ⟨by simp, fun c' hc' ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl
      · exact le_rfl
      · exact hx
    · refine ⟨by simp, fun c' hc' ↦ ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with rfl | rfl
      · exact le_of_not_ge hx
      · exact le_rfl
  · intro assign hassign
    rw [hC] at hassign ⊢
    have hnear_eq : ∀ {x a b : ℝ}, IsNearestPrototype [0, 3 / 2] x (assign x) →
        a ∈ ([0, 3 / 2] : List ℝ) → b ∈ ([0, 3 / 2] : List ℝ) →
        (∀ y ∈ ([0, 3 / 2] : List ℝ), y = a ∨ y = b) →
        dist x a < dist x b → assign x = a := by
      intro x a b ⟨hmem, hmin⟩ _ hb huniv hlt
      rcases huniv (assign x) hmem with ha' | hb'
      · exact ha'
      · exfalso
        have hle := hmin a (by assumption)
        rw [hb'] at hle
        linarith
    have huniv : ∀ y ∈ ([0, 3 / 2] : List ℝ), y = (0 : ℝ) ∨ y = 3 / 2 := by
      intro y hy
      simpa using hy
    have huniv' : ∀ y ∈ ([0, 3 / 2] : List ℝ), y = (3 / 2 : ℝ) ∨ y = 0 := by
      intro y hy
      simpa [or_comm] using hy
    have ha0 : assign 0 = 0 :=
      hnear_eq (hassign 0 (by simp)) (by simp) (by simp) huniv
        (by rw [Real.dist_eq, Real.dist_eq]; norm_num)
    have ha32 : assign (3 / 2) = 3 / 2 :=
      hnear_eq (hassign (3 / 2) (by simp)) (by simp) (by simp) huniv'
        (by rw [Real.dist_eq, Real.dist_eq]; norm_num)
    have ha710 : assign (7 / 10) = 0 :=
      hnear_eq (hassign (7 / 10) (by simp)) (by simp) (by simp) huniv
        (by rw [Real.dist_eq, Real.dist_eq]; norm_num)
    have ha45 : assign (4 / 5) = 3 / 2 :=
      hnear_eq (hassign (4 / 5) (by simp)) (by simp) (by simp) huniv'
        (by rw [Real.dist_eq, Real.dist_eq]; norm_num)
    have hrecenter :
        lloydRecenter [0, 3 / 2] [0, 3 / 2, 7 / 10, 4 / 5] assign = [7 / 20, 23 / 20] := by
      classical
      have hne1 : (3 / 2 : ℝ) ≠ 0 := by norm_num
      have hne2 : (0 : ℝ) ≠ 3 / 2 := by norm_num
      simp only [lloydRecenter_def, List.map_cons, List.map_nil, List.filter_cons,
        List.filter_nil, ha0, ha32, ha710, ha45, decide_true, decide_false,
        hne1, hne2, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, List.length_nil, List.sum_cons, List.sum_nil, smul_eq_mul]
      norm_num
    refine ⟨hrecenter, 7 / 20, ?_, 23 / 20, ?_, by norm_num, ?_⟩
    · rw [hrecenter]; simp
    · rw [hrecenter]; simp
    · rw [Real.dist_eq]; norm_num

end CrossValidationVariants

end Papers.arxiv_2607_23609
