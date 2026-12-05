module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malors Espinosa, Zander Karaganis,
   "Impacted Buildings for GL(2)", arXiv:2601.08365v1, https://arxiv.org/abs/2601.08365. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2601_08365.ImpactedBuildingDefs

import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Walk and Geodesic Generating Functions, Rationality, and the Way-Out Recurrence

This module formalizes the generating-function theory from Section 2 of Malors Espinosa and Zander
Karaganis, *Impacted Buildings for $\mathrm{GL}(2)$* (`arXiv:2601.08365v1`), on an
`ImpactedBuilding G` under standard Lean axioms:

1. **Walk-parity characterization and coefficients**
   (`ImpactedBuilding.exists_walk_length_eq_iff`,
   `ImpactedBuilding.finite_dist_le`, `ImpactedBuilding.layerWalkSet`,
   `ImpactedBuilding.basinWalkSet`, `ImpactedBuilding.layerGeoSet`,
   `ImpactedBuilding.basinGeoSet`, `ImpactedBuilding.layerWalkCoeff`,
   `ImpactedBuilding.basinWalkCoeff`, `ImpactedBuilding.layerGeoCoeff`,
   `ImpactedBuilding.basinGeoCoeff`).
2. **Formal power series generating functions** (`ImpactedBuilding.layerGenFun`,
   `ImpactedBuilding.basinGenFun`, `ImpactedBuilding.layerGeoGenFun`,
   `ImpactedBuilding.basinGeoGenFun`).
3. **Proposition 1 and Corollary 1** (`ImpactedBuilding.isUnit_one_sub_X`,
   `ImpactedBuilding.isUnit_one_sub_X_sq`, `ImpactedBuilding.one_sub_X_sq_mul_layerGenFun`,
   `ImpactedBuilding.layerGenFun_eq_div_one_sub_X_sq`,
   `ImpactedBuilding.one_sub_X_sq_mul_basinGenFun`,
   `ImpactedBuilding.basinGenFun_eq_div_one_sub_X_sq`, `ImpactedBuilding.finite_basinAt`,
   `ImpactedBuilding.finite_layer`, `ImpactedBuilding.exists_polynomial_layerGeoGenFun`,
   `ImpactedBuilding.exists_polynomial_basinGeoGenFun`, `ImpactedBuilding.exists_rat_layerGenFun`,
   `ImpactedBuilding.exists_rat_basinGenFun`).
4. **Theorem 1 (way-out recurrence)** (`ImpactedBuilding.WayOut.basinGeoGenFun_vertex_succ`,
   `ImpactedBuilding.WayOut.basinGenFun_vertex_succ`,
   `ImpactedBuilding.WayOut.basinGeoGenFun_vertex_eq_sum`,
   `ImpactedBuilding.WayOut.basinGenFun_vertex_eq_sum`).

## Source correspondence

Corresponds to Definition `\label{def: generating functions}`, Proposition `\label{prop:
geodesic non geodesic}`, Corollary
`\label{cor: rationality finite basin}`, and Theorem `\label{thm: recurrence relation genfun}` of
Section 2 of `arXiv:2601.08365v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_08365

open SimpleGraph

namespace ImpactedBuilding

/-! ### 1. Walk-parity characterization, walk/geodesic coefficients, and generating functions -/

section GeneratingFunctions

variable {V : Type*} {G : SimpleGraph V}

private lemma dist_mod_two_eq_walk_length_mod_two (B : ImpactedBuilding G) {u v : V}
    (w : G.Walk u v) : G.dist u v % 2 = w.length % 2 := by
  induction w with
  | nil => simp
  | @cons a b c hadj _ ih =>
    have hstep := B.isTree.dist_eq_dist_add_one_of_adj c hadj
    rw [G.dist_comm (u := c), G.dist_comm (u := c)] at hstep
    rw [Walk.length_cons]; omega

private lemma exists_walk_add_two_mul {u v : V} (hadj_ex : (G.neighborSet u).Nonempty)
    (p : G.Walk u v) (k : ℕ) : ∃ w : G.Walk u v, w.length = p.length + 2 * k := by
  obtain ⟨z, hadj⟩ := hadj_ex
  rw [mem_neighborSet] at hadj
  induction k with
  | zero => exact ⟨p, by simp⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨Walk.cons hadj (Walk.cons hadj.symm w), ?_⟩
    rw [Walk.length_cons, Walk.length_cons, hw]; omega

/-- **Walk-parity characterization in an impacted building**: a walk of length `d` from `v` to `x`
exists if and only if `G.dist v x ≤ d` and `G.dist v x` has the same parity as `d`. -/
theorem exists_walk_length_eq_iff (B : ImpactedBuilding G) {v x : V} {d : ℕ} :
    (∃ w : G.Walk v x, w.length = d) ↔ G.dist v x ≤ d ∧ G.dist v x % 2 = d % 2 := by
  refine ⟨fun ⟨w, hw⟩ ↦ hw ▸ ⟨dist_le w, B.dist_mod_two_eq_walk_length_mod_two w⟩,
    fun ⟨hle, hmod⟩ ↦ ?_⟩
  obtain ⟨p₀, hp₀⟩ := B.connected.exists_walk_length_eq_dist v x
  obtain ⟨w, hw⟩ := exists_walk_add_two_mul (B.neighborSet_nonempty v) p₀ ((d - G.dist v x) / 2)
  exact ⟨w, by rw [hp₀] at hw; omega⟩

/-- On a locally finite impacted building, every closed metric ball `{x : V | G.dist v x ≤ d}` is
finite. -/
theorem finite_dist_le (B : ImpactedBuilding G) [G.LocallyFinite] (v : V) (d : ℕ) :
    {x : V | G.dist v x ≤ d}.Finite := by
  induction d with
  | zero =>
    have heq : {x : V | G.dist v x ≤ 0} = {v} := by
      ext x; simp [B.connected.dist_eq_zero_iff, eq_comm]
    exact heq ▸ Set.finite_singleton v
  | succ d ih =>
    refine (ih.union (ih.biUnion fun y _ ↦ Set.toFinite (G.neighborSet y))).subset fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq] at hx
    rcases lt_or_eq_of_le hx with hlt | heq
    · exact .inl (Nat.lt_succ_iff.mp hlt)
    · obtain ⟨p, hp⟩ := B.connected.exists_walk_length_eq_dist x v
      rw [G.dist_comm] at hp
      have hp_len : p.length = d + 1 := hp.trans heq
      cases p with
      | nil => simp at hp_len
      | @cons _ y _ hadj q =>
        rw [Walk.length_cons] at hp_len
        have hy : G.dist v y ≤ d := by rw [G.dist_comm]; exact (dist_le q).trans (by omega)
        exact .inr (Set.mem_biUnion hy hadj.symm)

private lemma ncard_biUnion_finset {ι : Type*} (I : Finset ι) (t : ι → Set V)
    (hdisj : (I : Set ι).PairwiseDisjoint t) (hfin : ∀ i ∈ I, (t i).Finite) :
    (⋃ i ∈ I, t i).ncard = ∑ i ∈ I, (t i).ncard := by
  induction I using Finset.cons_induction with
  | empty => simp
  | cons a I ha ih =>
    rw [Finset.sum_cons]
    have hunion : (⋃ i ∈ Finset.cons a I ha, t i) = t a ∪ ⋃ i ∈ I, t i := by ext x; simp
    have hd : Disjoint (t a) (⋃ i ∈ I, t i) := Set.disjoint_iUnion₂_right.mpr fun i hi ↦
      hdisj (Finset.mem_cons_self a I) (Finset.mem_cons_of_mem hi) (fun h ↦ ha (h ▸ hi))
    have hfin_I := I.finite_toSet.biUnion fun i hi ↦ hfin i (Finset.mem_cons_of_mem hi)
    rw [hunion, Set.ncard_union_eq hd (hfin a (Finset.mem_cons_self a I)) hfin_I,
      ih (hdisj.subset fun _ hx ↦ Finset.mem_cons_of_mem hx)
        (fun i hi ↦ hfin i (Finset.mem_cons_of_mem hi))]

private lemma walkSubset_zero (B : ImpactedBuilding G) {s : Set V} {v : V} (hv : v ∈ s) :
    {x ∈ s | ∃ w : G.Walk v x, w.length = 0} = {v} := by
  ext x
  simp only [Set.mem_ofPred_eq, B.exists_walk_length_eq_iff, Nat.le_zero, Nat.zero_mod,
    B.connected.dist_eq_zero_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ h.2.1.symm, ?_⟩; rintro rfl; exact ⟨hv, rfl, by simp⟩

private lemma geoSubset_zero (B : ImpactedBuilding G) {s : Set V} {v : V} (hv : v ∈ s) :
    {x ∈ s | G.dist v x = 0} = {v} := by
  ext x
  simp only [Set.mem_ofPred_eq, B.connected.dist_eq_zero_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨h ▸ hv, h.symm⟩⟩

private lemma walkSubset_one (B : ImpactedBuilding G) (s : Set V) (v : V) :
    {x ∈ s | ∃ w : G.Walk v x, w.length = 1} = {x ∈ s | G.dist v x = 1} := by
  ext x
  simp only [Set.mem_ofPred_eq, B.exists_walk_length_eq_iff]
  exact and_congr_right fun _ ↦ by omega

private lemma walkSubset_add_two (B : ImpactedBuilding G) (s : Set V) (d : ℕ) (v : V) :
    {x ∈ s | ∃ w : G.Walk v x, w.length = d + 2} =
      {x ∈ s | ∃ w : G.Walk v x, w.length = d} ∪ {x ∈ s | G.dist v x = d + 2} := by
  ext x
  simp only [Set.mem_union, Set.mem_ofPred_eq, B.exists_walk_length_eq_iff]
  refine ⟨fun ⟨hx, hle, hmod⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases eq_or_lt_of_le hle with heq | _
    · exact .inr ⟨hx, heq⟩
    · exact .inl ⟨hx, by omega, by omega⟩
  · rcases h with ⟨hx, _, _⟩ | ⟨hx, heq⟩
    · exact ⟨hx, by omega, by omega⟩
    · exact ⟨hx, heq.le, by omega⟩

private lemma ncard_walkSubset_add_two (B : ImpactedBuilding G) [G.LocallyFinite] (s : Set V)
    (d : ℕ) (v : V) :
    ({x ∈ s | ∃ w : G.Walk v x, w.length = d + 2}).ncard =
      ({x ∈ s | ∃ w : G.Walk v x, w.length = d}).ncard +
        ({x ∈ s | G.dist v x = d + 2}).ncard := by
  have hdisj : Disjoint {x ∈ s | ∃ w : G.Walk v x, w.length = d}
      {x ∈ s | G.dist v x = d + 2} := Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
    have h₁ := (B.exists_walk_length_eq_iff.mp hx₁.2).1; have h₂ := hx₂.2; omega
  rw [B.walkSubset_add_two s d v]
  exact Set.ncard_union_eq hdisj
    ((B.finite_dist_le v d).subset fun _ hx ↦ (B.exists_walk_length_eq_iff.mp hx.2).1)
    ((B.finite_dist_le v (d + 2)).subset fun _ hx ↦ hx.2.le)

private lemma ncard_walkSubset_eq_sum (B : ImpactedBuilding G) [G.LocallyFinite] (s : Set V)
    (d : ℕ) (v : V) :
    ({x ∈ s | ∃ w : G.Walk v x, w.length = d}).ncard =
      ∑ k ∈ (Finset.range (d + 1)).filter (fun k ↦ k % 2 = d % 2),
        ({x ∈ s | G.dist v x = k}).ncard := by
  let I := (Finset.range (d + 1)).filter (fun k ↦ k % 2 = d % 2)
  have hset : {x ∈ s | ∃ w : G.Walk v x, w.length = d} = ⋃ k ∈ I, {x ∈ s | G.dist v x = k} := by
    ext x
    simp only [I, Set.mem_ofPred_eq, B.exists_walk_length_eq_iff, Set.mem_iUnion,
      Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨fun ⟨hx, hle, hmod⟩ ↦ ⟨G.dist v x, ⟨hle, hmod⟩, hx, rfl⟩,
      fun ⟨k, ⟨hle, hmod⟩, hx, hdist⟩ ↦ ⟨hx, hdist ▸ hle, hdist.symm ▸ hmod⟩⟩
  have hdisj : (I : Set ℕ).PairwiseDisjoint (fun k ↦ {x ∈ s | G.dist v x = k}) := by
    intro k₁ _ k₂ _ hk
    change Disjoint {x ∈ s | G.dist v x = k₁} {x ∈ s | G.dist v x = k₂}
    exact Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hk (hx₁.2.symm.trans hx₂.2)
  rw [hset]
  exact ncard_biUnion_finset I _ hdisj fun k _ ↦
    (B.finite_dist_le v k).subset fun _ hx ↦ hx.2.le

/-- Vertices in `B.layer (B.height v)` reachable from `v` by a walk of length `d`. -/
def layerWalkSet (B : ImpactedBuilding G) (d : ℕ) (v : V) : Set V :=
  {x ∈ B.layer (B.height v) | ∃ w : G.Walk v x, w.length = d}

/-- Vertices in `B.basinAt (B.height v)` reachable from `v` by a walk of length `d`. -/
def basinWalkSet (B : ImpactedBuilding G) (d : ℕ) (v : V) : Set V :=
  {x ∈ B.basinAt (B.height v) | ∃ w : G.Walk v x, w.length = d}

/-- Vertices in `B.layer (B.height v)` at exact geodesic distance `d` from `v`. -/
def layerGeoSet (B : ImpactedBuilding G) (d : ℕ) (v : V) : Set V :=
  {x ∈ B.layer (B.height v) | G.dist v x = d}

/-- Vertices in `B.basinAt (B.height v)` at exact geodesic distance `d` from `v`. -/
def basinGeoSet (B : ImpactedBuilding G) (d : ℕ) (v : V) : Set V :=
  {x ∈ B.basinAt (B.height v) | G.dist v x = d}

theorem layerWalkSet_def (B : ImpactedBuilding G) (d : ℕ) (v : V) :
    B.layerWalkSet d v = {x ∈ B.layer (B.height v) | ∃ w : G.Walk v x, w.length = d} := by rfl
theorem basinWalkSet_def (B : ImpactedBuilding G) (d : ℕ) (v : V) :
    B.basinWalkSet d v = {x ∈ B.basinAt (B.height v) | ∃ w : G.Walk v x, w.length = d} := by rfl
theorem layerGeoSet_def (B : ImpactedBuilding G) (d : ℕ) (v : V) :
    B.layerGeoSet d v = {x ∈ B.layer (B.height v) | G.dist v x = d} := by rfl
theorem basinGeoSet_def (B : ImpactedBuilding G) (d : ℕ) (v : V) :
    B.basinGeoSet d v = {x ∈ B.basinAt (B.height v) | G.dist v x = d} := by rfl

@[simp, grind =] theorem mem_layerWalkSet_iff (B : ImpactedBuilding G) {d : ℕ} {v x : V} :
    x ∈ B.layerWalkSet d v ↔ x ∈ B.layer (B.height v) ∧ ∃ w : G.Walk v x, w.length = d := by rfl
@[simp, grind =] theorem mem_basinWalkSet_iff (B : ImpactedBuilding G) {d : ℕ} {v x : V} :
    x ∈ B.basinWalkSet d v ↔
      x ∈ B.basinAt (B.height v) ∧ ∃ w : G.Walk v x, w.length = d := by rfl
@[simp, grind =] theorem mem_layerGeoSet_iff (B : ImpactedBuilding G) {d : ℕ} {v x : V} :
    x ∈ B.layerGeoSet d v ↔ x ∈ B.layer (B.height v) ∧ G.dist v x = d := by rfl
@[simp, grind =] theorem mem_basinGeoSet_iff (B : ImpactedBuilding G) {d : ℕ} {v x : V} :
    x ∈ B.basinGeoSet d v ↔ x ∈ B.basinAt (B.height v) ∧ G.dist v x = d := by rfl

/-- Walk-count coefficient $r(d, v)$. -/
noncomputable def layerWalkCoeff (B : ImpactedBuilding G) (d : ℕ) (v : V) : ℕ :=
  Nat.card (B.layerWalkSet d v)

/-- Walk-count coefficient $p(d, v)$. -/
noncomputable def basinWalkCoeff (B : ImpactedBuilding G) (d : ℕ) (v : V) : ℕ :=
  Nat.card (B.basinWalkSet d v)

/-- Geodesic-count coefficient $\widetilde{r}(d, v)$. -/
noncomputable def layerGeoCoeff (B : ImpactedBuilding G) (d : ℕ) (v : V) : ℕ :=
  Nat.card (B.layerGeoSet d v)

/-- Geodesic-count coefficient $\widetilde{p}(d, v)$. -/
noncomputable def basinGeoCoeff (B : ImpactedBuilding G) (d : ℕ) (v : V) : ℕ :=
  Nat.card (B.basinGeoSet d v)

theorem layerWalkCoeff_def (B : ImpactedBuilding G) (d : ℕ) (v : V) :
    B.layerWalkCoeff d v = Nat.card (B.layerWalkSet d v) := by rfl
theorem basinWalkCoeff_def (B : ImpactedBuilding G) (d : ℕ) (v : V) :
    B.basinWalkCoeff d v = Nat.card (B.basinWalkSet d v) := by rfl
theorem layerGeoCoeff_def (B : ImpactedBuilding G) (d : ℕ) (v : V) :
    B.layerGeoCoeff d v = Nat.card (B.layerGeoSet d v) := by rfl
theorem basinGeoCoeff_def (B : ImpactedBuilding G) (d : ℕ) (v : V) :
    B.basinGeoCoeff d v = Nat.card (B.basinGeoSet d v) := by rfl

@[simp, grind =] theorem layerGeoSet_zero (B : ImpactedBuilding G) (v : V) :
    B.layerGeoSet 0 v = {v} := by
  rw [layerGeoSet_def]; exact B.geoSubset_zero (B.mem_layer_height v)
@[simp, grind =] theorem basinGeoSet_zero (B : ImpactedBuilding G) (v : V) :
    B.basinGeoSet 0 v = {v} := by
  rw [basinGeoSet_def]; exact B.geoSubset_zero (B.mem_basinAt_height v)
@[simp, grind =] theorem layerWalkSet_zero (B : ImpactedBuilding G) (v : V) :
    B.layerWalkSet 0 v = {v} := by
  rw [layerWalkSet_def]; exact B.walkSubset_zero (B.mem_layer_height v)
@[simp, grind =] theorem basinWalkSet_zero (B : ImpactedBuilding G) (v : V) :
    B.basinWalkSet 0 v = {v} := by
  rw [basinWalkSet_def]; exact B.walkSubset_zero (B.mem_basinAt_height v)

@[simp, grind =] theorem layerGeoCoeff_zero (B : ImpactedBuilding G) (v : V) :
    B.layerGeoCoeff 0 v = 1 := by simp [layerGeoCoeff_def]
@[simp, grind =] theorem basinGeoCoeff_zero (B : ImpactedBuilding G) (v : V) :
    B.basinGeoCoeff 0 v = 1 := by simp [basinGeoCoeff_def]
@[simp, grind =] theorem layerWalkCoeff_zero (B : ImpactedBuilding G) (v : V) :
    B.layerWalkCoeff 0 v = 1 := by simp [layerWalkCoeff_def]
@[simp, grind =] theorem basinWalkCoeff_zero (B : ImpactedBuilding G) (v : V) :
    B.basinWalkCoeff 0 v = 1 := by simp [basinWalkCoeff_def]

theorem layerWalkSet_one (B : ImpactedBuilding G) (v : V) :
    B.layerWalkSet 1 v = B.layerGeoSet 1 v := by
  rw [layerWalkSet_def, layerGeoSet_def]; exact B.walkSubset_one (B.layer (B.height v)) v
theorem basinWalkSet_one (B : ImpactedBuilding G) (v : V) :
    B.basinWalkSet 1 v = B.basinGeoSet 1 v := by
  rw [basinWalkSet_def, basinGeoSet_def]; exact B.walkSubset_one (B.basinAt (B.height v)) v
theorem layerWalkCoeff_one (B : ImpactedBuilding G) (v : V) :
    B.layerWalkCoeff 1 v = B.layerGeoCoeff 1 v := by
  rw [layerWalkCoeff_def, layerGeoCoeff_def, B.layerWalkSet_one]
theorem basinWalkCoeff_one (B : ImpactedBuilding G) (v : V) :
    B.basinWalkCoeff 1 v = B.basinGeoCoeff 1 v := by
  rw [basinWalkCoeff_def, basinGeoCoeff_def, B.basinWalkSet_one]

theorem finite_layerWalkSet (B : ImpactedBuilding G) [G.LocallyFinite] (d : ℕ) (v : V) :
    (B.layerWalkSet d v).Finite :=
  (B.finite_dist_le v d).subset fun _ hx ↦
    (B.exists_walk_length_eq_iff.mp (B.mem_layerWalkSet_iff.mp hx).2).1
theorem finite_basinWalkSet (B : ImpactedBuilding G) [G.LocallyFinite] (d : ℕ) (v : V) :
    (B.basinWalkSet d v).Finite :=
  (B.finite_dist_le v d).subset fun _ hx ↦
    (B.exists_walk_length_eq_iff.mp (B.mem_basinWalkSet_iff.mp hx).2).1
theorem finite_layerGeoSet (B : ImpactedBuilding G) [G.LocallyFinite] (d : ℕ) (v : V) :
    (B.layerGeoSet d v).Finite :=
  (B.finite_dist_le v d).subset fun _ hx ↦ (B.mem_layerGeoSet_iff.mp hx).2.le
theorem finite_basinGeoSet (B : ImpactedBuilding G) [G.LocallyFinite] (d : ℕ) (v : V) :
    (B.basinGeoSet d v).Finite :=
  (B.finite_dist_le v d).subset fun _ hx ↦ (B.mem_basinGeoSet_iff.mp hx).2.le

/-- Two-step parity recurrence for the layer walk coefficients $r(d, v)$. -/
theorem layerWalkCoeff_add_two (B : ImpactedBuilding G) [G.LocallyFinite] (d : ℕ) (v : V) :
    B.layerWalkCoeff (d + 2) v = B.layerWalkCoeff d v + B.layerGeoCoeff (d + 2) v := by
  simpa only [layerWalkCoeff_def, layerGeoCoeff_def, layerWalkSet_def, layerGeoSet_def,
    Nat.card_coe_set_eq] using B.ncard_walkSubset_add_two (B.layer (B.height v)) d v

/-- Two-step parity recurrence for the basin walk coefficients $p(d, v)$. -/
theorem basinWalkCoeff_add_two (B : ImpactedBuilding G) [G.LocallyFinite] (d : ℕ) (v : V) :
    B.basinWalkCoeff (d + 2) v = B.basinWalkCoeff d v + B.basinGeoCoeff (d + 2) v := by
  simpa only [basinWalkCoeff_def, basinGeoCoeff_def, basinWalkSet_def, basinGeoSet_def,
    Nat.card_coe_set_eq] using B.ncard_walkSubset_add_two (B.basinAt (B.height v)) d v

/-- Parity-filtered sum expansion of $r(d, v)$ in terms of $\widetilde{r}(k, v)$. -/
theorem layerWalkCoeff_eq_sum (B : ImpactedBuilding G) [G.LocallyFinite] (d : ℕ) (v : V) :
    B.layerWalkCoeff d v =
      ∑ k ∈ (Finset.range (d + 1)).filter (fun k ↦ k % 2 = d % 2), B.layerGeoCoeff k v := by
  simpa only [layerWalkCoeff_def, layerGeoCoeff_def, layerWalkSet_def, layerGeoSet_def,
    Nat.card_coe_set_eq] using B.ncard_walkSubset_eq_sum (B.layer (B.height v)) d v

/-- Parity-filtered sum expansion of $p(d, v)$ in terms of $\widetilde{p}(k, v)$. -/
theorem basinWalkCoeff_eq_sum (B : ImpactedBuilding G) [G.LocallyFinite] (d : ℕ) (v : V) :
    B.basinWalkCoeff d v =
      ∑ k ∈ (Finset.range (d + 1)).filter (fun k ↦ k % 2 = d % 2), B.basinGeoCoeff k v := by
  simpa only [basinWalkCoeff_def, basinGeoCoeff_def, basinWalkSet_def, basinGeoSet_def,
    Nat.card_coe_set_eq] using B.ncard_walkSubset_eq_sum (B.basinAt (B.height v)) d v

/-- Layer walk generating function $\zeta_v(X) \in \mathbb{Q}\llbracket X \rrbracket$. -/
noncomputable def layerGenFun (B : ImpactedBuilding G) (v : V) : PowerSeries ℚ :=
  PowerSeries.mk fun d ↦ (B.layerWalkCoeff d v : ℚ)

/-- Basin walk generating function
$\zeta_v^{\mathscr{P}}(X) \in \mathbb{Q}\llbracket X \rrbracket$. -/
noncomputable def basinGenFun (B : ImpactedBuilding G) (v : V) : PowerSeries ℚ :=
  PowerSeries.mk fun d ↦ (B.basinWalkCoeff d v : ℚ)

/-- Layer geodesic generating function $\widetilde{\zeta}_v(X)$. -/
noncomputable def layerGeoGenFun (B : ImpactedBuilding G) (v : V) : PowerSeries ℚ :=
  PowerSeries.mk fun d ↦ (B.layerGeoCoeff d v : ℚ)

/-- Basin geodesic generating function $\widetilde{\zeta}_v^{\mathscr{P}}(X)$. -/
noncomputable def basinGeoGenFun (B : ImpactedBuilding G) (v : V) : PowerSeries ℚ :=
  PowerSeries.mk fun d ↦ (B.basinGeoCoeff d v : ℚ)

theorem layerGenFun_def (B : ImpactedBuilding G) (v : V) :
    B.layerGenFun v = PowerSeries.mk fun d ↦ (B.layerWalkCoeff d v : ℚ) := by rfl
theorem basinGenFun_def (B : ImpactedBuilding G) (v : V) :
    B.basinGenFun v = PowerSeries.mk fun d ↦ (B.basinWalkCoeff d v : ℚ) := by rfl
theorem layerGeoGenFun_def (B : ImpactedBuilding G) (v : V) :
    B.layerGeoGenFun v = PowerSeries.mk fun d ↦ (B.layerGeoCoeff d v : ℚ) := by rfl
theorem basinGeoGenFun_def (B : ImpactedBuilding G) (v : V) :
    B.basinGeoGenFun v = PowerSeries.mk fun d ↦ (B.basinGeoCoeff d v : ℚ) := by rfl

@[simp, grind =] theorem coeff_layerGenFun (B : ImpactedBuilding G) (d : ℕ) (v : V) :
    PowerSeries.coeff d (B.layerGenFun v) = (B.layerWalkCoeff d v : ℚ) := by
  rw [layerGenFun_def, PowerSeries.coeff_mk]
@[simp, grind =] theorem coeff_basinGenFun (B : ImpactedBuilding G) (d : ℕ) (v : V) :
    PowerSeries.coeff d (B.basinGenFun v) = (B.basinWalkCoeff d v : ℚ) := by
  rw [basinGenFun_def, PowerSeries.coeff_mk]
@[simp, grind =] theorem coeff_layerGeoGenFun (B : ImpactedBuilding G) (d : ℕ) (v : V) :
    PowerSeries.coeff d (B.layerGeoGenFun v) = (B.layerGeoCoeff d v : ℚ) := by
  rw [layerGeoGenFun_def, PowerSeries.coeff_mk]
@[simp, grind =] theorem coeff_basinGeoGenFun (B : ImpactedBuilding G) (d : ℕ) (v : V) :
    PowerSeries.coeff d (B.basinGeoGenFun v) = (B.basinGeoCoeff d v : ℚ) := by
  rw [basinGeoGenFun_def, PowerSeries.coeff_mk]

@[simp, grind =] theorem constantCoeff_layerGenFun (B : ImpactedBuilding G) (v : V) :
    PowerSeries.constantCoeff (B.layerGenFun v) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp
@[simp, grind =] theorem constantCoeff_basinGenFun (B : ImpactedBuilding G) (v : V) :
    PowerSeries.constantCoeff (B.basinGenFun v) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp
@[simp, grind =] theorem constantCoeff_layerGeoGenFun (B : ImpactedBuilding G) (v : V) :
    PowerSeries.constantCoeff (B.layerGeoGenFun v) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp
@[simp, grind =] theorem constantCoeff_basinGeoGenFun (B : ImpactedBuilding G) (v : V) :
    PowerSeries.constantCoeff (B.basinGeoGenFun v) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp

theorem basinGenFun_eq_layerGenFun_of_mem (B : ImpactedBuilding G) {v : V} (hv : v ∈ B.basin) :
    B.basinGenFun v = B.layerGenFun v := by
  have h0 : B.height v = 0 := B.height_eq_zero_iff.mpr hv
  ext d; simp [layerWalkCoeff_def, basinWalkCoeff_def, layerWalkSet_def, basinWalkSet_def, h0]

theorem basinGeoGenFun_eq_layerGeoGenFun_of_mem (B : ImpactedBuilding G) {v : V}
    (hv : v ∈ B.basin) : B.basinGeoGenFun v = B.layerGeoGenFun v := by
  have h0 : B.height v = 0 := B.height_eq_zero_iff.mpr hv
  ext d; simp [layerGeoCoeff_def, basinGeoCoeff_def, layerGeoSet_def, basinGeoSet_def, h0]

end GeneratingFunctions

/-! ### 2. Proposition 1 (geodesic vs non-geodesic) and Corollary 1 (rationality) -/

section Rationality

/-- The formal power series $1 - X \in \mathbb{Q}\llbracket X \rrbracket$ is a unit. -/
theorem isUnit_one_sub_X : IsUnit (1 - (PowerSeries.X : PowerSeries ℚ)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]; simp

/-- The formal power series $1 - X^2 \in \mathbb{Q}\llbracket X \rrbracket$ is a unit. -/
theorem isUnit_one_sub_X_sq : IsUnit (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]; simp

variable {V : Type*} {G : SimpleGraph V}

/-- **Proposition 1, multiplicative layer form**:
$(1 - X^2) \zeta_v(X) = \widetilde{\zeta}_v(X)$. -/
theorem one_sub_X_sq_mul_layerGenFun (B : ImpactedBuilding G) [G.LocallyFinite] (v : V) :
    (1 - PowerSeries.X ^ 2) * B.layerGenFun v = B.layerGeoGenFun v := by
  ext d; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
  rcases d with _ | _ | d
  · simp
  · simp [B.layerWalkCoeff_one v]
  · simp [B.layerWalkCoeff_add_two d v]

/-- **Proposition 1, unit-division layer form**:
$\zeta_v(X) = \widetilde{\zeta}_v(X) / (1 - X^2)$. -/
theorem layerGenFun_eq_div_one_sub_X_sq (B : ImpactedBuilding G) [G.LocallyFinite] (v : V) :
    B.layerGenFun v = B.layerGeoGenFun v * ↑(isUnit_one_sub_X_sq.unit⁻¹) := by
  rw [← B.one_sub_X_sq_mul_layerGenFun v, mul_comm (1 - _), mul_assoc, IsUnit.mul_val_inv,
    mul_one]

/-- **Proposition 1, multiplicative basin form**:
$(1 - X^2) \zeta_v^{\mathscr{P}}(X) = \widetilde{\zeta}_v^{\mathscr{P}}(X)$. -/
theorem one_sub_X_sq_mul_basinGenFun (B : ImpactedBuilding G) [G.LocallyFinite] (v : V) :
    (1 - PowerSeries.X ^ 2) * B.basinGenFun v = B.basinGeoGenFun v := by
  ext d; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
  rcases d with _ | _ | d
  · simp
  · simp [B.basinWalkCoeff_one v]
  · simp [B.basinWalkCoeff_add_two d v]

/-- **Proposition 1, unit-division basin form**:
$\zeta_v^{\mathscr{P}}(X) = \widetilde{\zeta}_v^{\mathscr{P}}(X) / (1 - X^2)$. -/
theorem basinGenFun_eq_div_one_sub_X_sq (B : ImpactedBuilding G) [G.LocallyFinite] (v : V) :
    B.basinGenFun v = B.basinGeoGenFun v * ↑(isUnit_one_sub_X_sq.unit⁻¹) := by
  rw [← B.one_sub_X_sq_mul_basinGenFun v, mul_comm (1 - _), mul_assoc, IsUnit.mul_val_inv,
    mul_one]

/-- On a locally finite impacted building with finite basin, every stage `B.basinAt n` is
finite. -/
theorem finite_basinAt (B : ImpactedBuilding G) [G.LocallyFinite] (hfin : B.basin.Finite)
    (n : ℕ) : (B.basinAt n).Finite := by
  refine (hfin.biUnion fun u _ ↦ B.finite_dist_le u n).subset fun v hv ↦ ?_
  obtain ⟨u, hu, hdu⟩ := B.mem_basinAt_iff_exists_dist_le.mp hv
  rw [G.dist_comm] at hdu; exact Set.mem_biUnion hu hdu

/-- On a locally finite impacted building with finite basin, every layer `B.layer n` is finite. -/
theorem finite_layer (B : ImpactedBuilding G) [G.LocallyFinite] (hfin : B.basin.Finite) (n : ℕ) :
    (B.layer n).Finite := (B.finite_basinAt hfin n).subset (B.layer_subset_basinAt n)

private lemma exists_poly_of_finite_subset (G : SimpleGraph V) (s : Set V) (hs : s.Finite)
    (v : V) : ∃ P : Polynomial ℚ,
      (P : PowerSeries ℚ) = PowerSeries.mk fun d ↦ (Nat.card {x ∈ s | G.dist v x = d} : ℚ) := by
  classical
  refine ⟨∑ x ∈ hs.toFinset, (Polynomial.X : Polynomial ℚ) ^ G.dist v x, ?_⟩
  ext d; rw [Polynomial.coeff_coe, Polynomial.finsetSum_coeff, PowerSeries.coeff_mk]
  simp only [Polynomial.coeff_X_pow]
  have hcard : ({x ∈ s | G.dist v x = d}).ncard =
      (hs.toFinset.filter (fun x ↦ d = G.dist v x)).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext x; simp [eq_comm]
  rw [Nat.card_coe_set_eq, hcard, Finset.sum_boole]

/-- **Corollary 1, layer geodesic polynomiality**: if
`B.basin` is finite and `G` is locally finite, `B.layerGeoGenFun v` is a polynomial. -/
theorem exists_polynomial_layerGeoGenFun (B : ImpactedBuilding G) [G.LocallyFinite]
    (hfin : B.basin.Finite) (v : V) :
    ∃ P : Polynomial ℚ, (P : PowerSeries ℚ) = B.layerGeoGenFun v := by
  simpa only [layerGeoGenFun_def, layerGeoCoeff_def, layerGeoSet_def] using
    exists_poly_of_finite_subset G (B.layer (B.height v)) (B.finite_layer hfin (B.height v)) v

/-- **Corollary 1, basin geodesic polynomiality**: if
`B.basin` is finite and `G` is locally finite, `B.basinGeoGenFun v` is a polynomial. -/
theorem exists_polynomial_basinGeoGenFun (B : ImpactedBuilding G) [G.LocallyFinite]
    (hfin : B.basin.Finite) (v : V) :
    ∃ P : Polynomial ℚ, (P : PowerSeries ℚ) = B.basinGeoGenFun v := by
  simpa only [basinGeoGenFun_def, basinGeoCoeff_def, basinGeoSet_def] using
    exists_poly_of_finite_subset G (B.basinAt (B.height v)) (B.finite_basinAt hfin (B.height v)) v

private lemma one_sub_X_sq_poly_ne_zero : (1 - Polynomial.X ^ 2 : Polynomial ℚ) ≠ 0 := by
  intro h
  have h0 := congr_arg (fun p : Polynomial ℚ ↦ PowerSeries.constantCoeff (p : PowerSeries ℚ)) h
  simp at h0
private lemma coe_one_sub_X_sq_poly :
    ((1 - Polynomial.X ^ 2 : Polynomial ℚ) : PowerSeries ℚ) = 1 - PowerSeries.X ^ 2 := by simp

/-- **Corollary 1, layer rationality**: if `B.basin` is
finite and `G` is locally finite, `B.layerGenFun v` is rational with denominator $1 - X^2$. -/
theorem exists_rat_layerGenFun (B : ImpactedBuilding G) [G.LocallyFinite] (hfin : B.basin.Finite)
    (v : V) : ∃ P Q : Polynomial ℚ, Q ≠ 0 ∧
      (Q : PowerSeries ℚ) * B.layerGenFun v = (P : PowerSeries ℚ) :=
  let ⟨P, hP⟩ := B.exists_polynomial_layerGeoGenFun hfin v
  ⟨P, 1 - Polynomial.X ^ 2, one_sub_X_sq_poly_ne_zero, by
    rw [coe_one_sub_X_sq_poly, B.one_sub_X_sq_mul_layerGenFun v, hP]⟩

/-- **Corollary 1, basin rationality**: if `B.basin` is
finite and `G` is locally finite, `B.basinGenFun v` is rational with denominator $1 - X^2$. -/
theorem exists_rat_basinGenFun (B : ImpactedBuilding G) [G.LocallyFinite] (hfin : B.basin.Finite)
    (v : V) : ∃ P Q : Polynomial ℚ, Q ≠ 0 ∧
      (Q : PowerSeries ℚ) * B.basinGenFun v = (P : PowerSeries ℚ) :=
  let ⟨P, hP⟩ := B.exists_polynomial_basinGeoGenFun hfin v
  ⟨P, 1 - Polynomial.X ^ 2, one_sub_X_sq_poly_ne_zero, by
    rw [coe_one_sub_X_sq_poly, B.one_sub_X_sq_mul_basinGenFun v, hP]⟩

end Rationality

/-! ### 3. Theorem 1 (way-out recurrence relation) -/

namespace WayOut

variable {V : Type*} {G : SimpleGraph V} {B : ImpactedBuilding G}

theorem basinGeoCoeff_vertex_zero (W : B.WayOut) (n : ℕ) :
    B.basinGeoCoeff 0 (W.vertex (n + 1)) = B.layerGeoCoeff 0 (W.vertex (n + 1)) := by simp

theorem basinGeoCoeff_vertex_succ [G.LocallyFinite] (W : B.WayOut) (n d : ℕ) :
    B.basinGeoCoeff (d + 1) (W.vertex (n + 1)) =
      B.layerGeoCoeff (d + 1) (W.vertex (n + 1)) + B.basinGeoCoeff d (W.vertex n) := by
  let S₂ : Set V := {x ∈ B.basinAt n | G.dist (W.vertex (n + 1)) x = d + 1}
  have hunion : B.basinGeoSet (d + 1) (W.vertex (n + 1)) =
      B.layerGeoSet (d + 1) (W.vertex (n + 1)) ∪ S₂ := by
    ext x
    simp only [S₂, mem_basinGeoSet_iff, mem_layerGeoSet_iff, W.height_vertex, Set.mem_union,
      Set.mem_ofPred_eq, ← B.layer_succ_union_basinAt n]; tauto
  have hdisj : Disjoint (B.layerGeoSet (d + 1) (W.vertex (n + 1))) S₂ := by
    refine Disjoint.mono (fun _ hx ↦ ?_) (fun _ hx ↦ hx.1) (B.disjoint_layer_succ_basinAt n)
    simpa using hx.1
  have hS₂ : S₂ = B.basinGeoSet d (W.vertex n) := by
    ext x
    simp only [S₂, mem_basinGeoSet_iff, W.height_vertex, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hx, hd⟩ ↦ ⟨hx, ?_⟩,
      fun ⟨hx, hd⟩ ↦ ⟨hx, by rw [W.dist_vertex_succ_eq_add_one hx, hd]⟩⟩
    rw [W.dist_vertex_succ_eq_add_one hx] at hd; omega
  rw [hS₂] at hunion hdisj
  simp only [basinGeoCoeff_def, layerGeoCoeff_def, Nat.card_coe_set_eq, hunion]
  exact Set.ncard_union_eq hdisj (B.finite_layerGeoSet (d + 1) (W.vertex (n + 1)))
    (B.finite_basinGeoSet d (W.vertex n))

/-- **Theorem 1, geodesic form**:
$\widetilde{\zeta}_{\mathcal{O}_{n+1}}^{\mathscr{P}}(X) =
\widetilde{\zeta}_{\mathcal{O}_{n+1}}(X) +
X \widetilde{\zeta}_{\mathcal{O}_n}^{\mathscr{P}}(X)$. -/
theorem basinGeoGenFun_vertex_succ [G.LocallyFinite] (W : B.WayOut) (n : ℕ) :
    B.basinGeoGenFun (W.vertex (n + 1)) =
      B.layerGeoGenFun (W.vertex (n + 1)) + PowerSeries.X * B.basinGeoGenFun (W.vertex n) := by
  ext (_ | d) <;> simp [W.basinGeoCoeff_vertex_succ n]

/-- **Theorem 1, walk generating-function form**:
$\zeta_{\mathcal{O}_{n+1}}^{\mathscr{P}}(X) =
\zeta_{\mathcal{O}_{n+1}}(X) + X \zeta_{\mathcal{O}_n}^{\mathscr{P}}(X)$. -/
theorem basinGenFun_vertex_succ [G.LocallyFinite] (W : B.WayOut) (n : ℕ) :
    B.basinGenFun (W.vertex (n + 1)) =
      B.layerGenFun (W.vertex (n + 1)) + PowerSeries.X * B.basinGenFun (W.vertex n) := by
  apply isUnit_one_sub_X_sq.mul_right_inj.mp
  have hcomm : (1 - PowerSeries.X ^ 2) * (PowerSeries.X * B.basinGenFun (W.vertex n)) =
      PowerSeries.X * ((1 - PowerSeries.X ^ 2) * B.basinGenFun (W.vertex n)) := by ring
  rw [B.one_sub_X_sq_mul_basinGenFun, mul_add, B.one_sub_X_sq_mul_layerGenFun, hcomm,
    B.one_sub_X_sq_mul_basinGenFun, W.basinGeoGenFun_vertex_succ]

private lemma genFun_seq_eq_sum {f g : ℕ → PowerSeries ℚ} (h0 : f 0 = g 0)
    (hsucc : ∀ n, f (n + 1) = g (n + 1) + PowerSeries.X * f n) (n : ℕ) :
    f n = ∑ i ∈ Finset.range (n + 1), PowerSeries.X ^ i * g (n - i) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [hsucc n, ih, Finset.mul_sum,
      Finset.sum_range_succ' (fun i ↦ PowerSeries.X ^ i * g (n + 1 - i)) (n + 1)]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.add_sub_add_right]; rw [add_comm]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, ← pow_succ']

/-- Iterated sum expansion of $\widetilde{\zeta}_{\mathcal{O}_n}^{\mathscr{P}}(X)$ along a way
out. -/
theorem basinGeoGenFun_vertex_eq_sum [G.LocallyFinite] (W : B.WayOut) (n : ℕ) :
    B.basinGeoGenFun (W.vertex n) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.X ^ i * B.layerGeoGenFun (W.vertex (n - i)) :=
  genFun_seq_eq_sum (f := fun k ↦ B.basinGeoGenFun (W.vertex k))
    (g := fun k ↦ B.layerGeoGenFun (W.vertex k))
    (B.basinGeoGenFun_eq_layerGeoGenFun_of_mem W.vertex_zero_mem)
    W.basinGeoGenFun_vertex_succ n

/-- Iterated sum expansion of $\zeta_{\mathcal{O}_n}^{\mathscr{P}}(X)$ along a way out. -/
theorem basinGenFun_vertex_eq_sum [G.LocallyFinite] (W : B.WayOut) (n : ℕ) :
    B.basinGenFun (W.vertex n) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.X ^ i * B.layerGenFun (W.vertex (n - i)) :=
  genFun_seq_eq_sum (f := fun k ↦ B.basinGenFun (W.vertex k))
    (g := fun k ↦ B.layerGenFun (W.vertex k))
    (B.basinGenFun_eq_layerGenFun_of_mem W.vertex_zero_mem)
    W.basinGenFun_vertex_succ n

end WayOut

end ImpactedBuilding

end Papers.arxiv_2601_08365
