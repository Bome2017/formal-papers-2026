module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Binh-Minh Bui-Xuan, Nhat-Minh Nguyen,
   Mélissa Setbel, Sébastien Tixeuil, Yukiko Yamauchi, "The Price of Universal Temporal
   Reachability", arXiv:2603.15176, https://arxiv.org/abs/2603.15176. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15176.K2mProfile
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypercube Temporal Labelling, Social Cost, and Nash Refutations

This module formalizes Section 4's hypercube construction (`Lemma lemma:hypercubes`,
`main.tex:604-610` and `Lemma lemma:hypercubes_shortest`, `main.tex:631-641`) on top of the
upstream hypercube carrier `SimpleGraph.hypercubeGraph` from
`PaperLib.Combinatorics.SimpleGraph.HammingGraph`:

1. `hypercubeTemporal d`: the bit-position simple labelling of `Q_d` (`main.tex:612-616`).
2. `lemma_hypercubes` (`main.tex:604-610`): for every `d : ℕ`, `hypercubeTemporal d` is a simple
   labelling of `Q_d` whose temporal shortest distance equals static geodesic distance
   `(hypercubeGraph d).dist u v = hammingDist u v`, and between every pair `(u, v)` there is a
   unique temporal path (which is the direct edge when `u, v` are adjacent).
3. `hypercube_optSocialCost` and `hypercube_graphCost` (`main.tex:637-638`): exact social optimum
   for `d ≥ 2, α ≥ 2` and exact social cost `d * α * 2^(d - 1) + d * 2^(2 d - 1)` of
   `hypercubeTemporal d`.
4. **Refutations of `main.tex:640`**:
   - `not_isOutNash_hypercube_of_lt_bound` / `not_isOutNash_hypercube_at_dim`: for every `d ≥ 4`
     and `0 < α < d^2 - 2 d - 1` (in particular at `α = d`), NO positive-labelled geodesic profile
     on `Q_d` (under ANY ownership) is an out-Nash equilibrium.
   - `not_isInNash_hypercube_of_lt_bound` / `not_isInNash_hypercube_at_dim`: for every `d ≥ 4`
     and `0 < α < d^2 - 2 d - 1` (in particular at `α = d`), NO geodesic simple-labelled profile
     on `Q_d` (under ANY ownership) is an in-Nash equilibrium.
   - `not_isOutNash_paperHypercube_five` and `not_isInNash_paperHypercube_five`: for `d = 5`, NO
     `α > 0` and NO ownership realizing `hypercubeTemporal 5` is an out-Nash or in-Nash
     equilibrium.
-/

public section

namespace Papers.arxiv_2603_15176

open Finset SimpleGraph
open scoped BigOperators ENNReal

/-! ### Bit-Position Simple Labelling of the Hypercube `Q_d` (`Lemma lemma:hypercubes`) -/

section HypercubeLabelling

/-- Symmetric bit-position time label for edges of `Q_d`: for endpoints differing in a unique
coordinate `i : Fin d`, this evaluates to `i.1 + 1` (`main.tex:612-616`). -/
private def hypercubeLabelFn (d : ℕ) (x y : Fin d → Bool) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ x i ≠ y i), (i.1 + 1)

private lemma hypercubeLabelFn_symm (d : ℕ) (x y : Fin d → Bool) :
    hypercubeLabelFn d x y = hypercubeLabelFn d y x := by
  unfold hypercubeLabelFn
  congr 1
  ext i
  simp [ne_comm]

/-- The paper's bit-position simple labelling of the `d`-dimensional hypercube `Q_d`
(`main.tex:612-616`): two vertices differing in a unique bit `i : Fin d` communicate at time
`i.1 + 1`. -/
def hypercubeTemporal (d : ℕ) : TemporalGraph (Fin d → Bool) :=
  TemporalGraph.ofSimple (SimpleGraph.hypercubeGraph d)
    (Sym2.lift ⟨hypercubeLabelFn d, hypercubeLabelFn_symm d⟩)

/-- The underlying static graph of `hypercubeTemporal d` is `SimpleGraph.hypercubeGraph d`. -/
lemma graph_hypercubeTemporal (d : ℕ) :
    (hypercubeTemporal d).graph = SimpleGraph.hypercubeGraph d := by
  ext x y
  rw [(hypercubeTemporal d).adj_iff_labels_nonempty]
  constructor
  · rintro ⟨_, t, ht⟩
    exact ((TemporalGraph.mem_labels_ofSimple _ _).mp ht).1
  · intro h
    exact ⟨(SimpleGraph.hypercubeGraph d).ne_of_adj h, _,
      (TemporalGraph.mem_labels_ofSimple _ _).mpr ⟨h, rfl⟩⟩

/-- `hypercubeTemporal d` has a simple (single) labelling. -/
lemma isSimpleLabelling_hypercubeTemporal (d : ℕ) :
    (hypercubeTemporal d).IsSimpleLabelling :=
  TemporalGraph.isSimpleLabelling_ofSimple _ _

/-- Exact characterization of time labels in `hypercubeTemporal d`: `t` labels edge `s(x, y)` iff
`y` is obtained from `x` by flipping bit `i` with `t = i.1 + 1`. -/
lemma mem_labels_hypercubeTemporal {d : ℕ} {x y : Fin d → Bool} {t : ℕ} :
    t ∈ (hypercubeTemporal d).labels s(x, y) ↔
      ∃ i : Fin d, y = Function.update x i (!x i) ∧ t = i.1 + 1 := by
  unfold hypercubeTemporal
  rw [TemporalGraph.mem_labels_ofSimple]
  simp only [Sym2.lift_mk]
  constructor
  · rintro ⟨hadj, rfl⟩
    obtain ⟨i, rfl⟩ := SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mp hadj
    refine ⟨i, rfl, ?_⟩
    unfold hypercubeLabelFn
    have hfilt : Finset.univ.filter (fun j : Fin d ↦ x j ≠ Function.update x i (!x i) j) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    rw [hfilt, Finset.sum_singleton]
  · rintro ⟨i, rfl, rfl⟩
    refine ⟨SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mpr ⟨i, rfl⟩, ?_⟩
    unfold hypercubeLabelFn
    have hfilt : Finset.univ.filter (fun j : Fin d ↦ x j ≠ Function.update x i (!x i) j) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    rw [hfilt, Finset.sum_singleton]

/-- Every edge label in `hypercubeTemporal d` lies in `[1, d]`. -/
lemma label_bounds_hypercubeTemporal {d : ℕ} {x y : Fin d → Bool} {t : ℕ}
    (ht : t ∈ (hypercubeTemporal d).labels s(x, y)) : 1 ≤ t ∧ t ≤ d := by
  obtain ⟨i, _, rfl⟩ := mem_labels_hypercubeTemporal.mp ht
  exact ⟨Nat.succ_pos _, i.2⟩

/-- Helper: build the canonical step list flipping a strictly increasing list of bit indices from
starting vertex `u`. -/
private def flipSteps {d : ℕ} : (Fin d → Bool) → List (Fin d) → List ((Fin d → Bool) × ℕ)
  | _, [] => []
  | u, i :: is =>
      let u' := Function.update u i (!u i)
      (u', i.1 + 1) :: flipSteps u' is

private lemma flipSteps_length {d : ℕ} (u : Fin d → Bool) (is : List (Fin d)) :
    (flipSteps u is).length = is.length := by
  induction is generalizing u with
  | nil => rfl
  | cons i is ih => simp [flipSteps, ih]

private lemma flipSteps_times {d : ℕ} (u : Fin d → Bool) (is : List (Fin d)) :
    walkTimes (flipSteps u is) = is.map (fun i : Fin d ↦ i.1 + 1) := by
  induction is generalizing u with
  | nil => rfl
  | cons i is ih =>
    simp only [flipSteps, walkTimes_cons, List.map_cons]
    exact congrArg ((i.1 + 1) :: ·) (ih (Function.update u i (!u i)))

private lemma flipSteps_endVertex_apply {d : ℕ} (u : Fin d → Bool) (is : List (Fin d))
    (hnd : is.Nodup) (j : Fin d) :
    endVertex u (flipSteps u is) j = if j ∈ is then !u j else u j := by
  induction is generalizing u with
  | nil => simp [flipSteps]
  | cons i is ih =>
    rw [List.nodup_cons] at hnd
    simp only [flipSteps, endVertex_cons]
    rw [ih (Function.update u i (!u i)) hnd.2]
    by_cases hji : j = i
    · subst hji
      simp [hnd.1]
    · simp [hji]

private lemma flipSteps_valid {d : ℕ} (u : Fin d → Bool) (is : List (Fin d)) :
    ValidSteps (hypercubeTemporal d) u (flipSteps u is) := by
  induction is generalizing u with
  | nil => trivial
  | cons i is ih =>
    exact ⟨mem_labels_hypercubeTemporal.mpr ⟨i, rfl, rfl⟩, ih _⟩

private lemma flipSteps_not_mem_verts {d : ℕ} (u : Fin d → Bool) (is : List (Fin d))
    (hnd : is.Nodup) (j : Fin d) (hj : j ∉ is) :
    ∀ w ∈ walkVertices u (flipSteps u is), w j = u j := by
  induction is generalizing u with
  | nil => simp [flipSteps]
  | cons i is ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.mem_cons, not_or] at hj
    intro w hw
    simp only [flipSteps, walkVertices_cons, List.mem_cons] at hw
    rcases hw with rfl | hw
    · rfl
    · have hrec := ih (Function.update u i (!u i)) hnd.2 hj.2 w hw
      simpa [Function.update_of_ne hj.1] using hrec

private lemma flipSteps_nodup_verts {d : ℕ} (u : Fin d → Bool) (is : List (Fin d))
    (hnd : is.Nodup) :
    (walkVertices u (flipSteps u is)).Nodup := by
  induction is generalizing u with
  | nil => simp [flipSteps]
  | cons i is ih =>
    rw [List.nodup_cons] at hnd
    simp only [flipSteps, walkVertices_cons, List.nodup_cons]
    refine ⟨?_, ih (Function.update u i (!u i)) hnd.2⟩
    intro hmem
    have heq := flipSteps_not_mem_verts (Function.update u i (!u i)) is hnd.2 i hnd.1 u hmem
    simp at heq

/-- Helper: every valid strictly increasing step sequence in `hypercubeTemporal d` is `flipSteps u`
for a strictly increasing list of bit indices, which equals the sorted list of differing bits. -/
private lemma steps_eq_flipSteps {d : ℕ} :
    ∀ (steps : List ((Fin d → Bool) × ℕ)) (u : Fin d → Bool),
      ValidSteps (hypercubeTemporal d) u steps →
      (walkTimes steps).Pairwise (· < ·) →
      ∃ is : List (Fin d), is.Pairwise (· < ·) ∧ steps = flipSteps u is
  | [], _, _, _ => ⟨[], List.Pairwise.nil, rfl⟩
  | (w, t) :: rest, u, ⟨h1, hrest⟩, hst => by
    obtain ⟨i, rfl, rfl⟩ := mem_labels_hypercubeTemporal.mp h1
    simp only [walkTimes_cons, List.pairwise_cons] at hst
    obtain ⟨is, his_lt, hrest_eq⟩ :=
      steps_eq_flipSteps rest (Function.update u i (!u i)) hrest hst.2
    refine ⟨i :: is, List.pairwise_cons.mpr ⟨?_, his_lt⟩, by simp [flipSteps, hrest_eq]⟩
    intro j hj
    have hmem : j.1 + 1 ∈ walkTimes rest := by
      rw [hrest_eq, flipSteps_times]
      exact List.mem_map.mpr ⟨j, hj, rfl⟩
    have hlt := hst.1 (j.1 + 1) hmem
    exact Fin.mk_lt_mk.mpr (by omega)

/-- Helper: two strictly increasing lists in `Fin d` with the same membership set are equal. -/
private lemma eq_of_pairwise_lt_of_mem_iff {d : ℕ} :
    ∀ {l₁ l₂ : List (Fin d)},
      l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => absurd ((h b).mpr List.mem_cons_self) List.not_mem_nil
  | a :: _, [], _, _, h => absurd ((h a).mp List.mem_cons_self) List.not_mem_nil
  | a :: t₁, b :: t₂, h1, h2, hiff => by
    rw [List.pairwise_cons] at h1 h2
    have hab : a = b := by
      have ha2 : a ∈ b :: t₂ := (hiff a).mp List.mem_cons_self
      have hb1 : b ∈ a :: t₁ := (hiff b).mpr List.mem_cons_self
      rw [List.mem_cons] at ha2 hb1
      rcases ha2 with rfl | ha2
      · rfl
      · rcases hb1 with rfl | hb1
        · rfl
        · exact absurd (lt_trans (h2.1 a ha2) (h1.1 b hb1)) (lt_irrefl _)
    subst hab
    congr 1
    refine eq_of_pairwise_lt_of_mem_iff h1.2 h2.2 fun x ↦ ?_
    have hx := hiff x
    simp only [List.mem_cons] at hx
    constructor
    · intro h1x
      have hne : x ≠ a := ne_of_gt (h1.1 x h1x)
      exact (hx.mp (Or.inr h1x)).resolve_left hne
    · intro h2x
      have hne : x ≠ a := ne_of_gt (h2.1 x h2x)
      exact (hx.mpr (Or.inr h2x)).resolve_left hne

/-- The unique canonical temporal path from `u` to `v` in `hypercubeTemporal d`, flipping all bits
where `u` and `v` differ in strictly increasing bit order (`main.tex:618-630`). -/
def hypercubeCanonicalPath (d : ℕ) (u v : Fin d → Bool) :
    TemporalPath (hypercubeTemporal d) u v :=
  let diffSet : Finset (Fin d) := Finset.univ.filter (fun i : Fin d ↦ u i ≠ v i)
  let is : List (Fin d) := diffSet.sort (· ≤ ·)
  have hnd : is.Nodup := diffSet.sort_nodup (· ≤ ·)
  have hmem : ∀ i : Fin d, i ∈ is ↔ u i ≠ v i := fun i ↦ by
    simp [is, diffSet]
  { steps := flipSteps u is
    end_eq := by
      funext j
      rw [flipSteps_endVertex_apply u is hnd j]
      by_cases hj : u j = v j
      · have hnot : j ∉ is := by rw [hmem]; exact not_not.mpr hj
        simp [hnot, hj]
      · have hyes : j ∈ is := (hmem j).mpr hj
        simp only [hyes, ↓reduceIte]
        cases hu : u j <;> cases hv : v j <;> simp_all
    valid := flipSteps_valid u is
    strict_times := by
      rw [flipSteps_times]
      have hsorted : is.Pairwise (· ≤ ·) := diffSet.pairwise_sort (· ≤ ·)
      have hlt : is.Pairwise (· < ·) :=
        (hsorted.and hnd).imp (fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne)
      rw [List.pairwise_map]
      exact hlt.imp fun h ↦ Nat.succ_lt_succ h
    nodup_verts := flipSteps_nodup_verts u is hnd }

/-- The canonical hypercube temporal path has length `hammingDist u v`. -/
lemma hypercubeCanonicalPath_length (d : ℕ) (u v : Fin d → Bool) :
    (hypercubeCanonicalPath d u v).length = hammingDist u v := by
  change (flipSteps u ((Finset.univ.filter (fun i : Fin d ↦ u i ≠ v i)).sort (· ≤ ·))).length = _
  rw [flipSteps_length, Finset.length_sort, hammingDist]

/-- Every temporal path from `u` to `v` in `hypercubeTemporal d` equals `hypercubeCanonicalPath`. -/
theorem eq_hypercubeCanonicalPath {d : ℕ} {u v : Fin d → Bool}
    (p : TemporalPath (hypercubeTemporal d) u v) :
    p = hypercubeCanonicalPath d u v := by
  obtain ⟨is, his_lt, hsteps⟩ := steps_eq_flipSteps p.steps u p.valid p.strict_times
  have hnd : is.Nodup := his_lt.imp ne_of_lt
  let diffSet : Finset (Fin d) := Finset.univ.filter (fun i : Fin d ↦ u i ≠ v i)
  let is₀ : List (Fin d) := diffSet.sort (· ≤ ·)
  have his₀_lt : is₀.Pairwise (· < ·) :=
    ((diffSet.pairwise_sort (· ≤ ·)).and (diffSet.sort_nodup (· ≤ ·))).imp
      (fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne)
  have hmem_eq : ∀ j : Fin d, j ∈ is ↔ j ∈ is₀ := fun j ↦ by
    have hvj : v j = if j ∈ is then !u j else u j := by
      have hend := congrFun p.end_eq j
      rw [hsteps, flipSteps_endVertex_apply u is hnd j] at hend
      exact hend.symm
    have h0 : j ∈ is₀ ↔ u j ≠ v j := by simp [is₀, diffSet]
    rw [h0, hvj]
    by_cases hj : j ∈ is
    · simp [hj]
    · simp [hj]
  have his_eq : is = is₀ := eq_of_pairwise_lt_of_mem_iff his_lt his₀_lt hmem_eq
  exact TemporalPath.ext (by
    change p.steps = flipSteps u is₀
    exact hsteps.trans (congrArg (flipSteps u) his_eq))

/-- **Lemma `lemma:hypercubes` (`main.tex:604-610`)**: for every dimension `d : ℕ`, there exists a
simple labelling `G` of `Q_d` (`hypercubeTemporal d`) such that:
1. `G.graph = SimpleGraph.hypercubeGraph d` and `G.IsSimpleLabelling`,
2. `temporalEDist G u v = (SimpleGraph.hypercubeGraph d).edist u v` and
   `temporalDist G u v = (SimpleGraph.hypercubeGraph d).dist u v` for all `u, v`,
3. for every `u, v`, there exists a unique temporal path from `u` to `v` in `G` (and when
   `u, v` are adjacent, the unique path is the direct edge of length `1`). -/
theorem lemma_hypercubes (d : ℕ) :
    (hypercubeTemporal d).graph = SimpleGraph.hypercubeGraph d ∧
    (hypercubeTemporal d).IsSimpleLabelling ∧
    (∀ u v : Fin d → Bool,
      temporalEDist (hypercubeTemporal d) u v = (SimpleGraph.hypercubeGraph d).edist u v ∧
      temporalDist (hypercubeTemporal d) u v = (SimpleGraph.hypercubeGraph d).dist u v) ∧
    (∀ u v : Fin d → Bool,
      ∃ p : TemporalPath (hypercubeTemporal d) u v,
        ∀ q : TemporalPath (hypercubeTemporal d) u v, q = p) := by
  refine ⟨graph_hypercubeTemporal d, isSimpleLabelling_hypercubeTemporal d, ?_, ?_⟩
  · intro u v
    have hedist : temporalEDist (hypercubeTemporal d) u v = (hammingDist u v : ℕ∞) := by
      refine le_antisymm ?_ ?_
      · rw [← hypercubeCanonicalPath_length d u v]
        exact temporalEDist_le_length (hypercubeCanonicalPath d u v)
      · refine le_temporalEDist fun p ↦ ?_
        rw [eq_hypercubeCanonicalPath p, hypercubeCanonicalPath_length]
    have hdist : temporalDist (hypercubeTemporal d) u v = hammingDist u v := by
      have h := coe_temporalDist_of_nonempty ⟨hypercubeCanonicalPath d u v⟩
      rw [hedist] at h
      exact Nat.cast_injective h
    rw [SimpleGraph.edist_hypercubeGraph, SimpleGraph.dist_hypercubeGraph]
    exact ⟨hedist, hdist⟩
  · intro u v
    exact ⟨hypercubeCanonicalPath d u v, fun q ↦ eq_hypercubeCanonicalPath q⟩

/-- `hypercubeTemporal d` is temporally connected for every `d : ℕ`. -/
lemma temporallyConnected_hypercubeTemporal (d : ℕ) :
    (hypercubeTemporal d).TemporallyConnected := fun u v ↦ ⟨hypercubeCanonicalPath d u v⟩

/-- Temporal distance in `hypercubeTemporal d` equals `hammingDist`. -/
lemma temporalDist_hypercubeTemporal (d : ℕ) (u v : Fin d → Bool) :
    temporalDist (hypercubeTemporal d) u v = hammingDist u v := by
  rw [(lemma_hypercubes d).2.2.1 u v |>.2, SimpleGraph.dist_hypercubeGraph]

/-- Key avoidance property: for any vertex `u` and any `w ≠ u`, NO vertex along the canonical
temporal path from the antipode `ū = fun i ↦ !u i` to `w` (or from `w` to `ū`) equals `u`. -/
private lemma antipode_path_avoids_vertex {d : ℕ} (u w : Fin d → Bool) (hwu : w ≠ u) :
    u ∉ walkVertices (fun i ↦ !u i) (hypercubeCanonicalPath d (fun i ↦ !u i) w).steps ∧
    u ∉ walkVertices w (hypercubeCanonicalPath d w (fun i ↦ !u i)).steps := by
  -- Since `w ≠ u`, there exists a coordinate `j` where `w j ≠ u j`, i.e., `w j = !u j`.
  have hex : ∃ j : Fin d, w j = !u j := by
    by_contra hall
    push Not at hall
    apply hwu
    funext j
    have hj := hall j
    cases hwj : w j <;> cases huj : u j <;> simp_all
  rcases hex with ⟨j, hj⟩
  constructor
  · intro hmem
    let diffSet : Finset (Fin d) := Finset.univ.filter (fun i : Fin d ↦ (!u i) ≠ w i)
    have hj_not : j ∉ diffSet.sort (· ≤ ·) := by
      simp [diffSet, hj]
    have heq := flipSteps_not_mem_verts (fun i ↦ !u i) (diffSet.sort (· ≤ ·))
      (diffSet.sort_nodup (· ≤ ·)) j hj_not u hmem
    simp at heq
  · intro hmem
    let diffSet : Finset (Fin d) := Finset.univ.filter (fun i : Fin d ↦ w i ≠ (!u i))
    have hj_not : j ∉ diffSet.sort (· ≤ ·) := by
      simp [diffSet, hj]
    have heq := flipSteps_not_mem_verts w (diffSet.sort (· ≤ ·))
      (diffSet.sort_nodup (· ≤ ·)) j hj_not u hmem
    rw [hj] at heq
    simp at heq

end HypercubeLabelling

/-! ### Exact Social Optimum and Social Cost of `Q_d` (`Lemma lemma:hypercubes_shortest`) -/

section HypercubeCosts

/-- Row sum of Hamming distances in `Q_d`: `2 * ∑ v, hammingDist u v = d * 2^d`. -/
lemma two_mul_sum_hammingDist (d : ℕ) (u : Fin d → Bool) :
    2 * ∑ v : Fin d → Bool, hammingDist u v = d * 2 ^ d := by
  let flip : (Fin d → Bool) ≃ (Fin d → Bool) :=
    { toFun := fun v i ↦ !v i
      invFun := fun v i ↦ !v i
      left_inv := fun v ↦ by funext i; simp
      right_inv := fun v ↦ by funext i; simp }
  have hsum_eq : ∑ v : Fin d → Bool, hammingDist u (flip v) =
      ∑ v : Fin d → Bool, hammingDist u v :=
    Fintype.sum_equiv flip _ _ fun _ ↦ rfl
  have hadd : ∑ v : Fin d → Bool, hammingDist u v +
      ∑ v : Fin d → Bool, hammingDist u (flip v) =
      ∑ _v : Fin d → Bool, d := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hammingDist_comm u v, hammingDist_comm u (flip v)]
    simpa [flip] using SimpleGraph.hammingDist_add_hammingDist_not v u
  have hcard : Fintype.card (Fin d → Bool) = 2 ^ d := by simp
  rw [hsum_eq, Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul, mul_comm] at hadd
  omega

/-- Total pairwise Hamming distance sum in `Q_d`:
`∑ u, ∑ v, (hammingDist u v : ℝ) = d * 2^(2 d - 1)` for all `d : ℕ`. -/
lemma sum_sum_hammingDist_real (d : ℕ) :
    ∑ u : Fin d → Bool, ∑ v : Fin d → Bool, (hammingDist u v : ℝ) =
      (d : ℝ) * (2 : ℝ) ^ (2 * d - 1) := by
  cases d with
  | zero =>
    simp [hammingDist]
  | succ k =>
    have hrow : ∀ u : Fin (k + 1) → Bool,
        ∑ v : Fin (k + 1) → Bool, (hammingDist u v : ℝ) =
          ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ k := fun u ↦ by
      have h2 := two_mul_sum_hammingDist (k + 1) u
      have h2R : 2 * ∑ v : Fin (k + 1) → Bool, (hammingDist u v : ℝ) =
          ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 1) := by
        exact_mod_cast h2
      rw [pow_succ] at h2R
      linarith
    rw [Finset.sum_congr rfl fun u _ ↦ hrow u, Finset.sum_const, Finset.card_univ]
    have hcard : (Fintype.card (Fin (k + 1) → Bool) : ℝ) = (2 : ℝ) ^ (k + 1) := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      push_cast; rfl
    rw [nsmul_eq_mul, hcard]
    have hexp : 2 * (k + 1) - 1 = (k + 1) + k := by omega
    rw [hexp, pow_add]
    ring

/-- **Lemma `lemma:hypercubes_shortest`, item 1 (`main.tex:637`)**: for `α ≥ 2` and `d ≥ 2`
(`n = 2^d ≥ 4`), the optimal social cost on `Fin d → Bool` is
`2^(d+1) * (2^d - 1) + (α - 2) * (2^(d+1) - 4)`. -/
theorem hypercube_optSocialCost {α : ℝ} (hα : 2 ≤ α) {d : ℕ} (hd : 2 ≤ d) :
    optSocialCost α (Fin d → Bool) =
      (2 : ℝ) ^ (d + 1) * ((2 : ℝ) ^ d - 1) + (α - 2) * ((2 : ℝ) ^ (d + 1) - 4) := by
  have hcard : Fintype.card (Fin d → Bool) = 2 ^ d := by simp
  have h4 : 4 ≤ 2 ^ d := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  rw [optSocialCost_congr α (Fintype.equivFinOfCardEq hcard), optSocialCost_of_two_le hα h4]
  push_cast
  rw [pow_succ]
  ring

/-- **Lemma `lemma:hypercubes_shortest`, item 2 (`main.tex:638`)**: for every `d : ℕ` and `α : ℝ`,
the bit-position simple labelling `hypercubeTemporal d` has exact social cost
`d * α * 2^(d - 1) + d * 2^(2 d - 1)`. -/
theorem hypercube_graphCost (α : ℝ) (d : ℕ) :
    graphCost α (hypercubeTemporal d) =
      (d : ℝ) * α * (2 : ℝ) ^ (d - 1) + (d : ℝ) * (2 : ℝ) ^ (2 * d - 1) := by
  classical
  rw [graphCost_eq]
  have htot : (hypercubeTemporal d).totalLabels = d * 2 ^ (d - 1) := by
    rw [(hypercubeTemporal d).totalLabels_eq_card_edgeFinset_of_simple
      (isSimpleLabelling_hypercubeTemporal d)]
    have hcard : (hypercubeTemporal d).graph.edgeFinset.card =
        (SimpleGraph.hypercubeGraph d).edgeFinset.card := by
      congr 1; ext e; simp [graph_hypercubeTemporal]
    rw [hcard, SimpleGraph.card_edgeFinset_hypercubeGraph]
  have hdist : ∑ u : Fin d → Bool, ∑ v : Fin d → Bool,
      (temporalDist (hypercubeTemporal d) u v : ℝ) = (d : ℝ) * (2 : ℝ) ^ (2 * d - 1) := by
    rw [Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
      rw [temporalDist_hypercubeTemporal]]
    exact sum_sum_hammingDist_real d
  rw [htot, hdist]
  push_cast
  ring

end HypercubeCosts

/-! ### Refutations of Hypercube Nash Equilibrium (`main.tex:640`) -/

section HypercubeRefutation

/-- Helper: adding a direct antipodal shortcut `(ū, 0)` (resp. `(ū, M)`) to ANY geodesic hypercube
profile decreases total distance from (or to) `u` by at least `d^2 - 2 d - 1` (`d ≥ 4`). -/
private lemma hypercube_antipode_saving {d : ℕ} (hd : 4 ≤ d)
    (u : Fin d → Bool) (dist' : (Fin d → Bool) → ℕ)
    (hle : ∀ w : Fin d → Bool, dist' w ≤ hammingDist u w)
    (hanti : dist' (fun i ↦ !u i) ≤ 1)
    (hnear : ∀ i : Fin d, dist' (Function.update (fun j ↦ !u j) i (u i)) ≤ 2) :
    ∑ w : Fin d → Bool, (dist' w : ℝ) + ((d : ℝ) ^ 2 - 2 * (d : ℝ) - 1) ≤
      ∑ w : Fin d → Bool, (hammingDist u w : ℝ) := by
  let ubar : Fin d → Bool := fun i ↦ !u i
  let near : Fin d → (Fin d → Bool) := fun i ↦ Function.update ubar i (u i)
  let nearSet : Finset (Fin d → Bool) := Finset.univ.image near
  have hnear_inj : Function.Injective near := fun i j hij ↦ by
    by_contra hne
    have h1 := congrFun hij i
    simp only [near, Function.update_self, Function.update_of_ne hne] at h1
    dsimp only [ubar] at h1
    cases hu : u i <;> simp [hu] at h1
  have hnear_card : nearSet.card = d := by
    rw [Finset.card_image_of_injective _ hnear_inj, Finset.card_univ, Fintype.card_fin]
  have hubar_not_near : ubar ∉ nearSet := by
    intro hmem
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    have h1 := congrFun hi i
    simp only [near, Function.update_self] at h1
    dsimp only [ubar] at h1
    cases hu : u i <;> simp [hu] at h1
  have hdist_ubar : hammingDist u ubar = d := by
    have h := SimpleGraph.hammingDist_add_hammingDist_not u ubar
    have hself : hammingDist (fun i ↦ !u i) ubar = 0 := hammingDist_self _
    rw [hself, add_zero, Fintype.card_fin] at h
    exact h
  have hdist_near : ∀ i : Fin d, hammingDist u (near i) = d - 1 := fun i ↦ by
    have h1 : hammingDist u (near i) + hammingDist ubar (near i) = d := by
      simpa [ubar] using SimpleGraph.hammingDist_add_hammingDist_not u (near i)
    have h2 : hammingDist ubar (near i) = 1 := by
      rw [← SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one]
      have hne : u i ≠ ubar i := by dsimp only [ubar]; cases u i <;> decide
      exact SimpleGraph.adj_hypercubeGraph_update ubar i hne
    omega
  have hpt : ∀ w : Fin d → Bool, (dist' w : ℝ) +
      (if w = ubar then (d : ℝ) - 1 else 0) + (if w ∈ nearSet then (d : ℝ) - 3 else 0) ≤
      (hammingDist u w : ℝ) := fun w ↦ by
    by_cases hw : w = ubar
    · subst hw
      simp only [↓reduceIte, hubar_not_near, add_zero, hdist_ubar]
      have h1 : (dist' ubar : ℝ) ≤ 1 := by exact_mod_cast hanti
      linarith
    · by_cases hwn : w ∈ nearSet
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hwn
        simp only [hw, hwn, ↓reduceIte, add_zero, hdist_near i, Nat.cast_sub (by omega : 1 ≤ d),
          Nat.cast_one]
        have h2 : (dist' (near i) : ℝ) ≤ 2 := by exact_mod_cast hnear i
        linarith
      · simp only [hw, hwn, ↓reduceIte, add_zero]
        exact_mod_cast hle w
  have hsum := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) ↦ hpt w
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq'] at hsum
  have hsum_near : (∑ w : Fin d → Bool, if w ∈ nearSet then ((d : ℝ) - 3) else 0) =
      (d : ℝ) * ((d : ℝ) - 3) := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      hnear_card, nsmul_eq_mul]
  rw [hsum_near] at hsum
  simp only [Finset.mem_univ, ↓reduceIte] at hsum
  linarith

/-- **Refutation of `Lemma lemma:hypercubes_shortest` (`main.tex:640`, out `c⁺`)**:
for EVERY `d ≥ 4`, EVERY `0 < α < d^2 - 2 d - 1` (including the paper's threshold `α = d`), and
ANY profile `s` on `Q_d` with positive edge timestamps and geodesic temporal distances (in
particular ANY ownership realizing `hypercubeTemporal d`), `s` is NOT an out-Nash equilibrium. -/
theorem not_isOutNash_hypercube_of_lt_bound {d : ℕ} (hd : 4 ≤ d) {α : ℝ}
    (hα : 0 < α) (hα_lt : α < (d : ℝ) ^ 2 - 2 * (d : ℝ) - 1)
    {s : Profile (Fin d → Bool)}
    (hpos : ∀ e : Sym2 (Fin d → Bool), ∀ t ∈ (commTemporalGraph s).labels e, 0 < t)
    (hdist : ∀ u v : Fin d → Bool, temporalDist (commTemporalGraph s) u v = hammingDist u v) :
    ¬ IsOutNash α s := by
  intro hne
  let u : Fin d → Bool := fun _ ↦ false
  let ubar : Fin d → Bool := fun i ↦ !u i
  let a' : Strategy (Fin d → Bool) := insert (ubar, 0) (s u)
  let s' := Function.update s u a'
  have hconn := hne.temporallyConnected
  have hsub : ∀ x y t, t ∈ (commTemporalGraph s).labels s(x, y) →
      t ∈ (commTemporalGraph s').labels s(x, y) := by
    intro x y t ht
    rw [mem_commTemporalGraph_labels] at ht ⊢
    refine ⟨ht.1, ?_⟩
    rcases ht.2 with h1 | h2
    · left; by_cases hxu : x = u
      · subst hxu; simp [s', a', h1]
      · simp [s', hxu, h1]
    · right; by_cases hyu : y = u
      · subst hyu; simp [s', a', h2]
      · simp [s', hyu, h2]
  have hval_sub : ∀ x steps, ValidSteps (commTemporalGraph s) x steps →
      ValidSteps (commTemporalGraph s') x steps := by
    intro x steps; induction steps generalizing x with
    | nil => intro _; trivial
    | cons hd tl ih => intro ⟨h1, h2⟩; exact ⟨hsub x hd.1 hd.2 h1, ih hd.1 h2⟩
  have hreach' : ∀ w : Fin d → Bool, Nonempty (TemporalPath (commTemporalGraph s') u w) :=
    fun w ↦ by
    obtain ⟨p⟩ := hconn u w
    exact ⟨⟨⟨p.steps, p.end_eq, hval_sub u p.steps p.valid, p.strict_times⟩, p.nodup_verts⟩⟩
  have hle_dist : ∀ w : Fin d → Bool,
      temporalDist (commTemporalGraph s') u w ≤ hammingDist u w := fun w ↦ by
    obtain ⟨p, hp⟩ := exists_temporalPath_length_eq_temporalDist (hconn u w)
    rw [hdist u w] at hp
    let p' : TemporalPath (commTemporalGraph s') u w :=
      ⟨⟨p.steps, p.end_eq, hval_sub u p.steps p.valid, p.strict_times⟩, p.nodup_verts⟩
    exact (temporalDist_le_length p').trans_eq hp
  have hu_ne_ubar : u ≠ ubar := by
    intro h
    have h0 := congrFun h ⟨0, by omega⟩
    simp [u, ubar] at h0
  have hlab_anti : 0 ∈ (commTemporalGraph s').labels s(u, ubar) := by
    rw [mem_commTemporalGraph_labels]
    exact ⟨hu_ne_ubar, Or.inl (by simp [s', a'])⟩
  have hanti : temporalDist (commTemporalGraph s') u ubar ≤ 1 := by
    obtain ⟨p, hp⟩ := exists_temporalPath_length_one hlab_anti
    exact (temporalDist_le_length p).trans_eq hp
  have hnear : ∀ i : Fin d,
      temporalDist (commTemporalGraph s') u (Function.update ubar i (u i)) ≤ 2 := fun i ↦ by
    let w := Function.update ubar i (u i)
    have hadj_s : (commTemporalGraph s).graph.Adj ubar w := by
      have hd1 : temporalDist (commTemporalGraph s) ubar w = 1 := by
        rw [hdist ubar w, ← SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one]
        have hne : u i ≠ ubar i := by simp [u, ubar]
        exact SimpleGraph.adj_hypercubeGraph_update ubar i hne
      obtain ⟨p, hp⟩ := exists_temporalPath_length_eq_temporalDist (hconn ubar w)
      rw [hd1] at hp
      cases hsteps : p.steps with
      | nil => simp [TemporalPath.length_eq_steps_length, hsteps] at hp
      | cons hd1 tl1 =>
        cases tl1 with
        | nil =>
          have hend : hd1.1 = w := by have h := p.end_eq; rw [hsteps] at h; exact h
          have hv := p.valid; rw [hsteps] at hv
          exact hend ▸ (commTemporalGraph s).adj_of_mem_labels hv.1
        | cons _ _ => simp [TemporalPath.length_eq_steps_length, hsteps] at hp
    obtain ⟨_, t, ht⟩ := (commTemporalGraph s).adj_iff_labels_nonempty.mp hadj_s
    have ht_pos : 0 < t := hpos s(ubar, w) t ht
    have hu_ne_w : u ≠ w := by
      intro heq
      have hj : ∃ j : Fin d, j ≠ i := by
        by_cases hi0 : i.1 = 0
        · exact ⟨⟨1, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp only at this; omega⟩
        · exact ⟨⟨0, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp only at this; omega⟩
      rcases hj with ⟨j, hji⟩
      have h1 := congrFun heq j
      simp [w, Function.update_of_ne hji, u, ubar] at h1
    obtain ⟨p, hp⟩ := exists_temporalPath_length_two hu_ne_w hlab_anti (hsub ubar w t ht) ht_pos
    exact (temporalDist_le_length p).trans_eq hp
  have hsave := hypercube_antipode_saving hd u
    (fun w ↦ temporalDist (commTemporalGraph s') u w) hle_dist hanti hnear
  have hle := hne u a'
  rw [outPlayerECost_eq_ofReal hα.le (hconn u), outPlayerECost_eq_ofReal hα.le hreach',
    ENNReal.ofReal_le_ofReal_iff (outPlayerCost_nonneg hα.le _ _),
    outPlayerCost_eq, outPlayerCost_eq] at hle
  have hcard : ((s' u).card : ℝ) ≤ ((s u).card : ℝ) + 1 := by
    simp only [s', Function.update_self, a']
    exact_mod_cast Finset.card_insert_le (ubar, 0) (s u)
  have hsum_old : ∑ w : Fin d → Bool, (temporalDist (commTemporalGraph s) u w : ℝ) =
      ∑ w : Fin d → Bool, (hammingDist u w : ℝ) :=
    Finset.sum_congr rfl fun w _ ↦ by rw [hdist u w]
  rw [hsum_old] at hle
  nlinarith

/-- Specialization of `not_isOutNash_hypercube_of_lt_bound` to the paper's exact threshold `α = d`
(`main.tex:640`) for every `d ≥ 4` and any profile realizing `hypercubeTemporal d`. -/
theorem not_isOutNash_hypercube_at_dim {d : ℕ} (hd : 4 ≤ d)
    {s : Profile (Fin d → Bool)} (hs : commTemporalGraph s = hypercubeTemporal d) :
    ¬ IsOutNash (d : ℝ) s := by
  have hdR : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  refine not_isOutNash_hypercube_of_lt_bound hd (by linarith) (by nlinarith) ?_ ?_
  · intro e t ht
    rw [hs] at ht
    induction e using Sym2.ind with
    | _ x y => exact (label_bounds_hypercubeTemporal ht).1
  · intro u v
    rw [hs, temporalDist_hypercubeTemporal]

/-- **Refutation of `Lemma lemma:hypercubes_shortest` (`main.tex:640`, in `c⁻`)**:
for EVERY `d ≥ 4`, EVERY `0 < α < d^2 - 2 d - 1` (including `α = d`), and ANY profile `s` on `Q_d`
with geodesic temporal distances (NO positivity assumption needed!), `s` is NOT an in-Nash
equilibrium. -/
theorem not_isInNash_hypercube_of_lt_bound {d : ℕ} (hd : 4 ≤ d) {α : ℝ}
    (hα : 0 < α) (hα_lt : α < (d : ℝ) ^ 2 - 2 * (d : ℝ) - 1)
    {s : Profile (Fin d → Bool)}
    (hdist : ∀ u v : Fin d → Bool, temporalDist (commTemporalGraph s) u v = hammingDist u v) :
    ¬ IsInNash α s := by
  intro hne
  let u : Fin d → Bool := fun _ ↦ false
  let ubar : Fin d → Bool := fun i ↦ !u i
  -- Choose `M` strictly larger than every timestamp bought by any player in `s`.
  let M : ℕ := 1 + ∑ x : Fin d → Bool, ∑ p ∈ s x, p.2
  have hlt_M : ∀ x y t, t ∈ (commTemporalGraph s).labels s(x, y) → t < M := by
    intro x y t ht
    rcases (mem_commTemporalGraph_labels s).mp ht with ⟨_, h1 | h2⟩
    · have h1' : t ≤ ∑ p ∈ s x, p.2 :=
        Finset.single_le_sum (f := Prod.snd) (fun _ _ ↦ Nat.zero_le _) h1
      have h2' : ∑ p ∈ s x, p.2 ≤ ∑ z : Fin d → Bool, ∑ p ∈ s z, p.2 :=
        Finset.single_le_sum (f := fun z ↦ ∑ p ∈ s z, p.2) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ x)
      omega
    · have h1' : t ≤ ∑ p ∈ s y, p.2 :=
        Finset.single_le_sum (f := Prod.snd) (fun _ _ ↦ Nat.zero_le _) h2
      have h2' : ∑ p ∈ s y, p.2 ≤ ∑ z : Fin d → Bool, ∑ p ∈ s z, p.2 :=
        Finset.single_le_sum (f := fun z ↦ ∑ p ∈ s z, p.2) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ y)
      omega
  let a' : Strategy (Fin d → Bool) := insert (ubar, M) (s u)
  let s' := Function.update s u a'
  have hconn := hne.temporallyConnected
  have hsub : ∀ x y t, t ∈ (commTemporalGraph s).labels s(x, y) →
      t ∈ (commTemporalGraph s').labels s(x, y) := by
    intro x y t ht
    rw [mem_commTemporalGraph_labels] at ht ⊢
    refine ⟨ht.1, ?_⟩
    rcases ht.2 with h1 | h2
    · left; by_cases hxu : x = u
      · subst hxu; simp [s', a', h1]
      · simp [s', hxu, h1]
    · right; by_cases hyu : y = u
      · subst hyu; simp [s', a', h2]
      · simp [s', hyu, h2]
  have hval_sub : ∀ x steps, ValidSteps (commTemporalGraph s) x steps →
      ValidSteps (commTemporalGraph s') x steps := by
    intro x steps; induction steps generalizing x with
    | nil => intro _; trivial
    | cons hd tl ih => intro ⟨h1, h2⟩; exact ⟨hsub x hd.1 hd.2 h1, ih hd.1 h2⟩
  have hreach' : ∀ w : Fin d → Bool, Nonempty (TemporalPath (commTemporalGraph s') w u) :=
    fun w ↦ by
    obtain ⟨p⟩ := hconn w u
    exact ⟨⟨⟨p.steps, p.end_eq, hval_sub w p.steps p.valid, p.strict_times⟩, p.nodup_verts⟩⟩
  have hle_dist : ∀ w : Fin d → Bool,
      temporalDist (commTemporalGraph s') w u ≤ hammingDist u w := fun w ↦ by
    obtain ⟨p, hp⟩ := exists_temporalPath_length_eq_temporalDist (hconn w u)
    rw [hdist w u, hammingDist_comm] at hp
    let p' : TemporalPath (commTemporalGraph s') w u :=
      ⟨⟨p.steps, p.end_eq, hval_sub w p.steps p.valid, p.strict_times⟩, p.nodup_verts⟩
    exact (temporalDist_le_length p').trans_eq hp
  have hubar_ne_u : ubar ≠ u := by
    intro h
    have h0 := congrFun h ⟨0, by omega⟩
    simp [u, ubar] at h0
  have hlab_anti : M ∈ (commTemporalGraph s').labels s(ubar, u) := by
    rw [mem_commTemporalGraph_labels]
    exact ⟨hubar_ne_u, Or.inr (by simp [s', a'])⟩
  have hanti : temporalDist (commTemporalGraph s') ubar u ≤ 1 := by
    obtain ⟨p, hp⟩ := exists_temporalPath_length_one hlab_anti
    exact (temporalDist_le_length p).trans_eq hp
  have hnear : ∀ i : Fin d,
      temporalDist (commTemporalGraph s') (Function.update ubar i (u i)) u ≤ 2 := fun i ↦ by
    let w := Function.update ubar i (u i)
    have hadj_s : (commTemporalGraph s).graph.Adj w ubar := by
      have hd1 : temporalDist (commTemporalGraph s) w ubar = 1 := by
        rw [hdist w ubar, hammingDist_comm, ← SimpleGraph.hypercubeGraph_adj_iff_hammingDist_eq_one]
        have hne : u i ≠ ubar i := by simp [u, ubar]
        exact SimpleGraph.adj_hypercubeGraph_update ubar i hne
      obtain ⟨p, hp⟩ := exists_temporalPath_length_eq_temporalDist (hconn w ubar)
      rw [hd1] at hp
      cases hsteps : p.steps with
      | nil => simp [TemporalPath.length_eq_steps_length, hsteps] at hp
      | cons hd1 tl1 =>
        cases tl1 with
        | nil =>
          have hend : hd1.1 = ubar := by have h := p.end_eq; rw [hsteps] at h; exact h
          have hv := p.valid; rw [hsteps] at hv
          exact hend ▸ (commTemporalGraph s).adj_of_mem_labels hv.1
        | cons _ _ => simp [TemporalPath.length_eq_steps_length, hsteps] at hp
    obtain ⟨_, t, ht⟩ := (commTemporalGraph s).adj_iff_labels_nonempty.mp hadj_s
    have ht_lt : t < M := hlt_M w ubar t ht
    have hw_ne_u : w ≠ u := by
      intro heq
      have hj : ∃ j : Fin d, j ≠ i := by
        by_cases hi0 : i.1 = 0
        · exact ⟨⟨1, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp only at this; omega⟩
        · exact ⟨⟨0, by omega⟩, by intro h; have := congrArg Fin.val h; dsimp only at this; omega⟩
      rcases hj with ⟨j, hji⟩
      have h1 := congrFun heq j
      simp [w, Function.update_of_ne hji, u, ubar] at h1
    obtain ⟨p, hp⟩ := exists_temporalPath_length_two hw_ne_u (hsub w ubar t ht) hlab_anti ht_lt
    exact (temporalDist_le_length p).trans_eq hp
  have hsave := hypercube_antipode_saving hd u
    (fun w ↦ temporalDist (commTemporalGraph s') w u) hle_dist hanti hnear
  have hle := hne u a'
  rw [inPlayerECost_eq_ofReal hα.le (fun w ↦ hconn w u), inPlayerECost_eq_ofReal hα.le hreach',
    ENNReal.ofReal_le_ofReal_iff (inPlayerCost_nonneg hα.le _ _),
    inPlayerCost_eq, inPlayerCost_eq] at hle
  have hcard : ((s' u).card : ℝ) ≤ ((s u).card : ℝ) + 1 := by
    simp only [s', Function.update_self, a']
    exact_mod_cast Finset.card_insert_le (ubar, M) (s u)
  have hsum_old : ∑ w : Fin d → Bool, (temporalDist (commTemporalGraph s) w u : ℝ) =
      ∑ w : Fin d → Bool, (hammingDist u w : ℝ) :=
    Finset.sum_congr rfl fun w _ ↦ by rw [hdist w u, hammingDist_comm]
  rw [hsum_old] at hle
  nlinarith

/-- Specialization of `not_isInNash_hypercube_of_lt_bound` to the paper's exact threshold `α = d`
(`main.tex:640`) for every `d ≥ 4` and any profile realizing `hypercubeTemporal d`. -/
theorem not_isInNash_hypercube_at_dim {d : ℕ} (hd : 4 ≤ d)
    {s : Profile (Fin d → Bool)} (hs : commTemporalGraph s = hypercubeTemporal d) :
    ¬ IsInNash (d : ℝ) s := by
  have hdR : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  refine not_isInNash_hypercube_of_lt_bound hd (by linarith) (by nlinarith) ?_
  intro u v
  rw [hs, temporalDist_hypercubeTemporal]

/-- Helper: if a temporal path `p` in `hypercubeTemporal d` avoids vertex `u`, then its steps
remain valid in `Function.update s u a'` whenever `commTemporalGraph s = hypercubeTemporal d`. -/
private lemma validSteps_of_avoids_vertex {d : ℕ} {s : Profile (Fin d → Bool)}
    (hs : commTemporalGraph s = hypercubeTemporal d)
    (u : Fin d → Bool) (a' : Strategy (Fin d → Bool)) :
    ∀ (x : Fin d → Bool) (steps : List ((Fin d → Bool) × ℕ)),
      ValidSteps (hypercubeTemporal d) x steps →
      u ∉ walkVertices x steps →
      ValidSteps (commTemporalGraph (Function.update s u a')) x steps
  | _, [], _, _ => trivial
  | x, (y, t) :: rest, ⟨h1, hrest⟩, hnot => by
    rw [walkVertices_cons] at hnot
    simp only [List.mem_cons, not_or] at hnot
    have hnot2 := hnot.2
    rw [walkVertices_eq_cons_map] at hnot2
    simp only [List.mem_cons, not_or] at hnot2
    have hxu : x ≠ u := Ne.symm hnot.1
    have hyu : y ≠ u := Ne.symm hnot2.1
    have h1' : t ∈ (commTemporalGraph (Function.update s u a')).labels s(x, y) := by
      rw [← hs, mem_commTemporalGraph_labels] at h1
      rw [mem_commTemporalGraph_labels]
      exact ⟨h1.1, by simpa [Function.update_of_ne hxu, Function.update_of_ne hyu] using h1.2⟩
    exact ⟨h1', validSteps_of_avoids_vertex hs u a' y rest hrest hnot.2⟩

/-- **All-`α` Refutation on `Q_5` (`main.tex:640`, out-reachability `c⁺`)**: for EVERY
`α > 0` (no matter how large!) and ANY edge ownership `s` realizing `hypercubeTemporal 5`, `s` is
NOT an out-Nash equilibrium (`α < 14`: antipodal shortcut; `α ≥ 14`: a vertex owning `≥ 3` edges
drops all and buys only `{(ū, 0)}`, saving `≥ 2 α ≥ 28 > 26`). -/
theorem not_isOutNash_paperHypercube_five {α : ℝ} (hα : 0 < α)
    {s : Profile (Fin 5 → Bool)} (hs : commTemporalGraph s = hypercubeTemporal 5) :
    ¬ IsOutNash α s := by
  by_cases hlt14 : α < 14
  · refine not_isOutNash_hypercube_of_lt_bound (d := 5) (by omega) hα (by norm_num; linarith) ?_ ?_
    · intro e t ht
      rw [hs] at ht
      induction e using Sym2.ind with
      | _ x y => exact (label_bounds_hypercubeTemporal ht).1
    · intro u v; rw [hs, temporalDist_hypercubeTemporal]
  · intro hne
    have hge14 : (14 : ℝ) ≤ α := not_lt.mp hlt14
    -- Pigeonhole: `∑ v, (s v).card = |E(Q_5)| = 80 > 2 * 32`, so some `u` owns `≥ 3` edges.
    have htot80 : ∑ v : Fin 5 → Bool, (s v).card = 80 := by
      classical
      rw [sum_card_eq_totalLabels_commTemporalGraph (hne.noSelfLoops hα) (hne.noDoubleBought hα),
        hs, (hypercubeTemporal 5).totalLabels_eq_card_edgeFinset_of_simple
          (isSimpleLabelling_hypercubeTemporal 5)]
      have hc : (hypercubeTemporal 5).graph.edgeFinset.card =
          (SimpleGraph.hypercubeGraph 5).edgeFinset.card := by
        congr 1; ext e; simp [graph_hypercubeTemporal]
      rw [hc, SimpleGraph.card_edgeFinset_hypercubeGraph]
      norm_num
    have hex3 : ∃ u : Fin 5 → Bool, 3 ≤ (s u).card := by
      by_contra hno
      push Not at hno
      have hle64 : ∑ v : Fin 5 → Bool, (s v).card ≤ 64 := by
        calc ∑ v : Fin 5 → Bool, (s v).card ≤ ∑ _v : Fin 5 → Bool, 2 :=
              Finset.sum_le_sum fun v _ ↦ by have := hno v; omega
          _ = 64 := by simp
      omega
    rcases hex3 with ⟨u, hu3⟩
    let ubar : Fin 5 → Bool := fun i ↦ !u i
    let a' : Strategy (Fin 5 → Bool) := {(ubar, 0)}
    let s' := Function.update s u a'
    have hu_ne_ubar : u ≠ ubar := by
      intro h; have h0 := congrFun h 0; simp [ubar] at h0
    have hlab_anti : 0 ∈ (commTemporalGraph s').labels s(u, ubar) := by
      rw [mem_commTemporalGraph_labels]
      exact ⟨hu_ne_ubar, Or.inl (by simp [s', a'])⟩
    have hreach' : ∀ w : Fin 5 → Bool, ∃ p : TemporalPath (commTemporalGraph s') u w,
        p.length ≤ if w = u then 0 else 6 - hammingDist u w := fun w ↦ by
      by_cases hwu : w = u
      · subst w
        obtain ⟨p, hp⟩ := exists_temporalPath_length_zero (commTemporalGraph s') u
        exact ⟨p, by omega⟩
      · let q := hypercubeCanonicalPath 5 ubar w
        have havoid : u ∉ walkVertices ubar q.steps := (antipode_path_avoids_vertex u w hwu).1
        have hval_q : ValidSteps (commTemporalGraph s') ubar q.steps :=
          validSteps_of_avoids_vertex hs u a' ubar q.steps q.valid havoid
        have hlt_q : ∀ t' ∈ walkTimes q.steps, 0 < t' := by
          intro t' ht'
          have hstep_pos : ∀ (x : Fin 5 → Bool) (steps : List ((Fin 5 → Bool) × ℕ)),
              ValidSteps (hypercubeTemporal 5) x steps → ∀ t ∈ walkTimes steps, 0 < t := by
            intro x steps; induction steps generalizing x with
            | nil => intro _ _ h; simp at h
            | cons hd tl ih =>
              intro ⟨h1, h2⟩ t ht
              simp only [walkTimes_eq_map, List.map_cons, List.mem_cons] at ht
              rcases ht with rfl | ht
              · exact (label_bounds_hypercubeTemporal h1).1
              · exact ih hd.1 h2 t ht
          exact hstep_pos ubar q.steps q.valid t' ht'
        let p : TemporalPath (commTemporalGraph s') u w :=
          ⟨⟨(ubar, 0) :: q.steps, q.end_eq, ⟨hlab_anti, hval_q⟩,
            List.pairwise_cons.mpr ⟨hlt_q, q.strict_times⟩⟩,
            List.nodup_cons.mpr ⟨havoid, q.nodup_verts⟩⟩
        have hlen : p.length = 1 + hammingDist ubar w := by
          change (q.steps).length + 1 = 1 + hammingDist ubar w
          have := hypercubeCanonicalPath_length 5 ubar w
          change q.steps.length = hammingDist ubar w at this
          omega
        have hcomp : hammingDist u w + hammingDist ubar w = 5 := by
          simpa [ubar] using SimpleGraph.hammingDist_add_hammingDist_not u w
        exact ⟨p, by simp only [hwu, ↓reduceIte]; omega⟩
    have hle := hne u a'
    have hconn := hne.temporallyConnected
    rw [outPlayerECost_eq_ofReal hα.le (hconn u),
      outPlayerECost_eq_ofReal hα.le (fun w ↦ ⟨(hreach' w).choose⟩),
      ENNReal.ofReal_le_ofReal_iff (outPlayerCost_nonneg hα.le _ _),
      outPlayerCost_eq, outPlayerCost_eq] at hle
    have hsum_old : ∑ w : Fin 5 → Bool, (temporalDist (commTemporalGraph s) u w : ℝ) = 80 := by
      have h2 := two_mul_sum_hammingDist 5 u
      have h2R : 2 * ∑ w : Fin 5 → Bool, (hammingDist u w : ℝ) = 160 := by
        have : 2 * ∑ w : Fin 5 → Bool, hammingDist u w = 160 := by omega
        exact_mod_cast this
      have hcongr : ∑ w : Fin 5 → Bool, (temporalDist (commTemporalGraph s) u w : ℝ) =
          ∑ w : Fin 5 → Bool, (hammingDist u w : ℝ) :=
        Finset.sum_congr rfl fun w _ ↦ by rw [hs, temporalDist_hypercubeTemporal]
      linarith
    have hsum_new : ∑ w : Fin 5 → Bool, (temporalDist (commTemporalGraph s') u w : ℝ) ≤ 106 := by
      have hpt : ∀ w : Fin 5 → Bool, (temporalDist (commTemporalGraph s') u w : ℝ) ≤
          if w = u then 0 else (6 : ℝ) - (hammingDist u w : ℝ) := fun w ↦ by
        obtain ⟨p, hp⟩ := hreach' w
        have hd := (temporalDist_le_length p).trans hp
        by_cases hwu : w = u
        · subst w; simp
        · simp only [hwu, ↓reduceIte] at hd ⊢
          have hle5 : hammingDist u w ≤ 5 := by
            have := SimpleGraph.hammingDist_add_hammingDist_not u w
            simp only [Fintype.card_fin] at this
            omega
          have hcast : (temporalDist (commTemporalGraph s') u w : ℝ) ≤
              ((6 - hammingDist u w : ℕ) : ℝ) := by exact_mod_cast hd
          rw [Nat.cast_sub (by omega : hammingDist u w ≤ 6)] at hcast
          push_cast at hcast
          exact hcast
      have hsum := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) ↦ hpt w
      have hcalc : (∑ w : Fin 5 → Bool, if w = u then (0 : ℝ) else 6 - (hammingDist u w : ℝ)) =
          106 := by
        rw [← Finset.add_sum_erase Finset.univ
          (fun w ↦ if w = u then (0 : ℝ) else 6 - (hammingDist u w : ℝ)) (Finset.mem_univ u)]
        simp only [↓reduceIte, zero_add]
        have heq_erase : ∑ w ∈ Finset.univ.erase u,
            (if w = u then (0 : ℝ) else 6 - (hammingDist u w : ℝ)) =
            ∑ w ∈ Finset.univ.erase u, ((6 : ℝ) - (hammingDist u w : ℝ)) :=
          Finset.sum_congr rfl fun w hw ↦ by simp [Finset.ne_of_mem_erase hw]
        rw [heq_erase, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
        have hsum_h : ∑ w ∈ Finset.univ.erase u, (hammingDist u w : ℝ) = 80 := by
          have h1 := Finset.add_sum_erase Finset.univ (fun w ↦ (hammingDist u w : ℝ))
            (Finset.mem_univ u)
          rw [hammingDist_self, Nat.cast_zero, zero_add] at h1
          have h2 := two_mul_sum_hammingDist 5 u
          have h2R : 2 * ∑ w : Fin 5 → Bool, (hammingDist u w : ℝ) = 160 := by
            have : 2 * ∑ w : Fin 5 → Bool, hammingDist u w = 160 := by omega
            exact_mod_cast this
          linarith
        have hcard : Fintype.card (Fin 5 → Bool) = 32 := by decide
        rw [hcard, hsum_h]
        norm_num
      linarith
    have hu3R : (3 : ℝ) ≤ ((s u).card : ℝ) := by exact_mod_cast hu3
    have ha1 : ((s' u).card : ℝ) = 1 := by simp [s', a']
    rw [hsum_old, ha1] at hle
    have hle' : α * ((s u).card : ℝ) + 80 ≤ α * 1 + 106 := by linarith
    clear hreach' hlab_anti htot80 hne hconn hsum_old hsum_new hle ha1
    nlinarith

/-- **All-`α` Refutation on `Q_5` (`main.tex:640`, in-reachability `c⁻`)**: for EVERY
`α > 0` and ANY edge ownership `s` realizing `hypercubeTemporal 5`, `s` is NOT an in-Nash
equilibrium. -/
theorem not_isInNash_paperHypercube_five {α : ℝ} (hα : 0 < α)
    {s : Profile (Fin 5 → Bool)} (hs : commTemporalGraph s = hypercubeTemporal 5) :
    ¬ IsInNash α s := by
  by_cases hlt14 : α < 14
  · refine not_isInNash_hypercube_of_lt_bound (d := 5) (by omega) hα (by norm_num; linarith) ?_
    intro u v; rw [hs, temporalDist_hypercubeTemporal]
  · intro hne
    have hge14 : (14 : ℝ) ≤ α := not_lt.mp hlt14
    have htot80 : ∑ v : Fin 5 → Bool, (s v).card = 80 := by
      classical
      rw [sum_card_eq_totalLabels_commTemporalGraph (hne.noSelfLoops hα) (hne.noDoubleBought hα),
        hs, (hypercubeTemporal 5).totalLabels_eq_card_edgeFinset_of_simple
          (isSimpleLabelling_hypercubeTemporal 5)]
      have hc : (hypercubeTemporal 5).graph.edgeFinset.card =
          (SimpleGraph.hypercubeGraph 5).edgeFinset.card := by
        congr 1; ext e; simp [graph_hypercubeTemporal]
      rw [hc, SimpleGraph.card_edgeFinset_hypercubeGraph]
      norm_num
    have hex3 : ∃ u : Fin 5 → Bool, 3 ≤ (s u).card := by
      by_contra hno
      push Not at hno
      have hle64 : ∑ v : Fin 5 → Bool, (s v).card ≤ 64 := by
        calc ∑ v : Fin 5 → Bool, (s v).card ≤ ∑ _v : Fin 5 → Bool, 2 :=
              Finset.sum_le_sum fun v _ ↦ by have := hno v; omega
          _ = 64 := by simp
      omega
    rcases hex3 with ⟨u, hu3⟩
    let ubar : Fin 5 → Bool := fun i ↦ !u i
    let a' : Strategy (Fin 5 → Bool) := {(ubar, 6)}
    let s' := Function.update s u a'
    have hubar_ne_u : ubar ≠ u := by
      intro h; have h0 := congrFun h 0; simp [ubar] at h0
    have hlab_anti : 6 ∈ (commTemporalGraph s').labels s(ubar, u) := by
      rw [mem_commTemporalGraph_labels]
      exact ⟨hubar_ne_u, Or.inr (by simp [s', a'])⟩
    have hreach' : ∀ w : Fin 5 → Bool, ∃ p : TemporalPath (commTemporalGraph s') w u,
        p.length ≤ if w = u then 0 else 6 - hammingDist u w := fun w ↦ by
      by_cases hwu : w = u
      · subst w
        obtain ⟨p, hp⟩ := exists_temporalPath_length_zero (commTemporalGraph s') u
        exact ⟨p, by omega⟩
      · let q := hypercubeCanonicalPath 5 w ubar
        have havoid : u ∉ walkVertices w q.steps := (antipode_path_avoids_vertex u w hwu).2
        have hval_q : ValidSteps (commTemporalGraph s') w q.steps :=
          validSteps_of_avoids_vertex hs u a' w q.steps q.valid havoid
        have hlt_q : ∀ t ∈ walkTimes q.steps, t < 6 := by
          intro t ht
          have hstep_le5 : ∀ (x : Fin 5 → Bool) (steps : List ((Fin 5 → Bool) × ℕ)),
              ValidSteps (hypercubeTemporal 5) x steps → ∀ t' ∈ walkTimes steps, t' ≤ 5 := by
            intro x steps; induction steps generalizing x with
            | nil => intro _ _ h; simp at h
            | cons hd tl ih =>
              intro ⟨h1, h2⟩ t' ht'
              simp only [walkTimes_eq_map, List.map_cons, List.mem_cons] at ht'
              rcases ht' with rfl | ht'
              · exact (label_bounds_hypercubeTemporal h1).2
              · exact ih hd.1 h2 t' ht'
          have := hstep_le5 w q.steps q.valid t ht
          omega
        let pwalk : TemporalWalk (commTemporalGraph s') w u :=
          { steps := q.steps ++ [(u, 6)]
            end_eq := endVertex_append_singleton w q.steps u 6
            valid := validSteps_append_singleton hval_q (q.end_eq.symm ▸ hlab_anti)
            strict_times := by
              simp only [walkTimes_eq_map, List.map_append, List.map_singleton,
                List.pairwise_append,
                List.pairwise_singleton, List.mem_singleton, forall_eq, true_and]
              exact ⟨q.strict_times, hlt_q⟩ }
        obtain ⟨p, hplen, _⟩ := pwalk.exists_temporalPath
        have hplen' : p.length ≤ 1 + hammingDist w ubar := by
          have h1 : pwalk.length = q.steps.length + 1 := by
            change (q.steps ++ [(u, 6)]).length = q.steps.length + 1
            simp
          have h2 := hypercubeCanonicalPath_length 5 w ubar
          change q.steps.length = hammingDist w ubar at h2
          omega
        have hcomp : hammingDist u w + hammingDist w ubar = 5 := by
          rw [hammingDist_comm w ubar]
          simpa [ubar] using SimpleGraph.hammingDist_add_hammingDist_not u w
        exact ⟨p, by simp only [hwu, ↓reduceIte]; omega⟩
    have hle := hne u a'
    have hconn := hne.temporallyConnected
    rw [inPlayerECost_eq_ofReal hα.le (fun w ↦ hconn w u),
      inPlayerECost_eq_ofReal hα.le (fun w ↦ ⟨(hreach' w).choose⟩),
      ENNReal.ofReal_le_ofReal_iff (inPlayerCost_nonneg hα.le _ _),
      inPlayerCost_eq, inPlayerCost_eq] at hle
    have hsum_old : ∑ w : Fin 5 → Bool, (temporalDist (commTemporalGraph s) w u : ℝ) = 80 := by
      have h2 := two_mul_sum_hammingDist 5 u
      have h2R : 2 * ∑ w : Fin 5 → Bool, (hammingDist u w : ℝ) = 160 := by
        have : 2 * ∑ w : Fin 5 → Bool, hammingDist u w = 160 := by omega
        exact_mod_cast this
      have hcongr : ∑ w : Fin 5 → Bool, (temporalDist (commTemporalGraph s) w u : ℝ) =
          ∑ w : Fin 5 → Bool, (hammingDist u w : ℝ) :=
        Finset.sum_congr rfl fun w _ ↦ by
          rw [hs, temporalDist_hypercubeTemporal, hammingDist_comm]
      linarith
    have hsum_new : ∑ w : Fin 5 → Bool, (temporalDist (commTemporalGraph s') w u : ℝ) ≤ 106 := by
      have hpt : ∀ w : Fin 5 → Bool, (temporalDist (commTemporalGraph s') w u : ℝ) ≤
          if w = u then 0 else (6 : ℝ) - (hammingDist u w : ℝ) := fun w ↦ by
        obtain ⟨p, hp⟩ := hreach' w
        have hd := (temporalDist_le_length p).trans hp
        by_cases hwu : w = u
        · subst w; simp
        · simp only [hwu, ↓reduceIte] at hd ⊢
          have hle5 : hammingDist u w ≤ 5 := by
            have := SimpleGraph.hammingDist_add_hammingDist_not u w
            simp only [Fintype.card_fin] at this
            omega
          have hcast : (temporalDist (commTemporalGraph s') w u : ℝ) ≤
              ((6 - hammingDist u w : ℕ) : ℝ) := by exact_mod_cast hd
          rw [Nat.cast_sub (by omega : hammingDist u w ≤ 6)] at hcast
          push_cast at hcast
          exact hcast
      have hsum := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) ↦ hpt w
      have hcalc : (∑ w : Fin 5 → Bool, if w = u then (0 : ℝ) else 6 - (hammingDist u w : ℝ)) =
          106 := by
        rw [← Finset.add_sum_erase Finset.univ
          (fun w ↦ if w = u then (0 : ℝ) else 6 - (hammingDist u w : ℝ)) (Finset.mem_univ u)]
        simp only [↓reduceIte, zero_add]
        have heq_erase : ∑ w ∈ Finset.univ.erase u,
            (if w = u then (0 : ℝ) else 6 - (hammingDist u w : ℝ)) =
            ∑ w ∈ Finset.univ.erase u, ((6 : ℝ) - (hammingDist u w : ℝ)) :=
          Finset.sum_congr rfl fun w hw ↦ by simp [Finset.ne_of_mem_erase hw]
        rw [heq_erase, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
        have hsum_h : ∑ w ∈ Finset.univ.erase u, (hammingDist u w : ℝ) = 80 := by
          have h1 := Finset.add_sum_erase Finset.univ (fun w ↦ (hammingDist u w : ℝ))
            (Finset.mem_univ u)
          rw [hammingDist_self, Nat.cast_zero, zero_add] at h1
          have h2 := two_mul_sum_hammingDist 5 u
          have h2R : 2 * ∑ w : Fin 5 → Bool, (hammingDist u w : ℝ) = 160 := by
            have : 2 * ∑ w : Fin 5 → Bool, hammingDist u w = 160 := by omega
            exact_mod_cast this
          linarith
        have hcard : Fintype.card (Fin 5 → Bool) = 32 := by decide
        rw [hcard, hsum_h]
        norm_num
      linarith
    have hu3R : (3 : ℝ) ≤ ((s u).card : ℝ) := by exact_mod_cast hu3
    have ha1 : ((s' u).card : ℝ) = 1 := by simp [s', a']
    rw [hsum_old, ha1] at hle
    have hle' : α * ((s u).card : ℝ) + 80 ≤ α * 1 + 106 := by linarith
    clear hreach' hlab_anti htot80 hne hconn hsum_old hsum_new hle ha1
    nlinarith

end HypercubeRefutation

end Papers.arxiv_2603_15176
