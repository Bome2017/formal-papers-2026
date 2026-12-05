module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Pratt, "Breaking the $2^n$ barrier
   for graph $k$-coloring", arXiv:2607.27159, https://arxiv.org/abs/2607.27159. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27159.BHKConv
public import Papers.arxiv_2607_27159.Main

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Vacuity Witnesses on Concrete Graphs (`K_3`, `K_4`, `C_5`)

This module provides unconditional, non-degenerate joint-hypothesis witnesses confirming that every
major input predicate and promise problem in the formalization of `arXiv:2607.27159` is populated
by concrete intended-domain objects (triangles `K_3`, complete graphs `K_4`, and 5-cycles `C_5`),
never relying on empty graphs, subsingletons, or vacuous hypotheses.

## Main results

* `Papers.arxiv_2607_27159.witness_trimmed_subset_convolution`: concrete non-degenerate input for
  `theorem_trimmed_subset_convolution` (`lem:construct`).
* `Papers.arxiv_2607_27159.witness_zamir_yes_and_no`: concrete yes- and no-instances for
  `kListColorPromise 3 2 (1 / 2)` on `C_5` (`thm:zamir`).
* `Papers.arxiv_2607_27159.witness_forcing_eta_good`: concrete `η`-good forcing query on `C_5`
  (`lem:forcing`).
* `Papers.arxiv_2607_27159.witness_degen_yes_and_no`: concrete yes-instance (`K_3`) and
  no-instance (`K_4`) for `degenPromise 3 2 1 (1 / 6)` (`lem:degen`).
* `Papers.arxiv_2607_27159.witness_lemma_averaging`: concrete non-degenerate distribution pair
  satisfying all joint hypotheses of `lemma_averaging` (`lem:averaging`).
* `Papers.arxiv_2607_27159.witness_profileColorPromise_yes_and_no`: concrete yes-instance (`C_5`)
  and no-instance (`K_4`) for `profileColorPromise 3` (`thm:main`).
* `Papers.arxiv_2607_27159.witness_KColoring_yes_and_no`: concrete yes-instance (`C_5`) and
  no-instance (`K_4`) for both `AdjGraph.KColoringAdj 3` and `Cslib.Complexity.KColoring 3`
  (`thm:fin`).
-/

public section

namespace Papers.arxiv_2607_27159

open Cslib.Complexity

/-! ### Concrete canonical graphs `K_3`, `K_4`, and `C_5` -/

private theorem getD_flatMap_range_matrix_w {α : Type*} (n : ℕ) (f : ℕ → ℕ → α) (d : α) :
    ∀ (m a b : ℕ), a < m → b < n →
      ((List.range m).flatMap fun i => (List.range n).map fun j => f i j).getD (a * n + b) d =
        f a b := by
  intro m
  induction m with
  | zero => intro a _ ha _; omega
  | succ m ih =>
    intro a b ha hb
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hlen : ((List.range m).flatMap fun i => (List.range n).map fun j => f i j).length =
        m * n := by
      simp [List.length_flatMap, List.sum_replicate]
    by_cases ham : a < m
    · have hlt : a * n + b < m * n := by nlinarith
      rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen]; omega),
        List.getElem_append_left (by rw [hlen]; exact hlt),
        ← List.getD_eq_getElem _ _ (by rw [hlen]; exact hlt)]
      exact ih a b ham hb
    · have haeq : a = m := by omega
      subst haeq
      have hlen2 : ((List.range n).map fun j => f a j).length = n := by simp
      rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen, hlen2]; omega),
        List.getElem_append_right (by rw [hlen]; omega)]
      have hsub : a * n + b - ((List.range a).flatMap fun i =>
          (List.range n).map fun j => f i j).length = b := by rw [hlen]; omega
      rw [List.getElem_map, List.getElem_range, hsub]

private def completeAdjGraph (n : ℕ) : AdjGraph where
  n := n
  adj := (List.range n).flatMap fun i => (List.range n).map fun j => decide (i ≠ j)
  adj_length := by simp [List.length_flatMap, List.sum_replicate]
  adj_irrefl := fun i hi => by
    rw [getD_flatMap_range_matrix_w n (fun a b => decide (a ≠ b)) false n i i hi hi]
    simp
  adj_symm := fun i hi j hj => by
    rw [getD_flatMap_range_matrix_w n (fun a b => decide (a ≠ b)) false n i j hi hj,
      getD_flatMap_range_matrix_w n (fun a b => decide (a ≠ b)) false n j i hj hi]
    by_cases h : i = j <;> simp [h, Ne.symm]

private theorem completeAdjGraph_adj_iff (n : ℕ) (u v : Fin (completeAdjGraph n).n) :
    (completeAdjGraph n).toSimpleGraph.Adj u v ↔ u ≠ v := by
  rw [AdjGraph.toSimpleGraph_adj_iff]
  change ((List.range n).flatMap fun i => (List.range n).map fun j => decide (i ≠ j)).getD
    (u.val * n + v.val) false = true ↔ u ≠ v
  rw [getD_flatMap_range_matrix_w n (fun a b => decide (a ≠ b)) false n u.val v.val u.isLt v.isLt,
    decide_eq_true_eq]
  exact Fin.val_ne_iff

private def cycle5AdjGraph : AdjGraph where
  n := 5
  adj := (List.range 5).flatMap fun i =>
    (List.range 5).map fun j => decide ((i + 1) % 5 = j ∨ (j + 1) % 5 = i)
  adj_length := by decide
  adj_irrefl := fun i hi => by
    interval_cases i <;> decide
  adj_symm := fun i hi j hj => by
    interval_cases i <;> interval_cases j <;> decide

private theorem cycle5AdjGraph_adj_iff (u v : Fin cycle5AdjGraph.n) :
    cycle5AdjGraph.toSimpleGraph.Adj u v ↔ (u.val + 1) % 5 = v.val ∨ (v.val + 1) % 5 = u.val := by
  rw [AdjGraph.toSimpleGraph_adj_iff]
  change ((List.range 5).flatMap fun i =>
    (List.range 5).map fun j => decide ((i + 1) % 5 = j ∨ (j + 1) % 5 = i)).getD
      (u.val * 5 + v.val) false = true ↔ _
  rw [getD_flatMap_range_matrix_w 5
    (fun a b => decide ((a + 1) % 5 = b ∨ (b + 1) % 5 = a)) false 5 u.val v.val u.isLt v.isLt,
    decide_eq_true_eq]

private def cycle5Coloring3 : cycle5AdjGraph.toSimpleGraph.Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk
    (fun v =>
      match v.val with
      | 0 => 0
      | 1 => 1
      | 2 => 0
      | 3 => 1
      | _ => 2)
    (fun {u v} hadj => by
      rw [cycle5AdjGraph_adj_iff] at hadj
      fin_cases u <;> fin_cases v <;> simp_all)

private def cycle5Profile3 : Profile 3 cycle5AdjGraph.n where
  counts := ![2, 2, 1]
  sum_counts := by decide

private theorem cycle5Coloring3_hasProfile :
    ColoringHasProfile cycle5Coloring3 cycle5Profile3 := by
  rw [coloringHasProfile_iff]
  intro c
  fin_cases c <;> decide

private theorem not_colorable_K4_3 :
    IsEmpty ((completeAdjGraph 4).toSimpleGraph.Coloring (Fin 3)) :=
  ⟨fun col => by
    have hinj : Function.Injective col := fun u v huv => by
      by_contra hne
      exact col.valid ((completeAdjGraph_adj_iff 4 u v).mpr hne) huv
    have hcard := Fintype.card_le_of_injective col hinj
    simp [completeAdjGraph] at hcard⟩

private theorem not_colorable_C5_2 : IsEmpty (cycle5AdjGraph.toSimpleGraph.Coloring (Fin 2)) :=
  ⟨fun col => by
    let v0 : Fin cycle5AdjGraph.n := ⟨0, by decide⟩
    let v1 : Fin cycle5AdjGraph.n := ⟨1, by decide⟩
    let v2 : Fin cycle5AdjGraph.n := ⟨2, by decide⟩
    let v3 : Fin cycle5AdjGraph.n := ⟨3, by decide⟩
    let v4 : Fin cycle5AdjGraph.n := ⟨4, by decide⟩
    have h01 : (col v0).val ≠ (col v1).val := fun h =>
      col.valid ((cycle5AdjGraph_adj_iff v0 v1).mpr (by decide)) (Fin.ext h)
    have h12 : (col v1).val ≠ (col v2).val := fun h =>
      col.valid ((cycle5AdjGraph_adj_iff v1 v2).mpr (by decide)) (Fin.ext h)
    have h23 : (col v2).val ≠ (col v3).val := fun h =>
      col.valid ((cycle5AdjGraph_adj_iff v2 v3).mpr (by decide)) (Fin.ext h)
    have h34 : (col v3).val ≠ (col v4).val := fun h =>
      col.valid ((cycle5AdjGraph_adj_iff v3 v4).mpr (by decide)) (Fin.ext h)
    have h40 : (col v4).val ≠ (col v0).val := fun h =>
      col.valid ((cycle5AdjGraph_adj_iff v4 v0).mpr (by decide)) (Fin.ext h)
    have b0 := (col v0).isLt; have b1 := (col v1).isLt; have b2 := (col v2).isLt
    have b3 := (col v3).isLt; have b4 := (col v4).isLt
    omega⟩

private def k4Profile3 : Profile 3 (completeAdjGraph 4).n where
  counts := ![2, 1, 1]
  sum_counts := by decide

private def k3Coloring3 : (completeAdjGraph 3).toSimpleGraph.Coloring (Fin 3) :=
  SimpleGraph.Coloring.mk (fun v => v) fun {u v} hadj => (completeAdjGraph_adj_iff 3 u v).mp hadj

private def k3Profile3 : Profile 3 (completeAdjGraph 3).n where
  counts := ![1, 1, 1]
  sum_counts := by decide

private theorem k3Coloring3_hasProfile : ColoringHasProfile k3Coloring3 k3Profile3 := by
  rw [coloringHasProfile_iff]
  intro c
  fin_cases c <;> decide

private theorem profile_cast_counts {k n m : ℕ} (h : m = n) (p : Profile k n) (i : Fin k) :
    (Eq.mpr (congrArg (Profile k) h) p).counts i = p.counts i := by
  subst h; rfl

/-! ### Joint-hypothesis non-vacuity witnesses for all headline theorems -/

/-- Non-vacuity witness for `theorem_trimmed_subset_convolution` (`lem:construct`): on universe
`n = 4` with `a = b = 1`, `F₁ = {{0}, {1}}` and `F₂ = {{2}, {3}}` satisfy all input hypotheses and
produce a cardinality-2 set in `F₁ ⊛ F₂`. -/
theorem witness_trimmed_subset_convolution :
    ∃ x : TrimmedConvInput,
      x.n = 4 ∧ ValidTrimmedConvInput x ∧ x.F1.Nodup ∧ x.F2.Nodup ∧
      x.a ≤ x.n ∧ x.b ≤ x.n ∧
      ∃ S ∈ familyConv (toFamily x.n x.F1) (toFamily x.n x.F2), S.card = 2 := by
  let x : TrimmedConvInput :=
    { n := 4
      a := 1
      b := 1
      F1 := [[true, false, false, false], [false, true, false, false]]
      F2 := [[false, false, true, false], [false, false, false, true]] }
  have hF1_len : ∀ bs ∈ x.F1, bs.length = 4 := by
    intro bs hbs
    simp only [x, List.mem_cons, List.not_mem_nil, or_false] at hbs
    rcases hbs with rfl | rfl <;> rfl
  have hF2_len : ∀ bs ∈ x.F2, bs.length = 4 := by
    intro bs hbs
    simp only [x, List.mem_cons, List.not_mem_nil, or_false] at hbs
    rcases hbs with rfl | rfl <;> rfl
  refine ⟨x, rfl, ?_, by decide, by decide, by decide, by decide, ?_⟩
  · rw [validTrimmedConvInput_iff]
    constructor
    · intro bs hbs
      simp only [x, List.mem_cons, List.not_mem_nil, or_false] at hbs
      rcases hbs with rfl | rfl <;> exact ⟨rfl, by simp [bitWeight_cons, x]⟩
    · intro bs hbs
      simp only [x, List.mem_cons, List.not_mem_nil, or_false] at hbs
      rcases hbs with rfl | rfl <;> exact ⟨rfl, by simp [bitWeight_cons, x]⟩
  · refine ⟨({0, 2} : Finset (Fin 4)), ?_, by decide⟩
    rw [mem_familyConv_iff]
    refine ⟨{0}, ?_, {2}, ?_, by decide, by ext i; fin_cases i <;> decide⟩
    · rw [mem_toFamily_iff hF1_len]
      have h0 : bitsOfFinset ({0} : Finset (Fin 4)) = [true, false, false, false] := by
        have hs : setOfBits 4 [true, false, false, false] = ({0} : Finset (Fin 4)) := by
          ext i; rw [mem_setOfBits_iff]; fin_cases i <;> decide
        rw [← hs]
        exact bitsOfFinset_setOfBits (n := 4) (bs := [true, false, false, false]) rfl
      rw [h0]; simp [x]
    · rw [mem_toFamily_iff hF2_len]
      have h2 : bitsOfFinset ({2} : Finset (Fin 4)) = [false, false, true, false] := by
        have hs : setOfBits 4 [false, false, true, false] = ({2} : Finset (Fin 4)) := by
          ext i; rw [mem_setOfBits_iff]; fin_cases i <;> decide
        rw [← hs]
        exact bitsOfFinset_setOfBits (n := 4) (bs := [false, false, true, false]) rfl
      rw [h2]; simp [x]

/-- Non-vacuity witness for `theorem_zamir` (`thm:zamir`): the 2-regular 5-cycle `C_5` is
`(1 / 2, 2)`-bounded, giving both a concrete `yes`-instance (full 3-color lists) and a concrete
`no`-instance (2-color lists) of `kListColorPromise 3 2 (1 / 2)`. -/
theorem witness_zamir_yes_and_no :
    ∃ (x_yes x_no : KListColorInput 3),
      x_yes.G.n = 5 ∧ x_no.G.n = 5 ∧
      x_yes ∈ (kListColorPromise 3 2 (1 / 2)).yes ∧
      x_no ∈ (kListColorPromise 3 2 (1 / 2)).no := by
  have hdeg : ∀ v : Fin cycle5AdjGraph.n, cycle5AdjGraph.toSimpleGraph.degree v ≤ 2 := by
    intro v
    let a : Fin cycle5AdjGraph.n := ⟨(v.val + 1) % 5, Nat.mod_lt _ (by decide)⟩
    let b : Fin cycle5AdjGraph.n := ⟨(v.val + 4) % 5, Nat.mod_lt _ (by decide)⟩
    have hsub : cycle5AdjGraph.toSimpleGraph.neighborFinset v ⊆ ({a, b} : Finset _) := by
      intro u hu
      rw [SimpleGraph.mem_neighborFinset, cycle5AdjGraph_adj_iff] at hu
      rw [Finset.mem_insert, Finset.mem_singleton]
      have hv : v.val < 5 := v.isLt
      have hu' : u.val < 5 := u.isLt
      rcases hu with h1 | h2
      · left; exact Fin.ext h1.symm
      · right; apply Fin.ext; dsimp only [b]; omega
    calc cycle5AdjGraph.toSimpleGraph.degree v
        = (cycle5AdjGraph.toSimpleGraph.neighborFinset v).card :=
          (SimpleGraph.card_neighborFinset_eq_degree ..).symm
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  have hbd : IsAlphaDeltaBounded cycle5AdjGraph.toSimpleGraph (1 / 2) 2 := by
    rw [isAlphaDeltaBounded_iff]
    have hflt : (Finset.univ.filter fun v : Fin cycle5AdjGraph.n =>
        cycle5AdjGraph.toSimpleGraph.degree v ≤ 2) = Finset.univ :=
      Finset.filter_eq_self.mpr fun v _ => hdeg v
    rw [hflt, Finset.card_univ, Fintype.card_fin]
    change (1 / 2 : ℝ) * (5 : ℕ) ≤ (5 : ℕ)
    norm_num
  let x_yes : KListColorInput 3 :=
    { G := cycle5AdjGraph
      lists := List.replicate 5 [true, true, true]
      lists_length := rfl
      lists_width := fun l hl => by
        rw [List.mem_replicate] at hl; rw [hl.2]; rfl }
  let x_no : KListColorInput 3 :=
    { G := cycle5AdjGraph
      lists := List.replicate 5 [true, true, false]
      lists_length := rfl
      lists_width := fun l hl => by
        rw [List.mem_replicate] at hl; rw [hl.2]; rfl }
  refine ⟨x_yes, x_no, rfl, rfl, ⟨hbd, ?_⟩, ⟨hbd, ?_⟩⟩
  · generalize hinst : x_yes.toListColorInstance = inst
    rcases inst with ⟨G, ls⟩
    have hG : G = cycle5AdjGraph := by
      simpa [x_yes] using (congrArg ListColorInstance.G hinst).symm.trans
        (KListColorInput.toListColorInstance_G x_yes)
    have hL : ls = List.replicate 5 [true, true, true] := by
      simpa [x_yes] using (congrArg ListColorInstance.lists hinst).symm.trans
        (KListColorInput.toListColorInstance_lists x_yes)
    subst hG; subst hL
    rw [hasListColoringAdj_iff, hasListColoring_iff]
    refine ⟨cycle5Coloring3, fun u => ?_⟩
    rw [mem_colorListOf_iff]
    have hu : u.val < 5 := u.isLt
    change ((List.replicate 5 [true, true, true]).getD u.val []).getD
      (cycle5Coloring3 u).val false = true
    rw [List.getD_eq_getElem _ [] (by simp [hu]), List.getElem_replicate]
    fin_cases u <;> decide
  · generalize hinst : x_no.toListColorInstance = inst
    rcases inst with ⟨G, ls⟩
    have hG : G = cycle5AdjGraph := by
      simpa [x_no] using (congrArg ListColorInstance.G hinst).symm.trans
        (KListColorInput.toListColorInstance_G x_no)
    have hL : ls = List.replicate 5 [true, true, false] := by
      simpa [x_no] using (congrArg ListColorInstance.lists hinst).symm.trans
        (KListColorInput.toListColorInstance_lists x_no)
    subst hG; subst hL
    rw [hasListColoringAdj_iff, hasListColoring_iff]
    rintro ⟨col, hcol⟩
    have hlt2 : ∀ u : Fin cycle5AdjGraph.n, (col u).val < 2 := by
      intro u
      have hu := (mem_colorListOf_iff (k := 3)
        (inst := ⟨cycle5AdjGraph, List.replicate 5 [true, true, false]⟩)
        (u := u) (c := col u)).mp (hcol u)
      change ((List.replicate 5 [true, true, false]).getD u.val []).getD
        (col u).val false = true at hu
      have hu_lt : u.val < 5 := u.isLt
      rw [List.getD_eq_getElem _ [] (by simp [hu_lt]), List.getElem_replicate] at hu
      have hcu_lt : (col u).val < 3 := (col u).isLt
      interval_cases hval : (col u).val
      · omega
      · omega
      · simp at hu
    exact not_colorable_C5_2.false
      (SimpleGraph.Coloring.mk (fun u => ⟨(col u).val, hlt2 u⟩) fun {u v} hadj => by
        intro heq
        exact col.valid hadj (Fin.ext (congrArg (Fin.val (n := 2)) heq)))

/-- Non-vacuity witness for `lemma_forcing` (`lem:forcing`): on `C_5` with 3-color profile
`(2, 2, 1)` and `η = 1 / 6 ∈ (0, 1 / 2)`, palette `R = {2}` is `η`-good and `{4}` is realizably
constrained to `R`. -/
theorem witness_forcing_eta_good :
    ∃ x : ForcingQueryInput 3,
      x.G.n = 5 ∧ x.A.Nonempty ∧ x.R.Nonempty ∧
      x.p.IsEtaGood ((1 / 6 : ℚ) : ℝ) x.R ∧
      HasConstrainedProfileColoring x.G.toSimpleGraph x.p x.A x.R := by
  let v4 : Fin cycle5AdjGraph.n := ⟨4, by decide⟩
  let x : ForcingQueryInput 3 :=
    { G := cycle5AdjGraph
      p := cycle5Profile3
      A := {v4}
      R := {2} }
  refine ⟨x, rfl, Finset.singleton_nonempty _, Finset.singleton_nonempty _, ?_, ?_⟩
  · rw [Profile.isEtaGood_iff, Profile.paletteMass_eq_div, Profile.paletteCount_eq]
    have hc : ∑ i ∈ x.R, x.p.counts i = 1 := by decide
    rw [hc]; change ((1 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) ≤ 1 / 2 - ((1 / 6 : ℚ) : ℝ)
    norm_num
  · rw [hasConstrainedProfileColoring_iff]
    refine ⟨cycle5Coloring3, cycle5Coloring3_hasProfile, fun v hv => ?_⟩
    rw [Finset.mem_singleton] at hv
    subst hv
    decide

/-- Non-vacuity witness for `lemma_degen` (`lem:degen`): for `(k, d, c, η) = (3, 2, 1, 1 / 6)`,
the triangle `K_3` with profile `(1, 1, 1)` lies in `(degenPromise 3 2 1 (1 / 6)).yes` (all 3
vertices are mostly-light), and `K_4` with profile `(2, 1, 1)` lies in
`(degenPromise 3 2 1 (1 / 6)).no`. -/
theorem witness_degen_yes_and_no :
    ∃ (x_yes x_no : ProfileInput 3),
      x_yes.G.n = 3 ∧ x_no.G.n = 4 ∧
      x_yes ∈ (degenPromise 3 2 1 (1 / 6)).yes ∧
      x_no ∈ (degenPromise 3 2 1 (1 / 6)).no := by
  classical
  let x_yes : ProfileInput 3 := ⟨completeAdjGraph 3, k3Profile3⟩
  let x_no : ProfileInput 3 := ⟨completeAdjGraph 4, k4Profile3⟩
  refine ⟨x_yes, x_no, rfl, rfl, ?_, ?_⟩
  · rw [mem_degenPromise_yes]
    refine ⟨k3Coloring3, k3Coloring3_hasProfile, ?_⟩
    have hall : ∀ v : Fin x_yes.G.n,
        IsMostlyLightVertex x_yes.G.toSimpleGraph
          (by simpa [Fintype.card_fin] using x_yes.p) k3Coloring3 2 1 (1 / 6) v := by
      intro v
      let r : Fin 3 := ⟨(v.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
      refine ⟨?_, {r}, ?_, ?_⟩
      · have hnbr : x_yes.G.toSimpleGraph.neighborFinset v = Finset.univ.erase v := by
          ext u
          rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase,
            completeAdjGraph_adj_iff 3 v u]
          exact ⟨fun h => ⟨h.symm, Finset.mem_univ _⟩, fun ⟨h, _⟩ => h.symm⟩
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        decide
      · rw [Profile.isEtaGood_iff, Profile.paletteMass_eq_div, Profile.paletteCount_eq,
          Finset.sum_singleton, profile_cast_counts (Fintype.card_fin x_yes.G.n) x_yes.p r]
        have hc : x_yes.p.counts r = 1 := by fin_cases v <;> decide
        rw [hc, Fintype.card_fin]
        change ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) ≤ 1 / 2 - 1 / 6
        norm_num
      · let w : Fin x_yes.G.n := ⟨(v.val + 2) % 3, Nat.mod_lt _ (by decide)⟩
        have hsub : ((x_yes.G.toSimpleGraph.neighborFinset v).filter fun u =>
            k3Coloring3 u ∉ ({r} : Finset (Fin 3))) ⊆ {w} := by
          intro u hu
          rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset, completeAdjGraph_adj_iff 3 v u,
            Finset.mem_singleton] at hu
          rw [Finset.mem_singleton]
          have hvu : v.val ≠ u.val := fun h => hu.1 (Fin.ext h)
          have hur : u.val ≠ (v.val + 1) % 3 := fun h => hu.2 (Fin.ext h)
          have hv : v.val < 3 := v.isLt
          have hu' : u.val < 3 := u.isLt
          apply Fin.ext
          change u.val = (v.val + 2) % 3
          omega
        exact (Finset.card_le_card hsub).trans (by simp)
    have hflt : mostlyLightFinset x_yes.G.toSimpleGraph
        (by simpa [Fintype.card_fin] using x_yes.p) k3Coloring3 2 1 (1 / 6) = Finset.univ := by
      ext v
      rw [mem_mostlyLightFinset_iff]
      exact iff_of_true (hall v) (Finset.mem_univ v)
    rw [hflt, Finset.card_univ, Fintype.card_fin]
    change (15 : ℝ) / 16 * (3 : ℕ) ≤ (3 : ℕ)
    norm_num
  · rw [mem_degenPromise_no]
    exact not_colorable_K4_3

/-- Non-vacuity witness for `lemma_averaging` (`lem:averaging`): concrete non-degenerate
distributions `p = (1 / 2, 1 / 4, 1 / 4)` and `u = (0, 1 / 2, 1 / 2)` on `D = {1, 2} ⊂ Fin 3`
satisfying all joint hypotheses at `k = 3`, `η = 1 / 12`. -/
theorem witness_lemma_averaging :
    ∃ (p u : Fin 3 → ℝ) (D : Finset (Fin 3)),
      (1 / 12 : ℝ) ≤ 1 / (6 * ((3 : ℝ) - 1)) ∧
      ∑ i, p i = 1 ∧ D.Nonempty ∧
      0 < ∑ i ∈ D, p i ∧ ∑ i ∈ D, p i < 1 / 2 + 1 / 12 ∧
      (∀ i ∈ D, 0 ≤ u i) ∧ ∑ i ∈ D, u i = 1 := by
  let p : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
  let u : Fin 3 → ℝ := ![0, 1 / 2, 1 / 2]
  let D : Finset (Fin 3) := {1, 2}
  refine ⟨p, u, D, by norm_num, ?_, by decide, ?_, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_three]; simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]; norm_num
  · simp only [D, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), p,
      Matrix.cons_val_one, Matrix.cons_val_two]; norm_num
  · simp only [D, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), p,
      Matrix.cons_val_one, Matrix.cons_val_two]; norm_num
  · intro i hi
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp [u]
  · simp only [D, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), u,
      Matrix.cons_val_one, Matrix.cons_val_two]; norm_num

/-- Non-vacuity witness for `theorem_main` (`thm:main`): `C_5` with profile `(2, 2, 1)` lies in
`(profileColorPromise 3).yes`, and `K_4` with profile `(2, 1, 1)` lies in
`(profileColorPromise 3).no`. -/
theorem witness_profileColorPromise_yes_and_no :
    ∃ (x_yes x_no : ProfileInput 3),
      x_yes.G.n = 5 ∧ x_no.G.n = 4 ∧
      x_yes ∈ (profileColorPromise 3).yes ∧
      x_no ∈ (profileColorPromise 3).no :=
  ⟨⟨cycle5AdjGraph, cycle5Profile3⟩, ⟨completeAdjGraph 4, k4Profile3⟩, rfl, rfl,
    mem_profileColorPromise_yes.mpr
      (hasProfileColoring_iff.mpr ⟨cycle5Coloring3, cycle5Coloring3_hasProfile⟩),
    mem_profileColorPromise_no.mpr not_colorable_K4_3⟩

/-- Non-vacuity witness for `theorem_fin_adj` and `theorem_fin` (`thm:fin`): concrete `C_5` yes-
and `K_4` no-instances in both `AdjGraph.KColoringAdj 3` and upstream
`Cslib.Complexity.KColoring 3`. -/
theorem witness_KColoring_yes_and_no :
    ∃ (G_yes G_no : AdjGraph) (H_yes H_no : Graph),
      G_yes.n = 5 ∧ G_no.n = 4 ∧
      G_yes ∈ AdjGraph.KColoringAdj 3 ∧ G_no ∉ AdjGraph.KColoringAdj 3 ∧
      H_yes.vertices.toFinset.card = 5 ∧ H_no.vertices.toFinset.card = 4 ∧
      H_yes ∈ KColoring 3 ∧ H_no ∉ KColoring 3 := by
  let H_yes : Graph :=
    { vertices := [0, 1, 2, 3, 4]
      edges := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)] }
  let H_no : Graph :=
    { vertices := [0, 1, 2, 3]
      edges := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] }
  refine ⟨cycle5AdjGraph, completeAdjGraph 4, H_yes, H_no, rfl, rfl,
    AdjGraph.mem_KColoringAdj_iff.mpr ⟨cycle5Coloring3⟩,
    fun h => not_colorable_K4_3.false (AdjGraph.mem_KColoringAdj_iff.mp h).some,
    by decide, by decide, ?_, ?_⟩
  · rw [mem_KColoring_iff]
    refine ⟨fun v => match v with | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | _ => 2,
      fun v hv => by
        simp only [H_yes, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl <;> decide,
      fun u hu v hv hadj => by
        rw [Graph.toSimpleGraph_adj] at hadj
        simp only [H_yes, List.mem_cons, List.not_mem_nil, or_false] at hu hv hadj
        rcases hu with rfl | rfl | rfl | rfl | rfl <;>
          rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp_all⟩
  · rw [mem_KColoring_iff]
    rintro ⟨c, hc, hadj⟩
    have hlt : ∀ v ∈ ([0, 1, 2, 3] : List ℕ), c v < 3 := fun v hv => hc v hv
    have h01 : c 0 ≠ c 1 := hadj 0 (by simp [H_no]) 1 (by simp [H_no])
      (Graph.toSimpleGraph_adj.mpr ⟨by decide, Or.inl (by simp [H_no])⟩)
    have h02 : c 0 ≠ c 2 := hadj 0 (by simp [H_no]) 2 (by simp [H_no])
      (Graph.toSimpleGraph_adj.mpr ⟨by decide, Or.inl (by simp [H_no])⟩)
    have h03 : c 0 ≠ c 3 := hadj 0 (by simp [H_no]) 3 (by simp [H_no])
      (Graph.toSimpleGraph_adj.mpr ⟨by decide, Or.inl (by simp [H_no])⟩)
    have h12 : c 1 ≠ c 2 := hadj 1 (by simp [H_no]) 2 (by simp [H_no])
      (Graph.toSimpleGraph_adj.mpr ⟨by decide, Or.inl (by simp [H_no])⟩)
    have h13 : c 1 ≠ c 3 := hadj 1 (by simp [H_no]) 3 (by simp [H_no])
      (Graph.toSimpleGraph_adj.mpr ⟨by decide, Or.inl (by simp [H_no])⟩)
    have h23 : c 2 ≠ c 3 := hadj 2 (by simp [H_no]) 3 (by simp [H_no])
      (Graph.toSimpleGraph_adj.mpr ⟨by decide, Or.inl (by simp [H_no])⟩)
    have h0 := hlt 0 (by simp); have h1 := hlt 1 (by simp)
    have h2 := hlt 2 (by simp); have h3 := hlt 3 (by simp)
    omega

end Papers.arxiv_2607_27159
