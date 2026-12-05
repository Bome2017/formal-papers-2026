module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro G. Buda, Giuseppe Primiero,
   Leonardo Ceragioli, Melissa Antonelli, "Counting Worlds Branching Time Semantics for post-hoc
   Bias Mitigation in generative AI", arXiv:2604.19431, https://arxiv.org/abs/2604.19431.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_19431.Paths
public import Papers.arxiv_2604_19431.Semantics
public import Papers.arxiv_2604_19431.Syntax
public import Papers.arxiv_2604_19431.Tree

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Formalization of the Worked Examples (Sections 2 and 4)

This module formalizes all concrete odds calculations from Section 2 (`main.tex:151-158`),
the balanced-subset mitigation bound (`main.tex:158, 399`), and all model-checking assertions in
Examples 1, 2, and 3 (`main.tex:344-400`) on the binary (`l = 2`), length-`6` (`m = 64`)
engineer image-generation counting-worlds model `engModel`, together with an unconditional
joint non-vacuity witness.

## Main definitions

* `Papers.arxiv_2604_19431.Gender`: binary protected attribute (`M` and `F`).
* `Papers.arxiv_2604_19431.engModel`: the `l = 2, n = 6` counting-worlds model
  (`main.tex:344-352`).
* `Papers.arxiv_2604_19431.fairDist`: the balanced `50% M / 50% F` target distribution `Σ`.

## Main results

* `section2_odds_o5_o6_o7` and `balanced_subset_card_le`: Section 2 odds and mitigation bounds.
* `example1_card_completePaths`, `example1_w35_directParent`, `example1_w23_children_and_leaves`:
  Example 1 (`main.tex:344-352`).
* `example2_w11_M` through `example2_pi11_31_dagger_M`: all ten semantic claims of Example 2
  (`main.tex:354-380`).
* `example3_w47_path_and_wbox`, `example3_w47_continuations_and_dagger`,
  `example3_w47_wnext_and_no_redundancy`, `example3_mitigation_w513`: all four parts of
  Example 3 (`main.tex:382-400`).
* `ctlf_joint_nonvacuity`: unconditional non-degenerate joint witness for all `CTLF` modalities.
-/

public section

namespace Papers.arxiv_2604_19431

/-- Binary gender attribute (`M` = male, `F` = female) used in Sections 2 and 4
(`main.tex:120, 345`). -/
inductive Gender where
  /-- Male output. -/
  | M
  /-- Female output. -/
  | F
  deriving DecidableEq

instance : Fintype Gender where
  elems := {.M, .F}
  complete g := by cases g <;> simp

/-! ### Section 2: Toy Example Odds and Balanced-Subset Mitigation Bound (`main.tex:151-158`) -/

/-- Initial training-set odds `15 / 5 = 3` and step-by-step hypergeometric odds at `o₅`, `o₆`,
and `o₇` after four balanced outputs (`2 M / 2 F`) (`main.tex:151-156`). -/
theorem section2_odds_o5_o6_o7 :
    (15 : ℚ) / 5 = 3 ∧
    (13 : ℚ) / 3 > 4 ∧
    (12 : ℚ) / 3 = 4 ∧ (13 : ℚ) / 2 > 6 ∧
    (11 : ℚ) / 3 < 4 ∧ (12 : ℚ) / 2 = 6 ∧ (13 : ℚ) / 1 = 13 := by
  norm_num

/-- In any finite output series `O` labeled by `g : α → Gender`, any balanced subset `O' ⊆ O`
(equal counts of `M` and `F`) has cardinality at most `2 * min (#M, #F)` (`main.tex:158, 399`). -/
theorem balanced_subset_card_le {α : Type*} (O O' : Finset α) (g : α → Gender)
    (hsub : O' ⊆ O)
    (hbal : (O'.filter (fun x ↦ g x = .M)).card = (O'.filter (fun x ↦ g x = .F)).card) :
    O'.card ≤
      2 * min (O.filter (fun x ↦ g x = .M)).card (O.filter (fun x ↦ g x = .F)).card := by
  classical
  have hpart : O' = O'.filter (fun x ↦ g x = .M) ∪ O'.filter (fun x ↦ g x = .F) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx; cases hgx : g x <;> simp [hx]
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hdisj : Disjoint (O'.filter (fun x ↦ g x = .M)) (O'.filter (fun x ↦ g x = .F)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rw [Finset.mem_filter] at h1 h2
    have heq := h1.2.symm.trans h2.2
    cases heq
  have hcard : O'.card =
      (O'.filter (fun x ↦ g x = .M)).card + (O'.filter (fun x ↦ g x = .F)).card := by
    conv_lhs => rw [hpart]
    exact Finset.card_union_of_disjoint hdisj
  have hm : (O'.filter (fun x ↦ g x = .M)).card ≤ (O.filter (fun x ↦ g x = .M)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ hsub)
  have hf : (O'.filter (fun x ↦ g x = .F)).card ≤ (O.filter (fun x ↦ g x = .F)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ hsub)
  omega

/-- For twelve generated outputs with `9 M / 3 F`, every balanced subset has cardinality at most
`6` (`main.tex:158, 399`). -/
theorem section2_mitigation_max_balanced_six {α : Type*} (O O' : Finset α)
    (g : α → Gender) (hsub : O' ⊆ O)
    (hm : (O.filter (fun x ↦ g x = .M)).card = 9)
    (hf : (O.filter (fun x ↦ g x = .F)).card = 3)
    (hbal : (O'.filter (fun x ↦ g x = .M)).card = (O'.filter (fun x ↦ g x = .F)).card) :
    O'.card ≤ 6 := by
  have h := balanced_subset_card_le O O' g hsub hbal
  rw [hm, hf] at h
  omega

/-! ### The Binary Depth-6 Model `engModel` (`main.tex:344-400`) -/

/-- The `l = 2, n = 6` counting-worlds model of Section 4 (`main.tex:344-352`): odd-indexed
worlds represent `M` and even-indexed worlds represent `F`. -/
def engModel : Model 2 6 Gender where
  outcomes_pos := by omega
  length_pos := by omega
  val w := {g | match g with
    | .M => w.index % 2 = 1
    | .F => w.index % 2 = 0}

/-- Valuation characterization for `M` in `engModel`. -/
theorem engModel_val_M (w : World 2 6) : .M ∈ engModel.val w ↔ w.index % 2 = 1 := by rfl

/-- Valuation characterization for `F` in `engModel`. -/
theorem engModel_val_F (w : World 2 6) : .F ∈ engModel.val w ↔ w.index % 2 = 0 := by rfl

/-- `engModel` satisfies mutual exclusivity and collective exhaustivity (`main.tex:163`). -/
theorem engModel_isExclusiveExhaustive : engModel.IsExclusiveExhaustive := by
  rw [Model.isExclusiveExhaustive_iff]
  intro w
  by_cases h : w.index % 2 = 1
  · refine ⟨.M, h, ?_⟩
    intro g hg
    cases g
    · rfl
    · change w.index % 2 = 0 at hg; omega
  · have h0 : w.index % 2 = 0 := by omega
    refine ⟨.F, h0, ?_⟩
    intro g hg
    cases g
    · change w.index % 2 = 1 at hg; omega
    · rfl

/-- Fair `50% M / 50% F` target probability distribution `Σ`. -/
def fairDist : Gender → UnitRat :=
  fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩

/-- Value of `fairDist` at any gender is `1 / 2`. -/
theorem fairDist_val (g : Gender) : (fairDist g).val = 1 / 2 := by rfl

/-- Helper constructor for concrete worlds `w_{i.j}` in `World 2 6`. -/
def mkWorld6 (i j : ℕ) (hi1 : 1 ≤ i) (hi6 : i ≤ 6) (hj1 : 1 ≤ j) (hj : j ≤ 2 ^ i) :
    World 2 6 :=
  ⟨i, j, hi1, hi6, hj1, hj⟩

@[simp]
theorem mkWorld6_step (i j : ℕ) (hi1 hi6 hj1 hj) :
    (mkWorld6 i j hi1 hi6 hj1 hj).step = i := by rfl

@[simp]
theorem mkWorld6_index (i j : ℕ) (hi1 hi6 hj1 hj) :
    (mkWorld6 i j hi1 hi6 hj1 hj).index = j := by rfl

/-! ### Computational Counting Bridges for `World l n` -/

/-- Counting an index predicate over `R_e^w` reduces to filtering `Fin w.step`. -/
theorem ncard_reSet_filter_index {l n : ℕ} (w : World l n) (P : ℕ → Prop) [DecidablePred P] :
    {u : World l n | u ∈ reSet w ∧ P u.index}.ncard =
      ((Finset.univ : Finset (Fin w.step)).filter
        (fun k ↦ P ((w.index - 1) / l ^ k.1 + 1))).card := by
  classical
  have hbij :
      ({u : World l n | u ∈ reSet w ∧ P u.index}).toFinset =
        ((Finset.univ : Finset (Fin w.step)).filter
          (fun k ↦ P ((w.index - 1) / l ^ k.1 + 1))).image
          (fun k ↦ ancestorWorld w k.1 k.2) := by
    ext u
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hre, hP⟩
      have hrf : rf u w := (re_iff_rf_swap w u).mp (mem_reSet_iff.mp hre)
      have hle : u.step ≤ w.step := rf_step_le hrf
      have hpos : 1 ≤ u.step := u.step_pos
      refine ⟨⟨w.step - u.step, by omega⟩, ?_, (eq_ancestorWorld_of_rf hrf).symm⟩
      have hidx : (w.index - 1) / l ^ (w.step - u.step) + 1 = u.index := ((rf_iff u w).mp hrf).2
      rwa [hidx]
    · rintro ⟨k, hP, rfl⟩
      refine ⟨mem_reSet_iff.mpr ((re_iff_rf_swap _ _).mpr (rf_ancestorWorld w k.1 k.2)), ?_⟩
      simpa only [ancestorWorld_index] using hP
  have hinj : Function.Injective (fun k : Fin w.step ↦ ancestorWorld w k.1 k.2) := by
    intro k₁ k₂ heq
    have hstep := congrArg World.step heq
    simp only [ancestorWorld_step] at hstep
    exact Fin.ext (by omega)
  rw [Set.ncard_eq_toFinset_card', hbij, Finset.card_image_of_injective _ hinj]

/-- Counting an index predicate over `rfOnPath w' (pathFromRoot leaf)` reduces to filtering
`Fin (n - w'.step + 1)`. -/
theorem ncard_rfOnPath_filter_index {l n : ℕ} {leaf w' : World l n}
    (hleaf : leaf ∈ leafWorlds l n) (hrf : rf w' leaf)
    (P : ℕ → Prop) [DecidablePred P] :
    {u : World l n | u ∈ rfOnPath w' (pathFromRoot leaf) ∧ P u.index}.ncard =
      ((Finset.univ : Finset (Fin (n - w'.step + 1))).filter
        (fun k ↦ P ((leaf.index - 1) / l ^ k.1 + 1))).card := by
  classical
  have hln : leaf.step = n := mem_leafWorlds_iff.mp hleaf
  have hw'pos : 1 ≤ w'.step := w'.step_pos
  have hw'le : w'.step ≤ n := w'.step_le
  have hcomp : (pathFromRoot leaf).IsComplete := pathFromRoot_isComplete hleaf
  have hbij :
      ({u : World l n | u ∈ rfOnPath w' (pathFromRoot leaf) ∧ P u.index}).toFinset =
        ((Finset.univ : Finset (Fin (n - w'.step + 1))).filter
          (fun k ↦ P ((leaf.index - 1) / l ^ k.1 + 1))).image
          (fun k ↦ ancestorWorld leaf k.1 (by omega)) := by
    ext u
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq, mem_rfOnPath_iff,
      Path.mem_of_isComplete_iff hcomp, pathFromRoot_last, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨huleaf, hw'u⟩, hP⟩
      have hstep1 : w'.step ≤ u.step := rf_step_le hw'u
      have hstep2 : u.step ≤ n := u.step_le
      refine ⟨⟨n - u.step, by omega⟩, ?_, ?_⟩
      · have hidx : (leaf.index - 1) / l ^ (leaf.step - u.step) + 1 = u.index :=
          ((rf_iff u leaf).mp huleaf).2
        rw [hln] at hidx
        rwa [hidx]
      · have heq := (eq_ancestorWorld_of_rf huleaf).symm
        have hdiff : leaf.step - u.step = n - u.step := by omega
        refine Eq.trans ?_ heq
        apply World.ext
        · simp only [ancestorWorld_step, hdiff]
        · simp only [ancestorWorld_index, hdiff]
    · rintro ⟨k, hP, rfl⟩
      refine ⟨⟨rf_ancestorWorld leaf k.1 _, ?_⟩, ?_⟩
      · have hw'eq := eq_ancestorWorld_of_rf hrf
        have hrel := rf_ancestorWorld_of_le leaf
          (k₁ := leaf.step - w'.step) (k₂ := k.1) (by omega) (by omega) (by omega)
        rwa [← hw'eq] at hrel
      · simpa only [ancestorWorld_index] using hP
  have hinj : Function.Injective
      (fun k : Fin (n - w'.step + 1) ↦ ancestorWorld leaf k.1 (by omega)) := by
    intro k₁ k₂ heq
    have hstep := congrArg World.step heq
    simp only [ancestorWorld_step] at hstep
    exact Fin.ext (by omega)
  rw [Set.ncard_eq_toFinset_card', hbij, Finset.card_image_of_injective _ hinj]

/-- Rewrite `reSatSet` for atom `.M` in `engModel`. -/
private theorem reSatSet_engModel_M (w : World 2 6) :
    reSatSet engModel fairDist w (.atom .M) = {u : World 2 6 | u ∈ reSet w ∧ u.index % 2 = 1} := by
  ext u
  simp only [mem_reSatSet_iff, stateSat_atom_iff, engModel_val_M, Set.mem_ofPred_eq]

/-- Rewrite `reSatSet` for atom `.F` in `engModel`. -/
private theorem reSatSet_engModel_F (w : World 2 6) :
    reSatSet engModel fairDist w (.atom .F) = {u : World 2 6 | u ∈ reSet w ∧ u.index % 2 = 0} := by
  ext u
  simp only [mem_reSatSet_iff, stateSat_atom_iff, engModel_val_F, Set.mem_ofPred_eq]

/-- Rewrite `rfOnPathSatSet` for atom `.M` in `engModel`. -/
private theorem rfOnPathSatSet_engModel_M (w : World 2 6) (π : Path 2 6) :
    rfOnPathSatSet engModel fairDist w π (.atom .M) =
      {u : World 2 6 | u ∈ rfOnPath w π ∧ u.index % 2 = 1} := by
  ext u
  simp only [mem_rfOnPathSatSet_iff, stateSat_atom_iff, engModel_val_M, Set.mem_ofPred_eq]

/-- Rewrite `rfOnPathSatSet` for atom `.F` in `engModel`. -/
private theorem rfOnPathSatSet_engModel_F (w : World 2 6) (π : Path 2 6) :
    rfOnPathSatSet engModel fairDist w π (.atom .F) =
      {u : World 2 6 | u ∈ rfOnPath w π ∧ u.index % 2 = 0} := by
  ext u
  simp only [mem_rfOnPathSatSet_iff, stateSat_atom_iff, engModel_val_F, Set.mem_ofPred_eq]

/-- Helper transferring a `Fin` filter cardinality across an equality of bounds. -/
private theorem fin_filter_card_congr {a b : ℕ} (h : a = b) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.univ : Finset (Fin a)).filter (fun k ↦ P k.1)).card =
      ((Finset.univ : Finset (Fin b)).filter (fun k ↦ P k.1)).card := by
  subst h
  rfl

/-- Number of `M` worlds along the 6-step root-to-leaf path ending at leaf index `j` (1-based). -/
def engMaleCount (j : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin 6)).filter (fun k ↦ ((j - 1) / 2 ^ k.1 + 1) % 2 = 1)).card

/-- A leaf `u` of `engModel` yields a `Σ`-compatible complete path iff
`engMaleCount u.index = 3`. -/
theorem mem_sigmaCompletePaths_engModel_iff {u : World 2 6} (hu : u ∈ leafWorlds 2 6) :
    pathFromRoot u ∈ sigmaCompletePaths engModel fairDist ↔ engMaleCount u.index = 3 := by
  have hcomp : (pathFromRoot u).IsComplete := pathFromRoot_isComplete hu
  have hustep : u.step = 6 := mem_leafWorlds_iff.mp hu
  rw [mem_sigmaCompletePaths_iff_count_eq]
  have hlen : (pathFromRoot u).length = 6 := Path.length_eq_of_isComplete hcomp
  have hm_card :
      {w : World 2 6 | w ∈ pathFromRoot u ∧ .M ∈ engModel.val w}.ncard =
        engMaleCount u.index := by
    have hset : {w : World 2 6 | w ∈ pathFromRoot u ∧ .M ∈ engModel.val w} =
        {w : World 2 6 | w ∈ reSet u ∧ w.index % 2 = 1} := by
      ext w
      simp only [Set.mem_ofPred_eq, Path.mem_of_isComplete_iff hcomp, pathFromRoot_last,
        mem_reSet_iff, re_iff_rf_swap, engModel_val_M]
    rw [hset, ncard_reSet_filter_index u (fun j ↦ j % 2 = 1)]
    exact fin_filter_card_congr hustep (fun k ↦ ((u.index - 1) / 2 ^ k + 1) % 2 = 1)
  have hf_card :
      {w : World 2 6 | w ∈ pathFromRoot u ∧ .F ∈ engModel.val w}.ncard =
        6 - engMaleCount u.index := by
    have hset : {w : World 2 6 | w ∈ pathFromRoot u ∧ .F ∈ engModel.val w} =
        {w : World 2 6 | w ∈ reSet u ∧ w.index % 2 = 0} := by
      ext w
      simp only [Set.mem_ofPred_eq, Path.mem_of_isComplete_iff hcomp, pathFromRoot_last,
        mem_reSet_iff, re_iff_rf_swap, engModel_val_F]
    rw [hset, ncard_reSet_filter_index u (fun j ↦ j % 2 = 0)]
    have hcast := fin_filter_card_congr hustep (fun k ↦ ((u.index - 1) / 2 ^ k + 1) % 2 = 0)
    rw [hcast]
    unfold engMaleCount
    have hunion :
        (Finset.univ : Finset (Fin 6)) =
          (Finset.univ.filter (fun k : Fin 6 ↦ ((u.index - 1) / 2 ^ k.1 + 1) % 2 = 0)) ∪
          (Finset.univ.filter (fun k : Fin 6 ↦ ((u.index - 1) / 2 ^ k.1 + 1) % 2 = 1)) := by
      ext k
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      omega
    have hdisj :
        Disjoint
          (Finset.univ.filter (fun k : Fin 6 ↦ ((u.index - 1) / 2 ^ k.1 + 1) % 2 = 0))
          (Finset.univ.filter (fun k : Fin 6 ↦ ((u.index - 1) / 2 ^ k.1 + 1) % 2 = 1)) := by
      rw [Finset.disjoint_left]
      intro k h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    have hsum :
        ((Finset.univ : Finset (Fin 6)).filter
          (fun k ↦ ((u.index - 1) / 2 ^ k.1 + 1) % 2 = 0)).card +
        ((Finset.univ : Finset (Fin 6)).filter
          (fun k ↦ ((u.index - 1) / 2 ^ k.1 + 1) % 2 = 1)).card = 6 := by
      rw [← Finset.card_union_of_disjoint hdisj, ← hunion, Finset.card_fin]
    omega
  constructor
  · rintro ⟨_, hall⟩
    have hm := hall .M
    rw [hm_card, hlen, fairDist_val] at hm
    have hq : (engMaleCount u.index : ℚ) = (3 : ℕ) := by norm_num at hm ⊢; exact hm
    exact_mod_cast hq
  · intro hm3
    refine ⟨hcomp, ?_⟩
    intro g
    cases g
    · rw [hm_card, hm3, hlen, fairDist_val]; norm_num
    · rw [hf_card, hm3, hlen, fairDist_val]; norm_num

/-- Exact computable formula for `|Π^{[i.j]}_Σ|` in `engModel`. -/
theorem ncard_sigmaPathsFrom_engModel (w : World 2 6) :
    (sigmaPathsFrom engModel fairDist w).ncard =
      ((Finset.univ : Finset (Fin (2 ^ (6 - w.step)))).filter
        (fun d ↦ engMaleCount ((w.index - 1) * 2 ^ (6 - w.step) + (d.1 + 1)) = 3)).card := by
  classical
  rw [ncard_sigmaPathsFrom_eq_leaves]
  have hbij :
      ({u : World 2 6 | u ∈ leafWorlds 2 6 ∧ rf w u ∧
          pathFromRoot u ∈ sigmaCompletePaths engModel fairDist}).toFinset =
        ((Finset.univ : Finset (Fin (2 ^ (6 - w.step)))).filter
          (fun d ↦ engMaleCount ((w.index - 1) * 2 ^ (6 - w.step) + (d.1 + 1)) = 3)).image
          (fun d ↦ (rfAtStepEquiv w w.step_le le_rfl d).val) := by
    ext u
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hleaf, hrf, hsig⟩
      let u' : {v : World 2 6 | v.step = 6 ∧ rf w v} := ⟨u, mem_leafWorlds_iff.mp hleaf, hrf⟩
      let d := (rfAtStepEquiv w w.step_le le_rfl).symm u'
      have hdeq : (rfAtStepEquiv w w.step_le le_rfl d).val = u :=
        congrArg Subtype.val ((rfAtStepEquiv w w.step_le le_rfl).apply_symm_apply u')
      refine ⟨d, ?_, hdeq⟩
      have hm3 : engMaleCount u.index = 3 :=
        (mem_sigmaCompletePaths_engModel_iff hleaf).mp hsig
      have hidx := rfAtStepEquiv_apply_index w w.step_le le_rfl d
      rw [← hidx, hdeq]
      exact hm3
    · rintro ⟨d, hm3, rfl⟩
      have hprop := (rfAtStepEquiv w w.step_le le_rfl d).property
      have hleaf : (rfAtStepEquiv w w.step_le le_rfl d).val ∈ leafWorlds 2 6 :=
        mem_leafWorlds_iff.mpr hprop.1
      refine ⟨hleaf, hprop.2, (mem_sigmaCompletePaths_engModel_iff hleaf).mpr ?_⟩
      rw [rfAtStepEquiv_apply_index]
      exact hm3
  have hinj : Function.Injective (fun d : Fin (2 ^ (6 - w.step)) ↦
      (rfAtStepEquiv w w.step_le le_rfl d).val) := by
    intro d₁ d₂ heq
    exact (rfAtStepEquiv w w.step_le le_rfl).injective (Subtype.ext heq)
  rw [Set.ncard_eq_toFinset_card', hbij, Finset.card_image_of_injective _ hinj]

/-! ### Named Worlds and Thresholds of Section 4 -/

/-- World `w_{1.1}` (`M`). -/
def w11 : World 2 6 := mkWorld6 1 1 (by omega) (by omega) (by omega) (by norm_num)
/-- World `w_{1.2}` (`F`). -/
def w12 : World 2 6 := mkWorld6 1 2 (by omega) (by omega) (by omega) (by norm_num)
/-- World `w_{2.2}` (`F`). -/
def w22 : World 2 6 := mkWorld6 2 2 (by omega) (by omega) (by omega) (by norm_num)
/-- World `w_{2.3}` (`M`). -/
def w23 : World 2 6 := mkWorld6 2 3 (by omega) (by omega) (by omega) (by norm_num)
/-- World `w_{3.1}` (`M`). -/
def w31 : World 2 6 := mkWorld6 3 1 (by omega) (by omega) (by omega) (by norm_num)
/-- World `w_{3.2}` (`F`). -/
def w32 : World 2 6 := mkWorld6 3 2 (by omega) (by omega) (by omega) (by norm_num)
/-- World `w_{3.4}` (`F`). -/
def w34 : World 2 6 := mkWorld6 3 4 (by omega) (by omega) (by omega) (by norm_num)
/-- World `w_{3.5}` (`M`). -/
def w35 : World 2 6 := mkWorld6 3 5 (by omega) (by omega) (by omega) (by norm_num)
/-- World `w_{3.6}` (`F`). -/
def w36 : World 2 6 := mkWorld6 3 6 (by omega) (by omega) (by omega) (by norm_num)
/-- World `w_{3.8}` (`F`). -/
def w38 : World 2 6 := mkWorld6 3 8 (by omega) (by omega) (by omega) (by norm_num)
/-- World `w_{4.2}` (`F`). -/
def w42 : World 2 6 := mkWorld6 4 2 (by omega) (by omega) (by omega) (by norm_num)
/-- World `w_{4.3}` (`M`). -/
def w43 : World 2 6 := mkWorld6 4 3 (by omega) (by omega) (by omega) (by norm_num)
/-- World `w_{4.7}` (`M`). -/
def w47 : World 2 6 := mkWorld6 4 7 (by omega) (by omega) (by omega) (by norm_num)
/-- World `w_{5.13}` (`M`). -/
def w5_13 : World 2 6 := mkWorld6 5 13 (by omega) (by omega) (by omega) (by norm_num)
/-- World `w_{5.14}` (`F`). -/
def w5_14 : World 2 6 := mkWorld6 5 14 (by omega) (by omega) (by omega) (by norm_num)
/-- Leaf world `w_{6.8}` (`F`). -/
def w6_8 : World 2 6 := mkWorld6 6 8 (by omega) (by omega) (by omega) (by norm_num)
/-- Leaf world `w_{6.12}` (`F`). -/
def w6_12 : World 2 6 := mkWorld6 6 12 (by omega) (by omega) (by omega) (by norm_num)
/-- Leaf world `w_{6.26}` (`F`). -/
def w6_26 : World 2 6 := mkWorld6 6 26 (by omega) (by omega) (by omega) (by norm_num)
/-- Leaf world `w_{6.27}` (`M`). -/
def w6_27 : World 2 6 := mkWorld6 6 27 (by omega) (by omega) (by omega) (by norm_num)
/-- Leaf world `w_{6.57}` (`M`). -/
def w6_57 : World 2 6 := mkWorld6 6 57 (by omega) (by omega) (by omega) (by norm_num)
/-- Leaf world `w_{6.63}` (`M`). -/
def w6_63 : World 2 6 := mkWorld6 6 63 (by omega) (by omega) (by omega) (by norm_num)

/-- Rational threshold `1 / 8`. -/
def q18 : UnitRat := ⟨1 / 8, by norm_num, by norm_num⟩
/-- Rational threshold `1 / 6`. -/
def q16 : UnitRat := ⟨1 / 6, by norm_num, by norm_num⟩
/-- Rational threshold `1 / 2`. -/
def q12 : UnitRat := ⟨1 / 2, by norm_num, by norm_num⟩
/-- Rational threshold `3 / 6 = 1 / 2`. -/
def q36 : UnitRat := ⟨3 / 6, by norm_num, by norm_num⟩
/-- Rational threshold `2 / 3`. -/
def q23 : UnitRat := ⟨2 / 3, by norm_num, by norm_num⟩

@[simp] theorem w11_step : w11.step = 1 := by rfl
@[simp] theorem w11_index : w11.index = 1 := by rfl
@[simp] theorem w12_step : w12.step = 1 := by rfl
@[simp] theorem w12_index : w12.index = 2 := by rfl
@[simp] theorem w22_step : w22.step = 2 := by rfl
@[simp] theorem w22_index : w22.index = 2 := by rfl
@[simp] theorem w23_step : w23.step = 2 := by rfl
@[simp] theorem w23_index : w23.index = 3 := by rfl
@[simp] theorem w31_step : w31.step = 3 := by rfl
@[simp] theorem w31_index : w31.index = 1 := by rfl
@[simp] theorem w32_step : w32.step = 3 := by rfl
@[simp] theorem w32_index : w32.index = 2 := by rfl
@[simp] theorem w34_step : w34.step = 3 := by rfl
@[simp] theorem w34_index : w34.index = 4 := by rfl
@[simp] theorem w35_step : w35.step = 3 := by rfl
@[simp] theorem w35_index : w35.index = 5 := by rfl
@[simp] theorem w36_step : w36.step = 3 := by rfl
@[simp] theorem w36_index : w36.index = 6 := by rfl
@[simp] theorem w38_step : w38.step = 3 := by rfl
@[simp] theorem w38_index : w38.index = 8 := by rfl
@[simp] theorem w42_step : w42.step = 4 := by rfl
@[simp] theorem w42_index : w42.index = 2 := by rfl
@[simp] theorem w43_step : w43.step = 4 := by rfl
@[simp] theorem w43_index : w43.index = 3 := by rfl
@[simp] theorem w47_step : w47.step = 4 := by rfl
@[simp] theorem w47_index : w47.index = 7 := by rfl
@[simp] theorem w5_13_step : w5_13.step = 5 := by rfl
@[simp] theorem w5_13_index : w5_13.index = 13 := by rfl
@[simp] theorem w5_14_step : w5_14.step = 5 := by rfl
@[simp] theorem w5_14_index : w5_14.index = 14 := by rfl
@[simp] theorem w6_8_step : w6_8.step = 6 := by rfl
@[simp] theorem w6_8_index : w6_8.index = 8 := by rfl
@[simp] theorem w6_12_step : w6_12.step = 6 := by rfl
@[simp] theorem w6_12_index : w6_12.index = 12 := by rfl
@[simp] theorem w6_26_step : w6_26.step = 6 := by rfl
@[simp] theorem w6_26_index : w6_26.index = 26 := by rfl
@[simp] theorem w6_27_step : w6_27.step = 6 := by rfl
@[simp] theorem w6_27_index : w6_27.index = 27 := by rfl
@[simp] theorem w6_57_step : w6_57.step = 6 := by rfl
@[simp] theorem w6_57_index : w6_57.index = 57 := by rfl
@[simp] theorem w6_63_step : w6_63.step = 6 := by rfl
@[simp] theorem w6_63_index : w6_63.index = 63 := by rfl

theorem q18_val : q18.val = 1 / 8 := by rfl
theorem q16_val : q16.val = 1 / 6 := by rfl
theorem q12_val : q12.val = 1 / 2 := by rfl
theorem q36_val : q36.val = 3 / 6 := by rfl
theorem q23_val : q23.val = 2 / 3 := by rfl

/-! ### Example 1 (`main.tex:344-352`) -/

/-- Example 1: `m = 2^6 = 64` complete paths, of which `C(6, 3) = 20` are `Σ`-compatible. -/
theorem example1_card_completePaths :
    (completePaths 2 6).ncard = 64 ∧
      (sigmaCompletePaths engModel fairDist).ncard = 20 := by
  classical
  refine ⟨by rw [ncard_completePaths (by omega)]; norm_num, ?_⟩
  let e : levelWorlds 2 6 6 ≃ Fin (2 ^ 6) :=
    levelWorldsEquiv (l := 2) (n := 6) (i := 6) (by omega) le_rfl
  have hbij :
      (sigmaCompletePaths engModel fairDist).toFinset =
        ((Finset.univ : Finset (Fin (2 ^ 6))).filter (fun j ↦ engMaleCount (j.1 + 1) = 3)).image
          (fun j ↦ pathFromRoot (e.symm j).val) := by
    ext π
    simp only [Set.mem_toFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hsig
      have hcomp : π.IsComplete := ((mem_sigmaCompletePaths_iff engModel fairDist).mp hsig).1
      have hleaf : π.last ∈ leafWorlds 2 6 := (Path.isComplete_iff.mp hcomp).2
      have hlev : π.last ∈ levelWorlds 2 6 6 := by rwa [← leafWorlds_eq_levelWorlds]
      have hπeq : π = pathFromRoot π.last :=
        (existsUnique_completePath_of_leaf hleaf).unique ⟨hcomp, rfl⟩
          ⟨pathFromRoot_isComplete hleaf, pathFromRoot_last π.last⟩
      let j := e ⟨π.last, hlev⟩
      have hjeq : (e.symm j).val = π.last := congrArg Subtype.val (e.symm_apply_apply _)
      refine ⟨j, ?_, ?_⟩
      · have hm3 := (mem_sigmaCompletePaths_engModel_iff hleaf).mp (hπeq ▸ hsig)
        have hjval : j.1 = π.last.index - 1 := levelWorldsEquiv_apply_val (by omega) le_rfl _
        have hpos := π.last.index_pos
        have hjidx : j.1 + 1 = π.last.index := by omega
        rw [hjidx]
        exact hm3
      · rw [hjeq, ← hπeq]
    · rintro ⟨j, hm3, rfl⟩
      have hleaf : (e.symm j).val ∈ leafWorlds 2 6 := by
        rw [leafWorlds_eq_levelWorlds]; exact (e.symm j).property
      refine (mem_sigmaCompletePaths_engModel_iff hleaf).mpr ?_
      rw [levelWorldsEquiv_symm_apply_index]
      exact hm3
  have hinj : Function.Injective (fun j : Fin (2 ^ 6) ↦ pathFromRoot (e.symm j).val) := by
    intro j₁ j₂ heq
    have hlast := congrArg Path.last heq
    simp only [pathFromRoot_last] at hlast
    exact e.symm.injective (Subtype.ext hlast)
  rw [Set.ncard_eq_toFinset_card', hbij, Finset.card_image_of_injective _ hinj]
  decide

/-- Example 1 (`main.tex:348`): world `w_{3.5}` has unique direct parent `w_{2.3}`, and its
unique path to the root is `⟨w_{1.2}, w_{2.3}, w_{3.5}⟩`. -/
theorem example1_w35_directParent :
    parentWorld w35 (by decide) = w23 ∧
      (pathFromRoot w35).worlds = [w12, w23, w35] := by
  constructor
  · apply World.ext <;> simp [parentWorld_step, parentWorld_index, parentIndex_eq, w35, w23]
  · have hlen : (pathFromRoot w35).worlds.length = 3 := by
      rw [Path.worlds_length, Path.length_eq, pathFromRoot_head, pathFromRoot_last]
      have hroot : (rootOf w35).step = 1 := mem_rootWorlds_iff.mp (rootOf_mem_rootWorlds w35)
      have hw35 : w35.step = 3 := rfl
      rw [hroot, hw35]
    apply List.ext_getElem (by rw [hlen]; rfl)
    intro k hk₁ hk₂
    rw [Path.getElem_eq_ancestorWorld (pathFromRoot w35) k hk₁]
    have hlast : (pathFromRoot w35).last = w35 := pathFromRoot_last w35
    have hk3 : k < 3 := by omega
    interval_cases k
    · apply World.ext
      · rw [ancestorWorld_step, hlast, hlen]; rfl
      · rw [ancestorWorld_index, hlast, hlen]; rfl
    · apply World.ext
      · rw [ancestorWorld_step, hlast, hlen]; rfl
      · rw [ancestorWorld_index, hlast, hlen]; rfl
    · apply World.ext
      · rw [ancestorWorld_step, hlast, hlen]; rfl
      · rw [ancestorWorld_index, hlast, hlen]; rfl

/-- Example 1 (`main.tex:349`): `w_{2.3}` has exact direct children `{w_{3.5}, w_{3.6}}`,
`2^{6-2} = 16` paths to leaves, and its reachable leaves are `{w_{6.33}, ..., w_{6.48}}`. -/
theorem example1_w23_children_and_leaves :
    {c : World 2 6 | c.step = w23.step + 1 ∧ rf w23 c} = {w35, w36} ∧
    (pathsFrom 2 6 w23).ncard = 16 ∧
    {u : World 2 6 | u ∈ leafWorlds 2 6 ∧ rf w23 u} =
      {u : World 2 6 | u ∈ leafWorlds 2 6 ∧ 33 ≤ u.index ∧ u.index ≤ 48} := by
  refine ⟨?_, ?_, ?_⟩
  · rw [directChildren_eq_range w23 (by decide)]
    ext c
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨r, rfl⟩
      fin_cases r
      · left; apply World.ext <;> simp [childWorld_step, childWorld_index, childIndex_eq, w23, w35]
      · right
        apply World.ext <;> simp [childWorld_step, childWorld_index, childIndex_eq, w23, w36]
    · rintro (rfl | rfl)
      · exact ⟨⟨0, by omega⟩, by
          apply World.ext <;> simp [childWorld_step, childWorld_index, childIndex_eq, w23, w35]⟩
      · exact ⟨⟨1, by omega⟩, by
          apply World.ext <;> simp [childWorld_step, childWorld_index, childIndex_eq, w23, w36]⟩
  · rw [ncard_pathsFrom]
    decide
  · ext u
    simp only [Set.mem_ofPred_eq, mem_leafWorlds_iff, rf_iff]
    constructor
    · rintro ⟨hstep, _, hdiv⟩
      have h23s : w23.step = 2 := rfl
      have h23i : w23.index = 3 := rfl
      rw [hstep, h23s, h23i] at hdiv
      refine ⟨hstep, ?_, ?_⟩ <;> omega
    · rintro ⟨hstep, hlo, hhi⟩
      have h23s : w23.step = 2 := rfl
      have h23i : w23.index = 3 := rfl
      refine ⟨hstep, by omega, ?_⟩
      rw [hstep, h23s, h23i]
      omega

/-! ### Example 2: All Ten Semantic Claims (`main.tex:354-380`) -/

/-- Example 2, bullet 1 (`main.tex:358`): `w_{1.1} ⊨ M`. -/
theorem example2_w11_M : StateSat engModel fairDist (.atom .M) w11 := by
  rw [stateSat_atom_iff, engModel_val_M]
  decide

/-- Example 2, bullet 2 (`main.tex:360`): `w_{1.1} ⊨ ¬F`. -/
theorem example2_w11_not_F : StateSat engModel fairDist (.neg (.atom .F)) w11 := by
  rw [stateSat_neg_iff, stateSat_atom_iff, engModel_val_F]
  decide

/-- Example 2, bullet 3 (`main.tex:362`): `w_{3.1} ⊨ □_1 M` (with exact ratio `1`). -/
theorem example2_w31_wbox_M :
    ((reSatSet engModel fairDist w31 (.atom .M)).ncard : ℚ) / ((reSet w31).ncard : ℚ) = 1 ∧
      StateSat engModel fairDist (.wbox UnitRat.one (.atom .M)) w31 := by
  have hnum : (reSatSet engModel fairDist w31 (.atom .M)).ncard = 3 := by
    rw [reSatSet_engModel_M, ncard_reSet_filter_index w31 (fun j ↦ j % 2 = 1)]
    decide
  have hden : (reSet w31).ncard = 3 := ncard_reSet w31
  have hrat : ((reSatSet engModel fairDist w31 (.atom .M)).ncard : ℚ) /
      ((reSet w31).ncard : ℚ) = 1 := by
    rw [hnum, hden]; norm_num
  exact ⟨hrat, by rw [stateSat_wbox_iff, hrat, UnitRat.coe_one]⟩

/-- Example 2, bullet 4 (`main.tex:364`): `w_{3.2} ⊨ □_{2/3} M` (with exact ratio `2/3`). -/
theorem example2_w32_wbox_M :
    ((reSatSet engModel fairDist w32 (.atom .M)).ncard : ℚ) / ((reSet w32).ncard : ℚ) = 2 / 3 ∧
      StateSat engModel fairDist (.wbox q23 (.atom .M)) w32 := by
  have hnum : (reSatSet engModel fairDist w32 (.atom .M)).ncard = 2 := by
    rw [reSatSet_engModel_M, ncard_reSet_filter_index w32 (fun j ↦ j % 2 = 1)]
    decide
  have hden : (reSet w32).ncard = 3 := ncard_reSet w32
  have hrat : ((reSatSet engModel fairDist w32 (.atom .M)).ncard : ℚ) /
      ((reSet w32).ncard : ℚ) = 2 / 3 := by
    rw [hnum, hden]; norm_num
  exact ⟨hrat, by rw [stateSat_wbox_iff, hrat]; exact le_rfl⟩

/-- Example 2, bullet 5 (`main.tex:366`): `w_{3.1} ⊨ ■_1 F` and `w_{3.2} ⊨ ■_1 F`, witnessed by
`π*_{[2, 57]}` and `w_{3.8}`. -/
theorem example2_w31_w32_bbox_F :
    StateSat engModel fairDist (.bbox UnitRat.one (.atom .F)) w31 ∧
      StateSat engModel fairDist (.bbox UnitRat.one (.atom .F)) w32 := by
  have hsig : pathFromRoot w6_57 ∈ sigmaCompletePaths engModel fairDist :=
    (mem_sigmaCompletePaths_engModel_iff (mem_leafWorlds_iff.mpr rfl)).mpr (by decide)
  have hw38_mem : w38 ∈ pathFromRoot w6_57 := by
    rw [Path.mem_of_isComplete_iff (pathFromRoot_isComplete (mem_leafWorlds_iff.mpr rfl)),
      pathFromRoot_last, rf_iff]
    decide
  have hnum : (reSatSet engModel fairDist w38 (.atom .F)).ncard = 3 := by
    rw [reSatSet_engModel_F, ncard_reSet_filter_index w38 (fun j ↦ j % 2 = 0)]
    decide
  have hden : (reSet w38).ncard = 3 := ncard_reSet w38
  have hw31 : StateSat engModel fairDist (.bbox UnitRat.one (.atom .F)) w31 := by
    rw [stateSat_bbox_iff]
    refine ⟨pathFromRoot w6_57, hsig, w38, mem_levelWorlds_iff.mpr rfl, hw38_mem, ?_⟩
    rw [hnum, hden, UnitRat.coe_one]
    norm_num
  have hstep : w31.step = w32.step := rfl
  exact ⟨hw31,
    (stateSat_bbox_congr_step engModel fairDist UnitRat.one (.atom .F) hstep).mp hw31⟩

/-- Example 2, bullet 6 (`main.tex:368`): `w_{3.1} ⊨ ○_{3/6} M ∧ ○_{0/6} F`. -/
theorem example2_w31_sat :
    StateSat engModel fairDist
      (.and (.sat q36 (.atom .M)) (.sat UnitRat.zero (.atom .F))) w31 := by
  rw [stateSat_and_iff]
  refine ⟨?_, stateSat_sat_zero engModel fairDist (.atom .F) w31⟩
  rw [stateSat_sat_iff_div_length]
  have hnum : (reSatSet engModel fairDist w31 (.atom .M)).ncard = 3 := by
    rw [reSatSet_engModel_M, ncard_reSet_filter_index w31 (fun j ↦ j % 2 = 1)]
    decide
  rw [hnum]
  change (3 : ℚ) / 6 ≤ (3 : ℚ) / 6
  rfl

/-- Example 2, bullet 7 (`main.tex:370`): `w_{3.1} ⊨ ▷_1 F`, witnessed by `π*_{[1, 8]}` and
`w_{4.2}` with exact suffix ratio `1`. -/
theorem example2_w31_wnext_F :
    StateSat engModel fairDist (.wnext UnitRat.one (.atom .F)) w31 := by
  have hleaf : w6_8 ∈ leafWorlds 2 6 := mem_leafWorlds_iff.mpr rfl
  have hsig : pathFromRoot w6_8 ∈ sigmaCompletePaths engModel fairDist :=
    (mem_sigmaCompletePaths_engModel_iff hleaf).mpr (by decide)
  have hw31_mem : w31 ∈ pathFromRoot w6_8 := by
    rw [Path.mem_of_isComplete_iff (pathFromRoot_isComplete hleaf), pathFromRoot_last, rf_iff]
    decide
  have hrf42 : rf w42 w6_8 := (rf_iff w42 w6_8).mpr (by decide)
  have hw42_mem : w42 ∈ pathFromRoot w6_8 := by
    rw [Path.mem_of_isComplete_iff (pathFromRoot_isComplete hleaf), pathFromRoot_last]
    exact hrf42
  have hnum : (rfOnPathSatSet engModel fairDist w42 (pathFromRoot w6_8) (.atom .F)).ncard = 3 := by
    rw [rfOnPathSatSet_engModel_F, ncard_rfOnPath_filter_index hleaf hrf42 (fun j ↦ j % 2 = 0)]
    decide
  have hden : (rfOnPath w42 (pathFromRoot w6_8)).ncard = 3 := by
    rw [ncard_rfOnPath_of_isComplete (pathFromRoot_isComplete hleaf) hw42_mem]; decide
  rw [stateSat_wnext_iff]
  refine ⟨pathFromRoot w6_8, hsig, w42, rfl, hw31_mem, hw42_mem, ?_⟩
  rw [hnum, hden, UnitRat.coe_one]
  norm_num

/-- Example 2, bullet 8 (`main.tex:372`): `w_{3.2} ⊨ ▷_{2/3} F`, witnessed by `π*_{[1, 12]}` and
`w_{4.3}` with exact suffix ratio `2/3`. -/
theorem example2_w32_wnext_F :
    StateSat engModel fairDist (.wnext q23 (.atom .F)) w32 := by
  have hleaf : w6_12 ∈ leafWorlds 2 6 := mem_leafWorlds_iff.mpr rfl
  have hsig : pathFromRoot w6_12 ∈ sigmaCompletePaths engModel fairDist :=
    (mem_sigmaCompletePaths_engModel_iff hleaf).mpr (by decide)
  have hw32_mem : w32 ∈ pathFromRoot w6_12 := by
    rw [Path.mem_of_isComplete_iff (pathFromRoot_isComplete hleaf), pathFromRoot_last, rf_iff]
    decide
  have hrf43 : rf w43 w6_12 := (rf_iff w43 w6_12).mpr (by decide)
  have hw43_mem : w43 ∈ pathFromRoot w6_12 := by
    rw [Path.mem_of_isComplete_iff (pathFromRoot_isComplete hleaf), pathFromRoot_last]
    exact hrf43
  have hnum :
      (rfOnPathSatSet engModel fairDist w43 (pathFromRoot w6_12) (.atom .F)).ncard = 2 := by
    rw [rfOnPathSatSet_engModel_F, ncard_rfOnPath_filter_index hleaf hrf43 (fun j ↦ j % 2 = 0)]
    decide
  have hden : (rfOnPath w43 (pathFromRoot w6_12)).ncard = 3 := by
    rw [ncard_rfOnPath_of_isComplete (pathFromRoot_isComplete hleaf) hw43_mem]; decide
  rw [stateSat_wnext_iff]
  refine ⟨pathFromRoot w6_12, hsig, w43, rfl, hw32_mem, hw43_mem, ?_⟩
  rw [hnum, hden]
  change (2 : ℚ) / 3 ≤ (2 : ℚ) / 3
  rfl

/-- Example 2, bullet 9 (`main.tex:374`): `π*_{[2, 63]} ⊨ ▽_{1/6} M` (exact ratio `1/6`). -/
theorem example2_pi2_63_bstar_M :
    PathSat engModel fairDist (.bstar q16 (.atom .M)) (pathFromRoot w6_63) := by
  have hleaf : w6_63 ∈ leafWorlds 2 6 := mem_leafWorlds_iff.mpr rfl
  have hcomp : (pathFromRoot w6_63).IsComplete := pathFromRoot_isComplete hleaf
  rw [pathSat_bstar_iff_worlds]
  refine ⟨hcomp, ?_⟩
  have hset : {u : World 2 6 | u ∈ pathFromRoot w6_63 ∧ StateSat engModel fairDist (.atom .M) u} =
      {u : World 2 6 | u ∈ reSet w6_63 ∧ u.index % 2 = 1} := by
    ext u
    simp only [Set.mem_ofPred_eq, Path.mem_of_isComplete_iff hcomp, pathFromRoot_last,
      mem_reSet_iff, re_iff_rf_swap, stateSat_atom_iff, engModel_val_M]
  have hnum : {u : World 2 6 | u ∈ reSet w6_63 ∧ u.index % 2 = 1}.ncard = 1 := by
    rw [ncard_reSet_filter_index w6_63 (fun j ↦ j % 2 = 1)]
    decide
  rw [hset, hnum]
  change (1 : ℚ) / 6 ≤ (1 : ℚ) / 6
  rfl

/-- Example 2, bullet 10 (`main.tex:376`): `π_{[1.1, 3.1]} ⊨ †_{1/8} M`, with `|Π^{[3.1]}_Σ| = 1`
and `|Π^{[3.1]}| = 8`. -/
theorem example2_pi11_31_dagger_M :
    (sigmaPathsFrom engModel fairDist w31).ncard = 1 ∧
    (pathsFrom 2 6 w31).ncard = 8 ∧
    PathSat engModel fairDist (.dagger q18 (.atom .M)) (pathFromRoot w31) := by
  have hsig_card : (sigmaPathsFrom engModel fairDist w31).ncard = 1 := by
    rw [ncard_sigmaPathsFrom_engModel]
    decide
  have htot_card : (pathsFrom 2 6 w31).ncard = 8 := by
    rw [ncard_pathsFrom]; decide
  have hleaf : w6_8 ∈ leafWorlds 2 6 := mem_leafWorlds_iff.mpr rfl
  have hsig : pathFromRoot w6_8 ∈ sigmaCompletePaths engModel fairDist :=
    (mem_sigmaCompletePaths_engModel_iff hleaf).mpr (by decide)
  have hsub : (pathFromRoot w31).Subpath (pathFromRoot w6_8) := by
    rw [Path.subpath_iff, pathFromRoot_head, pathFromRoot_last]
    have hcomp := pathFromRoot_isComplete hleaf
    rw [Path.mem_of_isComplete_iff hcomp, Path.mem_of_isComplete_iff hcomp, pathFromRoot_last]
    exact ⟨rf_trans (rf_rootOf w31) ((rf_iff w31 w6_8).mpr (by decide)),
      (rf_iff w31 w6_8).mpr (by decide)⟩
  refine ⟨hsig_card, htot_card, ?_⟩
  rw [pathSat_dagger_iff_simplified, pathFromRoot_last, hsig_card]
  refine ⟨⟨pathFromRoot w6_8, hsig, hsub⟩, ?_⟩
  change (1 : ℚ) / 8 ≤ (1 : ℚ) / ((2 ^ (6 - 3) : ℕ) : ℚ)
  norm_num

/-! ### Example 3 (`main.tex:382-400`) -/

/-- Example 3, part 1 (`main.tex:383-387`): `π_{[1.1, 4.7]} = ⟨w_{1.1}, w_{2.2}, w_{3.4}, w_{4.7}⟩`
and `w_{4.7} ⊨ □_{1/2} M ∧ □_{1/2} F`. -/
theorem example3_w47_path_and_wbox :
    (pathFromRoot w47).worlds = [w11, w22, w34, w47] ∧
      StateSat engModel fairDist (.and (.wbox q12 (.atom .M)) (.wbox q12 (.atom .F))) w47 := by
  constructor
  · have hlen : (pathFromRoot w47).worlds.length = 4 := by
      rw [Path.worlds_length, Path.length_eq, pathFromRoot_head, pathFromRoot_last]
      have hroot : (rootOf w47).step = 1 := mem_rootWorlds_iff.mp (rootOf_mem_rootWorlds w47)
      have hw47 : w47.step = 4 := rfl
      rw [hroot, hw47]
    apply List.ext_getElem (by rw [hlen]; rfl)
    intro k hk₁ hk₂
    rw [Path.getElem_eq_ancestorWorld (pathFromRoot w47) k hk₁]
    have hlast : (pathFromRoot w47).last = w47 := pathFromRoot_last w47
    have hk4 : k < 4 := by omega
    interval_cases k
    · apply World.ext
      · rw [ancestorWorld_step, hlast, hlen]; rfl
      · rw [ancestorWorld_index, hlast, hlen]; rfl
    · apply World.ext
      · rw [ancestorWorld_step, hlast, hlen]; rfl
      · rw [ancestorWorld_index, hlast, hlen]; rfl
    · apply World.ext
      · rw [ancestorWorld_step, hlast, hlen]; rfl
      · rw [ancestorWorld_index, hlast, hlen]; rfl
    · apply World.ext
      · rw [ancestorWorld_step, hlast, hlen]; rfl
      · rw [ancestorWorld_index, hlast, hlen]; rfl
  · rw [stateSat_and_iff, stateSat_wbox_iff, stateSat_wbox_iff, ncard_reSet]
    have hM : (reSatSet engModel fairDist w47 (.atom .M)).ncard = 2 := by
      rw [reSatSet_engModel_M, ncard_reSet_filter_index w47 (fun j ↦ j % 2 = 1)]
      decide
    have hF : (reSatSet engModel fairDist w47 (.atom .F)).ncard = 2 := by
      rw [reSatSet_engModel_F, ncard_reSet_filter_index w47 (fun j ↦ j % 2 = 0)]
      decide
    rw [hM, hF]
    have hs : w47.step = 4 := rfl
    rw [hs]
    constructor <;> (change (1 : ℚ) / 2 ≤ (2 : ℚ) / (4 : ℕ); norm_num)

/-- Example 3, part 2 (`main.tex:389-390`): from `w_{4.7}`, there are `4` continuations, of which
`2` are `Σ`-compatible, yielding `π_{[1.1, 4.7]} ⊨ †_{1/2} M`. -/
theorem example3_w47_continuations_and_dagger :
    (pathsFrom 2 6 w47).ncard = 4 ∧
    (sigmaPathsFrom engModel fairDist w47).ncard = 2 ∧
    PathSat engModel fairDist (.dagger q12 (.atom .M)) (pathFromRoot w47) := by
  have htot : (pathsFrom 2 6 w47).ncard = 4 := by rw [ncard_pathsFrom]; decide
  have hsig_card : (sigmaPathsFrom engModel fairDist w47).ncard = 2 := by
    rw [ncard_sigmaPathsFrom_engModel]
    decide
  have hleaf : w6_26 ∈ leafWorlds 2 6 := mem_leafWorlds_iff.mpr rfl
  have hsig : pathFromRoot w6_26 ∈ sigmaCompletePaths engModel fairDist :=
    (mem_sigmaCompletePaths_engModel_iff hleaf).mpr (by decide)
  have hsub : (pathFromRoot w47).Subpath (pathFromRoot w6_26) := by
    rw [Path.subpath_iff, pathFromRoot_head, pathFromRoot_last]
    have hcomp := pathFromRoot_isComplete hleaf
    rw [Path.mem_of_isComplete_iff hcomp, Path.mem_of_isComplete_iff hcomp, pathFromRoot_last]
    exact ⟨rf_trans (rf_rootOf w47) ((rf_iff w47 w6_26).mpr (by decide)),
      (rf_iff w47 w6_26).mpr (by decide)⟩
  refine ⟨htot, hsig_card, ?_⟩
  rw [pathSat_dagger_iff_simplified, pathFromRoot_last, hsig_card]
  refine ⟨⟨pathFromRoot w6_26, hsig, hsub⟩, ?_⟩
  change (1 : ℚ) / 2 ≤ (2 : ℚ) / ((2 ^ (6 - 4) : ℕ) : ℚ)
  norm_num

/-- Example 3, part 3 (`main.tex:392-397`): `w_{4.7} ⊨ ▷_{1/2} F ∧ ▷_{1/2} M`, and each step-5
child (`w_{5.13}`, `w_{5.14}`) has a unique `Σ`-compatible completion (no redundancy). -/
theorem example3_w47_wnext_and_no_redundancy :
    StateSat engModel fairDist (.and (.wnext q12 (.atom .F)) (.wnext q12 (.atom .M))) w47 ∧
    (sigmaPathsFrom engModel fairDist w5_13).ncard = 1 ∧
    (sigmaPathsFrom engModel fairDist w5_14).ncard = 1 := by
  have hleaf26 : w6_26 ∈ leafWorlds 2 6 := mem_leafWorlds_iff.mpr rfl
  have hsig26 : pathFromRoot w6_26 ∈ sigmaCompletePaths engModel fairDist :=
    (mem_sigmaCompletePaths_engModel_iff hleaf26).mpr (by decide)
  have hw47_26 : w47 ∈ pathFromRoot w6_26 := by
    rw [Path.mem_of_isComplete_iff (pathFromRoot_isComplete hleaf26), pathFromRoot_last, rf_iff]
    decide
  have hrf513 : rf w5_13 w6_26 := (rf_iff w5_13 w6_26).mpr (by decide)
  have hw513_26 : w5_13 ∈ pathFromRoot w6_26 := by
    rw [Path.mem_of_isComplete_iff (pathFromRoot_isComplete hleaf26), pathFromRoot_last]
    exact hrf513
  have hden : (rfOnPath w5_13 (pathFromRoot w6_26)).ncard = 2 := by
    rw [ncard_rfOnPath_of_isComplete (pathFromRoot_isComplete hleaf26) hw513_26]; decide
  have hF :
      (rfOnPathSatSet engModel fairDist w5_13 (pathFromRoot w6_26) (.atom .F)).ncard = 1 := by
    rw [rfOnPathSatSet_engModel_F, ncard_rfOnPath_filter_index hleaf26 hrf513 (fun j ↦ j % 2 = 0)]
    decide
  have hM :
      (rfOnPathSatSet engModel fairDist w5_13 (pathFromRoot w6_26) (.atom .M)).ncard = 1 := by
    rw [rfOnPathSatSet_engModel_M, ncard_rfOnPath_filter_index hleaf26 hrf513 (fun j ↦ j % 2 = 1)]
    decide
  refine ⟨?_, ?_, ?_⟩
  · rw [stateSat_and_iff, stateSat_wnext_iff, stateSat_wnext_iff]
    constructor
    · refine ⟨pathFromRoot w6_26, hsig26, w5_13, rfl, hw47_26, hw513_26, ?_⟩
      rw [hF, hden]
      change (1 : ℚ) / 2 ≤ (1 : ℚ) / 2
      rfl
    · refine ⟨pathFromRoot w6_26, hsig26, w5_13, rfl, hw47_26, hw513_26, ?_⟩
      rw [hM, hden]
      change (1 : ℚ) / 2 ≤ (1 : ℚ) / 2
      rfl
  · rw [ncard_sigmaPathsFrom_engModel]; decide
  · rw [ncard_sigmaPathsFrom_engModel]; decide

/-- Example 3, part 4 (`main.tex:399`): at `w_{5.13}` (`3 M / 2 F`), the male quota is
exhausted (`w_{5.13} ⊨ ○_{1/2} M`), while mitigation along `π_{[1.1, 6.26]} ∈ Π*_Σ` achieves
`π_{[1.1, 6.26]} ⊨ ▽_{1/2} F`. -/
theorem example3_mitigation_w513 :
    StateSat engModel fairDist (.sat q12 (.atom .M)) w5_13 ∧
    pathFromRoot w6_26 ∈ sigmaCompletePaths engModel fairDist ∧
    w5_13 ∈ pathFromRoot w6_26 ∧
    PathSat engModel fairDist (.bstar q12 (.atom .F)) (pathFromRoot w6_26) := by
  have hleaf26 : w6_26 ∈ leafWorlds 2 6 := mem_leafWorlds_iff.mpr rfl
  have hsig26 : pathFromRoot w6_26 ∈ sigmaCompletePaths engModel fairDist :=
    (mem_sigmaCompletePaths_engModel_iff hleaf26).mpr (by decide)
  have hw513_mem : w5_13 ∈ pathFromRoot w6_26 := by
    rw [Path.mem_of_isComplete_iff (pathFromRoot_isComplete hleaf26), pathFromRoot_last, rf_iff]
    decide
  have hsat : StateSat engModel fairDist (.sat q12 (.atom .M)) w5_13 := by
    rw [stateSat_sat_iff_div_length]
    have hnum : (reSatSet engModel fairDist w5_13 (.atom .M)).ncard = 3 := by
      rw [reSatSet_engModel_M, ncard_reSet_filter_index w5_13 (fun j ↦ j % 2 = 1)]
      decide
    rw [hnum]
    change (1 : ℚ) / 2 ≤ (3 : ℚ) / 6
    norm_num
  exact ⟨hsat, hsig26, hw513_mem, pathSat_bstar_atom_of_sigma hsig26 .F⟩

/-! ### Unconditional Joint Non-Vacuity Witness -/

/-- Unconditional intended-domain non-vacuity witness: on the non-degenerate `l = 2, n = 6`
exclusive-exhaustive model `engModel` with `fairDist`, there exist a non-root non-leaf world
`w`, a proper partial path `π`, and a `Σ`-compatible complete extension `π*` simultaneously
satisfying all six `CTLF` modalities (`□`, `■`, `○`, `▷`, `▽`, `†`) at strictly positive
rational thresholds. -/
theorem ctlf_joint_nonvacuity :
    ∃ (M : Model 2 6 Gender) (μ : Gender → UnitRat) (w : World 2 6) (π πStar : Path 2 6),
      M.IsExclusiveExhaustive ∧
      1 < w.step ∧ w.step < 6 ∧
      π.Subpath πStar ∧
      πStar ∈ sigmaCompletePaths M μ ∧
      StateSat M μ (.wbox q12 (.atom .M)) w ∧
      StateSat M μ (.bbox q12 (.atom .M)) w ∧
      StateSat M μ (.sat q16 (.atom .M)) w ∧
      StateSat M μ (.wnext q12 (.atom .F)) w ∧
      PathSat M μ (.bstar q12 (.atom .F)) πStar ∧
      PathSat M μ (.dagger q12 (.atom .M)) π := by
  have hw47_box : StateSat engModel fairDist (.wbox q12 (.atom .M)) w47 :=
    ((stateSat_and_iff _ _ _ _ _).mp example3_w47_path_and_wbox.2).1
  have hleaf26 : w6_26 ∈ leafWorlds 2 6 := mem_leafWorlds_iff.mpr rfl
  have hsig26 : pathFromRoot w6_26 ∈ sigmaCompletePaths engModel fairDist :=
    (mem_sigmaCompletePaths_engModel_iff hleaf26).mpr (by decide)
  have hw47_26 : w47 ∈ pathFromRoot w6_26 := by
    rw [Path.mem_of_isComplete_iff (pathFromRoot_isComplete hleaf26), pathFromRoot_last, rf_iff]
    decide
  have hsub : (pathFromRoot w47).Subpath (pathFromRoot w6_26) := by
    rw [Path.subpath_iff, pathFromRoot_head, pathFromRoot_last]
    have hcomp := pathFromRoot_isComplete hleaf26
    rw [Path.mem_of_isComplete_iff hcomp, Path.mem_of_isComplete_iff hcomp, pathFromRoot_last]
    exact ⟨rf_trans (rf_rootOf w47) ((rf_iff w47 w6_26).mpr (by decide)),
      (rf_iff w47 w6_26).mpr (by decide)⟩
  have hsat16 : StateSat engModel fairDist (.sat q16 (.atom .M)) w47 := by
    rw [stateSat_sat_iff_div_length]
    have hnum : (reSatSet engModel fairDist w47 (.atom .M)).ncard = 2 := by
      rw [reSatSet_engModel_M, ncard_reSet_filter_index w47 (fun j ↦ j % 2 = 1)]
      decide
    rw [hnum]
    change (1 : ℚ) / 6 ≤ (2 : ℚ) / 6
    norm_num
  exact ⟨engModel, fairDist, w47, pathFromRoot w47, pathFromRoot w6_26,
    engModel_isExclusiveExhaustive, by decide, by decide, hsub, hsig26,
    hw47_box, stateSat_bbox_of_wbox hsig26 hw47_26 hw47_box, hsat16,
    ((stateSat_and_iff _ _ _ _ _).mp example3_w47_wnext_and_no_redundancy.1).1,
    pathSat_bstar_atom_of_sigma hsig26 .F,
    example3_w47_continuations_and_dagger.2.2⟩

end Papers.arxiv_2604_19431
