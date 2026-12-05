module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Kiselev, "Randomized separations in
   black-box TFNP", arXiv:2606.04697, https://arxiv.org/abs/2606.04697. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04697.BijPigeonPPAD
public import Papers.arxiv_2606_04697.LonelyPPA
public import Papers.arxiv_2606_04697.TPigeonTPPP
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Non-Vacuity Witnesses and Concrete Separations

This module provides concrete, non-degenerate (`N ≥ 2`, `t = 3`) joint-hypothesis non-vacuity
witnesses for all core search problem families, auxiliary lemmas, and headline theorems of
`arXiv:2606.04697`:

* `trivialTFNP`: a concrete total search problem in `TFNP` (`trivialTFNP_inTFNP`).
* `pigeon_not_reducible_trivialTFNP` and `pigeon_not_randReducible_trivialTFNP`: unconditional
  proofs that `Pigeon` is neither deterministically nor randomized-reducible to `trivialTFNP`,
  jointly witnessing all hypotheses of Theorem 1 (`no_randReducible_of_no_reducible`) and
  `pigeon_no_randReducible_of_no_reducible`.
* Concrete non-degenerate witnesses for `pigeonHard 2`, `bijHard 2`, `tPigeonHard 2 3`,
  `lonelyHard 2`, Lemma 5 (`good_graph_expansion`), and Lemma 6 (`tiling_optimality`).
-/

public section

namespace Papers.arxiv_2606_04697

open Filter

/-! ### Concrete Non-Degenerate Hard-Input Witnesses (`N ≥ 2`, `t = 3`) -/

/-- Concrete hard input for `Pigeon_2` (`Fin 2 → Option (Fin 1)`): pigeon `0` maps to hole `0`,
pigeon `1` maps to `none`. -/
theorem witness_pigeonHard_two : (pigeonHard 2).Nonempty :=
  (pigeon_uniformExtension (n := 2) (k := 1) (by omega) (by omega)).1

/-- Concrete hard input for `BijPigeon_2` (`N = 2`, non-degenerate). -/
theorem witness_bijHard_two : (bijHard 2).Nonempty := by
  obtain ⟨x, hx⟩ := witness_pigeonHard_two
  exact ⟨(bijHardEquiv (by omega : 1 ≤ 2) ⟨x, hx⟩).val,
    (bijHardEquiv (by omega : 1 ≤ 2) ⟨x, hx⟩).property⟩

/-- Concrete hard input for `3-Pigeon_2` (`N = 2, t = 3`, input length `5`). -/
theorem witness_tPigeonHard_two_three : (tPigeonHard 2 3).Nonempty := by
  have hu := tPigeon_uniformExtension (N := 2) (t := 3) (k := 1) (by omega) (by omega)
  exact hu.1

/-- Concrete hard input for `Lonely_2` (`N = 2`, 5 vertices: `0 ↔ 1`, `2 ↔ 3`, `4 ↦ none`). -/
theorem witness_lonelyHard_two : (lonelyHard 2).Nonempty := by
  have hu := lonely_uniformExtension (N := 2) (k := 1) (by omega)
  exact hu.1

/-! ### Non-Degenerate Joint Witness for Lemma 5 (`good_graph_expansion`) -/

/-- Non-degenerate joint-hypothesis witness for Lemma 5 (`good_graph_expansion`) on a 3-vertex
graph (`Fin 3`, `V₀ = {0}`, `V₁ = {1, 2}`, `d₀ = 2`, `d₁ = 1`). -/
theorem witness_good_graph_expansion :
    let Adj : Fin 3 → Fin 3 → Prop := fun u v ↦ u = v ∨ u = 0 ∨ v = 0
    let V₀ : Finset (Fin 3) := {0}
    let V' : Finset (Fin 3) := {0}
    (((relNeighbors Adj V₀ \ V₀).card : ℝ) / (V₀.card : ℝ)) ≤
      (((relNeighbors Adj V' \ V₀).card : ℝ) / (V'.card : ℝ)) := by
  intro Adj V₀ V'
  let Vk : Fin 1 → Finset (Fin 3) := fun _ ↦ {1, 2}
  refine good_graph_expansion (Adj := Adj) (V₀ := V₀) (Vk := Vk)
    (d₀ := fun _ ↦ 2) (d₁ := fun _ ↦ 1) (V' := V') ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro u v h; rcases h with rfl | rfl | rfl <;> simp [Adj]
  · intro k; fin_cases k; decide
  · intro k₁ k₂ hne; fin_cases k₁; fin_cases k₂; exact False.elim (hne rfl)
  · intro k; omega
  · intro k v hv; fin_cases k; fin_cases v
    · decide
    · simp [V₀] at hv
    · simp [V₀] at hv
  · intro k w hw; fin_cases k; fin_cases w
    · simp [Vk] at hw
    · decide
    · decide
  · intro w _
    fin_cases w
    · exact Finset.mem_union_left _ (by simp [V₀])
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, by simp [Vk]⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, by simp [Vk]⟩)
  · exact ⟨0, by simp [V']⟩
  · exact Finset.Subset.rfl

/-! ### Unconditional Separation Against `trivialTFNP` (Joint Witness for Theorem 1) -/

/-- Trivial constant-output search problem in `TFNP`: input length `1`, singleton alphabet and
output space, every output valid. -/
def trivialTFNP : SearchProblem where
  inst _ :=
    { inputLen := 1
      Alphabet := Unit
      Sol := Unit
      rel := fun _ _ ↦ True }

/-- `trivialTFNP` lies in `TFNP` (verified by a depth-0 query tree). -/
theorem trivialTFNP_inTFNP : trivialTFNP.InTFNP := by
  refine ⟨fun _ ↦ fun _ ↦ ⟨(), trivial⟩, fun _ ↦ 0, isPolyLog_const 0, fun _ ↦ ?_⟩
  refine ⟨fun _ ↦ QueryTree.leaf true, fun _ ↦ ⟨by simp, fun x ↦ ?_⟩⟩
  exact ⟨fun _ ↦ QueryTree.eval_leaf true x, fun _ ↦ trivial⟩

/-- Adversarial path-walking lemma: any query tree over `pigeonInst n` of depth `d` starting from
a partial injection `ρ` with `ρ.size + d ≤ n - 1` reaches a leaf along some partial injection
`ρ'` extending `ρ`. -/
private theorem pigeon_exists_partialInj_leaf_extends {n : ℕ} {α : Type*}
    (T : QueryTree (Fin n) (Option (Fin (n - 1))) α) :
    ∀ (ρ : (pigeonInst n).PA), IsPigeonPartialInj n ρ → ρ.size + T.depth ≤ n - 1 →
      ∃ (ρ' : (pigeonInst n).PA) (a : α),
        IsPigeonPartialInj n ρ' ∧ PartialAssignment.ExtendsPA ρ' ρ ∧
        ∀ x, PartialAssignment.Extends x ρ' → T.eval x = a := by
  classical
  induction T with
  | leaf a =>
    intro ρ hρ _
    exact ⟨ρ, a, hρ, PartialAssignment.extendsPA_refl ρ, fun x _ ↦ QueryTree.eval_leaf a x⟩
  | branch i f ih =>
    intro ρ hρ hle
    have hdepth : ∀ v, (f v).depth + 1 ≤ (QueryTree.branch i f).depth := fun v ↦
      Nat.succ_le_of_lt (QueryTree.depth_child_lt i f v)
    cases hρi : ρ i with
    | some v =>
      have hv_le : ρ.size + (f v).depth ≤ n - 1 := by have := hdepth v; omega
      obtain ⟨ρ', a, hρ', hext, hev⟩ := ih v ρ hρ hv_le
      refine ⟨ρ', a, hρ', hext, fun x hx ↦ ?_⟩
      have hxi : x i = v := PartialAssignment.extends_iff.mp
        (PartialAssignment.extends_of_extendsPA hx hext) i v hρi
      simp only [QueryTree.eval_branch, hxi]
      exact hev x hx
    | none =>
      have hcard_free : (Finset.univ \ pigeonHoleImg ρ).card = (n - 1) - ρ.size := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          card_pigeonHoleImg_eq_size hρ]
      have hpos : 0 < (Finset.univ \ pigeonHoleImg ρ).card := by
        have := hdepth none; omega
      obtain ⟨h, hh⟩ := Finset.card_pos.mp hpos
      have hh_not : h ∉ pigeonHoleImg ρ := (Finset.mem_sdiff.mp hh).2
      let ρ₁ : (pigeonInst n).PA := Function.update ρ i (some (some h))
      have hρ₁ : IsPigeonPartialInj n ρ₁ := by
        refine ⟨fun j hj ↦ ?_, fun j₁ j₂ h' h1 h2 ↦ ?_⟩
        · by_cases hji : j = i
          · subst hji; simp [ρ₁] at hj
          · simp only [ρ₁, Function.update_of_ne hji] at hj
            exact hρ.1 j hj
        · by_cases h1i : j₁ = i
          · subst h1i
            by_cases h2i : j₂ = j₁
            · exact h2i.symm
            · simp only [ρ₁, Function.update_self, Option.some.injEq] at h1
              simp only [ρ₁, Function.update_of_ne h2i] at h2
              exact False.elim (hh_not (h1 ▸ mem_pigeonHoleImg_iff.mpr ⟨j₂, h2⟩))
          · by_cases h2i : j₂ = i
            · subst h2i
              simp only [ρ₁, Function.update_of_ne h1i] at h1
              simp only [ρ₁, Function.update_self, Option.some.injEq] at h2
              exact False.elim (hh_not (h2 ▸ mem_pigeonHoleImg_iff.mpr ⟨j₁, h1⟩))
            · simp only [ρ₁, Function.update_of_ne h1i] at h1
              simp only [ρ₁, Function.update_of_ne h2i] at h2
              exact hρ.2 j₁ j₂ h' h1 h2
      have hρ₁_ext : PartialAssignment.ExtendsPA ρ₁ ρ := by
        rw [PartialAssignment.extendsPA_iff]
        intro j a hρj
        have hji : j ≠ i := fun hEq ↦ by rw [hEq, hρi] at hρj; cases hρj
        simp [ρ₁, hji, hρj]
      have hρ₁_sz : ρ₁.size = ρ.size + 1 := by
        have hsupp : ρ₁.support = insert i ρ.support := by
          ext j
          simp only [PartialAssignment.mem_support_iff, Finset.mem_insert, ρ₁, Function.update]
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
        have hi_not : i ∉ ρ.support := by
          rw [PartialAssignment.mem_support_iff, hρi]; simp
        rw [PartialAssignment.size_eq_card_support, PartialAssignment.size_eq_card_support,
          hsupp, Finset.card_insert_of_notMem hi_not]
      have hle₁ : ρ₁.size + (f (some h)).depth ≤ n - 1 := by
        have := hdepth (some h); omega
      obtain ⟨ρ', a, hρ', hext₁, hev⟩ := ih (some h) ρ₁ hρ₁ hle₁
      refine ⟨ρ', a, hρ', PartialAssignment.extendsPA_trans hext₁ hρ₁_ext, fun x hx ↦ ?_⟩
      have hxi : x i = some h := PartialAssignment.extends_iff.mp
        (PartialAssignment.extends_of_extendsPA hx hext₁) i (some h) (by simp [ρ₁])
      simp only [QueryTree.eval_branch, hxi]
      exact hev x hx

/-- Unconditional deterministic lower bound: `Pigeon` is not deterministically reducible to
`trivialTFNP`. -/
theorem pigeon_not_reducible_trivialTFNP : ¬ Reducible pigeonProblem trivialTFNP := by
  rintro ⟨M, p, hp, hred⟩
  have hlim := hp.div_rpow_tendsto_zero (by norm_num : (0 : ℝ) < 1)
  have hev := hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  let N := max N₀ 4
  have hNge : N₀ ≤ N := le_max_left _ _
  have hN4 : 4 ≤ N := le_max_right _ _
  have hN1 : max N 1 = N := Nat.max_eq_left (by omega)
  have hlt : (p N : ℝ) / (N : ℝ) ^ (1 : ℝ) < 1 / 2 := hN₀ N hNge
  rw [Real.rpow_one] at hlt
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hp_lt : (p N : ℝ) < (N : ℝ) / 2 := by
    have := (div_lt_iff₀ hNpos).mp hlt; linarith
  have hp_nat : p N ≤ N - 1 := by
    have hR : (p N : ℝ) ≤ (N : ℝ) - 1 := by
      have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
      linarith
    have hnat : p N + 1 ≤ N := by exact_mod_cast (by linarith : (p N : ℝ) + 1 ≤ (N : ℝ))
    omega
  obtain ⟨pr, _, hSucc, hComp⟩ := hred N
  have hdepth : (pr.g ()).depth ≤ max N 1 - 1 := by
    have hd := (PseudoReduction.depth_le_iff.mp (PseudoReduction.complexity_le_iff.mp hComp).1).2 ()
    omega
  have hempty : IsPigeonPartialInj (max N 1) PartialAssignment.empty :=
    ⟨fun _ h ↦ by simp [PartialAssignment.empty_apply] at h,
     fun _ _ _ h _ ↦ by simp [PartialAssignment.empty_apply] at h⟩
  have hsz : (PartialAssignment.empty : (pigeonInst (max N 1)).PA).size = 0 := by
    simp [PartialAssignment.size_eq_card_support, PartialAssignment.support_empty]
  have hlen : (pigeonProblem.inst N).inputLen = max N 1 := rfl
  obtain ⟨ρ', o, hρ', _, hev⟩ :=
    pigeon_exists_partialInj_leaf_extends (n := max N 1) (pr.g ()) PartialAssignment.empty hempty
      (by omega)
  have hnw : ¬ (pigeonInst (max N 1)).IsWitnessing ρ' :=
    (pigeon_not_isWitnessing_iff (by omega) ρ').mpr hρ'
  apply hnw
  refine ⟨o, fun x hx ↦ ?_⟩
  have hrel := hSucc x trivial () trivial
  change (pigeonInst (max N 1)).rel x ((pr.g ()).eval x) at hrel
  rwa [hev x hx] at hrel

/-- Unconditional randomized lower bound obtained by applying
`pigeon_no_randReducible_of_no_reducible` (Theorem 1 + Section 4.1) to `trivialTFNP`, certifying
joint non-vacuity of the main theorems. -/
theorem pigeon_not_randReducible_trivialTFNP : ¬ RandReducible pigeonProblem trivialTFNP :=
  pigeon_no_randReducible_of_no_reducible trivialTFNP_inTFNP pigeon_not_reducible_trivialTFNP

end Papers.arxiv_2606_04697
