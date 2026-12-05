module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Li, Yangjing Long, "An Explicit
   $O(r\log r)$ Threshold for Attaining the Semple--Steel Bound with $r$-State Characters",
   arXiv:2606.06905, https://arxiv.org/abs/2606.06905. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06905.SnowflakeLowerBound
public import Papers.arxiv_2606_06905.UpperBound

import PaperLib.Combinatorics.SimpleGraph.HajnalSzemeredi
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Main Threshold Bounds and Open-Problem Consequences (`thm:main`, `prop:lower`, §7)

This module assembles the headline results of Peng Li and Yangjing Long, *An Explicit $O(r\log r)$
Threshold for Attaining the Semple--Steel Bound with $r$-State Characters* (`arXiv:2606.06905`,
2026-06-05 manuscript), purely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Snowflake lower bound (`prop:lower`)**: `prop_lower` proves
   `3 * r + 1 ≤ sempleSteelThreshold r` for every `r ≥ 4` by discharging
   `prop_lower_conditional` with `sempleSteelThreshold_set_nonempty`.
2. **Main theorem (`thm:main`)**: `thm_main` and `sempleSteelThreshold_isBigO` establish
   `3 * r + 1 ≤ sempleSteelThreshold r ≤ ⌈64 * (r - 1) * log₂(r + 1)⌉ + 3` for all `r ≥ 4` and
   `n_r = O(r log r)`, together with concrete numerical witnesses for `r = 4` (`13 ≤ n_4 ≤ 449`)
   and `r = 5` (`16 ≤ n_5 ≤ 665`).
3. **Ceiling and binary-only forms (`thm:linked-definitive`, `thm:routing-packing`, `thm:upper`)**:
   `thm_linked_definitive_binary`, `definesByRStateCharacters_of_routingWidth_ceil_le`,
   `minDefiningCharacters_eq_ceil_of_routingWidth_le`, and
   `extremalDefiningCharacters_eq_natCeil_of_sempleSteelThreshold_le`.
4. **Section 7 open conjecture and problems (`conj:linear`, Problem 1, Problem 2)**:
   `three_optimal_in_linearThreshold`, `linearCharacterThresholdConjecture_implies_optimal`,
   `definesByRStateCharacters_of_conflictGraph_maxDegree_lt`,
   `boundedConflictDegreeQuestion_imp_linear_threshold`, and
   `semidyadicBlockPartitionQuestion_imp_linear_threshold`.

## Main declarations

* `Papers.arxiv_2606_06905.prop_lower`
* `Papers.arxiv_2606_06905.thm_main`,
  `Papers.arxiv_2606_06905.thm_main_upperThreshold`,
  `Papers.arxiv_2606_06905.sempleSteelThreshold_isBigO`
* `Papers.arxiv_2606_06905.sempleSteelThreshold_four_bounds`,
  `Papers.arxiv_2606_06905.sempleSteelThreshold_five_bounds`
* `Papers.arxiv_2606_06905.thm_linked_definitive_binary`,
  `Papers.arxiv_2606_06905.definesByRStateCharacters_of_routingWidth_ceil_le`,
  `Papers.arxiv_2606_06905.minDefiningCharacters_eq_ceil_of_routingWidth_le`,
  `Papers.arxiv_2606_06905.extremalDefiningCharacters_eq_natCeil_of_upperThreshold_le`,
  `Papers.arxiv_2606_06905.extremalDefiningCharacters_eq_natCeil_of_sempleSteelThreshold_le`
* `Papers.arxiv_2606_06905.three_optimal_in_linearThreshold`,
  `Papers.arxiv_2606_06905.linearCharacterThresholdConjecture_implies_optimal`,
  `Papers.arxiv_2606_06905.definesByRStateCharacters_of_conflictGraph_maxDegree_lt`,
  `Papers.arxiv_2606_06905.boundedConflictDegreeQuestion_imp_linear_threshold`,
  `Papers.arxiv_2606_06905.semidyadicBlockPartitionQuestion_imp_linear_threshold`

## Source correspondence

* `2026-06-05_v39_SIAMDM_orlogr_article.tex`:
  * Section 1 & Section 6 (`\label{thm:main}`, lines 82–88, 390–392):
    `thm_main`, `thm_main_upperThreshold`, `sempleSteelThreshold_isBigO`.
  * Section 2 (`\label{thm:linked-definitive}`, lines 133–135): `thm_linked_definitive_binary`.
  * Section 3 (`\label{thm:routing-packing}`, lines 163–169):
    `definesByRStateCharacters_of_routingWidth_ceil_le`,
    `minDefiningCharacters_eq_ceil_of_routingWidth_le`.
  * Section 5 (`\label{thm:upper}`, lines 342–369):
    `extremalDefiningCharacters_eq_natCeil_of_upperThreshold_le`,
    `extremalDefiningCharacters_eq_natCeil_of_sempleSteelThreshold_le`.
  * Section 6 (`\label{prop:lower}`, lines 375–388): `prop_lower`.
  * Section 7 (`\label{conj:linear}`, Problem 1, Problem 2, lines 400–425):
    `three_optimal_in_linearThreshold`, `linearCharacterThresholdConjecture_implies_optimal`,
    `boundedConflictDegreeQuestion_imp_linear_threshold`,
    `semidyadicBlockPartitionQuestion_imp_linear_threshold`.

## Formalization Notes

None. (See `ConflictPacking.lean` and `README.md#formalization-notes` for the exclusivity
clarification on
`\label{def:linked-certificate}`.)
-/

public section

namespace Papers.arxiv_2606_06905

open Filter SimpleGraph

/-! ### 1. Lower Bound (`prop:lower`) and Main Theorem (`thm:main`) -/

section MainBounds

/-- **Universal lower bound**: for every integer `r ≥ 4`,
`3 * r + 1 ≤ sempleSteelThreshold r`. -/
theorem prop_lower {r : ℕ} (hr : 4 ≤ r) :
    3 * r + 1 ≤ sempleSteelThreshold r :=
  prop_lower_conditional hr (sempleSteelThreshold_set_nonempty hr)

/-- **Main theorem**: for every integer `r ≥ 4`,
`3 * r + 1 ≤ sempleSteelThreshold r ≤ Nat.ceil (64 * (r - 1) * Real.logb 2 (r + 1)) + 3`. -/
theorem thm_main {r : ℕ} (hr : 4 ≤ r) :
    3 * r + 1 ≤ sempleSteelThreshold r ∧
      sempleSteelThreshold r ≤
        Nat.ceil (64 * ((r : ℝ) - 1) * Real.logb 2 ((r : ℝ) + 1)) + 3 :=
  ⟨prop_lower hr, thm_upper hr⟩

/-- Equivalent formulation of `thm_main` using `upperThreshold r`. -/
theorem thm_main_upperThreshold {r : ℕ} (hr : 4 ≤ r) :
    3 * r + 1 ≤ sempleSteelThreshold r ∧ sempleSteelThreshold r ≤ upperThreshold r :=
  ⟨prop_lower hr, by simpa [upperThreshold_def] using thm_upper hr⟩

/-- **Asymptotic upper bound**: `sempleSteelThreshold r = O(r log r)` as
`r → ∞`. -/
theorem sempleSteelThreshold_isBigO :
    (fun r : ℕ ↦ (sempleSteelThreshold r : ℝ)) =O[Filter.atTop]
      (fun r : ℕ ↦ (r : ℝ) * Real.log (r : ℝ)) := by
  have hle : (fun r : ℕ ↦ (sempleSteelThreshold r : ℝ)) =O[Filter.atTop]
      (fun r : ℕ ↦
        ((Nat.ceil (64 * ((r : ℝ) - 1) * Real.logb 2 ((r : ℝ) + 1)) + 3 : ℕ) : ℝ)) := by
    refine Asymptotics.isBigO_iff.2 ⟨1, ?_⟩
    filter_upwards [eventually_ge_atTop 4] with r hr
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg _), one_mul]
    exact Nat.cast_le.mpr (thm_upper hr)
  exact hle.trans isBigO_threshold_bound

/-- Concrete small-state evaluation of `thm_main` at `r = 4`: `13 ≤ n_4 ≤ 449`. -/
theorem sempleSteelThreshold_four_bounds :
    13 ≤ sempleSteelThreshold 4 ∧ sempleSteelThreshold 4 ≤ 449 := by
  obtain ⟨hlo, hhi⟩ := thm_main_upperThreshold (by decide : 4 ≤ 4)
  rw [upperThreshold_four_eq] at hhi
  omega

/-- Concrete small-state evaluation of `thm_main` at `r = 5`: `16 ≤ n_5 ≤ 665`. -/
theorem sempleSteelThreshold_five_bounds :
    16 ≤ sempleSteelThreshold 5 ∧ sempleSteelThreshold 5 ≤ 665 := by
  obtain ⟨hlo, hhi⟩ := thm_main_upperThreshold (by decide : 4 ≤ 5)
  rw [upperThreshold_five_eq] at hhi
  omega

end MainBounds

/-! ### 2. Binary-Only Definitiveness and Real-Ceiling Variants -/

section Variants

/-- Binary-only form of `\label{thm:linked-definitive}`: every finite binary phylogenetic `X`-tree
displaying all quartets of a linked edge-quartet certificate `q` on `(T, leaf)` is `X`-tree
isomorphic to `(T, leaf)`. -/
theorem thm_linked_definitive_binary {V V' X : Type*} [Finite V] [Finite V'] [Finite X]
    [DecidableEq X] {T : SimpleGraph V} {leaf : X ↪ V}
    (hT : T.IsBinaryPhylogeneticXTree leaf) {q : T.internalEdgeSet → Quartet X}
    (hq : T.IsLinkedQuartetCertificate leaf q) {T' : SimpleGraph V'} {leaf' : X ↪ V'}
    (hT' : T'.IsBinaryPhylogeneticXTree leaf') (hdisp : ∀ e, T'.DisplaysQuartet leaf' (q e)) :
    Nonempty (XTreeIso T leaf T' leaf') :=
  hq.nonempty_xTreeIso hT hT'.toIsPhylogeneticXTree hdisp

/-- Real-ceiling (`Nat.ceil ((m : ℝ) / q)`) form of `\label{thm:routing-packing}` giving an
explicit defining collection of `⌈(|X| - 3) / (r - 1)⌉` convex `r`-state characters. -/
theorem definesByRStateCharacters_of_routingWidth_ceil_le {V X : Type*} [Finite V] [Fintype X]
    [DecidableEq X] {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    (hX : 3 ≤ Fintype.card X) {r : ℕ} (hr : 2 ≤ r)
    {q_cert : T.internalEdgeSet → Quartet X} (hcert : T.IsLinkedQuartetCertificate leaf q_cert)
    (hk : routingWidth hT.isTree leaf q_cert + 1 ≤
      Nat.ceil (((Fintype.card X - 3 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ))) :
    ∃ C : Finset (Finpartition (Finset.univ : Finset X)),
      T.DefinesByRStateCharacters leaf r C ∧
        C.card = Nat.ceil (((Fintype.card X - 3 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)) := by
  have hceil : Nat.ceil (((Fintype.card X - 3 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)) =
      (Fintype.card X - 3 + (r - 1) - 1) / (r - 1) :=
    natCeil_div_eq (by omega)
  rw [hceil] at hk ⊢
  exact definesByRStateCharacters_of_routingWidth_le hT hX hr hcert hk

/-- Real-ceiling form of `minDefiningCharacters_eq_of_routingWidth_le`. -/
theorem minDefiningCharacters_eq_ceil_of_routingWidth_le {V X : Type*} [Finite V] [Fintype X]
    [DecidableEq X] {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsBinaryPhylogeneticXTree leaf)
    (hX : 3 ≤ Fintype.card X) {r : ℕ} (hr : 2 ≤ r)
    {q_cert : T.internalEdgeSet → Quartet X} (hcert : T.IsLinkedQuartetCertificate leaf q_cert)
    (hk : routingWidth hT.isTree leaf q_cert + 1 ≤
      Nat.ceil (((Fintype.card X - 3 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ))) :
    minDefiningCharacters T leaf r =
      Nat.ceil (((Fintype.card X - 3 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)) := by
  have hceil : Nat.ceil (((Fintype.card X - 3 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)) =
      (Fintype.card X - 3 + (r - 1) - 1) / (r - 1) :=
    natCeil_div_eq (by omega)
  rw [hceil] at hk ⊢
  exact minDefiningCharacters_eq_of_routingWidth_le hT hX hr hcert hk

/-- Real-ceiling form of `extremalDefiningCharacters_eq_of_upperThreshold_le`. -/
theorem extremalDefiningCharacters_eq_natCeil_of_upperThreshold_le {r n : ℕ} (hr : 4 ≤ r)
    (hn : upperThreshold r ≤ n) :
    extremalDefiningCharacters r n = Nat.ceil (((n - 3 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)) := by
  rw [natCeil_div_eq (by omega)]
  exact extremalDefiningCharacters_eq_of_upperThreshold_le hr hn

/-- Real-ceiling threshold attainment above `sempleSteelThreshold r` for `r ≥ 4`. -/
theorem extremalDefiningCharacters_eq_natCeil_of_sempleSteelThreshold_le {r n : ℕ} (hr : 4 ≤ r)
    (hn : sempleSteelThreshold r ≤ n) :
    extremalDefiningCharacters r n = Nat.ceil (((n - 3 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ)) := by
  rw [natCeil_div_eq (by omega)]
  exact extremalDefiningCharacters_eq_of_sempleSteelThreshold_le hr hn

end Variants

/-! ### 3. Section 7 Open Conjecture and Problems (`conj:linear`, Problems 1 and 2) -/

section Discussion

/-- Unconditional optimality of the leading constant `3` in `LinearCharacterThresholdConjecture`:
any linear upper bound `sempleSteelThreshold r ≤ c * r + 1` holding for all `r ≥ 4` forces
`3 ≤ c`. -/
theorem three_optimal_in_linearThreshold {c : ℕ}
    (hc : ∀ r : ℕ, 4 ≤ r → sempleSteelThreshold r ≤ c * r + 1) : 3 ≤ c := by
  have hlo := prop_lower (r := 4) (by decide)
  have hhi := hc 4 (by decide)
  omega

/-- Consequences of `LinearCharacterThresholdConjecture`: exact equality
`sempleSteelThreshold r = 3 * r + 1` (`r ≥ 4`), optimality of the constant `3`, and Semple--Steel
ceiling attainment for `extremalDefiningCharacters` and `minDefiningCharacters` across all types
with `3 * r + 1 ≤ |X|`. -/
theorem linearCharacterThresholdConjecture_implies_optimal
    (hconj : LinearCharacterThresholdConjecture) :
    (∀ {r : ℕ}, 4 ≤ r → sempleSteelThreshold r = 3 * r + 1) ∧
      (∀ {c : ℕ}, (∀ r : ℕ, 4 ≤ r → sempleSteelThreshold r ≤ c * r + 1) → 3 ≤ c) ∧
      (∀ {r n : ℕ}, 4 ≤ r → 3 * r + 1 ≤ n →
        extremalDefiningCharacters r n = Nat.ceil (((n - 3 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ))) ∧
      (∀ {V X : Type*} [Finite V] [Fintype X] [DecidableEq X]
        {T : SimpleGraph V} {leaf : X ↪ V},
        T.IsBinaryPhylogeneticXTree leaf → ∀ {r : ℕ}, 4 ≤ r → 3 * r + 1 ≤ Fintype.card X →
          minDefiningCharacters T leaf r =
            Nat.ceil (((Fintype.card X - 3 : ℕ) : ℝ) / ((r - 1 : ℕ) : ℝ))) := by
  have hconj' := linearCharacterThresholdConjecture_def.mp hconj
  refine ⟨fun {r} hr ↦ (hconj' r hr).1, fun hc ↦ three_optimal_in_linearThreshold hc, ?_, ?_⟩
  · intro r n hr hn
    have hthr : sempleSteelThreshold r = 3 * r + 1 := (hconj' r hr).1
    exact extremalDefiningCharacters_eq_natCeil_of_sempleSteelThreshold_le hr (hthr.symm ▸ hn)
  · intro V X _ _ _ T leaf hT r hr hX
    have hthr : sempleSteelThreshold r = 3 * r + 1 := (hconj' r hr).1
    have hex := extremalDefiningCharacters_eq_of_sempleSteelThreshold_le hr (hthr.symm ▸ hX)
    have hle : minDefiningCharacters T leaf r ≤ (Fintype.card X - 3 + (r - 1) - 1) / (r - 1) := by
      rw [← hex]
      exact extremalDefiningCharacters_ge_of_isBinary hT (by omega) rfl (by omega)
    have hge := semple_steel_lower_bound_minDefiningCharacters hT (r := r) (by omega) (by omega)
    rw [natCeil_div_eq (by omega)]
    exact le_antisymm hle hge

private lemma finite_internalEdgeSet_main {V : Type*} [Finite V] (T : SimpleGraph V) :
    Finite T.internalEdgeSet := by
  have : Finite (Sym2 V) :=
    Finite.of_surjective (fun p : V × V ↦ s(p.1, p.2)) Sym2.mk_surjective
  exact Subtype.finite

/-- Generalized Hajnal--Szemerédi certificate-packing criterion using only the maximum degree of
`conflictGraph hT.isTree leaf q_cert`. -/
theorem definesByRStateCharacters_of_conflictGraph_maxDegree_lt {V X : Type*} [Finite V]
    [Fintype X] [DecidableEq X] {T : SimpleGraph V} {leaf : X ↪ V}
    (hT : T.IsBinaryPhylogeneticXTree leaf) (hX : 3 ≤ Fintype.card X) {r : ℕ} (hr : 2 ≤ r)
    {q_cert : T.internalEdgeSet → Quartet X} (hcert : T.IsLinkedQuartetCertificate leaf q_cert)
    [Fintype T.internalEdgeSet] [DecidableRel (conflictGraph hT.isTree leaf q_cert).Adj]
    (hΔ : (conflictGraph hT.isTree leaf q_cert).maxDegree <
      (Fintype.card X - 3 + (r - 1) - 1) / (r - 1)) :
    ∃ C : Finset (Finpartition (Finset.univ : Finset X)),
      T.DefinesByRStateCharacters leaf r C ∧
        C.card = (Fintype.card X - 3 + (r - 1) - 1) / (r - 1) := by
  classical
  let q := r - 1
  let m := Fintype.card X - 3
  let k := (m + q - 1) / q
  have hq : 1 ≤ q := by omega
  have hk_pos : 1 ≤ k := by
    have h0 := Nat.zero_le (conflictGraph hT.isTree leaf q_cert).maxDegree
    exact lt_of_le_of_lt h0 hΔ
  by_cases hm0 : m = 0
  · exfalso
    have hk0 : k = 0 := by
      dsimp only [k, hm0]
      exact Nat.div_eq_of_lt (by omega)
    omega
  · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hm_card : Fintype.card T.internalEdgeSet = m := by
      have hnc := hT.ncard_internalEdgeSet_add_three hX
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      dsimp only [m]
      omega
    have hk_le_m : k ≤ m := by
      have hqm : m ≤ q * m := Nat.le_mul_of_pos_left m hq
      have hlt : m + q - 1 < q * (m + 1) := by
        rw [mul_add, mul_one]
        omega
      exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt)
    have hm_le_kq : m ≤ k * q := by
      have hdiv := Nat.div_add_mod (m + q - 1) q
      have hmod : (m + q - 1) % q < q := Nat.mod_lt _ hq
      change q * k + (m + q - 1) % q = m + q - 1 at hdiv
      rw [mul_comm k q]
      omega
    have hk_div_pos : 1 ≤ m / k := by
      calc 1 = k / k := (Nat.div_self hk_pos).symm
        _ ≤ m / k := Nat.div_le_div_right hk_le_m
    have hceil_le_q : (m + k - 1) / k ≤ q := by
      have hlt : m + k - 1 < k * (q + 1) := by
        rw [mul_add, mul_one]
        omega
      exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt)
    have hΔ' : (conflictGraph hT.isTree leaf q_cert).maxDegree < k := hΔ
    obtain ⟨B, hdisj, hcov, hindep, _, hlo, hhi⟩ :=
      SimpleGraph.exists_equitable_indepSet_partition_of_maxDegree_lt hΔ'
    let B_edges : Fin k → Set (Sym2 V) := fun i ↦ Subtype.val '' (B i : Set T.internalEdgeSet)
    let χ : Fin k → Finpartition (Finset.univ : Finset X) := fun i ↦
      edgeCutCharacter T leaf (B_edges i)
    let C : Finset (Finpartition (Finset.univ : Finset X)) := Finset.univ.image χ
    have hB_edges_disj : ∀ {i j : Fin k}, i ≠ j → Disjoint (B_edges i) (B_edges j) := by
      intro i j hij
      rw [Set.disjoint_left]
      rintro _ ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, heq⟩
      have hEq : e₁ = e₂ := Subtype.ext heq.symm
      exact Finset.disjoint_left.mp (hdisj trivial trivial hij) he₁ (hEq ▸ he₂)
    have hB_edges_nonempty : ∀ i : Fin k, ((B_edges i) ∩ T.edgeSet).Nonempty := fun i ↦ by
      have hcard_pos : 0 < (B i).card := by
        have := hlo i
        rw [hm_card] at this
        omega
      obtain ⟨e, he⟩ := Finset.card_pos.mp hcard_pos
      exact ⟨e.1, ⟨e, he, rfl⟩, (mem_internalEdgeSet_iff.mp e.2).1⟩
    have hχ_inj : Function.Injective χ := fun i j heq ↦ by
      by_contra hij
      exact edgeCutCharacter_ne_of_disjoint_nonempty hT.toIsPhylogeneticXTree
        (hB_edges_disj hij) (Or.inl (hB_edges_nonempty i)) heq
    have hcardC : C.card = k := by
      rw [Finset.card_image_of_injective _ hχ_inj, Finset.card_univ, Fintype.card_fin]
    have hC_r : ∀ ψ ∈ C, ψ.parts.card ≤ r := fun ψ hψ ↦ by
      rcases Finset.mem_image.mp hψ with ⟨i, _, rfl⟩
      have hle : (χ i).parts.card ≤ (B_edges i).ncard + 1 :=
        card_parts_edgeCutCharacter_le hT.isTree leaf (B_edges i)
      have hnc : (B_edges i).ncard = (B i).card := by
        dsimp only [B_edges]
        rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
      have hBi_le : (B i).card ≤ q := by
        have := hhi i
        rw [hm_card] at this
        exact this.trans hceil_le_q
      omega
    have hC_def : T.DefinesByCharacters leaf C := by
      refine ⟨fun ψ hψ ↦ ?_, fun {V'} _ {T'} {leaf'} hT' hC' ↦ ?_⟩
      · rcases Finset.mem_image.mp hψ with ⟨i, _, rfl⟩
        exact isConvexCharacter_edgeCutCharacter hT.isTree leaf (B_edges i)
      · refine hcert.nonempty_xTreeIso hT hT' fun e ↦ ?_
        have he_univ : e ∈ Finset.univ.biUnion B := hcov.symm ▸ Finset.mem_univ e
        obtain ⟨i, _, heB⟩ := Finset.mem_biUnion.mp he_univ
        have hχi' : T'.IsConvexCharacter leaf' (χ i) :=
          hC' (χ i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        have havoid : ∀ p₁ p₂ : Sym2 X, (q_cert e).toSym2 = s(p₁, p₂) →
            Disjoint (T.subtreeHull (leaf '' (p₁ : Set X))).edgeSet (B_edges i) := by
          intro p₁ p₂ hqp
          rw [Set.disjoint_left]
          rintro _ hx ⟨f, hfB, rfl⟩
          have hf_mem : f ∈ sameSideEdges hT.isTree leaf q_cert e :=
            (mem_sameSideEdges_iff_subtreeHull hT.isTree leaf q_cert).mpr ⟨p₁, p₂, hqp, Or.inl hx⟩
          by_cases hfe : f = e
          · subst hfe
            exact not_mem_sameSideEdges_self hT.isTree leaf q_cert (hcert.distinguishes f) hf_mem
          · have hnotAdj := hindep i (Finset.mem_coe.mpr heB) (Finset.mem_coe.mpr hfB) (Ne.symm hfe)
            exact hnotAdj
              ((conflictGraph_adj hT.isTree leaf q_cert).mpr ⟨Ne.symm hfe, Or.inl hf_mem⟩)
        exact displaysQuartet_of_isConvexCharacter_edgeCutCharacter (B := B_edges i) hT.isTree
          (hcert.distinguishes e) ⟨e, heB, rfl⟩ havoid hχi'
    exact ⟨C, (definesByRStateCharacters_def T leaf r C).mpr ⟨hC_def, hC_r⟩, hcardC⟩

private lemma sempleSteelThreshold_isBigO_linear_of_le {C : ℕ}
    (hC : ∀ {r : ℕ}, 2 ≤ r → sempleSteelThreshold r ≤ C * (r - 1) + 4) :
    (fun r : ℕ ↦ (sempleSteelThreshold r : ℝ)) =O[Filter.atTop] (fun r : ℕ ↦ (r : ℝ)) := by
  refine Asymptotics.isBigO_iff.2 ⟨(C : ℝ) + 4, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with r hr
  have hle : sempleSteelThreshold r ≤ (C + 4) * r := by
    have h1 := hC hr
    have h2 : C * (r - 1) ≤ C * r := Nat.mul_le_mul_left C (Nat.sub_le r 1)
    have h3 : 4 ≤ 4 * r := by omega
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hle

/-- **Section 7, Problem 1**: a positive answer to `BoundedConflictDegreeQuestion` implies a
linear upper bound `sempleSteelThreshold r ≤ Δ * (r - 1) + 4` (`2 ≤ r`), and hence `n_r = O(r)`. -/
theorem boundedConflictDegreeQuestion_imp_linear_threshold
    (hP1 : BoundedConflictDegreeQuestion) :
    ∃ Δ : ℕ,
      (∀ {r : ℕ}, 2 ≤ r → sempleSteelThreshold r ≤ Δ * (r - 1) + 4) ∧
      (fun r : ℕ ↦ (sempleSteelThreshold r : ℝ)) =O[Filter.atTop] (fun r : ℕ ↦ (r : ℝ)) := by
  classical
  obtain ⟨Δ, hΔ⟩ := boundedConflictDegreeQuestion_def.mp hP1
  have hle : ∀ {r : ℕ}, 2 ≤ r → sempleSteelThreshold r ≤ Δ * (r - 1) + 4 := by
    intro r hr
    have hmem : Δ * (r - 1) + 4 ∈ {N : ℕ | 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
        extremalDefiningCharacters r n = (n - 3 + (r - 1) - 1) / (r - 1)} := by
      refine ⟨by omega, fun n hn ↦ ?_⟩
      have hn4 : 4 ≤ n := by
        have h1 : 0 ≤ Δ * (r - 1) := Nat.zero_le _
        omega
      refine le_antisymm ?_ (semple_steel_lower_bound_extremalDefiningCharacters hr (by omega))
      rw [extremalDefiningCharacters_def]
      refine csSup_le' ?_
      rintro k ⟨T, leaf, hT, rfl⟩
      have hX4 : 4 ≤ Fintype.card (Fin n) := by simpa using hn4
      obtain ⟨q_cert, hcert, hdeg⟩ := hΔ hT hX4
      have : Finite T.internalEdgeSet := finite_internalEdgeSet_main T
      let _ : Fintype T.internalEdgeSet := Fintype.ofFinite T.internalEdgeSet
      let Γ := conflictGraph hT.isTree leaf q_cert
      have hdeg_le : ∀ e : T.internalEdgeSet, Γ.degree e ≤ Δ := fun e ↦ by
        rw [← SimpleGraph.ncard_neighborSet]
        have heq : Γ.neighborSet e = {f : T.internalEdgeSet | f ≠ e ∧
            ((∃ a b c d : Fin n, (q_cert e).toSym2 = s(s(a, b), s(c, d)) ∧
                (f.1 ∈ (hT.isTree.pathSubgraph (leaf a) (leaf b)).edgeSet ∨
                  f.1 ∈ (hT.isTree.pathSubgraph (leaf c) (leaf d)).edgeSet)) ∨
             (∃ a b c d : Fin n, (q_cert f).toSym2 = s(s(a, b), s(c, d)) ∧
                (e.1 ∈ (hT.isTree.pathSubgraph (leaf a) (leaf b)).edgeSet ∨
                  e.1 ∈ (hT.isTree.pathSubgraph (leaf c) (leaf d)).edgeSet)))} := by
          ext f
          rw [mem_neighborSet, conflictGraph_adj, ne_comm]
          simp only [Set.mem_ofPred_eq, mem_sameSideEdges_iff]
        rw [heq]
        exact hdeg e
      have hmax_le : Γ.maxDegree ≤ Δ :=
        SimpleGraph.maxDegree_le_of_forall_degree_le _ _ hdeg_le
      have hq_pos : 0 < r - 1 := by omega
      have hmul : (Δ + 1) * (r - 1) ≤ (Fintype.card (Fin n) - 3) + (r - 1) - 1 := by
        rw [Fintype.card_fin, add_mul, one_mul]
        omega
      have hk_ge : Δ + 1 ≤ (Fintype.card (Fin n) - 3 + (r - 1) - 1) / (r - 1) :=
        (Nat.le_div_iff_mul_le hq_pos).2 hmul
      have hlt : Γ.maxDegree < (Fintype.card (Fin n) - 3 + (r - 1) - 1) / (r - 1) := by
        omega
      obtain ⟨C, hCR, hCcard⟩ :=
        definesByRStateCharacters_of_conflictGraph_maxDegree_lt hT (by omega) hr hcert hlt
      have hmin_le : minDefiningCharacters T leaf r ≤ C.card := by
        rw [minDefiningCharacters_def]
        exact Nat.sInf_le ⟨C, hCR, rfl⟩
      simpa [hCcard] using hmin_le
    rw [sempleSteelThreshold_def]
    exact Nat.sInf_le hmem
  exact ⟨Δ, hle, sempleSteelThreshold_isBigO_linear_of_le hle⟩

/-- **Section 7, Problem 2**: a positive answer to `SemidyadicBlockPartitionQuestion` implies a
linear upper bound `sempleSteelThreshold r ≤ C * (r - 1) + 4` (`2 ≤ r`), and hence `n_r = O(r)`. -/
theorem semidyadicBlockPartitionQuestion_imp_linear_threshold
    (hP2 : SemidyadicBlockPartitionQuestion) :
    ∃ C : ℕ,
      (∀ {r : ℕ}, 2 ≤ r → sempleSteelThreshold r ≤ C * (r - 1) + 4) ∧
      (fun r : ℕ ↦ (sempleSteelThreshold r : ℝ)) =O[Filter.atTop] (fun r : ℕ ↦ (r : ℝ)) := by
  classical
  obtain ⟨C_const, hP2_spec⟩ := semidyadicBlockPartitionQuestion_def.mp hP2
  have hle : ∀ {r : ℕ}, 2 ≤ r → sempleSteelThreshold r ≤ C_const * (r - 1) + 4 := by
    intro r hr
    have hmem : C_const * (r - 1) + 4 ∈ {N : ℕ | 3 ≤ N ∧ ∀ n : ℕ, N ≤ n →
        extremalDefiningCharacters r n = (n - 3 + (r - 1) - 1) / (r - 1)} := by
      refine ⟨by omega, fun n hn ↦ ?_⟩
      have hn3 : 3 ≤ n := by omega
      refine le_antisymm ?_ (semple_steel_lower_bound_extremalDefiningCharacters hr hn3)
      rw [extremalDefiningCharacters_def]
      refine csSup_le' ?_
      rintro k ⟨T, leaf, hT, rfl⟩
      have hm_ge : C_const * (r - 1) + 1 ≤ Fintype.card (Fin n) - 3 := by
        rw [Fintype.card_fin]
        omega
      obtain ⟨B, _, _, _, hB_card, hcl⟩ :=
        hP2_spec hr hT (by simpa using hn3) hm_ge
      let m := Fintype.card (Fin n) - 3
      let k_num := (m + (r - 1) - 1) / (r - 1)
      let χ : Fin k_num → Finpartition (Finset.univ : Finset (Fin n)) := fun i ↦
        edgeCutCharacter T leaf (B i)
      let C_chars : Finset (Finpartition (Finset.univ : Finset (Fin n))) := Finset.univ.image χ
      let Q₀ : Set (Quartet (Fin n)) := {q : Quartet (Fin n) |
        ∃ i : Fin k_num, ∃ a b c d : Fin n, q.toSym2 = s(s(a, b), s(c, d)) ∧
          (χ i).part a = (χ i).part b ∧ (χ i).part c = (χ i).part d ∧
          (χ i).part a ≠ (χ i).part c}
      have hconv : ∀ ψ ∈ C_chars, T.IsConvexCharacter leaf ψ := by
        intro ψ hψ
        rcases Finset.mem_image.mp hψ with ⟨i, _, rfl⟩
        exact isConvexCharacter_edgeCutCharacter hT.isTree leaf (B i)
      have hparts : ∀ ψ ∈ C_chars, ψ.parts.card ≤ r := by
        intro ψ hψ
        rcases Finset.mem_image.mp hψ with ⟨i, _, rfl⟩
        dsimp only [χ]
        have h1 := card_parts_edgeCutCharacter_le hT.isTree leaf (B i)
        have h2 := hB_card i
        omega
      have hdef : T.DefinesByCharacters leaf C_chars := by
        refine ⟨hconv, fun {V'} _ {T'} {leaf'} hT' hC' ↦ ?_⟩
        refine hT.nonempty_xTreeIso_of_forall_displaysQuartet hT' fun q hq ↦ ?_
        have hq_cl : SemidyadicClosure Q₀ q := by
          change q ∈ {q : Quartet (Fin n) | SemidyadicClosure Q₀ q}
          rw [hcl]
          exact hq
        refine displaysQuartet_semidyadicClosure hT'.isTree (fun r₀ hr₀ ↦ ?_) hq_cl
        rcases hr₀ with ⟨i, a, b, c, d, hr₀_eq, hab, hcd, hac⟩
        have hψ' : T'.IsConvexCharacter leaf' (χ i) :=
          hC' (χ i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        exact displaysQuartet_of_isConvexCharacter hψ' hr₀_eq hab hcd hac
      have hC_card : C_chars.card ≤ k_num := by
        calc C_chars.card ≤ (Finset.univ : Finset (Fin k_num)).card := Finset.card_image_le
          _ = k_num := Finset.card_fin k_num
      have hmin_le : minDefiningCharacters T leaf r ≤ C_chars.card := by
        rw [minDefiningCharacters_def]
        exact Nat.sInf_le ⟨C_chars, (definesByRStateCharacters_def T leaf r C_chars).mpr
          ⟨hdef, hparts⟩, rfl⟩
      simpa [m, k_num] using hmin_le.trans hC_card
    rw [sempleSteelThreshold_def]
    exact Nat.sInf_le hmem
  exact ⟨C_const, hle, sempleSteelThreshold_isBigO_linear_of_le hle⟩

end Discussion

end Papers.arxiv_2606_06905
