module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjing Chen, Yixin Chen, Victoria G.
   Crawford, "Bicriteria Algorithms for Submodular Cover with Partition and Fairness
   Constraints", arXiv:2601.11755, https://arxiv.org/abs/2601.11755. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Matroid.PSystem
public import CslibFrontier.Algorithms.Lean.Submodular.MatroidGreedy
public import Papers.arxiv_2601_11755.Defs
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fair Submodular Cover and Algorithm `Block-Fair-Bi`

This module formalizes Appendix D (`main.tex:937-996`) of `arXiv:2601.11755`:

1. The **fairness matroid** `ℳ_fair` (`IsFairMatroidIndep`, `fairnessMatroid : Matroid α`, and
   `isPSystem_fairnessIndep : IsPSystem ... 1`), whose independent sets satisfy
   `|B ∩ U_c| ≤ u_c` for all `c` and `∑ c, max(|B ∩ U_c|, l_c) ≤ κ`.
2. **Algorithm `Block-Fair-Bi`** (`blockFairBi`), built directly on top of
   `Cslib.Algorithms.Lean.Submodular.submodularMatroidGreedy`.
3. **Lemma `lem:fair`** (`main.tex:948-983`, `block_fair_bi_round_lemma`): per-round gain
   `f(S_{i+1}) - f(S_i) ≥ f(OPT) - f(S_{i+1})` and scaled fairness bounds
   `|S_i ∩ U_c| ≤ u_c * i` and `∑ c, max(|S_i ∩ U_c|, l_c * i) ≤ κ * i`.
4. **Theorem `thm:fair_greedy`** (`main.tex:940-995`, `block_fair_bi_guarantee`):
   `(1 - ε)` objective approximation and `φ = ⌈ln(1/ε)/ln 2⌉`-scaled fairness guarantees.

## Main definitions

* `Papers.arxiv_2601_11755.IsFairMatroidIndep`: independence in the fairness matroid `ℳ_fair`.
* `Papers.arxiv_2601_11755.fairnessMatroid`: the fairness matroid as a Mathlib `Matroid α`.
* `Papers.arxiv_2601_11755.blockFairBi`: Algorithm `Block-Fair-Bi`.

## Main results

* `Papers.arxiv_2601_11755.isPSystem_fairnessIndep`: `ℳ_fair` is a `1`-system (matroid).
* `Papers.arxiv_2601_11755.block_fair_bi_round_lemma`: **Lemma `lem:fair`** (`main.tex:948-983`).
* `Papers.arxiv_2601_11755.block_fair_bi_guarantee`: **Theorem `thm:fair_greedy`**
  (`main.tex:940-995`).
-/

public section

namespace Papers.arxiv_2601_11755

open Cslib.Algorithms.Lean.Submodular
open Cslib.Algorithms.Lean.Matroid

section FairnessMatroid

variable {α ι : Type*} [DecidableEq α] [Fintype ι]

/-- Independence in the fairness matroid `ℳ_fair` (`main.tex:956-957, 973`):
`B ⊆ P.ground`, `|B ∩ U_c| ≤ u_c` for every group `c`, and `∑ c, max(|B ∩ U_c|, l_c) ≤ κ`. -/
structure IsFairMatroidIndep (P : DisjointPartition α ι) (l u : ι → ℕ) (κ : ℕ)
    (B : Finset α) : Prop where
  /-- `B` is a subset of the ground set `U`. -/
  subset : B ⊆ P.ground
  /-- Upper bound `|B ∩ U_c| ≤ u_c` for every group `c`. -/
  upper : ∀ c : ι, (B ∩ P.part c).card ≤ u c
  /-- Combined cardinality/lower-bound budget `∑ c, max(|B ∩ U_c|, l_c) ≤ κ`. -/
  fair_sum : ∑ c : ι, max (B ∩ P.part c).card (l c) ≤ κ

/-- The empty set is independent in `ℳ_fair` whenever `∑ c, l_c ≤ κ`. -/
theorem isFairMatroidIndep_empty {P : DisjointPartition α ι} {l u : ι → ℕ} {κ : ℕ}
    (hlκ : ∑ c : ι, l c ≤ κ) :
    IsFairMatroidIndep P l u κ ∅ :=
  ⟨Finset.empty_subset _, fun _ => by simp, by simpa using hlκ⟩

/-- Independence in `ℳ_fair` is closed under subsets. -/
theorem IsFairMatroidIndep.of_subset {P : DisjointPartition α ι} {l u : ι → ℕ} {κ : ℕ}
    {A B : Finset α} (hB : IsFairMatroidIndep P l u κ B) (hAB : A ⊆ B) :
    IsFairMatroidIndep P l u κ A := by
  refine ⟨hAB.trans hB.subset, fun c =>
    (Finset.card_le_card (Finset.inter_subset_inter_right hAB)).trans (hB.upper c), ?_⟩
  refine (Finset.sum_le_sum fun c _ => ?_).trans hB.fair_sum
  exact max_le_max_right (l c) (Finset.card_le_card (Finset.inter_subset_inter_right hAB))

/-- Finite augmentation (exchange) axiom for `ℳ_fair`: if `S, T ∈ ℳ_fair` and `|S| < |T|`,
there exists `t ∈ T \ S` such that `insert t S ∈ ℳ_fair`. -/
theorem IsFairMatroidIndep.augment {P : DisjointPartition α ι} {l u : ι → ℕ} {κ : ℕ}
    {S T : Finset α} (hS : IsFairMatroidIndep P l u κ S) (hT : IsFairMatroidIndep P l u κ T)
    (hlt : S.card < T.card) :
    ∃ t ∈ T, t ∉ S ∧ IsFairMatroidIndep P l u κ (insert t S) := by
  classical
  let a : ι → ℕ := fun c => (S ∩ P.part c).card
  let b : ι → ℕ := fun c => (T ∩ P.part c).card
  have hsum_a : ∑ c : ι, a c = S.card := (P.card_eq_sum_inter_part hS.subset).symm
  have hsum_b : ∑ c : ι, b c = T.card := (P.card_eq_sum_inter_part hT.subset).symm
  -- Helper: given a group `c₀` with `a c₀ < b c₀`, find `t ∈ (T ∩ U_{c₀}) \ S`
  have hpick : ∀ c₀ : ι, a c₀ < b c₀ →
      ∃ t ∈ T, t ∉ S ∧ t ∈ P.part c₀ ∧
        (insert t S ∩ P.part c₀).card = a c₀ + 1 ∧
        ∀ c' : ι, c' ≠ c₀ → (insert t S ∩ P.part c').card = a c' := by
    intro c₀ hc₀
    have hnot_sub : ¬ (T ∩ P.part c₀ ⊆ S ∩ P.part c₀) := fun hsub =>
      hc₀.not_ge (Finset.card_le_card hsub)
    obtain ⟨t, htT, htnotS⟩ := Finset.not_subset.mp hnot_sub
    have ht_in_T : t ∈ T := (Finset.mem_inter.mp htT).1
    have ht_in_c₀ : t ∈ P.part c₀ := (Finset.mem_inter.mp htT).2
    have ht_not_S : t ∉ S := fun h => htnotS (Finset.mem_inter.mpr ⟨h, ht_in_c₀⟩)
    refine ⟨t, ht_in_T, ht_not_S, ht_in_c₀, ?_, fun c' hc' => ?_⟩
    · have heq : insert t S ∩ P.part c₀ = insert t (S ∩ P.part c₀) := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hxS, hxc⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxS, hxc⟩
        · rintro (rfl | ⟨hxS, hxc⟩)
          · exact ⟨Or.inl rfl, ht_in_c₀⟩
          · exact ⟨Or.inr hxS, hxc⟩
      rw [heq, Finset.card_insert_of_notMem htnotS]
    · have ht_not_c' : t ∉ P.part c' :=
        Finset.disjoint_left.mp (P.pairwise_disjoint hc'.symm) ht_in_c₀
      have heq : insert t S ∩ P.part c' = S ∩ P.part c' := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hxS, hxc'⟩
          · exact absurd hxc' ht_not_c'
          · exact ⟨hxS, hxc'⟩
        · rintro ⟨hxS, hxc'⟩
          exact ⟨Or.inr hxS, hxc'⟩
      rw [heq]
  -- Case 1: some group `c₀` is currently below its lower bound `l c₀` and has `a c₀ < b c₀`
  by_cases hcase1 : ∃ c₀ : ι, a c₀ < l c₀ ∧ a c₀ < b c₀
  · obtain ⟨c₀, hlt_l, hlt_b⟩ := hcase1
    obtain ⟨t, htT, htS, htc₀, hcard_c₀, hcard_other⟩ := hpick c₀ hlt_b
    refine ⟨t, htT, htS, Finset.insert_subset (hT.subset htT) hS.subset, fun c => ?_, ?_⟩
    · by_cases hc : c = c₀
      · subst hc; rw [hcard_c₀]; exact Nat.succ_le_of_lt (hlt_b.trans_le (hT.upper c))
      · rw [hcard_other c hc]; exact hS.upper c
    · have hsum_eq :
          (∑ c : ι, max (insert t S ∩ P.part c).card (l c)) = ∑ c : ι, max (a c) (l c) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hc : c = c₀
        · subst hc
          rw [hcard_c₀, Nat.max_eq_right (Nat.succ_le_of_lt hlt_l), Nat.max_eq_right hlt_l.le]
        · rw [hcard_other c hc]
      rw [hsum_eq]
      exact hS.fair_sum
  · -- Case 2: every group with `a c < l c` satisfies `b c ≤ a c`
    push Not at hcase1
    have hper_c : ∀ c : ι, max (a c) (l c) + b c ≤ max (b c) (l c) + a c := by
      intro c
      by_cases hlt_l : a c < l c
      · have hba : b c ≤ a c := hcase1 c hlt_l
        rw [Nat.max_eq_right hlt_l.le, Nat.max_eq_right (hba.trans hlt_l.le)]
        omega
      · have hge : l c ≤ a c := Nat.le_of_not_lt hlt_l
        rw [Nat.max_eq_left hge]
        have := Nat.le_max_left (b c) (l c)
        omega
    have hsum_ineq :
        (∑ c : ι, max (a c) (l c)) + T.card ≤ (∑ c : ι, max (b c) (l c)) + S.card := by
      rw [← hsum_a, ← hsum_b, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun c _ => hper_c c
    have hfair_lt : ∑ c : ι, max (a c) (l c) < κ := by
      have hTfair : ∑ c : ι, max (b c) (l c) ≤ κ := hT.fair_sum
      omega
    -- Since `∑ a c < ∑ b c`, some group `c₀` satisfies `a c₀ < b c₀`
    have hex_c₀ : ∃ c₀ : ι, a c₀ < b c₀ := by
      by_contra hall
      push Not at hall
      have hge : T.card ≤ S.card := by
        rw [← hsum_a, ← hsum_b]
        exact Finset.sum_le_sum fun c _ => hall c
      omega
    obtain ⟨c₀, hlt_b⟩ := hex_c₀
    obtain ⟨t, htT, htS, htc₀, hcard_c₀, hcard_other⟩ := hpick c₀ hlt_b
    refine ⟨t, htT, htS, Finset.insert_subset (hT.subset htT) hS.subset, fun c => ?_, ?_⟩
    · by_cases hc : c = c₀
      · subst hc; rw [hcard_c₀]; exact Nat.succ_le_of_lt (hlt_b.trans_le (hT.upper c))
      · rw [hcard_other c hc]; exact hS.upper c
    · have hsum_le :
          (∑ c : ι, max (insert t S ∩ P.part c).card (l c)) ≤
            (∑ c : ι, max (a c) (l c)) + 1 := by
        have hstep : ∀ c : ι,
            max (insert t S ∩ P.part c).card (l c) ≤
              max (a c) (l c) + if c = c₀ then 1 else 0 := by
          intro c
          by_cases hc : c = c₀
          · subst hc; rw [hcard_c₀]; simp; omega
          · rw [hcard_other c hc]; simp [hc]
        calc ∑ c : ι, max (insert t S ∩ P.part c).card (l c)
            ≤ ∑ c : ι, (max (a c) (l c) + if c = c₀ then 1 else 0) :=
              Finset.sum_le_sum fun c _ => hstep c
          _ = (∑ c : ι, max (a c) (l c)) + ∑ c : ι, if c = c₀ then 1 else 0 :=
              Finset.sum_add_distrib
          _ = (∑ c : ι, max (a c) (l c)) + 1 := by simp
      omega

/-- The fairness matroid `ℳ_fair` realized as a genuine Mathlib `Matroid α` on ground set
`P.ground` (assuming `∑ c, l c ≤ κ`). -/
noncomputable def fairnessMatroid (P : DisjointPartition α ι) (l u : ι → ℕ) (κ : ℕ)
    (hlκ : ∑ c : ι, l c ≤ κ) : Matroid α :=
  let Ind : Set α → Prop := fun I =>
    ∃ S : Finset α, (S : Set α) = I ∧ IsFairMatroidIndep P l u κ S
  have hsub : ∀ ⦃I J : Set α⦄, Ind J → I ⊆ J → Ind I := by
    rintro I J ⟨T, rfl, hT⟩ hIJ
    have hIfin : I.Finite := T.finite_toSet.subset hIJ
    refine ⟨hIfin.toFinset, hIfin.coe_toFinset, hT.of_subset ?_⟩
    intro x hx
    exact Finset.mem_coe.mp (hIJ (hIfin.mem_toFinset.mp hx))
  (IndepMatroid.ofFinitary (P.ground : Set α) Ind
    ⟨∅, Finset.coe_empty, isFairMatroidIndep_empty hlκ⟩
    hsub
    (by
      intro I B hI hImax hBmax
      rcases hI with ⟨S, rfl, hS⟩
      rcases hBmax.1 with ⟨T, rfl, hT⟩
      -- If `S.card < T.card`, `hS.augment` gives `t ∈ T \ S` directly!
      by_cases hlt : S.card < T.card
      · obtain ⟨t, htT, htS, hins⟩ := hS.augment hT hlt
        exact ⟨t, ⟨Finset.mem_coe.mpr htT, fun h => htS (Finset.mem_coe.mp h)⟩,
          insert t S, Finset.coe_insert t S, hins⟩
      · -- Otherwise `T.card ≤ S.card`. Since `S` is not maximal, there is `e ∉ S` with
        -- `insert e S` independent, so `(insert e S).card > T.card`; then `hT.augment` would
        -- extend `T`, contradicting maximality of `T`!
        have hex_ins : ∃ e ∉ (S : Set α), Ind (insert e (S : Set α)) := by
          by_contra hnone
          push Not at hnone
          apply hImax
          refine ⟨⟨S, rfl, hS⟩, fun J hJ hSJ => ?_⟩
          intro x hxJ
          by_contra hxS
          exact hnone x hxS (hsub hJ (Set.insert_subset hxJ hSJ))
        obtain ⟨e, heS, hSe⟩ := hex_ins
        rcases hSe with ⟨S', hS'eq, hS'⟩
        have heS' : e ∉ S := fun h => heS (Finset.mem_coe.mp h)
        have hS'_eq : S' = insert e S := by
          ext x
          have hx := congrArg (x ∈ ·) hS'eq
          simpa using hx
        subst hS'_eq
        have hTlt : T.card < (insert e S).card := by
          rw [Finset.card_insert_of_notMem heS']
          omega
        obtain ⟨x, hxins, hxnotT, hxT⟩ := hT.augment hS' hTlt
        exfalso
        exact hBmax.not_prop_of_ssuperset
          (Set.ssubset_insert (show x ∉ (T : Set α) from fun h => hxnotT (Finset.mem_coe.mp h)))
          ⟨insert x T, Finset.coe_insert x T, hxT⟩)
    (by
      intro I hfin
      have hIsub : I ⊆ (P.ground : Set α) := by
        intro x hx
        obtain ⟨S, hSeq, hS⟩ := hfin {x} (Set.singleton_subset_iff.mpr hx) (Set.finite_singleton x)
        have hxS : x ∈ S := Finset.mem_coe.mp (hSeq.symm ▸ Set.mem_singleton x)
        exact Finset.mem_coe.mpr (hS.subset hxS)
      have hIfin : I.Finite := P.ground.finite_toSet.subset hIsub
      exact hfin I (Set.Subset.refl I) hIfin)
    (by
      rintro _ ⟨S, rfl, hS⟩
      exact Finset.coe_subset.mpr hS.subset)).matroid

theorem fairnessMatroid_indep_finset_iff {P : DisjointPartition α ι} {l u : ι → ℕ} {κ : ℕ}
    (hlκ : ∑ c : ι, l c ≤ κ) {S : Finset α} :
    (fairnessMatroid P l u κ hlκ).Indep (S : Set α) ↔ IsFairMatroidIndep P l u κ S := by
  change (∃ T : Finset α, (T : Set α) = (S : Set α) ∧ IsFairMatroidIndep P l u κ T) ↔ _
  constructor
  · rintro ⟨T, hTS, hT⟩
    have : T = S := Finset.coe_injective hTS
    exact this ▸ hT
  · intro hS
    exact ⟨S, rfl, hS⟩

/-- Decidable Boolean independence test for `ℳ_fair`, passed directly to
`Cslib.Algorithms.Lean.Submodular.submodularMatroidGreedy`. -/
noncomputable def fairnessIndepBool (P : DisjointPartition α ι) (l u : ι → ℕ) (κ : ℕ)
    (B : Finset α) : Bool :=
  @decide (IsFairMatroidIndep P l u κ B) (Classical.propDecidable _)

theorem fairnessIndepBool_eq_true_iff {P : DisjointPartition α ι} {l u : ι → ℕ} {κ : ℕ}
    {B : Finset α} :
    fairnessIndepBool P l u κ B = true ↔ IsFairMatroidIndep P l u κ B := by
  simp only [fairnessIndepBool, decide_eq_true_eq]

/-- `ℳ_fair` is a `1`-system on finite sets (via `isPSystem_matroid` on `fairnessMatroid`). -/
theorem isPSystem_fairnessIndep {P : DisjointPartition α ι} {l u : ι → ℕ} {κ : ℕ}
    (hlκ : ∑ c : ι, l c ≤ κ) :
    IsPSystem (fun B : Finset α => fairnessIndepBool P l u κ B = true) 1 :=
  (isPSystem_matroid (fairnessMatroid P l u κ hlκ)).of_iff fun B => by
    rw [fairnessIndepBool_eq_true_iff, fairnessMatroid_indep_finset_iff hlκ]

end FairnessMatroid

/-! ## Algorithm `Block-Fair-Bi`, Lemma `lem:fair`, and Theorem `thm:fair_greedy` -/

section BlockFairBi

variable {α ι : Type*} [DecidableEq α] [Fintype ι]

/-- One chunk (round) of `Block-Fair-Bi`: runs `submodularMatroidGreedy` on the residual
objective `B ↦ f (S ∪ B)` over `ℳ_fair` and adds the resulting basis `B_i` to `S`
(`main.tex:946, 961`). -/
noncomputable def blockFairBiChunk (P : DisjointPartition α ι) (f : Finset α → ℝ)
    (l u : ι → ℕ) (κ : ℕ) (S : Finset α) : Finset α :=
  S ∪ submodularMatroidGreedy (fun B => f (S ∪ B)) (fairnessIndepBool P l u κ) P.ground.toList

/-- Prefix of `i` chunks of `Block-Fair-Bi` starting from `∅`. -/
noncomputable def blockFairBiPrefix (P : DisjointPartition α ι) (f : Finset α → ℝ)
    (l u : ι → ℕ) (κ : ℕ) : ℕ → Finset α
  | 0 => ∅
  | i + 1 => blockFairBiChunk P f l u κ (blockFairBiPrefix P f l u κ i)

/-- Number of chunks `φ = max 1 ⌈ln(1/ε) / ln 2⌉` of `Block-Fair-Bi` (`main.tex:950, 986`). -/
noncomputable def fairBiRounds (ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (Real.log (1 / ε) / Real.log 2))

theorem log_div_log_two_le_fairBiRounds (ε : ℝ) :
    Real.log (1 / ε) / Real.log 2 ≤ (fairBiRounds ε : ℝ) :=
  (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)

/-- **Algorithm `Block-Fair-Bi`** (`main.tex:940-995`). -/
noncomputable def blockFairBi (P : DisjointPartition α ι) (f : Finset α → ℝ)
    (l u : ι → ℕ) (κ : ℕ) (ε : ℝ) : Finset α :=
  blockFairBiPrefix P f l u κ (fairBiRounds ε)

/-- **Lemma `lem:fair`** (`main.tex:948-983`):
For every `i : ℕ` and every `OPT ∈ ℳ_fair`, letting `S_i = blockFairBiPrefix ... i`:
1. `f(OPT) - f(S_{i+1}) ≤ f(S_{i+1}) - f(S_i)`;
2. `S_i ⊆ P.ground`;
3. `|S_i ∩ U_c| ≤ u_c * i` for every group `c`;
4. `∑ c, max(|S_i ∩ U_c|, l_c * i) ≤ κ * i`. -/
theorem block_fair_bi_round_lemma {P : DisjointPartition α ι}
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f)
    {l u : ι → ℕ} {κ : ℕ} (hlκ : ∑ c : ι, l c ≤ κ)
    {OPT : Finset α} (hOPT : IsFairMatroidIndep P l u κ OPT) :
    ∀ i : ℕ,
      let Si := blockFairBiPrefix P f l u κ i
      let Snext := blockFairBiPrefix P f l u κ (i + 1)
      f OPT - f Snext ≤ f Snext - f Si ∧
      Si ⊆ P.ground ∧
      (∀ c : ι, (Si ∩ P.part c).card ≤ u c * i) ∧
      ∑ c : ι, max (Si ∩ P.part c).card (l c * i) ≤ κ * i := by
  have hsys := isPSystem_fairnessIndep (P := P) (l := l) (u := u) (κ := κ) hlκ
  -- Part A: one-round gain bound directly via `CslibFrontier` `submodularMatroidGreedy`!
  have hgain : ∀ i : ℕ,
      f OPT - f (blockFairBiPrefix P f l u κ (i + 1)) ≤
        f (blockFairBiPrefix P f l u κ (i + 1)) - f (blockFairBiPrefix P f l u κ i) := by
    intro i
    set Si := blockFairBiPrefix P f l u κ i
    let g : Finset α → ℝ := fun B => f (Si ∪ B)
    have hg_sub : IsSubmodular g := isSubmodular_union_left hf Si
    have hg_mono : Monotone g := monotone_union_left hmono Si
    have hOPT_list : OPT ⊆ P.ground.toList.toFinset := by
      simpa using hOPT.subset
    have hmg := add_nsmul_le_succ_nsmul_submodularMatroidGreedy hg_sub hg_mono hsys
      (fairnessIndepBool_eq_true_iff.mpr hOPT) hOPT_list
    simp only [one_nsmul, Nat.reduceAdd, two_nsmul] at hmg
    have hOPT_le : f OPT ≤ g OPT := hmono Finset.subset_union_right
    have hg0 : g ∅ = f Si := by simp [g]
    have hgG : g (submodularMatroidGreedy g (fairnessIndepBool P l u κ) P.ground.toList) =
        f (blockFairBiPrefix P f l u κ (i + 1)) := rfl
    rw [hg0, hgG] at hmg
    linarith
  -- Part B: ground containment and scaled fairness bounds by induction on `i`
  have hfair : ∀ i : ℕ,
      blockFairBiPrefix P f l u κ i ⊆ P.ground ∧
      (∀ c : ι, (blockFairBiPrefix P f l u κ i ∩ P.part c).card ≤ u c * i) ∧
      ∑ c : ι, max (blockFairBiPrefix P f l u κ i ∩ P.part c).card (l c * i) ≤ κ * i := by
    intro i
    induction i with
    | zero =>
      simp [blockFairBiPrefix]
    | succ i ih =>
      obtain ⟨hsub_i, hupper_i, hsum_i⟩ := ih
      set Si := blockFairBiPrefix P f l u κ i
      set Bi := submodularMatroidGreedy (fun B => f (Si ∪ B))
        (fairnessIndepBool P l u κ) P.ground.toList
      have hBi : IsFairMatroidIndep P l u κ Bi :=
        fairnessIndepBool_eq_true_iff.mp (indep_submodularMatroidGreedy hsys.indep_empty _)
      have hSnext_eq : blockFairBiPrefix P f l u κ (i + 1) = Si ∪ Bi := rfl
      rw [hSnext_eq]
      have hcard_union : ∀ c : ι,
          ((Si ∪ Bi) ∩ P.part c).card ≤ (Si ∩ P.part c).card + (Bi ∩ P.part c).card := by
        intro c
        rw [Finset.union_inter_distrib_right]
        exact Finset.card_union_le _ _
      refine ⟨Finset.union_subset hsub_i hBi.subset, fun c => ?_, ?_⟩
      · calc ((Si ∪ Bi) ∩ P.part c).card
            ≤ (Si ∩ P.part c).card + (Bi ∩ P.part c).card := hcard_union c
          _ ≤ u c * i + u c := Nat.add_le_add (hupper_i c) (hBi.upper c)
          _ = u c * (i + 1) := by ring
      · have hmax_step : ∀ c : ι,
            max ((Si ∪ Bi) ∩ P.part c).card (l c * (i + 1)) ≤
              max (Si ∩ P.part c).card (l c * i) + max (Bi ∩ P.part c).card (l c) := by
          intro c
          have h1 := hcard_union c
          have h2 : l c * (i + 1) = l c * i + l c := by ring
          rw [h2]
          exact (max_le_max_right _ h1).trans (by omega)
        calc ∑ c : ι, max ((Si ∪ Bi) ∩ P.part c).card (l c * (i + 1))
            ≤ ∑ c : ι, (max (Si ∩ P.part c).card (l c * i) + max (Bi ∩ P.part c).card (l c)) :=
              Finset.sum_le_sum fun c _ => hmax_step c
          _ = (∑ c : ι, max (Si ∩ P.part c).card (l c * i)) +
                ∑ c : ι, max (Bi ∩ P.part c).card (l c) := Finset.sum_add_distrib
          _ ≤ κ * i + κ := Nat.add_le_add hsum_i hBi.fair_sum
          _ = κ * (i + 1) := by ring
  intro i
  exact ⟨hgain i, (hfair i).1, (hfair i).2.1, (hfair i).2.2⟩

/-- **Theorem `thm:fair_greedy`** (`main.tex:940-995`):
For monotone submodular `f` with `0 ≤ f ∅`, `∑ c, l c ≤ κ`, error parameter `ε > 0`, and any
`OPT ∈ ℳ_fair`, Algorithm `Block-Fair-Bi` returns `S` (with `φ = fairBiRounds ε`)
satisfying:
1. `(1 - ε) * f(OPT) ≤ f(S)`;
2. `S ⊆ P.ground`;
3. `|S ∩ U_c| ≤ u_c * φ` for every group `c`;
4. `∑ c, max(|S ∩ U_c|, l_c * φ) ≤ κ * φ`. -/
theorem block_fair_bi_guarantee {P : DisjointPartition α ι}
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    {l u : ι → ℕ} {κ : ℕ} (hlκ : ∑ c : ι, l c ≤ κ)
    {ε : ℝ} (hε0 : 0 < ε)
    {OPT : Finset α} (hOPT : IsFairMatroidIndep P l u κ OPT) :
    let S := blockFairBi P f l u κ ε
    let φ := fairBiRounds ε
    (1 - ε) * f OPT ≤ f S ∧
    S ⊆ P.ground ∧
    (∀ c : ι, (S ∩ P.part c).card ≤ u c * φ) ∧
    ∑ c : ι, max (S ∩ P.part c).card (l c * φ) ≤ κ * φ := by
  have hlem := block_fair_bi_round_lemma hf hmono hlκ hOPT
  have hrec : ∀ i : ℕ,
      (f (blockFairBiPrefix P f l u κ i) + f OPT) / 2 ≤
        f (blockFairBiPrefix P f l u κ (i + 1)) := by
    intro i
    have hi := (hlem i).1
    linarith
  have hval := half_recurrence_le (by simpa [blockFairBiPrefix] using hf0) hrec (fairBiRounds ε)
  have hfOPT_nn : 0 ≤ f OPT := nonneg_of_empty_nonneg_of_monotone hf0 hmono OPT
  have h1eps := one_sub_eps_le_one_sub_inv_two_pow hε0 (log_div_log_two_le_fairBiRounds ε)
  have hfair := hlem (fairBiRounds ε)
  exact ⟨(mul_le_mul_of_nonneg_right h1eps hfOPT_nn).trans hval,
    hfair.2.1, hfair.2.2.1, hfair.2.2.2⟩

end BlockFairBi

end Papers.arxiv_2601_11755
