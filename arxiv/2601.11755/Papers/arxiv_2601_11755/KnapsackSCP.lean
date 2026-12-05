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

public import Papers.arxiv_2601_11755.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Monotone Submodular Cover with Knapsack Partition Constraints (SCKP / SMKP)

This module formalizes Section 2.2 and Appendix C (`main.tex:428-474, 723-936`) of
`arXiv:2601.11755`:

1. **Lemma `lem:SCKP_prob_equivalence`** (`main.tex:760-802`): equivalence bounds between the
   relaxed balanced-cost problem `(P1)` and SCKP `(P2)` (plus a sharpness counterexample showing
   that `(P1)` can be infeasible when `∑ j, p j < 1`).
2. **Algorithm `procd:ksm` (`greedy-knapsack-bi`)** (`main.tex:432-459`),
   **Lemma `lem:knapsack`** (`main.tex:813-863`), and **Theorem `thm:SM_knapsack`**
   (`main.tex:806-882`): `(1 - ε, 2 ⌈ln(1/ε)/ln 2⌉)`-bicriteria approximation for monotone SMKP.
3. **Algorithm `alg:convk` (`convert`)** (`main.tex:903-917`), **Theorem `thm:convk`**
   (`main.tex:891-898, 918-935`), and the **SCKP Corollary** (`main.tex:465-473`):
   converting any `(γ, β)`-bicriteria SMKP algorithm into a `(β(1 + α), γ)`-bicriteria SCKP
   algorithm, and specializing to `greedy-knapsack-bi`.

## Main definitions

* `Papers.arxiv_2601_11755.greedyKnapsackBi`: Algorithm `procd:ksm` (`greedy-knapsack-bi`).
* `Papers.arxiv_2601_11755.convertKnapsack`: Algorithm `alg:convk` (`convert`).

## Main results

* `Papers.arxiv_2601_11755.sckp_equiv_part1`,
  `Papers.arxiv_2601_11755.sckp_equiv_part2`: **Lemma `lem:SCKP_prob_equivalence`**.
* `Papers.arxiv_2601_11755.sckp_equiv_part2_infeasible_lt_one`: sharpness witness when
  `∑ j, p j < 1`.
* `Papers.arxiv_2601_11755.knapsack_part_lemma`: **Lemma `lem:knapsack`**.
* `Papers.arxiv_2601_11755.greedy_knapsack_bi_guarantee`: **Theorem `thm:SM_knapsack`**.
* `Papers.arxiv_2601_11755.convert_knapsack_guarantee`: **Theorem `thm:convk`**.
* `Papers.arxiv_2601_11755.sckp_block_greedy_corollary`: **SCKP Corollary** (`main.tex:465-473`).
-/

public section

namespace Papers.arxiv_2601_11755

open Cslib.Algorithms.Lean.Submodular

/-! ## Lemma `lem:SCKP_prob_equivalence` (`main.tex:760-802`) -/

section SCKPEquivalence

variable {α ι : Type*} [DecidableEq α] [Fintype ι]

/-- **Lemma `lem:SCKP_prob_equivalence`, Part 1** (`main.tex:763, 769-775`):
If `OPT₁` is feasible for `(P1)` and `p j > 0` for all `j`, then `OPT₁` is feasible for SCKP `(P2)`
with budget `v = c(OPT₁) + max_{i} (c_i / p_i)`, so any optimal value `v_OPT` of `(P2)` satisfies
`v_OPT ≤ c(OPT₁) + max_{i} (c_i / p_i)`. -/
theorem sckp_equiv_part1 [Nonempty ι] {P : DisjointPartition α ι}
    {f : Finset α → ℝ} {c : α → ℝ} {p : ι → ℝ} (hp : ∀ j, 0 < p j)
    {τ v_OPT : ℝ} {OPT₁ : Finset α}
    (hOPT₁ : IsSCKP1Feasible P f c p τ OPT₁)
    (hv_min : ∀ S v, IsSCKPFeasible P f c p τ v S → v_OPT ≤ v) :
    v_OPT ≤ modularSum c OPT₁ +
      Finset.univ.sup' Finset.univ_nonempty (fun j => maxPartCost P c j / p j) := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j => maxPartCost P c j / p j)
  have hfeas : IsSCKPFeasible P f c p τ (modularSum c OPT₁ + M) OPT₁ := by
    refine ⟨⟨hOPT₁.subset, fun j => ?_⟩, hOPT₁.cover⟩
    have hleM : maxPartCost P c j / p j ≤ M :=
      Finset.le_sup' (f := fun i => maxPartCost P c i / p i) (Finset.mem_univ j)
    have hmul : maxPartCost P c j ≤ p j * M := by
      have := mul_le_mul_of_nonneg_left hleM (hp j).le
      rwa [mul_div_cancel₀ _ (hp j).ne'] at this
    calc modularSum c (OPT₁ ∩ P.part j)
        ≤ p j * modularSum c OPT₁ + maxPartCost P c j := hOPT₁.balance j
      _ ≤ p j * modularSum c OPT₁ + p j * M := by linarith
      _ = p j * (modularSum c OPT₁ + M) := by ring
  exact hv_min OPT₁ (modularSum c OPT₁ + M) hfeas

/-- Helper filling a single partition block `part` from an initial subset `B ⊆ part` up to target
cost `target ≤ modularSum c part`, achieving `target ≤ modularSum c B' ≤ target + c_max`. -/
private theorem exists_fill_part {α : Type*} {c : α → ℝ} {part B : Finset α} {target c_max : ℝ}
    (hB : B ⊆ part) (hc_nn : ∀ x ∈ part, 0 ≤ c x) (hc_max : ∀ x ∈ part, c x ≤ c_max)
    (hmax_nn : 0 ≤ c_max) (hB_le : modularSum c B ≤ target) (htarget : target ≤ modularSum c part) :
    ∃ B' : Finset α, B ⊆ B' ∧ B' ⊆ part ∧
      target ≤ modularSum c B' ∧ modularSum c B' ≤ target + c_max := by
  classical
  -- Induction on `(part \ B).card`
  suffices h : ∀ n (B : Finset α), (part \ B).card = n → B ⊆ part → modularSum c B ≤ target →
      ∃ B' : Finset α, B ⊆ B' ∧ B' ⊆ part ∧
        target ≤ modularSum c B' ∧ modularSum c B' ≤ target + c_max by
    exact h (part \ B).card B rfl hB hB_le
  intro n
  induction n with
  | zero =>
    intro B hcard hBsub hBle
    have hdiff : part \ B = ∅ := Finset.card_eq_zero.mp hcard
    have hEq : B = part := Finset.Subset.antisymm hBsub (Finset.sdiff_eq_empty_iff_subset.mp hdiff)
    subst hEq
    exact ⟨B, Finset.Subset.refl _, Finset.Subset.refl _, htarget, by linarith⟩
  | succ n ih =>
    intro B hcard hBsub hBle
    by_cases hge : target ≤ modularSum c B
    · exact ⟨B, Finset.Subset.refl _, hBsub, hge, by linarith⟩
    · push Not at hge
      have hne : (part \ B).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hx⟩ := hne
      have hxpart : x ∈ part := (Finset.mem_sdiff.mp hx).1
      have hxnotB : x ∉ B := (Finset.mem_sdiff.mp hx).2
      have hins_sub : insert x B ⊆ part := Finset.insert_subset hxpart hBsub
      have hsum_ins : modularSum c (insert x B) = c x + modularSum c B :=
        Finset.sum_insert hxnotB
      by_cases hins_ge : target ≤ modularSum c (insert x B)
      · refine ⟨insert x B, Finset.subset_insert x B, hins_sub, hins_ge, ?_⟩
        have hcx : c x ≤ c_max := hc_max x hxpart
        linarith
      · push Not at hins_ge
        have hcard' : (part \ insert x B).card = n := by
          have heq : part \ insert x B = (part \ B).erase x := by
            ext y; simp [Finset.mem_sdiff, Finset.mem_erase, and_left_comm]
          rw [heq, Finset.card_erase_of_mem hx, hcard]
          omega
        obtain ⟨B', hB'1, hB'2, hB'3, hB'4⟩ := ih (insert x B) hcard' hins_sub hins_ge.le
        exact ⟨B', (Finset.subset_insert x B).trans hB'1, hB'2, hB'3, hB'4⟩

/-- **Lemma `lem:SCKP_prob_equivalence`, Part 2** (`main.tex:764, 776-802`):
For monotone `f`, nonnegative costs `c`, nonnegative proportions `p` satisfying `1 ≤ ∑ j, p j`
(generalizing the standing normalization `∑ j, p j = 1`), and an optimal SCKP `(P2)` solution
`(OPT₂, v_OPT)` with `p j * v_OPT ≤ c(U_j)` for all `j`, there exists a `(P1)`-feasible set `A`
with `c(A) ≤ (∑ j, p j) * v_OPT + ∑ j, c_j` (and hence `c(OPT₁) ≤ α v_OPT + ∑ j, c_j`). -/
theorem sckp_equiv_part2 {P : DisjointPartition α ι}
    {f : Finset α → ℝ} (hmono : Monotone f)
    {c : α → ℝ} (hc : ∀ x ∈ P.ground, 0 ≤ c x)
    {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j) (hsum_ge : 1 ≤ ∑ j : ι, p j)
    {τ v_OPT : ℝ} (hv_nn : 0 ≤ v_OPT) {OPT₂ : Finset α}
    (hOPT₂ : IsSCKPFeasible P f c p τ v_OPT OPT₂)
    (hcap : ∀ j : ι, p j * v_OPT ≤ modularSum c (P.part j)) :
    ∃ A : Finset α, IsSCKP1Feasible P f c p τ A ∧
      modularSum c A ≤ (∑ j : ι, p j) * v_OPT + ∑ j : ι, maxPartCost P c j := by
  have hex : ∀ j : ι, ∃ B_j : Finset α,
      OPT₂ ∩ P.part j ⊆ B_j ∧ B_j ⊆ P.part j ∧
      p j * v_OPT ≤ modularSum c B_j ∧
      modularSum c B_j ≤ p j * v_OPT + maxPartCost P c j := fun j =>
    exists_fill_part Finset.inter_subset_right
      (fun x hx => hc x (P.part_subset_ground j hx))
      (fun x hx => le_maxPartCost hx)
      (maxPartCost_nonneg hc j)
      (hOPT₂.smkp.cost j) (hcap j)
  choose B hB_sup hB_sub hB_lo hB_hi using hex
  let A : Finset α := Finset.univ.biUnion B
  have hA_sub : A ⊆ P.ground := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨j, _, hxj⟩ := hx
    exact P.part_subset_ground j (hB_sub j hxj)
  have hOPT₂_sub_A : OPT₂ ⊆ A := by
    intro x hx
    obtain ⟨j, hxj⟩ := P.exists_mem_part (hOPT₂.smkp.subset hx)
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hB_sup j (Finset.mem_inter.mpr ⟨hx, hxj⟩)⟩
  have hA_inter : ∀ j : ι, A ∩ P.part j = B j := by
    intro j
    ext x
    simp only [A, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, hxi⟩, hxj⟩
      by_cases hij : i = j
      · exact hij ▸ hxi
      · exact absurd hxj (Finset.disjoint_left.mp (P.pairwise_disjoint hij) (hB_sub i hxi))
    · intro hxj
      exact ⟨⟨j, hxj⟩, hB_sub j hxj⟩
  have hcost_A : modularSum c A = ∑ j : ι, modularSum c (B j) := by
    rw [P.modularSum_eq_sum_inter_part c hA_sub]
    exact Finset.sum_congr rfl fun j _ => by rw [hA_inter j]
  have hcost_lo : (∑ j : ι, p j) * v_OPT ≤ modularSum c A := by
    rw [hcost_A, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => hB_lo j
  have hv_le_cA : v_OPT ≤ modularSum c A := by
    have : 1 * v_OPT ≤ (∑ j : ι, p j) * v_OPT := mul_le_mul_of_nonneg_right hsum_ge hv_nn
    linarith
  have hcost_hi : modularSum c A ≤ (∑ j : ι, p j) * v_OPT + ∑ j : ι, maxPartCost P c j := by
    rw [hcost_A, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hB_hi j
  refine ⟨A, ⟨hA_sub, hOPT₂.cover.trans (hmono hOPT₂_sub_A), fun j => ?_⟩, hcost_hi⟩
  rw [hA_inter j]
  have hmul : p j * v_OPT ≤ p j * modularSum c A := mul_le_mul_of_nonneg_left hv_le_cA (hp j)
  linarith [hB_hi j]

/-- Sharpness witness for `sckp_equiv_part2`: when `∑ j, p j < 1`, `(P2)` can be feasible with
`p j * v_OPT ≤ c(U_j)` while `(P1)` has no feasible solution at all. -/
theorem sckp_equiv_part2_infeasible_lt_one :
    ∃ (P : DisjointPartition (Fin 4) (Fin 1)) (f : Finset (Fin 4) → ℝ)
      (c : Fin 4 → ℝ) (p : Fin 1 → ℝ) (τ v_OPT : ℝ) (OPT₂ : Finset (Fin 4)),
      IsSubmodular f ∧ Monotone f ∧ (∀ x, 0 < c x) ∧ (∀ j, 0 < p j) ∧
      (∑ j, p j < 1) ∧ IsSCKPFeasible P f c p τ v_OPT OPT₂ ∧
      (∀ j, p j * v_OPT ≤ modularSum c (P.part j)) ∧
      ∀ A : Finset (Fin 4), ¬ IsSCKP1Feasible P f c p τ A := by
  let P : DisjointPartition (Fin 4) (Fin 1) :=
    { ground := Finset.univ
      part := fun _ => Finset.univ
      biUnion_part := by ext x; simp
      pairwise_disjoint := fun i j hij => absurd (Subsingleton.elim i j) hij }
  let f : Finset (Fin 4) → ℝ := modularSum (fun _ => (1 : ℝ))
  let c : Fin 4 → ℝ := fun _ => 1
  let p : Fin 1 → ℝ := fun _ => (1 : ℝ) / 2
  let OPT₂ : Finset (Fin 4) := {0, 1, 2}
  refine ⟨P, f, c, p, 3, 6, OPT₂, isSubmodular_modularSum _,
    monotone_modularSum (fun _ => zero_le_one), fun _ => zero_lt_one, fun _ => by norm_num,
    by norm_num [p], ?_, ?_, ?_⟩
  · refine ⟨⟨Finset.subset_univ _, fun j => ?_⟩, ?_⟩
    · simp [P, modularSum, c, p, OPT₂]; norm_num
    · simp [f, modularSum, OPT₂]
  · intro j
    simp [P, modularSum, c, p]; norm_num
  · intro A hA
    have hcard_ge : (3 : ℝ) ≤ (A.card : ℝ) := by
      have hfA := hA.cover
      simpa [f, modularSum] using hfA
    have hmax : maxPartCost P c 0 = 1 := by
      have hne : (P.part 0).Nonempty := ⟨0, Finset.mem_univ 0⟩
      rw [maxPartCost_eq_sup' hne]
      simp [c]
    have hcon := hA.balance 0
    have hinter : A ∩ P.part 0 = A := Finset.inter_eq_left.mpr (Finset.subset_univ A)
    rw [hinter, hmax] at hcon
    have hsumA : modularSum c A = (A.card : ℝ) := by simp [modularSum, c]
    rw [hsumA] at hcon
    norm_num [p] at hcon
    linarith

end SCKPEquivalence

/-! ## Algorithm `procd:ksm` (`greedy-knapsack-bi`) and Lemma `lem:knapsack` -/

section GreedyKnapsackBi

variable {α : Type*} [DecidableEq α]

/-- One greedy density step in partition `part` with budget `B`: chooses an affordable unchosen
element `s ∈ (part \ (S ∪ A)).filter (c · ≤ B)` maximizing `Δf(S ∪ A, s) / c(s)`, or `none` if
no affordable element remains (`main.tex:446`). -/
noncomputable def knapsackDensityStep (f : Finset α → ℝ) (c : α → ℝ) (part : Finset α)
    (B : ℝ) (S A : Finset α) : Option α :=
  let cands := (part \ (S ∪ A)).filter fun x => c x ≤ B
  if h : cands.Nonempty then
    some (Classical.choose (Finset.exists_max_image cands
      (fun x => marginalGain f (S ∪ A) x / c x) h))
  else
    none

private theorem knapsackDensityStep_eq_some_spec {f : Finset α → ℝ} {c : α → ℝ} {part : Finset α}
    {B : ℝ} {S A : Finset α} {s : α}
    (hs : knapsackDensityStep f c part B S A = some s) :
    s ∈ part ∧ s ∉ S ∪ A ∧ c s ≤ B ∧
      ∀ x ∈ part \ (S ∪ A), c x ≤ B →
        marginalGain f (S ∪ A) x / c x ≤ marginalGain f (S ∪ A) s / c s := by
  dsimp only [knapsackDensityStep] at hs
  by_cases hne : ((part \ (S ∪ A)).filter fun x => c x ≤ B).Nonempty
  · simp only [hne, ↓reduceDIte, Option.some.injEq] at hs
    subst hs
    have hspec := Classical.choose_spec
      (Finset.exists_max_image ((part \ (S ∪ A)).filter fun x => c x ≤ B)
        (fun x => marginalGain f (S ∪ A) x / c x) hne)
    have hmem := Finset.mem_filter.mp hspec.1
    have hsdiff := Finset.mem_sdiff.mp hmem.1
    exact ⟨hsdiff.1, hsdiff.2, hmem.2, fun x hx hcx =>
      hspec.2 x (Finset.mem_filter.mpr ⟨hx, hcx⟩)⟩
  · simp [hne] at hs

private theorem knapsackDensityStep_eq_none_spec {f : Finset α → ℝ} {c : α → ℝ} {part : Finset α}
    {B : ℝ} {S A : Finset α}
    (h : knapsackDensityStep f c part B S A = none) :
    ∀ x ∈ part, c x ≤ B → x ∈ S ∪ A := by
  dsimp only [knapsackDensityStep] at h
  by_cases hne : ((part \ (S ∪ A)).filter fun x => c x ≤ B).Nonempty
  · simp [hne] at h
  · intro x hxpart hcx
    by_contra hxnot
    exact hne ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxpart, hxnot⟩, hcx⟩⟩

/-- Inner `while` loop of `greedy-knapsack-bi` with fuel `fuel` (`main.tex:445-453`):
adds density-maximizing affordable elements from `part \ (S ∪ A)` to `A` until `c(A) ≥ B` or no
affordable element remains. -/
noncomputable def knapsackPartLoop (f : Finset α → ℝ) (c : α → ℝ) (part : Finset α)
    (B : ℝ) (S : Finset α) : ℕ → Finset α → Finset α
  | 0, A => A
  | fuel + 1, A =>
    if B ≤ modularSum c A then A
    else
      match knapsackDensityStep f c part B S A with
      | none => A
      | some s => knapsackPartLoop f c part B S fuel (insert s A)

/-- Single partition block update `S_{i,j} = S_{i,j-1} ∪ A` of `greedy-knapsack-bi`. -/
noncomputable def greedyKnapsackBiPart (f : Finset α → ℝ) (c : α → ℝ) (part : Finset α)
    (B : ℝ) (S : Finset α) : Finset α :=
  S ∪ knapsackPartLoop f c part B S part.card ∅

/-- Prefix of one outer round across partitions `0, ..., k - 1`. -/
noncomputable def greedyKnapsackBiRoundPrefix {N : ℕ} (P : DisjointPartition α (Fin N))
    (f : Finset α → ℝ) (c : α → ℝ) (p : Fin N → ℝ) (v : ℝ) :
    (k : ℕ) → k ≤ N → Finset α → Finset α
  | 0, _, S => S
  | k + 1, hk, S =>
    let j : Fin N := ⟨k, hk⟩
    greedyKnapsackBiPart f c (P.part j) (p j * v)
      (greedyKnapsackBiRoundPrefix P f c p v k (Nat.le_of_succ_le hk) S)

/-- One complete outer round of `greedy-knapsack-bi` over all `N` partitions. -/
noncomputable def greedyKnapsackBiRound {N : ℕ} (P : DisjointPartition α (Fin N))
    (f : Finset α → ℝ) (c : α → ℝ) (p : Fin N → ℝ) (v : ℝ) (S : Finset α) : Finset α :=
  greedyKnapsackBiRoundPrefix P f c p v N le_rfl S

/-- Prefix of `i` outer rounds starting from `∅`. -/
noncomputable def greedyKnapsackBiPrefix {N : ℕ} (P : DisjointPartition α (Fin N))
    (f : Finset α → ℝ) (c : α → ℝ) (p : Fin N → ℝ) (v : ℝ) : ℕ → Finset α
  | 0 => ∅
  | i + 1 => greedyKnapsackBiRound P f c p v (greedyKnapsackBiPrefix P f c p v i)

/-- Number of outer rounds `φ = max 1 ⌈ln(1/ε) / ln 2⌉` of `greedy-knapsack-bi` (`main.tex:441`). -/
noncomputable def knapsackBiRounds (ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (Real.log (1 / ε) / Real.log 2))

theorem log_div_log_two_le_knapsackBiRounds (ε : ℝ) :
    Real.log (1 / ε) / Real.log 2 ≤ (knapsackBiRounds ε : ℝ) :=
  (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)

/-- **Algorithm `procd:ksm` (`greedy-knapsack-bi`, `main.tex:432-459`)**. -/
noncomputable def greedyKnapsackBi {N : ℕ} (P : DisjointPartition α (Fin N))
    (f : Finset α → ℝ) (c : α → ℝ) (p : Fin N → ℝ) (v ε : ℝ) : Finset α :=
  greedyKnapsackBiPrefix P f c p v (knapsackBiRounds ε)

/-! ### Invariants and proof of Lemma `lem:knapsack` (`main.tex:813-863`) -/

private theorem knapsackPartLoop_invariants {f : Finset α → ℝ} (hf : IsSubmodular f)
    (hmono : Monotone f) {c : α → ℝ} {part : Finset α}
    (hc_pos : ∀ x ∈ part, 0 < c x) {B : ℝ} {S : Finset α}
    {O : Finset α} (hO : O ⊆ part) (hO_cost : modularSum c O ≤ B) :
    ∀ (fuel : ℕ) (A : Finset α),
      A ⊆ part → Disjoint S A → (part \ (S ∪ A)).card ≤ fuel →
      modularSum c A ≤ 2 * B →
      (let A' := knapsackPartLoop f c part B S fuel A
       A ⊆ A' ∧ A' ⊆ part ∧ Disjoint S A' ∧ modularSum c A' ≤ 2 * B ∧
       (B ≤ modularSum c A' ∨ ∀ x ∈ part, c x ≤ B → x ∈ S ∪ A') ∧
       modularSum c (A' \ A) * setMarginalGain f (S ∪ A') O ≤
         modularSum c O * (f (S ∪ A') - f (S ∪ A))) := by
  intro fuel
  induction fuel with
  | zero =>
    intro A hApart hdisj hfuel hA2B
    simp only [knapsackPartLoop]
    have hdiff_empty : part \ (S ∪ A) = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hfuel)
    refine ⟨Finset.Subset.refl _, hApart, hdisj, hA2B, Or.inr ?_, by simp⟩
    intro x hxpart _
    by_contra hxnot
    have : x ∈ part \ (S ∪ A) := Finset.mem_sdiff.mpr ⟨hxpart, hxnot⟩
    rw [hdiff_empty] at this
    exact Finset.notMem_empty x this
  | succ fuel ih =>
    intro A hApart hdisj hfuel hA2B
    dsimp only [knapsackPartLoop]
    split_ifs with hstop
    · exact ⟨Finset.Subset.refl _, hApart, hdisj, hA2B, Or.inl hstop, by simp⟩
    · have hAlt : modularSum c A < B := not_le.mp hstop
      cases hstep : knapsackDensityStep f c part B S A with
      | none =>
        refine ⟨Finset.Subset.refl _, hApart, hdisj, hA2B,
          Or.inr (knapsackDensityStep_eq_none_spec hstep), by simp⟩
      | some s =>
        obtain ⟨hspart, hsnot, hcsB, hmax⟩ := knapsackDensityStep_eq_some_spec hstep
        have hsnotS : s ∉ S := fun h => hsnot (Finset.mem_union_left A h)
        have hsnotA : s ∉ A := fun h => hsnot (Finset.mem_union_right S h)
        have hins_part : insert s A ⊆ part := Finset.insert_subset hspart hApart
        have hins_disj : Disjoint S (insert s A) := Finset.disjoint_insert_right.mpr ⟨hsnotS, hdisj⟩
        have hins_fuel : (part \ (S ∪ insert s A)).card ≤ fuel := by
          have hs_mem : s ∈ part \ (S ∪ A) := Finset.mem_sdiff.mpr ⟨hspart, hsnot⟩
          have heq : part \ (S ∪ insert s A) = (part \ (S ∪ A)).erase s := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
            tauto
          rw [heq, Finset.card_erase_of_mem hs_mem]
          omega
        have hins_2B : modularSum c (insert s A) ≤ 2 * B := by
          dsimp only [modularSum] at hAlt ⊢
          rw [Finset.sum_insert hsnotA]
          linarith
        obtain ⟨hsub', hpart', hdisj', h2B', hterm', hgain'⟩ :=
          ih (insert s A) hins_part hins_disj hins_fuel hins_2B
        set A' := knapsackPartLoop f c part B S fuel (insert s A)
        refine ⟨(Finset.subset_insert s A).trans hsub', hpart', hdisj', h2B', hterm', ?_⟩
        -- Step inequality (`main.tex:828-841`):
        -- `c(s) * Δf(S ∪ A', O) ≤ c(O) * (f(S ∪ insert s A) - f(S ∪ A))`
        have hstep_ineq :
            c s * setMarginalGain f (S ∪ A') O ≤
              modularSum c O * (f (S ∪ insert s A) - f (S ∪ A)) := by
          have hcs_pos : 0 < c s := hc_pos s hspart
          -- For every `o ∈ O`, `c(s) * Δf(S ∪ A, o) ≤ c(o) * Δf(S ∪ A, s)`
          have hper_o : ∀ o ∈ O,
              c s * marginalGain f (S ∪ A) o ≤ c o * marginalGain f (S ∪ A) s := by
            intro o ho
            have hopart : o ∈ part := hO ho
            have hco_pos : 0 < c o := hc_pos o hopart
            by_cases hoSA : o ∈ S ∪ A
            · rw [marginalGain_of_mem hoSA, mul_zero]
              exact mul_nonneg hco_pos.le (marginalGain_nonneg_of_monotone hmono (S ∪ A) s)
            · have hco_le_B : c o ≤ B := by
                have hsingle : c o ≤ modularSum c O :=
                  Finset.single_le_sum (fun x hx => (hc_pos x (hO hx)).le) ho
                exact hsingle.trans hO_cost
              have hdiv := hmax o (Finset.mem_sdiff.mpr ⟨hopart, hoSA⟩) hco_le_B
              have hmul := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hdiv hco_pos.le) hcs_pos.le
              rw [mul_div_cancel₀ _ hco_pos.ne'] at hmul
              have hrhs : c o * (marginalGain f (S ∪ A) s / c s) * c s =
                  c o * marginalGain f (S ∪ A) s := by
                rw [mul_assoc, div_mul_cancel₀ _ hcs_pos.ne']
              rw [hrhs] at hmul
              linarith
          have hsum_o :
              c s * ∑ o ∈ O, marginalGain f (S ∪ A) o ≤
                modularSum c O * marginalGain f (S ∪ A) s := by
            rw [Finset.mul_sum, modularSum, Finset.sum_mul]
            exact Finset.sum_le_sum hper_o
          have hset_le : setMarginalGain f (S ∪ A') O ≤ ∑ o ∈ O, marginalGain f (S ∪ A) o := by
            have h1 := submodular_setMarginalGain_le_sum_marginalGain hf (S ∪ A') O
            have h2 : ∑ o ∈ O, marginalGain f (S ∪ A') o ≤ ∑ o ∈ O, marginalGain f (S ∪ A) o :=
              Finset.sum_le_sum fun o _ =>
                hf.marginalGain_le_of_monotone hmono o
                  (Finset.union_subset_union_right ((Finset.subset_insert s A).trans hsub'))
            exact h1.trans h2
          have hmul_cs := mul_le_mul_of_nonneg_left hset_le hcs_pos.le
          have hmg_eq : marginalGain f (S ∪ A) s = f (S ∪ insert s A) - f (S ∪ A) := by
            dsimp only [marginalGain]
            rw [Finset.union_insert]
          rw [← hmg_eq]
          exact hmul_cs.trans hsum_o
        -- Combine `hstep_ineq` and `hgain'` via `A' \ A = insert s (A' \ insert s A)`
        have hcost_split : modularSum c (A' \ A) = c s + modularSum c (A' \ insert s A) := by
          have hs_in : s ∈ A' := hsub' (Finset.mem_insert_self s A)
          have heq : A' \ A = insert s (A' \ insert s A) := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨hxA', hxnotA⟩
              by_cases hxs : x = s
              · exact Or.inl hxs
              · exact Or.inr ⟨hxA', fun h => h.elim hxs hxnotA⟩
            · rintro (rfl | ⟨hxA', hxnot⟩)
              · exact ⟨hs_in, hsnotA⟩
              · exact ⟨hxA', fun hxA => hxnot (Or.inr hxA)⟩
          have hs_not_diff : s ∉ A' \ insert s A := by simp
          dsimp only [modularSum]
          rw [heq, Finset.sum_insert hs_not_diff]
        rw [hcost_split, add_mul]
        have htele : modularSum c O * (f (S ∪ A') - f (S ∪ A)) =
            modularSum c O * (f (S ∪ insert s A) - f (S ∪ A)) +
              modularSum c O * (f (S ∪ A') - f (S ∪ insert s A)) := by ring
        linarith

/-- **Lemma `lem:knapsack`** (`main.tex:813-863`):
After running one partition block `greedyKnapsackBiPart` on partition `U_j` with budget `B_j`,
1. `Δf(S', OPT_j) ≤ f(S') - f(S)` unconditionally;
2. `c(S' \ S) ≤ 2 * B_j` unconditionally;
3. If the remaining affordable elements in `U_j \ S` have total cost `≥ B_j`, then
   `B_j ≤ c(S' \ S)`. -/
theorem knapsack_part_lemma {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f)
    {c : α → ℝ} {part : Finset α} (hc_pos : ∀ x ∈ part, 0 < c x)
    {B : ℝ} (hB : 0 ≤ B) {S : Finset α}
    {OPT_j : Finset α} (hOPT : OPT_j ⊆ part) (hOPT_cost : modularSum c OPT_j ≤ B) :
    let S' := greedyKnapsackBiPart f c part B S
    S ⊆ S' ∧
    S' \ S ⊆ part ∧
    setMarginalGain f S' OPT_j ≤ f S' - f S ∧
    modularSum c (S' \ S) ≤ 2 * B ∧
    (B ≤ modularSum c ((part \ S).filter fun x => c x ≤ B) → B ≤ modularSum c (S' \ S)) := by
  have hinv := knapsackPartLoop_invariants hf hmono hc_pos hOPT hOPT_cost part.card ∅
    (Finset.empty_subset _) (Finset.disjoint_empty_right S)
    (by simp [Finset.card_le_card Finset.sdiff_subset]) (by simp; linarith)
  dsimp only at hinv
  obtain ⟨_, hA'part, hdisj, h2B, hterm, hgain⟩ := hinv
  set A' := knapsackPartLoop f c part B S part.card ∅
  have hsdiff_eq : (S ∪ A') \ S = A' := Finset.union_sdiff_cancel_left hdisj
  have hS'_def : greedyKnapsackBiPart f c part B S = S ∪ A' := rfl
  dsimp only
  rw [hS'_def, hsdiff_eq]
  refine ⟨Finset.subset_union_left, hA'part, ?_, h2B, ?_⟩
  · -- Gain inequality: consider the two termination cases of `hterm`
    rcases hterm with hgeB | hall_covered
    · -- Case 1: `c(A') ≥ B ≥ c(OPT_j)`
      have hmg_nn : 0 ≤ setMarginalGain f (S ∪ A') OPT_j := by
        rw [setMarginalGain_eq]
        exact sub_nonneg.mpr (hmono Finset.subset_union_left)
      have hO_nn : 0 ≤ modularSum c OPT_j :=
        Finset.sum_nonneg fun x hx => (hc_pos x (hOPT hx)).le
      have hO_le_A' : modularSum c OPT_j ≤ modularSum c A' := hOPT_cost.trans hgeB
      by_cases hO0 : modularSum c OPT_j = 0
      · have hOempty : OPT_j = ∅ := by
          by_contra hne
          obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          have hpos : 0 < modularSum c OPT_j :=
            lt_of_lt_of_le (hc_pos x (hOPT hx))
              (Finset.single_le_sum (fun y hy => (hc_pos y (hOPT hy)).le) hx)
          linarith
        subst hOempty
        rw [setMarginalGain_empty]
        exact sub_nonneg.mpr (hmono Finset.subset_union_left)
      · have hOpos : 0 < modularSum c OPT_j := lt_of_le_of_ne hO_nn (Ne.symm hO0)
        simp only [Finset.sdiff_empty, Finset.union_empty] at hgain
        have h1 : modularSum c OPT_j * setMarginalGain f (S ∪ A') OPT_j ≤
            modularSum c A' * setMarginalGain f (S ∪ A') OPT_j :=
          mul_le_mul_of_nonneg_right hO_le_A' hmg_nn
        have h2 : modularSum c OPT_j * setMarginalGain f (S ∪ A') OPT_j ≤
            modularSum c OPT_j * (f (S ∪ A') - f S) := h1.trans hgain
        exact le_of_mul_le_mul_left h2 hOpos
    · -- Case 2: all affordable elements of `part` are already in `S ∪ A'`, so `OPT_j ⊆ S ∪ A'`!
      have hOPT_sub : OPT_j ⊆ S ∪ A' := by
        intro o ho
        have hco : c o ≤ B :=
          (Finset.single_le_sum (fun x hx => (hc_pos x (hOPT hx)).le) ho).trans hOPT_cost
        exact hall_covered o (hOPT ho) hco
      have hunion : (S ∪ A') ∪ OPT_j = S ∪ A' := Finset.union_eq_left.mpr hOPT_sub
      have hmg0 : setMarginalGain f (S ∪ A') OPT_j = 0 := by
        rw [setMarginalGain_eq, hunion, sub_self]
      rw [hmg0]
      exact sub_nonneg.mpr (hmono Finset.subset_union_left)
  · -- Lower cost bound when enough affordable elements remain
    intro hrem
    rcases hterm with hgeB | hall_covered
    · exact hgeB
    · have hsub_A' : (part \ S).filter (fun x => c x ≤ B) ⊆ A' := by
        intro x hx
        rw [Finset.mem_filter, Finset.mem_sdiff] at hx
        have hmem := hall_covered x hx.1.1 hx.2
        exact (Finset.mem_union.mp hmem).resolve_left hx.1.2
      exact hrem.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_A'
        fun x hx _ => (hc_pos x (hA'part hx)).le)

/-! ### Theorem `thm:SM_knapsack` (`main.tex:806-882`) -/

private theorem greedyKnapsackBiRound_spec {N : ℕ} {P : DisjointPartition α (Fin N)}
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f)
    {c : α → ℝ} (hc_pos : ∀ x ∈ P.ground, 0 < c x)
    {p : Fin N → ℝ} (hp : ∀ j, 0 ≤ p j) {v : ℝ} (hv : 0 ≤ v)
    {S : Finset α} (hS : S ⊆ P.ground)
    {OPT : Finset α} (hOPT : IsSMKPFeasible P c p v OPT) :
    let S' := greedyKnapsackBiRound P f c p v S
    S ⊆ S' ∧ S' ⊆ P.ground ∧
    setMarginalGain f S' OPT ≤ f S' - f S ∧
    ∀ j : Fin N, modularSum c ((S' \ S) ∩ P.part j) ≤ 2 * p j * v := by
  -- Induction on prefix `k ≤ N`
  have hpref : ∀ (k : ℕ) (hk : k ≤ N),
      let Sk := greedyKnapsackBiRoundPrefix P f c p v k hk S
      S ⊆ Sk ∧ Sk ⊆ P.ground ∧
      (∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < k),
        setMarginalGain f Sk (OPT ∩ P.part j)) ≤ f Sk - f S ∧
      (∀ j : Fin N, modularSum c ((Sk \ S) ∩ P.part j) ≤ if j.val < k then 2 * p j * v else 0) := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp [greedyKnapsackBiRoundPrefix, hS, modularSum]
    | succ k ih =>
      intro hk
      have hk_le : k ≤ N := Nat.le_of_succ_le hk
      set Sk := greedyKnapsackBiRoundPrefix P f c p v k hk_le S
      set j₀ : Fin N := ⟨k, hk⟩
      obtain ⟨hSSk, hSk_sub, hSk_gain, hSk_cost⟩ := ih hk_le
      have hpart := knapsack_part_lemma hf hmono
        (fun x hx => hc_pos x (P.part_subset_ground j₀ hx))
        (mul_nonneg (hp j₀) hv) (S := Sk)
        Finset.inter_subset_right (hOPT.cost j₀)
      dsimp only at hpart
      obtain ⟨hSk_S', hS'_part, hS'_gain, hS'_cost, _⟩ := hpart
      set S' := greedyKnapsackBiPart f c (P.part j₀) (p j₀ * v) Sk
      have hS'_eq : greedyKnapsackBiRoundPrefix P f c p v (k + 1) hk S = S' := rfl
      have hS'_sub : S' ⊆ P.ground := by
        intro x hx
        by_cases hxSk : x ∈ Sk
        · exact hSk_sub hxSk
        · exact P.part_subset_ground j₀ (hS'_part (Finset.mem_sdiff.mpr ⟨hx, hxSk⟩))
      have hfilt_split :
          Finset.univ.filter (fun j : Fin N => j.val < k + 1) =
            insert j₀ (Finset.univ.filter (fun j : Fin N => j.val < k)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, j₀]
        omega
      have hj₀_not : j₀ ∉ Finset.univ.filter (fun j : Fin N => j.val < k) := by simp [j₀]
      have hgain_succ :
          (∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < k + 1),
            setMarginalGain f S' (OPT ∩ P.part j)) ≤ f S' - f S := by
        rw [hfilt_split, Finset.sum_insert hj₀_not]
        have hprev_le :
            (∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < k),
              setMarginalGain f S' (OPT ∩ P.part j)) ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val < k),
              setMarginalGain f Sk (OPT ∩ P.part j) :=
          Finset.sum_le_sum fun j _ =>
            submodular_setMarginalGain_antitone_of_monotone hf hmono hSk_S'
        linarith
      refine ⟨hSSk.trans hSk_S', hS'_sub, hgain_succ, fun j => ?_⟩
      rw [hS'_eq]
      have hsplit : (S' \ S) ∩ P.part j ⊆ ((S' \ Sk) ∩ P.part j) ∪ ((Sk \ S) ∩ P.part j) := by
        intro x hx
        rw [Finset.mem_inter, Finset.mem_sdiff] at hx
        by_cases hxSk : x ∈ Sk
        · exact Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxSk, hx.1.2⟩, hx.2⟩)
        · exact Finset.mem_union_left _
            (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hx.1.1, hxSk⟩, hx.2⟩)
      by_cases hjk : j.val = k
      · have hj_eq : j = j₀ := Fin.ext hjk
        subst hj_eq
        have hSk0 : modularSum c ((Sk \ S) ∩ P.part j₀) ≤ 0 := by
          have := hSk_cost j₀; simpa [j₀] using this
        have hSk_nn : 0 ≤ modularSum c ((Sk \ S) ∩ P.part j₀) :=
          Finset.sum_nonneg fun x hx =>
            (hc_pos x (P.part_subset_ground j₀ (Finset.mem_inter.mp hx).2)).le
        have hSk_eq0 : modularSum c ((Sk \ S) ∩ P.part j₀) = 0 := le_antisymm hSk0 hSk_nn
        have hS'_le : modularSum c ((S' \ Sk) ∩ P.part j₀) ≤ 2 * (p j₀ * v) := by
          have hsub : (S' \ Sk) ∩ P.part j₀ ⊆ S' \ Sk := Finset.inter_subset_left
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ =>
            (hc_pos x (P.part_subset_ground j₀ (hS'_part hx))).le).trans hS'_cost
        have hsum_le : modularSum c ((S' \ S) ∩ P.part j₀) ≤
            modularSum c ((S' \ Sk) ∩ P.part j₀) + modularSum c ((Sk \ S) ∩ P.part j₀) := by
          have h1 : modularSum c ((S' \ S) ∩ P.part j₀) ≤
              modularSum c (((S' \ Sk) ∩ P.part j₀) ∪ ((Sk \ S) ∩ P.part j₀)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsplit fun x hx _ => by
              rcases Finset.mem_union.mp hx with h | h <;>
                exact (hc_pos x (P.part_subset_ground j₀ (Finset.mem_inter.mp h).2)).le
          have h2 := modularSum_union_add_inter c ((S' \ Sk) ∩ P.part j₀) ((Sk \ S) ∩ P.part j₀)
          have h3 : 0 ≤ modularSum c (((S' \ Sk) ∩ P.part j₀) ∩ ((Sk \ S) ∩ P.part j₀)) :=
            Finset.sum_nonneg fun x hx =>
              (hc_pos x (P.part_subset_ground j₀
                (Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).2)).le
          linarith
        have hlt : j₀.val < k + 1 := Nat.lt_succ_self k
        simp only [hlt, ↓reduceIte]
        linarith
      · have hdisj : Disjoint (S' \ Sk) (P.part j) :=
          (P.pairwise_disjoint (show j₀ ≠ j from fun heq =>
            hjk (congrArg Fin.val heq).symm)).mono_left hS'_part
        have h20 : (S' \ Sk) ∩ P.part j = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdisj
        have hsub' : (S' \ S) ∩ P.part j ⊆ (Sk \ S) ∩ P.part j := by
          simpa [h20] using hsplit
        have hle : modularSum c ((S' \ S) ∩ P.part j) ≤
            if j.val < k then 2 * p j * v else 0 :=
          (Finset.sum_le_sum_of_subset_of_nonneg hsub' fun x hx _ =>
            (hc_pos x (P.part_subset_ground j (Finset.mem_inter.mp hx).2)).le).trans (hSk_cost j)
        by_cases hlt : j.val < k
        · have hlt' : j.val < k + 1 := Nat.lt_succ_of_lt hlt
          simpa [hlt, hlt'] using hle
        · have hnot' : ¬ j.val < k + 1 := by omega
          simpa [hlt, hnot'] using hle
  obtain ⟨h1, h2, h3, h4⟩ := hpref N le_rfl
  have hfilt_univ : Finset.univ.filter (fun j : Fin N => j.val < N) = Finset.univ := by
    ext j; simp
  rw [hfilt_univ] at h3
  refine ⟨h1, h2, ?_, fun j => ?_⟩
  · have hsubadd : setMarginalGain f (greedyKnapsackBiRound P f c p v S) OPT ≤
        ∑ j : Fin N, setMarginalGain f (greedyKnapsackBiRound P f c p v S) (OPT ∩ P.part j) := by
      conv_lhs => rw [← P.biUnion_inter_part hOPT.subset]
      exact submodular_setMarginalGain_biUnion_le_sum hf _ Finset.univ (fun j => OPT ∩ P.part j)
        (fun i _ j _ hij => P.pairwise_disjoint_inter OPT hij)
    exact hsubadd.trans h3
  · change modularSum c (greedyKnapsackBiRoundPrefix P f c p v N le_rfl S \ S ∩ P.part j) ≤ _
    simpa using h4 j

/-- **Theorem `thm:SM_knapsack`** (`main.tex:806-882`):
For monotone submodular `f` with `0 ≤ f ∅`, positive costs `c`, nonnegative proportions `p`,
budget `v ≥ 0`, error parameter `ε ∈ (0, 1]`, and any SMKP-feasible optimal solution `OPT`,
Algorithm `procd:ksm` (`greedyKnapsackBi`) returns a `(1 - ε, 2 ⌈ln(1/ε)/ln 2⌉)`-bicriteria
approximation for SMKP (matching `(1 - ε, 2 ln(1/ε)/ln 2)` whenever `ln(1/ε)/ln 2 ∈ ℕ`). -/
theorem greedy_knapsack_bi_guarantee {N : ℕ} {P : DisjointPartition α (Fin N)}
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    {c : α → ℝ} (hc_pos : ∀ x ∈ P.ground, 0 < c x)
    {p : Fin N → ℝ} (hp : ∀ j, 0 ≤ p j) {v ε : ℝ} (hv : 0 ≤ v) (hε0 : 0 < ε)
    {OPT : Finset α} (hOPT : IsSMKPFeasible P c p v OPT) :
    IsSMKPBicriteriaApprox P f c p v (1 - ε) (2 * (knapsackBiRounds ε : ℝ)) OPT
      (greedyKnapsackBi P f c p v ε) := by
  have hpref : ∀ i : ℕ,
      greedyKnapsackBiPrefix P f c p v i ⊆ P.ground ∧
      (∀ j : Fin N, modularSum c (greedyKnapsackBiPrefix P f c p v i ∩ P.part j) ≤
        2 * (i : ℝ) * p j * v) ∧
      (1 - 1 / (2 : ℝ) ^ i) * f OPT ≤ f (greedyKnapsackBiPrefix P f c p v i) := by
    -- First prove ground containment and cost bound by induction
    have hsub_cost : ∀ i : ℕ,
        greedyKnapsackBiPrefix P f c p v i ⊆ P.ground ∧
        ∀ j : Fin N, modularSum c (greedyKnapsackBiPrefix P f c p v i ∩ P.part j) ≤
          2 * (i : ℝ) * p j * v := by
      intro i
      induction i with
      | zero =>
        refine ⟨Finset.empty_subset _, fun j => by simp [greedyKnapsackBiPrefix, modularSum]⟩
      | succ i ih =>
        obtain ⟨hsub_i, hcost_i⟩ := ih
        have hround := greedyKnapsackBiRound_spec hf hmono hc_pos hp hv hsub_i hOPT
        dsimp only at hround
        obtain ⟨hgrow, hsub_s, _, hcost_diff⟩ := hround
        refine ⟨hsub_s, fun j => ?_⟩
        set Si := greedyKnapsackBiPrefix P f c p v i
        set Ss := greedyKnapsackBiPrefix P f c p v (i + 1)
        have hsplit : Ss ∩ P.part j = (Si ∩ P.part j) ∪ ((Ss \ Si) ∩ P.part j) := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
          exact ⟨fun ⟨hxSs, hxj⟩ => by
            by_cases hxSi : x ∈ Si
            · exact Or.inl ⟨hxSi, hxj⟩
            · exact Or.inr ⟨⟨hxSs, hxSi⟩, hxj⟩,
            fun h => h.elim (fun ⟨h1, h2⟩ => ⟨hgrow h1, h2⟩) (fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩)⟩
        have hdisj : Disjoint (Si ∩ P.part j) ((Ss \ Si) ∩ P.part j) :=
          Finset.disjoint_left.mpr fun x h1 h2 =>
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
        have hsum_eq : modularSum c (Ss ∩ P.part j) =
            modularSum c (Si ∩ P.part j) + modularSum c ((Ss \ Si) ∩ P.part j) := by
          dsimp only [modularSum]
          rw [hsplit, Finset.sum_union hdisj]
        have hSs_eq : Ss = greedyKnapsackBiRound P f c p v Si := rfl
        rw [hsum_eq]
        have h1 := hcost_i j
        have h2 : modularSum c ((Ss \ Si) ∩ P.part j) ≤ 2 * p j * v := by
          rw [hSs_eq]; exact hcost_diff j
        push_cast
        linarith
    -- Now prove the halving recurrence for `a i := f (greedyKnapsackBiPrefix ... i)`
    have hrec : ∀ i : ℕ,
        (f (greedyKnapsackBiPrefix P f c p v i) + f OPT) / 2 ≤
          f (greedyKnapsackBiPrefix P f c p v (i + 1)) := by
      intro i
      have hround := greedyKnapsackBiRound_spec hf hmono hc_pos hp hv (hsub_cost i).1 hOPT
      dsimp only at hround
      have hmg := hround.2.2.1
      rw [setMarginalGain_eq] at hmg
      have hle :
          f OPT ≤ f (greedyKnapsackBiRound P f c p v (greedyKnapsackBiPrefix P f c p v i) ∪ OPT) :=
        hmono Finset.subset_union_right
      change (f (greedyKnapsackBiPrefix P f c p v i) + f OPT) / 2 ≤
        f (greedyKnapsackBiRound P f c p v (greedyKnapsackBiPrefix P f c p v i))
      linarith
    intro i
    exact ⟨(hsub_cost i).1, (hsub_cost i).2,
      half_recurrence_le (by simpa [greedyKnapsackBiPrefix] using hf0) hrec i⟩
  obtain ⟨hsub, hcost, hval⟩ := hpref (knapsackBiRounds ε)
  have hfOPT_nn : 0 ≤ f OPT := nonneg_of_empty_nonneg_of_monotone hf0 hmono OPT
  have h1eps := one_sub_eps_le_one_sub_inv_two_pow hε0 (log_div_log_two_le_knapsackBiRounds ε)
  refine ⟨(mul_le_mul_of_nonneg_right h1eps hfOPT_nn).trans hval, hsub, fun j => ?_⟩
  change modularSum c (greedyKnapsackBiPrefix P f c p v (knapsackBiRounds ε) ∩ P.part j) ≤ _
  have := hcost j
  linarith

end GreedyKnapsackBi

/-! ## Algorithm `alg:convk` (`convert`), Theorem `thm:convk`, and SCKP Corollary -/

section ConvertKnapsack

variable {α ι : Type*} [DecidableEq α] [Fintype ι]

/-- Inner loop of Algorithm `alg:convk` (`convert`, `main.tex:903-917`): tries geometric budget
guesses `v_g = (1 + α)^k * c_min` starting from `k = start`, stopping at the first guess where
`f(alg v_g) ≥ γ * τ` and returning `(S, β * v_g, k)`. -/
noncomputable def convertKnapsackAux (alg : ℝ → Finset α) (f : Finset α → ℝ)
    (c_min α_g γ β τ : ℝ) : ℕ → ℕ → Finset α × ℝ × ℕ
  | 0, k => (alg ((1 + α_g) ^ k * c_min), β * ((1 + α_g) ^ k * c_min), k)
  | fuel + 1, k =>
    let v_g := (1 + α_g) ^ k * c_min
    let S := alg v_g
    if γ * τ ≤ f S then (S, β * v_g, k)
    else convertKnapsackAux alg f c_min α_g γ β τ fuel (k + 1)

/-- **Algorithm `alg:convk` (`convert`, `main.tex:903-917`)**: searches geometric guesses
`v_g = (1 + α)^k * c_min` for `k = 1, 2, ..., maxSteps + 1`. -/
noncomputable def convertKnapsack (alg : ℝ → Finset α) (f : Finset α → ℝ)
    (c_min α_g γ β τ : ℝ) (maxSteps : ℕ) : Finset α × ℝ × ℕ :=
  convertKnapsackAux alg f c_min α_g γ β τ maxSteps 1

private theorem convertKnapsackAux_spec {α : Type*} {alg : ℝ → Finset α} {f : Finset α → ℝ}
    {c_min α_g γ β τ : ℝ} :
    ∀ (fuel start k_star : ℕ),
      start ≤ k_star → k_star ≤ start + fuel →
      γ * τ ≤ f (alg ((1 + α_g) ^ k_star * c_min)) →
      let res := convertKnapsackAux alg f c_min α_g γ β τ fuel start
      res.1 = alg ((1 + α_g) ^ res.2.2 * c_min) ∧
      res.2.1 = β * ((1 + α_g) ^ res.2.2 * c_min) ∧
      start ≤ res.2.2 ∧ res.2.2 ≤ k_star ∧ γ * τ ≤ f res.1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro start k_star h1 h2 hgood
    have heq : k_star = start := by omega
    subst heq
    simpa [convertKnapsackAux] using hgood
  | succ fuel ih =>
    intro start k_star h1 h2 hgood
    dsimp only [convertKnapsackAux]
    split_ifs with hhit
    · exact ⟨rfl, rfl, le_rfl, h1, hhit⟩
    · have hne : start ≠ k_star := fun heq => hhit (heq ▸ hgood)
      have hlt : start + 1 ≤ k_star := by omega
      have hle : k_star ≤ (start + 1) + fuel := by omega
      obtain ⟨h1', h2', h3', h4', h5'⟩ := ih (start + 1) k_star hlt hle hgood
      exact ⟨h1', h2', by omega, h4', h5'⟩

/-- Existence of a geometric bracket `(1 + α)^(k* - 1) * c_min ≤ v_OPT ≤ (1 + α)^k* * c_min`
for any `v_OPT ≥ c_min > 0` and `α > 0`. -/
theorem exists_geom_bracket {c_min α_g v_OPT : ℝ}
    (hc : 0 < c_min) (hα : 0 < α_g) (hv : c_min ≤ v_OPT) :
    ∃ k : ℕ, 1 ≤ k ∧ (1 + α_g) ^ (k - 1) * c_min ≤ v_OPT ∧
      v_OPT ≤ (1 + α_g) ^ k * c_min ∧ (1 + α_g) ^ k * c_min ≤ (1 + α_g) * v_OPT := by
  have hex : ∃ n : ℕ, v_OPT / c_min ≤ (1 + α_g) ^ n := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((v_OPT / c_min - 1) / α_g)
    refine ⟨n, ?_⟩
    have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ α_g) n
    have h1 : v_OPT / c_min - 1 < (n : ℝ) * α_g := (div_lt_iff₀ hα).mp hn
    linarith
  classical
  let m := Nat.find hex
  have hm_spec : v_OPT / c_min ≤ (1 + α_g) ^ m := Nat.find_spec hex
  by_cases hm0 : m = 0
  · refine ⟨1, le_rfl, by simpa using hv, ?_, ?_⟩
    · have hle1 : v_OPT ≤ c_min := by
        have := hm_spec
        rw [hm0, pow_zero, div_le_one hc] at this
        exact this
      have h1 : c_min ≤ (1 + α_g) * c_min := by nlinarith
      simpa using hle1.trans h1
    · simpa using mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 1 + α_g)
  · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hprev : (1 + α_g) ^ (m - 1) < v_OPT / c_min := by
      have hnot := Nat.find_min hex (show m - 1 < m by omega)
      exact lt_of_not_ge hnot
    have hprev_mul : (1 + α_g) ^ (m - 1) * c_min ≤ v_OPT := by
      have := (lt_div_iff₀ hc).mp hprev
      linarith
    have hm_mul : v_OPT ≤ (1 + α_g) ^ m * c_min := (div_le_iff₀ hc).mp hm_spec
    have hpow_succ : (1 + α_g) ^ m = (1 + α_g) * (1 + α_g) ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
    refine ⟨m, hm_pos, hprev_mul, hm_mul, ?_⟩
    rw [hpow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left hprev_mul (by positivity)

/-- Automatic lower bound `c_min ≤ v_OPT` when `∑ j, p j ≤ 1`, `c_min ≤ c x`, and `f ∅ < τ`. -/
theorem cmin_le_vopt_of_sckp {P : DisjointPartition α ι} {f : Finset α → ℝ}
    {c : α → ℝ} {p : ι → ℝ} {τ v_OPT c_min : ℝ} {OPT : Finset α}
    (hc_min : ∀ x ∈ P.ground, c_min ≤ c x) (hc_nn : ∀ x ∈ P.ground, 0 ≤ c x)
    (hsum_p : ∑ j : ι, p j ≤ 1) (hv_nn : 0 ≤ v_OPT)
    (hOPT : IsSCKPFeasible P f c p τ v_OPT OPT) (hτ : f ∅ < τ) :
    c_min ≤ v_OPT := by
  have hne : OPT.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp] at hOPT
    linarith [hOPT.cover]
  obtain ⟨x, hx⟩ := hne
  have hc_x : c_min ≤ modularSum c OPT :=
    (hc_min x (hOPT.smkp.subset hx)).trans
      (Finset.single_le_sum (fun y hy => hc_nn y (hOPT.smkp.subset hy)) hx)
  have hc_le_v : modularSum c OPT ≤ v_OPT := by
    rw [P.modularSum_eq_sum_inter_part c hOPT.smkp.subset]
    calc ∑ j : ι, modularSum c (OPT ∩ P.part j)
        ≤ ∑ j : ι, p j * v_OPT := Finset.sum_le_sum fun j _ => hOPT.smkp.cost j
      _ = (∑ j : ι, p j) * v_OPT := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * v_OPT := mul_le_mul_of_nonneg_right hsum_p hv_nn
      _ = v_OPT := one_mul v_OPT
  exact hc_x.trans hc_le_v

/-- **Theorem `thm:convk`** (`main.tex:891-898, 918-935`):
Given any deterministic `(γ, β)`-bicriteria algorithm `alg` for SMKP, Algorithm `alg:convk`
(`convertKnapsack`) returns `(S, v_S, steps)` satisfying
`v_S ≤ β * (1 + α) * v_OPT`, `c(S ∩ U_j) ≤ p_j * v_S` for all `j`, `f(S) ≥ γ * τ`, and
`(1 + α)^(steps - 1) * c_min ≤ v_OPT` (i.e., `steps ≤ ⌊log_{1+α}(v_OPT / c_min)⌋ + 1`). -/
theorem convert_knapsack_guarantee {P : DisjointPartition α ι}
    {f : Finset α → ℝ} {c : α → ℝ} {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j)
    {τ v_OPT c_min α_g γ β : ℝ} (hc_min : 0 < c_min) (hα : 0 < α_g)
    (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hv_lo : c_min ≤ v_OPT)
    {OPT : Finset α} (hOPT : IsSCKPFeasible P f c p τ v_OPT OPT)
    {alg : ℝ → Finset α}
    (halg : ∀ v : ℝ, 0 ≤ v → ∀ O : Finset α, IsSMKPFeasible P c p v O →
      IsSMKPBicriteriaApprox P f c p v γ β O (alg v))
    {maxSteps : ℕ} (hmaxSteps : v_OPT ≤ (1 + α_g) ^ maxSteps * c_min) :
    let res := convertKnapsack alg f c_min α_g γ β τ maxSteps
    IsSCKPBicriteriaApprox P f c p τ v_OPT (β * (1 + α_g)) γ res.1 res.2.1 ∧
    1 ≤ res.2.2 ∧ (1 + α_g) ^ (res.2.2 - 1) * c_min ≤ v_OPT := by
  obtain ⟨k_star, hk1, hk_lo, hk_hi, hk_upper⟩ := exists_geom_bracket hc_min hα hv_lo
  have hk_le_max : k_star ≤ 1 + maxSteps := by
    by_contra hgt
    push Not at hgt
    have hpow : (1 + α_g) ^ maxSteps < (1 + α_g) ^ (k_star - 1) :=
      pow_lt_pow_right₀ (by linarith) (by omega)
    have hstrict : (1 + α_g) ^ maxSteps * c_min < (1 + α_g) ^ (k_star - 1) * c_min :=
      mul_lt_mul_of_pos_right hpow hc_min
    linarith
  have hv_star_nn : 0 ≤ (1 + α_g) ^ k_star * c_min := by positivity
  have hOPT_smkp : IsSMKPFeasible P c p ((1 + α_g) ^ k_star * c_min) OPT :=
    ⟨hOPT.smkp.subset, fun j => (hOPT.smkp.cost j).trans (mul_le_mul_of_nonneg_left hk_hi (hp j))⟩
  have hgood_star : γ * τ ≤ f (alg ((1 + α_g) ^ k_star * c_min)) := by
    have hbi := halg ((1 + α_g) ^ k_star * c_min) hv_star_nn OPT hOPT_smkp
    exact (mul_le_mul_of_nonneg_left hOPT.cover hγ).trans hbi.value
  have hspec := convertKnapsackAux_spec (β := β) maxSteps 1 k_star hk1 hk_le_max hgood_star
  dsimp only at hspec
  obtain ⟨hS_eq, hvS_eq, hk_ge1, hk_le_star, hf_ge⟩ := hspec
  dsimp only [convertKnapsack]
  set res := convertKnapsackAux alg f c_min α_g γ β τ maxSteps 1
  have hvg_nn : 0 ≤ (1 + α_g) ^ res.2.2 * c_min := by positivity
  have hbi_res := halg ((1 + α_g) ^ res.2.2 * c_min) hvg_nn ∅
    ⟨Finset.empty_subset _, fun j => by
      simp only [Finset.empty_inter, modularSum_empty]
      exact mul_nonneg (hp j) hvg_nn⟩
  have hvg_le_star : (1 + α_g) ^ res.2.2 * c_min ≤ (1 + α_g) ^ k_star * c_min :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hk_le_star) hc_min.le
  have hvS_le : res.2.1 ≤ β * (1 + α_g) * v_OPT := by
    rw [hvS_eq]
    calc β * ((1 + α_g) ^ res.2.2 * c_min)
        ≤ β * ((1 + α_g) ^ k_star * c_min) := mul_le_mul_of_nonneg_left hvg_le_star hβ
      _ ≤ β * ((1 + α_g) * v_OPT) := mul_le_mul_of_nonneg_left hk_upper hβ
      _ = β * (1 + α_g) * v_OPT := by ring
  have hSMKP_res : IsSMKPFeasible P c p res.2.1 res.1 := by
    rw [hS_eq, hvS_eq]
    refine ⟨hbi_res.subset, fun j => ?_⟩
    have := hbi_res.cost j
    linarith
  have hsteps_bound : (1 + α_g) ^ (res.2.2 - 1) * c_min ≤ v_OPT := by
    have hpow : (1 + α_g) ^ (res.2.2 - 1) ≤ (1 + α_g) ^ (k_star - 1) :=
      pow_le_pow_right₀ (by linarith) (Nat.sub_le_sub_right hk_le_star 1)
    exact (mul_le_mul_of_nonneg_right hpow hc_min.le).trans hk_lo
  exact ⟨⟨hvS_le, hSMKP_res, hf_ge⟩, hk_ge1, hsteps_bound⟩

/-- **SCKP Corollary** (`main.tex:465-473`):
Using `greedyKnapsackBi` (`procd:ksm`) as the subroutine inside `convertKnapsack` (`alg:convk`)
produces a `(2 (1 + α) ⌈ln(1/ε)/ln 2⌉, 1 - ε)`-bicriteria approximation for monotone SCKP. -/
theorem sckp_block_greedy_corollary {N : ℕ} {P : DisjointPartition α (Fin N)}
    {f : Finset α → ℝ} (hf : IsSubmodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    {c : α → ℝ} (hc_pos : ∀ x ∈ P.ground, 0 < c x)
    {p : Fin N → ℝ} (hp : ∀ j, 0 ≤ p j)
    {τ v_OPT c_min α_g ε : ℝ} (hc_min : 0 < c_min) (hα : 0 < α_g)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hv_lo : c_min ≤ v_OPT)
    {OPT : Finset α} (hOPT : IsSCKPFeasible P f c p τ v_OPT OPT)
    {maxSteps : ℕ} (hmaxSteps : v_OPT ≤ (1 + α_g) ^ maxSteps * c_min) :
    let res := convertKnapsack (fun v => greedyKnapsackBi P f c p v ε) f c_min α_g
      (1 - ε) (2 * (knapsackBiRounds ε : ℝ)) τ maxSteps
    IsSCKPBicriteriaApprox P f c p τ v_OPT
      (2 * (1 + α_g) * (knapsackBiRounds ε : ℝ)) (1 - ε) res.1 res.2.1 ∧
    1 ≤ res.2.2 ∧ (1 + α_g) ^ (res.2.2 - 1) * c_min ≤ v_OPT := by
  have h := convert_knapsack_guarantee hp hc_min hα (by linarith) (by positivity) hv_lo hOPT
    (fun v hv O hO => greedy_knapsack_bi_guarantee hf hmono hf0 hc_pos hp hv hε0 hO)
    hmaxSteps
  dsimp only at h ⊢
  obtain ⟨⟨hvS, hfeas, hval⟩, hge1, hst⟩ := h
  refine ⟨⟨?_, hfeas, hval⟩, hge1, hst⟩
  linarith

end ConvertKnapsack

end Papers.arxiv_2601_11755
