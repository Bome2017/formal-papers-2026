module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyue Liu, Taihei Oki, Chao Xu, "Proximity
   Theorem and FPT Algorithm for Minimum Group-labeled Matroid Bases", arXiv:2610.32798,
   https://arxiv.org/abs/2610.32798v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32798.Derivation
public import Papers.arxiv_2610_32798.SeparatedComponent
import Mathlib.Tactic.Linarith

/-!
# Weighted FPT Algorithm for Minimum-Cost `F`-Avoiding Matroid Bases

This module formalizes the recursive weighted fixed-parameter tractable (FPT) procedure, the
completeness of signature-profile candidate enumeration, and the main weighted FPT correctness
theorem in Section 4.3 of Siyue Liu, Taihei Oki, and Chao Xu, *Proximity Theorem and FPT
Algorithm for Minimum Group-labeled Matroid Bases* (`arXiv:2610.32798v1`) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2610_32798.swapCandidates`,
  `Papers.arxiv_2610_32798.notMem_swapCandidates_iff_forall_lt`,
  `Papers.arxiv_2610_32798.lightPair_not_avoiding_of_notMem_swapCandidates`,
  `Papers.arxiv_2610_32798.profileCandidates`,
  `Papers.arxiv_2610_32798.profileCandidates_subset_avoiding`,
  `Papers.arxiv_2610_32798.profileCandidates_finite`: single-exchange `F`-avoiding candidate
  bases around `A` and signature-enumeration candidate bases generated from `2 |F|`-step
  derivations of `ℓ[K] ∪ {ℓ(a)}`.
- `Papers.arxiv_2610_32798.fpt_complete_optKernel`: completeness of signature-profile candidate
  generation over `optSubproblemKernel` when the minimum-cost `F`-avoiding base `B` is not
  obtained by a single basis swap from `A`.
- `Papers.arxiv_2610_32798.minCostBaseChoice`,
  `Papers.arxiv_2610_32798.weightedSolveAux`,
  `Papers.arxiv_2610_32798.weightedSolveCore`,
  `Papers.arxiv_2610_32798.recursiveKernel`,
  `Papers.arxiv_2610_32798.collectedBases`,
  `Papers.arxiv_2610_32798.weightedSolveCore_of_notMem`,
  `Papers.arxiv_2610_32798.weightedSolveCore_of_mem`: fuel-indexed recursive solver `Solve(F)`,
  its recursive kernel `K`, and its collected candidate base family `ℬ`.
- `Papers.arxiv_2610_32798.weightedSolveCore_correct`,
  `Papers.arxiv_2610_32798.recursiveKernel_eq_optSubproblemKernel`,
  `Papers.arxiv_2610_32798.ncard_recursiveKernel_le`,
  `Papers.arxiv_2610_32798.ncard_derivationSteps_recursiveKernel_le`,
  `Papers.arxiv_2610_32798.fpt_separated`,
  `Papers.arxiv_2610_32798.fpt_complete`,
  `Papers.arxiv_2610_32798.mem_collectedBases_of_isMinCostAvoidingBase`: strong-induction
  correctness of `weightedSolveCore` under distinct base costs, identification of
  `recursiveKernel` with `optSubproblemKernel`, and unconditional separated-component and
  profile-completeness theorems directly on `weightedSolveCore`.
- `Papers.arxiv_2610_32798.weightedFPT`,
  `Papers.arxiv_2610_32798.weightedFPT_correct`,
  `Papers.arxiv_2610_32798.weightedFPT_exists_some`,
  `Papers.arxiv_2610_32798.sharpnessUnitCost`,
  `Papers.arxiv_2610_32798.weightedFPT_sharpnessMatroid`,
  `Papers.arxiv_2610_32798.weightedFPT_sharpnessMatroid_zero`: tie-broken weighted FPT solver
  for general real cost functions `c : α → ℝ`, its unconditional correctness theorem, and
  concrete non-vacuity and exact-distance attainment on `sharpnessMatroid r`.

## Source correspondence

In `main.tex` (Section 4.3, lines 1021–1025, 1156–1247, and
1324–1511):

- Single-swap and signature-profile candidate sets (lines 1200, 1207–1212, 1224, 1235–1241):
  `swapCandidates`, `notMem_swapCandidates_iff_forall_lt`,
  `lightPair_not_avoiding_of_notMem_swapCandidates`, `profileCandidates`,
  `profileCandidates_subset_avoiding`.
- Algorithm 1 (`\textsc{Solve}(F)`, lines 1185–1219):
  `minCostBaseChoice`, `weightedSolveAux`, `weightedSolveCore`, `recursiveKernel`,
  `collectedBases`, `weightedSolveCore_of_notMem`, `weightedSolveCore_of_mem`.
- Lemma 22 (`\label{lem:fpt-separated}`, lines 1324–1350):
  `fpt_separated` (building on `fpt_separated_optKernel`).
- Lemma 23 (`\label{lem:fpt-complete}`, lines 1393–1431):
  `fpt_complete_optKernel`, `fpt_complete`, `mem_collectedBases_of_isMinCostAvoidingBase`.
- Theorem 17 (`\label{thm:weighted-fpt}`, lines 1021–1025, 1474–1511):
  `weightedSolveCore_correct`, `recursiveKernel_eq_optSubproblemKernel`,
  `ncard_recursiveKernel_le`, `ncard_derivationSteps_recursiveKernel_le`, `weightedFPT`,
  `weightedFPT_correct`, `weightedFPT_exists_some`.

## Formalization Notes

None in this module; see `Papers.arxiv_2610_32798.Derivation` for the middle-exponent note in
the displayed candidate-signature inequality of the running-time analysis of
`\label{thm:weighted-fpt}`.
-/

@[expose] public section

open Set Function Matroid
open scoped BigOperators

namespace Papers.arxiv_2610_32798

/-! ### 1. Single-Swap and Signature-Profile Candidate Sets -/

/-- The set of `F`-avoiding bases of `M` obtainable from `A` by a single element exchange
`insert y (A \ {x})` with `x ∈ A` and `y ∈ M.E \ A`. -/
def swapCandidates {α G : Type*} [AddCommMonoid G] (M : Matroid α) (ℓ : α → G) (F : Set G)
    (A : Set α) : Set (Set α) :=
  {B' : Set α | ∃ x ∈ A, ∃ y ∈ M.E \ A, B' = insert y (A \ {x}) ∧ IsAvoidingBase M ℓ F B'}

/-- Unfolded definition of `swapCandidates`. -/
theorem swapCandidates_def {α G : Type*} [AddCommMonoid G] (M : Matroid α) (ℓ : α → G)
    (F : Set G) (A : Set α) :
    swapCandidates M ℓ F A =
      {B' : Set α | ∃ x ∈ A, ∃ y ∈ M.E \ A,
        B' = insert y (A \ {x}) ∧ IsAvoidingBase M ℓ F B'} :=
  rfl

/-- Membership characterization for `swapCandidates M ℓ F A`. -/
@[simp, grind =]
theorem mem_swapCandidates_iff {α G : Type*} [AddCommMonoid G] {M : Matroid α} {ℓ : α → G}
    {F : Set G} {A B' : Set α} :
    B' ∈ swapCandidates M ℓ F A ↔
      ∃ x ∈ A, ∃ y ∈ M.E \ A, B' = insert y (A \ {x}) ∧ IsAvoidingBase M ℓ F B' :=
  Iff.rfl

/-- Every base in `swapCandidates M ℓ F A` is an `F`-avoiding base of `M`. -/
theorem swapCandidates_subset_avoiding {α G : Type*} [AddCommMonoid G] {M : Matroid α}
    {ℓ : α → G} {F : Set G} {A : Set α} :
    swapCandidates M ℓ F A ⊆ {B' : Set α | IsAvoidingBase M ℓ F B'} :=
  fun _ ⟨_, _, _, _, _, hB'⟩ ↦ hB'

/-- On a finite matroid `M`, `swapCandidates M ℓ F A` is finite. -/
theorem swapCandidates_finite {α G : Type*} [AddCommMonoid G] (M : Matroid α) [M.Finite]
    (ℓ : α → G) (F : Set G) (A : Set α) :
    (swapCandidates M ℓ F A).Finite :=
  M.ground_finite.powerset.subset fun _ h ↦ (swapCandidates_subset_avoiding h).1.subset_ground

/-- Under distinct base costs, a minimum-cost `F`-avoiding base `B` lies outside
`swapCandidates M ℓ F A` if and only if every `F`-avoiding single-exchange base
`insert y (A \ {x})` (`x ∈ A`, `y ∈ M.E \ A`) has strictly larger cost than `B`. -/
theorem notMem_swapCandidates_iff_forall_lt {α G : Type*} [AddCommMonoid G] {M : Matroid α}
    {ℓ : α → G} {c : α → ℝ} (hdist : HasDistinctBaseCosts M c) {F : Set G} {A B : Set α}
    (hB : IsMinCostAvoidingBase M ℓ c F B) :
    B ∉ swapCandidates M ℓ F A ↔
      ∀ x ∈ A, ∀ y ∈ M.E \ A, IsAvoidingBase M ℓ F (insert y (A \ {x})) →
        setSum c B < setSum c (insert y (A \ {x})) := by
  constructor
  · intro hno x hx y hy hav
    refine lt_of_le_of_ne (hB.2 _ hav) fun heq ↦ hno ?_
    exact ⟨x, hx, y, hy, hdist hB.1.1 hav.1 heq, hB.1⟩
  · rintro hall ⟨x, hx, y, hy, rfl, hav⟩
    exact lt_irrefl _ (hall x hx y hy hav)

/-- Under distinct base costs on a finite matroid `M`, if `A` is a minimum-cost base, `B` is a
minimum-cost `F`-avoiding base, and `B ∉ swapCandidates M ℓ F A`, then no light exchangeable
pair `(x, y)` at threshold `setSum c B - setSum c A` yields an `F`-avoiding base
`insert y (A \ {x})`. -/
theorem lightPair_not_avoiding_of_notMem_swapCandidates {α G : Type*} [AddCommMonoid G]
    {M : Matroid α} [M.Finite] {ℓ : α → G} {c : α → ℝ}
    (hdist : HasDistinctBaseCosts M c) {F : Set G} {A B : Set α}
    (hA : IsMinCostBase M c A) (hB : IsMinCostAvoidingBase M ℓ c F B)
    (hno_swap : B ∉ swapCandidates M ℓ F A) {x y : α}
    (hlp : IsLightExchangeablePair M c (setSum c B - setSum c A) A x y) :
    ¬ IsAvoidingBase M ℓ F (insert y (A \ {x})) := by
  intro hav
  have hlt :=
    (notMem_swapCandidates_iff_forall_lt hdist hB).mp hno_swap x hlp.1.1 y hlp.1.2.1 hav
  rw [setSum_insert_sdiff_singleton c hA.1.finite hlp.1.1 hlp.1.2.1.2] at hlt
  have hle : c y - c x ≤ setSum c B - setSum c A := hlp.2
  linarith

/-- Candidate bases returned by signature enumeration over `2 * F.ncard`-step derivations of
`labelImage ℓ K ∪ {ℓ a}` across all `a ∈ A` at distance bound `d = F.ncard`. -/
noncomputable def profileCandidates {α G : Type*} [AddCommGroup G] (M : Matroid α) [M.Finite]
    (ℓ : α → G) (c : α → ℝ) (F : Set G) (A K : Set α) : Set (Set α) :=
  {B' : Set α | ∃ a ∈ A,
    signatureEnumSolve M ℓ c F
      (derivationSteps F (setSum ℓ A) (2 * F.ncard) (labelImage ℓ K ∪ {ℓ a})) A F.ncard =
        some B'}

/-- Unfolded definition of `profileCandidates`. -/
theorem profileCandidates_def {α G : Type*} [AddCommGroup G] (M : Matroid α) [M.Finite]
    (ℓ : α → G) (c : α → ℝ) (F : Set G) (A K : Set α) :
    profileCandidates M ℓ c F A K =
      {B' : Set α | ∃ a ∈ A,
        signatureEnumSolve M ℓ c F
          (derivationSteps F (setSum ℓ A) (2 * F.ncard) (labelImage ℓ K ∪ {ℓ a})) A F.ncard =
            some B'} :=
  rfl

/-- Membership characterization for `profileCandidates M ℓ c F A K`. -/
@[simp, grind =]
theorem mem_profileCandidates_iff {α G : Type*} [AddCommGroup G] {M : Matroid α} [M.Finite]
    {ℓ : α → G} {c : α → ℝ} {F : Set G} {A K B' : Set α} :
    B' ∈ profileCandidates M ℓ c F A K ↔
      ∃ a ∈ A,
        signatureEnumSolve M ℓ c F
          (derivationSteps F (setSum ℓ A) (2 * F.ncard) (labelImage ℓ K ∪ {ℓ a})) A F.ncard =
            some B' :=
  Iff.rfl

private lemma isBase_of_signatureEnumSolve_eq_some {α G : Type*} [AddCommMonoid G]
    {M : Matroid α} [M.Finite] {ℓ : α → G} {c : α → ℝ} {F Λ : Set G} {A B' : Set α} {d : ℕ}
    (hres : signatureEnumSolve M ℓ c F Λ A d = some B') : M.IsBase B' := by
  classical
  let cand : Set (Set α) :=
    {B : Set α | M.IsBase B ∧ ∃ b ∈ validCloseSignaturesOn M ℓ F Λ A d,
      (signaturePartitionMatroid M ℓ Λ A b).IsBase B}
  have hfin : cand.Finite := M.ground_finite.powerset.subset fun _ h ↦ h.1.subset_ground
  change (let _ := Classical.propDecidable; if hne : cand.Nonempty then
    some (Finset.exists_min_image hfin.toFinset (setSum c)
      (hfin.toFinset_nonempty.mpr hne)).choose else none) = some B' at hres
  dsimp only at hres
  split_ifs at hres with hne
  have hspec := (Finset.exists_min_image hfin.toFinset (setSum c)
    (hfin.toFinset_nonempty.mpr hne)).choose_spec
  rw [← Option.some.inj hres]
  exact ((Finite.mem_toFinset hfin).mp hspec.1).1

/-- Every element of `profileCandidates M ℓ c F A K` is a base of `M`. -/
theorem isBase_of_mem_profileCandidates {α G : Type*} [AddCommGroup G] {M : Matroid α}
    [M.Finite] {ℓ : α → G} {c : α → ℝ} {F : Set G} {A K B' : Set α}
    (hB' : B' ∈ profileCandidates M ℓ c F A K) : M.IsBase B' := by
  obtain ⟨_, _, hres⟩ := hB'
  exact isBase_of_signatureEnumSolve_eq_some hres

/-- When `F` and `K` are finite and `A` is a base of `M`, every candidate in
`profileCandidates M ℓ c F A K` is an `F`-avoiding base of `M`. -/
theorem profileCandidates_subset_avoiding {α G : Type*} [AddCommGroup G] {M : Matroid α}
    [M.Finite] {ℓ : α → G} {c : α → ℝ} {F : Set G} {A K : Set α}
    (hF : F.Finite) (hA : M.IsBase A) (hK : K.Finite) :
    profileCandidates M ℓ c F A K ⊆ {B' : Set α | IsAvoidingBase M ℓ F B'} := by
  rintro B' ⟨a, _, hres⟩
  have hHa_fin : (labelImage ℓ K ∪ {ℓ a}).Finite :=
    (labelImage_finite ℓ hK).union (finite_singleton (ℓ a))
  have hΛ_fin := derivationSteps_finite (F := F) (g₀ := setSum ℓ A) (q := 2 * F.ncard) hHa_fin hF
  exact (signatureEnumSolve_some hΛ_fin hA hres).1.1

/-- On a finite matroid `M`, `profileCandidates M ℓ c F A K` is finite. -/
theorem profileCandidates_finite {α G : Type*} [AddCommGroup G] (M : Matroid α) [M.Finite]
    (ℓ : α → G) (c : α → ℝ) (F : Set G) (A K : Set α) :
    (profileCandidates M ℓ c F A K).Finite :=
  M.ground_finite.powerset.subset fun _ h ↦ (isBase_of_mem_profileCandidates h).subset_ground

/-! ### 2. Profile Completeness on `optSubproblemKernel` -/

/-- **Profile completeness on the optimal subproblem kernel**: under distinct base costs on a
finite matroid `M`, if `F` is finite, `A` is a minimum-cost base with `setSum ℓ A ∈ F`, and `B`
is a minimum-cost `F`-avoiding base not in `swapCandidates M ℓ F A`, then `B` belongs to
`profileCandidates M ℓ c F A (optSubproblemKernel M ℓ c A F)`. -/
theorem fpt_complete_optKernel {α G : Type*} [AddCommGroup G] {M : Matroid α} [M.Finite]
    {ℓ : α → G} {c : α → ℝ} (hdist : HasDistinctBaseCosts M c)
    {F : Set G} (hF : F.Finite) {A B : Set α}
    (hA : IsMinCostBase M c A) (hB : IsMinCostAvoidingBase M ℓ c F B)
    (hA_in_F : setSum ℓ A ∈ F) (hno_swap : B ∉ swapCandidates M ℓ F A) :
    B ∈ profileCandidates M ℓ c F A (optSubproblemKernel M ℓ c A F) := by
  classical
  let K : Set α := optSubproblemKernel M ℓ c A F
  have hK_fin : K.Finite := optSubproblemKernel_finite hA.1
  obtain ⟨B₀, hB₀, hdist_B₀⟩ := proximity M hF ℓ c hA ⟨B, hB.1⟩
  have hB₀_eq : B₀ = B :=
    hdist hB₀.1.1 hB.1.1 (le_antisymm (hB₀.2 B hB.1) (hB.2 B₀ hB₀.1))
  have hdist_AB : baseDist A B ≤ F.ncard := hB₀_eq ▸ hdist_B₀
  have hsymm_fin : (symmDiff A B).Finite := hA.1.finite.symmDiff hB.1.1.finite
  have hsymm_card : (symmDiff A B).ncard ≤ 2 * F.ncard := by
    rw [ncard_symmDiff_eq_two_mul_baseDist hA.1 hB.1.1]
    exact Nat.mul_le_mul_left 2 hdist_AB
  have hsig_le : sigDiff (sig M ℓ A) (sig M ℓ B) ≤ 2 * F.ncard :=
    (sigDiff_le_two_mul_baseDist ℓ hA.1 hB.1.1).trans (Nat.mul_le_mul_left 2 hdist_AB)
  have hall_lp : ∀ x y,
      IsLightExchangeablePair M c (setSum c B - setSum c A) A x y →
        ¬ IsAvoidingBase M ℓ F (insert y (A \ {x})) :=
    fun _ _ hlp ↦ lightPair_not_avoiding_of_notMem_swapCandidates hdist hA hB hno_swap hlp
  have hex_a : ∃ a ∈ A, labelImage ℓ (symmDiff A B) ⊆
      derivationSteps F (setSum ℓ A) (2 * F.ncard) (labelImage ℓ K ∪ {ℓ a}) := by
    by_cases hconn_all : ∀ Z_k, IsLightComponent M c A B Z_k →
        (Z_k ∩ K).Nonempty ∨ IsLightIncident M c (setSum c B - setSum c A) A Z_k K
    · have hAB_ne : A ≠ B := fun heq ↦ hB.1.2 (heq ▸ hA_in_F)
      have hnot_sub : ¬ A ⊆ B := fun hsub ↦ hAB_ne (hA.1.eq_of_subset_isBase hB.1.1 hsub)
      obtain ⟨a, haA, -⟩ := not_subset.mp hnot_sub
      refine ⟨a, haA, ?_⟩
      rintro _ ⟨e, he_symm, rfl⟩
      obtain ⟨Z_k, hZ, heZ⟩ := exists_isLightComponent_mem (M := M) (c := c) he_symm
      have hZk_le : Z_k.ncard ≤ 2 * F.ncard :=
        (ncard_le_ncard hZ.subset_symmDiff hsymm_fin).trans hsymm_card
      have hconn : (Z_k ∩ K).Nonempty ∨
          ∃ z ∈ K, ∃ ρ ∈ Z_k,
            IsLightExchangeablePair M c (setSum c B - setSum c A) A z ρ ∨
              IsLightExchangeablePair M c (setSum c B - setSum c A) A ρ z := by
        rcases hconn_all Z_k hZ with hne | ⟨x, y, hxy, ⟨hxZ, hyK⟩ | ⟨hxK, hyZ⟩⟩
        · exact Or.inl hne
        · exact Or.inr ⟨y, hyK, x, hxZ, Or.inr hxy⟩
        · exact Or.inr ⟨x, hxK, y, hyZ, Or.inl hxy⟩
      exact isLightComponent_labelImage_subset_of_inter_or_incident hA.1 hB.1.1 hA_in_F hall_lp
        hZ subset_union_left hconn hZk_le ⟨e, heZ, rfl⟩
    · push Not at hconn_all
      obtain ⟨Z_k, hZ, hnot_inter, hnot_inc⟩ := hconn_all
      have hdj : Disjoint Z_k K := disjoint_iff_inter_eq_empty.mpr hnot_inter
      have hsub_KZ : symmDiff A B ⊆ K ∪ Z_k :=
        symmDiff_subset_optSubproblemKernel_union_of_separated hdist hA hB hZ hdj hnot_inc
      have hZ_fin : Z_k.Finite := hsymm_fin.subset hZ.subset_symmDiff
      have hZ_ex : IsExchangeable M A Z_k := hZ.isExchangeable_left hA hB.1.1
      have hZA_ne : (Z_k ∩ A).Nonempty := by
        by_contra hZA_emp
        have hZA_eq : Z_k ∩ A = ∅ := not_nonempty_iff_eq_empty.mp hZA_emp
        have hcard_eq := hZ_ex.ncard_inter_eq_ncard_sdiff hA.1
        rw [hZA_eq, ncard_empty] at hcard_eq
        have hZsA_eq : Z_k \ A = ∅ := (ncard_eq_zero hZ_fin.sdiff).mp hcard_eq.symm
        have hZ_emp : Z_k = ∅ := by
          rw [← inter_union_sdiff Z_k A, hZA_eq, hZsA_eq, empty_union]
        exact hZ.nonempty.ne_empty hZ_emp
      obtain ⟨a, haZ, haA⟩ := hZA_ne
      refine ⟨a, haA, ?_⟩
      rintro _ ⟨e, he_symm, rfl⟩
      rcases hsub_KZ he_symm with heK | heZ
      · exact subset_derivationSteps_of_mem hA_in_F (Or.inl ⟨e, heK, rfl⟩)
      · have hZk_le : Z_k.ncard ≤ 2 * F.ncard :=
          (ncard_le_ncard hZ.subset_symmDiff hsymm_fin).trans hsymm_card
        have ha_mem0 : ℓ a ∈ derivationSteps F (setSum ℓ A) 0 (labelImage ℓ K ∪ {ℓ a}) :=
          Or.inr (mem_singleton (ℓ a))
        exact isLightComponent_labelImage_subset_derivationSteps hA.1 hB.1.1 hA_in_F hall_lp
          hZ haZ ha_mem0 (by omega) ⟨e, heZ, rfl⟩
  obtain ⟨a, haA, hsub_Λ⟩ := hex_a
  let Λ_a : Set G := derivationSteps F (setSum ℓ A) (2 * F.ncard) (labelImage ℓ K ∪ {ℓ a})
  have hHa_fin : (labelImage ℓ K ∪ {ℓ a}).Finite :=
    (labelImage_finite ℓ hK_fin).union (finite_singleton (ℓ a))
  have hΛa_fin : Λ_a.Finite := derivationSteps_finite hHa_fin hF
  have hB_range : B ∈ signatureSearchRange M ℓ F Λ_a A F.ncard := ⟨hB.1, hsub_Λ, hsig_le⟩
  refine ⟨a, haA, ?_⟩
  cases hres : signatureEnumSolve M ℓ c F Λ_a A F.ncard with
  | none =>
    have hemp := (signatureEnumSolve_none_iff hΛa_fin hA.1).mp hres
    rw [hemp] at hB_range
    exact False.elim hB_range
  | some B' =>
    obtain ⟨hB'_range, hB'_min⟩ := signatureEnumSolve_some hΛa_fin hA.1 hres
    have hcost_eq : setSum c B' = setSum c B :=
      le_antisymm (hB'_min B hB_range) (hB.2 B' hB'_range.1)
    exact congrArg some (hdist hB'_range.1.1 hB.1.1 hcost_eq)

/-! ### 3. Recursive Weighted FPT Solver (`Solve(F)`) -/

/-- Canonical choice of a minimum-cost base of a finite matroid `M` under cost `c : α → ℝ`. -/
noncomputable def minCostBaseChoice {α : Type*} (M : Matroid α) [M.Finite] (c : α → ℝ) :
    Set α :=
  (exists_isMinCostBase M c).choose

/-- `minCostBaseChoice M c` is always a minimum-cost base of `M` under `c`. -/
theorem isMinCostBase_minCostBaseChoice {α : Type*} (M : Matroid α) [M.Finite] (c : α → ℝ) :
    IsMinCostBase M c (minCostBaseChoice M c) :=
  (exists_isMinCostBase M c).choose_spec

/-- Under `HasDistinctBaseCosts M c`, every minimum-cost base `A` of `M` equals
`minCostBaseChoice M c`. -/
theorem eq_minCostBaseChoice_of_hasDistinctBaseCosts {α : Type*} {M : Matroid α} [M.Finite]
    {c : α → ℝ} (hdist : HasDistinctBaseCosts M c) {A : Set α} (hA : IsMinCostBase M c A) :
    A = minCostBaseChoice M c := by
  have hmc := isMinCostBase_minCostBaseChoice M c
  exact hdist hA.1 hmc.1 (le_antisymm (hA.2 _ hmc.1) (hmc.2 A hA.1))

private noncomputable def selectMinCostCandidate {α : Type*} (c : α → ℝ) (cand : Set (Set α))
    (hfin : cand.Finite) : Option (Set α) :=
  let _ := Classical.propDecidable
  if hne : cand.Nonempty then
    some (Finset.exists_min_image hfin.toFinset (setSum c)
      (hfin.toFinset_nonempty.mpr hne)).choose
  else none

private lemma selectMinCostCandidate_congr {α : Type*} (c : α → ℝ) {cand₁ cand₂ : Set (Set α)}
    (h₁ : cand₁.Finite) (h₂ : cand₂.Finite) (heq : cand₁ = cand₂) :
    selectMinCostCandidate c cand₁ h₁ = selectMinCostCandidate c cand₂ h₂ := by
  subst heq
  rfl

private lemma selectMinCostCandidate_some {α : Type*} {c : α → ℝ} {cand : Set (Set α)}
    (hfin : cand.Finite) {B : Set α} (hres : selectMinCostCandidate c cand hfin = some B) :
    B ∈ cand ∧ ∀ B' ∈ cand, setSum c B ≤ setSum c B' := by
  classical
  dsimp [selectMinCostCandidate] at hres
  split_ifs at hres with hne
  have hspec := (Finset.exists_min_image hfin.toFinset (setSum c)
    (hfin.toFinset_nonempty.mpr hne)).choose_spec
  rw [← Option.some.inj hres]
  exact ⟨(Finite.mem_toFinset hfin).mp hspec.1,
    fun B' hB' ↦ hspec.2 B' ((Finite.mem_toFinset hfin).mpr hB')⟩

private lemma selectMinCostCandidate_none_iff {α : Type*} {c : α → ℝ} {cand : Set (Set α)}
    (hfin : cand.Finite) :
    selectMinCostCandidate c cand hfin = none ↔ ¬ cand.Nonempty := by
  classical
  dsimp [selectMinCostCandidate]
  split_ifs with hne
  · exact ⟨fun h ↦ (by cases h), fun hnot ↦ (hnot hne).elim⟩
  · exact ⟨fun _ ↦ hne, fun _ ↦ rfl⟩

/-- Fuel-indexed recursion for the weighted FPT solver `Solve(F)` on `Set G`. -/
noncomputable def weightedSolveAux {α G : Type*} [AddCommGroup G] (M : Matroid α) [M.Finite]
    (ℓ : α → G) (c : α → ℝ) : ℕ → Set G → Option (Set α)
  | 0, F =>
      let _ := Classical.propDecidable
      let A := minCostBaseChoice M c
      if setSum ℓ A ∉ F then some A else none
  | n + 1, F =>
      let _ := Classical.propDecidable
      let A := minCostBaseChoice M c
      if setSum ℓ A ∉ F then some A
      else
        let K : Set α := {e : α | ∃ f ∈ F, ∃ B_f : Set α,
          weightedSolveAux M ℓ c n (F \ {f}) = some B_f ∧ e ∈ symmDiff A B_f}
        let cand : Set (Set α) := swapCandidates M ℓ F A ∪ profileCandidates M ℓ c F A K
        if hne : cand.Nonempty then
          have hfin : cand.Finite :=
            (swapCandidates_finite M ℓ F A).union (profileCandidates_finite M ℓ c F A K)
          some (Finset.exists_min_image hfin.toFinset (setSum c)
            (hfin.toFinset_nonempty.mpr hne)).choose
        else none

/-- Recursive weighted FPT procedure `Solve(F)` invoked with fuel `F.ncard`. -/
noncomputable def weightedSolveCore {α G : Type*} [AddCommGroup G] (M : Matroid α) [M.Finite]
    (ℓ : α → G) (c : α → ℝ) (F : Set G) : Option (Set α) :=
  weightedSolveAux M ℓ c F.ncard F

/-- Unfolded definition of `weightedSolveCore`. -/
theorem weightedSolveCore_def {α G : Type*} [AddCommGroup G] (M : Matroid α) [M.Finite]
    (ℓ : α → G) (c : α → ℝ) (F : Set G) :
    weightedSolveCore M ℓ c F = weightedSolveAux M ℓ c F.ncard F :=
  rfl

/-- Recursive subproblem kernel `K` constructed by `weightedSolveCore` from recursive calls on
`F \ {f}` across all `f ∈ F`. -/
def recursiveKernel {α G : Type*} [AddCommGroup G] (M : Matroid α) [M.Finite]
    (ℓ : α → G) (c : α → ℝ) (F : Set G) : Set α :=
  {e : α | ∃ f ∈ F, ∃ B_f : Set α,
    weightedSolveCore M ℓ c (F \ {f}) = some B_f ∧ e ∈ symmDiff (minCostBaseChoice M c) B_f}

/-- Unfolded definition of `recursiveKernel`. -/
theorem recursiveKernel_def {α G : Type*} [AddCommGroup G] (M : Matroid α) [M.Finite]
    (ℓ : α → G) (c : α → ℝ) (F : Set G) :
    recursiveKernel M ℓ c F =
      {e : α | ∃ f ∈ F, ∃ B_f : Set α,
        weightedSolveCore M ℓ c (F \ {f}) = some B_f ∧
          e ∈ symmDiff (minCostBaseChoice M c) B_f} :=
  rfl

/-- Membership characterization for `recursiveKernel M ℓ c F`. -/
@[simp, grind =]
theorem mem_recursiveKernel_iff {α G : Type*} [AddCommGroup G] {M : Matroid α} [M.Finite]
    {ℓ : α → G} {c : α → ℝ} {F : Set G} {e : α} :
    e ∈ recursiveKernel M ℓ c F ↔
      ∃ f ∈ F, ∃ B_f : Set α,
        weightedSolveCore M ℓ c (F \ {f}) = some B_f ∧
          e ∈ symmDiff (minCostBaseChoice M c) B_f :=
  Iff.rfl

/-- Candidate bases `ℬ` collected by `weightedSolveCore M ℓ c F` when
`setSum ℓ (minCostBaseChoice M c) ∈ F`. -/
noncomputable def collectedBases {α G : Type*} [AddCommGroup G] (M : Matroid α) [M.Finite]
    (ℓ : α → G) (c : α → ℝ) (F : Set G) : Set (Set α) :=
  swapCandidates M ℓ F (minCostBaseChoice M c) ∪
    profileCandidates M ℓ c F (minCostBaseChoice M c) (recursiveKernel M ℓ c F)

/-- Unfolded definition of `collectedBases`. -/
theorem collectedBases_def {α G : Type*} [AddCommGroup G] (M : Matroid α) [M.Finite]
    (ℓ : α → G) (c : α → ℝ) (F : Set G) :
    collectedBases M ℓ c F =
      swapCandidates M ℓ F (minCostBaseChoice M c) ∪
        profileCandidates M ℓ c F (minCostBaseChoice M c) (recursiveKernel M ℓ c F) :=
  rfl

/-- Membership characterization for `collectedBases M ℓ c F`. -/
@[simp, grind =]
theorem mem_collectedBases_iff {α G : Type*} [AddCommGroup G] {M : Matroid α} [M.Finite]
    {ℓ : α → G} {c : α → ℝ} {F : Set G} {B' : Set α} :
    B' ∈ collectedBases M ℓ c F ↔
      B' ∈ swapCandidates M ℓ F (minCostBaseChoice M c) ∨
        B' ∈ profileCandidates M ℓ c F (minCostBaseChoice M c) (recursiveKernel M ℓ c F) :=
  Iff.rfl

/-- On a finite matroid `M`, `collectedBases M ℓ c F` is finite. -/
theorem collectedBases_finite {α G : Type*} [AddCommGroup G] (M : Matroid α) [M.Finite]
    (ℓ : α → G) (c : α → ℝ) (F : Set G) :
    (collectedBases M ℓ c F).Finite :=
  (swapCandidates_finite M ℓ F _).union (profileCandidates_finite M ℓ c F _ _)

/-- Whenever `setSum ℓ (minCostBaseChoice M c) ∉ F`, `weightedSolveCore M ℓ c F` immediately
returns `some (minCostBaseChoice M c)`. -/
theorem weightedSolveCore_of_notMem {α G : Type*} [AddCommGroup G] (M : Matroid α) [M.Finite]
    (ℓ : α → G) (c : α → ℝ) {F : Set G}
    (hnot : setSum ℓ (minCostBaseChoice M c) ∉ F) :
    weightedSolveCore M ℓ c F = some (minCostBaseChoice M c) := by
  rw [weightedSolveCore_def]
  cases F.ncard with
  | zero => simp [weightedSolveAux, hnot]
  | succ n => simp [weightedSolveAux, hnot]

/-- On the empty forbidden set `∅`, `weightedSolveCore` returns `some (minCostBaseChoice M c)`. -/
@[simp]
theorem weightedSolveCore_empty {α G : Type*} [AddCommGroup G] (M : Matroid α) [M.Finite]
    (ℓ : α → G) (c : α → ℝ) :
    weightedSolveCore M ℓ c (∅ : Set G) = some (minCostBaseChoice M c) :=
  weightedSolveCore_of_notMem M ℓ c (notMem_empty _)

/-- Exact recursive unfolding of `weightedSolveCore M ℓ c F` when `F` is finite and
`setSum ℓ (minCostBaseChoice M c) ∈ F`: recursive calls on `F \ {f}` match
`weightedSolveCore M ℓ c (F \ {f})`, so the solver chooses a minimum-cost base in
`collectedBases M ℓ c F` (or `none` if empty). -/
theorem weightedSolveCore_of_mem {α G : Type*} [AddCommGroup G] (M : Matroid α) [M.Finite]
    (ℓ : α → G) (c : α → ℝ) {F : Set G} (hF : F.Finite)
    (hmem : setSum ℓ (minCostBaseChoice M c) ∈ F) :
    weightedSolveCore M ℓ c F =
      let _ := Classical.propDecidable
      if hne : (collectedBases M ℓ c F).Nonempty then
        have hfin : (collectedBases M ℓ c F).Finite := collectedBases_finite M ℓ c F
        some (Finset.exists_min_image hfin.toFinset (setSum c)
          (hfin.toFinset_nonempty.mpr hne)).choose
      else none := by
  classical
  have hFne : F.Nonempty := ⟨_, hmem⟩
  have hpos : 0 < F.ncard := hFne.ncard_pos hF
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  rw [weightedSolveCore_def, hn]
  let A := minCostBaseChoice M c
  let K₀ : Set α := {e : α | ∃ f ∈ F, ∃ B_f : Set α,
    weightedSolveAux M ℓ c n (F \ {f}) = some B_f ∧ e ∈ symmDiff A B_f}
  let cand₀ : Set (Set α) := swapCandidates M ℓ F A ∪ profileCandidates M ℓ c F A K₀
  have hK_eq : K₀ = recursiveKernel M ℓ c F := by
    ext e
    simp only [K₀, A, mem_recursiveKernel_iff, weightedSolveCore_def, mem_ofPred_eq]
    refine exists_congr fun f ↦ and_congr_right fun hf ↦ ?_
    have hcard : (F \ {f}).ncard = n := by
      have h1 := ncard_sdiff_singleton_add_one hf hF
      omega
    rw [hcard]
  have hcand_eq : cand₀ = collectedBases M ℓ c F := by
    simp only [cand₀, A, collectedBases_def, hK_eq]
  have hfin₀ : cand₀.Finite :=
    (swapCandidates_finite M ℓ F A).union (profileCandidates_finite M ℓ c F A K₀)
  have hlhs : weightedSolveAux M ℓ c (n + 1) F = selectMinCostCandidate c cand₀ hfin₀ := by
    simp [weightedSolveAux, A, K₀, cand₀, selectMinCostCandidate, hmem]
  rw [hlhs, selectMinCostCandidate_congr c hfin₀ (collectedBases_finite M ℓ c F) hcand_eq]
  rfl

/-! ### 4. Strong-Induction Correctness and Weighted FPT Theorem -/

/-- **Correctness of `weightedSolveCore` under distinct base costs**: for any finite matroid `M`,
labeling `ℓ : α → G`, cost `c : α → ℝ` with distinct base costs, and finite forbidden set `F`,
`weightedSolveCore M ℓ c F` returns `some B` only when `B` is a minimum-cost `F`-avoiding base,
and returns `none` if and only if no `F`-avoiding base exists. -/
theorem weightedSolveCore_correct {α G : Type*} [AddCommGroup G] {M : Matroid α} [M.Finite]
    {ℓ : α → G} {c : α → ℝ} (hdist : HasDistinctBaseCosts M c)
    {F : Set G} (hF : F.Finite) :
    (∀ B, weightedSolveCore M ℓ c F = some B → IsMinCostAvoidingBase M ℓ c F B) ∧
      (weightedSolveCore M ℓ c F = none ↔ ¬ ∃ B, IsAvoidingBase M ℓ F B) := by
  classical
  suffices hmain : ∀ (k : ℕ) (F' : Set G), F'.Finite → F'.ncard = k →
      (∀ B, weightedSolveCore M ℓ c F' = some B → IsMinCostAvoidingBase M ℓ c F' B) ∧
        (weightedSolveCore M ℓ c F' = none ↔ ¬ ∃ B, IsAvoidingBase M ℓ F' B) from
    hmain F.ncard F hF rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro F' hF' hk
    let A := minCostBaseChoice M c
    have hA : IsMinCostBase M c A := isMinCostBase_minCostBaseChoice M c
    by_cases hA_mem : setSum ℓ A ∈ F'
    · have ih_sub : ∀ f ∈ F',
          (∀ B_f, weightedSolveCore M ℓ c (F' \ {f}) = some B_f →
            IsMinCostAvoidingBase M ℓ c (F' \ {f}) B_f) ∧
          (weightedSolveCore M ℓ c (F' \ {f}) = none ↔
            ¬ ∃ B_f, IsAvoidingBase M ℓ (F' \ {f}) B_f) := fun f hf ↦ by
        have hlt : (F' \ {f}).ncard < k := by
          have h1 := ncard_sdiff_singleton_add_one hf hF'
          omega
        exact ih (F' \ {f}).ncard hlt (F' \ {f}) hF'.sdiff rfl
      have hK_eq : recursiveKernel M ℓ c F' = optSubproblemKernel M ℓ c A F' := by
        ext e
        simp only [mem_recursiveKernel_iff, mem_optSubproblemKernel_iff, A]
        refine exists_congr fun f ↦ and_congr_right fun hf ↦ ?_
        constructor
        · rintro ⟨B_f, hres, he⟩
          exact ⟨B_f, (ih_sub f hf).1 B_f hres, he⟩
        · rintro ⟨B_f, hBf, he⟩
          cases hres : weightedSolveCore M ℓ c (F' \ {f}) with
          | none =>
            exact False.elim (((ih_sub f hf).2.mp hres) ⟨B_f, hBf.1⟩)
          | some B_f' =>
            have hBf' := (ih_sub f hf).1 B_f' hres
            have heq : B_f' = B_f :=
              hdist hBf'.1.1 hBf.1.1 (le_antisymm (hBf'.2 B_f hBf.1) (hBf.2 B_f' hBf'.1))
            exact ⟨B_f, congrArg some heq, he⟩
      have hK_fin : (recursiveKernel M ℓ c F').Finite :=
        hK_eq ▸ optSubproblemKernel_finite hA.1
      have hcoll_av : ∀ B' ∈ collectedBases M ℓ c F', IsAvoidingBase M ℓ F' B' := by
        rintro B' (hswap | hprof)
        · exact swapCandidates_subset_avoiding hswap
        · exact profileCandidates_subset_avoiding hF' hA.1 hK_fin hprof
      have hmin_mem : ∀ {B}, IsMinCostAvoidingBase M ℓ c F' B →
          B ∈ collectedBases M ℓ c F' := fun {B} hB ↦ by
        by_cases hswap : B ∈ swapCandidates M ℓ F' A
        · exact Or.inl hswap
        · refine Or.inr ?_
          rw [collectedBases_def] at *
          change B ∈ profileCandidates M ℓ c F' A (recursiveKernel M ℓ c F')
          rw [hK_eq]
          exact fpt_complete_optKernel hdist hF' hA hB hA_mem hswap
      have hunf : weightedSolveCore M ℓ c F' =
          selectMinCostCandidate c (collectedBases M ℓ c F')
            (collectedBases_finite M ℓ c F') := by
        rw [weightedSolveCore_of_mem M ℓ c hF' hA_mem]
        rfl
      constructor
      · intro B_out hres
        rw [hunf] at hres
        obtain ⟨hBout_mem, hBout_le⟩ :=
          selectMinCostCandidate_some (collectedBases_finite M ℓ c F') hres
        have hBout_av : IsAvoidingBase M ℓ F' B_out := hcoll_av B_out hBout_mem
        obtain ⟨B, hB⟩ := exists_isMinCostAvoidingBase M ℓ c F' ⟨B_out, hBout_av⟩
        have hle_B : setSum c B_out ≤ setSum c B := hBout_le B (hmin_mem hB)
        exact ⟨hBout_av, fun D hD ↦ hle_B.trans (hB.2 D hD)⟩
      · rw [hunf, selectMinCostCandidate_none_iff (collectedBases_finite M ℓ c F')]
        constructor
        · rintro hnot_ne ⟨B₀, hB₀⟩
          obtain ⟨B, hB⟩ := exists_isMinCostAvoidingBase M ℓ c F' ⟨B₀, hB₀⟩
          exact hnot_ne ⟨B, hmin_mem hB⟩
        · rintro hnot_ex ⟨B', hB'⟩
          exact hnot_ex ⟨B', hcoll_av B' hB'⟩
    · have hres_A : weightedSolveCore M ℓ c F' = some A :=
        weightedSolveCore_of_notMem M ℓ c hA_mem
      have hA_min_av : IsMinCostAvoidingBase M ℓ c F' A :=
        ⟨⟨hA.1, hA_mem⟩, fun B' hB' ↦ hA.2 B' hB'.1⟩
      rw [hres_A]
      exact ⟨fun B hB ↦ Option.some.inj hB ▸ hA_min_av,
        ⟨fun h ↦ (by cases h), fun hnot ↦ (hnot ⟨A, hA_min_av.1⟩).elim⟩⟩

/-- Under distinct base costs and a finite forbidden set `F`, the algorithm's recursive kernel
`recursiveKernel M ℓ c F` coincides with `optSubproblemKernel M ℓ c (minCostBaseChoice M c) F`. -/
theorem recursiveKernel_eq_optSubproblemKernel {α G : Type*} [AddCommGroup G]
    {M : Matroid α} [M.Finite] {ℓ : α → G} {c : α → ℝ}
    (hdist : HasDistinctBaseCosts M c) {F : Set G} (hF : F.Finite) :
    recursiveKernel M ℓ c F = optSubproblemKernel M ℓ c (minCostBaseChoice M c) F := by
  ext e
  simp only [mem_recursiveKernel_iff, mem_optSubproblemKernel_iff]
  refine exists_congr fun f ↦ and_congr_right fun hf ↦ ?_
  obtain ⟨hsome, hnone⟩ := weightedSolveCore_correct (ℓ := ℓ) hdist hF.sdiff (F := F \ {f})
  constructor
  · rintro ⟨B_f, hres, he⟩
    exact ⟨B_f, hsome B_f hres, he⟩
  · rintro ⟨B_f, hBf, he⟩
    cases hres : weightedSolveCore M ℓ c (F \ {f}) with
    | none => exact False.elim ((hnone.mp hres) ⟨B_f, hBf.1⟩)
    | some B_f' =>
      have hBf' := hsome B_f' hres
      have heq : B_f' = B_f :=
        hdist hBf'.1.1 hBf.1.1 (le_antisymm (hBf'.2 B_f hBf.1) (hBf.2 B_f' hBf'.1))
      exact ⟨B_f, congrArg some heq, he⟩

/-- Under distinct base costs and a finite forbidden set `F`, `recursiveKernel M ℓ c F` has
cardinality at most `2 * F.ncard * (F.ncard - 1)`. -/
theorem ncard_recursiveKernel_le {α G : Type*} [AddCommGroup G] {M : Matroid α} [M.Finite]
    {ℓ : α → G} {c : α → ℝ} (hdist : HasDistinctBaseCosts M c) {F : Set G} (hF : F.Finite) :
    (recursiveKernel M ℓ c F).ncard ≤ 2 * F.ncard * (F.ncard - 1) := by
  rw [recursiveKernel_eq_optSubproblemKernel hdist hF]
  exact ncard_optSubproblemKernel_le hdist (isMinCostBase_minCostBaseChoice M c) hF

/-- Under distinct base costs and a finite nonempty forbidden set `F`, the `2 * F.ncard`-step
derivation `Λ_a` generated from `recursiveKernel M ℓ c F` and any `a : α` has size bounded by
`2 * F.ncard ^ 2 * Nat.choose (2 * F.ncard + 2 * F.ncard) (2 * F.ncard)` and by
`2 * F.ncard ^ 2 * 2 ^ (4 * F.ncard)`. -/
theorem ncard_derivationSteps_recursiveKernel_le {α G : Type*} [AddCommGroup G]
    {M : Matroid α} [M.Finite] {ℓ : α → G} {c : α → ℝ}
    (hdist : HasDistinctBaseCosts M c) {F : Set G} (hF : F.Finite) (hFne : F.Nonempty) (a : α) :
    let A := minCostBaseChoice M c
    let H_a := labelImage ℓ (recursiveKernel M ℓ c F) ∪ {ℓ a}
    (derivationSteps F (setSum ℓ A) (2 * F.ncard) H_a).ncard ≤
        2 * F.ncard ^ 2 * Nat.choose (2 * F.ncard + 2 * F.ncard) (2 * F.ncard) ∧
      (derivationSteps F (setSum ℓ A) (2 * F.ncard) H_a).ncard ≤
        2 * F.ncard ^ 2 * 2 ^ (4 * F.ncard) := by
  dsimp only
  rw [recursiveKernel_eq_optSubproblemKernel hdist hF]
  have hA := isMinCostBase_minCostBaseChoice M c
  have hHa_fin :
      (labelImage ℓ (optSubproblemKernel M ℓ c (minCostBaseChoice M c) F) ∪ {ℓ a}).Finite :=
    (labelImage_finite ℓ (optSubproblemKernel_finite hA.1)).union (finite_singleton (ℓ a))
  have hHa_le :=
    ncard_labelImage_optSubproblemKernel_union_singleton_le (ℓ := ℓ) hdist hA hF hFne a
  exact ncard_derivationSteps_two_mul_le hHa_fin hF hHa_le

/-- **Separated component theorem on `weightedSolveCore`**: under distinct base costs and a
finite forbidden set `F`, if `Z` is a light component of `G^∘` that neither intersects
`recursiveKernel M ℓ c F` nor is light-incident to `recursiveKernel M ℓ c F`, then for some
`f ∈ F`, the recursive call `weightedSolveCore M ℓ c (F \ {f})` returns `some B_f` satisfying
`symmDiff B_f Z = B`. -/
theorem fpt_separated {α G : Type*} [AddCommGroup G] {M : Matroid α} [M.Finite]
    {ℓ : α → G} {c : α → ℝ} (hdist : HasDistinctBaseCosts M c)
    {F : Set G} (hF : F.Finite) {B Z : Set α}
    (hB : IsMinCostAvoidingBase M ℓ c F B)
    (hZ : IsLightComponent M c (minCostBaseChoice M c) B Z)
    (hdj : Disjoint Z (recursiveKernel M ℓ c F))
    (hinc : ¬ IsLightIncident M c (setSum c B - setSum c (minCostBaseChoice M c))
      (minCostBaseChoice M c) Z (recursiveKernel M ℓ c F)) :
    ∃ f ∈ F, ∃ B_f : Set α,
      weightedSolveCore M ℓ c (F \ {f}) = some B_f ∧
        IsMinCostAvoidingBase M ℓ c (F \ {f}) B_f ∧ symmDiff B_f Z = B := by
  rw [recursiveKernel_eq_optSubproblemKernel hdist hF] at hdj hinc
  obtain ⟨f, hf, B_f, hBf, hsymm⟩ :=
    fpt_separated_optKernel hdist (isMinCostBase_minCostBaseChoice M c) hB hZ hdj hinc
  obtain ⟨hsome, hnone⟩ := weightedSolveCore_correct (ℓ := ℓ) hdist hF.sdiff (F := F \ {f})
  cases hres : weightedSolveCore M ℓ c (F \ {f}) with
  | none => exact False.elim ((hnone.mp hres) ⟨B_f, hBf.1⟩)
  | some B_f' =>
    have hBf' := hsome B_f' hres
    have heq : B_f' = B_f :=
      hdist hBf'.1.1 hBf.1.1 (le_antisymm (hBf'.2 B_f hBf.1) (hBf.2 B_f' hBf'.1))
    exact ⟨f, hf, B_f, heq ▸ hres, hBf, hsymm⟩

/-- **Profile completeness theorem on `weightedSolveCore`**: under distinct base costs and a
finite forbidden set `F`, if `setSum ℓ (minCostBaseChoice M c) ∈ F` and the minimum-cost
`F`-avoiding base `B` is not in `swapCandidates M ℓ F (minCostBaseChoice M c)`, then `B` is
collected in `profileCandidates M ℓ c F (minCostBaseChoice M c) (recursiveKernel M ℓ c F)`. -/
theorem fpt_complete {α G : Type*} [AddCommGroup G] {M : Matroid α} [M.Finite]
    {ℓ : α → G} {c : α → ℝ} (hdist : HasDistinctBaseCosts M c)
    {F : Set G} (hF : F.Finite) {B : Set α}
    (hB : IsMinCostAvoidingBase M ℓ c F B)
    (hA_in_F : setSum ℓ (minCostBaseChoice M c) ∈ F)
    (hno_swap : B ∉ swapCandidates M ℓ F (minCostBaseChoice M c)) :
    B ∈ profileCandidates M ℓ c F (minCostBaseChoice M c) (recursiveKernel M ℓ c F) := by
  rw [recursiveKernel_eq_optSubproblemKernel hdist hF]
  exact fpt_complete_optKernel hdist hF (isMinCostBase_minCostBaseChoice M c) hB hA_in_F hno_swap

/-- Under distinct base costs and a finite forbidden set `F`, whenever
`setSum ℓ (minCostBaseChoice M c) ∈ F`, the minimum-cost `F`-avoiding base `B` belongs to
`collectedBases M ℓ c F`. -/
theorem mem_collectedBases_of_isMinCostAvoidingBase {α G : Type*} [AddCommGroup G]
    {M : Matroid α} [M.Finite] {ℓ : α → G} {c : α → ℝ}
    (hdist : HasDistinctBaseCosts M c) {F : Set G} (hF : F.Finite) {B : Set α}
    (hB : IsMinCostAvoidingBase M ℓ c F B)
    (hA_in_F : setSum ℓ (minCostBaseChoice M c) ∈ F) :
    B ∈ collectedBases M ℓ c F := by
  by_cases hswap : B ∈ swapCandidates M ℓ F (minCostBaseChoice M c)
  · exact Or.inl hswap
  · exact Or.inr (fpt_complete hdist hF hB hA_in_F hswap)

/-- **Weighted FPT solver**: runs `weightedSolveCore` on the tie-broken cost function
`perturbedCost M c` to compute a minimum-cost `F`-avoiding base for an arbitrary real cost
function `c : α → ℝ` (or `none` if no `F`-avoiding base exists). -/
noncomputable def weightedFPT {α G : Type*} [AddCommGroup G] (M : Matroid α) [M.Finite]
    (ℓ : α → G) (c : α → ℝ) (F : Set G) : Option (Set α) :=
  weightedSolveCore M ℓ (perturbedCost M c) F

/-- Unfolded definition of `weightedFPT`. -/
theorem weightedFPT_def {α G : Type*} [AddCommGroup G] (M : Matroid α) [M.Finite]
    (ℓ : α → G) (c : α → ℝ) (F : Set G) :
    weightedFPT M ℓ c F = weightedSolveCore M ℓ (perturbedCost M c) F :=
  rfl

/-- **Weighted FPT correctness**: for any finite matroid `M`, abelian group `G`, labeling
`ℓ : α → G`, real cost function `c : α → ℝ`, and finite forbidden set `F ⊆ G`, `weightedFPT`
returns `some B` only when `B` is a minimum-cost `F`-avoiding base under `c`, and returns `none`
if and only if no `F`-avoiding base exists. -/
theorem weightedFPT_correct {α G : Type*} [AddCommGroup G] (M : Matroid α) [M.Finite]
    (ℓ : α → G) (c : α → ℝ) {F : Set G} (hF : F.Finite) :
    (∀ B, weightedFPT M ℓ c F = some B → IsMinCostAvoidingBase M ℓ c F B) ∧
      (weightedFPT M ℓ c F = none ↔ ¬ ∃ B, IsAvoidingBase M ℓ F B) := by
  have hdist : HasDistinctBaseCosts M (perturbedCost M c) :=
    hasDistinctBaseCosts_perturbedCost M c
  obtain ⟨hsome, hnone⟩ := weightedSolveCore_correct (ℓ := ℓ) hdist hF
  exact ⟨fun B hB ↦ (hsome B hB).of_perturbedCost, hnone⟩

/-- Whenever at least one `F`-avoiding base of `M` exists and `F` is finite, `weightedFPT M ℓ c F`
returns `some B` for a minimum-cost `F`-avoiding base `B` under `c`. -/
theorem weightedFPT_exists_some {α G : Type*} [AddCommGroup G] (M : Matroid α) [M.Finite]
    (ℓ : α → G) (c : α → ℝ) {F : Set G} (hF : F.Finite)
    (hex : ∃ B, IsAvoidingBase M ℓ F B) :
    ∃ B, weightedFPT M ℓ c F = some B ∧ IsMinCostAvoidingBase M ℓ c F B := by
  obtain ⟨hsome, hnone⟩ := weightedFPT_correct M ℓ c hF
  cases hres : weightedFPT M ℓ c F with
  | none => exact (hnone.mp hres hex).elim
  | some B => exact ⟨B, rfl, hsome B hres⟩

/-! ### 5. Concrete Non-Vacuity and Exact-Distance Witness on `sharpnessMatroid` -/

/-- Zero-one real cost `(i, false) ↦ 0`, `(i, true) ↦ 1` on `Fin r × Bool`, given by casting
`sharpnessLabel r` to `ℝ`, making `sharpnessBaseFalse r` the unique zero-cost base of
`sharpnessMatroid r` while leaving equal costs among bases at equal exchange distance. -/
def sharpnessUnitCost (r : ℕ) (p : Fin r × Bool) : ℝ :=
  (sharpnessLabel r p : ℝ)

/-- Pointwise evaluation of `sharpnessUnitCost r`. -/
@[simp]
theorem sharpnessUnitCost_apply (r : ℕ) (p : Fin r × Bool) :
    sharpnessUnitCost r p = (sharpnessLabel r p : ℝ) :=
  rfl

private lemma setSum_sharpnessUnitCost_eq_baseDist (r : ℕ) {B : Set (Fin r × Bool)}
    (hB : (sharpnessMatroid r).IsBase B) :
    setSum (sharpnessUnitCost r) B = (baseDist (sharpnessBaseFalse r) B : ℝ) := by
  classical
  have hB_fin : B.Finite := hB.finite
  have hcast_sum : ∀ s : Finset (Fin r × Bool),
      ∑ e ∈ s, ((sharpnessLabel r e : ℤ) : ℝ) = ((∑ e ∈ s, sharpnessLabel r e : ℤ) : ℝ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s has ih => simp [Finset.sum_insert has, Int.cast_add, ih]
  rw [setSum_eq_sum_toFinset _ hB_fin]
  simp only [sharpnessUnitCost_apply]
  rw [hcast_sum, ← setSum_eq_sum_toFinset _ hB_fin, setSum_sharpnessLabel_eq_baseDist r hB,
    Int.cast_natCast]

/-- Concrete non-vacuity and exact-sharpness check for `weightedFPT` on `sharpnessMatroid r`:
for every `k ≤ r`, under `sharpnessUnitCost r`, `weightedFPT` returns `some B` such that `B` is a
minimum-cost `sharpnessForbidden k`-avoiding base and attains exact exchange distance
`baseDist (sharpnessBaseFalse r) B = k`. -/
theorem weightedFPT_sharpnessMatroid {r k : ℕ} (hkr : k ≤ r) :
    ∃ B,
      weightedFPT (sharpnessMatroid r) (sharpnessLabel r) (sharpnessUnitCost r)
        (sharpnessForbidden k) = some B ∧
      IsMinCostAvoidingBase (sharpnessMatroid r) (sharpnessLabel r) (sharpnessUnitCost r)
        (sharpnessForbidden k) B ∧
      baseDist (sharpnessBaseFalse r) B = k := by
  obtain ⟨_, hF_fin, _, hB_th, _, _⟩ := proximity_sharpness_witness hkr
  obtain ⟨B, hres, hB⟩ :=
    weightedFPT_exists_some (sharpnessMatroid r) (sharpnessLabel r) (sharpnessUnitCost r)
      hF_fin ⟨sharpnessBaseThreshold r k, hB_th.1⟩
  have hlb : k ≤ baseDist (sharpnessBaseFalse r) B :=
    le_baseDist_of_isAvoidingBase_sharpnessMatroid hB.1
  have hle_cost : setSum (sharpnessUnitCost r) B ≤
      setSum (sharpnessUnitCost r) (sharpnessBaseThreshold r k) :=
    hB.2 (sharpnessBaseThreshold r k) hB_th.1
  rw [setSum_sharpnessUnitCost_eq_baseDist r hB.1.1,
    setSum_sharpnessUnitCost_eq_baseDist r hB_th.1.1,
    baseDist_sharpnessBaseThreshold_eq hkr] at hle_cost
  have hub : baseDist (sharpnessBaseFalse r) B ≤ k := Nat.cast_le.mp hle_cost
  exact ⟨B, hres, hB, le_antisymm hub hlb⟩

/-- Under identically zero cost `fun _ ↦ 0` and `k ≤ r`, `weightedFPT` on `sharpnessMatroid r`
returns `some B` with `IsMinCostAvoidingBase` and `k ≤ baseDist (sharpnessBaseFalse r) B`. -/
theorem weightedFPT_sharpnessMatroid_zero {r k : ℕ} (hkr : k ≤ r) :
    ∃ B,
      weightedFPT (sharpnessMatroid r) (sharpnessLabel r) (fun _ ↦ 0)
        (sharpnessForbidden k) = some B ∧
      IsMinCostAvoidingBase (sharpnessMatroid r) (sharpnessLabel r) (fun _ ↦ 0)
        (sharpnessForbidden k) B ∧
      k ≤ baseDist (sharpnessBaseFalse r) B := by
  obtain ⟨_, hF_fin, _, hB_th, _, _⟩ := proximity_sharpness_witness hkr
  obtain ⟨B, hres, hB⟩ :=
    weightedFPT_exists_some (sharpnessMatroid r) (sharpnessLabel r) (fun _ ↦ 0)
      hF_fin ⟨sharpnessBaseThreshold r k, hB_th.1⟩
  exact ⟨B, hres, hB, le_baseDist_of_isAvoidingBase_sharpnessMatroid hB.1⟩

end Papers.arxiv_2610_32798
