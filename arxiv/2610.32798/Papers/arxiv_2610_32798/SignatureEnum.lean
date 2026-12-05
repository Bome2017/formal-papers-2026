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

public import Papers.arxiv_2610_32798.Proximity
import PaperLib.Combinatorics.Matroid.BasisExchange
import PaperLib.Combinatorics.Matroid.Intersection
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Sym.Card

/-!
# Signatures, Local-Search Ball Bound, and Unweighted FPT Algorithm

This module formalizes the local-search XP ball bound, Section 4.1
(`Signature enumeration`), and Section 4.2 (`Unweighted algorithm`) of Siyue Liu, Taihei Oki,
and Chao Xu, *Proximity Theorem and FPT Algorithm for
Minimum Group-labeled Matroid Bases* (`arXiv:2610.32798v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_32798.localSearchBall`,
  `Papers.arxiv_2610_32798.isMinCostAvoidingBase_mem_localSearchBall`,
  `Papers.arxiv_2610_32798.ncard_localSearchBall_le`: the distance-`d` base ball around `A`,
  containment of a min-cost `F`-avoiding base for `d = F.ncard`, and the XP ball bound
  `|(localSearchBall M A d)| ≤ (d + 1) * M.E.ncard ^ (2 * d)`.
- `Papers.arxiv_2610_32798.sig`, `Papers.arxiv_2610_32798.sigDiff`,
  `Papers.arxiv_2610_32798.sigDiff_le_two_mul_baseDist`,
  `Papers.arxiv_2610_32798.IsValidCloseSignature`,
  `Papers.arxiv_2610_32798.signaturePartitionMatroid`,
  `Papers.arxiv_2610_32798.signatureSearchRange`,
  `Papers.arxiv_2610_32798.signaturePartitionMatroid_commonBase_iff`,
  `Papers.arxiv_2610_32798.mem_signatureSearchRange_iff_exists_commonBase`,
  `Papers.arxiv_2610_32798.signatureEnumSolve`,
  `Papers.arxiv_2610_32798.ncard_validCloseSignatures_on_le`: exact signature-enumeration
  characterization via partition matroids, executable/constructive solver, and exact binomial
  bound `Nat.choose (Λ.card + d) d ^ 2`.
- `Papers.arxiv_2610_32798.diffLabels`, `Papers.arxiv_2610_32798.shiftedLabel`,
  `Papers.arxiv_2610_32798.shiftedForbidden`,
  `Papers.arxiv_2610_32798.exists_avoidingBase_of_diffLabels_notMem`,
  `Papers.arxiv_2610_32798.isAvoidingBase_shiftedLabel_iff`,
  `Papers.arxiv_2610_32798.unweightedFPT`,
  `Papers.arxiv_2610_32798.unweightedFPT_correct`,
  `Papers.arxiv_2610_32798.ncard_diffLabels_le`: componentwise label-difference test,
  componentwise shift to `D = {g - h | g, h ∈ F}`, and full correctness of the unweighted FPT
  algorithm with `|D| ≤ |F| ^ 2` (and `≤ |F| * (|F| - 1) + 1`).

## Source correspondence

In `main.tex` (Section 1 lines 321–334, Section 4 lines 891–1012):

- Local-search XP ball bound (lines 891–894): `localSearchBall`,
  `isMinCostAvoidingBase_mem_localSearchBall`, `ncard_localSearchBall_le`.
- Signatures and `\eqref{eq:candidate}` (lines 322–335): `sig`, `sigDiff`, `sig_sum_eq_ncard`,
  `setSum_eq_finsum_sig_smul`, `sigDiff_le_ncard_symmDiff`, `sigDiff_le_two_mul_baseDist`,
  `IsValidCloseSignature`, `validCloseSignaturesOn`.
- Section 4.1 and Lemma 15 (`\label{lem:fpt-profile}`,
  lines 904–963): `signaturePartitionMatroid`, `signatureSearchRange`,
  `signaturePartitionMatroid_commonBase_iff`, `mem_signatureSearchRange_iff_exists_commonBase`,
  `signatureEnumSolve`, `signatureEnumSolve_some`, `signatureEnumSolve_none_iff`,
  `ncard_validCloseSignatures_on_le`.
- Section 4.2 and Theorem 16 (`\label{thm:fpt}`, lines 972–1012):
  `diffLabels`, `ncard_diffLabels_le`, `shiftedLabel`, `shiftedForbidden`,
  `exists_isBase_exchange_of_circuitRel`, `exists_avoidingBase_of_diffLabels_notMem`,
  `isAvoidingBase_shiftedLabel_iff`, `unweightedFPT`, `unweightedFPT_correct`,
  `unweightedFPT_exists_some`.

## Formalization Notes

None in Section 4.1 or Section 4.2.
-/

@[expose] public section

open Set Function Matroid
open scoped BigOperators

namespace Papers.arxiv_2610_32798

/-! ### 1. Local-Search Ball Bound (XP Baseline) -/

/-- The distance-`d` local-search ball of bases of `M` around `A`. -/
def localSearchBall {α : Type*} (M : Matroid α) (A : Set α) (d : ℕ) : Set (Set α) :=
  {B : Set α | M.IsBase B ∧ baseDist A B ≤ d}

/-- Unfolded definition of `localSearchBall`. -/
theorem localSearchBall_def {α : Type*} (M : Matroid α) (A : Set α) (d : ℕ) :
    localSearchBall M A d = {B : Set α | M.IsBase B ∧ baseDist A B ≤ d} := rfl

/-- Membership characterization for `localSearchBall M A d`. -/
@[simp, grind =]
theorem mem_localSearchBall_iff {α : Type*} {M : Matroid α} {A B : Set α} {d : ℕ} :
    B ∈ localSearchBall M A d ↔ M.IsBase B ∧ baseDist A B ≤ d := Iff.rfl

/-- By the Proximity Theorem, whenever an `F`-avoiding base exists and `A` is a minimum-cost
base, the distance-`|F|` local-search ball around `A` contains a minimum-cost `F`-avoiding base. -/
theorem isMinCostAvoidingBase_mem_localSearchBall {α G : Type*} [AddCommGroup G]
    (M : Matroid α) [M.Finite] {F : Set G} (hF : F.Finite) (ℓ : α → G) (c : α → ℝ)
    {A : Set α} (hA : IsMinCostBase M c A) (hex : ∃ B₀, IsAvoidingBase M ℓ F B₀) :
    ∃ B ∈ localSearchBall M A F.ncard, IsMinCostAvoidingBase M ℓ c F B := by
  obtain ⟨B, hB, hdist⟩ := proximity M hF ℓ c hA hex
  exact ⟨B, ⟨hB.1.1, hdist⟩, hB⟩

/-- Every base `B` at distance `k` from a base `A` is uniquely determined by `(A \ B, B \ A)`. -/
private lemma base_injOn_sdiff_pairs {α : Type*} {M : Matroid α} {A : Set α} :
    InjOn (fun B : Set α ↦ (A \ B, B \ A)) {B : Set α | M.IsBase B} := by
  intro B₁ _ B₂ _ heq
  have h₁ : A \ B₁ = A \ B₂ := (Prod.ext_iff.mp heq).1
  have h₂ : B₁ \ A = B₂ \ A := (Prod.ext_iff.mp heq).2
  ext x
  by_cases hxA : x ∈ A
  · have hx₁ : x ∈ A \ B₁ ↔ x ∈ A \ B₂ := h₁ ▸ Iff.rfl
    simp only [mem_sdiff, hxA, true_and] at hx₁; tauto
  · have hx₂ : x ∈ B₁ \ A ↔ x ∈ B₂ \ A := h₂ ▸ Iff.rfl
    simp only [mem_sdiff, hxA, not_false_eq_true, and_true] at hx₂; exact hx₂

/-- Cardinality bound for the local-search ball:
`|(localSearchBall M A d)| ≤ (d + 1) * M.E.ncard ^ (2 * d)` (refining the finer binomial bound
`∑ k ∈ Finset.range (d + 1), Nat.choose A.ncard k * Nat.choose (M.E \ A).ncard k`). -/
theorem ncard_localSearchBall_le_sum {α : Type*} (M : Matroid α) [M.Finite] {A : Set α}
    (hA : M.IsBase A) (d : ℕ) :
    (localSearchBall M A d).ncard ≤
      ∑ k ∈ Finset.range (d + 1), Nat.choose A.ncard k * Nat.choose (M.E \ A).ncard k := by
  classical
  have hE_fin : M.E.Finite := M.ground_finite
  have hA_fin : A.Finite := M.set_finite A hA.subset_ground
  have hEA_fin : (M.E \ A).Finite := hE_fin.sdiff
  let sA : Finset α := hA_fin.toFinset
  let sEA : Finset α := hEA_fin.toFinset
  let pairs : Finset (Finset α × Finset α) :=
    (Finset.range (d + 1)).biUnion fun k ↦ sA.powersetCard k ×ˢ sEA.powersetCard k
  have hcard_pairs : pairs.card ≤
      ∑ k ∈ Finset.range (d + 1), Nat.choose A.ncard k * Nat.choose (M.E \ A).ncard k := by
    refine (Finset.card_biUnion_le).trans ?_
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
      ncard_eq_toFinset_card _ hA_fin, ncard_eq_toFinset_card _ hEA_fin]
  let g : Set α → Set α × Set α := fun B ↦ (A \ B, B \ A)
  have himg_sub : g '' localSearchBall M A d ⊆
      (fun p : Finset α × Finset α ↦ ((p.1 : Set α), (p.2 : Set α))) '' (pairs : Set _) := by
    rintro _ ⟨B, ⟨hB, hdist⟩, rfl⟩
    have hB_fin : B.Finite := M.set_finite B hB.subset_ground
    have hAB_fin : (A \ B).Finite := hA_fin.sdiff
    have hBA_fin : (B \ A).Finite := hB_fin.sdiff
    refine ⟨(hAB_fin.toFinset, hBA_fin.toFinset), ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_biUnion]
      refine ⟨baseDist A B, Finset.mem_range.mpr (Nat.lt_succ_of_le hdist), ?_⟩
      rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
      refine ⟨⟨fun x hx ↦ hA_fin.mem_toFinset.mpr ((hAB_fin.mem_toFinset.mp hx).1), ?_⟩,
        ⟨fun x hx ↦ hEA_fin.mem_toFinset.mpr ?_, ?_⟩⟩
      · rw [← ncard_eq_toFinset_card _ hAB_fin, baseDist_def]
      · have hxBA := hBA_fin.mem_toFinset.mp hx
        exact ⟨hB.subset_ground hxBA.1, hxBA.2⟩
      · rw [← ncard_eq_toFinset_card _ hBA_fin, ← baseDist_def,
          baseDist_comm_of_isBase hA hB]
    · simp [g]
  have hinj : InjOn g (localSearchBall M A d) := fun B₁ hB₁ B₂ hB₂ heq ↦
    base_injOn_sdiff_pairs hB₁.1 hB₂.1 heq
  have hfin_pairs : ((fun p : Finset α × Finset α ↦
      ((p.1 : Set α), (p.2 : Set α))) '' (pairs : Set _)).Finite :=
    pairs.finite_toSet.image _
  calc (localSearchBall M A d).ncard
      = (g '' localSearchBall M A d).ncard := hinj.ncard_image.symm
    _ ≤ ((fun p : Finset α × Finset α ↦
          ((p.1 : Set α), (p.2 : Set α))) '' (pairs : Set _)).ncard :=
        ncard_le_ncard himg_sub hfin_pairs
    _ ≤ (pairs : Set (Finset α × Finset α)).ncard := ncard_image_le pairs.finite_toSet
    _ = pairs.card := ncard_coe_finset pairs
    _ ≤ ∑ k ∈ Finset.range (d + 1),
          Nat.choose A.ncard k * Nat.choose (M.E \ A).ncard k := hcard_pairs

/-- Cardinality bound for the local-search ball on a nonempty finite matroid:
`|(localSearchBall M A d)| ≤ (d + 1) * M.E.ncard ^ (2 * d)`. -/
theorem ncard_localSearchBall_le {α : Type*} (M : Matroid α) [M.Finite] [M.Nonempty]
    {A : Set α} (hA : M.IsBase A) (d : ℕ) :
    (localSearchBall M A d).ncard ≤ (d + 1) * M.E.ncard ^ (2 * d) := by
  have hE_fin : M.E.Finite := M.ground_finite
  have hE_pos : 0 < M.E.ncard := M.ground_nonempty.ncard_pos hE_fin
  have hchoose_pow : ∀ a j : ℕ, Nat.choose a j ≤ a ^ j := fun a j ↦
    (Nat.choose_eq_descFactorial_div_factorial a j ▸ Nat.div_le_self _ _).trans
      (Nat.descFactorial_le_pow a j)
  have hpow_le : ∀ {x y j : ℕ}, x ≤ y → j ≤ d → 0 < y → Nat.choose x j ≤ y ^ d :=
    fun hxy hjd hy ↦
      (hchoose_pow _ _).trans ((Nat.pow_le_pow_left hxy _).trans (Nat.pow_le_pow_right hy hjd))
  have hsum_le : (∑ k ∈ Finset.range (d + 1),
      Nat.choose A.ncard k * Nat.choose (M.E \ A).ncard k) ≤
      (d + 1) * M.E.ncard ^ (2 * d) := by
    calc (∑ k ∈ Finset.range (d + 1),
          Nat.choose A.ncard k * Nat.choose (M.E \ A).ncard k)
        ≤ ∑ _ ∈ Finset.range (d + 1), M.E.ncard ^ (2 * d) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_le : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have h1 := hpow_le (ncard_le_ncard hA.subset_ground hE_fin) hk_le hE_pos
          have h2 := hpow_le (ncard_le_ncard (sdiff_subset : M.E \ A ⊆ M.E) hE_fin) hk_le hE_pos
          exact (Nat.mul_le_mul h1 h2).trans_eq (by rw [← pow_add, two_mul])
      _ = (d + 1) * M.E.ncard ^ (2 * d) := by simp
  exact (ncard_localSearchBall_le_sum M hA d).trans hsum_le

/-! ### 2. Signatures and Signature Enumeration -/

/-- Signature `σ(B) : G → ℕ` of a subset `B ⊆ M.E` under labeling `ℓ : α → G`, where
`sig M ℓ B h = |{e ∈ B | ℓ e = h}|`. -/
noncomputable def sig {α G : Type*} (M : Matroid α) (ℓ : α → G) (B : Set α) (h : G) : ℕ :=
  ({e ∈ B | e ∈ M.E ∧ ℓ e = h}).ncard

/-- Unfolded definition of `sig`. -/
theorem sig_def {α G : Type*} (M : Matroid α) (ℓ : α → G) (B : Set α) (h : G) :
    sig M ℓ B h = ({e ∈ B | e ∈ M.E ∧ ℓ e = h}).ncard := rfl

/-- For any subset `B : Set α`, `sig M ℓ B h = (B ∩ colorClass M ℓ h).ncard`. -/
theorem sig_eq_ncard_inter {α G : Type*} (M : Matroid α) (ℓ : α → G) (B : Set α) (h : G) :
    sig M ℓ B h = (B ∩ colorClass M ℓ h).ncard := by
  apply congrArg Set.ncard
  ext e
  simp only [mem_ofPred_eq, mem_inter_iff, mem_colorClass_iff]

/-- For any subset `B : Set α`, `sig M ℓ B` has support included in `labelImage ℓ B`. -/
theorem sig_support_subset_labelImage {α G : Type*} {M : Matroid α} {ℓ : α → G} {B : Set α} :
    Function.support (sig M ℓ B) ⊆ labelImage ℓ B := by
  intro h hh
  rw [Function.mem_support, sig_eq_ncard_inter] at hh
  have hne : (B ∩ colorClass M ℓ h).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, ncard_empty] at hh
    exact hh rfl
  obtain ⟨e, heB, heC⟩ := hne
  exact ⟨e, heB, (mem_colorClass_iff.mp heC).2⟩

/-- On a finite matroid `M` and `B ⊆ M.E`, the signature coordinates sum to `B.ncard`:
`∑ᶠ h, sig M ℓ B h = B.ncard`. -/
theorem sig_sum_eq_ncard {α G : Type*} {M : Matroid α} [M.Finite] {ℓ : α → G} {B : Set α}
    (hBE : B ⊆ M.E) :
    (∑ᶠ h : G, sig M ℓ B h) = B.ncard := by
  classical
  have hB_fin : B.Finite := M.set_finite B hBE
  have hL_fin : (labelImage ℓ B).Finite := labelImage_finite ℓ hB_fin
  let Lf : Finset G := hL_fin.toFinset
  rw [finsum_eq_sum_of_support_subset _ fun h hh ↦
    hL_fin.mem_toFinset.mpr (sig_support_subset_labelImage hh)]
  have hpart : (⋃ h ∈ Lf, B ∩ colorClass M ℓ h) = B := by
    ext e
    simp only [mem_iUnion, mem_inter_iff, mem_colorClass_iff]
    exact ⟨fun ⟨_, _, heB, _⟩ ↦ heB,
      fun heB ↦ ⟨ℓ e, hL_fin.mem_toFinset.mpr ⟨e, heB, rfl⟩, heB, hBE heB, rfl⟩⟩
  have hsum : ∑ h ∈ Lf, (B ∩ colorClass M ℓ h).ncard =
      (⋃ h ∈ Lf, B ∩ colorClass M ℓ h).ncard := by
    induction Lf using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      have hfin_a : (B ∩ colorClass M ℓ a).Finite := hB_fin.inter_of_left _
      have hfin_s : (⋃ h ∈ s, B ∩ colorClass M ℓ h).Finite :=
        s.finite_toSet.biUnion fun _ _ ↦ hB_fin.inter_of_left _
      have hdj : Disjoint (B ∩ colorClass M ℓ a) (⋃ h ∈ s, B ∩ colorClass M ℓ h) :=
        disjoint_iUnion₂_right.mpr fun h hh ↦
          Disjoint.mono inter_subset_right inter_subset_right
            (disjoint_colorClass M ℓ fun heq ↦ has (heq ▸ hh))
      rw [Finset.sum_insert has, Finset.set_biUnion_insert, ncard_union_eq hdj hfin_a hfin_s, ih]
  calc ∑ h ∈ Lf, sig M ℓ B h
      = ∑ h ∈ Lf, (B ∩ colorClass M ℓ h).ncard :=
          Finset.sum_congr rfl fun h _ ↦ sig_eq_ncard_inter M ℓ B h
    _ = (⋃ h ∈ Lf, B ∩ colorClass M ℓ h).ncard := hsum
    _ = B.ncard := by rw [hpart]

/-- On a finite matroid `M` and `B ⊆ M.E`, the subset label sum `setSum ℓ B` is recovered from
`sig M ℓ B` as `∑ᶠ h, (sig M ℓ B h) • h`. -/
theorem setSum_eq_finsum_sig_smul {α G : Type*} [AddCommMonoid G] {M : Matroid α} [M.Finite]
    (ℓ : α → G) {B : Set α} (hBE : B ⊆ M.E) :
    setSum ℓ B = ∑ᶠ h : G, sig M ℓ B h • h := by
  classical
  have hB_fin : B.Finite := M.set_finite B hBE
  have hL_fin : (labelImage ℓ B).Finite := labelImage_finite ℓ hB_fin
  let Lf : Finset G := hL_fin.toFinset
  have hsupp : Function.support (fun h : G ↦ sig M ℓ B h • h) ⊆ (Lf : Set G) := by
    intro h hh
    have hsig : sig M ℓ B h ≠ 0 := fun h0 ↦
      Function.mem_support.mp hh (by rw [h0, zero_smul])
    exact hL_fin.mem_toFinset.mpr
      (sig_support_subset_labelImage (Function.mem_support.mpr hsig))
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have hpart : (⋃ h ∈ Lf, B ∩ colorClass M ℓ h) = B := by
    ext e
    simp only [mem_iUnion, mem_inter_iff, mem_colorClass_iff]
    exact ⟨fun ⟨_, _, heB, _⟩ ↦ heB,
      fun heB ↦ ⟨ℓ e, hL_fin.mem_toFinset.mpr ⟨e, heB, rfl⟩, heB, hBE heB, rfl⟩⟩
  have hsum_set : setSum ℓ (⋃ h ∈ Lf, B ∩ colorClass M ℓ h) =
      ∑ h ∈ Lf, setSum ℓ (B ∩ colorClass M ℓ h) := by
    induction Lf using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      have hfin_a : (B ∩ colorClass M ℓ a).Finite := hB_fin.inter_of_left _
      have hfin_s : (⋃ h ∈ s, B ∩ colorClass M ℓ h).Finite :=
        s.finite_toSet.biUnion fun _ _ ↦ hB_fin.inter_of_left _
      have hdj : Disjoint (B ∩ colorClass M ℓ a) (⋃ h ∈ s, B ∩ colorClass M ℓ h) :=
        disjoint_iUnion₂_right.mpr fun h hh ↦
          Disjoint.mono inter_subset_right inter_subset_right
            (disjoint_colorClass M ℓ fun heq ↦ has (heq ▸ hh))
      rw [Finset.set_biUnion_insert, setSum_union_disjoint ℓ hfin_a hfin_s hdj,
        Finset.sum_insert has, ih]
  conv_lhs => rw [← hpart, hsum_set]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [sig_eq_ncard_inter M ℓ B h, setSum_eq_sum_toFinset _ (hB_fin.inter_of_left _)]
  have hconst : ∀ e ∈ (hB_fin.inter_of_left (colorClass M ℓ h)).toFinset, ℓ e = h := fun e he ↦
    (mem_colorClass_iff.mp ((hB_fin.inter_of_left _).mem_toFinset.mp he).2).2
  rw [Finset.sum_congr rfl hconst, Finset.sum_const,
    ncard_eq_toFinset_card _ (hB_fin.inter_of_left _)]

/-- The `ℓ₁`-distance `‖b - b'‖₁ = ∑ᶠ h, ((b h - b' h) + (b' h - b h))` between two
finitely-supported `ℕ`-valued signatures. -/
noncomputable def sigDiff {G : Type*} (b₁ b₂ : G → ℕ) : ℕ :=
  ∑ᶠ h : G, ((b₁ h - b₂ h) + (b₂ h - b₁ h))

/-- Unfolded definition of `sigDiff`. -/
theorem sigDiff_def {G : Type*} (b₁ b₂ : G → ℕ) :
    sigDiff b₁ b₂ = ∑ᶠ h : G, ((b₁ h - b₂ h) + (b₂ h - b₁ h)) := rfl

/-- `sigDiff` is symmetric. -/
theorem sigDiff_comm {G : Type*} (b₁ b₂ : G → ℕ) : sigDiff b₁ b₂ = sigDiff b₂ b₁ := by
  simp only [sigDiff, add_comm]

/-- On `A, B ⊆ M.E` in a finite matroid `M`,
`sigDiff (sig M ℓ A) (sig M ℓ B) ≤ (symmDiff A B).ncard`. -/
theorem sigDiff_le_ncard_symmDiff {α G : Type*} {M : Matroid α} [M.Finite] (ℓ : α → G)
    {A B : Set α} (hAE : A ⊆ M.E) (hBE : B ⊆ M.E) :
    sigDiff (sig M ℓ A) (sig M ℓ B) ≤ (symmDiff A B).ncard := by
  classical
  have hA_fin : A.Finite := M.set_finite A hAE
  have hB_fin : B.Finite := M.set_finite B hBE
  have hL_fin : (labelImage ℓ (A ∪ B)).Finite := labelImage_finite ℓ (hA_fin.union hB_fin)
  let Lf : Finset G := hL_fin.toFinset
  have hsupp : Function.support (fun h ↦ (sig M ℓ A h - sig M ℓ B h) +
      (sig M ℓ B h - sig M ℓ A h)) ⊆ (Lf : Set G) := by
    intro h hh
    by_contra hnot
    have hnotA : h ∉ labelImage ℓ A := fun hA ↦ hnot (hL_fin.mem_toFinset.mpr
      (labelImage_mono ℓ subset_union_left hA))
    have hnotB : h ∉ labelImage ℓ B := fun hB ↦ hnot (hL_fin.mem_toFinset.mpr
      (labelImage_mono ℓ subset_union_right hB))
    have hA0 : sig M ℓ A h = 0 := by
      by_contra hne
      exact hnotA (sig_support_subset_labelImage (Function.mem_support.mpr hne))
    have hB0 : sig M ℓ B h = 0 := by
      by_contra hne
      exact hnotB (sig_support_subset_labelImage (Function.mem_support.mpr hne))
    exact Function.mem_support.mp hh (by simp [hA0, hB0])
  rw [sigDiff_def, finsum_eq_sum_of_support_subset _ hsupp]
  have hterm : ∀ h : G,
      (sig M ℓ A h - sig M ℓ B h) + (sig M ℓ B h - sig M ℓ A h) ≤
        (symmDiff A B ∩ colorClass M ℓ h).ncard := fun h ↦ by
    rw [sig_eq_ncard_inter M ℓ A h, sig_eq_ncard_inter M ℓ B h]
    have hfin1 : (A ∩ colorClass M ℓ h).Finite := hA_fin.inter_of_left _
    have hfin2 : (B ∩ colorClass M ℓ h).Finite := hB_fin.inter_of_left _
    have hsub1 : (A ∩ colorClass M ℓ h) \ (B ∩ colorClass M ℓ h) ⊆
        symmDiff A B ∩ colorClass M ℓ h := fun x hx ↦
      ⟨Or.inl ⟨hx.1.1, fun hxB ↦ hx.2 ⟨hxB, hx.1.2⟩⟩, hx.1.2⟩
    have hsub2 : (B ∩ colorClass M ℓ h) \ (A ∩ colorClass M ℓ h) ⊆
        symmDiff A B ∩ colorClass M ℓ h := fun x hx ↦
      ⟨Or.inr ⟨hx.1.1, fun hxA ↦ hx.2 ⟨hxA, hx.1.2⟩⟩, hx.1.2⟩
    have hfin_symm : (symmDiff A B ∩ colorClass M ℓ h).Finite :=
      (hA_fin.symmDiff hB_fin).inter_of_left _
    have h1 : (A ∩ colorClass M ℓ h).ncard - (B ∩ colorClass M ℓ h).ncard ≤
        (symmDiff A B ∩ colorClass M ℓ h).ncard := by
      have hU : (A ∩ colorClass M ℓ h).ncard =
          ((A ∩ colorClass M ℓ h) \ (B ∩ colorClass M ℓ h)).ncard +
            ((A ∩ colorClass M ℓ h) ∩ (B ∩ colorClass M ℓ h)).ncard := by
        rw [← ncard_union_eq disjoint_sdiff_inter hfin1.sdiff (hfin1.inter_of_left _),
          sdiff_union_inter]
      have hinter : ((A ∩ colorClass M ℓ h) ∩ (B ∩ colorClass M ℓ h)).ncard ≤
          (B ∩ colorClass M ℓ h).ncard := ncard_le_ncard inter_subset_right hfin2
      exact (Nat.sub_le_of_le_add (by omega)).trans (ncard_le_ncard hsub1 hfin_symm)
    have h2 : (B ∩ colorClass M ℓ h).ncard - (A ∩ colorClass M ℓ h).ncard ≤
        (symmDiff A B ∩ colorClass M ℓ h).ncard := by
      have hU : (B ∩ colorClass M ℓ h).ncard =
          ((B ∩ colorClass M ℓ h) \ (A ∩ colorClass M ℓ h)).ncard +
            ((B ∩ colorClass M ℓ h) ∩ (A ∩ colorClass M ℓ h)).ncard := by
        rw [← ncard_union_eq disjoint_sdiff_inter hfin2.sdiff (hfin2.inter_of_left _),
          sdiff_union_inter]
      have hinter : ((B ∩ colorClass M ℓ h) ∩ (A ∩ colorClass M ℓ h)).ncard ≤
          (A ∩ colorClass M ℓ h).ncard := ncard_le_ncard inter_subset_right hfin1
      exact (Nat.sub_le_of_le_add (by omega)).trans (ncard_le_ncard hsub2 hfin_symm)
    omega
  have hsum_disj : ∑ h ∈ Lf, (symmDiff A B ∩ colorClass M ℓ h).ncard =
      (⋃ h ∈ Lf, symmDiff A B ∩ colorClass M ℓ h).ncard := by
    induction Lf using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      have hfin_a : (symmDiff A B ∩ colorClass M ℓ a).Finite :=
        (hA_fin.symmDiff hB_fin).inter_of_left _
      have hfin_s : (⋃ h ∈ s, symmDiff A B ∩ colorClass M ℓ h).Finite :=
        s.finite_toSet.biUnion fun _ _ ↦ (hA_fin.symmDiff hB_fin).inter_of_left _
      have hdj : Disjoint (symmDiff A B ∩ colorClass M ℓ a)
          (⋃ h ∈ s, symmDiff A B ∩ colorClass M ℓ h) :=
        disjoint_iUnion₂_right.mpr fun h hh ↦
          Disjoint.mono inter_subset_right inter_subset_right
            (disjoint_colorClass M ℓ fun heq ↦ has (heq ▸ hh))
      rw [Finset.sum_insert has, Finset.set_biUnion_insert, ncard_union_eq hdj hfin_a hfin_s, ih]
  refine (Finset.sum_le_sum fun h _ ↦ hterm h).trans ?_
  rw [hsum_disj]
  exact ncard_le_ncard (iUnion₂_subset fun _ _ ↦ inter_subset_left) (hA_fin.symmDiff hB_fin)

/-- For bases `A, B` of a finite matroid `M`,
`sigDiff (sig M ℓ A) (sig M ℓ B) ≤ 2 * baseDist A B`. -/
theorem sigDiff_le_two_mul_baseDist {α G : Type*} {M : Matroid α} [M.Finite] (ℓ : α → G)
    {A B : Set α} (hA : M.IsBase A) (hB : M.IsBase B) :
    sigDiff (sig M ℓ A) (sig M ℓ B) ≤ 2 * baseDist A B :=
  (sigDiff_le_ncard_symmDiff ℓ hA.subset_ground hB.subset_ground).trans_eq
    (ncard_symmDiff_eq_two_mul_baseDist hA hB)

/-- A vector `b : G → ℕ` is a `d`-close valid signature for `A` relative to `F` if `b` has finite
support, sums to `M.rank`, has `∑ᶠ h, b h • h ∉ F`, and satisfies `sigDiff b (sig M ℓ A) ≤ 2 * d`.
-/
def IsValidCloseSignature {α G : Type*} [AddCommMonoid G] (M : Matroid α) (ℓ : α → G)
    (F : Set G) (A : Set α) (d : ℕ) (b : G → ℕ) : Prop :=
  b.support.Finite ∧
    (∑ᶠ h : G, b h) = M.rank ∧
    (∑ᶠ h : G, b h • h) ∉ F ∧
    sigDiff b (sig M ℓ A) ≤ 2 * d

/-- Unfolded definition of `IsValidCloseSignature`. -/
theorem isValidCloseSignature_def {α G : Type*} [AddCommMonoid G] (M : Matroid α) (ℓ : α → G)
    (F : Set G) (A : Set α) (d : ℕ) (b : G → ℕ) :
    IsValidCloseSignature M ℓ F A d b ↔
      b.support.Finite ∧ (∑ᶠ h : G, b h) = M.rank ∧ (∑ᶠ h : G, b h • h) ∉ F ∧
        sigDiff b (sig M ℓ A) ≤ 2 * d := Iff.rfl

/-- Simp/grind characterization of `IsValidCloseSignature`. -/
@[simp, grind =]
theorem isValidCloseSignature_iff {α G : Type*} [AddCommMonoid G] {M : Matroid α} {ℓ : α → G}
    {F : Set G} {A : Set α} {d : ℕ} {b : G → ℕ} :
    IsValidCloseSignature M ℓ F A d b ↔
      b.support.Finite ∧ (∑ᶠ h : G, b h) = M.rank ∧ (∑ᶠ h : G, b h • h) ∉ F ∧
        sigDiff b (sig M ℓ A) ≤ 2 * d := Iff.rfl

/-- Every `F`-avoiding base `B` within distance `baseDist A B ≤ d` has a `d`-close valid signature
`sig M ℓ B`. -/
theorem IsAvoidingBase.isValidCloseSignature_sig {α G : Type*} [AddCommMonoid G]
    {M : Matroid α} [M.Finite] {ℓ : α → G} {F : Set G} {A B : Set α} {d : ℕ}
    (hA : M.IsBase A) (hB : IsAvoidingBase M ℓ F B) (hdist : baseDist A B ≤ d) :
    IsValidCloseSignature M ℓ F A d (sig M ℓ B) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (labelImage_finite ℓ (M.set_finite B hB.1.subset_ground)).subset
      sig_support_subset_labelImage
  · rw [sig_sum_eq_ncard hB.1.subset_ground, hB.1.ncard_eq_rank]
  · rw [← setSum_eq_finsum_sig_smul ℓ hB.1.subset_ground]; exact hB.2
  · rw [sigDiff_comm]
    exact (sigDiff_le_two_mul_baseDist ℓ hA hB.1).trans (Nat.mul_le_mul_left 2 hdist)

/-- The set of `d`-close valid signatures for `A` relative to `F` that agree with `sig M ℓ A`
outside `Λ`. -/
def validCloseSignaturesOn {α G : Type*} [AddCommMonoid G] (M : Matroid α) (ℓ : α → G)
    (F Λ : Set G) (A : Set α) (d : ℕ) : Set (G → ℕ) :=
  {b : G → ℕ | IsValidCloseSignature M ℓ F A d b ∧ ∀ g ∉ Λ, b g = sig M ℓ A g}

/-- Unfolded definition of `validCloseSignaturesOn`. -/
theorem validCloseSignaturesOn_def {α G : Type*} [AddCommMonoid G] (M : Matroid α) (ℓ : α → G)
    (F Λ : Set G) (A : Set α) (d : ℕ) :
    validCloseSignaturesOn M ℓ F Λ A d =
      {b : G → ℕ | IsValidCloseSignature M ℓ F A d b ∧ ∀ g ∉ Λ, b g = sig M ℓ A g} := rfl

/-- Membership characterization for `validCloseSignaturesOn`. -/
@[simp, grind =]
theorem mem_validCloseSignaturesOn_iff {α G : Type*} [AddCommMonoid G] {M : Matroid α}
    {ℓ : α → G} {F Λ : Set G} {A : Set α} {d : ℕ} {b : G → ℕ} :
    b ∈ validCloseSignaturesOn M ℓ F Λ A d ↔
      IsValidCloseSignature M ℓ F A d b ∧ ∀ g ∉ Λ, b g = sig M ℓ A g := Iff.rfl

/-- Partition block indexing type `Option Λ` for the signature partition matroid `N_b`: `some λ`
indexes the color class `E_λ`, while `none` indexes `A_{G \ Λ} = {e ∈ A | ℓ e ∉ Λ}`. -/
def sigBlock {α G : Type*} (M : Matroid α) (ℓ : α → G) (Λ : Set G) (A : Set α) :
    Option Λ → Set α
  | some g => colorClass M ℓ g.1
  | none => {e ∈ A | e ∈ M.E ∧ ℓ e ∉ Λ}

/-- The partition blocks `sigBlock M ℓ Λ A` are pairwise disjoint across `Option Λ`. -/
theorem pairwiseDisjoint_sigBlock {α G : Type*} (M : Matroid α) (ℓ : α → G) (Λ : Set G)
    (A : Set α) : Pairwise (Disjoint on sigBlock M ℓ Λ A) := by
  intro i₁ i₂ hne
  rcases i₁ with _ | g₁ <;> rcases i₂ with _ | g₂
  · exact (hne rfl).elim
  · exact disjoint_left.mpr fun _ h₁ h₂ ↦ h₁.2.2 ((mem_colorClass_iff.mp h₂).2.symm ▸ g₂.2)
  · exact disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2.2 ((mem_colorClass_iff.mp h₁).2.symm ▸ g₁.2)
  · exact disjoint_colorClass M ℓ fun heq ↦ hne (congrArg some (Subtype.ext heq))

/-- Block capacity function for `N_b`: `b g.1` on `some g` (`g : Λ`) and `|{e ∈ A | ℓ e ∉ Λ}|` on
`none`. -/
noncomputable def sigCap {α G : Type*} (M : Matroid α) (ℓ : α → G) (Λ : Set G) (A : Set α)
    (b : G → ℕ) : Option Λ → ℕ
  | some g => b g.1
  | none => {e ∈ A | e ∈ M.E ∧ ℓ e ∉ Λ}.ncard

/-- Signature partition matroid `N_b` on `M.E` with blocks `E_λ` (`λ ∈ Λ`) of capacity `b λ`,
block `A_{G \ Λ}` of capacity `|A_{G \ Λ}|`, and all remaining elements as loops. -/
noncomputable def signaturePartitionMatroid {α G : Type*} (M : Matroid α) (ℓ : α → G)
    (Λ : Set G) (A : Set α) (b : G → ℕ) : Matroid α :=
  Matroid.partitionMatroid M.E (sigBlock M ℓ Λ A) (sigCap M ℓ Λ A b)
    (pairwiseDisjoint_sigBlock M ℓ Λ A)

/-- Ground set of `signaturePartitionMatroid` is `M.E`. -/
@[simp] theorem signaturePartitionMatroid_ground {α G : Type*} (M : Matroid α) (ℓ : α → G)
    (Λ : Set G) (A : Set α) (b : G → ℕ) :
    (signaturePartitionMatroid M ℓ Λ A b).E = M.E := rfl

/-- Finite ground set of `M` induces `Finite` on `signaturePartitionMatroid`. -/
instance instFiniteSignaturePartitionMatroid {α G : Type*} (M : Matroid α) [M.Finite]
    (ℓ : α → G) (Λ : Set G) (A : Set α) (b : G → ℕ) :
    (signaturePartitionMatroid M ℓ Λ A b).Finite := ⟨M.ground_finite⟩

/-- Search range of `F`-avoiding bases `B` with `ℓ[A ∆ B] ⊆ Λ` and
`sigDiff (sig M ℓ A) (sig M ℓ B) ≤ 2 * d`. -/
def signatureSearchRange {α G : Type*} [AddCommMonoid G] (M : Matroid α) (ℓ : α → G)
    (F Λ : Set G) (A : Set α) (d : ℕ) : Set (Set α) :=
  {B : Set α | IsAvoidingBase M ℓ F B ∧ labelImage ℓ (symmDiff A B) ⊆ Λ ∧
    sigDiff (sig M ℓ A) (sig M ℓ B) ≤ 2 * d}

/-- Unfolded definition of `signatureSearchRange`. -/
theorem signatureSearchRange_def {α G : Type*} [AddCommMonoid G] (M : Matroid α) (ℓ : α → G)
    (F Λ : Set G) (A : Set α) (d : ℕ) :
    signatureSearchRange M ℓ F Λ A d =
      {B : Set α | IsAvoidingBase M ℓ F B ∧ labelImage ℓ (symmDiff A B) ⊆ Λ ∧
        sigDiff (sig M ℓ A) (sig M ℓ B) ≤ 2 * d} := rfl

/-- Membership characterization for `signatureSearchRange`. -/
@[simp, grind =]
theorem mem_signatureSearchRange_iff {α G : Type*} [AddCommMonoid G] {M : Matroid α}
    {ℓ : α → G} {F Λ : Set G} {A B : Set α} {d : ℕ} :
    B ∈ signatureSearchRange M ℓ F Λ A d ↔
      IsAvoidingBase M ℓ F B ∧ labelImage ℓ (symmDiff A B) ⊆ Λ ∧
        sigDiff (sig M ℓ A) (sig M ℓ B) ≤ 2 * d := Iff.rfl

/-- Every base `B` with `labelImage ℓ (symmDiff A B) ⊆ Λ` satisfies `sig M ℓ B g = sig M ℓ A g`
for all `g ∉ Λ`. -/
theorem sig_eq_of_labelImage_symmDiff_subset {α G : Type*} {M : Matroid α} {ℓ : α → G}
    {A B : Set α} {Λ : Set G}
    (hsub : labelImage ℓ (symmDiff A B) ⊆ Λ) {g : G} (hg : g ∉ Λ) :
    sig M ℓ B g = sig M ℓ A g := by
  have hmem : ∀ e, e ∈ {e ∈ B | e ∈ M.E ∧ ℓ e = g} ↔ e ∈ {e ∈ A | e ∈ M.E ∧ ℓ e = g} := by
    intro e; simp only [mem_ofPred_eq]
    constructor <;> rintro ⟨he, heE, rfl⟩
    · refine ⟨by_contra fun heA ↦ hg (hsub ⟨e, Or.inr ⟨he, heA⟩, rfl⟩), heE, rfl⟩
    · refine ⟨by_contra fun heB ↦ hg (hsub ⟨e, Or.inl ⟨he, heB⟩, rfl⟩), heE, rfl⟩
  simp only [sig_def, Set.ext hmem]

/-- Helper: sum of `sig M ℓ A g` over `g ∉ Λ` equals `|{e ∈ A | e ∈ M.E ∧ ℓ e ∉ Λ}|`. -/
private lemma sig_outside_sum_eq {α G : Type*} {M : Matroid α} [M.Finite] {ℓ : α → G}
    {A : Set α} (hAE : A ⊆ M.E) (Λ : Set G) :
    (∑ᶠ g : G, Λᶜ.indicator (sig M ℓ A) g) =
      ({e ∈ A | e ∈ M.E ∧ ℓ e ∉ Λ}).ncard := by
  classical
  have hA_fin : A.Finite := M.set_finite A hAE
  have hL_fin : (labelImage ℓ A).Finite := labelImage_finite ℓ hA_fin
  let Lf : Finset G := hL_fin.toFinset.filter (· ∉ Λ)
  have hsupp : Function.support (Λᶜ.indicator (sig M ℓ A)) ⊆ (Lf : Set G) := by
    intro g hg
    rw [Function.mem_support, Set.indicator_apply] at hg
    split_ifs at hg with hgΛ
    · have hg' : g ∉ Λ := hgΛ
      have hsig : g ∈ Function.support (sig M ℓ A) := hg
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨hL_fin.mem_toFinset.mpr (sig_support_subset_labelImage hsig), hg'⟩)
    · exact (hg rfl).elim
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have hpart : (⋃ g ∈ Lf, A ∩ colorClass M ℓ g) = {e ∈ A | e ∈ M.E ∧ ℓ e ∉ Λ} := by
    ext e
    simp only [mem_iUnion, mem_inter_iff, mem_colorClass_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨g, hg, heA, heE, rfl⟩
      exact ⟨heA, heE, (Finset.mem_filter.mp hg).2⟩
    · rintro ⟨heA, heE, heΛ⟩
      refine ⟨ℓ e, ?_, heA, heE, rfl⟩
      exact Finset.mem_filter.mpr ⟨hL_fin.mem_toFinset.mpr ⟨e, heA, rfl⟩, heΛ⟩
  have hsum : ∑ g ∈ Lf, (A ∩ colorClass M ℓ g).ncard =
      (⋃ g ∈ Lf, A ∩ colorClass M ℓ g).ncard := by
    induction Lf using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      have hfin_a : (A ∩ colorClass M ℓ a).Finite := hA_fin.inter_of_left _
      have hfin_s : (⋃ g ∈ s, A ∩ colorClass M ℓ g).Finite :=
        s.finite_toSet.biUnion fun _ _ ↦ hA_fin.inter_of_left _
      have hdj : Disjoint (A ∩ colorClass M ℓ a) (⋃ g ∈ s, A ∩ colorClass M ℓ g) :=
        disjoint_iUnion₂_right.mpr fun g hg ↦
          Disjoint.mono inter_subset_right inter_subset_right
            (disjoint_colorClass M ℓ fun heq ↦ has (heq ▸ hg))
      rw [Finset.sum_insert has, Finset.set_biUnion_insert, ncard_union_eq hdj hfin_a hfin_s, ih]
  rw [← hpart, ← hsum]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  have hgΛ : g ∉ Λ := (Finset.mem_filter.mp hg).2
  rw [Set.indicator_of_mem hgΛ, sig_eq_ncard_inter M ℓ A g]

private lemma ncard_le_of_encard_le_coe {α : Type*} {S : Set α} (hS : S.Finite) {n : ℕ}
    (h : S.encard ≤ n) : S.ncard ≤ n := by
  rw [hS.encard_eq_coe_toFinset_card, ← ncard_eq_toFinset_card S hS] at h
  exact_mod_cast h

private lemma coe_encard_le_of_ncard_le {α : Type*} {S : Set α} (hS : S.Finite) {n : ℕ}
    (h : S.ncard ≤ n) : S.encard ≤ n := by
  rw [hS.encard_eq_coe_toFinset_card, ← ncard_eq_toFinset_card S hS]
  exact_mod_cast h

private lemma ncard_inter_biUnion_colorClass {α G : Type*} {M : Matroid α} {ℓ : α → G}
    {S : Set α} (hS : S.Finite) {Λ : Set G} (hΛ : Λ.Finite) :
    (⋃ g : Λ, S ∩ colorClass M ℓ g.1).ncard = ∑ g ∈ hΛ.toFinset, (S ∩ colorClass M ℓ g).ncard := by
  classical
  have hU_eq : (⋃ g : Λ, S ∩ colorClass M ℓ g.1) = ⋃ g ∈ hΛ.toFinset, S ∩ colorClass M ℓ g := by
    ext e; simp only [mem_iUnion, hΛ.mem_toFinset, Subtype.exists]
  rw [hU_eq]
  induction hΛ.toFinset using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have hfin_a := hS.inter_of_left (colorClass M ℓ a)
    have hfin_s : (⋃ g ∈ s, S ∩ colorClass M ℓ g).Finite :=
      s.finite_toSet.biUnion fun _ _ ↦ hS.inter_of_left _
    have hdj : Disjoint (S ∩ colorClass M ℓ a) (⋃ g ∈ s, S ∩ colorClass M ℓ g) :=
      disjoint_iUnion₂_right.mpr fun g hg ↦
        Disjoint.mono inter_subset_right inter_subset_right
          (disjoint_colorClass M ℓ fun heq ↦ has (heq ▸ hg))
    rw [Finset.set_biUnion_insert, ncard_union_eq hdj hfin_a hfin_s, Finset.sum_insert has, ih]

/-- For a finite subset `Λ ⊆ G` and `b ∈ validCloseSignaturesOn M ℓ F Λ A d`, `B` is a common
base of `M` and `signaturePartitionMatroid M ℓ Λ A b` if and only if `M.IsBase B`,
`labelImage ℓ (symmDiff A B) ⊆ Λ`, and `sig M ℓ B = b`. -/
theorem signaturePartitionMatroid_commonBase_iff {α G : Type*} [AddCommMonoid G]
    {M : Matroid α} [M.Finite] {ℓ : α → G} {F Λ : Set G} (hΛ : Λ.Finite) {A B : Set α}
    (hA : M.IsBase A) {d : ℕ} {b : G → ℕ}
    (hb : b ∈ validCloseSignaturesOn M ℓ F Λ A d) :
    (M.IsBase B ∧ (signaturePartitionMatroid M ℓ Λ A b).IsBase B) ↔
      (M.IsBase B ∧ labelImage ℓ (symmDiff A B) ⊆ Λ ∧ sig M ℓ B = b) := by
  classical
  let N := signaturePartitionMatroid M ℓ Λ A b
  have hsum_sig : (∑ g ∈ hΛ.toFinset, b g) + sigCap M ℓ Λ A b none = M.rank := by
    have hsplit : (∑ᶠ g : G, b g) = (∑ g ∈ hΛ.toFinset, b g) +
        (∑ᶠ g : G, Λᶜ.indicator (sig M ℓ A) g) := by
      have hfin_b := hb.1.1
      let suppB : Finset G := hfin_b.toFinset
      let U : Finset G := hΛ.toFinset ∪ suppB
      have hsub1 : Function.support b ⊆ (U : Set G) := fun g hg ↦
        Finset.mem_coe.mpr (Finset.mem_union_right _ (hfin_b.mem_toFinset.mpr hg))
      have hsupp2 : Function.support (Λᶜ.indicator (sig M ℓ A)) ⊆ (U : Set G) := by
        intro g hg
        rw [Function.mem_support, Set.indicator_apply] at hg
        split_ifs at hg with hgΛ
        · have hg' : g ∉ Λ := hgΛ
          have hne0 : b g ≠ 0 := by rw [hb.2 g hg']; exact hg
          exact Finset.mem_coe.mpr (Finset.mem_union_right _ (hfin_b.mem_toFinset.mpr hne0))
        · exact (hg rfl).elim
      rw [finsum_eq_sum_of_support_subset _ hsub1, finsum_eq_sum_of_support_subset _ hsupp2]
      have hdisj : Disjoint hΛ.toFinset (U \ hΛ.toFinset) := disjoint_sdiff_self_right
      have hunion : U = hΛ.toFinset ∪ (U \ hΛ.toFinset) := by
        ext g; simp only [U, Finset.mem_union, Finset.mem_sdiff]; tauto
      rw [hunion, Finset.sum_union hdisj, Finset.sum_union hdisj]
      have hleft : ∑ g ∈ hΛ.toFinset, Λᶜ.indicator (sig M ℓ A) g = 0 :=
        Finset.sum_eq_zero fun g hg ↦ Set.indicator_of_notMem
          (not_not.mpr (hΛ.mem_toFinset.mp hg)) _
      have hright : ∑ g ∈ U \ hΛ.toFinset, b g =
          ∑ g ∈ U \ hΛ.toFinset, Λᶜ.indicator (sig M ℓ A) g :=
        Finset.sum_congr rfl fun g hg ↦ by
          have hgΛ : g ∉ Λ := fun h ↦ (Finset.mem_sdiff.mp hg).2 (hΛ.mem_toFinset.mpr h)
          rw [Set.indicator_of_mem hgΛ, hb.2 g hgΛ]
      rw [hleft, zero_add, hright]
    rw [← hb.1.2.1, hsplit, sig_outside_sum_eq hA.subset_ground Λ]
    rfl
  constructor
  · rintro ⟨hB_base, hBN⟩
    have hBE : B ⊆ M.E := hB_base.subset_ground
    have hB_fin : B.Finite := M.set_finite B hBE
    have hBN_ind : N.Indep B := hBN.indep
    rw [show N = Matroid.partitionMatroid M.E (sigBlock M ℓ Λ A) (sigCap M ℓ Λ A b)
        (pairwiseDisjoint_sigBlock M ℓ Λ A) from rfl, partitionMatroid_indep_iff] at hBN_ind
    have hsub_u : B ⊆ ⋃ i : Option Λ, sigBlock M ℓ Λ A i := hBN_ind.2.1
    have hcap_le : ∀ i : Option Λ, (B ∩ sigBlock M ℓ Λ A i).ncard ≤ sigCap M ℓ Λ A b i :=
      fun i ↦ ncard_le_of_encard_le_coe (hB_fin.inter_of_left _) (hBN_ind.2.2 i)
    have hpart_B : B = (⋃ g : Λ, B ∩ colorClass M ℓ g.1) ∪ (B ∩ sigBlock M ℓ Λ A none) := by
      ext e; constructor
      · intro heB
        rcases mem_iUnion.mp (hsub_u heB) with ⟨none | g, heg⟩
        · exact Or.inr ⟨heB, heg⟩
        · exact Or.inl (mem_iUnion.mpr ⟨g, heB, heg⟩)
      · rintro (heU | heN)
        · obtain ⟨_, heB, _⟩ := mem_iUnion.mp heU; exact heB
        · exact heN.1
    have hU_fin : (⋃ g : Λ, B ∩ colorClass M ℓ g.1).Finite :=
      have _ := hΛ.to_subtype; Set.finite_iUnion fun _ ↦ hB_fin.inter_of_left _
    have hdj_UN : Disjoint (⋃ g : Λ, B ∩ colorClass M ℓ g.1) (B ∩ sigBlock M ℓ Λ A none) := by
      rw [disjoint_iUnion_left]; intro g
      exact Disjoint.mono inter_subset_right inter_subset_right
        ((pairwiseDisjoint_sigBlock M ℓ Λ A) (by simp : (some g : Option Λ) ≠ none))
    have hcard_eq : (∑ g ∈ hΛ.toFinset, (B ∩ colorClass M ℓ g).ncard) +
        (B ∩ sigBlock M ℓ Λ A none).ncard = B.ncard := by
      rw [← ncard_inter_biUnion_colorClass hB_fin hΛ,
        ← ncard_union_eq hdj_UN hU_fin (hB_fin.inter_of_left _), ← hpart_B]
    have heq_sum : (∑ g ∈ hΛ.toFinset, (B ∩ colorClass M ℓ g).ncard) +
        (B ∩ sigBlock M ℓ Λ A none).ncard =
        (∑ g ∈ hΛ.toFinset, b g) + sigCap M ℓ Λ A b none := by
      rw [hcard_eq, hB_base.ncard_eq_rank, hsum_sig]
    have hsat_none : (B ∩ sigBlock M ℓ Λ A none).ncard = sigCap M ℓ Λ A b none := by
      have hle_sum : ∑ g ∈ hΛ.toFinset, (B ∩ colorClass M ℓ g).ncard ≤
          ∑ g ∈ hΛ.toFinset, b g := Finset.sum_le_sum fun g hg ↦
        hcap_le (some ⟨g, hΛ.mem_toFinset.mp hg⟩)
      have hle_none := hcap_le none
      omega
    have hsat_some : ∀ g ∈ hΛ.toFinset, (B ∩ colorClass M ℓ g).ncard = b g := by
      intro g hg
      by_contra hne
      have hlt : (B ∩ colorClass M ℓ g).ncard < b g :=
        lt_of_le_of_ne (hcap_le (some ⟨g, hΛ.mem_toFinset.mp hg⟩)) hne
      have hsum_lt : ∑ g' ∈ hΛ.toFinset, (B ∩ colorClass M ℓ g').ncard <
          ∑ g' ∈ hΛ.toFinset, b g' :=
        Finset.sum_lt_sum (fun g' hg' ↦ hcap_le (some ⟨g', hΛ.mem_toFinset.mp hg'⟩))
          ⟨g, hg, hlt⟩
      omega
    have hnone_eq : B ∩ sigBlock M ℓ Λ A none = sigBlock M ℓ Λ A none :=
      eq_of_subset_of_ncard_le inter_subset_right hsat_none.ge
        (hA.finite.subset fun _ h ↦ h.1)
    have hnone_sub_B : sigBlock M ℓ Λ A none ⊆ B := hnone_eq ▸ inter_subset_left
    have hsymm_sub : labelImage ℓ (symmDiff A B) ⊆ Λ := by
      rintro _ ⟨e, he_symm, rfl⟩
      by_contra heΛ
      rcases he_symm with ⟨heA, heB⟩ | ⟨heB, heA⟩
      · exact heB (hnone_sub_B ⟨heA, hA.subset_ground heA, heΛ⟩)
      · rcases mem_iUnion.mp (hsub_u heB) with ⟨none | g, heg⟩
        · exact heA heg.1
        · exact heΛ ((mem_colorClass_iff.mp heg).2 ▸ g.2)
    refine ⟨hB_base, hsymm_sub, ?_⟩
    ext g
    by_cases hgΛ : g ∈ Λ
    · rw [sig_eq_ncard_inter M ℓ B g, hsat_some g (hΛ.mem_toFinset.mpr hgΛ)]
    · rw [sig_eq_of_labelImage_symmDiff_subset hsymm_sub hgΛ, hb.2 g hgΛ]
  · rintro ⟨hB_base, hsymm_sub, hsig_eq⟩
    refine ⟨hB_base, ?_⟩
    have hBE : B ⊆ M.E := hB_base.subset_ground
    have hB_ind : N.Indep B := by
      rw [show N = Matroid.partitionMatroid M.E (sigBlock M ℓ Λ A) (sigCap M ℓ Λ A b)
          (pairwiseDisjoint_sigBlock M ℓ Λ A) from rfl, partitionMatroid_indep_iff]
      refine ⟨hBE, ?_, ?_⟩
      · intro e heB
        by_cases heΛ : ℓ e ∈ Λ
        · exact mem_iUnion.mpr ⟨some ⟨ℓ e, heΛ⟩, hBE heB, rfl⟩
        · have heA : e ∈ A := by
            by_contra heA'
            exact heΛ (hsymm_sub ⟨e, Or.inr ⟨heB, heA'⟩, rfl⟩)
          exact mem_iUnion.mpr ⟨none, heA, hBE heB, heΛ⟩
      · rintro (none | g)
        · refine coe_encard_le_of_ncard_le ((M.set_finite B hBE).inter_of_left _) ?_
          exact ncard_le_ncard inter_subset_right (hA.finite.subset fun _ h ↦ h.1)
        · have hnc : (B ∩ colorClass M ℓ g.1).ncard = b g.1 := by
            rw [← sig_eq_ncard_inter M ℓ B g.1, hsig_eq]
          exact coe_encard_le_of_ncard_le ((M.set_finite B hBE).inter_of_left _) hnc.le
    rw [isBase_iff_maximal_indep, maximal_subset_iff]
    refine ⟨hB_ind, fun J hJ hBJ ↦ ?_⟩
    have hJ_fin : J.Finite := M.set_finite J hJ.subset_ground
    change (Matroid.partitionMatroid M.E (sigBlock M ℓ Λ A) (sigCap M ℓ Λ A b)
      (pairwiseDisjoint_sigBlock M ℓ Λ A)).Indep J at hJ
    rw [partitionMatroid_indep_iff] at hJ
    have hJ_card : J.ncard ≤ M.rank := by
      have hJ_part : J = (⋃ g : Λ, J ∩ colorClass M ℓ g.1) ∪ (J ∩ sigBlock M ℓ Λ A none) := by
        ext e; constructor
        · intro heJ
          rcases mem_iUnion.mp (hJ.2.1 heJ) with ⟨none | g, heg⟩
          · exact Or.inr ⟨heJ, heg⟩
          · exact Or.inl (mem_iUnion.mpr ⟨g, heJ, heg⟩)
        · rintro (heU | heN)
          · obtain ⟨_, heJ, _⟩ := mem_iUnion.mp heU; exact heJ
          · exact heN.1
      have hU_fin : (⋃ g : Λ, J ∩ colorClass M ℓ g.1).Finite :=
        have _ := hΛ.to_subtype; Set.finite_iUnion fun _ ↦ hJ_fin.inter_of_left _
      have hdj_UN : Disjoint (⋃ g : Λ, J ∩ colorClass M ℓ g.1) (J ∩ sigBlock M ℓ Λ A none) := by
        rw [disjoint_iUnion_left]; intro g
        exact Disjoint.mono inter_subset_right inter_subset_right
          ((pairwiseDisjoint_sigBlock M ℓ Λ A) (by simp : (some g : Option Λ) ≠ none))
      have hcapJ : ∀ i : Option Λ, (J ∩ sigBlock M ℓ Λ A i).ncard ≤ sigCap M ℓ Λ A b i :=
        fun i ↦ ncard_le_of_encard_le_coe (hJ_fin.inter_of_left _) (hJ.2.2 i)
      calc J.ncard
          = ((⋃ g : Λ, J ∩ colorClass M ℓ g.1) ∪ (J ∩ sigBlock M ℓ Λ A none)).ncard := by
              rw [← hJ_part]
        _ = (⋃ g : Λ, J ∩ colorClass M ℓ g.1).ncard + (J ∩ sigBlock M ℓ Λ A none).ncard :=
              ncard_union_eq hdj_UN hU_fin (hJ_fin.inter_of_left _)
        _ = (∑ g ∈ hΛ.toFinset, (J ∩ colorClass M ℓ g).ncard) +
              (J ∩ sigBlock M ℓ Λ A none).ncard := by
              rw [ncard_inter_biUnion_colorClass hJ_fin hΛ]
        _ ≤ (∑ g ∈ hΛ.toFinset, b g) + sigCap M ℓ Λ A b none :=
              Nat.add_le_add (Finset.sum_le_sum fun g hg ↦
                hcapJ (some ⟨g, hΛ.mem_toFinset.mp hg⟩)) (hcapJ none)
        _ = M.rank := hsum_sig
    rw [← hB_base.ncard_eq_rank] at hJ_card
    exact eq_of_subset_of_ncard_le hBJ hJ_card hJ_fin


/-- **Search-range and common-base equivalence**: for a finite subset `Λ ⊆ G` and base `A` of a
finite matroid `M`, a set `B` belongs to `signatureSearchRange M ℓ F Λ A d` if and only if there
exists a signature `b ∈ validCloseSignaturesOn M ℓ F Λ A d` such that `B` is a common base of `M`
and `signaturePartitionMatroid M ℓ Λ A b`. -/
theorem mem_signatureSearchRange_iff_exists_commonBase {α G : Type*} [AddCommMonoid G]
    {M : Matroid α} [M.Finite] {ℓ : α → G} {F Λ : Set G} (hΛ : Λ.Finite) {A B : Set α}
    (hA : M.IsBase A) {d : ℕ} :
    B ∈ signatureSearchRange M ℓ F Λ A d ↔
      ∃ b ∈ validCloseSignaturesOn M ℓ F Λ A d,
        M.IsBase B ∧ (signaturePartitionMatroid M ℓ Λ A b).IsBase B := by
  constructor
  · rintro ⟨⟨hB_base, hB_av⟩, hsymm_sub, hsig_diff⟩
    have hb : sig M ℓ B ∈ validCloseSignaturesOn M ℓ F Λ A d := by
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · exact (labelImage_finite ℓ (M.set_finite B hB_base.subset_ground)).subset
          sig_support_subset_labelImage
      · rw [sig_sum_eq_ncard hB_base.subset_ground, hB_base.ncard_eq_rank]
      · rw [← setSum_eq_finsum_sig_smul ℓ hB_base.subset_ground]; exact hB_av
      · rwa [sigDiff_comm]
      · intro g hg; exact sig_eq_of_labelImage_symmDiff_subset hsymm_sub hg
    exact ⟨sig M ℓ B, hb, (signaturePartitionMatroid_commonBase_iff hΛ hA hb).mpr
      ⟨hB_base, hsymm_sub, rfl⟩⟩
  · rintro ⟨b, hb, hcb⟩
    obtain ⟨hB_base, hsymm_sub, hsig_eq⟩ :=
      (signaturePartitionMatroid_commonBase_iff hΛ hA hb).mp hcb
    refine ⟨⟨hB_base, ?_⟩, hsymm_sub, ?_⟩
    · rw [setSum_eq_finsum_sig_smul ℓ hB_base.subset_ground, hsig_eq]; exact hb.1.2.2.1
    · rw [sigDiff_comm, hsig_eq]; exact hb.1.2.2.2

/-- Exact stars-and-bars count: the set of `ℕ`-vectors `u : G → ℕ` supported on `Λ₀` with
`∑ g ∈ Λ₀, u g ≤ d` has cardinality `Nat.choose (Λ₀.card + d) d`. -/
private lemma ncard_natVectors_sum_le {G : Type*} (Λ₀ : Finset G) (d : ℕ) :
    {u : G → ℕ | (∀ g ∉ Λ₀, u g = 0) ∧ ∑ g ∈ Λ₀, u g ≤ d}.ncard =
      Nat.choose (Λ₀.card + d) d := by
  classical
  let S₀ : Finset (Option G) := insert none (Λ₀.image some)
  have hS₀_card : S₀.card = Λ₀.card + 1 := by
    have hnot : none ∉ Λ₀.image some := by simp
    rw [Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ (Option.some_injective (α := G))]
  let P : Finset (Option G → ℕ) := Finset.piAntidiag S₀ d
  have hP_card : P.card = Nat.choose (Λ₀.card + d) d := by
    let α := {x : Option G // x ∈ S₀}
    have hcard_α : Fintype.card α = Λ₀.card + 1 := by simpa [α] using hS₀_card
    have hbij : P.card = Fintype.card (Sym α d) := by
      let f : Sym α d → Option G → ℕ := fun m x ↦
        if hx : x ∈ S₀ then m.1.count ⟨x, hx⟩ else 0
      have hf_inj : Function.Injective f := fun m₁ m₂ heq ↦ by
        refine Subtype.ext (Multiset.ext.mpr fun a ↦ ?_)
        have ha := congr_fun heq a.1
        simpa [f, dite_eq_left a.2] using ha
      have hf_mem : ∀ m : Sym α d, f m ∈ P := fun m ↦ by
        rw [Finset.mem_piAntidiag]
        refine ⟨?_, ?_⟩
        · have hsum_attach : ∑ x ∈ S₀.attach, m.1.count x = m.1.card := by
            have h1 : ∑ x ∈ S₀.attach, m.1.count x = ∑ x : α, m.1.count x := by
              rw [← Finset.sum_coe_sort_eq_attach]
            rw [h1, ← Multiset.toFinset_sum_count_eq m.1]
            exact (Finset.sum_subset (Finset.subset_univ _) fun _ _ h ↦
              Multiset.count_eq_zero.mpr (by simpa using h)).symm
          calc ∑ x ∈ S₀, f m x
              = ∑ x ∈ S₀.attach, f m x.1 := (Finset.sum_attach S₀ (f m)).symm
            _ = ∑ x ∈ S₀.attach, m.1.count x :=
                Finset.sum_congr rfl fun x _ ↦ by simp [f, dite_eq_left x.2]
            _ = m.1.card := hsum_attach
            _ = d := m.2
        · intro x hx
          by_contra hxS
          exact hx (by simp [f, hxS])
      have hf_surj : ∀ u ∈ P, ∃ m : Sym α d, f m = u := fun u hu ↦ by
        rw [Finset.mem_piAntidiag] at hu
        let m : Multiset α := ∑ x ∈ S₀.attach, u x.1 • {x}
        have hm_card : m.card = d := by
          simp only [m, Multiset.card_sum, Multiset.card_nsmul, Multiset.card_singleton, mul_one]
          rw [Finset.sum_attach S₀ u]
          exact hu.1
        refine ⟨⟨m, hm_card⟩, ?_⟩
        ext x
        by_cases hxS : x ∈ S₀
        · simp only [f, dite_eq_left hxS, m, Multiset.count_sum', Multiset.count_nsmul,
            Multiset.count_singleton]
          rw [Finset.sum_eq_single ⟨x, hxS⟩]
          · simp
          · intro y _ hne
            have hne' : ¬ ⟨x, hxS⟩ = y := fun h ↦ hne h.symm
            simp [hne']
          · intro hmem; exact absurd (Finset.mem_attach S₀ ⟨x, hxS⟩) hmem
        · simp only [f, dite_eq_right hxS]
          exact (not_imp_comm.mp (hu.2 x) hxS).symm
      symm
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun m _ ↦ f m) (fun m _ ↦ hf_mem m)
        (fun m₁ _ m₂ _ h ↦ hf_inj h) fun u hu ↦ ?_
      obtain ⟨m, hm⟩ := hf_surj u hu
      exact ⟨m, Finset.mem_univ _, hm⟩
    rw [hbij, Sym.card_sym_eq_choose, hcard_α]
    congr 1; omega
  let Φ : (G → ℕ) → (Option G → ℕ) := fun u ↦ Option.elim' (d - ∑ g ∈ Λ₀, u g) u
  have hΦ_inj : InjOn Φ {u : G → ℕ | (∀ g ∉ Λ₀, u g = 0) ∧ ∑ g ∈ Λ₀, u g ≤ d} := by
    intro u₁ _ u₂ _ heq
    ext g; exact congr_fun heq (some g)
  have hΦ_img : Φ '' {u : G → ℕ | (∀ g ∉ Λ₀, u g = 0) ∧ ∑ g ∈ Λ₀, u g ≤ d} = (P : Set _) := by
    ext v
    simp only [mem_image, mem_ofPred_eq, Finset.mem_coe]
    constructor
    · rintro ⟨u, ⟨hu0, hule⟩, rfl⟩
      rw [Finset.mem_piAntidiag]
      refine ⟨?_, ?_⟩
      · have hnot : none ∉ Λ₀.image some := by simp
        rw [Finset.sum_insert hnot, Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
        change (d - ∑ g ∈ Λ₀, u g) + ∑ g ∈ Λ₀, u g = d
        omega
      · rintro (none | g) hne
        · exact Finset.mem_insert_self none _
        · simp only [Φ, Option.elim'] at hne
          refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨g, ?_, rfl⟩)
          by_contra hg; exact hne (hu0 g hg)
    · intro hvP
      obtain ⟨hvsum, hvsupp⟩ := Finset.mem_piAntidiag.mp hvP
      let u : G → ℕ := fun g ↦ v (some g)
      have hu0 : ∀ g ∉ Λ₀, u g = 0 := fun g hg ↦ by
        by_contra hne
        have hmem := hvsupp (some g) hne
        simp only [S₀, Finset.mem_insert, reduceCtorEq, Finset.mem_image, Option.some.injEq,
          false_or, exists_eq_right] at hmem
        exact hg hmem
      have hv_split : v none + ∑ g ∈ Λ₀, u g = d := by
        have hnot : none ∉ Λ₀.image some := by simp
        change ∑ x ∈ insert none (Λ₀.image some), v x = d at hvsum
        rwa [Finset.sum_insert hnot, Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
          at hvsum
      have hule : ∑ g ∈ Λ₀, u g ≤ d := by omega
      refine ⟨u, ⟨hu0, hule⟩, ?_⟩
      ext (none | g)
      · change d - ∑ g ∈ Λ₀, u g = v none; omega
      · rfl
  rw [← hΦ_inj.ncard_image, hΦ_img, ncard_coe_finset, hP_card]

/-- **Signature enumeration bound**: for any finite set `Λ ⊆ G` and `d : ℕ`, the set
`validCloseSignaturesOn M ℓ F Λ A d` of `d`-close valid signatures agreeing with `sig M ℓ A`
outside `Λ` is finite and has cardinality at most `Nat.choose (Λ.ncard + d) d ^ 2`. -/
theorem ncard_validCloseSignatures_on_le {α G : Type*} [AddCommMonoid G] {M : Matroid α}
    [M.Finite] {ℓ : α → G} {F Λ : Set G} (hΛ : Λ.Finite) {A : Set α} (hA : M.IsBase A)
    (d : ℕ) :
    (validCloseSignaturesOn M ℓ F Λ A d).Finite ∧
      (validCloseSignaturesOn M ℓ F Λ A d).ncard ≤ Nat.choose (Λ.ncard + d) d ^ 2 := by
  classical
  let Λ₀ : Finset G := hΛ.toFinset
  let V : Set (G → ℕ) := {u : G → ℕ | (∀ g ∉ Λ₀, u g = 0) ∧ ∑ g ∈ Λ₀, u g ≤ d}
  have hV_fin : V.Finite := by
    let proj : (Option G → ℕ) → (G → ℕ) := fun v g ↦ v (some g)
    have hV_sub : V ⊆ proj '' ((Finset.piAntidiag (insert none (Λ₀.image some)) d : Finset _) :
        Set (Option G → ℕ)) := by
      intro u hu
      refine ⟨Option.elim' (d - ∑ g ∈ Λ₀, u g) u, ?_, rfl⟩
      rw [Finset.mem_coe, Finset.mem_piAntidiag]
      refine ⟨?_, ?_⟩
      · have hnot : none ∉ Λ₀.image some := by simp
        rw [Finset.sum_insert hnot, Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
        change (d - ∑ g ∈ Λ₀, u g) + ∑ g ∈ Λ₀, u g = d; have := hu.2; omega
      · rintro (none | g) hne
        · exact Finset.mem_insert_self none _
        · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨g, ?_, rfl⟩)
          by_contra hg; exact hne (hu.1 g hg)
    exact (Finset.finite_toSet _).image proj |>.subset hV_sub
  have hV_card : V.ncard = Nat.choose (Λ.ncard + d) d := by
    rw [ncard_natVectors_sum_le Λ₀ d, ncard_eq_toFinset_card Λ hΛ]
  let f : (G → ℕ) → (G → ℕ) × (G → ℕ) := fun b ↦
    (fun g ↦ if g ∈ Λ₀ then sig M ℓ A g - b g else 0,
     fun g ↦ if g ∈ Λ₀ then b g - sig M ℓ A g else 0)
  have hf_inj : InjOn f (validCloseSignaturesOn M ℓ F Λ A d) := by
    intro b₁ hb₁ b₂ hb₂ heq
    ext g
    by_cases hg : g ∈ Λ₀
    · have h1 := congr_fun (Prod.ext_iff.mp heq).1 g
      have h2 := congr_fun (Prod.ext_iff.mp heq).2 g
      dsimp only [f] at h1 h2
      split_ifs at h1 h2
      omega
    · have hg' : g ∉ Λ := fun h ↦ hg (hΛ.mem_toFinset.mpr h)
      rw [hb₁.2 g hg', hb₂.2 g hg']
  have hf_mem : f '' validCloseSignaturesOn M ℓ F Λ A d ⊆ V ×ˢ V := by
    rintro _ ⟨b, hb, rfl⟩
    have hsum_b : ∑ᶠ g : G, b g = ∑ᶠ g : G, sig M ℓ A g := by
      rw [hb.1.2.1, sig_sum_eq_ncard hA.subset_ground, hA.ncard_eq_rank]
    have hA_fin : A.Finite := hA.finite
    have hB_fin : b.support.Finite := hb.1.1
    have hsigA_fin : (Function.support (sig M ℓ A)).Finite :=
      (labelImage_finite ℓ hA_fin).subset sig_support_subset_labelImage
    let S : Finset G := Λ₀ ∪ hB_fin.toFinset ∪ hsigA_fin.toFinset
    have hsupp_b : Function.support b ⊆ (S : Set G) := fun g hg ↦
      Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _
        (hB_fin.mem_toFinset.mpr hg)))
    have hsupp_A : Function.support (sig M ℓ A) ⊆ (S : Set G) := fun g hg ↦
      Finset.mem_coe.mpr (Finset.mem_union_right _ (hsigA_fin.mem_toFinset.mpr hg))
    have hsumS : ∑ g ∈ S, b g = ∑ g ∈ S, sig M ℓ A g := by
      rw [← finsum_eq_sum_of_support_subset _ hsupp_b,
        ← finsum_eq_sum_of_support_subset _ hsupp_A]
      exact hsum_b
    have hsplit_sum : ∑ g ∈ Λ₀, b g = ∑ g ∈ Λ₀, sig M ℓ A g := by
      have hdisj : Disjoint Λ₀ (S \ Λ₀) := disjoint_sdiff_self_right
      have hΛS : Λ₀ ⊆ S := Finset.subset_union_left.trans Finset.subset_union_left
      rw [← Finset.union_sdiff_of_subset hΛS, Finset.sum_union hdisj,
        Finset.sum_union hdisj] at hsumS
      have hrest : ∑ g ∈ S \ Λ₀, b g = ∑ g ∈ S \ Λ₀, sig M ℓ A g := by
        refine Finset.sum_congr rfl fun g hg ↦ ?_
        exact hb.2 g (fun h ↦ (Finset.mem_sdiff.mp hg).2 (hΛ.mem_toFinset.mpr h))
      omega
    have hsupp_dist : Function.support
        (fun g ↦ (b g - sig M ℓ A g) + (sig M ℓ A g - b g)) ⊆ (Λ₀ : Set G) := by
      intro g hg
      by_contra hg0
      have hg' : g ∉ Λ := fun h ↦ hg0 (hΛ.mem_toFinset.mpr h)
      exact Function.mem_support.mp hg (by simp [hb.2 g hg'])
    have hdist_sum : ∑ g ∈ Λ₀, ((b g - sig M ℓ A g) + (sig M ℓ A g - b g)) ≤ 2 * d := by
      rw [← finsum_eq_sum_of_support_subset _ hsupp_dist]
      exact hb.1.2.2.2
    have hsplit_dist : ∑ g ∈ Λ₀, (sig M ℓ A g - b g) + ∑ g ∈ Λ₀, (b g - sig M ℓ A g) =
        ∑ g ∈ Λ₀, ((b g - sig M ℓ A g) + (sig M ℓ A g - b g)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ ↦ add_comm _ _
    have heq_sums : ∑ g ∈ Λ₀, (sig M ℓ A g - b g) = ∑ g ∈ Λ₀, (b g - sig M ℓ A g) := by
      have hid : ∀ g ∈ Λ₀, ((sig M ℓ A g - b g : ℕ) : ℤ) - ((b g - sig M ℓ A g : ℕ) : ℤ) =
          (sig M ℓ A g : ℤ) - (b g : ℤ) := fun g _ ↦ by omega
      have hsum_z : ∑ g ∈ Λ₀, (((sig M ℓ A g - b g : ℕ) : ℤ) - ((b g - sig M ℓ A g : ℕ) : ℤ)) =
          ∑ g ∈ Λ₀, ((sig M ℓ A g : ℤ) - (b g : ℤ)) := Finset.sum_congr rfl hid
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum,
        ← Nat.cast_sum, ← Nat.cast_sum, hsplit_sum, sub_self] at hsum_z
      exact Int.ofNat.inj (sub_eq_zero.mp hsum_z)
    refine ⟨⟨fun g hg ↦ by dsimp [f]; split_ifs; rfl, ?_⟩,
        ⟨fun g hg ↦ by dsimp [f]; split_ifs; rfl, ?_⟩⟩
    · calc ∑ g ∈ Λ₀, (if g ∈ Λ₀ then sig M ℓ A g - b g else 0)
          = ∑ g ∈ Λ₀, (sig M ℓ A g - b g) := Finset.sum_congr rfl fun g hg ↦ by
              split_ifs; rfl
        _ ≤ d := by omega
    · calc ∑ g ∈ Λ₀, (if g ∈ Λ₀ then b g - sig M ℓ A g else 0)
          = ∑ g ∈ Λ₀, (b g - sig M ℓ A g) := Finset.sum_congr rfl fun g hg ↦ by
              split_ifs; rfl
        _ ≤ d := by omega
  have hfin_sig : (validCloseSignaturesOn M ℓ F Λ A d).Finite :=
    Finite.of_finite_image ((hV_fin.prod hV_fin).subset hf_mem) hf_inj
  refine ⟨hfin_sig, ?_⟩
  calc (validCloseSignaturesOn M ℓ F Λ A d).ncard
      = (f '' validCloseSignaturesOn M ℓ F Λ A d).ncard := hf_inj.ncard_image.symm
    _ ≤ (V ×ˢ V).ncard := ncard_le_ncard hf_mem (hV_fin.prod hV_fin)
    _ = V.ncard * V.ncard := ncard_prod
    _ = Nat.choose (Λ.ncard + d) d ^ 2 := by rw [hV_card, sq]

/-- **Algorithmic signature-enumeration solver**: searches all signatures `b` in
`validCloseSignaturesOn M ℓ F Λ A d`, checks common bases of `M` and `signaturePartitionMatroid
M ℓ Λ A b`, and returns a minimum-cost base in `signatureSearchRange M ℓ F Λ A d` if nonempty (or
`none` if no such base exists). -/
noncomputable def signatureEnumSolve {α G : Type*} [AddCommMonoid G] (M : Matroid α) [M.Finite]
    (ℓ : α → G) (c : α → ℝ) (F Λ : Set G) (A : Set α) (d : ℕ) : Option (Set α) :=
  let _ := Classical.propDecidable
  let cand : Set (Set α) :=
    {B : Set α | M.IsBase B ∧ ∃ b ∈ validCloseSignaturesOn M ℓ F Λ A d,
      (signaturePartitionMatroid M ℓ Λ A b).IsBase B}
  if hne : cand.Nonempty then
    have hfin : cand.Finite :=
      M.ground_finite.powerset.subset fun _ h ↦ h.1.subset_ground
    some (Finset.exists_min_image hfin.toFinset (setSum c)
      (hfin.toFinset_nonempty.mpr hne)).choose
  else
    none

/-- If `signatureEnumSolve` returns `some B`, then `B` is a minimum-cost base among all bases in
`signatureSearchRange M ℓ F Λ A d`. -/
theorem signatureEnumSolve_some {α G : Type*} [AddCommMonoid G] {M : Matroid α} [M.Finite]
    {ℓ : α → G} {c : α → ℝ} {F Λ : Set G} (hΛ : Λ.Finite) {A B : Set α} (hA : M.IsBase A)
    {d : ℕ} (hres : signatureEnumSolve M ℓ c F Λ A d = some B) :
    B ∈ signatureSearchRange M ℓ F Λ A d ∧
      ∀ B' ∈ signatureSearchRange M ℓ F Λ A d, setSum c B ≤ setSum c B' := by
  classical
  let cand : Set (Set α) :=
    {B : Set α | M.IsBase B ∧ ∃ b ∈ validCloseSignaturesOn M ℓ F Λ A d,
      (signaturePartitionMatroid M ℓ Λ A b).IsBase B}
  have hcand_eq : cand = signatureSearchRange M ℓ F Λ A d := by
    ext B'
    rw [mem_signatureSearchRange_iff_exists_commonBase hΛ hA]
    exact ⟨fun ⟨h1, b, hb, h2⟩ ↦ ⟨b, hb, h1, h2⟩, fun ⟨b, hb, h1, h2⟩ ↦ ⟨h1, b, hb, h2⟩⟩
  dsimp [signatureEnumSolve] at hres
  split_ifs at hres with hne
  · have hfin : cand.Finite := M.ground_finite.powerset.subset fun _ h ↦ h.1.subset_ground
    have hB_spec := (Finset.exists_min_image hfin.toFinset (setSum c)
      (hfin.toFinset_nonempty.mpr hne)).choose_spec
    have hB_eq := Option.some.inj hres
    rw [← hB_eq, ← hcand_eq]
    exact ⟨(Finite.mem_toFinset _).mp hB_spec.1,
      fun B' hB' ↦ hB_spec.2 B' ((Finite.mem_toFinset _).mpr hB')⟩

/-- `signatureEnumSolve` returns `none` if and only if `signatureSearchRange M ℓ F Λ A d` is
empty. -/
theorem signatureEnumSolve_none_iff {α G : Type*} [AddCommMonoid G] {M : Matroid α} [M.Finite]
    {ℓ : α → G} {c : α → ℝ} {F Λ : Set G} (hΛ : Λ.Finite) {A : Set α} (hA : M.IsBase A)
    {d : ℕ} :
    signatureEnumSolve M ℓ c F Λ A d = none ↔ signatureSearchRange M ℓ F Λ A d = ∅ := by
  classical
  let cand : Set (Set α) :=
    {B : Set α | M.IsBase B ∧ ∃ b ∈ validCloseSignaturesOn M ℓ F Λ A d,
      (signaturePartitionMatroid M ℓ Λ A b).IsBase B}
  have hcand_eq : cand = signatureSearchRange M ℓ F Λ A d := by
    ext B'
    rw [mem_signatureSearchRange_iff_exists_commonBase hΛ hA]
    exact ⟨fun ⟨h1, b, hb, h2⟩ ↦ ⟨b, hb, h1, h2⟩, fun ⟨b, hb, h1, h2⟩ ↦ ⟨h1, b, hb, h2⟩⟩
  dsimp [signatureEnumSolve]
  split_ifs with hne
  · rw [← hcand_eq]
    exact ⟨fun h ↦ (by cases h), fun hemp ↦ (Set.not_nonempty_iff_eq_empty.mpr hemp hne).elim⟩
  · rw [← hcand_eq]
    exact ⟨fun _ ↦ Set.not_nonempty_iff_eq_empty.mp hne, fun _ ↦ rfl⟩

/-! ### 3. Unweighted FPT Algorithm -/

/-- Difference-of-labels set `D = {g - h | g, h ∈ F}` for a forbidden set `F ⊆ G`. -/
def diffLabels {G : Type*} [Sub G] (F : Set G) : Set G :=
  {d : G | ∃ g ∈ F, ∃ h ∈ F, d = g - h}

/-- Unfolded definition of `diffLabels`. -/
theorem diffLabels_def {G : Type*} [Sub G] (F : Set G) :
    diffLabels F = {d : G | ∃ g ∈ F, ∃ h ∈ F, d = g - h} := rfl

/-- Membership characterization for `diffLabels F`. -/
@[simp, grind =]
theorem mem_diffLabels_iff {G : Type*} [Sub G] {F : Set G} {d : G} :
    d ∈ diffLabels F ↔ ∃ g ∈ F, ∃ h ∈ F, d = g - h := Iff.rfl

/-- Whenever `F` is nonempty, `0 ∈ diffLabels F`. -/
theorem zero_mem_diffLabels {G : Type*} [AddGroup G] {F : Set G} (hF : F.Nonempty) :
    (0 : G) ∈ diffLabels F := by
  obtain ⟨g, hg⟩ := hF; exact ⟨g, hg, g, hg, (sub_self g).symm⟩

/-- `diffLabels F` is finite whenever `F` is finite, with cardinality `|diffLabels F| ≤ |F|^2`. -/
theorem ncard_diffLabels_le {G : Type*} [Sub G] {F : Set G} (hF : F.Finite) :
    (diffLabels F).Finite ∧ (diffLabels F).ncard ≤ F.ncard ^ 2 := by
  have heq : diffLabels F = (fun p : G × G ↦ p.1 - p.2) '' (F ×ˢ F) := by
    ext d; simp only [mem_diffLabels_iff, mem_image, mem_prod, Prod.exists]; tauto
  rw [heq]
  exact ⟨(hF.prod hF).image _, (ncard_image_le (hF.prod hF)).trans_eq (by rw [ncard_prod, sq])⟩

/-- If `F` is nonempty and finite, `(diffLabels F).ncard ≤ F.ncard * (F.ncard - 1) + 1`. -/
theorem ncard_diffLabels_le_pred_succ {G : Type*} [AddGroup G] {F : Set G} (hF : F.Finite)
    (hne : F.Nonempty) :
    (diffLabels F).ncard ≤ F.ncard * (F.ncard - 1) + 1 := by
  have heq : diffLabels F =
      insert (0 : G) ((fun p : G × G ↦ p.1 - p.2) '' ({p ∈ F ×ˢ F | p.1 ≠ p.2})) := by
    ext d
    simp only [mem_diffLabels_iff, mem_insert_iff, mem_image, mem_ofPred_eq, mem_prod, Prod.exists]
    constructor
    · rintro ⟨g, hg, h, hh, rfl⟩
      by_cases hgh : g = h
      · exact Or.inl (by rw [hgh, sub_self])
      · exact Or.inr ⟨g, h, ⟨⟨hg, hh⟩, hgh⟩, rfl⟩
    · rintro (rfl | ⟨g, h, ⟨⟨hg, hh⟩, _⟩, rfl⟩)
      · exact zero_mem_diffLabels hne
      · exact ⟨g, hg, h, hh, rfl⟩
  have hdiag : ({p ∈ F ×ˢ F | p.1 ≠ p.2}).Finite := (hF.prod hF).subset fun _ h ↦ h.1
  have hcard_off : ({p ∈ F ×ˢ F | p.1 ≠ p.2}).ncard ≤ F.ncard * (F.ncard - 1) := by
    have hsplit : F ×ˢ F = ({p ∈ F ×ˢ F | p.1 ≠ p.2}) ∪ ({p ∈ F ×ˢ F | p.1 = p.2}) := by
      ext p; simp only [mem_union, mem_ofPred_eq]; tauto
    have hdj : Disjoint ({p ∈ F ×ˢ F | p.1 ≠ p.2}) ({p ∈ F ×ˢ F | p.1 = p.2}) :=
      disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
    have hdiag_eq : ({p ∈ F ×ˢ F | p.1 = p.2}) = (fun g : G ↦ (g, g)) '' F := by
      ext ⟨g₁, g₂⟩; simp only [mem_ofPred_eq, mem_prod, mem_image, Prod.mk.injEq]
      exact ⟨fun ⟨⟨hg₁, _⟩, heq⟩ ↦ ⟨g₁, hg₁, rfl, heq⟩,
        fun ⟨g, hg, h1, h2⟩ ↦ ⟨⟨h1 ▸ hg, h2 ▸ hg⟩, h1.symm.trans h2⟩⟩
    have hcard_diag : ({p ∈ F ×ˢ F | p.1 = p.2}).ncard = F.ncard := by
      rw [hdiag_eq, ncard_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1)]
    have htot : ({p ∈ F ×ˢ F | p.1 ≠ p.2}).ncard + ({p ∈ F ×ˢ F | p.1 = p.2}).ncard =
        F.ncard * F.ncard := by
      rw [← ncard_union_eq hdj hdiag ((hF.prod hF).subset fun _ h ↦ h.1), ← hsplit, ncard_prod]
    rw [hcard_diag] at htot
    rw [Nat.mul_sub_one]
    omega
  rw [heq]
  exact (ncard_insert_le _ _).trans (Nat.add_le_add_right
    ((ncard_image_le hdiag).trans hcard_off) 1)

/-- If `e` and `e'` lie in the same matroid component (`M.CircuitRel e e'`) and `e ≠ e'`, then
there exists a base `A` of `M` such that `e ∈ A`, `e' ∈ M.E \ A`, and `insert e' (A \ {e})` is
also a base of `M`. -/
theorem exists_isBase_exchange_of_circuitRel {α : Type*} {M : Matroid α}
    {e e' : α} (hrel : M.CircuitRel e e') (hne : e ≠ e') :
    ∃ A : Set α, M.IsBase A ∧ e ∈ A ∧ e' ∈ M.E \ A ∧ M.IsBase (insert e' (A \ {e})) := by
  obtain ⟨C, hC, heC, he'C⟩ := (M.circuitRel_iff_of_ne hne).mp hrel
  have hind : M.Indep (C \ {e'}) := (hC.sdiff_singleton_isBasis he'C).indep
  obtain ⟨A, hA_base, hCA⟩ := hind.exists_isBase_superset
  have heA : e ∈ A := hCA ⟨heC, hne⟩
  have he'A : e' ∉ A := fun he'A ↦ hC.not_indep (hA_base.indep.subset fun x hx ↦
    (em (x = e')).elim (fun h ↦ h ▸ he'A) (fun h ↦ hCA ⟨hx, h⟩))
  have he_fc : e ∈ M.fundCircuit e' A := by
    have hsub_C : C ⊆ insert e' A := fun x hx ↦
      (em (x = e')).elim Or.inl fun h ↦ Or.inr (hCA ⟨hx, h⟩)
    rw [← hC.eq_fundCircuit_of_subset hA_base.indep hsub_C]
    exact heC
  exact ⟨A, hA_base, heA, ⟨hC.subset_ground he'C, he'A⟩,
    (isBase_insert_sdiff_singleton_iff_mem_fundCircuit hA_base heA
      ⟨hC.subset_ground he'C, he'A⟩).mpr he_fc⟩

/-- If some component of `M` contains elements `e, e'` with `ℓ e - ℓ e' ∉ diffLabels F`, then
at least one of the two bases `A` and `insert e' (A \ {e})` from
`exists_isBase_exchange_of_circuitRel` is `F`-avoiding. -/
theorem exists_avoidingBase_of_diffLabels_notMem {α G : Type*} [AddCommGroup G]
    {M : Matroid α} [M.Finite] {F : Set G} {ℓ : α → G} {e e' : α}
    (hrel : M.CircuitRel e e') (hnot : ℓ e - ℓ e' ∉ diffLabels F) :
    ∃ B : Set α, IsAvoidingBase M ℓ F B := by
  by_cases hF : F.Nonempty
  · have hne : e ≠ e' := by
      intro heq; rw [heq, sub_self] at hnot; exact hnot (zero_mem_diffLabels hF)
    obtain ⟨A, hA_base, heA, he'EA, hB_base⟩ := exists_isBase_exchange_of_circuitRel hrel hne
    by_cases hA_av : IsAvoidingBase M ℓ F A
    · exact ⟨A, hA_av⟩
    · refine ⟨insert e' (A \ {e}), hB_base, fun hB_F ↦ hnot ?_⟩
      have hA_F : setSum ℓ A ∈ F := by by_contra hnotF; exact hA_av ⟨hA_base, hnotF⟩
      have hdiff : setSum ℓ A - setSum ℓ (insert e' (A \ {e})) = ℓ e - ℓ e' := by
        rw [setSum_insert_sdiff_singleton ℓ hA_base.finite heA he'EA.2]
        simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
        rw [← add_assoc (setSum ℓ A), add_neg_cancel, zero_add]
      exact mem_diffLabels_iff.mpr ⟨setSum ℓ A, hA_F,
        setSum ℓ (insert e' (A \ {e})), hB_F, hdiff.symm⟩
  · obtain ⟨A, hA⟩ := M.exists_isBase
    exact ⟨A, ⟨hA, fun h ↦ hF ⟨_, h⟩⟩⟩

/-- Canonical component representative `compRep M e` for `e ∈ M.E`, depending only on the
component set `matroidComponent M e`. -/
noncomputable def compRep {α : Type*} (M : Matroid α) (e : α) : α :=
  let _ := Classical.propDecidable
  if he : e ∈ M.E then
    @Classical.choose α (fun x ↦ x ∈ matroidComponent M e) ⟨e, mem_matroidComponent_self he⟩
  else e

/-- Whenever `M.CircuitRel e₁ e₂`, `compRep M e₁ = compRep M e₂`. -/
theorem compRep_eq_of_circuitRel {α : Type*} {M : Matroid α} [Finitary M] {e₁ e₂ : α}
    (hrel : M.CircuitRel e₁ e₂) : compRep M e₁ = compRep M e₂ := by
  classical
  have he₁ : e₁ ∈ M.E := hrel.mem_ground_left
  have he₂ : e₂ ∈ M.E := hrel.mem_ground_right
  have hcomp : matroidComponent M e₁ = matroidComponent M e₂ := by
    rcases matroidComponent_eq_or_disjoint M e₁ e₂ with h | hdj
    · exact h
    · exact absurd ⟨he₂, hrel⟩ (hdj.notMem_of_mem_right (mem_matroidComponent_self he₂))
  dsimp [compRep]
  rw [dite_eq_left he₁, dite_eq_left he₂]
  congr 1; exact funext fun x ↦ propext (by rw [hcomp])

/-- `compRep M e ∈ matroidComponent M e` whenever `e ∈ M.E`. -/
theorem compRep_mem_matroidComponent {α : Type*} {M : Matroid α} {e : α} (he : e ∈ M.E) :
    compRep M e ∈ matroidComponent M e := by
  classical
  dsimp [compRep]
  rw [dite_eq_left he]
  exact Classical.choose_spec (⟨e, mem_matroidComponent_self he⟩ : (matroidComponent M e).Nonempty)

/-- Componentwise shifted labeling `ℓ'(e) = ℓ(e) - ℓ(compRep M e)`. -/
noncomputable def shiftedLabel {α G : Type*} [Sub G] (M : Matroid α) (ℓ : α → G) (e : α) : G :=
  ℓ e - ℓ (compRep M e)

/-- Componentwise shifted forbidden set `F' = {g - Δ_comp | g ∈ F}` where
`Δ_comp = ∑_{K} M.rk K • ℓ(rep_K)`. -/
noncomputable def shiftedForbidden {α G : Type*} [AddCommGroup G] (M : Matroid α) [M.Finite]
    (ℓ : α → G) (F : Set G) : Set G :=
  let _ := Classical.propDecidable
  let comps : Finset (Set α) := (M.ground_finite.image (matroidComponent M)).toFinset
  (fun g ↦ g - ∑ K ∈ comps,
    if hK : ∃ e ∈ M.E, matroidComponent M e = K then
      M.rk K • ℓ (compRep M hK.choose)
    else 0) '' F

private lemma setSum_biUnion_pairwiseDisjoint {α G : Type*} [AddCommMonoid G] (f : α → G)
    {B : Set α} (hB : B.Finite) (s : Finset (Set α))
    (hdj : (s : Set (Set α)).PairwiseDisjoint (fun K ↦ B ∩ K)) :
    setSum f (⋃ K ∈ s, B ∩ K) = ∑ K ∈ s, setSum f (B ∩ K) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert K s hKs ih =>
    have hfin_K : (B ∩ K).Finite := hB.inter_of_left K
    have hfin_s : (⋃ L ∈ s, B ∩ L).Finite := s.finite_toSet.biUnion fun _ _ ↦ hB.inter_of_left _
    have hdj_K : Disjoint (B ∩ K) (⋃ L ∈ s, B ∩ L) :=
      disjoint_iUnion₂_right.mpr fun L hL ↦ hdj (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hL)) (fun heq ↦ hKs (heq ▸ hL))
    rw [Finset.set_biUnion_insert, setSum_union_disjoint _ hfin_K hfin_s hdj_K,
      Finset.sum_insert hKs, ih (hdj.subset (Finset.subset_insert K s))]

/-- For any base `B` of a finite matroid `M`, the sum of `ℓ (compRep M e)` over `e ∈ B` depends
only on `M` and `ℓ` (not on `B`). -/
private lemma setSum_compRep_eq_compShift {α G : Type*} [AddCommGroup G] (M : Matroid α)
    [M.Finite] (ℓ : α → G) {B : Set α} (hB : M.IsBase B) :
    setSum (fun e ↦ ℓ (compRep M e)) B =
      let _ := Classical.propDecidable
      ∑ K ∈ (M.ground_finite.image (matroidComponent M)).toFinset,
        if hK : ∃ e ∈ M.E, matroidComponent M e = K then
          M.rk K • ℓ (compRep M hK.choose)
        else 0 := by
  classical
  let comps : Finset (Set α) := (M.ground_finite.image (matroidComponent M)).toFinset
  have hB_fin : B.Finite := hB.finite
  have hpart : (⋃ K ∈ comps, B ∩ K) = B := by
    ext e; simp only [comps, mem_iUnion, Finite.mem_toFinset, mem_image, mem_inter_iff]
    refine ⟨fun ⟨_, _, heB, _⟩ ↦ heB, fun heB ↦ ?_⟩
    exact ⟨matroidComponent M e, ⟨e, hB.subset_ground heB, rfl⟩, heB,
      mem_matroidComponent_self (hB.subset_ground heB)⟩
  have hdj_comps : (comps : Set (Set α)).PairwiseDisjoint (fun K ↦ B ∩ K) := by
    intro K₁ hK₁ K₂ hK₂ hne
    rw [Finset.mem_coe, Finite.mem_toFinset, mem_image] at hK₁ hK₂
    obtain ⟨e₁, _, rfl⟩ := hK₁
    obtain ⟨e₂, _, rfl⟩ := hK₂
    rcases matroidComponent_eq_or_disjoint M e₁ e₂ with heq | hdj
    · exact (hne heq).elim
    · exact Disjoint.mono inter_subset_right inter_subset_right hdj
  rw [← hpart, setSum_biUnion_pairwiseDisjoint _ hB_fin comps hdj_comps]
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  have hK' : ∃ e ∈ M.E, matroidComponent M e = K := by
    rw [Finite.mem_toFinset, mem_image] at hK; exact hK
  rw [dite_eq_left hK']
  let e₀ := hK'.choose
  have hK_eq : K = matroidComponent M e₀ := hK'.choose_spec.2.symm
  have hconst : ∀ x ∈ B ∩ K, ℓ (compRep M x) = ℓ (compRep M e₀) := fun x ⟨_, hxK⟩ ↦ by
    have hx_comp : x ∈ matroidComponent M e₀ := hK_eq ▸ hxK
    rw [compRep_eq_of_circuitRel hx_comp.2]
  have hrk : (B ∩ K).ncard = M.rk K := by
    rw [hK_eq, ncard_inter_matroidComponent_eq_rk hB e₀]
  rw [setSum_congr rfl hconst, setSum_eq_sum_toFinset _ (hB_fin.inter_of_left K),
    Finset.sum_const, ← ncard_eq_toFinset_card _ (hB_fin.inter_of_left K), hrk]

/-- `B` is `F`-avoiding under `ℓ` if and only if `B` is `(shiftedForbidden M ℓ F)`-avoiding under
`shiftedLabel M ℓ`. -/
theorem isAvoidingBase_shiftedLabel_iff {α G : Type*} [AddCommGroup G] {M : Matroid α}
    [M.Finite] {ℓ : α → G} {F : Set G} {B : Set α} :
    IsAvoidingBase M ℓ F B ↔
      IsAvoidingBase M (shiftedLabel M ℓ) (shiftedForbidden M ℓ F) B := by
  classical
  refine ⟨fun ⟨hB, hB_av⟩ ↦ ⟨hB, ?_⟩, fun ⟨hB, hB_av⟩ ↦ ⟨hB, ?_⟩⟩
  · rintro ⟨g, hgF, hgeq⟩
    apply hB_av
    have hshift :
        setSum (shiftedLabel M ℓ) B = setSum ℓ B - setSum (fun e ↦ ℓ (compRep M e)) B := by
      have hB_fin : B.Finite := hB.finite
      rw [setSum_eq_sum_toFinset _ hB_fin, setSum_eq_sum_toFinset _ hB_fin,
        setSum_eq_sum_toFinset _ hB_fin, ← Finset.sum_sub_distrib]
      rfl
    rw [hshift, ← setSum_compRep_eq_compShift M ℓ hB] at hgeq
    exact (sub_left_inj.mp hgeq) ▸ hgF
  · intro hB_F
    apply hB_av
    refine ⟨setSum ℓ B, hB_F, ?_⟩
    have hshift :
        setSum (shiftedLabel M ℓ) B = setSum ℓ B - setSum (fun e ↦ ℓ (compRep M e)) B := by
      have hB_fin : B.Finite := hB.finite
      rw [setSum_eq_sum_toFinset _ hB_fin, setSum_eq_sum_toFinset _ hB_fin,
        setSum_eq_sum_toFinset _ hB_fin, ← Finset.sum_sub_distrib]
      rfl
    rw [hshift, setSum_compRep_eq_compShift M ℓ hB]

/-- Cardinality of `shiftedForbidden M ℓ F` equals `F.ncard`. -/
theorem ncard_shiftedForbidden {α G : Type*} [AddCommGroup G] (M : Matroid α) [M.Finite]
    (ℓ : α → G) (F : Set G) :
    (shiftedForbidden M ℓ F).ncard = F.ncard := by
  classical
  rw [shiftedForbidden]
  exact ncard_image_of_injective F (fun _ _ h ↦ sub_left_inj.mp h)

/-- When no component contains elements with label difference outside `diffLabels F`,
`shiftedLabel M ℓ` takes values strictly inside `diffLabels F`. -/
theorem shiftedLabel_mem_diffLabels_of_forall {α G : Type*} [AddCommGroup G] {M : Matroid α}
    {ℓ : α → G} {F : Set G}
    (hall : ∀ e ∈ M.E, ∀ e' ∈ M.E, M.CircuitRel e e' → ℓ e - ℓ e' ∈ diffLabels F)
    {e : α} (he : e ∈ M.E) :
    shiftedLabel M ℓ e ∈ diffLabels F := by
  have hcomp := compRep_mem_matroidComponent he
  exact hall e he (compRep M e) hcomp.1 hcomp.2

/-- **Unweighted FPT algorithm**: given `(M, ℓ, F)` with `M` finite, checks whether some component
of `M` contains elements `e, e'` with `ℓ e - ℓ e' ∉ diffLabels F`; if so, returns an `F`-avoiding
base obtained from the fundamental-circuit exchange `exists_isBase_exchange_of_circuitRel`;
otherwise shifts labels componentwise into `diffLabels F` and runs `signatureEnumSolve` with
`Λ = diffLabels F` and `d = F.ncard`. -/
noncomputable def unweightedFPT {α G : Type*} [AddCommGroup G] (M : Matroid α) [M.Finite]
    (ℓ : α → G) (F : Set G) : Option (Set α) :=
  let _ := Classical.propDecidable
  if F.Nonempty then
    if hpair : ∃ e ∈ M.E, ∃ e' ∈ M.E, M.CircuitRel e e' ∧ ℓ e - ℓ e' ∉ diffLabels F then
      let e := hpair.choose
      let e' := hpair.choose_spec.2.choose
      have hrel : M.CircuitRel e e' := hpair.choose_spec.2.choose_spec.2.1
      have hnot : ℓ e - ℓ e' ∉ diffLabels F := hpair.choose_spec.2.choose_spec.2.2
      some (exists_avoidingBase_of_diffLabels_notMem hrel hnot).choose
    else
      let A := M.exists_isBase.choose
      signatureEnumSolve M (shiftedLabel M ℓ) (fun _ ↦ 0) (shiftedForbidden M ℓ F)
        (diffLabels F) A F.ncard
  else
    some M.exists_isBase.choose

/-- **Correctness of `unweightedFPT`**: `unweightedFPT M ℓ F` returns `some B` with
`IsAvoidingBase M ℓ F B` if an `F`-avoiding base exists, and returns `none` if and only if no
`F`-avoiding base exists. -/
theorem unweightedFPT_correct {α G : Type*} [AddCommGroup G] (M : Matroid α) [M.Finite]
    (ℓ : α → G) {F : Set G} (hF : F.Finite) :
    (∀ B, unweightedFPT M ℓ F = some B → IsAvoidingBase M ℓ F B) ∧
      (unweightedFPT M ℓ F = none ↔ ¬ ∃ B, IsAvoidingBase M ℓ F B) := by
  classical
  unfold unweightedFPT
  split_ifs with hFne hpair
  · have hrel := hpair.choose_spec.2.choose_spec.2.1
    have hnot := hpair.choose_spec.2.choose_spec.2.2
    have hex : ∃ B, IsAvoidingBase M ℓ F B := exists_avoidingBase_of_diffLabels_notMem hrel hnot
    constructor
    · intro B hB
      rw [← Option.some.inj hB]
      exact (exists_avoidingBase_of_diffLabels_notMem hrel hnot).choose_spec
    · exact ⟨fun h ↦ (by cases h), fun hnot' ↦ absurd hex hnot'⟩
  · have hall : ∀ e ∈ M.E, ∀ e' ∈ M.E, M.CircuitRel e e' → ℓ e - ℓ e' ∈ diffLabels F := by
      intro e he e' he' hrel; by_contra hnot; exact hpair ⟨e, he, e', he', hrel, hnot⟩
    let A := M.exists_isBase.choose
    have hA : M.IsBase A := M.exists_isBase.choose_spec
    have hD_fin : (diffLabels F).Finite := (ncard_diffLabels_le hF).1
    have hrange_iff : ∀ B, IsAvoidingBase M (shiftedLabel M ℓ) (shiftedForbidden M ℓ F) B ∧
        baseDist A B ≤ F.ncard →
        B ∈ signatureSearchRange M (shiftedLabel M ℓ) (shiftedForbidden M ℓ F)
          (diffLabels F) A F.ncard := fun B ⟨hB_av, hdist⟩ ↦ by
      refine ⟨hB_av, ?_, ?_⟩
      · rintro _ ⟨e, he_symm, rfl⟩
        have heE : e ∈ M.E := by
          rcases he_symm with ⟨heA, _⟩ | ⟨heB, _⟩
          · exact hA.subset_ground heA
          · exact hB_av.1.subset_ground heB
        exact shiftedLabel_mem_diffLabels_of_forall hall heE
      · exact (sigDiff_le_two_mul_baseDist (shiftedLabel M ℓ) hA hB_av.1).trans
          (Nat.mul_le_mul_left 2 hdist)
    refine ⟨fun B hB ↦ ?_, ?_⟩
    · obtain ⟨hB_mem, -⟩ := signatureEnumSolve_some hD_fin hA hB
      exact isAvoidingBase_shiftedLabel_iff.mpr hB_mem.1
    · rw [signatureEnumSolve_none_iff hD_fin hA]
      constructor
      · rintro hemp ⟨B₀, hB₀⟩
        have hB₀' : ∃ B', IsAvoidingBase M (shiftedLabel M ℓ) (shiftedForbidden M ℓ F) B' :=
          ⟨B₀, isAvoidingBase_shiftedLabel_iff.mp hB₀⟩
        have hF'_fin : (shiftedForbidden M ℓ F).Finite := hF.image _
        obtain ⟨B, hB_av, hdist⟩ := unweighted_proximity M hF'_fin (shiftedLabel M ℓ) hA hB₀'
        rw [ncard_shiftedForbidden M ℓ F] at hdist
        have hmem := hrange_iff B ⟨hB_av, hdist⟩
        rw [hemp] at hmem; exact hmem
      · intro hnot
        ext B
        simp only [mem_empty_iff_false, iff_false]
        intro hB_mem
        exact hnot ⟨B, isAvoidingBase_shiftedLabel_iff.mpr hB_mem.1⟩
  · have hF_emp : F = ∅ := Set.not_nonempty_iff_eq_empty.mp hFne
    constructor
    · intro B hB
      rw [← Option.some.inj hB]
      exact ⟨M.exists_isBase.choose_spec, by simp [hF_emp]⟩
    · exact ⟨fun h ↦ (by cases h),
        fun hnot ↦ absurd ⟨M.exists_isBase.choose, M.exists_isBase.choose_spec, by simp [hF_emp]⟩
          hnot⟩

/-- Convenient `isSome` corollary for `unweightedFPT`: `unweightedFPT M ℓ F` returns `some B`
with `IsAvoidingBase M ℓ F B` whenever an `F`-avoiding base exists. -/
theorem unweightedFPT_exists_some {α G : Type*} [AddCommGroup G] (M : Matroid α) [M.Finite]
    (ℓ : α → G) {F : Set G} (hF : F.Finite) (hex : ∃ B, IsAvoidingBase M ℓ F B) :
    ∃ B, unweightedFPT M ℓ F = some B ∧ IsAvoidingBase M ℓ F B := by
  obtain ⟨hsome, hnone⟩ := unweightedFPT_correct M ℓ hF
  cases hres : unweightedFPT M ℓ F with
  | none => exact (hnone.mp hres hex).elim
  | some B => exact ⟨B, rfl, hsome B hres⟩

end Papers.arxiv_2610_32798
