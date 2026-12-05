module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeow Meng Chee, "A $G$-Invariant
   Erdős--Hanani Theorem with Applications to Optical Orthogonal and Constant-Weight Codes",
   arXiv:2610.10973, https://arxiv.org/abs/2610.10973. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10973.SeparationParameters
import Mathlib.Tactic.Positivity
import Papers.arxiv_2610_10973.OrbitHypergraph

/-!
# Transversals and `ℤ_T`-Invariant Group Divisible Packings

Formalizes transversal subsets (`IsTransversal`), transversal `j`-subsets (`transversalPowerset`),
group divisible `t`-packings (`IsGroupDivisibleTPacking`), the second-coordinate cyclic shift
subgroup (`secondCoordShiftHom`, `secondCoordShiftGroup`), the `ℤ_T`-invariant packing number
(`gdPackingNum`), uniform asymptotic optimality, the disjoint-shift transversal characterization,
and `ZMod 3 × ZMod 3` witnesses. All definitions, exact counts, upper bounds, and witnesses are
proved under standard Lean axioms; `gdPackingNum_ge_uniform` and `gdPackingNum_zmod_ge_uniform`
rely on Kahn's asymptotic chromatic index pillar via `le_freeInvariantPackingNumOn_of_restricted`.

## Source correspondence
- `G-invariant.tex` (`arXiv:2610.10973`), Section 5.3 (`sec:gd`):
  transversals, group divisible `t`-packings, `\eqref{eq:gd-bound}`, Theorem 19 (`thm:gd`), and
  the disjoint-shift transversal characterization.

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2610_10973
open Finset MulAction
open scoped Finset Pointwise Multiplicative

/-! ### 1. Transversals and Group Divisible Packings -/

section Transversals
variable {I J : Type*}

/-- A subset `S ⊆ I × J` is a *transversal* if it has at most one point per first coordinate. -/
@[expose] def IsTransversal (S : Finset (I × J)) : Prop :=
  ∀ ⦃p⦄, p ∈ S → ∀ ⦃q⦄, q ∈ S → p.1 = q.1 → p.2 = q.2
lemma isTransversal_def (S : Finset (I × J)) :
    IsTransversal S = (∀ ⦃p⦄, p ∈ S → ∀ ⦃q⦄, q ∈ S → p.1 = q.1 → p.2 = q.2) := rfl
@[simp, grind =] lemma isTransversal_iff {S : Finset (I × J)} :
    IsTransversal S ↔ ∀ ⦃p⦄, p ∈ S → ∀ ⦃q⦄, q ∈ S → p.1 = q.1 → p.2 = q.2 := Iff.rfl
theorem isTransversal_iff_injOn_fst {S : Finset (I × J)} :
    IsTransversal S ↔ (S : Set (I × J)).InjOn Prod.fst :=
  ⟨fun h _ hp _ hq hf ↦ Prod.ext hf (h hp hq hf),
    fun h _ hp _ hq hf ↦ congrArg Prod.snd (h hp hq hf)⟩
instance instDecidableIsTransversal [DecidableEq I] [DecidableEq J] (S : Finset (I × J)) :
    Decidable (IsTransversal S) :=
  decidable_of_iff (∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p.2 = q.2)
    ⟨fun h _ hp _ hq ↦ h _ hp _ hq, fun h _ hp _ hq ↦ h hp hq⟩
lemma isTransversal_empty : IsTransversal (∅ : Finset (I × J)) :=
  fun _ h ↦ False.elim (notMem_empty _ h)
lemma isTransversal_singleton (p : I × J) : IsTransversal ({p} : Finset (I × J)) :=
  fun _ hp _ hq _ ↦ by rw [mem_singleton] at hp hq; rw [hp, hq]
lemma IsTransversal.subset {S₁ S₂ : Finset (I × J)} (hS₂ : IsTransversal S₂)
    (hsub : S₁ ⊆ S₂) : IsTransversal S₁ := fun _ hp _ hq hf ↦ hS₂ (hsub hp) (hsub hq) hf
theorem card_le_card_of_isTransversal [Fintype I] {S : Finset (I × J)} (hS : IsTransversal S) :
    #S ≤ Fintype.card I := by
  simpa using Fintype.card_le_of_injective (fun x : S ↦ x.1.1)
    fun x y hxy ↦ Subtype.ext (Prod.ext hxy (hS x.2 y.2 hxy))
lemma IsTransversal.card_image_fst [DecidableEq I] {S : Finset (I × J)} (hS : IsTransversal S) :
    #(S.image Prod.fst) = #S := card_image_of_injOn (isTransversal_iff_injOn_fst.mp hS)

/-- The family `transversalPowerset I J j` of transversal `j`-subsets of `I × J`. -/
def transversalPowerset (I J : Type*) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (j : ℕ) : Finset (Finset (I × J)) :=
  ((univ : Finset (I × J)).powersetCard j).filter (fun S ↦ IsTransversal S)
lemma transversalPowerset_def (I J : Type*) [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (j : ℕ) : transversalPowerset I J j =
      ((univ : Finset (I × J)).powersetCard j).filter (fun S ↦ IsTransversal S) := by rfl
@[simp, grind =] lemma mem_transversalPowerset_iff [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] {j : ℕ} {S : Finset (I × J)} :
    S ∈ transversalPowerset I J j ↔ #S = j ∧ IsTransversal S := by
  rw [transversalPowerset_def, mem_filter, mem_powersetCard]
  exact ⟨fun ⟨⟨_, hc⟩, hT⟩ ↦ ⟨hc, hT⟩, fun ⟨hc, hT⟩ ↦ ⟨⟨subset_univ _, hc⟩, hT⟩⟩

/-- Exact cardinality `#(transversalPowerset I J j) = card I choose j * (card J) ^ j`. -/
theorem card_transversalPowerset (I J : Type*) [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (j : ℕ) :
    #(transversalPowerset I J j) = (Fintype.card I).choose j * (Fintype.card J) ^ j := by
  classical
  have hmaps : ∀ S ∈ transversalPowerset I J j,
      S.image Prod.fst ∈ (univ : Finset I).powersetCard j := fun S hS ↦ by
    rw [mem_transversalPowerset_iff] at hS
    exact mem_powersetCard.mpr ⟨subset_univ _, hS.2.card_image_fst.trans hS.1⟩
  have hfib : ∀ A ∈ (univ : Finset I).powersetCard j,
      #((transversalPowerset I J j).filter (fun S ↦ S.image Prod.fst = A)) =
        (Fintype.card J) ^ j := fun A hA ↦ by
    have hAc : #A = j := (mem_powersetCard.mp hA).2
    rw [← show #((univ : Finset (↥A → J))) = (Fintype.card J) ^ j by
      rw [card_univ, Fintype.card_fun, Fintype.card_coe, hAc]]
    symm; refine card_bij (fun g _ ↦ A.attach.image (fun x ↦ (x.1, g x))) ?_ ?_ ?_
    · intro g _; refine mem_filter.mpr ⟨mem_transversalPowerset_iff.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [card_image_of_injective _ fun _ _ h ↦ Subtype.ext (congrArg Prod.fst h), card_attach,
          hAc]
      · intro _ hp _ hq hf; rcases mem_image.mp hp with ⟨x, -, rfl⟩
        rcases mem_image.mp hq with ⟨y, -, rfl⟩; exact congrArg g (Subtype.ext hf)
      · rw [Finset.image_image]; ext i; simp only [Function.comp_apply, mem_image, mem_attach,
          true_and]; exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun hi ↦ ⟨⟨i, hi⟩, rfl⟩⟩
    · intro g₁ _ g₂ _ heq; funext x
      rcases mem_image.mp (heq ▸ mem_image_of_mem (fun y : ↥A ↦ (y.1, g₁ y)) (mem_attach A x))
        with ⟨y, -, hy⟩
      obtain rfl : y = x := Subtype.ext (congrArg Prod.fst hy); exact (congrArg Prod.snd hy).symm
    · intro S hS; rw [mem_filter, mem_transversalPowerset_iff] at hS
      obtain ⟨⟨-, hST⟩, hSimg⟩ := hS
      have hex : ∀ x : ↥A, ∃ p ∈ S, p.1 = x.1 := fun x ↦ mem_image.mp (hSimg.symm ▸ x.2)
      refine ⟨fun x ↦ (hex x).choose.2, mem_univ _, ?_⟩
      ext ⟨i, b⟩; simp only [mem_image, mem_attach, true_and, Prod.mk.injEq]
      refine ⟨fun ⟨x, hxi, hxb⟩ ↦ ?_, fun hib ↦ ?_⟩
      · have hs := (hex x).choose_spec
        exact (show (i, b) = (hex x).choose from Prod.ext (hxi.symm.trans hs.2.symm) hxb.symm) ▸
          hs.1
      · have hiA : i ∈ A := hSimg ▸ mem_image_of_mem Prod.fst hib
        exact ⟨⟨i, hiA⟩, rfl, hST (hex ⟨i, hiA⟩).choose_spec.1 hib (hex ⟨i, hiA⟩).choose_spec.2⟩
  exact (card_eq_sum_card_fiberwise hmaps).trans (by
    rw [sum_congr rfl hfib, sum_const, card_powersetCard, card_univ, smul_eq_mul])

/-- Exact count of transversal `k`-subsets of `I × J` containing `U` when `#U ≤ k`. -/
theorem card_filter_transversalPowerset_subset [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] (U : Finset (I × J)) (k : ℕ) (hUk : #U ≤ k) :
    #((transversalPowerset I J k).filter (U ⊆ ·)) = if IsTransversal U then
      (Fintype.card I - #U).choose (k - #U) * (Fintype.card J) ^ (k - #U) else 0 := by
  classical
  split_ifs with hU
  · let A₀ : Finset I := U.image Prod.fst; let I' := {i : I // i ∉ A₀}
    have hI'card : Fintype.card I' = Fintype.card I - #U := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, hU.card_image_fst]
    let emb : I' × J ↪ I × J := ⟨fun p ↦ (p.1.1, p.2), fun p q h ↦ Prod.ext
      (Subtype.ext (by simpa using congrArg Prod.fst h)) (by simpa using congrArg Prod.snd h)⟩
    have hdisj : ∀ T : Finset (I' × J), Disjoint U (T.map emb) := fun T ↦
      disjoint_left.mpr fun p hpU hpT ↦ by
        rcases mem_map.mp hpT with ⟨q, -, rfl⟩; exact q.1.2 (mem_image_of_mem Prod.fst hpU)
    rw [← hI'card, ← card_transversalPowerset I' J (k - #U)]
    symm; refine card_bij (fun T _ ↦ U ∪ T.map emb) ?_ ?_ ?_
    · intro T hT; rw [mem_transversalPowerset_iff] at hT
      refine mem_filter.mpr ⟨mem_transversalPowerset_iff.mpr ⟨by
        rw [card_union_of_disjoint (hdisj T), card_map, hT.1]; omega, fun p hp q hq hfst ↦ ?_⟩,
        subset_union_left⟩
      rcases mem_union.mp hp with hpU | hpT <;> rcases mem_union.mp hq with hqU | hqT
      · exact hU hpU hqU hfst
      · rcases mem_map.mp hqT with ⟨r, -, rfl⟩
        exact False.elim (r.1.2 ((show p.1 = r.1.1 from hfst) ▸ mem_image_of_mem Prod.fst hpU))
      · rcases mem_map.mp hpT with ⟨r, -, rfl⟩
        exact False.elim (r.1.2 ((show q.1 = r.1.1 from hfst.symm) ▸ mem_image_of_mem Prod.fst hqU))
      · rcases mem_map.mp hpT with ⟨r₁, hr₁, rfl⟩; rcases mem_map.mp hqT with ⟨r₂, hr₂, rfl⟩
        exact hT.2 hr₁ hr₂ (Subtype.ext hfst)
    · intro T₁ _ T₂ _ heq; exact map_injective emb (by
        rw [← union_sdiff_cancel_left (hdisj T₁), heq, union_sdiff_cancel_left (hdisj T₂)])
    · intro S hS; rw [mem_filter, mem_transversalPowerset_iff] at hS
      rcases hS with ⟨⟨hScard, hStr⟩, hUS⟩
      let T : Finset (I' × J) := univ.filter (fun p : I' × J ↦ (p.1.1, p.2) ∈ S \ U)
      have hTmap : T.map emb = S \ U := by
        ext ⟨i, j⟩; simp only [mem_map, mem_filter, mem_univ, true_and, emb, T]
        refine ⟨fun ⟨p, hp, hpeq⟩ ↦ hpeq ▸ hp, fun hij ↦ ⟨(⟨i, fun hiA ↦ ?_⟩, j), hij, rfl⟩⟩
        rcases mem_image.mp hiA with ⟨q, hqU, hqi⟩
        exact (mem_sdiff.mp hij).2
          ((Prod.ext hqi (hStr (hUS hqU) (mem_sdiff.mp hij).1 hqi) : q = (i, j)) ▸ hqU)
      exact ⟨T, mem_transversalPowerset_iff.mpr ⟨by
        rw [← card_map emb, hTmap, card_sdiff_of_subset hUS, hScard], fun p hp q hq hfst ↦ by
        rw [mem_filter] at hp hq
        exact hStr (mem_sdiff.mp hp.2).1 (mem_sdiff.mp hq.2).1 (congrArg Subtype.val hfst)⟩,
        by rw [hTmap, union_sdiff_of_subset hUS]⟩
  · rw [card_eq_zero, eq_empty_iff_forall_notMem]; intro S hS
    rw [mem_filter, mem_transversalPowerset_iff] at hS; exact hU (hS.1.2.subset hS.2)

lemma filter_transversalPowerset_subset_eq_empty [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] {U : Finset (I × J)} {k : ℕ} (h : ¬ IsTransversal U ∨ k < #U) :
    (transversalPowerset I J k).filter (U ⊆ ·) = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro S hS; rw [mem_filter, mem_transversalPowerset_iff] at hS
  exact h.elim (fun hU ↦ hU (hS.1.2.subset hS.2)) fun _ ↦ by have := card_le_card hS.2; omega
end Transversals

section GroupDivisiblePackingDefs
/-- A family `B` is a *group divisible `t`-packing* on `I × J` with block size `k` if every block
is a transversal of size `k` and every transversal `t`-subset lies in at most one block. -/
def IsGroupDivisibleTPacking (I J : Type*) [Fintype I] [Fintype J] (k t : ℕ)
    (B : Finset (Finset (I × J))) : Prop :=
  (∀ β ∈ B, #β = k ∧ IsTransversal β) ∧
    ∀ U ∈ @transversalPowerset I J _ _ (Classical.decEq I) (Classical.decEq J) t,
      (@Finset.filter _ (U ⊆ ·) (Classical.decPred _) B).card ≤ 1
lemma isGroupDivisibleTPacking_def (I J : Type*) [Fintype I] [Fintype J] (k t : ℕ)
    (B : Finset (Finset (I × J))) : IsGroupDivisibleTPacking I J k t B ↔
      (∀ β ∈ B, #β = k ∧ IsTransversal β) ∧
        ∀ U ∈ @transversalPowerset I J _ _ (Classical.decEq I) (Classical.decEq J) t,
          (@Finset.filter _ (U ⊆ ·) (Classical.decPred _) B).card ≤ 1 := by rfl
@[simp, grind =] lemma isGroupDivisibleTPacking_iff {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {k t : ℕ} {B : Finset (Finset (I × J))} :
    IsGroupDivisibleTPacking I J k t B ↔ (∀ β ∈ B, #β = k ∧ IsTransversal β) ∧
      ∀ U : Finset (I × J), #U = t → IsTransversal U → #(B.filter (U ⊆ ·)) ≤ 1 := by
  rw [isGroupDivisibleTPacking_def]
  refine and_congr_right fun _ ↦ ⟨fun h U hUc hUT ↦ ?_, fun h U hU ↦ ?_⟩
  · convert h U ((@mem_transversalPowerset_iff I J _ _ (Classical.decEq I)
      (Classical.decEq J) t U).mpr ⟨hUc, hUT⟩)
  · have hU' := (@mem_transversalPowerset_iff I J _ _ (Classical.decEq I)
      (Classical.decEq J) t U).mp hU; convert h U hU'.1 hU'.2
lemma isGroupDivisibleTPacking_empty (I J : Type*) [Fintype I] [Fintype J] (k t : ℕ) :
    IsGroupDivisibleTPacking I J k t (∅ : Finset (Finset (I × J))) := by
  classical
  exact isGroupDivisibleTPacking_iff.mpr
    ⟨fun _ h ↦ False.elim (notMem_empty _ h), fun _ _ _ ↦ by simp⟩

variable {I J : Type*} [Fintype I] [Fintype J] {k t : ℕ} {B : Finset (Finset (I × J))}

lemma IsGroupDivisibleTPacking.card_block (hB : IsGroupDivisibleTPacking I J k t B)
    {β : Finset (I × J)} (hβ : β ∈ B) : #β = k :=
  ((isGroupDivisibleTPacking_def I J k t B).mp hB).1 β hβ |>.1
lemma IsGroupDivisibleTPacking.isTransversal (hB : IsGroupDivisibleTPacking I J k t B)
    {β : Finset (I × J)} (hβ : β ∈ B) : IsTransversal β :=
  ((isGroupDivisibleTPacking_def I J k t B).mp hB).1 β hβ |>.2
lemma IsGroupDivisibleTPacking.card_filter_subset_le [DecidableEq I] [DecidableEq J]
    (hB : IsGroupDivisibleTPacking I J k t B) {U : Finset (I × J)} (hUc : #U = t)
    (hUT : IsTransversal U) : #(B.filter (U ⊆ ·)) ≤ 1 :=
  (isGroupDivisibleTPacking_iff.mp hB).2 U hUc hUT
lemma IsGroupDivisibleTPacking.subset {B' : Finset (Finset (I × J))}
    (hB : IsGroupDivisibleTPacking I J k t B) (hsub : B' ⊆ B) :
    IsGroupDivisibleTPacking I J k t B' := by
  classical
  exact isGroupDivisibleTPacking_iff.mpr
    ⟨fun _ hβ ↦ ⟨hB.card_block (hsub hβ), hB.isTransversal (hsub hβ)⟩, fun U hUc hUT ↦
      (card_le_card (filter_subset_filter (U ⊆ ·) hsub)).trans (hB.card_filter_subset_le hUc hUT)⟩

theorem isGroupDivisibleTPacking_iff_isTPacking : IsGroupDivisibleTPacking I J k t B ↔
    B.IsTPacking t (Fintype.card I * Fintype.card J) k ∧ ∀ β ∈ B, IsTransversal β := by
  classical
  rw [isGroupDivisibleTPacking_iff, isTPacking_iff]
  refine ⟨?_, fun ⟨hP, htr⟩ ↦ ⟨fun β hβ ↦ ⟨hP.2.1 β hβ, htr β hβ⟩, fun U hUc _ ↦ hP.2.2 U hUc⟩⟩
  rintro ⟨hblk, hcov⟩; refine ⟨⟨Fintype.card_prod I J, fun β hβ ↦ (hblk β hβ).1, fun U hUc ↦ ?_⟩,
    fun β hβ ↦ (hblk β hβ).2⟩
  by_cases hUT : IsTransversal U
  · exact hcov U hUc hUT
  · rw [show B.filter (U ⊆ ·) = ∅ from eq_empty_iff_forall_notMem.mpr fun β hβ ↦ by
      rw [mem_filter] at hβ; exact hUT ((hblk β hβ.1).2.subset hβ.2), card_empty]; omega
lemma IsGroupDivisibleTPacking.isTPacking (hB : IsGroupDivisibleTPacking I J k t B) :
    B.IsTPacking t (Fintype.card I * Fintype.card J) k :=
  (isGroupDivisibleTPacking_iff_isTPacking.mp hB).1
theorem IsGroupDivisibleTPacking.card_inter_lt_of_ne [DecidableEq I] [DecidableEq J]
    (hB : IsGroupDivisibleTPacking I J k t B) {β₁ β₂ : Finset (I × J)}
    (h₁ : β₁ ∈ B) (h₂ : β₂ ∈ B) (hne : β₁ ≠ β₂) : #(β₁ ∩ β₂) < t :=
  hB.isTPacking.card_inter_lt_of_ne h₁ h₂ hne
theorem isGroupDivisibleTPacking_iff_pairwise_inter_card_lt [DecidableEq I] [DecidableEq J] :
    IsGroupDivisibleTPacking I J k t B ↔ (∀ β ∈ B, #β = k ∧ IsTransversal β) ∧
      (B : Set (Finset (I × J))).Pairwise fun β₁ β₂ ↦ #(β₁ ∩ β₂) < t := by
  rw [isGroupDivisibleTPacking_iff_isTPacking, isTPacking_iff_pairwise_inter_card_lt]
  exact ⟨fun ⟨⟨_, hblk, hpair⟩, htr⟩ ↦ ⟨fun β hβ ↦ ⟨hblk β hβ, htr β hβ⟩, hpair⟩,
    fun ⟨hblk, hpair⟩ ↦ ⟨⟨Fintype.card_prod I J, fun β hβ ↦ (hblk β hβ).1, hpair⟩,
      fun β hβ ↦ (hblk β hβ).2⟩⟩

/-- Binomial packing bound for group divisible `t`-packings. -/
theorem IsGroupDivisibleTPacking.card_mul_choose_le (hB : IsGroupDivisibleTPacking I J k t B) :
    #B * k.choose t ≤ (Fintype.card I).choose t * (Fintype.card J) ^ t := by
  classical
  let S := transversalPowerset I J t
  have hsum : ∑ U ∈ S, #(B.filter (U ⊆ ·)) = #B * k.choose t := by
    simp_rw [card_filter]; rw [sum_comm]
    calc ∑ β ∈ B, ∑ U ∈ S, (if U ⊆ β then 1 else 0)
        = ∑ β ∈ B, #(β.powersetCard t) := sum_congr rfl fun β hβ ↦ by
          rw [← card_filter]; exact congrArg card (by
            ext U; simp only [S, mem_filter, mem_transversalPowerset_iff, mem_powersetCard]
            exact ⟨fun ⟨⟨hUc, _⟩, hUβ⟩ ↦ ⟨hUβ, hUc⟩,
              fun ⟨hUβ, hUc⟩ ↦ ⟨⟨hUc, (hB.isTransversal hβ).subset hUβ⟩, hUβ⟩⟩)
      _ = #B * k.choose t := by
          rw [sum_congr rfl fun β hβ ↦ by rw [card_powersetCard, hB.card_block hβ], sum_const,
            smul_eq_mul]
  calc #B * k.choose t = ∑ U ∈ S, #(B.filter (U ⊆ ·)) := hsum.symm
    _ ≤ ∑ _U ∈ S, 1 := sum_le_sum fun U hU ↦ hB.card_filter_subset_le
        (mem_transversalPowerset_iff.mp hU).1 (mem_transversalPowerset_iff.mp hU).2
    _ = (Fintype.card I).choose t * (Fintype.card J) ^ t := by
        rw [sum_const, smul_eq_mul, mul_one, card_transversalPowerset]

/-- Real quotient packing bound for group divisible `t`-packings when `t ≤ k`. -/
theorem IsGroupDivisibleTPacking.card_le_choose_mul_pow_div
    (hB : IsGroupDivisibleTPacking I J k t B) (htk : t ≤ k) :
    (#B : ℝ) ≤ ((Fintype.card I).choose t : ℝ) * (Fintype.card J : ℝ) ^ t / (k.choose t : ℝ) :=
  (le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos htk))).mpr
    (by exact_mod_cast hB.card_mul_choose_le)
end GroupDivisiblePackingDefs

/-! ### 2. Second-Coordinate Cyclic Shift Group and `gdPackingNum` -/

section SecondCoordShift
variable (I : Type*) (T : ℕ)

/-- Homomorphism embedding `Multiplicative (ZMod T)` into `Equiv.Perm (I × ZMod T)` by
second-coordinate translation `(i, j) ↦ (i, a + j)`. -/
def secondCoordShiftHom : Multiplicative (ZMod T) →* Equiv.Perm (I × ZMod T) where
  toFun g := Equiv.prodCongr (Equiv.refl I) (Equiv.addLeft g.toAdd)
  map_one' := by ext ⟨i, j⟩ <;> simp
  map_mul' g₁ g₂ := by ext ⟨i, j⟩ <;> simp [add_assoc]
@[simp, grind =] lemma secondCoordShiftHom_apply (a : ZMod T) (p : I × ZMod T) :
    secondCoordShiftHom I T (Multiplicative.ofAdd a) p = (p.1, a + p.2) := by rfl
lemma secondCoordShiftHom_injective [Nonempty I] :
    Function.Injective (secondCoordShiftHom I T) := fun g₁ g₂ h ↦ by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have h2 : g₁.toAdd + 0 = g₂.toAdd + 0 := congrArg (fun σ ↦ (σ (i₀, 0)).2) h
  exact Multiplicative.toAdd.injective (by simpa using h2)

/-- Subgroup of `Equiv.Perm (I × ZMod T)` acting by second-coordinate translations. -/
def secondCoordShiftGroup : Subgroup (Equiv.Perm (I × ZMod T)) := (secondCoordShiftHom I T).range
lemma secondCoordShiftGroup_def :
    secondCoordShiftGroup I T = (secondCoordShiftHom I T).range := by rfl

/-- `secondCoordShiftGroup I T` acts semiregularly (`IsCancelSMul`) on `I × ZMod T`. -/
instance instIsCancelSMulSecondCoordShiftGroup :
    IsCancelSMul (secondCoordShiftGroup I T) (I × ZMod T) where
  left_cancel' g _ _ h := (g : Equiv.Perm (I × ZMod T)).injective h
  right_cancel' g₁ g₂ p h := by
    rcases g₁.2 with ⟨a₁, ha₁⟩; rcases g₂.2 with ⟨a₂, ha₂⟩
    have h1 : g₁ • p = (p.1, a₁.toAdd + p.2) := by change g₁.1 p = _; rw [← ha₁]; rfl
    have h2 : g₂ • p = (p.1, a₂.toAdd + p.2) := by change g₂.1 p = _; rw [← ha₂]; rfl
    exact Subtype.ext (ha₁.symm.trans ((Multiplicative.toAdd.injective
      (add_right_cancel (congrArg Prod.snd (h1.symm.trans (h.trans h2))))) ▸ ha₂))

instance instFiniteSecondCoordShiftGroup [NeZero T] : Finite (secondCoordShiftGroup I T) :=
  Set.finite_coe_iff.mpr (Set.finite_range (secondCoordShiftHom I T))

/-- Group isomorphism `Multiplicative (ZMod T) ≃* secondCoordShiftGroup I T` (`[Nonempty I]`). -/
noncomputable def secondCoordShiftGroupMulEquiv [Nonempty I] :
    Multiplicative (ZMod T) ≃* secondCoordShiftGroup I T :=
  MulEquiv.ofBijective (secondCoordShiftHom I T).rangeRestrict
    ⟨fun _ _ h ↦ secondCoordShiftHom_injective I T (congrArg Subtype.val h),
      fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩
@[simp, grind =] lemma secondCoordShiftGroupMulEquiv_apply [Nonempty I]
    (g : Multiplicative (ZMod T)) : ((secondCoordShiftGroupMulEquiv I T g :
      secondCoordShiftGroup I T) : Equiv.Perm (I × ZMod T)) = secondCoordShiftHom I T g := by rfl
@[simp] lemma secondCoordShiftGroupMulEquiv_smul [Nonempty I] (a : ZMod T) (p : I × ZMod T) :
    secondCoordShiftGroupMulEquiv I T (Multiplicative.ofAdd a) • p = (p.1, a + p.2) := by rfl
theorem natCard_secondCoordShiftGroup [Nonempty I] [NeZero T] :
    Nat.card (secondCoordShiftGroup I T) = T := by
  rw [← Nat.card_congr (secondCoordShiftGroupMulEquiv I T).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_multiplicative, ZMod.card]

private lemma secondCoordShiftGroup_smul_eq {I : Type*} {T : ℕ} (g : secondCoordShiftGroup I T) :
    ∃ a : ZMod T, ∀ p : I × ZMod T, g • p = (p.1, a + p.2) := by
  rcases g.2 with ⟨a, ha⟩; exact ⟨a.toAdd, fun p ↦ by change g.1 p = _; rw [← ha]; rfl⟩
end SecondCoordShift

section TransversalGroupAction
variable {I : Type*} {T : ℕ} [DecidableEq I]

theorem IsTransversal.smul {S : Finset (I × ZMod T)} (hS : IsTransversal S)
    (g : secondCoordShiftGroup I T) : IsTransversal (g • S) := by
  obtain ⟨a, ha⟩ := secondCoordShiftGroup_smul_eq g; intro p hp q hq hfst
  rcases mem_smul_finset.mp hp with ⟨p₀, hp₀, rfl⟩; rcases mem_smul_finset.mp hq with ⟨q₀, hq₀, rfl⟩
  rw [ha p₀, ha q₀] at hfst ⊢; exact congrArg (a + ·) (hS hp₀ hq₀ hfst)
lemma isTransversal_smul_iff {S : Finset (I × ZMod T)} {g : secondCoordShiftGroup I T} :
    IsTransversal (g • S) ↔ IsTransversal S := ⟨fun h ↦ by simpa using h.smul g⁻¹, fun h ↦ h.smul g⟩

theorem IsTransversal.disjoint_smul_of_ne_one {S : Finset (I × ZMod T)} (hS : IsTransversal S)
    {g : secondCoordShiftGroup I T} (hg : g ≠ 1) : Disjoint S (g • S) := by
  obtain ⟨a, ha⟩ := secondCoordShiftGroup_smul_eq g
  have ha0 : a ≠ 0 := fun h0 ↦ hg (Subtype.ext (Equiv.ext fun p ↦ by
    change g • p = p; rw [ha p, h0, zero_add]))
  rw [disjoint_left]; intro p hp hpg; rcases mem_smul_finset.mp hpg with ⟨q, hq, hqp⟩
  have hq' : (q.1, a + q.2) = p := (ha q).symm.trans hqp
  exact ha0 (add_right_cancel (((congrArg Prod.snd hq').trans
    (hS hp hq (congrArg Prod.fst hq').symm)).trans (zero_add q.2).symm))
theorem IsTransversal.isTSeparated {S : Finset (I × ZMod T)} (hS : IsTransversal S)
    {t : ℕ} (ht : 1 ≤ t) : IsTSeparated (secondCoordShiftGroup I T) t S := fun g hg ↦ by
  rw [disjoint_iff_inter_eq_empty.mp (hS.disjoint_smul_of_ne_one hg), card_empty]; omega
theorem IsTransversal.stabilizer_eq_bot_of_nonempty {S : Finset (I × ZMod T)}
    (hS : IsTransversal S) (hSne : S.Nonempty) :
    MulAction.stabilizer (secondCoordShiftGroup I T) S = ⊥ :=
  (hS.isTSeparated (le_refl 1)).stabilizer_eq_bot (Nat.succ_le_of_lt (card_pos.mpr hSne))

private lemma IsGroupDivisibleTPacking.isFreeInvariantTPacking_card_prod [Fintype I] {k t : ℕ}
    [NeZero T] {B : Finset (Finset (I × ZMod T))} (hB : IsGroupDivisibleTPacking I (ZMod T) k t B)
    (hinv : B.IsInvariant (secondCoordShiftGroup I T)) (hk : 1 ≤ k) :
    B.IsFreeInvariantTPacking (secondCoordShiftGroup I T) t (Fintype.card (I × ZMod T)) k :=
  isFreeInvariantTPacking_iff.mpr ⟨by simpa [Fintype.card_prod] using hB.isTPacking, hinv,
    fun β hβ ↦ (hB.isTransversal hβ).stabilizer_eq_bot_of_nonempty
      (card_pos.mp (by rw [hB.card_block hβ]; exact hk))⟩

/-- Every `secondCoordShiftGroup I T`-invariant group divisible `t`-packing (`1 ≤ k`) is a free
`G`-invariant `t`-`(|I| * T, k, 1)`-packing. -/
theorem IsGroupDivisibleTPacking.isFreeInvariantTPacking [Fintype I] {k t : ℕ} [NeZero T]
    {B : Finset (Finset (I × ZMod T))} (hB : IsGroupDivisibleTPacking I (ZMod T) k t B)
    (hinv : B.IsInvariant (secondCoordShiftGroup I T)) (hk : 1 ≤ k) :
    B.IsFreeInvariantTPacking (secondCoordShiftGroup I T) t (Fintype.card I * T) k :=
  (hB.isFreeInvariantTPacking_card_prod hinv hk).of_card_ground_eq
    (by rw [Fintype.card_prod, ZMod.card])
end TransversalGroupAction

theorem isInvariant_transversalPowerset (I : Type*) (T k : ℕ) [Fintype I] [DecidableEq I]
    [NeZero T] : (transversalPowerset I (ZMod T) k).IsInvariant (secondCoordShiftGroup I T) :=
  fun g S hS ↦ by
    rw [mem_transversalPowerset_iff] at hS ⊢; exact ⟨by rw [card_smul_finset, hS.1], hS.2.smul g⟩

/-- Maximum cardinality of a `secondCoordShiftGroup I T`-invariant group divisible `t`-packing on
`I × ZMod T` of block size `k` (`0` when `T = 0`). -/
noncomputable def gdPackingNum (I : Type*) (T k t : ℕ) [Fintype I] [DecidableEq I] : ℕ :=
  if hT : T = 0 then 0 else let _ : NeZero T := ⟨hT⟩
    (@Finset.filter (Finset (Finset (I × ZMod T))) (fun B ↦ IsGroupDivisibleTPacking I (ZMod T)
      k t B ∧ B.IsInvariant (secondCoordShiftGroup I T)) (Classical.decPred _)
      (transversalPowerset I (ZMod T) k).powerset).sup card
@[simp] lemma gdPackingNum_zero (I : Type*) (k t : ℕ) [Fintype I] [DecidableEq I] :
    gdPackingNum I 0 k t = 0 := by rfl
lemma gdPackingNum_def (I : Type*) (T k t : ℕ) [Fintype I] [DecidableEq I] [NeZero T] :
    gdPackingNum I T k t = (@Finset.filter (Finset (Finset (I × ZMod T))) (fun B ↦
      IsGroupDivisibleTPacking I (ZMod T) k t B ∧ B.IsInvariant (secondCoordShiftGroup I T))
      (Classical.decPred _) (transversalPowerset I (ZMod T) k).powerset).sup card := by
  rw [gdPackingNum, dite_eq_right_of_eq_false (eq_false (NeZero.ne T))]
theorem exists_isGroupDivisibleTPacking_isInvariant_card_eq (I : Type*) (T k t : ℕ) [Fintype I]
    [DecidableEq I] [NeZero T] : ∃ B : Finset (Finset (I × ZMod T)),
      IsGroupDivisibleTPacking I (ZMod T) k t B ∧
      B.IsInvariant (secondCoordShiftGroup I T) ∧ #B = gdPackingNum I T k t := by
  let S := @Finset.filter (Finset (Finset (I × ZMod T)))
    (fun B ↦ IsGroupDivisibleTPacking I (ZMod T) k t B ∧ B.IsInvariant (secondCoordShiftGroup I T))
    (Classical.decPred _) (transversalPowerset I (ZMod T) k).powerset
  obtain ⟨B, hB, hsup⟩ := exists_mem_eq_sup S ⟨∅, (@mem_filter _ _ (Classical.decPred _) _ _).mpr
    ⟨mem_powerset.mpr (empty_subset _), isGroupDivisibleTPacking_empty I (ZMod T) k t,
      isInvariant_empty _⟩⟩ card
  rw [@mem_filter _ _ (Classical.decPred _)] at hB
  exact ⟨B, hB.2.1, hB.2.2, hsup.symm.trans (gdPackingNum_def I T k t).symm⟩
theorem IsGroupDivisibleTPacking.card_le_gdPackingNum {I : Type*} [Fintype I] [DecidableEq I]
    {T k t : ℕ} [NeZero T] {B : Finset (Finset (I × ZMod T))}
    (hB : IsGroupDivisibleTPacking I (ZMod T) k t B)
    (hinv : B.IsInvariant (secondCoordShiftGroup I T)) : #B ≤ gdPackingNum I T k t := by
  rw [gdPackingNum_def]
  exact le_sup ((@mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨mem_powerset.mpr fun β hβ ↦
    mem_transversalPowerset_iff.mpr ⟨hB.card_block hβ, hB.isTransversal hβ⟩, hB, hinv⟩)

/-- For `1 ≤ k` and `[NeZero T]`, `gdPackingNum I T k t` equals
`freeInvariantPackingNumOn (secondCoordShiftGroup I T) k t (transversalPowerset I (ZMod T) k)`. -/
theorem gdPackingNum_eq_freeInvariantPackingNumOn (I : Type*) (T k t : ℕ) [Fintype I]
    [DecidableEq I] [NeZero T] (hk : 1 ≤ k) : gdPackingNum I T k t =
      freeInvariantPackingNumOn (secondCoordShiftGroup I T) k t
        (transversalPowerset I (ZMod T) k) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨B, hB, hinv, hcard⟩ := exists_isGroupDivisibleTPacking_isInvariant_card_eq I T k t
    exact hcard ▸ (hB.isFreeInvariantTPacking_card_prod hinv hk).card_le_freeInvariantPackingNumOn
      fun β hβ ↦ mem_transversalPowerset_iff.mpr ⟨hB.card_block hβ, hB.isTransversal hβ⟩
  · obtain ⟨B, hBsub, hBfree, hcard⟩ := exists_isFreeInvariantTPacking_subset_card_eq
      (secondCoordShiftGroup I T) k t (transversalPowerset I (ZMod T) k)
    exact hcard ▸ (isGroupDivisibleTPacking_iff_isTPacking.mpr ⟨by simpa [Fintype.card_prod] using
      hBfree.isTPacking, fun β hβ ↦ (mem_transversalPowerset_iff.mp (hBsub hβ)).2⟩
        |>.card_le_gdPackingNum hBfree.isInvariant)

/-! ### 3. Uniform Optimality of `ℤ_T`-Invariant Group Divisible Packings -/

/-- Upper bound for `ℤ_T`-invariant group divisible packings when `t ≤ k`. -/
theorem gdPackingNum_le_choose_mul_pow_div (I : Type*) [Fintype I] [DecidableEq I] (T : ℕ)
    {k t : ℕ} (htk : t ≤ k) : (gdPackingNum I T k t : ℝ) ≤
      ((Fintype.card I).choose t : ℝ) * (T : ℝ) ^ t / (k.choose t : ℝ) := by
  rcases eq_or_ne T 0 with rfl | hT; · rw [gdPackingNum_zero, Nat.cast_zero]; positivity
  let _ : NeZero T := ⟨hT⟩
  obtain ⟨B, hB, -, hcard⟩ := exists_isGroupDivisibleTPacking_isInvariant_card_eq I T k t
  simpa [hcard, ZMod.card] using hB.card_le_choose_mul_pow_div htk

private lemma gd_choose_sub_mul_pow_le (t j k Λ : ℕ) (htj : t ≤ j) (hjk : j ≤ k) (hkΛ : k ≤ Λ) :
    (Λ - j).choose (k - j) * (Λ - t) ^ (j - t) ≤ (Λ - t).choose (k - t) * (k - t) ^ (j - t) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htj; rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp
  | succ d ih =>
    have htdk : t + d ≤ k := Nat.le_of_succ_le hjk; set m := t + d
    have hstep : (Λ - (m + 1)).choose (k - (m + 1)) * (Λ - t) ≤
        (Λ - m).choose (k - m) * (k - t) := by
      have hid : (Λ - m) * (Λ - (m + 1)).choose (k - (m + 1)) =
          (Λ - m).choose (k - m) * (k - m) := by
        rw [show Λ - m = (Λ - (m + 1)) + 1 by omega, show k - m = (k - (m + 1)) + 1 by omega,
          Nat.add_one_mul_choose_eq]
      have hratio : (k - m) * (Λ - t) ≤ (Λ - m) * (k - t) := by
        zify [htdk, hkΛ, htdk.trans hkΛ, show t ≤ Λ by omega, show t ≤ k by omega]
        nlinarith [show (0 : ℤ) ≤ (m : ℤ) - t by omega, show (0 : ℤ) ≤ (Λ : ℤ) - k by omega]
      exact Nat.le_of_mul_le_mul_right (calc
        (Λ - (m + 1)).choose (k - (m + 1)) * (Λ - t) * (Λ - m)
          = (Λ - m).choose (k - m) * ((k - m) * (Λ - t)) := by
            rw [mul_right_comm, mul_comm _ (Λ - m), hid, mul_assoc]
        _ ≤ (Λ - m).choose (k - m) * ((Λ - m) * (k - t)) := Nat.mul_le_mul_left _ hratio
        _ = (Λ - m).choose (k - m) * (k - t) * (Λ - m) := by ring) (by omega)
    rw [show t + (d + 1) = m + 1 by omega, pow_succ']
    calc (Λ - (m + 1)).choose (k - (m + 1)) * ((Λ - t) * (Λ - t) ^ d)
        ≤ (Λ - m).choose (k - m) * (k - t) * (Λ - t) ^ d := by
          rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hstep
      _ ≤ (Λ - t).choose (k - t) * (k - t) ^ (d + 1) := by
          rw [mul_right_comm, pow_succ, ← mul_assoc]
          exact Nat.mul_le_mul_right _ (ih (Nat.le_add_right t d) htdk)
private lemma card_filter_transversalPowerset_le_pow_mul {I : Type*} [Fintype I] [DecidableEq I]
    {T k t : ℕ} [NeZero T] (htk : t < k) (hkI : k ≤ Fintype.card I)
    (J : Finset (I × ZMod T)) (htJ : t ≤ #J) :
    (#((transversalPowerset I (ZMod T) k).filter (J ⊆ ·)) : ℝ) ≤
      (((k - t : ℕ) : ℝ) / (((Fintype.card I - t : ℕ) : ℝ) * (T : ℝ))) ^ (#J - t) *
        (((Fintype.card I - t).choose (k - t) * T ^ (k - t) : ℕ) : ℝ) := by
  set Λ := Fintype.card I; have hTpos : 0 < T := Nat.pos_of_ne_zero (NeZero.ne T)
  have hden : (0 : ℝ) < (((Λ - t : ℕ) : ℝ) * (T : ℝ)) :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hTpos)
  by_cases hJ : IsTransversal J ∧ #J ≤ k
  · rw [card_filter_transversalPowerset_subset J k hJ.2, ite_eq_left_iff.mpr fun h ↦ absurd hJ.1 h,
      ZMod.card, div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hden (#J - t))]
    have hTpow : T ^ (k - #J) * T ^ (#J - t) = T ^ (k - t) := by rw [← pow_add]; congr 1; omega
    have hnat : (Λ - #J).choose (k - #J) * T ^ (k - #J) * ((Λ - t) * T) ^ (#J - t) ≤
        (Λ - t).choose (k - t) * T ^ (k - t) * (k - t) ^ (#J - t) := calc
      _ = (Λ - #J).choose (k - #J) * (Λ - t) ^ (#J - t) * T ^ (k - t) := by
          rw [mul_pow, ← hTpow]; ring
      _ ≤ (Λ - t).choose (k - t) * (k - t) ^ (#J - t) * T ^ (k - t) :=
          Nat.mul_le_mul_right _ (gd_choose_sub_mul_pow_le t (#J) k Λ htJ hJ.2 hkI)
      _ = _ := by ring
    exact_mod_cast (by simpa [mul_comm, mul_assoc, mul_left_comm] using hnat)
  · rw [filter_transversalPowerset_subset_eq_empty (if hJtr : IsTransversal J then
        Or.inr (Nat.lt_of_not_le fun h ↦ hJ ⟨hJtr, h⟩) else Or.inl hJtr),
      card_empty, Nat.cast_zero]; positivity
private lemma gd_rho_le_k_div {Λ T k t : ℕ} (htk : t < k) (hkΛ : k ≤ Λ) (hT : 0 < T) :
    ((k - t : ℕ) : ℝ) / (((Λ - t : ℕ) : ℝ) * (T : ℝ)) ≤ (k : ℝ) / ((Λ : ℝ) * (T : ℝ)) := by
  rw [div_le_div_iff₀ (mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hT))
    (mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hT))]
  have hnat : (k - t) * Λ ≤ k * (Λ - t) := by
    zify [show t ≤ k by omega, show t ≤ Λ by omega]
    nlinarith [show (0 : ℤ) ≤ t by omega, show (0 : ℤ) ≤ (Λ : ℤ) - k by omega]
  have h := mul_le_mul_of_nonneg_right (show (((k - t) * Λ : ℕ) : ℝ) ≤ ((k * (Λ - t) : ℕ) : ℝ) by
    exact_mod_cast hnat) (show (0 : ℝ) ≤ T by positivity)
  push_cast at h; linarith
private lemma card_filter_not_disjoint_smul_le {G V : Type*} [Group G] [Fintype G] [DecidableEq V]
    [MulAction G V] [IsCancelSMul G V] [Nonempty V] {t : ℕ} {T₀ S : Finset V}
    (hT₀ : #T₀ = t) (hS : #S = t) :
    ((univ : Finset G).filter (fun g ↦ ¬ Disjoint (g • S) T₀)).card ≤ t ^ 2 := by
  let G₁ := (univ : Finset G).filter (fun g ↦ ¬ Disjoint (g • S) T₀)
  let pick : G → V × V := fun g ↦ if h : ∃ x : V, x ∈ g • S ∧ x ∈ T₀ then
    (h.choose, g⁻¹ • h.choose) else (Classical.arbitrary V, Classical.arbitrary V)
  have hmaps : ∀ g ∈ G₁, pick g ∈ T₀ ×ˢ S := fun g hg ↦ by
    have hex : ∃ x : V, x ∈ g • S ∧ x ∈ T₀ := not_disjoint_iff.mp (mem_filter.mp hg).2
    dsimp only [pick]; split_ifs; exact mem_product.mpr ⟨hex.choose_spec.2,
      by simpa using smul_mem_smul_finset (a := g⁻¹) hex.choose_spec.1⟩
  have hinj : Set.InjOn pick G₁ := fun g₁ hg₁ g₂ hg₂ heq ↦ by
    have hex₁ : ∃ x : V, x ∈ g₁ • S ∧ x ∈ T₀ := not_disjoint_iff.mp (mem_filter.mp hg₁).2
    have hex₂ : ∃ x : V, x ∈ g₂ • S ∧ x ∈ T₀ := not_disjoint_iff.mp (mem_filter.mp hg₂).2
    dsimp only [pick] at heq; split_ifs at heq; rw [Prod.mk.injEq] at heq
    exact inv_inj.mp (IsCancelSMul.right_cancel g₁⁻¹ g₂⁻¹ hex₁.choose (heq.2.trans (by rw [heq.1])))
  exact (card_le_card_of_injOn pick hmaps hinj).trans_eq (by rw [card_product, hT₀, hS, pow_two])

/-- Uniform asymptotic lower bound for `ℤ_T`-invariant group divisible packings. -/
theorem gdPackingNum_ge_uniform.{u} (k t : ℕ) (ht : 2 ≤ t) (htk : t < k) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {I : Type u} [Fintype I] [DecidableEq I] {T : ℕ} [NeZero T],
      k ≤ Fintype.card I → N₀ ≤ Fintype.card I * T →
      (1 - ε) * (((Fintype.card I).choose t : ℝ) * (T : ℝ) ^ t / (k.choose t : ℝ)) ≤
        (gdPackingNum I T k t : ℝ) := by
  obtain ⟨δ, hδ, hrest⟩ := le_freeInvariantPackingNumOn_of_restricted.{u, u} k t ht htk ε hε
  refine ⟨Nat.ceil (((t : ℝ) ^ 2 * (k : ℝ) + (k : ℝ) ^ t) / δ), fun {I} _ _ {T} _ hkI hNT ↦ ?_⟩
  classical
  let _ : Fintype (secondCoordShiftGroup I T) := Fintype.ofFinite _
  set Λ := Fintype.card I; set v := Λ * T; let F := transversalPowerset I (ZMod T) k
  set D : ℝ := (((Λ - t).choose (k - t) * T ^ (k - t) : ℕ) : ℝ)
  have hTpos : 0 < T := Nat.pos_of_ne_zero (NeZero.ne T); have hIpos : 0 < Λ := by omega
  have : Nonempty I := Fintype.card_pos_iff.mp hIpos; have hv_pos : 0 < v := Nat.mul_pos hIpos hTpos
  have hD_pos : 0 < D := Nat.cast_pos.mpr
    (Nat.mul_pos (Nat.choose_pos (Nat.sub_le_sub_right hkI t)) (pow_pos hTpos _))
  have hF_sep : ∀ B ∈ F, #B = k ∧ IsTSeparated (secondCoordShiftGroup I T) t B := fun B hB ↦ by
    rw [mem_transversalPowerset_iff] at hB; exact ⟨hB.1, hB.2.isTSeparated (by omega)⟩
  have hdeg : ∀ U ∈ (univ : Finset (I × ZMod T)).powersetCard t, (#(F.filter (U ⊆ ·)) : ℝ) ≤ D :=
    fun U hU ↦ by
      rw [card_filter_transversalPowerset_subset U k (by rw [(mem_powersetCard.mp hU).2]; omega),
        ZMod.card, (mem_powersetCard.mp hU).2]
      split_ifs <;> [simp [D, Λ]; simpa using hD_pos.le]
  have hcodeg : ∀ T₀ ∈ (univ : Finset (I × ZMod T)).powersetCard t,
      ∀ S ∈ (univ : Finset (I × ZMod T)).powersetCard t,
      (∀ g : secondCoordShiftGroup I T, g • S ≠ T₀) →
      (#(F.filter (fun B ↦ T₀ ⊆ B ∧ ∃ g : secondCoordShiftGroup I T, g • S ⊆ B)) : ℝ) ≤
        δ * D := fun T₀ hT₀ S hS horb ↦ by
    have hT₀c := (mem_powersetCard.mp hT₀).2; have hSc := (mem_powersetCard.mp hS).2
    let G := secondCoordShiftGroup I T
    let G₁ := (univ : Finset G).filter (fun g ↦ ¬ Disjoint (g • S) T₀)
    let G₂ := (univ : Finset G).filter (fun g ↦ Disjoint (g • S) T₀)
    have hcard_le_sum : (#(F.filter (fun B ↦ T₀ ⊆ B ∧ ∃ g : G, g • S ⊆ B)) : ℝ) ≤
        ∑ g ∈ (univ : Finset G), (#(F.filter (fun B ↦ T₀ ∪ g • S ⊆ B)) : ℝ) := by
      exact_mod_cast (card_le_card fun B hB ↦ by
        rw [mem_filter] at hB; rcases hB.2 with ⟨hT₀B, g, hgSB⟩
        exact mem_biUnion.mpr ⟨g, mem_univ g, mem_filter.mpr ⟨hB.1, union_subset hT₀B hgSB⟩⟩).trans
        card_biUnion_le
    set ρ : ℝ := ((k - t : ℕ) : ℝ) / (((Λ - t : ℕ) : ℝ) * (T : ℝ))
    have hρkv : ρ ≤ (k : ℝ) / (v : ℝ) := by rw [Nat.cast_mul]; exact gd_rho_le_k_div htk hkI hTpos
    have hρ_le_one : ρ ≤ 1 := hρkv.trans (by
      rw [div_le_one (by exact_mod_cast hv_pos)]
      exact_mod_cast hkI.trans (Nat.le_mul_of_pos_right Λ hTpos))
    have hterm : ∀ g : G, (#(F.filter (fun B ↦ T₀ ∪ g • S ⊆ B)) : ℝ) ≤
        ρ ^ (#(T₀ ∪ g • S) - t) * D := fun g ↦
      card_filter_transversalPowerset_le_pow_mul htk hkI (T₀ ∪ g • S)
        (hT₀c ▸ card_le_card subset_union_left)
    have hsum_G₁ : ∑ g ∈ G₁, (#(F.filter (fun B ↦ T₀ ∪ g • S ⊆ B)) : ℝ) ≤
        ((t : ℝ) ^ 2 * (k : ℝ) / (v : ℝ)) * D := by
      have hG₁_card : #G₁ ≤ t ^ 2 := card_filter_not_disjoint_smul_le hT₀c hSc
      have hsingle : ∀ g ∈ G₁, (#(F.filter (fun B ↦ T₀ ∪ g • S ⊆ B)) : ℝ) ≤
          ((k : ℝ) / (v : ℝ)) * D := fun g _ ↦ by
        have hge : t + 1 ≤ #(T₀ ∪ g • S) := Nat.lt_of_not_le fun hle ↦ horb g
          (eq_of_subset_of_card_le ((eq_of_subset_of_card_le subset_union_left
            (by rw [hT₀c]; omega)).symm ▸ subset_union_right) (by rw [card_smul_finset, hT₀c, hSc]))
        exact (hterm g).trans ((mul_le_mul_of_nonneg_right (pow_le_of_le_one (by positivity)
          hρ_le_one (Nat.sub_ne_zero_of_lt hge)) hD_pos.le).trans
          (mul_le_mul_of_nonneg_right hρkv hD_pos.le))
      calc ∑ g ∈ G₁, (#(F.filter (fun B ↦ T₀ ∪ g • S ⊆ B)) : ℝ)
          ≤ (#G₁ : ℝ) * (((k : ℝ) / (v : ℝ)) * D) :=
            (sum_le_sum hsingle).trans_eq (by rw [sum_const, nsmul_eq_mul])
        _ ≤ ((t ^ 2 : ℕ) : ℝ) * (((k : ℝ) / (v : ℝ)) * D) := by gcongr
        _ = ((t : ℝ) ^ 2 * (k : ℝ) / (v : ℝ)) * D := by push_cast; ring
    have hsum_G₂ : ∑ g ∈ G₂, (#(F.filter (fun B ↦ T₀ ∪ g • S ⊆ B)) : ℝ) ≤
        ((k : ℝ) ^ t / (v : ℝ)) * D := by
      have hG₂_card : #G₂ ≤ T := (card_filter_le _ _).trans_eq
        (by rw [card_univ, ← Nat.card_eq_fintype_card, natCard_secondCoordShiftGroup])
      have hsingle : ∀ g ∈ G₂, (#(F.filter (fun B ↦ T₀ ∪ g • S ⊆ B)) : ℝ) ≤
          ((k : ℝ) / (v : ℝ)) ^ t * D := fun g hg ↦ by
        have hcard : #(T₀ ∪ g • S) = t + t := by
          rw [card_union_of_disjoint (mem_filter.mp hg).2.symm, card_smul_finset, hT₀c, hSc]
        exact (hterm g).trans (by rw [hcard, Nat.add_sub_cancel]; gcongr)
      have hv_pow : (v : ℝ) ≤ (v : ℝ) ^ (t - 1) :=
        le_self_pow₀ (by exact_mod_cast hv_pos) (by omega)
      calc ∑ g ∈ G₂, (#(F.filter (fun B ↦ T₀ ∪ g • S ⊆ B)) : ℝ)
          ≤ (#G₂ : ℝ) * (((k : ℝ) / (v : ℝ)) ^ t * D) :=
            (sum_le_sum hsingle).trans_eq (by rw [sum_const, nsmul_eq_mul])
        _ ≤ (v : ℝ) * (((k : ℝ) / (v : ℝ)) ^ t * D) := by
            gcongr; exact hG₂_card.trans (Nat.le_mul_of_pos_left T hIpos)
        _ = ((k : ℝ) ^ t / (v : ℝ) ^ (t - 1)) * D := by
            rw [div_pow, show (v : ℝ) ^ t = (v : ℝ) ^ (t - 1) * (v : ℝ) by
              conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ]]; field_simp
        _ ≤ ((k : ℝ) ^ t / (v : ℝ)) * D := by gcongr
    have hN₀ : ((t : ℝ) ^ 2 * (k : ℝ) + (k : ℝ) ^ t) / (v : ℝ) ≤ δ := by
      have hv_ge := (div_le_iff₀ hδ).mp (Nat.ceil_le.mp hNT)
      rw [div_le_iff₀ (by exact_mod_cast hv_pos)]; linarith
    calc (#(F.filter (fun B ↦ T₀ ⊆ B ∧ ∃ g : G, g • S ⊆ B)) : ℝ)
        ≤ (∑ g ∈ G₂, _) + (∑ g ∈ G₁, _) := hcard_le_sum.trans_eq
          (sum_filter_add_sum_filter_not (univ : Finset G) (fun g ↦ Disjoint (g • S) T₀)
            (fun g ↦ (#(F.filter (fun B ↦ T₀ ∪ g • S ⊆ B)) : ℝ))).symm
      _ ≤ (((t : ℝ) ^ 2 * (k : ℝ) + (k : ℝ) ^ t) / (v : ℝ)) * D := by
          have := add_le_add hsum_G₂ hsum_G₁; ring_nf at this ⊢; exact this
      _ ≤ δ * D := mul_le_mul_of_nonneg_right hN₀ hD_pos.le
  have hmain := hrest F (isInvariant_transversalPowerset I T k) hF_sep hD_pos hdeg hcodeg
  rw [← gdPackingNum_eq_freeInvariantPackingNumOn I T k t (by omega)] at hmain
  have hF_div_D : (#F : ℝ) / ((1 + ε) * D) =
      (1 / (1 + ε)) * ((Λ.choose t : ℝ) * (T : ℝ) ^ t / (k.choose t : ℝ)) := by
    have hF_card : (#F : ℝ) = (Λ.choose k : ℝ) * (T : ℝ) ^ k := by
      rw [show #F = Λ.choose k * T ^ k by
        simpa [F, Λ, ZMod.card] using card_transversalPowerset I (ZMod T) k]; push_cast; rfl
    have hchoose : (Λ.choose k : ℝ) * (k.choose t : ℝ) =
        (Λ.choose t : ℝ) * ((Λ - t).choose (k - t) : ℝ) := by exact_mod_cast Nat.choose_mul htk.le
    have hkt_pos : (k.choose t : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos htk.le)).ne'
    have hΛt_pos : ((Λ - t).choose (k - t) : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Nat.choose_pos (Nat.sub_le_sub_right hkI t))).ne'
    have hTpow_ne : (T : ℝ) ^ (k - t) ≠ 0 := (pow_pos (Nat.cast_pos.mpr hTpos) _).ne'
    dsimp only [D]; rw [hF_card, show (T : ℝ) ^ k = (T : ℝ) ^ t * (T : ℝ) ^ (k - t) by
      rw [← pow_add, show t + (k - t) = k by omega]]
    push_cast; field_simp [hkt_pos, hΛt_pos, hTpow_ne]; nlinarith [hchoose]
  have hone_sub : 1 - ε ≤ 1 / (1 + ε) := by rw [le_div_iff₀ (by linarith)]; nlinarith [sq_nonneg ε]
  exact ((mul_le_mul_of_nonneg_right hone_sub (by positivity)).trans_eq hF_div_D.symm).trans hmain

theorem gdPackingNum_zmod_le_choose_mul_pow_div (Λ T : ℕ) [NeZero Λ] {k t : ℕ} (htk : t ≤ k) :
    (gdPackingNum (ZMod Λ) T k t : ℝ) ≤ (Λ.choose t : ℝ) * (T : ℝ) ^ t / (k.choose t : ℝ) := by
  simpa [ZMod.card] using gdPackingNum_le_choose_mul_pow_div (ZMod Λ) T htk
theorem gdPackingNum_zmod_ge_uniform (k t : ℕ) (ht : 2 ≤ t) (htk : t < k) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {Λ T : ℕ} [NeZero Λ] [NeZero T], k ≤ Λ → N₀ ≤ Λ * T →
      (1 - ε) * ((Λ.choose t : ℝ) * (T : ℝ) ^ t / (k.choose t : ℝ)) ≤
        (gdPackingNum (ZMod Λ) T k t : ℝ) := by
  obtain ⟨N₀, hN₀⟩ := gdPackingNum_ge_uniform.{0} k t ht htk ε hε
  exact ⟨N₀, fun {Λ T} _ _ hkΛ hNT ↦ by
    simpa [ZMod.card] using hN₀ (I := ZMod Λ) (T := T) (by simpa [ZMod.card] using hkΛ)
      (by simpa [ZMod.card] using hNT)⟩

/-! ### 4. Transversal Characterization and Concrete Witnesses on `ZMod 3 × ZMod 3` -/

/-- `C₀ ⊆ I × ZMod T` is a transversal iff it is disjoint from every nontrivial second-coordinate
shift `(secondCoordShiftHom I T (Multiplicative.ofAdd a)) • C₀` (`a ≠ 0`). -/
theorem isTransversal_iff_forall_ne_zero_disjoint_smul {I : Type*} [DecidableEq I] {T : ℕ}
    {C₀ : Finset (I × ZMod T)} : IsTransversal C₀ ↔ ∀ a : ZMod T, a ≠ 0 →
      Disjoint C₀ ((secondCoordShiftHom I T (Multiplicative.ofAdd a)) • C₀) := by
  constructor
  · intro hC₀ a ha; rw [disjoint_left]; intro p hp hpg
    rcases mem_smul_finset.mp hpg with ⟨q, hq, hqp⟩
    have hq' : (q.1, a + q.2) = p := (secondCoordShiftHom_apply I T a q).symm.trans hqp
    exact ha (add_right_cancel (((congrArg Prod.snd hq').trans
      (hC₀ hp hq (congrArg Prod.fst hq').symm)).trans (zero_add q.2).symm))
  · intro h p hp q hq hfst; by_contra hne
    exact disjoint_left.mp (h (p.2 - q.2) (sub_ne_zero.mpr hne)) hp (mem_smul_finset.mpr ⟨q, hq,
      (secondCoordShiftHom_apply I T (p.2 - q.2) q).trans
        (Prod.ext hfst.symm (sub_add_cancel _ _))⟩)

private def zmod3L0 : Finset (ZMod 3 × ZMod 3) := {(0, 0), (1, 0), (2, 0)}
private def zmod3L1 : Finset (ZMod 3 × ZMod 3) := {(0, 0), (1, 1), (2, 2)}
private def zmod3L2 : Finset (ZMod 3 × ZMod 3) := {(0, 0), (1, 2), (2, 1)}
private lemma zmod3Lines_inter_le (S₁ S₂ : Finset (ZMod 3 × ZMod 3))
    (h₁ : S₁ = zmod3L0 ∨ S₁ = zmod3L1 ∨ S₁ = zmod3L2)
    (h₂ : S₂ = zmod3L0 ∨ S₂ = zmod3L1 ∨ S₂ = zmod3L2) (a : ZMod 3)
    (hne : S₁ ≠ S₂ ∨ a ≠ 0) : #(S₁ ∩ S₂.image (fun p ↦ (p.1, a + p.2))) ≤ 1 := by
  have ha : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
    rcases ha a with rfl | rfl | rfl <;>
    first | decide | (exfalso; exact hne.elim (· rfl) (· rfl))

theorem isTransversal_zmod3_diag :
    IsTransversal ({(0, 0), (1, 1), (2, 2)} : Finset (ZMod 3 × ZMod 3)) ∧
      #({(0, 0), (1, 1), (2, 2)} : Finset (ZMod 3 × ZMod 3)) = 3 := by decide
theorem not_isTransversal_zmod3_same_fst :
    ¬ IsTransversal ({(0, 0), (0, 1), (1, 0)} : Finset (ZMod 3 × ZMod 3)) := by decide

/-- The `9` affine lines on `ZMod 3 × ZMod 3` attain `gdPackingNum (ZMod 3) 3 3 2 = 9`. -/
theorem gdPackingNum_zmod3_three_three_two :
    (∃ B : Finset (Finset (ZMod 3 × ZMod 3)), IsGroupDivisibleTPacking (ZMod 3) (ZMod 3) 3 2 B ∧
      B.IsInvariant (secondCoordShiftGroup (ZMod 3) 3) ∧ #B = 9) ∧
      gdPackingNum (ZMod 3) 3 3 2 = 9 := by
  classical
  let base : Finset (Finset (ZMod 3 × ZMod 3)) := {zmod3L0, zmod3L1, zmod3L2}
  let G := secondCoordShiftGroup (ZMod 3) 3; let _ : Fintype G := Fintype.ofFinite G
  let B := (base ×ˢ (univ : Finset G)).image (fun p ↦ p.2 • p.1)
  have hbase : ∀ S ∈ base, #S = 3 ∧ IsTransversal S := fun S hS ↦ by
    simp only [base, mem_insert, mem_singleton] at hS; rcases hS with rfl | rfl | rfl <;> decide
  have hinter : ∀ S₁ ∈ base, ∀ S₂ ∈ base, ∀ g₁ g₂ : G, (S₁, g₁) ≠ (S₂, g₂) →
      #(g₁ • S₁ ∩ g₂ • S₂) ≤ 1 := fun S₁ h₁ S₂ h₂ g₁ g₂ hne ↦ by
    rw [show g₁ • S₁ ∩ g₂ • S₂ = g₁ • (S₁ ∩ (g₁⁻¹ * g₂) • S₂) by
      rw [smul_finset_inter, ← mul_smul, mul_inv_cancel_left], card_smul_finset]
    obtain ⟨a, ha⟩ := secondCoordShiftGroup_smul_eq (g₁⁻¹ * g₂)
    rw [show (g₁⁻¹ * g₂) • S₂ = S₂.image (fun p ↦ (p.1, a + p.2)) by
      ext p; simp only [mem_smul_finset, mem_image, ha]]
    have hne' : S₁ ≠ S₂ ∨ a ≠ 0 := (eq_or_ne S₁ S₂).elim
      (fun hS ↦ Or.inr fun h0 ↦ hne (Prod.ext hS (inv_mul_eq_one.mp (Subtype.ext (Equiv.ext
        fun p ↦ by change (g₁⁻¹ * g₂ : G) • p = p; rw [ha p, h0, zero_add]))))) Or.inl
    simp only [base, mem_insert, mem_singleton] at h₁ h₂
    exact zmod3Lines_inter_le S₁ S₂ h₁ h₂ a hne'
  have hinj : Set.InjOn (fun p : Finset (ZMod 3 × ZMod 3) × G ↦ p.2 • p.1)
      (↑(base ×ˢ (univ : Finset G))) := fun p₁ hp₁ p₂ hp₂ heq ↦ by
    rw [mem_coe, mem_product] at hp₁ hp₂; by_contra hne
    have hle := hinter p₁.1 hp₁.1 p₂.1 hp₂.1 p₁.2 p₂.2 hne
    dsimp only at heq; rw [heq, inter_self, card_smul_finset, (hbase p₂.1 hp₂.1).1] at hle; omega
  have hBcard : #B = 9 := by
    rw [card_image_of_injOn hinj, card_product, card_univ, show #base = 3 by decide,
      ← Nat.card_eq_fintype_card, natCard_secondCoordShiftGroup]
  have hBgd : IsGroupDivisibleTPacking (ZMod 3) (ZMod 3) 3 2 B :=
    isGroupDivisibleTPacking_iff_pairwise_inter_card_lt.mpr ⟨fun β hβ ↦ by
      rcases mem_image.mp hβ with ⟨⟨S, g⟩, hSg, rfl⟩
      exact ⟨by rw [card_smul_finset, (hbase S (mem_product.mp hSg).1).1],
        (hbase S (mem_product.mp hSg).1).2.smul g⟩, fun β₁ h₁ β₂ h₂ hne ↦ by
      rcases mem_image.mp h₁ with ⟨⟨S₁, g₁⟩, hSg₁, rfl⟩
      rcases mem_image.mp h₂ with ⟨⟨S₂, g₂⟩, hSg₂, rfl⟩
      exact Nat.lt_succ_of_le (hinter S₁ (mem_product.mp hSg₁).1
        S₂ (mem_product.mp hSg₂).1 g₁ g₂ fun h ↦ hne (by rw [h]))⟩
  have hBinv : B.IsInvariant G := fun h β hβ ↦ by
    rcases mem_image.mp hβ with ⟨⟨S, g⟩, hSg, rfl⟩
    exact mem_image.mpr ⟨(S, h * g), mem_product.mpr ⟨(mem_product.mp hSg).1, mem_univ _⟩,
      by dsimp only; rw [mul_smul]⟩
  exact ⟨⟨B, hBgd, hBinv, hBcard⟩, le_antisymm (by
    have hub := gdPackingNum_le_choose_mul_pow_div (ZMod 3) 3 (k := 3) (t := 2) (by decide)
    rw [ZMod.card] at hub; norm_num at hub; exact_mod_cast hub)
    (hBcard ▸ hBgd.card_le_gdPackingNum hBinv)⟩
theorem not_isGroupDivisibleTPacking_zmod3 :
    ¬ IsGroupDivisibleTPacking (ZMod 3) (ZMod 3) 3 2
        ({({(0, 0), (1, 0), (2, 0)} : Finset (ZMod 3 × ZMod 3)), {(0, 0), (1, 0), (2, 1)}} :
          Finset (Finset (ZMod 3 × ZMod 3))) := by
  rw [isGroupDivisibleTPacking_iff_pairwise_inter_card_lt]; rintro ⟨-, hpair⟩
  have hlt := hpair (by simp) (by simp)
    (by decide : ({(0, 0), (1, 0), (2, 0)} : Finset (ZMod 3 × ZMod 3)) ≠ {(0, 0), (1, 0), (2, 1)})
  revert hlt; decide
end Papers.arxiv_2610_10973
