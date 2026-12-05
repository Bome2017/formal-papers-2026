module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron De Clercq, Merijn Moody, Clélia de
   Mulatier, "Modeling Discrete Data with High-Order Vector Potts Models", arXiv:2606.03429
   (v1), https://arxiv.org/abs/2606.03429. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Papers.arxiv_2606_03429.MinimallyComplexModels

/-!
# Equivalence Classes of Minimally Complex Models and Integer Partitions

This module formalizes the characterization of gauge-equivalence classes of Minimally Complex
Models (MCMs) via ICC rank multiplicities (`Th:GT:MCM:inverse`) and the $q$-independent bijection
between rank-$r$ MCM equivalence classes ($r \le n$) and integer partitions `Nat.Partition r` from
Section 5.2 of Aaron De Clercq, Merijn Moody, and Clélia de Mulatier, *"Modeling Discrete Data with
High-Order Vector Potts Models"* (`arXiv:2606.03429v1`).

## Main declarations

* `mcmRankMult`, `mcmRankMult_def`, `mcmRankMult_gtModel`,
  `IsMCMPartition.isGaugeEquivalent_of_mcmRankMult_eq`, `isGaugeEquivalent_iff_mcmRankMult_eq`:
  characterization of MCM gauge-equivalence classes by the rank-multiplicity sequence
  $\{m_{r_a}\}_{1 \le r_a \le n}$ (`Th:GT:MCM:inverse`).
* `MCMOfRank`, `mcmSetoidOfRank`, `mcmRankPartition`, `mcmClassPartitionEquiv`,
  `card_mcmClasses_eq_card_partition`, `card_partition_examples`: bijection between rank-$r$ MCM
  equivalence classes ($r \le n$) and integer partitions `Nat.Partition r`, independent of $q$.

## Source correspondence

* Section 5.2 (`Th:GT:MCM:inverse`, "Number of classes of MCMs of rank $r$"): `mcmRankMult`,
  `IsMCMPartition.isGaugeEquivalent_of_mcmRankMult_eq`, `isGaugeEquivalent_iff_mcmRankMult_eq`,
  `mcmClassPartitionEquiv`, `card_mcmClasses_eq_card_partition`, `card_partition_examples`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2606_03429

/-! ### Section 5.2: Rank-multiplicity classification (`Th:GT:MCM:inverse`) -/

/-- The multiplicity $m_k$ of ICCs of rank $k$ in an MCM partition `parts`. -/
noncomputable def mcmRankMult {q n : ℕ}
    (parts : Finset (Finset (InteractionVec q n))) (k : ℕ) : ℕ :=
  (parts.filter fun C ↦ modelRank C = k).card

theorem mcmRankMult_def {q n : ℕ}
    (parts : Finset (Finset (InteractionVec q n))) (k : ℕ) :
    mcmRankMult parts k = (parts.filter fun C ↦ modelRank C = k).card := by rfl

@[simp] theorem mcmRankMult_gtModel {q n : ℕ} (T : GaugeTransform q n)
    (parts : Finset (Finset (InteractionVec q n))) (k : ℕ) :
    mcmRankMult (parts.image (Papers.arxiv_2606_03429.gtModel T)) k = mcmRankMult parts k := by
  classical
  unfold mcmRankMult
  refine Finset.card_bij (fun C' _ ↦ Papers.arxiv_2606_03429.gtModel T⁻¹ C') ?_ ?_ ?_
  · intro C' hC'
    rcases Finset.mem_filter.mp hC' with ⟨himg, hr⟩
    rcases Finset.mem_image.mp himg with ⟨C, hC, rfl⟩
    rw [Finset.mem_filter, gtModel_inv_gtModel]
    exact ⟨hC, by simpa [modelRank_gtModel] using hr⟩
  · intro C₁ _ C₂ _ h
    simpa using congrArg (Papers.arxiv_2606_03429.gtModel T) h
  · intro C hC
    rcases Finset.mem_filter.mp hC with ⟨hCp, hr⟩
    refine ⟨Papers.arxiv_2606_03429.gtModel T C, Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ hCp, by rwa [modelRank_gtModel]⟩, gtModel_inv_gtModel T C⟩

private theorem exists_rankPreservingEquiv_of_mcmRankMult_eq {q n : ℕ}
    {p₁ p₂ : Finset (Finset (InteractionVec q n))}
    (hm : ∀ k, mcmRankMult p₁ k = mcmRankMult p₂ k) :
    ∃ e : p₁ ≃ p₂, ∀ C : p₁, modelRank (e C).1 = modelRank C.1 := by
  classical
  let K : Finset ℕ := p₁.image modelRank ∪ p₂.image modelRank
  have hk₁ : ∀ C : p₁, modelRank C.1 ∈ K := fun C ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ C.2)
  have hk₂ : ∀ D : p₂, modelRank D.1 ∈ K := fun D ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ D.2)
  let eF : ∀ k : K, (p₁.filter fun C ↦ modelRank C = k.1) ≃
      (p₂.filter fun D ↦ modelRank D = k.1) := fun k ↦
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hm k.1)
  let e₁ : p₁ ≃ Σ k : K, (p₁.filter fun C ↦ modelRank C = k.1) :=
    { toFun := fun C ↦ ⟨⟨modelRank C.1, hk₁ C⟩, ⟨C.1, Finset.mem_filter.mpr ⟨C.2, rfl⟩⟩⟩
      invFun := fun p ↦ ⟨p.2.1, (Finset.mem_filter.mp p.2.2).1⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun ⟨⟨k, _⟩, ⟨C, hC⟩⟩ ↦ by
        have hr : modelRank C = k := (Finset.mem_filter.mp hC).2
        subst hr; rfl }
  let e₂ : p₂ ≃ Σ k : K, (p₂.filter fun D ↦ modelRank D = k.1) :=
    { toFun := fun D ↦ ⟨⟨modelRank D.1, hk₂ D⟩, ⟨D.1, Finset.mem_filter.mpr ⟨D.2, rfl⟩⟩⟩
      invFun := fun p ↦ ⟨p.2.1, (Finset.mem_filter.mp p.2.2).1⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun ⟨⟨k, _⟩, ⟨D, hD⟩⟩ ↦ by
        have hr : modelRank D = k := (Finset.mem_filter.mp hD).2
        subst hr; rfl }
  let e := (e₁.trans (Equiv.sigmaCongrRight eF)).trans e₂.symm
  refine ⟨e, fun C ↦ ?_⟩
  have hmem := (eF ⟨modelRank C.1, hk₁ C⟩ ⟨C.1, Finset.mem_filter.mpr ⟨C.2, rfl⟩⟩).2
  exact (Finset.mem_filter.mp hmem).2

/-- Equivalence of MCMs with identical ICC rank multiplicities (`Th:GT:MCM:inverse`):
two MCMs having the same multiplicity sequence $\{m_k\}$ of ICC ranks are related by a gauge
transformation. -/
theorem IsMCMPartition.isGaugeEquivalent_of_mcmRankMult_eq {q n : ℕ} [NeZero q] (hq : 2 ≤ q)
    {p₁ p₂ : Finset (Finset (InteractionVec q n))}
    (hp₁ : IsMCMPartition p₁) (hp₂ : IsMCMPartition p₂)
    (hm : ∀ k, mcmRankMult p₁ k = mcmRankMult p₂ k) :
    IsGaugeEquivalent (p₁.biUnion id) (p₂.biUnion id) := by
  classical
  rcases exists_rankPreservingEquiv_of_mcmRankMult_eq hm with ⟨e, he_rank⟩
  rcases exists_preferredBasis_of_isMCMPartition hq hp₁ with ⟨T₁, hT₁⟩
  rw [IsPreferredBasis_def] at hT₁
  rcases hT₁ with ⟨block₁, hdisj₁, hblock₁⟩
  let block₂ : Finset (InteractionVec q n) → Finset (Fin n) := fun D ↦
    if hD : D ∈ p₂ then block₁ (e.symm ⟨D, hD⟩).1 else ∅
  have hdisj₂ : (p₂ : Set (Finset (InteractionVec q n))).PairwiseDisjoint block₂ := by
    intro D₁ hD₁ D₂ hD₂ hne
    dsimp [Function.onFun, block₂]
    rw [dite_eq_left_of_eq_true (eq_true (Finset.mem_coe.mp hD₁)),
      dite_eq_left_of_eq_true (eq_true (Finset.mem_coe.mp hD₂))]
    have hne1 : (e.symm ⟨D₁, hD₁⟩).1 ≠ (e.symm ⟨D₂, hD₂⟩).1 := fun heq ↦
      hne (congrArg Subtype.val (e.symm.injective (Subtype.ext heq)))
    exact hdisj₁ (e.symm ⟨D₁, hD₁⟩).2 (e.symm ⟨D₂, hD₂⟩).2 hne1
  have hcard₂ : ∀ D ∈ p₂, (block₂ D).card = modelRank D := by
    intro D hD
    dsimp only [block₂]
    rw [dite_eq_left_of_eq_true (eq_true hD)]
    have hr := he_rank (e.symm ⟨D, hD⟩)
    rw [e.apply_symm_apply] at hr
    rw [(hblock₁ _ (e.symm ⟨D, hD⟩).2).1, hr]
  rcases exists_gaugeTransform_preferredBasis_with_blocks hq hp₂ block₂ hdisj₂ hcard₂ with
    ⟨T₂, hT₂⟩
  rw [IsGaugeEquivalent_def]
  refine ⟨T₁ * T₂⁻¹, ?_⟩
  rw [gtModel_mul]
  have heq_img : Papers.arxiv_2606_03429.gtModel T₁ (p₁.biUnion id) =
      Papers.arxiv_2606_03429.gtModel T₂ (p₂.biUnion id) := by
    ext v
    simp only [mem_gtModel_iff, Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨C, hC, hvC⟩
      have hv1 : v ∈ completeBlock (block₁ C) := by
        rw [← (hblock₁ C hC).2, mem_gtModel_iff]; exact hvC
      let D := (e ⟨C, hC⟩).1
      have hD : D ∈ p₂ := (e ⟨C, hC⟩).2
      have hblk : block₂ D = block₁ C := by
        dsimp only [block₂, D]
        rw [dite_eq_left_of_eq_true (eq_true hD), e.symm_apply_apply]
      have hv2 : v ∈ Papers.arxiv_2606_03429.gtModel T₂ D := by rw [hT₂ D hD, hblk]; exact hv1
      rw [mem_gtModel_iff] at hv2
      exact ⟨D, hD, hv2⟩
    · rintro ⟨D, hD, hvD⟩
      have hv2 : v ∈ completeBlock (block₂ D) := by
        rw [← hT₂ D hD, mem_gtModel_iff]; exact hvD
      let C := (e.symm ⟨D, hD⟩).1
      have hC : C ∈ p₁ := (e.symm ⟨D, hD⟩).2
      have hblk : block₂ D = block₁ C := by
        dsimp only [block₂, C]
        rw [dite_eq_left_of_eq_true (eq_true hD)]
      have hv1 : v ∈ Papers.arxiv_2606_03429.gtModel T₁ C := by
        rw [(hblock₁ C hC).2, ← hblk]; exact hv2
      rw [mem_gtModel_iff] at hv1
      exact ⟨C, hC, hv1⟩
  rw [heq_img, gtModel_inv_gtModel]

/-- Full classification of MCM equivalence classes (`Th:GT:MCM`, `Th:GT:MCM:inverse`): two MCMs
are gauge-equivalent if and only if their unique ICC decompositions have the same rank-multiplicity
sequence $\{m_k\}$. -/
theorem isGaugeEquivalent_iff_mcmRankMult_eq {q n : ℕ} [NeZero q] (hq : 2 ≤ q)
    {p₁ p₂ : Finset (Finset (InteractionVec q n))}
    (hp₁ : IsMCMPartition p₁) (hp₂ : IsMCMPartition p₂) :
    IsGaugeEquivalent (p₁.biUnion id) (p₂.biUnion id) ↔
      ∀ k, mcmRankMult p₁ k = mcmRankMult p₂ k := by
  constructor
  · intro h k
    rw [IsGaugeEquivalent_def] at h
    rcases h with ⟨T, hT⟩
    have hgt := hp₁.gtModel T
    have hunion : (p₁.image (Papers.arxiv_2606_03429.gtModel T)).biUnion id =
        p₂.biUnion id := by
      rw [hgt.2.1, hT]
    have hp_eq := IsMCMPartition.unique hq hgt.1 hp₂ hunion
    rw [← hp_eq, mcmRankMult_gtModel]
  · exact hp₁.isGaugeEquivalent_of_mcmRankMult_eq hq hp₂

/-! ### Section 5.2: Coordinate-block MCMs and bijection with integer partitions -/

/-- Any finite family of nonempty pairwise disjoint spin-coordinate subsets defines distinct
coordinate complete components whose union forms an MCM partition of total rank equal to the sum
of block sizes. -/
theorem isMCMPartition_completeBlocks {q n : ℕ} [NeZero q] (hq : 2 ≤ q)
    {ι : Type*} [Fintype ι] (block : ι → Finset (Fin n))
    (hdisj : (Set.univ : Set ι).PairwiseDisjoint block) (hne : ∀ i, (block i).Nonempty) :
    Function.Injective (fun i ↦ completeBlock (q := q) (block i)) ∧
      IsMCMPartition (Finset.univ.image fun i ↦ completeBlock (q := q) (block i)) ∧
      modelRank ((Finset.univ.image fun i ↦ completeBlock (q := q) (block i)).biUnion id) =
        ∑ i : ι, (block i).card ∧
      ∀ k, mcmRankMult (Finset.univ.image fun i ↦ completeBlock (q := q) (block i)) k =
        (Finset.univ.filter fun i : ι ↦ (block i).card = k).card := by
  classical
  have _ : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
  have hsing : ∀ (i : ι) (x : Fin n), x ∈ block i →
      (Pi.single x (1 : ZMod q) : InteractionVec q n) ∈
        completeBlock (q := q) (block i) := by
    intro i x hx
    let v : InteractionVec q n := Pi.single x (1 : ZMod q)
    refine (mem_completeBlock_iff (block i) v).mpr ⟨fun h0 ↦ ?_, fun y hy ↦ ?_⟩
    · have hvx : v x = 0 := by rw [h0]; rfl
      exfalso; simp [v] at hvx
    · by_contra hy_not
      exact hy (Pi.single_eq_of_ne (M := fun _ ↦ ZMod q)
        (fun (h : y = x) ↦ hy_not (h ▸ hx)) (1 : ZMod q))
  have hinj : Function.Injective (fun i ↦ completeBlock (q := q) (block i)) := by
    intro i₁ i₂ heq
    by_contra hnei
    rcases hne i₁ with ⟨x, hx⟩
    have heq' : completeBlock (q := q) (block i₁) = completeBlock (q := q) (block i₂) := heq
    have hsing2 : (Pi.single x (1 : ZMod q) : InteractionVec q n) ∈
        completeBlock (q := q) (block i₂) := heq' ▸ hsing i₁ x hx
    rw [mem_completeBlock_iff] at hsing2
    exact Finset.disjoint_left.mp (hdisj (Set.mem_univ i₁) (Set.mem_univ i₂) hnei)
      hx (hsing2.2 x (by simp [one_ne_zero]))
  let parts : Finset (Finset (InteractionVec q n)) :=
    Finset.univ.image fun i ↦ completeBlock (q := q) (block i)
  have hcomp : ∀ C ∈ parts, C.Nonempty ∧ IsCompleteComponent C := fun C hC ↦ by
    rcases Finset.mem_image.mp hC with ⟨i, _, rfl⟩
    rcases hne i with ⟨x, hx⟩
    exact ⟨⟨Pi.single x (1 : ZMod q), hsing i x hx⟩, isCompleteComponent_completeBlock hq (block i)⟩
  have hind : IsIndependentComponents parts := by
    rw [IsIndependentComponents_def]
    let B : Finset (InteractionVec q n) → Finset (InteractionVec q n) := fun C ↦
      if hC : C ∈ parts then
        (block (Classical.choose (Finset.mem_image.mp hC))).image
          fun x : Fin n ↦ (Pi.single x 1 : InteractionVec q n)
      else ∅
    have hB_eq : ∀ i : ι, B (completeBlock (q := q) (block i)) =
        (block i).image fun x : Fin n ↦ (Pi.single x 1 : InteractionVec q n) := fun i ↦ by
      have hmem : completeBlock (q := q) (block i) ∈ parts :=
        Finset.mem_image_of_mem _ (Finset.mem_univ i)
      dsimp only [B]
      rw [dite_eq_left_of_eq_true (eq_true hmem),
        hinj (Classical.choose_spec (Finset.mem_image.mp hmem)).2]
    have hdisjB : (parts : Set (Finset (InteractionVec q n))).Pairwise Disjoint := by
      intro C₁ hC₁ C₂ hC₂ hneC
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hC₁) with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hC₂) with ⟨i₂, _, rfl⟩
      have hnei : i₁ ≠ i₂ := fun h ↦ hneC (congrArg (fun j ↦ completeBlock (q := q) (block j)) h)
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      rw [mem_completeBlock_iff] at hv₁ hv₂
      have hv_ne : ∃ x, v x ≠ 0 := by by_contra h0; push Not at h0; exact hv₁.1 (funext h0)
      rcases hv_ne with ⟨x, hx⟩
      exact Finset.disjoint_left.mp (hdisj (Set.mem_univ i₁) (Set.mem_univ i₂) hnei)
        (hv₁.2 x hx) (hv₂.2 x hx)
    have hinj_s : Function.Injective (fun y : Fin n ↦ (Pi.single y 1 : InteractionVec q n)) :=
      fun a b h ↦ by
        by_contra hne_ab
        have := congrFun h a
        simp [Pi.single_eq_same, Pi.single_eq_of_ne (M := fun _ ↦ ZMod q) hne_ab 1] at this
    have hbasisB : ∀ C ∈ parts, IsComponentBasis C (B C) := fun C hC ↦ by
      rcases Finset.mem_image.mp hC with ⟨i, _, rfl⟩
      rw [hB_eq i, IsComponentBasis_def]
      refine ⟨?_, ?_, ?_⟩
      · rw [IsIndependentOpSet_def, Fintype.linearIndependent_iff]
        intro c hc ⟨v, hv⟩
        rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩
        have hsum : (∑ u : ((block i).image fun y : Fin n ↦
            (Pi.single y 1 : InteractionVec q n)), c u • (u : InteractionVec q n)) x = 0 := by
          rw [hc]; rfl
        rw [Finset.sum_apply, Finset.sum_eq_single ⟨Pi.single x 1, hv⟩] at hsum
        · simpa using hsum
        · intro u _ hux
          rcases Finset.mem_image.mp u.2 with ⟨y, _, hy⟩
          have hne_xy : x ≠ y := fun h ↦ hux (Subtype.ext (by
            have h1 : (Pi.single y (1 : ZMod q) : InteractionVec q n) = Pi.single x 1 :=
              congrArg (fun z ↦ (Pi.single z 1 : InteractionVec q n)) h.symm
            exact hy.symm.trans h1))
          rw [← hy, Pi.smul_apply, smul_eq_mul,
            Pi.single_eq_of_ne (M := fun _ ↦ ZMod q) hne_xy 1, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro v hv
        have hv' : v ∈ (completeBlock (q := q) (block i) : Set (InteractionVec q n)) := hv
        rw [completeBlock_eq_span] at hv'; exact hv'.1
      · rw [Finset.card_image_of_injective _ hinj_s,
          IsCompleteComponent.modelDim_eq_modelRank hq (isCompleteComponent_completeBlock hq _),
          modelRank_completeBlock hq]
    have hli : LinearIndependent (ZMod q)
        (fun p : (C : parts) × (B C.1) ↦ (p.2 : InteractionVec q n)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc ⟨⟨C₀, hC₀⟩, ⟨v₀, hv₀⟩⟩
      rcases Finset.mem_image.mp hC₀ with ⟨i₀, _, hi₀⟩
      have hv₀_img : v₀ ∈ (block i₀).image
          fun x : Fin n ↦ (Pi.single x 1 : InteractionVec q n) := by
        have h1 : v₀ ∈ B C₀ := hv₀
        rw [← hi₀, hB_eq i₀] at h1
        exact h1
      rcases Finset.mem_image.mp hv₀_img with ⟨x₀, hx₀, hx₀_eq⟩
      have hsum : (∑ p : (C : parts) × (B C.1), c p • (p.2 : InteractionVec q n)) x₀ = 0 := by
        rw [hc]; rfl
      rw [Finset.sum_apply, Finset.sum_eq_single ⟨⟨C₀, hC₀⟩, ⟨v₀, hv₀⟩⟩] at hsum
      · simpa [← hx₀_eq] using hsum
      · intro ⟨⟨C', hC'⟩, ⟨v', hv'⟩⟩ _ hp
        rcases Finset.mem_image.mp hC' with ⟨i, _, hi⟩
        have hv'_img : v' ∈ (block i).image
            fun x : Fin n ↦ (Pi.single x 1 : InteractionVec q n) := by
          have h1 : v' ∈ B C' := hv'
          rw [← hi, hB_eq i] at h1
          exact h1
        rcases Finset.mem_image.mp hv'_img with ⟨x, hx, hxv⟩
        have hne_x : x₀ ≠ x := fun heq ↦ by
          apply hp; subst heq
          have hsame_i : i = i₀ := by
            by_contra hnei
            exact Finset.disjoint_left.mp
              (hdisj (Set.mem_univ i) (Set.mem_univ i₀) hnei) hx hx₀
          subst hsame_i
          have hC_eq : C' = C₀ := hi.symm.trans hi₀
          have hv_eq : v' = v₀ := hxv.symm.trans hx₀_eq
          refine Sigma.ext (Subtype.ext hC_eq) ?_
          subst hC_eq; subst hv_eq; rfl
        have hpx : v' x₀ = 0 := by
          rw [← hxv]; exact Pi.single_eq_of_ne (M := fun _ ↦ ZMod q) hne_x 1
        simp [hpx]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact ⟨B, (isIndependentWithBases_iff_linearIndependent_sigma hdisjB hbasisB).mpr hli⟩
  have hmcm : IsMCMPartition parts := (IsMCMPartition_def parts).mpr ⟨hcomp, hind⟩
  have hrank : modelRank (parts.biUnion id) = ∑ i : ι, (block i).card := by
    rw [(hmcm.modelRank_eq_sum_and_dim hq).1]
    dsimp only [parts]
    rw [Finset.sum_image (fun i₁ _ i₂ _ h ↦ hinj h)]
    exact Finset.sum_congr rfl fun i _ ↦ modelRank_completeBlock hq (block i)
  have hmult : ∀ k, mcmRankMult parts k =
      (Finset.univ.filter fun i : ι ↦ (block i).card = k).card :=
    fun k ↦ by
      unfold mcmRankMult
      refine Finset.card_bij
        (fun C hC ↦ Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp hC).1))
        ?_ ?_ ?_
      · intro C hC
        have hmem := (Finset.mem_filter.mp hC).1
        have hrk := (Finset.mem_filter.mp hC).2
        have hspec := (Classical.choose_spec (Finset.mem_image.mp hmem)).2
        rw [← hspec, modelRank_completeBlock hq] at hrk
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrk⟩
      · intro C₁ hC₁ C₂ hC₂ hEq
        have h1 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hC₁).1)).2
        have h2 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hC₂).1)).2
        rw [← h1, ← h2, hEq]
      · intro i hi
        have hci : completeBlock (q := q) (block i) ∈ parts :=
          Finset.mem_image_of_mem _ (Finset.mem_univ i)
        have hfilt : completeBlock (q := q) (block i) ∈
            parts.filter (fun C ↦ modelRank C = k) :=
          Finset.mem_filter.mpr ⟨hci, by
            rw [modelRank_completeBlock hq]; exact (Finset.mem_filter.mp hi).2⟩
        exact ⟨completeBlock (q := q) (block i), hfilt,
          hinj (Classical.choose_spec (Finset.mem_image.mp hci)).2⟩
  exact ⟨hinj, hmcm, hrank, hmult⟩

/-- The subtype of $q$-state $n$-spin MCMs of rank $r$. -/
abbrev MCMOfRank (q n r : ℕ) : Type :=
  {M : Finset (InteractionVec q n) // IsMCM M ∧ modelRank M = r}

/-- Setoid of gauge equivalence on rank-$r$ MCMs. -/
def mcmSetoidOfRank (q n r : ℕ) : Setoid (MCMOfRank q n r) :=
  Setoid.comap Subtype.val ⟨IsGaugeEquivalent, isGaugeEquivalent_equivalence q n⟩

/-- Equivalence in `mcmSetoidOfRank` unfolds to gauge equivalence of the underlying models. -/
@[simp] theorem mcmSetoidOfRank_iff {q n r : ℕ} (M₁ M₂ : MCMOfRank q n r) :
    @Setoid.r _ (mcmSetoidOfRank q n r) M₁ M₂ ↔ IsGaugeEquivalent M₁.1 M₂.1 :=
  Iff.rfl

/-- Canonical `Nat.Partition r` induced by the ICC ranks of an MCM of rank $r$. -/
noncomputable def mcmRankPartition {q n r : ℕ} (hq : 2 ≤ q) (M : MCMOfRank q n r) :
    Nat.Partition r where
  parts := (Classical.choose ((IsMCM_def M.1).mp M.2.1)).val.map modelRank
  parts_pos := by
    intro k hk
    rcases Multiset.mem_map.mp hk with ⟨C, hC, rfl⟩
    exact (Classical.choose_spec ((IsMCM_def M.1).mp M.2.1)).1.rank_pos hq hC
  parts_sum := by
    have hspec := Classical.choose_spec ((IsMCM_def M.1).mp M.2.1)
    change ∑ C ∈ Classical.choose ((IsMCM_def M.1).mp M.2.1), modelRank C = r
    rw [← (hspec.1.modelRank_eq_sum_and_dim hq).1, hspec.2, M.2.2]

private lemma count_mcmRankPartition {q n r : ℕ} (hq : 2 ≤ q) (M : MCMOfRank q n r) (k : ℕ) :
    Multiset.count k (mcmRankPartition hq M).parts =
      mcmRankMult (Classical.choose ((IsMCM_def M.1).mp M.2.1)) k := by
  classical
  dsimp only [mcmRankPartition]
  rw [mcmRankMult_def, Multiset.count_map]
  change (Finset.filter (fun C ↦ k = modelRank C) _).card =
    (Finset.filter (fun C ↦ modelRank C = k) _).card
  congr 1; ext C; simp [eq_comm]

private lemma count_list_eq_card_filter (l : List ℕ) (k : ℕ) :
    (Finset.univ.filter fun i : Fin l.length ↦ l[i] = k).card = l.count k := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [Finset.card_filter] at ih ⊢
    simp only [Fin.getElem_fin] at ih
    simp only [List.length_cons, Fin.sum_univ_succ, Fin.getElem_fin, Fin.val_zero, Fin.val_succ,
      List.getElem_cons_zero, List.getElem_cons_succ, List.count_cons, beq_iff_eq]
    rw [ih]; by_cases ha : a = k <;> simp [ha, add_comm]

private def coordBlocksOfList {n r : ℕ} (l : List ℕ) (hl_sum : l.sum = r) (hr : r ≤ n) :
    {block : Fin l.length → Finset (Fin n) //
      (Set.univ : Set (Fin l.length)).PairwiseDisjoint block ∧
      ∀ i, (block i).card = l[i]} := by
  let offset : Fin l.length → ℕ := fun i ↦ ∑ j : Fin l.length, if j < i then l[j] else 0
  have hsum_l : ∑ i : Fin l.length, l[i.1] = r := by
    simpa [Fin.getElem_fin] using (Fin.sum_univ_getElem l).symm ▸ hl_sum
  have hdisj_fin : ∀ i₁ i₂ : Fin l.length, i₁ ≠ i₂ →
      ∀ x : Fin n, ¬(offset i₁ ≤ x.1 ∧ x.1 < offset i₁ + l[i₁] ∧
        offset i₂ ≤ x.1 ∧ x.1 < offset i₂ + l[i₂]) := by
    have hle_sum : ∀ {a b : Fin l.length}, a < b → offset a + l[a] ≤ offset b := fun {a b} hab ↦ by
      have hlt_sub : ∀ j : Fin l.length,
          j < a → j ∈ (Finset.univ.filter (fun j : Fin l.length ↦ j < b)).erase a :=
        fun j hj ↦ Finset.mem_erase.mpr
          ⟨ne_of_lt hj, Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_trans hj hab⟩⟩
      calc offset a + l[a]
          = (∑ j ∈ Finset.univ.filter (fun j : Fin l.length ↦ j < a), l[j]) + l[a] := by
              simp [offset, Finset.sum_filter]
        _ ≤ (∑ j ∈ (Finset.univ.filter (fun j : Fin l.length ↦ j < b)).erase a, l[j]) + l[a] :=
            Nat.add_le_add_right
              (Finset.sum_le_sum_of_subset fun j hj ↦ hlt_sub j (Finset.mem_filter.mp hj).2) _
        _ = ∑ j ∈ Finset.univ.filter (fun j : Fin l.length ↦ j < b), l[j] := by
            rw [add_comm]
            exact Finset.add_sum_erase (Finset.univ.filter (fun j : Fin l.length ↦ j < b))
              (fun j ↦ l[j]) (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩)
        _ = offset b := by simp [offset, Finset.sum_filter]
    intro i₁ i₂ hne x ⟨h1l, h1r, h2l, h2r⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hle_sum hlt; omega
    · have := hle_sum hgt; omega
  have hbound : ∀ i : Fin l.length, offset i + l[i] ≤ n := fun i ↦ by
    have hnot : i ∉ Finset.univ.filter (fun j : Fin l.length ↦ j < i) := by simp
    have hsum1 : offset i + l[i] =
        ∑ j ∈ insert i (Finset.univ.filter (fun j : Fin l.length ↦ j < i)), l[j] := by
      rw [Finset.sum_insert hnot, add_comm]; simp [offset, Finset.sum_filter]
    have hsum2 : ∑ j ∈ insert i (Finset.univ.filter (fun j : Fin l.length ↦ j < i)), l[j] ≤
        ∑ j : Fin l.length, l[j] := Finset.sum_le_sum_of_subset fun _ _ ↦ Finset.mem_univ _
    simp only [Fin.getElem_fin] at hsum1 hsum2 ⊢
    omega
  let block : Fin l.length → Finset (Fin n) := fun i ↦
    Finset.univ.filter fun x : Fin n ↦ offset i ≤ x.1 ∧ x.1 < offset i + l[i]
  refine ⟨block, ?_, ?_⟩
  · intro i₁ _ i₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have h1 := (Finset.mem_filter.mp hx₁).2
    have h2 := (Finset.mem_filter.mp hx₂).2
    exact hdisj_fin i₁ i₂ hne x ⟨h1.1, h1.2, h2.1, h2.2⟩
  · intro i
    have hbnd := hbound i
    refine (Finset.card_bij (t := (Finset.univ : Finset (Fin l[i])))
      (fun x hx ↦ ⟨x.1 - offset i, by have hx' := (Finset.mem_filter.mp hx).2; omega⟩)
      ?_ ?_ ?_).trans (Finset.card_fin l[i])
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1a := (Finset.mem_filter.mp hx₁).2.1
      have h2a := (Finset.mem_filter.mp hx₂).2.1
      have hval : x₁.1 - offset i = x₂.1 - offset i := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro t _
      have ht : t.1 < l[i] := t.isLt
      simp only [Fin.getElem_fin] at hbnd ht ⊢
      refine ⟨⟨offset i + t.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · dsimp; omega
      · exact Fin.ext (by dsimp; omega)

private noncomputable def coordBlockMCMOfPartition {q n r : ℕ} [NeZero q] (hq : 2 ≤ q)
    (hr : r ≤ n) (P : Nat.Partition r) : MCMOfRank q n r := by
  classical
  let l : List ℕ := P.parts.toList
  have hl_sum : l.sum = r := by
    dsimp [l]; rw [← Multiset.sum_coe, Multiset.coe_toList]; exact P.parts_sum
  have hl_pos : ∀ i : Fin l.length, 0 < l[i] := fun i ↦
    P.parts_pos (Multiset.mem_toList.mp (List.getElem_mem i.2))
  rcases coordBlocksOfList l hl_sum hr with ⟨block, hdisj, hcard⟩
  have hne : ∀ i, (block i).Nonempty := fun i ↦
    Finset.card_pos.mp (by rw [hcard i]; exact hl_pos i)
  have hcb := isMCMPartition_completeBlocks (q := q) hq block hdisj hne
  let parts : Finset (Finset (InteractionVec q n)) :=
    Finset.univ.image fun i ↦ completeBlock (q := q) (block i)
  have hrank : modelRank (parts.biUnion id) = r := by
    rw [hcb.2.2.1]; simp_rw [hcard]; simp only [Fin.getElem_fin]
    rw [← hl_sum, Fin.sum_univ_getElem l]
  exact ⟨parts.biUnion id, (IsMCM_def _).mpr ⟨parts, hcb.2.1, rfl⟩, hrank⟩

/-- Equivalence between gauge-equivalence classes of rank-$r$ MCMs ($r \le n$) and integer
partitions `Nat.Partition r` (Section 5.2, independent of $q \ge 2$). -/
noncomputable def mcmClassPartitionEquiv {q n r : ℕ} [NeZero q] (hq : 2 ≤ q) (hr : r ≤ n) :
    Quotient (mcmSetoidOfRank q n r) ≃ Nat.Partition r where
  toFun := Quotient.lift (mcmRankPartition hq) fun M₁ M₂ h ↦ by
    have hp₁ := Classical.choose_spec ((IsMCM_def M₁.1).mp M₁.2.1)
    have hp₂ := Classical.choose_spec ((IsMCM_def M₂.1).mp M₂.2.1)
    have hge : IsGaugeEquivalent M₁.1 M₂.1 := (mcmSetoidOfRank_iff M₁ M₂).mp h
    have heq : IsGaugeEquivalent ((Classical.choose ((IsMCM_def M₁.1).mp M₁.2.1)).biUnion id)
        ((Classical.choose ((IsMCM_def M₂.1).mp M₂.2.1)).biUnion id) := by
      simpa only [hp₁.2, hp₂.2] using hge
    have hm := (isGaugeEquivalent_iff_mcmRankMult_eq hq hp₁.1 hp₂.1).mp heq
    ext k
    rw [count_mcmRankPartition, count_mcmRankPartition, hm k]
  invFun P := Quotient.mk _ (coordBlockMCMOfPartition hq hr P)
  left_inv qm := by
    induction qm using Quotient.inductionOn with | _ M =>
    apply Quotient.sound
    change IsGaugeEquivalent (coordBlockMCMOfPartition hq hr (mcmRankPartition hq M)).1 M.1
    classical
    let P := mcmRankPartition hq M
    let l : List ℕ := P.parts.toList
    have hl_sum : l.sum = r := by
      dsimp [l]; rw [← Multiset.sum_coe, Multiset.coe_toList]; exact P.parts_sum
    have hl_pos : ∀ i : Fin l.length, 0 < l[i] := fun i ↦
      P.parts_pos (Multiset.mem_toList.mp (List.getElem_mem i.2))
    let blk := coordBlocksOfList l hl_sum hr
    have hne : ∀ i, (blk.1 i).Nonempty := fun i ↦
      Finset.card_pos.mp (by rw [blk.2.2 i]; exact hl_pos i)
    have hcb := isMCMPartition_completeBlocks (q := q) hq blk.1 blk.2.1 hne
    let parts₀ : Finset (Finset (InteractionVec q n)) :=
      Finset.univ.image fun i ↦ completeBlock (q := q) (blk.1 i)
    have hspec := Classical.choose_spec ((IsMCM_def M.1).mp M.2.1)
    rw [← hspec.2]
    change IsGaugeEquivalent (parts₀.biUnion id)
      ((Classical.choose ((IsMCM_def M.1).mp M.2.1)).biUnion id)
    apply hcb.2.1.isGaugeEquivalent_of_mcmRankMult_eq hq hspec.1
    intro k
    rw [hcb.2.2.2 k, ← count_mcmRankPartition hq M k]
    change (Finset.univ.filter fun i : Fin l.length ↦ (blk.1 i).card = k).card =
      Multiset.count k P.parts
    simp_rw [blk.2.2, count_list_eq_card_filter l k]
    rw [← Multiset.coe_count, Multiset.coe_toList]
  right_inv P := by
    classical
    change mcmRankPartition hq (coordBlockMCMOfPartition hq hr P) = P
    ext k
    let l : List ℕ := P.parts.toList
    have hl_sum : l.sum = r := by
      dsimp [l]; rw [← Multiset.sum_coe, Multiset.coe_toList]; exact P.parts_sum
    have hl_pos : ∀ i : Fin l.length, 0 < l[i] := fun i ↦
      P.parts_pos (Multiset.mem_toList.mp (List.getElem_mem i.2))
    let blk := coordBlocksOfList l hl_sum hr
    have hne : ∀ i, (blk.1 i).Nonempty := fun i ↦
      Finset.card_pos.mp (by rw [blk.2.2 i]; exact hl_pos i)
    have hcb := isMCMPartition_completeBlocks (q := q) hq blk.1 blk.2.1 hne
    let parts₀ : Finset (Finset (InteractionVec q n)) :=
      Finset.univ.image fun i ↦ completeBlock (q := q) (blk.1 i)
    have hspec := Classical.choose_spec
      ((IsMCM_def (coordBlockMCMOfPartition (q := q) hq hr P).1).mp
        (coordBlockMCMOfPartition (q := q) hq hr P).2.1)
    have hpeq := IsMCMPartition.unique hq hspec.1 hcb.2.1 hspec.2
    rw [count_mcmRankPartition, hpeq, hcb.2.2.2 k]
    simp_rw [blk.2.2, count_list_eq_card_filter l k]
    rw [← Multiset.coe_count, Multiset.coe_toList]

/-- For every $q \ge 2$ and $r \le n$, the number of gauge-equivalence classes of rank-$r$ MCMs in
an $n$-spin $q$-state system equals the integer partition number $|\mathrm{Partition}(r)|$,
independently of $q$ (Section 5.2). -/
theorem card_mcmClasses_eq_card_partition {q n r : ℕ} [NeZero q] (hq : 2 ≤ q) (hr : r ≤ n) :
    Nat.card (Quotient (mcmSetoidOfRank q n r)) = Fintype.card (Nat.Partition r) := by
  rw [Nat.card_congr (mcmClassPartitionEquiv hq hr), Nat.card_eq_fintype_card]

private lemma partition_count_mul_le {r : ℕ} (P : Nat.Partition r) (k : ℕ) :
    k * Multiset.count k P.parts ≤ r := by
  have hle : Multiset.replicate (Multiset.count k P.parts) k ≤ P.parts :=
    Multiset.le_iff_count.mpr fun a ↦ by
      by_cases ha : a = k
      · subst ha; simp
      · simp [Multiset.count_replicate, Ne.symm ha]
  obtain ⟨rest, hrest⟩ := Multiset.le_iff_exists_add.mp hle
  calc k * Multiset.count k P.parts
      = (Multiset.replicate (Multiset.count k P.parts) k).sum := by
          simp [Multiset.sum_replicate, smul_eq_mul, mul_comm]
    _ ≤ (Multiset.replicate (Multiset.count k P.parts) k + rest).sum := by
          rw [Multiset.sum_add]; exact Nat.le_add_right _ _
    _ = P.parts.sum := by rw [← hrest]
    _ = r := P.parts_sum

private lemma sum_Icc_count_mul (r : ℕ) (m : Multiset ℕ) (hm : ∀ a ∈ m, 1 ≤ a ∧ a ≤ r) :
    ∑ k ∈ Finset.Icc 1 r, k * Multiset.count k m = m.sum := by
  induction m using Multiset.induction with
  | empty => simp
  | @cons a m ih =>
    have ha := hm a (Multiset.mem_cons_self a m)
    have hma : ∀ x ∈ m, 1 ≤ x ∧ x ≤ r := fun x hx ↦ hm x (Multiset.mem_cons_of_mem hx)
    simp only [Multiset.count_cons, mul_add, Finset.sum_add_distrib, ih hma,
      Multiset.sum_cons, mul_ite, mul_one, mul_zero]
    have hsingle : (∑ k ∈ Finset.Icc 1 r, if k = a then k else 0) = a := by
      rw [Finset.sum_ite_eq']
      simp [Finset.mem_Icc, ha.1, ha.2]
    rw [hsingle, add_comm]

private lemma partition_sum_eq_sum_count {r : ℕ} (P : Nat.Partition r) :
    ∑ k ∈ Finset.Icc 1 r, k * Multiset.count k P.parts = r := by
  rw [sum_Icc_count_mul r P.parts, P.parts_sum]
  intro a ha
  have hpos := P.parts_pos ha
  have hle := partition_count_mul_le P a
  have hcnt : 1 ≤ Multiset.count a P.parts := Multiset.count_pos.mpr ha
  exact ⟨hpos, by nlinarith⟩

private noncomputable def partitionEquiv4Tuple :
    Nat.Partition 4 ≃
      {t : Fin 5 × Fin 3 × Fin 2 × Fin 2 //
        t.1.1 + 2 * t.2.1.1 + 3 * t.2.2.1.1 + 4 * t.2.2.2.1 = 4} where
  toFun P :=
    ⟨(⟨Multiset.count 1 P.parts, by have := partition_count_mul_le P 1; omega⟩,
      ⟨Multiset.count 2 P.parts, by have := partition_count_mul_le P 2; omega⟩,
      ⟨Multiset.count 3 P.parts, by have := partition_count_mul_le P 3; omega⟩,
      ⟨Multiset.count 4 P.parts, by have := partition_count_mul_le P 4; omega⟩), by
      have hs := partition_sum_eq_sum_count P
      simp [Finset.sum_Icc_succ_top] at hs
      omega⟩
  invFun t :=
    ⟨Multiset.replicate t.1.1.1 1 + Multiset.replicate t.1.2.1.1 2 +
        Multiset.replicate t.1.2.2.1.1 3 + Multiset.replicate t.1.2.2.2.1 4,
      by intro a ha; simp only [Multiset.mem_add, Multiset.mem_replicate] at ha; omega,
      by have ht := t.2; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]; omega⟩
  left_inv P := by
    ext k
    simp only [Multiset.count_add, Multiset.count_replicate, eq_comm]
    by_cases hk1 : k = 1
    · subst hk1; simp
    · by_cases hk2 : k = 2
      · subst hk2; simp
      · by_cases hk3 : k = 3
        · subst hk3; simp
        · by_cases hk4 : k = 4
          · subst hk4; simp
          · have hk0 : Multiset.count k P.parts = 0 := by
              by_contra hne
              have hmem : k ∈ P.parts := Multiset.count_pos.mp (Nat.pos_of_ne_zero hne)
              have hpos := P.parts_pos hmem
              have hle : k ≤ 4 := by
                have := partition_count_mul_le P k
                nlinarith [Nat.pos_of_ne_zero hne]
              omega
            simp [hk1, hk2, hk3, hk4, hk0]
  right_inv t := by
    ext <;> simp [Multiset.count_add, Multiset.count_replicate]

private noncomputable def partitionEquiv3Tuple :
    Nat.Partition 3 ≃
      {t : Fin 4 × Fin 2 × Fin 2 // t.1.1 + 2 * t.2.1.1 + 3 * t.2.2.1 = 3} where
  toFun P :=
    ⟨(⟨Multiset.count 1 P.parts, by have := partition_count_mul_le P 1; omega⟩,
      ⟨Multiset.count 2 P.parts, by have := partition_count_mul_le P 2; omega⟩,
      ⟨Multiset.count 3 P.parts, by have := partition_count_mul_le P 3; omega⟩), by
      have hs := partition_sum_eq_sum_count P
      simp [Finset.sum_Icc_succ_top] at hs
      omega⟩
  invFun t :=
    ⟨Multiset.replicate t.1.1.1 1 + Multiset.replicate t.1.2.1.1 2 +
        Multiset.replicate t.1.2.2.1 3,
      by intro a ha; simp only [Multiset.mem_add, Multiset.mem_replicate] at ha; omega,
      by have ht := t.2; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]; omega⟩
  left_inv P := by
    ext k
    simp only [Multiset.count_add, Multiset.count_replicate, eq_comm]
    by_cases hk1 : k = 1
    · subst hk1; simp
    · by_cases hk2 : k = 2
      · subst hk2; simp
      · by_cases hk3 : k = 3
        · subst hk3; simp
        · have hk0 : Multiset.count k P.parts = 0 := by
            by_contra hne
            have hmem : k ∈ P.parts := Multiset.count_pos.mp (Nat.pos_of_ne_zero hne)
            have hpos := P.parts_pos hmem
            have hle : k ≤ 3 := by
              have := partition_count_mul_le P k
              nlinarith [Nat.pos_of_ne_zero hne]
            omega
          simp [hk1, hk2, hk3, hk0]
  right_inv t := by
    ext <;> simp [Multiset.count_add, Multiset.count_replicate]

private noncomputable def partitionEquiv2Tuple :
    Nat.Partition 2 ≃ {t : Fin 3 × Fin 2 // t.1.1 + 2 * t.2.1 = 2} where
  toFun P :=
    ⟨(⟨Multiset.count 1 P.parts, by have := partition_count_mul_le P 1; omega⟩,
      ⟨Multiset.count 2 P.parts, by have := partition_count_mul_le P 2; omega⟩), by
      have hs := partition_sum_eq_sum_count P
      simp [Finset.sum_Icc_succ_top] at hs
      omega⟩
  invFun t :=
    ⟨Multiset.replicate t.1.1.1 1 + Multiset.replicate t.1.2.1 2,
      by intro a ha; simp only [Multiset.mem_add, Multiset.mem_replicate] at ha; omega,
      by have ht := t.2; simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]; omega⟩
  left_inv P := by
    ext k
    simp only [Multiset.count_add, Multiset.count_replicate, eq_comm]
    by_cases hk1 : k = 1
    · subst hk1; simp
    · by_cases hk2 : k = 2
      · subst hk2; simp
      · have hk0 : Multiset.count k P.parts = 0 := by
          by_contra hne
          have hmem : k ∈ P.parts := Multiset.count_pos.mp (Nat.pos_of_ne_zero hne)
          have hpos := P.parts_pos hmem
          have hle : k ≤ 2 := by
            have := partition_count_mul_le P k
            nlinarith [Nat.pos_of_ne_zero hne]
          omega
        simp [hk1, hk2, hk0]
  right_inv t := by
    ext <;> simp [Multiset.count_add, Multiset.count_replicate]

/-- Small-rank checks from Section 5.2: there are $2$, $3$, and $5$ equivalence classes of MCMs of
rank $r = 2, 3, 4$, respectively. -/
theorem card_partition_examples :
    Fintype.card (Nat.Partition 2) = 2 ∧
      Fintype.card (Nat.Partition 3) = 3 ∧
      Fintype.card (Nat.Partition 4) = 5 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Fintype.card_congr partitionEquiv2Tuple]; decide
  · rw [Fintype.card_congr partitionEquiv3Tuple]; decide
  · rw [Fintype.card_congr partitionEquiv4Tuple]; decide

end Papers.arxiv_2606_03429
