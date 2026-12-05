module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy M. Dover, "Nests and nest
   accessories", arXiv:2610.05514, https://arxiv.org/abs/2610.05514. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_05514.QMinusOneReplaceability
public import Papers.arxiv_2610_05514.QMinusOneCompanions
public import Papers.arxiv_2610_05514.Stitching

/-!
# Sections 3–6: Replaceable $2(q - 1)$-Nests, Complexes, and Small-Order Instances

Formalization of structural consequences and concrete small-order instantiations from:
- **Title**: Nests and nest accessories
- **Authors**: Jeremy M. Dover
- **arXiv**: `arXiv:2610.05514`
- **License**: CC BY 4.0 (<http://creativecommons.org/licenses/by/4.0/>)

## Main definitions and results

* `Papers.arxiv_2610_05514.two_mul_qMinusOne_spread_remainder_ncard`: **Section 4**, showing that
  any $2(q - 1)$-nest in $M(q)$ covers $q^2 - 1$ points and leaves exactly $2$ lines of the
  regular spread $\mathcal{S}$ uncovered.
* `Papers.arxiv_2610_05514.isBruckReplaceableNest_union_of_disjoint`: **Section 4 & Theorem 6.4**,
  showing that the disjoint union of two Bruck-replaceable $(q - 1)$-nests with the same Bruck
  kernel generator $\omega$ (such as the companion nests of Theorem 6.4) is a Bruck-replaceable
  $2(q - 1)$-nest.
* `Papers.arxiv_2610_05514.isReplaceableComplex_of_pairwiseDisjoint_circles`,
  `Papers.arxiv_2610_05514.isReplaceableComplex_of_two_disjoint_nests`: **Section 5**, showing
  that sets of pairwise disjoint circles (pure-regulus complexes) and pairs of disjoint
  hemi-replaceable nests (including the companion $(q - 1)$-nests of Theorem 6.4) form
  replaceable complexes.
* `Papers.arxiv_2610_05514.miquelianM3_counts`, `Papers.arxiv_2610_05514.miquelianM5_counts`,
  `Papers.arxiv_2610_05514.miquelianM7_counts`,
  `Papers.arxiv_2610_05514.gf7_companion_parameters_opposite_bakerEbert`: **Sections 3–6**,
  concrete verified instances on $M(3)$, $M(5)$, and $M(7)$ including the two companion
  $(q - 1)$-nest parameters $b_1 = 1$ and $b_2 = 5 \equiv -2 \pmod 7$ over $\mathbb{F}_7$.
-/

@[expose] public section

open scoped OnePoint
open Function

namespace Papers.arxiv_2610_05514

section DisjointUnionsAndComplexes

variable {K : Type*} [Field K]

/-- **Section 4 ($2(q - 1)$-nest uncovered lines)**: if $N$ is a $2(q - 1)$-nest in $M(q)$, then
$|\mathrm{nestPoints}(N)| = q^2 - 1$ and the set of lines of the regular spread $\mathcal{S}$ not
belonging to $\bigcup_{C \in N} \mathbf{J}'' C$ has cardinality $2$. -/
theorem two_mul_qMinusOne_spread_remainder_ncard [Finite K] {σ : K ≃+* K}
    (hσ : CircleGeometry.IsQuadraticInvolution σ)
    {N : Set (CircleGeometry.MiquelianCircle σ)}
    (hN : IsTNest σ N (2 * (Nat.card (CircleGeometry.miquelianSubfield σ) - 1))) :
    (nestPoints σ N).ncard = Nat.card (CircleGeometry.miquelianSubfield σ) ^ 2 - 1 ∧
      (desarguesianSpread σ \ (⋃ C ∈ N, jLine σ '' C.1)).ncard = 2 := by
  let q := Nat.card (CircleGeometry.miquelianSubfield σ)
  have hq2 : 2 ≤ q := hσ.two_le_natCard_miquelianSubfield
  have hq_pos : 0 < q := by omega
  have hq1_le : 1 ≤ q := Nat.one_le_of_lt hq_pos
  have hq2_ge1 : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q hq_pos
  have h2mul := hN.two_mul_ncard_nestPoints hσ
  have hpts_card : (nestPoints σ N).ncard = q ^ 2 - 1 := by
    have h2eq : 2 * (nestPoints σ N).ncard = 2 * (q ^ 2 - 1) := by
      calc 2 * (nestPoints σ N).ncard = 2 * (q - 1) * (q + 1) := h2mul
        _ = 2 * ((q - 1) * (q + 1)) := by ring
        _ = 2 * (q ^ 2 - 1) := by congr 1; zify [hq2_ge1, hq1_le]; ring
    omega
  refine ⟨hpts_card, ?_⟩
  have hunion_eq : (⋃ C ∈ N, jLine σ '' C.1) = jLine σ '' nestPoints σ N := by
    ext U
    simp only [Set.mem_iUnion, Set.mem_image, mem_nestPoints_iff]
    constructor
    · rintro ⟨C, hCN, z, hzC, rfl⟩
      exact ⟨z, ⟨C, hCN, hzC⟩, rfl⟩
    · rintro ⟨z, ⟨C, hCN, hzC⟩, rfl⟩
      exact ⟨C, hCN, z, hzC, rfl⟩
  have hsub : (⋃ C ∈ N, jLine σ '' C.1) ⊆ desarguesianSpread σ := by
    rw [hunion_eq]; rintro _ ⟨z, _, rfl⟩; exact ⟨z, rfl⟩
  have hS_card : (desarguesianSpread σ).ncard = q ^ 2 + 1 := by
    rw [desarguesianSpread_def, Set.ncard_range_of_injective (jLine_injective σ)]
    change Nat.card (Option K) = q ^ 2 + 1
    have hpunit : Nat.card PUnit.{1} = 1 := Nat.card_unique
    rw [Nat.card_congr (Equiv.optionEquivSumPUnit K), Nat.card_sum, hpunit,
      hσ.natCard_eq_sq]
  have hdiff := Set.ncard_sdiff hsub (Set.toFinite _)
  rw [hunion_eq, Set.ncard_image_of_injective _ (jLine_injective σ), hpts_card, hS_card] at hdiff
  rw [hunion_eq, hdiff]
  have hsq : 1 ≤ Nat.card (CircleGeometry.miquelianSubfield σ) ^ 2 := hq2_ge1
  omega

/-- **Section 4 & Theorem 6.4 (Bruck replaceability of disjoint nest unions)**: if $N_1$ and $N_2$
are Bruck-replaceable nests with the same Bruck kernel generator $\omega$ and disjoint point sets
`nestPoints σ N₁` and `nestPoints σ N₂`, then $N_1 \cup N_2$ is a Bruck-replaceable nest. -/
theorem isBruckReplaceableNest_union_of_disjoint [Finite K] {σ : K ≃+* K}
    (hσ : CircleGeometry.IsQuadraticInvolution σ)
    {N₁ N₂ : Set (CircleGeometry.MiquelianCircle σ)}
    (hdisj_pts : Disjoint (nestPoints σ N₁) (nestPoints σ N₂))
    {ω : Kˣ} (hω : IsPrimitiveRoot ω (Nat.card K - 1))
    {L₁ L₂ : CircleGeometry.MiquelianCircle σ →
      Submodule (CircleGeometry.miquelianSubfield σ) (K × K)}
    (hNest₁ : IsNest σ N₁)
    (hL₁ : ∀ C ∈ N₁, L₁ C ∈ Projectivization.oppositeRegulus (jLine σ '' C.1))
    (hspread₁ : Projectivization.IsSpread 2
      ((desarguesianSpread σ \ (⋃ C ∈ N₁, jLine σ '' C.1)) ∪
        (⋃ C ∈ N₁, bruckHalfRegulus σ ω (L₁ C))))
    (hNest₂ : IsNest σ N₂)
    (hL₂ : ∀ C ∈ N₂, L₂ C ∈ Projectivization.oppositeRegulus (jLine σ '' C.1))
    (hspread₂ : Projectivization.IsSpread 2
      ((desarguesianSpread σ \ (⋃ C ∈ N₂, jLine σ '' C.1)) ∪
        (⋃ C ∈ N₂, bruckHalfRegulus σ ω (L₂ C)))) :
    IsBruckReplaceableNest σ (N₁ ∪ N₂) := by
  classical
  let F := CircleGeometry.miquelianSubfield σ
  let q := Nat.card F
  have hq2 : 2 ≤ q := hσ.two_le_natCard_miquelianSubfield
  have hq_pos : 0 < q := by omega
  have hq1_le : 1 ≤ q := Nat.one_le_of_lt hq_pos
  have hq2_ge1 : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q hq_pos
  have hcardK : Nat.card K = q ^ 2 := hσ.natCard_eq_sq
  have hdisj_circ : Disjoint N₁ N₂ := by
    rw [Set.disjoint_left]
    intro C hC₁ hC₂
    obtain ⟨z, hzC⟩ := Set.nonempty_of_ncard_ne_zero (by
      rw [← Nat.card_coe_set_eq, (CircleGeometry.hasOrder_miquelianPlane hσ).1 C]; omega)
    exact Set.disjoint_left.mp hdisj_pts
      ((mem_nestPoints_iff σ N₁ z).mpr ⟨C, hC₁, hzC⟩)
      ((mem_nestPoints_iff σ N₂ z).mpr ⟨C, hC₂, hzC⟩)
  refine ⟨fun z ↦ ?_, ω, hω, fun C ↦ if C ∈ N₁ then L₁ C else L₂ C, fun C hC ↦ ?_, ?_⟩
  · have hpart : { E ∈ N₁ ∪ N₂ | z ∈ E.1 } =
        { E ∈ N₁ | z ∈ E.1 } ∪ { E ∈ N₂ | z ∈ E.1 } := by
      ext E; simp
    rw [hpart]
    by_cases hz₁ : z ∈ nestPoints σ N₁
    · have hz₂ : z ∉ nestPoints σ N₂ := Set.disjoint_left.mp hdisj_pts hz₁
      have hemp₂ : { E ∈ N₂ | z ∈ E.1 } = ∅ := by
        ext E; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun hE hzE ↦ hz₂ ((mem_nestPoints_iff σ N₂ z).mpr ⟨E, hE, hzE⟩)
      rw [hemp₂, Set.union_empty]
      exact hNest₁ z
    · have hemp₁ : { E ∈ N₁ | z ∈ E.1 } = ∅ := by
        ext E; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun hE hzE ↦ hz₁ ((mem_nestPoints_iff σ N₁ z).mpr ⟨E, hE, hzE⟩)
      rw [hemp₁, Set.empty_union]
      exact hNest₂ z
  · dsimp only
    rcases hC with hC₁ | hC₂
    · rw [ite_eq_left hC₁]; exact hL₁ C hC₁
    · rw [ite_eq_right (Set.disjoint_right.mp hdisj_circ hC₂)]; exact hL₂ C hC₂
  · -- Prove spread property of `(S \ (R₁ ∪ R₂)) ∪ (T₁ ∪ T₂)` from `hspread₁` and `hspread₂`.
    let R₁ := ⋃ C ∈ N₁, jLine σ '' C.1
    let R₂ := ⋃ C ∈ N₂, jLine σ '' C.1
    let T₁ := ⋃ C ∈ N₁, bruckHalfRegulus σ ω (L₁ C)
    let T₂ := ⋃ C ∈ N₂, bruckHalfRegulus σ ω (L₂ C)
    have hR₁_pts : R₁ = jLine σ '' nestPoints σ N₁ := by
      ext U; simp only [R₁, Set.mem_iUnion, Set.mem_image, mem_nestPoints_iff]
      exact ⟨fun ⟨C, hC, z, hz, hU⟩ ↦ ⟨z, ⟨C, hC, hz⟩, hU⟩,
        fun ⟨z, ⟨C, hC, hz⟩, hU⟩ ↦ ⟨C, hC, z, hz, hU⟩⟩
    have hR₂_pts : R₂ = jLine σ '' nestPoints σ N₂ := by
      ext U; simp only [R₂, Set.mem_iUnion, Set.mem_image, mem_nestPoints_iff]
      exact ⟨fun ⟨C, hC, z, hz, hU⟩ ↦ ⟨z, ⟨C, hC, hz⟩, hU⟩,
        fun ⟨z, ⟨C, hC, hz⟩, hU⟩ ↦ ⟨C, hC, z, hz, hU⟩⟩
    have hR_disj : Disjoint R₁ R₂ := by
      rw [hR₁_pts, hR₂_pts]
      exact Set.disjoint_image_of_injective (jLine_injective σ) hdisj_pts
    have hT_union : (⋃ C ∈ N₁ ∪ N₂,
        bruckHalfRegulus σ ω (if C ∈ N₁ then L₁ C else L₂ C)) = T₁ ∪ T₂ := by
      ext M
      simp only [T₁, T₂, Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro ⟨C, hC₁ | hC₂, hM⟩
        · rw [ite_eq_left hC₁] at hM; exact Or.inl ⟨C, hC₁, hM⟩
        · rw [ite_eq_right (Set.disjoint_right.mp hdisj_circ hC₂)] at hM; exact Or.inr ⟨C, hC₂, hM⟩
      · rintro (⟨C, hC₁, hM⟩ | ⟨C, hC₂, hM⟩)
        · exact ⟨C, Or.inl hC₁, by rwa [ite_eq_left hC₁]⟩
        · exact ⟨C, Or.inr hC₂, by rwa [ite_eq_right (Set.disjoint_right.mp hdisj_circ hC₂)]⟩
    have hR_union : (⋃ C ∈ N₁ ∪ N₂, jLine σ '' C.1) = R₁ ∪ R₂ := by
      ext U; simp [R₁, R₂, or_and_right, exists_or]
    rw [hR_union, hT_union]
    -- Every line in `T_i` covers vectors only in `⋃_{U ∈ R_i} U`, so `T₁` and `T₂` are
    -- pairwise disjoint from each other and from `S \ (R₁ ∪ R₂)`.
    have hpow_j : ∀ (z : OnePoint K) (m : ℕ) (w : K × K),
        w ∈ jLine σ z → (bruckKernelMap σ ω ^ m) w ∈ jLine σ z := by
      intro z m
      induction m with
      | zero => intro w hw; simpa using hw
      | succ r ih =>
        intro w hw
        rw [pow_succ', mul_apply_eq_comp]
        have hmem : (bruckKernelMap σ ω ^ r) w ∈ jLine σ z := ih w hw
        have himg : (bruckKernelMap σ ω) ((bruckKernelMap σ ω ^ r) w) ∈
            (jLine σ z).map (bruckKernelMap σ ω).toLinearMap := ⟨_, hmem, rfl⟩
        rwa [bruckKernelMap_preserves_jLine] at himg
    have hT₁_vec : ∀ M ∈ T₁, ∀ v ∈ M, v ≠ 0 → ∃ U ∈ R₁, v ∈ U := by
      intro M hMT₁ v hvM hv0
      simp only [T₁, Set.mem_iUnion] at hMT₁
      rcases hMT₁ with ⟨C, hC₁, j, rfl⟩
      have hC_reg : Projectivization.IsRegulus 2 (jLine σ '' C.1) :=
        (jLine_image_isRegulus_iff hσ C.1).mpr C.2
      have hM_opp : (L₁ C).map ((bruckKernelMap σ ω ^ (2 * j)).toLinearMap) ∈
          Projectivization.oppositeRegulus (jLine σ '' C.1) := by
        have hopp := hL₁ C hC₁
        rw [Projectivization.mem_oppositeRegulus_iff] at hopp ⊢
        refine ⟨(bruckKernelMap σ ω ^ (2 * j)).finrank_map_eq (L₁ C) ▸ hopp.1, ?_⟩
        rintro _ ⟨z, hz, rfl⟩ hdisj
        apply hopp.2 (jLine σ z) ⟨z, hz, rfl⟩
        rw [Submodule.disjoint_def] at hdisj ⊢
        intro w hwL hwJ
        exact (bruckKernelMap σ ω ^ (2 * j)).injective (by
          rw [map_zero]
          exact hdisj _ ⟨w, hwL, rfl⟩ (hpow_j z (2 * j) w hwJ))
      have hv_in : v ∈ ⋃ L ∈ Projectivization.oppositeRegulus (jLine σ '' C.1),
          (L : Set (K × K)) :=
        Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨hM_opp, hvM⟩⟩
      rw [Projectivization.biUnion_oppositeRegulus_eq hC_reg, Set.mem_iUnion] at hv_in
      rcases hv_in with ⟨U, hU_in⟩
      rw [Set.mem_iUnion] at hU_in
      rcases hU_in with ⟨hUC, hvU⟩
      exact ⟨U, Set.mem_iUnion.mpr ⟨C, Set.mem_iUnion.mpr ⟨hC₁, hUC⟩⟩, hvU⟩
    have hT₂_vec : ∀ M ∈ T₂, ∀ v ∈ M, v ≠ 0 → ∃ U ∈ R₂, v ∈ U := by
      intro M hMT₂ v hvM hv0
      simp only [T₂, Set.mem_iUnion] at hMT₂
      rcases hMT₂ with ⟨C, hC₂, j, rfl⟩
      have hC_reg : Projectivization.IsRegulus 2 (jLine σ '' C.1) :=
        (jLine_image_isRegulus_iff hσ C.1).mpr C.2
      have hM_opp : (L₂ C).map ((bruckKernelMap σ ω ^ (2 * j)).toLinearMap) ∈
          Projectivization.oppositeRegulus (jLine σ '' C.1) := by
        have hopp := hL₂ C hC₂
        rw [Projectivization.mem_oppositeRegulus_iff] at hopp ⊢
        refine ⟨(bruckKernelMap σ ω ^ (2 * j)).finrank_map_eq (L₂ C) ▸ hopp.1, ?_⟩
        rintro _ ⟨z, hz, rfl⟩ hdisj
        apply hopp.2 (jLine σ z) ⟨z, hz, rfl⟩
        rw [Submodule.disjoint_def] at hdisj ⊢
        intro w hwL hwJ
        exact (bruckKernelMap σ ω ^ (2 * j)).injective (by
          rw [map_zero]
          exact hdisj _ ⟨w, hwL, rfl⟩ (hpow_j z (2 * j) w hwJ))
      have hv_in : v ∈ ⋃ L ∈ Projectivization.oppositeRegulus (jLine σ '' C.1),
          (L : Set (K × K)) :=
        Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨hM_opp, hvM⟩⟩
      rw [Projectivization.biUnion_oppositeRegulus_eq hC_reg, Set.mem_iUnion] at hv_in
      rcases hv_in with ⟨U, hU_in⟩
      rw [Set.mem_iUnion] at hU_in
      rcases hU_in with ⟨hUC, hvU⟩
      exact ⟨U, Set.mem_iUnion.mpr ⟨C, Set.mem_iUnion.mpr ⟨hC₂, hUC⟩⟩, hvU⟩
    have hT₁_T₂_disj : ∀ M₁ ∈ T₁, ∀ M₂ ∈ T₂, Disjoint M₁ M₂ := by
      intro M₁ hM₁ M₂ hM₂
      rw [Submodule.disjoint_def]
      intro v hv₁ hv₂
      by_contra hv0
      obtain ⟨U₁, hU₁, hvU₁⟩ := hT₁_vec M₁ hM₁ v hv₁ hv0
      obtain ⟨U₂, hU₂, hvU₂⟩ := hT₂_vec M₂ hM₂ v hv₂ hv0
      have hU_ne : U₁ ≠ U₂ := fun h ↦ Set.disjoint_left.mp hR_disj hU₁ (h ▸ hU₂)
      have hU₁_S : U₁ ∈ desarguesianSpread σ := by
        rcases Set.mem_iUnion.mp hU₁ with ⟨C, hC_in⟩
        rcases Set.mem_iUnion.mp hC_in with ⟨_, z, _, rfl⟩
        exact ⟨z, rfl⟩
      have hU₂_S : U₂ ∈ desarguesianSpread σ := by
        rcases Set.mem_iUnion.mp hU₂ with ⟨C, hC_in⟩
        rcases Set.mem_iUnion.mp hC_in with ⟨_, z, _, rfl⟩
        exact ⟨z, rfl⟩
      exact hv0 ((Submodule.disjoint_def.mp
        ((isSpread_desarguesianSpread hσ).1.2 hU₁_S hU₂_S hU_ne)) v hvU₁ hvU₂)
    have hS_T₁_disj : ∀ U ∈ desarguesianSpread σ \ (R₁ ∪ R₂), ∀ M₁ ∈ T₁, Disjoint U M₁ := by
      rintro U ⟨hUS, hnot⟩ M₁ hM₁
      exact hspread₁.1.2 (Or.inl ⟨hUS, fun hU₁ ↦ hnot (Or.inl hU₁)⟩) (Or.inr hM₁) fun h ↦ by
        subst h
        have hfin := hspread₁.1.1 _ (Or.inr hM₁)
        obtain ⟨v, hvU, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (by
          intro (hbot : U = ⊥); rw [hbot] at hfin; exact absurd hfin (by simp))
        obtain ⟨U₁, hU₁, hvU₁⟩ := hT₁_vec U hM₁ v hvU hv0
        have hU₁_S : U₁ ∈ desarguesianSpread σ := by
          rcases Set.mem_iUnion.mp hU₁ with ⟨C, hC_in⟩
          rcases Set.mem_iUnion.mp hC_in with ⟨_, z, _, rfl⟩
          exact ⟨z, rfl⟩
        by_cases heq : U = U₁
        · exact hnot (Or.inl (heq ▸ hU₁))
        · exact hv0 ((Submodule.disjoint_def.mp
            ((isSpread_desarguesianSpread hσ).1.2 hUS hU₁_S heq)) v hvU hvU₁)
    have hS_T₂_disj : ∀ U ∈ desarguesianSpread σ \ (R₁ ∪ R₂), ∀ M₂ ∈ T₂, Disjoint U M₂ := by
      rintro U ⟨hUS, hnot⟩ M₂ hM₂
      exact hspread₂.1.2 (Or.inl ⟨hUS, fun hU₂ ↦ hnot (Or.inr hU₂)⟩) (Or.inr hM₂) fun h ↦ by
        subst h
        have hfin := hspread₂.1.1 _ (Or.inr hM₂)
        obtain ⟨v, hvU, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (by
          intro (hbot : U = ⊥); rw [hbot] at hfin; exact absurd hfin (by simp))
        obtain ⟨U₂, hU₂, hvU₂⟩ := hT₂_vec U hM₂ v hvU hv0
        have hU₂_S : U₂ ∈ desarguesianSpread σ := by
          rcases Set.mem_iUnion.mp hU₂ with ⟨C, hC_in⟩
          rcases Set.mem_iUnion.mp hC_in with ⟨_, z, _, rfl⟩
          exact ⟨z, rfl⟩
        by_cases heq : U = U₂
        · exact hnot (Or.inr (heq ▸ hU₂))
        · exact hv0 ((Submodule.disjoint_def.mp
            ((isSpread_desarguesianSpread hσ).1.2 hUS hU₂_S heq)) v hvU hvU₂)
    refine ⟨⟨?_, ?_⟩, fun v hv ↦ ?_⟩
    · rintro U (⟨hUS, _⟩ | (hT₁ | hT₂))
      · exact (isSpread_desarguesianSpread hσ).1.1 _ hUS
      · exact hspread₁.1.1 _ (Or.inr hT₁)
      · exact hspread₂.1.1 _ (Or.inr hT₂)
    · intro U₁ hU₁ U₂ hU₂ hne
      rcases hU₁ with ⟨h1S, h1not⟩ | (h1T₁ | h1T₂) <;>
        rcases hU₂ with ⟨h2S, h2not⟩ | (h2T₁ | h2T₂)
      · exact (isSpread_desarguesianSpread hσ).1.2 h1S h2S hne
      · exact hS_T₁_disj U₁ ⟨h1S, h1not⟩ U₂ h2T₁
      · exact hS_T₂_disj U₁ ⟨h1S, h1not⟩ U₂ h2T₂
      · exact (hS_T₁_disj U₂ ⟨h2S, h2not⟩ U₁ h1T₁).symm
      · exact hspread₁.1.2 (Or.inr h1T₁) (Or.inr h2T₁) hne
      · exact hT₁_T₂_disj U₁ h1T₁ U₂ h2T₂
      · exact (hS_T₂_disj U₂ ⟨h2S, h2not⟩ U₁ h1T₂).symm
      · exact (hT₁_T₂_disj U₂ h2T₁ U₁ h1T₂).symm
      · exact hspread₂.1.2 (Or.inr h1T₂) (Or.inr h2T₂) hne
    · obtain ⟨U, hUS, hvU⟩ := (isSpread_desarguesianSpread hσ).2 v hv
      by_cases hUR₁ : U ∈ R₁
      · obtain ⟨W, hW, hvW⟩ := hspread₁.2 v hv
        rcases hW with ⟨hWS, hnotR₁⟩ | hWT₁
        · have hUW : U = W := by
            by_contra hne
            exact hv ((Submodule.disjoint_def.mp
              ((isSpread_desarguesianSpread hσ).1.2 hUS hWS hne)) v hvU hvW)
          exact False.elim (hnotR₁ (hUW ▸ hUR₁))
        · exact ⟨W, Or.inr (Or.inl (show W ∈ T₁ from hWT₁)), hvW⟩
      · by_cases hUR₂ : U ∈ R₂
        · obtain ⟨W, hW, hvW⟩ := hspread₂.2 v hv
          rcases hW with ⟨hWS, hnotR₂⟩ | hWT₂
          · have hUW : U = W := by
              by_contra hne
              exact hv ((Submodule.disjoint_def.mp
                ((isSpread_desarguesianSpread hσ).1.2 hUS hWS hne)) v hvU hvW)
            exact False.elim (hnotR₂ (hUW ▸ hUR₂))
          · exact ⟨W, Or.inr (Or.inr (show W ∈ T₂ from hWT₂)), hvW⟩
        · exact ⟨U, Or.inl ⟨hUS, fun h ↦ h.elim hUR₁ hUR₂⟩, hvU⟩

/-- **Section 5 (pure-regulus complexes)**: any set of pairwise disjoint circles in $M(q)$
forms a replaceable complex consisting purely of reguli. -/
theorem isReplaceableComplex_of_pairwiseDisjoint_circles [Finite K] {σ : K ≃+* K}
    (S : Set (CircleGeometry.MiquelianCircle σ))
    (hdisj : S.Pairwise (Disjoint on Subtype.val)) :
    IsReplaceableComplex σ (ReplaceableComponent.regulus '' S) := by
  rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩ hne
  have hCne : C₁ ≠ C₂ := fun h ↦ hne (congrArg ReplaceableComponent.regulus h)
  rw [ReplaceableComponent.points_def, ReplaceableComponent.points_def,
    ReplaceableComponent.circles_def, ReplaceableComponent.circles_def,
    nestPoints_def, nestPoints_def]
  simpa using hdisj hC₁ hC₂ hCne

/-- **Section 5 & Theorem 6.4 (two-nest complexes)**: any two distinct hemi-replaceable nests
$N_1, N_2$ covering disjoint point sets (such as the companion $(q - 1)$-nests of Theorem 6.4)
form a two-nest replaceable complex. -/
theorem isReplaceableComplex_of_two_disjoint_nests [Finite K] (σ : K ≃+* K)
    {N₁ N₂ : Set (CircleGeometry.MiquelianCircle σ)}
    (hN₁ : IsHemiReplaceableNest σ N₁) (hN₂ : IsHemiReplaceableNest σ N₂)
    (hdisj : Disjoint (nestPoints σ N₁) (nestPoints σ N₂)) :
    IsReplaceableComplex σ
      ({ReplaceableComponent.nest N₁ hN₁, ReplaceableComponent.nest N₂ hN₂} :
        Set (ReplaceableComponent σ)) := by
  rintro K₁ (rfl | rfl) K₂ (rfl | rfl) hne
  · exact (hne rfl).elim
  · exact hdisj
  · exact hdisj.symm
  · exact (hne rfl).elim

end DisjointUnionsAndComplexes

section SmallOrderExamples

local instance instFactPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Shared parameter calculation for $M(p)$ over $\mathbb{F}_{p^2} / \mathbb{F}_p$. -/
private lemma galoisField_prime_sq_counts (p : ℕ) [Fact (Nat.Prime p)] :
    let σ := (CircleGeometry.qFrobenius (ZMod p) (GaloisField p 2)).toRingEquiv
    Nat.card (OnePoint (GaloisField p 2)) = p ^ 2 + 1 ∧
      Nat.card (CircleGeometry.MiquelianCircle σ) = p * (p ^ 2 + 1) ∧
      Nat.card (CircleGeometry.miquelianSubfield σ) = p := by
  intro σ
  have hdeg : Module.finrank (ZMod p) (GaloisField p 2) = 2 := GaloisField.finrank p (by decide)
  have hσ := CircleGeometry.isQuadraticInvolution_qFrobenius
    (F := ZMod p) (E := GaloisField p 2) hdeg
  have hne : CircleGeometry.qFrobenius (ZMod p) (GaloisField p 2) ≠ 1 := fun h ↦
    hσ.1 (by ext x; exact congrArg (· x) h)
  have hsub : Nat.card (CircleGeometry.miquelianSubfield σ) = p := by
    have he := CircleGeometry.miquelianSubfieldRingEquiv hdeg hne
    rw [← Nat.card_congr he.toEquiv, Nat.card_zmod]
  have hp := CircleGeometry.miquelianPlane_card_point hσ
  have hc := CircleGeometry.miquelianPlane_card_circle hσ
  rw [hsub] at hp hc
  exact ⟨hp, hc, hsub⟩

/-- **Sections 3–6 ($M(3)$ parameters)**: over $\mathbb{F}_9 / \mathbb{F}_3$, $M(3)$ has $10$
points and $30$ circles, $(q - 1)$-nests have size $2$, and Bruen chains have size $3$. -/
theorem miquelianM3_counts :
    let σ := (CircleGeometry.qFrobenius (ZMod 3) (GaloisField 3 2)).toRingEquiv
    Nat.card (OnePoint (GaloisField 3 2)) = 10 ∧
      Nat.card (CircleGeometry.MiquelianCircle σ) = 30 ∧
      Nat.card (CircleGeometry.miquelianSubfield σ) - 1 = 2 ∧
      (Nat.card (CircleGeometry.miquelianSubfield σ) + 3) / 2 = 3 := by
  obtain ⟨hp, hc, hsub⟩ := galoisField_prime_sq_counts 3
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- **Sections 3–6 ($M(5)$ parameters)**: over $\mathbb{F}_{25} / \mathbb{F}_5$, $M(5)$ has $26$
points and $130$ circles, $(q - 1)$-nests and Bruen chains both have size $4$, and
$2(q - 1)$-nests have size $8$. -/
theorem miquelianM5_counts :
    let σ := (CircleGeometry.qFrobenius (ZMod 5) (GaloisField 5 2)).toRingEquiv
    Nat.card (OnePoint (GaloisField 5 2)) = 26 ∧
      Nat.card (CircleGeometry.MiquelianCircle σ) = 130 ∧
      Nat.card (CircleGeometry.miquelianSubfield σ) - 1 = 4 ∧
      (Nat.card (CircleGeometry.miquelianSubfield σ) + 3) / 2 = 4 ∧
      2 * (Nat.card (CircleGeometry.miquelianSubfield σ) - 1) = 8 := by
  obtain ⟨hp, hc, hsub⟩ := galoisField_prime_sq_counts 5
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- **Sections 3–6 ($M(7)$ parameters)**: over $\mathbb{F}_{49} / \mathbb{F}_7$, $M(7)$ has $50$
points and $350$ circles, $(q - 1)$-nests have size $6$, and $2(q - 1)$-nests have size $12$. -/
theorem miquelianM7_counts :
    let σ := (CircleGeometry.qFrobenius (ZMod 7) (GaloisField 7 2)).toRingEquiv
    Nat.card (OnePoint (GaloisField 7 2)) = 50 ∧
      Nat.card (CircleGeometry.MiquelianCircle σ) = 350 ∧
      Nat.card (CircleGeometry.miquelianSubfield σ) - 1 = 6 ∧
      2 * (Nat.card (CircleGeometry.miquelianSubfield σ) - 1) = 12 := by
  obtain ⟨hp, hc, hsub⟩ := galoisField_prime_sq_counts 7
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- **Section 6 ($q = 7$ companion parameters vs. Baker–Ebert second condition)**: over
$\mathbb{F}_7$, both $b_1 = 1$ and its companion $b_2 = -1 - b_1 = 5$ satisfy
$b_i(b_i + 1) = 3^2 \neq 0$ (so Theorem 6.3 yields two disjoint Bruck-replaceable $6$-nests in
$M(7)$), whereas for every nonsquare $u \in \mathbb{F}_7^\times$ (representing $\beta^{q+1}$),
the Baker–Ebert auxiliary quantities $-1 / (b_1 u)$ and $-1 / (b_2 u)$ have opposite quadratic
characters in $\mathbb{F}_7^\times$. -/
theorem gf7_companion_parameters_opposite_bakerEbert :
    let b₁ : ZMod 7 := 1
    let b₂ : ZMod 7 := -1 - b₁
    b₁ * (b₁ + 1) = (3 : ZMod 7) ^ 2 ∧
      b₂ * (b₂ + 1) = (3 : ZMod 7) ^ 2 ∧
      b₁ ≠ b₂ ∧
      ∀ u : ZMod 7, u ≠ 0 → ¬ IsSquare u →
        (IsSquare (-1 / (b₁ * u)) ↔ ¬ IsSquare (-1 / (b₂ * u))) := by
  have hcases : ∀ x : ZMod 7, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by
    decide +revert
  refine ⟨by clear hcases; decide +revert, by clear hcases; decide +revert,
    by clear hcases; decide +revert, fun u hu0 hnsq ↦ ?_⟩
  rcases hcases u with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hu0
  · exact absurd ⟨1, by clear hcases hu0 hnsq; decide +revert⟩ hnsq
  · exact absurd ⟨3, by clear hcases hu0 hnsq; decide +revert⟩ hnsq
  · have h1 : (-1 : ZMod 7) / (1 * 3) = 2 := by
      rw [div_eq_iff (by clear hcases hu0 hnsq; decide +revert)]
      clear hcases hu0 hnsq; decide +revert
    have h2 : (-1 : ZMod 7) / ((-1 - 1) * 3) = 6 := by
      rw [div_eq_iff (by clear hcases hu0 hnsq h1; decide +revert)]
      clear hcases hu0 hnsq h1; decide +revert
    rw [h1, h2]; clear hcases hu0 hnsq h1 h2; decide +revert
  · exact absurd ⟨2, by clear hcases hu0 hnsq; decide +revert⟩ hnsq
  · have h1 : (-1 : ZMod 7) / (1 * 5) = 4 := by
      rw [div_eq_iff (by clear hcases hu0 hnsq; decide +revert)]
      clear hcases hu0 hnsq; decide +revert
    have h2 : (-1 : ZMod 7) / ((-1 - 1) * 5) = 5 := by
      rw [div_eq_iff (by clear hcases hu0 hnsq h1; decide +revert)]
      clear hcases hu0 hnsq h1; decide +revert
    rw [h1, h2]; clear hcases hu0 hnsq h1 h2; decide +revert
  · have h1 : (-1 : ZMod 7) / (1 * 6) = 1 := by
      rw [div_eq_iff (by clear hcases hu0 hnsq; decide +revert)]
      clear hcases hu0 hnsq; decide +revert
    have h2 : (-1 : ZMod 7) / ((-1 - 1) * 6) = 3 := by
      rw [div_eq_iff (by clear hcases hu0 hnsq h1; decide +revert)]
      clear hcases hu0 hnsq h1; decide +revert
    rw [h1, h2]; clear hcases hu0 hnsq h1 h2; decide +revert

end SmallOrderExamples

end Papers.arxiv_2610_05514
