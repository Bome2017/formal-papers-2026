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

public import Papers.arxiv_2606_03429.CompleteComponents

/-!
# Minimally Complex Models, Gauge Invariance, and Preferred Bases

This module formalizes Minimally Complex Models (MCMs), Independent Minimally Complex Models
(IMCMs), uniqueness of ICC partitions, gauge-transformation invariance (`Th:GT:MCM`),
preferred-basis existence (`ppty:MCM:preferred-basis`), and the concrete examples in Figure 5 and
Appendix D.1 from Sections 5.1–5.2 and Appendices D.1–D.2 of Aaron De Clercq, Merijn Moody, and
Clélia de Mulatier, *"Modeling Discrete Data with High-Order Vector Potts Models"*
(`arXiv:2606.03429v1`).

## Main declarations

* `IsMCMPartition`, `IsMCM`, `IsIMCM`, `IsMCMPartition.rank_pos`, `IsMCMPartition.unique`,
  `IsMCMPartition.card_eq_sum`, `IsMCMPartition.modelRank_eq_sum_and_dim`: definitions of MCMs
  (`def:MCM`, Eq. `eq:defMCM`) and IMCMs (`def:IMCM`), uniqueness of the ICC partition, operator
  count $\sum_C (q^{r_C} - 1)$, and $\mathrm{rank}(\mathcal{M}) = \dim(\mathcal{M}) = \sum_C r_C$.
* `IsMCMPartition.gtModel`, `IsMCM.gtModel`, `IsIMCM.gtModel`: gauge invariance of MCMs, IMCMs, and
  ICC ranks (`Th:GT:MCM`, Appendix D.2).
* `completeBlock`, `completeBlock_eq_span`, `isCompleteComponent_completeBlock`,
  `modelRank_completeBlock`, `card_completeBlock`, `IsPreferredBasis`,
  `exists_gaugeTransform_preferredBasis_with_blocks`,
  `exists_preferredBasis_of_isMCMPartition`: coordinate-block complete components and existence of
  preferred bases (`ppty:MCM:preferred-basis`).
* `fig5aICC1`, `fig5aICC2`, `fig5a_mcm_example_verified`, `fig5bGT`, `fig5b_mcm_example_verified`:
  verification of the $q = 3, n = 3$ and $q = 4, n = 2$ MCM examples in Figure 5 and Appendix D.1.

## Source correspondence

* Section 5.1 (`def:MCM`, `eq:defMCM`, `def:IMCM`, "Number of operators, basis, dimension, and rank
  of an MCM"): `IsMCMPartition`, `IsMCM`, `IsIMCM`, `IsMCMPartition.unique`,
  `IsMCMPartition.card_eq_sum`, `IsMCMPartition.modelRank_eq_sum_and_dim`.
* Section 5.2 & Appendices D.1–D.2 (`Th:GT:MCM`, `ppty:MCM:preferred-basis`, `app:proof:GT:MCM`,
  `app:GT:MCM:ex`, Figure 5): `IsMCMPartition.gtModel`, `IsMCM.gtModel`, `IsIMCM.gtModel`,
  `completeBlock`, `IsPreferredBasis`, `exists_preferredBasis_of_isMCMPartition`,
  `fig5a_mcm_example_verified`, `fig5b_mcm_example_verified`.

## Formalization Notes

None (see `CompleteComponents.lean` for `ppty:MCM:basis-of-ICs`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2606_03429

/-! ### Section 5.1–5.2: Minimally Complex Models (`def:MCM`, `def:IMCM`, `Th:GT:MCM`) -/

/-- A valid partition of a model into nonempty independent complete components (ICCs):
each $C \in \mathrm{parts}$ is nonempty and complete (`def:CC`), and the family `parts` is
independent (`def:ICs`). -/
def IsMCMPartition {q n : ℕ} (parts : Finset (Finset (InteractionVec q n))) : Prop :=
  (∀ C ∈ parts, C.Nonempty ∧ IsCompleteComponent C) ∧ IsIndependentComponents parts

theorem IsMCMPartition_def {q n : ℕ} (parts : Finset (Finset (InteractionVec q n))) :
    IsMCMPartition parts ↔
      (∀ C ∈ parts, C.Nonempty ∧ IsCompleteComponent C) ∧ IsIndependentComponents parts :=
  Iff.rfl

/-- A $q$-state spin model $\mathcal{M}$ is a Minimally Complex Model (`def:MCM`, Eq. `eq:defMCM`)
if it is the union of a family of nonempty independent complete components. -/
def IsMCM {q n : ℕ} (M : Finset (InteractionVec q n)) : Prop :=
  ∃ parts : Finset (Finset (InteractionVec q n)), IsMCMPartition parts ∧ parts.biUnion id = M

theorem IsMCM_def {q n : ℕ} (M : Finset (InteractionVec q n)) :
    IsMCM M ↔
      ∃ parts : Finset (Finset (InteractionVec q n)), IsMCMPartition parts ∧ parts.biUnion id = M :=
  Iff.rfl

/-- An Independent Minimally Complex Model (`def:IMCM`): an MCM whose ICCs all have rank $1$. -/
def IsIMCM {q n : ℕ} (M : Finset (InteractionVec q n)) : Prop :=
  ∃ parts : Finset (Finset (InteractionVec q n)),
    IsMCMPartition parts ∧ parts.biUnion id = M ∧ ∀ C ∈ parts, modelRank C = 1

theorem IsIMCM_def {q n : ℕ} (M : Finset (InteractionVec q n)) :
    IsIMCM M ↔
      ∃ parts : Finset (Finset (InteractionVec q n)),
        IsMCMPartition parts ∧ parts.biUnion id = M ∧ ∀ C ∈ parts, modelRank C = 1 :=
  Iff.rfl

/-- Every nonempty complete component $C \in \mathrm{parts}$ of an MCM partition has positive
rank $1 \le \mathrm{rank}(C)$ for $q \ge 2$. -/
theorem IsMCMPartition.rank_pos {q n : ℕ} (hq : 2 ≤ q)
    {parts : Finset (Finset (InteractionVec q n))} (hparts : IsMCMPartition parts)
    {C : Finset (InteractionVec q n)} (hC : C ∈ parts) : 1 ≤ modelRank C := by
  rw [IsMCMPartition_def] at hparts
  rcases hparts.1 C hC with ⟨hCne, hCcomp⟩
  have hcard := IsCompleteComponent.card_eq_q_pow_rank_sub_one hq hCcomp
  have hpos : 0 < C.card := hCne.card_pos
  by_contra hr
  have hr0 : modelRank C = 0 := by omega
  rw [hr0, pow_zero, Nat.sub_self] at hcard
  omega

/-- Every MCM partition satisfies Eq. (`eq:def:IC`) with bases $B_C \subseteq C$ of size
$\mathrm{rank}(C)$. -/
theorem IsMCMPartition.exists_bases_subset {q n : ℕ} (hq : 2 ≤ q)
    {parts : Finset (Finset (InteractionVec q n))} (hparts : IsMCMPartition parts) :
    ∃ B : Finset (InteractionVec q n) → Finset (InteractionVec q n),
      IsIndependentWithBases parts B ∧
      ∀ C ∈ parts, B C ⊆ C ∧ (B C).card = modelRank C ∧
        Submodule.span (ZMod q) (B C : Set (InteractionVec q n)) =
          Submodule.span (ZMod q) (C : Set (InteractionVec q n)) := by
  rw [IsMCMPartition_def] at hparts
  rcases (IsIndependentComponents_def parts).mp hparts.2 with ⟨B, hB⟩
  have hB' := (IsIndependentWithBases_def parts B).mp hB
  refine ⟨B, hB, fun C hC ↦ ?_⟩
  have hCcomp : IsCompleteComponent C := (hparts.1 C hC).2
  rcases IsCompleteComponent.span_basis_eq_and_subset hq hCcomp (hB'.2.1 C hC) with ⟨hspan, hsub⟩
  have hdim_rank := IsCompleteComponent.modelDim_eq_modelRank hq hCcomp
  have hBC_card : (B C).card = modelDim C := by
    have hcb := hB'.2.1 C hC
    rw [IsComponentBasis_def] at hcb
    exact hcb.2.2
  exact ⟨hsub, hBC_card.trans hdim_rank, hspan⟩

private theorem isMCMPartition_exists_subset {q n : ℕ} (hq : 2 ≤ q)
    {q₁ q₂ : Finset (Finset (InteractionVec q n))}
    (hq₁ : IsMCMPartition q₁) (hq₂ : IsMCMPartition q₂)
    (hU : q₁.biUnion id = q₂.biUnion id)
    {C : Finset (InteractionVec q n)} (hC : C ∈ q₁) :
    ∃ D ∈ q₂, C ⊆ D := by
  have _ : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
  rw [IsMCMPartition_def] at hq₁ hq₂
  rcases hq₁.1 C hC with ⟨hCne, hCcomp⟩
  rcases (IsIndependentComponents_def q₂).mp hq₂.2 with ⟨B₂, hB₂⟩
  have hB₂' := (IsIndependentWithBases_def q₂ B₂).mp hB₂
  rcases IsCompleteComponent.exists_basis_subset hq hCcomp with ⟨I, hIC, hIbasis, _⟩
  rw [IsComponentBasis_def] at hIbasis
  have hIne : I.Nonempty := by
    rcases hCne with ⟨v, hv⟩
    by_contra hIe
    rw [Finset.not_nonempty_iff_eq_empty] at hIe
    have hv_span := hIbasis.2.1 (Finset.mem_coe.mpr hv)
    rw [hIe, Finset.coe_empty, Submodule.span_empty, SetLike.mem_coe, Submodule.mem_bot] at hv_span
    exact zero_notMem_of_isCompleteComponent hCcomp (hv_span ▸ hv)
  rcases hIne with ⟨μ₀, hμ₀I⟩
  have hμ₀U : μ₀ ∈ q₂.biUnion id := by
    rw [← hU]; exact Finset.mem_biUnion.mpr ⟨C, hC, hIC hμ₀I⟩
  rcases Finset.mem_biUnion.mp hμ₀U with ⟨D, hD, hμ₀D⟩
  refine ⟨D, hD, ?_⟩
  have hID : ∀ μ ∈ I, μ ∈ D := by
    intro μ hμI
    by_cases heq : μ = μ₀
    · subst heq; exact hμ₀D
    · have hμU : μ ∈ q₂.biUnion id := by
        rw [← hU]; exact Finset.mem_biUnion.mpr ⟨C, hC, hIC hμI⟩
      rcases Finset.mem_biUnion.mp hμU with ⟨D', hD', hμD'⟩
      by_contra hnotD
      have hDD' : D ≠ D' := fun heqD ↦ hnotD (heqD ▸ hμD')
      have hsum_ne : μ + μ₀ ≠ 0 := by
        intro h0
        have hIind := hIbasis.1
        rw [IsIndependentOpSet_def, Fintype.linearIndependent_iff] at hIind
        let c : I → ZMod q := fun x ↦ if x.1 = μ ∨ x.1 = μ₀ then 1 else 0
        have hc : ∑ x : I, c x • (x : InteractionVec q n) = 0 := by
          have he1 := Finset.add_sum_erase (Finset.univ : Finset I)
            (fun x ↦ c x • (x : InteractionVec q n)) (Finset.mem_univ ⟨μ, hμI⟩)
          have hmem0 : (⟨μ₀, hμ₀I⟩ : I) ∈ (Finset.univ : Finset I).erase ⟨μ, hμI⟩ :=
            Finset.mem_erase.mpr ⟨fun h ↦ heq (congrArg Subtype.val h).symm, Finset.mem_univ _⟩
          have he2 := Finset.add_sum_erase _ (fun x ↦ c x • (x : InteractionVec q n)) hmem0
          rw [← he1, ← he2]
          have hrest : ∑ x ∈ ((Finset.univ : Finset I).erase ⟨μ, hμI⟩).erase ⟨μ₀, hμ₀I⟩,
              c x • (x : InteractionVec q n) = 0 :=
            Finset.sum_eq_zero fun x hx ↦ by
              have h2 := (Finset.mem_erase.mp hx).1
              have h1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
              have hn1 : x.1 ≠ μ := fun h ↦ h1 (Subtype.ext h)
              have hn2 : x.1 ≠ μ₀ := fun h ↦ h2 (Subtype.ext h)
              simp [c, hn1, hn2]
          rw [hrest, add_zero]
          simp only [c, true_or, or_true, ↓reduceIte, one_smul]
          exact h0
        have hc1 := hIind c hc ⟨μ, hμI⟩
        simp only [c, true_or, ↓reduceIte] at hc1
        exact one_ne_zero hc1
      have hsum_in_C : μ + μ₀ ∈ C := by
        have hmem : μ + μ₀ ∈ Submodule.span (ZMod q) (C : Set (InteractionVec q n)) :=
          Submodule.add_mem _ (Submodule.subset_span (hIC hμI))
            (Submodule.subset_span (hIC hμ₀I))
        exact ((hCcomp.mem_span_iff (μ + μ₀)).mp hmem).resolve_left hsum_ne
      have hsum_U : μ + μ₀ ∈ q₂.biUnion id := by
        rw [← hU]; exact Finset.mem_biUnion.mpr ⟨C, hC, hsum_in_C⟩
      rcases Finset.mem_biUnion.mp hsum_U with ⟨D'', hD'', hsum_D''⟩
      have hB2_D := hB₂'.2.1 D hD
      have hB2_D' := hB₂'.2.1 D' hD'
      have hB2_D'' := hB₂'.2.1 D'' hD''
      rw [IsComponentBasis_def] at hB2_D hB2_D' hB2_D''
      have hμ₀_spanD : μ₀ ∈ Submodule.span (ZMod q) (B₂ D : Set (InteractionVec q n)) :=
        hB2_D.2.1 (Finset.mem_coe.mpr hμ₀D)
      have hμ_spanD' : μ ∈ Submodule.span (ZMod q) (B₂ D' : Set (InteractionVec q n)) :=
        hB2_D'.2.1 (Finset.mem_coe.mpr hμD')
      have hsum_spanD'' :
          μ + μ₀ ∈ Submodule.span (ZMod q) (B₂ D'' : Set (InteractionVec q n)) :=
        hB2_D''.2.1 (Finset.mem_coe.mpr hsum_D'')
      by_cases hD''D : D'' = D
      · rw [hD''D] at hsum_spanD''
        have hμ_in_D : μ ∈ Submodule.span (ZMod q) (B₂ D : Set (InteractionVec q n)) := by
          have := Submodule.sub_mem _ hsum_spanD'' hμ₀_spanD
          simpa [add_sub_cancel_right] using this
        have hμ_ne0 : μ ≠ 0 := fun h0 ↦
          zero_notMem_of_isCompleteComponent (hq₂.1 D' hD').2 (h0 ▸ hμD')
        have hμ_out : μ ∈ Submodule.span (ZMod q)
            (⋃ E ∈ q₂.erase D', (B₂ E : Set (InteractionVec q n))) :=
          Submodule.span_mono
            (fun _ hx ↦ Set.mem_iUnion₂.mpr ⟨D, Finset.mem_erase.mpr ⟨hDD', hD⟩, hx⟩)
            hμ_in_D
        exact hB₂'.2.2 D' hD' μ hμ_spanD' hμ_ne0 hμ_out
      · by_cases hD''D' : D'' = D'
        · rw [hD''D'] at hsum_spanD''
          have hμ₀_in_D' : μ₀ ∈ Submodule.span (ZMod q) (B₂ D' : Set (InteractionVec q n)) := by
            have := Submodule.sub_mem _ hsum_spanD'' hμ_spanD'
            simpa [add_sub_cancel_left] using this
          have hμ₀_ne0 : μ₀ ≠ 0 := fun h0 ↦
            zero_notMem_of_isCompleteComponent (hq₂.1 D hD).2 (h0 ▸ hμ₀D)
          have hμ₀_out : μ₀ ∈ Submodule.span (ZMod q)
              (⋃ E ∈ q₂.erase D, (B₂ E : Set (InteractionVec q n))) :=
            Submodule.span_mono
              (fun _ hx ↦ Set.mem_iUnion₂.mpr ⟨D', Finset.mem_erase.mpr ⟨hDD'.symm, hD'⟩, hx⟩)
              hμ₀_in_D'
          exact hB₂'.2.2 D hD μ₀ hμ₀_spanD hμ₀_ne0 hμ₀_out
        · have h1 : μ₀ ∈ Submodule.span (ZMod q)
              (⋃ E ∈ q₂.erase D'', (B₂ E : Set (InteractionVec q n))) :=
            Submodule.span_mono
              (fun _ hx ↦ Set.mem_iUnion₂.mpr ⟨D, Finset.mem_erase.mpr ⟨Ne.symm hD''D, hD⟩, hx⟩)
              hμ₀_spanD
          have h2 : μ ∈ Submodule.span (ZMod q)
              (⋃ E ∈ q₂.erase D'', (B₂ E : Set (InteractionVec q n))) :=
            Submodule.span_mono
              (fun _ hx ↦ Set.mem_iUnion₂.mpr ⟨D', Finset.mem_erase.mpr ⟨Ne.symm hD''D', hD'⟩, hx⟩)
              hμ_spanD'
          exact hB₂'.2.2 D'' hD'' (μ + μ₀) hsum_spanD'' hsum_ne (Submodule.add_mem _ h2 h1)
  intro v hvC
  have hv_spanI : v ∈ Submodule.span (ZMod q) (I : Set (InteractionVec q n)) :=
    hIbasis.2.1 (Finset.mem_coe.mpr hvC)
  have hv_spanD : v ∈ Submodule.span (ZMod q) (D : Set (InteractionVec q n)) :=
    Submodule.span_mono (Finset.coe_subset.mpr hID) hv_spanI
  have hv0 : v ≠ 0 := fun h0 ↦ zero_notMem_of_isCompleteComponent hCcomp (h0 ▸ hvC)
  exact ((hq₂.1 D hD).2.mem_span_iff v).mp hv_spanD |>.resolve_left hv0

/-- Uniqueness of the ICC decomposition of an MCM for every $q \ge 2$: if two MCM partitions
have the same union of operators, then they consist of the exact same components. -/
theorem IsMCMPartition.unique {q n : ℕ} (hq : 2 ≤ q)
    {p₁ p₂ : Finset (Finset (InteractionVec q n))}
    (hp₁ : IsMCMPartition p₁) (hp₂ : IsMCMPartition p₂)
    (hunion : p₁.biUnion id = p₂.biUnion id) : p₁ = p₂ := by
  have hp₁' := (IsMCMPartition_def p₁).mp hp₁
  have hp₂' := (IsMCMPartition_def p₂).mp hp₂
  rcases (IsIndependentComponents_def p₁).mp hp₁'.2 with ⟨B₁, hB₁⟩
  rcases (IsIndependentComponents_def p₂).mp hp₂'.2 with ⟨B₂, hB₂⟩
  have hdisj₁ := ((IsIndependentWithBases_def p₁ B₁).mp hB₁).1
  have hdisj₂ := ((IsIndependentWithBases_def p₂ B₂).mp hB₂).1
  have h12 : ∀ C ∈ p₁, C ∈ p₂ := fun C hC ↦ by
    rcases isMCMPartition_exists_subset hq hp₁ hp₂ hunion hC with ⟨D, hD, hCD⟩
    rcases isMCMPartition_exists_subset hq hp₂ hp₁ hunion.symm hD with ⟨C', hC', hDC'⟩
    have hCC' : C = C' := by
      by_contra hne
      rcases (hp₁'.1 C hC).1 with ⟨v, hv⟩
      exact Finset.disjoint_left.mp (hdisj₁ hC hC' hne) hv (hDC' (hCD hv))
    subst hCC'
    have hEq : C = D := Finset.Subset.antisymm hCD hDC'
    exact hEq ▸ hD
  have h21 : ∀ D ∈ p₂, D ∈ p₁ := fun D hD ↦ by
    rcases isMCMPartition_exists_subset hq hp₂ hp₁ hunion.symm hD with ⟨C, hC, hDC⟩
    rcases isMCMPartition_exists_subset hq hp₁ hp₂ hunion hC with ⟨D', hD', hCD'⟩
    have hDD' : D = D' := by
      by_contra hne
      rcases (hp₂'.1 D hD).1 with ⟨v, hv⟩
      exact Finset.disjoint_left.mp (hdisj₂ hD hD' hne) hv (hCD' (hDC hv))
    subst hDD'
    have hEq : D = C := Finset.Subset.antisymm hDC hCD'
    exact hEq ▸ hC
  exact Finset.Subset.antisymm h12 h21

/-- Operator count of an MCM (`3_MCM.tex` Section 5.1): for $q \ge 2$ and an MCM
$\mathcal{M} = \bigcup_{C \in \mathrm{parts}} C$, $|\mathcal{M}| = \sum_C (q^{r_C} - 1)$. -/
theorem IsMCMPartition.card_eq_sum {q n : ℕ} (hq : 2 ≤ q)
    {parts : Finset (Finset (InteractionVec q n))} (hparts : IsMCMPartition parts) :
    (parts.biUnion id).card = ∑ C ∈ parts, (q ^ modelRank C - 1) := by
  rw [IsMCMPartition_def] at hparts
  rcases (IsIndependentComponents_def parts).mp hparts.2 with ⟨B, hB⟩
  have hdisj := ((IsIndependentWithBases_def parts B).mp hB).1
  rw [Finset.card_biUnion (t := id) (fun C₁ hC₁ C₂ hC₂ hne ↦ hdisj hC₁ hC₂ hne)]
  exact Finset.sum_congr rfl fun C hC ↦
    IsCompleteComponent.card_eq_q_pow_rank_sub_one hq (hparts.1 C hC).2

/-- Rank and dimension additivity of an MCM (`3_MCM.tex` Section 5.1):
$\mathrm{rank}(\mathcal{M}) = \dim(\mathcal{M}) = \sum_{C \in \mathrm{parts}} \mathrm{rank}(C)$. -/
theorem IsMCMPartition.modelRank_eq_sum_and_dim {q n : ℕ} (hq : 2 ≤ q)
    {parts : Finset (Finset (InteractionVec q n))} (hparts : IsMCMPartition parts) :
    modelRank (parts.biUnion id) = ∑ C ∈ parts, modelRank C ∧
      modelDim (parts.biUnion id) = ∑ C ∈ parts, modelRank C := by
  classical
  have hparts' := (IsMCMPartition_def parts).mp hparts
  rcases hparts.exists_bases_subset hq with ⟨B, hB, hBsub⟩
  have hglued := ppty_ICs_glued_independent hq hB
  have hB_in_M : parts.biUnion B ⊆ parts.biUnion id := fun v hv ↦ by
    rcases Finset.mem_biUnion.mp hv with ⟨C, hC, hvB⟩
    exact Finset.mem_biUnion.mpr ⟨C, hC, (hBsub C hC).1 hvB⟩
  have hsum_dim : ∑ C ∈ parts, modelDim C = ∑ C ∈ parts, modelRank C :=
    Finset.sum_congr rfl fun C hC ↦
      IsCompleteComponent.modelDim_eq_modelRank hq (hparts'.1 C hC).2
  have hdim_le : modelDim (parts.biUnion id) ≤ ∑ C ∈ parts, modelRank C := by
    rw [← hsum_dim]; exact hglued.2.2.2.2
  have hrank_ge : ∑ C ∈ parts, modelRank C ≤ modelRank (parts.biUnion id) := by
    rw [← hsum_dim, ← hglued.2.2.2.1, modelRank_def]
    refine le_csSup ⟨(parts.biUnion id).card,
      by rintro k ⟨S, hSM, _, rfl⟩; exact Finset.card_le_card hSM⟩
      ⟨parts.biUnion B, hB_in_M, hglued.2.1, rfl⟩
  have hle := modelRank_le_modelDim hq (parts.biUnion id)
  omega

/-- Gauge transformation of an MCM (`Th:GT:MCM`, Appendix D.2):
the gauge transformation $\mathcal{T}[\mathcal{M}]$ of an MCM $\mathcal{M}$ is again an MCM whose
ICCs are $\mathcal{T}[C]$ for $C \in \mathrm{parts}$, with identical ranks. -/
theorem IsMCMPartition.gtModel {q n : ℕ} (T : GaugeTransform q n)
    {parts : Finset (Finset (InteractionVec q n))} (hparts : IsMCMPartition parts) :
    IsMCMPartition (parts.image (Papers.arxiv_2606_03429.gtModel T)) ∧
      (parts.image (Papers.arxiv_2606_03429.gtModel T)).biUnion id =
        Papers.arxiv_2606_03429.gtModel T (parts.biUnion id) ∧
      (parts.image (Papers.arxiv_2606_03429.gtModel T)).card = parts.card ∧
      ∀ C ∈ parts, modelRank (Papers.arxiv_2606_03429.gtModel T C) = modelRank C := by
  classical
  rw [IsMCMPartition_def] at hparts ⊢
  have hinj : Function.Injective (Papers.arxiv_2606_03429.gtModel T (q := q) (n := n)) :=
    fun M₁ M₂ h ↦ by
      have h' := congrArg (Papers.arxiv_2606_03429.gtModel T⁻¹) h
      simpa using h'
  rcases (IsIndependentComponents_def parts).mp hparts.2 with ⟨B, hB⟩
  have hB' := (IsIndependentWithBases_def parts B).mp hB
  let B' : Finset (InteractionVec q n) → Finset (InteractionVec q n) :=
    fun C' ↦ Papers.arxiv_2606_03429.gtModel T (B (Papers.arxiv_2606_03429.gtModel T⁻¹ C'))
  have hdisj' : ((parts.image (Papers.arxiv_2606_03429.gtModel T) : Finset _) :
      Set (Finset (InteractionVec q n))).Pairwise Disjoint := by
    intro C₁' hC₁' C₂' hC₂' hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hC₁') with ⟨C₁, hC₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hC₂') with ⟨C₂, hC₂, rfl⟩
    have hne12 : C₁ ≠ C₂ := fun h ↦ hne (congrArg (Papers.arxiv_2606_03429.gtModel T) h)
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    rw [mem_gtModel_iff] at hv₁ hv₂
    exact Finset.disjoint_left.mp (hB'.1 hC₁ hC₂ hne12) hv₁ hv₂
  have hB'_basis : ∀ C' ∈ parts.image (Papers.arxiv_2606_03429.gtModel T),
      IsComponentBasis C' (B' C') := by
    intro C' hC'
    rcases Finset.mem_image.mp hC' with ⟨C, hC, rfl⟩
    have hBC : B' (Papers.arxiv_2606_03429.gtModel T C) =
        Papers.arxiv_2606_03429.gtModel T (B C) := by
      dsimp only [B']; rw [gtModel_inv_gtModel]
    rw [hBC, IsComponentBasis_def]
    have hcb := hB'.2.1 C hC
    rw [IsComponentBasis_def] at hcb
    rcases hcb with ⟨hBind, hCB, hBcard⟩
    refine ⟨(isIndependentOpSet_gtModel_iff T (B C)).mpr hBind, ?_, ?_⟩
    · intro v hv
      have hgt : gtOpVec T⁻¹ v ∈ (C : Set (InteractionVec q n)) :=
        (mem_gtModel_iff T C v).mp hv
      have hv_span := hCB hgt
      have hcoe : (Papers.arxiv_2606_03429.gtModel T (B C) : Set (InteractionVec q n)) =
          (gtOpVecLinearEquiv T).toLinearMap '' (B C : Set (InteractionVec q n)) := by
        ext x; simp [gtModel_def, gtOpVecLinearEquiv_apply]
      rw [hcoe, ← LinearMap.map_span]
      refine Submodule.mem_map.mpr ⟨gtOpVec T⁻¹ v, hv_span, ?_⟩
      rw [LinearEquiv.coe_coe, gtOpVecLinearEquiv_apply, gtOpVec_gtOpVec_inv]
    · rw [card_gtModel, modelDim_gtModel]; exact hBcard
  have hB'_ind :
      IsIndependentWithBases (parts.image (Papers.arxiv_2606_03429.gtModel T)) B' := by
    rw [IsIndependentWithBases_def]
    refine ⟨hdisj', hB'_basis, fun C' hC' μ' hμ'_in hμ'0 hμ'_out ↦ ?_⟩
    rcases Finset.mem_image.mp hC' with ⟨C, hC, rfl⟩
    have hBC_eq : B' (Papers.arxiv_2606_03429.gtModel T C) =
        Papers.arxiv_2606_03429.gtModel T (B C) := by
      dsimp only [B']; rw [gtModel_inv_gtModel]
    have hcoe_C : (B' (Papers.arxiv_2606_03429.gtModel T C) : Set (InteractionVec q n)) =
        (gtOpVecLinearEquiv T).toLinearMap '' (B C : Set (InteractionVec q n)) := by
      rw [hBC_eq]
      ext x; simp [gtModel_def, gtOpVecLinearEquiv_apply]
    rw [hcoe_C, ← LinearMap.map_span, Submodule.mem_map] at hμ'_in
    rcases hμ'_in with ⟨μ, hμ_in, hμ_eq⟩
    have hμ0 : μ ≠ 0 := fun h0 ↦ hμ'0 (by rw [← hμ_eq, h0, map_zero])
    have hcoe_U : (⋃ D' ∈ (parts.image (Papers.arxiv_2606_03429.gtModel T)).erase
          (Papers.arxiv_2606_03429.gtModel T C),
        (B' D' : Set (InteractionVec q n))) =
        (gtOpVecLinearEquiv T).toLinearMap ''
          (⋃ D ∈ parts.erase C, (B D : Set (InteractionVec q n))) := by
      ext x; simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_erase, Finset.mem_image,
        Set.mem_image, LinearEquiv.coe_coe, gtOpVecLinearEquiv_apply]
      constructor
      · rintro ⟨D', ⟨hne, D, hD, rfl⟩, hx⟩
        have hx' : gtOpVec T⁻¹ x ∈ B D := by
          dsimp only [B'] at hx
          rwa [gtModel_inv_gtModel, mem_gtModel_iff] at hx
        exact ⟨gtOpVec T⁻¹ x,
          ⟨D, ⟨fun heq ↦ hne (congrArg (Papers.arxiv_2606_03429.gtModel T) heq), hD⟩, hx'⟩,
          gtOpVec_gtOpVec_inv T x⟩
      · rintro ⟨y, ⟨D, ⟨hne, hD⟩, hy⟩, rfl⟩
        refine ⟨Papers.arxiv_2606_03429.gtModel T D, ⟨fun heq ↦ hne (hinj heq), D, hD, rfl⟩, ?_⟩
        dsimp only [B']
        rw [gtModel_inv_gtModel, mem_gtModel_iff, gtOpVec_inv_gtOpVec]
        exact hy
    rw [hcoe_U, ← LinearMap.map_span, Submodule.mem_map] at hμ'_out
    rcases hμ'_out with ⟨ν, hν_out, hν_eq⟩
    have hμν : μ = ν := (gtOpVecLinearEquiv T).injective (hμ_eq.trans hν_eq.symm)
    exact hB'.2.2 C hC μ hμ_in hμ0 (hμν ▸ hν_out)
  have hcomp' : ∀ C' ∈ parts.image (Papers.arxiv_2606_03429.gtModel T),
      C'.Nonempty ∧ IsCompleteComponent C' := by
    intro C' hC'
    rcases Finset.mem_image.mp hC' with ⟨C, hC, rfl⟩
    rcases hparts.1 C hC with ⟨⟨v, hv⟩, hCcomp⟩
    exact ⟨⟨gtOpVec T v, (gtOpVec_mem_gtModel_iff T C v).mpr hv⟩, hCcomp.gtModel T⟩
  have hunion : (parts.image (Papers.arxiv_2606_03429.gtModel T)).biUnion id =
      Papers.arxiv_2606_03429.gtModel T (parts.biUnion id) := by
    ext v; simp [mem_gtModel_iff]
  refine ⟨⟨hcomp', ?_⟩, hunion, Finset.card_image_of_injective _ hinj,
    fun C _ ↦ modelRank_gtModel T C⟩
  rw [IsIndependentComponents_def]
  exact ⟨B', hB'_ind⟩

theorem IsMCM.gtModel {q n : ℕ} (T : GaugeTransform q n)
    {M : Finset (InteractionVec q n)} (hM : IsMCM M) :
    IsMCM (Papers.arxiv_2606_03429.gtModel T M) := by
  rw [IsMCM_def] at hM ⊢
  rcases hM with ⟨parts, hparts, rfl⟩
  have h := hparts.gtModel T
  exact ⟨parts.image (Papers.arxiv_2606_03429.gtModel T), h.1, h.2.1⟩

theorem IsIMCM.gtModel {q n : ℕ} (T : GaugeTransform q n)
    {M : Finset (InteractionVec q n)} (hM : IsIMCM M) :
    IsIMCM (Papers.arxiv_2606_03429.gtModel T M) := by
  rw [IsIMCM_def] at hM ⊢
  rcases hM with ⟨parts, hparts, rfl, hr⟩
  have h := hparts.gtModel T
  refine ⟨parts.image (Papers.arxiv_2606_03429.gtModel T), h.1, h.2.1, fun C' hC' ↦ ?_⟩
  rcases Finset.mem_image.mp hC' with ⟨C, hC, rfl⟩
  rw [modelRank_gtModel]; exact hr C hC

/-! ### Section 5.2: Preferred bases of MCMs (`ppty:MCM:preferred-basis`, Figure 5) -/

/-- The complete component generated by the standard basis vectors in a subset of spin coordinates
$S \subseteq \mathrm{Fin}\,n$: all nonzero interaction vectors supported strictly inside $S$. -/
def completeBlock {q n : ℕ} [NeZero q] (S : Finset (Fin n)) :
    Finset (InteractionVec q n) :=
  Finset.univ.filter fun μ : InteractionVec q n ↦ μ ≠ 0 ∧ ∀ i : Fin n, μ i ≠ 0 → i ∈ S

theorem completeBlock_def {q n : ℕ} [NeZero q] (S : Finset (Fin n)) :
    completeBlock (q := q) S =
      Finset.univ.filter fun μ : InteractionVec q n ↦ μ ≠ 0 ∧ ∀ i : Fin n, μ i ≠ 0 → i ∈ S := by
  rfl

@[simp] theorem mem_completeBlock_iff {q n : ℕ} [NeZero q] (S : Finset (Fin n))
    (μ : InteractionVec q n) :
    μ ∈ completeBlock S ↔ μ ≠ 0 ∧ ∀ i : Fin n, μ i ≠ 0 → i ∈ S := by
  simp [completeBlock]

/-- A `completeBlock S` equals the nonzero vectors in the span of
$\{\boldsymbol{e}_i \mid i \in S\}$. -/
theorem completeBlock_eq_span {q n : ℕ} [NeZero q] (S : Finset (Fin n)) :
    (completeBlock (q := q) S : Set (InteractionVec q n)) =
      {v | v ∈ Submodule.span (ZMod q)
        ((S.image fun i : Fin n ↦ (Pi.single i 1 : InteractionVec q n)) :
          Set (InteractionVec q n)) ∧ v ≠ 0} := by
  ext v; simp only [Finset.mem_coe, mem_completeBlock_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hv0, hvsupp⟩
    refine ⟨?_, hv0⟩
    have hv_sum : v = ∑ i ∈ S, v i • (Pi.single i 1 : InteractionVec q n) := by
      ext j
      rw [Finset.sum_apply]
      by_cases hjS : j ∈ S
      · rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [Pi.single_eq_of_ne hij.symm])
          (fun h ↦ absurd hjS h)]
        simp
      · have hvj : v j = 0 := by by_contra hne; exact hjS (hvsupp j hne)
        rw [hvj, Finset.sum_eq_zero]
        intro i hi
        have hij : i ≠ j := fun h ↦ hjS (h ▸ hi)
        simp [Pi.single_eq_of_ne hij.symm]
    rw [hv_sum]
    exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ (v i)
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi)))
  · rintro ⟨hv_span, hv0⟩
    refine ⟨hv0, fun j hj ↦ ?_⟩
    have hzero : ∀ x ∈ Submodule.span (ZMod q)
        ((S.image fun i : Fin n ↦ (Pi.single i 1 : InteractionVec q n)) :
          Set (InteractionVec q n)), ∀ k : Fin n, k ∉ S → x k = 0 := by
      intro x hx
      refine Submodule.span_induction (fun y hy k hk ↦ ?_) (fun _ _ ↦ rfl)
        (fun a b _ _ ha hb k hk ↦ by simp [ha k hk, hb k hk])
        (fun c a _ ha k hk ↦ by simp [ha k hk]) hx
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨i, hiS, rfl⟩
      have hik : k ≠ i := fun h ↦ hk (h ▸ hiS)
      exact Pi.single_eq_of_ne (M := fun _ ↦ ZMod q) hik 1
    by_contra hk
    exact hj (hzero v hv_span j hk)

/-- The standard basis vectors restricted to $S \subseteq \mathrm{Fin}\,n$ form an independent set
of operators for $q \ge 2$. -/
private theorem isIndependentOpSet_image_single {q n : ℕ} (hq : 2 ≤ q) (S : Finset (Fin n)) :
    IsIndependentOpSet (S.image fun i : Fin n ↦ (Pi.single i 1 : InteractionVec q n)) := by
  have _ : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
  rw [IsIndependentOpSet_def, Fintype.linearIndependent_iff]
  intro c hc ⟨v, hv⟩
  rcases Finset.mem_image.mp hv with ⟨j, hjS, rfl⟩
  have hinj : Function.Injective (fun i : Fin n ↦ (Pi.single i 1 : InteractionVec q n)) :=
    fun a b h ↦ by
      by_contra hne
      have := congrFun h a
      simp [Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
  let T := S.image (fun i : Fin n ↦ (Pi.single i 1 : InteractionVec q n))
  let heqv : S ≃ T :=
    Equiv.ofBijective (fun x ↦ ⟨Pi.single x.1 1, Finset.mem_image_of_mem _ x.2⟩)
      ⟨fun _ _ h ↦ Subtype.ext (hinj (congrArg Subtype.val h)),
        fun ⟨y, hy⟩ ↦ by
          rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
          exact ⟨⟨i, hi⟩, rfl⟩⟩
  have hsum : (∑ x : S, c (heqv x) • (Pi.single x.1 1 : InteractionVec q n)) = 0 := by
    have hcomp := Equiv.sum_comp heqv (fun z : T ↦ c z • (z : InteractionVec q n))
    rw [hc] at hcomp
    exact hcomp
  have hj := congrFun hsum j
  rw [Finset.sum_apply, Finset.sum_eq_single (⟨j, hjS⟩ : S)] at hj
  · have hsingle : (Pi.single j (1 : ZMod q) : InteractionVec q n) j = 1 := Pi.single_eq_same j 1
    simp only [Pi.smul_apply, smul_eq_mul, hsingle, mul_one] at hj
    exact hj
  · intro x _ hxj
    have hne : x.1 ≠ j := fun h ↦ hxj (Subtype.ext h)
    have h0 : (Pi.single x.1 (1 : ZMod q) : InteractionVec q n) j = 0 :=
      Pi.single_eq_of_ne (M := fun _ ↦ ZMod q) hne.symm 1
    simp [h0]
  · intro h; exact absurd (Finset.mem_univ (⟨j, hjS⟩ : S)) h

/-- Every coordinate block `completeBlock S` is a complete component for $q \ge 2$. -/
theorem isCompleteComponent_completeBlock {q n : ℕ} [NeZero q] (hq : 2 ≤ q)
    (S : Finset (Fin n)) :
    IsCompleteComponent (completeBlock (q := q) S) := by
  have _ : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
  let B := S.image fun i : Fin n ↦ (Pi.single i 1 : InteractionVec q n)
  rw [IsCompleteComponent_def]
  refine ⟨B, fun v hv ↦ ?_, isIndependentOpSet_image_single hq S, completeBlock_eq_span S⟩
  rcases Finset.mem_image.mp hv with ⟨i, hiS, rfl⟩
  rw [mem_completeBlock_iff]
  refine ⟨fun h0 ↦ ?_, fun j hj ↦ ?_⟩
  · have hi0 : (Pi.single i (1 : ZMod q) : InteractionVec q n) i = 0 := by rw [h0]; rfl
    rw [Pi.single_eq_same] at hi0
    exact one_ne_zero hi0
  · by_contra hjS
    have hji : j ≠ i := fun h ↦ hjS (h ▸ hiS)
    have h0 : (Pi.single i (1 : ZMod q) : InteractionVec q n) j = 0 :=
      Pi.single_eq_of_ne (M := fun _ ↦ ZMod q) hji 1
    exact hj h0

/-- A coordinate block `completeBlock S` has rank equal to $|S|$ for $q \ge 2$. -/
theorem modelRank_completeBlock {q n : ℕ} [NeZero q] (hq : 2 ≤ q) (S : Finset (Fin n)) :
    modelRank (completeBlock (q := q) S) = S.card := by
  have _ : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
  let B := S.image fun i : Fin n ↦ (Pi.single i 1 : InteractionVec q n)
  have hBind := isIndependentOpSet_image_single (q := q) hq S
  have hBsub : B ⊆ completeBlock S := fun v hv ↦ by
    rcases Finset.mem_image.mp hv with ⟨i, hiS, rfl⟩
    rw [mem_completeBlock_iff]
    refine ⟨fun h0 ↦ ?_, fun j hj ↦ ?_⟩
    · have hi0 : (Pi.single i (1 : ZMod q) : InteractionVec q n) i = 0 := by rw [h0]; rfl
      rw [Pi.single_eq_same] at hi0
      exact one_ne_zero hi0
    · by_contra hjS
      have hji : j ≠ i := fun h ↦ hjS (h ▸ hiS)
      have h0 : (Pi.single i (1 : ZMod q) : InteractionVec q n) j = 0 :=
        Pi.single_eq_of_ne (M := fun _ ↦ ZMod q) hji 1
      exact hj h0
  have hBmax : ∀ μ ∈ completeBlock S, μ ∉ B → ¬IsIndependentOpSet (insert μ B) := by
    intro μ hμ hμB hind
    have hle := card_le_card_of_isIndependentOpSet_le_span hq hind (B := B) (by
      intro v hv
      rcases Finset.mem_insert.mp hv with hv_eq | hvB
      · rw [hv_eq]
        have hv_set : μ ∈ (completeBlock (q := q) S : Set _) := hμ
        rw [completeBlock_eq_span] at hv_set; exact hv_set.1
      · exact Submodule.subset_span hvB)
    rw [Finset.card_insert_of_notMem hμB] at hle
    omega
  have hmax := IsCompleteComponent.maximal_isIndependentOpSet hq
    (isCompleteComponent_completeBlock hq S) hBsub hBind hBmax
  have hinj : Function.Injective (fun i : Fin n ↦ (Pi.single i 1 : InteractionVec q n)) :=
    fun a b h ↦ by
      by_contra hne
      have := congrFun h a
      simp [Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
  have hBcard : B.card = S.card := Finset.card_image_of_injective S hinj
  exact hmax.1.symm.trans hBcard

/-- Cardinality of a coordinate block: $|\mathrm{completeBlock}(S)| = q^{|S|} - 1$. -/
theorem card_completeBlock {q n : ℕ} [NeZero q] (hq : 2 ≤ q) (S : Finset (Fin n)) :
    (completeBlock (q := q) S).card = q ^ S.card - 1 := by
  rw [IsCompleteComponent.card_eq_q_pow_rank_sub_one hq (isCompleteComponent_completeBlock hq S),
    modelRank_completeBlock hq S]

/-- A gauge transformation $T \in \mathcal{G}_q(n)$ is a preferred basis for an MCM partition
`parts` (`3_MCM.tex` Definition "Preferred basis of an MCM") if there exist pairwise disjoint
coordinate blocks `block C` of size `rank C` such that $\mathcal{T}[C] = \mathrm{completeBlock}
(\mathrm{block}\,C)$ for every $C \in \mathrm{parts}$. -/
def IsPreferredBasis {q n : ℕ} [NeZero q] (T : GaugeTransform q n)
    (parts : Finset (Finset (InteractionVec q n))) : Prop :=
  ∃ block : Finset (InteractionVec q n) → Finset (Fin n),
    (parts : Set (Finset (InteractionVec q n))).PairwiseDisjoint block ∧
    ∀ C ∈ parts, (block C).card = modelRank C ∧ gtModel T C = completeBlock (block C)

theorem IsPreferredBasis_def {q n : ℕ} [NeZero q] (T : GaugeTransform q n)
    (parts : Finset (Finset (InteractionVec q n))) :
    IsPreferredBasis T parts ↔
      ∃ block : Finset (InteractionVec q n) → Finset (Fin n),
        (parts : Set (Finset (InteractionVec q n))).PairwiseDisjoint block ∧
        ∀ C ∈ parts, (block C).card = modelRank C ∧ gtModel T C = completeBlock (block C) :=
  Iff.rfl

/-- Construction of a preferred basis (`ppty:MCM:preferred-basis`): for every $q \ge 2$, every
MCM partition `parts`, and every choice of pairwise disjoint coordinate blocks `block C` of size
$\mathrm{rank}(C)$, there exists a gauge transformation $T \in \mathcal{G}_q(n)$ mapping each
ICC $C$ to `completeBlock (block C)`. -/
theorem exists_gaugeTransform_preferredBasis_with_blocks {q n : ℕ} [NeZero q] (hq : 2 ≤ q)
    {parts : Finset (Finset (InteractionVec q n))} (hparts : IsMCMPartition parts)
    (block : Finset (InteractionVec q n) → Finset (Fin n))
    (hdisj : (parts : Set (Finset (InteractionVec q n))).PairwiseDisjoint block)
    (hcard : ∀ C ∈ parts, (block C).card = modelRank C) :
    ∃ T : GaugeTransform q n,
      ∀ C ∈ parts, gtModel T C = completeBlock (block C) := by
  classical
  have _ : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
  rcases hparts.exists_bases_subset hq with ⟨B, hB, hBsub⟩
  have hB' := (IsIndependentWithBases_def parts B).mp hB
  have hli_sigma : LinearIndependent (ZMod q)
      (fun p : (C : parts) × (B C.1) ↦ (p.2 : InteractionVec q n)) :=
    (isIndependentWithBases_iff_linearIndependent_sigma hB'.1 hB'.2.1).mp hB
  let r := Fintype.card ((C : parts) × (B C.1))
  let eSigma : Fin r ≃ (C : parts) × (B C.1) := (Fintype.equivFin _).symm
  let B₀ : Fin r → InteractionVec q n := fun j ↦ ((eSigma j).2 : InteractionVec q n)
  have hB₀ : LinearIndependent (ZMod q) B₀ := hli_sigma.comp eSigma eSigma.injective
  have heqvB : ∀ C ∈ parts, B C ≃ block C := fun C hC ↦
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, (hBsub C hC).2.1, hcard C hC])
  let f : Fin r → Fin n := fun j ↦ (heqvB (eSigma j).1.1 (eSigma j).1.2 (eSigma j).2).1
  have hf : Function.Injective f := by
    intro j₁ j₂ hj
    apply eSigma.injective
    have h1 : f j₁ ∈ block (eSigma j₁).1.1 :=
      (heqvB (eSigma j₁).1.1 (eSigma j₁).1.2 (eSigma j₁).2).2
    have h2 : f j₂ ∈ block (eSigma j₂).1.1 :=
      (heqvB (eSigma j₂).1.1 (eSigma j₂).1.2 (eSigma j₂).2).2
    have hsameC : (eSigma j₁).1 = (eSigma j₂).1 := by
      by_contra hne
      have hdisjC := hdisj (eSigma j₁).1.2 (eSigma j₂).1.2
        (fun h ↦ hne (Subtype.ext h))
      rw [← hj] at h2
      exact Finset.disjoint_left.mp hdisjC h1 h2
    have hsubEq : ∀ (a b : (C : parts) × (B C.1)), a.1 = b.1 →
        (heqvB a.1.1 a.1.2 a.2).1 = (heqvB b.1.1 b.1.2 b.2).1 → a = b := by
      rintro ⟨⟨C₁, hC₁⟩, x₁⟩ ⟨⟨C₂, hC₂⟩, x₂⟩ hC12 hfx
      have hCeq : C₁ = C₂ := congrArg Subtype.val hC12
      subst hCeq
      have hinj := (heqvB C₁ hC₁).injective (Subtype.ext hfx)
      subst hinj; rfl
    exact hsubEq (eSigma j₁) (eSigma j₂) hsameC hj
  rcases exists_gaugeTransform_map_to_coords hq hB₀ hf with ⟨T, hT⟩
  refine ⟨T, fun C hC ↦ ?_⟩
  have hT_img : (gtModel T (B C) : Set (InteractionVec q n)) =
      ((block C).image fun i : Fin n ↦ (Pi.single i 1 : InteractionVec q n) :
        Set (InteractionVec q n)) := by
    ext v
    simp only [Finset.mem_coe, mem_gtModel_iff, Finset.mem_image]
    constructor
    · intro hv
      let x : B C := ⟨gtOpVec T⁻¹ v, hv⟩
      let p : (D : parts) × (B D.1) := ⟨⟨C, hC⟩, x⟩
      let j : Fin r := eSigma.symm p
      have heSigma : eSigma j = p := eSigma.apply_symm_apply p
      have hjv := hT j
      have hB₀j : B₀ j = gtOpVec T⁻¹ v := by dsimp only [B₀]; rw [heSigma]
      rw [hB₀j, gtOpVec_gtOpVec_inv] at hjv
      refine ⟨f j, ?_, hjv.symm⟩
      have hfj : f j = (heqvB C hC x).1 := by dsimp [f]; rw [heSigma]
      rw [hfj]
      exact (heqvB C hC x).2
    · rintro ⟨i, hi, rfl⟩
      let x : B C := (heqvB C hC).symm ⟨i, hi⟩
      let p : (D : parts) × (B D.1) := ⟨⟨C, hC⟩, x⟩
      let j : Fin r := eSigma.symm p
      have heSigma : eSigma j = p := eSigma.apply_symm_apply p
      have hfj : f j = i := by
        dsimp [f]; rw [heSigma]; simp [p, x]
      have hjv := hT j
      rw [hfj] at hjv
      have hinv := congrArg (gtOpVec T⁻¹) hjv
      rw [gtOpVec_inv_gtOpVec] at hinv
      rw [← hinv]
      have hB₀j : B₀ j = (x : InteractionVec q n) := by dsimp only [B₀]; rw [heSigma]
      rw [hB₀j]; exact x.2
  have hparts' := (IsMCMPartition_def parts).mp hparts
  have hcomplete_gt : IsCompleteComponent (gtModel T C) := (hparts'.1 C hC).2.gtModel T
  have hspan_C : Submodule.span (ZMod q) (B C : Set (InteractionVec q n)) =
      Submodule.span (ZMod q) (C : Set (InteractionVec q n)) := (hBsub C hC).2.2
  have hspan_gtC : Submodule.span (ZMod q) (gtModel T C : Set (InteractionVec q n)) =
      Submodule.span (ZMod q) (gtModel T (B C) : Set (InteractionVec q n)) := by
    have h1 : (gtModel T C : Set (InteractionVec q n)) =
        (gtOpVecLinearEquiv T).toLinearMap '' (C : Set (InteractionVec q n)) := by
      ext x; simp [gtModel_def, gtOpVecLinearEquiv_apply]
    have h2 : (gtModel T (B C) : Set (InteractionVec q n)) =
        (gtOpVecLinearEquiv T).toLinearMap '' (B C : Set (InteractionVec q n)) := by
      ext x; simp [gtModel_def, gtOpVecLinearEquiv_apply]
    rw [h1, h2, ← LinearMap.map_span, ← LinearMap.map_span, hspan_C]
  rw [Finset.ext_iff]
  intro v
  rw [← Finset.mem_coe, ← Finset.mem_coe, completeBlock_eq_span, ← hT_img, ← hspan_gtC]
  constructor
  · intro hv
    have hv0 : v ≠ 0 := fun h0 ↦ zero_notMem_of_isCompleteComponent hcomplete_gt (h0 ▸ hv)
    exact ⟨Submodule.subset_span hv, hv0⟩
  · rintro ⟨hv_span, hv0⟩
    exact ((hcomplete_gt.mem_span_iff v).mp hv_span).resolve_left hv0

/-- Existence of a preferred basis for every MCM (`ppty:MCM:preferred-basis`). -/
theorem exists_preferredBasis_of_isMCMPartition {q n : ℕ} [NeZero q] (hq : 2 ≤ q)
    {parts : Finset (Finset (InteractionVec q n))} (hparts : IsMCMPartition parts) :
    ∃ T : GaugeTransform q n, IsPreferredBasis T parts := by
  classical
  have hmle : ∑ C ∈ parts, modelRank C ≤ n := by
    rw [← (hparts.modelRank_eq_sum_and_dim hq).1]
    exact modelRank_le_n hq (parts.biUnion id)
  let m := parts.card
  let eP : Fin m ≃ parts := (Finset.equivFin parts).symm
  let offset : Fin m → ℕ := fun k ↦ ∑ j : Fin m, if j < k then modelRank (eP j).1 else 0
  have hdisj_fin : ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ →
      ∀ x : Fin n, ¬(offset k₁ ≤ x.1 ∧ x.1 < offset k₁ + modelRank (eP k₁).1 ∧
        offset k₂ ≤ x.1 ∧ x.1 < offset k₂ + modelRank (eP k₂).1) := by
    have hle_sum : ∀ {a b : Fin m}, a < b →
        offset a + modelRank (eP a).1 ≤ offset b := by
      intro a b hab
      have hlt_sub : ∀ j : Fin m,
          j < a → j ∈ (Finset.univ.filter (fun j : Fin m ↦ j < b)).erase a :=
        fun j hj ↦ Finset.mem_erase.mpr
          ⟨ne_of_lt hj, Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_trans hj hab⟩⟩
      calc offset a + modelRank (eP a).1
          = (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j < a), modelRank (eP j).1) +
              modelRank (eP a).1 := by simp [offset, Finset.sum_filter]
        _ ≤ (∑ j ∈ (Finset.univ.filter (fun j : Fin m ↦ j < b)).erase a, modelRank (eP j).1) +
              modelRank (eP a).1 :=
            Nat.add_le_add_right
              (Finset.sum_le_sum_of_subset fun j hj ↦ hlt_sub j (Finset.mem_filter.mp hj).2)
              (modelRank (eP a).1)
        _ = ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j < b), modelRank (eP j).1 := by
            rw [add_comm]
            exact Finset.add_sum_erase (Finset.univ.filter (fun j : Fin m ↦ j < b))
              (fun j ↦ modelRank (eP j).1) (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩)
        _ = offset b := by simp [offset, Finset.sum_filter]
    intro k₁ k₂ hne x ⟨h1l, h1r, h2l, h2r⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hle_sum hlt; omega
    · have := hle_sum hgt; omega
  have hbound : ∀ k : Fin m, offset k + modelRank (eP k).1 ≤ n := by
    intro k
    have hmem : ∀ j ∈ insert k (Finset.univ.filter (fun j : Fin m ↦ j < k)), j ∈ Finset.univ :=
      fun j _ ↦ Finset.mem_univ j
    have hnot : k ∉ Finset.univ.filter (fun j : Fin m ↦ j < k) := by simp
    have hsum1 : offset k + modelRank (eP k).1 =
        ∑ j ∈ insert k (Finset.univ.filter (fun j : Fin m ↦ j < k)), modelRank (eP j).1 := by
      rw [Finset.sum_insert hnot, add_comm]; simp [offset, Finset.sum_filter]
    have hsum2 : ∑ j ∈ insert k (Finset.univ.filter (fun j : Fin m ↦ j < k)),
        modelRank (eP j).1 ≤ ∑ j : Fin m, modelRank (eP j).1 :=
      Finset.sum_le_sum_of_subset hmem
    have hsum3 : ∑ j : Fin m, modelRank (eP j).1 = ∑ C ∈ parts, modelRank C := by
      rw [Equiv.sum_comp eP (fun C : parts ↦ modelRank C.1)]
      exact Finset.sum_coe_sort parts modelRank
    omega
  let block : Finset (InteractionVec q n) → Finset (Fin n) := fun C ↦
    if hC : C ∈ parts then
      let k := eP.symm ⟨C, hC⟩
      Finset.univ.filter fun x : Fin n ↦ offset k ≤ x.1 ∧ x.1 < offset k + modelRank (eP k).1
    else ∅
  have hdisjB : (parts : Set (Finset (InteractionVec q n))).PairwiseDisjoint block := by
    intro C₁ hC₁ C₂ hC₂ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]; intro x hx₁ hx₂
    dsimp only [block] at hx₁ hx₂
    rw [dite_eq_left_of_eq_true (eq_true (Finset.mem_coe.mp hC₁)), Finset.mem_filter] at hx₁
    rw [dite_eq_left_of_eq_true (eq_true (Finset.mem_coe.mp hC₂)), Finset.mem_filter] at hx₂
    have hk_ne : eP.symm ⟨C₁, hC₁⟩ ≠ eP.symm ⟨C₂, hC₂⟩ := fun heq ↦
      hne (congrArg (fun p : parts ↦ p.1) (eP.symm.injective heq))
    exact hdisj_fin _ _ hk_ne x ⟨hx₁.2.1, hx₁.2.2, hx₂.2.1, hx₂.2.2⟩
  have hcardB : ∀ C ∈ parts, (block C).card = modelRank C := by
    intro C hC
    dsimp only [block]
    rw [dite_eq_left_of_eq_true (eq_true hC)]
    set k := eP.symm ⟨C, hC⟩
    have hrk : modelRank (eP k).1 = modelRank C := by
      dsimp only [k]; rw [eP.apply_symm_apply ⟨C, hC⟩]
    set rK := modelRank (eP k).1
    have hbnd : offset k + rK ≤ n := hbound k
    have hcard_eq : (Finset.univ.filter fun x : Fin n ↦
        offset k ≤ x.1 ∧ x.1 < offset k + rK).card = rK := by
      refine (Finset.card_bij (t := (Finset.univ : Finset (Fin rK)))
        (fun x hx ↦ ⟨x.1 - offset k, by
          have hx' := (Finset.mem_filter.mp hx).2
          have h1 := hx'.1
          have h2 := hx'.2
          omega⟩) ?_ ?_ ?_).trans (Finset.card_fin rK)
      · intro _ _; exact Finset.mem_univ _
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1a := (Finset.mem_filter.mp hx₁).2.1
        have h2a := (Finset.mem_filter.mp hx₂).2.1
        have hval : x₁.1 - offset k = x₂.1 - offset k := congrArg Fin.val heq
        exact Fin.ext (by omega)
      · intro t _
        have ht : t.1 < rK := t.isLt
        refine ⟨⟨offset k + t.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · dsimp; omega
        · exact Fin.ext (by dsimp; omega)
    exact hcard_eq.trans hrk
  rcases exists_gaugeTransform_preferredBasis_with_blocks hq hparts block hdisjB hcardB with ⟨T, hT⟩
  refine ⟨T, ?_⟩
  rw [IsPreferredBasis_def]
  exact ⟨block, hdisjB, fun C hC ↦ ⟨hcardB C hC, hT C hC⟩⟩

/-! ### Section 5.2 & Appendix D.1: Concrete Figure 5 MCM examples -/

/-- The rank-2 ICC of the $q = 3, n = 3$ example in Figure 5a / Appendix D.1
(`fig:MCM:examples`). -/
def fig5aICC1 : Finset (InteractionVec 3 3) :=
  {![1, 1, 0], ![1, 0, 2], ![2, 1, 2], ![0, 1, 1],
   ![2, 2, 0], ![2, 0, 1], ![1, 2, 1], ![0, 2, 2]}

/-- The rank-1 ICC of the $q = 3, n = 3$ example in Figure 5a / Appendix D.1. -/
def fig5aICC2 : Finset (InteractionVec 3 3) := {![0, 0, 1], ![0, 0, 2]}

private theorem gtOpVec_fig4GT_basis :
    gtOpVec fig4GT ![1, 0, 0] = ![0, 1, 1] ∧
      gtOpVec fig4GT ![0, 1, 0] = ![1, 2, 2] ∧
      gtOpVec fig4GT ![1, 1, 0] = ![1, 0, 0] ∧
      gtOpVec fig4GT ![1, 0, 2] = ![0, 1, 0] ∧
      gtOpVec fig4GT ![0, 1, 1] = ![1, 2, 0] := by
  have h := fig4_gt_example_verified.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h0 := h 0; rwa [fig4ReducedOps_def, fig4TransformedReducedOps_def] at h0
  · have h1 := h 1; rwa [fig4ReducedOps_def, fig4TransformedReducedOps_def] at h1
  · have h2 := h 2; rwa [fig4ReducedOps_def, fig4TransformedReducedOps_def] at h2
  · have h3 := h 3; rwa [fig4ReducedOps_def, fig4TransformedReducedOps_def] at h3
  · have h4 := h 4; rwa [fig4ReducedOps_def, fig4TransformedReducedOps_def] at h4

/-- Figure 5a / Appendix D.1 ($q = 3, n = 3$): `fig4GT` transforms `fig5aICC1` into
`completeBlock {0, 1}` (8 operators) and `fig5aICC2` into `completeBlock {2}` (2 operators), and
forms a preferred basis for the MCM. -/
theorem fig5a_mcm_example_verified :
    gtModel fig4GT fig5aICC1 = completeBlock ({0, 1} : Finset (Fin 3)) ∧
      gtModel fig4GT fig5aICC2 = completeBlock ({2} : Finset (Fin 3)) ∧
      fig5aICC1.card = 8 ∧ fig5aICC2.card = 2 := by
  rcases gtOpVec_fig4GT_basis with ⟨_, h010, h110, h102, h011⟩
  have h001 : gtOpVec fig4GT ![0, 0, 1] = ![0, 0, 1] := by
    have heq : (![0, 0, 1] : InteractionVec 3 3) = ![0, 1, 1] - ![0, 1, 0] := by decide
    rw [heq, sub_eq_add_neg, gtOpVec_add, gtOpVec_neg, h011, h010]
    decide
  have h002 : gtOpVec fig4GT ![0, 0, 2] = ![0, 0, 2] := by
    have heq : (![0, 0, 2] : InteractionVec 3 3) = -![0, 0, 1] := by decide
    rw [heq, gtOpVec_neg, h001]
  have h212 : gtOpVec fig4GT ![2, 1, 2] = ![1, 1, 0] := by
    have heq : (![2, 1, 2] : InteractionVec 3 3) = ![1, 1, 0] + ![1, 0, 2] := by decide
    rw [heq, gtOpVec_add, h110, h102]
    decide
  have h220 : gtOpVec fig4GT ![2, 2, 0] = ![2, 0, 0] := by
    have heq : (![2, 2, 0] : InteractionVec 3 3) = -![1, 1, 0] := by decide
    rw [heq, gtOpVec_neg, h110]
    decide
  have h201 : gtOpVec fig4GT ![2, 0, 1] = ![0, 2, 0] := by
    have heq : (![2, 0, 1] : InteractionVec 3 3) = -![1, 0, 2] := by decide
    rw [heq, gtOpVec_neg, h102]
    decide
  have h121 : gtOpVec fig4GT ![1, 2, 1] = ![2, 2, 0] := by
    have heq : (![1, 2, 1] : InteractionVec 3 3) = -![2, 1, 2] := by decide
    rw [heq, gtOpVec_neg, h212]
    decide
  have h022 : gtOpVec fig4GT ![0, 2, 2] = ![2, 1, 0] := by
    have heq : (![0, 2, 2] : InteractionVec 3 3) = -![0, 1, 1] := by decide
    rw [heq, gtOpVec_neg, h011]
    decide
  have hz3 : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  refine ⟨?_, ?_, by decide, by decide⟩
  · ext v
    rw [gtModel_def, Finset.mem_image, mem_completeBlock_iff]
    constructor
    · rintro ⟨μ, hμ, rfl⟩
      simp only [fig5aICC1, Finset.mem_insert, Finset.mem_singleton] at hμ
      rcases hμ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [h110]; decide
      · rw [h102]; decide
      · rw [h212]; decide
      · rw [h011]; decide
      · rw [h220]; decide
      · rw [h201]; decide
      · rw [h121]; decide
      · rw [h022]; decide
    · rintro ⟨hv0, hvsupp⟩
      have hv2 : v 2 = 0 := by
        by_contra hne
        exact absurd (hvsupp 2 hne) (by decide)
      have hv_eq : v = ![v 0, v 1, 0] := by ext i; fin_cases i <;> simp [hv2]
      rcases hz3 (v 0) with h0 | h0 | h0 <;> rcases hz3 (v 1) with h1 | h1 | h1
      · exact absurd (by rw [hv_eq, h0, h1]; decide) hv0
      · exact ⟨![1, 0, 2], by simp [fig5aICC1], by rw [h102, hv_eq, h0, h1]⟩
      · exact ⟨![2, 0, 1], by simp [fig5aICC1], by rw [h201, hv_eq, h0, h1]⟩
      · exact ⟨![1, 1, 0], by simp [fig5aICC1], by rw [h110, hv_eq, h0, h1]⟩
      · exact ⟨![2, 1, 2], by simp [fig5aICC1], by rw [h212, hv_eq, h0, h1]⟩
      · exact ⟨![0, 1, 1], by simp [fig5aICC1], by rw [h011, hv_eq, h0, h1]⟩
      · exact ⟨![2, 2, 0], by simp [fig5aICC1], by rw [h220, hv_eq, h0, h1]⟩
      · exact ⟨![0, 2, 2], by simp [fig5aICC1], by rw [h022, hv_eq, h0, h1]⟩
      · exact ⟨![1, 2, 1], by simp [fig5aICC1], by rw [h121, hv_eq, h0, h1]⟩
  · ext v
    rw [gtModel_def, Finset.mem_image, mem_completeBlock_iff]
    constructor
    · rintro ⟨μ, hμ, rfl⟩
      simp only [fig5aICC2, Finset.mem_insert, Finset.mem_singleton] at hμ
      rcases hμ with rfl | rfl
      · rw [h001]; decide
      · rw [h002]; decide
    · rintro ⟨hv0, hvsupp⟩
      have h0 : v 0 = 0 := by by_contra hne; exact absurd (hvsupp 0 hne) (by decide)
      have h1 : v 1 = 0 := by by_contra hne; exact absurd (hvsupp 1 hne) (by decide)
      have hv_eq : v = ![0, 0, v 2] := by ext i; fin_cases i <;> simp [h0, h1]
      rcases hz3 (v 2) with h2 | h2 | h2
      · exact absurd (by rw [hv_eq, h2]; decide) hv0
      · exact ⟨![0, 0, 1], by simp [fig5aICC2], by rw [h001, hv_eq, h2]⟩
      · exact ⟨![0, 0, 2], by simp [fig5aICC2], by rw [h002, hv_eq, h2]⟩

/-- The gauge transformation $\boldsymbol{T}$ for the $q = 4, n = 2$ example in Figure 5b and
Appendix D.1 Eq. (`app:eq:exFig:GT:T`), sending $(1, 1) \mapsto (1, 0)$, $(2, 2) \mapsto (2, 0)$,
and $(3, 3) \mapsto (3, 0)$. -/
def fig5bGT : GaugeTransform 4 2 where
  val := ![![1, 1], ![1, 0]]
  inv := ![![0, 1], ![1, 3]]
  val_inv := by decide
  inv_val := by decide

/-- Figure 5b / Appendix D.1 ($q = 4, n = 2$): `fig5bGT` transforms the pairwise rank-1 CC
$\mathcal{M} = \{(1, 1), (2, 2), (3, 3)\}$ into the compact CC
$\mathcal{M}' = \{(1, 0), (2, 0), (3, 0)\} = \mathrm{completeBlock}(\{0\})$. -/
theorem fig5b_mcm_example_verified :
    let M : Finset (InteractionVec 4 2) := {![1, 1], ![2, 2], ![3, 3]}
    let M' : Finset (InteractionVec 4 2) := {![1, 0], ![2, 0], ![3, 0]}
    gtModel fig5bGT M = M' ∧ M' = completeBlock ({0} : Finset (Fin 2)) ∧ M.card = 3 := by
  intro M M'
  have h11 : gtOpVec fig5bGT ![1, 1] = ![1, 0] := by
    rw [gtOpVec_def]; decide
  have h22 : gtOpVec fig5bGT ![2, 2] = ![2, 0] := by
    rw [gtOpVec_def]; decide
  have h33 : gtOpVec fig5bGT ![3, 3] = ![3, 0] := by
    rw [gtOpVec_def]; decide
  have hz4 : ∀ a : ZMod 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
  refine ⟨?_, ?_, by decide⟩
  · ext v
    rw [gtModel_def, Finset.mem_image]
    simp only [M, M', Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨μ, rfl | rfl | rfl, rfl⟩
      · left; exact h11
      · right; left; exact h22
      · right; right; exact h33
    · rintro (rfl | rfl | rfl)
      · exact ⟨![1, 1], Or.inl rfl, h11⟩
      · exact ⟨![2, 2], Or.inr (Or.inl rfl), h22⟩
      · exact ⟨![3, 3], Or.inr (Or.inr rfl), h33⟩
  · ext v
    rw [mem_completeBlock_iff]
    simp only [M', Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl) <;> decide
    · rintro ⟨hv0, hvsupp⟩
      have hv1 : v 1 = 0 := by by_contra hne; exact absurd (hvsupp 1 hne) (by decide)
      have hv_eq : v = ![v 0, 0] := by ext i; fin_cases i <;> simp [hv1]
      rcases hz4 (v 0) with h0 | h0 | h0 | h0
      · exact absurd (by rw [hv_eq, h0]; decide) hv0
      · left; rw [hv_eq, h0]
      · right; left; rw [hv_eq, h0]
      · right; right; rw [hv_eq, h0]

end Papers.arxiv_2606_03429

