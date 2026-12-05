module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolei Shao, Mengya Yue, "The unique limit
   subvariety of the max-plus variety and finite basis properties", arXiv:2609.25843,
   https://arxiv.org/abs/2609.25843. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25843.SubvarietiesOfK
public import Papers.arxiv_2609_25843.Truncations
public import Papers.arxiv_2609_25843.UnitSemirings
public import Papers.arxiv_2609_25843.NonfiniteInterval
public import Papers.arxiv_2609_25843.OddCycleSemiring
public import Mathlib.Order.Atoms

/-!
# The Unique Limit Subvariety, Atom Lattice, Restriction Fibers, and Descending Chain

This module establishes the uniqueness of the limit subvariety `aiVarietyOf TR6` in both `varA`
and `varM`, characterizes hereditary finite basedness across `varA`, identifies `varK` as the
greatest hereditarily finitely based subvariety of both `varA` and `varM`, determines the two
atoms `aiVarietyOf AddIdempSemiring.M2` and `aiVarietyOf AddIdempSemiring.T2` of
`SubvarietyLattice varM` together with the finite basis and four-element subvariety lattice of
their join `varAtomsJoin`, computes the four fibers of the restriction map `restrictToAtomsJoin`,
and completes the descending-chain analysis `varB N ≤ aiVarietyOf (Truncation 2)` and proper
local finiteness below `varM` outside `varD`, all proved in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_25843.aiVarietyOf_TR6_le_varM`,
  `Papers.arxiv_2609_25843.aiVarietyOf_TR6_le_varA`,
  `Papers.arxiv_2609_25843.isLimitVariety_aiVarietyOf_TR6`,
  `Papers.arxiv_2609_25843.isHereditarilyFinitelyBased_iff_le_varK`,
  `Papers.arxiv_2609_25843.main_hfb_tfae`,
  `Papers.arxiv_2609_25843.isLimitVariety_iff_eq_aiVarietyOf_TR6_of_le_varA`,
  `Papers.arxiv_2609_25843.existsUnique_limitSubvariety_varA`,
  `Papers.arxiv_2609_25843.isLimitVariety_iff_eq_aiVarietyOf_TR6_of_le_varM`,
  `Papers.arxiv_2609_25843.existsUnique_limitSubvariety_varM`,
  `Papers.arxiv_2609_25843.main_unique_limit_and_hfb`.
- `Papers.arxiv_2609_25843.isGreatest_hfb_subvariety_varA`,
  `Papers.arxiv_2609_25843.isGreatest_hfb_subvariety_varM`,
  `Papers.arxiv_2609_25843.hfb_subvarieties_varA_eq_varM`,
  `Papers.arxiv_2609_25843.finite_hfb_subvarieties_varM`.
- `Papers.arxiv_2609_25843.truncationOneEquivM2`,
  `Papers.arxiv_2609_25843.bundled_M2_mem_varM`,
  `Papers.arxiv_2609_25843.t2ToTruncationTwoEmbedding`,
  `Papers.arxiv_2609_25843.bundled_T2_mem_varM`,
  `Papers.arxiv_2609_25843.not_mem_T2_tfae`,
  `Papers.arxiv_2609_25843.not_mem_M2_iff_exists_greatestPowEq`,
  `Papers.arxiv_2609_25843.aiVarietyOf_M2_ne_aiVarietyOf_T2`,
  `Papers.arxiv_2609_25843.isAtom_subvarietyLattice_varM_iff`.
- `Papers.arxiv_2609_25843.varAtomsJoin`, `Papers.arxiv_2609_25843.eqJoin2`,
  `Papers.arxiv_2609_25843.eqJoin3`, `Papers.arxiv_2609_25843.sigmaAtomsJoin`,
  `Papers.arxiv_2609_25843.varAtomsJoin_eq_aiVarietyModels`,
  `Papers.arxiv_2609_25843.le_varAtomsJoin_iff`,
  `Papers.arxiv_2609_25843.varAtomsJoin_lt_aiVarietyOf_truncation_two`,
  `Papers.arxiv_2609_25843.restrictToAtomsJoin`,
  `Papers.arxiv_2609_25843.preimage_restrictToAtomsJoin_trivial`,
  `Papers.arxiv_2609_25843.preimage_restrictToAtomsJoin_M2`,
  `Papers.arxiv_2609_25843.preimage_restrictToAtomsJoin_T2`,
  `Papers.arxiv_2609_25843.preimage_restrictToAtomsJoin_top`.
- `Papers.arxiv_2609_25843.varB_le_aiVarietyOf_truncation_two`,
  `Papers.arxiv_2609_25843.descending_greatestWord_tfae`,
  `Papers.arxiv_2609_25843.lt_varM_and_isLocallyFiniteClass_of_not_varD_le`.

## Source correspondence

- Source file: `SY.tex`:
  - Theorem 1.1 (, lines 76–86) and Section 5 (, lines 514–559,
    including Corollary 5.2 ): `aiVarietyOf_TR6_le_varM`,
    `aiVarietyOf_TR6_le_varA`, `isLimitVariety_aiVarietyOf_TR6`,
    `isHereditarilyFinitelyBased_iff_le_varK`, `main_hfb_tfae`,
    `isLimitVariety_iff_eq_aiVarietyOf_TR6_of_le_varA`, `existsUnique_limitSubvariety_varA`,
    `isLimitVariety_iff_eq_aiVarietyOf_TR6_of_le_varM`, `existsUnique_limitSubvariety_varM`,
    `main_unique_limit_and_hfb`, `isGreatest_hfb_subvariety_varA`,
    `isGreatest_hfb_subvariety_varM`, `hfb_subvarieties_varA_eq_varM`,
    `finite_hfb_subvarieties_varM`.
  - Section 11 (, lines 979–1051):
    - Proposition 11.1 (, `\eqref{T2-exclude}`, `\eqref{M2-exclude}`):
      `truncationOneEquivM2`, `bundled_M2_mem_varM`, `t2ToTruncationTwoEmbedding`,
      `bundled_T2_mem_varM`, `not_mem_T2_tfae`, `not_mem_M2_iff_exists_greatestPowEq`,
      `aiVarietyOf_M2_ne_aiVarietyOf_T2`, `isAtom_subvarietyLattice_varM_iff`.
    - Proposition 11.2 (, `\eqref{join1}`–`\eqref{join3}`):
      `varAtomsJoin`, `coe_varAtomsJoin_eq_classHSP`, `varAtomsJoin_le_varM`, `eqJoin2`,
      `eqJoin3`, `sigmaAtomsJoin`, `varAtomsJoin_eq_aiVarietyModels`, `le_varAtomsJoin_iff`,
      `varAtomsJoin_lt_aiVarietyOf_truncation_two`.
    - Corollary 11.3: `restrictToAtomsJoin`,
      `preimage_restrictToAtomsJoin_trivial`, `preimage_restrictToAtomsJoin_M2`,
      `preimage_restrictToAtomsJoin_T2`, `preimage_restrictToAtomsJoin_top`.
  - Section 12 (, Proposition 12.1  and Problem 12.2
    , lines 1062–1087): `varB_le_aiVarietyOf_truncation_two`,
    `descending_greatestWord_tfae`, `lt_varM_and_isLocallyFiniteClass_of_not_varD_le`.

## Formalization Notes

None.
-/

@[expose] public section

open FirstOrder FirstOrder.Language CategoryTheory

namespace Papers.arxiv_2609_25843

/-! ### The Unique Limit Subvariety and Greatest Hereditarily Finitely Based Subvariety -/

section UniqueLimitVariety

private lemma aiVarietyOf_le_iff_bundled_mem {S : Type} [AddIdempSemiring S] {V : AiVariety} :
    aiVarietyOf S ≤ V ↔ AddIdempSemiring.bundled S ∈ V := by
  rw [AiVariety.le_iff, coe_aiVarietyOf, AddIdempSemiring.variety_def]
  have hcl := isEquationalVariety_iff_closed.mp V.isEquationalVariety
  rw [classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2, Set.singleton_subset_iff]
  rfl

/-- The variety generated by `TR6` is a subvariety of the max-plus variety `varM`. -/
theorem aiVarietyOf_TR6_le_varM : aiVarietyOf TR6 ≤ varM :=
  aiVarietyOf_le_iff_bundled_mem.mpr bundled_TR6_mem_varM

/-- The variety generated by `TR6` is a subvariety of the ambient variety `varA`. -/
theorem aiVarietyOf_TR6_le_varA : aiVarietyOf TR6 ≤ varA :=
  aiVarietyOf_TR6_le_varM.trans varM_le_varA

/-- The variety `aiVarietyOf TR6` generated by `TR6` is a limit variety: it is nonfinitely based
and every proper subvariety is finitely based. -/
theorem isLimitVariety_aiVarietyOf_TR6 : IsLimitVariety (aiVarietyOf TR6 : AiClass) := by
  rw [isLimitVariety_iff]
  refine ⟨(aiVarietyOf TR6).isEquationalVariety, not_isFinitelyBasedClass_aiVarietyOf_TR6,
    fun W hW hWss ↦ ?_⟩
  let WV : AiVariety := mkAiVariety W hW
  have hlt : WV < aiVarietyOf TR6 := AiVariety.lt_iff.mpr hWss
  have hnotTR : AddIdempSemiring.bundled TR6 ∉ WV := fun hmem ↦
    not_le_of_gt hlt (aiVarietyOf_le_iff_bundled_mem.mpr hmem)
  have hWVA : WV ≤ varA := hlt.le.trans aiVarietyOf_TR6_le_varA
  have hWVK : WV ≤ varK := (not_mem_TR6_iff_le_varK hWVA).mp hnotTR
  exact isHereditarilyFinitelyBased_varK.2 W hW (AiVariety.le_iff.mp hWVK)

/-- For any subvariety `V ≤ varA`, `V` is hereditarily finitely based if and only if `V ≤ varK`. -/
theorem isHereditarilyFinitelyBased_iff_le_varK {V : AiVariety} (hVA : V ≤ varA) :
    IsHereditarilyFinitelyBased (V : AiClass) ↔ V ≤ varK := by
  refine ⟨fun hHFB ↦ (not_mem_TR6_iff_le_varK hVA).mp fun hTR ↦ ?_, fun hVK ↦ ?_⟩
  · exact not_isFinitelyBasedClass_aiVarietyOf_TR6
      (hHFB.2 (aiVarietyOf TR6 : AiClass) (aiVarietyOf TR6).isEquationalVariety
        (AiVariety.le_iff.mp (aiVarietyOf_le_iff_bundled_mem.mpr hTR)))
  · exact ⟨V.isEquationalVariety, fun W hW hWV ↦
      isHereditarilyFinitelyBased_varK.2 W hW (hWV.trans (AiVariety.le_iff.mp hVK))⟩

/-- For any subvariety `V ≤ varA`, excluding `TR6`, modeling `eqP`, and hereditary finite
basedness are equivalent. -/
theorem main_hfb_tfae {V : AiVariety} (hVA : V ≤ varA) :
    List.TFAE [AddIdempSemiring.bundled TR6 ∉ V, V ≤ aiVarietyModels {eqP},
      IsHereditarilyFinitelyBased (V : AiClass)] := by
  tfae_have 1 ↔ 2 := not_mem_TR6_iff_le_eqP hVA
  tfae_have 1 ↔ 3 := (not_mem_TR6_iff_le_varK hVA).trans
    (isHereditarilyFinitelyBased_iff_le_varK hVA).symm
  tfae_finish

/-- A subvariety `L ≤ varA` is a limit variety if and only if `L = aiVarietyOf TR6`. -/
theorem isLimitVariety_iff_eq_aiVarietyOf_TR6_of_le_varA {L : AiVariety} (hLA : L ≤ varA) :
    IsLimitVariety (L : AiClass) ↔ L = aiVarietyOf TR6 := by
  refine ⟨fun hlim ↦ ?_, fun hEq ↦ hEq ▸ isLimitVariety_aiVarietyOf_TR6⟩
  have hTR : AddIdempSemiring.bundled TR6 ∈ L := by
    by_contra hnot
    have hLK : L ≤ varK := (not_mem_TR6_iff_le_varK hLA).mp hnot
    exact hlim.2.1 ((isHereditarilyFinitelyBased_iff_le_varK hLA).mpr hLK).isFinitelyBasedClass
  have hle : aiVarietyOf TR6 ≤ L := aiVarietyOf_le_iff_bundled_mem.mpr hTR
  rcases eq_or_lt_of_le hle with hEq | hlt
  · exact hEq.symm
  · exact (not_isFinitelyBasedClass_aiVarietyOf_TR6
      (hlim.2.2 (aiVarietyOf TR6 : AiClass) (aiVarietyOf TR6).isEquationalVariety
        (AiVariety.lt_iff.mp hlt))).elim

/-- `aiVarietyOf TR6` is the unique limit subvariety in `SubvarietyLattice varA`. -/
theorem existsUnique_limitSubvariety_varA :
    ∃! L : SubvarietyLattice varA, IsLimitVariety (L.1 : AiClass) :=
  ⟨⟨aiVarietyOf TR6, aiVarietyOf_TR6_le_varA⟩, isLimitVariety_aiVarietyOf_TR6,
    fun L hL ↦ Subtype.ext ((isLimitVariety_iff_eq_aiVarietyOf_TR6_of_le_varA L.2).mp hL)⟩

/-- A subvariety `L ≤ varM` is a limit variety if and only if `L = aiVarietyOf TR6`. -/
theorem isLimitVariety_iff_eq_aiVarietyOf_TR6_of_le_varM {L : AiVariety} (hLM : L ≤ varM) :
    IsLimitVariety (L : AiClass) ↔ L = aiVarietyOf TR6 :=
  isLimitVariety_iff_eq_aiVarietyOf_TR6_of_le_varA (hLM.trans varM_le_varA)

/-- `aiVarietyOf TR6` is the unique limit subvariety in `SubvarietyLattice varM`. -/
theorem existsUnique_limitSubvariety_varM :
    ∃! L : SubvarietyLattice varM, IsLimitVariety (L.1 : AiClass) :=
  ⟨⟨aiVarietyOf TR6, aiVarietyOf_TR6_le_varM⟩, isLimitVariety_aiVarietyOf_TR6,
    fun L hL ↦ Subtype.ext ((isLimitVariety_iff_eq_aiVarietyOf_TR6_of_le_varM L.2).mp hL)⟩

/-- Complete hereditary finite basis and unique limit subvariety theorem: equivalence of
`TR6 ∉ V`, `eqP`, and hereditary finite basedness across `varA`, finiteness of
`SubvarietyLattice varK` with ten-variable finite equational bases, and uniqueness of the limit
subvariety in both `varA` and `varM`. -/
theorem main_unique_limit_and_hfb :
    (∀ V : AiVariety, V ≤ varA →
      List.TFAE [AddIdempSemiring.bundled TR6 ∉ V, V ≤ aiVarietyModels {eqP},
        IsHereditarilyFinitelyBased (V : AiClass)]) ∧
    Finite (SubvarietyLattice varK) ∧
    (∀ V : AiVariety, V ≤ varK →
      ∃ E : Finset addIdempSemiring.FinEquation,
        (∀ e ∈ E, e.1 ≤ 10) ∧ V = aiVarietyModels (E : Set addIdempSemiring.FinEquation)) ∧
    (∃! L : SubvarietyLattice varA, IsLimitVariety (L.1 : AiClass)) ∧
    (∃! L : SubvarietyLattice varM, IsLimitVariety (L.1 : AiClass)) :=
  ⟨fun _ hVA ↦ main_hfb_tfae hVA,
    finite_subvarietyLattice_varK,
    fun _ hVK ↦ exists_finite_basis_le_ten_of_le_varK hVK,
    existsUnique_limitSubvariety_varA,
    existsUnique_limitSubvariety_varM⟩

/-- `varK` is the greatest hereditarily finitely based subvariety of `varA`. -/
theorem isGreatest_hfb_subvariety_varA :
    IsGreatest {V : AiVariety | V ≤ varA ∧ IsHereditarilyFinitelyBased (V : AiClass)} varK :=
  ⟨⟨varK_le_varA, isHereditarilyFinitelyBased_varK⟩,
    fun _ ⟨hVA, hHFB⟩ ↦ (isHereditarilyFinitelyBased_iff_le_varK hVA).mp hHFB⟩

/-- `varK` is the greatest hereditarily finitely based subvariety of `varM`. -/
theorem isGreatest_hfb_subvariety_varM :
    IsGreatest {V : AiVariety | V ≤ varM ∧ IsHereditarilyFinitelyBased (V : AiClass)} varK :=
  ⟨⟨varK_le_varM, isHereditarilyFinitelyBased_varK⟩,
    fun _ ⟨hVM, hHFB⟩ ↦
      (isHereditarilyFinitelyBased_iff_le_varK (hVM.trans varM_le_varA)).mp hHFB⟩

/-- `varA` and `varM` have the exact same family of hereditarily finitely based subvarieties. -/
theorem hfb_subvarieties_varA_eq_varM :
    {V : AiVariety | V ≤ varA ∧ IsHereditarilyFinitelyBased (V : AiClass)} =
      {V : AiVariety | V ≤ varM ∧ IsHereditarilyFinitelyBased (V : AiClass)} := by
  ext V
  exact ⟨fun ⟨hVA, hHFB⟩ ↦
      ⟨((isHereditarilyFinitelyBased_iff_le_varK hVA).mp hHFB).trans varK_le_varM, hHFB⟩,
    fun ⟨hVM, hHFB⟩ ↦ ⟨hVM.trans varM_le_varA, hHFB⟩⟩

/-- The family of hereditarily finitely based subvarieties of `varM` is finite. -/
theorem finite_hfb_subvarieties_varM :
    ({V : AiVariety | V ≤ varM ∧ IsHereditarilyFinitelyBased (V : AiClass)}).Finite := by
  have _ : Finite (SubvarietyLattice varK) := finite_subvarietyLattice_varK
  refine (Set.toFinite (Set.Iic varK)).subset fun V ⟨hVM, hHFB⟩ ↦ ?_
  exact (isHereditarilyFinitelyBased_iff_le_varK (hVM.trans varM_le_varA)).mp hHFB

end UniqueLimitVariety

/-! ### The Two Atoms `M2` and `T2`, Exclusion Criteria, and Subvariety Lattice Atoms -/

section AtomsOfVarM

/-- Commutative multiplication instance on `AddIdempSemiring.M2`. -/
instance instIsCommMulM2 : IsCommMul AddIdempSemiring.M2 where
  mul_comm := by decide

/-- Commutative multiplication instance on `AddIdempSemiring.T2`. -/
instance instIsCommMulT2 : IsCommMul AddIdempSemiring.T2 where
  mul_comm _ _ := rfl

/-- Canonical `addIdempSemiring`-isomorphism between `Truncation 1` and `AddIdempSemiring.M2`. -/
def truncationOneEquivM2 : Truncation 1 ≃[addIdempSemiring] AddIdempSemiring.M2 where
  toFun a := if a.val.1 = 0 then .zero else .one
  invFun | .zero => ⟨⟨0, by decide⟩⟩ | .one => ⟨⟨1, by decide⟩⟩
  left_inv a := by
    rcases a with ⟨i⟩
    fin_cases i <;> rfl
  right_inv b := by cases b <;> rfl
  map_fun' f x := by
    cases f <;>
      simp only [AddIdempSemiring.CompatibleAddIdempSemiring.funMap_add,
        AddIdempSemiring.CompatibleAddIdempSemiring.funMap_mul, Function.comp_apply] <;>
      rcases x 0 with ⟨i₀⟩ <;> rcases x 1 with ⟨i₁⟩ <;> fin_cases i₀ <;> fin_cases i₁ <;> rfl
  map_rel' r := r.elim

/-- Definitional formula for `truncationOneEquivM2`. -/
theorem truncationOneEquivM2_def (a : Truncation 1) :
    truncationOneEquivM2 a = if a.val.1 = 0 then .zero else .one := rfl

/-- `truncationOneEquivM2` sends `Truncation.zero 1` to `M2.zero`. -/
@[simp, grind =] theorem truncationOneEquivM2_zero :
    truncationOneEquivM2 (Truncation.zero 1) = AddIdempSemiring.M2.zero := rfl

/-- `truncationOneEquivM2` sends `Truncation.top 1` to `M2.one`. -/
@[simp, grind =] theorem truncationOneEquivM2_top :
    truncationOneEquivM2 (Truncation.top 1) = AddIdempSemiring.M2.one := rfl

/-- The two-element semilattice ai-semiring `AddIdempSemiring.M2` belongs to `varM`. -/
theorem bundled_M2_mem_varM : AddIdempSemiring.bundled AddIdempSemiring.M2 ∈ varM := by
  have hclH := (isEquationalVariety_iff_closed.mp varM.isEquationalVariety).1
  exact hclH ⟨AddIdempSemiring.bundled (Truncation 1), bundled_truncation_mem_varM 1,
    truncationOneEquivM2.toHom, truncationOneEquivM2.surjective⟩

/-- `aiVarietyOf AddIdempSemiring.M2` is a subvariety of `varM`. -/
theorem aiVarietyOf_M2_le_varM : aiVarietyOf AddIdempSemiring.M2 ≤ varM :=
  aiVarietyOf_le_iff_bundled_mem.mpr bundled_M2_mem_varM

/-- Canonical `addIdempSemiring`-embedding of `AddIdempSemiring.T2` onto `{1, 2}` inside
`Truncation 2`. -/
def t2ToTruncationTwoEmbedding : AddIdempSemiring.T2 ↪[addIdempSemiring] Truncation 2 where
  toFun | .zero => ⟨⟨1, by decide⟩⟩ | .one => ⟨⟨2, by decide⟩⟩
  inj' a b h := by cases a <;> cases b <;> simp_all
  map_fun' f x := by
    cases f <;>
      simp only [AddIdempSemiring.CompatibleAddIdempSemiring.funMap_add,
        AddIdempSemiring.CompatibleAddIdempSemiring.funMap_mul, Function.comp_apply] <;>
      cases x 0 <;> cases x 1 <;> rfl
  map_rel' r := r.elim

/-- Definitional formula for `t2ToTruncationTwoEmbedding`. -/
theorem t2ToTruncationTwoEmbedding_def :
    (t2ToTruncationTwoEmbedding : AddIdempSemiring.T2 → Truncation 2) =
      fun | .zero => ⟨⟨1, by decide⟩⟩ | .one => ⟨⟨2, by decide⟩⟩ := rfl

/-- `t2ToTruncationTwoEmbedding` maps `T2.zero` to `1` in `Truncation 2`. -/
@[simp, grind =] theorem t2ToTruncationTwoEmbedding_zero :
    t2ToTruncationTwoEmbedding .zero = ⟨⟨1, by decide⟩⟩ := rfl

/-- `t2ToTruncationTwoEmbedding` maps `T2.one` to `2` in `Truncation 2`. -/
@[simp, grind =] theorem t2ToTruncationTwoEmbedding_one :
    t2ToTruncationTwoEmbedding .one = ⟨⟨2, by decide⟩⟩ := rfl

/-- The two-element constant-top ai-semiring `AddIdempSemiring.T2` belongs to `varM`. -/
theorem bundled_T2_mem_varM : AddIdempSemiring.bundled AddIdempSemiring.T2 ∈ varM := by
  have hclS := (isEquationalVariety_iff_closed.mp varM.isEquationalVariety).2.1
  exact hclS ⟨AddIdempSemiring.bundled (Truncation 2), bundled_truncation_mem_varM 2,
    ⟨t2ToTruncationTwoEmbedding⟩⟩

/-- `aiVarietyOf AddIdempSemiring.T2` is a subvariety of `varM`. -/
theorem aiVarietyOf_T2_le_varM : aiVarietyOf AddIdempSemiring.T2 ≤ varM :=
  aiVarietyOf_le_iff_bundled_mem.mpr bundled_T2_mem_varM

private structure IsModelVarALocal (S : Type*) [AddIdempSemiring S] [IsCommMul S] : Prop where
  mul_absorb : ∀ x y : S, x * y + x = x * y
  sq_absorb : ∀ x y : S, x * x + y * y + x * y = x * x + y * y

private lemma unpack_mem_varA_local {B : Bundled.{0} addIdempSemiring.Structure} (hB : B ∈ varA) :
    ∃ (inst1 : AddIdempSemiring B),
      @AddIdempSemiring.toStructure B inst1 = B.str ∧
      ∃ (instc : @IsCommMul B inst1.toMul), @IsModelVarALocal B inst1 instc := by
  rw [AiVariety.mem_iff, varA_def, coe_aiVarietyModels, sigmaA_def] at hB
  have hcomm : B ∈ modelsFinEquations.{0, 0, 0} (commAiAxioms : Set addIdempSemiring.FinEquation) :=
    modelsFinEquations_anti (Finset.coe_subset.mpr
      ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))) hB
  rcases models_commAiAxioms_iff.mp hcomm with ⟨inst1, inst2, hstr, hsemi⟩
  have hmod := mem_modelsFinEquations_iff.mp hB
  have hA0 := hmod eqA (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
  have hB0 := hmod eqB (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  rcases B with ⟨β, str⟩
  dsimp only at inst1 inst2 hstr hsemi hA0 hB0; subst hstr
  let _ := inst1
  let hc : IsCommMul β := isCommMul_of_toSemigroup_eq inst1 inst2 hsemi
  exact ⟨inst1, rfl, hc, ⟨(satisfiesEquation_eqA_iff (S := β)).mp hA0,
    (satisfiesEquation_eqB_iff (S := β)).mp hB0⟩⟩

private lemma exists_failed_absorb_of_not_mem {S : Type} [AddIdempSemiring S] [IsCommMul S]
    {V : AiVariety} (hVA : V ≤ varA) (hnot : AddIdempSemiring.bundled S ∉ V) :
    ∃ (n : ℕ) (u : addIdempSemiring.Term (Fin n)) (q : CommWord (Fin n)),
      (∀ B ∈ V, SatisfiesEquation B u (AddIdempSemiring.addTerm u q.toTerm)) ∧
      ¬ SatisfiesEquation S u (AddIdempSemiring.addTerm u q.toTerm) := by
  have hex_eq : ∃ e ∈ finEquationalTheory (V : AiClass), ¬ SatisfiesEquation S e.2.1 e.2.2 := by
    by_contra hall; push Not at hall; apply hnot
    rw [AiVariety.mem_iff,
      isEquationalVariety_iff_eq_modelsFinEquations_finEquationalTheory.mp V.isEquationalVariety,
      mem_modelsFinEquations_iff]
    exact hall
  obtain ⟨⟨n, t₁, t₂⟩, heV, hnotS⟩ := hex_eq
  rw [satisfiesEquation_iff_forall_commWordSupport_absorb] at hnotS
  have habs_of : ∀ B ∈ V,
      (∀ w ∈ commWordSupport t₂,
        SatisfiesEquation B t₁ (AddIdempSemiring.addTerm t₁ w.toTerm)) ∧
      (∀ w ∈ commWordSupport t₁,
        SatisfiesEquation B t₂ (AddIdempSemiring.addTerm t₂ w.toTerm)) := by
    intro B hBV
    have hBt := heV B hBV
    rcases unpack_mem_varA_local (hVA hBV) with ⟨inst1, hstr, hc, _⟩
    rcases B with ⟨β, str⟩; dsimp only at inst1 hstr hc hBt ⊢; subst hstr; let _ := inst1
    exact (satisfiesEquation_iff_forall_commWordSupport_absorb t₁ t₂).mp hBt
  by_cases h1 : ∀ w ∈ commWordSupport t₂,
      SatisfiesEquation S t₁ (AddIdempSemiring.addTerm t₁ w.toTerm)
  · have h2 : ∃ w ∈ commWordSupport t₁,
        ¬ SatisfiesEquation S t₂ (AddIdempSemiring.addTerm t₂ w.toTerm) := by
      by_contra ha; push Not at ha; exact hnotS ⟨h1, ha⟩
    obtain ⟨q, hq, hnotq⟩ := h2
    exact ⟨n, t₂, q, fun B hBV ↦ (habs_of B hBV).2 q hq, hnotq⟩
  · push Not at h1
    obtain ⟨q, hq, hnotq⟩ := h1
    exact ⟨n, t₁, q, fun B hBV ↦ (habs_of B hBV).1 q hq, hnotq⟩

private lemma powPos_add_local {M : Type*} [Semigroup M] (x : M) {a b : ℕ} (ha : 1 ≤ a)
    (hb : 1 ≤ b) : powPos x (a + b) = powPos x a * powPos x b := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb) with ⟨d, rfl⟩
  induction d with
  | zero => simp [powPos_succ x ha]
  | succ d ih =>
    rw [show a + (d + 1 + 1) = (a + (d + 1)) + 1 by omega, powPos_succ x (by omega),
      ih (Nat.succ_pos d), powPos_succ x (Nat.succ_pos d), mul_assoc]

private lemma powPos_natLE_of_le_local {S : Type*} [AddIdempSemiring S]
    (hA : ∀ a b : S, a * b + a = a * b) (x : S) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    AddIdempSemiring.natLE (powPos x a) (powPos x b) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact AddIdempSemiring.natLE_refl _
  · rw [show b = a + (b - a) from (Nat.add_sub_of_le hab).symm,
      powPos_add_local x ha (by omega), AddIdempSemiring.natLE_iff, add_comm]
    exact hA _ _

private lemma eval_const_on_content {α S : Type*} [DecidableEq α] [Semigroup S] [IsCommMul S]
    (w : CommWord α) (v : α → S) (x : S) (hv : ∀ a ∈ w.content, v a = x) :
    w.eval v = powPos x w.length := by
  induction w using CommWord.recOnMul with
  | of a => simp [hv a (by simp)]
  | mul w₁ w₂ ih₁ ih₂ =>
    rw [CommWord.eval_mul, CommWord.length_mul,
      powPos_add_local x w₁.one_le_length w₂.one_le_length,
      ih₁ (fun a ha ↦ hv a (by simp [ha])), ih₂ (fun a ha ↦ hv a (by simp [ha]))]

private lemma realize_const_of_not_isProper {α S : Type*} [DecidableEq α] [AddIdempSemiring S]
    [addIdempSemiring.Structure S] [AddIdempSemiring.CompatibleAddIdempSemiring S]
    {t : addIdempSemiring.Term α} (ht : ¬ t.IsProper) (v : α → S) (x : S)
    (hv : ∀ a ∈ t.varFinset, v a = x) : t.realize v = x := by
  induction t using AddIdempSemiring.term_ind with
  | var a => simpa using hv a (by simp)
  | add t₁ t₂ ih₁ ih₂ =>
    rw [AddIdempSemiring.realize_addTerm,
      ih₁ (fun h ↦ ht ((Term.isProper_addTerm t₁ t₂).mpr (Or.inl h)))
        (fun a ha ↦ hv a (by simp [ha])),
      ih₂ (fun h ↦ ht ((Term.isProper_addTerm t₁ t₂).mpr (Or.inr h)))
        (fun a ha ↦ hv a (by simp [ha])),
      AddIdempSemiring.add_self]
  | mul t₁ t₂ _ _ => exact (ht ((Term.isProper_mulTerm t₁ t₂).mpr trivial)).elim

private lemma eq_of_of_length_one_local {α : Type*} {w : CommWord α} (h : w.length = 1) :
    ∃ a : α, w = CommWord.of a := by
  rcases w with ⟨m, hm⟩; rw [CommWord.length_def] at h
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hm
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem ha
  have hs : s = 0 := Multiset.card_eq_zero.mp (by simp only [Multiset.card_cons] at h; omega)
  subst hs; exact ⟨a, CommWord.ext (by simp)⟩

private lemma realize_eq_finsetSum_varFinset_of_mul_eq_add {α S : Type*} [DecidableEq α]
    [AddIdempSemiring S] [addIdempSemiring.Structure S]
    [AddIdempSemiring.CompatibleAddIdempSemiring S]
    (hmul : ∀ x y : S, x * y = x + y) (t : addIdempSemiring.Term α) (v : α → S) :
    t.realize v =
      AddIdempSemiring.finsetSum t.varFinset (AddIdempSemiring.varFinset_nonempty t) v := by
  induction t using AddIdempSemiring.term_ind with
  | var _ => simp
  | add t₁ t₂ ih₁ ih₂ =>
    rw [AddIdempSemiring.realize_addTerm, ih₁, ih₂, ← AddIdempSemiring.finsetSum_union]
    exact AddIdempSemiring.finsetSum_congr _ _
      (AddIdempSemiring.varFinset_addTerm t₁ t₂).symm fun _ _ ↦ rfl
  | mul t₁ t₂ ih₁ ih₂ =>
    rw [AddIdempSemiring.realize_mulTerm, hmul, ih₁, ih₂, ← AddIdempSemiring.finsetSum_union]
    exact AddIdempSemiring.finsetSum_congr _ _
      (AddIdempSemiring.varFinset_mulTerm t₁ t₂).symm fun _ _ ↦ rfl

/-- For any subvariety `V ≤ varM`, excluding `AddIdempSemiring.T2`, satisfying multiplicative
idempotence `powerStabEq 1` (`x ≈ x^2`), and lying below `aiVarietyOf AddIdempSemiring.M2` are
equivalent. -/
theorem not_mem_T2_tfae {V : AiVariety} (hVM : V ≤ varM) :
    List.TFAE [AddIdempSemiring.bundled AddIdempSemiring.T2 ∉ V,
      V ≤ aiVarietyModels {powerStabEq 1},
      V ≤ aiVarietyOf AddIdempSemiring.M2] := by
  have hVA : V ≤ varA := hVM.trans varM_le_varA
  tfae_have 1 → 2 := by
    intro hnotT2 B hBV
    obtain ⟨n, u, q, huV, hnotT⟩ := exists_failed_absorb_of_not_mem hVA hnotT2
    have hnu : ¬ u.IsProper := fun hu ↦ hnotT <|
      (AddIdempSemiring.satisfiesEquation_T2_iff _ _).mpr
        (Or.inl ⟨hu, (Term.isProper_addTerm _ _).mpr (Or.inl hu)⟩)
    rw [coe_aiVarietyModels, mem_modelsFinEquations_iff]; rintro _ rfl
    have hBu := huV B hBV
    rcases unpack_mem_varA_local (hVA hBV) with ⟨inst1, hstr, hc, hmA⟩
    rcases B with ⟨β, str⟩; dsimp only at inst1 hstr hc hmA hBu ⊢; subst hstr; let _ := inst1
    rw [satisfiesEquation_powerStabEq_iff]; intro x; change x = x * x
    have hx_le : AddIdempSemiring.natLE x (x * x) := by
      rw [AddIdempSemiring.natLE_iff, add_comm]; exact hmA.mul_absorb x x
    by_cases hq1 : q.length = 1
    · obtain ⟨j, rfl⟩ := eq_of_of_length_one_local hq1
      have hnj : j ∉ u.varFinset := fun hj ↦ hnotT <| by
        rw [CommWord.toTerm_of, AddIdempSemiring.satisfiesEquation_T2_iff]
        refine Or.inr ⟨hnu, fun hp ↦ ?_, ?_⟩
        · rcases (Term.isProper_addTerm u (.var j)).mp hp with h1 | h2
          · exact hnu h1
          · exact (Term.isProper_var j).mp h2
        · rw [AddIdempSemiring.varFinset_addTerm, Term.varFinset,
            Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hj)]
      let v : Fin n → β := fun i ↦ if i = j then x * x else x
      have huv : u.realize v = x :=
        realize_const_of_not_isProper hnu v x fun a ha ↦ by
          have haj : a ≠ j := fun hEq ↦ hnj (hEq ▸ ha); simp [v, haj]
      have hsat := hBu v
      rw [AddIdempSemiring.realize_addTerm, CommWord.toTerm_of, Term.realize_var, huv] at hsat
      have hxx_le : AddIdempSemiring.natLE (x * x) x := by
        rw [AddIdempSemiring.natLE_iff, add_comm]; simpa [v] using hsat.symm
      exact AddIdempSemiring.natLE_antisymm hx_le hxx_le
    · have hq2 : 2 ≤ q.length := by have := q.one_le_length; omega
      let v : Fin n → β := fun _ ↦ x
      have huv : u.realize v = x := realize_const_of_not_isProper hnu v x fun _ _ ↦ rfl
      have hqv : q.eval v = powPos x q.length := eval_const_on_content q v x fun _ _ ↦ rfl
      have hsat := hBu v
      rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, huv, hqv] at hsat
      have hpow_le : AddIdempSemiring.natLE (powPos x q.length) x := by
        rw [AddIdempSemiring.natLE_iff, add_comm]; exact hsat.symm
      have hxx_pow : AddIdempSemiring.natLE (x * x) (powPos x q.length) := by
        simpa only [powPos_two] using
          powPos_natLE_of_le_local hmA.mul_absorb x (by decide : 1 ≤ 2) hq2
      exact AddIdempSemiring.natLE_antisymm hx_le (AddIdempSemiring.natLE_trans hxx_pow hpow_le)
  tfae_have 2 → 3 := by
    intro hV1 B hBV
    rw [coe_aiVarietyOf, AddIdempSemiring.mem_variety_iff]; rintro ⟨n, t₁, t₂⟩ hM2
    have hvar : t₁.varFinset = t₂.varFinset :=
      (AddIdempSemiring.satisfiesEquation_M2_iff t₁ t₂).mp hM2
    have hp1 : SatisfiesEquation B (powerStabEq 1).2.1 (powerStabEq 1).2.2 :=
      (mem_modelsFinEquations_iff.mp (hV1 hBV)) (powerStabEq 1) rfl
    rcases unpack_mem_varA_local (hVA hBV) with ⟨inst1, hstr, hc, hmA⟩
    rcases B with ⟨β, str⟩; dsimp only at inst1 hstr hc hmA hp1 ⊢; subst hstr; let _ := inst1
    have hidem : ∀ x : β, x * x = x :=
      fun x ↦ ((satisfiesEquation_powerStabEq_iff 1).mp hp1 x).symm
    have hmul : ∀ x y : β, x * y = x + y := fun x y ↦ by
      refine AddIdempSemiring.natLE_antisymm ?_ ?_
      · rw [AddIdempSemiring.natLE_iff, add_comm]
        have hb := hmA.sq_absorb x y
        rwa [hidem x, hidem y] at hb
      · refine AddIdempSemiring.add_natLE_iff.mpr ⟨?_, ?_⟩
        · rw [AddIdempSemiring.natLE_iff, add_comm]; exact hmA.mul_absorb x y
        · rw [AddIdempSemiring.natLE_iff, add_comm, IsCommMul.mul_comm x y]
          exact hmA.mul_absorb y x
    intro v
    rw [realize_eq_finsetSum_varFinset_of_mul_eq_add hmul t₁ v,
      realize_eq_finsetSum_varFinset_of_mul_eq_add hmul t₂ v]
    exact AddIdempSemiring.finsetSum_congr _ _ hvar fun _ _ ↦ rfl
  tfae_have 3 → 1 := by
    intro hVM2 hT2
    have hp_M2 : SatisfiesEquation AddIdempSemiring.M2 (powerStabEq 1).2.1 (powerStabEq 1).2.2 := by
      rw [satisfiesEquation_powerStabEq_iff]; decide
    have hp_T2 : SatisfiesEquation AddIdempSemiring.T2 (powerStabEq 1).2.1 (powerStabEq 1).2.2 :=
      (mem_aiVarietyOf_iff.mp (hVM2 hT2)) (powerStabEq 1) hp_M2
    have h0 := (satisfiesEquation_powerStabEq_iff 1).mp hp_T2 .zero
    exact (by decide : AddIdempSemiring.T2.zero ≠
      AddIdempSemiring.T2.zero * AddIdempSemiring.T2.zero) h0
  tfae_finish

private lemma powPos_M2_zero {k : ℕ} (hk : 1 ≤ k) :
    powPos AddIdempSemiring.M2.zero k = AddIdempSemiring.M2.zero := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk) with ⟨d, rfl⟩
  induction d with
  | zero => rfl
  | succ d ih => rw [powPos_succ _ (Nat.succ_pos d), ih (Nat.succ_pos d)]; rfl

/-- For any subvariety `V ≤ varM`, `AddIdempSemiring.M2 ∉ V` holds if and only if `V` satisfies
`greatestPowEq k` (`x^k + z ≈ x^k`) for some `k ≥ 1`. -/
theorem not_mem_M2_iff_exists_greatestPowEq {V : AiVariety} (hVM : V ≤ varM) :
    AddIdempSemiring.bundled AddIdempSemiring.M2 ∉ V ↔
      ∃ k ≥ 1, V ≤ aiVarietyModels {greatestPowEq k} := by
  have hVA : V ≤ varA := hVM.trans varM_le_varA
  refine ⟨fun hnotM2 ↦ ?_, fun ⟨k, hk1, hVk⟩ hM2 ↦ ?_⟩
  · obtain ⟨n, u, q, huV, hnotM⟩ := exists_failed_absorb_of_not_mem hVA hnotM2
    rw [AddIdempSemiring.satisfiesEquation_M2_iff, AddIdempSemiring.varFinset_addTerm,
      CommWord.varFinset_toTerm] at hnotM
    have hnsub : ¬ q.content ⊆ u.varFinset := fun hsub ↦
      hnotM (Finset.union_eq_left.mpr hsub).symm
    rw [Finset.not_subset] at hnsub; obtain ⟨t₀, ht₀q, ht₀u⟩ := hnsub
    let k : ℕ := (commWordSupport u).sup' (commWordSupport_nonempty u) CommWord.length
    have hk1 : 1 ≤ k := by
      obtain ⟨w₀, hw₀⟩ := commWordSupport_nonempty u
      exact w₀.one_le_length.trans (Finset.le_sup' CommWord.length hw₀)
    refine ⟨k, hk1, fun B hBV ↦ ?_⟩
    rw [coe_aiVarietyModels, mem_modelsFinEquations_iff]; rintro _ rfl
    have hBu := huV B hBV
    rcases unpack_mem_varA_local (hVA hBV) with ⟨inst1, hstr, hc, hmA⟩
    rcases B with ⟨β, str⟩; dsimp only at inst1 hstr hc hmA hBu ⊢; subst hstr; let _ := inst1
    have hA_eq : SatisfiesEquation β eqA.2.1 eqA.2.2 :=
      (satisfiesEquation_eqA_iff (S := β)).mpr hmA.mul_absorb
    rw [satisfiesEquation_greatestPowEq_iff]; intro x z
    let v : Fin n → β := fun i ↦ if i = t₀ then z else x
    have hu_le : AddIdempSemiring.natLE (u.realize v) (powPos x k) := by
      rw [realize_eq_finsetSum_commWordSupport, AddIdempSemiring.finsetSum_natLE_iff]
      intro w hw
      have hw_eval : w.eval v = powPos x w.length :=
        eval_const_on_content w v x fun a ha ↦ by
          have hat₀ : a ≠ t₀ := fun hEq ↦ ht₀u
            ((varFinset_eq_biUnion_content u).symm ▸ Finset.mem_biUnion.mpr ⟨w, hw, hEq ▸ ha⟩)
          simp [v, hat₀]
      rw [hw_eval]
      exact powPos_natLE_of_le_local hmA.mul_absorb x w.one_le_length
        (Finset.le_sup' CommWord.length hw)
    have hfac : (CommWord.of t₀).IsFactorOf q := by
      rw [CommWord.isFactorOf_iff_forall_count_le]; intro a; by_cases ha : a = t₀
      · subst ha; simpa using Nat.succ_le_of_lt (CommWord.mem_content_iff_count_pos.mp ht₀q)
      · simp [Ne.symm ha]
    have hz_le_q : AddIdempSemiring.natLE z (q.eval v) := by
      have hs := satisfiesEquation_factor_absorb hA_eq hfac v
      rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, CommWord.realize_toTerm,
        CommWord.eval_of, eq_comm, add_comm] at hs
      simpa [v] using AddIdempSemiring.natLE_iff.mpr hs
    have hq_le_u : AddIdempSemiring.natLE (q.eval v) (u.realize v) := by
      have hs := (hBu v).symm
      rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, add_comm] at hs
      exact AddIdempSemiring.natLE_iff.mpr hs
    rw [add_comm, ← AddIdempSemiring.natLE_iff]
    exact AddIdempSemiring.natLE_trans hz_le_q (AddIdempSemiring.natLE_trans hq_le_u hu_le)
  · have hsat : SatisfiesEquation AddIdempSemiring.M2
        (greatestPowEq k).2.1 (greatestPowEq k).2.2 :=
      (mem_modelsFinEquations_iff.mp (hVk hM2)) (greatestPowEq k) rfl
    have h01 := (satisfiesEquation_greatestPowEq_iff k).mp hsat .zero .one
    rw [powPos_M2_zero hk1] at h01
    exact (by decide : AddIdempSemiring.M2.zero + AddIdempSemiring.M2.one ≠
      AddIdempSemiring.M2.zero) h01

/-- The varieties generated by `AddIdempSemiring.M2` and `AddIdempSemiring.T2` are distinct. -/
theorem aiVarietyOf_M2_ne_aiVarietyOf_T2 :
    aiVarietyOf AddIdempSemiring.M2 ≠ aiVarietyOf AddIdempSemiring.T2 := fun hEq ↦
  have hnotT2 : AddIdempSemiring.bundled AddIdempSemiring.T2 ∉ aiVarietyOf AddIdempSemiring.M2 :=
    ((not_mem_T2_tfae aiVarietyOf_M2_le_varM).out 3 1).mp
      (le_rfl : aiVarietyOf AddIdempSemiring.M2 ≤ aiVarietyOf AddIdempSemiring.M2)
  hnotT2 (hEq.symm ▸ bundled_mem_aiVarietyOf AddIdempSemiring.T2)

private lemma aiVarietyOf_ne_bot_of_nontrivial (S : Type) [AddIdempSemiring S] [Nontrivial S] :
    aiVarietyOf S ≠ ⊥ := fun hbot ↦ by
  have hmem : AddIdempSemiring.bundled S ∈ trivialAiVariety := by
    rw [trivialAiVariety_def, ← hbot]; exact bundled_mem_aiVarietyOf S
  exact not_subsingleton S (mem_trivialAiVariety_iff.mp hmem)

private lemma powPos_eq_self_of_idem {S : Type*} [Mul S] (hidem : ∀ x : S, x * x = x)
    (x : S) {k : ℕ} (hk : 1 ≤ k) : powPos x k = x := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk) with ⟨d, rfl⟩
  induction d with
  | zero => rfl
  | succ d ih => rw [powPos_succ x (Nat.succ_pos d), ih (Nat.succ_pos d), hidem x]

private lemma isAtom_aiVarietyOf_M2 : IsAtom (aiVarietyOf AddIdempSemiring.M2) := by
  refine ⟨aiVarietyOf_ne_bot_of_nontrivial AddIdempSemiring.M2, fun U hlt ↦ ?_⟩
  have hUM : U ≤ varM := hlt.le.trans aiVarietyOf_M2_le_varM
  have hnotM2 : AddIdempSemiring.bundled AddIdempSemiring.M2 ∉ U := fun hmem ↦
    not_le_of_gt hlt (aiVarietyOf_le_iff_bundled_mem.mpr hmem)
  obtain ⟨k, hk1, hUk⟩ := (not_mem_M2_iff_exists_greatestPowEq hUM).mp hnotM2
  have hU1 : U ≤ aiVarietyModels {powerStabEq 1} :=
    hlt.le.trans (((not_mem_T2_tfae aiVarietyOf_M2_le_varM).out 3 2).mp le_rfl)
  rw [← le_bot_iff, ← trivialAiVariety_def, AiVariety.le_iff]
  intro B hBU
  rw [← AiVariety.mem_iff, mem_trivialAiVariety_iff]
  have hp1 : SatisfiesEquation B (powerStabEq 1).2.1 (powerStabEq 1).2.2 :=
    (mem_modelsFinEquations_iff.mp (hU1 hBU)) (powerStabEq 1) rfl
  have hgk : SatisfiesEquation B (greatestPowEq k).2.1 (greatestPowEq k).2.2 :=
    (mem_modelsFinEquations_iff.mp (hUk hBU)) (greatestPowEq k) rfl
  rcases unpack_mem_varA_local ((hUM.trans varM_le_varA) hBU) with ⟨inst1, hstr, _, _⟩
  rcases B with ⟨β, str⟩; dsimp only at inst1 hstr hp1 hgk ⊢; subst hstr; let _ := inst1
  have hidem : ∀ x : β, x * x = x :=
    fun x ↦ ((satisfiesEquation_powerStabEq_iff 1).mp hp1 x).symm
  have hconst : ∀ x z : β, x + z = x := fun x z ↦ by
    have h := (satisfiesEquation_greatestPowEq_iff k).mp hgk x z
    rwa [powPos_eq_self_of_idem hidem x hk1] at h
  exact ⟨fun x y ↦ (hconst x y).symm.trans ((add_comm x y).trans (hconst y x))⟩

private lemma isAtom_aiVarietyOf_T2 : IsAtom (aiVarietyOf AddIdempSemiring.T2) := by
  refine ⟨aiVarietyOf_ne_bot_of_nontrivial AddIdempSemiring.T2, fun U hlt ↦ ?_⟩
  have hUM : U ≤ varM := hlt.le.trans aiVarietyOf_T2_le_varM
  have hnotT2 : AddIdempSemiring.bundled AddIdempSemiring.T2 ∉ U := fun hmem ↦
    not_le_of_gt hlt (aiVarietyOf_le_iff_bundled_mem.mpr hmem)
  have hU1 : U ≤ aiVarietyModels {powerStabEq 1} :=
    ((not_mem_T2_tfae hUM).out 1 2).mp hnotT2
  rw [← le_bot_iff, ← trivialAiVariety_def, AiVariety.le_iff]
  intro B hBU
  rw [← AiVariety.mem_iff, mem_trivialAiVariety_iff]
  have hp1 : SatisfiesEquation B (powerStabEq 1).2.1 (powerStabEq 1).2.2 :=
    (mem_modelsFinEquations_iff.mp (hU1 hBU)) (powerStabEq 1) rfl
  let eqConstMul : addIdempSemiring.FinEquation :=
    ⟨4, AddIdempSemiring.mulTerm (.var 0) (.var 1), AddIdempSemiring.mulTerm (.var 2) (.var 3)⟩
  have hT2_cm : SatisfiesEquation AddIdempSemiring.T2 eqConstMul.2.1 eqConstMul.2.2 := fun _ ↦ rfl
  have hB_cm : SatisfiesEquation B eqConstMul.2.1 eqConstMul.2.2 :=
    (mem_aiVarietyOf_iff.mp (hlt.le hBU)) eqConstMul hT2_cm
  rcases unpack_mem_varA_local ((hUM.trans varM_le_varA) hBU) with ⟨inst1, hstr, _, _⟩
  rcases B with ⟨β, str⟩; dsimp only at inst1 hstr hp1 hB_cm ⊢; subst hstr; let _ := inst1
  have hidem : ∀ x : β, x = x * x :=
    fun x ↦ (satisfiesEquation_powerStabEq_iff 1).mp hp1 x
  refine ⟨fun x y ↦ ?_⟩
  have hxy : x * x = y * y := by simpa [eqConstMul] using hB_cm (![x, x, y, y] : Fin 4 → β)
  exact (hidem x).trans (hxy.trans (hidem y).symm)

/-- The atoms of `SubvarietyLattice varM` are precisely `aiVarietyOf AddIdempSemiring.M2` and
`aiVarietyOf AddIdempSemiring.T2`. -/
theorem isAtom_subvarietyLattice_varM_iff (V : SubvarietyLattice varM) :
    IsAtom V ↔ V.1 = aiVarietyOf AddIdempSemiring.M2 ∨ V.1 = aiVarietyOf AddIdempSemiring.T2 := by
  refine ⟨fun hV ↦ ?_, fun hOr ↦ ?_⟩
  · have ha : IsAtom V.1 := IsAtom.of_isAtom_coe_Iic hV
    by_cases hT2 : AddIdempSemiring.bundled AddIdempSemiring.T2 ∈ V.1
    · right
      exact ((ha.le_iff_eq (aiVarietyOf_ne_bot_of_nontrivial AddIdempSemiring.T2)).mp
        (aiVarietyOf_le_iff_bundled_mem.mpr hT2)).symm
    · left
      have hle : V.1 ≤ aiVarietyOf AddIdempSemiring.M2 :=
        ((not_mem_T2_tfae V.2).out 1 3).mp hT2
      exact (isAtom_aiVarietyOf_M2.le_iff_eq ha.ne_bot).mp hle
  · rcases hOr with hM | hT
    · have hEq : V = ⟨aiVarietyOf AddIdempSemiring.M2, aiVarietyOf_M2_le_varM⟩ := Subtype.ext hM
      rw [hEq]; exact isAtom_aiVarietyOf_M2.Iic aiVarietyOf_M2_le_varM
    · have hEq : V = ⟨aiVarietyOf AddIdempSemiring.T2, aiVarietyOf_T2_le_varM⟩ := Subtype.ext hT
      rw [hEq]; exact isAtom_aiVarietyOf_T2.Iic aiVarietyOf_T2_le_varM

end AtomsOfVarM

/-! ### The Join of the Atoms, Its Finite Basis and Lattice, and Restriction Fibers -/

section JoinOfAtomsAndFibers

/-- Join variety `varAtomsJoin := aiVarietyOf M2 ⊔ aiVarietyOf T2` generated jointly by `M2` and
`T2`. -/
def varAtomsJoin : AiVariety :=
  aiVarietyOf AddIdempSemiring.M2 ⊔ aiVarietyOf AddIdempSemiring.T2

/-- Definitional equality for `varAtomsJoin`. -/
theorem varAtomsJoin_def :
    varAtomsJoin = aiVarietyOf AddIdempSemiring.M2 ⊔ aiVarietyOf AddIdempSemiring.T2 := rfl

/-- Underlying class of `varAtomsJoin` is `classHSP` of `{M2, T2}`. -/
theorem coe_varAtomsJoin_eq_classHSP :
    (varAtomsJoin : AiClass) =
      classHSP {AddIdempSemiring.bundled AddIdempSemiring.M2,
        AddIdempSemiring.bundled AddIdempSemiring.T2} := by
  let K : AiClass :=
    classHSP {AddIdempSemiring.bundled AddIdempSemiring.M2,
      AddIdempSemiring.bundled AddIdempSemiring.T2}
  let W₀ : AiVariety := mkAiVariety K (isEquationalVariety_classHSP _)
  have hEq : varAtomsJoin = W₀ := by
    refine le_antisymm ?_ ?_
    · rw [varAtomsJoin_def]
      exact sup_le
        (aiVarietyOf_le_iff_bundled_mem.mpr
          (subset_classHSP _ (Set.mem_insert _ _)))
        (aiVarietyOf_le_iff_bundled_mem.mpr
          (subset_classHSP _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    · rw [AiVariety.le_iff, coe_mkAiVariety]
      have hcl := isEquationalVariety_iff_closed.mp varAtomsJoin.isEquationalVariety
      refine (classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2).mpr ?_
      rintro B (rfl | rfl)
      · exact (AiVariety.le_iff.mp (varAtomsJoin_def ▸ le_sup_left))
          (bundled_mem_aiVarietyOf AddIdempSemiring.M2)
      · exact (AiVariety.le_iff.mp (varAtomsJoin_def ▸ le_sup_right))
          (bundled_mem_aiVarietyOf AddIdempSemiring.T2)
  exact congrArg (fun V : AiVariety ↦ (V : AiClass)) hEq

/-- `varAtomsJoin` is a subvariety of `varM`. -/
theorem varAtomsJoin_le_varM : varAtomsJoin ≤ varM := by
  rw [varAtomsJoin_def]
  exact sup_le aiVarietyOf_M2_le_varM aiVarietyOf_T2_le_varM

private lemma mem_varAtomsJoin_iff {B : Bundled.{0} addIdempSemiring.Structure} :
    B ∈ varAtomsJoin ↔
      ∀ e : addIdempSemiring.FinEquation,
        SatisfiesEquation AddIdempSemiring.M2 e.2.1 e.2.2 →
        SatisfiesEquation AddIdempSemiring.T2 e.2.1 e.2.2 →
        SatisfiesEquation B e.2.1 e.2.2 := by
  rw [AiVariety.mem_iff, coe_varAtomsJoin_eq_classHSP,
    ← modelsFinEquations_finEquationalTheory_eq_classHSP, mem_modelsFinEquations_iff]
  refine ⟨fun h e hM hT ↦ h e fun A hA ↦ ?_, fun h e he ↦ h e ?_ ?_⟩
  · rcases hA with rfl | rfl
    · exact hM
    · exact hT
  · exact he _ (Set.mem_insert _ _)
  · exact he _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- Two-variable identity `x₀ * x₁ ≈ x₀^2 + x₁^2` in the finite basis of `varAtomsJoin`. -/
def eqJoin2 : addIdempSemiring.FinEquation :=
  ⟨2, AddIdempSemiring.mulTerm (.var 0) (.var 1),
    AddIdempSemiring.addTerm (powPosTerm (.var 0) 2) (powPosTerm (.var 1) 2)⟩

/-- Definitional equality for `eqJoin2`. -/
theorem eqJoin2_def :
    eqJoin2 = ⟨2, AddIdempSemiring.mulTerm (.var 0) (.var 1),
      AddIdempSemiring.addTerm (powPosTerm (.var 0) 2) (powPosTerm (.var 1) 2)⟩ := rfl

/-- Semantic characterization of `eqJoin2`. -/
theorem satisfiesEquation_eqJoin2_iff {S : Type*} [AddIdempSemiring S] :
    SatisfiesEquation S eqJoin2.2.1 eqJoin2.2.2 ↔
      ∀ x y : S, x * y = x * x + y * y := by
  refine ⟨fun h x y ↦ ?_, fun h ↦ ?_⟩
  · simpa [eqJoin2_def] using h (![x, y] : Fin 2 → S)
  · rw [satisfiesEquation_iff]; change ∀ v : Fin 2 → S, _
    intro v; simpa [eqJoin2_def] using h (v 0) (v 1)

/-- Two-variable identity `x₀^2 + x₁ ≈ x₀^2 + x₁^2` in the finite basis of `varAtomsJoin`. -/
def eqJoin3 : addIdempSemiring.FinEquation :=
  ⟨2, AddIdempSemiring.addTerm (powPosTerm (.var 0) 2) (.var 1),
    AddIdempSemiring.addTerm (powPosTerm (.var 0) 2) (powPosTerm (.var 1) 2)⟩

/-- Definitional equality for `eqJoin3`. -/
theorem eqJoin3_def :
    eqJoin3 = ⟨2, AddIdempSemiring.addTerm (powPosTerm (.var 0) 2) (.var 1),
      AddIdempSemiring.addTerm (powPosTerm (.var 0) 2) (powPosTerm (.var 1) 2)⟩ := rfl

/-- Semantic characterization of `eqJoin3`. -/
theorem satisfiesEquation_eqJoin3_iff {S : Type*} [AddIdempSemiring S] :
    SatisfiesEquation S eqJoin3.2.1 eqJoin3.2.2 ↔
      ∀ x y : S, x * x + y = x * x + y * y := by
  refine ⟨fun h x y ↦ ?_, fun h ↦ ?_⟩
  · simpa [eqJoin3_def] using h (![x, y] : Fin 2 → S)
  · rw [satisfiesEquation_iff]; change ∀ v : Fin 2 → S, _
    intro v; simpa [eqJoin3_def] using h (v 0) (v 1)

/-- Finite equational basis `sigmaAtomsJoin` cutting out `varAtomsJoin`. -/
def sigmaAtomsJoin : Finset addIdempSemiring.FinEquation :=
  insert eqA (insert (powerStabEq 2) (insert eqJoin2 (insert eqJoin3 commAiAxioms)))

/-- Definitional equality for `sigmaAtomsJoin`. -/
theorem sigmaAtomsJoin_def :
    sigmaAtomsJoin =
      insert eqA (insert (powerStabEq 2) (insert eqJoin2 (insert eqJoin3 commAiAxioms))) := rfl

private lemma finsetSum_mul_finsetSum_eq_union_sq {α S : Type*} [DecidableEq α]
    [AddIdempSemiring S] {s₁ s₂ : Finset α} (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty)
    {f₁ f₂ : α → S} (v : α → S)
    (hJ2 : ∀ x y : S, x * y = x * x + y * y)
    (hf₁ : ∀ a ∈ s₁, f₁ a * f₁ a = v a * v a)
    (hf₂ : ∀ b ∈ s₂, f₂ b * f₂ b = v b * v b) :
    AddIdempSemiring.finsetSum s₁ h₁ f₁ * AddIdempSemiring.finsetSum s₂ h₂ f₂ =
      AddIdempSemiring.finsetSum (s₁ ∪ s₂) (h₁.mono Finset.subset_union_left)
        (fun c ↦ v c * v c) := by
  rw [AddIdempSemiring.finsetSum_mul]
  refine AddIdempSemiring.natLE_antisymm
    ((AddIdempSemiring.finsetSum_natLE_iff _ _).mpr fun a ha ↦ ?_)
    ((AddIdempSemiring.finsetSum_natLE_iff _ _).mpr fun c hc ↦ ?_)
  · rw [AddIdempSemiring.mul_finsetSum, AddIdempSemiring.finsetSum_natLE_iff]
    intro b hb
    rw [hJ2 (f₁ a) (f₂ b), hf₁ a ha, hf₂ b hb]
    exact AddIdempSemiring.add_natLE_iff.mpr
      ⟨AddIdempSemiring.natLE_finsetSum (h₁.mono Finset.subset_union_left) (fun c ↦ v c * v c)
          (Finset.mem_union_left s₂ ha),
       AddIdempSemiring.natLE_finsetSum (h₁.mono Finset.subset_union_left) (fun c ↦ v c * v c)
          (Finset.mem_union_right s₁ hb)⟩
  · rcases Finset.mem_union.mp hc with hc₁ | hc₂
    · have ⟨b₀, hb₀⟩ := h₂
      have hle1 : AddIdempSemiring.natLE (v c * v c) (f₁ c * f₂ b₀) := by
        rw [hJ2 (f₁ c) (f₂ b₀), hf₁ c hc₁, hf₂ b₀ hb₀]
        exact AddIdempSemiring.natLE_add_left _ _
      have hle2 : AddIdempSemiring.natLE (f₁ c * f₂ b₀)
          (f₁ c * AddIdempSemiring.finsetSum s₂ h₂ f₂) := by
        rw [AddIdempSemiring.mul_finsetSum]
        exact AddIdempSemiring.natLE_finsetSum h₂ (fun b ↦ f₁ c * f₂ b) hb₀
      exact AddIdempSemiring.natLE_trans hle1 (AddIdempSemiring.natLE_trans hle2
        (AddIdempSemiring.natLE_finsetSum h₁ (fun a ↦ f₁ a * AddIdempSemiring.finsetSum s₂ h₂ f₂)
          hc₁))
    · have ⟨a₀, ha₀⟩ := h₁
      have hle1 : AddIdempSemiring.natLE (v c * v c) (f₁ a₀ * f₂ c) := by
        rw [hJ2 (f₁ a₀) (f₂ c), hf₁ a₀ ha₀, hf₂ c hc₂]
        exact AddIdempSemiring.natLE_add_right _ _
      have hle2 : AddIdempSemiring.natLE (f₁ a₀ * f₂ c)
          (f₁ a₀ * AddIdempSemiring.finsetSum s₂ h₂ f₂) := by
        rw [AddIdempSemiring.mul_finsetSum]
        exact AddIdempSemiring.natLE_finsetSum h₂ (fun b ↦ f₁ a₀ * f₂ b) hc₂
      exact AddIdempSemiring.natLE_trans hle1 (AddIdempSemiring.natLE_trans hle2
        (AddIdempSemiring.natLE_finsetSum h₁ (fun a ↦ f₁ a * AddIdempSemiring.finsetSum s₂ h₂ f₂)
          ha₀))

private lemma finsetSum_sq_add_finsetSum_var {α S : Type*} [DecidableEq α] [AddIdempSemiring S]
    {s₁ s₂ : Finset α} (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty) (v : α → S)
    (hJ3 : ∀ x y : S, x * x + y = x * x + y * y) :
    AddIdempSemiring.finsetSum s₁ h₁ (fun a ↦ v a * v a) +
        AddIdempSemiring.finsetSum s₂ h₂ v =
      AddIdempSemiring.finsetSum (s₁ ∪ s₂) (h₁.mono Finset.subset_union_left)
        (fun c ↦ v c * v c) := by
  have ⟨a₀, ha₀⟩ := h₁
  refine AddIdempSemiring.natLE_antisymm ?_
    ((AddIdempSemiring.finsetSum_natLE_iff _ _).mpr fun c hc ↦ ?_)
  · refine AddIdempSemiring.add_natLE_iff.mpr
      ⟨(AddIdempSemiring.finsetSum_natLE_iff _ _).mpr fun a ha ↦
          AddIdempSemiring.natLE_finsetSum (h₁.mono Finset.subset_union_left)
            (fun c ↦ v c * v c) (Finset.mem_union_left s₂ ha),
        (AddIdempSemiring.finsetSum_natLE_iff _ _).mpr fun b hb ↦ ?_⟩
    have h1 : AddIdempSemiring.natLE (v b) (v a₀ * v a₀ + v b) :=
      AddIdempSemiring.natLE_add_right _ _
    rw [hJ3 (v a₀) (v b)] at h1
    exact AddIdempSemiring.natLE_trans h1 (AddIdempSemiring.add_natLE_iff.mpr
      ⟨AddIdempSemiring.natLE_finsetSum (h₁.mono Finset.subset_union_left)
          (fun c ↦ v c * v c) (Finset.mem_union_left s₂ ha₀),
       AddIdempSemiring.natLE_finsetSum (h₁.mono Finset.subset_union_left)
          (fun c ↦ v c * v c) (Finset.mem_union_right s₁ hb)⟩)
  · rcases Finset.mem_union.mp hc with hc₁ | hc₂
    · exact AddIdempSemiring.natLE_trans
        (AddIdempSemiring.natLE_finsetSum h₁ (fun a ↦ v a * v a) hc₁)
        (AddIdempSemiring.natLE_add_left _ _)
    · have h1 : AddIdempSemiring.natLE (v c * v c) (v a₀ * v a₀ + v c * v c) :=
        AddIdempSemiring.natLE_add_right _ _
      rw [← hJ3 (v a₀) (v c)] at h1
      exact AddIdempSemiring.natLE_trans h1 (AddIdempSemiring.add_natLE_add
        (AddIdempSemiring.natLE_finsetSum h₁ (fun a ↦ v a * v a) ha₀)
        (AddIdempSemiring.natLE_finsetSum h₂ v hc₂))

private lemma realize_sigmaAtomsJoin_normalForm {α S : Type*} [DecidableEq α]
    [AddIdempSemiring S] [addIdempSemiring.Structure S]
    [AddIdempSemiring.CompatibleAddIdempSemiring S]
    (hJ1 : ∀ x : S, x * x = x * x * x)
    (hJ2 : ∀ x y : S, x * y = x * x + y * y)
    (hJ3 : ∀ x y : S, x * x + y = x * x + y * y)
    (t : addIdempSemiring.Term α) (v : α → S) :
    (¬ t.IsProper →
      t.realize v =
        AddIdempSemiring.finsetSum t.varFinset (AddIdempSemiring.varFinset_nonempty t) v) ∧
    (t.IsProper →
      t.realize v =
        AddIdempSemiring.finsetSum t.varFinset (AddIdempSemiring.varFinset_nonempty t)
          (fun a ↦ v a * v a)) := by
  have hsq4 : ∀ x : S, (x * x) * (x * x) = x * x := fun x ↦ by
    rw [← mul_assoc, ← hJ1 x, ← hJ1 x]
  induction t using AddIdempSemiring.term_ind with
  | var a =>
    exact ⟨fun _ ↦ by simp, fun hp ↦ ((Term.isProper_var a).mp hp).elim⟩
  | add t₁ t₂ ih₁ ih₂ =>
    refine ⟨fun hnp ↦ ?_, fun hp ↦ ?_⟩
    · have hnp₁ : ¬ t₁.IsProper := fun h ↦ hnp ((Term.isProper_addTerm t₁ t₂).mpr (Or.inl h))
      have hnp₂ : ¬ t₂.IsProper := fun h ↦ hnp ((Term.isProper_addTerm t₁ t₂).mpr (Or.inr h))
      rw [AddIdempSemiring.realize_addTerm, ih₁.1 hnp₁, ih₂.1 hnp₂,
        ← AddIdempSemiring.finsetSum_union]
      exact AddIdempSemiring.finsetSum_congr _ _
        (AddIdempSemiring.varFinset_addTerm t₁ t₂).symm fun _ _ ↦ rfl
    · rw [AddIdempSemiring.realize_addTerm]
      by_cases hp₁ : t₁.IsProper <;> by_cases hp₂ : t₂.IsProper
      · rw [ih₁.2 hp₁, ih₂.2 hp₂, ← AddIdempSemiring.finsetSum_union]
        exact AddIdempSemiring.finsetSum_congr _ _
          (AddIdempSemiring.varFinset_addTerm t₁ t₂).symm fun _ _ ↦ rfl
      · rw [ih₁.2 hp₁, ih₂.1 hp₂, finsetSum_sq_add_finsetSum_var _ _ v hJ3]
        exact AddIdempSemiring.finsetSum_congr _ _
          (AddIdempSemiring.varFinset_addTerm t₁ t₂).symm fun _ _ ↦ rfl
      · rw [ih₁.1 hp₁, ih₂.2 hp₂, add_comm, finsetSum_sq_add_finsetSum_var _ _ v hJ3]
        exact AddIdempSemiring.finsetSum_congr _ _
          ((Finset.union_comm _ _).trans (AddIdempSemiring.varFinset_addTerm t₁ t₂).symm)
          fun _ _ ↦ rfl
      · exact (hp.elim hp₁ hp₂).elim
  | mul t₁ t₂ ih₁ ih₂ =>
    refine ⟨fun hnp ↦ (hnp ((Term.isProper_mulTerm t₁ t₂).mpr trivial)).elim, fun _ ↦ ?_⟩
    rw [AddIdempSemiring.realize_mulTerm]
    obtain ⟨f₁, heq₁, hsq₁⟩ :
        ∃ f₁ : α → S,
          t₁.realize v =
            AddIdempSemiring.finsetSum t₁.varFinset (AddIdempSemiring.varFinset_nonempty t₁) f₁ ∧
          ∀ a ∈ t₁.varFinset, f₁ a * f₁ a = v a * v a := by
      by_cases hp₁ : t₁.IsProper
      · exact ⟨fun a ↦ v a * v a, ih₁.2 hp₁, fun a _ ↦ hsq4 (v a)⟩
      · exact ⟨v, ih₁.1 hp₁, fun _ _ ↦ rfl⟩
    obtain ⟨f₂, heq₂, hsq₂⟩ :
        ∃ f₂ : α → S,
          t₂.realize v =
            AddIdempSemiring.finsetSum t₂.varFinset (AddIdempSemiring.varFinset_nonempty t₂) f₂ ∧
          ∀ b ∈ t₂.varFinset, f₂ b * f₂ b = v b * v b := by
      by_cases hp₂ : t₂.IsProper
      · exact ⟨fun b ↦ v b * v b, ih₂.2 hp₂, fun b _ ↦ hsq4 (v b)⟩
      · exact ⟨v, ih₂.1 hp₂, fun _ _ ↦ rfl⟩
    rw [heq₁, heq₂, finsetSum_mul_finsetSum_eq_union_sq _ _ v hJ2 hsq₁ hsq₂]
    exact AddIdempSemiring.finsetSum_congr _ _
      (AddIdempSemiring.varFinset_mulTerm t₁ t₂).symm fun _ _ ↦ rfl

/-- Relative to the commutative ai-semiring axioms, `varAtomsJoin` is defined by `eqA`,
`powerStabEq 2`, `eqJoin2`, and `eqJoin3`. -/
theorem varAtomsJoin_eq_aiVarietyModels :
    varAtomsJoin = aiVarietyModels (sigmaAtomsJoin : Set addIdempSemiring.FinEquation) := by
  refine le_antisymm ?_ ?_
  · rw [varAtomsJoin_def]
    refine sup_le (aiVarietyOf_le_iff_bundled_mem.mpr ?_) (aiVarietyOf_le_iff_bundled_mem.mpr ?_)
    · rw [AiVariety.mem_iff, coe_aiVarietyModels, mem_modelsFinEquations_iff]
      intro e he
      rw [sigmaAtomsJoin_def] at he
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp he) with rfl | he
      · change SatisfiesEquation AddIdempSemiring.M2 eqA.2.1 eqA.2.2
        rw [satisfiesEquation_eqA_iff]; decide
      · rcases Finset.mem_insert.mp he with rfl | he
        · change SatisfiesEquation AddIdempSemiring.M2 (powerStabEq 2).2.1 (powerStabEq 2).2.2
          rw [satisfiesEquation_powerStabEq_iff]; decide
        · rcases Finset.mem_insert.mp he with rfl | he
          · change SatisfiesEquation AddIdempSemiring.M2 eqJoin2.2.1 eqJoin2.2.2
            rw [satisfiesEquation_eqJoin2_iff]; decide
          · rcases Finset.mem_insert.mp he with rfl | he
            · change SatisfiesEquation AddIdempSemiring.M2 eqJoin3.2.1 eqJoin3.2.2
              rw [satisfiesEquation_eqJoin3_iff]; decide
            · change SatisfiesEquation AddIdempSemiring.M2 e.2.1 e.2.2
              exact satisfies_commAiAxioms e he
    · rw [AiVariety.mem_iff, coe_aiVarietyModels, mem_modelsFinEquations_iff]
      intro e he
      rw [sigmaAtomsJoin_def] at he
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp he) with rfl | he
      · change SatisfiesEquation AddIdempSemiring.T2 eqA.2.1 eqA.2.2
        rw [satisfiesEquation_eqA_iff]; decide
      · rcases Finset.mem_insert.mp he with rfl | he
        · change SatisfiesEquation AddIdempSemiring.T2 (powerStabEq 2).2.1 (powerStabEq 2).2.2
          rw [satisfiesEquation_powerStabEq_iff]; decide
        · rcases Finset.mem_insert.mp he with rfl | he
          · change SatisfiesEquation AddIdempSemiring.T2 eqJoin2.2.1 eqJoin2.2.2
            rw [satisfiesEquation_eqJoin2_iff]; decide
          · rcases Finset.mem_insert.mp he with rfl | he
            · change SatisfiesEquation AddIdempSemiring.T2 eqJoin3.2.1 eqJoin3.2.2
              rw [satisfiesEquation_eqJoin3_iff]; decide
            · change SatisfiesEquation AddIdempSemiring.T2 e.2.1 e.2.2
              exact satisfies_commAiAxioms e he
  · rw [AiVariety.le_iff]
    intro B hB
    rw [coe_aiVarietyModels, mem_modelsFinEquations_iff] at hB
    have hcomm : B ∈ modelsFinEquations.{0, 0, 0}
        (commAiAxioms : Set addIdempSemiring.FinEquation) :=
      mem_modelsFinEquations_iff.mpr fun e he ↦ hB e (Finset.mem_coe.mpr (by
        rw [sigmaAtomsJoin_def]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_coe.mp he))))))
    have hp2 := hB (powerStabEq 2) (by simp [sigmaAtomsJoin_def])
    have hj2 := hB eqJoin2 (by simp [sigmaAtomsJoin_def])
    have hj3 := hB eqJoin3 (by simp [sigmaAtomsJoin_def])
    rcases models_commAiAxioms_iff.mp hcomm with ⟨inst1, inst2, hstr, hsemi⟩
    rw [← AiVariety.mem_iff, mem_varAtomsJoin_iff]
    rintro ⟨n, t₁, t₂⟩ hM hT
    have hvars : t₁.varFinset = t₂.varFinset :=
      (AddIdempSemiring.satisfiesEquation_M2_iff t₁ t₂).mp hM
    have hprop := (AddIdempSemiring.satisfiesEquation_T2_iff t₁ t₂).mp hT
    rcases B with ⟨β, str⟩
    dsimp only at inst1 inst2 hstr hsemi hp2 hj2 hj3 ⊢
    subst hstr
    let _ := inst1
    have hJ1 : ∀ x : β, x * x = x * x * x := fun x ↦ by
      have h := (satisfiesEquation_powerStabEq_iff 2).mp hp2 x
      rwa [powPos_succ x (by decide : 1 ≤ 2), powPos_two] at h
    have hJ2 : ∀ x y : β, x * y = x * x + y * y :=
      (satisfiesEquation_eqJoin2_iff (S := β)).mp hj2
    have hJ3 : ∀ x y : β, x * x + y = x * x + y * y :=
      (satisfiesEquation_eqJoin3_iff (S := β)).mp hj3
    intro v
    rcases hprop with ⟨hp₁, hp₂⟩ | ⟨hnp₁, hnp₂, _⟩
    · rw [(realize_sigmaAtomsJoin_normalForm hJ1 hJ2 hJ3 t₁ v).2 hp₁,
        (realize_sigmaAtomsJoin_normalForm hJ1 hJ2 hJ3 t₂ v).2 hp₂]
      exact AddIdempSemiring.finsetSum_congr _ _ hvars fun _ _ ↦ rfl
    · rw [(realize_sigmaAtomsJoin_normalForm hJ1 hJ2 hJ3 t₁ v).1 hnp₁,
        (realize_sigmaAtomsJoin_normalForm hJ1 hJ2 hJ3 t₂ v).1 hnp₂]
      exact AddIdempSemiring.finsetSum_congr _ _ hvars fun _ _ ↦ rfl

private lemma powPos_eq_sq_of_cube_stab {S : Type*} [Mul S] (hJ1 : ∀ x : S, x * x = x * x * x)
    (x : S) {k : ℕ} (hk : 2 ≤ k) : powPos x k = x * x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show 2 + (d + 1) = (2 + d) + 1 by omega, powPos_succ x (by omega),
      ih (Nat.le_add_right 2 d), ← hJ1 x]

private lemma realize_proper_of_const_mul_and_top {α S : Type*} [AddIdempSemiring S]
    [addIdempSemiring.Structure S] [AddIdempSemiring.CompatibleAddIdempSemiring S]
    (hconst : ∀ a b c d : S, a * b = c * d) (htop : ∀ a b : S, a * a + b = a * a)
    {t : addIdempSemiring.Term α} (ht : t.IsProper) (v : α → S) (z : S) :
    t.realize v = z * z := by
  induction t using AddIdempSemiring.term_ind with
  | var a => exact ((Term.isProper_var a).mp ht).elim
  | add t₁ t₂ ih₁ ih₂ =>
    rw [AddIdempSemiring.realize_addTerm]
    rcases (Term.isProper_addTerm t₁ t₂).mp ht with h1 | h2
    · rw [ih₁ h1, htop]
    · rw [ih₂ h2, add_comm, htop]
  | mul _ _ _ _ =>
    rw [AddIdempSemiring.realize_mulTerm]
    exact hconst _ _ z z

private lemma realize_not_proper_eq_finsetSum_var {α S : Type*} [DecidableEq α]
    [AddIdempSemiring S] [addIdempSemiring.Structure S]
    [AddIdempSemiring.CompatibleAddIdempSemiring S]
    {t : addIdempSemiring.Term α} (ht : ¬ t.IsProper) (v : α → S) :
    t.realize v =
      AddIdempSemiring.finsetSum t.varFinset (AddIdempSemiring.varFinset_nonempty t) v := by
  induction t using AddIdempSemiring.term_ind with
  | var _ => simp
  | add t₁ t₂ ih₁ ih₂ =>
    rw [AddIdempSemiring.realize_addTerm,
      ih₁ (fun h ↦ ht ((Term.isProper_addTerm t₁ t₂).mpr (Or.inl h))),
      ih₂ (fun h ↦ ht ((Term.isProper_addTerm t₁ t₂).mpr (Or.inr h))),
      ← AddIdempSemiring.finsetSum_union]
    exact AddIdempSemiring.finsetSum_congr _ _
      (AddIdempSemiring.varFinset_addTerm t₁ t₂).symm fun _ _ ↦ rfl
  | mul t₁ t₂ _ _ => exact (ht ((Term.isProper_mulTerm t₁ t₂).mpr trivial)).elim

/-- The subvarieties of `varAtomsJoin` are precisely `trivialAiVariety`, `aiVarietyOf M2`,
`aiVarietyOf T2`, and `varAtomsJoin`. -/
theorem le_varAtomsJoin_iff (V : AiVariety) :
    V ≤ varAtomsJoin ↔
      V = trivialAiVariety ∨ V = aiVarietyOf AddIdempSemiring.M2 ∨
        V = aiVarietyOf AddIdempSemiring.T2 ∨ V = varAtomsJoin := by
  refine ⟨fun hVW ↦ ?_, ?_⟩
  · have hVM : V ≤ varM := hVW.trans varAtomsJoin_le_varM
    by_cases hT2 : AddIdempSemiring.bundled AddIdempSemiring.T2 ∈ V
    · by_cases hM2 : AddIdempSemiring.bundled AddIdempSemiring.M2 ∈ V
      · right; right; right
        refine le_antisymm hVW ?_
        rw [varAtomsJoin_def]
        exact sup_le (aiVarietyOf_le_iff_bundled_mem.mpr hM2)
          (aiVarietyOf_le_iff_bundled_mem.mpr hT2)
      · right; right; left
        refine le_antisymm ?_ (aiVarietyOf_le_iff_bundled_mem.mpr hT2)
        obtain ⟨k, hk1, hVk⟩ := (not_mem_M2_iff_exists_greatestPowEq hVM).mp hM2
        rw [AiVariety.le_iff]
        intro B hBV
        have hBW : B ∈ aiVarietyModels (sigmaAtomsJoin : Set addIdempSemiring.FinEquation) := by
          rw [← varAtomsJoin_eq_aiVarietyModels]; exact hVW hBV
        rw [AiVariety.mem_iff, coe_aiVarietyModels, mem_modelsFinEquations_iff] at hBW
        have hcomm : B ∈ modelsFinEquations.{0, 0, 0}
            (commAiAxioms : Set addIdempSemiring.FinEquation) :=
          mem_modelsFinEquations_iff.mpr fun e he ↦ hBW e (Finset.mem_coe.mpr (by
            rw [sigmaAtomsJoin_def]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_coe.mp he))))))
        have hp2 := hBW (powerStabEq 2) (by simp [sigmaAtomsJoin_def])
        have hj2 := hBW eqJoin2 (by simp [sigmaAtomsJoin_def])
        have hgk : SatisfiesEquation B (greatestPowEq k).2.1 (greatestPowEq k).2.2 :=
          (mem_modelsFinEquations_iff.mp (hVk hBV)) (greatestPowEq k) rfl
        rcases models_commAiAxioms_iff.mp hcomm with ⟨inst1, inst2, hstr, hsemi⟩
        rw [coe_aiVarietyOf, AddIdempSemiring.mem_variety_iff]
        rintro ⟨n, t₁, t₂⟩ hTeq
        rcases B with ⟨β, str⟩
        dsimp only at inst1 inst2 hstr hsemi hp2 hj2 hgk ⊢
        subst hstr
        let _ := inst1
        have hJ1 : ∀ x : β, x * x = x * x * x := fun x ↦ by
          have h := (satisfiesEquation_powerStabEq_iff 2).mp hp2 x
          rwa [powPos_succ x (by decide : 1 ≤ 2), powPos_two] at h
        have hJ2 : ∀ x y : β, x * y = x * x + y * y :=
          (satisfiesEquation_eqJoin2_iff (S := β)).mp hj2
        have hgk' : ∀ x z : β, powPos x k + z = powPos x k :=
          (satisfiesEquation_greatestPowEq_iff k).mp hgk
        have hsq_top : ∀ x z : β, x * x + z = x * x := fun x z ↦ by
          rcases eq_or_lt_of_le hk1 with rfl | hk2
          · simpa only [powPos_one] using hgk' (x * x) z
          · have h := hgk' x z
            rwa [powPos_eq_sq_of_cube_stab hJ1 x hk2] at h
        have hsq_eq : ∀ x y : β, x * x = y * y := fun x y ↦
          (hsq_top x (y * y)).symm.trans ((add_comm _ _).trans (hsq_top y (x * x)))
        have hconst : ∀ a b c d : β, a * b = c * d := fun a b c d ↦ by
          rw [hJ2 a b, hsq_eq b a, AddIdempSemiring.add_self, hJ2 c d, hsq_eq d c,
            AddIdempSemiring.add_self, hsq_eq a c]
        rcases (AddIdempSemiring.satisfiesEquation_T2_iff t₁ t₂).mp hTeq with
          ⟨hp₁, hp₂⟩ | ⟨hnp₁, hnp₂, hvars⟩
        · intro v
          obtain ⟨i₀, _⟩ := AddIdempSemiring.varFinset_nonempty t₁
          rw [realize_proper_of_const_mul_and_top hconst hsq_top hp₁ v (v i₀),
            realize_proper_of_const_mul_and_top hconst hsq_top hp₂ v (v i₀)]
        · intro v
          rw [realize_not_proper_eq_finsetSum_var hnp₁ v,
            realize_not_proper_eq_finsetSum_var hnp₂ v]
          exact AddIdempSemiring.finsetSum_congr _ _ hvars fun _ _ ↦ rfl
    · have hleM2 : V ≤ aiVarietyOf AddIdempSemiring.M2 :=
        ((not_mem_T2_tfae hVM).out 1 3).mp hT2
      rcases isAtom_aiVarietyOf_M2.le_iff.mp hleM2 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  · rintro (rfl | rfl | rfl | rfl)
    · exact bot_le
    · rw [varAtomsJoin_def]; exact le_sup_left
    · rw [varAtomsJoin_def]; exact le_sup_right
    · exact le_rfl

/-- `trivialAiVariety` is distinct from `aiVarietyOf AddIdempSemiring.M2`. -/
theorem trivialAiVariety_ne_aiVarietyOf_M2 :
    trivialAiVariety ≠ aiVarietyOf AddIdempSemiring.M2 :=
  (aiVarietyOf_ne_bot_of_nontrivial AddIdempSemiring.M2).symm

/-- `trivialAiVariety` is distinct from `aiVarietyOf AddIdempSemiring.T2`. -/
theorem trivialAiVariety_ne_aiVarietyOf_T2 :
    trivialAiVariety ≠ aiVarietyOf AddIdempSemiring.T2 :=
  (aiVarietyOf_ne_bot_of_nontrivial AddIdempSemiring.T2).symm

/-- `aiVarietyOf AddIdempSemiring.M2` is strictly smaller than `varAtomsJoin`. -/
theorem aiVarietyOf_M2_ne_varAtomsJoin :
    aiVarietyOf AddIdempSemiring.M2 ≠ varAtomsJoin := fun hEq ↦
  have hnotT2 : AddIdempSemiring.bundled AddIdempSemiring.T2 ∉ aiVarietyOf AddIdempSemiring.M2 :=
    ((not_mem_T2_tfae aiVarietyOf_M2_le_varM).out 3 1).mp
      (le_rfl : aiVarietyOf AddIdempSemiring.M2 ≤ aiVarietyOf AddIdempSemiring.M2)
  hnotT2 <| by
    rw [hEq, varAtomsJoin_def]
    exact (AiVariety.le_iff.mp le_sup_right) (bundled_mem_aiVarietyOf AddIdempSemiring.T2)

/-- `aiVarietyOf AddIdempSemiring.T2` is strictly smaller than `varAtomsJoin`. -/
theorem aiVarietyOf_T2_ne_varAtomsJoin :
    aiVarietyOf AddIdempSemiring.T2 ≠ varAtomsJoin := fun hEq ↦ by
  have hM2_in : AddIdempSemiring.bundled AddIdempSemiring.M2 ∈
      aiVarietyOf AddIdempSemiring.T2 := by
    rw [hEq, varAtomsJoin_def]
    exact (AiVariety.le_iff.mp le_sup_left) (bundled_mem_aiVarietyOf AddIdempSemiring.M2)
  exact aiVarietyOf_M2_ne_aiVarietyOf_T2 <|
    (isAtom_aiVarietyOf_T2.le_iff_eq
      (aiVarietyOf_ne_bot_of_nontrivial AddIdempSemiring.M2)).mp
      (aiVarietyOf_le_iff_bundled_mem.mpr hM2_in)

/-- `trivialAiVariety` is distinct from `varAtomsJoin`. -/
theorem trivialAiVariety_ne_varAtomsJoin : trivialAiVariety ≠ varAtomsJoin := fun hEq ↦
  trivialAiVariety_ne_aiVarietyOf_M2 <| le_antisymm bot_le
    (hEq.symm ▸ (varAtomsJoin_def ▸ le_sup_left))

/-- The four subvarieties `trivialAiVariety`, `aiVarietyOf M2`, `aiVarietyOf T2`, and
`varAtomsJoin` of `varAtomsJoin` are pairwise distinct. -/
theorem nodup_subvarieties_varAtomsJoin :
    [trivialAiVariety, aiVarietyOf AddIdempSemiring.M2, aiVarietyOf AddIdempSemiring.T2,
      varAtomsJoin].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true]
  exact ⟨⟨trivialAiVariety_ne_aiVarietyOf_M2, trivialAiVariety_ne_aiVarietyOf_T2,
      trivialAiVariety_ne_varAtomsJoin⟩,
    ⟨aiVarietyOf_M2_ne_aiVarietyOf_T2, aiVarietyOf_M2_ne_varAtomsJoin⟩,
    aiVarietyOf_T2_ne_varAtomsJoin⟩

private def m2ToTruncationTwoEmbedding : AddIdempSemiring.M2 ↪[addIdempSemiring] Truncation 2 where
  toFun | .zero => ⟨⟨0, by decide⟩⟩ | .one => ⟨⟨2, by decide⟩⟩
  inj' a b h := by cases a <;> cases b <;> simp_all
  map_fun' f x := by
    cases f <;>
      simp only [AddIdempSemiring.CompatibleAddIdempSemiring.funMap_add,
        AddIdempSemiring.CompatibleAddIdempSemiring.funMap_mul, Function.comp_apply] <;>
      cases x 0 <;> cases x 1 <;> rfl
  map_rel' r := r.elim

/-- Strict inclusion `varAtomsJoin < aiVarietyOf (Truncation 2)`. -/
theorem varAtomsJoin_lt_aiVarietyOf_truncation_two :
    varAtomsJoin < aiVarietyOf (Truncation 2) := by
  have hclS := (isEquationalVariety_iff_closed.mp
    (aiVarietyOf (Truncation 2)).isEquationalVariety).2.1
  have hT2_self : AddIdempSemiring.bundled (Truncation 2) ∈ aiVarietyOf (Truncation 2) :=
    bundled_mem_aiVarietyOf (Truncation 2)
  have hle : varAtomsJoin ≤ aiVarietyOf (Truncation 2) := by
    rw [varAtomsJoin_def]
    exact sup_le
      (aiVarietyOf_le_iff_bundled_mem.mpr
        (hclS ⟨_, hT2_self, ⟨m2ToTruncationTwoEmbedding⟩⟩))
      (aiVarietyOf_le_iff_bundled_mem.mpr
        (hclS ⟨_, hT2_self, ⟨t2ToTruncationTwoEmbedding⟩⟩))
  refine lt_of_le_of_ne hle fun hEq ↦ ?_
  have hmem : AddIdempSemiring.bundled (Truncation 2) ∈
      aiVarietyModels (sigmaAtomsJoin : Set addIdempSemiring.FinEquation) := by
    rw [← varAtomsJoin_eq_aiVarietyModels, hEq]; exact hT2_self
  have hsat : SatisfiesEquation (Truncation 2) eqJoin2.2.1 eqJoin2.2.2 :=
    (mem_modelsFinEquations_iff.mp hmem) eqJoin2 (by simp [sigmaAtomsJoin_def])
  have h01 := (satisfiesEquation_eqJoin2_iff (S := Truncation 2)).mp hsat
    ⟨⟨0, by decide⟩⟩ ⟨⟨1, by decide⟩⟩
  exact (by decide : (⟨⟨0, by decide⟩⟩ : Truncation 2) * ⟨⟨1, by decide⟩⟩ ≠
    ⟨⟨0, by decide⟩⟩ * ⟨⟨0, by decide⟩⟩ + ⟨⟨1, by decide⟩⟩ * ⟨⟨1, by decide⟩⟩) h01

/-- Restriction map `V ↦ V ⊓ varAtomsJoin` from `SubvarietyLattice varM` to
`SubvarietyLattice varAtomsJoin`. -/
def restrictToAtomsJoin : SubvarietyLattice varM → SubvarietyLattice varAtomsJoin :=
  fun V ↦ ⟨V.1 ⊓ varAtomsJoin, Set.mem_Iic.mpr inf_le_right⟩

/-- Definitional equality for `restrictToAtomsJoin`. -/
theorem restrictToAtomsJoin_def :
    restrictToAtomsJoin = fun V : SubvarietyLattice varM ↦
      ⟨V.1 ⊓ varAtomsJoin, Set.mem_Iic.mpr inf_le_right⟩ :=
  rfl

/-- Underlying variety of `restrictToAtomsJoin V` is `V.1 ⊓ varAtomsJoin`. -/
@[simp, grind =] theorem coe_restrictToAtomsJoin (V : SubvarietyLattice varM) :
    (restrictToAtomsJoin V).1 = V.1 ⊓ varAtomsJoin := rfl

/-- The fiber of `restrictToAtomsJoin` over `trivialAiVariety` consists solely of
`trivialAiVariety`. -/
theorem preimage_restrictToAtomsJoin_trivial :
    restrictToAtomsJoin ⁻¹' {⟨trivialAiVariety, Set.mem_Iic.mpr bot_le⟩} =
      {⟨trivialAiVariety, Set.mem_Iic.mpr bot_le⟩} := by
  ext V
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, coe_restrictToAtomsJoin]
  refine ⟨fun hEq ↦ ?_, fun hEq ↦ by rw [hEq, trivialAiVariety_def, bot_inf_eq]⟩
  have hnotT2 : AddIdempSemiring.bundled AddIdempSemiring.T2 ∉ V.1 := fun hT2 ↦ by
    have hmem : AddIdempSemiring.bundled AddIdempSemiring.T2 ∈ trivialAiVariety := by
      rw [← hEq, AiVariety.mem_iff, AiVariety.coe_inf]
      exact ⟨hT2, (AiVariety.le_iff.mp (varAtomsJoin_def ▸ le_sup_right))
        (bundled_mem_aiVarietyOf AddIdempSemiring.T2)⟩
    exact not_subsingleton AddIdempSemiring.T2 (mem_trivialAiVariety_iff.mp hmem)
  have hVM2 : V.1 ≤ aiVarietyOf AddIdempSemiring.M2 :=
    ((not_mem_T2_tfae V.2).out 1 3).mp hnotT2
  have hVW : V.1 ≤ varAtomsJoin :=
    hVM2.trans (varAtomsJoin_def ▸ le_sup_left)
  rwa [inf_eq_left.mpr hVW] at hEq

/-- The fiber of `restrictToAtomsJoin` over `aiVarietyOf AddIdempSemiring.M2` consists solely of
`aiVarietyOf AddIdempSemiring.M2`. -/
theorem preimage_restrictToAtomsJoin_M2 :
    restrictToAtomsJoin ⁻¹'
        {⟨aiVarietyOf AddIdempSemiring.M2,
          Set.mem_Iic.mpr (varAtomsJoin_def ▸ le_sup_left)⟩} =
      {⟨aiVarietyOf AddIdempSemiring.M2, Set.mem_Iic.mpr aiVarietyOf_M2_le_varM⟩} := by
  ext V
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, coe_restrictToAtomsJoin]
  refine ⟨fun hEq ↦ ?_, fun hEq ↦ by
    rw [hEq, inf_eq_left.mpr (varAtomsJoin_def ▸ le_sup_left)]⟩
  have hnotT2 : AddIdempSemiring.bundled AddIdempSemiring.T2 ∉ V.1 := fun hT2 ↦ by
    have hmem : AddIdempSemiring.bundled AddIdempSemiring.T2 ∈
        aiVarietyOf AddIdempSemiring.M2 := by
      rw [← hEq, AiVariety.mem_iff, AiVariety.coe_inf]
      exact ⟨hT2, (AiVariety.le_iff.mp (varAtomsJoin_def ▸ le_sup_right))
        (bundled_mem_aiVarietyOf AddIdempSemiring.T2)⟩
    have hnotT2_M2 : AddIdempSemiring.bundled AddIdempSemiring.T2 ∉
        aiVarietyOf AddIdempSemiring.M2 :=
      ((not_mem_T2_tfae aiVarietyOf_M2_le_varM).out 3 1).mp
        (le_rfl : aiVarietyOf AddIdempSemiring.M2 ≤ aiVarietyOf AddIdempSemiring.M2)
    exact hnotT2_M2 hmem
  have hVM2 : V.1 ≤ aiVarietyOf AddIdempSemiring.M2 :=
    ((not_mem_T2_tfae V.2).out 1 3).mp hnotT2
  have hVW : V.1 ≤ varAtomsJoin :=
    hVM2.trans (varAtomsJoin_def ▸ le_sup_left)
  rwa [inf_eq_left.mpr hVW] at hEq

/-- The fiber of `restrictToAtomsJoin` over `aiVarietyOf AddIdempSemiring.T2` is the union over
`k ≥ 2` of the intervals `[aiVarietyOf T2, varW k]`. -/
theorem preimage_restrictToAtomsJoin_T2 :
    restrictToAtomsJoin ⁻¹'
        {⟨aiVarietyOf AddIdempSemiring.T2,
          Set.mem_Iic.mpr (varAtomsJoin_def ▸ le_sup_right)⟩} =
      ⋃ (k : ℕ) (_ : 2 ≤ k),
        {V : SubvarietyLattice varM | aiVarietyOf AddIdempSemiring.T2 ≤ V.1 ∧ V.1 ≤ varW k} := by
  ext V
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, coe_restrictToAtomsJoin,
    Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨fun hEq ↦ ?_, fun ⟨k, hk2, hT2V, hVWk⟩ ↦ ?_⟩
  · have hT2V : aiVarietyOf AddIdempSemiring.T2 ≤ V.1 := hEq ▸ inf_le_left
    have hnotM2 : AddIdempSemiring.bundled AddIdempSemiring.M2 ∉ V.1 := fun hM2 ↦ by
      have hmem : AddIdempSemiring.bundled AddIdempSemiring.M2 ∈
          aiVarietyOf AddIdempSemiring.T2 := by
        rw [← hEq, AiVariety.mem_iff, AiVariety.coe_inf]
        exact ⟨hM2, (AiVariety.le_iff.mp (varAtomsJoin_def ▸ le_sup_left))
          (bundled_mem_aiVarietyOf AddIdempSemiring.M2)⟩
      exact aiVarietyOf_M2_ne_aiVarietyOf_T2 <|
        (isAtom_aiVarietyOf_T2.le_iff_eq
          (aiVarietyOf_ne_bot_of_nontrivial AddIdempSemiring.M2)).mp
          (aiVarietyOf_le_iff_bundled_mem.mpr hmem)
    obtain ⟨k, hk1, hVk⟩ := (not_mem_M2_iff_exists_greatestPowEq V.2).mp hnotM2
    have hk2 : 2 ≤ k := by
      rcases eq_or_lt_of_le hk1 with rfl | hk2
      · exfalso
        have hT2_mem : AddIdempSemiring.bundled AddIdempSemiring.T2 ∈
            aiVarietyModels {greatestPowEq 1} :=
          hVk (hT2V (bundled_mem_aiVarietyOf AddIdempSemiring.T2))
        have hT2_sat : SatisfiesEquation AddIdempSemiring.T2
            (greatestPowEq 1).2.1 (greatestPowEq 1).2.2 :=
          (mem_modelsFinEquations_iff.mp hT2_mem) (greatestPowEq 1) rfl
        have hsat := (satisfiesEquation_greatestPowEq_iff 1).mp hT2_sat .zero .one
        exact (by decide : AddIdempSemiring.T2.zero + AddIdempSemiring.T2.one ≠
          AddIdempSemiring.T2.zero) hsat
      · exact hk2
    exact ⟨k, hk2, hT2V, varW_def k ▸ le_inf V.2 hVk⟩
  · have hT2_inf : AddIdempSemiring.bundled AddIdempSemiring.T2 ∈ V.1 ⊓ varAtomsJoin :=
      ⟨hT2V (bundled_mem_aiVarietyOf AddIdempSemiring.T2),
       (AiVariety.le_iff.mp (varAtomsJoin_def ▸ le_sup_right))
         (bundled_mem_aiVarietyOf AddIdempSemiring.T2)⟩
    have hnotM2_V : AddIdempSemiring.bundled AddIdempSemiring.M2 ∉ V.1 :=
      (not_mem_M2_iff_exists_greatestPowEq V.2).mpr
        ⟨k, by omega, hVWk.trans (varW_def k ▸ inf_le_right)⟩
    have hnotM2_inf : AddIdempSemiring.bundled AddIdempSemiring.M2 ∉ V.1 ⊓ varAtomsJoin :=
      fun h ↦ hnotM2_V h.1
    rcases (le_varAtomsJoin_iff (V.1 ⊓ varAtomsJoin)).mp inf_le_right with h0 | h1 | h2 | h3
    · exfalso
      rw [h0] at hT2_inf
      exact not_subsingleton AddIdempSemiring.T2 (mem_trivialAiVariety_iff.mp hT2_inf)
    · exfalso
      rw [h1] at hnotM2_inf
      exact hnotM2_inf (bundled_mem_aiVarietyOf AddIdempSemiring.M2)
    · exact h2
    · exfalso
      rw [h3] at hnotM2_inf
      exact hnotM2_inf ((AiVariety.le_iff.mp (varAtomsJoin_def ▸ le_sup_left))
        (bundled_mem_aiVarietyOf AddIdempSemiring.M2))

/-- The fiber of `restrictToAtomsJoin` over `varAtomsJoin` is the upper interval
`{V : SubvarietyLattice varM | varAtomsJoin ≤ V.1}`. -/
theorem preimage_restrictToAtomsJoin_top :
    restrictToAtomsJoin ⁻¹' {⟨varAtomsJoin, Set.mem_Iic.mpr le_rfl⟩} =
      {V : SubvarietyLattice varM | varAtomsJoin ≤ V.1} := by
  ext V
  simp [Subtype.ext_iff, inf_eq_right]

end JoinOfAtomsAndFibers

/-! ### Descending Odd-Cycle Chain Inside `Truncation 2` and Proper Local Finiteness -/

section DescendingChainAndRemainingProblem

private lemma realize_oddCycleTerm_one {S : Type*} [AddIdempSemiring S] [IsCommMul S]
    [addIdempSemiring.Structure S] [AddIdempSemiring.CompatibleAddIdempSemiring S]
    (x y z t : S) :
    ((oddCycleTerm 1 le_rfl).relabel (oddCycleLift 1)).realize (![x, y, z, t] : Fin 4 → S) =
      x * y + y * z + x * z := by
  rw [Term.realize_relabel, oddCycleTerm_def, AddIdempSemiring.realize_termListSum]
  have hmap : (((List.finRange (2 * 1 + 1)).map fun i ↦
      AddIdempSemiring.mulTerm (.var i)
        (.var ⟨(i.1 + 1) % (2 * 1 + 1), Nat.mod_lt _ (by decide)⟩)).map
      (Term.realize ((![x, y, z, t] : Fin 4 → S) ∘ oddCycleLift 1))) =
      [x * y, y * z, z * x] := by
    simp [List.finRange_succ, oddCycleLift_def, AddIdempSemiring.realize_mulTerm]
  rw [AddIdempSemiring.listSum_eq_of_eq hmap _ (List.cons_ne_nil _ _)]
  change x * y + (y * z + z * x) = x * y + y * z + x * z
  rw [← add_assoc, IsCommMul.mul_comm z x]

/-- Every odd-cycle variety `varB N` (`1 ≤ N`) is a subvariety of `aiVarietyOf (Truncation 2)`. -/
theorem varB_le_aiVarietyOf_truncation_two {N : ℕ} (hN : 1 ≤ N) :
    varB N ≤ aiVarietyOf (Truncation 2) := by
  rw [aiVarietyOf_truncation_two_eq, AiVariety.le_iff]
  intro B hB
  rw [varB_def, coe_aiVarietyModels, mem_modelsFinEquations_iff] at hB
  have hcomm : B ∈ modelsFinEquations.{0, 0, 0}
      (commAiAxioms : Set addIdempSemiring.FinEquation) :=
    mem_modelsFinEquations_iff.mpr fun e he ↦ hB e (Finset.mem_coe.mpr (by
      rw [sigmaB_def]
      exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_coe.mp he))))))
  have hA := hB eqA (by simp [sigmaB_def])
  have hg2 := hB (greatestPowEq 2) (by simp [sigmaB_def])
  have ht3 := hB tripleEqSq (by simp [sigmaB_def])
  have hodd1 : SatisfiesEquation B (sigmaOddEq 1 le_rfl).2.1 (sigmaOddEq 1 le_rfl).2.2 := by
    refine hB (sigmaOddEq 1 le_rfl) (Finset.mem_coe.mpr ?_)
    rw [sigmaB_def, Finset.mem_union]
    right
    exact Finset.mem_image.mpr ⟨⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩,
      Finset.mem_attach _ _, rfl⟩
  rcases models_commAiAxioms_iff.mp hcomm with ⟨inst1, inst2, hstr, hsemi⟩
  rw [coe_aiVarietyModels, mem_modelsFinEquations_iff]
  intro e he
  rw [sigmaA2_def] at he
  rcases Finset.mem_insert.mp (Finset.mem_coe.mp he) with rfl | he
  · exact hA
  · rcases Finset.mem_insert.mp he with rfl | he
    · rcases B with ⟨β, str⟩
      dsimp only at inst1 inst2 hstr hsemi hg2 ⊢
      subst hstr
      let _ := inst1
      have hsq : ∀ u z : β, u * u + z = u * u := fun u z ↦ by
        simpa only [powPos_two] using (satisfiesEquation_greatestPowEq_iff 2).mp hg2 u z
      rw [satisfiesEquation_eqA2Basis1_iff]
      intro x y
      rw [add_comm (x * y) (y * y), hsq y (x * y), add_comm x (y * y), hsq y x]
    · rcases Finset.mem_insert.mp he with rfl | he
      · rcases B with ⟨β, str⟩
        dsimp only at inst1 inst2 hstr hsemi hg2 ht3 hodd1 ⊢
        subst hstr
        let _ := inst1
        let _ := isCommMul_of_toSemigroup_eq inst1 inst2 hsemi
        let _ := AddIdempSemiring.toStructure (S := β)
        let _ := AddIdempSemiring.instCompatibleToStructure (S := β)
        have hsq : ∀ u z : β, u * u + z = u * u := fun u z ↦ by
          simpa only [powPos_two] using (satisfiesEquation_greatestPowEq_iff 2).mp hg2 u z
        have h3 : ∀ x y z : β, (x * y) * z = x * x :=
          (satisfiesEquation_tripleEqSq_iff (S := β)).mp ht3
        have h1 := (satisfiesEquation_sigmaOddEq_iff 1 le_rfl).mp hodd1
        rw [satisfiesEquation_eqA2Basis2_iff]
        intro x y z
        have hcyc : (x * y + y * z + x * z) + x * x = x * y + y * z + x * z := by
          have hv := h1 (![x, y, z, x * x] : Fin 4 → β)
          rwa [realize_oddCycleTerm_one x y z (x * x)] at hv
        rw [h3 x y z, ← hsq x (x * y + y * z + x * z), add_comm, hcyc]
      · exact (mem_modelsFinEquations_iff.mp hcomm) e (Finset.mem_coe.mpr he)

/-- Four-way equivalence for a commutative word `w` and a variable `z ∉ w.content`: `w + z ≈ w`
holds in some `varB N` (`1 ≤ N`), holds in every `varB N` (`1 ≤ N`), holds in `TR6`, and holds if
and only if `3 ≤ w.length` or `w` is nonlinear. -/
theorem descending_greatestWord_tfae {α : Type*} [LinearOrder α]
    (w : CommWord α) {z : α} (hz : z ∉ w.content) :
    List.TFAE
      [∃ N ≥ 1, ∀ B ∈ varB N,
          SatisfiesEquation B (AddIdempSemiring.addTerm w.toTerm (.var z)) w.toTerm,
        ∀ N ≥ 1, ∀ B ∈ varB N,
          SatisfiesEquation B (AddIdempSemiring.addTerm w.toTerm (.var z)) w.toTerm,
        SatisfiesEquation TR6 (AddIdempSemiring.addTerm w.toTerm (.var z)) w.toTerm,
        3 ≤ w.length ∨ ¬ w.IsLinear] := by
  tfae_have 1 ↔ 2 := (varB_models_greatestWord_iff w hz).1
  tfae_have 2 ↔ 3 := (varB_models_greatestWord_iff w hz).2
  tfae_have 3 ↔ 4 := satisfies_greatestWord_TR6_iff w hz
  tfae_finish

/-- Every subvariety `V ≤ varM` that does not contain `varD` is a proper subvariety `V < varM`
and is locally finite. -/
theorem lt_varM_and_isLocallyFiniteClass_of_not_varD_le {V : AiVariety}
    (hVM : V ≤ varM) (hnotD : ¬ varD ≤ V) :
    V < varM ∧ IsLocallyFiniteClass (V : AiClass) := by
  have hlt : V < varM := lt_of_le_of_ne hVM fun hEq ↦
    hnotD (hEq ▸ (varD_def ▸ inf_le_left))
  exact ⟨hlt, isLocallyFiniteClass_of_lt_varM hlt⟩

end DescendingChainAndRemainingProblem

end Papers.arxiv_2609_25843
