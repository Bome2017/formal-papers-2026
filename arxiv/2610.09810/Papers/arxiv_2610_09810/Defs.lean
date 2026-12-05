module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Gulgowski, Paweł Sawicki,
   "Compactness in Combinatorial Banach Spaces and Beyond", arXiv:2610.09810,
   https://arxiv.org/abs/2610.09810v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jacek Gulgowski and Paweł Sawicki,
"Compactness in Combinatorial Banach Spaces and Beyond", arXiv:2610.09810 (v1),
https://arxiv.org/abs/2610.09810v1. Original paper copyright (c) 2026 Jacek Gulgowski and
Paweł Sawicki, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2610_09810/README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

/-!
# Covering Families and Pointwise Compactness

This module formalizes Section 2.3 of Jacek Gulgowski and Paweł Sawicki,
*Compactness in Combinatorial Banach Spaces and Beyond* (`arXiv:2610.09810v1`,
`combinatorial_paper.tex`), indexing sequences over
`ℕ = {0, 1, …}` so initial segments are `Set.Iic n` and tails are `Set.Ici (n + 1)`.

## Main declarations

* **Covering families & hereditariness (§2.3)**: `CoveringFamily`, `IsCoveringFamily`,
  `IsHereditary`, `hereditaryClosure`, `strictSingletonCover`, `atMostOneCover`,
  `finiteSetCover`.
* **Characteristic functions & pointwise compactness (§2.3)**: `charSeq`, `charContMap`,
  `contMapNatHomeo`, `IsCompactFamily`, `isCompactFamily_iff_closure_finite_of_isHereditary`,
  `isCompactFamily_iff_closure_charSeq_finite_of_isHereditary`, and `pairZeroCover`.

## Source correspondence

* `combinatorial_paper.tex` (`arXiv:2610.09810v1`),
  Section 2.3 (lines 190–226): covering families, hereditary closure, `ℱ_s`, `ℱ_{≤ 1}`,
  `ℱ_{< ∞}`, pointwise compactness of `{𝟙_F : F ∈ ℱ}`, and Lemma 1.

## Formalization Notes

* Lemma 1 (line 224) requires `IsHereditary ℱ`; `pairZeroCover` consists solely of nonempty
  finite sets and has closure consisting solely of characteristic functions of nonempty finite sets,
  yet `¬ IsCompactFamily pairZeroCover`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2610_09810

/-! ### Section 1: Covering families, hereditariness, and pointwise compactness (§2.3) -/

section CoveringFamilies

/-- A covering family `ℱ` of finite subsets of `ℕ` whose union is `ℕ`. -/
@[ext]
structure CoveringFamily where
  /-- The underlying set of finite subsets of `ℕ`. -/
  carrier : Set (Set ℕ)
  /-- Every member of the covering family is finite. -/
  finite_mem' : ∀ ⦃F : Set ℕ⦄, F ∈ carrier → F.Finite
  /-- The union of all members covers all of `ℕ`. -/
  sUnion_eq_univ' : ⋃₀ carrier = Set.univ

instance : SetLike CoveringFamily (Set ℕ) where
  coe := CoveringFamily.carrier
  coe_injective _ _ := CoveringFamily.ext

@[simp]
theorem mem_coveringFamily_carrier {ℱ : CoveringFamily} {F : Set ℕ} : F ∈ ℱ.carrier ↔ F ∈ ℱ :=
  Iff.rfl

@[simp]
theorem coe_coveringFamily_mk (S : Set (Set ℕ)) (hf : ∀ ⦃F : Set ℕ⦄, F ∈ S → F.Finite)
    (hu : ⋃₀ S = Set.univ) : ((⟨S, hf, hu⟩ : CoveringFamily) : Set (Set ℕ)) = S := rfl

/-- Every set in a covering family is finite. -/
theorem CoveringFamily.finite_of_mem (ℱ : CoveringFamily) {F : Set ℕ} (hF : F ∈ ℱ) : F.Finite :=
  ℱ.finite_mem' hF

/-- Every natural number belongs to at least one set in `ℱ`. -/
theorem CoveringFamily.exists_mem (ℱ : CoveringFamily) (n : ℕ) : ∃ F ∈ ℱ, n ∈ F :=
  Set.mem_sUnion.1 (show n ∈ ⋃₀ (ℱ : Set (Set ℕ)) from ℱ.sUnion_eq_univ' ▸ Set.mem_univ n)

/-- Every covering family is nonempty. -/
theorem CoveringFamily.nonempty_coe (ℱ : CoveringFamily) : (ℱ : Set (Set ℕ)).Nonempty :=
  let ⟨F, hF, _⟩ := ℱ.exists_mem 0
  ⟨F, hF⟩

/-- Unbundled predicate asserting that `𝒮 : Set (Set ℕ)` consists of finite subsets covering `ℕ`. -/
def IsCoveringFamily (𝒮 : Set (Set ℕ)) : Prop := (∀ F ∈ 𝒮, F.Finite) ∧ ⋃₀ 𝒮 = Set.univ

theorem isCoveringFamily_def (𝒮 : Set (Set ℕ)) :
    IsCoveringFamily 𝒮 ↔ (∀ F ∈ 𝒮, F.Finite) ∧ ⋃₀ 𝒮 = Set.univ := Iff.rfl

/-- Every bundled `CoveringFamily` satisfies `IsCoveringFamily`. -/
theorem CoveringFamily.isCoveringFamily (ℱ : CoveringFamily) :
    IsCoveringFamily (ℱ : Set (Set ℕ)) :=
  ⟨fun _ h ↦ ℱ.finite_of_mem h, ℱ.sUnion_eq_univ'⟩

/-- A covering family `ℱ` is hereditary if it is closed under taking subsets. -/
def IsHereditary (ℱ : CoveringFamily) : Prop :=
  ∀ ⦃F : Set ℕ⦄, F ∈ ℱ → ∀ ⦃G : Set ℕ⦄, G ⊆ F → G ∈ ℱ

theorem isHereditary_def (ℱ : CoveringFamily) :
    IsHereditary ℱ ↔ ∀ ⦃F : Set ℕ⦄, F ∈ ℱ → ∀ ⦃G : Set ℕ⦄, G ⊆ F → G ∈ ℱ := Iff.rfl

/-- Every hereditary covering family contains the empty set. -/
theorem empty_mem_of_isHereditary {ℱ : CoveringFamily} (hH : IsHereditary ℱ) : (∅ : Set ℕ) ∈ ℱ :=
  let ⟨_, hF⟩ := ℱ.nonempty_coe
  hH hF (Set.empty_subset _)

/-- The hereditary closure of a covering family `ℱ`, consisting of all subsets of members of `ℱ`. -/
def hereditaryClosure (ℱ : CoveringFamily) : CoveringFamily where
  carrier := {G : Set ℕ | ∃ F ∈ ℱ, G ⊆ F}
  finite_mem' := fun _ ⟨_, hF, hGF⟩ ↦ (ℱ.finite_of_mem hF).subset hGF
  sUnion_eq_univ' := Set.eq_univ_of_forall fun n ↦
    let ⟨F, hF, hn⟩ := ℱ.exists_mem n
    ⟨F, ⟨F, hF, Set.Subset.rfl⟩, hn⟩

@[simp, grind =]
theorem mem_hereditaryClosure_iff {ℱ : CoveringFamily} {G : Set ℕ} :
    G ∈ hereditaryClosure ℱ ↔ ∃ F ∈ ℱ, G ⊆ F := Iff.rfl

/-- Every covering family is contained in its hereditary closure. -/
theorem subset_hereditaryClosure (ℱ : CoveringFamily) :
    (ℱ : Set (Set ℕ)) ⊆ hereditaryClosure ℱ := fun F hF ↦ ⟨F, hF, Set.Subset.rfl⟩

/-- The hereditary closure of any covering family is hereditary. -/
theorem isHereditary_hereditaryClosure (ℱ : CoveringFamily) : IsHereditary (hereditaryClosure ℱ) :=
  fun _ ⟨H, hH, hFH⟩ _ hGF ↦ ⟨H, hH, hGF.trans hFH⟩

/-- A hereditary covering family equals its own hereditary closure. -/
theorem hereditaryClosure_eq_self_of_isHereditary {ℱ : CoveringFamily} (hH : IsHereditary ℱ) :
    hereditaryClosure ℱ = ℱ :=
  SetLike.ext fun _ ↦
    ⟨fun h ↦ let ⟨_, hF, hGF⟩ := mem_hereditaryClosure_iff.1 h; hH hF hGF,
     fun hG ↦ mem_hereditaryClosure_iff.2 ⟨_, hG, Set.Subset.rfl⟩⟩

/-- The hereditary closure of `ℱ` is the smallest hereditary covering family containing `ℱ`. -/
theorem hereditaryClosure_minimal {ℱ 𝒢 : CoveringFamily}
    (hsub : (ℱ : Set (Set ℕ)) ⊆ 𝒢) (hH : IsHereditary 𝒢) :
    (hereditaryClosure ℱ : Set (Set ℕ)) ⊆ 𝒢 :=
  fun _ ⟨_, hF, hGF⟩ ↦ hH (hsub hF) hGF

/-- The strict singleton covering family `{{n} | n ∈ ℕ}`. -/
def strictSingletonCover : CoveringFamily where
  carrier := Set.range fun n : ℕ ↦ ({n} : Set ℕ)
  finite_mem' := by rintro _ ⟨n, rfl⟩; exact Set.finite_singleton n
  sUnion_eq_univ' := Set.eq_univ_of_forall fun n ↦ ⟨{n}, ⟨n, rfl⟩, Set.mem_singleton n⟩

@[simp]
theorem mem_strictSingletonCover_iff {F : Set ℕ} : F ∈ strictSingletonCover ↔ ∃ n : ℕ, F = {n} := by
  change F ∈ Set.range (fun n : ℕ ↦ ({n} : Set ℕ)) ↔ _; simp [eq_comm]

/-- The hereditary cover of subsets of cardinality at most `1`. -/
noncomputable def atMostOneCover : CoveringFamily where
  carrier := {F : Set ℕ | F.Finite ∧ F.ncard ≤ 1}
  finite_mem' := fun _ hF ↦ hF.1
  sUnion_eq_univ' := Set.eq_univ_of_forall fun n ↦
    ⟨{n}, ⟨Set.finite_singleton n, by simp⟩, Set.mem_singleton n⟩

@[simp]
theorem mem_atMostOneCover_iff {F : Set ℕ} : F ∈ atMostOneCover ↔ F.Finite ∧ F.ncard ≤ 1 := Iff.rfl

/-- `atMostOneCover` is hereditary. -/
theorem isHereditary_atMostOneCover : IsHereditary atMostOneCover :=
  fun _ hF _ hGF ↦ ⟨hF.1.subset hGF, (Set.ncard_le_ncard hGF hF.1).trans hF.2⟩

/-- The hereditary closure of `strictSingletonCover` is `atMostOneCover`. -/
theorem hereditaryClosure_strictSingletonCover :
    hereditaryClosure strictSingletonCover = atMostOneCover := by
  refine SetLike.ext fun G ↦ ⟨?_, ?_⟩
  · intro hG
    obtain ⟨_, hF, hGF⟩ := mem_hereditaryClosure_iff.1 hG
    obtain ⟨n, rfl⟩ := mem_strictSingletonCover_iff.1 hF
    exact ⟨(Set.finite_singleton n).subset hGF,
      (Set.ncard_le_ncard hGF (Set.finite_singleton n)).trans (by simp)⟩
  · rintro ⟨hGfin, hGcard⟩
    rw [Set.ncard_le_one_iff_eq hGfin] at hGcard
    rcases hGcard with rfl | ⟨n, rfl⟩
    · exact ⟨{0}, mem_strictSingletonCover_iff.2 ⟨0, rfl⟩, Set.empty_subset _⟩
    · exact ⟨{n}, mem_strictSingletonCover_iff.2 ⟨n, rfl⟩, Set.Subset.rfl⟩

/-- The covering family of all finite subsets of `ℕ`. -/
def finiteSetCover : CoveringFamily where
  carrier := {F : Set ℕ | F.Finite}
  finite_mem' := fun _ hF ↦ hF
  sUnion_eq_univ' := Set.eq_univ_of_forall fun n ↦
    ⟨{n}, Set.finite_singleton n, Set.mem_singleton n⟩

@[simp]
theorem mem_finiteSetCover_iff {F : Set ℕ} : F ∈ finiteSetCover ↔ F.Finite := Iff.rfl

/-- `finiteSetCover` is hereditary. -/
theorem isHereditary_finiteSetCover : IsHereditary finiteSetCover :=
  fun _ hF _ hGF ↦ hF.subset hGF

/-- Every hereditary covering family contains `strictSingletonCover`. -/
theorem strictSingletonCover_subset_of_isHereditary {ℱ : CoveringFamily} (hH : IsHereditary ℱ) :
    (strictSingletonCover : Set (Set ℕ)) ⊆ ℱ := by
  rintro _ ⟨n, rfl⟩
  obtain ⟨F, hF, hn⟩ := ℱ.exists_mem n
  exact hH hF (Set.singleton_subset_iff.2 hn)

/-- Every hereditary covering family contains `atMostOneCover`. -/
theorem atMostOneCover_subset_of_isHereditary {ℱ : CoveringFamily} (hH : IsHereditary ℱ) :
    (atMostOneCover : Set (Set ℕ)) ⊆ ℱ := by
  rw [← hereditaryClosure_strictSingletonCover]
  exact hereditaryClosure_minimal (strictSingletonCover_subset_of_isHereditary hH) hH

/-- Every covering family is contained in `finiteSetCover`. -/
theorem subset_finiteSetCover (ℱ : CoveringFamily) : (ℱ : Set (Set ℕ)) ⊆ finiteSetCover :=
  fun _ hF ↦ ℱ.finite_of_mem hF

/-! #### Characteristic functions and pointwise compactness -/

/-- Characteristic sequence `𝟙_F : ℕ → ℝ` of a subset `F ⊆ ℕ`. -/
noncomputable def charSeq (F : Set ℕ) : ℕ → ℝ := F.indicator 1

theorem charSeq_def (F : Set ℕ) : charSeq F = F.indicator 1 := by rfl

@[simp]
theorem charSeq_apply_mem {F : Set ℕ} {n : ℕ} (hn : n ∈ F) : charSeq F n = 1 :=
  Set.indicator_of_mem hn 1

@[simp]
theorem charSeq_apply_notMem {F : Set ℕ} {n : ℕ} (hn : n ∉ F) : charSeq F n = 0 :=
  Set.indicator_of_notMem hn 1

/-- `charSeq` is injective on `Set ℕ`. -/
theorem charSeq_injective : Function.Injective charSeq := by
  intro F G hFG
  ext n
  by_cases hnF : n ∈ F
  · have h1 : charSeq G n = 1 := by rw [← congrFun hFG n, charSeq_apply_mem hnF]
    exact ⟨fun _ ↦ by
      by_contra hnG
      rw [charSeq_apply_notMem hnG] at h1
      norm_num at h1, fun _ ↦ hnF⟩
  · have h0 : charSeq G n = 0 := by rw [← congrFun hFG n, charSeq_apply_notMem hnF]
    exact ⟨fun h ↦ (hnF h).elim, fun hnG ↦ by
      rw [charSeq_apply_mem hnG] at h0; norm_num at h0⟩

/-- Characteristic function of `F ⊆ ℕ` as an element of `C(ℕ, ℝ)` with the compact-open
(pointwise convergence) topology. -/
noncomputable def charContMap (F : Set ℕ) : C(ℕ, ℝ) := ⟨charSeq F, continuous_of_discreteTopology⟩

@[simp]
theorem coe_charContMap (F : Set ℕ) : ⇑(charContMap F) = charSeq F := by rfl

/-- Homeomorphism identifying `C(ℕ, ℝ)` (with compact-open topology) and `ℕ → ℝ` (with pointwise
convergence topology). -/
def contMapNatHomeo : C(ℕ, ℝ) ≃ₜ (ℕ → ℝ) := ContinuousMap.homeoFnOfDiscrete

theorem contMapNatHomeo_def : contMapNatHomeo = ContinuousMap.homeoFnOfDiscrete := by rfl

@[simp]
theorem contMapNatHomeo_apply (f : C(ℕ, ℝ)) (n : ℕ) : contMapNatHomeo f n = f n := by rfl

@[simp]
theorem contMapNatHomeo_symm_apply (f : ℕ → ℝ) (n : ℕ) : contMapNatHomeo.symm f n = f n := by rfl

/-- A covering family `ℱ` is compact if `{𝟙_F | F ∈ ℱ}` is compact in `C(ℕ, ℝ)`. -/
def IsCompactFamily (ℱ : CoveringFamily) : Prop :=
  IsCompact (charContMap '' (ℱ : Set (Set ℕ)))

theorem isCompactFamily_def (ℱ : CoveringFamily) :
    IsCompactFamily ℱ ↔ IsCompact (charContMap '' (ℱ : Set (Set ℕ))) := Iff.rfl

private theorem contMapNatHomeo_charContMap (F : Set ℕ) :
    contMapNatHomeo (charContMap F) = charSeq F := by
  ext n; rfl

private theorem image_charContMap (S : Set (Set ℕ)) :
    contMapNatHomeo '' (charContMap '' S) = charSeq '' S := by
  ext f
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨F, hF, rfl⟩, rfl⟩
    exact ⟨F, hF, (contMapNatHomeo_charContMap F).symm⟩
  · rintro ⟨F, hF, rfl⟩
    exact ⟨charContMap F, ⟨F, hF, rfl⟩, contMapNatHomeo_charContMap F⟩

private theorem image_closure_charContMap (S : Set (Set ℕ)) :
    contMapNatHomeo '' closure (charContMap '' S) = closure (charSeq '' S) := by
  rw [contMapNatHomeo.image_closure, image_charContMap]

@[simp]
theorem isCompactFamily_iff_charSeq (ℱ : CoveringFamily) :
    IsCompactFamily ℱ ↔ IsCompact (charSeq '' (ℱ : Set (Set ℕ))) := by
  rw [isCompactFamily_def, ← image_charContMap]
  exact contMapNatHomeo.isCompact_image.symm

private theorem isCompact_zeroOnePi :
    IsCompact (Set.univ.pi fun _ : ℕ ↦ ({0, 1} : Set ℝ)) :=
  isCompact_univ_pi fun _ ↦ (Set.finite_singleton (1 : ℝ) |>.insert 0).isCompact

private theorem isClosed_zeroOnePi :
    IsClosed (Set.univ.pi fun _ : ℕ ↦ ({0, 1} : Set ℝ)) :=
  isClosed_set_pi fun _ _ ↦ (Set.finite_singleton (1 : ℝ) |>.insert 0).isClosed

private theorem closure_charSeq_subset_zeroOnePi (S : Set (Set ℕ)) :
    closure (charSeq '' S) ⊆ Set.univ.pi fun _ : ℕ ↦ ({0, 1} : Set ℝ) :=
  isClosed_zeroOnePi.closure_subset_iff.2 (Set.image_subset_iff.2 fun F _ n _ ↦ by
    by_cases hn : n ∈ F <;> simp [hn])

private theorem exists_mem_pair_of_mem_closure_charSeq {S : Set (Set ℕ)} {f : ℕ → ℝ}
    (hf : f ∈ closure (charSeq '' S)) {a b : ℕ} (ha : (1 : ℝ) / 2 < f a)
    (hb : (1 : ℝ) / 2 < f b) : ∃ G ∈ S, a ∈ G ∧ b ∈ G := by
  have hU : IsOpen ({g : ℕ → ℝ | (1 : ℝ) / 2 < g a} ∩ {g : ℕ → ℝ | (1 : ℝ) / 2 < g b}) :=
    (isOpen_Ioi.preimage (continuous_apply a)).inter (isOpen_Ioi.preimage (continuous_apply b))
  obtain ⟨_, hgU, G, hG, rfl⟩ := mem_closure_iff.1 hf _ hU ⟨ha, hb⟩
  have hmem {k : ℕ} (hk : (1 : ℝ) / 2 < charSeq G k) : k ∈ G := by
    by_contra hnk; rw [charSeq_apply_notMem hnk] at hk; norm_num at hk
  exact ⟨G, hG, hmem hgU.1, hmem hgU.2⟩

/-- A hereditary covering family `ℱ` is compact if and only if every element
of the pointwise closure of `{𝟙_F | F ∈ ℱ}` in `C(ℕ, ℝ)` is the characteristic function of a
finite subset of `ℕ`. -/
theorem isCompactFamily_iff_closure_finite_of_isHereditary {ℱ : CoveringFamily}
    (hH : IsHereditary ℱ) :
    IsCompactFamily ℱ ↔
      ∀ f ∈ closure (charContMap '' (ℱ : Set (Set ℕ))),
        ∃ F : Set ℕ, F.Finite ∧ f = charContMap F := by
  rw [isCompactFamily_iff_charSeq]
  have him := image_closure_charContMap (ℱ : Set (Set ℕ))
  constructor
  · intro hC f hf
    have hf' : contMapNatHomeo f ∈ closure (charSeq '' (ℱ : Set (Set ℕ))) := him ▸ ⟨f, hf, rfl⟩
    rw [hC.isClosed.closure_eq] at hf'
    obtain ⟨F, hF, hFeq⟩ := hf'
    exact ⟨F, ℱ.finite_of_mem hF,
      contMapNatHomeo.injective (by rw [contMapNatHomeo_charContMap, hFeq])⟩
  · intro hcl
    have hsub : closure (charSeq '' (ℱ : Set (Set ℕ))) ⊆ charSeq '' (ℱ : Set (Set ℕ)) := by
      intro g hg
      obtain ⟨f, hf, rfl⟩ := show g ∈ contMapNatHomeo '' _ from him.symm ▸ hg
      obtain ⟨F, hFfin, rfl⟩ := hcl f hf
      have hUopen : IsOpen (F.pi fun _ ↦ Set.Ioi ((1 : ℝ) / 2)) :=
        isOpen_set_pi hFfin fun _ _ ↦ isOpen_Ioi
      have hgU : contMapNatHomeo (charContMap F) ∈ F.pi fun _ ↦ Set.Ioi ((1 : ℝ) / 2) :=
        fun k hk ↦ by rw [contMapNatHomeo_charContMap, charSeq_apply_mem hk]; norm_num
      obtain ⟨_, hhU, G, hG, rfl⟩ := mem_closure_iff.1 hg _ hUopen hgU
      have hFG : F ⊆ G := fun k hk ↦ by
        by_contra hkG; have hlt := hhU k hk; rw [charSeq_apply_notMem hkG] at hlt; norm_num at hlt
      exact ⟨F, hH hG hFG, (contMapNatHomeo_charContMap F).symm⟩
    rw [Set.Subset.antisymm subset_closure hsub]
    exact isCompact_zeroOnePi.of_isClosed_subset isClosed_closure
      (closure_charSeq_subset_zeroOnePi (ℱ : Set (Set ℕ)))

/-- Sequence-space (`charSeq`) characterization of `IsCompactFamily ℱ` for a hereditary
covering family `ℱ`. -/
theorem isCompactFamily_iff_closure_charSeq_finite_of_isHereditary {ℱ : CoveringFamily}
    (hH : IsHereditary ℱ) :
    IsCompactFamily ℱ ↔
      ∀ f ∈ closure (charSeq '' (ℱ : Set (Set ℕ))), ∃ F : Set ℕ, F.Finite ∧ f = charSeq F := by
  rw [isCompactFamily_iff_closure_finite_of_isHereditary hH]
  have him := image_closure_charContMap (ℱ : Set (Set ℕ))
  constructor
  · intro h f hf
    obtain ⟨g, hg, rfl⟩ := show f ∈ contMapNatHomeo '' _ from him.symm ▸ hf
    obtain ⟨F, hF, rfl⟩ := h g hg
    exact ⟨F, hF, contMapNatHomeo_charContMap F⟩
  · intro h f hf
    obtain ⟨F, hF, hFeq⟩ := h (contMapNatHomeo f) (him ▸ ⟨f, hf, rfl⟩)
    exact ⟨F, hF, contMapNatHomeo.injective (by rw [contMapNatHomeo_charContMap, hFeq])⟩

/-- `atMostOneCover` is a compact covering family. -/
theorem isCompactFamily_atMostOneCover : IsCompactFamily atMostOneCover := by
  rw [isCompactFamily_iff_closure_charSeq_finite_of_isHereditary isHereditary_atMostOneCover]
  intro f hf
  have hf01 := closure_charSeq_subset_zeroOnePi (atMostOneCover : Set (Set ℕ)) hf
  let F : Set ℕ := {n | f n = 1}
  have hFeq : f = charSeq F := by
    ext n; rcases hf01 n trivial with h0 | h1
    · rw [h0, charSeq_apply_notMem (by simp [F, h0])]
    · simp only [Set.mem_singleton_iff] at h1; rw [h1, charSeq_apply_mem (by simp [F, h1])]
  have hFfin : F.Finite := by
    by_contra hinf
    change F.Infinite at hinf
    obtain ⟨a, ha⟩ := hinf.nonempty
    obtain ⟨b, hb⟩ := (hinf.sdiff (Set.finite_singleton a)).nonempty
    have hba : b ≠ a := fun h ↦ hb.2 (Set.mem_singleton_iff.2 h)
    have ha1 : f a = 1 := ha
    have hb1 : f b = 1 := hb.1
    obtain ⟨G, hG, haG, hbG⟩ := exists_mem_pair_of_mem_closure_charSeq hf
      (by rw [ha1]; norm_num) (by rw [hb1]; norm_num)
    have hcard : 2 ≤ G.ncard :=
      (Set.ncard_pair hba.symm).symm.trans_le
        (Set.ncard_le_ncard (Set.pair_subset haG hbG) (mem_atMostOneCover_iff.1 hG).1)
    have hle1 := (mem_atMostOneCover_iff.1 hG).2
    omega
  exact ⟨F, hFfin, hFeq⟩

/-- `strictSingletonCover` is not compact because `0 = 𝟙_∅` lies in its pointwise closure. -/
theorem not_isCompactFamily_strictSingletonCover : ¬ IsCompactFamily strictSingletonCover := by
  rw [isCompactFamily_iff_charSeq]
  intro hC
  have ht : Tendsto (fun n : ℕ ↦ charSeq {n}) atTop (𝓝 (0 : ℕ → ℝ)) :=
    tendsto_pi_nhds.2 fun k ↦ tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_gt_atTop k] with n hn
      have hk : k ∉ ({n} : Set ℕ) := Set.mem_singleton_iff.not.2 hn.ne
      rw [Pi.zero_apply, charSeq_apply_notMem hk]
  have h0cl : (0 : ℕ → ℝ) ∈ closure (charSeq '' (strictSingletonCover : Set (Set ℕ))) :=
    mem_closure_of_tendsto ht <| Eventually.of_forall fun n ↦
      ⟨{n}, mem_strictSingletonCover_iff.2 ⟨n, rfl⟩, rfl⟩
  rw [hC.isClosed.closure_eq] at h0cl
  obtain ⟨F, hF, hFeq⟩ := h0cl
  obtain ⟨n, rfl⟩ := mem_strictSingletonCover_iff.1 hF
  have h1 := congrFun hFeq n
  simp only [charSeq_apply_mem (Set.mem_singleton n), Pi.zero_apply] at h1
  norm_num at h1

/-- `finiteSetCover` is not compact because `constOne = 𝟙_ℕ` lies in its pointwise closure. -/
theorem not_isCompactFamily_finiteSetCover : ¬ IsCompactFamily finiteSetCover := by
  rw [isCompactFamily_iff_closure_charSeq_finite_of_isHereditary isHereditary_finiteSetCover]
  intro h
  have ht :
      Tendsto (fun n : ℕ ↦ charSeq (Finset.range n : Set ℕ)) atTop (𝓝 (fun _ : ℕ ↦ (1 : ℝ))) :=
    tendsto_pi_nhds.2 fun k ↦ tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_gt_atTop k] with n hn
      exact (charSeq_apply_mem (Finset.mem_coe.2 (Finset.mem_range.2 hn))).symm
  have hcl : (fun _ : ℕ ↦ (1 : ℝ)) ∈ closure (charSeq '' (finiteSetCover : Set (Set ℕ))) :=
    mem_closure_of_tendsto ht <| Eventually.of_forall fun n ↦
      ⟨(Finset.range n : Set ℕ), mem_finiteSetCover_iff.2 (Finset.range n).finite_toSet, rfl⟩
  obtain ⟨F, hFfin, hFeq⟩ := h _ hcl
  have huniv : F = Set.univ := Set.eq_univ_of_forall fun n ↦ by
    by_contra hn; have h1 := congrFun hFeq n; rw [charSeq_apply_notMem hn] at h1; norm_num at h1
  exact Set.infinite_univ (huniv ▸ hFfin)

/-- Non-hereditary covering family `pairZeroCover = {{0, n} | n ≥ 1}` of nonempty finite subsets
covering `ℕ` whose pointwise closure consists solely of characteristic functions of nonempty
finite sets (`{0}` or `{0, n}`), yet is not compact. -/
def pairZeroCover : CoveringFamily where
  carrier := {F : Set ℕ | ∃ n ≥ 1, F = ({0, n} : Set ℕ)}
  finite_mem' := by rintro _ ⟨n, _, rfl⟩; exact (Set.finite_singleton n).insert 0
  sUnion_eq_univ' := Set.eq_univ_of_forall fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk
    · exact ⟨{0, 1}, ⟨1, le_rfl, rfl⟩, Set.mem_insert 0 _⟩
    · exact ⟨{0, k}, ⟨k, Nat.pos_of_ne_zero hk, rfl⟩,
        Set.mem_insert_of_mem 0 (Set.mem_singleton k)⟩

@[simp]
theorem mem_pairZeroCover_iff {F : Set ℕ} :
    F ∈ pairZeroCover ↔ ∃ n ≥ 1, F = ({0, n} : Set ℕ) := Iff.rfl

/-- Every set in `pairZeroCover` is nonempty. -/
theorem nonempty_of_mem_pairZeroCover {F : Set ℕ} (hF : F ∈ pairZeroCover) : F.Nonempty := by
  obtain ⟨n, _, rfl⟩ := mem_pairZeroCover_iff.1 hF
  exact ⟨0, Set.mem_insert 0 _⟩

/-- Every element in the pointwise closure of `{𝟙_F | F ∈ pairZeroCover}` is `charContMap F` for
some finite nonempty `F ⊆ ℕ`. -/
theorem closure_pairZeroCover_finite_nonempty :
    ∀ f ∈ closure (charContMap '' (pairZeroCover : Set (Set ℕ))),
      ∃ F : Set ℕ, F.Finite ∧ F.Nonempty ∧ f = charContMap F := by
  have him := image_closure_charContMap (pairZeroCover : Set (Set ℕ))
  intro f hf
  have hf' : contMapNatHomeo f ∈ closure (charSeq '' (pairZeroCover : Set (Set ℕ))) :=
    him ▸ ⟨f, hf, rfl⟩
  have hf01 := closure_charSeq_subset_zeroOnePi (pairZeroCover : Set (Set ℕ)) hf'
  have hf0 : contMapNatHomeo f 0 = 1 :=
    ((isClosed_eq (continuous_apply 0) continuous_const).closure_subset_iff.2 <| by
      rintro _ ⟨_, hF, rfl⟩
      obtain ⟨_, _, rfl⟩ := mem_pairZeroCover_iff.1 hF
      exact charSeq_apply_mem (Set.mem_insert 0 _)) hf'
  by_cases hex : ∃ n ≥ 1, contMapNatHomeo f n = 1
  · obtain ⟨n, hn1, hfn⟩ := hex
    refine ⟨{0, n}, (Set.finite_singleton n).insert 0, ⟨0, Set.mem_insert 0 _⟩,
      contMapNatHomeo.injective ?_⟩
    ext k; rw [contMapNatHomeo_charContMap]
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [charSeq_apply_mem (Set.mem_insert 0 _)]; exact hf0
    · rcases eq_or_ne k n with rfl | hkn
      · rw [charSeq_apply_mem (Set.mem_insert_of_mem 0 (Set.mem_singleton _))]; exact hfn
      · have hfk : contMapNatHomeo f k ≠ 1 := fun hfk1 ↦ by
          obtain ⟨G, hG, hnG, hkG⟩ := exists_mem_pair_of_mem_closure_charSeq hf'
            (by rw [hfn]; norm_num) (by rw [hfk1]; norm_num)
          obtain ⟨m, _, rfl⟩ := mem_pairZeroCover_iff.1 hG
          rcases hnG with rfl | rfl
          · omega
          · rcases hkG with rfl | rfl <;> contradiction
        rw [charSeq_apply_notMem (by simp [hk0, hkn])]
        simpa using (hf01 k trivial).resolve_right hfk
  · push Not at hex
    refine ⟨{0}, Set.finite_singleton 0, ⟨0, Set.mem_singleton 0⟩, contMapNatHomeo.injective ?_⟩
    ext k; rw [contMapNatHomeo_charContMap]
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [charSeq_apply_mem (Set.mem_singleton 0)]; exact hf0
    · rw [charSeq_apply_notMem (Set.mem_singleton_iff.not.2 hk0)]
      simpa using (hf01 k trivial).resolve_right (hex k (Nat.pos_of_ne_zero hk0))

/-- `pairZeroCover` is not compact because `𝟙_{0}` lies in its pointwise closure outside it. -/
theorem not_isCompactFamily_pairZeroCover : ¬ IsCompactFamily pairZeroCover := by
  rw [isCompactFamily_iff_charSeq]
  intro hC
  have ht : Tendsto (fun n : ℕ ↦ charSeq {0, n + 1}) atTop (𝓝 (charSeq {0})) :=
    tendsto_pi_nhds.2 fun k ↦ tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_gt_atTop k] with n hn
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · have h1 : k ∉ ({0, n + 1} : Set ℕ) := by simp [hk0]; omega
        have h2 : k ∉ ({0} : Set ℕ) := Set.mem_singleton_iff.not.2 hk0
        rw [charSeq_apply_notMem h1, charSeq_apply_notMem h2]
  have hcl : charSeq {0} ∈ closure (charSeq '' (pairZeroCover : Set (Set ℕ))) :=
    mem_closure_of_tendsto ht <| Eventually.of_forall fun n ↦
      ⟨{0, n + 1}, mem_pairZeroCover_iff.2 ⟨n + 1, by omega, rfl⟩, rfl⟩
  rw [hC.isClosed.closure_eq] at hcl
  obtain ⟨F, hF, hFeq⟩ := hcl
  obtain ⟨n, hn1, rfl⟩ := mem_pairZeroCover_iff.1 hF
  have hval := congrFun hFeq n
  rw [charSeq_apply_mem (Set.mem_insert_of_mem 0 (Set.mem_singleton n)),
    charSeq_apply_notMem (Set.mem_singleton_iff.not.2 (by omega))] at hval
  norm_num at hval

end CoveringFamilies


end Papers.arxiv_2610_09810
