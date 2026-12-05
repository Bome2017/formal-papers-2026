module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Mafi, Rando Rasul Qadir, "On the
   Regularity of Dominant and Almost Complete Intersection Monomial Ideals", arXiv:2606.08009,
   https://arxiv.org/abs/2606.08009. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.GradedResolution.MinimalResolution
public import Papers.arxiv_2606_08009.SimplicialResolutions

import PaperLib.RingTheory.GradedResolution.PolynomialBetti

/-!
# Scarf Complex, Minimal Scarf Resolutions, and ACI Betti Numbers

Over `MvPolynomial V k`, this module develops the Scarf simplicial complex of a monomial generating
tuple, constructs the minimal Scarf graded free resolution for dominant and semidominant monomial
ideals together with its embedding into the Taylor resolution and its graded Betti-number formula,
and establishes the total Betti-number formulas of Remark 1.4 and the minimal graded free
resolutions of Proposition 1.5 for almost complete intersection (ACI) monomial ideals.

## Main declarations

- `Papers.arxiv_2606_08009.IsScarfFace`, `Papers.arxiv_2606_08009.isScarfFace_empty`,
  `Papers.arxiv_2606_08009.IsScarfFace.mono`,
  `Papers.arxiv_2606_08009.IsScarfFace.isLyubeznikFace`,
  `Papers.arxiv_2606_08009.isScarfFace_of_isDominantExponentSet`,
  `Papers.arxiv_2606_08009.isScarfFace_iff_not_le_sup_erase_of_isSemidominant`,
  `Papers.arxiv_2606_08009.isScarfFace_of_aci_not_le_sup`,
  `Papers.arxiv_2606_08009.isScarfFace_iff_not_subset_of_minimalLcm`: the Scarf simplicial
  complex, downward closure, subcomplex inclusion into Lyubeznik faces, and dominant/semidominant
  and ACI face characterizations.
- `Papers.arxiv_2606_08009.ScarfFaceIdx`, `Papers.arxiv_2606_08009.scarfResolution`,
  `Papers.arxiv_2606_08009.scarfResolutionTermIsoFree`,
  `Papers.arxiv_2606_08009.isMinimal_scarfResolution`,
  `Papers.arxiv_2606_08009.scarfInclusion`, `Papers.arxiv_2606_08009.scarfInclusion_injective`,
  `Papers.arxiv_2606_08009.polyBetti_quotient_eq_card_scarfFaces`: minimal Scarf graded free
  resolution of dominant and semidominant monomial ideals, basis inclusion into the Taylor
  resolution, and graded Betti-number face-counting formula.
- `Papers.arxiv_2606_08009.finsum_polyBetti_quotient_of_aci_dominant`,
  `Papers.arxiv_2606_08009.finsum_polyBetti_quotient_of_aci_minimalLcm`,
  `Papers.arxiv_2606_08009.finsum_polyBetti_quotient_of_aci_minimalLcm_of_lt`,
  `Papers.arxiv_2606_08009.finsum_polyBetti_quotient_of_aci_minimalLcm_of_le`: Remark 1.4 total
  Betti-number formulas for dominant and semidominant ACI monomial ideals.
- `Papers.arxiv_2606_08009.aciDominantMinimalResolution`,
  `Papers.arxiv_2606_08009.isMinimal_aciDominantMinimalResolution`,
  `Papers.arxiv_2606_08009.aciDominantMinimalResolutionTermIsoFree`,
  `Papers.arxiv_2606_08009.subsingleton_aciDominantMinimalResolution_of_gt`,
  `Papers.arxiv_2606_08009.ACISemidominantFaceIdx`,
  `Papers.arxiv_2606_08009.aciSemidominantMinimalResolution`,
  `Papers.arxiv_2606_08009.isMinimal_aciSemidominantMinimalResolution`,
  `Papers.arxiv_2606_08009.aciSemidominantMinimalResolutionTermIsoFree`,
  `Papers.arxiv_2606_08009.subsingleton_aciSemidominantMinimalResolution_of_gt`: Proposition 1.5
  minimal graded free resolutions for dominant and semidominant ACI monomial ideals.

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2606.08009`, Section 1,
lines 135–170):
- Scarf complex and Alesandroni's minimality theorem (lines 135–136): `IsScarfFace`,
  `scarfResolution`, `scarfResolutionTermIsoFree`, `isMinimal_scarfResolution`, `scarfInclusion`,
  `polyBetti_quotient_eq_card_scarfFaces`.
- Remark 1.4 (`\label{remark1.4}`, lines 153–162): `isScarfFace_of_aci_not_le_sup`,
  `isScarfFace_iff_not_subset_of_minimalLcm`, `finsum_polyBetti_quotient_of_aci_dominant`,
  `finsum_polyBetti_quotient_of_aci_minimalLcm`,
  `finsum_polyBetti_quotient_of_aci_minimalLcm_of_lt`,
  `finsum_polyBetti_quotient_of_aci_minimalLcm_of_le`.
- Proposition 1.5 (lines 164–170): `aciDominantMinimalResolution`,
  `isMinimal_aciDominantMinimalResolution`, `aciDominantMinimalResolutionTermIsoFree`,
  `subsingleton_aciDominantMinimalResolution_of_gt`, `aciSemidominantMinimalResolution`,
  `isMinimal_aciSemidominantMinimalResolution`, `aciSemidominantMinimalResolutionTermIsoFree`,
  `subsingleton_aciSemidominantMinimalResolution_of_gt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_08009

open scoped BigOperators DirectSum
open CategoryTheory

/-! ### 1. The Scarf Simplicial Complex and Face Characterizations -/

section ScarfComplex

private lemma finset_sup_apply_finsupp {ι V : Type*} (s : Finset ι) (f : ι → V →₀ ℕ) (v : V) :
    (s.sup f) v = s.sup fun i ↦ f i v := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ _ ih => simp only [Finset.sup_insert, Finsupp.sup_apply, ih]

/-- Scarf face condition on `σ : Finset (Fin m)` for `u : Fin m → V →₀ ℕ`: `σ` is the unique
subset of `Fin m` with least common multiple exponent `σ.sup u`. -/
@[expose] def IsScarfFace {V : Type*} {m : ℕ} (u : Fin m → V →₀ ℕ)
    (σ : Finset (Fin m)) : Prop :=
  ∀ τ : Finset (Fin m), τ.sup u = σ.sup u → τ = σ

lemma isScarfFace_def {V : Type*} {m : ℕ} (u : Fin m → V →₀ ℕ) (σ : Finset (Fin m)) :
    IsScarfFace u σ = (∀ τ : Finset (Fin m), τ.sup u = σ.sup u → τ = σ) := rfl

@[simp, grind =] lemma isScarfFace_iff {V : Type*} {m : ℕ} {u : Fin m → V →₀ ℕ}
    {σ : Finset (Fin m)} :
    IsScarfFace u σ ↔ ∀ τ : Finset (Fin m), τ.sup u = σ.sup u → τ = σ := Iff.rfl

/-- When every generator `u r` is nonzero, the empty face `∅` is a Scarf face. -/
theorem isScarfFace_empty {V : Type*} {m : ℕ} {u : Fin m → V →₀ ℕ}
    (hu0 : ∀ r : Fin m, u r ≠ 0) : IsScarfFace u ∅ := by
  intro τ hτ
  rw [Finset.sup_empty, bot_eq_zero] at hτ
  by_contra hne
  obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  exact hu0 r (le_bot_iff.mp ((Finset.le_sup (f := u) hr).trans_eq hτ))

/-- `IsScarfFace u` is downward closed with respect to subset inclusion. -/
theorem IsScarfFace.mono {V : Type*} {m : ℕ} {u : Fin m → V →₀ ℕ} {σ τ : Finset (Fin m)}
    (hτσ : τ ⊆ σ) (hσ : IsScarfFace u σ) : IsScarfFace u τ := by
  intro ρ hρ
  have hunion : (ρ ∪ (σ \ τ)).sup u = σ.sup u := by
    rw [Finset.sup_union, hρ, ← Finset.sup_union, Finset.union_sdiff_of_subset hτσ]
  have heq : ρ ∪ (σ \ τ) = σ := hσ (ρ ∪ (σ \ τ)) hunion
  ext a
  refine ⟨fun haρ ↦ by_contra fun haτ ↦ ?_, fun haτ ↦ ?_⟩
  · have haσ : a ∈ σ := heq ▸ Finset.mem_union_left _ haρ
    have hτ_er : τ ⊆ σ.erase a := Finset.subset_erase.mpr ⟨hτσ, haτ⟩
    have her_sup : (σ.erase a).sup u = σ.sup u := by
      conv_rhs => rw [← Finset.insert_erase haσ]
      rw [Finset.sup_insert]
      symm
      exact sup_eq_right.mpr
        ((Finset.le_sup (f := u) haρ).trans (hρ.trans_le (Finset.sup_mono hτ_er)))
    exact Finset.notMem_erase a σ ((hσ (σ.erase a) her_sup).symm ▸ haσ)
  · have haσ : a ∈ ρ ∪ (σ \ τ) := heq.symm ▸ hτσ haτ
    exact (Finset.mem_union.mp haσ).resolve_right fun h ↦ (Finset.mem_sdiff.mp h).2 haτ

/-- Removing any vertex `a ∈ σ` from a Scarf face `σ` strictly decreases its LCM exponent. -/
theorem IsScarfFace.sup_erase_ne {V : Type*} {m : ℕ} {u : Fin m → V →₀ ℕ}
    {σ : Finset (Fin m)} (hσ : IsScarfFace u σ) {a : Fin m} (ha : a ∈ σ) :
    (σ.erase a).sup u ≠ σ.sup u :=
  fun heq ↦ Finset.notMem_erase a σ ((hσ (σ.erase a) heq).symm ▸ ha)

/-- For any vertex `r ∉ σ` outside a Scarf face `σ`, `u r` does not divide `σ.sup u`. -/
theorem IsScarfFace.not_le_sup_of_notMem {V : Type*} {m : ℕ} {u : Fin m → V →₀ ℕ}
    {σ : Finset (Fin m)} (hσ : IsScarfFace u σ) {r : Fin m} (hr : r ∉ σ) :
    ¬ (u r ≤ σ.sup u) := by
  intro hle
  have hins : (insert r σ).sup u = σ.sup u := by
    rw [Finset.sup_insert, sup_eq_right.mpr hle]
  exact hr ((hσ (insert r σ) hins) ▸ Finset.mem_insert_self r σ)

/-- For any Scarf face `σ` and any `r : Fin m`, `u r` does not divide `(σ.erase r).sup u`. -/
theorem IsScarfFace.not_le_sup_erase {V : Type*} {m : ℕ} {u : Fin m → V →₀ ℕ}
    {σ : Finset (Fin m)} (hσ : IsScarfFace u σ) (r : Fin m) :
    ¬ (u r ≤ (σ.erase r).sup u) := by
  by_cases hr : r ∈ σ
  · intro hle
    have her : (σ.erase r).sup u = σ.sup u := by
      conv_rhs => rw [← Finset.insert_erase hr]
      rw [Finset.sup_insert, sup_eq_right.mpr hle]
    exact hσ.sup_erase_ne hr her
  · rw [Finset.erase_eq_of_notMem hr]
    exact hσ.not_le_sup_of_notMem hr

/-- Every Scarf face is a Lyubeznik face (for any ordering of the generators). -/
theorem IsScarfFace.isLyubeznikFace {V : Type*} {m : ℕ} {u : Fin m → V →₀ ℕ}
    {σ : Finset (Fin m)} (hσ : IsScarfFace u σ) : IsLyubeznikFace u σ := by
  intro a _ r hra hle
  have hsub : σ.filter (a ≤ ·) ⊆ σ.erase r := fun b hb ↦
    Finset.mem_erase.mpr
      ⟨(hra.trans_le (Finset.mem_filter.mp hb).2).ne', (Finset.mem_filter.mp hb).1⟩
  exact hσ.not_le_sup_erase r (hle.trans (Finset.sup_mono hsub))

private lemma mem_of_sup_eq_of_isDominantIn {V : Type*} {m : ℕ} {u : Fin m → V →₀ ℕ}
    (hinj : Function.Injective u) {a : Fin m} (hdom : IsDominantIn (Set.range u) (u a))
    {σ τ : Finset (Fin m)} (hsup : τ.sup u = σ.sup u) (haσ : a ∈ σ) : a ∈ τ := by
  obtain ⟨x, hx_supp, hx_lt⟩ := hdom
  by_contra haτ
  have hpos : 0 < u a x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx_supp)
  have hlt : τ.sup (fun b ↦ u b x) < u a x :=
    (Finset.sup_lt_iff hpos).mpr fun b hb ↦
      hx_lt (u b) ⟨b, rfl⟩ (hinj.ne fun hba ↦ haτ (hba ▸ hb))
  have hle : u a x ≤ σ.sup (fun b ↦ u b x) := Finset.le_sup (f := fun b ↦ u b x) haσ
  rw [← finset_sup_apply_finsupp, hsup, finset_sup_apply_finsupp] at hlt
  omega

private lemma mem_iff_of_sup_eq_of_isDominantIn {V : Type*} {m : ℕ} {u : Fin m → V →₀ ℕ}
    (hinj : Function.Injective u) {a : Fin m} (hdom : IsDominantIn (Set.range u) (u a))
    {σ τ : Finset (Fin m)} (hsup : τ.sup u = σ.sup u) : a ∈ τ ↔ a ∈ σ :=
  ⟨mem_of_sup_eq_of_isDominantIn hinj hdom hsup.symm,
    mem_of_sup_eq_of_isDominantIn hinj hdom hsup⟩

/-- For an injective dominant generator tuple `u`, every subset `σ : Finset (Fin m)` is a Scarf
face. -/
theorem isScarfFace_of_isDominantExponentSet {V : Type*} {m : ℕ} {u : Fin m → V →₀ ℕ}
    (hinj : Function.Injective u) (hdom : IsDominantExponentSet (Set.range u))
    (σ : Finset (Fin m)) : IsScarfFace u σ := fun τ hτ ↦ by
  ext a; exact mem_iff_of_sup_eq_of_isDominantIn hinj (hdom (u a) ⟨a, rfl⟩) hτ

/-- For an injective generator tuple `u` where every element except possibly `u r₀` is dominant
in `Set.range u`, `σ` is a Scarf face iff `u r₀` does not divide `(σ.erase r₀).sup u`. -/
theorem isScarfFace_iff_not_le_sup_erase_of_isSemidominant {V : Type*} {m : ℕ}
    {u : Fin m → V →₀ ℕ} (hinj : Function.Injective u) (r₀ : Fin m)
    (hdom_other : ∀ a : Fin m, a ≠ r₀ → IsDominantIn (Set.range u) (u a))
    (σ : Finset (Fin m)) :
    IsScarfFace u σ ↔ ¬ (u r₀ ≤ (σ.erase r₀).sup u) := by
  refine ⟨fun hσ ↦ hσ.not_le_sup_erase r₀, fun hnot τ hτ ↦ ?_⟩
  have hmem : ∀ a : Fin m, a ≠ r₀ → (a ∈ τ ↔ a ∈ σ) :=
    fun a ha ↦ mem_iff_of_sup_eq_of_isDominantIn hinj (hdom_other a ha) hτ
  have her_eq : τ.erase r₀ = σ.erase r₀ := by
    ext a
    simp only [Finset.mem_erase]
    exact and_congr_right fun ha ↦ hmem a ha
  ext a
  by_cases ha : a = r₀
  · subst ha
    refine ⟨fun haτ ↦ by_contra fun haσ ↦ hnot ?_, fun haσ ↦ by_contra fun haτ ↦ hnot ?_⟩
    · rw [Finset.erase_eq_of_notMem haσ, ← hτ]
      exact Finset.le_sup (f := u) haτ
    · rw [← her_eq, Finset.erase_eq_of_notMem haτ]
      exact (Finset.le_sup (f := u) haσ).trans_eq hτ.symm
  · exact hmem a ha

private lemma isScarfFace_cone {V : Type*} {m : ℕ} (u : Fin m → V →₀ ℕ)
    (hinj : Function.Injective u)
    (hdom_or_semi : IsDominantExponentSet (Set.range u) ∨
      IsSemidominantExponentSet (Set.range u))
    (α : V →₀ ℕ) (hne : (Finset.univ.filter fun r : Fin m ↦ u r ≤ α).Nonempty) :
    ∃ a₀ ∈ Finset.univ.filter (fun r : Fin m ↦ u r ≤ α),
      ∀ σ ⊆ Finset.univ.filter (fun r : Fin m ↦ u r ≤ α),
        IsScarfFace u σ ↔ IsScarfFace u (insert a₀ σ) := by
  let S := Finset.univ.filter fun r : Fin m ↦ u r ≤ α
  rcases hdom_or_semi with hdom | hsemi
  · refine ⟨S.min' hne, Finset.min'_mem S hne, fun σ _ ↦ ?_⟩
    exact ⟨fun _ ↦ isScarfFace_of_isDominantExponentSet hinj hdom _,
      fun _ ↦ isScarfFace_of_isDominantExponentSet hinj hdom _⟩
  · obtain ⟨_, ⟨r₀, rfl⟩, _, _, hall⟩ := hsemi
    have hdom_other : ∀ a : Fin m, a ≠ r₀ → IsDominantIn (Set.range u) (u a) :=
      fun a ha ↦ hall (u a) ⟨a, rfl⟩ (hinj.ne ha)
    by_cases hr₀ : r₀ ∈ S
    · refine ⟨r₀, hr₀, fun σ _ ↦ ?_⟩
      rw [isScarfFace_iff_not_le_sup_erase_of_isSemidominant hinj r₀ hdom_other,
        isScarfFace_iff_not_le_sup_erase_of_isSemidominant hinj r₀ hdom_other]
      have her : (insert r₀ σ).erase r₀ = σ.erase r₀ := by
        ext x; simp only [Finset.mem_erase, Finset.mem_insert]; tauto
      rw [her]
    · have hr₀_nle : ¬ (u r₀ ≤ α) := fun hle ↦
        hr₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hle⟩)
      let a₀ := S.min' hne
      have ha₀ : a₀ ∈ S := Finset.min'_mem S hne
      refine ⟨a₀, ha₀, fun σ hσS ↦ ?_⟩
      have hσ_scarf : IsScarfFace u σ := by
        rw [isScarfFace_iff_not_le_sup_erase_of_isSemidominant hinj r₀ hdom_other]
        refine fun hle ↦ hr₀_nle (hle.trans ((Finset.sup_mono (Finset.erase_subset r₀ σ)).trans ?_))
        exact Finset.sup_le fun b hb ↦ (Finset.mem_filter.mp (hσS hb)).2
      have hins_scarf : IsScarfFace u (insert a₀ σ) := by
        rw [isScarfFace_iff_not_le_sup_erase_of_isSemidominant hinj r₀ hdom_other]
        refine fun hle ↦ hr₀_nle (hle.trans ((Finset.sup_mono
          (Finset.erase_subset r₀ (insert a₀ σ))).trans ?_))
        exact Finset.sup_le fun b hb ↦ (Finset.mem_filter.mp ((Finset.insert_subset_iff.mpr
          ⟨ha₀, hσS⟩) hb)).2
      exact ⟨fun _ ↦ hins_scarf, fun _ ↦ hσ_scarf⟩

/-- Every element in a dominant or semidominant exponent tuple is nonzero. -/
theorem ne_zero_of_isDominantOrSemidominant {V : Type*} {m : ℕ} {u : Fin m → V →₀ ℕ}
    (h : IsDominantExponentSet (Set.range u) ∨ IsSemidominantExponentSet (Set.range u))
    (r : Fin m) : u r ≠ 0 := fun hr0 ↦
  h.elim (fun hdom ↦ hdom.zero_notMem ⟨r, hr0⟩) (fun hsemi ↦ hsemi.zero_notMem ⟨r, hr0⟩)

/-- **Remark 1.4 (Case 1, dominant ACI Scarf faces):** if `u : Fin (q + 1) → V →₀ ℕ` is an ACI
generator tuple and `u (Fin.last q)` does not divide the LCM of the first `q` generators, then
every subset `σ : Finset (Fin (q + 1))` is a Scarf face. -/
theorem isScarfFace_of_aci_not_le_sup {V k : Type*} [CommRing k]
    {I : Ideal (MvPolynomial V k)} {q : ℕ} {u : Fin (q + 1) → V →₀ ℕ}
    (hu : IsACIGeneratorTuple k I u)
    (hnot : ¬ (u (Fin.last q) ≤ Finset.univ.sup (u ∘ Fin.castSucc)))
    (σ : Finset (Fin (q + 1))) : IsScarfFace u σ := by
  have hdom : IsDominantExponentSet (Set.range u) := by
    rw [hu.range_eq]
    exact (hu.isDominantMonomialIdeal_of_not_le_sup hnot).isDominantExponentSet
  exact isScarfFace_of_isDominantExponentSet hu.injective hdom σ

/-- **Remark 1.4 (Case 2, semidominant ACI Scarf faces):** if `u : Fin (q + 1) → V →₀ ℕ` is an
ACI generator tuple in minimal-LCM-divisible form of length `s`, then `σ` is a Scarf face iff `σ`
does not contain `{j.castSucc | j : Fin q, j.1 < s}`. -/
theorem isScarfFace_iff_not_subset_of_minimalLcm {V k : Type*} [CommRing k]
    {I : Ideal (MvPolynomial V k)} {q s : ℕ} {u : Fin (q + 1) → V →₀ ℕ}
    (hu : IsACIGeneratorTuple k I u) (hm : IsMinimalLcmDivisibleACITuple u s)
    (σ : Finset (Fin (q + 1))) :
    IsScarfFace u σ ↔
      ¬ ((Finset.univ.filter fun j : Fin q ↦ j.1 < s).map
        (Fin.castSuccEmb : Fin q ↪ Fin (q + 1)) ⊆ σ) := by
  have hdom_other : ∀ a : Fin (q + 1), a ≠ Fin.last q → IsDominantIn (Set.range u) (u a) := by
    intro a ha
    rcases Fin.eq_castSucc_or_eq_last a with ⟨j, rfl⟩ | rfl
    · exact hu.isDominantIn_castSucc j
    · exact absurd rfl ha
  rw [isScarfFace_iff_not_le_sup_erase_of_isSemidominant hu.injective (Fin.last q) hdom_other]
  refine not_congr ⟨fun hle x hx ↦ ?_, fun hsub ↦ ?_⟩
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hx
    have hj_lt : j.1 < s := (Finset.mem_filter.mp hj).2
    by_contra hj_not
    obtain ⟨v, hvj, hvlast⟩ :=
      Finset.not_disjoint_iff.mp ((hu.lt_iff_not_disjoint_support hm j).mp hj_lt)
    have hpos : 1 ≤ u (Fin.last q) v :=
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hvlast)
    have hle_v := hle v
    rw [finset_sup_apply_finsupp] at hle_v
    have hzero : ((σ.erase (Fin.last q)).sup fun r ↦ u r v) = 0 := by
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun r hr ↦ ?_)
      rcases Fin.eq_castSucc_or_eq_last r with ⟨i, rfl⟩ | rfl
      · have hij : i ≠ j := fun h ↦ hj_not (h ▸ (Finset.mem_erase.mp hr).2)
        exact Nat.le_of_eq (Finsupp.notMem_support_iff.mp
          (Finset.disjoint_left.mp (hu.pairwise_disjoint_support hij.symm) hvj))
      · exact absurd rfl (Finset.mem_erase.mp hr).1
    omega
  · have hsub_er :
        (Finset.univ.filter fun j : Fin q ↦ j.1 < s).map
          (Fin.castSuccEmb : Fin q ↪ Fin (q + 1)) ⊆ σ.erase (Fin.last q) := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last j, hsub hx⟩
    have hsup_eq : ((Finset.univ.filter fun j : Fin q ↦ j.1 < s).map
        (Fin.castSuccEmb : Fin q ↪ Fin (q + 1))).sup u =
        (Finset.univ.filter fun j : Fin q ↦ j.1 < s).sup (u ∘ Fin.castSucc) := by
      rw [Finset.sup_map]; rfl
    exact ((isMinimalLcmDivisibleACITuple_iff_sup hu.injective).mp hm).2.2.1.trans
      (hsup_eq ▸ Finset.sup_mono hsub_er)

/-- Elementwise form of `isScarfFace_iff_not_subset_of_minimalLcm`: `σ` is a Scarf face iff there
exists `j : Fin q` with `j.1 < s` such that `j.castSucc ∉ σ`. -/
theorem isScarfFace_iff_exists_notMem_of_minimalLcm {V k : Type*} [CommRing k]
    {I : Ideal (MvPolynomial V k)} {q s : ℕ} {u : Fin (q + 1) → V →₀ ℕ}
    (hu : IsACIGeneratorTuple k I u) (hm : IsMinimalLcmDivisibleACITuple u s)
    (σ : Finset (Fin (q + 1))) :
    IsScarfFace u σ ↔ ∃ j : Fin q, j.1 < s ∧ j.castSucc ∉ σ := by
  rw [isScarfFace_iff_not_subset_of_minimalLcm hu hm, Finset.not_subset]
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.coe_castSuccEmb, exists_exists_and_eq_and]

end ScarfComplex

/-! ### 2. Minimal Scarf Free Resolution and Subcomplex Inclusion -/

section Builder
universe u
variable (V k : Type u) [CommRing k]
attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

private lemma subsingleton_directSum_of_isEmpty {ι : Type*} [IsEmpty ι] {R : Type*}
    [AddCommMonoid R] : Subsingleton (DirectSum ι fun _ ↦ R) :=
  subsingleton_of_forall_eq 0 fun x ↦ by
    induction x using DirectSum.induction_on with
    | zero => rfl
    | add _ _ hx hy => rw [hx, hy, add_zero]
    | of i _ => exact IsEmpty.elim ‹IsEmpty ι› i

private lemma subsingleton_of_iso_free_isEmpty
    {X : TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k)}
    {ι : Type u} [IsEmpty ι] {d : ι → ℤ}
    (e : X ≅ TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k) d) :
    Subsingleton X := by
  have _ : Subsingleton (TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k) d) :=
    subsingleton_directSum_of_isEmpty
  exact ((TauCeti.GradedModuleCat.isIso_iff_bijective e.hom).mp inferInstance).1.subsingleton

private noncomputable def freeReindexIso {I₁ I₂ : Type u} (e : I₁ ≃ I₂)
    (d₁ : I₁ → ℤ) (d₂ : I₂ → ℤ) (hd : ∀ i : I₁, d₂ (e i) = d₁ i) :
    TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k) d₁ ≅
      TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k) d₂ where
  hom := TauCeti.GradedModuleCat.freeLift fun i ↦
    ⟨TauCeti.GradedModuleCat.freeGenerator (e i),
      (hd i) ▸ TauCeti.GradedModuleCat.freeGenerator_mem_free_piece (e i)⟩
  inv := TauCeti.GradedModuleCat.freeLift fun j ↦
    ⟨TauCeti.GradedModuleCat.freeGenerator (e.symm j), by
      have h := hd (e.symm j)
      rw [e.apply_symm_apply] at h
      exact h.symm ▸ TauCeti.GradedModuleCat.freeGenerator_mem_free_piece (e.symm j)⟩
  hom_inv_id := by
    apply TauCeti.GradedModuleCat.free_hom_ext
    intro i
    rw [TauCeti.GradedModuleCat.hom_comp, LinearMap.comp_apply,
      TauCeti.GradedModuleCat.freeLift_generator]
    dsimp only
    rw [TauCeti.GradedModuleCat.freeLift_generator]
    dsimp only
    rw [Equiv.symm_apply_apply]
    rfl
  inv_hom_id := by
    apply TauCeti.GradedModuleCat.free_hom_ext
    intro j
    rw [TauCeti.GradedModuleCat.hom_comp, LinearMap.comp_apply,
      TauCeti.GradedModuleCat.freeLift_generator]
    dsimp only
    rw [TauCeti.GradedModuleCat.freeLift_generator]
    dsimp only
    rw [Equiv.apply_symm_apply]
    rfl

/-- Index type of `n`-element Scarf faces of `u : Fin m → V →₀ ℕ` lifted to `Type u`. -/
abbrev ScarfFaceIdx {V : Type u} {m : ℕ} (u : Fin m → V →₀ ℕ) (n : ℕ) : Type u :=
  ULift.{u} {σ : Finset (Fin m) // IsScarfFace u σ ∧ σ.card = n}

/-- **Scarf free resolution** of `MvPolynomial V k ⧸ I` associated to a dominant or semidominant
monomial generating tuple `u : Fin m → V →₀ ℕ` with `I = Ideal.span (Set.range (monomial (u ·) 1))`.
-/
noncomputable def scarfResolution {m : ℕ} (u : Fin m → V →₀ ℕ)
    (hinj : Function.Injective u) (hu0 : ∀ r : Fin m, u r ≠ 0)
    (hdom_or_semi : IsDominantExponentSet (Set.range u) ∨
      IsSemidominantExponentSet (Set.range u))
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (hspan : I = Ideal.span (Set.range fun r : Fin m ↦ MvPolynomial.monomial (u r) (1 : k))) :
    TauCeti.GradedProjectiveResolution.{u, u, u, u} (TauCeti.mvPolynomialGrade V k)
      (TauCeti.quotientIdealObj V k I hI).grading :=
  simplicialSubcomplexResolution V k u (IsScarfFace u) (isScarfFace_empty hu0)
    (fun _ _ hτσ hσ ↦ hσ.mono hτσ) (isScarfFace_cone u hinj hdom_or_semi)
    (ScarfFaceIdx u) (fun _ ↦ Equiv.ulift) hI hspan

/-- Graded isomorphism identifying the `n`-th resolving term of `scarfResolution` with the graded
free module on `ScarfFaceIdx u n` with basis degrees `((s.down.1.sup u).degree : ℤ)`. -/
noncomputable def scarfResolutionTermIsoFree {m : ℕ} (u : Fin m → V →₀ ℕ)
    (hinj : Function.Injective u) (hu0 : ∀ r : Fin m, u r ≠ 0)
    (hdom_or_semi : IsDominantExponentSet (Set.range u) ∨
      IsSemidominantExponentSet (Set.range u))
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (hspan : I = Ideal.span (Set.range fun r : Fin m ↦ MvPolynomial.monomial (u r) (1 : k)))
    (n : ℕ) :
    (scarfResolution V k u hinj hu0 hdom_or_semi hI hspan).termObj n ≅
      TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k)
        (fun s : ScarfFaceIdx u n ↦ ((s.down.1.sup u).degree : ℤ)) :=
  simplicialSubcomplexTermIsoFree V k u (IsScarfFace u) (isScarfFace_empty hu0)
    (fun _ _ hτσ hσ ↦ hσ.mono hτσ) (isScarfFace_cone u hinj hdom_or_semi)
    (ScarfFaceIdx u) (fun _ ↦ Equiv.ulift) hI hspan n

/-- **Alesandroni's theorem:** for any dominant or semidominant monomial generating tuple `u`, the
Scarf resolution `scarfResolution` is a minimal graded free resolution of `MvPolynomial V k ⧸ I`.
-/
theorem isMinimal_scarfResolution {m : ℕ} (u : Fin m → V →₀ ℕ)
    (hinj : Function.Injective u) (hu0 : ∀ r : Fin m, u r ≠ 0)
    (hdom_or_semi : IsDominantExponentSet (Set.range u) ∨
      IsSemidominantExponentSet (Set.range u))
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (hspan : I = Ideal.span (Set.range fun r : Fin m ↦ MvPolynomial.monomial (u r) (1 : k))) :
    (scarfResolution V k u hinj hu0 hdom_or_semi hI hspan).IsMinimal :=
  isMinimal_simplicialSubcomplexResolution V k u (IsScarfFace u) (isScarfFace_empty hu0)
    (fun _ _ hτσ hσ ↦ hσ.mono hτσ) (isScarfFace_cone u hinj hdom_or_semi)
    (ScarfFaceIdx u) (fun _ ↦ Equiv.ulift) hI hspan
    (fun _ hσ _ ha ↦ hσ.sup_erase_ne ha)

/-- Degree-zero homogeneous basis-inclusion morphism embedding the `n`-th term of
`scarfResolution` into the `n`-th term of `taylorResolution`. -/
noncomputable def scarfInclusion {m : ℕ} (u : Fin m → V →₀ ℕ)
    (hinj : Function.Injective u) (hu0 : ∀ r : Fin m, u r ≠ 0)
    (hdom_or_semi : IsDominantExponentSet (Set.range u) ∨
      IsSemidominantExponentSet (Set.range u))
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (hspan : I = Ideal.span (Set.range fun r : Fin m ↦ MvPolynomial.monomial (u r) (1 : k)))
    (n : ℕ) :
    (scarfResolution V k u hinj hu0 hdom_or_semi hI hspan).termObj n ⟶
      (taylorResolution V k u hI hspan).termObj n :=
  (scarfResolutionTermIsoFree V k u hinj hu0 hdom_or_semi hI hspan n).hom ≫
    simplicialFreeInclusion V k u (IsScarfFace u) n ≫
    (taylorResolutionTermIsoFree V k u hI hspan n).inv

/-- Each termwise inclusion `scarfInclusion` into `taylorResolution` is injective. -/
theorem scarfInclusion_injective {m : ℕ} (u : Fin m → V →₀ ℕ)
    (hinj : Function.Injective u) (hu0 : ∀ r : Fin m, u r ≠ 0)
    (hdom_or_semi : IsDominantExponentSet (Set.range u) ∨
      IsSemidominantExponentSet (Set.range u))
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (hspan : I = Ideal.span (Set.range fun r : Fin m ↦ MvPolynomial.monomial (u r) (1 : k)))
    (n : ℕ) :
    Function.Injective (scarfInclusion V k u hinj hu0 hdom_or_semi hI hspan n).hom := by
  have h1 : Function.Injective
      (scarfResolutionTermIsoFree V k u hinj hu0 hdom_or_semi hI hspan n).hom.hom :=
    ((TauCeti.GradedModuleCat.isIso_iff_bijective _).mp inferInstance).1
  have h2 : Function.Injective (simplicialFreeInclusion V k u (IsScarfFace u) n).hom :=
    simplicialFreeInclusion_injective V k u (IsScarfFace u) n
  have h3 : Function.Injective (taylorResolutionTermIsoFree V k u hI hspan n).inv.hom :=
    ((TauCeti.GradedModuleCat.isIso_iff_bijective _).mp inferInstance).1
  exact h3.comp (h2.comp h1)

/-- For `m < n`, the `n`-th term of `taylorResolution` is `Subsingleton` (`0`). -/
theorem subsingleton_taylorResolution_of_gt {m : ℕ} (u : Fin m → V →₀ ℕ)
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (hspan : I = Ideal.span (Set.range fun r : Fin m ↦ MvPolynomial.monomial (u r) (1 : k)))
    {n : ℕ} (hn : m < n) :
    Subsingleton ((taylorResolution V k u hI hspan).termObj n) := by
  have _ : IsEmpty (TaylorFaceIdx.{u} m n) := ⟨fun t ↦ by
    have hle := Finset.card_le_univ t.down.1
    rw [Fintype.card_fin, t.down.2] at hle
    omega⟩
  exact subsingleton_of_iso_free_isEmpty V k (taylorResolutionTermIsoFree V k u hI hspan n)

/-- For `m < n`, the `n`-th term of `scarfResolution` is `Subsingleton` (`0`). -/
theorem subsingleton_scarfResolution_of_gt {m : ℕ} (u : Fin m → V →₀ ℕ)
    (hinj : Function.Injective u) (hu0 : ∀ r : Fin m, u r ≠ 0)
    (hdom_or_semi : IsDominantExponentSet (Set.range u) ∨
      IsSemidominantExponentSet (Set.range u))
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (hspan : I = Ideal.span (Set.range fun r : Fin m ↦ MvPolynomial.monomial (u r) (1 : k)))
    {n : ℕ} (hn : m < n) :
    Subsingleton ((scarfResolution V k u hinj hu0 hdom_or_semi hI hspan).termObj n) := by
  have _ : IsEmpty (ScarfFaceIdx u n) := ⟨fun t ↦ by
    have hle := Finset.card_le_univ t.down.1
    rw [Fintype.card_fin, t.down.2.2] at hle
    omega⟩
  exact subsingleton_of_iso_free_isEmpty V k
    (scarfResolutionTermIsoFree V k u hinj hu0 hdom_or_semi hI hspan n)

end Builder

/-! ### 3. Graded and Total Betti Numbers (Remark 1.4) and Proposition 1.5 -/

section BettiAndACI
universe u
variable {V k : Type u} [Field k]
attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-- For a dominant or semidominant monomial generating tuple `u`, the graded Betti number
`polyBetti (quotientIdealObj V k I hI) i j` equals the number of `i`-element Scarf faces of `u`
whose least common multiple has degree `j`. -/
theorem polyBetti_quotient_eq_card_scarfFaces {m : ℕ} (u : Fin m → V →₀ ℕ)
    (hinj : Function.Injective u) (hu0 : ∀ r : Fin m, u r ≠ 0)
    (hdom_or_semi : IsDominantExponentSet (Set.range u) ∨
      IsSemidominantExponentSet (Set.range u))
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (hspan : I = Ideal.span (Set.range fun r : Fin m ↦ MvPolynomial.monomial (u r) (1 : k)))
    (i : ℕ) (j : ℤ) :
    let _ : Fintype (ScarfFaceIdx u i) := Fintype.ofFinite _
    TauCeti.polyBetti (TauCeti.quotientIdealObj V k I hI) i j =
      (Finset.univ.filter fun s : ScarfFaceIdx u i ↦ ((s.down.1.sup u).degree : ℤ) = j).card := by
  let _ : Fintype (ScarfFaceIdx u i) := Fintype.ofFinite _
  exact TauCeti.polyBetti_eq_card_of_minimal_free
    (isMinimal_scarfResolution V k u hinj hu0 hdom_or_semi hI hspan)
    (scarfResolutionTermIsoFree V k u hinj hu0 hdom_or_semi hI hspan i) j

/-- `Finset.powersetCard` form of `polyBetti_quotient_eq_card_scarfFaces`. -/
theorem polyBetti_quotient_eq_card_filter_powersetCard {m : ℕ} (u : Fin m → V →₀ ℕ)
    (hinj : Function.Injective u) (hu0 : ∀ r : Fin m, u r ≠ 0)
    (hdom_or_semi : IsDominantExponentSet (Set.range u) ∨
      IsSemidominantExponentSet (Set.range u))
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (hspan : I = Ideal.span (Set.range fun r : Fin m ↦ MvPolynomial.monomial (u r) (1 : k)))
    (i : ℕ) (j : ℤ) :
    let _ : DecidablePred (IsScarfFace u) := Classical.decPred _
    TauCeti.polyBetti (TauCeti.quotientIdealObj V k I hI) i j =
      ((Finset.powersetCard i (Finset.univ : Finset (Fin m))).filter
        fun σ ↦ IsScarfFace u σ ∧ ((σ.sup u).degree : ℤ) = j).card := by
  let _ : Fintype (ScarfFaceIdx u i) := Fintype.ofFinite _
  let _ : DecidablePred (IsScarfFace u) := Classical.decPred _
  rw [polyBetti_quotient_eq_card_scarfFaces u hinj hu0 hdom_or_semi hI hspan i j]
  refine Finset.card_bij (fun s _ ↦ s.down.1) (fun s hs ↦ ?_)
    (fun _ _ _ _ h ↦ ULift.ext (Subtype.ext h)) (fun σ hσ ↦ ?_)
  · obtain ⟨_, hdeg⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.down.2.2⟩, s.down.2.1, hdeg⟩
  · obtain ⟨hpow, hscarf, hdeg⟩ := Finset.mem_filter.mp hσ
    exact ⟨ULift.up ⟨σ, hscarf, (Finset.mem_powersetCard.mp hpow).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdeg⟩, rfl⟩

/-- If `polyBetti (quotientIdealObj V k I hI) i j ≠ 0` for a dominant or semidominant tuple `u`,
there exists an `i`-element Scarf face `σ` of `u` with `((σ.sup u).degree : ℤ) = j`. -/
theorem exists_scarfFace_of_polyBetti_quotient_ne_zero {m : ℕ} (u : Fin m → V →₀ ℕ)
    (hinj : Function.Injective u) (hu0 : ∀ r : Fin m, u r ≠ 0)
    (hdom_or_semi : IsDominantExponentSet (Set.range u) ∨
      IsSemidominantExponentSet (Set.range u))
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (hspan : I = Ideal.span (Set.range fun r : Fin m ↦ MvPolynomial.monomial (u r) (1 : k)))
    {i : ℕ} {j : ℤ} (hne : TauCeti.polyBetti (TauCeti.quotientIdealObj V k I hI) i j ≠ 0) :
    ∃ σ : Finset (Fin m), IsScarfFace u σ ∧ σ.card = i ∧ ((σ.sup u).degree : ℤ) = j := by
  let _ : Fintype (ScarfFaceIdx u i) := Fintype.ofFinite _
  rw [polyBetti_quotient_eq_card_scarfFaces u hinj hu0 hdom_or_semi hI hspan i j] at hne
  obtain ⟨s, hs⟩ := Finset.card_ne_zero.mp hne
  exact ⟨s.down.1, s.down.2.1, s.down.2.2, (Finset.mem_filter.mp hs).2⟩

/-- Every Scarf face `σ` contributes a nonzero graded Betti number in bidegree
`(σ.card, (σ.sup u).degree)`. -/
theorem polyBetti_quotient_pos_of_isScarfFace {m : ℕ} (u : Fin m → V →₀ ℕ)
    (hinj : Function.Injective u) (hu0 : ∀ r : Fin m, u r ≠ 0)
    (hdom_or_semi : IsDominantExponentSet (Set.range u) ∨
      IsSemidominantExponentSet (Set.range u))
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (hspan : I = Ideal.span (Set.range fun r : Fin m ↦ MvPolynomial.monomial (u r) (1 : k)))
    {σ : Finset (Fin m)} (hσ : IsScarfFace u σ) :
    0 < TauCeti.polyBetti (TauCeti.quotientIdealObj V k I hI) σ.card ((σ.sup u).degree : ℤ) := by
  let _ : Fintype (ScarfFaceIdx u σ.card) := Fintype.ofFinite _
  rw [polyBetti_quotient_eq_card_scarfFaces u hinj hu0 hdom_or_semi hI hspan]
  exact Finset.card_pos.mpr ⟨ULift.up ⟨σ, hσ, rfl⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩

private lemma finsum_card_filter_eq_card {ι : Type*} [Fintype ι] (deg : ι → ℤ) :
    (∑ᶠ j : ℤ, (Finset.univ.filter fun s : ι ↦ deg s = j).card) =
      (Finset.univ : Finset ι).card := by
  have hsupp : Function.support (fun j : ℤ ↦ (Finset.univ.filter fun s : ι ↦ deg s = j).card) ⊆
      (Finset.univ.image deg : Set ℤ) := by
    intro j hj
    obtain ⟨s, hs⟩ := Finset.card_ne_zero.mp hj
    exact Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, (Finset.mem_filter.mp hs).2⟩)
  rw [finsum_eq_sum_of_support_subset _ hsupp, ← Finset.card_eq_sum_card_image]

/-- The `i`-th total Betti number of `MvPolynomial V k ⧸ I` equals the number of `i`-element Scarf
faces of `u`. -/
theorem finsum_polyBetti_quotient_eq_card_scarfFaces {m : ℕ} (u : Fin m → V →₀ ℕ)
    (hinj : Function.Injective u) (hu0 : ∀ r : Fin m, u r ≠ 0)
    (hdom_or_semi : IsDominantExponentSet (Set.range u) ∨
      IsSemidominantExponentSet (Set.range u))
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (hspan : I = Ideal.span (Set.range fun r : Fin m ↦ MvPolynomial.monomial (u r) (1 : k)))
    (i : ℕ) :
    let _ : Fintype (ScarfFaceIdx u i) := Fintype.ofFinite _
    (∑ᶠ j : ℤ, TauCeti.polyBetti (TauCeti.quotientIdealObj V k I hI) i j) =
      (Finset.univ : Finset (ScarfFaceIdx u i)).card := by
  let _ : Fintype (ScarfFaceIdx u i) := Fintype.ofFinite _
  simp_rw [polyBetti_quotient_eq_card_scarfFaces u hinj hu0 hdom_or_semi hI hspan i]
  exact finsum_card_filter_eq_card fun s : ScarfFaceIdx u i ↦ ((s.down.1.sup u).degree : ℤ)

/-- **Remark 1.4 (Case 1, dominant ACI total Betti numbers):** if `I` is a dominant almost
complete intersection monomial ideal with ACI generator tuple `u : Fin (q + 1) → V →₀ ℕ`, then the
`i`-th total Betti number of `R ⧸ I` equals `Nat.choose (q + 1) i`. -/
theorem finsum_polyBetti_quotient_of_aci_dominant
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    {q : ℕ} {u : Fin (q + 1) → V →₀ ℕ} (hu : IsACIGeneratorTuple k I u)
    (hdom : IsDominantMonomialIdeal I) (i : ℕ) :
    (∑ᶠ j : ℤ, TauCeti.polyBetti (TauCeti.quotientIdealObj V k I hI) i j) =
      Nat.choose (q + 1) i := by
  let _ : Fintype (ScarfFaceIdx u i) := Fintype.ofFinite _
  have hdom_range : IsDominantExponentSet (Set.range u) := by
    rw [hu.range_eq]; exact hdom.isDominantExponentSet
  rw [finsum_polyBetti_quotient_eq_card_scarfFaces u hu.injective hu.entry_ne_zero
    (Or.inl hdom_range) hI hu.span_eq i]
  have hbij : (Finset.univ : Finset (ScarfFaceIdx u i)).card =
      (Finset.powersetCard i (Finset.univ : Finset (Fin (q + 1)))).card :=
    Finset.card_bij (fun s _ ↦ s.down.1)
      (fun s _ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.down.2.2⟩)
      (fun _ _ _ _ h ↦ ULift.ext (Subtype.ext h))
      (fun σ hσ ↦ ⟨ULift.up ⟨σ, isScarfFace_of_isDominantExponentSet hu.injective hdom_range σ,
        (Finset.mem_powersetCard.mp hσ).2⟩, Finset.mem_univ _, rfl⟩)
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- **Remark 1.4 (Case 1, non-dividing ACI form):** if `u (Fin.last q)` does not divide the LCM
of the first `q` generators, then the `i`-th total Betti number of `R ⧸ I` equals
`Nat.choose (q + 1) i`. -/
theorem finsum_polyBetti_quotient_of_aci_not_le_sup
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    {q : ℕ} {u : Fin (q + 1) → V →₀ ℕ} (hu : IsACIGeneratorTuple k I u)
    (hnot : ¬ (u (Fin.last q) ≤ Finset.univ.sup (u ∘ Fin.castSucc))) (i : ℕ) :
    (∑ᶠ j : ℤ, TauCeti.polyBetti (TauCeti.quotientIdealObj V k I hI) i j) =
      Nat.choose (q + 1) i :=
  finsum_polyBetti_quotient_of_aci_dominant hI hu (hu.isDominantMonomialIdeal_of_not_le_sup hnot) i

private lemma card_filter_lt_fin (q s : ℕ) (hs : s ≤ q) :
    (Finset.univ.filter fun j : Fin q ↦ j.1 < s).card = s := by
  simpa using Finset.card_bij (s := Finset.univ.filter fun j : Fin q ↦ j.1 < s)
    (t := Finset.range s) (fun j _ ↦ j.1)
    (fun _ hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hs⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)

private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter fun x ↦ ¬ p x).card = s.card := by
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ x ∈ s, (if p x then 1 else 0) + (if ¬ p x then 1 else 0) = 1 := fun x _ ↦ by
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]

private lemma card_powersetCard_not_subset (q s i : ℕ) (hs : s ≤ q) :
    let F₀ := (Finset.univ.filter fun j : Fin q ↦ j.1 < s).map
      (Fin.castSuccEmb : Fin q ↪ Fin (q + 1))
    ((Finset.powersetCard i (Finset.univ : Finset (Fin (q + 1)))).filter
      fun σ ↦ ¬ (F₀ ⊆ σ)).card =
      Nat.choose (q + 1) i - if s ≤ i then Nat.choose (q + 1 - s) (i - s) else 0 := by
  classical
  intro F₀
  let P := Finset.powersetCard i (Finset.univ : Finset (Fin (q + 1)))
  have hF₀_card : F₀.card = s := by
    rw [Finset.card_map]; exact card_filter_lt_fin q s hs
  have hP_card : P.card = Nat.choose (q + 1) i := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hsum : (P.filter fun σ ↦ F₀ ⊆ σ).card + (P.filter fun σ ↦ ¬ (F₀ ⊆ σ)).card =
      Nat.choose (q + 1) i :=
    (card_filter_add_card_filter_not P (fun σ ↦ F₀ ⊆ σ)).trans hP_card
  by_cases hsi : s ≤ i
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsi h]
    have hsub_card : (P.filter fun σ ↦ F₀ ⊆ σ).card =
        (Finset.powersetCard (i - s) (Finset.univ \ F₀)).card :=
      Finset.card_bij (fun σ _ ↦ σ \ F₀)
        (fun σ hσ ↦ by
          obtain ⟨hpow, hF₀σ⟩ := Finset.mem_filter.mp hσ
          refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
          · intro x hx
            obtain ⟨_, hxF⟩ := Finset.mem_sdiff.mp hx
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxF⟩
          · have hadd := Finset.card_sdiff_add_card_eq_card hF₀σ
            rw [(Finset.mem_powersetCard.mp hpow).2, hF₀_card] at hadd
            omega)
        (fun σ₁ hσ₁ σ₂ hσ₂ heq ↦ by
          have h1 := (Finset.mem_filter.mp hσ₁).2
          have h2 := (Finset.mem_filter.mp hσ₂).2
          rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, heq])
        (fun τ hτ ↦ by
          obtain ⟨hτ_sub, hτ_card⟩ := Finset.mem_powersetCard.mp hτ
          have hdisj : Disjoint F₀ τ := Finset.disjoint_left.mpr fun x hxF hxτ ↦
            (Finset.mem_sdiff.mp (hτ_sub hxτ)).2 hxF
          refine ⟨F₀ ∪ τ, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_left⟩,
            Finset.union_sdiff_cancel_left hdisj⟩
          rw [Finset.card_union_of_disjoint hdisj, hF₀_card, hτ_card]
          omega)
    have hcompl_card : (Finset.univ \ F₀).card = q + 1 - s := by
      have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ F₀)
      rw [Finset.card_univ, Fintype.card_fin, hF₀_card] at hadd
      omega
    rw [hsub_card, Finset.card_powersetCard, hcompl_card] at hsum
    exact Nat.eq_sub_of_add_eq' hsum
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsi]
    have hempty : P.filter (fun σ ↦ F₀ ⊆ σ) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro σ hσ
      obtain ⟨hpow, hF₀σ⟩ := Finset.mem_filter.mp hσ
      have hle := Finset.card_le_card hF₀σ
      rw [hF₀_card, (Finset.mem_powersetCard.mp hpow).2] at hle
      exact hsi hle
    rw [hempty, Finset.card_empty, zero_add] at hsum
    rw [Nat.sub_zero]
    exact hsum

/-- **Remark 1.4 (Case 2, semidominant ACI total Betti numbers):** if `u : Fin (q + 1) → V →₀ ℕ`
is an ACI generator tuple in minimal-LCM-divisible form of length `s`, then the `i`-th total
Betti number of `R ⧸ I` equals
`Nat.choose (q + 1) i - if s ≤ i then Nat.choose (q + 1 - s) (i - s) else 0`. -/
theorem finsum_polyBetti_quotient_of_aci_minimalLcm
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    {q s : ℕ} {u : Fin (q + 1) → V →₀ ℕ} (hu : IsACIGeneratorTuple k I u)
    (hm : IsMinimalLcmDivisibleACITuple u s) (i : ℕ) :
    (∑ᶠ j : ℤ, TauCeti.polyBetti (TauCeti.quotientIdealObj V k I hI) i j) =
      Nat.choose (q + 1) i - if s ≤ i then Nat.choose (q + 1 - s) (i - s) else 0 := by
  let _ : Fintype (ScarfFaceIdx u i) := Fintype.ofFinite _
  have hsemi : IsSemidominantExponentSet (Set.range u) := by
    rw [hu.range_eq]
    exact (hu.isSemidominantMonomialIdeal_of_minimalLcm hm).isSemidominantExponentSet
  rw [finsum_polyBetti_quotient_eq_card_scarfFaces u hu.injective hu.entry_ne_zero
    (Or.inr hsemi) hI hu.span_eq i]
  let F₀ := (Finset.univ.filter fun j : Fin q ↦ j.1 < s).map
    (Fin.castSuccEmb : Fin q ↪ Fin (q + 1))
  have hbij : (Finset.univ : Finset (ScarfFaceIdx u i)).card =
      ((Finset.powersetCard i (Finset.univ : Finset (Fin (q + 1)))).filter
        fun σ ↦ ¬ (F₀ ⊆ σ)).card := by
    classical
    exact Finset.card_bij (fun s _ ↦ s.down.1)
      (fun t _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, t.down.2.2⟩,
          (isScarfFace_iff_not_subset_of_minimalLcm hu hm t.down.1).mp t.down.2.1⟩)
      (fun _ _ _ _ h ↦ ULift.ext (Subtype.ext h))
      (fun σ hσ ↦ by
        obtain ⟨hpow, hnot⟩ := Finset.mem_filter.mp hσ
        exact ⟨ULift.up ⟨σ, (isScarfFace_iff_not_subset_of_minimalLcm hu hm σ).mpr hnot,
          (Finset.mem_powersetCard.mp hpow).2⟩, Finset.mem_univ _, rfl⟩)
  rw [hbij]
  have hs := ((isMinimalLcmDivisibleACITuple_iff_sup hu.injective).mp hm).2.1
  exact card_powersetCard_not_subset q s i hs

/-- **Remark 1.4 (Case 2, low-degree branch `i < s`):** for `i < s`, the `i`-th total Betti
number of `R ⧸ I` equals `Nat.choose (q + 1) i`. -/
theorem finsum_polyBetti_quotient_of_aci_minimalLcm_of_lt
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    {q s : ℕ} {u : Fin (q + 1) → V →₀ ℕ} (hu : IsACIGeneratorTuple k I u)
    (hm : IsMinimalLcmDivisibleACITuple u s) {i : ℕ} (hi : i < s) :
    (∑ᶠ j : ℤ, TauCeti.polyBetti (TauCeti.quotientIdealObj V k I hI) i j) =
      Nat.choose (q + 1) i := by
  rw [finsum_polyBetti_quotient_of_aci_minimalLcm hI hu hm i,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hi), Nat.sub_zero]

/-- **Remark 1.4 (Case 2, upper-degree branch `s ≤ i ≤ q`):** for `s ≤ i` and `i ≤ q`, the
`i`-th total Betti number of `R ⧸ I` equals
`Nat.choose (q + 1) (q + 1 - i) - Nat.choose (q + 1 - s) (q + 1 - i)`. -/
theorem finsum_polyBetti_quotient_of_aci_minimalLcm_of_le
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    {q s : ℕ} {u : Fin (q + 1) → V →₀ ℕ} (hu : IsACIGeneratorTuple k I u)
    (hm : IsMinimalLcmDivisibleACITuple u s) {i : ℕ} (hsi : s ≤ i) (hiq : i ≤ q) :
    (∑ᶠ j : ℤ, TauCeti.polyBetti (TauCeti.quotientIdealObj V k I hI) i j) =
      Nat.choose (q + 1) (q + 1 - i) - Nat.choose (q + 1 - s) (q + 1 - i) := by
  rw [finsum_polyBetti_quotient_of_aci_minimalLcm hI hu hm i,
    ite_eq_left_iff.mpr fun h ↦ absurd hsi h,
    ← Nat.choose_symm (by omega : i ≤ q + 1),
    ← Nat.choose_symm (by omega : i - s ≤ q + 1 - s)]
  congr 2
  omega

/-- **Remark 1.4 (Case 2, vanishing above `q`):** for `q < i`, the `i`-th total Betti number of
`R ⧸ I` is `0`. -/
theorem finsum_polyBetti_quotient_of_aci_minimalLcm_of_gt
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    {q s : ℕ} {u : Fin (q + 1) → V →₀ ℕ} (hu : IsACIGeneratorTuple k I u)
    (hm : IsMinimalLcmDivisibleACITuple u s) {i : ℕ} (hi : q < i) :
    (∑ᶠ j : ℤ, TauCeti.polyBetti (TauCeti.quotientIdealObj V k I hI) i j) = 0 := by
  have hs := ((isMinimalLcmDivisibleACITuple_iff_sup hu.injective).mp hm).2.1
  rw [finsum_polyBetti_quotient_of_aci_minimalLcm hI hu hm i,
    ite_eq_left_iff.mpr fun h ↦ absurd (by omega : s ≤ i) h]
  by_cases hi1 : i = q + 1
  · subst hi1
    have hsub : q + 1 - s = q + 1 - s := rfl
    rw [Nat.choose_self, hsub, Nat.choose_self, Nat.sub_self]
  · rw [Nat.choose_eq_zero_of_lt (by omega : q + 1 < i), Nat.zero_sub]

end BettiAndACI

/-! ### 4. Proposition 1.5: Minimal Graded Free Resolutions of ACI Monomial Ideals -/

section Proposition1_5
universe u
variable {V k : Type u} [CommRing k]
attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-- **Proposition 1.5 (Case 1, dominant ACI minimal free resolution):** if `I` is a dominant
almost complete intersection monomial ideal with ACI generator tuple `u : Fin (q + 1) → V →₀ ℕ`,
the Scarf resolution coincides with the full simplex resolution on `Fin (q + 1)` and is a
minimal graded free resolution of `MvPolynomial V k ⧸ I`. -/
noncomputable def aciDominantMinimalResolution
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    {q : ℕ} {u : Fin (q + 1) → V →₀ ℕ} (hu : IsACIGeneratorTuple k I u)
    (hdom : IsDominantMonomialIdeal I) :
    TauCeti.GradedProjectiveResolution.{u, u, u, u} (TauCeti.mvPolynomialGrade V k)
      (TauCeti.quotientIdealObj V k I hI).grading :=
  scarfResolution V k u hu.injective hu.entry_ne_zero
    (Or.inl (hu.range_eq ▸ hdom.isDominantExponentSet)) hI hu.span_eq

/-- Minimality of `aciDominantMinimalResolution`. -/
theorem isMinimal_aciDominantMinimalResolution
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    {q : ℕ} {u : Fin (q + 1) → V →₀ ℕ} (hu : IsACIGeneratorTuple k I u)
    (hdom : IsDominantMonomialIdeal I) :
    (aciDominantMinimalResolution hI hu hdom).IsMinimal :=
  isMinimal_scarfResolution V k u hu.injective hu.entry_ne_zero
    (Or.inl (hu.range_eq ▸ hdom.isDominantExponentSet)) hI hu.span_eq

/-- **Proposition 1.5 (Case 1, free-module basis identification):** the `i`-th term of
`aciDominantMinimalResolution` is graded-isomorphic to the free `MvPolynomial V k`-module on all
`i`-element subsets `τ ⊆ Fin (q + 1)` shifted by `deg(lcm(τ))`. -/
noncomputable def aciDominantMinimalResolutionTermIsoFree
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    {q : ℕ} {u : Fin (q + 1) → V →₀ ℕ} (hu : IsACIGeneratorTuple k I u)
    (hdom : IsDominantMonomialIdeal I) (i : ℕ) :
    (aciDominantMinimalResolution hI hu hdom).termObj i ≅
      TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k)
        (fun t : TaylorFaceIdx.{u} (q + 1) i ↦ ((t.down.1.sup u).degree : ℤ)) :=
  let hdom_range : IsDominantExponentSet (Set.range u) := hu.range_eq ▸ hdom.isDominantExponentSet
  let e : ScarfFaceIdx u i ≃ TaylorFaceIdx.{u} (q + 1) i :=
    { toFun := fun t ↦ ULift.up ⟨t.down.1, t.down.2.2⟩
      invFun := fun t ↦ ULift.up ⟨t.down.1,
        isScarfFace_of_isDominantExponentSet hu.injective hdom_range t.down.1, t.down.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  (scarfResolutionTermIsoFree V k u hu.injective hu.entry_ne_zero
    (Or.inl hdom_range) hI hu.span_eq i) ≪≫ freeReindexIso V k e _ _ (fun _ ↦ rfl)

/-- **Proposition 1.5 (Case 1, vanishing above homological degree `q + 1`):** for `q + 1 < i`,
the `i`-th term of `aciDominantMinimalResolution` is `Subsingleton` (`0`). -/
theorem subsingleton_aciDominantMinimalResolution_of_gt
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    {q : ℕ} {u : Fin (q + 1) → V →₀ ℕ} (hu : IsACIGeneratorTuple k I u)
    (hdom : IsDominantMonomialIdeal I) {i : ℕ} (hi : q + 1 < i) :
    Subsingleton ((aciDominantMinimalResolution hI hu hdom).termObj i) :=
  subsingleton_scarfResolution_of_gt V k u hu.injective hu.entry_ne_zero
    (Or.inl (hu.range_eq ▸ hdom.isDominantExponentSet)) hI hu.span_eq hi

/-- Index type of `n`-element faces in the semidominant ACI minimal free resolution (`|σ| = n`
and `u j.castSucc ∉ σ` for some `j < s`), lifted to `Type u`. -/
abbrev ACISemidominantFaceIdx (q s n : ℕ) : Type u :=
  ULift.{u} {σ : Finset (Fin (q + 1)) // σ.card = n ∧ ∃ j : Fin q, j.1 < s ∧ j.castSucc ∉ σ}

/-- **Proposition 1.5 (Case 2, semidominant ACI minimal free resolution):** given an ACI generator
tuple `u : Fin (q + 1) → V →₀ ℕ` in minimal-LCM-divisible form of length `s`, the Scarf
resolution is a minimal graded free resolution of `MvPolynomial V k ⧸ I`. -/
noncomputable def aciSemidominantMinimalResolution
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    {q s : ℕ} {u : Fin (q + 1) → V →₀ ℕ} (hu : IsACIGeneratorTuple k I u)
    (hm : IsMinimalLcmDivisibleACITuple u s) :
    TauCeti.GradedProjectiveResolution.{u, u, u, u} (TauCeti.mvPolynomialGrade V k)
      (TauCeti.quotientIdealObj V k I hI).grading :=
  scarfResolution V k u hu.injective hu.entry_ne_zero
    (Or.inr (hu.range_eq ▸
      (hu.isSemidominantMonomialIdeal_of_minimalLcm hm).isSemidominantExponentSet))
    hI hu.span_eq

/-- Minimality of `aciSemidominantMinimalResolution`. -/
theorem isMinimal_aciSemidominantMinimalResolution
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    {q s : ℕ} {u : Fin (q + 1) → V →₀ ℕ} (hu : IsACIGeneratorTuple k I u)
    (hm : IsMinimalLcmDivisibleACITuple u s) :
    (aciSemidominantMinimalResolution hI hu hm).IsMinimal :=
  isMinimal_scarfResolution V k u hu.injective hu.entry_ne_zero
    (Or.inr (hu.range_eq ▸
      (hu.isSemidominantMonomialIdeal_of_minimalLcm hm).isSemidominantExponentSet))
    hI hu.span_eq

/-- **Proposition 1.5 (Case 2, free-module basis identification):** the `i`-th term of
`aciSemidominantMinimalResolution` is graded-isomorphic to the free `MvPolynomial V k`-module
with basis indexed by `i`-element subsets `σ ⊆ Fin (q + 1)` omitting at least one of the first
`s` generators (`∃ j : Fin q, j.1 < s ∧ j.castSucc ∉ σ`), shifted by `deg(lcm(σ))`. -/
noncomputable def aciSemidominantMinimalResolutionTermIsoFree
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    {q s : ℕ} {u : Fin (q + 1) → V →₀ ℕ} (hu : IsACIGeneratorTuple k I u)
    (hm : IsMinimalLcmDivisibleACITuple u s) (i : ℕ) :
    (aciSemidominantMinimalResolution hI hu hm).termObj i ≅
      TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k)
        (fun t : ACISemidominantFaceIdx.{u} q s i ↦ ((t.down.1.sup u).degree : ℤ)) :=
  let hsemi : IsSemidominantExponentSet (Set.range u) := by
    rw [hu.range_eq]
    exact (hu.isSemidominantMonomialIdeal_of_minimalLcm hm).isSemidominantExponentSet
  let e : ScarfFaceIdx u i ≃ ACISemidominantFaceIdx.{u} q s i :=
    { toFun := fun t ↦ ULift.up ⟨t.down.1, t.down.2.2,
        (isScarfFace_iff_exists_notMem_of_minimalLcm hu hm t.down.1).mp t.down.2.1⟩
      invFun := fun t ↦ ULift.up ⟨t.down.1,
        (isScarfFace_iff_exists_notMem_of_minimalLcm hu hm t.down.1).mpr t.down.2.2, t.down.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  (scarfResolutionTermIsoFree V k u hu.injective hu.entry_ne_zero
    (Or.inr hsemi) hI hu.span_eq i) ≪≫ freeReindexIso V k e _ _ (fun _ ↦ rfl)

/-- **Proposition 1.5 (Case 2, vanishing above homological degree `q`):** for `q < i`, the `i`-th
term of `aciSemidominantMinimalResolution` is `Subsingleton` (`0`). -/
theorem subsingleton_aciSemidominantMinimalResolution_of_gt
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    {q s : ℕ} {u : Fin (q + 1) → V →₀ ℕ} (hu : IsACIGeneratorTuple k I u)
    (hm : IsMinimalLcmDivisibleACITuple u s) {i : ℕ} (hi : q < i) :
    Subsingleton ((aciSemidominantMinimalResolution hI hu hm).termObj i) := by
  have _ : IsEmpty (ACISemidominantFaceIdx.{u} q s i) := ⟨fun t ↦ by
    obtain ⟨σ, hcard, j, _, hj_not⟩ := t.down
    have hlt_univ : σ.card < (Finset.univ : Finset (Fin (q + 1))).card :=
      Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun huniv ↦
        hj_not (huniv ▸ Finset.mem_univ j.castSucc))
    rw [Finset.card_univ, Fintype.card_fin, hcard] at hlt_univ
    omega⟩
  exact subsingleton_of_iso_free_isEmpty V k
    (aciSemidominantMinimalResolutionTermIsoFree hI hu hm i)

end Proposition1_5

section Proposition1_5Betti
universe u
variable {V k : Type u} [Field k]
attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-- Graded Betti-number formula for dominant ACI monomial ideals via
`aciDominantMinimalResolution`. -/
theorem polyBetti_quotient_eq_card_taylorFaces_of_aci_dominant
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    {q : ℕ} {u : Fin (q + 1) → V →₀ ℕ} (hu : IsACIGeneratorTuple k I u)
    (hdom : IsDominantMonomialIdeal I) (i : ℕ) (j : ℤ) :
    let _ : Fintype (TaylorFaceIdx.{u} (q + 1) i) := Fintype.ofFinite _
    TauCeti.polyBetti (TauCeti.quotientIdealObj V k I hI) i j =
      (Finset.univ.filter fun t : TaylorFaceIdx.{u} (q + 1) i ↦
        ((t.down.1.sup u).degree : ℤ) = j).card := by
  let _ : Fintype (TaylorFaceIdx.{u} (q + 1) i) := Fintype.ofFinite _
  exact TauCeti.polyBetti_eq_card_of_minimal_free
    (isMinimal_aciDominantMinimalResolution hI hu hdom)
    (aciDominantMinimalResolutionTermIsoFree hI hu hdom i) j

/-- Graded Betti-number formula for semidominant ACI monomial ideals via
`aciSemidominantMinimalResolution`. -/
theorem polyBetti_quotient_eq_card_aciSemidominantFaces
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    {q s : ℕ} {u : Fin (q + 1) → V →₀ ℕ} (hu : IsACIGeneratorTuple k I u)
    (hm : IsMinimalLcmDivisibleACITuple u s) (i : ℕ) (j : ℤ) :
    let _ : Fintype (ACISemidominantFaceIdx.{u} q s i) := Fintype.ofFinite _
    TauCeti.polyBetti (TauCeti.quotientIdealObj V k I hI) i j =
      (Finset.univ.filter fun t : ACISemidominantFaceIdx.{u} q s i ↦
        ((t.down.1.sup u).degree : ℤ) = j).card := by
  let _ : Fintype (ACISemidominantFaceIdx.{u} q s i) := Fintype.ofFinite _
  exact TauCeti.polyBetti_eq_card_of_minimal_free
    (isMinimal_aciSemidominantMinimalResolution hI hu hm)
    (aciSemidominantMinimalResolutionTermIsoFree hI hu hm i) j

end Proposition1_5Betti

end Papers.arxiv_2606_08009
