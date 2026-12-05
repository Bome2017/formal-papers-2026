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
public import PaperLib.RingTheory.GradedResolution.RegularSequencePowers
public import Mathlib.Algebra.BigOperators.Finprod
public import Papers.arxiv_2606_08009.ACIDichotomy

import TauCeti.Algebra.Homology.Ext.ProjectiveResolution

/-!
# Simplicial Subcomplex Engine, Taylor Resolution, and Lyubeznik Resolution

Over `MvPolynomial V k`, this module constructs a multigraded simplicial subcomplex free resolution
engine and instantiates it to obtain the Taylor resolution and the Lyubeznik resolution of
monomial quotient ideals, along with Lyubeznik Betti-support bounds. The Scarf complex, minimal
Scarf resolutions, and ACI minimal free resolutions build on this engine in `ScarfResolutions.lean`.

## Main declarations

- `Papers.arxiv_2606_08009.simplicialSubcomplexResolution`,
  `Papers.arxiv_2606_08009.simplicialSubcomplexTermIsoFree`,
  `Papers.arxiv_2606_08009.isMinimal_simplicialSubcomplexResolution`,
  `Papers.arxiv_2606_08009.simplicialFreeInclusion`,
  `Papers.arxiv_2606_08009.simplicialFreeInclusion_injective`,
  `Papers.arxiv_2606_08009.simplicialFreeInclusion_comm_diff`,
  `Papers.arxiv_2606_08009.simplicialFreeInclusion_comm_aug`: reusable multigraded simplicial
  subcomplex free resolution engine, minimality criterion, and subcomplex embedding into Taylor.
- `Papers.arxiv_2606_08009.IsLyubeznikFace`, `Papers.arxiv_2606_08009.TaylorFaceIdx`,
  `Papers.arxiv_2606_08009.taylorResolution`,
  `Papers.arxiv_2606_08009.taylorResolutionTermIsoFree`,
  `Papers.arxiv_2606_08009.LyubeznikFaceIdx`, `Papers.arxiv_2606_08009.lyubeznikResolution`,
  `Papers.arxiv_2606_08009.lyubeznikResolutionTermIsoFree`,
  `Papers.arxiv_2606_08009.lyubeznikInclusion`,
  `Papers.arxiv_2606_08009.lyubeznikInclusion_injective`,
  `Papers.arxiv_2606_08009.lyubeznikInclusion_comm_differential`,
  `Papers.arxiv_2606_08009.lyubeznikInclusion_comm_augmentation`:
  Taylor and Lyubeznik free resolutions of monomial quotient rings.
- `Papers.arxiv_2606_08009.exists_lyubeznikFace_of_polyBetti_quotient_ne_zero`,
  `Papers.arxiv_2606_08009.exists_subset_minimalMonomialFinset_of_polyBetti_quotient_ne_zero`:
  Lyubeznik Betti-support bounds for monomial quotient ideals.

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2606.08009`, Section 1,
lines 119–134):
- Taylor resolution (lines 119–128, eqs. `(1.1)`–`(1.2)`): `TaylorFaceIdx`, `taylorResolution`,
  `taylorResolutionTermIsoFree`.
- Lyubeznik resolution (`\label{lyubznik}`, Theorem 1.3, lines 131–133): `IsLyubeznikFace`,
  `isLyubeznikFace_iff_exists_gt`, `LyubeznikFaceIdx`, `lyubeznikResolution`,
  `lyubeznikResolutionTermIsoFree`, `lyubeznikInclusion`, `lyubeznikInclusion_injective`,
  `lyubeznikInclusion_comm_differential`, `lyubeznikInclusion_comm_augmentation`.

The Scarf complex, minimal Scarf resolutions, Remark 1.4 Betti counts, Proposition 1.5, and ACI
regularity formulas live in
`ScarfResolutions.lean` and `ScarfRegularity.lean`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_08009

open scoped BigOperators DirectSum
open CategoryTheory

/-! ### 1. Simplicial Monomial Subcomplex Engine, Taylor Resolution, and Lyubeznik Resolution -/

section SimplicialResolutions

/-- Lyubeznik face condition on `σ : Finset (Fin m)` for `u : Fin m → V →₀ ℕ`: for every `a ∈ σ`
and every `r < a`, `u r` does not divide the least common multiple of `{b ∈ σ | a ≤ b}`. -/
@[expose] def IsLyubeznikFace {V : Type*} {m : ℕ} (u : Fin m → V →₀ ℕ)
    (σ : Finset (Fin m)) : Prop :=
  ∀ a ∈ σ, ∀ r : Fin m, r < a → ¬ (u r ≤ (σ.filter (a ≤ ·)).sup u)
lemma isLyubeznikFace_def {V : Type*} {m : ℕ} (u : Fin m → V →₀ ℕ) (σ : Finset (Fin m)) :
    IsLyubeznikFace u σ = (∀ a ∈ σ, ∀ r : Fin m, r < a → ¬ (u r ≤ (σ.filter (a ≤ ·)).sup u)) := rfl
@[simp, grind =] lemma isLyubeznikFace_iff {V : Type*} {m : ℕ} {u : Fin m → V →₀ ℕ}
    {σ : Finset (Fin m)} :
    IsLyubeznikFace u σ ↔ ∀ a ∈ σ, ∀ r : Fin m, r < a → ¬ (u r ≤ (σ.filter (a ≤ ·)).sup u) :=
  Iff.rfl
lemma isLyubeznikFace_empty {V : Type*} {m : ℕ} (u : Fin m → V →₀ ℕ) :
    IsLyubeznikFace u ∅ := fun _ ha ↦ absurd ha (Finset.notMem_empty _)

/-- `IsLyubeznikFace u` is downward closed with respect to subset inclusion. -/
theorem IsLyubeznikFace.mono {V : Type*} {m : ℕ} {u : Fin m → V →₀ ℕ} {σ τ : Finset (Fin m)}
    (hτσ : τ ⊆ σ) (hσ : IsLyubeznikFace u σ) : IsLyubeznikFace u τ := fun a ha r hra hle ↦
  hσ a (hτσ ha) r hra (hle.trans (Finset.sup_mono (Finset.filter_subset_filter _ hτσ)))

/-- When `u` is an injective antichain (such as an enumeration of minimal monomial generators),
the condition at the maximum element of `σ` holds automatically, so `IsLyubeznikFace u σ` is
equivalent to checking only non-maximal elements `a ∈ σ` (`∃ b ∈ σ, a < b`). -/
theorem isLyubeznikFace_iff_exists_gt {V : Type*} {m : ℕ} {u : Fin m → V →₀ ℕ}
    (hinj : Function.Injective u) (hanti : IsAntichain (· ≤ ·) (Set.range u))
    (σ : Finset (Fin m)) :
    IsLyubeznikFace u σ ↔
      ∀ a ∈ σ, (∃ b ∈ σ, a < b) → ∀ r : Fin m, r < a → ¬ (u r ≤ (σ.filter (a ≤ ·)).sup u) := by
  refine ⟨fun h a ha _ r hr ↦ h a ha r hr, fun h a ha r hr hle ↦ ?_⟩
  by_cases hex : ∃ b ∈ σ, a < b
  · exact h a ha hex r hr hle
  · push Not at hex
    have hfilt : σ.filter (a ≤ ·) = {a} := by
      ext b; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hb, hab⟩ ↦ le_antisymm (hex b hb) hab, by rintro rfl; exact ⟨ha, le_rfl⟩⟩
    rw [hfilt, Finset.sup_singleton] at hle
    exact hanti (Set.mem_range_self r) (Set.mem_range_self a) (hinj.ne hr.ne) hle

private lemma isLyubeznikFace_cone {V : Type*} {m : ℕ} (u : Fin m → V →₀ ℕ) (α : V →₀ ℕ)
    (hne : (Finset.univ.filter fun r : Fin m ↦ u r ≤ α).Nonempty) :
    let S := Finset.univ.filter fun r : Fin m ↦ u r ≤ α; let r₀ := S.min' hne
    r₀ ∈ S ∧ ∀ σ ⊆ S, IsLyubeznikFace u σ ↔ IsLyubeznikFace u (insert r₀ σ) := by
  intro S r₀; refine ⟨Finset.min'_mem S hne, fun σ hσS ↦
    ⟨fun hσ a ha r hra hle ↦ ?_, IsLyubeznikFace.mono (Finset.subset_insert r₀ σ)⟩⟩
  have haS : a ∈ S := (Finset.mem_insert.mp ha).elim (· ▸ Finset.min'_mem S hne) (hσS ·)
  rcases lt_or_eq_of_le (Finset.min'_le S a haS) with hr₀a | hr₀a
  · have haσ : a ∈ σ := (Finset.mem_insert.mp ha).resolve_left hr₀a.ne'
    have hfilt : (insert r₀ σ).filter (a ≤ ·) = σ.filter (a ≤ ·) := by
      ext b; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨hb, hab⟩ ↦ ⟨hb.resolve_left (by omega), hab⟩, fun ⟨hb, hab⟩ ↦ ⟨Or.inr hb, hab⟩⟩
    exact hσ a haσ r hra (hfilt ▸ hle)
  · rw [← hr₀a] at hra
    have hr_nle : ¬ (u r ≤ α) := by
      simpa [S] using (fun hrS ↦ not_le_of_gt hra (Finset.min'_le S r hrS) : r ∉ S)
    refine hr_nle (hle.trans (Finset.sup_le fun b hb ↦ ?_))
    exact (Finset.mem_filter.mp ((Finset.mem_insert.mp (Finset.mem_filter.mp hb).1).elim
      (fun h ↦ h ▸ Finset.min'_mem S hne) (fun hbσ ↦ hσS hbσ))).2

private def faceSign {ι : Type*} [LinearOrder ι] (σ : Finset ι) (a : ι) : ℤ :=
  (-1) ^ (σ.filter (· < a)).card
private lemma faceSign_mul_self {ι : Type*} [LinearOrder ι] (σ : Finset ι) (a : ι) :
    faceSign σ a * faceSign σ a = 1 := by
  rw [faceSign, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
private lemma faceSign_singleton {ι : Type*} [LinearOrder ι] (a : ι) :
    faceSign ({a} : Finset ι) a = 1 := by
  have h0 : (({a} : Finset ι).filter (· < a)) = ∅ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨rfl, hlt⟩; exact lt_irrefl x hlt
  rw [faceSign, h0, Finset.card_empty, pow_zero]

private lemma faceSign_erase_add_of_lt {ι : Type*} [LinearOrder ι] {σ : Finset ι} {a b : ι}
    (ha : a ∈ σ) (hab : a < b) :
    faceSign σ a * faceSign (σ.erase a) b + faceSign σ b * faceSign (σ.erase b) a = 0 := by
  have h1 : (σ.erase b).filter (· < a) = σ.filter (· < a) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, hx⟩, hxa⟩ ↦ ⟨hx, hxa⟩, fun ⟨hx, hxa⟩ ↦ ⟨⟨(hxa.trans hab).ne, hx⟩, hxa⟩⟩
  have h2 : σ.filter (· < b) = insert a ((σ.erase a).filter (· < b)) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun ⟨hx, hxb⟩ ↦ if hxa : x = a then Or.inl hxa else Or.inr ⟨⟨hxa, hx⟩, hxb⟩,
      fun h ↦ h.elim (· ▸ ⟨ha, hab⟩) (fun ⟨⟨_, hx⟩, hxb⟩ ↦ ⟨hx, hxb⟩)⟩
  have hsb : faceSign σ b = -faceSign (σ.erase a) b := by
    rw [faceSign, h2, Finset.card_insert_of_notMem (by simp), pow_succ, mul_neg_one]; rfl
  have hsa : faceSign (σ.erase b) a = faceSign σ a := by rw [faceSign, faceSign, h1]
  rw [hsb, hsa]; ring

private lemma faceSign_erase_add_eq_zero {ι : Type*} [LinearOrder ι] {σ : Finset ι} {a b : ι}
    (ha : a ∈ σ) (hb : b ∈ σ) (hne : a ≠ b) :
    faceSign σ a * faceSign (σ.erase a) b + faceSign σ b * faceSign (σ.erase b) a = 0 := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact faceSign_erase_add_of_lt ha hab
  · exact absurd rfl hne
  · rw [add_comm]; exact faceSign_erase_add_of_lt hb hba

private lemma faceSign_insert_add_eq_zero {ι : Type*} [LinearOrder ι] {τ : Finset ι} {a₀ b : ι}
    (ha₀ : a₀ ∉ τ) (hb : b ∈ τ) :
    faceSign (insert a₀ τ) a₀ * faceSign (insert a₀ τ) b +
      faceSign τ b * faceSign (insert a₀ (τ.erase b)) a₀ = 0 := by
  let σ := insert a₀ τ
  have hne : b ≠ a₀ := fun h ↦ ha₀ (h ▸ hb)
  have hbase := faceSign_erase_add_eq_zero (Finset.mem_insert_of_mem hb)
    (Finset.mem_insert_self a₀ τ) hne
  have her1 : σ.erase a₀ = τ := Finset.erase_insert ha₀
  have her2 : σ.erase b = insert a₀ (τ.erase b) := Finset.erase_insert_of_ne (s := τ) hne.symm
  change faceSign σ a₀ * faceSign σ b + faceSign τ b * faceSign (insert a₀ (τ.erase b)) a₀ = 0
  rw [← her2, ← her1]
  change faceSign (insert a₀ τ) b * faceSign ((insert a₀ τ).erase b) a₀ +
      faceSign (insert a₀ τ) a₀ * faceSign ((insert a₀ τ).erase a₀) b = 0 at hbase
  calc faceSign σ a₀ * faceSign σ b + faceSign (σ.erase a₀) b * faceSign (σ.erase b) a₀
      = faceSign σ a₀ * faceSign σ b * (faceSign (σ.erase b) a₀ * faceSign (σ.erase b) a₀) +
          (faceSign σ a₀ * faceSign σ a₀) * faceSign (σ.erase a₀) b * faceSign (σ.erase b) a₀ := by
        rw [faceSign_mul_self, faceSign_mul_self, mul_one, one_mul]
    _ = faceSign σ a₀ * faceSign (σ.erase b) a₀ *
          (faceSign σ b * faceSign (σ.erase b) a₀ + faceSign σ a₀ * faceSign (σ.erase a₀) b) := by
        ring
    _ = 0 := by rw [hbase, mul_zero]

section Builder
universe u
variable (V k : Type u) [CommRing k]
attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

private lemma degree_sup_sub_add {ι : Type*} {s t : Finset ι} (hst : t ⊆ s) (u : ι → V →₀ ℕ) :
    ((s.sup u - t.sup u).degree : ℤ) + ((t.sup u).degree : ℤ) = ((s.sup u).degree : ℤ) := by
  have hdeg : (s.sup u - t.sup u + t.sup u).degree =
      (s.sup u - t.sup u).degree + (t.sup u).degree := by
    simp only [Finsupp.degree_eq_weight_one, map_add]
  rw [tsub_add_cancel_of_le (Finset.sup_mono hst)] at hdeg; omega

private noncomputable def mvPolyLinearLift {M : Type*} [AddCommGroup M] [Module k M]
    (φ : (V →₀ ℕ) → k →ₗ[k] M) : MvPolynomial V k →ₗ[k] M where
  toFun p := ∑ β ∈ p.support, φ β (p.coeff β)
  map_add' p q := by
    classical
    let S := p.support ∪ q.support
    have hpq : ∑ β ∈ (p + q).support, φ β ((p + q).coeff β) =
        ∑ β ∈ S, φ β ((p + q).coeff β) :=
      Finset.sum_subset (MvPolynomial.support_add : (p + q).support ⊆ S) fun β _ hnot ↦ by
        rw [MvPolynomial.notMem_support_iff.mp (by exact hnot : β ∉ (p + q).support), map_zero]
    have hp : ∑ β ∈ p.support, φ β (p.coeff β) = ∑ β ∈ S, φ β (p.coeff β) :=
      Finset.sum_subset Finset.subset_union_left fun β _ hnot ↦ by
        rw [MvPolynomial.notMem_support_iff.mp (by exact hnot : β ∉ p.support), map_zero]
    have hq : ∑ β ∈ q.support, φ β (q.coeff β) = ∑ β ∈ S, φ β (q.coeff β) :=
      Finset.sum_subset Finset.subset_union_right fun β _ hnot ↦ by
        rw [MvPolynomial.notMem_support_iff.mp (by exact hnot : β ∉ q.support), map_zero]
    rw [hpq, hp, hq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun β _ ↦ by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
  map_smul' r p := by
    simp only [RingHom.id_apply]
    rw [Finset.sum_subset MvPolynomial.support_smul (fun β _ hnot ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hnot, map_zero]), Finset.smul_sum]
    exact Finset.sum_congr rfl fun β _ ↦ by rw [MvPolynomial.coeff_smul, map_smul]

private lemma mvPolyLinearLift_monomial {M : Type*} [AddCommGroup M] [Module k M]
    (φ : (V →₀ ℕ) → k →ₗ[k] M) (β : V →₀ ℕ) (c : k) :
    mvPolyLinearLift V k φ (MvPolynomial.monomial β c) = φ β c := by
  classical
  change ∑ γ ∈ (MvPolynomial.monomial β c).support, φ γ ((MvPolynomial.monomial β c).coeff γ) =
    φ β c
  rw [Finset.sum_subset MvPolynomial.support_monomial_subset (fun γ _ hnot ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hnot, map_zero]), Finset.sum_singleton,
    MvPolynomial.coeff_monomial, ite_eq_left rfl]

/-- Graded free module of `n`-simplices satisfying `P`, shifted by LCM degrees. -/
noncomputable abbrev simplicialTermObj {ι : Type*} (u : ι → V →₀ ℕ) (P : Finset ι → Prop)
    (Idx : ℕ → Type u) (eIdx : ∀ n, Idx n ≃ {σ : Finset ι // P σ ∧ σ.card = n}) (n : ℕ) :
    TauCeti.GradedModuleCat.{u} (TauCeti.mvPolynomialGrade V k) :=
  TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k)
    (fun s : Idx n ↦ (((eIdx n s).1.sup u).degree : ℤ))

private noncomputable def simplicialDiffFace {ι : Type*} [LinearOrder ι] (u : ι → V →₀ ℕ)
    (P : Finset ι → Prop) (hP_mono : ∀ ⦃σ τ : Finset ι⦄, τ ⊆ σ → P σ → P τ)
    (Idx : ℕ → Type u) (eIdx : ∀ n, Idx n ≃ {σ : Finset ι // P σ ∧ σ.card = n}) (n : ℕ)
    (sub : {σ : Finset ι // P σ ∧ σ.card = n + 1}) :
    simplicialTermObj V k u P Idx eIdx n :=
  ∑ a ∈ sub.1.attach, faceSign sub.1 a.1 •
    (MvPolynomial.monomial (sub.1.sup u - (sub.1.erase a.1).sup u) (1 : k) •
      TauCeti.GradedModuleCat.freeGenerator (𝒜 := TauCeti.mvPolynomialGrade V k)
        (d := fun t : Idx n ↦ (((eIdx n t).1.sup u).degree : ℤ))
        ((eIdx n).symm ⟨sub.1.erase a.1, hP_mono (Finset.erase_subset a.1 sub.1) sub.2.1, by
          rw [Finset.card_erase_of_mem a.2, sub.2.2, Nat.add_sub_cancel]⟩))

/-- Differential morphism from `simplicialTermObj (n + 1)` to `simplicialTermObj n`. -/
noncomputable def simplicialDiffMor {ι : Type*} [LinearOrder ι] (u : ι → V →₀ ℕ)
    (P : Finset ι → Prop) (hP_mono : ∀ ⦃σ τ : Finset ι⦄, τ ⊆ σ → P σ → P τ)
    (Idx : ℕ → Type u) (eIdx : ∀ n, Idx n ≃ {σ : Finset ι // P σ ∧ σ.card = n}) (n : ℕ) :
    simplicialTermObj V k u P Idx eIdx (n + 1) ⟶ simplicialTermObj V k u P Idx eIdx n :=
  TauCeti.GradedModuleCat.freeLift fun s ↦
    let sub := eIdx (n + 1) s; let Fn := simplicialTermObj V k u P Idx eIdx n
    ⟨simplicialDiffFace V k u P hP_mono Idx eIdx n sub, Submodule.sum_mem _ fun a _ ↦ by
      let _ : SetLike.GradedSMul (TauCeti.mvPolynomialGrade V k) Fn.grading.piece := Fn.gradedSMul
      let t : Idx n := (eIdx n).symm ⟨sub.1.erase a.1,
        hP_mono (Finset.erase_subset a.1 sub.1) sub.2.1, by
          rw [Finset.card_erase_of_mem a.2, sub.2.2, Nat.add_sub_cancel]⟩
      have ht_face : (eIdx n t).1 = sub.1.erase a.1 := by simp [t]
      have hgen : TauCeti.GradedModuleCat.freeGenerator (𝒜 := TauCeti.mvPolynomialGrade V k)
          (d := fun t' : Idx n ↦ (((eIdx n t').1.sup u).degree : ℤ)) t ∈
          Fn.grading.piece (((eIdx n t).1.sup u).degree : ℤ) :=
        TauCeti.GradedModuleCat.freeGenerator_mem_free_piece t
      have hsmul := SetLike.GradedSMul.smul_mem
        (TauCeti.monomial_mem_mvPolynomialGrade V k (sub.1.sup u - (sub.1.erase a.1).sup u) 1) hgen
      rw [vadd_eq_add, ht_face, degree_sup_sub_add V (Finset.erase_subset a.1 sub.1) u] at hsmul
      change faceSign sub.1 a.1 • (MvPolynomial.monomial (sub.1.sup u - (sub.1.erase a.1).sup u) 1 •
        TauCeti.GradedModuleCat.freeGenerator t) ∈ Fn.grading.piece ((sub.1.sup u).degree : ℤ)
      exact zsmul_mem hsmul (faceSign sub.1 a.1)⟩

private lemma simplicialDiffMor_freeGenerator_symm {ι : Type*} [LinearOrder ι] (u : ι → V →₀ ℕ)
    (P : Finset ι → Prop) (hP_mono : ∀ ⦃σ τ : Finset ι⦄, τ ⊆ σ → P σ → P τ)
    (Idx : ℕ → Type u) (eIdx : ∀ m, Idx m ≃ {σ : Finset ι // P σ ∧ σ.card = m}) (m : ℕ)
    (sub : {σ : Finset ι // P σ ∧ σ.card = m + 1}) :
    (simplicialDiffMor V k u P hP_mono Idx eIdx m).hom
      (TauCeti.GradedModuleCat.freeGenerator (𝒜 := TauCeti.mvPolynomialGrade V k)
        (d := fun t : Idx (m + 1) ↦ (((eIdx (m + 1) t).1.sup u).degree : ℤ))
        ((eIdx (m + 1)).symm sub)) =
    ∑ a ∈ sub.1.attach, faceSign sub.1 a.1 •
      (MvPolynomial.monomial (sub.1.sup u - (sub.1.erase a.1).sup u) (1 : k) •
        TauCeti.GradedModuleCat.freeGenerator (𝒜 := TauCeti.mvPolynomialGrade V k)
          (d := fun t : Idx m ↦ (((eIdx m t).1.sup u).degree : ℤ))
          ((eIdx m).symm ⟨sub.1.erase a.1, hP_mono (Finset.erase_subset a.1 sub.1) sub.2.1, by
            rw [Finset.card_erase_of_mem a.2, sub.2.2, Nat.add_sub_cancel]⟩)) := by
  unfold simplicialDiffMor; rw [TauCeti.GradedModuleCat.freeLift_generator]; dsimp only
  rw [(eIdx (m + 1)).apply_symm_apply sub]; rfl

/-- Augmentation morphism from `simplicialTermObj 0` onto the graded quotient ring `R ⧸ I`. -/
noncomputable def simplicialAugMor {ι : Type*} (u : ι → V →₀ ℕ) (P : Finset ι → Prop)
    (Idx : ℕ → Type u) (eIdx : ∀ n, Idx n ≃ {σ : Finset ι // P σ ∧ σ.card = n})
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k)) :
    simplicialTermObj V k u P Idx eIdx 0 ⟶ TauCeti.quotientIdealObj V k I hI :=
  TauCeti.GradedModuleCat.freeLift fun s ↦ ⟨Ideal.Quotient.mk I 1, by
    have hdeg : (((eIdx 0 s).1.sup u).degree : ℤ) = 0 := by
      rw [Finset.card_eq_zero.mp (eIdx 0 s).2.2, Finset.sup_empty, bot_eq_zero,
        Finsupp.degree_eq_weight_one, map_zero, Nat.cast_zero]
    change Ideal.Quotient.mk I 1 ∈
      (TauCeti.quotientIdealObj V k I hI).grading.piece (((eIdx 0 s).1.sup u).degree : ℤ)
    rw [hdeg, TauCeti.mem_quotientIdealGrading_piece_iff]; exact ⟨1, SetLike.one_mem_graded _, rfl⟩⟩

private theorem simplicialDiff_comp_aug {ι : Type*} [LinearOrder ι] (u : ι → V →₀ ℕ)
    (P : Finset ι → Prop) (hP_mono : ∀ ⦃σ τ : Finset ι⦄, τ ⊆ σ → P σ → P τ)
    (Idx : ℕ → Type u) (eIdx : ∀ n, Idx n ≃ {σ : Finset ι // P σ ∧ σ.card = n})
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (hspan : I = Ideal.span (Set.range fun r : ι ↦ MvPolynomial.monomial (u r) (1 : k)))
    (x : simplicialTermObj V k u P Idx eIdx 1) :
    (simplicialAugMor V k u P Idx eIdx hI).hom
      ((simplicialDiffMor V k u P hP_mono Idx eIdx 0).hom x) = 0 := by
  suffices h : simplicialDiffMor V k u P hP_mono Idx eIdx 0 ≫
      simplicialAugMor V k u P Idx eIdx hI = 0 from
    LinearMap.congr_fun (congrArg TauCeti.GradedModuleCat.Hom.hom h) x
  apply TauCeti.GradedModuleCat.free_hom_ext; intro s
  rw [TauCeti.GradedModuleCat.hom_comp, LinearMap.comp_apply, TauCeti.GradedModuleCat.hom_zero,
    LinearMap.zero_apply]
  unfold simplicialDiffMor simplicialDiffFace simplicialAugMor
  rw [TauCeti.GradedModuleCat.freeLift_generator]; dsimp only; rw [map_sum]
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (eIdx 1 s).2.2
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [map_zsmul, LinearMap.map_smul, TauCeti.GradedModuleCat.freeLift_generator]; dsimp only
  have hsup : (eIdx 1 s).1.sup u - ((eIdx 1 s).1.erase a.1).sup u = u r := by
    have har : a.1 = r := Finset.mem_singleton.mp (hr ▸ a.2)
    have hsup1 : (eIdx 1 s).1.sup u = u r := by rw [hr, Finset.sup_singleton]
    have hsup0 : ((eIdx 1 s).1.erase a.1).sup u = 0 := by
      have her : (eIdx 1 s).1.erase a.1 = ∅ := by rw [har, hr, Finset.erase_singleton]
      rw [her, Finset.sup_empty, bot_eq_zero]
    rw [hsup1, hsup0, tsub_zero]
  have hq : MvPolynomial.monomial (u r) (1 : k) • (Ideal.Quotient.mk I 1 : MvPolynomial V k ⧸ I) =
      0 := by
    change Ideal.Quotient.mk I (MvPolynomial.monomial (u r) 1 * 1) = 0; rw [mul_one]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hspan ▸ Ideal.subset_span ⟨r, rfl⟩)
  rw [hsup, hq, zsmul_zero]

private theorem simplicialDiff_comp_diff {ι : Type*} [LinearOrder ι] (u : ι → V →₀ ℕ)
    (P : Finset ι → Prop) (hP_mono : ∀ ⦃σ τ : Finset ι⦄, τ ⊆ σ → P σ → P τ)
    (Idx : ℕ → Type u) (eIdx : ∀ n, Idx n ≃ {σ : Finset ι // P σ ∧ σ.card = n}) (n : ℕ)
    (x : simplicialTermObj V k u P Idx eIdx (n + 2)) :
    (simplicialDiffMor V k u P hP_mono Idx eIdx n).hom
      ((simplicialDiffMor V k u P hP_mono Idx eIdx (n + 1)).hom x) = 0 := by
  suffices h : simplicialDiffMor V k u P hP_mono Idx eIdx (n + 1) ≫
      simplicialDiffMor V k u P hP_mono Idx eIdx n = 0 from
    LinearMap.congr_fun (congrArg TauCeti.GradedModuleCat.Hom.hom h) x
  apply TauCeti.GradedModuleCat.free_hom_ext; intro s
  rw [TauCeti.GradedModuleCat.hom_comp, LinearMap.comp_apply, TauCeti.GradedModuleCat.hom_zero,
    LinearMap.zero_apply]
  conv_lhs =>
    arg 2; unfold simplicialDiffMor simplicialDiffFace
    rw [TauCeti.GradedModuleCat.freeLift_generator]
  dsimp only; rw [map_sum]
  let σ := (eIdx (n + 2) s).1
  have hPσ : P σ := (eIdx (n + 2) s).2.1
  have hcσ : σ.card = n + 2 := (eIdx (n + 2) s).2.2
  have hcard_er₂ : ∀ {a b : ι}, a ∈ σ → b ∈ σ → a ≠ b → ((σ.erase a).erase b).card = n :=
    fun {a b} ha hb hne ↦ by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hb⟩),
        Finset.card_erase_of_mem ha, hcσ]; omega
  let term (a b : ι) (hab : a ∈ σ ∧ b ∈ σ ∧ a ≠ b) : simplicialTermObj V k u P Idx eIdx n :=
    (faceSign σ a * faceSign (σ.erase a) b) •
      (MvPolynomial.monomial (σ.sup u - ((σ.erase a).erase b).sup u) (1 : k) •
        TauCeti.GradedModuleCat.freeGenerator (𝒜 := TauCeti.mvPolynomialGrade V k)
          (d := fun t : Idx n ↦ (((eIdx n t).1.sup u).degree : ℤ))
          ((eIdx n).symm ⟨(σ.erase a).erase b,
            hP_mono ((Finset.erase_subset b _).trans (Finset.erase_subset a σ)) hPσ,
            hcard_er₂ hab.1 hab.2.1 hab.2.2⟩))
  have hterm_add : ∀ {a b : ι} (hab : a ∈ σ ∧ b ∈ σ ∧ a ≠ b),
      term a b hab + term b a ⟨hab.2.1, hab.1, hab.2.2.symm⟩ = 0 := fun {a b} hab ↦ by
    have her : (σ.erase b).erase a = (σ.erase a).erase b := Finset.erase_right_comm
    have hsub : ((eIdx n).symm ⟨(σ.erase b).erase a,
        hP_mono ((Finset.erase_subset a _).trans (Finset.erase_subset b σ)) hPσ,
        hcard_er₂ hab.2.1 hab.1 hab.2.2.symm⟩ : Idx n) =
      (eIdx n).symm ⟨(σ.erase a).erase b,
        hP_mono ((Finset.erase_subset b _).trans (Finset.erase_subset a σ)) hPσ,
        hcard_er₂ hab.1 hab.2.1 hab.2.2⟩ := by congr 1; exact Subtype.ext her
    dsimp only [term]; rw [hsub]; simp_rw [her]
    rw [← add_zsmul, faceSign_erase_add_eq_zero hab.1 hab.2.1 hab.2.2, zero_zsmul]
  trans (∑ a ∈ σ.attach, ∑ b ∈ (σ.erase a.1).attach,
    term a.1 b.1 ⟨a.2, (Finset.mem_erase.mp b.2).2, (Finset.mem_erase.mp b.2).1.symm⟩ :
      simplicialTermObj V k u P Idx eIdx n)
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_zsmul, LinearMap.map_smul, simplicialDiffMor_freeGenerator_symm,
      Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hle1 : ((σ.erase a.1).erase b.1).sup u ≤ (σ.erase a.1).sup u :=
      Finset.sup_mono (Finset.erase_subset b.1 _)
    have hle2 : (σ.erase a.1).sup u ≤ σ.sup u := Finset.sup_mono (Finset.erase_subset a.1 σ)
    have hadd : (σ.sup u - (σ.erase a.1).sup u) +
        ((σ.erase a.1).sup u - ((σ.erase a.1).erase b.1).sup u) =
        σ.sup u - ((σ.erase a.1).erase b.1).sup u := by
      ext v; simp only [Finsupp.add_apply, Finsupp.tsub_apply]
      have := hle1 v; have := hle2 v; omega
    rw [smul_comm (MvPolynomial.monomial _ (1 : k)) (faceSign _ b.1), smul_smul, smul_smul,
      MvPolynomial.monomial_mul_monomial, one_mul, hadd]
  trans (∑ p ∈ (σ ×ˢ σ).filter (fun p ↦ p.1 ≠ p.2),
    (if h : p.1 ∈ σ ∧ p.2 ∈ σ ∧ p.1 ≠ p.2 then term p.1 p.2 h else 0) :
      simplicialTermObj V k u P Idx eIdx n)
  · rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun (x : Σ a : {x // x ∈ σ}, {y // y ∈ σ.erase a.1}) _ ↦ (x.1.1, x.2.1))
      (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨x.1.2, (Finset.mem_erase.mp x.2.2).2⟩, (Finset.mem_erase.mp x.2.2).1.symm⟩)
      (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ h ↦ by obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h; rfl)
      (fun p hp ↦ by
        obtain ⟨hp12, hne⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp12
        exact ⟨⟨⟨p.1, hp1⟩, ⟨p.2, Finset.mem_erase.mpr ⟨hne.symm, hp2⟩⟩⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩, rfl⟩)
      (fun x _ ↦ by
        have hx : x.1.1 ∈ σ ∧ x.2.1 ∈ σ ∧ x.1.1 ≠ x.2.1 :=
          ⟨x.1.2, (Finset.mem_erase.mp x.2.2).2, (Finset.mem_erase.mp x.2.2).1.symm⟩
        exact (dite_eq_left hx).symm)
  let Slt := (σ ×ˢ σ).filter fun p ↦ p.1 < p.2
  let Sgt := (σ ×ˢ σ).filter fun p ↦ p.2 < p.1
  have hunion : (σ ×ˢ σ).filter (fun p ↦ p.1 ≠ p.2) = Slt ∪ Sgt := by
    ext p; simp only [Slt, Sgt, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    exact ⟨fun ⟨hp, hne⟩ ↦ hne.lt_or_gt.imp (⟨hp, ·⟩) (⟨hp, ·⟩),
      fun h ↦ h.elim (fun ⟨hp, hlt⟩ ↦ ⟨hp, hlt.ne⟩) (fun ⟨hp, hgt⟩ ↦ ⟨hp, hgt.ne'⟩)⟩
  rw [hunion, Finset.sum_union (Finset.disjoint_left.mpr fun p h1 h2 ↦
    lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)]
  have hswap : (∑ p ∈ Sgt, if h : p.1 ∈ σ ∧ p.2 ∈ σ ∧ p.1 ≠ p.2 then term p.1 p.2 h else 0) =
      ∑ p ∈ Slt, if h : p.2 ∈ σ ∧ p.1 ∈ σ ∧ p.2 ≠ p.1 then term p.2 p.1 h else 0 :=
    Finset.sum_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ by
        obtain ⟨hp12, hgt⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp12
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp2, hp1⟩, hgt⟩)
      (fun _ _ _ _ h ↦ Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1)
      (fun q hq ↦ by
        obtain ⟨hq12, hlt⟩ := Finset.mem_filter.mp hq
        obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq12
        exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq2, hq1⟩, hlt⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  obtain ⟨hp12, hlt⟩ := Finset.mem_filter.mp hp; obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp12
  rw [dite_eq_left ⟨hp1, hp2, hlt.ne⟩, dite_eq_left ⟨hp2, hp1, hlt.ne'⟩]
  exact hterm_add ⟨hp1, hp2, hlt.ne⟩

private noncomputable def simplicialHomotopy {ι : Type*} [Fintype ι] [LinearOrder ι]
    (u : ι → V →₀ ℕ) (P : Finset ι → Prop)
    (hP_cone : ∀ α : V →₀ ℕ, (Finset.univ.filter fun r : ι ↦ u r ≤ α).Nonempty →
      ∃ a₀ ∈ Finset.univ.filter (fun r : ι ↦ u r ≤ α),
        ∀ σ ⊆ Finset.univ.filter (fun r : ι ↦ u r ≤ α), P σ ↔ P (insert a₀ σ))
    (Idx : ℕ → Type u) (eIdx : ∀ n, Idx n ≃ {σ : Finset ι // P σ ∧ σ.card = n}) (n : ℕ) :
    simplicialTermObj V k u P Idx eIdx n →ₗ[k] simplicialTermObj V k u P Idx eIdx (n + 1) := by
  classical
  refine DirectSum.toModule k (Idx n) (simplicialTermObj V k u P Idx eIdx (n + 1)) fun s ↦
    mvPolyLinearLift V k fun β ↦ ?_
  let τ := (eIdx n s).1; let α := β + τ.sup u; let Sα := Finset.univ.filter fun r : ι ↦ u r ≤ α
  by_cases hS : Sα.Nonempty
  · let a₀ := (hP_cone α hS).choose
    by_cases ha₀τ : a₀ ∉ τ
    · have hτS : τ ⊆ Sα := fun r hr ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ r, (Finset.le_sup (f := u) hr).trans (le_add_left le_rfl)⟩
      let s' : Idx (n + 1) := (eIdx (n + 1)).symm ⟨insert a₀ τ,
        ((hP_cone α hS).choose_spec.2 τ hτS).mp (eIdx n s).2.1,
        by rw [Finset.card_insert_of_notMem ha₀τ, (eIdx n s).2.2]⟩
      exact
        { toFun := fun c ↦ faceSign (insert a₀ τ) a₀ •
            (MvPolynomial.monomial (α - (insert a₀ τ).sup u) c •
              TauCeti.GradedModuleCat.freeGenerator s')
          map_add' := fun _ _ ↦ by rw [map_add (MvPolynomial.monomial _), add_smul, zsmul_add]
          map_smul' := fun r _ ↦ by
            simp only [RingHom.id_apply]
            rw [map_smul (MvPolynomial.monomial _), smul_assoc,
              smul_comm (faceSign (insert a₀ τ) a₀) r] }
    · exact 0
  · exact 0

private lemma simplicialHomotopy_monomial_freeGenerator {ι : Type*} [Fintype ι] [LinearOrder ι]
    (u : ι → V →₀ ℕ) (P : Finset ι → Prop)
    (hP_cone : ∀ α : V →₀ ℕ, (Finset.univ.filter fun r : ι ↦ u r ≤ α).Nonempty →
      ∃ a₀ ∈ Finset.univ.filter (fun r : ι ↦ u r ≤ α),
        ∀ σ ⊆ Finset.univ.filter (fun r : ι ↦ u r ≤ α), P σ ↔ P (insert a₀ σ))
    (Idx : ℕ → Type u) (eIdx : ∀ n, Idx n ≃ {σ : Finset ι // P σ ∧ σ.card = n}) (n : ℕ)
    (s : Idx n) (β : V →₀ ℕ) (c : k)
    (hS : (Finset.univ.filter fun r : ι ↦ u r ≤ β + (eIdx n s).1.sup u).Nonempty) :
    let τ := (eIdx n s).1; let α := β + τ.sup u; let a₀ := (hP_cone α hS).choose
    simplicialHomotopy V k u P hP_cone Idx eIdx n
      (MvPolynomial.monomial β c • TauCeti.GradedModuleCat.freeGenerator
        (𝒜 := TauCeti.mvPolynomialGrade V k)
        (d := fun t : Idx n ↦ (((eIdx n t).1.sup u).degree : ℤ)) s) =
    if ha₀τ : a₀ ∉ τ then
      faceSign (insert a₀ τ) a₀ • (MvPolynomial.monomial (α - (insert a₀ τ).sup u) c •
        TauCeti.GradedModuleCat.freeGenerator ((eIdx (n + 1)).symm ⟨insert a₀ τ,
          ((hP_cone α hS).choose_spec.2 τ fun r hr ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ r, (Finset.le_sup (f := u) hr).trans (le_add_left le_rfl)⟩).mp
            (eIdx n s).2.1, by rw [Finset.card_insert_of_notMem ha₀τ, (eIdx n s).2.2]⟩))
    else 0 := by
  classical
  intro τ α a₀
  have hlof : MvPolynomial.monomial β c • TauCeti.GradedModuleCat.freeGenerator
      (𝒜 := TauCeti.mvPolynomialGrade V k)
      (d := fun t : Idx n ↦ (((eIdx n t).1.sup u).degree : ℤ)) s =
      DirectSum.lof k (Idx n) (fun _ ↦ MvPolynomial V k) s (MvPolynomial.monomial β c) := by
    change _ = DirectSum.lof (MvPolynomial V k) (Idx n) (fun _ ↦ MvPolynomial V k) s _
    rw [TauCeti.GradedModuleCat.freeGenerator_eq_lof, ← map_smul, smul_eq_mul, mul_one]
  rw [hlof]; unfold simplicialHomotopy
  rw [DirectSum.toModule_lof, mvPolyLinearLift_monomial, dite_eq_left hS]; dsimp only
  by_cases ha₀τ : a₀ ∉ τ
  · rw [dite_eq_left ha₀τ, dite_eq_left ha₀τ]; rfl
  · rw [dite_eq_right ha₀τ, dite_eq_right ha₀τ]; rfl

private lemma eIdx_symm_eq {α : Type*} {Q : α → Prop} {I : Type*} (e : I ≃ {x : α // Q x})
    (sub : {x : α // Q x}) (y : I) (h : sub.1 = (e y).1) : e.symm sub = y :=
  e.injective ((e.apply_symm_apply sub).trans (Subtype.ext h))

private theorem simplicial_contracting_identity {ι : Type*} [Fintype ι] [LinearOrder ι]
    (u : ι → V →₀ ℕ) (P : Finset ι → Prop) (hP_mono : ∀ ⦃σ τ : Finset ι⦄, τ ⊆ σ → P σ → P τ)
    (hP_cone : ∀ α : V →₀ ℕ, (Finset.univ.filter fun r : ι ↦ u r ≤ α).Nonempty →
      ∃ a₀ ∈ Finset.univ.filter (fun r : ι ↦ u r ≤ α),
        ∀ σ ⊆ Finset.univ.filter (fun r : ι ↦ u r ≤ α), P σ ↔ P (insert a₀ σ))
    (Idx : ℕ → Type u) (eIdx : ∀ m, Idx m ≃ {σ : Finset ι // P σ ∧ σ.card = m}) (n : ℕ)
    (z : simplicialTermObj V k u P Idx eIdx (n + 1)) :
    (simplicialDiffMor V k u P hP_mono Idx eIdx (n + 1)).hom
      (simplicialHomotopy V k u P hP_cone Idx eIdx (n + 1) z) +
    simplicialHomotopy V k u P hP_cone Idx eIdx n
      ((simplicialDiffMor V k u P hP_mono Idx eIdx n).hom z) = z := by
  classical
  have hcone_eq : ∀ {γ₁ γ₂ : V →₀ ℕ} (h₁ : (Finset.univ.filter fun r : ι ↦ u r ≤ γ₁).Nonempty)
      (h₂ : (Finset.univ.filter fun r : ι ↦ u r ≤ γ₂).Nonempty),
      γ₁ = γ₂ → (hP_cone γ₁ h₁).choose = (hP_cone γ₂ h₂).choose := by rintro _ _ _ _ rfl; rfl
  let LHS : simplicialTermObj V k u P Idx eIdx (n + 1) →ₗ[k]
      simplicialTermObj V k u P Idx eIdx (n + 1) :=
    ((simplicialDiffMor V k u P hP_mono Idx eIdx (n + 1)).hom.restrictScalars k).comp
      (simplicialHomotopy V k u P hP_cone Idx eIdx (n + 1)) +
    (simplicialHomotopy V k u P hP_cone Idx eIdx n).comp
      ((simplicialDiffMor V k u P hP_mono Idx eIdx n).hom.restrictScalars k)
  change LHS z = z
  induction z using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy]
  | of s p =>
      have hof : DirectSum.of (fun _ : Idx (n + 1) ↦ MvPolynomial V k) s p =
          p • TauCeti.GradedModuleCat.freeGenerator (𝒜 := TauCeti.mvPolynomialGrade V k)
            (d := fun t : Idx (n + 1) ↦ (((eIdx (n + 1) t).1.sup u).degree : ℤ)) s := by
        rw [TauCeti.GradedModuleCat.freeGenerator_eq_lof, ← map_smul, smul_eq_mul, mul_one,
          DirectSum.lof_eq_of]
      rw [hof, MvPolynomial.as_sum p, Finset.sum_smul, map_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      set c := p.coeff β; let τ := (eIdx (n + 1) s).1
      have hPτ : P τ := (eIdx (n + 1) s).2.1
      have hcτ : τ.card = n + 1 := (eIdx (n + 1) s).2.2
      obtain ⟨r₁, hr₁⟩ : τ.Nonempty := Finset.card_pos.mp (by omega)
      let α := β + τ.sup u
      have hS : (Finset.univ.filter fun r : ι ↦ u r ≤ α).Nonempty := ⟨r₁,
        Finset.mem_filter.mpr ⟨Finset.mem_univ r₁, (Finset.le_sup (f := u) hr₁).trans le_add_self⟩⟩
      let a₀ := (hP_cone α hS).choose
      have ha₀_le : u a₀ ≤ α := (Finset.mem_filter.mp (hP_cone α hS).choose_spec.1).2
      change (simplicialDiffMor V k u P hP_mono Idx eIdx (n + 1)).hom
          (simplicialHomotopy V k u P hP_cone Idx eIdx (n + 1)
            (MvPolynomial.monomial β c • TauCeti.GradedModuleCat.freeGenerator s)) +
        simplicialHomotopy V k u P hP_cone Idx eIdx n
          ((simplicialDiffMor V k u P hP_mono Idx eIdx n).hom
            (MvPolynomial.monomial β c • TauCeti.GradedModuleCat.freeGenerator s)) =
        MvPolynomial.monomial β c • TauCeti.GradedModuleCat.freeGenerator s
      rw [simplicialHomotopy_monomial_freeGenerator V k u P hP_cone Idx eIdx (n + 1) s β c hS]
      have hd_expand : (simplicialDiffMor V k u P hP_mono Idx eIdx n).hom
          (MvPolynomial.monomial β c • TauCeti.GradedModuleCat.freeGenerator s) =
          ∑ b ∈ τ.attach, faceSign τ b.1 •
            (MvPolynomial.monomial (β + (τ.sup u - (τ.erase b.1).sup u)) c •
              TauCeti.GradedModuleCat.freeGenerator
                ((eIdx n).symm ⟨τ.erase b.1, hP_mono (Finset.erase_subset b.1 τ) hPτ, by
                  rw [Finset.card_erase_of_mem b.2, hcτ, Nat.add_sub_cancel]⟩)) := by
        unfold simplicialDiffMor simplicialDiffFace
        rw [LinearMap.map_smul, TauCeti.GradedModuleCat.freeLift_generator]; dsimp only
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [smul_comm (MvPolynomial.monomial β c) (faceSign τ b.1), smul_smul,
          MvPolynomial.monomial_mul_monomial, mul_one]
      rw [hd_expand, map_sum]
      by_cases ha₀τ : a₀ ∉ τ
      · rw [dite_eq_left ha₀τ, map_zsmul, LinearMap.map_smul, simplicialDiffMor_freeGenerator_symm]
        dsimp only
        let σ := insert a₀ τ
        have hPσ : P σ := ((hP_cone α hS).choose_spec.2 τ fun r hr ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ r, (Finset.le_sup (f := u) hr).trans le_add_self⟩).mp hPτ
        have hσ_le : σ.sup u ≤ α := Finset.sup_insert.trans_le (sup_le ha₀_le le_add_self)
        let embAttach : {x // x ∈ τ} ↪ {x // x ∈ σ} :=
          ⟨fun b ↦ ⟨b.1, Finset.mem_insert_of_mem b.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
        have hattach_split :
            ∀ f : {x // x ∈ σ} → DirectSum (Idx (n + 1)) (fun _ ↦ MvPolynomial V k),
            ∑ x ∈ σ.attach, f x = f ⟨a₀, Finset.mem_insert_self a₀ τ⟩ +
              ∑ b ∈ τ.attach, f (embAttach b) := fun f ↦ by
          have hmap : σ.attach = insert ⟨a₀, Finset.mem_insert_self a₀ τ⟩
              (τ.attach.map embAttach) := by
            ext ⟨x, hx⟩; simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_map,
              true_iff, true_and]
            exact (Finset.mem_insert.mp hx).elim (fun h ↦ Or.inl (by subst h; rfl))
              (fun hxτ ↦ Or.inr ⟨⟨x, hxτ⟩, rfl⟩)
          have hnot : (⟨a₀, Finset.mem_insert_self a₀ τ⟩ : {x // x ∈ σ}) ∉
              τ.attach.map embAttach := fun hmem ↦ by
            obtain ⟨⟨x, hx⟩, _, heq⟩ := Finset.mem_map.mp hmem
            have hxa : x = a₀ := congrArg Subtype.val heq; exact ha₀τ (hxa ▸ hx)
          rw [hmap, Finset.sum_insert hnot, Finset.sum_map]
        rw [hattach_split, smul_add, zsmul_add, Finset.smul_sum, Finset.smul_sum, add_assoc,
          ← Finset.sum_add_distrib]
        have hexp : (α - σ.sup u) + (σ.sup u - (σ.erase a₀).sup u) = β := by
          rw [Finset.erase_insert ha₀τ,
            tsub_add_tsub_cancel hσ_le (Finset.sup_mono (Finset.subset_insert a₀ τ))]
          exact add_tsub_cancel_right β (τ.sup u)
        conv_lhs =>
          arg 1
          rw [eIdx_symm_eq (eIdx (n + 1)) _ s (Finset.erase_insert ha₀τ),
            smul_comm (MvPolynomial.monomial (α - σ.sup u) c) (faceSign σ a₀), ← mul_zsmul,
            faceSign_mul_self, one_zsmul, smul_smul, MvPolynomial.monomial_mul_monomial, mul_one,
            hexp]
        refine (add_eq_left (M := DirectSum (Idx (n + 1)) (fun _ ↦ MvPolynomial V k))).mpr
          (Finset.sum_eq_zero
            (M := DirectSum (Idx (n + 1)) (fun _ ↦ MvPolynomial V k)) fun b _ ↦ ?_)
        rw [map_zsmul]
        let tb : Idx n := (eIdx n).symm ⟨τ.erase b.1, hP_mono (Finset.erase_subset b.1 τ) hPτ, by
          rw [Finset.card_erase_of_mem b.2, hcτ, Nat.add_sub_cancel]⟩
        have htb_face : (eIdx n tb).1 = τ.erase b.1 := by simp [tb]
        have hα_b : (β + (τ.sup u - (τ.erase b.1).sup u)) + (eIdx n tb).1.sup u = α := by
          rw [htb_face, add_assoc,
            tsub_add_cancel_of_le (Finset.sup_mono (Finset.erase_subset _ _))]
        have hSb : (Finset.univ.filter fun r : ι ↦
            u r ≤ (β + (τ.sup u - (τ.erase b.1).sup u)) + (eIdx n tb).1.sup u).Nonempty :=
          hα_b.symm ▸ hS
        rw [simplicialHomotopy_monomial_freeGenerator V k u P hP_cone Idx eIdx n tb _ c hSb]
        have ha₀_eq : (hP_cone _ hSb).choose = a₀ := hcone_eq hSb hS hα_b
        have hnot_b : (hP_cone _ hSb).choose ∉ (eIdx n tb).1 :=
          ha₀_eq ▸ fun hm ↦ ha₀τ (Finset.erase_subset b.1 τ (htb_face ▸ hm))
        rw [dite_eq_left hnot_b]
        have her_b : σ.erase b.1 = insert a₀ (τ.erase b.1) :=
          Finset.erase_insert_of_ne fun h ↦ ha₀τ (h ▸ b.2)
        have hins_eq : insert (hP_cone _ hSb).choose (eIdx n tb).1 = σ.erase b.1 := by
          rw [ha₀_eq, htb_face, her_b]
        have hP_er : P (σ.erase b.1) := hP_mono (Finset.erase_subset b.1 σ) hPσ
        have hc_er : (σ.erase b.1).card = n + 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem b.2),
            Finset.card_insert_of_notMem ha₀τ, hcτ]; rfl
        let sb : Idx (n + 1) := (eIdx (n + 1)).symm ⟨σ.erase b.1, hP_er, hc_er⟩
        have hsb_face : (eIdx (n + 1) sb).1 = σ.erase b.1 := by simp [sb]
        have hexp1 : (α - σ.sup u) + (σ.sup u - (σ.erase b.1).sup u) = α - (σ.erase b.1).sup u :=
          tsub_add_tsub_cancel hσ_le (Finset.sup_mono (Finset.erase_subset b.1 σ))
        have hexp2 : ((β + (τ.sup u - (τ.erase b.1).sup u)) + (eIdx n tb).1.sup u) -
            (insert (hP_cone _ hSb).choose (eIdx n tb).1).sup u = α - (σ.erase b.1).sup u := by
          rw [hins_eq, hα_b]
        have hsign_eq : faceSign (insert (hP_cone _ hSb).choose (eIdx n tb).1)
            (hP_cone _ hSb).choose = faceSign (insert a₀ (τ.erase b.1)) a₀ := by
          rw [hins_eq, ha₀_eq, her_b]
        have hP_ins : P (insert (hP_cone _ hSb).choose (eIdx n tb).1) := hins_eq ▸ hP_er
        have hc_ins : (insert (hP_cone _ hSb).choose (eIdx n tb).1).card = n + 1 :=
          hins_eq ▸ hc_er
        change faceSign σ a₀ • (MvPolynomial.monomial (α - σ.sup u) c •
            (faceSign σ b.1 •
              (MvPolynomial.monomial (σ.sup u - (σ.erase b.1).sup u) (1 : k) •
                TauCeti.GradedModuleCat.freeGenerator
                  ((eIdx (n + 1)).symm ⟨σ.erase b.1, hP_er, hc_er⟩)))) +
          faceSign τ b.1 • (faceSign (insert (hP_cone _ hSb).choose (eIdx n tb).1)
              (hP_cone _ hSb).choose •
            (MvPolynomial.monomial (((β + (τ.sup u - (τ.erase b.1).sup u)) +
                (eIdx n tb).1.sup u) - (insert (hP_cone _ hSb).choose (eIdx n tb).1).sup u) c •
              TauCeti.GradedModuleCat.freeGenerator
                ((eIdx (n + 1)).symm ⟨insert (hP_cone _ hSb).choose (eIdx n tb).1,
                  hP_ins, hc_ins⟩))) = 0
        rw [eIdx_symm_eq (eIdx (n + 1)) _ sb hsb_face.symm,
          eIdx_symm_eq (eIdx (n + 1)) _ sb (hins_eq.trans hsb_face.symm), hsign_eq, hexp2,
          smul_comm (MvPolynomial.monomial (α - σ.sup u) c) (faceSign σ b.1), ← mul_zsmul,
          smul_smul, MvPolynomial.monomial_mul_monomial, mul_one, hexp1, ← mul_zsmul,
          ← add_zsmul, faceSign_insert_add_eq_zero ha₀τ b.2, zero_zsmul]
      · rw [dite_eq_right ha₀τ, map_zero, zero_add]
        have ha₀_mem : a₀ ∈ τ := Decidable.not_not.mp ha₀τ
        refine (Finset.sum_eq_single (M := DirectSum (Idx (n + 1)) (fun _ ↦ MvPolynomial V k))
          ⟨a₀, ha₀_mem⟩ (fun b _ hne ↦ ?_)
          (fun hnot ↦ absurd (Finset.mem_attach _ _) hnot)).trans ?_
        · rw [map_zsmul]
          let tb : Idx n := (eIdx n).symm ⟨τ.erase b.1, hP_mono (Finset.erase_subset b.1 τ) hPτ, by
            rw [Finset.card_erase_of_mem b.2, hcτ, Nat.add_sub_cancel]⟩
          have htb_face : (eIdx n tb).1 = τ.erase b.1 := by simp [tb]
          have hα_b : (β + (τ.sup u - (τ.erase b.1).sup u)) + (eIdx n tb).1.sup u = α := by
            rw [htb_face, add_assoc,
              tsub_add_cancel_of_le (Finset.sup_mono (Finset.erase_subset b.1 τ))]
          have hSb : (Finset.univ.filter fun r : ι ↦
              u r ≤ (β + (τ.sup u - (τ.erase b.1).sup u)) + (eIdx n tb).1.sup u).Nonempty :=
            hα_b.symm ▸ hS
          rw [simplicialHomotopy_monomial_freeGenerator V k u P hP_cone Idx eIdx n tb _ c hSb]
          have ha₀_in : ¬ ((hP_cone _ hSb).choose ∉ (eIdx n tb).1) := by
            rw [not_not, hcone_eq hSb hS hα_b, htb_face]
            exact Finset.mem_erase.mpr ⟨fun h ↦ hne (Subtype.ext h.symm), ha₀_mem⟩
          rw [dite_eq_right ha₀_in, zsmul_zero]
        · rw [map_zsmul]
          let ta : Idx n := (eIdx n).symm ⟨τ.erase a₀, hP_mono (Finset.erase_subset a₀ τ) hPτ, by
            rw [Finset.card_erase_of_mem ha₀_mem, hcτ, Nat.add_sub_cancel]⟩
          have hta_face : (eIdx n ta).1 = τ.erase a₀ := by simp [ta]
          have hα_a : (β + (τ.sup u - (τ.erase a₀).sup u)) + (eIdx n ta).1.sup u = α := by
            rw [hta_face, add_assoc,
              tsub_add_cancel_of_le (Finset.sup_mono (Finset.erase_subset a₀ τ))]
          have hSa : (Finset.univ.filter fun r : ι ↦
              u r ≤ (β + (τ.sup u - (τ.erase a₀).sup u)) + (eIdx n ta).1.sup u).Nonempty :=
            hα_a.symm ▸ hS
          rw [simplicialHomotopy_monomial_freeGenerator V k u P hP_cone Idx eIdx n ta _ c hSa]
          have ha₀_eq : (hP_cone _ hSa).choose = a₀ := hcone_eq hSa hS hα_a
          have hnot_a : (hP_cone _ hSa).choose ∉ (eIdx n ta).1 := by
            rw [ha₀_eq, hta_face]; exact Finset.notMem_erase a₀ τ
          rw [dite_eq_left hnot_a]
          have hins_a : insert (hP_cone _ hSa).choose (eIdx n ta).1 = (eIdx (n + 1) s).1 := by
            rw [ha₀_eq, hta_face]; exact Finset.insert_erase ha₀_mem
          have hexp_a : ((β + (τ.sup u - (τ.erase a₀).sup u)) + (eIdx n ta).1.sup u) -
              (insert (hP_cone _ hSa).choose (eIdx n ta).1).sup u = β := by
            rw [hins_a, hα_a]; exact add_tsub_cancel_right β (τ.sup u)
          have hsign_a : faceSign (insert (hP_cone _ hSa).choose (eIdx n ta).1)
              (hP_cone _ hSa).choose = faceSign τ a₀ := by rw [hins_a, ha₀_eq]
          rw [eIdx_symm_eq (eIdx (n + 1)) _ s hins_a, hexp_a, hsign_a, ← mul_zsmul,
            faceSign_mul_self, one_zsmul]

/-- Graded simplicial subcomplex free resolution of `MvPolynomial V k ⧸ I` supported on faces
satisfying `P`, assuming downward closure and the cone contractibility condition `hP_cone`. -/
noncomputable def simplicialSubcomplexResolution {ι : Type*} [Fintype ι] [LinearOrder ι]
    (u : ι → V →₀ ℕ) (P : Finset ι → Prop) (hP_empty : P ∅)
    (hP_mono : ∀ ⦃σ τ : Finset ι⦄, τ ⊆ σ → P σ → P τ)
    (hP_cone : ∀ α : V →₀ ℕ, (Finset.univ.filter fun r : ι ↦ u r ≤ α).Nonempty →
      ∃ a₀ ∈ Finset.univ.filter (fun r : ι ↦ u r ≤ α),
        ∀ σ ⊆ Finset.univ.filter (fun r : ι ↦ u r ≤ α), P σ ↔ P (insert a₀ σ))
    (Idx : ℕ → Type u) (eIdx : ∀ n, Idx n ≃ {σ : Finset ι // P σ ∧ σ.card = n})
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (hspan : I = Ideal.span (Set.range fun r : ι ↦ MvPolynomial.monomial (u r) (1 : k))) :
    TauCeti.GradedProjectiveResolution.{u, u, u, u} (TauCeti.mvPolynomialGrade V k)
      (TauCeti.quotientIdealObj V k I hI).grading where
  X n := (simplicialTermObj V k u P Idx eIdx n).carrier
  addCommGroup n := (simplicialTermObj V k u P Idx eIdx n).isAddCommGroup
  module n := (simplicialTermObj V k u P Idx eIdx n).isModule
  moduleBase n := (simplicialTermObj V k u P Idx eIdx n).isModuleBase
  isScalarTower n := (simplicialTermObj V k u P Idx eIdx n).isScalarTower
  grading n := (simplicialTermObj V k u P Idx eIdx n).grading
  gradedSMul n := (simplicialTermObj V k u P Idx eIdx n).gradedSMul
  projective n := Module.Projective.directSum_iff.mpr fun _ ↦ inferInstance
  d n := (simplicialDiffMor V k u P hP_mono Idx eIdx n).hom
  π := (simplicialAugMor V k u P Idx eIdx hI).hom
  isHomogeneous_d n := (simplicialDiffMor V k u P hP_mono Idx eIdx n).isHomogeneous
  isHomogeneous_π := (simplicialAugMor V k u P Idx eIdx hI).isHomogeneous
  surjective_π y := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨f • TauCeti.GradedModuleCat.freeGenerator ((eIdx 0).symm ⟨∅, hP_empty,
      Finset.card_empty⟩), ?_⟩
    unfold simplicialAugMor; rw [LinearMap.map_smul, TauCeti.GradedModuleCat.freeLift_generator]
    dsimp only; change Ideal.Quotient.mk I (f * 1) = Ideal.Quotient.mk I f; rw [mul_one]
  exact_d_π z := by
    refine ⟨fun hz ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ simplicialDiff_comp_aug V k u P hP_mono Idx eIdx hI
      hspan x⟩
    classical
    let s₀ : Idx 0 := (eIdx 0).symm ⟨∅, hP_empty, Finset.card_empty⟩
    have hs_uniq : ∀ s : Idx 0, s = s₀ := fun s ↦ (eIdx 0).injective <| by
      rw [Equiv.apply_symm_apply]; exact Subtype.ext (Finset.card_eq_zero.mp (eIdx 0 s).2.2)
    have hz_eq : z = z s₀ • TauCeti.GradedModuleCat.freeGenerator s₀ := by
      refine DirectSum.induction_on z (by simp) ?_ (fun x y hx hy ↦ by
        rw [DirectSum.add_apply, add_smul, ← hx, ← hy])
      intro i a; cases hs_uniq i
      rw [DirectSum.of_eq_same, TauCeti.GradedModuleCat.freeGenerator_eq_lof, ← map_smul,
        smul_eq_mul, mul_one, DirectSum.lof_eq_of]
    have hmemI : z s₀ ∈ I := by
      change (simplicialAugMor V k u P Idx eIdx hI).hom z = 0 at hz; unfold simplicialAugMor at hz
      rw [hz_eq, LinearMap.map_smul, TauCeti.GradedModuleCat.freeLift_generator] at hz
      dsimp only at hz; change Ideal.Quotient.mk I (z s₀ * 1) = 0 at hz; rw [mul_one] at hz
      exact Ideal.Quotient.eq_zero_iff_mem.mp hz
    have hrange_img : (Set.range fun r : ι ↦ MvPolynomial.monomial (u r) (1 : k)) =
        (fun α : V →₀ ℕ ↦ MvPolynomial.monomial α (1 : k)) '' Set.range u := by ext p; simp
    rw [hspan, hrange_img, MvPolynomial.mem_ideal_span_monomial_image] at hmemI
    refine ⟨simplicialHomotopy V k u P hP_cone Idx eIdx 0 z, ?_⟩
    conv_lhs => rw [hz_eq, MvPolynomial.as_sum (z s₀), Finset.sum_smul, map_sum, map_sum]
    conv_rhs => rw [hz_eq, MvPolynomial.as_sum (z s₀), Finset.sum_smul]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    obtain ⟨_, ⟨r₁, rfl⟩, hr₁β⟩ := hmemI β hβ
    have hs₀_empty : (eIdx 0 s₀).1 = ∅ := by simp [s₀]
    have hsup0 : (eIdx 0 s₀).1.sup u = 0 := by rw [hs₀_empty, Finset.sup_empty, bot_eq_zero]
    have hS : (Finset.univ.filter fun r : ι ↦ u r ≤ β + (eIdx 0 s₀).1.sup u).Nonempty :=
      ⟨r₁, Finset.mem_filter.mpr ⟨Finset.mem_univ r₁, by rwa [hsup0, add_zero]⟩⟩
    rw [simplicialHomotopy_monomial_freeGenerator V k u P hP_cone Idx eIdx 0 s₀ β _ hS]
    have hnot : (hP_cone (β + (eIdx 0 s₀).1.sup u) hS).choose ∉ (eIdx 0 s₀).1 := by simp [hs₀_empty]
    rw [dite_eq_left hnot, map_zsmul, LinearMap.map_smul, simplicialDiffMor_freeGenerator_symm]
    dsimp only; set a₀ := (hP_cone (β + (eIdx 0 s₀).1.sup u) hS).choose
    have ha₀_le : u a₀ ≤ β :=
      ((Finset.mem_filter.mp (hP_cone _ hS).choose_spec.1).2).trans_eq (by rw [hsup0, add_zero])
    have hins0 : insert a₀ (eIdx 0 s₀).1 = {a₀} := by simp [hs₀_empty]
    rw [Finset.sum_eq_single (M := DirectSum (Idx 0) (fun _ ↦ MvPolynomial V k))
        ⟨a₀, Finset.mem_insert_self a₀ _⟩
        (fun b _ hne ↦ absurd (Subtype.ext (Finset.mem_singleton.mp (hins0 ▸ b.2))) hne)
        (fun hnot' ↦ absurd (Finset.mem_attach _ _) hnot')]
    dsimp only; rw [hs_uniq ((eIdx 0).symm _)]
    have hexp : (β + (eIdx 0 s₀).1.sup u - (insert a₀ (eIdx 0 s₀).1).sup u) +
        ((insert a₀ (eIdx 0 s₀).1).sup u - ((insert a₀ (eIdx 0 s₀).1).erase a₀).sup u) = β := by
      rw [hins0, hsup0, add_zero, Finset.erase_singleton, Finset.sup_singleton, Finset.sup_empty,
        bot_eq_zero, tsub_zero]; exact tsub_add_cancel_of_le ha₀_le
    rw [show faceSign (insert a₀ (eIdx 0 s₀).1) a₀ = 1 by rw [hins0, faceSign_singleton],
      one_zsmul, one_zsmul, smul_smul, MvPolynomial.monomial_mul_monomial, mul_one, hexp]
  exact_d_d n z := by
    refine ⟨fun hz ↦ ⟨simplicialHomotopy V k u P hP_cone Idx eIdx (n + 1) z, ?_⟩,
      fun ⟨x, hx⟩ ↦ hx ▸ simplicialDiff_comp_diff V k u P hP_mono Idx eIdx n x⟩
    have hid := simplicial_contracting_identity V k u P hP_mono hP_cone Idx eIdx n z
    change (simplicialDiffMor V k u P hP_mono Idx eIdx n).hom z = 0 at hz
    rwa [hz, map_zero, add_zero] at hid

/-- Graded isomorphism identifying the `n`-th term of `simplicialSubcomplexResolution` with the
graded free module on `Idx n` with basis degrees `((eIdx n s).1.sup u).degree`. -/
noncomputable def simplicialSubcomplexTermIsoFree {ι : Type*} [Fintype ι] [LinearOrder ι]
    (u : ι → V →₀ ℕ) (P : Finset ι → Prop) (hP_empty : P ∅)
    (hP_mono : ∀ ⦃σ τ : Finset ι⦄, τ ⊆ σ → P σ → P τ)
    (hP_cone : ∀ α : V →₀ ℕ, (Finset.univ.filter fun r : ι ↦ u r ≤ α).Nonempty →
      ∃ a₀ ∈ Finset.univ.filter (fun r : ι ↦ u r ≤ α),
        ∀ σ ⊆ Finset.univ.filter (fun r : ι ↦ u r ≤ α), P σ ↔ P (insert a₀ σ))
    (Idx : ℕ → Type u) (eIdx : ∀ n, Idx n ≃ {σ : Finset ι // P σ ∧ σ.card = n})
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (hspan : I = Ideal.span (Set.range fun r : ι ↦ MvPolynomial.monomial (u r) (1 : k))) (n : ℕ) :
    (simplicialSubcomplexResolution V k u P hP_empty hP_mono hP_cone Idx eIdx hI hspan).termObj n ≅
      TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k)
        (fun s : Idx n ↦ (((eIdx n s).1.sup u).degree : ℤ)) := by
  unfold simplicialSubcomplexResolution; exact Iso.refl _

/-- Minimality criterion for `simplicialSubcomplexResolution`: the resolution is minimal whenever
dropping any vertex from a face `σ` satisfying `P σ` strictly decreases its LCM exponent `σ.sup u`.
-/
theorem isMinimal_simplicialSubcomplexResolution {ι : Type*} [Fintype ι] [LinearOrder ι]
    (u : ι → V →₀ ℕ) (P : Finset ι → Prop) (hP_empty : P ∅)
    (hP_mono : ∀ ⦃σ τ : Finset ι⦄, τ ⊆ σ → P σ → P τ)
    (hP_cone : ∀ α : V →₀ ℕ, (Finset.univ.filter fun r : ι ↦ u r ≤ α).Nonempty →
      ∃ a₀ ∈ Finset.univ.filter (fun r : ι ↦ u r ≤ α),
        ∀ σ ⊆ Finset.univ.filter (fun r : ι ↦ u r ≤ α), P σ ↔ P (insert a₀ σ))
    (Idx : ℕ → Type u) (eIdx : ∀ n, Idx n ≃ {σ : Finset ι // P σ ∧ σ.card = n})
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (hspan : I = Ideal.span (Set.range fun r : ι ↦ MvPolynomial.monomial (u r) (1 : k)))
    (hstrict : ∀ ⦃σ : Finset ι⦄, P σ → ∀ a ∈ σ, (σ.erase a).sup u ≠ σ.sup u) :
    (simplicialSubcomplexResolution V k u P hP_empty hP_mono hP_cone Idx eIdx hI hspan).IsMinimal :=
  by
  classical
  rw [TauCeti.GradedProjectiveResolution.isMinimal_iff]; unfold simplicialSubcomplexResolution
  intro n x; let x' : DirectSum (Idx (n + 1)) (fun _ ↦ MvPolynomial V k) := x
  change (simplicialDiffMor V k u P hP_mono Idx eIdx n).hom x' ∈
    (⨆ (i : ℤ) (_ : 0 < i), TauCeti.mvPolynomialGrade V k i) •
      (⊤ : Submodule k (simplicialTermObj V k u P Idx eIdx n))
  induction x' using DirectSum.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | of s p =>
      have hof : DirectSum.of (fun _ : Idx (n + 1) ↦ MvPolynomial V k) s p =
          p • TauCeti.GradedModuleCat.freeGenerator (𝒜 := TauCeti.mvPolynomialGrade V k)
            (d := fun t : Idx (n + 1) ↦ (((eIdx (n + 1) t).1.sup u).degree : ℤ)) s := by
        rw [TauCeti.GradedModuleCat.freeGenerator_eq_lof, ← map_smul, smul_eq_mul, mul_one,
          DirectSum.lof_eq_of]
      rw [hof, LinearMap.map_smul]; unfold simplicialDiffMor simplicialDiffFace
      rw [TauCeti.GradedModuleCat.freeLift_generator]; dsimp only; rw [Finset.smul_sum]
      refine Submodule.sum_mem _ fun a _ ↦ ?_
      let σ := (eIdx (n + 1) s).1; let δ := σ.sup u - (σ.erase a.1).sup u
      have hδ_ne : δ ≠ 0 := fun h0 ↦ hstrict (eIdx (n + 1) s).2.1 a.1 a.2
        (le_antisymm (Finset.sup_mono (Finset.erase_subset a.1 σ)) (tsub_eq_zero_iff_le.mp h0))
      have hδ_pos : 0 < δ.degree :=
        Nat.pos_of_ne_zero ((Finsupp.degree_eq_zero_iff δ).not.mpr hδ_ne)
      have hprod_pos : p * MvPolynomial.monomial δ (1 : k) ∈
          ⨆ (i : ℤ) (_ : 0 < i), TauCeti.mvPolynomialGrade V k i := by
        rw [MvPolynomial.as_sum p, Finset.sum_mul]; refine Submodule.sum_mem _ fun β _ ↦ ?_
        rw [MvPolynomial.monomial_mul_monomial, mul_one]
        have hdeg_pos : (0 : ℤ) < ((β + δ).degree : ℤ) := by
          have : (β + δ).degree = β.degree + δ.degree := by
            simp only [Finsupp.degree_eq_weight_one, map_add]
          omega
        exact Submodule.mem_iSup_of_mem ((β + δ).degree : ℤ) (Submodule.mem_iSup_of_mem hdeg_pos
          (TauCeti.monomial_mem_mvPolynomialGrade V k (β + δ) _))
      rw [smul_comm p (faceSign σ a.1), smul_smul]
      exact zsmul_mem (Submodule.smul_mem_smul hprod_pos Submodule.mem_top) (faceSign σ a.1)

/-- Index type of `n`-element subsets of `Fin m` lifted to `Type u` for `taylorResolution`. -/
abbrev TaylorFaceIdx (m n : ℕ) : Type u := ULift.{u} {σ : Finset (Fin m) // σ.card = n}

/-- Equivalence between `TaylorFaceIdx m n` and `{σ : Finset (Fin m) // True ∧ σ.card = n}`. -/
abbrev taylorFaceIdxEquiv (m n : ℕ) :
    TaylorFaceIdx.{u} m n ≃ {σ : Finset (Fin m) // True ∧ σ.card = n} :=
  Equiv.ulift.trans ⟨fun s ↦ ⟨s.1, trivial, s.2⟩, fun s ↦ ⟨s.1, s.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- **Taylor free resolution** of `MvPolynomial V k ⧸ I` associated to a monomial generating tuple
`u : Fin m → V →₀ ℕ` with `I = Ideal.span (Set.range fun r ↦ monomial (u r) 1)`. -/
noncomputable def taylorResolution {m : ℕ} (u : Fin m → V →₀ ℕ)
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (hspan : I = Ideal.span (Set.range fun r : Fin m ↦ MvPolynomial.monomial (u r) (1 : k))) :
    TauCeti.GradedProjectiveResolution.{u, u, u, u} (TauCeti.mvPolynomialGrade V k)
      (TauCeti.quotientIdealObj V k I hI).grading :=
  simplicialSubcomplexResolution V k u (fun _ ↦ True) trivial (fun _ _ _ _ ↦ trivial)
    (fun α hne ↦ ⟨(Finset.univ.filter fun r : Fin m ↦ u r ≤ α).min' hne,
      Finset.min'_mem _ hne, fun _ _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩⟩)
    (TaylorFaceIdx.{u} m) (taylorFaceIdxEquiv.{u} m) hI hspan

/-- Graded isomorphism identifying the `n`-th resolving term of `taylorResolution` with the graded
free module on `TaylorFaceIdx m n` with basis degrees `((s.down.1.sup u).degree : ℤ)`. -/
noncomputable def taylorResolutionTermIsoFree {m : ℕ} (u : Fin m → V →₀ ℕ)
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (hspan : I = Ideal.span (Set.range fun r : Fin m ↦ MvPolynomial.monomial (u r) (1 : k)))
    (n : ℕ) :
    (taylorResolution V k u hI hspan).termObj n ≅
      TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k)
        (fun s : TaylorFaceIdx.{u} m n ↦ ((s.down.1.sup u).degree : ℤ)) := by
  unfold taylorResolution simplicialSubcomplexResolution; exact Iso.refl _

/-- Index type of `n`-element Lyubeznik faces of `u : Fin m → V →₀ ℕ` lifted to `Type u`. -/
abbrev LyubeznikFaceIdx {V : Type u} {m : ℕ} (u : Fin m → V →₀ ℕ) (n : ℕ) : Type u :=
  ULift.{u} {σ : Finset (Fin m) // IsLyubeznikFace u σ ∧ σ.card = n}

/-- **Lyubeznik free resolution** of `MvPolynomial V k ⧸ I` associated to a monomial generating
tuple `u : Fin m → V →₀ ℕ` with `I = Ideal.span (Set.range fun r ↦ monomial (u r) 1)`. -/
noncomputable def lyubeznikResolution {m : ℕ} (u : Fin m → V →₀ ℕ)
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (hspan : I = Ideal.span (Set.range fun r : Fin m ↦ MvPolynomial.monomial (u r) (1 : k))) :
    TauCeti.GradedProjectiveResolution.{u, u, u, u} (TauCeti.mvPolynomialGrade V k)
      (TauCeti.quotientIdealObj V k I hI).grading :=
  simplicialSubcomplexResolution V k u (IsLyubeznikFace u) (isLyubeznikFace_empty u)
    (fun _ _ hτσ hσ ↦ hσ.mono hτσ)
    (fun α hne ↦ ⟨_, (isLyubeznikFace_cone u α hne).1, (isLyubeznikFace_cone u α hne).2⟩)
    (LyubeznikFaceIdx u) (fun _ ↦ Equiv.ulift) hI hspan

/-- Graded isomorphism identifying the `n`-th resolving term of `lyubeznikResolution` with the
graded free module on `LyubeznikFaceIdx u n` with basis degrees `((s.down.1.sup u).degree : ℤ)`. -/
noncomputable def lyubeznikResolutionTermIsoFree {m : ℕ} (u : Fin m → V →₀ ℕ)
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (hspan : I = Ideal.span (Set.range fun r : Fin m ↦ MvPolynomial.monomial (u r) (1 : k)))
    (n : ℕ) :
    (lyubeznikResolution V k u hI hspan).termObj n ≅
      TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k)
        (fun s : LyubeznikFaceIdx u n ↦ ((s.down.1.sup u).degree : ℤ)) := by
  unfold lyubeznikResolution simplicialSubcomplexResolution; exact Iso.refl _

/-- Termwise inclusion morphism from a `P`-subcomplex resolution into the Taylor resolution. -/
noncomputable def simplicialFreeInclusion {m : ℕ} (u : Fin m → V →₀ ℕ)
    (P : Finset (Fin m) → Prop) (n : ℕ) :
    simplicialTermObj V k u P
      (fun k ↦ ULift.{u} {σ : Finset (Fin m) // P σ ∧ σ.card = k}) (fun _ ↦ Equiv.ulift) n ⟶
    simplicialTermObj V k u (fun _ ↦ True) (TaylorFaceIdx.{u} m) (taylorFaceIdxEquiv.{u} m) n :=
  TauCeti.GradedModuleCat.freeLift fun s ↦
    ⟨TauCeti.GradedModuleCat.freeGenerator (𝒜 := TauCeti.mvPolynomialGrade V k)
        (d := fun t : TaylorFaceIdx.{u} m n ↦ (((taylorFaceIdxEquiv.{u} m n t).1.sup u).degree : ℤ))
        (ULift.up ⟨s.down.1, s.down.2.2⟩),
      TauCeti.GradedModuleCat.freeGenerator_mem_free_piece (𝒜 := TauCeti.mvPolynomialGrade V k)
        (d := fun t : TaylorFaceIdx.{u} m n ↦ (((taylorFaceIdxEquiv.{u} m n t).1.sup u).degree : ℤ))
        (ULift.up ⟨s.down.1, s.down.2.2⟩)⟩

/-- Injectivity of `simplicialFreeInclusion` in every homological degree `n`. -/
theorem simplicialFreeInclusion_injective {m : ℕ} (u : Fin m → V →₀ ℕ)
    (P : Finset (Fin m) → Prop) (n : ℕ) :
    Function.Injective (simplicialFreeInclusion V k u P n).hom := by
  classical
  let _ : Fintype (ULift.{u} {σ : Finset (Fin m) // P σ ∧ σ.card = n}) := Fintype.ofFinite _
  let emb : ULift.{u} {σ : Finset (Fin m) // P σ ∧ σ.card = n} → TaylorFaceIdx.{u} m n :=
    fun s ↦ ULift.up ⟨s.down.1, s.down.2.2⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦
    ULift.ext (Subtype.ext (congrArg (fun x : TaylorFaceIdx.{u} m n ↦ x.down.1) h))
  have hw_sum : ∀ w : DirectSum (ULift.{u} {σ : Finset (Fin m) // P σ ∧ σ.card = n})
      (fun _ ↦ MvPolynomial V k),
      w = ∑ s : ULift.{u} {σ : Finset (Fin m) // P σ ∧ σ.card = n},
        w s • TauCeti.GradedModuleCat.freeGenerator (𝒜 := TauCeti.mvPolynomialGrade V k)
          (d := fun r : ULift.{u} {σ : Finset (Fin m) // P σ ∧ σ.card = n} ↦
            (((Equiv.ulift r).1.sup u).degree : ℤ)) s := fun w ↦ by
    induction w using DirectSum.induction_on with
    | zero => simp
    | add y z hy hz =>
        conv_lhs => rw [hy, hz]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ ↦ by rw [DirectSum.add_apply, add_smul]
    | of i a =>
        symm; rw [Finset.sum_eq_single i]
        · rw [DirectSum.of_eq_same, TauCeti.GradedModuleCat.freeGenerator_eq_lof, ← map_smul,
            smul_eq_mul, mul_one, DirectSum.lof_eq_of]
        · intro j _ hne
          rw [DirectSum.of_eq_of_ne (β := fun _ ↦ MvPolynomial V k) i j a hne, zero_smul]
        · intro h; exact absurd (Finset.mem_univ i) h
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  ext s : 1
  have hcoord := congrArg (fun y : DirectSum (TaylorFaceIdx.{u} m n)
      (fun _ ↦ MvPolynomial V k) ↦ y (emb s)) hx
  rw [hw_sum x, map_sum] at hcoord
  have hmap_sum : (∑ t : ULift.{u} {σ : Finset (Fin m) // P σ ∧ σ.card = n},
      (simplicialFreeInclusion V k u P n).hom (x t • TauCeti.GradedModuleCat.freeGenerator
        (𝒜 := TauCeti.mvPolynomialGrade V k)
        (d := fun r : ULift.{u} {σ : Finset (Fin m) // P σ ∧ σ.card = n} ↦
          (((Equiv.ulift r).1.sup u).degree : ℤ)) t)) =
      ∑ t : ULift.{u} {σ : Finset (Fin m) // P σ ∧ σ.card = n},
        x t • TauCeti.GradedModuleCat.freeGenerator (𝒜 := TauCeti.mvPolynomialGrade V k)
          (d := fun r : TaylorFaceIdx.{u} m n ↦
            (((taylorFaceIdxEquiv.{u} m n r).1.sup u).degree : ℤ)) (emb t) :=
    Finset.sum_congr rfl fun t _ ↦ by
      unfold simplicialFreeInclusion
      rw [LinearMap.map_smul, TauCeti.GradedModuleCat.freeLift_generator]
  rw [hmap_sum] at hcoord
  have hsum_apply : (∑ t : ULift.{u} {σ : Finset (Fin m) // P σ ∧ σ.card = n},
      x t • TauCeti.GradedModuleCat.freeGenerator (𝒜 := TauCeti.mvPolynomialGrade V k)
        (d := fun r : TaylorFaceIdx.{u} m n ↦ (((taylorFaceIdxEquiv.{u} m n r).1.sup u).degree : ℤ))
        (emb t)) (emb s) =
      ∑ t : ULift.{u} {σ : Finset (Fin m) // P σ ∧ σ.card = n},
        x t * TauCeti.GradedModuleCat.freeGenerator (𝒜 := TauCeti.mvPolynomialGrade V k)
          (d := fun r : TaylorFaceIdx.{u} m n ↦
            (((taylorFaceIdxEquiv.{u} m n r).1.sup u).degree : ℤ)) (emb t) (emb s) := by
    have hmap : ∀ y : DirectSum (TaylorFaceIdx.{u} m n) (fun _ ↦ MvPolynomial V k),
        y (emb s) = DirectSum.component (MvPolynomial V k) (TaylorFaceIdx.{u} m n)
          (fun _ ↦ MvPolynomial V k) (emb s) y := fun _ ↦ rfl
    rw [hmap, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul]; rfl
  rw [hsum_apply, Finset.sum_eq_single s] at hcoord
  · simp only [TauCeti.GradedModuleCat.freeGenerator_apply, ↓reduceIte, mul_one,
      DirectSum.zero_apply] at hcoord; simpa using hcoord
  · intro t _ hne
    rw [TauCeti.GradedModuleCat.freeGenerator_apply, ite_eq_right (hemb_inj.ne hne), mul_zero]
  · intro h; exact absurd (Finset.mem_univ s) h

/-- Commutativity of `simplicialFreeInclusion` with differentials. -/
theorem simplicialFreeInclusion_comm_diff {m : ℕ} (u : Fin m → V →₀ ℕ)
    (P : Finset (Fin m) → Prop) (hP_mono : ∀ ⦃σ τ : Finset (Fin m)⦄, τ ⊆ σ → P σ → P τ) (n : ℕ) :
    simplicialFreeInclusion V k u P (n + 1) ≫
        simplicialDiffMor V k u (fun _ ↦ True) (fun _ _ _ _ ↦ trivial)
          (TaylorFaceIdx.{u} m) (taylorFaceIdxEquiv.{u} m) n =
      simplicialDiffMor V k u P hP_mono
        (fun k ↦ ULift.{u} {σ : Finset (Fin m) // P σ ∧ σ.card = k}) (fun _ ↦ Equiv.ulift) n ≫
        simplicialFreeInclusion V k u P n := by
  apply TauCeti.GradedModuleCat.free_hom_ext; intro s
  rw [TauCeti.GradedModuleCat.hom_comp, LinearMap.comp_apply,
    TauCeti.GradedModuleCat.hom_comp, LinearMap.comp_apply]
  unfold simplicialFreeInclusion simplicialDiffMor simplicialDiffFace
  rw [TauCeti.GradedModuleCat.freeLift_generator, TauCeti.GradedModuleCat.freeLift_generator]
  dsimp only; rw [TauCeti.GradedModuleCat.freeLift_generator, map_sum]
  refine Eq.symm ((Finset.sum_congr rfl fun a _ ↦ ?_).trans rfl)
  rw [map_zsmul, LinearMap.map_smul, TauCeti.GradedModuleCat.freeLift_generator]; rfl

/-- Commutativity of `simplicialFreeInclusion` in degree `0` with quotient augmentations. -/
theorem simplicialFreeInclusion_comm_aug {m : ℕ} (u : Fin m → V →₀ ℕ)
    (P : Finset (Fin m) → Prop)
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k)) :
    simplicialFreeInclusion V k u P 0 ≫
        simplicialAugMor V k u (fun _ ↦ True) (TaylorFaceIdx.{u} m)
          (taylorFaceIdxEquiv.{u} m) hI =
      simplicialAugMor V k u P
        (fun k ↦ ULift.{u} {σ : Finset (Fin m) // P σ ∧ σ.card = k}) (fun _ ↦ Equiv.ulift) hI := by
  apply TauCeti.GradedModuleCat.free_hom_ext; intro s
  rw [TauCeti.GradedModuleCat.hom_comp, LinearMap.comp_apply]
  unfold simplicialFreeInclusion simplicialAugMor
  rw [TauCeti.GradedModuleCat.freeLift_generator]; dsimp only
  rw [TauCeti.GradedModuleCat.freeLift_generator, TauCeti.GradedModuleCat.freeLift_generator]

/-- Degree-zero homogeneous basis-inclusion morphism embedding the `n`-th term of
`lyubeznikResolution` into the `n`-th term of `taylorResolution`. -/
noncomputable def lyubeznikInclusion {m : ℕ} (u : Fin m → V →₀ ℕ)
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (hspan : I = Ideal.span (Set.range fun r : Fin m ↦ MvPolynomial.monomial (u r) (1 : k)))
    (n : ℕ) :
    (lyubeznikResolution V k u hI hspan).termObj n ⟶
      (taylorResolution V k u hI hspan).termObj n :=
  (lyubeznikResolutionTermIsoFree V k u hI hspan n).hom ≫
    simplicialFreeInclusion V k u (IsLyubeznikFace u) n ≫
    (taylorResolutionTermIsoFree V k u hI hspan n).inv

/-- Each termwise inclusion `lyubeznikInclusion` into `taylorResolution` is injective. -/
theorem lyubeznikInclusion_injective {m : ℕ} (u : Fin m → V →₀ ℕ)
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (hspan : I = Ideal.span (Set.range fun r : Fin m ↦ MvPolynomial.monomial (u r) (1 : k)))
    (n : ℕ) :
    Function.Injective (lyubeznikInclusion V k u hI hspan n).hom := by
  intro x y hxy
  have hhom : ∀ z, (lyubeznikInclusion V k u hI hspan n).hom z =
      (simplicialFreeInclusion V k u (IsLyubeznikFace u) n).hom z := fun _ ↦ by
    unfold lyubeznikInclusion lyubeznikResolutionTermIsoFree taylorResolutionTermIsoFree
      lyubeznikResolution taylorResolution simplicialSubcomplexResolution; rfl
  rw [hhom, hhom] at hxy; exact simplicialFreeInclusion_injective V k u (IsLyubeznikFace u) n hxy

/-- `lyubeznikInclusion` commutes with the differentials of `lyubeznikResolution` and
`taylorResolution`, exhibiting `lyubeznikResolution` as a chain subcomplex of `taylorResolution`. -/
theorem lyubeznikInclusion_comm_differential {m : ℕ} (u : Fin m → V →₀ ℕ)
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (hspan : I = Ideal.span (Set.range fun r : Fin m ↦ MvPolynomial.monomial (u r) (1 : k)))
    (n : ℕ) :
    lyubeznikInclusion V k u hI hspan (n + 1) ≫
        (taylorResolution V k u hI hspan).differential n =
      (lyubeznikResolution V k u hI hspan).differential n ≫
        lyubeznikInclusion V k u hI hspan n := by
  have hcomm := congrArg TauCeti.GradedModuleCat.Hom.hom
    (simplicialFreeInclusion_comm_diff V k u (IsLyubeznikFace u)
      (fun _ _ hτσ hσ ↦ hσ.mono hτσ) n)
  apply TauCeti.GradedModuleCat.hom_ext; ext x : 1; have h1 := LinearMap.congr_fun hcomm x
  unfold lyubeznikInclusion lyubeznikResolutionTermIsoFree taylorResolutionTermIsoFree
    lyubeznikResolution taylorResolution simplicialSubcomplexResolution; exact h1

/-- `lyubeznikInclusion` in homological degree `0` commutes with the quotient augmentations. -/
theorem lyubeznikInclusion_comm_augmentation {m : ℕ} (u : Fin m → V →₀ ℕ)
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (hspan : I = Ideal.span (Set.range fun r : Fin m ↦ MvPolynomial.monomial (u r) (1 : k))) :
    lyubeznikInclusion V k u hI hspan 0 ≫ (taylorResolution V k u hI hspan).augmentation =
      (lyubeznikResolution V k u hI hspan).augmentation := by
  have hcomm := congrArg TauCeti.GradedModuleCat.Hom.hom
    (simplicialFreeInclusion_comm_aug V k u (IsLyubeznikFace u) hI)
  apply TauCeti.GradedModuleCat.hom_ext; ext x : 1; have h1 := LinearMap.congr_fun hcomm x
  unfold lyubeznikInclusion lyubeznikResolutionTermIsoFree taylorResolutionTermIsoFree
    lyubeznikResolution taylorResolution simplicialSubcomplexResolution; exact h1

end Builder

section BettiSupport
universe u
variable {V k : Type u} [Field k] [Finite V]
attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-- Over `[Field k] [Finite V]`, if `polyBetti (quotientIdealObj V k I hI) i j ≠ 0` for a monomial
ideal `I` spanned by `u : Fin m → V →₀ ℕ`, there exists an `i`-element Lyubeznik face `σ` of `u`
whose least common multiple has degree `j`. -/
theorem exists_lyubeznikFace_of_polyBetti_quotient_ne_zero {m : ℕ} (u : Fin m → V →₀ ℕ)
    {I : Ideal (MvPolynomial V k)} (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    (hspan : I = Ideal.span (Set.range fun r : Fin m ↦ MvPolynomial.monomial (u r) (1 : k)))
    {i : ℕ} {j : ℤ} (hne : TauCeti.polyBetti (TauCeti.quotientIdealObj V k I hI) i j ≠ 0) :
    ∃ σ : Finset (Fin m), IsLyubeznikFace u σ ∧ σ.card = i ∧ ((σ.sup u).degree : ℤ) = j := by
  by_contra! hall
  let M := TauCeti.quotientIdealObj V k I hI; let res := lyubeznikResolution V k u hI hspan
  let eTerm : res.toProjectiveResolution.complex.X i ≅
      TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k)
        (fun s : LyubeznikFaceIdx u i ↦ ((s.down.1.sup u).degree : ℤ)) :=
    res.toProjectiveResolutionXIso i ≪≫ lyubeznikResolutionTermIsoFree V k u hI hspan i
  have hfree_sub : Subsingleton (TauCeti.GradedModuleCat.free (TauCeti.mvPolynomialGrade V k)
      (fun s : LyubeznikFaceIdx u i ↦ ((s.down.1.sup u).degree : ℤ)) ⟶
      (TauCeti.mvPolynomialResidueObj V k).shiftObj j) := by
    let eHom := TauCeti.GradedModuleCat.freeHomEquiv (𝒜 := TauCeti.mvPolynomialGrade V k)
      (d := fun s : LyubeznikFaceIdx u i ↦ ((s.down.1.sup u).degree : ℤ))
      ((TauCeti.mvPolynomialResidueObj V k).shiftObj j)
    have hpiece_sub : ∀ s : LyubeznikFaceIdx u i, Subsingleton
        (((TauCeti.mvPolynomialResidueObj V k).shiftObj j).grading.piece
          ((s.down.1.sup u).degree : ℤ)) := fun s ↦ by
      have hbot : ((TauCeti.mvPolynomialResidueObj V k).shiftObj j).grading.piece
          ((s.down.1.sup u).degree : ℤ) = ⊥ :=
        (Submodule.eq_bot_iff _).mpr fun z hz ↦ (Submodule.eq_bot_iff _).mp
          (TauCeti.mvPolynomialResidueObj_piece_eq_bot V k
            (sub_ne_zero.mpr (hall s.down.1 s.down.2.1 s.down.2.2))) z
          ((TauCeti.GradedModuleCat.mem_shiftObj_piece_iff
            (TauCeti.mvPolynomialResidueObj V k) j _ z).mp hz)
      rw [hbot]; infer_instance
    exact eHom.toEquiv.subsingleton
  have : Subsingleton (res.toProjectiveResolution.complex.X i ⟶
      (TauCeti.mvPolynomialResidueObj V k).shiftObj j) :=
    (Iso.homCongr eTerm (Iso.refl _)).subsingleton_congr.mpr hfree_sub
  have hExtSub : Subsingleton
      (Abelian.Ext.{u} M ((TauCeti.mvPolynomialResidueObj V k).shiftObj j) i) :=
    res.toProjectiveResolution.subsingleton_ext_of_subsingleton_hom i
  have hsubGraded : Subsingleton (TauCeti.GradedExt.{u}
      (TauCeti.GradedModuleCat.shift (TauCeti.mvPolynomialGrade V k))
      M (TauCeti.mvPolynomialResidueObj V k) i j) :=
    @Equiv.subsingleton _ _ (TauCeti.extLinearEquivOfIso k (Iso.refl M)
      ((TauCeti.GradedModuleCat.shiftPowIso (TauCeti.mvPolynomialGrade V k) j).app
        (TauCeti.mvPolynomialResidueObj V k)) i).toEquiv hExtSub
  exact hne ((TauCeti.polyBetti_eq_zero_iff M i j).mpr hsubGraded)

/-- Over `[Field k] [Finite V]`, if `polyBetti (quotientIdealObj V k I hI) i j ≠ 0` for a monomial
ideal `I`, there exists `σ ⊆ MvPolynomial.minimalMonomialFinset I` with `σ.card = i` and
`((monomialLcm σ).degree : ℤ) = j`. -/
theorem exists_subset_minimalMonomialFinset_of_polyBetti_quotient_ne_zero
    {I : Ideal (MvPolynomial V k)} (hImon : MvPolynomial.IsMonomialIdeal I)
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialGrade V k))
    {i : ℕ} {j : ℤ} (hne : TauCeti.polyBetti (TauCeti.quotientIdealObj V k I hI) i j ≠ 0) :
    ∃ σ ⊆ MvPolynomial.minimalMonomialFinset I,
      σ.card = i ∧ ((monomialLcm σ).degree : ℤ) = j := by
  let G := MvPolynomial.minimalMonomialFinset I
  let e : Fin G.card ≃ ↥G := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
  let u : Fin G.card → V →₀ ℕ := fun r ↦ (e r).1
  have hu_inj : Function.Injective u := Subtype.val_injective.comp e.injective
  have hspan : I = Ideal.span (Set.range fun r : Fin G.card ↦
      MvPolynomial.monomial (u r) (1 : k)) := by
    conv_lhs => rw [hImon.eq_span_minimalMonomialFinset]
    congr 1; ext p; simp only [Set.mem_image, Finset.mem_coe, Set.mem_range]
    exact ⟨fun ⟨α, hα, hp⟩ ↦ ⟨e.symm ⟨α, hα⟩, by simpa [u] using hp⟩,
      fun ⟨r, hp⟩ ↦ ⟨u r, (e r).2, hp⟩⟩
  obtain ⟨σ₀, _, hc₀, hj₀⟩ := exists_lyubeznikFace_of_polyBetti_quotient_ne_zero u hI hspan hne
  refine ⟨σ₀.map ⟨u, hu_inj⟩, fun α hα ↦ ?_, by rw [Finset.card_map, hc₀], ?_⟩
  · obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hα; exact (e r).2
  · rw [monomialLcm_def, Finset.sup_map]; exact hj₀

end BettiSupport
end SimplicialResolutions

end Papers.arxiv_2606_08009
