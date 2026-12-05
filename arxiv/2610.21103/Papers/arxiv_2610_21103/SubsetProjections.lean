module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanuka Eshima, Amedeo Roberto Esposito,
   Andrea Paudice, "A One-Sided McDiarmid-Type Inequality for Heavy Tails via Reverse KL
   Tensorization", arXiv:2610.21103, https://arxiv.org/abs/2610.21103. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Coordinate-Subset Projections and Permutation-Averaging Combinatorics

This module develops coordinate-subset conditional projections and permutation-averaging
identities on finite product probability spaces `Measure.pi P` over `Fin n → 𝒳` from
`arXiv:2610.21103`, formalized in Lean under standard Lean axioms:

1. **Subset conditional projections**: coordinate-subset conditional expectations `subsetCondProj`,
   slice compatibility `coordSliceIntegral_subsetCondProj_insert`, coordinate σ-algebras
   `subsetSigmaAlgebra`, and almost-everywhere identification `subsetCondProj_ae_eq_condExp`.
2. **Permutation-averaging combinatorics**: subset weights `permPrecedingWeight` and
   `subsetTiltWeight`, Pascal factorial identity `subsetTiltWeight_add_insert_eq`, exact fiber
   cardinality `card_permPrecedingSet_eq`, and permutation telescoping identities
   `permTelescope_eq` and `sum_permPrecedingWeight_sub_eq`.

## Main declarations

* `Papers.arxiv_2610_21103.subsetCondProj`,
  `Papers.arxiv_2610_21103.coordSliceIntegral_subsetCondProj_insert`,
  `Papers.arxiv_2610_21103.subsetSigmaAlgebra`,
  `Papers.arxiv_2610_21103.subsetCondProj_ae_eq_condExp`.
* `Papers.arxiv_2610_21103.permPrecedingWeight`,
  `Papers.arxiv_2610_21103.subsetTiltWeight`,
  `Papers.arxiv_2610_21103.subsetTiltWeight_add_insert_eq`,
  `Papers.arxiv_2610_21103.permPrecedingSet`,
  `Papers.arxiv_2610_21103.sum_permPrecedingWeight_sub_eq`.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2610.21103`): `\label{app:rKL_rigorous}`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Function
open scoped ENNReal NNReal Nat

namespace Papers.arxiv_2610_21103

section SubsetProjectionAndCombinatorics

private def patchCoords {n : ℕ} {𝒳 : Type*} (S : Finset (Fin n))
    (x : Fin n → 𝒳) (y : {j // j ∉ S} → 𝒳) : Fin n → 𝒳 :=
  fun i ↦ if hi : i ∈ S then x i else y ⟨i, hi⟩

private lemma measurable_patchCoords_right {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (S : Finset (Fin n)) (x : Fin n → 𝒳) : Measurable (patchCoords S x) := by
  refine Measurable.of_eval fun i ↦ ?_; dsimp only [patchCoords]; split_ifs with hi
  · exact measurable_const
  · exact measurable_pi_apply (⟨i, hi⟩ : {j // j ∉ S})

/-- Conditional expectation projection onto the coordinates in `S : Finset (Fin n)`, obtained by
integrating out the complementary coordinates `{j // j ∉ S}` against the product measure of
`P j`. -/
noncomputable def subsetCondProj {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) (S : Finset (Fin n)) (u : (Fin n → 𝒳) → ℝ) (x : Fin n → 𝒳) : ℝ :=
  ∫ y : {j // j ∉ S} → 𝒳, u (fun i ↦ if hi : i ∈ S then x i else y ⟨i, hi⟩)
    ∂(Measure.pi fun j : {j // j ∉ S} ↦ P j.1)

/-- Function-level unfolding of `subsetCondProj`. -/
theorem subsetCondProj_def {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) (S : Finset (Fin n)) (u : (Fin n → 𝒳) → ℝ) :
    subsetCondProj P S u = fun x ↦ ∫ y : {j // j ∉ S} → 𝒳,
      u (fun i ↦ if hi : i ∈ S then x i else y ⟨i, hi⟩)
      ∂(Measure.pi fun j : {j // j ∉ S} ↦ P j.1) := by rfl

/-- Pointwise evaluation of `subsetCondProj`. -/
@[simp, grind =]
theorem subsetCondProj_apply {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) (S : Finset (Fin n)) (u : (Fin n → 𝒳) → ℝ) (x : Fin n → 𝒳) :
    subsetCondProj P S u x = ∫ y : {j // j ∉ S} → 𝒳,
      u (fun i ↦ if hi : i ∈ S then x i else y ⟨i, hi⟩)
      ∂(Measure.pi fun j : {j // j ∉ S} ↦ P j.1) := by rfl

/-- Conditioning on all coordinates `Finset.univ` leaves `u` unchanged. -/
theorem subsetCondProj_univ {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) [∀ k, IsProbabilityMeasure (P k)]
    (u : (Fin n → 𝒳) → ℝ) (x : Fin n → 𝒳) : subsetCondProj P Finset.univ u x = u x := by
  have h_eq : (fun y : {j // j ∉ (Finset.univ : Finset (Fin n))} → 𝒳 ↦
      u (fun i ↦ if hi : i ∈ Finset.univ then x i else y ⟨i, hi⟩)) = fun _ ↦ u x := by
    ext y; congr 1; ext i; exact dite_eq_left (Finset.mem_univ i)
  rw [subsetCondProj_apply, h_eq, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Conditioning on the empty coordinate set `∅` yields the full product expectation. -/
theorem subsetCondProj_empty {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) [∀ k, IsProbabilityMeasure (P k)]
    (u : (Fin n → 𝒳) → ℝ) (x : Fin n → 𝒳) :
    subsetCondProj P ∅ u x = ∫ z, u z ∂(Measure.pi P) := by
  let e : {j : Fin n // j ∉ (∅ : Finset (Fin n))} ≃ Fin n :=
    Equiv.subtypeUnivEquiv (fun _ ↦ Finset.notMem_empty _)
  let ePi := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ 𝒳) e
  have h_eq : (fun y : {j : Fin n // j ∉ (∅ : Finset (Fin n))} → 𝒳 ↦
      u (fun i ↦ if hi : i ∈ (∅ : Finset (Fin n)) then x i else y ⟨i, hi⟩)) =
      fun y ↦ u (ePi y) := by ext y; congr 1
  rw [subsetCondProj_apply, h_eq]; exact (measurePreserving_piCongrLeft P e).integral_comp' u

/-- Updating a coordinate `k ∉ S` does not change `subsetCondProj P S u`. -/
theorem subsetCondProj_update_of_notMem {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) {S : Finset (Fin n)} {k : Fin n} (hk : k ∉ S)
    (u : (Fin n → 𝒳) → ℝ) (x : Fin n → 𝒳) (z : 𝒳) :
    subsetCondProj P S u (Function.update x k z) = subsetCondProj P S u x := by
  rw [subsetCondProj_apply, subsetCondProj_apply]; congr 1 with y; congr 1; ext i
  split_ifs with hi
  · exact Function.update_of_ne (ne_of_mem_of_not_mem hi hk) _ _
  · rfl

/-- Pointwise strict positivity and upper-bound preservation under `subsetCondProj`. -/
theorem subsetCondProj_pos_and_le {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) [∀ k, IsProbabilityMeasure (P k)]
    (S : Finset (Fin n)) {u : (Fin n → 𝒳) → ℝ} {C : ℝ}
    (hu_meas : Measurable u) (hu_bnd : ∀ z, 0 < u z ∧ u z ≤ C) (x : Fin n → 𝒳) :
    0 < subsetCondProj P S u x ∧ subsetCondProj P S u x ≤ C := by
  let μS := Measure.pi fun j : {j // j ∉ S} ↦ P j.1
  let g : ({j // j ∉ S} → 𝒳) → ℝ := fun y ↦ u (patchCoords S x y)
  have hg_int : Integrable g μS := Integrable.of_bound
    (hu_meas.comp (measurable_patchCoords_right S x)).aestronglyMeasurable C
    (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs, abs_of_pos (hu_bnd _).1]; exact (hu_bnd _).2)
  refine ⟨?_, ?_⟩
  · change 0 < ∫ y, g y ∂μS
    exact (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun y ↦ (hu_bnd _).1.le) hg_int).2
      (by rw [Function.support_eq_univ (fun y ↦ (hu_bnd _).1.ne'), measure_univ]; exact zero_lt_one)
  · change ∫ y, g y ∂μS ≤ C
    exact (integral_mono_ae hg_int (integrable_const C)
      (ae_of_all _ fun y ↦ (hu_bnd _).2)).trans_eq (by simp)

/-- Integrating out coordinate `k ∉ S` of `subsetCondProj P (insert k S) u` recovers
`subsetCondProj P S u`. -/
theorem coordSliceIntegral_subsetCondProj_insert {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) [∀ k, IsProbabilityMeasure (P k)]
    {S : Finset (Fin n)} {k : Fin n} (hk : k ∉ S) {u : (Fin n → 𝒳) → ℝ} {C : ℝ}
    (hu_meas : Measurable u) (hu_bnd : ∀ z, 0 ≤ u z ∧ u z ≤ C) (x : Fin n → 𝒳) :
    ∫ z, subsetCondProj P (insert k S) u (Function.update x k z) ∂(P k) =
      subsetCondProj P S u x := by
  let μS := Measure.pi fun j : {j // j ∉ S} ↦ P j.1
  let μkS := Measure.pi fun j : {j // j ∉ insert k S} ↦ P j.1
  have hmem : ∀ j' : {j // j ∉ insert k S}, j'.1 ∉ S :=
    fun j' hS ↦ j'.2 (Finset.mem_insert_of_mem hS)
  have hmem_ins : ∀ j : {j // j ∉ S}, j.1 ≠ k → j.1 ∉ insert k S :=
    fun j hne hmem_i ↦ (Finset.mem_insert.1 hmem_i).elim hne j.2
  have hne_ins : ∀ j' : {j // j ∉ insert k S}, j'.1 ≠ k :=
    fun j' heq ↦ j'.2 (by rw [heq]; exact Finset.mem_insert_self k S)
  let e : 𝒳 × ({j // j ∉ insert k S} → 𝒳) ≃ᵐ ({j // j ∉ S} → 𝒳) :=
    { toFun := fun p j ↦ if hjk : j.1 = k then p.1 else p.2 ⟨j.1, hmem_ins j hjk⟩
      invFun := fun y ↦ (y ⟨k, hk⟩, fun j' ↦ y ⟨j'.1, hmem j'⟩)
      left_inv := fun ⟨z, y'⟩ ↦ by
        ext1; · simp
        · ext j'; dsimp only; split_ifs with h
          · exact absurd h (hne_ins j')
          · exact congrArg y' (Subtype.ext rfl)
      right_inv := fun y ↦ by
        ext j; dsimp only; split_ifs with hjk
        · exact congrArg y (Subtype.ext hjk.symm)
        · exact congrArg y (Subtype.ext rfl)
      measurable_toFun := Measurable.of_eval fun j ↦ by
        simp only [Equiv.coe_fn_mk]; split_ifs
        · exact measurable_fst
        · exact (measurable_pi_apply (⟨j.1, _⟩ : {j // j ∉ insert k S})).comp measurable_snd
      measurable_invFun := (measurable_pi_apply (⟨k, hk⟩ : {j // j ∉ S})).prodMk
        (Measurable.of_eval fun j' ↦ measurable_pi_apply (⟨j'.1, hmem j'⟩ : {j // j ∉ S})) }
  let eIdx : Unit ⊕ {j // j ∉ insert k S} ≃ {j // j ∉ S} :=
    { toFun := Sum.elim (fun _ ↦ ⟨k, hk⟩) (fun j' ↦ ⟨j'.1, hmem j'⟩)
      invFun := fun j ↦ if hjk : j.1 = k then Sum.inl () else Sum.inr ⟨j.1, hmem_ins j hjk⟩
      left_inv := fun s ↦ by
        rcases s with ⟨⟩ | j'; · simp
        · dsimp only; split_ifs with h
          · exact absurd h (hne_ins j')
          · exact congrArg Sum.inr (Subtype.ext rfl)
      right_inv := fun j ↦ by
        dsimp only; split_ifs with hjk
        · exact Subtype.ext hjk.symm
        · exact Subtype.ext rfl }
  have hmp : MeasurePreserving e ((P k).prod μkS) μS := by
    refine ⟨e.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩; rw [e.map_apply]
    have hpre : e ⁻¹' (Set.univ.pi s) =
        s ⟨k, hk⟩ ×ˢ Set.univ.pi (fun j' : {j // j ∉ insert k S} ↦ s ⟨j'.1, hmem j'⟩) := by
      ext ⟨z, y'⟩; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
        Set.mem_prod, e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      refine ⟨fun h ↦ ⟨by simpa using h ⟨k, hk⟩,
          fun j' ↦ by simpa [hne_ins j'] using h ⟨j'.1, hmem j'⟩⟩, fun ⟨hz, hy'⟩ j ↦ ?_⟩
      split_ifs with hjk
      · convert hz using 2; exact Subtype.ext hjk
      · exact hy' ⟨j.1, hmem_ins j hjk⟩
    rw [hpre, Measure.prod_prod, Measure.pi_pi]
    refine Eq.trans ?_ (Fintype.prod_equiv eIdx (Sum.elim (fun _ : Unit ↦ P k (s ⟨k, hk⟩))
      (fun j' : {j // j ∉ insert k S} ↦ P j'.1 (s ⟨j'.1, hmem j'⟩)))
      (fun i : {j // j ∉ S} ↦ P i.1 (s i)) ?_)
    · simp only [Fintype.prod_sum_type, Fintype.prod_unique]; rfl
    · rintro (⟨⟩ | j') <;> rfl
  have h_patch : ∀ z (y' : {j // j ∉ insert k S} → 𝒳),
      patchCoords (insert k S) (Function.update x k z) y' = patchCoords S x (e (z, y')) := by
    intro z y'; ext i; dsimp [patchCoords, e]; rcases eq_or_ne i k with rfl | hne
    · simp [hk]
    · by_cases hiS : i ∈ S
      · simp [Finset.mem_insert_of_mem hiS, hiS, Function.update_of_ne hne]
      · simp [show i ∉ insert k S from fun h ↦ (Finset.mem_insert.1 h).elim hne hiS, hiS, hne]
  have hint_prod : Integrable (fun p : 𝒳 × ({j // j ∉ insert k S} → 𝒳) ↦
      u (patchCoords S x (e p))) ((P k).prod μkS) := Integrable.of_bound
    (hu_meas.comp ((measurable_patchCoords_right S x).comp e.measurable)).aestronglyMeasurable C
    (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hu_bnd _).1]; exact (hu_bnd _).2)
  have h_eq_z : ∀ z, subsetCondProj P (insert k S) u (Function.update x k z) =
      ∫ y', u (patchCoords S x (e (z, y'))) ∂μkS := fun z ↦ by
    rw [subsetCondProj_apply]
    exact integral_congr_ae (ae_of_all _ fun y' ↦ congrArg u (h_patch z y'))
  calc ∫ z, subsetCondProj P (insert k S) u (Function.update x k z) ∂(P k)
      = ∫ z, ∫ y', u (patchCoords S x (e (z, y'))) ∂μkS ∂(P k) :=
          integral_congr_ae (ae_of_all _ h_eq_z)
    _ = ∫ p, u (patchCoords S x (e p)) ∂((P k).prod μkS) := (integral_prod _ hint_prod).symm
    _ = ∫ y, u (patchCoords S x y) ∂μS := hmp.integral_comp' (fun y ↦ u (patchCoords S x y))
    _ = subsetCondProj P S u x := (subsetCondProj_apply P S u x).symm

/-- Restriction map onto the coordinates in `S : Finset (Fin n)`. -/
def subsetCoordProj {n : ℕ} {𝒳 : Type*} (S : Finset (Fin n)) (x : Fin n → 𝒳) :
    {i // i ∈ S} → 𝒳 := fun i ↦ x i.1

/-- Sub-σ-algebra generated by the coordinates in `S : Finset (Fin n)`. -/
@[instance_reducible]
def subsetSigmaAlgebra {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (S : Finset (Fin n)) : MeasurableSpace (Fin n → 𝒳) :=
  MeasurableSpace.comap (subsetCoordProj S) MeasurableSpace.pi

/-- `subsetSigmaAlgebra S` is a sub-σ-algebra of the product σ-algebra. -/
theorem subsetSigmaAlgebra_le {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (S : Finset (Fin n)) : subsetSigmaAlgebra (𝒳 := 𝒳) S ≤ MeasurableSpace.pi :=
  (Measurable.of_eval fun i ↦ measurable_pi_apply i.1).comap_le

/-- Monotonicity of `subsetSigmaAlgebra` with respect to subset inclusion. -/
theorem subsetSigmaAlgebra_mono {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    {S T : Finset (Fin n)} (hST : S ⊆ T) :
    subsetSigmaAlgebra (𝒳 := 𝒳) S ≤ subsetSigmaAlgebra (𝒳 := 𝒳) T := by
  let res : ({i // i ∈ T} → 𝒳) → ({i // i ∈ S} → 𝒳) := fun y i ↦ y ⟨i.1, hST i.2⟩
  have hres : Measurable res := Measurable.of_eval fun i ↦ measurable_pi_apply _
  have hcomp : subsetCoordProj (𝒳 := 𝒳) S = res ∘ subsetCoordProj T := rfl
  rw [subsetSigmaAlgebra, subsetSigmaAlgebra, hcomp, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hres.comap_le

/-- Measurability of `subsetCondProj P S u`. -/
theorem measurable_subsetCondProj {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) [∀ k, IsProbabilityMeasure (P k)]
    (S : Finset (Fin n)) {u : (Fin n → 𝒳) → ℝ} (hu_meas : Measurable u) :
    Measurable (subsetCondProj P S u) := by
  let eS := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ 𝒳) (· ∈ S)
  have hm : StronglyMeasurable (Function.uncurry fun (xS : {i // i ∈ S} → 𝒳)
      (y : {j // j ∉ S} → 𝒳) ↦ u (eS.symm (xS, y))) :=
    (hu_meas.comp eS.symm.measurable).stronglyMeasurable
  exact hm.integral_prod_right.measurable.comp
    (Measurable.of_eval fun i ↦ @measurable_pi_apply (Fin n) (fun _ ↦ 𝒳) _ i.1)

/-- `subsetCondProj P S u` is `Measure.pi P`-almost everywhere equal to the conditional expectation
of `u` given `subsetSigmaAlgebra S`. -/
theorem subsetCondProj_ae_eq_condExp {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) [∀ k, IsProbabilityMeasure (P k)]
    (S : Finset (Fin n)) {u : (Fin n → 𝒳) → ℝ}
    (hu_meas : Measurable u) (hu_int : Integrable u (Measure.pi P)) :
    subsetCondProj P S u =ᵐ[Measure.pi P] (Measure.pi P)[u | subsetSigmaAlgebra S] := by
  let μ := Measure.pi P
  let μIn := Measure.pi fun i : {i // i ∈ S} ↦ P i.1
  let μOut := Measure.pi fun j : {j // j ∉ S} ↦ P j.1
  let eS := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ 𝒳) (· ∈ S)
  have hmp : MeasurePreserving eS μ (μIn.prod μOut) := by
    convert measurePreserving_piEquivPiSubtypeProd P (· ∈ S)
  have h_coord_symm : ∀ (xS : {i // i ∈ S} → 𝒳) (y : {j // j ∉ S} → 𝒳),
      subsetCoordProj S (eS.symm (xS, y)) = xS := fun xS y ↦ by
    ext i; dsimp [subsetCoordProj]
    rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]; exact dite_eq_left i.2
  let F : ({i // i ∈ S} → 𝒳) → ℝ := fun xS ↦ ∫ y, u (eS.symm (xS, y)) ∂μOut
  have h_proj_eq : subsetCondProj P S u = F ∘ subsetCoordProj S := rfl
  have hm_uncurry : StronglyMeasurable (Function.uncurry fun (xS : {i // i ∈ S} → 𝒳)
      (y : {j // j ∉ S} → 𝒳) ↦ u (eS.symm (xS, y))) :=
    (hu_meas.comp eS.symm.measurable).stronglyMeasurable
  have hF_strong : StronglyMeasurable F := hm_uncurry.integral_prod_right
  have h_coord_meas : Measurable (subsetCoordProj (𝒳 := 𝒳) S) :=
    Measurable.of_eval fun i ↦ @measurable_pi_apply (Fin n) (fun _ ↦ 𝒳) _ i.1
  have h_coord_mp : MeasurePreserving (subsetCoordProj (𝒳 := 𝒳) S) μ μIn :=
    measurePreserving_fst.comp hmp
  have h_proj_int : Integrable (subsetCondProj P S u) μ := h_proj_eq ▸
    h_coord_mp.integrable_comp_of_integrable
      (hmp.symm.integrable_comp_of_integrable hu_int).integral_prod_left
  refine ae_eq_condExp_of_forall_setIntegral_eq (subsetSigmaAlgebra_le S) hu_int
    (fun _ _ _ ↦ h_proj_int.integrableOn) (fun A hA _ ↦ ?_)
    (h_proj_eq ▸ hF_strong.comp_measurable (Measurable.of_comap_le le_rfl)).aestronglyMeasurable
  rcases hA with ⟨B, hB, rfl⟩
  have hA_meas : MeasurableSet (subsetCoordProj (𝒳 := 𝒳) S ⁻¹' B) :=
    subsetSigmaAlgebra_le S _ ⟨B, hB, rfl⟩
  have h_ind_eq : (fun p : ({i // i ∈ S} → 𝒳) × ({j // j ∉ S} → 𝒳) ↦
      (subsetCoordProj (𝒳 := 𝒳) S ⁻¹' B).indicator u (eS.symm p)) =
      fun p ↦ B.indicator (fun xS ↦ u (eS.symm (xS, p.2))) p.1 := by
    ext ⟨xS, y⟩; by_cases hxB : xS ∈ B <;> simp [h_coord_symm, hxB]
  have h_ind_int : Integrable (fun p : ({i // i ∈ S} → 𝒳) × ({j // j ∉ S} → 𝒳) ↦
      B.indicator (fun xS ↦ u (eS.symm (xS, p.2))) p.1) (μIn.prod μOut) :=
    h_ind_eq ▸ hmp.symm.integrable_comp_of_integrable (hu_int.indicator hA_meas)
  calc ∫ x in subsetCoordProj S ⁻¹' B, subsetCondProj P S u x ∂μ
      = ∫ x, B.indicator F (subsetCoordProj S x) ∂μ := by rw [← integral_indicator hA_meas]; rfl
    _ = ∫ xS, B.indicator F xS ∂μIn := by rw [← h_coord_mp.map_eq,
          integral_map h_coord_meas.aemeasurable (hF_strong.indicator hB).aestronglyMeasurable]
    _ = ∫ xS, ∫ y, B.indicator (fun xS' ↦ u (eS.symm (xS', y))) xS ∂μOut ∂μIn :=
          integral_congr_ae (ae_of_all _ fun xS ↦ by by_cases hxB : xS ∈ B <;> simp [hxB, F])
    _ = ∫ p, B.indicator (fun xS ↦ u (eS.symm (xS, p.2))) p.1 ∂(μIn.prod μOut) :=
          (integral_prod _ h_ind_int).symm
    _ = ∫ p, (subsetCoordProj (𝒳 := 𝒳) S ⁻¹' B).indicator u (eS.symm p) ∂(μIn.prod μOut) := by
          rw [h_ind_eq]
    _ = ∫ x, (subsetCoordProj (𝒳 := 𝒳) S ⁻¹' B).indicator u x ∂μ := hmp.symm.integral_comp' _
    _ = ∫ x in subsetCoordProj S ⁻¹' B, u x ∂μ := integral_indicator hA_meas

/-- The expectation of `subsetCondProj P S u` under `Measure.pi P` equals `∫ u d(Measure.pi P)`. -/
theorem integral_subsetCondProj {n : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (P : Fin n → Measure 𝒳) [∀ k, IsProbabilityMeasure (P k)] (S : Finset (Fin n))
    {u : (Fin n → 𝒳) → ℝ} (hu_meas : Measurable u) (hu_int : Integrable u (Measure.pi P)) :
    ∫ x, subsetCondProj P S u x ∂(Measure.pi P) = ∫ x, u x ∂(Measure.pi P) := by
  rw [integral_congr_ae (subsetCondProj_ae_eq_condExp P S hu_meas hu_int),
    integral_condExp (subsetSigmaAlgebra_le S)]

/-- Permutation-preceding weight `w_{k, S} = |S|! (n - 1 - |S|)! / n!` for `S ⊆ [n] \ {k}`. -/
noncomputable def permPrecedingWeight (n : ℕ) (S : Finset (Fin n)) : ℝ :=
  (((S.card)! * (n - 1 - S.card)! : ℕ) : ℝ) / ((n ! : ℕ) : ℝ)

/-- Function-level unfolding of `permPrecedingWeight`. -/
theorem permPrecedingWeight_def (n : ℕ) : permPrecedingWeight n = fun S : Finset (Fin n) ↦
    (((S.card)! * (n - 1 - S.card)! : ℕ) : ℝ) / ((n ! : ℕ) : ℝ) := by rfl

/-- Pointwise evaluation of `permPrecedingWeight`. -/
@[simp, grind =]
theorem permPrecedingWeight_apply (n : ℕ) (S : Finset (Fin n)) : permPrecedingWeight n S =
    (((S.card)! * (n - 1 - S.card)! : ℕ) : ℝ) / ((n ! : ℕ) : ℝ) := by rfl

/-- Nonnegativity of `permPrecedingWeight`. -/
theorem permPrecedingWeight_nonneg (n : ℕ) (S : Finset (Fin n)) :
    0 ≤ permPrecedingWeight n S := by rw [permPrecedingWeight_apply]; positivity

/-- Subset-averaging weight `c_T = |T|! (n - |T|)! / (n + 1)!` for `T ⊆ [n]`. -/
noncomputable def subsetTiltWeight (n : ℕ) (T : Finset (Fin n)) : ℝ :=
  (((T.card)! * (n - T.card)! : ℕ) : ℝ) / (((n + 1)! : ℕ) : ℝ)

/-- Function-level unfolding of `subsetTiltWeight`. -/
theorem subsetTiltWeight_def (n : ℕ) : subsetTiltWeight n = fun T : Finset (Fin n) ↦
    (((T.card)! * (n - T.card)! : ℕ) : ℝ) / (((n + 1)! : ℕ) : ℝ) := by rfl

/-- Pointwise evaluation of `subsetTiltWeight`. -/
@[simp, grind =]
theorem subsetTiltWeight_apply (n : ℕ) (T : Finset (Fin n)) : subsetTiltWeight n T =
    (((T.card)! * (n - T.card)! : ℕ) : ℝ) / (((n + 1)! : ℕ) : ℝ) := by rfl

/-- Nonnegativity of `subsetTiltWeight`. -/
theorem subsetTiltWeight_nonneg (n : ℕ) (T : Finset (Fin n)) :
    0 ≤ subsetTiltWeight n T := by rw [subsetTiltWeight_apply]; positivity

/-- **Pascal factorial identity for subset weights**: `c_S + c_{S ∪ {k}} = w_{k, S}` for
`k ∉ S`. -/
theorem subsetTiltWeight_add_insert_eq {n : ℕ} {k : Fin n} {S : Finset (Fin n)} (hk : k ∉ S) :
    subsetTiltWeight n S + subsetTiltWeight n (insert k S) = permPrecedingWeight n S := by
  have hn_pos : 0 < n := k.pos
  have hS_le : S.card ≤ n - 1 := by
    simpa [Finset.card_erase_of_mem (Finset.mem_univ k)] using
      Finset.card_le_card (Finset.subset_erase.2 ⟨Finset.subset_univ _, hk⟩)
  set a := S.card; set b := n - 1 - S.card
  have h_sub1 : n - a = b + 1 := by omega
  have h_ins_card : (insert k S).card = a + 1 := Finset.card_insert_of_notMem hk
  have h_sub2 : n - (a + 1) = b := by omega
  have hnat : a ! * (b + 1)! + (a + 1)! * b ! = a ! * b ! * (n + 1) := by
    rw [Nat.factorial_succ b, Nat.factorial_succ a, show n + 1 = (b + 1) + (a + 1) by omega]; ring
  rw [subsetTiltWeight_apply, subsetTiltWeight_apply, permPrecedingWeight_apply]
  change (((a ! * (n - a)! : ℕ) : ℝ) / (((n + 1)! : ℕ) : ℝ)) +
    ((((insert k S).card ! * (n - (insert k S).card)! : ℕ) : ℝ) / (((n + 1)! : ℕ) : ℝ)) =
    (((a ! * b ! : ℕ) : ℝ) / ((n ! : ℕ) : ℝ))
  rw [h_sub1, h_ins_card, h_sub2, ← add_div]
  have h_add_cast : (a ! : ℝ) * ((b + 1)! : ℝ) + ((a + 1)! : ℝ) * (b ! : ℝ) =
      (a ! : ℝ) * (b ! : ℝ) * ((n : ℝ) + 1) := by exact_mod_cast hnat
  push_cast; rw [h_add_cast, Nat.factorial_succ n]; push_cast
  have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private lemma nat_sum_powerset_factorial {α : Type*} (U : Finset α) :
    ∑ S ∈ U.powerset, (S.card)! * (U.card - S.card)! = (U.card + 1)! := by
  classical
  rw [Finset.sum_powerset]
  have h1 : ∀ i ∈ Finset.range (U.card + 1),
      ∑ S ∈ U.powersetCard i, (S.card)! * (U.card - S.card)! = (U.card)! := fun i hi ↦ by
    rw [Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.1 hS).2],
      Finset.sum_const, Finset.card_powersetCard, smul_eq_mul, ← mul_assoc,
      Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, Nat.factorial_succ]

/-- For each coordinate `k`, the permutation-preceding weights `w_{k, S}` over `S ⊆ [n] \ {k}`
sum to `1`. -/
theorem sum_permPrecedingWeight_eq_one {n : ℕ} (k : Fin n) :
    ∑ S ∈ (Finset.univ.erase k).powerset, permPrecedingWeight n S = 1 := by
  have hnat := nat_sum_powerset_factorial (Finset.univ.erase k)
  rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
    Nat.sub_add_cancel k.pos] at hnat
  simp_rw [permPrecedingWeight_apply, ← Finset.sum_div]
  have hcast : ∑ S ∈ (Finset.univ.erase k).powerset,
      (((S.card)! * (n - 1 - S.card)! : ℕ) : ℝ) = ((n ! : ℕ) : ℝ) := by exact_mod_cast hnat
  rw [hcast, div_self (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))]

/-- The subset-averaging weights `c_T` over all `T ⊆ [n]` sum to `1`. -/
theorem sum_subsetTiltWeight_eq_one (n : ℕ) :
    ∑ T : Finset (Fin n), subsetTiltWeight n T = 1 := by
  have hnat := nat_sum_powerset_factorial (Finset.univ : Finset (Fin n))
  rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at hnat
  simp_rw [subsetTiltWeight_apply, ← Finset.sum_div]
  have hcast : ∑ T : Finset (Fin n), (((T.card)! * (n - T.card)! : ℕ) : ℝ) =
      (((n + 1)! : ℕ) : ℝ) := by exact_mod_cast hnat
  rw [hcast, div_self (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (n + 1)))]

/-- Set of coordinates preceding `k` in the permutation `σ : Equiv.Perm (Fin n)`. -/
def permPrecedingSet {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ σ.symm j < σ.symm k

/-- Function-level unfolding of `permPrecedingSet`. -/
theorem permPrecedingSet_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permPrecedingSet σ = fun k ↦ Finset.univ.filter fun j ↦ σ.symm j < σ.symm k := by rfl

/-- Pointwise evaluation of `permPrecedingSet`. -/
@[simp, grind =]
theorem permPrecedingSet_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    permPrecedingSet σ k = Finset.univ.filter fun j ↦ σ.symm j < σ.symm k := by rfl

/-- `k` does not belong to `permPrecedingSet σ k`. -/
theorem notMem_permPrecedingSet {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    k ∉ permPrecedingSet σ k := by simp [permPrecedingSet]

/-- **Permutation telescoping identity**: for every permutation `σ` of `Fin n` and any function
`G : Finset (Fin n) → ℝ`,
`∑ k, (G (insert k (permPrecedingSet σ k)) - G (permPrecedingSet σ k)) = G univ - G ∅`. -/
theorem permTelescope_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (G : Finset (Fin n) → ℝ) :
    ∑ k : Fin n, (G (insert k (permPrecedingSet σ k)) - G (permPrecedingSet σ k)) =
      G Finset.univ - G ∅ := by
  let T : ℕ → Finset (Fin n) := fun m ↦ Finset.univ.filter fun j ↦ (σ.symm j : ℕ) < m
  have hT0 : T 0 = ∅ := by ext j; simp [T]
  have hTn : T n = Finset.univ := by ext j; simp [T]
  have h_prev : ∀ i : Fin n, permPrecedingSet σ (σ i) = T i.1 := fun i ↦ by
    ext j; simp only [permPrecedingSet, T, Finset.mem_filter, Finset.mem_univ, true_and,
      σ.symm_apply_apply]; rfl
  have h_next : ∀ i : Fin n, insert (σ i) (permPrecedingSet σ (σ i)) = T (i.1 + 1) := fun i ↦ by
    ext j; simp only [Finset.mem_insert, permPrecedingSet, T, Finset.mem_filter, Finset.mem_univ,
      true_and, σ.symm_apply_apply, Nat.lt_succ_iff]
    have hj_eq : j = σ i ↔ (σ.symm j : ℕ) = i.1 :=
      ⟨fun h ↦ by simp [h], fun h ↦ σ.symm.injective (Fin.ext (by simp [h]))⟩
    change j = σ i ∨ σ.symm j < i ↔ (σ.symm j : ℕ) ≤ i.1
    rw [hj_eq, Fin.lt_def, or_comm]
    exact Nat.le_iff_lt_or_eq.symm
  have hsum : ∑ k : Fin n, (G (insert k (permPrecedingSet σ k)) - G (permPrecedingSet σ k)) =
      ∑ i : Fin n, (G (T (i.1 + 1)) - G (T i.1)) :=
    (Fintype.sum_equiv σ (fun i ↦ G (T (i.1 + 1)) - G (T i.1))
      (fun k ↦ G (insert k (permPrecedingSet σ k)) - G (permPrecedingSet σ k))
      (fun i ↦ by rw [h_next, h_prev])).symm
  rw [hsum, Fin.sum_univ_eq_sum_range (fun m ↦ G (T (m + 1)) - G (T m)) n,
    Finset.sum_range_sub (fun m ↦ G (T m)) n, hTn, hT0]

/-- Number of permutations of `Fin n` for which `permPrecedingSet σ k = S`. -/
theorem card_permPrecedingSet_eq {n : ℕ} {k : Fin n} {S : Finset (Fin n)} (hk : k ∉ S) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ permPrecedingSet σ k = S).card =
      (S.card)! * (n - 1 - S.card)! := by
  classical
  let C : Finset (Fin n) := (Finset.univ.erase k) \ S
  have hS_sub : S ⊆ Finset.univ.erase k := Finset.subset_erase.2 ⟨Finset.subset_univ _, hk⟩
  have hC_card : C.card = n - 1 - S.card := by
    rw [Finset.card_sdiff_of_subset hS_sub, Finset.card_erase_of_mem (Finset.mem_univ k),
      Finset.card_univ, Fintype.card_fin]
  have hS_le : S.card ≤ n - 1 := by
    simpa [Finset.card_erase_of_mem (Finset.mem_univ k)] using Finset.card_le_card hS_sub
  have hn_pos : 0 < n := k.pos; have hsum_card : S.card + 1 + C.card = n := by omega
  let e1 := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let e2 := Fintype.equivFinOfCardEq (Fintype.card_coe C)
  let finSum : (Fin S.card ⊕ Fin 1) ⊕ Fin C.card ≃ Fin n :=
    ((finSumFinEquiv.sumCongr (Equiv.refl (Fin C.card))).trans finSumFinEquiv).trans
      (finCongr hsum_card)
  have hmemC : ∀ j : Fin n, j ∉ S → j ≠ k → j ∈ C := fun j hjS hjk ↦
    Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hjk, Finset.mem_univ j⟩, hjS⟩
  let idxSum : (S ⊕ Fin 1) ⊕ C ≃ Fin n :=
    { toFun := Sum.elim (Sum.elim (fun a ↦ a.1) (fun _ ↦ k)) (fun b ↦ b.1)
      invFun := fun j ↦ if hjS : j ∈ S then Sum.inl (Sum.inl ⟨j, hjS⟩)
        else if hjk : j = k then Sum.inl (Sum.inr 0) else Sum.inr ⟨j, hmemC j hjS hjk⟩
      left_inv := fun s ↦ by
        rcases s with (⟨a, ha⟩ | i) | ⟨b, hb⟩
        · simp [ha]
        · obtain rfl : i = 0 := Subsingleton.elim i 0; simp [hk]
        · simp [(Finset.mem_sdiff.1 hb).2, (Finset.mem_erase.1 (Finset.mem_sdiff.1 hb).1).1]
      right_inv := fun j ↦ by dsimp only; split_ifs with hjS hjk <;> simp_all }
  have h_lt_card : ∀ τ : Equiv.Perm (Fin n),
      (Finset.univ.filter fun j : Fin n ↦ τ j < τ k).card = (τ k : ℕ) := fun τ ↦ by
    have hmap : Finset.univ.filter (fun j : Fin n ↦ τ j < τ k) =
        (Finset.univ.filter (fun m : Fin n ↦ m < τ k)).map τ.symm.toEmbedding := by ext j; simp
    have hIio : Finset.univ.filter (fun m : Fin n ↦ m < τ k) = Finset.Iio (τ k) := by ext m; simp
    rw [hmap, Finset.card_map, hIio, Fin.card_Iio]
  have h_tau_k : ∀ {σ : Equiv.Perm (Fin n)}, permPrecedingSet σ k = S →
      (σ.symm k : ℕ) = S.card := fun hσ ↦ by rw [← h_lt_card _]; congr 1
  have h_tau_S : ∀ {σ : Equiv.Perm (Fin n)}, permPrecedingSet σ k = S →
      ∀ j ∈ S, (σ.symm j : ℕ) < S.card := fun {σ} hσ j hj ↦ by
    rw [← h_tau_k hσ]; exact (Finset.mem_filter.1 (hσ.symm ▸ hj : j ∈ permPrecedingSet σ k)).2
  have h_tau_C : ∀ {σ : Equiv.Perm (Fin n)}, permPrecedingSet σ k = S →
      ∀ j ∈ C, S.card < (σ.symm j : ℕ) := fun {σ} hσ j hj ↦ by
    have hnot : ¬ (σ.symm j < σ.symm k) := fun hlt ↦
      (Finset.mem_sdiff.1 hj).2 (hσ ▸ Finset.mem_filter.2 ⟨Finset.mem_univ j, hlt⟩)
    have hne : (σ.symm j : ℕ) ≠ (σ.symm k : ℕ) := fun h ↦
      (Finset.mem_erase.1 (Finset.mem_sdiff.1 hj).1).1 (σ.symm.injective (Fin.ext h))
    rw [← h_tau_k hσ]; exact lt_of_le_of_ne (not_lt.1 hnot) hne.symm
  let τOf : Equiv.Perm S × Equiv.Perm C → Equiv.Perm (Fin n) := fun ⟨π₁, π₂⟩ ↦
    idxSum.symm.trans
      ((((π₁.trans e1).sumCongr (Equiv.refl (Fin 1))).sumCongr (π₂.trans e2)).trans finSum)
  have hτS : ∀ (π₁ : Equiv.Perm S) (π₂ : Equiv.Perm C) (a : S),
      (τOf (π₁, π₂) a.1 : ℕ) = (e1 (π₁ a) : ℕ) := fun π₁ π₂ a ↦ by
    have ha : idxSum.symm a.1 = Sum.inl (Sum.inl a) := by simp [idxSum, a.2]
    dsimp only [τOf]; rw [Equiv.trans_apply, ha]; simp [finSum]
  have hτC : ∀ (π₁ : Equiv.Perm S) (π₂ : Equiv.Perm C) (b : C),
      (τOf (π₁, π₂) b.1 : ℕ) = S.card + 1 + (e2 (π₂ b) : ℕ) := fun π₁ π₂ b ↦ by
    have hb : idxSum.symm b.1 = Sum.inr b := by
      simp [idxSum, (Finset.mem_sdiff.1 b.2).2,
        (Finset.mem_erase.1 (Finset.mem_sdiff.1 b.2).1).1]
    dsimp only [τOf]; rw [Equiv.trans_apply, hb]; simp [finSum]
  have hτk : ∀ (π₁ : Equiv.Perm S) (π₂ : Equiv.Perm C),
      (τOf (π₁, π₂) k : ℕ) = S.card := fun π₁ π₂ ↦ by
    have hk_idx : idxSum.symm k = Sum.inl (Sum.inr 0) := by simp [idxSum, hk]
    dsimp only [τOf]; rw [Equiv.trans_apply, hk_idx]; simp [finSum]
  let invS : ∀ (σ : Equiv.Perm (Fin n)), permPrecedingSet σ k = S → Equiv.Perm S := fun σ hσ ↦
    let g1 : S → Fin S.card := fun a ↦ ⟨(σ.symm a.1 : ℕ), h_tau_S hσ a.1 a.2⟩
    (Equiv.ofBijective g1 ((Fintype.bijective_iff_injective_and_card g1).2
      ⟨fun a₁ a₂ h ↦ Subtype.ext (σ.symm.injective (Fin.ext (Fin.mk.inj h))), by simp⟩)).trans
      e1.symm
  let invC : ∀ (σ : Equiv.Perm (Fin n)), permPrecedingSet σ k = S → Equiv.Perm C := fun σ hσ ↦
    let g2 : C → Fin C.card := fun b ↦
      ⟨(σ.symm b.1 : ℕ) - (S.card + 1), by have hlt := h_tau_C hσ b.1 b.2; omega⟩
    (Equiv.ofBijective g2 ((Fintype.bijective_iff_injective_and_card g2).2 ⟨fun b₁ b₂ h ↦ by
      have h1 := h_tau_C hσ b₁.1 b₁.2; have h2 := h_tau_C hσ b₂.1 b₂.2
      exact Subtype.ext (σ.symm.injective (Fin.ext (by
        have := Fin.mk.inj h; omega))), by simp⟩)).trans e2.symm
  let equivPerm : Equiv.Perm S × Equiv.Perm C ≃
      {σ : Equiv.Perm (Fin n) // permPrecedingSet σ k = S} :=
    { toFun := fun ⟨π₁, π₂⟩ ↦ ⟨(τOf (π₁, π₂)).symm, by
        ext j; simp only [permPrecedingSet, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.symm_symm]; rw [Fin.lt_def, hτk π₁ π₂]
        by_cases hjS : j ∈ S
        · rw [hτS π₁ π₂ ⟨j, hjS⟩]; exact iff_of_true (e1 (π₁ ⟨j, hjS⟩)).isLt hjS
        · by_cases hjk : j = k
          · subst hjk; simp [hτk π₁ π₂, hk]
          · rw [hτC π₁ π₂ ⟨j, hmemC j hjS hjk⟩]; exact iff_of_false (by omega) hjS⟩
      invFun := fun ⟨σ, hσ⟩ ↦ ⟨invS σ hσ, invC σ hσ⟩
      left_inv := fun ⟨π₁, π₂⟩ ↦ by
        ext1
        · ext a; dsimp [invS]; simp [hτS π₁ π₂ a]
        · ext b; dsimp [invC]
          have hsub : (τOf (π₁, π₂) b.1 : ℕ) - (S.card + 1) = (e2 (π₂ b) : ℕ) := by
            rw [hτC π₁ π₂ b]; omega
          change (e2.symm ⟨(τOf (π₁, π₂) b.1 : ℕ) - (S.card + 1), _⟩ : ℕ) = (π₂ b : ℕ)
          simp only [hsub, Fin.eta, Equiv.symm_apply_apply]
      right_inv := fun ⟨σ, hσ⟩ ↦ by
        have h_eq : τOf (invS σ hσ, invC σ hσ) = σ.symm := by
          ext y; by_cases hyS : y ∈ S
          · rw [hτS _ _ ⟨y, hyS⟩]; simp [invS]
          · by_cases hyk : y = k
            · subst hyk; rw [hτk _ _, h_tau_k hσ]
            · have hyC := hmemC y hyS hyk; have hlt := h_tau_C hσ y hyC
              rw [hτC _ _ ⟨y, hyC⟩]; simp [invC]; omega
        apply Subtype.ext
        change (τOf (invS σ hσ, invC σ hσ)).symm = σ
        rw [h_eq, Equiv.symm_symm] }
  rw [← Fintype.card_subtype, ← Fintype.card_congr equivPerm, Fintype.card_prod,
    Fintype.card_perm, Fintype.card_perm, Fintype.card_coe, Fintype.card_coe, hC_card]

/-- Averaging `H (permPrecedingSet σ k)` over all permutations `σ` of `Fin n` gives the weighted
sum over `S ⊆ [n] \ {k}` with weights `permPrecedingWeight n S`. -/
theorem avg_permPrecedingSet_eq {n : ℕ} (k : Fin n) (H : Finset (Fin n) → ℝ) :
    ((n ! : ℕ) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), H (permPrecedingSet σ k) =
      ∑ S ∈ (Finset.univ.erase k).powerset, permPrecedingWeight n S * H S := by
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      permPrecedingSet σ k ∈ (Finset.univ.erase k).powerset := fun σ _ ↦
    Finset.mem_powerset.2 (Finset.subset_erase.2
      ⟨Finset.subset_univ _, notMem_permPrecedingSet σ k⟩)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hk : k ∉ S := (Finset.subset_erase.1 (Finset.mem_powerset.1 hS)).2
  rw [Finset.sum_congr rfl (fun σ hσ ↦ by rw [(Finset.mem_filter.1 hσ).2]),
    Finset.sum_const, nsmul_eq_mul, card_permPrecedingSet_eq hk, permPrecedingWeight_apply]
  push_cast; ring

/-- **Weighted subset-difference telescoping identity**:
`∑ k, ∑ S ∈ (univ.erase k).powerset, w_{k,S} * (G (insert k S) - G S) = G univ - G ∅`. -/
theorem sum_permPrecedingWeight_sub_eq {n : ℕ} (G : Finset (Fin n) → ℝ) :
    ∑ k : Fin n, ∑ S ∈ (Finset.univ.erase k).powerset,
        permPrecedingWeight n S * (G (insert k S) - G S) =
      G Finset.univ - G ∅ := by
  simp_rw [← avg_permPrecedingSet_eq _ (fun S ↦ G (insert _ S) - G S)]
  have hcomm : ∑ k : Fin n, ((n ! : ℕ) : ℝ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin n), (G (insert k (permPrecedingSet σ k)) - G (permPrecedingSet σ k)) =
      ((n ! : ℕ) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
        ∑ k : Fin n, (G (insert k (permPrecedingSet σ k)) - G (permPrecedingSet σ k)) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
  rw [hcomm]; simp_rw [permTelescope_eq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))]

end SubsetProjectionAndCombinatorics

end Papers.arxiv_2610_21103
