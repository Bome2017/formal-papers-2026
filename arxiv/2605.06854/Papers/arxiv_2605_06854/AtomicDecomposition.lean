module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Heng Yang, "Simplicial
   Regularizability of the Pseudo-Moment Cone and Carathéodory-Type Atomic Decomposition of
   Moment Matrices", arXiv:2605.06854, https://arxiv.org/abs/2605.06854. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2605_06854.SimplicialRegularizability

import Mathlib.Probability.Independence.InfinitePi

/-!
# Carathéodory-Type Atomic Decomposition of Moment Matrices

This module formalizes Section 5.2 (`sections/raydecomp.tex`, lines 75–173) of Kang and Yang
(`arXiv:2605.06854v1`) under standard Lean axioms: simultaneous generic simplicial regularizability
across all nonempty atom subsets, inductive subset peeling for Algorithm 1, Theorem 4
(`\label{thm:ray:atomic-decomp}`), end-to-end spectral weight and atom recovery in Corollary 1
(`\label{cor:ray:recover}`), an explicit i.i.d. uniform-ball probe probability space, and joint
intended-domain non-vacuity at $(n, d, s) = (3, 2, 2)$ ($\Sigma_{4,4}^*$).

## Main declarations

- `Papers.«arxiv-2605.06854».AllSubsetsSimplicial`,
  `Papers.«arxiv-2605.06854».AllSubsetsSimplicialInhomog`,
  `Papers.«arxiv-2605.06854».allSubsetsSimplicialInhomog_iff_allSubsetsSimplicial`,
  `Papers.«arxiv-2605.06854».holdsGenericallyOn_allSubsetsSimplicial`,
  `Papers.«arxiv-2605.06854».holdsGenericallyOn_allSubsetsSimplicial_inhomog`: simultaneous
  nonvanishing weights and simplicial minimal-face regularizability across all nonempty subsets
  $J \subseteq [s]$, proved generic via coordinate projections, Lemma 1, and Lemma 2.
- `Papers.«arxiv-2605.06854».ae_rayDecomp_of_subset_simplicial`: general probability-one
  simplicial subset-peeling theorem for any pointed cone $C \subseteq \mathbb{S}^\iota$.
- `Papers.«arxiv-2605.06854».ae_atomicDecomp_of_allSubsetsSimplicial`,
  `Papers.«arxiv-2605.06854».ae_atomicDecomp_of_allSubsetsSimplicialInhomog`,
  `Papers.«arxiv-2605.06854».ae_atomicDecomp_pseudoMomentCone`,
  `Papers.«arxiv-2605.06854».ae_atomicDecomp_inhomogPseudoMomentCone`,
  `Papers.«arxiv-2605.06854».ae_atomicDecomp_inhomogPseudoMomentCone_of_two_le`: Theorem 4
  (`\label{thm:ray:atomic-decomp}`, `\eqref{eq:ray:atomic-tk-Mk}`) on both the homogenized and
  inhomogeneous pseudo-moment cones.
- `Papers.«arxiv-2605.06854».ae_recover_weights_and_atoms_of_allSubsetsSimplicialInhomog`,
  `Papers.«arxiv-2605.06854».ae_recover_weights_and_atoms`,
  `Papers.«arxiv-2605.06854».ae_recover_weights_and_atoms_eigenvectors`: end-to-end generic
  recovery of squared weights and atom centers (Corollary 1, `\label{cor:ray:recover}`).
- `Papers.«arxiv-2605.06854».uniformBallMarginal`,
  `Papers.«arxiv-2605.06854».uniformBallProbeMeasure`,
  `Papers.«arxiv-2605.06854».iIndepFun_coord_uniformBallProbeMeasure`,
  `Papers.«arxiv-2605.06854».absolutelyContinuous_map_coord_uniformBallProbeMeasure`,
  `Papers.«arxiv-2605.06854».nonvacuity_atomicDecomp_n3_d2_s2`: explicit i.i.d. uniform-ball
  probe measure and joint intended-domain non-vacuity at $(n, d, s) = (3, 2, 2)$.

## Source correspondence

- `sections/raydecomp.tex`:
  `\label{thm:ray:atomic-decomp}`, `\eqref{eq:ray:atomic-tk-Mk}`, `\label{cor:ray:recover}`.

-/

public section

namespace Papers.arxiv_2605_06854

open MeasureTheory ProbabilityTheory Set
open scoped Matrix Topology NNReal ENNReal

/-! ### Simultaneous simplicial regularizability across all nonempty subsets -/

section AllSubsetsSimplicial

-- Source: \label{thm:ray:atomic-decomp}
/-- Simultaneous weight nonvanishing and simplicial minimal-face regularizability in
`pseudoMomentMatrixCone (n + 1) d` across every nonempty index subset `J: Finset (Fin s)`. -/
@[expose] def AllSubsetsSimplicial (n d s : ℕ) (p : Fin s → ℝ × (Fin n → ℝ)) : Prop :=
  (∀ i : Fin s, (p i).1 ≠ 0) ∧
    ∀ J : Finset (Fin s), J.Nonempty →
      ((pseudoMomentMatrixCone (n + 1) d).minFace
          (∑ i ∈ J, ((p i).1 ^ 2) • plantedAtomMatrix d (p i).2) :
        PointedCone ℝ (Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d))) =
        PointedCone.hull ℝ
          (Set.range fun j : {i : Fin s // i ∈ J} ↦ plantedAtomMatrix d (p j.1).2) ∧
      LinearIndependent ℝ (fun j : {i : Fin s // i ∈ J} ↦ plantedAtomMatrix d (p j.1).2)

/-- Definitional formula for `AllSubsetsSimplicial`. -/
theorem allSubsetsSimplicial_def (n d s : ℕ) (p : Fin s → ℝ × (Fin n → ℝ)) :
    AllSubsetsSimplicial n d s p =
      ((∀ i : Fin s, (p i).1 ≠ 0) ∧
        ∀ J : Finset (Fin s), J.Nonempty →
          ((pseudoMomentMatrixCone (n + 1) d).minFace
              (∑ i ∈ J, ((p i).1 ^ 2) • plantedAtomMatrix d (p i).2) :
            PointedCone ℝ (Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d))) =
            PointedCone.hull ℝ
              (Set.range fun j : {i : Fin s // i ∈ J} ↦ plantedAtomMatrix d (p j.1).2) ∧
          LinearIndependent ℝ (fun j : {i : Fin s // i ∈ J} ↦ plantedAtomMatrix d (p j.1).2)) := rfl

@[simp, grind =]
theorem allSubsetsSimplicial_iff {n d s : ℕ} {p : Fin s → ℝ × (Fin n → ℝ)} :
    AllSubsetsSimplicial n d s p ↔
      (∀ i : Fin s, (p i).1 ≠ 0) ∧
        ∀ J : Finset (Fin s), J.Nonempty →
          ((pseudoMomentMatrixCone (n + 1) d).minFace
              (∑ i ∈ J, ((p i).1 ^ 2) • plantedAtomMatrix d (p i).2) :
            PointedCone ℝ (Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d))) =
            PointedCone.hull ℝ
              (Set.range fun j : {i : Fin s // i ∈ J} ↦ plantedAtomMatrix d (p j.1).2) ∧
          LinearIndependent ℝ (fun j : {i : Fin s // i ∈ J} ↦ plantedAtomMatrix d (p j.1).2) :=
  Iff.rfl

-- Source: \label{thm:ray:atomic-decomp}
/-- Simultaneous weight nonvanishing and simplicial minimal-face regularizability in
`inhomogPseudoMomentMatrixCone n d` across every nonempty index subset `J: Finset (Fin s)`. -/
@[expose] def AllSubsetsSimplicialInhomog (n d s : ℕ) (p : Fin s → ℝ × (Fin n → ℝ)) : Prop :=
  (∀ i : Fin s, (p i).1 ≠ 0) ∧
    ∀ J : Finset (Fin s), J.Nonempty →
      ((inhomogPseudoMomentMatrixCone n d).minFace
          (∑ i ∈ J, ((p i).1 ^ 2) •
            Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p i).2)) :
        PointedCone ℝ (Matrix.SymmFrobenius (BoundedMultiIndex n d))) =
        PointedCone.hull ℝ (Set.range fun j : {i : Fin s // i ∈ J} ↦
          Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p j.1).2)) ∧
      LinearIndependent ℝ (fun j : {i : Fin s // i ∈ J} ↦
        Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p j.1).2))

/-- Definitional formula for `AllSubsetsSimplicialInhomog`. -/
theorem allSubsetsSimplicialInhomog_def (n d s : ℕ) (p : Fin s → ℝ × (Fin n → ℝ)) :
    AllSubsetsSimplicialInhomog n d s p =
      ((∀ i : Fin s, (p i).1 ≠ 0) ∧
        ∀ J : Finset (Fin s), J.Nonempty →
          ((inhomogPseudoMomentMatrixCone n d).minFace
              (∑ i ∈ J, ((p i).1 ^ 2) •
                Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p i).2)) :
            PointedCone ℝ (Matrix.SymmFrobenius (BoundedMultiIndex n d))) =
            PointedCone.hull ℝ (Set.range fun j : {i : Fin s // i ∈ J} ↦
              Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p j.1).2)) ∧
          LinearIndependent ℝ (fun j : {i : Fin s // i ∈ J} ↦
            Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p j.1).2))) := rfl

@[simp, grind =]
theorem allSubsetsSimplicialInhomog_iff {n d s : ℕ} {p : Fin s → ℝ × (Fin n → ℝ)} :
    AllSubsetsSimplicialInhomog n d s p ↔
      (∀ i : Fin s, (p i).1 ≠ 0) ∧
        ∀ J : Finset (Fin s), J.Nonempty →
          ((inhomogPseudoMomentMatrixCone n d).minFace
              (∑ i ∈ J, ((p i).1 ^ 2) •
                Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p i).2)) :
            PointedCone ℝ (Matrix.SymmFrobenius (BoundedMultiIndex n d))) =
            PointedCone.hull ℝ (Set.range fun j : {i : Fin s // i ∈ J} ↦
              Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p j.1).2)) ∧
          LinearIndependent ℝ (fun j : {i : Fin s // i ∈ J} ↦
            Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p j.1).2)) := Iff.rfl

private def subsetCoordProj {n s : ℕ} (J : Finset (Fin s)) :
    (Fin s → ℝ × (Fin n → ℝ)) →ₗ[ℝ] (Fin J.card → ℝ × (Fin n → ℝ)) where
  toFun p k := p (J.orderEmbOfFin rfl k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma range_subsetCoordProj_eq_univ {n s : ℕ} (J : Finset (Fin s)) :
    Set.range (subsetCoordProj (n := n) J) = Set.univ := by
  ext q; simp only [Set.mem_range, Set.mem_univ, iff_true]
  let e := J.orderEmbOfFin rfl
  exact ⟨Function.extend e q 0, funext fun k ↦ e.injective.extend_apply q 0 k⟩

private noncomputable def finCardEquivSubtype {s : ℕ} (J : Finset (Fin s)) :
    Fin J.card ≃ {i : Fin s // i ∈ J} :=
  (J.orderIsoOfFin rfl).toEquiv

@[simp]
private lemma coe_finCardEquivSubtype {s : ℕ} (J : Finset (Fin s)) (k : Fin J.card) :
    (finCardEquivSubtype J k).1 = J.orderEmbOfFin rfl k :=
  Finset.coe_orderIsoOfFin_apply J rfl k

private def finsetUnivEquiv (α : Type*) [Fintype α] :
    {a : α // a ∈ (Finset.univ : Finset α)} ≃ α where
  toFun x := x.1
  invFun a := ⟨a, Finset.mem_univ a⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma range_comp_equiv {α β γ : Type*} (e : α ≃ β) (g : β → γ) :
    Set.range (g ∘ e) = Set.range g := by
  ext y; exact ⟨fun ⟨a, ha⟩ ↦ ⟨e a, ha⟩, fun ⟨b, hb⟩ ↦ ⟨e.symm b, by simpa using hb⟩⟩

/-- Exact equivalence between `AllSubsetsSimplicialInhomog` and `AllSubsetsSimplicial` under
`homogenizeSymmMatrixEquiv n d`. -/
theorem allSubsetsSimplicialInhomog_iff_allSubsetsSimplicial {n d s : ℕ}
    (p : Fin s → ℝ × (Fin n → ℝ)) :
    AllSubsetsSimplicialInhomog n d s p ↔ AllSubsetsSimplicial n d s p := by
  rw [allSubsetsSimplicialInhomog_iff, allSubsetsSimplicial_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun J ↦ imp_congr_right fun _ ↦ ?_
  let eJ := finCardEquivSubtype J
  let wJ : Fin J.card → ℝ := fun k ↦ (p (J.orderEmbOfFin rfl k)).1
  let zJ : Fin J.card → Fin n → ℝ := fun k ↦ (p (J.orderEmbOfFin rfl k)).2
  let gIn : {i : Fin s // i ∈ J} → Matrix.SymmFrobenius (BoundedMultiIndex n d) :=
    fun j ↦ Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p j.1).2)
  let gHom : {i : Fin s // i ∈ J} → Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d) :=
    fun j ↦ plantedAtomMatrix d (p j.1).2
  have hgIn : (fun k ↦ Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (zJ k))) =
      gIn ∘ eJ := funext fun k ↦ by
    dsimp only [gIn, zJ, Function.comp_apply]; rw [coe_finCardEquivSubtype]
  have hgHom : (fun k ↦ plantedAtomMatrix d (zJ k)) = gHom ∘ eJ := funext fun k ↦ by
    dsimp only [gHom, zJ, Function.comp_apply]; rw [coe_finCardEquivSubtype]
  have hsum_in : (∑ i ∈ J, ((p i).1 ^ 2) •
        Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p i).2)) =
      ∑ k : Fin J.card, (wJ k ^ 2) •
        Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (zJ k)) := by
    rw [← Finset.sum_coe_sort J]; symm; refine Fintype.sum_equiv eJ _ _ fun k ↦ ?_
    dsimp only [wJ, zJ]; rw [coe_finCardEquivSubtype]
  have hsum_hom : (∑ i ∈ J, ((p i).1 ^ 2) • plantedAtomMatrix d (p i).2) =
      plantedMomentMatrix d wJ zJ := by
    rw [plantedMomentMatrix_eq_sum_plantedAtomMatrix, ← Finset.sum_coe_sort J]; symm
    refine Fintype.sum_equiv eJ _ _ fun k ↦ ?_
    dsimp only [wJ, zJ]; rw [coe_finCardEquivSubtype]
  change (_ = PointedCone.hull ℝ (Set.range gIn) ∧ LinearIndependent ℝ gIn) ↔
    (_ = PointedCone.hull ℝ (Set.range gHom) ∧ LinearIndependent ℝ gHom)
  rw [hsum_in, hsum_hom, ← range_comp_equiv eJ gIn, ← range_comp_equiv eJ gHom,
    ← linearIndependent_equiv eJ (f := gIn), ← linearIndependent_equiv eJ (f := gHom),
    ← hgIn, ← hgHom, minFace_inhomogPseudoMomentMatrixCone_eq_hull_iff,
    linearIndependent_outerSelf_inhomogMonomialVecLp_iff]

/-- Generic simultaneous simplicial regularizability across all nonempty subsets on
`pseudoMomentMatrixCone (n + 1) d`: for `1 ≤ d`, `1 ≤ s`, and `(s : ℝ) ≤ simplicialAtomBound n d`,
`AllSubsetsSimplicial n d s` holds generically on `Fin s → ℝ × (Fin n → ℝ)`. -/
theorem holdsGenericallyOn_allSubsetsSimplicial {n d s : ℕ}
    (hd : 1 ≤ d) (hs : 1 ≤ s) (hbound : (s : ℝ) ≤ simplicialAtomBound n d) :
    HoldsGenericallyOn Set.univ (AllSubsetsSimplicial n d s) := by
  let S : Finset (Finset (Fin s)) := Finset.univ.filter Finset.Nonempty
  have hsub : ∀ J ∈ S, HoldsGenericallyOn Set.univ (fun p : Fin s → ℝ × (Fin n → ℝ) ↦
      ((pseudoMomentMatrixCone (n + 1) d).minFace
          (∑ i ∈ J, ((p i).1 ^ 2) • plantedAtomMatrix d (p i).2) :
        PointedCone ℝ (Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d))) =
        PointedCone.hull ℝ
          (Set.range fun j : {i : Fin s // i ∈ J} ↦ plantedAtomMatrix d (p j.1).2) ∧
      LinearIndependent ℝ (fun j : {i : Fin s // i ∈ J} ↦ plantedAtomMatrix d (p j.1).2)) := by
    intro J hJ_mem
    have hm : 1 ≤ J.card := Finset.card_pos.mpr (Finset.mem_filter.mp hJ_mem).2
    have hm_le_s : J.card ≤ s := (Finset.card_le_univ J).trans_eq (Fintype.card_fin s)
    have hm_bound : (J.card : ℝ) ≤ simplicialAtomBound n d :=
      (Nat.cast_le.mpr hm_le_s).trans hbound
    let πJ := subsetCoordProj (n := n) J
    have hpull := (simplicial_regularizability_pseudoMomentCone hd hm hm_bound).comp_isPolynomialMap
      (LinearMap.isPolynomialMap πJ) (Set.subset_univ _)
      (by
        rw [range_subsetCoordProj_eq_univ]
        exact @subset_closure _ (Module.zariskiTopology ℝ _) _)
    refine hpull.mono fun p _ ⟨hface, hli⟩ ↦ ?_
    let eJ := finCardEquivSubtype J
    let gHom : {i : Fin s // i ∈ J} → Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d) :=
      fun j ↦ plantedAtomMatrix d (p j.1).2
    have hcomp : (fun k : Fin J.card ↦ plantedAtomMatrix d (πJ p k).2) = gHom ∘ eJ :=
      funext fun k ↦ by
        dsimp only [πJ, subsetCoordProj, LinearMap.coe_mk, AddHom.coe_mk, gHom, Function.comp_apply]
        rw [coe_finCardEquivSubtype]
    have hsum : plantedMomentMatrix d (fun k ↦ (πJ p k).1) (fun k ↦ (πJ p k).2) =
        ∑ i ∈ J, ((p i).1 ^ 2) • plantedAtomMatrix d (p i).2 := by
      rw [plantedMomentMatrix_eq_sum_plantedAtomMatrix, ← Finset.sum_coe_sort J]
      refine Fintype.sum_equiv eJ _ _ fun k ↦ ?_
      dsimp only [πJ, subsetCoordProj, LinearMap.coe_mk, AddHom.coe_mk]
      rw [coe_finCardEquivSubtype]
    rw [hsum, hcomp, range_comp_equiv eJ gHom] at hface
    rw [hcomp] at hli
    exact ⟨hface, (linearIndependent_equiv eJ (f := gHom)).mp hli⟩
  have hall := HoldsGenericallyOn.and isIrreducibleVariety_univ
    (simplicial_regularizability_pseudoMomentCone_full hd hs hbound)
    (HoldsGenericallyOn.forall_finset S isIrreducibleVariety_univ hsub)
  exact hall.mono fun p _ ⟨⟨_, _, hw⟩, hJ⟩ ↦ ⟨hw, fun J hJne ↦
    hJ J (Finset.mem_filter.mpr ⟨Finset.mem_univ J, hJne⟩)⟩

/-- Generic simultaneous simplicial regularizability across all nonempty subsets on
`inhomogPseudoMomentMatrixCone n d`: for `1 ≤ d`, `1 ≤ s`, and `(s : ℝ) ≤ simplicialAtomBound n d`,
`AllSubsetsSimplicialInhomog n d s` holds generically on `Fin s → ℝ × (Fin n → ℝ)`. -/
theorem holdsGenericallyOn_allSubsetsSimplicial_inhomog {n d s : ℕ}
    (hd : 1 ≤ d) (hs : 1 ≤ s) (hbound : (s : ℝ) ≤ simplicialAtomBound n d) :
    HoldsGenericallyOn Set.univ (AllSubsetsSimplicialInhomog n d s) :=
  (holdsGenericallyOn_allSubsetsSimplicial hd hs hbound).mono fun p _ hp ↦
    (allSubsetsSimplicialInhomog_iff_allSubsetsSimplicial p).mpr hp

/-- Euclidean density of `AllSubsetsSimplicial n d s` whenever `1 ≤ d`, `1 ≤ s`, and
`(s : ℝ) ≤ simplicialAtomBound n d`. -/
theorem dense_allSubsetsSimplicial {n d s : ℕ}
    (hd : 1 ≤ d) (hs : 1 ≤ s) (hbound : (s : ℝ) ≤ simplicialAtomBound n d) :
    Dense {p : Fin s → ℝ × (Fin n → ℝ) | AllSubsetsSimplicial n d s p} :=
  (holdsGenericallyOn_allSubsetsSimplicial hd hs hbound).dense_euclidean_univ

/-- Euclidean density of `AllSubsetsSimplicialInhomog n d s` whenever `1 ≤ d`, `1 ≤ s`, and
`(s : ℝ) ≤ simplicialAtomBound n d`. -/
theorem dense_allSubsetsSimplicial_inhomog {n d s : ℕ}
    (hd : 1 ≤ d) (hs : 1 ≤ s) (hbound : (s : ℝ) ≤ simplicialAtomBound n d) :
    Dense {p : Fin s → ℝ × (Fin n → ℝ) | AllSubsetsSimplicialInhomog n d s p} :=
  (holdsGenericallyOn_allSubsetsSimplicial_inhomog hd hs hbound).dense_euclidean_univ

end AllSubsetsSimplicial

/-! ### General simplicial subset-peeling theorem -/

section SubsetPeeling

private def snocEmb {m s : ℕ} (f : Fin m ↪ Fin s) (x : Fin s)
    (hx : x ∉ Finset.univ.image f) : Fin (m + 1) ↪ Fin s where
  toFun k := Fin.lastCases x (fun i ↦ f i) k
  inj' a b hab := by
    dsimp only at hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast j =>
        rw [Fin.lastCases_last, Fin.lastCases_castSucc] at hab
        exact False.elim (hx (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hab.symm⟩))
    | cast i =>
      induction b using Fin.lastCases with
      | last =>
        rw [Fin.lastCases_castSucc, Fin.lastCases_last] at hab
        exact False.elim (hx (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hab⟩))
      | cast j =>
        rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc] at hab
        exact congrArg Fin.castSucc (f.injective hab)

@[simp]
private lemma snocEmb_last {m s : ℕ} (f : Fin m ↪ Fin s) (x : Fin s)
    (hx : x ∉ Finset.univ.image f) : snocEmb f x hx (Fin.last m) = x := by
  change Fin.lastCases x (fun j ↦ f j) (Fin.last m) = x; exact Fin.lastCases_last

@[simp]
private lemma snocEmb_castSucc {m s : ℕ} (f : Fin m ↪ Fin s) (x : Fin s)
    (hx : x ∉ Finset.univ.image f) (i : Fin m) : snocEmb f x hx i.castSucc = f i := by
  change Fin.lastCases x (fun j ↦ f j) i.castSucc = f i; exact Fin.lastCases_castSucc i

private lemma sdiff_image_snocEmb {m s : ℕ} (f : Fin m ↪ Fin s) (x : Fin s)
    (hx : x ∉ Finset.univ.image f) :
    Finset.univ \ Finset.univ.image (snocEmb f x hx) =
      (Finset.univ \ Finset.univ.image f).erase x := by
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_erase]
  refine ⟨fun hnot ↦ ⟨fun hyx ↦ hnot ⟨Fin.last m, by rw [snocEmb_last, hyx]⟩,
    fun ⟨i, hfi⟩ ↦ hnot ⟨i.castSucc, by rw [snocEmb_castSucc, hfi]⟩⟩, ?_⟩
  rintro ⟨hyx, hnot⟩ ⟨k, hk⟩
  induction k using Fin.lastCases with
  | last => rw [snocEmb_last] at hk; exact hyx hk.symm
  | cast i => rw [snocEmb_castSucc] at hk; exact hnot ⟨i, hk⟩

private lemma sum_subtype_erase_eq_sum_erase {E : Type*} [AddCommGroup E] {s : ℕ}
    (J : Finset (Fin s)) (j₀ : {i : Fin s // i ∈ J}) (g : Fin s → E) :
    (∑ j ∈ (Finset.univ : Finset {i : Fin s // i ∈ J}).erase j₀, g j.1) =
      ∑ i ∈ J.erase j₀.1, g i := by
  have h1 := Finset.add_sum_erase (Finset.univ : Finset {i : Fin s // i ∈ J})
    (fun j ↦ g j.1) (Finset.mem_univ j₀)
  have h2 := Finset.add_sum_erase J g j₀.2
  rw [Finset.sum_coe_sort J g] at h1
  exact add_left_cancel (h1.trans h2.symm)

private lemma rayDecompLength_eq_of_eq_zero_of_lt_ne_zero {ι : Type*} [Fintype ι]
    {C : PointedCone ℝ (Matrix.SymmFrobenius ι)} {X : Matrix.SymmFrobenius ι}
    {b : ℕ → Matrix.SymmFrobenius ι} {s : ℕ}
    (h0 : rayDecompState C X b s = 0) (hne : ∀ k : Fin s, rayDecompState C X b k.1 ≠ 0) :
    rayDecompLength C X b = s := by
  let dec : DecidablePred (fun r ↦ rayDecompState C X b r = 0) :=
    fun _ ↦ Classical.propDecidable _
  have hex : ∃ r, rayDecompState C X b r = 0 := ⟨s, h0⟩
  have hlen : rayDecompLength C X b = @Nat.find _ dec hex := by
    change @dite _ (∃ r, rayDecompState C X b r = 0) (Classical.propDecidable _)
      (fun h ↦ @Nat.find _ dec h) (fun _ ↦ 0) = @Nat.find _ dec hex
    exact dite_eq_left hex
  rw [hlen]
  refine le_antisymm (@Nat.find_min' _ dec hex _ h0) ?_
  by_contra! hlt
  exact hne ⟨@Nat.find _ dec hex, hlt⟩ (@Nat.find_spec _ dec hex)

/-- **General simplicial subset-peeling theorem**: for any pointed cone
`C : PointedCone ℝ (Matrix.SymmFrobenius ι)`, PSD generators `H : Fin s → Matrix.SymmFrobenius ι`,
and strictly positive weights `c : Fin s → ℝ` such that every nonempty subset sum
`∑ i ∈ J, c i • H i` has minimal face `PointedCone.hull ℝ {H i | i ∈ J}` with `{H i | i ∈ J}`
linearly independent, any sequence of measurable random probes `B : ℕ → Ω → Matrix.SymmFrobenius ι`
with `Measure.map (B k) P ≪ volume` almost surely peels off all `s` generators in `s` steps up to
a permutation `σ : Equiv.Perm (Fin s)`. -/
theorem ae_rayDecomp_of_subset_simplicial {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {s : ℕ} {C : PointedCone ℝ (Matrix.SymmFrobenius ι)}
    {H : Fin s → Matrix.SymmFrobenius ι} (hpsd : ∀ i, H i ∈ ProperCone.psdCone ι)
    {c : Fin s → ℝ} (hc : ∀ i, 0 < c i)
    (hsimplicial : ∀ J : Finset (Fin s), J.Nonempty →
      (C.minFace (∑ i ∈ J, c i • H i) : PointedCone ℝ (Matrix.SymmFrobenius ι)) =
        PointedCone.hull ℝ (Set.range fun j : {i : Fin s // i ∈ J} ↦ H j.1) ∧
      LinearIndependent ℝ (fun j : {i : Fin s // i ∈ J} ↦ H j.1))
    {B : ℕ → Ω → Matrix.SymmFrobenius ι} (hB_meas : ∀ k, Measurable (B k))
    (hB_ac : ∀ k, Measure.map (B k) P ≪ (volume : Measure (Matrix.SymmFrobenius ι))) :
    ∀ᵐ ω ∂P,
      (∀ k : ℕ, rayDecompState C (∑ i : Fin s, c i • H i) (B · ω) k ≠ 0 →
        ∃ M, rayDecompMinimizerSet C
          (rayDecompState C (∑ i : Fin s, c i • H i) (B · ω) k) (B k ω) = {M}) ∧
      rayDecompState C (∑ i : Fin s, c i • H i) (B · ω) s = 0 ∧
      rayDecompLength C (∑ i : Fin s, c i • H i) (B · ω) = s ∧
      ∃ σ : Equiv.Perm (Fin s), ∀ k : Fin s,
        rayDecompState C (∑ i : Fin s, c i • H i) (B · ω) k.1 ≠ 0 ∧
        rayDecompMinimizerSet C
          (rayDecompState C (∑ i : Fin s, c i • H i) (B · ω) k.1) (B k.1 ω) =
          {((H (σ k)).toMatrix.trace)⁻¹ • H (σ k)} ∧
        rayDecompRay C (∑ i : Fin s, c i • H i) (B · ω) k.1 =
          ((H (σ k)).toMatrix.trace)⁻¹ • H (σ k) ∧
        rayDecompWeight C (∑ i : Fin s, c i • H i) (B · ω) k.1 =
          c (σ k) * (H (σ k)).toMatrix.trace := by
  let X : Matrix.SymmFrobenius ι := ∑ i : Fin s, c i • H i
  let NeSub := {J : Finset (Fin s) // J.Nonempty}
  have hae : ∀ᵐ ω ∂P, ∀ (k : Fin s) (J : NeSub), ∃ j : {i : Fin s // i ∈ J.1},
      rayDecompMinimizerSet C (∑ i ∈ J.1, c i • H i) (B k.1 ω) =
        {((H j.1).toMatrix.trace)⁻¹ • H j.1} ∧
      rayDecompMinimizer C (∑ i ∈ J.1, c i • H i) (B k.1 ω) =
        ((H j.1).toMatrix.trace)⁻¹ • H j.1 := by
    refine Filter.eventually_all.mpr fun k ↦ Filter.eventually_all.mpr fun J ↦ ?_
    have : Nonempty {i : Fin s // i ∈ J.1} := J.2.coe_sort
    obtain ⟨hfaceJ, hliJ⟩ := hsimplicial J.1 J.2
    exact ae_rayDecompMinimizerSet_simplicial_eq_singleton hliJ (fun j ↦ hpsd j.1) hfaceJ
      (hB_meas k.1) (hB_ac k.1)
  filter_upwards [hae] with ω hω
  let b : ℕ → Matrix.SymmFrobenius ι := fun k ↦ B k ω
  have hind : ∀ m : ℕ, m ≤ s → ∃ f : Fin m ↪ Fin s,
      rayDecompState C X b m = ∑ i ∈ Finset.univ \ Finset.univ.image f, c i • H i ∧
      ∀ k : Fin m, rayDecompState C X b k.1 ≠ 0 ∧
        rayDecompMinimizerSet C (rayDecompState C X b k.1) (b k.1) =
          {((H (f k)).toMatrix.trace)⁻¹ • H (f k)} ∧
        rayDecompRay C X b k.1 = ((H (f k)).toMatrix.trace)⁻¹ • H (f k) ∧
        rayDecompWeight C X b k.1 = c (f k) * (H (f k)).toMatrix.trace := by
    intro m; induction m with
    | zero =>
      exact fun _ ↦ ⟨⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩, by simp [X], fun k ↦ Fin.elim0 k⟩
    | succ m ih =>
      intro hm1
      obtain ⟨f, hstate_m, hsteps_m⟩ := ih (Nat.le_of_succ_le hm1)
      let J : Finset (Fin s) := Finset.univ \ Finset.univ.image f
      have hcard_J : J.card = s - m := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin,
          Finset.card_image_of_injective _ f.injective, Finset.card_fin]
      have hJ_ne : J.Nonempty := Finset.card_pos.mp (by omega)
      have : Nonempty {i : Fin s // i ∈ J} := hJ_ne.coe_sort
      obtain ⟨hfaceJ, hliJ⟩ := hsimplicial J hJ_ne
      have hsum_coe : (∑ j : {i : Fin s // i ∈ J}, c j.1 • H j.1) = ∑ i ∈ J, c i • H i :=
        Finset.sum_coe_sort J (fun i ↦ c i • H i)
      have hXm_ne : rayDecompState C X b m ≠ 0 := by
        rw [hstate_m, ← hsum_coe]
        exact sum_smul_ne_zero_of_pos_of_linearIndependent hliJ (fun j ↦ hc j.1)
      obtain ⟨j₀, hmin_set, hmin_eq⟩ : ∃ j : {i : Fin s // i ∈ J},
          rayDecompMinimizerSet C (∑ i ∈ J, c i • H i) (b m) =
            {((H j.1).toMatrix.trace)⁻¹ • H j.1} ∧
          rayDecompMinimizer C (∑ i ∈ J, c i • H i) (b m) =
            ((H j.1).toMatrix.trace)⁻¹ • H j.1 := hω ⟨m, hm1⟩ ⟨J, hJ_ne⟩
      have hpeel := rayDecompStepSize_simplicial_peel hliJ (fun j ↦ hpsd j.1)
        (fun j ↦ (hc j.1).le) j₀ (by rwa [hsum_coe])
      dsimp only at hpeel; rw [hsum_coe] at hpeel
      have hray_m : rayDecompRay C X b m = ((H j₀.1).toMatrix.trace)⁻¹ • H j₀.1 := by
        rw [rayDecompRay_of_ne_zero hXm_ne, hstate_m, hmin_eq]
      have hw_m : rayDecompWeight C X b m = c j₀.1 * (H j₀.1).toMatrix.trace := by
        rw [rayDecompWeight_of_ne_zero hXm_ne, hstate_m, hmin_eq, hpeel.1]
      have hj₀_not : j₀.1 ∉ Finset.univ.image f := (Finset.mem_sdiff.mp j₀.2).2
      let f' := snocEmb f j₀.1 hj₀_not
      refine ⟨f', ?_, fun k ↦ ?_⟩
      · rw [rayDecompState_succ, hstate_m, hw_m, hray_m, ← hpeel.1, hpeel.2,
          sum_subtype_erase_eq_sum_erase J j₀ (fun i ↦ c i • H i), sdiff_image_snocEmb]
      · induction k using Fin.lastCases with
        | last =>
          change rayDecompState C X b m ≠ 0 ∧ _
          rw [show f' (Fin.last m) = j₀.1 from snocEmb_last f j₀.1 hj₀_not]
          exact ⟨hXm_ne, hstate_m ▸ hmin_set, hray_m, hw_m⟩
        | cast i =>
          change rayDecompState C X b i.1 ≠ 0 ∧ _
          rw [show f' i.castSucc = f i from snocEmb_castSucc f j₀.1 hj₀_not i]
          exact hsteps_m i
  obtain ⟨f, hstate_s, hsteps_s⟩ := hind s le_rfl
  let σ : Equiv.Perm (Fin s) :=
    Equiv.ofBijective f (Finite.injective_iff_bijective.mp f.injective)
  have himg_univ : Finset.univ.image f = Finset.univ := by
    ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨σ.symm i, σ.apply_symm_apply i⟩
  have hXs_zero : rayDecompState C X b s = 0 := by
    rw [hstate_s, himg_univ, _root_.sdiff_self, Finset.bot_eq_empty, Finset.sum_empty]
  have hlen_eq : rayDecompLength C X b = s :=
    rayDecompLength_eq_of_eq_zero_of_lt_ne_zero hXs_zero fun k ↦ (hsteps_s k).1
  refine ⟨fun k hk_ne ↦ ?_, hXs_zero, hlen_eq, σ, fun k ↦ hsteps_s k⟩
  have hlt : k < s := by
    by_contra! hsk; exact hk_ne (rayDecompState_eq_zero_of_le hXs_zero hsk)
  exact ⟨_, (hsteps_s ⟨k, hlt⟩).2.1⟩

end SubsetPeeling

/-! ### Theorem 4 (`\label{thm:ray:atomic-decomp}`) and Corollary 1 (`\label{cor:ray:recover}`) -/

section AtomicDecompositionAndRecovery

/-- Pointwise-in-`p` atomic decomposition on `pseudoMomentMatrixCone (n + 1) d` under
`AllSubsetsSimplicial n d s p`. -/
theorem ae_atomicDecomp_of_allSubsetsSimplicial {n d s : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℕ → Ω → Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d)}
    (hB_meas : ∀ k, Measurable (B k))
    (hB_ac : ∀ k, Measure.map (B k) P ≪
      (volume : Measure (Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d))))
    {p : Fin s → ℝ × (Fin n → ℝ)} (hp : AllSubsetsSimplicial n d s p) :
    ∀ᵐ ω ∂P,
      rayDecompLength (pseudoMomentMatrixCone (n + 1) d)
          (plantedMomentMatrix d (fun i ↦ (p i).1) (fun i ↦ (p i).2)) (B · ω) = s ∧
        ∃ σ : Equiv.Perm (Fin s), ∀ k : Fin s,
          rayDecompWeight (pseudoMomentMatrixCone (n + 1) d)
              (plantedMomentMatrix d (fun i ↦ (p i).1) (fun i ↦ (p i).2)) (B · ω) k.1 =
            ((p (σ k)).1) ^ 2 * ‖inhomogMonomialVecLp d (p (σ k)).2‖ ^ 2 ∧
          rayDecompRay (pseudoMomentMatrixCone (n + 1) d)
              (plantedMomentMatrix d (fun i ↦ (p i).1) (fun i ↦ (p i).2)) (B · ω) k.1 =
            (‖inhomogMonomialVecLp d (p (σ k)).2‖ ^ 2)⁻¹ • plantedAtomMatrix d (p (σ k)).2 := by
  obtain ⟨hw, hsub⟩ := allSubsetsSimplicial_iff.mp hp
  have hpsd : ∀ i : Fin s,
      plantedAtomMatrix d (p i).2 ∈ ProperCone.psdCone (HomogeneousIndex (n + 1) d) :=
    fun i ↦ (mem_pseudoMomentMatrixCone_iff.mp
      (plantedAtomMatrix_mem_pseudoMomentMatrixCone d (p i).2)).2
  have hae := ae_rayDecomp_of_subset_simplicial
    (C := pseudoMomentMatrixCone (n + 1) d) hpsd (fun i ↦ sq_pos_of_ne_zero (hw i))
    hsub hB_meas hB_ac
  rw [plantedMomentMatrix_eq_sum_plantedAtomMatrix]
  filter_upwards [hae] with ω ⟨_, _, hlen, σ, hσ⟩
  refine ⟨hlen, σ, fun k ↦ ?_⟩
  obtain ⟨_, _, hray, hweight⟩ := hσ k
  rw [trace_plantedAtomMatrix] at hray hweight
  exact ⟨hweight, hray⟩

/-- Pointwise-in-`p` atomic decomposition on `inhomogPseudoMomentMatrixCone n d` under
`AllSubsetsSimplicialInhomog n d s p`. -/
theorem ae_atomicDecomp_of_allSubsetsSimplicialInhomog {n d s : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℕ → Ω → Matrix.SymmFrobenius (BoundedMultiIndex n d)}
    (hB_meas : ∀ k, Measurable (B k))
    (hB_ac : ∀ k, Measure.map (B k) P ≪
      (volume : Measure (Matrix.SymmFrobenius (BoundedMultiIndex n d))))
    {p : Fin s → ℝ × (Fin n → ℝ)} (hp : AllSubsetsSimplicialInhomog n d s p) :
    ∀ᵐ ω ∂P,
      rayDecompLength (inhomogPseudoMomentMatrixCone n d)
          (∑ i : Fin s, ((p i).1 ^ 2) •
            Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p i).2)) (B · ω) = s ∧
        ∃ σ : Equiv.Perm (Fin s), ∀ k : Fin s,
          rayDecompWeight (inhomogPseudoMomentMatrixCone n d)
              (∑ i : Fin s, ((p i).1 ^ 2) •
                Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p i).2)) (B · ω) k.1 =
            ((p (σ k)).1) ^ 2 * ‖inhomogMonomialVecLp d (p (σ k)).2‖ ^ 2 ∧
          rayDecompRay (inhomogPseudoMomentMatrixCone n d)
              (∑ i : Fin s, ((p i).1 ^ 2) •
                Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p i).2)) (B · ω) k.1 =
            (‖inhomogMonomialVecLp d (p (σ k)).2‖ ^ 2)⁻¹ •
              Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p (σ k)).2) := by
  obtain ⟨hw, hsub⟩ := allSubsetsSimplicialInhomog_iff.mp hp
  have hpsd : ∀ i : Fin s, Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p i).2) ∈
      ProperCone.psdCone (BoundedMultiIndex n d) :=
    fun i ↦ ProperCone.outerSelf_mem_psdCone (inhomogMonomialVecLp d (p i).2)
  have hae := ae_rayDecomp_of_subset_simplicial
    (C := inhomogPseudoMomentMatrixCone n d) hpsd (fun i ↦ sq_pos_of_ne_zero (hw i))
    hsub hB_meas hB_ac
  filter_upwards [hae] with ω ⟨_, _, hlen, σ, hσ⟩
  refine ⟨hlen, σ, fun k ↦ ?_⟩
  obtain ⟨_, _, hray, hweight⟩ := hσ k
  rw [trace_outerSelf_eq_norm_sq] at hray hweight
  exact ⟨hweight, hray⟩

-- Theorem 4 (`\label{thm:ray:atomic-decomp}`), homogenized cone version
-- Source: \label{thm:ray:atomic-decomp}
/-- **Atomic decomposition on the homogenized pseudo-moment cone**: for `1 ≤ d`,
`1 ≤ s`, and `(s: ℝ) ≤ simplicialAtomBound n d`, and for any measurable space `(Ω, P)` and probe
sequence `B` with `Measure.map (B k) P ≪ volume`, generically on `p: Fin s → ℝ × (Fin n → ℝ)`,
the extreme-ray decomposition iteration on `pseudoMomentMatrixCone (n + 1) d` almost surely
terminates in `r = s` steps and
outputs `t_k = w_{σ(k)}^2 ‖m_d(z_{σ(k)})‖^2` and
`M_k = ‖m_d(z_{σ(k)})‖^{-2} v_d([1; z_{σ(k)}]) v_d([1; z_{σ(k)}])ᵀ`. -/
theorem ae_atomicDecomp_pseudoMomentCone {n d s : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (hd : 1 ≤ d) (hs : 1 ≤ s) (hbound : (s : ℝ) ≤ simplicialAtomBound n d) (P : Measure Ω)
    (B : ℕ → Ω → Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d))
    (hB_meas : ∀ k, Measurable (B k))
    (hB_ac : ∀ k, Measure.map (B k) P ≪
      (volume : Measure (Matrix.SymmFrobenius (HomogeneousIndex (n + 1) d)))) :
    HoldsGenericallyOn Set.univ fun p : Fin s → ℝ × (Fin n → ℝ) ↦
      ∀ᵐ ω ∂P,
        rayDecompLength (pseudoMomentMatrixCone (n + 1) d)
            (plantedMomentMatrix d (fun i ↦ (p i).1) (fun i ↦ (p i).2)) (B · ω) = s ∧
          ∃ σ : Equiv.Perm (Fin s), ∀ k : Fin s,
            rayDecompWeight (pseudoMomentMatrixCone (n + 1) d)
                (plantedMomentMatrix d (fun i ↦ (p i).1) (fun i ↦ (p i).2)) (B · ω) k.1 =
              ((p (σ k)).1) ^ 2 * ‖inhomogMonomialVecLp d (p (σ k)).2‖ ^ 2 ∧
            rayDecompRay (pseudoMomentMatrixCone (n + 1) d)
                (plantedMomentMatrix d (fun i ↦ (p i).1) (fun i ↦ (p i).2)) (B · ω) k.1 =
              (‖inhomogMonomialVecLp d (p (σ k)).2‖ ^ 2)⁻¹ • plantedAtomMatrix d (p (σ k)).2 :=
  (holdsGenericallyOn_allSubsetsSimplicial hd hs hbound).mono
    fun _ _ ↦ ae_atomicDecomp_of_allSubsetsSimplicial hB_meas hB_ac

-- Theorem 4 (`\label{thm:ray:atomic-decomp}`), inhomogeneous moment matrix version
-- Source: \label{thm:ray:atomic-decomp}, \eqref{eq:ray:atomic-tk-Mk}
/-- **Atomic decomposition on the inhomogeneous pseudo-moment cone**: for `1 ≤ d`, `1 ≤ s`, and
`(s: ℝ) ≤ simplicialAtomBound n d`, and
for any measurable space `(Ω, P)` and probe sequence `B` with `Measure.map (B k) P ≪ volume`,
generically on `p: Fin s → ℝ × (Fin n → ℝ)`, the extreme-ray decomposition iteration applied to
$X = \sum_{i=1}^s w_i^2 m_d(z_i) m_d(z_i)^\top$ in `inhomogPseudoMomentMatrixCone n d` almost
surely returns `r = s` with `t_k = w_{σ(k)}^2 ‖m_d(z_{σ(k)})‖^2` and
`M_k = ‖m_d(z_{σ(k)})‖^{-2} m_d(z_{σ(k)}) m_d(z_{σ(k)})ᵀ`. -/
theorem ae_atomicDecomp_inhomogPseudoMomentCone {n d s : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (hd : 1 ≤ d) (hs : 1 ≤ s) (hbound : (s : ℝ) ≤ simplicialAtomBound n d) (P : Measure Ω)
    (B : ℕ → Ω → Matrix.SymmFrobenius (BoundedMultiIndex n d)) (hB_meas : ∀ k, Measurable (B k))
    (hB_ac : ∀ k, Measure.map (B k) P ≪
      (volume : Measure (Matrix.SymmFrobenius (BoundedMultiIndex n d)))) :
    HoldsGenericallyOn Set.univ fun p : Fin s → ℝ × (Fin n → ℝ) ↦
      ∀ᵐ ω ∂P,
        rayDecompLength (inhomogPseudoMomentMatrixCone n d)
            (∑ i : Fin s, ((p i).1 ^ 2) •
              Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p i).2)) (B · ω) = s ∧
          ∃ σ : Equiv.Perm (Fin s), ∀ k : Fin s,
            rayDecompWeight (inhomogPseudoMomentMatrixCone n d)
                (∑ i : Fin s, ((p i).1 ^ 2) •
                  Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p i).2)) (B · ω) k.1 =
              ((p (σ k)).1) ^ 2 * ‖inhomogMonomialVecLp d (p (σ k)).2‖ ^ 2 ∧
            rayDecompRay (inhomogPseudoMomentMatrixCone n d)
                (∑ i : Fin s, ((p i).1 ^ 2) •
                  Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p i).2)) (B · ω) k.1 =
              (‖inhomogMonomialVecLp d (p (σ k)).2‖ ^ 2)⁻¹ •
                Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p (σ k)).2) :=
  (holdsGenericallyOn_allSubsetsSimplicial_inhomog hd hs hbound).mono
    fun _ _ ↦ ae_atomicDecomp_of_allSubsetsSimplicialInhomog hB_meas hB_ac

-- Source: \label{thm:ray:atomic-decomp}
/-- Fixed $d \ge 2$ atomic decomposition: `2 ≤ d`,
`1 ≤ s`, and `(s: ℝ) ≤ simplicialAtomBound n d` yield `1 ≤ n`, the asymptotic scaling
`simplicialAtomBound · d =Θ[atTop] (· ^ d)`, nonvanishing of $X$, and generic `s`-step exact
atomic decomposition. -/
theorem ae_atomicDecomp_inhomogPseudoMomentCone_of_two_le {n d s : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] (hd : 2 ≤ d) (hs : 1 ≤ s) (hbound : (s : ℝ) ≤ simplicialAtomBound n d)
    (P : Measure Ω) (B : ℕ → Ω → Matrix.SymmFrobenius (BoundedMultiIndex n d))
    (hB_meas : ∀ k, Measurable (B k))
    (hB_ac : ∀ k, Measure.map (B k) P ≪
      (volume : Measure (Matrix.SymmFrobenius (BoundedMultiIndex n d)))) :
    1 ≤ n ∧ ((fun m : ℕ ↦ simplicialAtomBound m d) =Θ[Filter.atTop] fun m : ℕ ↦ (m : ℝ) ^ d) ∧
      HoldsGenericallyOn Set.univ fun p : Fin s → ℝ × (Fin n → ℝ) ↦
        (∑ i : Fin s, ((p i).1 ^ 2) •
          Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p i).2)) ≠ 0 ∧
        ∀ᵐ ω ∂P,
          rayDecompLength (inhomogPseudoMomentMatrixCone n d)
              (∑ i : Fin s, ((p i).1 ^ 2) •
                Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p i).2)) (B · ω) = s ∧
            ∃ σ : Equiv.Perm (Fin s), ∀ k : Fin s,
              rayDecompWeight (inhomogPseudoMomentMatrixCone n d)
                  (∑ i : Fin s, ((p i).1 ^ 2) •
                    Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p i).2)) (B · ω) k.1 =
                ((p (σ k)).1) ^ 2 * ‖inhomogMonomialVecLp d (p (σ k)).2‖ ^ 2 ∧
              rayDecompRay (inhomogPseudoMomentMatrixCone n d)
                  (∑ i : Fin s, ((p i).1 ^ 2) •
                    Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p i).2)) (B · ω) k.1 =
                (‖inhomogMonomialVecLp d (p (σ k)).2‖ ^ 2)⁻¹ •
                  Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p (σ k)).2) := by
  refine ⟨(one_le_and_two_le_of_le_simplicialAtomBound hs hbound).1,
    isTheta_simplicialAtomBound hd, ?_⟩
  refine (holdsGenericallyOn_allSubsetsSimplicial_inhomog (Nat.one_le_of_lt hd) hs hbound).mono
    fun p _ hp ↦ ?_
  have : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  obtain ⟨hw, hsub⟩ := allSubsetsSimplicialInhomog_iff.mp hp
  let g : Fin s → Matrix.SymmFrobenius (BoundedMultiIndex n d) :=
    fun i ↦ Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p i).2)
  have hli_univ : LinearIndependent ℝ g :=
    (linearIndependent_equiv (finsetUnivEquiv (Fin s)) (f := g)).mp
      (hsub Finset.univ Finset.univ_nonempty).2
  exact ⟨sum_smul_ne_zero_of_pos_of_linearIndependent hli_univ fun i ↦ sq_pos_of_ne_zero (hw i),
    ae_atomicDecomp_of_allSubsetsSimplicialInhomog hB_meas hB_ac hp⟩

-- Source: \label{cor:ray:recover}
/-- Pointwise-in-`p` end-to-end spectral recovery of weights and atoms from
`AllSubsetsSimplicialInhomog n d s p`. -/
theorem ae_recover_weights_and_atoms_of_allSubsetsSimplicialInhomog {n d s : ℕ} (hd : 1 ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℕ → Ω → Matrix.SymmFrobenius (BoundedMultiIndex n d)} (hB_meas : ∀ k, Measurable (B k))
    (hB_ac : ∀ k, Measure.map (B k) P ≪
      (volume : Measure (Matrix.SymmFrobenius (BoundedMultiIndex n d))))
    {p : Fin s → ℝ × (Fin n → ℝ)} (hp : AllSubsetsSimplicialInhomog n d s p) :
    ∀ᵐ ω ∂P,
      rayDecompLength (inhomogPseudoMomentMatrixCone n d)
          (∑ i : Fin s, ((p i).1 ^ 2) •
            Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p i).2)) (B · ω) = s ∧
        ∃ σ : Equiv.Perm (Fin s), ∀ k : Fin s,
          rayDecompWeight (inhomogPseudoMomentMatrixCone n d)
              (∑ i : Fin s, ((p i).1 ^ 2) •
                Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p i).2)) (B · ω) k.1 =
            ((p (σ k)).1) ^ 2 * ‖inhomogMonomialVecLp d (p (σ k)).2‖ ^ 2 ∧
          rayDecompRay (inhomogPseudoMomentMatrixCone n d)
              (∑ i : Fin s, ((p i).1 ^ 2) •
                Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p i).2)) (B · ω) k.1 =
            (‖inhomogMonomialVecLp d (p (σ k)).2‖ ^ 2)⁻¹ •
              Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p (σ k)).2) ∧
          recoverWeightSq
              (rayDecompWeight (inhomogPseudoMomentMatrixCone n d)
                (∑ i : Fin s, ((p i).1 ^ 2) •
                  Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p i).2)) (B · ω) k.1)
              (rayDecompRay (inhomogPseudoMomentMatrixCone n d)
                (∑ i : Fin s, ((p i).1 ^ 2) •
                  Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p i).2)) (B · ω) k.1) =
            ((p (σ k)).1) ^ 2 ∧
          recoverAtom hd
              (rayDecompRay (inhomogPseudoMomentMatrixCone n d)
                (∑ i : Fin s, ((p i).1 ^ 2) •
                  Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p i).2)) (B · ω) k.1) =
            (p (σ k)).2 := by
  filter_upwards [ae_atomicDecomp_of_allSubsetsSimplicialInhomog hB_meas hB_ac hp]
    with ω ⟨hlen, σ, hσ⟩
  exact ⟨hlen, σ, fun k ↦ ⟨(hσ k).1, (hσ k).2,
    recoverWeightSq_eq hd (w := fun i ↦ (p i).1) (z := fun i ↦ (p i).2)
      (t := fun j : Fin s ↦ rayDecompWeight _ _ _ j.1)
      (M := fun j : Fin s ↦ rayDecompRay _ _ _ j.1) hσ k,
    recoverAtom_eq hd (w := fun i ↦ (p i).1) (z := fun i ↦ (p i).2)
      (t := fun j : Fin s ↦ rayDecompWeight _ _ _ j.1)
      (M := fun j : Fin s ↦ rayDecompRay _ _ _ j.1) hσ k⟩⟩

-- Corollary 1 (`\label{cor:ray:recover}`) end-to-end generic recovery
-- Source: \label{cor:ray:recover}
/-- **end-to-end generic recovery of weights and atoms**:
for `1 ≤ d`, `1 ≤ s`, and `(s: ℝ) ≤ simplicialAtomBound n d`, and for any measurable space
`(Ω, P)` and probe sequence `B` with `Measure.map (B k) P ≪ volume`, generically on
`p: Fin s → ℝ × (Fin n → ℝ)`, `P`-almost surely the extreme-ray decomposition iteration terminates
in `s` steps and
`recoverWeightSq` and `recoverAtom` recover `((p (σ k)).1) ^ 2` and `(p (σ k)).2` up to a
permutation `σ: Equiv.Perm (Fin s)`. -/
theorem ae_recover_weights_and_atoms {n d s : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (hd : 1 ≤ d) (hs : 1 ≤ s) (hbound : (s : ℝ) ≤ simplicialAtomBound n d) (P : Measure Ω)
    (B : ℕ → Ω → Matrix.SymmFrobenius (BoundedMultiIndex n d)) (hB_meas : ∀ k, Measurable (B k))
    (hB_ac : ∀ k, Measure.map (B k) P ≪
      (volume : Measure (Matrix.SymmFrobenius (BoundedMultiIndex n d)))) :
    HoldsGenericallyOn Set.univ fun p : Fin s → ℝ × (Fin n → ℝ) ↦
      ∀ᵐ ω ∂P,
        rayDecompLength (inhomogPseudoMomentMatrixCone n d)
            (∑ i : Fin s, ((p i).1 ^ 2) •
              Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p i).2)) (B · ω) = s ∧
          ∃ σ : Equiv.Perm (Fin s), ∀ k : Fin s,
            recoverWeightSq
                (rayDecompWeight (inhomogPseudoMomentMatrixCone n d)
                  (∑ i : Fin s, ((p i).1 ^ 2) •
                    Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p i).2)) (B · ω) k.1)
                (rayDecompRay (inhomogPseudoMomentMatrixCone n d)
                  (∑ i : Fin s, ((p i).1 ^ 2) •
                    Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p i).2)) (B · ω) k.1) =
              ((p (σ k)).1) ^ 2 ∧
            recoverAtom hd
                (rayDecompRay (inhomogPseudoMomentMatrixCone n d)
                  (∑ i : Fin s, ((p i).1 ^ 2) •
                    Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p i).2)) (B · ω) k.1) =
              (p (σ k)).2 := by
  refine (holdsGenericallyOn_allSubsetsSimplicial_inhomog hd hs hbound).mono fun p _ hp ↦ ?_
  filter_upwards [ae_recover_weights_and_atoms_of_allSubsetsSimplicialInhomog hd hB_meas hB_ac hp]
    with ω ⟨hlen, σ, hσ⟩
  exact ⟨hlen, σ, fun k ↦ ⟨(hσ k).2.2.1, (hσ k).2.2.2⟩⟩

-- Source: \label{cor:ray:recover}
/-- **universal unit-eigenvector formulation**: under the
hypotheses of `ae_recover_weights_and_atoms`, generically on `p: Fin s → ℝ × (Fin n → ℝ)`,
`P`-almost surely each output matrix `M_k` (`k: Fin s`) has rank `1`, unique nonzero eigenvalue
`1`, and every unit eigenvector `h` of `M_k` with eigenvalue `1` has nonzero degree-zero entry
`h_0` and recovers `h_0⁻¹ • h = m_d(z_{σ(k)})`, every atom coordinate `z_{σ(k), j}`, and
`t_k * h_0 ^ 2 = w_{σ(k)} ^ 2`. -/
theorem ae_recover_weights_and_atoms_eigenvectors {n d s : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (hd : 1 ≤ d) (hs : 1 ≤ s) (hbound : (s : ℝ) ≤ simplicialAtomBound n d) (P : Measure Ω)
    (B : ℕ → Ω → Matrix.SymmFrobenius (BoundedMultiIndex n d)) (hB_meas : ∀ k, Measurable (B k))
    (hB_ac : ∀ k, Measure.map (B k) P ≪
      (volume : Measure (Matrix.SymmFrobenius (BoundedMultiIndex n d)))) :
    HoldsGenericallyOn Set.univ fun p : Fin s → ℝ × (Fin n → ℝ) ↦
      ∀ᵐ ω ∂P,
        rayDecompLength (inhomogPseudoMomentMatrixCone n d)
            (∑ i : Fin s, ((p i).1 ^ 2) •
              Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p i).2)) (B · ω) = s ∧
          ∃ σ : Equiv.Perm (Fin s), ∀ k : Fin s,
            (rayDecompRay (inhomogPseudoMomentMatrixCone n d)
                (∑ i : Fin s, ((p i).1 ^ 2) •
                  Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p i).2))
                (B · ω) k.1).toMatrix.rank = 1 ∧
            (∀ μ : ℝ, μ ≠ 0 →
              ((∃ v : BoundedMultiIndex n d → ℝ, v ≠ 0 ∧
                (rayDecompRay (inhomogPseudoMomentMatrixCone n d)
                  (∑ i : Fin s, ((p i).1 ^ 2) •
                    Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p i).2))
                  (B · ω) k.1).toMatrix.mulVec v = μ • v) ↔ μ = 1)) ∧
            ∀ h : EuclideanSpace ℝ (BoundedMultiIndex n d),
              ‖h‖ = 1 →
              (rayDecompRay (inhomogPseudoMomentMatrixCone n d)
                (∑ i : Fin s, ((p i).1 ^ 2) •
                  Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p i).2))
                (B · ω) k.1).toMatrix.mulVec h.ofLp = h.ofLp →
                h.ofLp (zeroBoundedMultiIndex n d) ≠ 0 ∧
                (h.ofLp (zeroBoundedMultiIndex n d))⁻¹ • h.ofLp = inhomogMonomialVec d (p (σ k)).2 ∧
                (∀ j : Fin n,
                  (h.ofLp (zeroBoundedMultiIndex n d))⁻¹ * h.ofLp (unitBoundedMultiIndex hd j) =
                    (p (σ k)).2 j) ∧
                rayDecompWeight (inhomogPseudoMomentMatrixCone n d)
                  (∑ i : Fin s, ((p i).1 ^ 2) •
                    Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp d (p i).2)) (B · ω) k.1 *
                  (h.ofLp (zeroBoundedMultiIndex n d)) ^ 2 = ((p (σ k)).1) ^ 2 := by
  refine (ae_atomicDecomp_inhomogPseudoMomentCone hd hs hbound P B hB_meas hB_ac).mono
    fun p _ hae ↦ ?_
  filter_upwards [hae] with ω ⟨hlen, σ, hσ⟩
  refine ⟨hlen, σ, fun k ↦ ?_⟩
  have hrec := recover_weights_and_atoms_from_rayDecomp hd (w := fun i ↦ (p i).1)
    (z := fun i ↦ (p i).2) (t := fun j : Fin s ↦ rayDecompWeight _ _ _ j.1)
    (M := fun j : Fin s ↦ rayDecompRay _ _ _ j.1) hσ k
  exact ⟨hrec.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2⟩

end AtomicDecompositionAndRecovery

/-! ### Explicit i.i.d. uniform-ball probe measure and `(n, d, s) = (3, 2, 2)` non-vacuity -/

section ExplicitProbeMeasureAndNonVacuity

/-- Uniform probability measure on the closed unit Frobenius ball in `Matrix.SymmFrobenius ι`,
obtained by normalizing `volume.restrict (Metric.closedBall 0 1)`. -/
@[expose] noncomputable def uniformBallMarginal (ι : Type*) [Fintype ι] :
    Measure (Matrix.SymmFrobenius ι) :=
  (volume (Metric.closedBall (0 : Matrix.SymmFrobenius ι) 1))⁻¹ •
    volume.restrict (Metric.closedBall (0 : Matrix.SymmFrobenius ι) 1)

/-- Definitional formula for `uniformBallMarginal`. -/
theorem uniformBallMarginal_def (ι : Type*) [Fintype ι] :
    uniformBallMarginal ι =
      (volume (Metric.closedBall (0 : Matrix.SymmFrobenius ι) 1))⁻¹ •
        volume.restrict (Metric.closedBall (0 : Matrix.SymmFrobenius ι) 1) := rfl

/-- `uniformBallMarginal ι` is a probability measure for every finite index type `ι`. -/
instance instIsProbabilityMeasureUniformBallMarginal (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (uniformBallMarginal ι) where
  measure_univ := by
    let B₁ := Metric.closedBall (0 : Matrix.SymmFrobenius ι) 1
    have hpos : 0 < volume B₁ := Metric.measure_closedBall_pos volume 0 zero_lt_one
    have htop : volume B₁ < ⊤ :=
      (isCompact_closedBall (0 : Matrix.SymmFrobenius ι) 1).measure_lt_top
    rw [uniformBallMarginal_def, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hpos.ne' htop.ne

/-- `uniformBallMarginal ι` is absolutely continuous with respect to `volume`. -/
theorem absolutelyContinuous_uniformBallMarginal (ι : Type*) [Fintype ι] :
    uniformBallMarginal ι ≪ (volume : Measure (Matrix.SymmFrobenius ι)) := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  rw [uniformBallMarginal_def, smul_apply, smul_eq_mul,
    le_bot_iff.mp ((Measure.restrict_apply_le _ s).trans_eq hs), bot_eq_zero, mul_zero]

/-- Explicit countable product probability measure on `ℕ → Matrix.SymmFrobenius ι` making the
coordinate projections `ω ↦ ω k` independent and identically distributed according to
`uniformBallMarginal ι`. -/
noncomputable def uniformBallProbeMeasure (ι : Type*) [Fintype ι] :
    Measure (ℕ → Matrix.SymmFrobenius ι) :=
  Measure.infinitePi fun _ : ℕ ↦ uniformBallMarginal ι

/-- `uniformBallProbeMeasure ι` is a probability measure. -/
instance instIsProbabilityMeasureUniformBallProbeMeasure (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (uniformBallProbeMeasure ι) := by
  dsimp only [uniformBallProbeMeasure]; infer_instance

/-- Every coordinate projection `ω ↦ ω k` on `ℕ → Matrix.SymmFrobenius ι` is measurable. -/
theorem measurable_coord_uniformBallProbeMeasure (ι : Type*) [Fintype ι] (k : ℕ) :
    Measurable (fun ω : ℕ → Matrix.SymmFrobenius ι ↦ ω k) :=
  measurable_pi_apply k

/-- Under `uniformBallProbeMeasure ι`, the coordinate projections `B k ω = ω k` form a mutually
independent sequence of random symmetric matrices. -/
theorem iIndepFun_coord_uniformBallProbeMeasure (ι : Type*) [Fintype ι] :
    ProbabilityTheory.iIndepFun (fun (k : ℕ) (ω : ℕ → Matrix.SymmFrobenius ι) ↦ ω k)
      (uniformBallProbeMeasure ι) :=
  ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ uniformBallMarginal ι)
    (X := fun _ x ↦ x) fun _ ↦ measurable_id

/-- Each coordinate projection `ω ↦ ω k` under `uniformBallProbeMeasure ι` has marginal law
`uniformBallMarginal ι`. -/
theorem map_coord_uniformBallProbeMeasure (ι : Type*) [Fintype ι] (k : ℕ) :
    Measure.map (fun ω : ℕ → Matrix.SymmFrobenius ι ↦ ω k) (uniformBallProbeMeasure ι) =
      uniformBallMarginal ι :=
  Measure.infinitePi_map_eval (fun _ : ℕ ↦ uniformBallMarginal ι) k

/-- Under `uniformBallProbeMeasure ι`, every coordinate projection `ω ↦ ω k` has law absolutely
continuous with respect to Lebesgue/Haar measure `volume` on `Matrix.SymmFrobenius ι`. -/
theorem absolutelyContinuous_map_coord_uniformBallProbeMeasure (ι : Type*) [Fintype ι] (k : ℕ) :
    Measure.map (fun ω : ℕ → Matrix.SymmFrobenius ι ↦ ω k) (uniformBallProbeMeasure ι) ≪
      (volume : Measure (Matrix.SymmFrobenius ι)) := by
  rw [map_coord_uniformBallProbeMeasure]; exact absolutelyContinuous_uniformBallMarginal ι

/-- At `(n, d) = (3, 2)` ($\Sigma_{4,4}^*$), the theoretical simplicial atom bound equals `2`
exact-arithmetically (`\frac{1}{2}(10 + 1) - \frac{35}{10} = 2`). -/
theorem simplicialAtomBound_three_two : ((2 : ℕ) : ℝ) = simplicialAtomBound 3 2 := by
  rw [simplicialAtomBound_def]
  have h1 : Nat.choose (3 + 2) 2 = 10 := by decide
  have h2 : Nat.choose (3 + 2 * 2) (2 * 2) = 35 := by decide
  rw [h1, h2]; norm_num

-- Source: \label{tab:exp:sbound}
/-- **Joint intended-domain non-vacuity at `(n, d, s) = (3, 2, 2)`**: there exist nonzero weights
`w: Fin 2 → ℝ`, distinct
atom centers `z: Fin 2 → Fin 3 → ℝ`, and the explicit i.i.d. uniform-ball probability space
`(Ω, P, B)` jointly satisfying the sharp bound `2 = simplicialAtomBound 3 2`, simplicial
minimal-face identification, linear independence of the moment atoms, nonvanishing of the moment
matrix, mutual independence and absolute continuity of `B`, and probability-one `2`-step exact
recovery of both `(w (σ k)) ^ 2` and `z (σ k)`. -/
theorem nonvacuity_atomicDecomp_n3_d2_s2 :
    ((2 : ℕ) : ℝ) = simplicialAtomBound 3 2 ∧
      ∃ (w : Fin 2 → ℝ) (z : Fin 2 → Fin 3 → ℝ),
        (∀ i : Fin 2, w i ≠ 0) ∧ z 0 ≠ z 1 ∧
        (∑ i : Fin 2, (w i ^ 2) •
          Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp 2 (z i))) ≠ 0 ∧
        ((inhomogPseudoMomentMatrixCone 3 2).minFace
            (∑ i : Fin 2, (w i ^ 2) •
              Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp 2 (z i))) :
          PointedCone ℝ (Matrix.SymmFrobenius (BoundedMultiIndex 3 2))) =
          PointedCone.hull ℝ (Set.range fun i : Fin 2 ↦
            Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp 2 (z i))) ∧
        LinearIndependent ℝ (fun i : Fin 2 ↦
          Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp 2 (z i))) ∧
        IsProbabilityMeasure (uniformBallProbeMeasure (BoundedMultiIndex 3 2)) ∧
        ProbabilityTheory.iIndepFun
          (fun (k : ℕ) (ω : ℕ → Matrix.SymmFrobenius (BoundedMultiIndex 3 2)) ↦ ω k)
          (uniformBallProbeMeasure (BoundedMultiIndex 3 2)) ∧
        (∀ k : ℕ, Measure.map
          (fun ω : ℕ → Matrix.SymmFrobenius (BoundedMultiIndex 3 2) ↦ ω k)
          (uniformBallProbeMeasure (BoundedMultiIndex 3 2)) ≪
          (volume : Measure (Matrix.SymmFrobenius (BoundedMultiIndex 3 2)))) ∧
        ∀ᵐ ω ∂uniformBallProbeMeasure (BoundedMultiIndex 3 2),
          rayDecompLength (inhomogPseudoMomentMatrixCone 3 2)
              (∑ i : Fin 2, (w i ^ 2) •
                Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp 2 (z i))) ω = 2 ∧
            ∃ σ : Equiv.Perm (Fin 2), ∀ k : Fin 2,
              rayDecompWeight (inhomogPseudoMomentMatrixCone 3 2)
                  (∑ i : Fin 2, (w i ^ 2) •
                    Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp 2 (z i))) ω k.1 =
                (w (σ k)) ^ 2 * ‖inhomogMonomialVecLp 2 (z (σ k))‖ ^ 2 ∧
              rayDecompRay (inhomogPseudoMomentMatrixCone 3 2)
                  (∑ i : Fin 2, (w i ^ 2) •
                    Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp 2 (z i))) ω k.1 =
                (‖inhomogMonomialVecLp 2 (z (σ k))‖ ^ 2)⁻¹ •
                  Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp 2 (z (σ k))) ∧
              recoverWeightSq
                  (rayDecompWeight (inhomogPseudoMomentMatrixCone 3 2)
                    (∑ i : Fin 2, (w i ^ 2) •
                      Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp 2 (z i))) ω k.1)
                  (rayDecompRay (inhomogPseudoMomentMatrixCone 3 2)
                    (∑ i : Fin 2, (w i ^ 2) •
                      Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp 2 (z i))) ω k.1) =
                (w (σ k)) ^ 2 ∧
              recoverAtom (by decide : 1 ≤ 2)
                  (rayDecompRay (inhomogPseudoMomentMatrixCone 3 2)
                    (∑ i : Fin 2, (w i ^ 2) •
                      Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp 2 (z i))) ω k.1) =
                z (σ k) := by
  have hbound_eq : ((2 : ℕ) : ℝ) = simplicialAtomBound 3 2 := simplicialAtomBound_three_two
  refine ⟨hbound_eq, ?_⟩
  obtain ⟨p, -, hp⟩ :=
    (holdsGenericallyOn_allSubsetsSimplicial_inhomog (n := 3) (d := 2) (s := 2)
      (by decide) (by decide) hbound_eq.le).exists_mem Set.univ_nonempty
  obtain ⟨hw, hsub⟩ := allSubsetsSimplicialInhomog_iff.mp hp
  obtain ⟨hface_u, hli_u⟩ := hsub Finset.univ Finset.univ_nonempty
  let w : Fin 2 → ℝ := fun i ↦ (p i).1
  let z : Fin 2 → Fin 3 → ℝ := fun i ↦ (p i).2
  let g : Fin 2 → Matrix.SymmFrobenius (BoundedMultiIndex 3 2) :=
    fun i ↦ Matrix.SymmFrobenius.outerSelf (inhomogMonomialVecLp 2 (z i))
  let eU := finsetUnivEquiv (Fin 2)
  have hli : LinearIndependent ℝ g := (linearIndependent_equiv eU (f := g)).mp hli_u
  have hz_ne : z 0 ≠ z 1 := fun hz01 ↦
    (by decide : (0 : Fin 2) ≠ 1) (hli.injective (by dsimp only [g]; rw [hz01]))
  have hX_ne : (∑ i : Fin 2, (w i ^ 2) • g i) ≠ 0 :=
    sum_smul_ne_zero_of_pos_of_linearIndependent hli fun i ↦ sq_pos_of_ne_zero (hw i)
  change ((inhomogPseudoMomentMatrixCone 3 2).minFace (∑ i ∈ Finset.univ, (w i ^ 2) • g i) :
      PointedCone ℝ _) = PointedCone.hull ℝ (Set.range (g ∘ eU)) at hface_u
  rw [range_comp_equiv eU g] at hface_u
  exact ⟨w, z, hw, hz_ne, hX_ne, hface_u, hli, inferInstance,
    iIndepFun_coord_uniformBallProbeMeasure (BoundedMultiIndex 3 2),
    absolutelyContinuous_map_coord_uniformBallProbeMeasure (BoundedMultiIndex 3 2),
    ae_recover_weights_and_atoms_of_allSubsetsSimplicialInhomog (by decide : 1 ≤ 2)
      (measurable_coord_uniformBallProbeMeasure (BoundedMultiIndex 3 2))
      (absolutelyContinuous_map_coord_uniformBallProbeMeasure (BoundedMultiIndex 3 2)) hp⟩

end ExplicitProbeMeasureAndNonVacuity

end Papers.arxiv_2605_06854
