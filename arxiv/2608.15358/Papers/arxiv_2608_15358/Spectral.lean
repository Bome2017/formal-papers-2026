module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinayak Gupta, "Stability of Shifted
   Complexes via the Second-Moment Defect of the Up-Laplacian", arXiv:2608.15358,
   https://arxiv.org/abs/2608.15358v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.UpLaplacian
public import Mathlib.Data.PNat.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Minimal
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2608_15358.Compression
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simplicial Up-Laplacian Second-Moment Defect Identity and Spectral Stability

Facet families and complex-level shiftedness for finite abstract simplicial complexes on `Fin n`,
conjugate vertex-degree sequences `conjDegree`, the second-moment identity for conjugate degree
partitions under nonincreasing vertex degrees, the ridge-adjacency bridge to `adjCount`, the
second-moment defect identity equating the spectral gap of `L_{k-1}^{\mathrm{up}}(K)` to
`2 * shdef (facets K)`, the spectral stability theorem (`spectral_stability`), zero-defect
shiftedness and permutation-isomorphism characterizations, and concrete four-vertex witnesses.

## Main declarations

- `facets`, `facets_def`, `mem_facets_iff`, `facets_eq_filter_card`, `isUniform_facets`,
  `card_facets_eq_card_realizationCell`: facet family of a pure simplicial complex and
  cardinality identification with top-dimensional realization cells.
- `IsShiftedComplex`, `isShiftedComplex_def`, `isShiftedComplex_iff`,
  `isShiftedComplex_iff_isShifted_facets`, `antitone_vertexDegree_of_isShifted`: shifted
  simplicial complexes, equivalence with shiftedness of facets for pure complexes, and
  antitonicity of vertex degrees.
- `conjDegree`, `conjDegree_def`, `conjDegree_eq_card_filter`, `conjDegree_eq_zero_of_lt`,
  `sum_conjDegree_sq_eq`, `tsum_conjDegree_sq_eq`: conjugate vertex-degree sequence and its
  second-moment identity.
- `card_ridgeAdjacentCellPairs_eq_adjCount`, `secondMomentDefect_eq_two_mul_shdef`,
  `tsum_secondMomentDefect_eq_two_mul_shdef`, `secondMomentDefect_nonneg`,
  `tsum_secondMomentDefect_nonneg`: ridge-adjacency correspondence and the second-moment defect
  identity.
- `spectral_stability`, `tsum_spectral_stability`, `distShifted_facets_le_secondMomentDefect`,
  `tsum_distShifted_facets_le_secondMomentDefect`: spectral stability theorem bounding exchange
  distance to a shifted `(k + 1)`-uniform family by one half of the second-moment gap.
- `isShifted_facets_of_secondMomentDefect_eq_zero`,
  `isShiftedComplex_of_secondMomentDefect_eq_zero`,
  `tsum_isShiftedComplex_of_secondMomentDefect_eq_zero`,
  `secondMomentDefect_eq_zero_iff_isShiftedComplex`,
  `tsum_secondMomentDefect_eq_zero_iff_isShiftedComplex`, `permuteVertices`,
  `secondMomentDefect_nonneg_unlabeled`, `tsum_secondMomentDefect_nonneg_unlabeled`,
  `secondMomentDefect_eq_zero_iff_exists_perm_isShiftedComplex`,
  `tsum_secondMomentDefect_eq_zero_iff_exists_perm_isShiftedComplex`: zero-defect recovery of
  shiftedness and full isomorphism characterization without degree pre-ordering.
- `pathFourOrderedComplex`, `ambientComplexWitness`, `ambientComplexTarget`,
  `not_exists_pure_facets_eq_ambientComplexTarget`: concrete four-vertex witnesses for positive
  defect and active-vertex shrinking.

## Source correspondence

From `stability_1_.tex` (`arXiv:2608.15358v1`):

- Section 1 & Section 6:
  - Complex shiftedness and facet family: `facets`, `isUniform_facets`,
    `IsShiftedComplex`, `isShiftedComplex_iff_isShifted_facets`,
    `antitone_vertexDegree_of_isShifted`.
  - Conjugate vertex-degree sequence and second moment: `conjDegree`, `sum_conjDegree_sq_eq`,
    `tsum_conjDegree_sq_eq`.
  - `\label{thm:import}` and `\eqref{eq:defect}`: `card_ridgeAdjacentCellPairs_eq_adjCount`,
    `secondMomentDefect_eq_two_mul_shdef`, `tsum_secondMomentDefect_eq_two_mul_shdef`,
    `secondMomentDefect_nonneg`, `tsum_secondMomentDefect_nonneg`.
  - `\label{thm:spectral}` and `\label{thm:introB}`: `spectral_stability`,
    `tsum_spectral_stability`, `distShifted_facets_le_secondMomentDefect`,
    `tsum_distShifted_facets_le_secondMomentDefect`.
  - `\eqref{eq:equality}` and zero-defect shiftedness recovery:
    `isShifted_facets_of_secondMomentDefect_eq_zero`,
    `isShiftedComplex_of_secondMomentDefect_eq_zero`,
    `tsum_isShiftedComplex_of_secondMomentDefect_eq_zero`,
    `secondMomentDefect_eq_zero_iff_isShiftedComplex`,
    `tsum_secondMomentDefect_eq_zero_iff_isShiftedComplex`, `permuteVertices`,
    `secondMomentDefect_eq_zero_iff_exists_perm_isShiftedComplex`,
    `tsum_secondMomentDefect_eq_zero_iff_exists_perm_isShiftedComplex`.
  - Concrete four-vertex witnesses (`\label{rmk:ambient}` and positive defect):
    `pathFourOrderedComplex`, `ambientComplexWitness`, `ambientComplexTarget`,
    `not_exists_pure_facets_eq_ambientComplexTarget`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_15358

/-! ### 1. Facet family and shifted simplicial complexes -/

/-- The finset of facets (maximal faces) of a finite abstract simplicial complex `K` on `Fin n`. -/
noncomputable def facets {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) :
    Finset (Finset (Fin n)) :=
  let := Classical.decPred fun σ : Finset (Fin n) ↦ Maximal (· ∈ K) σ
  Finset.univ.filter fun σ : Finset (Fin n) ↦ Maximal (· ∈ K) σ

/-- Definitional unfolding of `facets`. -/
theorem facets_def {n : ℕ} (K : AbstractSimplicialComplex (Fin n))
    [DecidablePred fun σ : Finset (Fin n) ↦ Maximal (· ∈ K) σ] :
    facets K = Finset.univ.filter fun σ : Finset (Fin n) ↦ Maximal (· ∈ K) σ := by
  rw [facets]
  apply Finset.filter_congr_decidable

/-- Membership characterization of `facets K`: `σ` belongs to `facets K` if and only if `σ` is a
maximal face of `K`. -/
@[simp, grind =]
theorem mem_facets_iff {n : ℕ} {K : AbstractSimplicialComplex (Fin n)} {σ : Finset (Fin n)} :
    σ ∈ facets K ↔ Maximal (· ∈ K) σ := by
  classical
  simp [facets_def]

/-- For a pure `k`-dimensional complex `K` on `Fin n`, `facets K` consists precisely of the faces
of `K` having cardinality `k + 1`. -/
theorem facets_eq_filter_card {n k : ℕ} {K : AbstractSimplicialComplex (Fin n)}
    (hK : K.toPreAbstractSimplicialComplex.IsPure k) [DecidablePred (· ∈ K)] :
    facets K = Finset.univ.filter fun σ : Finset (Fin n) ↦ σ ∈ K ∧ σ.card = k + 1 := by
  ext σ
  simp only [mem_facets_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hσ
    have hσ' : Maximal (· ∈ K.toPreAbstractSimplicialComplex) σ :=
      ⟨hσ.1, fun τ hτ hle ↦ hσ.2 hτ hle⟩
    exact ⟨hσ.1, hK.card_eq_of_maximal hσ'⟩
  · rintro ⟨hσK, hcard⟩
    refine ⟨hσK, fun τ hτ hστ ↦ ?_⟩
    have hle : τ.card ≤ k + 1 := hK.card_le hτ
    exact le_of_eq (Finset.eq_of_subset_of_card_le hστ (by omega)).symm

/-- For a pure `k`-dimensional complex `K` on `Fin n`, the facet family `facets K` is
`(k + 1)`-uniform. -/
theorem isUniform_facets {n k : ℕ} {K : AbstractSimplicialComplex (Fin n)}
    (hK : K.toPreAbstractSimplicialComplex.IsPure k) :
    IsUniform (k + 1) (facets K) := by
  classical
  rw [isUniform_iff]
  intro σ hσ
  rw [facets_eq_filter_card hK, Finset.mem_filter] at hσ
  exact hσ.2.2

/-- For a pure `k`-dimensional complex `K` on `Fin n`, the number of facets equals the number of
`k`-dimensional realization cells of `K`. -/
theorem card_facets_eq_card_realizationCell {n k : ℕ} {K : AbstractSimplicialComplex (Fin n)}
    (hK : K.toPreAbstractSimplicialComplex.IsPure k) :
    (facets K).card = Fintype.card (K.RealizationCell k) := by
  classical
  rw [facets_eq_filter_card hK, ← Finset.card_univ]
  refine Finset.card_bij
    (fun (σ : Finset (Fin n)) (hσ : σ ∈ Finset.univ.filter fun σ ↦ σ ∈ K ∧ σ.card = k + 1) ↦
      (⟨⟨σ, (Finset.mem_filter.mp hσ).2.1⟩, (Finset.mem_filter.mp hσ).2.2⟩ :
        K.RealizationCell k))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · intro σ₁ _ σ₂ _ h
    exact congrArg (fun c : K.RealizationCell k ↦ c.1.1) h
  · rintro ⟨⟨σ, hσK⟩, hcard⟩ _
    exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσK, hcard⟩, rfl⟩

/-- An abstract simplicial complex `K` on `Fin n` is shifted if every admissible elementary shift
`j ↦ i` with `i < j` applied to a face of `K` yields a face of `K`. -/
def IsShiftedComplex {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) : Prop :=
  ∀ σ ∈ K, ∀ i j : Fin n, i < j → j ∈ σ → i ∉ σ → elementaryShift i j σ ∈ K

/-- Definitional unfolding of `IsShiftedComplex`. -/
theorem isShiftedComplex_def {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) :
    IsShiftedComplex K =
      (∀ σ ∈ K, ∀ i j : Fin n, i < j → j ∈ σ → i ∉ σ → elementaryShift i j σ ∈ K) :=
  rfl

/-- Characterization of `IsShiftedComplex`. -/
@[simp, grind =]
theorem isShiftedComplex_iff {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) :
    IsShiftedComplex K ↔
      ∀ σ ∈ K, ∀ i j : Fin n, i < j → j ∈ σ → i ∉ σ → elementaryShift i j σ ∈ K :=
  Iff.rfl

/-- A pure `k`-dimensional simplicial complex `K` on `Fin n` is shifted if and only if its facet
family `facets K` is shifted. -/
theorem isShiftedComplex_iff_isShifted_facets {n k : ℕ} {K : AbstractSimplicialComplex (Fin n)}
    (hK : K.toPreAbstractSimplicialComplex.IsPure k) :
    IsShiftedComplex K ↔ IsShifted (facets K) := by
  classical
  rw [isShiftedComplex_iff, isShifted_iff]
  constructor
  · intro hshift τ hτ i j hij hj hi
    rw [facets_eq_filter_card hK, Finset.mem_filter] at hτ ⊢
    obtain ⟨_, hτK, hτcard⟩ := hτ
    exact ⟨Finset.mem_univ _, hshift τ hτK i j hij hj hi,
      (card_elementaryShift hj hi).trans hτcard⟩
  · intro hshift σ hσ i j hij hj hi
    obtain ⟨τ, hτK, hστ, hτcard⟩ := hK.exists_coface hσ
    have hne : (elementaryShift i j σ).Nonempty := ⟨i, mem_elementaryShift_self i j σ⟩
    by_cases hiτ : i ∈ τ
    · have hsub : elementaryShift i j σ ⊆ τ := by
        intro x hx
        rw [elementaryShift_apply, Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · exact hiτ
        · exact hστ (Finset.mem_of_mem_erase hx)
      exact K.isRelLowerSet_faces.mem_of_le hτK hsub hne
    · have hτfac : τ ∈ facets K := by
        rw [facets_eq_filter_card hK, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hτK, hτcard⟩
      have hτ'fac : elementaryShift i j τ ∈ facets K :=
        hshift τ hτfac i j hij (hστ hj) hiτ
      rw [facets_eq_filter_card hK, Finset.mem_filter] at hτ'fac
      have hτ'K : elementaryShift i j τ ∈ K := hτ'fac.2.1
      have hsub : elementaryShift i j σ ⊆ elementaryShift i j τ := by
        intro x hx
        rw [elementaryShift_apply, Finset.mem_insert] at hx ⊢
        rcases hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (Finset.erase_subset_erase j hστ hx)
      exact K.isRelLowerSet_faces.mem_of_le hτ'K hsub hne

/-- In a shifted set family `F` on `Fin n`, vertex degrees are nonincreasing (`Antitone`). -/
theorem antitone_vertexDegree_of_isShifted {n : ℕ} {F : Finset (Finset (Fin n))}
    (hF : IsShifted F) : Antitone (vertexDegree F) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · rw [vertexDegree_eq_card_filter, vertexDegree_eq_card_filter]
    let φ : Finset (Fin n) → Finset (Fin n) :=
      fun A ↦ if i ∈ A then A else elementaryShift i j A
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro A hA
      rw [Finset.mem_coe, Finset.mem_filter] at hA ⊢
      obtain ⟨hAF, hjA⟩ := hA
      dsimp only [φ]
      by_cases hiA : i ∈ A
      · rw [ite_eq_left hiA]
        exact ⟨hAF, hiA⟩
      · rw [ite_eq_right hiA]
        exact ⟨(isShifted_iff F).mp hF A hAF i j hlt hjA hiA, mem_elementaryShift_self i j A⟩
    · intro A hA B hB hab
      rw [Finset.mem_coe, Finset.mem_filter] at hA hB
      obtain ⟨_, hjA⟩ := hA
      obtain ⟨_, hjB⟩ := hB
      dsimp only [φ] at hab
      by_cases hiA : i ∈ A <;> by_cases hiB : i ∈ B
      · simpa [hiA, hiB] using hab
      · rw [ite_eq_left hiA, ite_eq_right hiB] at hab
        have hjmem : j ∈ elementaryShift i j B := hab ▸ hjA
        exact absurd hjmem (notMem_elementaryShift_of_ne hlt.ne B)
      · rw [ite_eq_right hiA, ite_eq_left hiB] at hab
        have hjmem : j ∈ elementaryShift i j A := hab.symm ▸ hjB
        exact absurd hjmem (notMem_elementaryShift_of_ne hlt.ne A)
      · rw [ite_eq_right hiA, ite_eq_right hiB] at hab
        have h := congrArg (elementaryShift j i) hab
        rwa [elementaryShift_invol hjA hiA, elementaryShift_invol hjB hiB] at h

/-! ### 2. Conjugate vertex-degree sequence and second-moment identity -/

/-- The `r`-th conjugate vertex degree `conjDegree K r` of a simplicial complex `K` on `Fin n`,
counting vertices of `Fin n` contained in at least `r` facets of `K`. -/
noncomputable def conjDegree {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (r : ℕ) : ℕ :=
  (Finset.univ.filter fun v : Fin n ↦ r ≤ vertexDegree (facets K) v).card

/-- Definitional unfolding of `conjDegree`. -/
theorem conjDegree_def {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (r : ℕ) :
    conjDegree K r =
      (Finset.univ.filter fun v : Fin n ↦ r ≤ vertexDegree (facets K) v).card :=
  rfl

/-- Evaluation of `conjDegree` as the cardinality of the filtered vertex finset. -/
@[simp, grind =]
theorem conjDegree_eq_card_filter {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) (r : ℕ) :
    conjDegree K r =
      (Finset.univ.filter fun v : Fin n ↦ r ≤ vertexDegree (facets K) v).card :=
  rfl

/-- When `r` exceeds the number of facets of `K`, `conjDegree K r = 0`. -/
theorem conjDegree_eq_zero_of_lt {n : ℕ} (K : AbstractSimplicialComplex (Fin n)) {r : ℕ}
    (hr : (facets K).card < r) : conjDegree K r = 0 := by
  rw [conjDegree_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _
  have hle : vertexDegree (facets K) v ≤ (facets K).card := vertexDegree_le_card (facets K) v
  omega

private lemma card_lt_eq_val_spectral {n : ℕ} (j : Fin n) :
    (Finset.univ.filter fun i : Fin n ↦ i < j).card = j.1 := by
  rw [← Fintype.card_fin j.1, ← Finset.card_univ]
  refine Finset.card_bij (fun (i : Fin n) (hi : i ∈ Finset.univ.filter (· < j)) ↦
      (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin j.1))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · intro a _ b _ hab
    exact Fin.ext (Fin.mk.inj hab)
  · intro k _
    exact ⟨⟨k.1, k.2.trans j.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩

private lemma sum_Icc_one_boole_le {m M : ℕ} (hM : M ≤ m) :
    (∑ r ∈ Finset.Icc 1 m, if r ≤ M then 1 else 0) = M := by
  rw [← Finset.card_filter]
  have hfilt : (Finset.Icc 1 m).filter (· ≤ M) = Finset.Icc 1 M := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hfilt, Nat.card_Icc]
  omega

/-- Second-moment identity for the conjugate vertex-degree sequence: when `K` is a pure
`k`-dimensional simplicial complex on `Fin n` whose vertex degrees are nonincreasing, the sum of
squares of `conjDegree K r` for `1 ≤ r ≤ (facets K).card` equals
`(k + 1) * (facets K).card + 2 * weightedDegreeSum (facets K)`. -/
theorem sum_conjDegree_sq_eq {n k : ℕ} {K : AbstractSimplicialComplex (Fin n)}
    (hK : K.toPreAbstractSimplicialComplex.IsPure k)
    (hdeg : Antitone (vertexDegree (facets K))) :
    ∑ r ∈ Finset.Icc 1 (facets K).card, (conjDegree K r) ^ 2 =
      (k + 1) * (facets K).card + 2 * weightedDegreeSum (facets K) := by
  set d : Fin n → ℕ := vertexDegree (facets K)
  set m : ℕ := (facets K).card
  have hsq : ∀ r : ℕ,
      (conjDegree K r) ^ 2 =
        ∑ u : Fin n, ∑ v : Fin n, if r ≤ min (d u) (d v) then 1 else 0 := by
    intro r
    rw [conjDegree_eq_card_filter, Finset.card_filter, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    change (if r ≤ d u then 1 else 0) * (if r ≤ d v then 1 else 0) =
      if r ≤ min (d u) (d v) then 1 else 0
    by_cases hu : r ≤ d u <;> by_cases hv : r ≤ d v <;> simp [hu, hv, le_min_iff]
  have hswap :
      (∑ r ∈ Finset.Icc 1 m, (conjDegree K r) ^ 2) =
        ∑ u : Fin n, ∑ v : Fin n, min (d u) (d v) := by
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hle : min (d u) (d v) ≤ m :=
      (min_le_left _ _).trans (vertexDegree_le_card (facets K) u)
    exact sum_Icc_one_boole_le hle
  have hmin : ∀ u v : Fin n,
      min (d u) (d v) =
        (if u = v then d u else 0) + (if u < v then d v else 0) +
          (if v < u then d u else 0) := by
    intro u v
    rcases lt_trichotomy u v with huv | rfl | hvu
    · have hne : u ≠ v := huv.ne
      have hnlt : ¬ (v < u) := fun h ↦ lt_asymm huv h
      have hdv : d v ≤ d u := hdeg huv.le
      simp [hne, huv, hnlt, min_eq_right hdv]
    · simp
    · have hne : v ≠ u := hvu.ne
      have hnlt : ¬ (u < v) := fun h ↦ lt_asymm hvu h
      have hdu : d u ≤ d v := hdeg hvu.le
      simp [hne.symm, hnlt, hvu, min_eq_left hdu]
  have hsplit :
      (∑ u : Fin n, ∑ v : Fin n, min (d u) (d v)) =
        (∑ u : Fin n, ∑ v : Fin n, if u = v then d u else 0) +
          (∑ u : Fin n, ∑ v : Fin n, if u < v then d v else 0) +
          (∑ u : Fin n, ∑ v : Fin n, if v < u then d u else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ hmin u v
  have hdiag : (∑ u : Fin n, ∑ v : Fin n, if u = v then d u else 0) =
      (k + 1) * (facets K).card := by
    have hu : ∀ u : Fin n, (∑ v : Fin n, if u = v then d u else 0) = d u := by
      intro u
      rw [Finset.sum_eq_single u]
      · simp
      · intro v _ hvu
        simp [hvu.symm]
      · simp
    rw [Finset.sum_congr rfl fun u _ ↦ hu u]
    exact sum_vertexDegree_eq_mul_card (isUniform_facets hK)
  have hupper : (∑ u : Fin n, ∑ v : Fin n, if u < v then d v else 0) =
      weightedDegreeSum (facets K) := by
    rw [Finset.sum_comm, weightedDegreeSum_def]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, card_lt_eq_val_spectral v]
  have hlower : (∑ u : Fin n, ∑ v : Fin n, if v < u then d u else 0) =
      weightedDegreeSum (facets K) := by
    rw [weightedDegreeSum_def]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, card_lt_eq_val_spectral u]
  change (∑ r ∈ Finset.Icc 1 m, (conjDegree K r) ^ 2) =
    (k + 1) * (facets K).card + 2 * weightedDegreeSum (facets K)
  rw [hswap, hsplit, hdiag, hupper, hlower]
  omega

/-- Infinite-sum (`PNat`) form of the second-moment identity for `conjDegree`. -/
theorem tsum_conjDegree_sq_eq {n k : ℕ} {K : AbstractSimplicialComplex (Fin n)}
    (hK : K.toPreAbstractSimplicialComplex.IsPure k)
    (hdeg : Antitone (vertexDegree (facets K))) :
    ∑' r : ℕ+, ((conjDegree K r : ℝ) ^ 2) =
      (((k + 1) * (facets K).card + 2 * weightedDegreeSum (facets K) : ℕ) : ℝ) := by
  let f : {x : ℕ // x ∈ Finset.Icc 1 (facets K).card} ↪ ℕ+ :=
    ⟨fun x ↦ ⟨x.1, (Finset.mem_Icc.mp x.2).1⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  let S : Finset ℕ+ := (Finset.Icc 1 (facets K).card).attach.map f
  have htsum :
      (∑' r : ℕ+, ((conjDegree K r : ℝ) ^ 2)) =
        ∑ r ∈ S, ((conjDegree K r : ℝ) ^ 2) := by
    refine tsum_eq_sum fun r hr ↦ ?_
    have hnot : ¬ ((r : ℕ) ≤ (facets K).card) := by
      intro hle
      have hmem : (r : ℕ) ∈ Finset.Icc 1 (facets K).card := Finset.mem_Icc.mpr ⟨r.pos, hle⟩
      exact hr (Finset.mem_map.mpr ⟨⟨(r : ℕ), hmem⟩, Finset.mem_attach _ _, rfl⟩)
    have hlt : (facets K).card < (r : ℕ) := Nat.lt_of_not_le hnot
    rw [conjDegree_eq_zero_of_lt K hlt]
    norm_num
  have hsum :
      (∑ r ∈ S, ((conjDegree K r : ℝ) ^ 2)) =
        ∑ r ∈ Finset.Icc 1 (facets K).card, ((conjDegree K r : ℝ) ^ 2) := by
    refine Finset.sum_bij (fun (r : ℕ+) _ ↦ (r : ℕ)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro r hr
      obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_map.mp hr
      exact ha
    · intro r₁ _ r₂ _ h
      exact PNat.eq h
    · intro a ha
      exact ⟨⟨a, (Finset.mem_Icc.mp ha).1⟩,
        Finset.mem_map.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
  rw [htsum, hsum]
  exact_mod_cast sum_conjDegree_sq_eq hK hdeg

/-! ### 3. Ridge-adjacency bridge and the second-moment defect identity -/

/-- For a pure `k`-dimensional complex `K` on `Fin n` with `1 ≤ k`, the number of
`(k - 1)`-ridge-adjacent pairs of `k`-cells equals `adjCount (k + 1) (facets K)`. -/
theorem card_ridgeAdjacentCellPairs_eq_adjCount {n k : ℕ} (hk : 1 ≤ k)
    {K : AbstractSimplicialComplex (Fin n)}
    (hK : K.toPreAbstractSimplicialComplex.IsPure k) :
    (K.ridgeAdjacentCellPairs (k - 1)).card = adjCount (k + 1) (facets K) := by
  classical
  rcases k with _ | m
  · omega
  · simp only [Nat.succ_sub_one]
    rw [K.ridgeAdjacentCellPairs_def m, adjCount_def (m + 2) (facets K)]
    let toFinset : K.RealizationCell (m + 1) → Finset (Fin n) := fun c ↦ c.1.1
    have htf_inj : Function.Injective toFinset := fun a b h ↦ Subtype.ext (Subtype.ext h)
    refine Finset.card_bij (fun P _ ↦ P.image toFinset) ?_ ?_ ?_
    · intro P hP
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hP
      obtain ⟨hP2, c₁, hc₁, c₂, hc₂, hne, hinter⟩ := hP
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
        toFinset c₁, Finset.mem_image_of_mem toFinset hc₁,
        toFinset c₂, Finset.mem_image_of_mem toFinset hc₂,
        htf_inj.ne hne, hinter⟩
      · intro σ hσ
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hσ
        rw [facets_eq_filter_card hK, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, c.1.2, c.2⟩
      · exact (Finset.card_image_of_injective P htf_inj).trans hP2
    · intro P₁ _ P₂ _ h
      exact Finset.image_injective htf_inj h
    · intro R hR
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hR
      obtain ⟨⟨hRfac, hR2⟩, A, hAR, B, hBR, hAB, hinter⟩ := hR
      let P : Finset (K.RealizationCell (m + 1)) :=
        Finset.univ.filter fun c ↦ toFinset c ∈ R
      have himg : P.image toFinset = R := by
        ext σ
        simp only [Finset.mem_image, P, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, fun hσR ↦ ?_⟩
        · rintro ⟨c, hc, rfl⟩
          exact hc
        · have hσfac : σ ∈ facets K := hRfac hσR
          rw [facets_eq_filter_card hK, Finset.mem_filter] at hσfac
          exact ⟨⟨⟨σ, hσfac.2.1⟩, hσfac.2.2⟩, hσR, rfl⟩
      refine ⟨P, ?_, himg⟩
      have hcardP : P.card = 2 := by
        rw [← Finset.card_image_of_injective P htf_inj, himg, hR2]
      have hAR' : A ∈ P.image toFinset := himg ▸ hAR
      have hBR' : B ∈ P.image toFinset := himg ▸ hBR
      obtain ⟨c₁, hc₁, hc₁A⟩ := Finset.mem_image.mp hAR'
      obtain ⟨c₂, hc₂, hc₂B⟩ := Finset.mem_image.mp hBR'
      have hc_ne : c₁ ≠ c₂ := fun h ↦ hAB (by rw [← hc₁A, ← hc₂B, h])
      have hc_inter : (c₁.1.1 ∩ c₂.1.1).card = m + 1 := by
        change (toFinset c₁ ∩ toFinset c₂).card = m + 1
        rw [hc₁A, hc₂B]
        exact hinter
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ P, hcardP⟩,
        c₁, hc₁, c₂, hc₂, hc_ne, hc_inter⟩

private lemma two_mul_choose_two_succ_succ (m : ℕ) :
    2 * Nat.choose (m + 2) 2 = (m + 2) * (m + 1) := by
  rw [Nat.choose_two_right]
  have hsub : m + 2 - 1 = m + 1 := by omega
  rw [hsub]
  rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have hmul : (t + t + 2) * (t + t + 1) = 2 * ((t + 1) * (2 * t + 1)) := by ring
    omega
  · have hmul : (2 * t + 1 + 2) * (2 * t + 1 + 1) = 2 * ((2 * t + 3) * (t + 1)) := by ring
    omega

/-- Second-moment defect identity: for a pure `k`-dimensional simplicial complex `K` on `Fin n`
with `1 ≤ k` whose vertices are ordered by nonincreasing degree, the difference between the second
power sum of `conjDegree K` and the second power sum of the nonzero eigenvalues of the
`(k - 1)`-dimensional unweighted up-Laplacian equals `2 * shdef (facets K)`. -/
theorem secondMomentDefect_eq_two_mul_shdef {n k : ℕ} (hk : 1 ≤ k)
    {K : AbstractSimplicialComplex (Fin n)}
    (hK : K.toPreAbstractSimplicialComplex.IsPure k)
    (hdeg : Antitone (vertexDegree (facets K))) :
    (∑ r ∈ Finset.Icc 1 (facets K).card, ((conjDegree K r : ℝ) ^ 2)) -
      (∑ i ∈ Finset.univ.filter (fun i :
          Fin (Fintype.card (K.RealizationCell (k - 1))) ↦
          0 < (K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
            (K.finrank_hilbertChain (k - 1)) i),
        ((K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
          (K.finrank_hilbertChain (k - 1)) i) ^ 2) =
      2 * (shdef (facets K) : ℝ) := by
  rcases k with _ | m
  · omega
  · simp only [Nat.succ_sub_one]
    have hconj :
        (∑ r ∈ Finset.Icc 1 (facets K).card, ((conjDegree K r : ℝ) ^ 2)) =
          ((m + 2 : ℕ) : ℝ) * ((facets K).card : ℝ) +
            2 * (weightedDegreeSum (facets K) : ℝ) := by
      exact_mod_cast sum_conjDegree_sq_eq hK hdeg
    have hspec := K.sum_posEigenvalues_sq_unitUpLaplacian m
    have hcell : Fintype.card (K.RealizationCell (m + 1)) = (facets K).card :=
      (card_facets_eq_card_realizationCell hK).symm
    have hridge : (K.ridgeAdjacentCellPairs m).card = adjCount (m + 2) (facets K) :=
      card_ridgeAdjacentCellPairs_eq_adjCount hk hK
    have hshdef :
        (shdef (facets K) : ℝ) =
          (weightedDegreeSum (facets K) : ℝ) -
            (Nat.choose (m + 2) 2 * (facets K).card : ℝ) -
            (adjCount (m + 2) (facets K) : ℝ) :=
      shdef_eq_real (by omega) (isUniform_facets hK)
    have hchoose :
        (2 : ℝ) * (Nat.choose (m + 2) 2 : ℝ) =
          ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
      exact_mod_cast two_mul_choose_two_succ_succ m
    rw [hconj, hspec, hcell, hridge, hshdef]
    push_cast at hchoose ⊢
    rw [mul_sub, mul_sub, ← mul_assoc (2 : ℝ) (Nat.choose (m + 2) 2 : ℝ), hchoose]
    ring

/-- Infinite-sum (`PNat`) form of the second-moment defect identity. -/
theorem tsum_secondMomentDefect_eq_two_mul_shdef {n k : ℕ} (hk : 1 ≤ k)
    {K : AbstractSimplicialComplex (Fin n)}
    (hK : K.toPreAbstractSimplicialComplex.IsPure k)
    (hdeg : Antitone (vertexDegree (facets K))) :
    (∑' r : ℕ+, ((conjDegree K r : ℝ) ^ 2)) -
      (∑ i ∈ Finset.univ.filter (fun i :
          Fin (Fintype.card (K.RealizationCell (k - 1))) ↦
          0 < (K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
            (K.finrank_hilbertChain (k - 1)) i),
        ((K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
          (K.finrank_hilbertChain (k - 1)) i) ^ 2) =
      2 * (shdef (facets K) : ℝ) := by
  have h1 :
      (∑' r : ℕ+, ((conjDegree K r : ℝ) ^ 2)) =
        ∑ r ∈ Finset.Icc 1 (facets K).card, ((conjDegree K r : ℝ) ^ 2) := by
    rw [tsum_conjDegree_sq_eq hK hdeg]
    exact_mod_cast (sum_conjDegree_sq_eq hK hdeg).symm
  rw [h1]
  exact secondMomentDefect_eq_two_mul_shdef hk hK hdeg

/-- Nonnegativity of the second-moment defect between the conjugate vertex-degree partition and
the nonzero spectrum of `L_{k-1}^{\mathrm{up}}(K)`. -/
theorem secondMomentDefect_nonneg {n k : ℕ} (hk : 1 ≤ k)
    {K : AbstractSimplicialComplex (Fin n)}
    (hK : K.toPreAbstractSimplicialComplex.IsPure k)
    (hdeg : Antitone (vertexDegree (facets K))) :
    0 ≤ (∑ r ∈ Finset.Icc 1 (facets K).card, ((conjDegree K r : ℝ) ^ 2)) -
      (∑ i ∈ Finset.univ.filter (fun i :
          Fin (Fintype.card (K.RealizationCell (k - 1))) ↦
          0 < (K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
            (K.finrank_hilbertChain (k - 1)) i),
        ((K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
          (K.finrank_hilbertChain (k - 1)) i) ^ 2) := by
  rw [secondMomentDefect_eq_two_mul_shdef hk hK hdeg]
  positivity

/-- Nonnegativity of the infinite-sum (`PNat`) second-moment defect. -/
theorem tsum_secondMomentDefect_nonneg {n k : ℕ} (hk : 1 ≤ k)
    {K : AbstractSimplicialComplex (Fin n)}
    (hK : K.toPreAbstractSimplicialComplex.IsPure k)
    (hdeg : Antitone (vertexDegree (facets K))) :
    0 ≤ (∑' r : ℕ+, ((conjDegree K r : ℝ) ^ 2)) -
      (∑ i ∈ Finset.univ.filter (fun i :
          Fin (Fintype.card (K.RealizationCell (k - 1))) ↦
          0 < (K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
            (K.finrank_hilbertChain (k - 1)) i),
        ((K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
          (K.finrank_hilbertChain (k - 1)) i) ^ 2) := by
  rw [tsum_secondMomentDefect_eq_two_mul_shdef hk hK hdeg]
  positivity

/-! ### 4. Concrete positive-defect pure 1-complex witness on `Fin 4` -/

/-- The three edges `{{0, 1}, {0, 2}, {1, 3}}` of the four-vertex path ordered by nonincreasing
vertex degrees `(2, 2, 1, 1)`. -/
def pathFourOrderedEdges : Finset (Finset (Fin 4)) :=
  {{0, 1}, {0, 2}, {1, 3}}

/-- Definitional unfolding of `pathFourOrderedEdges`. -/
theorem pathFourOrderedEdges_def :
    pathFourOrderedEdges = {{0, 1}, {0, 2}, {1, 3}} := rfl

/-- Membership characterization for `pathFourOrderedEdges`. -/
@[simp, grind =]
theorem mem_pathFourOrderedEdges_iff {σ : Finset (Fin 4)} :
    σ ∈ pathFourOrderedEdges ↔ σ = {0, 1} ∨ σ = {0, 2} ∨ σ = {1, 3} := by
  simp [pathFourOrderedEdges_def]

/-- The pure `1`-dimensional abstract simplicial complex on `Fin 4` with edges
`{0, 1}, {0, 2}, {1, 3}` and nonincreasing vertex-degree sequence `(2, 2, 1, 1)`. -/
def pathFourOrderedComplex : AbstractSimplicialComplex (Fin 4) where
  faces := {σ | σ.Nonempty ∧ ∃ e ∈ pathFourOrderedEdges, σ ⊆ e}
  isRelLowerSet_faces := by
    rintro σ ⟨hσ, e, he, hσe⟩
    exact ⟨hσ, fun τ hτσ hτ ↦ ⟨hτ, e, he, hτσ.trans hσe⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, by
    simpa only [Finset.singleton_subset_iff] using
      (by decide : ∀ v : Fin 4, ∃ e ∈ pathFourOrderedEdges, v ∈ e) v⟩

/-- Definitional unfolding of `pathFourOrderedComplex`. -/
theorem pathFourOrderedComplex_def :
    pathFourOrderedComplex =
      { faces := {σ | σ.Nonempty ∧ ∃ e ∈ pathFourOrderedEdges, σ ⊆ e}
        isRelLowerSet_faces := by
          rintro σ ⟨hσ, e, he, hσe⟩
          exact ⟨hσ, fun τ hτσ hτ ↦ ⟨hτ, e, he, hτσ.trans hσe⟩⟩
        singleton_mem := fun v ↦ ⟨Finset.singleton_nonempty v, by
          simpa only [Finset.singleton_subset_iff] using
            (by decide : ∀ v : Fin 4, ∃ e ∈ pathFourOrderedEdges, v ∈ e) v⟩ } :=
  rfl

/-- Membership characterization of `pathFourOrderedComplex`. -/
@[simp, grind =]
theorem mem_pathFourOrderedComplex_iff {σ : Finset (Fin 4)} :
    σ ∈ pathFourOrderedComplex ↔ σ.Nonempty ∧ ∃ e ∈ pathFourOrderedEdges, σ ⊆ e :=
  Iff.rfl

private lemma mem_pathFourOrderedEdges_nonempty_and_card :
    ∀ e ∈ pathFourOrderedEdges, e.Nonempty ∧ e.card = 2 := by
  decide

/-- `pathFourOrderedComplex` is a pure `1`-dimensional simplicial complex. -/
theorem isPure_pathFourOrderedComplex :
    pathFourOrderedComplex.toPreAbstractSimplicialComplex.IsPure 1 := by
  rw [PreAbstractSimplicialComplex.isPure_iff]
  intro σ hσ
  obtain ⟨_, e, he, hσe⟩ := (mem_pathFourOrderedComplex_iff).mp hσ
  obtain ⟨hene, hecard⟩ := mem_pathFourOrderedEdges_nonempty_and_card e he
  exact ⟨e, (mem_pathFourOrderedComplex_iff).mpr ⟨hene, e, he, subset_rfl⟩, hσe, hecard⟩

/-- The facet family of `pathFourOrderedComplex` equals `pathFourOrderedEdges`. -/
theorem facets_pathFourOrderedComplex :
    facets pathFourOrderedComplex = pathFourOrderedEdges := by
  classical
  rw [facets_eq_filter_card isPure_pathFourOrderedComplex]
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_pathFourOrderedComplex_iff]
  constructor
  · rintro ⟨⟨_, e, he, hσe⟩, hcard⟩
    have hecard : e.card = 2 := (mem_pathFourOrderedEdges_nonempty_and_card e he).2
    rwa [Finset.eq_of_subset_of_card_le hσe (by omega)]
  · intro hσ
    obtain ⟨hne, hcard⟩ := mem_pathFourOrderedEdges_nonempty_and_card σ hσ
    exact ⟨⟨hne, σ, hσ, subset_rfl⟩, hcard⟩

/-- Vertex degrees of `pathFourOrderedComplex` are nonincreasing (`2, 2, 1, 1`). -/
theorem antitone_vertexDegree_pathFourOrderedComplex :
    Antitone (vertexDegree (facets pathFourOrderedComplex)) := by
  rw [facets_pathFourOrderedComplex]
  decide

/-- The shifting defect of `pathFourOrderedComplex` equals `2`. -/
theorem shdef_pathFourOrderedComplex :
    shdef (facets pathFourOrderedComplex) = 2 := by
  rw [facets_pathFourOrderedComplex]
  decide

/-- The second power sum of the conjugate vertex degrees of `pathFourOrderedComplex` equals `20`.
-/
theorem sum_conjDegree_sq_pathFourOrderedComplex :
    ∑ r ∈ Finset.Icc 1 (facets pathFourOrderedComplex).card,
      ((conjDegree pathFourOrderedComplex r : ℝ) ^ 2) = 20 := by
  have hsum :
      ∑ r ∈ Finset.Icc 1 (facets pathFourOrderedComplex).card,
        (conjDegree pathFourOrderedComplex r) ^ 2 = 20 := by
    rw [sum_conjDegree_sq_eq isPure_pathFourOrderedComplex
      antitone_vertexDegree_pathFourOrderedComplex, facets_pathFourOrderedComplex]
    have hcard : pathFourOrderedEdges.card = 3 := by decide
    have hwdeg : weightedDegreeSum pathFourOrderedEdges = 7 := by decide
    rw [hcard, hwdeg]
  exact_mod_cast hsum

/-- The infinite-sum second power sum of the conjugate vertex degrees of `pathFourOrderedComplex`
equals `20`. -/
theorem tsum_conjDegree_sq_pathFourOrderedComplex :
    ∑' r : ℕ+, ((conjDegree pathFourOrderedComplex r : ℝ) ^ 2) = 20 := by
  rw [tsum_conjDegree_sq_eq isPure_pathFourOrderedComplex
    antitone_vertexDegree_pathFourOrderedComplex, facets_pathFourOrderedComplex]
  have hcard : pathFourOrderedEdges.card = 3 := by decide
  have hwdeg : weightedDegreeSum pathFourOrderedEdges = 7 := by decide
  rw [hcard, hwdeg]
  norm_num

/-- The second power sum of the nonzero eigenvalues of the `0`-dimensional unweighted up-Laplacian
of `pathFourOrderedComplex` equals `16`. -/
theorem sum_posEigenvalues_sq_unitUpLaplacian_pathFourOrderedComplex :
    ∑ i ∈ Finset.univ.filter (fun i :
        Fin (Fintype.card (pathFourOrderedComplex.RealizationCell 0)) ↦
        0 < (pathFourOrderedComplex.isSymmetric_unitUpLaplacian 0).eigenvalues
          (pathFourOrderedComplex.finrank_hilbertChain 0) i),
      ((pathFourOrderedComplex.isSymmetric_unitUpLaplacian 0).eigenvalues
        (pathFourOrderedComplex.finrank_hilbertChain 0) i) ^ 2 = 16 := by
  rw [pathFourOrderedComplex.sum_posEigenvalues_sq_unitUpLaplacian 0,
    ← card_facets_eq_card_realizationCell isPure_pathFourOrderedComplex,
    card_ridgeAdjacentCellPairs_eq_adjCount (by decide) isPure_pathFourOrderedComplex,
    facets_pathFourOrderedComplex]
  have hcard : pathFourOrderedEdges.card = 3 := by decide
  have hadj : adjCount 2 pathFourOrderedEdges = 2 := by decide
  rw [hcard, hadj]
  norm_num

/-- The second-moment defect of `pathFourOrderedComplex` equals `20 - 16 = 4 = 2 * 2`. -/
theorem secondMomentDefect_pathFourOrderedComplex :
    (∑ r ∈ Finset.Icc 1 (facets pathFourOrderedComplex).card,
        ((conjDegree pathFourOrderedComplex r : ℝ) ^ 2)) -
      (∑ i ∈ Finset.univ.filter (fun i :
          Fin (Fintype.card (pathFourOrderedComplex.RealizationCell 0)) ↦
          0 < (pathFourOrderedComplex.isSymmetric_unitUpLaplacian 0).eigenvalues
            (pathFourOrderedComplex.finrank_hilbertChain 0) i),
        ((pathFourOrderedComplex.isSymmetric_unitUpLaplacian 0).eigenvalues
          (pathFourOrderedComplex.finrank_hilbertChain 0) i) ^ 2) = 4 := by
  rw [sum_conjDegree_sq_pathFourOrderedComplex,
    sum_posEigenvalues_sq_unitUpLaplacian_pathFourOrderedComplex]
  norm_num

/-- The infinite-sum second-moment defect of `pathFourOrderedComplex` equals
`20 - 16 = 4 = 2 * 2`. -/
theorem tsum_secondMomentDefect_pathFourOrderedComplex :
    (∑' r : ℕ+, ((conjDegree pathFourOrderedComplex r : ℝ) ^ 2)) -
      (∑ i ∈ Finset.univ.filter (fun i :
          Fin (Fintype.card (pathFourOrderedComplex.RealizationCell 0)) ↦
          0 < (pathFourOrderedComplex.isSymmetric_unitUpLaplacian 0).eigenvalues
            (pathFourOrderedComplex.finrank_hilbertChain 0) i),
        ((pathFourOrderedComplex.isSymmetric_unitUpLaplacian 0).eigenvalues
          (pathFourOrderedComplex.finrank_hilbertChain 0) i) ^ 2) = 4 := by
  rw [tsum_conjDegree_sq_pathFourOrderedComplex,
    sum_posEigenvalues_sq_unitUpLaplacian_pathFourOrderedComplex]
  norm_num

/-! ### 5. Spectral stability theorem -/

/-- Spectral stability theorem: for any pure `k`-dimensional simplicial complex `K` on `Fin n`
with `1 ≤ k` whose vertices are labeled by nonincreasing degree, there exists a
`(k + 1)`-uniform shifted family `H` on `Fin n` with `H.card = (facets K).card` such that
`((symmDiff (facets K) H).card : ℝ) / 2 ≤ (shdef (facets K) : ℝ)`, `(shdef (facets K) : ℝ)`
equals one half of the second-moment gap between `conjDegree K` and the nonzero eigenvalues of
`K.unitUpLaplacian (k - 1)`, and both `((symmDiff (facets K) H).card : ℝ) / 2` and
`(distShifted (k + 1) (facets K) : ℝ)` are bounded above by that half-gap. -/
theorem spectral_stability {n k : ℕ} (hk : 1 ≤ k)
    {K : AbstractSimplicialComplex (Fin n)}
    (hK : K.toPreAbstractSimplicialComplex.IsPure k)
    (hdeg : Antitone (vertexDegree (facets K))) :
    ∃ H : Finset (Finset (Fin n)),
      IsUniform (k + 1) H ∧ IsShifted H ∧ H.card = (facets K).card ∧
        ((symmDiff (facets K) H).card : ℝ) / 2 ≤ (shdef (facets K) : ℝ) ∧
        (shdef (facets K) : ℝ) =
          ((∑ r ∈ Finset.Icc 1 (facets K).card, ((conjDegree K r : ℝ) ^ 2)) -
            (∑ i ∈ Finset.univ.filter (fun i :
                Fin (Fintype.card (K.RealizationCell (k - 1))) ↦
                0 < (K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
                  (K.finrank_hilbertChain (k - 1)) i),
              ((K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
                (K.finrank_hilbertChain (k - 1)) i) ^ 2)) / 2 ∧
        ((symmDiff (facets K) H).card : ℝ) / 2 ≤
          ((∑ r ∈ Finset.Icc 1 (facets K).card, ((conjDegree K r : ℝ) ^ 2)) -
            (∑ i ∈ Finset.univ.filter (fun i :
                Fin (Fintype.card (K.RealizationCell (k - 1))) ↦
                0 < (K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
                  (K.finrank_hilbertChain (k - 1)) i),
              ((K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
                (K.finrank_hilbertChain (k - 1)) i) ^ 2)) / 2 ∧
        (distShifted (k + 1) (facets K) : ℝ) ≤
          ((∑ r ∈ Finset.Icc 1 (facets K).card, ((conjDegree K r : ℝ) ^ 2)) -
            (∑ i ∈ Finset.univ.filter (fun i :
                Fin (Fintype.card (K.RealizationCell (k - 1))) ↦
                0 < (K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
                  (K.finrank_hilbertChain (k - 1)) i),
              ((K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
                (K.finrank_hilbertChain (k - 1)) i) ^ 2)) / 2 := by
  have hr : 2 ≤ k + 1 := by omega
  obtain ⟨H, hHu, hHs, hcard, hsymm, hdist⟩ :=
    exists_shifted_halfSymmDiff_le_shdef_real hr (isUniform_facets hK)
  have hdef :
      (shdef (facets K) : ℝ) =
        ((∑ r ∈ Finset.Icc 1 (facets K).card, ((conjDegree K r : ℝ) ^ 2)) -
          (∑ i ∈ Finset.univ.filter (fun i :
              Fin (Fintype.card (K.RealizationCell (k - 1))) ↦
              0 < (K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
                (K.finrank_hilbertChain (k - 1)) i),
            ((K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
              (K.finrank_hilbertChain (k - 1)) i) ^ 2)) / 2 := by
    rw [secondMomentDefect_eq_two_mul_shdef hk hK hdeg]
    ring
  refine ⟨H, hHu, hHs, hcard, hsymm, hdef, ?_, ?_⟩
  · linarith
  · linarith

/-- Infinite-sum (`PNat`) form of the spectral stability theorem. -/
theorem tsum_spectral_stability {n k : ℕ} (hk : 1 ≤ k)
    {K : AbstractSimplicialComplex (Fin n)}
    (hK : K.toPreAbstractSimplicialComplex.IsPure k)
    (hdeg : Antitone (vertexDegree (facets K))) :
    ∃ H : Finset (Finset (Fin n)),
      IsUniform (k + 1) H ∧ IsShifted H ∧ H.card = (facets K).card ∧
        ((symmDiff (facets K) H).card : ℝ) / 2 ≤ (shdef (facets K) : ℝ) ∧
        (shdef (facets K) : ℝ) =
          ((∑' r : ℕ+, ((conjDegree K r : ℝ) ^ 2)) -
            (∑ i ∈ Finset.univ.filter (fun i :
                Fin (Fintype.card (K.RealizationCell (k - 1))) ↦
                0 < (K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
                  (K.finrank_hilbertChain (k - 1)) i),
              ((K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
                (K.finrank_hilbertChain (k - 1)) i) ^ 2)) / 2 ∧
        ((symmDiff (facets K) H).card : ℝ) / 2 ≤
          ((∑' r : ℕ+, ((conjDegree K r : ℝ) ^ 2)) -
            (∑ i ∈ Finset.univ.filter (fun i :
                Fin (Fintype.card (K.RealizationCell (k - 1))) ↦
                0 < (K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
                  (K.finrank_hilbertChain (k - 1)) i),
              ((K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
                (K.finrank_hilbertChain (k - 1)) i) ^ 2)) / 2 ∧
        (distShifted (k + 1) (facets K) : ℝ) ≤
          ((∑' r : ℕ+, ((conjDegree K r : ℝ) ^ 2)) -
            (∑ i ∈ Finset.univ.filter (fun i :
                Fin (Fintype.card (K.RealizationCell (k - 1))) ↦
                0 < (K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
                  (K.finrank_hilbertChain (k - 1)) i),
              ((K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
                (K.finrank_hilbertChain (k - 1)) i) ^ 2)) / 2 := by
  have hr : 2 ≤ k + 1 := by omega
  obtain ⟨H, hHu, hHs, hcard, hsymm, hdist⟩ :=
    exists_shifted_halfSymmDiff_le_shdef_real hr (isUniform_facets hK)
  have hdef :
      (shdef (facets K) : ℝ) =
        ((∑' r : ℕ+, ((conjDegree K r : ℝ) ^ 2)) -
          (∑ i ∈ Finset.univ.filter (fun i :
              Fin (Fintype.card (K.RealizationCell (k - 1))) ↦
              0 < (K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
                (K.finrank_hilbertChain (k - 1)) i),
            ((K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
              (K.finrank_hilbertChain (k - 1)) i) ^ 2)) / 2 := by
    rw [tsum_secondMomentDefect_eq_two_mul_shdef hk hK hdeg]
    ring
  refine ⟨H, hHu, hHs, hcard, hsymm, hdef, ?_, ?_⟩
  · linarith
  · linarith

/-- Distance-to-shiftedness bound for the facet family of a pure `k`-dimensional simplicial
complex in terms of the second-moment gap of `K.unitUpLaplacian (k - 1)`. -/
theorem distShifted_facets_le_secondMomentDefect {n k : ℕ} (hk : 1 ≤ k)
    {K : AbstractSimplicialComplex (Fin n)}
    (hK : K.toPreAbstractSimplicialComplex.IsPure k)
    (hdeg : Antitone (vertexDegree (facets K))) :
    (distShifted (k + 1) (facets K) : ℝ) ≤
      ((∑ r ∈ Finset.Icc 1 (facets K).card, ((conjDegree K r : ℝ) ^ 2)) -
        (∑ i ∈ Finset.univ.filter (fun i :
            Fin (Fintype.card (K.RealizationCell (k - 1))) ↦
            0 < (K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
              (K.finrank_hilbertChain (k - 1)) i),
          ((K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
            (K.finrank_hilbertChain (k - 1)) i) ^ 2)) / 2 :=
  (spectral_stability hk hK hdeg).choose_spec.2.2.2.2.2.2

/-- Infinite-sum (`PNat`) distance-to-shiftedness bound for the facet family of a pure
`k`-dimensional simplicial complex. -/
theorem tsum_distShifted_facets_le_secondMomentDefect {n k : ℕ} (hk : 1 ≤ k)
    {K : AbstractSimplicialComplex (Fin n)}
    (hK : K.toPreAbstractSimplicialComplex.IsPure k)
    (hdeg : Antitone (vertexDegree (facets K))) :
    (distShifted (k + 1) (facets K) : ℝ) ≤
      ((∑' r : ℕ+, ((conjDegree K r : ℝ) ^ 2)) -
        (∑ i ∈ Finset.univ.filter (fun i :
            Fin (Fintype.card (K.RealizationCell (k - 1))) ↦
            0 < (K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
              (K.finrank_hilbertChain (k - 1)) i),
          ((K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
            (K.finrank_hilbertChain (k - 1)) i) ^ 2)) / 2 :=
  (tsum_spectral_stability hk hK hdeg).choose_spec.2.2.2.2.2.2

/-! ### 6. Zero-defect recovery of shiftedness and isomorphism characterization -/

/-- When the second-moment gap of a pure `k`-dimensional complex `K` (labeled by nonincreasing
degree) vanishes, `facets K` is shifted. -/
theorem isShifted_facets_of_secondMomentDefect_eq_zero {n k : ℕ} (hk : 1 ≤ k)
    {K : AbstractSimplicialComplex (Fin n)}
    (hK : K.toPreAbstractSimplicialComplex.IsPure k)
    (hdeg : Antitone (vertexDegree (facets K)))
    (hzero :
      (∑ r ∈ Finset.Icc 1 (facets K).card, ((conjDegree K r : ℝ) ^ 2)) -
        (∑ i ∈ Finset.univ.filter (fun i :
            Fin (Fintype.card (K.RealizationCell (k - 1))) ↦
            0 < (K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
              (K.finrank_hilbertChain (k - 1)) i),
          ((K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
            (K.finrank_hilbertChain (k - 1)) i) ^ 2) = 0) :
    IsShifted (facets K) := by
  have hdef : 2 * (shdef (facets K) : ℝ) = 0 :=
    (secondMomentDefect_eq_two_mul_shdef hk hK hdeg).symm.trans hzero
  have hnat : shdef (facets K) = 0 := by
    have hreal : (shdef (facets K) : ℝ) = 0 := by linarith
    exact Nat.cast_eq_zero.mp hreal
  exact shdef_eq_zero_iff_isShifted.mp hnat

/-- When the second-moment gap of a pure `k`-dimensional complex `K` (labeled by nonincreasing
degree) vanishes, `K` itself is a shifted complex. -/
theorem isShiftedComplex_of_secondMomentDefect_eq_zero {n k : ℕ} (hk : 1 ≤ k)
    {K : AbstractSimplicialComplex (Fin n)}
    (hK : K.toPreAbstractSimplicialComplex.IsPure k)
    (hdeg : Antitone (vertexDegree (facets K)))
    (hzero :
      (∑ r ∈ Finset.Icc 1 (facets K).card, ((conjDegree K r : ℝ) ^ 2)) -
        (∑ i ∈ Finset.univ.filter (fun i :
            Fin (Fintype.card (K.RealizationCell (k - 1))) ↦
            0 < (K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
              (K.finrank_hilbertChain (k - 1)) i),
          ((K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
            (K.finrank_hilbertChain (k - 1)) i) ^ 2) = 0) :
    IsShiftedComplex K :=
  (isShiftedComplex_iff_isShifted_facets hK).mpr
    (isShifted_facets_of_secondMomentDefect_eq_zero hk hK hdeg hzero)

/-- Infinite-sum (`PNat`) form of zero-defect recovery of complex shiftedness. -/
theorem tsum_isShiftedComplex_of_secondMomentDefect_eq_zero {n k : ℕ} (hk : 1 ≤ k)
    {K : AbstractSimplicialComplex (Fin n)}
    (hK : K.toPreAbstractSimplicialComplex.IsPure k)
    (hdeg : Antitone (vertexDegree (facets K)))
    (hzero :
      (∑' r : ℕ+, ((conjDegree K r : ℝ) ^ 2)) -
        (∑ i ∈ Finset.univ.filter (fun i :
            Fin (Fintype.card (K.RealizationCell (k - 1))) ↦
            0 < (K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
              (K.finrank_hilbertChain (k - 1)) i),
          ((K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
            (K.finrank_hilbertChain (k - 1)) i) ^ 2) = 0) :
    IsShiftedComplex K := by
  have hdef : 2 * (shdef (facets K) : ℝ) = 0 :=
    (tsum_secondMomentDefect_eq_two_mul_shdef hk hK hdeg).symm.trans hzero
  have hnat : shdef (facets K) = 0 := by
    have hreal : (shdef (facets K) : ℝ) = 0 := by linarith
    exact Nat.cast_eq_zero.mp hreal
  exact (isShiftedComplex_iff_isShifted_facets hK).mpr (shdef_eq_zero_iff_isShifted.mp hnat)

/-- Characterization of shiftedness for a pure `k`-dimensional complex `K` (labeled by
nonincreasing degree) via vanishing of the second-moment defect. -/
theorem secondMomentDefect_eq_zero_iff_isShiftedComplex {n k : ℕ} (hk : 1 ≤ k)
    {K : AbstractSimplicialComplex (Fin n)}
    (hK : K.toPreAbstractSimplicialComplex.IsPure k)
    (hdeg : Antitone (vertexDegree (facets K))) :
    (∑ r ∈ Finset.Icc 1 (facets K).card, ((conjDegree K r : ℝ) ^ 2)) -
      (∑ i ∈ Finset.univ.filter (fun i :
          Fin (Fintype.card (K.RealizationCell (k - 1))) ↦
          0 < (K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
            (K.finrank_hilbertChain (k - 1)) i),
        ((K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
          (K.finrank_hilbertChain (k - 1)) i) ^ 2) = 0 ↔
      IsShiftedComplex K := by
  refine ⟨isShiftedComplex_of_secondMomentDefect_eq_zero hk hK hdeg, fun hshift ↦ ?_⟩
  rw [secondMomentDefect_eq_two_mul_shdef hk hK hdeg]
  have hfac : IsShifted (facets K) := (isShiftedComplex_iff_isShifted_facets hK).mp hshift
  rw [shdef_eq_zero_iff_isShifted.mpr hfac]
  norm_num

/-- Infinite-sum (`PNat`) characterization of shiftedness via vanishing of the second-moment
defect. -/
theorem tsum_secondMomentDefect_eq_zero_iff_isShiftedComplex {n k : ℕ} (hk : 1 ≤ k)
    {K : AbstractSimplicialComplex (Fin n)}
    (hK : K.toPreAbstractSimplicialComplex.IsPure k)
    (hdeg : Antitone (vertexDegree (facets K))) :
    (∑' r : ℕ+, ((conjDegree K r : ℝ) ^ 2)) -
      (∑ i ∈ Finset.univ.filter (fun i :
          Fin (Fintype.card (K.RealizationCell (k - 1))) ↦
          0 < (K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
            (K.finrank_hilbertChain (k - 1)) i),
        ((K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
          (K.finrank_hilbertChain (k - 1)) i) ^ 2) = 0 ↔
      IsShiftedComplex K := by
  refine ⟨tsum_isShiftedComplex_of_secondMomentDefect_eq_zero hk hK hdeg, fun hshift ↦ ?_⟩
  rw [tsum_secondMomentDefect_eq_two_mul_shdef hk hK hdeg]
  have hfac : IsShifted (facets K) := (isShiftedComplex_iff_isShifted_facets hK).mp hshift
  rw [shdef_eq_zero_iff_isShifted.mpr hfac]
  norm_num

/-- Relabeling an abstract simplicial complex `K` on `Fin n` along a vertex permutation
`σ : Equiv.Perm (Fin n)`. -/
def permuteVertices {n : ℕ} (K : AbstractSimplicialComplex (Fin n))
    (σ : Equiv.Perm (Fin n)) : AbstractSimplicialComplex (Fin n) :=
  { K.toPreAbstractSimplicialComplex.map (σ : Fin n → Fin n) with
    singleton_mem := fun v ↦ ⟨{σ.symm v}, K.singleton_mem _, by simp⟩ }

/-- Definitional unfolding of `permuteVertices`. -/
theorem permuteVertices_def {n : ℕ} (K : AbstractSimplicialComplex (Fin n))
    (σ : Equiv.Perm (Fin n)) :
    permuteVertices K σ =
      { K.toPreAbstractSimplicialComplex.map (σ : Fin n → Fin n) with
        singleton_mem := fun v ↦ ⟨{σ.symm v}, K.singleton_mem _, by simp⟩ } :=
  rfl

/-- Membership characterization for `permuteVertices K σ`. -/
@[simp, grind =]
theorem mem_permuteVertices_iff {n : ℕ} {K : AbstractSimplicialComplex (Fin n)}
    {σ : Equiv.Perm (Fin n)} {τ : Finset (Fin n)} :
    τ ∈ permuteVertices K σ ↔ τ.image σ.symm ∈ K := by
  change τ ∈ K.toPreAbstractSimplicialComplex.map (σ : Fin n → Fin n) ↔ τ.image σ.symm ∈ K
  rw [PreAbstractSimplicialComplex.mem_map_iff]
  constructor
  · rintro ⟨s, hsK, rfl⟩
    have himg : (s.image σ).image σ.symm = s := by
      ext x
      simp
    rwa [himg]
  · intro hτK
    refine ⟨τ.image σ.symm, hτK, ?_⟩
    ext x
    simp

/-- Permuting vertices preserves and reflects `k`-purity. -/
theorem isPure_permuteVertices_iff {n k : ℕ} (K : AbstractSimplicialComplex (Fin n))
    (σ : Equiv.Perm (Fin n)) :
    (permuteVertices K σ).toPreAbstractSimplicialComplex.IsPure k ↔
      K.toPreAbstractSimplicialComplex.IsPure k :=
  PreAbstractSimplicialComplex.isPure_map_iff (σ : Fin n → Fin n) σ.injective

/-- For a pure `k`-dimensional complex `K` on `Fin n`, `facets (permuteVertices K σ)` equals
`(facets K).image (Finset.image σ)`. -/
theorem facets_permuteVertices {n k : ℕ} {K : AbstractSimplicialComplex (Fin n)}
    (hK : K.toPreAbstractSimplicialComplex.IsPure k) (σ : Equiv.Perm (Fin n)) :
    facets (permuteVertices K σ) = (facets K).image (Finset.image σ) := by
  classical
  have hK' : (permuteVertices K σ).toPreAbstractSimplicialComplex.IsPure k :=
    (isPure_permuteVertices_iff K σ).mpr hK
  rw [facets_eq_filter_card hK', facets_eq_filter_card hK]
  ext τ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_permuteVertices_iff,
    Finset.mem_image]
  constructor
  · rintro ⟨hτK, hcard⟩
    refine ⟨τ.image σ.symm, ⟨hτK, ?_⟩, ?_⟩
    · rw [Finset.card_image_of_injective _ σ.symm.injective, hcard]
    · ext x
      simp
  · rintro ⟨s, ⟨hsK, hcard⟩, rfl⟩
    have himg : (s.image (σ : Fin n → Fin n)).image (σ.symm : Fin n → Fin n) = s := by
      ext x
      simp
    refine ⟨?_, (Finset.card_image_of_injective _ σ.injective).trans hcard⟩
    rw [himg]
    exact hsK

/-- Permuting vertices transports facet vertex degrees via `σ.symm`. -/
theorem vertexDegree_facets_permuteVertices {n k : ℕ} {K : AbstractSimplicialComplex (Fin n)}
    (hK : K.toPreAbstractSimplicialComplex.IsPure k) (σ : Equiv.Perm (Fin n)) (v : Fin n) :
    vertexDegree (facets (permuteVertices K σ)) v = vertexDegree (facets K) (σ.symm v) := by
  rw [vertexDegree_eq_card_filter, vertexDegree_eq_card_filter, facets_permuteVertices hK σ]
  refine Finset.card_bij (fun τ _ ↦ τ.image σ.symm) ?_ ?_ ?_
  · intro τ hτ
    rw [Finset.mem_filter, Finset.mem_image] at hτ
    obtain ⟨⟨s, hs, rfl⟩, hv⟩ := hτ
    have himg : (s.image (σ : Fin n → Fin n)).image (σ.symm : Fin n → Fin n) = s := by
      ext x
      simp
    have hmem : σ.symm v ∈ s := by
      rw [← himg]
      exact Finset.mem_image_of_mem _ hv
    rw [himg]
    exact Finset.mem_filter.mpr ⟨hs, hmem⟩
  · intro τ₁ _ τ₂ _ heq
    ext x
    have hx := Finset.ext_iff.mp heq (σ.symm x)
    simpa [Finset.mem_image] using hx
  · intro s hs
    rw [Finset.mem_filter] at hs
    refine ⟨s.image σ, Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem _ hs.1, Finset.mem_image.mpr ⟨σ.symm v, hs.2, by simp⟩⟩, ?_⟩
    ext x
    simp

/-- Conjugate vertex degrees are invariant under vertex permutations. -/
theorem conjDegree_permuteVertices {n k : ℕ} {K : AbstractSimplicialComplex (Fin n)}
    (hK : K.toPreAbstractSimplicialComplex.IsPure k) (σ : Equiv.Perm (Fin n)) (r : ℕ) :
    conjDegree (permuteVertices K σ) r = conjDegree K r := by
  rw [conjDegree_eq_card_filter, conjDegree_eq_card_filter]
  refine Finset.card_bij (fun v _ ↦ σ.symm v) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [vertexDegree_facets_permuteVertices hK σ v] at hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
  · intro a _ b _ h
    exact σ.symm.injective h
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨σ w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.symm_apply_apply w⟩
    rwa [vertexDegree_facets_permuteVertices hK σ (σ w), σ.symm_apply_apply]

private lemma card_facets_permuteVertices {n k : ℕ} {K : AbstractSimplicialComplex (Fin n)}
    (hK : K.toPreAbstractSimplicialComplex.IsPure k) (σ : Equiv.Perm (Fin n)) :
    (facets (permuteVertices K σ)).card = (facets K).card := by
  rw [facets_permuteVertices hK σ]
  refine Finset.card_image_of_injective _ fun A B hAB ↦ ?_
  ext x
  have hx := Finset.ext_iff.mp hAB (σ x)
  simpa [Finset.mem_image] using hx

private lemma adjCount_image_perm {n : ℕ} (r : ℕ) (F : Finset (Finset (Fin n)))
    (σ : Equiv.Perm (Fin n)) :
    adjCount r (F.image (Finset.image σ)) = adjCount r F := by
  rw [← Nat.mul_left_cancel_iff (by decide : 0 < 2),
    ← card_orderedAdjPairs_eq_two_mul_adjCount,
    ← card_orderedAdjPairs_eq_two_mul_adjCount]
  refine Finset.card_bij (fun p _ ↦ (p.1.image σ.symm, p.2.image σ.symm)) ?_ ?_ ?_
  · rintro ⟨A, B⟩ hp
    rw [mem_orderedAdjPairs_iff, Finset.mem_image, Finset.mem_image] at hp
    obtain ⟨⟨A₀, hA₀, rfl⟩, ⟨B₀, hB₀, rfl⟩, hAB, hinter⟩ := hp
    have himgA : (A₀.image σ).image σ.symm = A₀ := by ext x; simp
    have himgB : (B₀.image σ).image σ.symm = B₀ := by ext x; simp
    rw [himgA, himgB, mem_orderedAdjPairs_iff]
    refine ⟨hA₀, hB₀, fun h ↦ hAB ?_, ?_⟩
    · dsimp at h ⊢
      rw [h]
    · have hinter' : A₀.image σ ∩ B₀.image σ = (A₀ ∩ B₀).image σ := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_image]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
          exact ⟨a, ⟨ha, (σ.injective hab) ▸ hb⟩, rfl⟩
        · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
          exact ⟨⟨a, ha, rfl⟩, ⟨a, hb, rfl⟩⟩
      rw [hinter', Finset.card_image_of_injective _ σ.injective] at hinter
      exact hinter
  · rintro ⟨A₁, B₁⟩ _ ⟨A₂, B₂⟩ _ heq
    obtain ⟨hA, hB⟩ := Prod.ext_iff.mp heq
    refine Prod.ext ?_ ?_
    · ext x
      have hx := Finset.ext_iff.mp hA (σ.symm x)
      simpa [Finset.mem_image] using hx
    · ext x
      have hx := Finset.ext_iff.mp hB (σ.symm x)
      simpa [Finset.mem_image] using hx
  · rintro ⟨A, B⟩ hp
    rw [mem_orderedAdjPairs_iff] at hp
    obtain ⟨hA, hB, hAB, hinter⟩ := hp
    refine ⟨(A.image σ, B.image σ), ?_, ?_⟩
    · rw [mem_orderedAdjPairs_iff]
      refine ⟨Finset.mem_image_of_mem _ hA, Finset.mem_image_of_mem _ hB, fun h ↦ hAB ?_, ?_⟩
      · ext x
        have hx := Finset.ext_iff.mp h (σ x)
        simpa [Finset.mem_image] using hx
      · have hinter' : A.image σ ∩ B.image σ = (A ∩ B).image σ := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_image]
          constructor
          · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
            exact ⟨a, ⟨ha, (σ.injective hab) ▸ hb⟩, rfl⟩
          · rintro ⟨a, ⟨ha, hb⟩, rfl⟩
            exact ⟨⟨a, ha, rfl⟩, ⟨a, hb, rfl⟩⟩
        rw [hinter', Finset.card_image_of_injective _ σ.injective, hinter]
    · ext x <;> simp

/-- The second power sum of nonzero eigenvalues of `K.unitUpLaplacian (k - 1)` is invariant
under vertex permutations. -/
theorem sum_posEigenvalues_sq_unitUpLaplacian_permuteVertices {n k : ℕ} (hk : 1 ≤ k)
    {K : AbstractSimplicialComplex (Fin n)}
    (hK : K.toPreAbstractSimplicialComplex.IsPure k) (σ : Equiv.Perm (Fin n)) :
    (∑ i ∈ Finset.univ.filter (fun i :
        Fin (Fintype.card ((permuteVertices K σ).RealizationCell (k - 1))) ↦
        0 < ((permuteVertices K σ).isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
          ((permuteVertices K σ).finrank_hilbertChain (k - 1)) i),
      (((permuteVertices K σ).isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
        ((permuteVertices K σ).finrank_hilbertChain (k - 1)) i) ^ 2) =
      (∑ i ∈ Finset.univ.filter (fun i :
          Fin (Fintype.card (K.RealizationCell (k - 1))) ↦
          0 < (K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
            (K.finrank_hilbertChain (k - 1)) i),
        ((K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
          (K.finrank_hilbertChain (k - 1)) i) ^ 2) := by
  rcases k with _ | m
  · omega
  · simp only [Nat.succ_sub_one]
    have hK' : (permuteVertices K σ).toPreAbstractSimplicialComplex.IsPure (m + 1) :=
      (isPure_permuteVertices_iff K σ).mpr hK
    have hr1 : ((permuteVertices K σ).ridgeAdjacentCellPairs m).card =
        adjCount (m + 2) (facets (permuteVertices K σ)) := by
      simpa using card_ridgeAdjacentCellPairs_eq_adjCount (by omega : 1 ≤ m + 1) hK'
    have hr2 : (K.ridgeAdjacentCellPairs m).card = adjCount (m + 2) (facets K) := by
      simpa using card_ridgeAdjacentCellPairs_eq_adjCount (by omega : 1 ≤ m + 1) hK
    rw [(permuteVertices K σ).sum_posEigenvalues_sq_unitUpLaplacian m,
      K.sum_posEigenvalues_sq_unitUpLaplacian m,
      ← card_facets_eq_card_realizationCell hK', ← card_facets_eq_card_realizationCell hK,
      hr1, hr2, card_facets_permuteVertices hK σ, facets_permuteVertices hK σ, adjCount_image_perm]

private lemma exists_perm_antitone_vertexDegree {n : ℕ} (F : Finset (Finset (Fin n))) :
    ∃ σ : Equiv.Perm (Fin n), Antitone (fun v ↦ vertexDegree F (σ.symm v)) := by
  let f := vertexDegree F
  let π : Equiv.Perm (Fin n) := Fin.revPerm.trans (Tuple.sort f)
  refine ⟨π.symm, fun x y hxy ↦ ?_⟩
  simp only [Equiv.symm_symm, π, Equiv.trans_apply]
  exact Tuple.monotone_sort f (Fin.rev_le_rev.mpr hxy)

private lemma secondMomentDefect_permuteVertices {n k : ℕ} (hk : 1 ≤ k)
    {K : AbstractSimplicialComplex (Fin n)}
    (hK : K.toPreAbstractSimplicialComplex.IsPure k) (σ : Equiv.Perm (Fin n)) :
    (∑ r ∈ Finset.Icc 1 (facets (permuteVertices K σ)).card,
        ((conjDegree (permuteVertices K σ) r : ℝ) ^ 2)) -
      (∑ i ∈ Finset.univ.filter (fun i :
          Fin (Fintype.card ((permuteVertices K σ).RealizationCell (k - 1))) ↦
          0 < ((permuteVertices K σ).isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
            ((permuteVertices K σ).finrank_hilbertChain (k - 1)) i),
        (((permuteVertices K σ).isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
          ((permuteVertices K σ).finrank_hilbertChain (k - 1)) i) ^ 2) =
      (∑ r ∈ Finset.Icc 1 (facets K).card, ((conjDegree K r : ℝ) ^ 2)) -
        (∑ i ∈ Finset.univ.filter (fun i :
            Fin (Fintype.card (K.RealizationCell (k - 1))) ↦
            0 < (K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
              (K.finrank_hilbertChain (k - 1)) i),
          ((K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
            (K.finrank_hilbertChain (k - 1)) i) ^ 2) := by
  have hconj :
      (∑ r ∈ Finset.Icc 1 (facets (permuteVertices K σ)).card,
          ((conjDegree (permuteVertices K σ) r : ℝ) ^ 2)) =
        ∑ r ∈ Finset.Icc 1 (facets K).card, ((conjDegree K r : ℝ) ^ 2) := by
    rw [card_facets_permuteVertices hK σ]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [conjDegree_permuteVertices hK σ r]
  rw [hconj, sum_posEigenvalues_sq_unitUpLaplacian_permuteVertices hk hK σ]

private lemma tsum_secondMomentDefect_permuteVertices {n k : ℕ} (hk : 1 ≤ k)
    {K : AbstractSimplicialComplex (Fin n)}
    (hK : K.toPreAbstractSimplicialComplex.IsPure k) (σ : Equiv.Perm (Fin n)) :
    (∑' r : ℕ+, ((conjDegree (permuteVertices K σ) r : ℝ) ^ 2)) -
      (∑ i ∈ Finset.univ.filter (fun i :
          Fin (Fintype.card ((permuteVertices K σ).RealizationCell (k - 1))) ↦
          0 < ((permuteVertices K σ).isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
            ((permuteVertices K σ).finrank_hilbertChain (k - 1)) i),
        (((permuteVertices K σ).isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
          ((permuteVertices K σ).finrank_hilbertChain (k - 1)) i) ^ 2) =
      (∑' r : ℕ+, ((conjDegree K r : ℝ) ^ 2)) -
        (∑ i ∈ Finset.univ.filter (fun i :
            Fin (Fintype.card (K.RealizationCell (k - 1))) ↦
            0 < (K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
              (K.finrank_hilbertChain (k - 1)) i),
          ((K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
            (K.finrank_hilbertChain (k - 1)) i) ^ 2) := by
  have hconj :
      (∑' r : ℕ+, ((conjDegree (permuteVertices K σ) r : ℝ) ^ 2)) =
        ∑' r : ℕ+, ((conjDegree K r : ℝ) ^ 2) := by
    congr 1
    ext r
    rw [conjDegree_permuteVertices hK σ r]
  rw [hconj, sum_posEigenvalues_sq_unitUpLaplacian_permuteVertices hk hK σ]

private lemma antitone_vertexDegree_permuteVertices {n k : ℕ}
    {K : AbstractSimplicialComplex (Fin n)}
    (hK : K.toPreAbstractSimplicialComplex.IsPure k) {σ : Equiv.Perm (Fin n)}
    (hσ : Antitone (fun v ↦ vertexDegree (facets K) (σ.symm v))) :
    Antitone (vertexDegree (facets (permuteVertices K σ))) := by
  intro x y hxy
  rw [vertexDegree_facets_permuteVertices hK σ x, vertexDegree_facets_permuteVertices hK σ y]
  exact hσ hxy

/-- Nonnegativity of the second-moment defect for an arbitrary pure `k`-dimensional complex `K`
(`1 ≤ k`) on `Fin n` without pre-ordering vertex degrees. -/
theorem secondMomentDefect_nonneg_unlabeled {n k : ℕ} (hk : 1 ≤ k)
    {K : AbstractSimplicialComplex (Fin n)}
    (hK : K.toPreAbstractSimplicialComplex.IsPure k) :
    0 ≤ (∑ r ∈ Finset.Icc 1 (facets K).card, ((conjDegree K r : ℝ) ^ 2)) -
      (∑ i ∈ Finset.univ.filter (fun i :
          Fin (Fintype.card (K.RealizationCell (k - 1))) ↦
          0 < (K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
            (K.finrank_hilbertChain (k - 1)) i),
        ((K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
          (K.finrank_hilbertChain (k - 1)) i) ^ 2) := by
  obtain ⟨σ, hσ⟩ := exists_perm_antitone_vertexDegree (facets K)
  rw [← secondMomentDefect_permuteVertices hk hK σ]
  exact secondMomentDefect_nonneg hk ((isPure_permuteVertices_iff K σ).mpr hK)
    (antitone_vertexDegree_permuteVertices hK hσ)

/-- Infinite-sum (`PNat`) nonnegativity of the second-moment defect without pre-ordering vertex
degrees. -/
theorem tsum_secondMomentDefect_nonneg_unlabeled {n k : ℕ} (hk : 1 ≤ k)
    {K : AbstractSimplicialComplex (Fin n)}
    (hK : K.toPreAbstractSimplicialComplex.IsPure k) :
    0 ≤ (∑' r : ℕ+, ((conjDegree K r : ℝ) ^ 2)) -
      (∑ i ∈ Finset.univ.filter (fun i :
          Fin (Fintype.card (K.RealizationCell (k - 1))) ↦
          0 < (K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
            (K.finrank_hilbertChain (k - 1)) i),
        ((K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
          (K.finrank_hilbertChain (k - 1)) i) ^ 2) := by
  obtain ⟨σ, hσ⟩ := exists_perm_antitone_vertexDegree (facets K)
  rw [← tsum_secondMomentDefect_permuteVertices hk hK σ]
  exact tsum_secondMomentDefect_nonneg hk ((isPure_permuteVertices_iff K σ).mpr hK)
    (antitone_vertexDegree_permuteVertices hK hσ)

/-- Isomorphism characterization of zero second-moment defect (`\eqref{eq:equality}` /
`\cite[Theorem 3.12]{Gupta}`): a finite pure `k`-dimensional complex `K` (`1 ≤ k`) on `Fin n` has
zero second-moment gap if and only if there exists a vertex permutation `σ : Equiv.Perm (Fin n)`
such that `permuteVertices K σ` is a shifted complex. -/
theorem secondMomentDefect_eq_zero_iff_exists_perm_isShiftedComplex {n k : ℕ} (hk : 1 ≤ k)
    {K : AbstractSimplicialComplex (Fin n)}
    (hK : K.toPreAbstractSimplicialComplex.IsPure k) :
    (∑ r ∈ Finset.Icc 1 (facets K).card, ((conjDegree K r : ℝ) ^ 2)) -
      (∑ i ∈ Finset.univ.filter (fun i :
          Fin (Fintype.card (K.RealizationCell (k - 1))) ↦
          0 < (K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
            (K.finrank_hilbertChain (k - 1)) i),
        ((K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
          (K.finrank_hilbertChain (k - 1)) i) ^ 2) = 0 ↔
      ∃ σ : Equiv.Perm (Fin n), IsShiftedComplex (permuteVertices K σ) := by
  constructor
  · intro hzero
    obtain ⟨σ, hσ⟩ := exists_perm_antitone_vertexDegree (facets K)
    rw [← secondMomentDefect_permuteVertices hk hK σ] at hzero
    exact ⟨σ, isShiftedComplex_of_secondMomentDefect_eq_zero hk
      ((isPure_permuteVertices_iff K σ).mpr hK)
      (antitone_vertexDegree_permuteVertices hK hσ) hzero⟩
  · rintro ⟨σ, hshift⟩
    have hK' := (isPure_permuteVertices_iff K σ).mpr hK
    have hdeg' := antitone_vertexDegree_of_isShifted
      ((isShiftedComplex_iff_isShifted_facets hK').mp hshift)
    rw [← secondMomentDefect_permuteVertices hk hK σ]
    exact (secondMomentDefect_eq_zero_iff_isShiftedComplex hk hK' hdeg').mpr hshift

/-- Infinite-sum (`PNat`) isomorphism characterization of zero second-moment defect. -/
theorem tsum_secondMomentDefect_eq_zero_iff_exists_perm_isShiftedComplex {n k : ℕ} (hk : 1 ≤ k)
    {K : AbstractSimplicialComplex (Fin n)}
    (hK : K.toPreAbstractSimplicialComplex.IsPure k) :
    (∑' r : ℕ+, ((conjDegree K r : ℝ) ^ 2)) -
      (∑ i ∈ Finset.univ.filter (fun i :
          Fin (Fintype.card (K.RealizationCell (k - 1))) ↦
          0 < (K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
            (K.finrank_hilbertChain (k - 1)) i),
        ((K.isSymmetric_unitUpLaplacian (k - 1)).eigenvalues
          (K.finrank_hilbertChain (k - 1)) i) ^ 2) = 0 ↔
      ∃ σ : Equiv.Perm (Fin n), IsShiftedComplex (permuteVertices K σ) := by
  constructor
  · intro hzero
    obtain ⟨σ, hσ⟩ := exists_perm_antitone_vertexDegree (facets K)
    rw [← tsum_secondMomentDefect_permuteVertices hk hK σ] at hzero
    exact ⟨σ, tsum_isShiftedComplex_of_secondMomentDefect_eq_zero hk
      ((isPure_permuteVertices_iff K σ).mpr hK)
      (antitone_vertexDegree_permuteVertices hK hσ) hzero⟩
  · rintro ⟨σ, hshift⟩
    have hK' := (isPure_permuteVertices_iff K σ).mpr hK
    have hdeg' := antitone_vertexDegree_of_isShifted
      ((isShiftedComplex_iff_isShifted_facets hK').mp hshift)
    rw [← tsum_secondMomentDefect_permuteVertices hk hK σ]
    exact (tsum_secondMomentDefect_eq_zero_iff_isShiftedComplex hk hK' hdeg').mpr hshift

/-! ### 7. Concrete witness for shrinking of the active vertex set (`rmk:ambient`) -/

/-- Edge family `{{0, 1}, {2, 3}}` on `Fin 4` of a `2`-edge matching with all four vertices
active and nonincreasing degrees `(1, 1, 1, 1)`. -/
def ambientComplexWitnessEdges : Finset (Finset (Fin 4)) :=
  {{0, 1}, {2, 3}}

/-- Definitional unfolding of `ambientComplexWitnessEdges`. -/
theorem ambientComplexWitnessEdges_def :
    ambientComplexWitnessEdges = {{0, 1}, {2, 3}} := rfl

/-- Membership characterization for `ambientComplexWitnessEdges`. -/
@[simp, grind =]
theorem mem_ambientComplexWitnessEdges_iff {σ : Finset (Fin 4)} :
    σ ∈ ambientComplexWitnessEdges ↔ σ = {0, 1} ∨ σ = {2, 3} := by
  simp [ambientComplexWitnessEdges_def]

/-- The pure `1`-dimensional simplicial complex on `Fin 4` generated by `{{0, 1}, {2, 3}}`. -/
def ambientComplexWitness : AbstractSimplicialComplex (Fin 4) where
  faces := {σ | σ.Nonempty ∧ ∃ e ∈ ambientComplexWitnessEdges, σ ⊆ e}
  isRelLowerSet_faces := by
    rintro σ ⟨hσ, e, he, hσe⟩
    exact ⟨hσ, fun τ hτσ hτ ↦ ⟨hτ, e, he, hτσ.trans hσe⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, by
    simpa only [Finset.singleton_subset_iff] using
      (by decide : ∀ v : Fin 4, ∃ e ∈ ambientComplexWitnessEdges, v ∈ e) v⟩

/-- Definitional unfolding of `ambientComplexWitness`. -/
theorem ambientComplexWitness_def :
    ambientComplexWitness =
      { faces := {σ | σ.Nonempty ∧ ∃ e ∈ ambientComplexWitnessEdges, σ ⊆ e}
        isRelLowerSet_faces := by
          rintro σ ⟨hσ, e, he, hσe⟩
          exact ⟨hσ, fun τ hτσ hτ ↦ ⟨hτ, e, he, hτσ.trans hσe⟩⟩
        singleton_mem := fun v ↦ ⟨Finset.singleton_nonempty v, by
          simpa only [Finset.singleton_subset_iff] using
            (by decide : ∀ v : Fin 4, ∃ e ∈ ambientComplexWitnessEdges, v ∈ e) v⟩ } :=
  rfl

/-- Membership characterization for `ambientComplexWitness`. -/
@[simp, grind =]
theorem mem_ambientComplexWitness_iff {σ : Finset (Fin 4)} :
    σ ∈ ambientComplexWitness ↔ σ.Nonempty ∧ ∃ e ∈ ambientComplexWitnessEdges, σ ⊆ e :=
  Iff.rfl

private lemma mem_ambientComplexWitnessEdges_nonempty_and_card :
    ∀ e ∈ ambientComplexWitnessEdges, e.Nonempty ∧ e.card = 2 := by decide

/-- `ambientComplexWitness` is a pure `1`-dimensional simplicial complex on `Fin 4`. -/
theorem isPure_ambientComplexWitness :
    ambientComplexWitness.toPreAbstractSimplicialComplex.IsPure 1 := by
  rw [PreAbstractSimplicialComplex.isPure_iff]
  intro σ hσ
  obtain ⟨_, e, he, hσe⟩ := mem_ambientComplexWitness_iff.mp hσ
  obtain ⟨hene, hecard⟩ := mem_ambientComplexWitnessEdges_nonempty_and_card e he
  exact ⟨e, mem_ambientComplexWitness_iff.mpr ⟨hene, e, he, subset_rfl⟩, hσe, hecard⟩

/-- The facet family of `ambientComplexWitness` equals `ambientComplexWitnessEdges`. -/
theorem facets_ambientComplexWitness :
    facets ambientComplexWitness = ambientComplexWitnessEdges := by
  classical
  rw [facets_eq_filter_card isPure_ambientComplexWitness]
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_ambientComplexWitness_iff]
  constructor
  · rintro ⟨⟨_, e, he, hσe⟩, hcard⟩
    have hecard : e.card = 2 := (mem_ambientComplexWitnessEdges_nonempty_and_card e he).2
    rwa [Finset.eq_of_subset_of_card_le hσe (by omega)]
  · intro hσ
    obtain ⟨hne, hcard⟩ := mem_ambientComplexWitnessEdges_nonempty_and_card σ hσ
    exact ⟨⟨hne, σ, hσ, subset_rfl⟩, hcard⟩

/-- Vertex degrees of `ambientComplexWitness` are nonincreasing (`1, 1, 1, 1`). -/
theorem antitone_vertexDegree_ambientComplexWitness :
    Antitone (vertexDegree (facets ambientComplexWitness)) := by
  rw [facets_ambientComplexWitness]; decide

/-- The shifted `2`-uniform target family `{{0, 1}, {0, 2}}` on `Fin 4` reached from
`ambientComplexWitness` with exchange distance `1 ≤ shdef = 4`. -/
def ambientComplexTarget : Finset (Finset (Fin 4)) := {{0, 1}, {0, 2}}

/-- Definitional unfolding of `ambientComplexTarget`. -/
theorem ambientComplexTarget_def : ambientComplexTarget = {{0, 1}, {0, 2}} := rfl

/-- Membership characterization for `ambientComplexTarget`. -/
@[simp, grind =]
theorem mem_ambientComplexTarget_iff {σ : Finset (Fin 4)} :
    σ ∈ ambientComplexTarget ↔ σ = {0, 1} ∨ σ = {0, 2} := by
  simp [ambientComplexTarget_def]

/-- `ambientComplexTarget` is `2`-uniform, shifted, has cardinality `2`, and lies at exchange
distance `1 ≤ shdef (facets ambientComplexWitness) = 4`. -/
theorem ambientComplexTarget_witness :
    IsUniform 2 ambientComplexTarget ∧ IsShifted ambientComplexTarget ∧
      ambientComplexTarget.card = (facets ambientComplexWitness).card ∧
      halfSymmDiff (facets ambientComplexWitness) ambientComplexTarget = 1 ∧
      shdef (facets ambientComplexWitness) = 4 ∧
      vertexDegree (facets ambientComplexWitness) 3 = 1 ∧
      vertexDegree ambientComplexTarget 3 = 0 := by
  rw [facets_ambientComplexWitness]; decide

/-- Although vertex `3` belongs to a facet of `ambientComplexWitness`, it appears in no member
of `ambientComplexTarget`, so `ambientComplexTarget` cannot be the facet family of any pure
`1`-dimensional simplicial complex on `Fin 4`. -/
theorem not_exists_pure_facets_eq_ambientComplexTarget
    (K' : AbstractSimplicialComplex (Fin 4))
    (hK' : K'.toPreAbstractSimplicialComplex.IsPure 1) :
    facets K' ≠ ambientComplexTarget := by
  classical
  intro heq
  obtain ⟨τ, hτK', h3τ, hτcard⟩ := hK'.exists_coface (K'.singleton_mem (3 : Fin 4))
  have hτfac : τ ∈ facets K' := by
    rw [facets_eq_filter_card hK', Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hτK', hτcard⟩
  rw [heq] at hτfac
  have hpos : 0 < vertexDegree ambientComplexTarget 3 := by
    rw [vertexDegree_eq_card_filter]
    exact Finset.card_pos.mpr ⟨τ, Finset.mem_filter.mpr
      ⟨hτfac, Finset.singleton_subset_iff.mp h3τ⟩⟩
  have hzero : vertexDegree ambientComplexTarget 3 = 0 := by decide
  omega

end Papers.arxiv_2608_15358
