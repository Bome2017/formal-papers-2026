module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyavrat Deshpande, Gargi Lather,
   "Spectral properties of the resistance Laplacian with applications to data clustering and
   anomaly detection", arXiv:2609.04768, https://arxiv.org/abs/2609.04768. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.KnotTheory.TristramLevine.Nullity
public import Mathlib.Basic.Real.Sign
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2609_04768.DeviationSpectrum

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FinCases

/-!
# Inertia and Indefiniteness of the Resistance Deviation Operator

Formalizes the inertia and definiteness theory of the resistance deviation operator `T` on finite
graphs from `arXiv:2609.04768v1`, including the sign determination of the central secular
eigenvalue `λ_*` between the largest negative and smallest positive resistance deviations, the
complete four-regime inertia classification of `T`, the characterization of indefiniteness and
semidefiniteness of `T` on connected graphs, and concrete graph witnesses realizing every inertia
regime, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_04768.matrixInertia`,
  `Papers.arxiv_2609_04768.posDeviationCount`,
  `Papers.arxiv_2609_04768.negDeviationCount`:
  inertia triple `(e_+, e_-, e_0)` of a real Hermitian matrix and counts `n_+`, `n_-` of positive
  and negative resistance deviations, with strict positivity when `Δ ≠ 0`.
- `Papers.arxiv_2609_04768.maxNegDeviation`,
  `Papers.arxiv_2609_04768.minPosDeviation`,
  `Papers.arxiv_2609_04768.centralSecularEigenvalue`,
  `Papers.arxiv_2609_04768.sign_centralSecularEigenvalue`:
  largest negative and smallest positive resistance deviations when `0` is not a deviation, the
  unique eigenvalue `λ_*` of `T|_{1⊥}` in `(maxNegDeviation, minPosDeviation)`, and the sign law
  `sgn(λ_*) = -sgn(f(0)) = -sgn(∑ δ_i⁻¹)`.
- `Papers.arxiv_2609_04768.matrixInertia_resistanceDeviationOp_of_no_zero_of_neg`,
  `Papers.arxiv_2609_04768.matrixInertia_resistanceDeviationOp_of_no_zero_of_pos`,
  `Papers.arxiv_2609_04768.matrixInertia_resistanceDeviationOp_of_no_zero_of_eq_zero`,
  `Papers.arxiv_2609_04768.matrixInertia_resistanceDeviationOp_of_exists_zero`:
  complete inertia classification of `T` across all four regimes.
- `Papers.arxiv_2609_04768.IsSemidefinite`,
  `Papers.arxiv_2609_04768.IsIndefinite`,
  `Papers.arxiv_2609_04768.isIndefinite_resistanceDeviationOp_iff`,
  `Papers.arxiv_2609_04768.isSemidefinite_resistanceDeviationOp_iff`:
  semidefiniteness and indefiniteness of symmetric matrices and equivalence `T` is indefinite iff
  `Δ ≠ 0` (semidefinite iff `Δ = 0`) on connected graphs.
- `Papers.arxiv_2609_04768.pawGraph`,
  `Papers.arxiv_2609_04768.triangleBridgeStarGraph`:
  intended-domain connected graph witnesses realizing every inertia and definiteness regime.

## Source correspondence

`29aug.tex` (`arXiv:2609.04768v1`), Section 2.1, lines 901–1027:
Lemma 2.7 (`sign lemma`), Theorem 2.8 (`inertia of T`), and Corollary 2.9 (`indefiniteness`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04768

open Matrix SimpleGraph
open scoped Finset

/-! ### 1. Canonical Inertia Triple and Resistance Deviation Sign Counts -/

section InertiaAndCounts

/-- The inertia triple `In(A) = (e_+, e_-, e_0)` of a real Hermitian matrix `A`, consisting of its
positive inertia index, negative inertia index, and nullity. -/
noncomputable def matrixInertia {V : Type*} [Fintype V] {A : Matrix V V ℝ}
    (hA : A.IsHermitian) : ℕ × ℕ × ℕ :=
  (hA.posInertia, hA.negInertia, A.nullity)

theorem matrixInertia_def {V : Type*} [Fintype V] {A : Matrix V V ℝ}
    (hA : A.IsHermitian) :
    matrixInertia hA = (hA.posInertia, hA.negInertia, A.nullity) := by rfl

/-- Eigenvalue-counting characterization of `matrixInertia`: `(e_+, e_-, e_0)` counts strictly
positive, strictly negative, and zero eigenvalues of `A`. -/
theorem matrixInertia_eq_counts {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.IsHermitian) :
    matrixInertia hA =
      (#{i : V | 0 < hA.eigenvalues i},
        #{i : V | hA.eigenvalues i < 0},
        #{i : V | hA.eigenvalues i = 0}) := by
  rw [matrixInertia_def, hA.posInertia_def, hA.negInertia_def, ← hA.card_eigenvalues_eq_zero]

/-- Inertia of the zero matrix on `V`: `(0, 0, |V|)`. -/
theorem matrixInertia_zero (V : Type*) [Fintype V] :
    matrixInertia (Matrix.isHermitian_zero : (0 : Matrix V V ℝ).IsHermitian) =
      (0, 0, Fintype.card V) := by
  rw [matrixInertia_def, Matrix.IsHermitian.posInertia_zero,
    Matrix.IsHermitian.negInertia_zero, Matrix.nullity_zero]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Number `n_+` of vertices with strictly positive resistance deviation (`δ_i > 0`). -/
noncomputable def posDeviationCount (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  #{i : V | 0 < resistanceDeviation G i}

theorem posDeviationCount_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    posDeviationCount G = #{i : V | 0 < resistanceDeviation G i} := by rfl

/-- Number `n_-` of vertices with strictly negative resistance deviation (`δ_i < 0`). -/
noncomputable def negDeviationCount (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  #{i : V | resistanceDeviation G i < 0}

theorem negDeviationCount_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    negDeviationCount G = #{i : V | resistanceDeviation G i < 0} := by rfl

/-- Partition of `|V|` into positive, negative, and zero resistance deviation counts. -/
theorem posDeviationCount_add_negDeviationCount_add_zero
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    posDeviationCount G + negDeviationCount G +
        #{i : V | resistanceDeviation G i = 0} = Fintype.card V := by
  rw [posDeviationCount_def, negDeviationCount_def, Finset.card_filter, Finset.card_filter,
    Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have h1 : ∀ i : V,
      (if 0 < resistanceDeviation G i then 1 else 0) +
        (if resistanceDeviation G i < 0 then 1 else 0) +
        (if resistanceDeviation G i = 0 then 1 else 0) = 1 := fun i ↦ by
    rcases lt_trichotomy (resistanceDeviation G i) 0 with hlt | heq | hgt
    · simp [hlt, asymm hlt, hlt.ne]
    · simp [heq]
    · simp [hgt, asymm hgt, hgt.ne']
  simp [h1]

/-- Whenever every vertex has nonzero resistance deviation on a nonempty graph, `Δ ≠ 0`. -/
theorem resistanceDeviationMatrix_ne_zero_of_forall_ne_zero [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h0 : ∀ i : V, resistanceDeviation G i ≠ 0) :
    resistanceDeviationMatrix G ≠ 0 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  intro hΔ
  have hv := congrFun (congrFun hΔ v₀) v₀
  rw [resistanceDeviationMatrix_apply_self, Matrix.zero_apply] at hv
  exact h0 v₀ hv

/-- When `Δ ≠ 0` on a nonempty graph, there is at least one positive resistance deviation
(`0 < n_+`). -/
theorem posDeviationCount_pos_of_ne_zero [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hΔ : resistanceDeviationMatrix G ≠ 0) :
    0 < posDeviationCount G := by
  rw [posDeviationCount_def, Finset.card_pos]
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hle : ∀ i : V, 0 ≤ -resistanceDeviation G i := fun i ↦ by
    have hi : i ∉ ({j : V | 0 < resistanceDeviation G j} : Finset V) := by simp [hemp]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    linarith
  have hsum : ∑ i : V, -resistanceDeviation G i = 0 := by
    rw [Finset.sum_neg_distrib, sum_resistanceDeviation, neg_zero]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hle i).mp hsum
  apply hΔ
  rw [resistanceDeviationMatrix_eq_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    have hi0 : resistanceDeviation G i = 0 := neg_eq_zero.mp (hall i (Finset.mem_univ i))
    simp [hi0]
  · simp [hij]

/-- When `Δ ≠ 0` on a nonempty graph, there is at least one negative resistance deviation
(`0 < n_-`). -/
theorem negDeviationCount_pos_of_ne_zero [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hΔ : resistanceDeviationMatrix G ≠ 0) :
    0 < negDeviationCount G := by
  rw [negDeviationCount_def, Finset.card_pos]
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hge : ∀ i : V, 0 ≤ resistanceDeviation G i := fun i ↦ by
    have hi : i ∉ ({j : V | resistanceDeviation G j < 0} : Finset V) := by simp [hemp]
    simpa using hi
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hge i).mp
    (sum_resistanceDeviation G)
  apply hΔ
  rw [resistanceDeviationMatrix_eq_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [hall i (Finset.mem_univ i)]
  · simp [hij]

end InertiaAndCounts

/-! ### 2. Sign of the Central Secular Eigenvalue -/

section SignLemma

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- When `0` is not a resistance deviation on a nonempty graph, the set of negative resistance
deviation values is nonempty. -/
theorem negDeviationImage_nonempty [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h0 : ∀ i : V, resistanceDeviation G i ≠ 0) :
    ((Finset.univ.filter fun i : V ↦ resistanceDeviation G i < 0).image
      (resistanceDeviation G)).Nonempty :=
  (Finset.card_pos.mp
    (negDeviationCount_pos_of_ne_zero
      (resistanceDeviationMatrix_ne_zero_of_forall_ne_zero h0))).image _

/-- When `0` is not a resistance deviation on a nonempty graph, the set of positive resistance
deviation values is nonempty. -/
theorem posDeviationImage_nonempty [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h0 : ∀ i : V, resistanceDeviation G i ≠ 0) :
    ((Finset.univ.filter fun i : V ↦ 0 < resistanceDeviation G i).image
      (resistanceDeviation G)).Nonempty :=
  (Finset.card_pos.mp
    (posDeviationCount_pos_of_ne_zero
      (resistanceDeviationMatrix_ne_zero_of_forall_ne_zero h0))).image _

/-- The largest negative resistance deviation `max {δ_i : δ_i < 0}` when `0` does not occur as a
resistance deviation. -/
noncomputable def maxNegDeviation [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h0 : ∀ i : V, resistanceDeviation G i ≠ 0) : ℝ :=
  ((Finset.univ.filter fun i : V ↦ resistanceDeviation G i < 0).image
    (resistanceDeviation G)).max' (negDeviationImage_nonempty G h0)

theorem maxNegDeviation_def [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h0 : ∀ i : V, resistanceDeviation G i ≠ 0) :
    maxNegDeviation G h0 =
      ((Finset.univ.filter fun i : V ↦ resistanceDeviation G i < 0).image
        (resistanceDeviation G)).max' (negDeviationImage_nonempty G h0) := by rfl

/-- The smallest positive resistance deviation `min {δ_i : 0 < δ_i}` when `0` does not occur as a
resistance deviation. -/
noncomputable def minPosDeviation [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h0 : ∀ i : V, resistanceDeviation G i ≠ 0) : ℝ :=
  ((Finset.univ.filter fun i : V ↦ 0 < resistanceDeviation G i).image
    (resistanceDeviation G)).min' (posDeviationImage_nonempty G h0)

theorem minPosDeviation_def [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h0 : ∀ i : V, resistanceDeviation G i ≠ 0) :
    minPosDeviation G h0 =
      ((Finset.univ.filter fun i : V ↦ 0 < resistanceDeviation G i).image
        (resistanceDeviation G)).min' (posDeviationImage_nonempty G h0) := by rfl

/-- `maxNegDeviation G h0` is strictly negative. -/
theorem maxNegDeviation_neg [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h0 : ∀ i : V, resistanceDeviation G i ≠ 0) :
    maxNegDeviation G h0 < 0 := by
  have hmem := Finset.max'_mem _ (negDeviationImage_nonempty G h0)
  rw [Finset.mem_image] at hmem
  obtain ⟨i, hi, heq⟩ := hmem
  rw [Finset.mem_filter] at hi
  rw [maxNegDeviation_def, ← heq]
  exact hi.2

/-- `minPosDeviation G h0` is strictly positive. -/
theorem minPosDeviation_pos [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h0 : ∀ i : V, resistanceDeviation G i ≠ 0) :
    0 < minPosDeviation G h0 := by
  have hmem := Finset.min'_mem _ (posDeviationImage_nonempty G h0)
  rw [Finset.mem_image] at hmem
  obtain ⟨i, hi, heq⟩ := hmem
  rw [Finset.mem_filter] at hi
  rw [minPosDeviation_def, ← heq]
  exact hi.2

/-- Every negative vertex deviation is at most `maxNegDeviation G h0`. -/
theorem le_maxNegDeviation [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h0 : ∀ i : V, resistanceDeviation G i ≠ 0) {i : V}
    (hi : resistanceDeviation G i < 0) :
    resistanceDeviation G i ≤ maxNegDeviation G h0 :=
  Finset.le_max' _ _
    (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩)

/-- Every positive vertex deviation is at least `minPosDeviation G h0`. -/
theorem minPosDeviation_le [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h0 : ∀ i : V, resistanceDeviation G i ≠ 0) {i : V}
    (hi : 0 < resistanceDeviation G i) :
    minPosDeviation G h0 ≤ resistanceDeviation G i :=
  Finset.min'_le _ _
    (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩)

/-- When `0` is not a resistance deviation, there is a unique consecutive pair `(α_r, α_{r+1})`
of distinct deviations equal to `(maxNegDeviation G h0, minPosDeviation G h0)`. -/
theorem existsUnique_centralInterval_index [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h0 : ∀ i : V, resistanceDeviation G i ≠ 0) :
    ∃! r : Fin (numDistinctDeviations G - 1),
      distinctDeviation G ⟨r.1, by omega⟩ = maxNegDeviation G h0 ∧
        distinctDeviation G ⟨r.1 + 1, by omega⟩ = minPosDeviation G h0 := by
  obtain ⟨jNeg, hjNeg_mem, hjNeg_eq⟩ :=
    Finset.mem_image.mp (Finset.max'_mem _ (negDeviationImage_nonempty G h0))
  obtain ⟨jPos, hjPos_mem, hjPos_eq⟩ :=
    Finset.mem_image.mp (Finset.min'_mem _ (posDeviationImage_nonempty G h0))
  obtain ⟨iNeg, hiNeg⟩ := exists_distinctDeviation_eq G jNeg
  obtain ⟨iPos, hiPos⟩ := exists_distinctDeviation_eq G jPos
  have hαNeg : distinctDeviation G iNeg = maxNegDeviation G h0 :=
    hiNeg.trans (hjNeg_eq.trans (maxNegDeviation_def G h0).symm)
  have hαPos : distinctDeviation G iPos = minPosDeviation G h0 :=
    hiPos.trans (hjPos_eq.trans (minPosDeviation_def G h0).symm)
  have hlt : iNeg < iPos := (strictMono_distinctDeviation G).lt_iff_lt.mp <| by
    rw [hαNeg, hαPos]
    exact lt_trans (maxNegDeviation_neg G h0) (minPosDeviation_pos G h0)
  have hsucc : iPos.1 = iNeg.1 + 1 := by
    by_contra hne
    have hgt : iNeg.1 + 1 < iPos.1 := by omega
    let m : Fin (numDistinctDeviations G) := ⟨iNeg.1 + 1, lt_trans hgt iPos.2⟩
    have hm1 : maxNegDeviation G h0 < distinctDeviation G m := by
      rw [← hαNeg]
      exact strictMono_distinctDeviation G (Nat.lt_succ_self iNeg.1 : iNeg < m)
    have hm2 : distinctDeviation G m < minPosDeviation G h0 := by
      rw [← hαPos]
      exact strictMono_distinctDeviation G (hgt : m < iPos)
    obtain ⟨j, hj⟩ := mem_distinctDeviationFinset_iff.mp
      (distinctDeviation_mem_distinctDeviationFinset G m)
    rcases lt_or_gt_of_ne (h0 j) with hj_neg | hj_pos
    · linarith [le_maxNegDeviation h0 hj_neg, hj]
    · linarith [minPosDeviation_le h0 hj_pos, hj]
  let r : Fin (numDistinctDeviations G - 1) := ⟨iNeg.1, by omega⟩
  refine ⟨r, ⟨hαNeg, ?_⟩, fun s ⟨hs1, _⟩ ↦ ?_⟩
  · have heq : (⟨r.1 + 1, by omega⟩ : Fin (numDistinctDeviations G)) = iPos :=
      Fin.ext hsucc.symm
    rw [heq, hαPos]
  · have hinj := injective_distinctDeviation G (hs1.trans hαNeg.symm)
    have hval : s.1 = iNeg.1 := congrArg Fin.val hinj
    exact Fin.ext hval

/-- Index `r` of the central interval `(α_r, α_{r+1}) = (maxNegDeviation, minPosDeviation)`
straddling `0`. -/
noncomputable def centralIntervalIndex [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h0 : ∀ i : V, resistanceDeviation G i ≠ 0) :
    Fin (numDistinctDeviations G - 1) :=
  (existsUnique_centralInterval_index G h0).exists.choose

/-- Left endpoint of the central interval equals `maxNegDeviation G h0`. -/
theorem distinctDeviation_centralIntervalIndex_left [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h0 : ∀ i : V, resistanceDeviation G i ≠ 0) :
    distinctDeviation G ⟨(centralIntervalIndex G h0).1, by omega⟩ = maxNegDeviation G h0 :=
  (existsUnique_centralInterval_index G h0).exists.choose_spec.1

/-- Right endpoint of the central interval equals `minPosDeviation G h0`. -/
theorem distinctDeviation_centralIntervalIndex_right [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h0 : ∀ i : V, resistanceDeviation G i ≠ 0) :
    distinctDeviation G ⟨(centralIntervalIndex G h0).1 + 1, by omega⟩ = minPosDeviation G h0 :=
  (existsUnique_centralInterval_index G h0).exists.choose_spec.2

/-- When `0` is not a resistance deviation, there exists a unique eigenvalue `λ_*` of `T|_{1⊥}`
lying strictly between `maxNegDeviation G h0` and `minPosDeviation G h0`. -/
theorem existsUnique_centralSecularEigenvalue [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h0 : ∀ i : V, resistanceDeviation G i ≠ 0) :
    ∃! lamStar : ℝ,
      lamStar ∈ Set.Ioo (maxNegDeviation G h0) (minPosDeviation G h0) ∧
        ∃ x ∈ oneOrthogonal V, x ≠ 0 ∧ resistanceDeviationOp G *ᵥ x = lamStar • x := by
  let r := centralIntervalIndex G h0
  have hIoo : Set.Ioo (maxNegDeviation G h0) (minPosDeviation G h0) =
      Set.Ioo (distinctDeviation G ⟨r.1, by omega⟩)
        (distinctDeviation G ⟨r.1 + 1, by omega⟩) := by
    rw [distinctDeviation_centralIntervalIndex_left G h0,
      distinctDeviation_centralIntervalIndex_right G h0]
  have hiff : ∀ lam : ℝ,
      (lam ∈ Set.Ioo (maxNegDeviation G h0) (minPosDeviation G h0) ∧
          ∃ x ∈ oneOrthogonal V, x ≠ 0 ∧ resistanceDeviationOp G *ᵥ x = lam • x) ↔
        lam ∈ Set.Ioo (distinctDeviation G ⟨r.1, by omega⟩)
            (distinctDeviation G ⟨r.1 + 1, by omega⟩) ∧
          deviationSecularFun G lam = 0 := fun lam ↦ by
    rw [hIoo]
    refine and_congr_right fun hlam ↦ ?_
    exact exists_eigenvector_oneOrthogonal_of_not_mem_iff
      (resistanceDeviation_ne_of_mem_Ioo r hlam)
  simpa only [hiff] using existsUnique_deviationSecularFun_root_Ioo G r

/-- The unique eigenvalue `λ_*` of `T|_{1⊥}` in `(maxNegDeviation G h0, minPosDeviation G h0)`
when `0` does not occur as a resistance deviation. -/
noncomputable def centralSecularEigenvalue [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h0 : ∀ i : V, resistanceDeviation G i ≠ 0) : ℝ :=
  (existsUnique_centralSecularEigenvalue G h0).exists.choose

/-- `centralSecularEigenvalue G h0` lies in `(maxNegDeviation G h0, minPosDeviation G h0)`. -/
theorem centralSecularEigenvalue_mem_Ioo [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h0 : ∀ i : V, resistanceDeviation G i ≠ 0) :
    centralSecularEigenvalue G h0 ∈ Set.Ioo (maxNegDeviation G h0) (minPosDeviation G h0) :=
  (existsUnique_centralSecularEigenvalue G h0).exists.choose_spec.1

/-- `centralSecularEigenvalue G h0` admits a nonzero eigenvector of `T` in `oneOrthogonal V`. -/
theorem exists_eigenvector_centralSecularEigenvalue [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h0 : ∀ i : V, resistanceDeviation G i ≠ 0) :
    ∃ x ∈ oneOrthogonal V, x ≠ 0 ∧
      resistanceDeviationOp G *ᵥ x = centralSecularEigenvalue G h0 • x :=
  (existsUnique_centralSecularEigenvalue G h0).exists.choose_spec.2

/-- Identification of `centralSecularEigenvalue G h0` with
`secularRoot G (centralIntervalIndex G h0)`. -/
theorem centralSecularEigenvalue_eq_secularRoot [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h0 : ∀ i : V, resistanceDeviation G i ≠ 0) :
    centralSecularEigenvalue G h0 = secularRoot G (centralIntervalIndex G h0) := by
  let r := centralIntervalIndex G h0
  have hmem : centralSecularEigenvalue G h0 ∈
      Set.Ioo (distinctDeviation G ⟨r.1, by omega⟩)
        (distinctDeviation G ⟨r.1 + 1, by omega⟩) := by
    rw [distinctDeviation_centralIntervalIndex_left G h0,
      distinctDeviation_centralIntervalIndex_right G h0]
    exact centralSecularEigenvalue_mem_Ioo G h0
  have hf : deviationSecularFun G (centralSecularEigenvalue G h0) = 0 :=
    (exists_eigenvector_oneOrthogonal_of_not_mem_iff
      (resistanceDeviation_ne_of_mem_Ioo r hmem)).mp
      (exists_eigenvector_centralSecularEigenvalue G h0)
  exact ((secularRoot_eq_iff r).mpr ⟨hmem, hf⟩).symm

/-- `centralSecularEigenvalue G h0` is a root of `deviationSecularFun G`. -/
@[simp, grind =]
theorem deviationSecularFun_centralSecularEigenvalue [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h0 : ∀ i : V, resistanceDeviation G i ≠ 0) :
    deviationSecularFun G (centralSecularEigenvalue G h0) = 0 := by
  rw [centralSecularEigenvalue_eq_secularRoot, deviationSecularFun_secularRoot]

private lemma zero_mem_centralInterval [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h0 : ∀ i : V, resistanceDeviation G i ≠ 0) :
    (0 : ℝ) ∈ Set.Ioo
      (distinctDeviation G ⟨(centralIntervalIndex G h0).1, by omega⟩)
      (distinctDeviation G ⟨(centralIntervalIndex G h0).1 + 1, by omega⟩) := by
  rw [distinctDeviation_centralIntervalIndex_left G h0,
    distinctDeviation_centralIntervalIndex_right G h0]
  exact ⟨maxNegDeviation_neg G h0, minPosDeviation_pos G h0⟩

private lemma centralSecularEigenvalue_mem_centralInterval [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h0 : ∀ i : V, resistanceDeviation G i ≠ 0) :
    centralSecularEigenvalue G h0 ∈ Set.Ioo
      (distinctDeviation G ⟨(centralIntervalIndex G h0).1, by omega⟩)
      (distinctDeviation G ⟨(centralIntervalIndex G h0).1 + 1, by omega⟩) := by
  rw [centralSecularEigenvalue_eq_secularRoot]
  exact secularRoot_mem_Ioo G (centralIntervalIndex G h0)

/-- Positivity criterion for `λ_*`: `0 < λ_*` iff `f(0) < 0`. -/
theorem centralSecularEigenvalue_pos_iff [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h0 : ∀ i : V, resistanceDeviation G i ≠ 0) :
    0 < centralSecularEigenvalue G h0 ↔ deviationSecularFun G 0 < 0 := by
  rw [← (strictMonoOn_deviationSecularFun_Ioo G (centralIntervalIndex G h0)).lt_iff_lt
    (zero_mem_centralInterval G h0) (centralSecularEigenvalue_mem_centralInterval G h0),
    deviationSecularFun_centralSecularEigenvalue]

/-- Negativity criterion for `λ_*`: `λ_* < 0` iff `0 < f(0)`. -/
theorem centralSecularEigenvalue_neg_iff [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h0 : ∀ i : V, resistanceDeviation G i ≠ 0) :
    centralSecularEigenvalue G h0 < 0 ↔ 0 < deviationSecularFun G 0 := by
  rw [← (strictMonoOn_deviationSecularFun_Ioo G (centralIntervalIndex G h0)).lt_iff_lt
    (centralSecularEigenvalue_mem_centralInterval G h0) (zero_mem_centralInterval G h0),
    deviationSecularFun_centralSecularEigenvalue]

/-- Vanishing criterion for `λ_*`: `λ_* = 0` iff `f(0) = 0`. -/
theorem centralSecularEigenvalue_eq_zero_iff [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h0 : ∀ i : V, resistanceDeviation G i ≠ 0) :
    centralSecularEigenvalue G h0 = 0 ↔ deviationSecularFun G 0 = 0 :=
  ⟨fun h ↦ h ▸ deviationSecularFun_centralSecularEigenvalue G h0,
    fun hf0 ↦ (strictMonoOn_deviationSecularFun_Ioo G (centralIntervalIndex G h0)).injOn
      (centralSecularEigenvalue_mem_centralInterval G h0) (zero_mem_centralInterval G h0)
      ((deviationSecularFun_centralSecularEigenvalue G h0).trans hf0.symm)⟩

/-- **Sign law for the central secular eigenvalue `λ_*`**: when `0` does not occur as a resistance
deviation, `sgn(λ_*) = -sgn(f(0)) = -sgn(∑ i, δ_i⁻¹)`. -/
theorem sign_centralSecularEigenvalue [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h0 : ∀ i : V, resistanceDeviation G i ≠ 0) :
    Real.sign (centralSecularEigenvalue G h0) = -Real.sign (deviationSecularFun G 0) ∧
      -Real.sign (deviationSecularFun G 0) =
        -Real.sign (∑ i : V, (resistanceDeviation G i)⁻¹) := by
  refine ⟨?_, by rw [deviationSecularFun_zero_eq]⟩
  rcases lt_trichotomy (deviationSecularFun G 0) 0 with hneg | hzero | hpos
  · have hlam := (centralSecularEigenvalue_pos_iff G h0).mpr hneg
    rw [Real.sign_of_pos hlam, Real.sign_of_neg hneg, neg_neg]
  · have hlam := (centralSecularEigenvalue_eq_zero_iff G h0).mpr hzero
    rw [hlam, hzero, Real.sign_zero, neg_zero]
  · have hlam := (centralSecularEigenvalue_neg_iff G h0).mpr hpos
    rw [Real.sign_of_neg hlam, Real.sign_of_pos hpos]

end SignLemma

/-! ### 3. Complete Inertia Classification of the Resistance Deviation Operator -/

section InertiaClassification

private lemma card_fin_lt_of_le {n m : ℕ} (hm : m ≤ n) :
    #{x : Fin n | x.1 < m} = m := by
  have heq : ({x : Fin n | x.1 < m} : Finset (Fin n)) = Finset.univ.image (Fin.castLE hm) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hx ↦ ⟨⟨x.1, hx⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [heq, Finset.card_image_of_injective _ (Fin.castLE_injective hm),
    Finset.card_univ, Fintype.card_fin]

private lemma card_fin_ge_of_le {n m : ℕ} (hm : m ≤ n) :
    #{x : Fin n | m ≤ x.1} = n - m := by
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun x : Fin n ↦ x.1 < m)
  have hnot : #{x : Fin n | ¬ x.1 < m} = #{x : Fin n | m ≤ x.1} := by
    congr 1; ext x; simp
  rw [card_fin_lt_of_le hm, hnot, Finset.card_univ, Fintype.card_fin] at hpart
  omega

private lemma card_filter_eq_countP_map {α : Type*} [Fintype α]
    (p : ℝ → Prop) [DecidablePred p] (f : α → ℝ) :
    #{a : α | p (f a)} = Multiset.countP p (Multiset.map f Finset.univ.val) := by
  rw [Multiset.countP_map, Finset.card_def, Finset.filter_val]

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma card_eigenvalues_resistanceDeviationOp [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ → Prop) [DecidablePred p] :
    #{v : V | p ((isHermitian_resistanceDeviationOp G).eigenvalues v)} =
      (if p 0 then 1 else 0) +
        (∑ i : Fin (numDistinctDeviations G),
          if p (distinctDeviation G i) then
            deviationMultiplicity G (distinctDeviation G i) - 1
          else 0) +
        #{r : Fin (numDistinctDeviations G - 1) | p (secularRoot G r)} := by
  have hc0 : Multiset.countP p {0} = if p 0 then 1 else 0 := by
    rw [Multiset.countP_eq_card_filter, Multiset.filter_singleton]
    split_ifs <;> simp
  have hcrep : ∀ (m : ℕ) (a : ℝ),
      (Multiset.filter p (Multiset.replicate m a)).card = if p a then m else 0 := fun m a ↦ by
    rw [← Multiset.countP_eq_card_filter]
    by_cases hp : p a
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h,
        Multiset.countP_eq_card.mpr fun x hx ↦ (Multiset.eq_of_mem_replicate hx) ▸ hp,
        Multiset.card_replicate]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp,
        Multiset.countP_eq_zero.mpr fun x hx ↦ (Multiset.eq_of_mem_replicate hx) ▸ hp]
  rw [card_filter_eq_countP_map p (isHermitian_resistanceDeviationOp G).eigenvalues,
    eigenvalues_resistanceDeviationOp_multiset G,
    Multiset.countP_add, Multiset.countP_add, hc0,
    ← card_filter_eq_countP_map p (secularRoot G),
    Multiset.countP_eq_card_filter, Multiset.filter_bind, Multiset.card_bind]
  congr 2
  rw [Finset.sum_eq_multiset_sum]
  congr 1
  refine Multiset.map_congr rfl fun i _ ↦ ?_
  rw [Function.comp_apply, hcrep]

private lemma sum_multiplicity_sub_one_add_card_distinct
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ → Prop) [DecidablePred p] :
    (∑ i : Fin (numDistinctDeviations G),
        if p (distinctDeviation G i) then
          deviationMultiplicity G (distinctDeviation G i) - 1
        else 0) +
      #{i : Fin (numDistinctDeviations G) | p (distinctDeviation G i)} =
      #{v : V | p (resistanceDeviation G v)} := by
  have huniv : (Finset.univ : Finset V) =
      Finset.univ.biUnion fun i : Fin (numDistinctDeviations G) ↦
        deviationLevelSet G (distinctDeviation G i) := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_biUnion, mem_deviationLevelSet_iff, true_and, true_iff]
    obtain ⟨i, hi⟩ := exists_distinctDeviation_eq G v
    exact ⟨i, hi.symm⟩
  have hdisj : ((Finset.univ : Finset (Fin (numDistinctDeviations G))) : Set _).PairwiseDisjoint
      fun i ↦ (deviationLevelSet G (distinctDeviation G i)).filter
        (fun v ↦ p (resistanceDeviation G v)) :=
    fun _ _ _ _ hij ↦ (disjoint_deviationLevelSet ((injective_distinctDeviation G).ne hij)).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hrhs : #{v : V | p (resistanceDeviation G v)} =
      ∑ i : Fin (numDistinctDeviations G),
        if p (distinctDeviation G i) then
          deviationMultiplicity G (distinctDeviation G i)
        else 0 := by
    rw [huniv, Finset.filter_biUnion, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hp : p (distinctDeviation G i)
    · have hfilt : (deviationLevelSet G (distinctDeviation G i)).filter
          (fun v ↦ p (resistanceDeviation G v)) =
          deviationLevelSet G (distinctDeviation G i) :=
        Finset.filter_true_of_mem fun v hv ↦ (mem_deviationLevelSet_iff.mp hv).symm ▸ hp
      simp only [hp, ↓reduceIte, hfilt, deviationMultiplicity_def]
    · have hfilt : (deviationLevelSet G (distinctDeviation G i)).filter
          (fun v ↦ p (resistanceDeviation G v)) = ∅ :=
        Finset.filter_false_of_mem fun v hv ↦ (mem_deviationLevelSet_iff.mp hv).symm ▸ hp
      simp only [hp, ↓reduceIte, hfilt, Finset.card_empty]
  rw [hrhs, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hp : p (distinctDeviation G i)
  · have hm := deviationMultiplicity_distinctDeviation_pos G i
    simp only [hp, ↓reduceIte]
    omega
  · simp [hp]

private lemma inertia_counts_of_no_zero [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h0 : ∀ i : V, resistanceDeviation G i ≠ 0) :
    matrixInertia (isHermitian_resistanceDeviationOp G) =
      ((posDeviationCount G - 1) +
          (if 0 < centralSecularEigenvalue G h0 then 1 else 0),
        (negDeviationCount G - 1) +
          (if centralSecularEigenvalue G h0 < 0 then 1 else 0),
        1 + (if centralSecularEigenvalue G h0 = 0 then 1 else 0)) := by
  let rStar := centralIntervalIndex G h0
  have hr_lt : rStar.1 + 1 ≤ numDistinctDeviations G - 1 := Nat.succ_le_of_lt rStar.2
  have hk_le : rStar.1 + 1 ≤ numDistinctDeviations G := by omega
  have hαL : distinctDeviation G ⟨rStar.1, by omega⟩ < 0 := by
    rw [distinctDeviation_centralIntervalIndex_left G h0]
    exact maxNegDeviation_neg G h0
  have hαR : 0 < distinctDeviation G ⟨rStar.1 + 1, by omega⟩ := by
    rw [distinctDeviation_centralIntervalIndex_right G h0]
    exact minPosDeviation_pos G h0
  have hcard_α_pos : #{i : Fin (numDistinctDeviations G) | 0 < distinctDeviation G i} =
      numDistinctDeviations G - (rStar.1 + 1) := by
    have heq : #{i : Fin (numDistinctDeviations G) | 0 < distinctDeviation G i} =
        #{i : Fin (numDistinctDeviations G) | rStar.1 + 1 ≤ i.1} := by
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hpos ↦ ?_, fun hge ↦
        lt_of_lt_of_le hαR ((strictMono_distinctDeviation G).monotone hge)⟩
      by_contra hlt
      have hle : i.1 ≤ rStar.1 := by omega
      linarith [(strictMono_distinctDeviation G).monotone hle
        (a := i) (b := ⟨rStar.1, by omega⟩)]
    rw [heq, card_fin_ge_of_le hk_le]
  have hcard_α_neg : #{i : Fin (numDistinctDeviations G) | distinctDeviation G i < 0} =
      rStar.1 + 1 := by
    have heq : #{i : Fin (numDistinctDeviations G) | distinctDeviation G i < 0} =
        #{i : Fin (numDistinctDeviations G) | i.1 < rStar.1 + 1} := by
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hneg ↦ ?_, fun hlt ↦
        lt_of_le_of_lt ((strictMono_distinctDeviation G).monotone
          (by omega : i.1 ≤ rStar.1)) hαL⟩
      by_contra hge
      have hle : rStar.1 + 1 ≤ i.1 := by omega
      linarith [(strictMono_distinctDeviation G).monotone hle
        (a := ⟨rStar.1 + 1, by omega⟩) (b := i)]
    rw [heq, card_fin_lt_of_le hk_le]
  have hsec_split : ∀ (p : ℝ → Prop) [DecidablePred p],
      #{r : Fin (numDistinctDeviations G - 1) | p (secularRoot G r)} =
        (if p (centralSecularEigenvalue G h0) then 1 else 0) +
          #((Finset.univ.erase rStar).filter fun r ↦ p (secularRoot G r)) := by
    intro p _
    rw [centralSecularEigenvalue_eq_secularRoot G h0, Finset.card_filter, Finset.card_filter,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ rStar)]
  have hsec_pos : #((Finset.univ.erase rStar).filter fun r ↦ 0 < secularRoot G r) =
      (numDistinctDeviations G - 1) - (rStar.1 + 1) := by
    have heq : #((Finset.univ.erase rStar).filter fun r ↦ 0 < secularRoot G r) =
        #{r : Fin (numDistinctDeviations G - 1) | rStar.1 + 1 ≤ r.1} := by
      congr 1; ext r
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      refine ⟨fun ⟨hne, hpos⟩ ↦ ?_, fun hge ↦ ⟨fun heq ↦ by subst heq; omega, ?_⟩⟩
      · by_contra hlt
        have hle : r.1 + 1 ≤ rStar.1 := by
          have : r.1 ≠ rStar.1 := fun h ↦ hne (Fin.ext h)
          omega
        have hα_le : distinctDeviation G ⟨r.1 + 1, by omega⟩ ≤
            distinctDeviation G ⟨rStar.1, by omega⟩ :=
          (strictMono_distinctDeviation G).monotone hle
        linarith [(secularRoot_mem_Ioo G r).2]
      · have hα_le : distinctDeviation G ⟨rStar.1 + 1, by omega⟩ ≤
            distinctDeviation G ⟨r.1, by omega⟩ :=
          (strictMono_distinctDeviation G).monotone hge
        linarith [(secularRoot_mem_Ioo G r).1]
    rw [heq, card_fin_ge_of_le hr_lt]
  have hsec_neg : #((Finset.univ.erase rStar).filter fun r ↦ secularRoot G r < 0) = rStar.1 := by
    have heq : #((Finset.univ.erase rStar).filter fun r ↦ secularRoot G r < 0) =
        #{r : Fin (numDistinctDeviations G - 1) | r.1 < rStar.1} := by
      congr 1; ext r
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      refine ⟨fun ⟨hne, hneg⟩ ↦ ?_, fun hlt ↦ ⟨fun heq ↦ by subst heq; omega, ?_⟩⟩
      · by_contra hge
        have hle : rStar.1 + 1 ≤ r.1 := by
          have : r.1 ≠ rStar.1 := fun h ↦ hne (Fin.ext h)
          omega
        have hα_le : distinctDeviation G ⟨rStar.1 + 1, by omega⟩ ≤
            distinctDeviation G ⟨r.1, by omega⟩ :=
          (strictMono_distinctDeviation G).monotone hle
        linarith [(secularRoot_mem_Ioo G r).1]
      · have hα_le : distinctDeviation G ⟨r.1 + 1, by omega⟩ ≤
            distinctDeviation G ⟨rStar.1, by omega⟩ :=
          (strictMono_distinctDeviation G).monotone (by omega : r.1 + 1 ≤ rStar.1)
        linarith [(secularRoot_mem_Ioo G r).2]
    rw [heq, card_fin_lt_of_le (by omega : rStar.1 ≤ numDistinctDeviations G - 1)]
  have hsec_zero : #((Finset.univ.erase rStar).filter fun r ↦ secularRoot G r = 0) = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r hr hzero
    have hne : r ≠ rStar := (Finset.mem_erase.mp hr).1
    rcases lt_or_gt_of_ne (fun h : r.1 = rStar.1 ↦ hne (Fin.ext h)) with hlt | hgt
    · have hα_le : distinctDeviation G ⟨r.1 + 1, by omega⟩ ≤
          distinctDeviation G ⟨rStar.1, by omega⟩ :=
        (strictMono_distinctDeviation G).monotone (by omega : r.1 + 1 ≤ rStar.1)
      linarith [(secularRoot_mem_Ioo G r).2]
    · have hα_le : distinctDeviation G ⟨rStar.1 + 1, by omega⟩ ≤
          distinctDeviation G ⟨r.1, by omega⟩ :=
        (strictMono_distinctDeviation G).monotone (by omega : rStar.1 + 1 ≤ r.1)
      linarith [(secularRoot_mem_Ioo G r).1]
  have hsum_pos := sum_multiplicity_sub_one_add_card_distinct G (0 < ·)
  have hsum_neg := sum_multiplicity_sub_one_add_card_distinct G (· < 0)
  have hsum_zero : (∑ i : Fin (numDistinctDeviations G),
      if distinctDeviation G i = 0 then
        deviationMultiplicity G (distinctDeviation G i) - 1
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    obtain ⟨j, hj⟩ := mem_distinctDeviationFinset_iff.mp
      (distinctDeviation_mem_distinctDeviationFinset G i)
    simp [← hj, h0 j]
  rw [hcard_α_pos, ← posDeviationCount_def] at hsum_pos
  rw [hcard_α_neg, ← negDeviationCount_def] at hsum_neg
  rw [matrixInertia_eq_counts,
    card_eigenvalues_resistanceDeviationOp G (0 < ·),
    card_eigenvalues_resistanceDeviationOp G (· < 0),
    card_eigenvalues_resistanceDeviationOp G (· = 0),
    hsec_split (0 < ·), hsec_split (· < 0), hsec_split (· = 0),
    hsec_pos, hsec_neg, hsec_zero, hsum_zero]
  simp only [lt_irrefl, ↓reduceIte, zero_add, add_zero]
  rw [Prod.mk.injEq, Prod.mk.injEq]
  refine ⟨by omega, by omega, rfl⟩

/-- **Inertia of `T` when `0` is not a deviation and `f(0) < 0`**:
`In(T) = (n_+, n_- - 1, 1)`. -/
theorem matrixInertia_resistanceDeviationOp_of_no_zero_of_neg [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h0 : ∀ i : V, resistanceDeviation G i ≠ 0)
    (hf : deviationSecularFun G 0 < 0) :
    matrixInertia (isHermitian_resistanceDeviationOp G) =
      (posDeviationCount G, negDeviationCount G - 1, 1) := by
  have hpos := (centralSecularEigenvalue_pos_iff G h0).mpr hf
  have hn_pos := posDeviationCount_pos_of_ne_zero
    (resistanceDeviationMatrix_ne_zero_of_forall_ne_zero h0)
  have hz : (if centralSecularEigenvalue G h0 = 0 then 1 else 0) = 0 :=
    ite_eq_right_iff.mpr fun h ↦ absurd h hpos.ne'
  rw [inertia_counts_of_no_zero h0, hz]
  simp only [hpos, asymm hpos, ↓reduceIte, add_zero]
  rw [Prod.mk.injEq, Prod.mk.injEq]
  exact ⟨by omega, rfl, rfl⟩

/-- **Inertia of `T` when `0` is not a deviation and `0 < f(0)`**:
`In(T) = (n_+ - 1, n_-, 1)`. -/
theorem matrixInertia_resistanceDeviationOp_of_no_zero_of_pos [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h0 : ∀ i : V, resistanceDeviation G i ≠ 0)
    (hf : 0 < deviationSecularFun G 0) :
    matrixInertia (isHermitian_resistanceDeviationOp G) =
      (posDeviationCount G - 1, negDeviationCount G, 1) := by
  have hneg := (centralSecularEigenvalue_neg_iff G h0).mpr hf
  have hn_neg := negDeviationCount_pos_of_ne_zero
    (resistanceDeviationMatrix_ne_zero_of_forall_ne_zero h0)
  have hz : (if centralSecularEigenvalue G h0 = 0 then 1 else 0) = 0 :=
    ite_eq_right_iff.mpr fun h ↦ absurd h hneg.ne
  rw [inertia_counts_of_no_zero h0, hz]
  simp only [hneg, asymm hneg, ↓reduceIte, add_zero]
  rw [Prod.mk.injEq, Prod.mk.injEq]
  exact ⟨rfl, by omega, rfl⟩

/-- **Inertia of `T` when `0` is not a deviation and `f(0) = 0`**:
`In(T) = (n_+ - 1, n_- - 1, 2)`. -/
theorem matrixInertia_resistanceDeviationOp_of_no_zero_of_eq_zero [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h0 : ∀ i : V, resistanceDeviation G i ≠ 0)
    (hf : deviationSecularFun G 0 = 0) :
    matrixInertia (isHermitian_resistanceDeviationOp G) =
      (posDeviationCount G - 1, negDeviationCount G - 1, 2) := by
  have hz := (centralSecularEigenvalue_eq_zero_iff G h0).mpr hf
  rw [inertia_counts_of_no_zero h0, hz]
  simp

/-- **Inertia of `T` when `0` occurs as a resistance deviation**:
`In(T) = (n_+, n_-, n_0)` where `n_0 = #{i : V | δ_i = 0}`. -/
theorem matrixInertia_resistanceDeviationOp_of_exists_zero [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h0 : ∃ i : V, resistanceDeviation G i = 0) :
    matrixInertia (isHermitian_resistanceDeviationOp G) =
      (posDeviationCount G, negDeviationCount G,
        #{i : V | resistanceDeviation G i = 0}) := by
  obtain ⟨j₀, hj₀⟩ := h0
  obtain ⟨i₀, hi₀_eq⟩ := exists_distinctDeviation_eq G j₀
  have hi₀ : distinctDeviation G i₀ = 0 := hi₀_eq.trans hj₀
  have hi₀_le : i₀.1 ≤ numDistinctDeviations G - 1 := Nat.le_sub_one_of_lt i₀.2
  have hcard_α_pos : #{i : Fin (numDistinctDeviations G) | 0 < distinctDeviation G i} =
      (numDistinctDeviations G - 1) - i₀.1 := by
    have heq : #{i : Fin (numDistinctDeviations G) | 0 < distinctDeviation G i} =
        #{i : Fin (numDistinctDeviations G) | i₀.1 + 1 ≤ i.1} := by
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hi₀, (strictMono_distinctDeviation G).lt_iff_lt, Fin.lt_def]
      omega
    rw [heq, card_fin_ge_of_le (Nat.succ_le_of_lt i₀.2)]
    omega
  have hcard_α_neg : #{i : Fin (numDistinctDeviations G) | distinctDeviation G i < 0} =
      i₀.1 := by
    have heq : #{i : Fin (numDistinctDeviations G) | distinctDeviation G i < 0} =
        #{i : Fin (numDistinctDeviations G) | i.1 < i₀.1} := by
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hi₀, (strictMono_distinctDeviation G).lt_iff_lt, Fin.lt_def]
    rw [heq, card_fin_lt_of_le (Nat.le_of_lt i₀.2)]
  have hcard_α_zero : #{i : Fin (numDistinctDeviations G) | distinctDeviation G i = 0} = 1 := by
    have heq : #{i : Fin (numDistinctDeviations G) | distinctDeviation G i = 0} =
        ({i₀} : Finset (Fin (numDistinctDeviations G))).card := by
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [← hi₀]
      exact (injective_distinctDeviation G).eq_iff
    rw [heq, Finset.card_singleton]
  have hsec_pos : #{r : Fin (numDistinctDeviations G - 1) | 0 < secularRoot G r} =
      (numDistinctDeviations G - 1) - i₀.1 := by
    have heq : #{r : Fin (numDistinctDeviations G - 1) | 0 < secularRoot G r} =
        #{r : Fin (numDistinctDeviations G - 1) | i₀.1 ≤ r.1} := by
      congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hpos ↦ ?_, fun hge ↦ ?_⟩
      · by_contra hlt
        have hα_le : distinctDeviation G ⟨r.1 + 1, by omega⟩ ≤ distinctDeviation G i₀ :=
          (strictMono_distinctDeviation G).monotone (by omega : r.1 + 1 ≤ i₀.1)
        linarith [(secularRoot_mem_Ioo G r).2]
      · have hα_le : distinctDeviation G i₀ ≤ distinctDeviation G ⟨r.1, by omega⟩ :=
          (strictMono_distinctDeviation G).monotone hge
        linarith [(secularRoot_mem_Ioo G r).1]
    rw [heq, card_fin_ge_of_le hi₀_le]
  have hsec_neg : #{r : Fin (numDistinctDeviations G - 1) | secularRoot G r < 0} = i₀.1 := by
    have heq : #{r : Fin (numDistinctDeviations G - 1) | secularRoot G r < 0} =
        #{r : Fin (numDistinctDeviations G - 1) | r.1 < i₀.1} := by
      congr 1; ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hneg ↦ ?_, fun hlt ↦ ?_⟩
      · by_contra hge
        have hα_le : distinctDeviation G i₀ ≤ distinctDeviation G ⟨r.1, by omega⟩ :=
          (strictMono_distinctDeviation G).monotone (by omega : i₀.1 ≤ r.1)
        linarith [(secularRoot_mem_Ioo G r).1]
      · have hα_le : distinctDeviation G ⟨r.1 + 1, by omega⟩ ≤ distinctDeviation G i₀ :=
          (strictMono_distinctDeviation G).monotone (by omega : r.1 + 1 ≤ i₀.1)
        linarith [(secularRoot_mem_Ioo G r).2]
    rw [heq, card_fin_lt_of_le hi₀_le]
  have hsec_zero : #{r : Fin (numDistinctDeviations G - 1) | secularRoot G r = 0} = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r _ hr0
    exact resistanceDeviation_ne_secularRoot G r j₀ (hj₀.trans hr0.symm)
  have hsum_pos := sum_multiplicity_sub_one_add_card_distinct G (0 < ·)
  have hsum_neg := sum_multiplicity_sub_one_add_card_distinct G (· < 0)
  have hsum_zero := sum_multiplicity_sub_one_add_card_distinct G (· = 0)
  have hzero_pos : 0 < #{v : V | resistanceDeviation G v = 0} :=
    Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
  rw [hcard_α_pos, ← posDeviationCount_def] at hsum_pos
  rw [hcard_α_neg, ← negDeviationCount_def] at hsum_neg
  rw [hcard_α_zero] at hsum_zero
  rw [matrixInertia_eq_counts,
    card_eigenvalues_resistanceDeviationOp G (0 < ·),
    card_eigenvalues_resistanceDeviationOp G (· < 0),
    card_eigenvalues_resistanceDeviationOp G (· = 0),
    hsec_pos, hsec_neg, hsec_zero]
  simp only [lt_irrefl, ↓reduceIte, zero_add, add_zero, Prod.mk.injEq]
  rw [hsum_pos, hsum_neg]
  exact ⟨rfl, rfl, by omega⟩

end InertiaClassification

/-! ### 4. Semidefiniteness and Indefiniteness of the Resistance Deviation Operator -/

section Indefiniteness

/-- A real square matrix `A` is **semidefinite** if either `A` or `-A` is positive semidefinite.
-/
def IsSemidefinite {V : Type*} (A : Matrix V V ℝ) : Prop :=
  A.PosSemidef ∨ (-A).PosSemidef

@[simp, grind =]
theorem isSemidefinite_iff {V : Type*} (A : Matrix V V ℝ) :
    IsSemidefinite A ↔ A.PosSemidef ∨ (-A).PosSemidef := by rfl

/-- A real square matrix `A` is **indefinite** if its quadratic form assumes both strictly
positive and strictly negative values. -/
def IsIndefinite {V : Type*} [Fintype V] (A : Matrix V V ℝ) : Prop :=
  (∃ x : V → ℝ, 0 < x ⬝ᵥ (A *ᵥ x)) ∧ ∃ y : V → ℝ, y ⬝ᵥ (A *ᵥ y) < 0

@[simp, grind =]
theorem isIndefinite_iff {V : Type*} [Fintype V] (A : Matrix V V ℝ) :
    IsIndefinite A ↔ (∃ x : V → ℝ, 0 < x ⬝ᵥ (A *ᵥ x)) ∧ ∃ y : V → ℝ, y ⬝ᵥ (A *ᵥ y) < 0 := by rfl

/-- For a real Hermitian matrix `A`, `IsIndefinite A` holds iff `¬ IsSemidefinite A`. -/
theorem isIndefinite_iff_not_isSemidefinite {V : Type*} [Fintype V] {A : Matrix V V ℝ}
    (hA : A.IsHermitian) :
    IsIndefinite A ↔ ¬ IsSemidefinite A := by
  have hpos : A.PosSemidef ↔ ∀ y : V → ℝ, 0 ≤ y ⬝ᵥ (A *ᵥ y) :=
    ⟨fun h y ↦ by simpa [star_trivial] using h.dotProduct_mulVec_nonneg y,
      fun h ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA
        (fun y ↦ by simpa [star_trivial] using h y)⟩
  have hneg : (-A).PosSemidef ↔ ∀ x : V → ℝ, x ⬝ᵥ (A *ᵥ x) ≤ 0 := by
    refine ⟨fun h x ↦ ?_, fun h ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA.neg fun x ↦ ?_⟩
    · have hx := h.dotProduct_mulVec_nonneg x
      simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg] at hx
      linarith
    · simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg]
      linarith [h x]
  rw [isIndefinite_iff, isSemidefinite_iff, not_or, hpos, hneg]
  push Not
  exact and_comm

/-- For a real Hermitian matrix `A`, `IsSemidefinite A` holds iff `e_+(A) = 0` or `e_-(A) = 0`. -/
theorem isSemidefinite_iff_posInertia_eq_zero_or_negInertia_eq_zero
    {V : Type*} [Fintype V] {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    IsSemidefinite A ↔ hA.posInertia = 0 ∨ hA.negInertia = 0 := by
  classical
  have hneg0 : ∀ {B : Matrix V V ℝ} (hB : B.IsHermitian),
      B.PosSemidef ↔ hB.negInertia = 0 := fun {B} hB ↦ by
    rw [hB.posSemidef_iff_eigenvalues_nonneg, hB.negInertia_def, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    simp only [Pi.le_def, Pi.zero_apply, Finset.mem_univ, forall_true_left, not_lt]
  rw [isSemidefinite_iff, hneg0 hA, hneg0 hA.neg, hA.negInertia_neg, or_comm]

/-- For a real Hermitian matrix `A`, `IsIndefinite A` holds iff `e_+(A) > 0` and `e_-(A) > 0`. -/
theorem isIndefinite_iff_posInertia_pos_and_negInertia_pos
    {V : Type*} [Fintype V] {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    IsIndefinite A ↔ 0 < hA.posInertia ∧ 0 < hA.negInertia := by
  rw [isIndefinite_iff_not_isSemidefinite hA,
    isSemidefinite_iff_posInertia_eq_zero_or_negInertia_eq_zero hA, not_or]
  omega

/-- **Semidefiniteness criterion for `T`**: on a connected graph `G`, the resistance deviation
operator `T` is semidefinite if and only if `Δ = 0`. -/
theorem isSemidefinite_resistanceDeviationOp_iff
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    IsSemidefinite (resistanceDeviationOp G) ↔ resistanceDeviationMatrix G = 0 := by
  have : Nonempty V := hG.nonempty
  refine ⟨fun hsemi ↦ ?_, fun hΔ ↦ ?_⟩
  · by_contra hΔ
    by_cases h0 : ∃ i : V, resistanceDeviation G i = 0
    · have hin := matrixInertia_resistanceDeviationOp_of_exists_zero h0
      rw [matrixInertia_def, Prod.mk.injEq, Prod.mk.injEq] at hin
      have hpos : 0 < (isHermitian_resistanceDeviationOp G).posInertia := by
        rw [hin.1]; exact posDeviationCount_pos_of_ne_zero hΔ
      have hneg : 0 < (isHermitian_resistanceDeviationOp G).negInertia := by
        rw [hin.2.1]; exact negDeviationCount_pos_of_ne_zero hΔ
      exact (isIndefinite_iff_not_isSemidefinite (isHermitian_resistanceDeviationOp G)).mp
        ((isIndefinite_iff_posInertia_pos_and_negInertia_pos
          (isHermitian_resistanceDeviationOp G)).mpr ⟨hpos, hneg⟩) hsemi
    · have hT_ne : resistanceDeviationOp G ≠ 0 :=
        (resistanceDeviationOp_eq_zero_iff_deviation_eq_zero hG).not.mpr hΔ
      rcases hsemi with hpsd | hnpsd
      · exact hT_ne (hpsd.trace_eq_zero_iff.mp (trace_resistanceDeviationOp G))
      · have htr : (-resistanceDeviationOp G).trace = 0 := by
          rw [Matrix.trace_neg, trace_resistanceDeviationOp, neg_zero]
        exact hT_ne (neg_eq_zero.mp (hnpsd.trace_eq_zero_iff.mp htr))
  · rw [(resistanceDeviationOp_eq_zero_iff_deviation_eq_zero hG).mpr hΔ]
    exact Or.inl Matrix.PosSemidef.zero

/-- **Indefiniteness criterion for `T`**: on a connected graph `G`, the resistance deviation
operator `T` is indefinite if and only if `Δ ≠ 0`. -/
theorem isIndefinite_resistanceDeviationOp_iff
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    IsIndefinite (resistanceDeviationOp G) ↔ resistanceDeviationMatrix G ≠ 0 := by
  rw [isIndefinite_iff_not_isSemidefinite (isHermitian_resistanceDeviationOp G),
    isSemidefinite_resistanceDeviationOp_iff hG]

end Indefiniteness

/-! ### 5. Concrete Connected Graph Witnesses Across All Inertia Regimes -/

section ConcreteWitnesses

private lemma eq_lapMatrix_pinv_of_symm_mul {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {M : Matrix V V ℝ}
    (hSymm : M.IsSymm) (hLM : G.lapMatrix ℝ * M = Matrix.centeringProj V)
    (hM1 : M *ᵥ (1 : V → ℝ) = 0) :
    (G.lapMatrix ℝ).pinv = M := by
  have hML : M * G.lapMatrix ℝ = Matrix.centeringProj V := by
    calc M * G.lapMatrix ℝ
        = ((G.lapMatrix ℝ)ᵀ * Mᵀ)ᵀ := (Matrix.transpose_mul _ _).symm
      _ = (G.lapMatrix ℝ * M)ᵀ := by rw [(G.isSymm_lapMatrix (R := ℝ)).eq, hSymm.eq]
      _ = Matrix.centeringProj V := by rw [hLM, (Matrix.isSymm_centeringProj V).eq]
  exact (eq_lapMatrix_pinv_of_centeringProj hG hSymm hLM hML hM1).symm

private lemma lapMatrix_real_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i j : Fin n) :
    G.lapMatrix ℝ i j = ((G.lapMatrix ℤ i j : ℤ) : ℝ) := by
  simp only [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, Int.cast_sub]
  congr 1 <;> split_ifs <;> simp

private lemma resistanceDeviation_eq_of_pinv {n : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {M : Matrix (Fin n) (Fin n) ℝ}
    (hpinv : (G.lapMatrix ℝ).pinv = M) (i : Fin n) :
    resistanceDeviation G i = M i i - (n : ℝ)⁻¹ * ∑ j : Fin n, M j j := by
  simp [resistanceDeviation_apply, resistanceCentrality_apply,
    avgResistanceCentrality_def, Matrix.trace, hpinv]

/-- `completeGraph (Fin 3)` is connected, satisfies `Δ = 0`, has `T` semidefinite, and has
inertia `(0, 0, 3)`. -/
theorem matrixInertia_completeGraph_three :
    (completeGraph (Fin 3)).Connected ∧
      resistanceDeviationMatrix (completeGraph (Fin 3)) = 0 ∧
      IsSemidefinite (resistanceDeviationOp (completeGraph (Fin 3))) ∧
      matrixInertia (isHermitian_resistanceDeviationOp (completeGraph (Fin 3))) = (0, 0, 3) := by
  have hconn : (completeGraph (Fin 3)).Connected :=
    ⟨fun u v ↦ if h : u = v then h ▸ Reachable.refl u else Adj.reachable h⟩
  let M : Matrix (Fin 3) (Fin 3) ℝ := (3 : ℝ)⁻¹ • Matrix.centeringProj (Fin 3)
  have hLZ : (completeGraph (Fin 3)).lapMatrix ℤ = !![2, -1, -1; -1, 2, -1; -1, -1, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hL : (completeGraph (Fin 3)).lapMatrix ℝ =
      !![(2 : ℝ), -1, -1; -1, 2, -1; -1, -1, 2] := by
    ext i j; rw [lapMatrix_real_apply, hLZ]; fin_cases i <;> fin_cases j <;> norm_num
  have hpinv : ((completeGraph (Fin 3)).lapMatrix ℝ).pinv = M := by
    refine eq_lapMatrix_pinv_of_symm_mul hconn
      ((Matrix.isSymm_centeringProj (Fin 3)).smul _) ?_ ?_
    · rw [hL]
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [M, Matrix.mul_apply, Fin.sum_univ_three, Matrix.centeringProj_apply]
    · ext i; fin_cases i <;>
        norm_num [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.centeringProj_apply]
  have hδ : ∀ i : Fin 3, resistanceDeviation (completeGraph (Fin 3)) i = 0 := fun i ↦ by
    rw [resistanceDeviation_eq_of_pinv hpinv]
    fin_cases i <;> norm_num [M, Fin.sum_univ_three, Matrix.centeringProj_apply]
  have hΔ : resistanceDeviationMatrix (completeGraph (Fin 3)) = 0 := by
    rw [resistanceDeviationMatrix_eq_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hδ i]
    · simp [hij]
  have hT : resistanceDeviationOp (completeGraph (Fin 3)) = 0 :=
    (resistanceDeviationOp_eq_zero_iff_deviation_eq_zero hconn).mpr hΔ
  refine ⟨hconn, hΔ, (isSemidefinite_resistanceDeviationOp_iff hconn).mpr hΔ, ?_⟩
  have hin := matrixInertia_zero (Fin 3)
  rw [Fintype.card_fin] at hin
  convert hin using 2

/-- On `SimpleGraph.pathGraph 3`, `G` is connected, `0` is not a resistance deviation,
`f(0) = 27 / 2 > 0`, and `matrixInertia = (1, 1, 1)`. -/
theorem matrixInertia_pathGraph_three :
    (SimpleGraph.pathGraph 3).Connected ∧
      (∀ i : Fin 3, resistanceDeviation (SimpleGraph.pathGraph 3) i ≠ 0) ∧
      deviationSecularFun (SimpleGraph.pathGraph 3) 0 = 27 / 2 ∧
      matrixInertia (isHermitian_resistanceDeviationOp (SimpleGraph.pathGraph 3)) =
        (1, 1, 1) := by
  have hconn : (SimpleGraph.pathGraph 3).Connected := SimpleGraph.connected_pathGraph_add_one 2
  have hLZ : (SimpleGraph.pathGraph 3).lapMatrix ℤ = !![1, -1, 0; -1, 2, -1; 0, -1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hL : (SimpleGraph.pathGraph 3).lapMatrix ℝ =
      !![(1 : ℝ), -1, 0; -1, 2, -1; 0, -1, 1] := by
    ext i j; rw [lapMatrix_real_apply, hLZ]; fin_cases i <;> fin_cases j <;> norm_num
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    (9 : ℝ)⁻¹ • !![(5 : ℝ), -1, -4; -1, 2, -1; -4, -1, 5]
  have hpinv : ((SimpleGraph.pathGraph 3).lapMatrix ℝ).pinv = M := by
    refine eq_lapMatrix_pinv_of_symm_mul hconn ?_ ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [M]
    · rw [hL]
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [M, Matrix.mul_apply, Fin.sum_univ_three, Matrix.centeringProj_apply]
    · ext i; fin_cases i <;>
        norm_num [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hδ : resistanceDeviation (SimpleGraph.pathGraph 3) = ![1 / 9, -2 / 9, 1 / 9] := by
    ext i; rw [resistanceDeviation_eq_of_pinv hpinv]
    fin_cases i <;> norm_num [M, Fin.sum_univ_three]
  have h0 : ∀ i : Fin 3, resistanceDeviation (SimpleGraph.pathGraph 3) i ≠ 0 := fun i ↦ by
    rw [hδ]; fin_cases i <;> norm_num
  have hf0 : deviationSecularFun (SimpleGraph.pathGraph 3) 0 = 27 / 2 := by
    rw [deviationSecularFun_zero_eq, hδ, Fin.sum_univ_three]; norm_num
  have hposC : posDeviationCount (SimpleGraph.pathGraph 3) = 2 := by
    rw [posDeviationCount_def, hδ, Finset.card_filter, Fin.sum_univ_three]; norm_num
  have hnegC : negDeviationCount (SimpleGraph.pathGraph 3) = 1 := by
    rw [negDeviationCount_def, hδ, Finset.card_filter, Fin.sum_univ_three]; norm_num
  refine ⟨hconn, h0, hf0, ?_⟩
  rw [matrixInertia_resistanceDeviationOp_of_no_zero_of_pos h0 (by linarith), hposC, hnegC]

/-- On `SimpleGraph.pathGraph 4`, `G` is connected, `0` is not a resistance deviation,
`f(0) = 0`, and `matrixInertia = (1, 1, 2)`. -/
theorem matrixInertia_pathGraph_four :
    (SimpleGraph.pathGraph 4).Connected ∧
      (∀ i : Fin 4, resistanceDeviation (SimpleGraph.pathGraph 4) i ≠ 0) ∧
      deviationSecularFun (SimpleGraph.pathGraph 4) 0 = 0 ∧
      matrixInertia (isHermitian_resistanceDeviationOp (SimpleGraph.pathGraph 4)) =
        (1, 1, 2) := by
  have hconn : (SimpleGraph.pathGraph 4).Connected := SimpleGraph.connected_pathGraph_add_one 3
  have hLZ : (SimpleGraph.pathGraph 4).lapMatrix ℤ =
      !![1, -1, 0, 0; -1, 2, -1, 0; 0, -1, 2, -1; 0, 0, -1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hL : (SimpleGraph.pathGraph 4).lapMatrix ℝ =
      !![(1 : ℝ), -1, 0, 0; -1, 2, -1, 0; 0, -1, 2, -1; 0, 0, -1, 1] := by
    ext i j; rw [lapMatrix_real_apply, hLZ]; fin_cases i <;> fin_cases j <;> norm_num
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    (8 : ℝ)⁻¹ • !![(7 : ℝ), 1, -3, -5; 1, 3, -1, -3; -3, -1, 3, 1; -5, -3, 1, 7]
  have hpinv : ((SimpleGraph.pathGraph 4).lapMatrix ℝ).pinv = M := by
    refine eq_lapMatrix_pinv_of_symm_mul hconn ?_ ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [M]
    · rw [hL]
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [M, Matrix.mul_apply, Fin.sum_univ_four, Matrix.centeringProj_apply]
    · ext i; fin_cases i <;>
        norm_num [M, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hδ : resistanceDeviation (SimpleGraph.pathGraph 4) =
      ![1 / 4, -1 / 4, -1 / 4, 1 / 4] := by
    ext i; rw [resistanceDeviation_eq_of_pinv hpinv]
    fin_cases i <;> norm_num [M, Fin.sum_univ_four]
  have h0 : ∀ i : Fin 4, resistanceDeviation (SimpleGraph.pathGraph 4) i ≠ 0 := fun i ↦ by
    rw [hδ]; fin_cases i <;> norm_num
  have hf0 : deviationSecularFun (SimpleGraph.pathGraph 4) 0 = 0 := by
    rw [deviationSecularFun_zero_eq, hδ, Fin.sum_univ_four]; norm_num
  have hposC : posDeviationCount (SimpleGraph.pathGraph 4) = 2 := by
    rw [posDeviationCount_def, hδ, Finset.card_filter, Fin.sum_univ_four]; norm_num
  have hnegC : negDeviationCount (SimpleGraph.pathGraph 4) = 2 := by
    rw [negDeviationCount_def, hδ, Finset.card_filter, Fin.sum_univ_four]; norm_num
  refine ⟨hconn, h0, hf0, ?_⟩
  rw [matrixInertia_resistanceDeviationOp_of_no_zero_of_eq_zero h0 hf0, hposC, hnegC]

/-- The **paw graph** on `Fin 4` with edges `{0, 1}`, `{1, 2}`, `{0, 2}`, and `{2, 3}`. -/
def pawGraph : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ ((i.1 ≤ 2 ∧ j.1 ≤ 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2))
  symm := ⟨fun i j h ↦ by fin_cases i <;> fin_cases j <;> revert h <;> decide⟩
  loopless := ⟨fun i ↦ by fin_cases i <;> decide⟩

instance instDecidableRelPawGraphAdj : DecidableRel pawGraph.Adj :=
  fun i j ↦
    inferInstanceAs
      (Decidable (i ≠ j ∧ ((i.1 ≤ 2 ∧ j.1 ≤ 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2))))

/-- On `pawGraph`, `G` is connected, `0` is not a resistance deviation, `f(0) < 0`, and
`matrixInertia = (1, 2, 1)`. -/
theorem matrixInertia_pawGraph :
    pawGraph.Connected ∧
      (∀ i : Fin 4, resistanceDeviation pawGraph i ≠ 0) ∧
      deviationSecularFun pawGraph 0 < 0 ∧
      matrixInertia (isHermitian_resistanceDeviationOp pawGraph) = (1, 2, 1) := by
  have hhub : ∀ v : Fin 4, pawGraph.Reachable 2 v := fun v ↦ by
    fin_cases v
    · exact Adj.reachable (by decide : pawGraph.Adj 2 0)
    · exact Adj.reachable (by decide : pawGraph.Adj 2 1)
    · rfl
    · exact Adj.reachable (by decide : pawGraph.Adj 2 3)
  have hconn : pawGraph.Connected := ⟨fun u v ↦ (hhub u).symm.trans (hhub v)⟩
  have hLZ : pawGraph.lapMatrix ℤ =
      !![2, -1, -1, 0; -1, 2, -1, 0; -1, -1, 3, -1; 0, 0, -1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hL : pawGraph.lapMatrix ℝ =
      !![(2 : ℝ), -1, -1, 0; -1, 2, -1, 0; -1, -1, 3, -1; 0, 0, -1, 1] := by
    ext i j; rw [lapMatrix_real_apply, hLZ]; fin_cases i <;> fin_cases j <;> norm_num
  let M : Matrix (Fin 4) (Fin 4) ℝ :=
    (48 : ℝ)⁻¹ • !![(17 : ℝ), 1, -3, -15; 1, 17, -3, -15; -3, -3, 9, -3; -15, -15, -3, 33]
  have hpinv : (pawGraph.lapMatrix ℝ).pinv = M := by
    refine eq_lapMatrix_pinv_of_symm_mul hconn ?_ ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [M]
    · rw [hL]
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [M, Matrix.mul_apply, Fin.sum_univ_four, Matrix.centeringProj_apply]
    · ext i; fin_cases i <;>
        norm_num [M, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hδ : resistanceDeviation pawGraph = ![-1 / 24, -1 / 24, -5 / 24, 7 / 24] := by
    ext i; rw [resistanceDeviation_eq_of_pinv hpinv]
    fin_cases i <;> norm_num [M, Fin.sum_univ_four]
  have h0 : ∀ i : Fin 4, resistanceDeviation pawGraph i ≠ 0 := fun i ↦ by
    rw [hδ]; fin_cases i <;> norm_num
  have hf0 : deviationSecularFun pawGraph 0 < 0 := by
    rw [deviationSecularFun_zero_eq, hδ, Fin.sum_univ_four]; norm_num
  have hposC : posDeviationCount pawGraph = 1 := by
    rw [posDeviationCount_def, hδ, Finset.card_filter, Fin.sum_univ_four]; norm_num
  have hnegC : negDeviationCount pawGraph = 3 := by
    rw [negDeviationCount_def, hδ, Finset.card_filter, Fin.sum_univ_four]; norm_num
  refine ⟨hconn, h0, hf0, ?_⟩
  rw [matrixInertia_resistanceDeviationOp_of_no_zero_of_neg h0 hf0, hposC, hnegC]

/-- The **triangle-bridge-star graph** on `Fin 6` with triangle `{0, 1, 2}`, bridge `{0, 3}`, and
pendant edges `{3, 4}` and `{3, 5}`. -/
def triangleBridgeStarGraph : SimpleGraph (Fin 6) where
  Adj i j :=
    i ≠ j ∧
      ((i.1 ≤ 2 ∧ j.1 ≤ 2) ∨
        (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨
        (i = 3 ∧ (j = 4 ∨ j = 5)) ∨
        ((i = 4 ∨ i = 5) ∧ j = 3))
  symm := ⟨fun i j h ↦ by fin_cases i <;> fin_cases j <;> revert h <;> decide⟩
  loopless := ⟨fun i ↦ by fin_cases i <;> decide⟩

instance instDecidableRelTriangleBridgeStarGraphAdj :
    DecidableRel triangleBridgeStarGraph.Adj :=
  fun i j ↦
    inferInstanceAs
      (Decidable
        (i ≠ j ∧
          ((i.1 ≤ 2 ∧ j.1 ≤ 2) ∨
            (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨
            (i = 3 ∧ (j = 4 ∨ j = 5)) ∨
            ((i = 4 ∨ i = 5) ∧ j = 3))))

/-- On `triangleBridgeStarGraph`, `G` is connected, `Δ ≠ 0`, `0` occurs as a resistance deviation
with multiplicity `2`, `T` is indefinite, and `matrixInertia = (2, 2, 2)`. -/
theorem matrixInertia_triangleBridgeStarGraph :
    triangleBridgeStarGraph.Connected ∧
      resistanceDeviationMatrix triangleBridgeStarGraph ≠ 0 ∧
      (∃ i : Fin 6, resistanceDeviation triangleBridgeStarGraph i = 0) ∧
      IsIndefinite (resistanceDeviationOp triangleBridgeStarGraph) ∧
      matrixInertia (isHermitian_resistanceDeviationOp triangleBridgeStarGraph) = (2, 2, 2) := by
  have hhub : ∀ v : Fin 6, triangleBridgeStarGraph.Reachable 0 v := fun v ↦ by
    have h03 : triangleBridgeStarGraph.Reachable 0 3 :=
      Adj.reachable (by decide : triangleBridgeStarGraph.Adj 0 3)
    fin_cases v
    · rfl
    · exact Adj.reachable (by decide : triangleBridgeStarGraph.Adj 0 1)
    · exact Adj.reachable (by decide : triangleBridgeStarGraph.Adj 0 2)
    · exact h03
    · exact h03.trans (Adj.reachable (by decide : triangleBridgeStarGraph.Adj 3 4))
    · exact h03.trans (Adj.reachable (by decide : triangleBridgeStarGraph.Adj 3 5))
  have hconn : triangleBridgeStarGraph.Connected :=
    ⟨fun u v ↦ (hhub u).symm.trans (hhub v)⟩
  have hLZ : triangleBridgeStarGraph.lapMatrix ℤ =
      !![3, -1, -1, -1, 0, 0;
        -1, 2, -1, 0, 0, 0;
        -1, -1, 2, 0, 0, 0;
        -1, 0, 0, 3, -1, -1;
        0, 0, 0, -1, 1, 0;
        0, 0, 0, -1, 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hL : triangleBridgeStarGraph.lapMatrix ℝ =
      !![(3 : ℝ), -1, -1, -1, 0, 0;
        -1, 2, -1, 0, 0, 0;
        -1, -1, 2, 0, 0, 0;
        -1, 0, 0, 3, -1, -1;
        0, 0, 0, -1, 1, 0;
        0, 0, 0, -1, 0, 1] := by
    ext i j; rw [lapMatrix_real_apply, hLZ]; fin_cases i <;> fin_cases j <;> norm_num
  let M : Matrix (Fin 6) (Fin 6) ℝ :=
    (36 : ℝ)⁻¹ •
      !![(13 : ℝ), 7, 7, -5, -11, -11;
        7, 25, 13, -11, -17, -17;
        7, 13, 25, -11, -17, -17;
        -5, -11, -11, 13, 7, 7;
        -11, -17, -17, 7, 37, 1;
        -11, -17, -17, 7, 1, 37]
  have hsum6 : ∀ f : Fin 6 → ℝ, ∑ k : Fin 6, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 :=
    fun f ↦ by simp [Fin.sum_univ_succ]; ring
  have hsum6N : ∀ f : Fin 6 → ℕ, ∑ k : Fin 6, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 :=
    fun f ↦ by simp [Fin.sum_univ_succ]; omega
  have hpinv : (triangleBridgeStarGraph.lapMatrix ℝ).pinv = M := by
    refine eq_lapMatrix_pinv_of_symm_mul hconn ?_ ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> norm_num [M]
    · rw [hL]
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [M, Matrix.mul_apply, hsum6, Matrix.centeringProj_apply]
    · ext i; fin_cases i <;>
        norm_num [M, Matrix.mulVec, dotProduct, hsum6]
  have hδ : resistanceDeviation triangleBridgeStarGraph =
      ![-1 / 3, 0, 0, -1 / 3, 1 / 3, 1 / 3] := by
    ext i; rw [resistanceDeviation_eq_of_pinv hpinv]
    fin_cases i <;> norm_num [M, hsum6]
  have hδ1 : resistanceDeviation triangleBridgeStarGraph 1 = 0 := by rw [hδ]; norm_num
  have hΔ : resistanceDeviationMatrix triangleBridgeStarGraph ≠ 0 := fun h0 ↦ by
    have hv := congrFun (congrFun h0 0) 0
    rw [resistanceDeviationMatrix_apply_self, hδ, Matrix.zero_apply] at hv
    norm_num at hv
  have hposC : posDeviationCount triangleBridgeStarGraph = 2 := by
    rw [posDeviationCount_def, hδ, Finset.card_filter, hsum6N]; norm_num
  have hnegC : negDeviationCount triangleBridgeStarGraph = 2 := by
    rw [negDeviationCount_def, hδ, Finset.card_filter, hsum6N]; norm_num
  have hzeroC : #{i : Fin 6 | resistanceDeviation triangleBridgeStarGraph i = 0} = 2 := by
    rw [hδ, Finset.card_filter, hsum6N]; norm_num
  refine ⟨hconn, hΔ, ⟨1, hδ1⟩,
    (isIndefinite_resistanceDeviationOp_iff hconn).mpr hΔ, ?_⟩
  rw [matrixInertia_resistanceDeviationOp_of_exists_zero ⟨1, hδ1⟩, hposC, hnegC, hzeroC]

end ConcreteWitnesses

end Papers.arxiv_2609_04768
