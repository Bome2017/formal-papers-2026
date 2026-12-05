module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Étienne Burle, Aleksei Udovenko,
   "Cross-Paradigm Models of Restricted Syndrome Decoding with Application to CROSS",
   arXiv:2604.09292 (v1), https://arxiv.org/abs/2604.09292v1, DOI:
   https://doi.org/10.1007/978-3-032-22695-2_7. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2604_09292/README.md.
-/

public import PaperLib.NumberTheory.GeometryOfNumbers.LLLReduction
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2604_09292.CVPReduction
public import Papers.arxiv_2604_09292.DirectListCVP

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.IntervalCases

/-!
# Direct Reduction to List-SVP, Enumeration Projections, and CROSS-R-SDP Parameters

Formalizes Section 5.1 (Table 5), Section 5.5 (`sec:listcvp-svp`), Section 5.6
(`sec:security-listcvp`), and Appendix A (`app:enum`) of
`main.tex` (`arXiv:2604.09292v1`) under standard Lean axioms:

1. **Direct reduction to `List-SVP` (`directSVPLattice`, `directSVPEmbed`, `directSVPRecover`,
   `directSVPRecoverReal`, `directSVPFilterList`, `exists_direct_listSVP_embedding`)**:
   unconditional construction of an `n`-dimensional Euclidean lattice `ℒ(H'''.checkedBy) ⊆ ℝ^n`
   of covolume `p ^ (n - k - 1)` for every full-row-rank parity-check matrix
   `H : Matrix (Fin (n - k)) (Fin n) (ZMod p)` (`k < n`) and **all** syndromes `s` (both when the
   shifted syndrome `s' ≠ 0` and when `s' = 0`), together with exact norm formula, linear-time
   left inverse, candidate-list filtering, planted uniform error success probability
   `errorBallProb`, multiplicative randomization over primitive-root subgroups, and pure-`SVP`
   degeneration.
2. **Reduced lattice bases and enumeration projections (`rootHermiteFactor`, `gsoOrthogonalProj`,
   `projectedBlockLattice`, `projectedTailLattice`, `IsBKZReduced`, `IsHKZReduced`)**:
   equivalence of the `(1 - ε)` Gram–Schmidt LLL condition with `ZLattice.IsLovaszReduced (1 - ε)`,
   proof that the first vector of an `IsHKZReduced` basis solves `SVP`, algebraic identities of
   the Geometric Series Assumption and sieving root-Hermite parameters, and norm-nonincreasing
   inclusion of `listCVPSolutions` under orthogonal complement projections.
3. **CROSS-R-SDP parameters and joint non-vacuity (`crossRestrictionSet`, `crossTruncSet`,
   `affineDiameter_crossTruncSet`, `crossWitness_joint_satisfiability`)**: primality of `127`,
   primitive `7`-th root `2 : ZMod 127`, exact affine diameters `2 ^ (z' - 1) - 1` (`0, 1, 3, 7,
   15, 31, 63`) for all `1 ≤ z' ≤ 7`, repetition and truncation probability bounds, and joint
   instantiation of all main reduction theorems on a single genuine `ZMod 127` instance.

## Main declarations
- `directSVPShiftSyndrome`, `directSVPRowMatrix`, `directSVPPuncturedH`, `directSVPLattice`,
  `directSVPEmbed`, `directSVPRecover`, `directSVPRecoverReal`, `directSVPFilterList`,
  `exists_direct_listSVP_embedding`, `planted_listSVP_prob_eq_errorBallProb`,
  `planted_directSVPFilterList_prob_ge_errorBallProb`,
  `multRand_listSVP_recover_prob_ge_errorBallProb`, `directSVPEmbed_mem_svpSolutions`
- `rootHermiteFactor`, `isLovaszReduced_one_sub_iff`, `gsoOrthogonalProj`,
  `projectedBlockLattice`, `projectedTailLattice`, `IsBKZReduced`, `IsHKZReduced`,
  `IsHKZReduced.first_eq_gsoVec`, `IsHKZReduced.first_mem_svpSolutions`,
  `gsoOrthogonalProj_mem_projected_ball_of_mem_listCVPSolutions`
- `crossRestrictionSet`, `crossTruncSet`, `isPrimitiveRoot_two_127`,
  `affineDiameter_crossTruncSet`, `hybridListCVP_four_repeats_prob`,
  `crossTrunc_prob_lt_two_rpow_neg`, `crossWitness_joint_satisfiability`

## Source correspondence
- Section 5.1 (`main.tex:897`, Table 5 `tab:cross-ad`): `crossRestrictionSet`, `crossTruncSet`,
  `affineDiameter_crossTruncSet`.
- Section 5.5 (`sec:listcvp-svp`, `st:ressd-to-lattice-svp`, `st:list-svp-reduction`,
  `main.tex:1119-1174`): `exists_direct_listSVP_embedding`,
  `mem_directSVPFilterList_of_resSD`, `planted_directSVPFilterList_prob_ge_errorBallProb`,
  `multRand_listSVP_recover_prob_ge_errorBallProb`, `directSVPEmbed_mem_svpSolutions`.
- Section 5.6 (`sec:security-listcvp`, `main.tex:1178-1262`):
  `hybridListCVP_four_repeats_prob`, `crossTrunc_prob_lt_two_rpow_neg`,
  `crossWitness_joint_satisfiability`.
- Appendix A (`app:enum`, `main.tex:1294-1360`): `rootHermiteFactor`,
  `isLovaszReduced_one_sub_iff`, `gsoOrthogonalProj`, `projectedBlockLattice`,
  `projectedTailLattice`, `IsBKZReduced`, `IsHKZReduced`, `IsHKZReduced.first_mem_svpSolutions`,
  `gsa_rootHermite_first_norm`, `gsa_slope_exponent_identity`, `sieving_gsa_delta_identity`,
  `gsoOrthogonalProj_mem_projected_ball_of_mem_listCVPSolutions`.
-/

public section

namespace Papers.arxiv_2604_09292

open Matrix Finset TauCeti MeasureTheory ProbabilityTheory
open scoped ENNReal

section DirectListSVPReduction

/-- Shifted syndrome `s' = s - μ • (H *ᵥ 1)` obtained from affine shifting with `a = 1` and
`b = -μ` (`st:ressd-to-lattice-svp`). -/
def directSVPShiftSyndrome {p m n : ℕ} [Fact p.Prime] (H : Matrix (Fin m) (Fin n) (ZMod p))
    (s : Fin m → ZMod p) (μ : ℤ) : Fin m → ZMod p :=
  affineShiftS H s 1 (-(μ : ZMod p))

/-- Definitional unfolding of `directSVPShiftSyndrome`. -/
theorem directSVPShiftSyndrome_def {p m n : ℕ} [Fact p.Prime]
    (H : Matrix (Fin m) (Fin n) (ZMod p)) (s : Fin m → ZMod p) (μ : ℤ) :
    directSVPShiftSyndrome H s μ = affineShiftS H s 1 (-(μ : ZMod p)) := by rfl

/-- Coordinate evaluation of `directSVPShiftSyndrome`. -/
@[simp]
theorem directSVPShiftSyndrome_apply {p m n : ℕ} [Fact p.Prime]
    (H : Matrix (Fin m) (Fin n) (ZMod p)) (s : Fin m → ZMod p) (μ : ℤ) (i : Fin m) :
    directSVPShiftSyndrome H s μ i = s i - (μ : ZMod p) * (H *ᵥ fun _ : Fin n ↦ 1) i := by
  simp [directSVPShiftSyndrome_def, sub_eq_add_neg]

/-- Vector identity `directSVPShiftSyndrome H s μ = s - (μ : ZMod p) • (H *ᵥ 1)`. -/
theorem directSVPShiftSyndrome_eq_sub {p m n : ℕ} [Fact p.Prime]
    (H : Matrix (Fin m) (Fin n) (ZMod p)) (s : Fin m → ZMod p) (μ : ℤ) :
    directSVPShiftSyndrome H s μ = s - (μ : ZMod p) • (H *ᵥ fun _ : Fin n ↦ 1) := by
  ext i; simp [smul_eq_mul]

/-- Upper-elimination matrix sending `(1, v_1, ..., v_{m-1})` to `(1, 0, ..., 0)`. -/
def elimFirstColMatrix {F : Type*} [Ring F] {m : ℕ} (hm : 0 < m) (v : Fin m → F) :
    Matrix (Fin m) (Fin m) F :=
  Matrix.of fun i j ↦ if i = j then 1 else if j = ⟨0, hm⟩ then -v i else 0

/-- Definitional unfolding of `elimFirstColMatrix`. -/
theorem elimFirstColMatrix_def {F : Type*} [Ring F] {m : ℕ} (hm : 0 < m) (v : Fin m → F) :
    elimFirstColMatrix hm v =
      Matrix.of fun i j ↦ if i = j then 1 else if j = ⟨0, hm⟩ then -v i else 0 := by rfl

private lemma elimFirstColMatrix_inv_mul {F : Type*} [Ring F] {m : ℕ} (hm : 0 < m)
    (v : Fin m → F) :
    elimFirstColMatrix hm v * elimFirstColMatrix hm (-v) = 1 ∧
      elimFirstColMatrix hm (-v) * elimFirstColMatrix hm v = 1 := by
  have hmul : ∀ u w : Fin m → F, u + w = 0 →
      elimFirstColMatrix hm u * elimFirstColMatrix hm w = 1 := by
    intro u w huw; ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; rw [Finset.sum_eq_single i]
      · simp [elimFirstColMatrix]
      · intro r _ hri
        by_cases hrz : r = ⟨0, hm⟩
        · subst hrz; simp [elimFirstColMatrix, hri, hri.symm]
        · simp [elimFirstColMatrix, hri, hri.symm, hrz]
      · intro h; exact False.elim (h (Finset.mem_univ i))
    · by_cases hjz : j = ⟨0, hm⟩
      · subst hjz
        have hsum : ∀ r ∈ (Finset.univ : Finset (Fin m)), r ∉ ({i, ⟨0, hm⟩} : Finset (Fin m)) →
            elimFirstColMatrix hm u i r * elimFirstColMatrix hm w r ⟨0, hm⟩ = 0 := by
          intro r _ hr; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
          simp [elimFirstColMatrix, Ne.symm hr.1, hr.2]
        rw [← Finset.sum_subset (Finset.subset_univ {i, ⟨0, hm⟩}) hsum,
          Finset.sum_insert (by simp [hij]), Finset.sum_singleton]
        simp only [elimFirstColMatrix, Matrix.of_apply, ↓reduceIte, hij, one_mul, mul_one]
        have huwi : u i + w i = 0 := congrFun huw i
        calc -w i + -u i = -(u i + w i) := by abel
          _ = 0 := by rw [huwi, neg_zero]
      · refine (Finset.sum_eq_zero fun r _ ↦ ?_).trans (by simp [hij])
        by_cases hrj : r = j
        · subst hrj; simp [elimFirstColMatrix, hij, hjz]
        · simp [elimFirstColMatrix, hrj, hjz]
  exact ⟨hmul v (-v) (add_neg_cancel v), hmul (-v) v (neg_add_cancel v)⟩

private noncomputable def directSVPRowMatrixOnPivot {p m : ℕ} [Fact p.Prime] (hm : 0 < m)
    (s' : Fin m → ZMod p) (r₀ : Fin m) : Matrix (Fin m) (Fin m) (ZMod p) :=
  let P := (Equiv.swap (⟨0, hm⟩ : Fin m) r₀).permMatrix (ZMod p)
  let D := Matrix.diagonal fun i : Fin m ↦ if i = ⟨0, hm⟩ then (s' r₀)⁻¹ else 1
  elimFirstColMatrix hm (D *ᵥ (P *ᵥ s')) * (D * P)

private lemma directSVPRowMatrixOnPivot_spec {p m : ℕ} [Fact p.Prime] (hm : 0 < m)
    {s' : Fin m → ZMod p} {r₀ : Fin m} (hr₀ : s' r₀ ≠ 0) :
    IsUnit (directSVPRowMatrixOnPivot hm s' r₀) ∧
      directSVPRowMatrixOnPivot hm s' r₀ *ᵥ s' = Pi.single ⟨0, hm⟩ 1 := by
  let z₀ : Fin m := ⟨0, hm⟩
  let P := (Equiv.swap z₀ r₀).permMatrix (ZMod p)
  let D := Matrix.diagonal fun i : Fin m ↦ if i = z₀ then (s' r₀)⁻¹ else 1
  let v := D *ᵥ (P *ᵥ s')
  have hE : IsUnit (elimFirstColMatrix hm v) :=
    ⟨⟨_, _, (elimFirstColMatrix_inv_mul hm v).1, (elimFirstColMatrix_inv_mul hm v).2⟩, rfl⟩
  have hD : IsUnit D := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
      Finset.prod_ne_zero_iff]
    intro i _; split_ifs <;> [exact inv_ne_zero hr₀; exact one_ne_zero]
  have hP : IsUnit P := by
    have hPP : P * P = 1 := by
      dsimp only [P]; rw [← Matrix.permMatrix_mul, Equiv.swap_mul_self, Matrix.permMatrix_one]
    exact ⟨⟨P, P, hPP, hPP⟩, rfl⟩
  refine ⟨hE.mul (hD.mul hP), ?_⟩
  change (elimFirstColMatrix hm v * (D * P)) *ᵥ s' = Pi.single z₀ 1
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec (v := s') D P]
  change elimFirstColMatrix hm v *ᵥ v = Pi.single z₀ 1
  have hv0 : v z₀ = 1 := by
    have hp0 : (P *ᵥ s') z₀ = s' r₀ := by simp [P, Matrix.permMatrix_mulVec]
    dsimp only [v, D]
    rw [Matrix.mulVec_diagonal, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), hp0,
      inv_mul_cancel₀ hr₀]
  ext i; rw [Matrix.mulVec, dotProduct]
  by_cases hiz : i = z₀
  · rw [hiz, Finset.sum_eq_single z₀]
    · simp [elimFirstColMatrix, hv0]
    · intro j _ hji; simp [elimFirstColMatrix, hji.symm, hji, z₀]
    · intro h; exact False.elim (h (Finset.mem_univ z₀))
  · have hsub : ∀ j ∈ (Finset.univ : Finset (Fin m)), j ∉ ({i, z₀} : Finset (Fin m)) →
        elimFirstColMatrix hm v i j * v j = 0 := by
      intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [elimFirstColMatrix, Ne.symm hj.1, hj.2, z₀]
    rw [← Finset.sum_subset (Finset.subset_univ {i, z₀}) hsub,
      Finset.sum_insert (by simp [hiz]), Finset.sum_singleton]
    simp [elimFirstColMatrix, hiz, hv0, z₀]

/-- Invertible `(n - k) × (n - k)` row-operation matrix `Q` mapping a nonzero shifted syndrome
`s'` to `(1, 0, ..., 0)` and acting as `1` when `s' = 0`. -/
noncomputable def directSVPRowMatrix {p m : ℕ} [Fact p.Prime] (hm : 0 < m)
    (s' : Fin m → ZMod p) : Matrix (Fin m) (Fin m) (ZMod p) :=
  if hs : ∃ r : Fin m, s' r ≠ 0 then
    directSVPRowMatrixOnPivot hm s' (Classical.choose hs)
  else 1

/-- Definitional unfolding of `directSVPRowMatrix`. -/
theorem directSVPRowMatrix_def {p m : ℕ} [Fact p.Prime] (hm : 0 < m) (s' : Fin m → ZMod p) :
    directSVPRowMatrix hm s' =
      if hs : ∃ r : Fin m, s' r ≠ 0 then
        let r₀ := Classical.choose hs
        let P := (Equiv.swap (⟨0, hm⟩ : Fin m) r₀).permMatrix (ZMod p)
        let D := Matrix.diagonal fun i : Fin m ↦ if i = ⟨0, hm⟩ then (s' r₀)⁻¹ else 1
        elimFirstColMatrix hm (D *ᵥ (P *ᵥ s')) * (D * P)
      else 1 := by rfl

/-- `directSVPRowMatrix hm s'` is always invertible (`IsUnit`). -/
theorem isUnit_directSVPRowMatrix {p m : ℕ} [Fact p.Prime] (hm : 0 < m) (s' : Fin m → ZMod p) :
    IsUnit (directSVPRowMatrix hm s') := by
  unfold directSVPRowMatrix
  split_ifs with hs
  · exact (directSVPRowMatrixOnPivot_spec hm (Classical.choose_spec hs)).1
  · exact isUnit_one

/-- When `s' ≠ 0`, `directSVPRowMatrix hm s'` maps `s'` to `(1, 0, ..., 0)`; in all cases (both
`s' ≠ 0` and `s' = 0`), all coordinates of `directSVPRowMatrix hm s' *ᵥ s'` after index `0`
vanish. -/
theorem directSVPRowMatrix_mulVec_self {p m : ℕ} [Fact p.Prime] (hm : 0 < m)
    (s' : Fin m → ZMod p) :
    (s' ≠ 0 → directSVPRowMatrix hm s' *ᵥ s' = Pi.single ⟨0, hm⟩ 1) ∧
      (∀ i : Fin (m - 1),
        (directSVPRowMatrix hm s' *ᵥ s') ⟨i.1 + 1, by omega⟩ = 0) := by
  have hne : ∀ hs : ∃ r : Fin m, s' r ≠ 0,
      directSVPRowMatrix hm s' *ᵥ s' = Pi.single ⟨0, hm⟩ 1 := fun hs ↦ by
    unfold directSVPRowMatrix
    rw [dite_eq_left hs]
    exact (directSVPRowMatrixOnPivot_spec hm (Classical.choose_spec hs)).2
  refine ⟨fun hs0 ↦ hne (by by_contra hall; push Not at hall; exact hs0 (funext hall)), fun i ↦ ?_⟩
  by_cases hs0 : s' = 0
  · rw [hs0, Matrix.mulVec_zero, Pi.zero_apply]
  · rw [hne (by by_contra hall; push Not at hall; exact hs0 (funext hall)),
      Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]

/-- Punctured `(m - 1) × n` parity-check matrix `H'''` obtained by multiplying `H` on the left by
`directSVPRowMatrix hm (directSVPShiftSyndrome H s μ)` and removing row `0`
(`st:ressd-to-lattice-svp`). -/
noncomputable def directSVPPuncturedH {p m n : ℕ} [Fact p.Prime] (hm : 0 < m)
    (H : Matrix (Fin m) (Fin n) (ZMod p)) (s : Fin m → ZMod p) (μ : ℤ) :
    Matrix (Fin (m - 1)) (Fin n) (ZMod p) :=
  Matrix.of fun i j ↦
    (directSVPRowMatrix hm (directSVPShiftSyndrome H s μ) * H) ⟨i.1 + 1, by omega⟩ j

/-- Definitional unfolding of `directSVPPuncturedH`. -/
theorem directSVPPuncturedH_def {p m n : ℕ} [Fact p.Prime] (hm : 0 < m)
    (H : Matrix (Fin m) (Fin n) (ZMod p)) (s : Fin m → ZMod p) (μ : ℤ) :
    directSVPPuncturedH hm H s μ =
      Matrix.of fun i j ↦
        (directSVPRowMatrix hm (directSVPShiftSyndrome H s μ) * H) ⟨i.1 + 1, by omega⟩ j := by
  rfl

/-- Entrywise evaluation of `directSVPPuncturedH`. -/
@[simp]
theorem directSVPPuncturedH_apply {p m n : ℕ} [Fact p.Prime] (hm : 0 < m)
    (H : Matrix (Fin m) (Fin n) (ZMod p)) (s : Fin m → ZMod p) (μ : ℤ)
    (i : Fin (m - 1)) (j : Fin n) :
    directSVPPuncturedH hm H s μ i j =
      (directSVPRowMatrix hm (directSVPShiftSyndrome H s μ) * H) ⟨i.1 + 1, by omega⟩ j := by
  rfl

/-- Full row rank of `H` implies full row rank of `directSVPPuncturedH hm H s μ`. -/
theorem linearIndependent_row_directSVPPuncturedH {p m n : ℕ} [Fact p.Prime] (hm : 0 < m)
    {H : Matrix (Fin m) (Fin n) (ZMod p)} (hH : LinearIndependent (ZMod p) H.row)
    (s : Fin m → ZMod p) (μ : ℤ) :
    LinearIndependent (ZMod p) (directSVPPuncturedH hm H s μ).row := by
  let Q := directSVPRowMatrix hm (directSVPShiftSyndrome H s μ)
  obtain ⟨uQ, huQ⟩ := isUnit_directSVPRowMatrix hm (directSVPShiftSyndrome H s μ)
  have hQH : LinearIndependent (ZMod p) (Q * H).row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hvec : (g ᵥ* Q) ᵥ* H = 0 := by
      rw [Matrix.vecMul_vecMul]; ext j
      simpa [Matrix.vecMul, dotProduct, Matrix.row_apply] using congrFun hg j
    have hgQ : g ᵥ* Q = 0 := funext fun r ↦ Fintype.linearIndependent_iff.mp hH (g ᵥ* Q) (by
      ext j; simpa [Matrix.vecMul, dotProduct, Matrix.row_apply] using congrFun hvec j) r
    have hmul := congrArg (fun w ↦ w ᵥ* (↑uQ⁻¹ : Matrix (Fin m) (Fin m) (ZMod p))) hgQ
    dsimp only [Q] at hmul
    rw [Matrix.vecMul_vecMul, ← huQ, Units.mul_inv, Matrix.vecMul_one,
      Matrix.zero_vecMul] at hmul
    exact fun r ↦ congrFun hmul r
  have hcomp : (directSVPPuncturedH hm H s μ).row =
      (Q * H).row ∘ fun i : Fin (m - 1) ↦ (⟨i.1 + 1, by omega⟩ : Fin m) := by ext i j; rfl
  rw [hcomp]
  exact hQH.comp _ fun i₁ i₂ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)

/-- The `n`-dimensional Euclidean lattice `ℒ((directSVPPuncturedH hm H s μ).checkedBy) ⊆ ℝ^n` for
the direct `List-SVP` reduction (`st:ressd-to-lattice-svp`). -/
noncomputable def directSVPLattice {p m n : ℕ} [Fact p.Prime] (hm : 0 < m)
    (H : Matrix (Fin m) (Fin n) (ZMod p)) (s : Fin m → ZMod p) (μ : ℤ) :
    Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  codeLattice (directSVPPuncturedH hm H s μ).checkedBy

/-- Definitional unfolding of `directSVPLattice`. -/
theorem directSVPLattice_def {p m n : ℕ} [Fact p.Prime] (hm : 0 < m)
    (H : Matrix (Fin m) (Fin n) (ZMod p)) (s : Fin m → ZMod p) (μ : ℤ) :
    directSVPLattice hm H s μ = codeLattice (directSVPPuncturedH hm H s μ).checkedBy := by rfl

/-- Discrete topology on `directSVPLattice`. -/
instance instDiscreteTopologyDirectSVPLattice {p m n : ℕ} [Fact p.Prime] (hm : 0 < m)
    (H : Matrix (Fin m) (Fin n) (ZMod p)) (s : Fin m → ZMod p) (μ : ℤ) :
    DiscreteTopology (directSVPLattice hm H s μ) :=
  instDiscreteTopologyCodeLattice _

/-- Full `ℤ`-lattice structure on `directSVPLattice`. -/
instance instIsZLatticeDirectSVPLattice {p m n : ℕ} [Fact p.Prime] (hm : 0 < m)
    (H : Matrix (Fin m) (Fin n) (ZMod p)) (s : Fin m → ZMod p) (μ : ℤ) :
    IsZLattice ℝ (directSVPLattice hm H s μ) :=
  instIsZLatticeCodeLattice _

/-- Covolume `p ^ (m - 1)` of `directSVPLattice hm H s μ` for any full-row-rank `H`. -/
theorem covolume_directSVPLattice {p m n : ℕ} [Fact p.Prime] (hm : 0 < m)
    {H : Matrix (Fin m) (Fin n) (ZMod p)} (hH : LinearIndependent (ZMod p) H.row)
    (s : Fin m → ZMod p) (μ : ℤ) :
    ZLattice.covolume (directSVPLattice hm H s μ) = (p : ℝ) ^ (m - 1) :=
  covolume_codeLattice_checkedBy (linearIndependent_row_directSVPPuncturedH hm hH s μ)

/-- Embedding `φ(e) = ℤ(e) - (μ, ..., μ) ∈ ℝ^n` for the direct `List-SVP` reduction
(`st:ressd-to-lattice-svp`, `main.tex:1143`). -/
noncomputable def directSVPEmbed {p n : ℕ} (μ : ℤ) (e : Fin n → ZMod p) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ ((e i).val : ℝ) - (μ : ℝ)

/-- Definitional unfolding of `directSVPEmbed`. -/
theorem directSVPEmbed_def {p n : ℕ} (μ : ℤ) (e : Fin n → ZMod p) :
    directSVPEmbed μ e = WithLp.toLp 2 fun i ↦ ((e i).val : ℝ) - (μ : ℝ) := by rfl

/-- Coordinate evaluation of `directSVPEmbed`. -/
@[simp]
theorem directSVPEmbed_apply {p n : ℕ} (μ : ℤ) (e : Fin n → ZMod p) (i : Fin n) :
    directSVPEmbed μ e i = ((e i).val : ℝ) - (μ : ℝ) := by rfl

/-- Exact Euclidean norm `‖directSVPEmbed μ e‖ = √(∑ (ℤ(e_i) - μ)^2)` (`eq:code-lattice-norm`). -/
theorem norm_directSVPEmbed {p n : ℕ} (μ : ℤ) (e : Fin n → ZMod p) :
    ‖directSVPEmbed μ e‖ = Real.sqrt (∑ i : Fin n, (((e i).val : ℝ) - (μ : ℝ)) ^ 2) := by
  rw [directSVPEmbed_def, EuclideanSpace.norm_eq]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs])

/-- Integer-coordinate recovery map `ψ(y) = 𝔽_p(y + μ)` (`st:ressd-to-lattice-svp`). -/
def directSVPRecover {p n : ℕ} (μ : ℤ) (y : Fin n → ℤ) : Fin n → ZMod p :=
  fun i ↦ (y i : ZMod p) + (μ : ZMod p)

/-- Definitional unfolding of `directSVPRecover`. -/
theorem directSVPRecover_def {p n : ℕ} (μ : ℤ) (y : Fin n → ℤ) :
    directSVPRecover (p := p) μ y = fun i ↦ (y i : ZMod p) + (μ : ZMod p) := by rfl

/-- Coordinate evaluation of `directSVPRecover`. -/
@[simp]
theorem directSVPRecover_apply {p n : ℕ} (μ : ℤ) (y : Fin n → ℤ) (i : Fin n) :
    directSVPRecover (p := p) μ y i = (y i : ZMod p) + (μ : ZMod p) := by rfl

/-- Integer-coordinate left-inverse identity for `directSVPRecover`. -/
theorem directSVPRecover_sub_val {p n : ℕ} [NeZero p] (μ : ℤ) (e : Fin n → ZMod p) :
    directSVPRecover μ (fun i ↦ ((e i).val : ℤ) - μ) = e := by ext i; simp

/-- Euclidean-vector recovery wrapper extracting integer coordinates via `Int.floor` and applying
`directSVPRecover μ`. -/
noncomputable def directSVPRecoverReal {p n : ℕ} (μ : ℤ)
    (u : EuclideanSpace ℝ (Fin n)) : Fin n → ZMod p :=
  directSVPRecover μ fun i ↦ ⌊u i⌋

/-- Definitional unfolding of `directSVPRecoverReal`. -/
theorem directSVPRecoverReal_def {p n : ℕ} (μ : ℤ) (u : EuclideanSpace ℝ (Fin n)) :
    directSVPRecoverReal (p := p) μ u = directSVPRecover μ fun i ↦ ⌊u i⌋ := by rfl

/-- Coordinate evaluation of `directSVPRecoverReal`. -/
@[simp]
theorem directSVPRecoverReal_apply {p n : ℕ} (μ : ℤ) (u : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    directSVPRecoverReal (p := p) μ u i = (⌊u i⌋ : ZMod p) + (μ : ZMod p) := by rfl

/-- `directSVPRecoverReal μ` agrees with `directSVPRecover μ` on integer Euclidean vectors. -/
@[simp]
theorem directSVPRecoverReal_toLp_intCast {p n : ℕ} (μ : ℤ) (z : Fin n → ℤ) :
    directSVPRecoverReal (p := p) μ (WithLp.toLp 2 fun i ↦ (z i : ℝ)) =
      directSVPRecover μ z := by ext i; simp [Int.floor_intCast]

/-- `directSVPRecoverReal μ` is a left inverse to `directSVPEmbed μ`. -/
@[simp]
theorem directSVPRecoverReal_directSVPEmbed {p n : ℕ} [NeZero p] (μ : ℤ)
    (e : Fin n → ZMod p) :
    directSVPRecoverReal μ (directSVPEmbed μ e) = e := by
  have heq : directSVPEmbed μ e =
      WithLp.toLp 2 fun i ↦ ((((e i).val : ℤ) - μ : ℤ) : ℝ) := by ext i; simp
  rw [heq, directSVPRecoverReal_toLp_intCast, directSVPRecover_sub_val]

/-- `Function.LeftInverse` packaging for `directSVPRecoverReal μ` and `directSVPEmbed μ`. -/
theorem leftInverse_directSVPRecoverReal_directSVPEmbed {p n : ℕ} [NeZero p] (μ : ℤ) :
    Function.LeftInverse (directSVPRecoverReal (p := p) (n := n) μ) (directSVPEmbed μ) :=
  directSVPRecoverReal_directSVPEmbed μ

/-- `directSVPEmbed μ` is injective for `p ≠ 0`. -/
theorem directSVPEmbed_injective {p n : ℕ} [NeZero p] (μ : ℤ) :
    Function.Injective (directSVPEmbed (p := p) (n := n) μ) :=
  (leftInverse_directSVPRecoverReal_directSVPEmbed μ).injective

/-- Unconditional lattice membership: for **every** syndrome `s` (whether `s' ≠ 0` or `s' = 0`),
every solution `e` of `H *ᵥ e = s` embeds via `directSVPEmbed μ` into `directSVPLattice hm H s μ`
(`st:ressd-to-lattice-svp`, `main.tex:1149-1155`). -/
theorem directSVPEmbed_mem_directSVPLattice {p m n : ℕ} [Fact p.Prime] (hm : 0 < m)
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {s : Fin m → ZMod p} (μ : ℤ)
    {e : Fin n → ZMod p} (he : H *ᵥ e = s) :
    directSVPEmbed μ e ∈ directSVPLattice hm H s μ := by
  have heq : directSVPEmbed μ e =
      WithLp.toLp 2 fun i ↦ ((((e i).val : ℤ) - μ : ℤ) : ℝ) := by ext i; simp
  rw [directSVPLattice_def, heq, toLp_intCast_mem_codeLattice_iff, Matrix.mem_checkedBy_iff]
  have hproj : projZMod p (fun i ↦ ((e i).val : ℤ) - μ) =
      e - (μ : ZMod p) • (fun _ : Fin n ↦ 1) := by ext i; simp
  rw [hproj]
  have hmul : H *ᵥ (e - (μ : ZMod p) • fun _ : Fin n ↦ 1) = directSVPShiftSyndrome H s μ := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, he, directSVPShiftSyndrome_eq_sub]
  ext i
  change ((directSVPRowMatrix hm (directSVPShiftSyndrome H s μ) * H) *ᵥ
      (e - (μ : ZMod p) • fun _ : Fin n ↦ 1)) ⟨i.1 + 1, by omega⟩ = 0
  rw [← Matrix.mulVec_mulVec, hmul]
  exact (directSVPRowMatrix_mulVec_self hm (directSVPShiftSyndrome H s μ)).2 i

/-- Direct `List-SVP` embedding (`st:ressd-to-lattice-svp`, `main.tex:1119-1131`): for any
full-row-rank parity-check matrix `H : Matrix (Fin (n - k)) (Fin n) (ZMod p)` with `k < n`, any
syndrome `s` (without any extra condition on the shifted syndrome `s'`), and any integer `μ : ℤ`,
`directSVPLattice` is a full-rank `n`-dimensional Euclidean lattice of covolume `p ^ (n - k - 1)`
into which `directSVPEmbed μ` embeds every solution of `H *ᵥ e = s` with Euclidean norm
`√(∑ (ℤ(e_i) - μ)^2)` and linear-time left inverse `directSVPRecoverReal μ`. -/
theorem exists_direct_listSVP_embedding {p k n : ℕ} [Fact p.Prime] (hk : k < n)
    (H : Matrix (Fin (n - k)) (Fin n) (ZMod p)) (hH : LinearIndependent (ZMod p) H.row)
    (s : Fin (n - k) → ZMod p) (μ : ℤ) :
    let hm : 0 < n - k := Nat.sub_pos_of_lt hk
    Module.finrank (ZMod p) H.checkedBy = k ∧
    ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (_ : DiscreteTopology L)
      (_ : IsZLattice ℝ L)
      (φ : (Fin n → ZMod p) → EuclideanSpace ℝ (Fin n))
      (ψ : EuclideanSpace ℝ (Fin n) → (Fin n → ZMod p)),
      L = directSVPLattice hm H s μ ∧
      ZLattice.covolume L = (p : ℝ) ^ (n - k - 1) ∧
      Function.LeftInverse ψ φ ∧
      Function.Injective φ ∧
      (∀ e : Fin n → ZMod p, H *ᵥ e = s → φ e ∈ L) ∧
      (∀ e : Fin n → ZMod p,
        ‖φ e‖ = Real.sqrt (∑ i : Fin n, (((e i).val : ℝ) - (μ : ℝ)) ^ 2)) := by
  intro hm
  exact ⟨finrank_checkedBy_of_linearIndependent_sub hk.le hH,
    directSVPLattice hm H s μ, inferInstance, inferInstance,
    directSVPEmbed μ, directSVPRecoverReal μ, rfl,
    covolume_directSVPLattice hm hH s μ,
    leftInverse_directSVPRecoverReal_directSVPEmbed μ, directSVPEmbed_injective μ,
    fun _ he ↦ directSVPEmbed_mem_directSVPLattice hm μ he, norm_directSVPEmbed μ⟩

/-- Candidate-list filter for the direct `List-SVP` reduction (`st:list-svp-reduction`): recovers
vectors via `directSVPRecoverReal μ` and retains those belonging to `resSDSolutions H s E`. -/
noncomputable def directSVPFilterList {p m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod p))
    (s : Fin m → ZMod p) (E : Finset (ZMod p)) (μ : ℤ)
    (candidates : Finset (EuclideanSpace ℝ (Fin n))) : Finset (Fin n → ZMod p) :=
  (candidates.image (directSVPRecoverReal μ)).filter fun e ↦ (∀ i, e i ∈ E) ∧ H *ᵥ e = s

/-- Definitional unfolding of `directSVPFilterList`. -/
theorem directSVPFilterList_def {p m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod p))
    (s : Fin m → ZMod p) (E : Finset (ZMod p)) (μ : ℤ)
    (candidates : Finset (EuclideanSpace ℝ (Fin n))) :
    directSVPFilterList H s E μ candidates =
      (candidates.image (directSVPRecoverReal μ)).filter
        fun e ↦ (∀ i, e i ∈ E) ∧ H *ᵥ e = s := by rfl

/-- Membership characterization of `directSVPFilterList`. -/
@[simp]
theorem mem_directSVPFilterList_iff {p m n : ℕ} {H : Matrix (Fin m) (Fin n) (ZMod p)}
    {s : Fin m → ZMod p} {E : Finset (ZMod p)} {μ : ℤ}
    {candidates : Finset (EuclideanSpace ℝ (Fin n))} {e : Fin n → ZMod p} :
    e ∈ directSVPFilterList H s E μ candidates ↔
      (∃ u ∈ candidates, directSVPRecoverReal μ u = e) ∧
        e ∈ resSDSolutions H s (E : Set (ZMod p)) := by
  simp [directSVPFilterList_def, mem_resSDSolutions_iff]

/-- Cardinality of `directSVPFilterList` is at most the `List-SVP` output list size `N`. -/
theorem card_directSVPFilterList_le {p m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod p))
    (s : Fin m → ZMod p) (E : Finset (ZMod p)) (μ : ℤ)
    (candidates : Finset (EuclideanSpace ℝ (Fin n))) :
    (directSVPFilterList H s E μ candidates).card ≤ candidates.card := by
  rw [directSVPFilterList_def]; exact le_trans (Finset.card_filter_le _ _) Finset.card_image_le

/-- Soundness of `directSVPFilterList`: every element of `directSVPFilterList H s E μ candidates`
is a valid `ResSD` solution in `resSDSolutions H s E`. -/
theorem directSVPFilterList_subset_resSDSolutions {p m n : ℕ}
    (H : Matrix (Fin m) (Fin n) (ZMod p)) (s : Fin m → ZMod p) (E : Finset (ZMod p)) (μ : ℤ)
    (candidates : Finset (EuclideanSpace ℝ (Fin n))) :
    (directSVPFilterList H s E μ candidates : Set (Fin n → ZMod p)) ⊆
      resSDSolutions H s (E : Set (ZMod p)) :=
  fun _ he ↦ (mem_directSVPFilterList_iff.mp (Finset.mem_coe.mp he)).2

/-- Any `ResSD` solution `e ∈ resSDSolutions H s E` within squared Euclidean distance `R ^ 2` of
`μ` (`0 ≤ R`) embeds into `listSVPSolutions (directSVPLattice hm H s μ) R`. -/
theorem directSVPEmbed_mem_listSVPSolutions_of_resSD {p m n : ℕ} [Fact p.Prime] (hm : 0 < m)
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {s : Fin m → ZMod p} {E : Set (ZMod p)}
    {e : Fin n → ZMod p} (he : e ∈ resSDSolutions H s E) (μ : ℤ) {R : ℝ} (hR : 0 ≤ R)
    (hdist : ∑ i : Fin n, (((e i).val : ℝ) - (μ : ℝ)) ^ 2 ≤ R ^ 2) :
    directSVPEmbed μ e ∈ listSVPSolutions (directSVPLattice hm H s μ) R := by
  rw [mem_listSVPSolutions_iff, norm_directSVPEmbed, Real.sqrt_le_iff]
  exact ⟨directSVPEmbed_mem_directSVPLattice hm μ (mem_resSDSolutions_iff.mp he).2, hR, hdist⟩

/-- Deterministic `List-SVP` conversion (`st:list-svp-reduction`, `main.tex:1160-1170`): for
`0 ≤ R`, if `e ∈ resSDSolutions H s E` satisfies `∑ (ℤ(e_i) - μ)^2 ≤ R^2`, then `directSVPEmbed`
lies in `listSVPSolutions` and `directSVPFilterList` recovers `e` inside `resSDSolutions H s E`. -/
theorem mem_directSVPFilterList_of_resSD {p m n : ℕ} [Fact p.Prime] (hm : 0 < m)
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {s : Fin m → ZMod p} (E : Finset (ZMod p))
    {e : Fin n → ZMod p} (he : e ∈ resSDSolutions H s (E : Set (ZMod p)))
    (μ : ℤ) {R : ℝ} (hR : 0 ≤ R)
    (hdist : ∑ i : Fin n, (((e i).val : ℝ) - (μ : ℝ)) ^ 2 ≤ R ^ 2) :
    directSVPEmbed μ e ∈ listSVPSolutions (directSVPLattice hm H s μ) R ∧
      e ∈ directSVPFilterList H s E μ
        (finite_listSVPSolutions (directSVPLattice hm H s μ) R).toFinset ∧
      (directSVPFilterList H s E μ
          (finite_listSVPSolutions (directSVPLattice hm H s μ) R).toFinset :
          Set (Fin n → ZMod p)) ⊆
        resSDSolutions H s (E : Set (ZMod p)) := by
  have hsvp := directSVPEmbed_mem_listSVPSolutions_of_resSD hm he μ hR hdist
  exact ⟨hsvp, mem_directSVPFilterList_iff.mpr
    ⟨⟨directSVPEmbed μ e, (Set.Finite.mem_toFinset _).mpr hsvp,
      directSVPRecoverReal_directSVPEmbed μ e⟩, he⟩,
    directSVPFilterList_subset_resSDSolutions H s E μ _⟩

private lemma uniformOfFinset_real_congr_on_svp {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (S : Finset α) {A B : Set α} (h : ∀ x ∈ S, x ∈ A ↔ x ∈ B) :
    (MeasureTheory.Measure.uniformOfFinset S).real A =
      (MeasureTheory.Measure.uniformOfFinset S).real B := by
  classical
  rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
    MeasureTheory.Measure.uniformOfFinset_apply, MeasureTheory.Measure.uniformOfFinset_apply]
  exact congrArg (fun k : ℕ ↦ ((k : ℝ≥0∞) / S.card).toReal)
    (congrArg Finset.card (by ext x; simp only [Finset.mem_filter]; exact and_congr_right (h x)))

private lemma uniformOfFinset_real_mono_on_svp {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (S : Finset α) {A B : Set α} (h : ∀ x ∈ S, x ∈ A → x ∈ B) :
    (MeasureTheory.Measure.uniformOfFinset S).real A ≤
      (MeasureTheory.Measure.uniformOfFinset S).real B := by
  classical
  rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
    MeasureTheory.Measure.uniformOfFinset_apply, MeasureTheory.Measure.uniformOfFinset_apply]
  by_cases hS : S.Nonempty
  · have hne : (S.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hS)
    refine ENNReal.toReal_mono (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hne) ?_
    refine ENNReal.div_le_div_right (Nat.cast_le.mpr (Finset.card_le_card fun x hx ↦ ?_)) _
    simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, h x hx.1 hx.2⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; simp

/-- Over uniform planted errors `e ∼ E^n`, `directSVPEmbed μ e` lands in
`listSVPSolutions (directSVPLattice hm H (H *ᵥ e) μ) R` (`0 ≤ R`) with exact probability
`errorBallProb E n (μ : ℝ) R` (`st:list-svp-reduction`, `main.tex:1160-1170`). -/
theorem planted_listSVP_prob_eq_errorBallProb {p m n : ℕ} [Fact p.Prime] (hm : 0 < m)
    (H : Matrix (Fin m) (Fin n) (ZMod p)) (E : Finset (ZMod p)) (μ : ℤ) {R : ℝ} (hR : 0 ≤ R) :
    (MeasureTheory.Measure.uniformOfFinset (Fintype.piFinset fun _ : Fin n ↦ E)).real
      {e : Fin n → ZMod p |
        directSVPEmbed μ e ∈ listSVPSolutions (directSVPLattice hm H (H *ᵥ e) μ) R} =
      errorBallProb E n (μ : ℝ) R := by
  rw [errorBallProb_def]
  refine uniformOfFinset_real_congr_on_svp _ fun e _ ↦ ?_
  simp only [Set.mem_ofPred, mem_listSVPSolutions_iff, norm_directSVPEmbed, Real.sqrt_le_iff]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨directSVPEmbed_mem_directSVPLattice hm μ rfl, hR, h⟩⟩

/-- Over uniform planted errors `e ∼ E^n`, filtering `listSVPSolutions` via `directSVPFilterList`
recovers a valid `ResSD` solution with probability at least `errorBallProb E n (μ : ℝ) R`
(`st:list-svp-reduction`, `main.tex:1160-1170`). -/
theorem planted_directSVPFilterList_prob_ge_errorBallProb {p m n : ℕ} [Fact p.Prime] (hm : 0 < m)
    (H : Matrix (Fin m) (Fin n) (ZMod p)) (E : Finset (ZMod p)) (μ : ℤ) {R : ℝ} (hR : 0 ≤ R) :
    errorBallProb E n (μ : ℝ) R ≤
      (MeasureTheory.Measure.uniformOfFinset (Fintype.piFinset fun _ : Fin n ↦ E)).real
        {e : Fin n → ZMod p |
          ∃ e' ∈ directSVPFilterList H (H *ᵥ e) E μ
            (finite_listSVPSolutions (directSVPLattice hm H (H *ᵥ e) μ) R).toFinset,
            e' ∈ resSDSolutions H (H *ᵥ e) (E : Set (ZMod p))} := by
  rw [errorBallProb_def]
  refine uniformOfFinset_real_mono_on_svp _ fun e heS hdist ↦ ?_
  have he_res : e ∈ resSDSolutions H (H *ᵥ e) (E : Set (ZMod p)) :=
    mem_resSDSolutions_iff.mpr ⟨Fintype.mem_piFinset.mp heS, rfl⟩
  exact ⟨e, (mem_directSVPFilterList_of_resSD hm E he_res μ hR hdist).2.1, he_res⟩

/-- Multiplicative randomization worst-case recovery for `List-SVP` (`st:list-svp-reduction` +
`st:mult-randomization`): for `E = rootPowers ω z` and any fixed solution `e₀ ∈ resSDSolutions`,
with probability at least `errorBallProb (rootPowers ω z) n (μ : ℝ) R` over uniform `c ∼ E^n`,
un-randomizing `directSVPFilterList` on `(multRandH H c, s)` yields a nonempty subset of
`resSDSolutions H s E` containing `e₀`. -/
theorem multRand_listSVP_recover_prob_ge_errorBallProb {p m n z : ℕ} [Fact p.Prime] (hm : 0 < m)
    {ω : ZMod p} (hω : IsPrimitiveRoot ω z) (hz : 0 < z)
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {s : Fin m → ZMod p} {e₀ : Fin n → ZMod p}
    (he₀ : e₀ ∈ resSDSolutions H s (rootPowers ω z : Set (ZMod p)))
    (μ : ℤ) {R : ℝ} (hR : 0 ≤ R) :
    errorBallProb (rootPowers ω z) n (μ : ℝ) R ≤
      (MeasureTheory.Measure.uniformOfFinset
        (Fintype.piFinset fun _ : Fin n ↦ rootPowers ω z)).real
        {c : Fin n → ZMod p |
          let Lc := directSVPFilterList (multRandH H c) s (rootPowers ω z) μ
            (finite_listSVPSolutions (directSVPLattice hm (multRandH H c) s μ) R).toFinset
          let out := Lc.image fun x' i ↦ x' i * (c i)⁻¹
          e₀ ∈ out ∧ (out : Set (Fin n → ZMod p)) ⊆
            resSDSolutions H s (rootPowers ω z : Set (ZMod p))} := by
  let S := Fintype.piFinset fun _ : Fin n ↦ rootPowers ω z
  let g : (Fin n → ZMod p) → (Fin n → ZMod p) := fun c i ↦ e₀ i * c i
  let B := {x : Fin n → ZMod p | ∑ i : Fin n, (((x i).val : ℝ) - (μ : ℝ)) ^ 2 ≤ R ^ 2}
  have hae : AEMeasurable g (MeasureTheory.Measure.uniformOfFinset S) := by
    rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset]
    exact Finset.aemeasurable_uniformOn_finset _ _
  have hprobB : (MeasureTheory.Measure.uniformOfFinset S).real (g ⁻¹' B) =
      errorBallProb (rootPowers ω z) n (μ : ℝ) R := by
    calc (MeasureTheory.Measure.uniformOfFinset S).real (g ⁻¹' B)
        = ((MeasureTheory.Measure.uniformOfFinset S).map g).real B := by
          rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
            MeasureTheory.Measure.map_apply_of_aemeasurable hae MeasurableSet.of_discrete]
      _ = errorBallProb (rootPowers ω z) n (μ : ℝ) R := by
          rw [map_uniformOfFinset_mul_eq hω hz he₀, errorBallProb_def]
  rw [← hprobB]
  refine uniformOfFinset_real_mono_on_svp S fun c hcS hdist ↦ ?_
  have hc := Fintype.mem_piFinset.mp hcS
  have hrec := mem_directSVPFilterList_of_resSD hm (rootPowers ω z)
    ((mem_resSDSolutions_multRand_iff hω hz hc).mpr he₀) μ hR hdist
  refine ⟨Finset.mem_image.mpr ⟨fun i ↦ e₀ i * c i, hrec.2.1, funext fun i ↦ ?_⟩, fun y hy ↦ ?_⟩
  · rw [mul_assoc, mul_inv_cancel₀ (ne_zero_of_mem_rootPowers hω hz (hc i)), mul_one]
  · rcases Finset.mem_image.mp hy with ⟨x', hx', rfl⟩
    exact multTrunc_recover hω hz le_rfl hc (hrec.2.2 hx')

/-- Pure-`SVP` degeneration (`main.tex:1172`): if `e ∈ resSDSolutions H s E` embeds to a nonzero
vector with `‖directSVPEmbed μ e‖ ≤ shortestLatticeVectorNorm (directSVPLattice hm H s μ)`, then
`directSVPEmbed μ e` is a shortest nonzero lattice vector in `svpSolutions`. -/
theorem directSVPEmbed_mem_svpSolutions {p m n : ℕ} [Fact p.Prime] (hm : 0 < m)
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {s : Fin m → ZMod p} {E : Set (ZMod p)}
    {e : Fin n → ZMod p} (he : e ∈ resSDSolutions H s E) (μ : ℤ)
    (hne : directSVPEmbed μ e ≠ 0)
    (hshort : ‖directSVPEmbed μ e‖ ≤ shortestLatticeVectorNorm (directSVPLattice hm H s μ)) :
    directSVPEmbed μ e ∈ svpSolutions (directSVPLattice hm H s μ) := by
  refine mem_svpSolutions_iff.mpr
    ⟨directSVPEmbed_mem_directSVPLattice hm μ (mem_resSDSolutions_iff.mp he).2, hne,
      fun v hvL hv0 ↦ le_trans hshort ?_⟩
  rw [shortestLatticeVectorNorm_def]
  exact csInf_le ⟨0, by rintro _ ⟨w, _, _, rfl⟩; exact norm_nonneg w⟩ ⟨v, hvL, hv0, rfl⟩

end DirectListSVPReduction

section EnumerationAndReducedBases

/-- Root Hermite factor `δ_0 = (‖x‖ / (Vol(L))^(1/n))^(1/n)` of a vector `x` in an `n`-dimensional
Euclidean lattice `L` (`app:enum`, `main.tex:1309-1313`). -/
noncomputable def rootHermiteFactor {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (‖x‖ / (ZLattice.covolume L) ^ ((1 : ℝ) / n)) ^ ((1 : ℝ) / n)

/-- Definitional unfolding of `rootHermiteFactor`. -/
theorem rootHermiteFactor_def {n : ℕ} (L : Submodule ℤ (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    rootHermiteFactor L x =
      (‖x‖ / (ZLattice.covolume L) ^ ((1 : ℝ) / n)) ^ ((1 : ℝ) / n) := by
  rfl

/-- Exact algebraic identity `δ_0^n * (Vol(L))^(1/n) = ‖x‖` used in the Geometric Series
Assumption (`main.tex:1334-1335`). -/
theorem gsa_rootHermite_first_norm {n : ℕ} (hn : 0 < n)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (hcov : 0 < ZLattice.covolume L)
    (x : EuclideanSpace ℝ (Fin n)) :
    (rootHermiteFactor L x) ^ n * (ZLattice.covolume L) ^ ((1 : ℝ) / n) = ‖x‖ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hvol_pos : 0 < (ZLattice.covolume L) ^ ((1 : ℝ) / n) := Real.rpow_pos_of_pos hcov _
  have hdiv_nonneg : 0 ≤ ‖x‖ / (ZLattice.covolume L) ^ ((1 : ℝ) / n) :=
    div_nonneg (norm_nonneg x) hvol_pos.le
  rw [rootHermiteFactor_def, ← Real.rpow_natCast, ← Real.rpow_mul hdiv_nonneg,
    one_div_mul_cancel hn0, Real.rpow_one, div_mul_cancel₀ _ hvol_pos.ne']

/-- Exact Geometric Series Assumption exponent identity `δ^(2 * (i - 1)) * δ_0^n = δ^(2*i - n - 1)`
for `δ = δ_0 ^ (-n / (n - 1))` (`main.tex:1335-1338`). -/
theorem gsa_slope_exponent_identity {n : ℕ} (hn : 2 ≤ n) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (i : ℝ) :
    let δ : ℝ := δ₀ ^ (-(n : ℝ) / ((n : ℝ) - 1))
    δ ^ (2 * (i - 1)) * δ₀ ^ (n : ℝ) = δ ^ (2 * i - (n : ℝ) - 1) := by
  intro δ
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hδ₀ _
  have hδ₀_eq : δ₀ ^ (n : ℝ) = δ ^ (-(n : ℝ) + 1) := by
    dsimp only [δ]
    rw [← Real.rpow_mul hδ₀.le]
    congr 1
    field_simp [hn1_pos.ne']
    ring
  rw [hδ₀_eq, ← Real.rpow_add hδ_pos]
  congr 1
  ring

/-- Exact sieving GSA parameter identity: when `δ_0 = (√(n / (2 * π * e))) ^ (1 / n)`, its GSA
slope parameter `δ = δ_0 ^ (-n / (n - 1))` equals `(√(2 * π * e / n)) ^ (1 / (n - 1))`
(`main.tex:1353-1356`). -/
theorem sieving_gsa_delta_identity {n : ℕ} (hn : 2 ≤ n) :
    let δ₀ : ℝ := (Real.sqrt ((n : ℝ) / (2 * Real.pi * Real.exp 1))) ^ ((1 : ℝ) / n)
    δ₀ ^ (-(n : ℝ) / ((n : ℝ) - 1)) =
      (Real.sqrt ((2 * Real.pi * Real.exp 1) / (n : ℝ))) ^ ((1 : ℝ) / ((n : ℝ) - 1)) := by
  intro δ₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hden_pos : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) / (2 * Real.pi * Real.exp 1)) :=
    Real.sqrt_pos.mpr (div_pos hn_pos hden_pos)
  dsimp only [δ₀]
  rw [← Real.rpow_mul hsqrt_pos.le,
    show ((1 : ℝ) / (n : ℝ)) * (-(n : ℝ) / ((n : ℝ) - 1)) =
      (-1 : ℝ) * ((1 : ℝ) / ((n : ℝ) - 1)) by field_simp [hn_pos.ne', hn1_pos.ne'],
    Real.rpow_mul hsqrt_pos.le, Real.rpow_neg_one, ← Real.sqrt_inv, inv_div]

/-- Equivalence between the `(1 - ε)` Gram–Schmidt LLL condition (`main.tex:1316-1320`) and
`ZLattice.IsLovaszReduced (1 - ε) b`. -/
theorem isLovaszReduced_one_sub_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} (ε : ℝ) (b : Fin d → E) :
    (ZLattice.IsSizeReduced b ∧
      ∀ (i : Fin d) (hi : i.1 + 1 < d),
        (1 - ε) * ‖ZLattice.gsoVec b i‖ ^ 2 ≤
          ‖ZLattice.gsoVec b ⟨i.1 + 1, hi⟩ +
            ZLattice.gsoMu b ⟨i.1 + 1, hi⟩ i • ZLattice.gsoVec b i‖ ^ 2) ↔
      ZLattice.IsLovaszReduced (1 - ε) b := by
  rw [ZLattice.isLovaszReduced_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_
  have hne : (⟨i.1 + 1, hi⟩ : Fin d) ≠ i := Fin.ne_of_val_ne (by dsimp; omega)
  have hpyth :
      ‖ZLattice.gsoVec b ⟨i.1 + 1, hi⟩ +
          ZLattice.gsoMu b ⟨i.1 + 1, hi⟩ i • ZLattice.gsoVec b i‖ ^ 2 =
        ‖ZLattice.gsoVec b ⟨i.1 + 1, hi⟩‖ ^ 2 +
          ZLattice.gsoMu b ⟨i.1 + 1, hi⟩ i ^ 2 * ‖ZLattice.gsoVec b i‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, ZLattice.gsoVec_orthogonal b hne, mul_zero, mul_zero,
      add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hpyth]
  constructor <;> intro h <;> linarith

/-- Orthogonal projection `π_i : ℝ^n →L[ℝ] ℝ^n` onto `(span ℝ {b_0, ..., b_{i-1}})ᗮ`
(`app:enum`, `main.tex:1301-1304`). -/
noncomputable def gsoOrthogonalProj {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Submodule.span ℝ (b '' Set.Iio i))ᗮ.starProjection

/-- Definitional unfolding of `gsoOrthogonalProj`. -/
theorem gsoOrthogonalProj_def {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    gsoOrthogonalProj b i = (Submodule.span ℝ (b '' Set.Iio i))ᗮ.starProjection := by rfl

/-- At index `0`, `gsoOrthogonalProj b ⟨0, hn⟩` is the identity map. -/
@[simp]
theorem gsoOrthogonalProj_zero_apply {n : ℕ} (hn : 0 < n)
    (b : Fin n → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    gsoOrthogonalProj b ⟨0, hn⟩ x = x := by
  rw [gsoOrthogonalProj_def, Submodule.starProjection_eq_self_iff]
  have hempty : b '' Set.Iio (⟨0, hn⟩ : Fin n) = ∅ := by
    ext y; simp [Fin.lt_def]
  rw [hempty, Submodule.span_empty, Submodule.bot_orthogonal_eq_top]
  trivial

/-- `gsoOrthogonalProj b i` annihilates `b j` for `j < i`. -/
theorem gsoOrthogonalProj_apply_of_lt {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin n))
    {j i : Fin n} (hji : j < i) :
    gsoOrthogonalProj b i (b j) = 0 := by
  rw [gsoOrthogonalProj_def]
  exact Submodule.starProjection_orthogonal_apply_eq_zero (Submodule.subset_span ⟨j, hji, rfl⟩)

/-- `gsoOrthogonalProj b i` fixes `ZLattice.gsoVec b k` for `i ≤ k`. -/
theorem gsoOrthogonalProj_gsoVec_of_le {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin n))
    {i k : Fin n} (hik : i ≤ k) :
    gsoOrthogonalProj b i (ZLattice.gsoVec b k) = ZLattice.gsoVec b k := by
  rw [gsoOrthogonalProj_def, Submodule.starProjection_eq_self_iff, Submodule.mem_orthogonal]
  have hspan : Submodule.span ℝ (b '' Set.Iio i) =
      Submodule.span ℝ (ZLattice.gsoVec b '' Set.Iio i) :=
    (InnerProductSpace.span_gramSchmidt_Iio ℝ b i).symm
  intro u hu
  rw [hspan] at hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨j, hji, rfl⟩
    exact ZLattice.gsoVec_orthogonal b (lt_of_lt_of_le hji hik).ne
  | zero => simp
  | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  | smul _ _ _ hx => rw [inner_smul_left, hx, mul_zero]

/-- On `b i`, `gsoOrthogonalProj b i (b i)` equals the `i`-th Gram–Schmidt vector
`ZLattice.gsoVec b i`. -/
@[simp]
theorem gsoOrthogonalProj_self {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    gsoOrthogonalProj b i (b i) = ZLattice.gsoVec b i := by
  conv_lhs => rw [ZLattice.eq_gsoVec_add_sum b i]
  rw [map_add, gsoOrthogonalProj_gsoVec_of_le b le_rfl, map_sum]
  have h0 : ∑ j ∈ Finset.Iio i, gsoOrthogonalProj b i (ZLattice.gsoMu b i j • ZLattice.gsoVec b j) =
      0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [map_smul, gsoOrthogonalProj_def, Submodule.starProjection_orthogonal_apply_eq_zero,
      smul_zero]
    rw [← InnerProductSpace.span_gramSchmidt_Iio ℝ b i]
    exact Submodule.subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩
  rw [h0, add_zero]

/-- Projected Gram–Schmidt expansion `π_i(b_k) = ∑_{j = i}^k μ_{k,j} b*_j` (`main.tex:1303`). -/
theorem gsoOrthogonalProj_basis_eq_sum {n : ℕ} {b : Fin n → EuclideanSpace ℝ (Fin n)}
    (hb : LinearIndependent ℝ b) (i k : Fin n) :
    gsoOrthogonalProj b i (b k) =
      ∑ j ∈ Finset.Ici i, ZLattice.gsoMu b k j • ZLattice.gsoVec b j := by
  by_cases hik : k < i
  · rw [gsoOrthogonalProj_apply_of_lt b hik]
    symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [ZLattice.gsoMu_eq_zero_of_lt b (lt_of_lt_of_le hik (Finset.mem_Ici.mp hj)), zero_smul]
  · have hle : i ≤ k := not_lt.mp hik
    conv_lhs => rw [ZLattice.eq_gsoVec_add_sum b k]
    rw [map_add, gsoOrthogonalProj_gsoVec_of_le b hle, map_sum]
    have hsplit : ∑ j ∈ Finset.Iio k,
        gsoOrthogonalProj b i (ZLattice.gsoMu b k j • ZLattice.gsoVec b j) =
        ∑ j ∈ (Finset.Ici i ∩ Finset.Iio k),
          ZLattice.gsoMu b k j • ZLattice.gsoVec b j := by
      have hterm : ∀ j ∈ Finset.Iio k,
          gsoOrthogonalProj b i (ZLattice.gsoMu b k j • ZLattice.gsoVec b j) =
            if i ≤ j then ZLattice.gsoMu b k j • ZLattice.gsoVec b j else 0 := by
        intro j _
        split_ifs with hij
        · rw [map_smul, gsoOrthogonalProj_gsoVec_of_le b hij]
        · have hji : j < i := not_le.mp hij
          rw [map_smul, gsoOrthogonalProj_def, Submodule.starProjection_orthogonal_apply_eq_zero,
            smul_zero]
          rw [← InnerProductSpace.span_gramSchmidt_Iio ℝ b i]
          exact Submodule.subset_span ⟨j, hji, rfl⟩
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      refine Finset.sum_congr (by ext j; simp [and_comm]) fun _ _ ↦ rfl
    rw [hsplit]
    have hIci : ∑ j ∈ Finset.Ici i, ZLattice.gsoMu b k j • ZLattice.gsoVec b j =
        ZLattice.gsoVec b k +
          ∑ j ∈ (Finset.Ici i ∩ Finset.Iio k),
            ZLattice.gsoMu b k j • ZLattice.gsoVec b j := by
      have hsub : insert k (Finset.Ici i ∩ Finset.Iio k) ⊆ Finset.Ici i := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact Finset.mem_Ici.mpr hle
        · exact (Finset.mem_inter.mp hj').1
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_insert (by simp), ZLattice.gsoMu_self hb k, one_smul]
      · intro j hj hnot
        simp only [Finset.mem_insert, Finset.mem_inter, Finset.mem_Ici, Finset.mem_Iio,
          not_or, not_and] at hnot
        have hgt : k < j := lt_of_le_of_ne (not_lt.mp (hnot.2 (Finset.mem_Ici.mp hj)))
          (Ne.symm hnot.1)
        rw [ZLattice.gsoMu_eq_zero_of_lt b hgt, zero_smul]
    rw [hIci]

/-- Projected block lattice `L_{[a, m]} = span_ℤ {π_a(b_k) | a ≤ k ≤ m}` (`main.tex:1305`). -/
noncomputable def projectedBlockLattice {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin n))
    (a m : Fin n) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℤ (gsoOrthogonalProj b a '' (b '' Set.Icc a m))

/-- Definitional unfolding of `projectedBlockLattice`. -/
theorem projectedBlockLattice_def {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin n))
    (a m : Fin n) :
    projectedBlockLattice b a m =
      Submodule.span ℤ (gsoOrthogonalProj b a '' (b '' Set.Icc a m)) := by rfl

/-- Projected tail lattice `L^{(j)} = π_j(span_ℤ(range b)) = span_ℤ {π_j(b_k) | j ≤ k}`
(`main.tex:1324, 1345`). -/
noncomputable def projectedTailLattice {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin n))
    (j : Fin n) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  (Submodule.span ℤ (Set.range b)).map ((gsoOrthogonalProj b j).toLinearMap.restrictScalars ℤ)

/-- Definitional unfolding of `projectedTailLattice`. -/
theorem projectedTailLattice_def {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    projectedTailLattice b j =
      (Submodule.span ℤ (Set.range b)).map
        ((gsoOrthogonalProj b j).toLinearMap.restrictScalars ℤ) := by rfl

/-- At `j = 0`, `projectedTailLattice b ⟨0, hn⟩` coincides with `span_ℤ(range b)`. -/
theorem projectedTailLattice_zero {n : ℕ} (hn : 0 < n)
    (b : Fin n → EuclideanSpace ℝ (Fin n)) :
    projectedTailLattice b ⟨0, hn⟩ = Submodule.span ℤ (Set.range b) := by
  ext x
  rw [projectedTailLattice_def, Submodule.mem_map]
  simp only [LinearMap.restrictScalars_apply, ContinuousLinearMap.coe_coe,
    gsoOrthogonalProj_zero_apply, exists_eq_right]

/-- BKZ-`(β, ε)` reduced lattice basis (`main.tex:1300, 1322`): a linearly independent basis `b`
that is LLL-reduced with factor `1 - ε` and achieves the shortest nonzero vector norm of every
projected block `L_{[j, min(j + β - 1, n - 1)]}`. -/
def IsBKZReduced {n : ℕ} (β : ℕ) (ε : ℝ) (b : Fin n → EuclideanSpace ℝ (Fin n)) : Prop :=
  LinearIndependent ℝ b ∧ 2 ≤ β ∧ 0 < ε ∧ ε < 1 ∧ ZLattice.IsLovaszReduced (1 - ε) b ∧
    ∀ j : Fin n,
      ‖ZLattice.gsoVec b j‖ =
        shortestLatticeVectorNorm
          (projectedBlockLattice b j ⟨min (j.1 + β - 1) (n - 1), by have := j.2; omega⟩)

/-- Definitional unfolding of `IsBKZReduced`. -/
theorem isBKZReduced_def {n : ℕ} (β : ℕ) (ε : ℝ) (b : Fin n → EuclideanSpace ℝ (Fin n)) :
    IsBKZReduced β ε b =
      (LinearIndependent ℝ b ∧ 2 ≤ β ∧ 0 < ε ∧ ε < 1 ∧ ZLattice.IsLovaszReduced (1 - ε) b ∧
        ∀ j : Fin n,
          ‖ZLattice.gsoVec b j‖ =
            shortestLatticeVectorNorm
              (projectedBlockLattice b j ⟨min (j.1 + β - 1) (n - 1), by have := j.2; omega⟩)) := by
  rfl

/-- Characterization of `IsBKZReduced`. -/
@[simp]
theorem isBKZReduced_iff {n : ℕ} {β : ℕ} {ε : ℝ} {b : Fin n → EuclideanSpace ℝ (Fin n)} :
    IsBKZReduced β ε b ↔
      LinearIndependent ℝ b ∧ 2 ≤ β ∧ 0 < ε ∧ ε < 1 ∧ ZLattice.IsLovaszReduced (1 - ε) b ∧
        ∀ j : Fin n,
          ‖ZLattice.gsoVec b j‖ =
            shortestLatticeVectorNorm
              (projectedBlockLattice b j ⟨min (j.1 + β - 1) (n - 1), by have := j.2; omega⟩) := by
  rfl

/-- HKZ-reduced lattice basis (`main.tex:1300, 1324`): a linearly independent basis `b` such that
for each `j : Fin n`, `‖b*_j‖ = λ_1(π_j(L))`. -/
def IsHKZReduced {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin n)) : Prop :=
  LinearIndependent ℝ b ∧
    ∀ j : Fin n, ‖ZLattice.gsoVec b j‖ = shortestLatticeVectorNorm (projectedTailLattice b j)

/-- Definitional unfolding of `IsHKZReduced`. -/
theorem isHKZReduced_def {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin n)) :
    IsHKZReduced b =
      (LinearIndependent ℝ b ∧
        ∀ j : Fin n,
          ‖ZLattice.gsoVec b j‖ = shortestLatticeVectorNorm (projectedTailLattice b j)) :=
  by rfl

/-- Characterization of `IsHKZReduced`. -/
@[simp]
theorem isHKZReduced_iff {n : ℕ} {b : Fin n → EuclideanSpace ℝ (Fin n)} :
    IsHKZReduced b ↔
      LinearIndependent ℝ b ∧
        ∀ j : Fin n,
          ‖ZLattice.gsoVec b j‖ = shortestLatticeVectorNorm (projectedTailLattice b j) :=
  by rfl

/-- For any basis `b` (`0 < n`), `b ⟨0, hn⟩ = ZLattice.gsoVec b ⟨0, hn⟩` (`main.tex:1324`). -/
theorem IsHKZReduced.first_eq_gsoVec {n : ℕ} (hn : 0 < n)
    (b : Fin n → EuclideanSpace ℝ (Fin n)) :
    b ⟨0, hn⟩ = ZLattice.gsoVec b ⟨0, hn⟩ :=
  (ZLattice.gsoVec_zero (b := b) hn).symm

/-- For an `IsHKZReduced` basis `b` of `L` (`0 < n`), the first basis vector `b ⟨0, hn⟩ = b*_0`
has norm `shortestLatticeVectorNorm L` and solves `SVP` on `L` (`main.tex:1324`). -/
theorem IsHKZReduced.first_mem_svpSolutions {n : ℕ} (hn : 0 < n)
    {b : Fin n → EuclideanSpace ℝ (Fin n)} {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))}
    (hspan : Submodule.span ℤ (Set.range b) = L) (hhkz : IsHKZReduced b) :
    b ⟨0, hn⟩ = ZLattice.gsoVec b ⟨0, hn⟩ ∧
      ‖b ⟨0, hn⟩‖ = shortestLatticeVectorNorm L ∧
      b ⟨0, hn⟩ ∈ svpSolutions L := by
  have hb := (isHKZReduced_iff.mp hhkz).1
  have hfirst : b ⟨0, hn⟩ = ZLattice.gsoVec b ⟨0, hn⟩ := (ZLattice.gsoVec_zero (b := b) hn).symm
  have hnorm : ‖b ⟨0, hn⟩‖ = shortestLatticeVectorNorm L := by
    rw [hfirst, (isHKZReduced_iff.mp hhkz).2 ⟨0, hn⟩, projectedTailLattice_zero hn, hspan]
  have hmem : b ⟨0, hn⟩ ∈ L := hspan ▸ Submodule.subset_span (Set.mem_range_self _)
  have hne : b ⟨0, hn⟩ ≠ 0 := by
    rw [hfirst]
    exact ZLattice.gsoVec_ne_zero hb ⟨0, hn⟩
  refine ⟨hfirst, hnorm, mem_svpSolutions_iff.mpr ⟨hmem, hne, fun v hvL hv0 ↦ ?_⟩⟩
  rw [hnorm, shortestLatticeVectorNorm_def]
  exact csInf_le ⟨0, by rintro _ ⟨w, _, _, rfl⟩; exact norm_nonneg w⟩ ⟨v, hvL, hv0, rfl⟩

/-- `gsoOrthogonalProj b i` is norm-nonincreasing (`‖π_i x - π_i y‖ ≤ ‖x - y‖`,
`main.tex:1345`). -/
theorem norm_gsoOrthogonalProj_sub_le {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin n)) (i : Fin n)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖gsoOrthogonalProj b i x - gsoOrthogonalProj b i y‖ ≤ ‖x - y‖ := by
  rw [← map_sub, gsoOrthogonalProj_def]
  exact Submodule.norm_starProjection_apply_le _ (x - y)

/-- Enumeration projection soundness (`main.tex:1345`): if `x ∈ listCVPSolutions L y R`, then for
every level `i : Fin n`, `π_i(x)` belongs to `π_i(L) ∩ closedBall (π_i(y)) R`. -/
theorem gsoOrthogonalProj_mem_projected_ball_of_mem_listCVPSolutions {n : ℕ}
    (b : Fin n → EuclideanSpace ℝ (Fin n)) (i : Fin n)
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))}
    {x y : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hx : x ∈ listCVPSolutions L y R) :
    gsoOrthogonalProj b i x ∈
      (gsoOrthogonalProj b i '' (L : Set (EuclideanSpace ℝ (Fin n)))) ∩
        Metric.closedBall (gsoOrthogonalProj b i y) R := by
  rcases mem_listCVPSolutions_iff.mp hx with ⟨hxL, hdist⟩
  refine ⟨⟨x, hxL, rfl⟩, ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm_sub']
  exact le_trans (norm_gsoOrthogonalProj_sub_le b i y x) hdist

/-- Every orthonormal basis `b` of `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`, `2 ≤ β`, `0 < ε < 1`)
satisfies both `IsBKZReduced β ε b` and `IsHKZReduced b`. -/
theorem orthonormal_isBKZReduced_and_isHKZReduced {n : ℕ} {β : ℕ} (hβ : 2 ≤ β)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {b : Fin n → EuclideanSpace ℝ (Fin n)} (horth : Orthonormal ℝ b) :
    IsBKZReduced β ε b ∧ IsHKZReduced b := by
  have hli : LinearIndependent ℝ b := horth.linearIndependent
  have hgso : ∀ i : Fin n, ZLattice.gsoVec b i = b i := fun i ↦ by
    rw [ZLattice.gsoVec_def, InnerProductSpace.gramSchmidt_of_orthogonal]
    exact fun _ _ hne ↦ horth.2 hne
  have hmu : ∀ (i j : Fin n), j < i → ZLattice.gsoMu b i j = 0 := fun i j hji ↦ by
    rw [ZLattice.gsoMu_def, hgso j, horth.2 hji.ne', zero_div]
  have hsize : ZLattice.IsSizeReduced b := by
    rw [ZLattice.isSizeReduced_iff]
    intro i j hji; rw [hmu i j hji, abs_zero]; norm_num
  have hlov : ZLattice.IsLovaszReduced (1 - ε) b := by
    rw [ZLattice.isLovaszReduced_iff]
    refine ⟨hsize, fun i hi ↦ ?_⟩
    rw [hmu ⟨i.1 + 1, hi⟩ i (Fin.lt_def.mpr (Nat.lt_succ_self _)), hgso, hgso,
      horth.1 i, horth.1 ⟨i.1 + 1, hi⟩]
    linarith
  have hpyth_finset : ∀ (f : Fin n → ℝ) (s : Finset (Fin n)),
      ‖∑ k ∈ s, f k • b k‖ ^ 2 = ∑ k ∈ s, f k ^ 2 := by
    intro f s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hinner : inner ℝ (f a • b a) (∑ k ∈ s, f k • b k) = 0 := by
        rw [inner_sum]; refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [real_inner_smul_left, real_inner_smul_right,
          horth.2 (ne_of_mem_of_not_mem hk ha).symm, mul_zero, mul_zero]
      rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq_real, ih, hinner,
        norm_smul, Real.norm_eq_abs, horth.1 a, mul_one, sq_abs]
      ring
  have hshort_sub : ∀ (j : Fin n) (S : Submodule ℤ (EuclideanSpace ℝ (Fin n))),
      b j ∈ S → (∀ v ∈ S, v ∈ Submodule.span ℤ (Set.range b)) →
      shortestLatticeVectorNorm S = 1 := by
    intro j S hbj hsub
    rw [shortestLatticeVectorNorm_def]
    apply le_antisymm
    · refine csInf_le ⟨0, by rintro _ ⟨w, _, _, rfl⟩; exact norm_nonneg w⟩
        ⟨b j, hbj, ?_, (horth.1 j).symm⟩
      intro h0; have := horth.1 j; rw [h0, norm_zero] at this; norm_num at this
    · refine le_csInf ⟨1, b j, hbj, ?_, (horth.1 j).symm⟩ ?_
      · intro h0; have := horth.1 j; rw [h0, norm_zero] at this; norm_num at this
      · rintro _ ⟨v, hvS, hv0, rfl⟩
        obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hsub v hvS)
        have hc_ne : ∃ k : Fin n, c k ≠ 0 := by
          by_contra hall; push Not at hall
          exact hv0 (Finset.sum_eq_zero fun k _ ↦ by simp [hall k])
        obtain ⟨k₀, hk₀⟩ := hc_ne
        have hpyth : ‖∑ k : Fin n, c k • b k‖ ^ 2 = ∑ k : Fin n, ((c k : ℝ) ^ 2) := by
          have hreal : (∑ k : Fin n, c k • b k) = ∑ k : Fin n, (c k : ℝ) • b k :=
            Finset.sum_congr rfl fun k _ ↦ by ext r; simp [zsmul_eq_mul]
          rw [hreal, hpyth_finset (fun k ↦ (c k : ℝ)) Finset.univ]
        have hge1 : (1 : ℝ) ≤ ∑ k : Fin n, ((c k : ℝ) ^ 2) := by
          have hcases : c k₀ ≤ -1 ∨ 1 ≤ c k₀ := by omega
          have hsq : (1 : ℝ) ≤ (c k₀ : ℝ) ^ 2 := by
            exact_mod_cast (show (1 : ℤ) ≤ c k₀ ^ 2 by rcases hcases with h | h <;> nlinarith)
          exact le_trans hsq (Finset.single_le_sum (f := fun k : Fin n ↦ (c k : ℝ) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k₀))
        nlinarith [norm_nonneg (∑ k : Fin n, c k • b k)]
  have hproj_self : ∀ j k : Fin n, j ≤ k → gsoOrthogonalProj b j (b k) = b k := fun j k hjk ↦ by
    rw [← hgso k, gsoOrthogonalProj_gsoVec_of_le b hjk]
  refine ⟨⟨hli, hβ, hε0, hε1, hlov, fun j ↦ ?_⟩, ⟨hli, fun j ↦ ?_⟩⟩
  · rw [hgso j, horth.1 j]
    symm
    refine hshort_sub j _ ?_ ?_
    · rw [projectedBlockLattice_def]
      refine Submodule.subset_span ⟨b j, ⟨j, ⟨le_rfl, ?_⟩, rfl⟩, hproj_self j j le_rfl⟩
      simp only [Fin.le_iff_val_le_val]
      have := j.2; omega
    · intro v hv
      rw [projectedBlockLattice_def] at hv
      refine Submodule.span_induction ?_ (Submodule.zero_mem _)
        (fun _ _ _ _ ↦ Submodule.add_mem _) (fun a _ _ ↦ Submodule.smul_mem _ a) hv
      rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
      rw [hproj_self j k hk.1]
      exact Submodule.subset_span (Set.mem_range_self k)
  · rw [hgso j, horth.1 j]
    symm
    refine hshort_sub j _ ?_ ?_
    · rw [projectedTailLattice_def, Submodule.mem_map]
      exact ⟨b j, Submodule.subset_span (Set.mem_range_self j), hproj_self j j le_rfl⟩
    · intro v hv
      rw [projectedTailLattice_def, Submodule.mem_map] at hv
      rcases hv with ⟨w, hw, rfl⟩
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
        (fun a x _ hx ↦ by rw [map_zsmul]; exact Submodule.smul_mem _ a hx) hw
      rintro _ ⟨k, rfl⟩
      by_cases hjk : j ≤ k
      · rw [LinearMap.restrictScalars_apply, ContinuousLinearMap.coe_coe, hproj_self j k hjk]
        exact Submodule.subset_span (Set.mem_range_self k)
      · rw [LinearMap.restrictScalars_apply, ContinuousLinearMap.coe_coe,
          gsoOrthogonalProj_apply_of_lt b (not_le.mp hjk)]
        exact Submodule.zero_mem _

end EnumerationAndReducedBases

section CROSSParametersAndWitnesses

/-- Primality of the CROSS field modulus `p = 127`. -/
local instance instFactPrime127 : Fact (Nat.Prime 127) := ⟨by decide⟩

/-- `2 : ZMod 127` is a primitive `7`-th root of unity (`main.tex:897`). -/
theorem isPrimitiveRoot_two_127 : IsPrimitiveRoot (2 : ZMod 127) 7 := by
  refine (IsPrimitiveRoot.iff_def (2 : ZMod 127) 7).mpr ⟨by decide, fun l hl ↦ ?_⟩
  by_contra hndvd
  have hmod : (2 : ZMod 127) ^ (l % 7) = 1 := by
    have hdiv := Nat.div_add_mod l 7
    have h1 : (2 : ZMod 127) ^ l =
        ((2 : ZMod 127) ^ 7) ^ (l / 7) * (2 : ZMod 127) ^ (l % 7) := by
      rw [← pow_mul, ← pow_add, hdiv]
    rw [hl, show (2 : ZMod 127) ^ 7 = 1 by decide, one_pow, one_mul] at h1
    exact h1.symm
  have hlt : l % 7 < 7 := Nat.mod_lt l (by omega)
  have hne0 : l % 7 ≠ 0 := fun h ↦ hndvd (Nat.dvd_of_mod_eq_zero h)
  have hcases : l % 7 = 1 ∨ l % 7 = 2 ∨ l % 7 = 3 ∨ l % 7 = 4 ∨ l % 7 = 5 ∨ l % 7 = 6 := by omega
  rcases hcases with h | h | h | h | h | h <;> rw [h] at hmod <;> revert hmod <;> decide

/-- The CROSS-R-SDP multiplicative restriction subgroup
`E = {1, 2, 4, 8, 16, 32, 64} ⊆ ZMod 127` (`main.tex:897`). -/
def crossRestrictionSet : Finset (ZMod 127) :=
  rootPowers (2 : ZMod 127) 7

/-- Definitional unfolding of `crossRestrictionSet`. -/
theorem crossRestrictionSet_def :
    crossRestrictionSet = rootPowers (2 : ZMod 127) 7 := by rfl

/-- Explicit element list and cardinality `7` of `crossRestrictionSet`. -/
theorem crossRestrictionSet_eq_and_card :
    crossRestrictionSet = ({1, 2, 4, 8, 16, 32, 64} : Finset (ZMod 127)) ∧
      crossRestrictionSet.card = 7 := by
  refine ⟨?_, card_rootPowers isPrimitiveRoot_two_127⟩
  ext x
  rw [crossRestrictionSet_def, mem_rootPowers_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, hi, rfl⟩
    interval_cases i <;> decide
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, by omega, by decide⟩
    · exact ⟨1, by omega, by decide⟩
    · exact ⟨2, by omega, by decide⟩
    · exact ⟨3, by omega, by decide⟩
    · exact ⟨4, by omega, by decide⟩
    · exact ⟨5, by omega, by decide⟩
    · exact ⟨6, by omega, by decide⟩

/-- Truncated CROSS subset `{1, 2, ..., 2^(z' - 1)} ⊆ ZMod 127` (`tab:cross-ad`, `main.tex:897`). -/
def crossTruncSet (z' : ℕ) : Finset (ZMod 127) :=
  (Finset.range z').image fun i ↦ (2 : ZMod 127) ^ i

/-- Definitional unfolding of `crossTruncSet`. -/
theorem crossTruncSet_def (z' : ℕ) :
    crossTruncSet z' = (Finset.range z').image fun i ↦ (2 : ZMod 127) ^ i := by rfl

/-- Agreement between `crossTruncSet z'` and `rootPowers (2 : ZMod 127) z'`. -/
theorem crossTruncSet_eq_rootPowers (z' : ℕ) :
    crossTruncSet z' = rootPowers (2 : ZMod 127) z' := by
  rw [crossTruncSet_def, rootPowers_def]

/-- Nonemptiness of `crossTruncSet z'` for `1 ≤ z'`. -/
theorem crossTruncSet_nonempty {z' : ℕ} (hz1 : 1 ≤ z') : (crossTruncSet z').Nonempty :=
  ⟨1, by rw [crossTruncSet_eq_rootPowers]; exact one_mem_rootPowers _ hz1⟩

private lemma zmod127_val_add_eq_or_sub (x y : ZMod 127) :
    (x + y).val = x.val + y.val ∨ (x + y).val + 127 = x.val + y.val := by
  have hx := ZMod.val_lt x; have hy := ZMod.val_lt y
  have hcast : ((x.val + y.val : ℕ) : ZMod 127) = x + y := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hv := congrArg ZMod.val hcast; rw [ZMod.val_natCast] at hv; omega

private lemma zmod127_val_two_mul_of_lt {x : ZMod 127} (hx : x.val < 63) :
    ((2 : ZMod 127) * x).val = 2 * x.val := by
  have hcast : ((2 * x.val : ℕ) : ZMod 127) = (2 : ZMod 127) * x := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [← hcast, ZMod.val_natCast_of_lt (by omega)]

private lemma cross_diff_doubling_zero {a x₀ : ZMod 127} {z' : ℕ}
    (hsmall : ∀ j < z', (a * (2 : ZMod 127) ^ j - a * x₀).val < 42) :
    ∀ m < z',
      ((a * (2 : ZMod 127) ^ m - a * x₀).val : ℤ) - ((a - a * x₀).val : ℤ) =
        ((2 : ℤ) ^ m - 1) * (((a * 2 - a * x₀).val : ℤ) - ((a - a * x₀).val : ℤ)) := by
  have hstep : ∀ k : ℕ, k + 1 < z' →
      ((a * (2 : ZMod 127) ^ (k + 1) - a * x₀).val : ℤ) -
          ((a * (2 : ZMod 127) ^ k - a * x₀).val : ℤ) =
        (2 : ℤ) ^ k * (((a * 2 - a * x₀).val : ℤ) - ((a - a * x₀).val : ℤ)) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have ih_eq := ih (Nat.lt_of_succ_lt hm)
      let u₀ := a * (2 : ZMod 127) ^ m - a * x₀
      let u₁ := a * (2 : ZMod 127) ^ (m + 1) - a * x₀
      let u₂ := a * (2 : ZMod 127) ^ (m + 2) - a * x₀
      have hu0 : u₀.val < 42 := hsmall m (by omega)
      have hu1 : u₁.val < 42 := hsmall (m + 1) (by omega)
      have hu2 : u₂.val < 42 := hsmall (m + 2) hm
      have hint : (u₂.val : ℤ) - (u₁.val : ℤ) = 2 * ((u₁.val : ℤ) - (u₀.val : ℤ)) := by
        by_cases hle : u₀.val ≤ u₁.val
        · have hdiff1 : (u₁ - u₀).val = u₁.val - u₀.val := by
            have hc : ((u₁.val - u₀.val : ℕ) : ZMod 127) = u₁ - u₀ := by
              rw [Nat.cast_sub hle, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
            rw [← hc, ZMod.val_natCast_of_lt (by omega)]
          have h2diff : (u₂ - u₁).val = 2 * (u₁.val - u₀.val) := by
            rw [show u₂ - u₁ = (2 : ZMod 127) * (u₁ - u₀) by dsimp [u₀, u₁, u₂]; ring,
              zmod127_val_two_mul_of_lt (by omega), hdiff1]
          have hval := zmod127_val_add_eq_or_sub u₁ (u₂ - u₁)
          rw [add_sub_cancel, h2diff] at hval
          have : u₂.val = u₁.val + 2 * (u₁.val - u₀.val) := by omega
          omega
        · have hle' : u₁.val ≤ u₀.val := by omega
          have hdiff1 : (u₀ - u₁).val = u₀.val - u₁.val := by
            have hc : ((u₀.val - u₁.val : ℕ) : ZMod 127) = u₀ - u₁ := by
              rw [Nat.cast_sub hle', ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
            rw [← hc, ZMod.val_natCast_of_lt (by omega)]
          have h2diff : (u₁ - u₂).val = 2 * (u₀.val - u₁.val) := by
            rw [show u₁ - u₂ = (2 : ZMod 127) * (u₀ - u₁) by dsimp [u₀, u₁, u₂]; ring,
              zmod127_val_two_mul_of_lt (by omega), hdiff1]
          have hval := zmod127_val_add_eq_or_sub u₂ (u₁ - u₂)
          rw [add_sub_cancel, h2diff] at hval
          have : u₁.val = u₂.val + 2 * (u₀.val - u₁.val) := by omega
          omega
      dsimp only [u₀, u₁, u₂] at hint
      rw [hint, ih_eq]; ring
  intro m; induction m with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hd := hstep k hk; have ih_eq := ih (Nat.lt_of_succ_lt hk)
    have hpow2 : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := pow_succ' 2 k
    linear_combination hd + ih_eq - hpow2 * (((a * 2 - a * x₀).val : ℤ) - ((a - a * x₀).val : ℤ))

/-- Exact CROSS-R-SDP affine diameter theorem (`tab:cross-ad` "CROSS" column, `main.tex:897`):
for every `1 ≤ z' ≤ 7`, `crossTruncSet z' ⊆ crossRestrictionSet`, `(crossTruncSet z').card = z'`,
and `affineDiameter (crossTruncSet z') = 2 ^ (z' - 1) - 1` (`0, 1, 3, 7, 15, 31, 63`). -/
theorem affineDiameter_crossTruncSet {z' : ℕ} (hz1 : 1 ≤ z') (hz7 : z' ≤ 7) :
    crossTruncSet z' ⊆ crossRestrictionSet ∧
      (crossTruncSet z').card = z' ∧
      affineDiameter (crossTruncSet z') (crossTruncSet_nonempty hz1) = 2 ^ (z' - 1) - 1 := by
  have hsub : crossTruncSet z' ⊆ crossRestrictionSet := by
    rw [crossTruncSet_eq_rootPowers, crossRestrictionSet_def]; exact rootPowers_subset_of_le hz7
  have hcard : (crossTruncSet z').card = z' := by
    rw [crossTruncSet_eq_rootPowers]; exact card_rootPowers_of_le isPrimitiveRoot_two_127 hz7
  refine ⟨hsub, hcard, le_antisymm ?_ ?_⟩
  · refine le_trans (affineDiameter_le_of_ne_zero _ (crossTruncSet_nonempty hz1)
      one_ne_zero (-1)) (Finset.sup'_le _ _ fun x hx ↦ ?_)
    rw [crossTruncSet_eq_rootPowers, mem_rootPowers_iff] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    have hi7 : i < 7 := lt_of_lt_of_le hi hz7
    have hpow_pos : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by omega)
    have hcast : ((2 ^ i - 1 : ℕ) : ZMod 127) = (1 : ZMod 127) * (2 : ZMod 127) ^ i + (-1) := by
      rw [Nat.cast_sub hpow_pos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, one_mul,
        sub_eq_add_neg]
    rw [← hcast, ZMod.val_natCast_of_lt (by interval_cases i <;> omega)]
    have := Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.le_sub_one_of_lt hi)
    omega
  · by_cases hz_eq1 : z' = 1
    · subst hz_eq1; simp
    · obtain ⟨a, ha0, b, _, hle, x₀, hx₀_mem, hax0⟩ :=
        exists_affineShift_eq_affineDiameter (crossTruncSet z') (crossTruncSet_nonempty hz1)
      have hb_eq : b = -(a * x₀) := eq_neg_of_add_eq_zero_right hax0
      by_contra hlt
      have hd_lt : affineDiameter (crossTruncSet z') (crossTruncSet_nonempty hz1) <
          2 ^ (z' - 1) - 1 := not_le.mp hlt
      by_cases hz_eq7 : z' = 7
      · subst hz_eq7
        rw [crossTruncSet_eq_rootPowers, mem_rootPowers_iff] at hx₀_mem
        obtain ⟨j₀, _, rfl⟩ := hx₀_mem
        let c : ZMod 127 := a * (2 : ZMod 127) ^ j₀
        have hc0 : c ≠ 0 := mul_ne_zero ha0 (pow_ne_zero _ (by decide))
        have hc_pos : 0 < c.val := Nat.pos_of_ne_zero fun h ↦ hc0 (ZMod.val_injective 127 h)
        have hc_lt : ∀ k < 7, (c * (2 : ZMod 127) ^ k - c).val < 63 := by
          intro k _
          have hmem : (2 : ZMod 127) ^ ((j₀ + k) % 7) ∈ crossTruncSet 7 := by
            rw [crossTruncSet_eq_rootPowers, mem_rootPowers_iff]
            exact ⟨(j₀ + k) % 7, Nat.mod_lt _ (by omega), rfl⟩
          have hpow7 : (2 : ZMod 127) ^ ((j₀ + k) % 7) = (2 : ZMod 127) ^ (j₀ + k) := by
            conv_rhs => rw [← Nat.div_add_mod (j₀ + k) 7, pow_add, pow_mul,
              show (2 : ZMod 127) ^ 7 = 1 by decide, one_pow, one_mul]
          have hjb := hle _ hmem
          rw [hpow7, pow_add, hb_eq, ← mul_assoc, ← sub_eq_add_neg] at hjb
          exact lt_of_le_of_lt hjb hd_lt
        have hc1 : c.val < 63 := by
          have h1 := hc_lt 1 (by omega)
          rwa [pow_one, show c * 2 - c = c by ring] at h1
        have h63c : (63 * c.val) % 127 < 63 := by
          have h6 := hc_lt 6 (by omega)
          have hcast : ((63 * c.val : ℕ) : ZMod 127) = c * 2 ^ 6 - c := by
            push_cast; rw [ZMod.natCast_zmod_val]; ring
          rwa [← hcast, ZMod.val_natCast] at h6
        have h31c : (31 * c.val) % 127 < 63 := by
          have h5 := hc_lt 5 (by omega)
          have hcast : ((31 * c.val : ℕ) : ZMod 127) = c * 2 ^ 5 - c := by
            push_cast; rw [ZMod.natCast_zmod_val]; ring
          rwa [← hcast, ZMod.val_natCast] at h5
        have h15c : (15 * c.val) % 127 < 63 := by
          have h4 := hc_lt 4 (by omega)
          have hcast : ((15 * c.val : ℕ) : ZMod 127) = c * 2 ^ 4 - c := by
            push_cast; rw [ZMod.natCast_zmod_val]; ring
          rwa [← hcast, ZMod.val_natCast] at h4
        have h7c : (7 * c.val) % 127 < 63 := by
          have h3 := hc_lt 3 (by omega)
          have hcast : ((7 * c.val : ℕ) : ZMod 127) = c * 2 ^ 3 - c := by
            push_cast; rw [ZMod.natCast_zmod_val]; ring
          rwa [← hcast, ZMod.val_natCast] at h3
        have h3c : (3 * c.val) % 127 < 63 := by
          have h2 := hc_lt 2 (by omega)
          have hcast : ((3 * c.val : ℕ) : ZMod 127) = c * 2 ^ 2 - c := by
            push_cast; rw [ZMod.natCast_zmod_val]; ring
          rwa [← hcast, ZMod.val_natCast] at h2
        interval_cases c.val <;> omega
      · have hz6 : z' ≤ 6 := by omega
        have hlt' : ∀ j < z', (a * (2 : ZMod 127) ^ j - a * x₀).val < 2 ^ (z' - 1) - 1 := by
          intro j hj
          have hjb := hle ((2 : ZMod 127) ^ j) (by
            rw [crossTruncSet_eq_rootPowers, mem_rootPowers_iff]; exact ⟨j, hj, rfl⟩)
          rw [hb_eq, ← sub_eq_add_neg] at hjb
          exact lt_of_le_of_lt hjb hd_lt
        have hd_le : 2 ^ (z' - 1) - 1 ≤ 31 := by interval_cases z' <;> omega
        have hsmall : ∀ j < z', (a * (2 : ZMod 127) ^ j - a * x₀).val < 42 := fun j hj ↦
          lt_of_lt_of_le (hlt' j hj) (by omega)
        have hsum := cross_diff_doubling_zero hsmall (z' - 1) (by omega)
        have hne10 : ((a * 2 - a * x₀).val : ℤ) - ((a - a * x₀).val : ℤ) ≠ 0 := by
          intro hzero
          have heq_zmod : a * 2 - a * x₀ = a - a * x₀ := ZMod.val_injective 127 (by omega)
          exact ha0 (by linear_combination heq_zmod)
        have hp1 : 1 ≤ 2 ^ (z' - 1) := Nat.one_le_pow _ 2 (by omega)
        have hulast := hlt' (z' - 1) (by omega)
        have hu0 : (a - a * x₀).val < 2 ^ (z' - 1) - 1 := by simpa using hlt' 0 (by omega)
        have hcast_d : ((2 ^ (z' - 1) - 1 : ℕ) : ℤ) = (2 : ℤ) ^ (z' - 1) - 1 := by
          rw [Int.ofNat_sub hp1]; simp
        have hulast_z : ((a * (2 : ZMod 127) ^ (z' - 1) - a * x₀).val : ℤ) <
            (2 : ℤ) ^ (z' - 1) - 1 := hcast_d ▸ Int.ofNat_lt.mpr hulast
        have hu0_z : ((a - a * x₀).val : ℤ) < (2 : ℤ) ^ (z' - 1) - 1 :=
          hcast_d ▸ Int.ofNat_lt.mpr hu0
        have h0_nonneg : (0 : ℤ) ≤ ((a - a * x₀).val : ℤ) := Int.natCast_nonneg _
        have hlast_nonneg : (0 : ℤ) ≤ ((a * (2 : ZMod 127) ^ (z' - 1) - a * x₀).val : ℤ) :=
          Int.natCast_nonneg _
        have hd_pos : (0 : ℤ) < (2 : ℤ) ^ (z' - 1) - 1 := by
          have : 2 ≤ 2 ^ (z' - 1) := by interval_cases z' <;> omega
          have hz2 : (2 : ℤ) ≤ (2 : ℤ) ^ (z' - 1) := by exact_mod_cast this
          linarith
        rcases lt_or_gt_of_ne hne10 with hneg | hpos
        · have : ((a * 2 - a * x₀).val : ℤ) - ((a - a * x₀).val : ℤ) ≤ -1 := by omega
          nlinarith
        · have : 1 ≤ ((a * 2 - a * x₀).val : ℤ) - ((a - a * x₀).val : ℤ) := by omega
          nlinarith

/-- Four-repetition median amplification probability `1 - (1 / 2) ^ 4 = 15 / 16` (`≈ 94%`) in the
Hybrid-`List-CVP` attack (`main.tex:1239`). -/
theorem hybridListCVP_four_repeats_prob :
    1 - (1 / 2 : ℝ) ^ 4 = (15 / 16 : ℝ) := by
  norm_num

/-- Truncation probability upper bound (`main.tex:1246`): for `z' ≤ 3` and `1 ≤ n`, the CROSS
truncation probability `(z' / 7) ^ n` is strictly less than `2 ^ (-n)`. -/
theorem crossTrunc_prob_lt_two_rpow_neg {z' n : ℕ} (hz' : z' ≤ 3) (hn : 1 ≤ n) :
    ((z' : ℝ) / 7) ^ n < (2 : ℝ) ^ (-(n : ℝ)) := by
  have hbase : (z' : ℝ) / 7 < (1 / 2 : ℝ) := by
    have hz3 : (z' : ℝ) ≤ 3 := by exact_mod_cast hz'
    linarith
  have hn0 : n ≠ 0 := by omega
  have hpow : ((z' : ℝ) / 7) ^ n < (1 / 2 : ℝ) ^ n :=
    pow_lt_pow_left₀ hbase (by positivity) hn0
  have hrhs : (1 / 2 : ℝ) ^ n = (2 : ℝ) ^ (-(n : ℝ)) := by
    rw [one_div, inv_pow, Real.rpow_neg (by positivity), Real.rpow_natCast]
  rwa [hrhs] at hpow

/-- Concrete full-row-rank `2 × 4` parity-check matrix over `ZMod 127` (`n = 4, k = 2`). -/
def crossWitnessH : Matrix (Fin (4 - 2)) (Fin 4) (ZMod 127) :=
  Matrix.of ![![1, 0, 3, 5], ![0, 1, 2, 7]]

/-- Concrete non-constant planted error vector `![1, 2, 4, 8]` with entries in
`crossRestrictionSet`. -/
def crossWitnessError : Fin 4 → ZMod 127 :=
  ![1, 2, 4, 8]

/-- Concrete syndrome `crossWitnessH *ᵥ crossWitnessError` over `ZMod 127`. -/
def crossWitnessSyndrome : Fin (4 - 2) → ZMod 127 :=
  crossWitnessH *ᵥ crossWitnessError

/-- Explicit injective enumeration `r : Fin 7 ↪ ZMod 127` of `crossRestrictionSet`. -/
def crossWitnessEmbedding : Fin 7 ↪ ZMod 127 where
  toFun := ![1, 2, 4, 8, 16, 32, 64]
  inj' i j hij := by fin_cases i <;> fin_cases j <;> revert hij <;> decide

/-- `crossWitnessH` has linearly independent rows over `ZMod 127`. -/
theorem linearIndependent_row_crossWitnessH :
    LinearIndependent (ZMod 127) crossWitnessH.row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  fin_cases i
  · simpa [crossWitnessH, Fin.sum_univ_two] using congrFun hg 0
  · simpa [crossWitnessH, Fin.sum_univ_two] using congrFun hg 1

/-- Range of `crossWitnessEmbedding` equals `(crossRestrictionSet : Set (ZMod 127))`. -/
theorem range_crossWitnessEmbedding :
    Set.range crossWitnessEmbedding = (crossRestrictionSet : Set (ZMod 127)) := by
  ext x
  rw [Set.mem_range, Finset.mem_coe, crossRestrictionSet_def, mem_rootPowers_iff]
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j
    · exact ⟨0, by omega, by decide⟩
    · exact ⟨1, by omega, by decide⟩
    · exact ⟨2, by omega, by decide⟩
    · exact ⟨3, by omega, by decide⟩
    · exact ⟨4, by omega, by decide⟩
    · exact ⟨5, by omega, by decide⟩
    · exact ⟨6, by omega, by decide⟩
  · rintro ⟨i, hi, rfl⟩
    interval_cases i
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨5, by decide⟩
    · exact ⟨6, by decide⟩

/-- Joint non-vacuity and simultaneous satisfiability of all cross-paradigm reductions on a single
non-degenerate `ZMod 127` `ResSD` instance (`n = 4, k = 2, z = 7`, non-constant planted solution
`crossWitnessError = ![1, 2, 4, 8]`): verifies simultaneously `multRand_prob_preserve`,
`multTrunc_prob_recover` (`z' = 3`), `resReg_liftSolver_successProb`, `cvpResSDEquiv` (`127 ≠ 2`),
`exists_direct_listCVP_embedding`, and `exists_direct_listSVP_embedding` (`2 < 4`). -/
theorem crossWitness_joint_satisfiability :
    crossWitnessError 0 ≠ crossWitnessError 1 ∧
    crossWitnessError ∈
      resSDSolutions crossWitnessH crossWitnessSyndrome (crossRestrictionSet : Set (ZMod 127)) ∧
    (∀ alg : PMF (Option (Fin 4 → ZMod 127)),
      solverSuccessProb (mapSolver alg fun e' i ↦ e' i * (crossWitnessError i)⁻¹)
          (resSDSolutions crossWitnessH crossWitnessSyndrome
            (crossRestrictionSet : Set (ZMod 127))) =
        solverSuccessProb alg
          (resSDSolutions (multRandH crossWitnessH crossWitnessError) crossWitnessSyndrome
            (crossRestrictionSet : Set (ZMod 127)))) ∧
    (∀ alg : PMF (Option (Fin 4 → ZMod 127)),
      solverSuccessProb alg
          (resSDSolutions (multRandH crossWitnessH crossWitnessError) crossWitnessSyndrome
            (rootPowers (2 : ZMod 127) 3 : Set (ZMod 127))) ≤
        solverSuccessProb (mapSolver alg fun x' i ↦ x' i * (crossWitnessError i)⁻¹)
          (resSDSolutions crossWitnessH crossWitnessSyndrome
            (crossRestrictionSet : Set (ZMod 127)))) ∧
    (∀ alg : PMF (Option (Fin 4 × Fin 7 → ZMod 127)),
      solverSuccessProb (regularToResSolver crossWitnessEmbedding alg)
          (resSDSolutions crossWitnessH crossWitnessSyndrome
            (Set.range crossWitnessEmbedding)) =
        solverSuccessProb alg
          (regSDSolutions (regularH crossWitnessH crossWitnessEmbedding)
            (regularS crossWitnessSyndrome))) ∧
    (∃ yTilde : Fin 4 × Fin 7 → ZMod 127,
      regularH crossWitnessH crossWitnessEmbedding *ᵥ yTilde = regularS crossWitnessSyndrome ∧
      Nonempty
        (cvpSolutions (regularCVPLattice crossWitnessH crossWitnessEmbedding)
          (regularCVPTarget yTilde) ≃
          resSDSolutions crossWitnessH crossWitnessSyndrome
            (Set.range crossWitnessEmbedding))) ∧
    ZLattice.covolume (directCVPLattice crossWitnessH) = (127 : ℝ) ^ (4 - 2) ∧
    ZLattice.covolume
        (directSVPLattice (by omega : 0 < 4 - 2) crossWitnessH crossWitnessSyndrome 18) =
      (127 : ℝ) ^ (4 - 2 - 1) := by
  have he_mem : ∀ i : Fin 4, crossWitnessError i ∈ rootPowers (2 : ZMod 127) 7 := by
    intro i
    rw [mem_rootPowers_iff]
    fin_cases i
    · exact ⟨0, by omega, by decide⟩
    · exact ⟨1, by omega, by decide⟩
    · exact ⟨2, by omega, by decide⟩
    · exact ⟨3, by omega, by decide⟩
  have he_res : crossWitnessError ∈
      resSDSolutions crossWitnessH crossWitnessSyndrome
        (crossRestrictionSet : Set (ZMod 127)) :=
    mem_resSDSolutions_iff.mpr ⟨he_mem, rfl⟩
  have he_range : crossWitnessError ∈
      resSDSolutions crossWitnessH crossWitnessSyndrome (Set.range crossWitnessEmbedding) := by
    rwa [range_crossWitnessEmbedding]
  obtain ⟨yTilde, hyTilde⟩ :=
    exists_regularH_mulVec_eq_regularS linearIndependent_row_crossWitnessH
      (r := crossWitnessEmbedding) (by omega) crossWitnessSyndrome
  have hcvp := exists_direct_listCVP_embedding (by omega : 2 ≤ 4) crossWitnessH
    linearIndependent_row_crossWitnessH crossWitnessSyndrome 18
  have hsvp := exists_direct_listSVP_embedding (by omega : 2 < 4) crossWitnessH
    linearIndependent_row_crossWitnessH crossWitnessSyndrome 18
  obtain ⟨_, _, _, _, _, _, rfl, hcov_cvp, _⟩ := hcvp.2
  obtain ⟨_, _, _, _, _, rfl, hcov_svp, _⟩ := hsvp.2
  exact ⟨by decide, he_res,
    multRand_prob_preserve isPrimitiveRoot_two_127 (by omega) crossWitnessH
      crossWitnessSyndrome he_mem,
    multTrunc_prob_recover isPrimitiveRoot_two_127 (by omega) (by omega) crossWitnessH
      crossWitnessSyndrome he_mem,
    resReg_liftSolver_successProb crossWitnessH crossWitnessEmbedding crossWitnessSyndrome,
    ⟨yTilde, hyTilde, ⟨cvpResSDEquiv (by decide : 127 ≠ 2) hyTilde ⟨crossWitnessError, he_range⟩⟩⟩,
    hcov_cvp, hcov_svp⟩

end CROSSParametersAndWitnesses

end Papers.arxiv_2604_09292
