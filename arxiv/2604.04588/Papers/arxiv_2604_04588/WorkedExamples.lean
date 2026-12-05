module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Magnot, "Noisy Nonreciprocal
   Pairwise Comparisons: Scale Variation, Noise Calibration, and Admissible Ranking Regions",
   arXiv:2604.04588 (v1), https://arxiv.org/abs/2604.04588. Original paper copyright (c) 2026
   Jean-Pierre Magnot, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Papers.arxiv_2604_04588.FiniteSampleMoments

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Implemented Worked Examples and Scale-Deformation Parameter Study

Formalizes the worked `4 × 4` example, local Gaussian perturbation probability model, and
one-parameter scale-deformation calibration study of `arXiv:2604.04588v1`
(`main_19_.tex`, Sections 7.1--7.3).

## Main declarations

* `Papers.«arxiv-2604.04588».IsStrictRankingAdmissible`,
  `Papers.«arxiv-2604.04588».isStrictRankingAdmissible_iff_exists_perm`,
  `Papers.«arxiv-2604.04588».not_isStrictRankingAdmissible_of_three_cycle`: strict ranking
  admissibility, permutation characterization for reciprocal matrices, and three-cycle obstruction.
* `Papers.«arxiv-2604.04588».ex1LatentScores`, `Papers.«arxiv-2604.04588».ex1LatentMatrix`,
  `Papers.«arxiv-2604.04588».ex1ObservedMatrix`, `Papers.«arxiv-2604.04588».ex1Perturbation`,
  `Papers.«arxiv-2604.04588».brutalProjection_ex1ObservedMatrix`,
  `Papers.«arxiv-2604.04588».not_isStrictRankingAdmissible_ex1`,
  `Papers.«arxiv-2604.04588».uHat_ex1ObservedMatrix`,
  `Papers.«arxiv-2604.04588».not_mem_latent_rankingRegion_ex1`: Section 7.1 Steps 1--5 worked
  `4 × 4` example exhibiting non-admissibility and strict ranking reversal.
* `Papers.«arxiv-2604.04588».ex1NoiseLaw`, `Papers.«arxiv-2604.04588».ex1NonAdmissibleProb`,
  `Papers.«arxiv-2604.04588».ex1WrongRankingProb`, `Papers.«arxiv-2604.04588».ex1BothProb`,
  `Papers.«arxiv-2604.04588».ex1Probs_zero`, `Papers.«arxiv-2604.04588».ex1BothProb_pos`:
  Section 7.1 Step 6 local Gaussian perturbation model and strict positivity for all `σ > 0`.
* `Papers.«arxiv-2604.04588».ex2LatentScores`, `Papers.«arxiv-2604.04588».ex2ScaleProfile`,
  `Papers.«arxiv-2604.04588».ex2ScaleVector`, `Papers.«arxiv-2604.04588».ex2ObservedMatrix`,
  `Papers.«arxiv-2604.04588».isRankingCompatible_ex2`,
  `Papers.«arxiv-2604.04588».uHat_ex2ObservedMatrix_eq`,
  `Papers.«arxiv-2604.04588».residualMatrix_ex2ObservedMatrix_eq`,
  `Papers.«arxiv-2604.04588».integral_IC2_brutal_ex2`,
  `Papers.«arxiv-2604.04588».integral_IR2_brutal_ex2`: Section 7.2 Steps 1--5 scale-deformation
  family, compatibility threshold `τ < 9 / 8`, structured `τ`-invariance, and brutal indicator
  expectations (`\label{eq:IC2brutal_tau}`, `\label{eq:IR2brutal_tau}`).
* `Papers.«arxiv-2604.04588».ex2ApparentSigmaSqBrutal`,
  `Papers.«arxiv-2604.04588».ex2ApparentSigmaBrutal`,
  `Papers.«arxiv-2604.04588».ex2ApparentRhoBrutal`,
  `Papers.«arxiv-2604.04588».strictMonoOn_ex2ApparentSigmaBrutal`,
  `Papers.«arxiv-2604.04588».strictMonoOn_ex2ApparentRhoBrutal`,
  `Papers.«arxiv-2604.04588».scaleDeformationRatio_ex2`,
  `Papers.«arxiv-2604.04588».scaleImpactIndex_ex2`,
  `Papers.«arxiv-2604.04588».ex2_table_at_zero`, `Papers.«arxiv-2604.04588».ex2_table_at_half`,
  `Papers.«arxiv-2604.04588».ex2_table_at_one`: Section 7.2 Step 6 apparent brutal calibration
  curves, population diagnostics `\Lambda(\tau)` and `\Gamma(\tau)`, monotonicity, and table bounds.

## Source correspondence

* `main_19_.tex` (`arXiv:2604.04588v1`), Sections 7.1--7.3.
-/

public section

noncomputable section

open MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators NNReal

namespace Papers.arxiv_2604_04588

attribute [local instance] WorkingNoiseSpace.mΩ WorkingNoiseSpace.hP

/-! ### Section 7.1: Strict Ranking Admissibility and Worked `4 × 4` Example -/

section StrictRankingAdmissibility

/-- A comparison matrix `M` is admissible for strict ranking if its off-diagonal sign pattern is
compatible with some injective score vector `u : ι → ℝ`. -/
def IsStrictRankingAdmissible {ι : Type*} (M : Matrix ι ι ℝ) : Prop :=
  ∃ u : ι → ℝ, Function.Injective u ∧ IsRankingCompatible M u

/-- Characterization of `IsStrictRankingAdmissible`. -/
@[simp, grind =]
theorem isStrictRankingAdmissible_iff {ι : Type*} (M : Matrix ι ι ℝ) :
    IsStrictRankingAdmissible M ↔ ∃ u : ι → ℝ, Function.Injective u ∧ IsRankingCompatible M u := by
  rfl

private lemma pos_of_sign_eq_one {x : ℝ} (hx : Real.sign x = 1) : 0 < x := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · rw [Real.sign_of_neg hlt] at hx; norm_num at hx
  · rw [Real.sign_zero] at hx; norm_num at hx
  · exact hgt

private lemma neg_of_sign_eq_neg_one {x : ℝ} (hx : Real.sign x = -1) : x < 0 := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · exact hlt
  · rw [Real.sign_zero] at hx; norm_num at hx
  · rw [Real.sign_of_pos hgt] at hx; norm_num at hx

/-- For a reciprocal matrix `M` on a finite index type `ι`, strict ranking admissibility is
equivalent to the existence of `perm : Fin (Fintype.card ι) ≃ ι` with `0 < M (perm a) (perm b)`
for all `a < b`. -/
theorem isStrictRankingAdmissible_iff_exists_perm {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : IsReciprocal M) :
    IsStrictRankingAdmissible M ↔ ∃ perm : Fin (Fintype.card ι) ≃ ι,
      ∀ a b : Fin (Fintype.card ι), a < b → 0 < M (perm a) (perm b) := by
  rw [isStrictRankingAdmissible_iff]
  refine ⟨fun ⟨u, hinj, hcomp⟩ ↦ ?_, fun ⟨perm, hpos⟩ ↦ ?_⟩
  · let e := Fintype.equivFin ι
    let f : Fin (Fintype.card ι) → ℝ := u ∘ e.symm
    let perm : Fin (Fintype.card ι) ≃ ι := (Tuple.sortDesc f).trans e.symm
    have hstrict : StrictAnti (u ∘ perm) :=
      (Tuple.antitone_sortDesc f).strictAnti_of_injective (hinj.comp perm.injective)
    refine ⟨perm, fun a b hab ↦ pos_of_sign_eq_one ?_⟩
    have hlt : u (perm b) < u (perm a) := hstrict hab
    rw [(isRankingCompatible_iff M u).mp hcomp (perm.injective.ne hab.ne),
      Real.sign_of_pos (sub_pos.mpr hlt)]
  · let u : ι → ℝ := fun i ↦ -((perm.symm i : ℕ) : ℝ)
    have hinj : Function.Injective u := fun i j hij ↦
      perm.symm.injective (Fin.ext (Nat.cast_injective (R := ℝ) (neg_injective hij)))
    refine ⟨u, hinj, (isRankingCompatible_iff M u).mpr fun i j hij ↦ ?_⟩
    rcases lt_or_gt_of_ne (perm.symm.injective.ne hij) with hab | hba
    · have hm : 0 < M i j := by simpa using hpos (perm.symm i) (perm.symm j) hab
      have hcast : ((perm.symm i : ℕ) : ℝ) < ((perm.symm j : ℕ) : ℝ) := Nat.cast_lt.mpr hab
      rw [Real.sign_of_pos hm, Real.sign_of_pos (by dsimp only [u]; linarith)]
    · have hm_ji : 0 < M j i := by simpa using hpos (perm.symm j) (perm.symm i) hba
      have hm : M i j < 0 := by linarith [(isReciprocal_iff M).mp hM j i]
      have hcast : ((perm.symm j : ℕ) : ℝ) < ((perm.symm i : ℕ) : ℝ) := Nat.cast_lt.mpr hba
      rw [Real.sign_of_neg hm, Real.sign_of_neg (by dsimp only [u]; linarith)]

/-- Section 7.1 Step 4 three-cycle criterion: if `M i j < 0`, `M j k < 0`, and `0 < M i k` for
pairwise distinct `i, j, k`, then `M` is not admissible for any strict ranking. -/
theorem not_isStrictRankingAdmissible_of_three_cycle {ι : Type*} {M : Matrix ι ι ℝ} {i j k : ι}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (h1 : M i j < 0) (h2 : M j k < 0) (h3 : 0 < M i k) : ¬ IsStrictRankingAdmissible M := by
  rintro ⟨u, -, hcomp⟩
  rw [isRankingCompatible_iff] at hcomp
  have hu1 := neg_of_sign_eq_neg_one ((hcomp hij).symm.trans (Real.sign_of_neg h1))
  have hu2 := neg_of_sign_eq_neg_one ((hcomp hjk).symm.trans (Real.sign_of_neg h2))
  have hu3 := pos_of_sign_eq_one ((hcomp hik).symm.trans (Real.sign_of_pos h3))
  linarith

end StrictRankingAdmissibility

section WorkedExampleOne

private lemma rankingGap_fin4_of_antitone {u : Fin 4 → ℝ} (hu : Antitone u) :
    rankingGap u = min (u 0 - u 1) (min (u 1 - u 2) (u 2 - u 3)) := by
  rw [rankingGap_def, dite_eq_left (by decide : 1 < Fintype.card (Fin 4))]
  dsimp only
  let f : Fin (Fintype.card (Fin 4) - 1) → ℝ := fun k ↦
    decreasingScores u ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩ -
      decreasingScores u ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩
  change Finset.univ.inf' _ f = _
  have hf : ∀ k : Fin (Fintype.card (Fin 4) - 1),
      f k = u ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩ - u ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ := by
    intro k; dsimp only [f]; rw [decreasingScores_of_antitone hu, decreasingScores_of_antitone hu]
    rfl
  refine le_antisymm (le_min ?_ (le_min ?_ ?_)) (Finset.le_inf' _ _ fun k _ ↦ ?_)
  · have h := Finset.inf'_le f (Finset.mem_univ ⟨0, by decide⟩); rwa [hf] at h
  · have h := Finset.inf'_le f (Finset.mem_univ ⟨1, by decide⟩); rwa [hf] at h
  · have h := Finset.inf'_le f (Finset.mem_univ ⟨2, by decide⟩); rwa [hf] at h
  · rw [hf]; fin_cases k
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)

/-- Latent centered score vector `u = (0.15, 0.05, 0, -0.20)` of Section 7.1 Step 1. -/
def ex1LatentScores : Fin 4 → ℝ := ![0.15, 0.05, 0, -0.20]

/-- Definitional unfolding of `ex1LatentScores`. -/
theorem ex1LatentScores_def : ex1LatentScores = ![0.15, 0.05, 0, -0.20] := by rfl

/-- `ex1LatentScores` is centered (`\sum_i u_i = 0`). -/
theorem isCentered_ex1LatentScores : IsCentered ex1LatentScores := by
  rw [isCentered_iff, ex1LatentScores_def, Fin.sum_univ_four]; norm_num

/-- `ex1LatentScores` induces the strict ranking `1 ≻ 2 ≻ 3 ≻ 4` (`StrictAnti`). -/
theorem strictAnti_ex1LatentScores : StrictAnti ex1LatentScores := by
  intro a b hab; rw [ex1LatentScores_def]; fin_cases a <;> fin_cases b <;> simp_all <;> norm_num

/-- `ex1LatentScores` belongs to the identity strict ranking region `\mathcal R(1, 2, 3, 4)`. -/
theorem mem_rankingRegion_ex1LatentScores :
    WithLp.toLp 2 ex1LatentScores ∈ rankingRegion (ι := Fin 4) (Equiv.refl (Fin 4)) :=
  (mem_rankingRegion (ι := Fin 4) (Equiv.refl (Fin 4)) _).mpr
    ⟨(mem_centeredEuclideanSubmodule _).mpr
      ((isCentered_iff ex1LatentScores).mp isCentered_ex1LatentScores),
      fun _ _ hab ↦ strictAnti_ex1LatentScores hab⟩

/-- Minimum consecutive separation `\mathrm{gap}(u) = 0.05` of `ex1LatentScores`. -/
theorem rankingGap_ex1LatentScores : rankingGap ex1LatentScores = 0.05 := by
  rw [rankingGap_fin4_of_antitone strictAnti_ex1LatentScores.antitone, ex1LatentScores_def]
  norm_num

/-- Latent reciprocal additively consistent matrix `A_{ij} = u_i - u_j` of Section 7.1 Step 1. -/
def ex1LatentMatrix : Matrix (Fin 4) (Fin 4) ℝ := rankMatrix ex1LatentScores

/-- Definitional unfolding of `ex1LatentMatrix`. -/
theorem ex1LatentMatrix_def : ex1LatentMatrix = rankMatrix ex1LatentScores := by rfl

/-- `ex1LatentMatrix` is reciprocal. -/
theorem isReciprocal_ex1LatentMatrix : IsReciprocal ex1LatentMatrix :=
  ex1LatentMatrix_def ▸ isReciprocal_rankMatrix ex1LatentScores

/-- `ex1LatentMatrix` is additively consistent. -/
theorem isAdditivelyConsistent_ex1LatentMatrix : IsAdditivelyConsistent ex1LatentMatrix :=
  ex1LatentMatrix_def ▸ isAdditivelyConsistent_rankMatrix ex1LatentScores

/-- Explicit `4 × 4` entries of `ex1LatentMatrix` in Section 7.1 Step 1. -/
theorem ex1LatentMatrix_eq : ex1LatentMatrix = Matrix.of
    ![![0, 0.10, 0.15, 0.35], ![-0.10, 0, 0.05, 0.25],
      ![-0.15, -0.05, 0, 0.20], ![-0.35, -0.25, -0.20, 0]] := by
  ext i j; rw [ex1LatentMatrix_def, rankMatrix_apply, ex1LatentScores_def]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Noisy nonreciprocal observed `4 × 4` matrix `X` of Section 7.1 Step 2. -/
def ex1ObservedMatrix : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
  ![![0, -0.07, 0.03, 0.08], ![0.13, 0, -0.10, 0.06],
    ![-0.01, 0.06, 0, 0.01], ![-0.12, -0.04, -0.03, 0]]

/-- Definitional unfolding of `ex1ObservedMatrix`. -/
theorem ex1ObservedMatrix_def : ex1ObservedMatrix = Matrix.of
    ![![0, -0.07, 0.03, 0.08], ![0.13, 0, -0.10, 0.06],
      ![-0.01, 0.06, 0, 0.01], ![-0.12, -0.04, -0.03, 0]] := by rfl

/-- Explicit perturbation matrix `B = X - A` of Section 7.1 Step 2. -/
def ex1Perturbation : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of
  ![![0, -0.17, -0.12, -0.27], ![0.23, 0, -0.15, -0.19],
    ![0.14, 0.11, 0, -0.19], ![0.23, 0.21, 0.17, 0]]

/-- Definitional unfolding of `ex1Perturbation`. -/
theorem ex1Perturbation_def : ex1Perturbation = Matrix.of
    ![![0, -0.17, -0.12, -0.27], ![0.23, 0, -0.15, -0.19],
      ![0.14, 0.11, 0, -0.19], ![0.23, 0.21, 0.17, 0]] := by rfl

/-- Additive decomposition `X = A + B` in Section 7.1 Step 2. -/
theorem ex1ObservedMatrix_eq_add : ex1ObservedMatrix = ex1LatentMatrix + ex1Perturbation := by
  ext i j; rw [ex1ObservedMatrix_def, Matrix.add_apply, ex1LatentMatrix_eq, ex1Perturbation_def]
  fin_cases i <;> fin_cases j <;> norm_num

/-- `ex1ObservedMatrix` is nonreciprocal (`x_{12} = -0.07 ≠ -x_{21} = -0.13`). -/
theorem not_isReciprocal_ex1ObservedMatrix : ¬ IsReciprocal ex1ObservedMatrix := by
  intro hrec; have h01 := (isReciprocal_iff ex1ObservedMatrix).mp hrec 0 1
  rw [ex1ObservedMatrix_def] at h01; norm_num at h01

/-- Explicit brutal reciprocal projection `X^\sharp = (X - Xᵀ) / 2` in Section 7.1 Step 3. -/
theorem brutalProjection_ex1ObservedMatrix : brutalProjection ex1ObservedMatrix = Matrix.of
    ![![0, -0.10, 0.02, 0.10], ![0.10, 0, -0.08, 0.05],
      ![-0.02, 0.08, 0, 0.02], ![-0.10, -0.05, -0.02, 0]] := by
  ext i j; rw [brutalProjection_apply, ex1ObservedMatrix_def]
  fin_cases i <;> fin_cases j <;> norm_num

/-- `brutalProjection ex1ObservedMatrix` is reciprocal. -/
theorem isReciprocal_brutalProjection_ex1ObservedMatrix :
    IsReciprocal (brutalProjection ex1ObservedMatrix) :=
  brutalProjection_def ex1ObservedMatrix ▸ isReciprocal_antisymmPart ex1ObservedMatrix

/-- Section 7.1 Step 4: `brutalProjection ex1ObservedMatrix` has the cycle `2 ≻ 1`, `3 ≻ 2`,
`1 ≻ 3` and is therefore non-admissible for any strict ranking. -/
theorem not_isStrictRankingAdmissible_ex1 :
    ¬ IsStrictRankingAdmissible (brutalProjection ex1ObservedMatrix) := by
  refine not_isStrictRankingAdmissible_of_three_cycle
    (i := (0 : Fin 4)) (j := 1) (k := 2) (by decide) (by decide) (by decide) ?_ ?_ ?_ <;>
    · rw [brutalProjection_ex1ObservedMatrix]; norm_num

/-- Section 7.1 Step 5: least-squares consistencization yields
`\widehat u = (0.005, 0.0175, 0.020, -0.0425)`. -/
theorem uHat_ex1ObservedMatrix : uHat ex1ObservedMatrix = ![0.005, 0.0175, 0.020, -0.0425] := by
  ext i; rw [uHat_apply, Fin.sum_univ_four]
  simp only [antisymmPart_apply, ex1ObservedMatrix_def, Fintype.card_fin]
  fin_cases i <;> norm_num

/-- Section 7.1 Step 5: least-squares consistencization recovers the strict ranking
`3 ≻ 2 ≻ 1 ≻ 4` (`\widehat u_2 > \widehat u_1 > \widehat u_0 > \widehat u_3`). -/
theorem uHat_ex1_order :
    uHat ex1ObservedMatrix 2 > uHat ex1ObservedMatrix 1 ∧
      uHat ex1ObservedMatrix 1 > uHat ex1ObservedMatrix 0 ∧
      uHat ex1ObservedMatrix 0 > uHat ex1ObservedMatrix 3 := by
  rw [uHat_ex1ObservedMatrix]; norm_num

/-- Section 7.1 Step 5: `uHat ex1ObservedMatrix` lies outside `\mathcal R(1, 2, 3, 4)`. -/
theorem not_mem_latent_rankingRegion_ex1 :
    WithLp.toLp 2 (uHat ex1ObservedMatrix) ∉ rankingRegion (ι := Fin 4) (Equiv.refl (Fin 4)) := by
  intro hmem
  have hlt : uHat ex1ObservedMatrix 1 < uHat ex1ObservedMatrix 0 :=
    ((mem_rankingRegion (ι := Fin 4) (Equiv.refl (Fin 4)) _).mp hmem).2
      (by decide : (0 : Fin 4) < 1)
  linarith [uHat_ex1_order.2.1]

end WorkedExampleOne

/-! ### Section 7.1 Step 6: Local Independent Gaussian Perturbation Model -/

section LocalGaussianModel

/-- Zero-diagonal matrix embedding of the `12` off-diagonal perturbation coordinates on `Fin 4`. -/
def ex1OffDiagToMatrix (b : {p : Fin 4 × Fin 4 // p.1 ≠ p.2} → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if h : i ≠ j then b ⟨(i, j), h⟩ else 0

/-- Definitional unfolding of `ex1OffDiagToMatrix`. -/
theorem ex1OffDiagToMatrix_def (b : {p : Fin 4 × Fin 4 // p.1 ≠ p.2} → ℝ) :
    ex1OffDiagToMatrix b = Matrix.of fun i j ↦ if h : i ≠ j then b ⟨(i, j), h⟩ else 0 := by rfl

/-- Off-diagonal entry evaluation of `ex1OffDiagToMatrix`. -/
@[simp, grind =]
theorem ex1OffDiagToMatrix_apply_ne (b : {p : Fin 4 × Fin 4 // p.1 ≠ p.2} → ℝ)
    {i j : Fin 4} (h : i ≠ j) : ex1OffDiagToMatrix b i j = b ⟨(i, j), h⟩ := dite_eq_left h

/-- Diagonal entries of `ex1OffDiagToMatrix b` vanish. -/
@[simp, grind =]
theorem ex1OffDiagToMatrix_apply_diag (b : {p : Fin 4 × Fin 4 // p.1 ≠ p.2} → ℝ) (i : Fin 4) :
    ex1OffDiagToMatrix b i i = 0 := dite_eq_right (not_not.mpr rfl)

private lemma measurable_ex1OffDiagToMatrix : Measurable ex1OffDiagToMatrix := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij; simpa only [ex1OffDiagToMatrix_apply_diag] using measurable_const
  · let p : {q : Fin 4 × Fin 4 // q.1 ≠ q.2} := ⟨(i, j), hij⟩
    simpa only [ex1OffDiagToMatrix_apply_ne _ hij] using measurable_pi_apply p

/-- Section 7.1 Step 6 perturbation law on `Matrix (Fin 4) (Fin 4) ℝ`: zero diagonal and
independent `N(0, σ^2)` off-diagonal entries. -/
def ex1NoiseLaw (σ : ℝ) : Measure (Matrix (Fin 4) (Fin 4) ℝ) :=
  (Measure.pi fun _ : {p : Fin 4 × Fin 4 // p.1 ≠ p.2} ↦
    gaussianReal 0 (σ ^ 2).toNNReal).map ex1OffDiagToMatrix

/-- Definitional unfolding of `ex1NoiseLaw`. -/
theorem ex1NoiseLaw_def (σ : ℝ) : ex1NoiseLaw σ =
    (Measure.pi fun _ : {p : Fin 4 × Fin 4 // p.1 ≠ p.2} ↦
      gaussianReal 0 (σ ^ 2).toNNReal).map ex1OffDiagToMatrix := by rfl

private instance isProbabilityMeasure_ex1NoiseLaw (σ : ℝ) :
    IsProbabilityMeasure (ex1NoiseLaw σ) where
  measure_univ := by
    rw [ex1NoiseLaw_def, Measure.map_apply measurable_ex1OffDiagToMatrix MeasurableSet.univ,
      Set.preimage_univ, measure_univ]

/-- Event `NA` in Section 7.1 Step 6: `(A + B)^\sharp` is non-admissible for strict ranking. -/
def ex1NonAdmissibleEvent : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
  {B | ¬ IsStrictRankingAdmissible (brutalProjection (ex1LatentMatrix + B))}

/-- Membership characterization in `ex1NonAdmissibleEvent`. -/
@[simp, grind =]
theorem mem_ex1NonAdmissibleEvent (B : Matrix (Fin 4) (Fin 4) ℝ) : B ∈ ex1NonAdmissibleEvent ↔
    ¬ IsStrictRankingAdmissible (brutalProjection (ex1LatentMatrix + B)) := by rfl

/-- Event `WR` in Section 7.1 Step 6: `\widehat u(A + B)` lies outside `\mathcal R(1, 2, 3, 4)`. -/
def ex1WrongRankingEvent : Set (Matrix (Fin 4) (Fin 4) ℝ) :=
  {B | WithLp.toLp 2 (uHat (ex1LatentMatrix + B)) ∉
    rankingRegion (ι := Fin 4) (Equiv.refl (Fin 4))}

/-- Membership characterization in `ex1WrongRankingEvent`. -/
@[simp, grind =]
theorem mem_ex1WrongRankingEvent (B : Matrix (Fin 4) (Fin 4) ℝ) : B ∈ ex1WrongRankingEvent ↔
    WithLp.toLp 2 (uHat (ex1LatentMatrix + B)) ∉
      rankingRegion (ι := Fin 4) (Equiv.refl (Fin 4)) := by rfl

/-- Joint event `Both = NA ∩ WR` in Section 7.1 Step 6. -/
def ex1BothEvent : Set (Matrix (Fin 4) (Fin 4) ℝ) := ex1NonAdmissibleEvent ∩ ex1WrongRankingEvent

/-- Definitional unfolding of `ex1BothEvent`. -/
theorem ex1BothEvent_def : ex1BothEvent = ex1NonAdmissibleEvent ∩ ex1WrongRankingEvent := by rfl

/-- Membership characterization in `ex1BothEvent`. -/
@[simp, grind =]
theorem mem_ex1BothEvent (B : Matrix (Fin 4) (Fin 4) ℝ) :
    B ∈ ex1BothEvent ↔ B ∈ ex1NonAdmissibleEvent ∧ B ∈ ex1WrongRankingEvent := by rfl

/-- Probability `p_{\mathrm{NA}}(\sigma)` in Section 7.1 Step 6. -/
def ex1NonAdmissibleProb (σ : ℝ) : ℝ := (ex1NoiseLaw σ).real ex1NonAdmissibleEvent

/-- Definitional unfolding of `ex1NonAdmissibleProb`. -/
theorem ex1NonAdmissibleProb_def (σ : ℝ) :
    ex1NonAdmissibleProb σ = (ex1NoiseLaw σ).real ex1NonAdmissibleEvent := by rfl

/-- Probability `p_{\mathrm{WR}}(\sigma)` in Section 7.1 Step 6. -/
def ex1WrongRankingProb (σ : ℝ) : ℝ := (ex1NoiseLaw σ).real ex1WrongRankingEvent

/-- Definitional unfolding of `ex1WrongRankingProb`. -/
theorem ex1WrongRankingProb_def (σ : ℝ) :
    ex1WrongRankingProb σ = (ex1NoiseLaw σ).real ex1WrongRankingEvent := by rfl

/-- Probability `p_{\mathrm{Both}}(\sigma)` in Section 7.1 Step 6. -/
def ex1BothProb (σ : ℝ) : ℝ := (ex1NoiseLaw σ).real ex1BothEvent

/-- Definitional unfolding of `ex1BothProb`. -/
theorem ex1BothProb_def (σ : ℝ) : ex1BothProb σ = (ex1NoiseLaw σ).real ex1BothEvent := by rfl

private lemma continuous_brutalEntry (i j : Fin 4) :
    Continuous fun B : Matrix (Fin 4) (Fin 4) ℝ ↦ brutalProjection (ex1LatentMatrix + B) i j := by
  have hrew : (fun B : Matrix (Fin 4) (Fin 4) ℝ ↦ brutalProjection (ex1LatentMatrix + B) i j) =
      fun B ↦ ((ex1LatentMatrix i j + B i j) - (ex1LatentMatrix j i + B j i)) / 2 := by
    funext B; simp [brutalProjection_apply]
  rw [hrew]
  have happ : ∀ a b : Fin 4, Continuous fun B : Matrix (Fin 4) (Fin 4) ℝ ↦ B a b :=
    fun a b ↦ (continuous_apply b).comp (continuous_apply a)
  exact (((continuous_const.add (happ i j)).sub (continuous_const.add (happ j i))).div_const 2)

private lemma measurableSet_ex1NonAdmissibleEvent : MeasurableSet ex1NonAdmissibleEvent := by
  have hrec : ∀ B : Matrix (Fin 4) (Fin 4) ℝ,
      IsReciprocal (brutalProjection (ex1LatentMatrix + B)) := fun _ ↦
    brutalProjection_def _ ▸ isReciprocal_antisymmPart _
  have heq : ex1NonAdmissibleEvent =
      (⋃ perm : Fin (Fintype.card (Fin 4)) ≃ Fin 4,
        ⋂ a : Fin (Fintype.card (Fin 4)), ⋂ b : Fin (Fintype.card (Fin 4)), ⋂ (_ : a < b),
          {B : Matrix (Fin 4) (Fin 4) ℝ |
            0 < brutalProjection (ex1LatentMatrix + B) (perm a) (perm b)})ᶜ := by
    ext B; rw [mem_ex1NonAdmissibleEvent, isStrictRankingAdmissible_iff_exists_perm (hrec B)]
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  refine (isOpen_iUnion fun perm ↦ isOpen_iInter_of_finite fun a ↦
    isOpen_iInter_of_finite fun b ↦ isOpen_iInter_of_finite fun _ ↦ ?_).measurableSet.compl
  exact isOpen_lt continuous_const (continuous_brutalEntry (perm a) (perm b))

private lemma measurableSet_ex1WrongRankingEvent : MeasurableSet ex1WrongRankingEvent := by
  have hu_cont : ∀ i : Fin 4,
      Continuous fun B : Matrix (Fin 4) (Fin 4) ℝ ↦ uHat (ex1LatentMatrix + B) i := fun i ↦ by
    have hrew : (fun B : Matrix (Fin 4) (Fin 4) ℝ ↦ uHat (ex1LatentMatrix + B) i) =
        fun B ↦ (brutalProjection (ex1LatentMatrix + B) i 0 +
          brutalProjection (ex1LatentMatrix + B) i 1 +
          brutalProjection (ex1LatentMatrix + B) i 2 +
          brutalProjection (ex1LatentMatrix + B) i 3) / 4 := by
      funext B; rw [uHat_apply, Fin.sum_univ_four]; simp [brutalProjection_apply]
    rw [hrew]
    exact ((((continuous_brutalEntry i 0).add (continuous_brutalEntry i 1)).add
      (continuous_brutalEntry i 2)).add (continuous_brutalEntry i 3)).div_const 4
  have heq : ex1WrongRankingEvent = (⋂ a : Fin 4, ⋂ b : Fin 4, ⋂ (_ : a < b),
      {B : Matrix (Fin 4) (Fin 4) ℝ |
        uHat (ex1LatentMatrix + B) b < uHat (ex1LatentMatrix + B) a})ᶜ := by
    ext B
    have hcent : WithLp.toLp 2 (uHat (ex1LatentMatrix + B)) ∈ centeredEuclideanSubmodule (Fin 4) :=
      (mem_centeredEuclideanSubmodule _).mpr (sum_uHat_eq_zero _)
    have hreg : (WithLp.toLp 2 (uHat (ex1LatentMatrix + B)) ∈
        rankingRegion (ι := Fin 4) (Equiv.refl (Fin 4))) ↔
        StrictAnti (uHat (ex1LatentMatrix + B)) :=
      ⟨fun h ↦ ((mem_rankingRegion (ι := Fin 4) (Equiv.refl (Fin 4)) _).mp h).2,
        fun h ↦ (mem_rankingRegion (ι := Fin 4) (Equiv.refl (Fin 4)) _).mpr ⟨hcent, h⟩⟩
    rw [mem_ex1WrongRankingEvent, hreg]
    simp only [Set.mem_compl_iff, Set.mem_iInter, Set.mem_ofPred_eq]; rfl
  rw [heq]
  exact (isOpen_iInter_of_finite fun a ↦ isOpen_iInter_of_finite fun b ↦
    isOpen_iInter_of_finite fun _ ↦ isOpen_lt (hu_cont b) (hu_cont a)).measurableSet.compl

private lemma measurableSet_ex1BothEvent : MeasurableSet ex1BothEvent :=
  ex1BothEvent_def ▸ measurableSet_ex1NonAdmissibleEvent.inter measurableSet_ex1WrongRankingEvent

/-- Under `ex1NoiseLaw σ`, diagonal entries of `B` vanish almost surely. -/
theorem ae_diag_eq_zero_ex1NoiseLaw (σ : ℝ) : ∀ᵐ B ∂ex1NoiseLaw σ, ∀ i : Fin 4, B i i = 0 := by
  let T : Set (Matrix (Fin 4) (Fin 4) ℝ) := {B | ¬ ∀ i : Fin 4, B i i = 0}
  have hT : MeasurableSet T := by
    have heq : T = (⋂ i : Fin 4, {B : Matrix (Fin 4) (Fin 4) ℝ | B i i = 0})ᶜ := by ext B; simp [T]
    rw [heq]
    exact (MeasurableSet.iInter fun i ↦
      measurableSet_eq_fun Matrix.measurable_apply measurable_const).compl
  change ex1NoiseLaw σ T = 0
  rw [ex1NoiseLaw_def, Measure.map_apply measurable_ex1OffDiagToMatrix hT,
    show ex1OffDiagToMatrix ⁻¹' T = ∅ by ext b; simp [T], measure_empty]

/-- In the noiseless limit `σ = 0`, all three error events have probability zero. -/
theorem ex1Probs_zero :
    ex1NonAdmissibleProb 0 = 0 ∧ ex1WrongRankingProb 0 = 0 ∧ ex1BothProb 0 = 0 := by
  let κ := {p : Fin 4 × Fin 4 // p.1 ≠ p.2}
  let μ₀ : Measure (κ → ℝ) := Measure.pi fun _ : κ ↦ gaussianReal 0 ((0 : ℝ) ^ 2).toNNReal
  let S₀ : Set (κ → ℝ) := Set.univ.pi fun _ : κ ↦ ({0} : Set ℝ)
  have hS₀_meas : MeasurableSet S₀ := MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton 0
  have hμS₀ : μ₀ S₀ = 1 := by
    rw [Measure.pi_pi]; exact Finset.prod_eq_one fun _ _ ↦ by simp [gaussianReal_zero_var]
  have hcompl0 : μ₀ S₀ᶜ = 0 := by
    rw [measure_compl hS₀_meas (measure_ne_top μ₀ S₀), measure_univ, hμS₀, tsub_self]
  have hb0 : ∀ {b : κ → ℝ}, b ∈ S₀ → ex1OffDiagToMatrix b = 0 := fun hb ↦ by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [hij, show _ = (0 : ℝ) by simpa [S₀] using hb ⟨(i, j), hij⟩ trivial]
  have hnot_NA : (0 : Matrix (Fin 4) (Fin 4) ℝ) ∉ ex1NonAdmissibleEvent := by
    rw [mem_ex1NonAdmissibleEvent, not_not, add_zero, ex1LatentMatrix_def,
      isStrictRankingAdmissible_iff]
    refine ⟨ex1LatentScores, strictAnti_ex1LatentScores.injective,
      (isRankingCompatible_iff _ _).mpr fun i j _ ↦ ?_⟩
    rw [brutalProjection_apply, rankMatrix_apply, rankMatrix_apply]; congr 1; ring
  have hnot_WR : (0 : Matrix (Fin 4) (Fin 4) ℝ) ∉ ex1WrongRankingEvent := fun h0mem ↦ by
    have hsd : ex1LatentMatrix + 0 = scaleDeformedMatrix ex1LatentScores 0 + 0 := by
      ext i j; simp [ex1LatentMatrix_def, scaleDeformedMatrix_apply, rankMatrix_apply]
    have hz : uHat (0 : Matrix (Fin 4) (Fin 4) ℝ) = 0 := by ext i; simp [uHat_apply]
    have hu_eq : uHat (ex1LatentMatrix + 0) = ex1LatentScores := by
      rw [hsd, uHat_scaleDeformedMatrix_add isCentered_ex1LatentScores 0 0, hz, add_zero]
    exact (mem_ex1WrongRankingEvent 0).mp h0mem (hu_eq ▸ mem_rankingRegion_ex1LatentScores)
  have hNA0 : ex1NoiseLaw 0 ex1NonAdmissibleEvent = 0 := by
    rw [ex1NoiseLaw_def,
      Measure.map_apply measurable_ex1OffDiagToMatrix measurableSet_ex1NonAdmissibleEvent]
    refine measure_mono_null (fun b hb ↦ ?_) hcompl0
    intro hbS; exact hnot_NA (hb0 hbS ▸ hb)
  have hWR0 : ex1NoiseLaw 0 ex1WrongRankingEvent = 0 := by
    rw [ex1NoiseLaw_def,
      Measure.map_apply measurable_ex1OffDiagToMatrix measurableSet_ex1WrongRankingEvent]
    refine measure_mono_null (fun b hb ↦ ?_) hcompl0
    intro hbS; exact hnot_WR (hb0 hbS ▸ hb)
  have hBoth0 : ex1NoiseLaw 0 ex1BothEvent = 0 :=
    ex1BothEvent_def ▸ measure_mono_null Set.inter_subset_left hNA0
  simp [ex1NonAdmissibleProb_def, ex1WrongRankingProb_def, ex1BothProb_def,
    measureReal_def, hNA0, hWR0, hBoth0]

/-- Section 7.1 Step 6 main non-exceptionality theorem: for every `σ > 0`, `ex1BothEvent`
has strictly positive Gaussian probability (`p_{\mathrm{Both}}(\sigma) > 0`). -/
theorem ex1BothProb_pos {σ : ℝ} (hσ : 0 < σ) : 0 < ex1BothProb σ := by
  let κ := {p : Fin 4 × Fin 4 // p.1 ≠ p.2}
  let b₀ : κ → ℝ := fun p ↦ ex1Perturbation p.1.1 p.1.2
  let Box : Set (κ → ℝ) := Set.univ.pi fun p : κ ↦ Set.Ioo (b₀ p - 0.005) (b₀ p + 0.005)
  have hBox_sub : Box ⊆ ex1OffDiagToMatrix ⁻¹' ex1BothEvent := fun b hb ↦ by
    let B := ex1OffDiagToMatrix b
    let D := B - ex1Perturbation
    have hD_lt : ∀ i j : Fin 4, -0.005 < D i j ∧ D i j < 0.005 := fun i j ↦ by
      by_cases hij : i = j
      · subst hij
        have hdiag : ex1Perturbation i i = 0 := by
          rw [ex1Perturbation_def]; fin_cases i <;> norm_num
        simp only [D, B, Matrix.sub_apply, ex1OffDiagToMatrix_apply_diag, hdiag, sub_zero]; norm_num
      · have hmem := hb ⟨(i, j), hij⟩ trivial
        simp only [Set.mem_Ioo, b₀] at hmem
        simp only [D, B, Matrix.sub_apply, ex1OffDiagToMatrix_apply_ne _ hij]
        exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have hsum : ex1LatentMatrix + B = ex1ObservedMatrix + D := by
      ext i j; simp only [D, ex1ObservedMatrix_eq_add, Matrix.add_apply, Matrix.sub_apply]; ring
    have hbrut : ∀ i j : Fin 4, brutalProjection (ex1LatentMatrix + B) i j =
        brutalProjection ex1ObservedMatrix i j + (D i j - D j i) / 2 := fun i j ↦ by
      rw [hsum, brutalProjection_apply, brutalProjection_apply, Matrix.add_apply, Matrix.add_apply]
      ring
    have hNA : B ∈ ex1NonAdmissibleEvent := by
      rw [mem_ex1NonAdmissibleEvent]
      refine not_isStrictRankingAdmissible_of_three_cycle
        (i := (0 : Fin 4)) (j := 1) (k := 2) (by decide) (by decide) (by decide) ?_ ?_ ?_
      · rw [hbrut 0 1, brutalProjection_ex1ObservedMatrix]; norm_num
        linarith [(hD_lt 0 1).2, (hD_lt 1 0).1]
      · rw [hbrut 1 2, brutalProjection_ex1ObservedMatrix]; norm_num
        linarith [(hD_lt 1 2).2, (hD_lt 2 1).1]
      · rw [hbrut 0 2, brutalProjection_ex1ObservedMatrix]; norm_num
        linarith [(hD_lt 0 2).1, (hD_lt 2 0).2]
    have hWR : B ∈ ex1WrongRankingEvent := (mem_ex1WrongRankingEvent B).mpr fun hmem ↦ by
      have hlt : uHat (ex1LatentMatrix + B) 1 < uHat (ex1LatentMatrix + B) 0 :=
        ((mem_rankingRegion (ι := Fin 4) (Equiv.refl (Fin 4)) _).mp hmem).2
          (by decide : (0 : Fin 4) < 1)
      have hu : ∀ i : Fin 4, uHat (ex1LatentMatrix + B) i = uHat ex1ObservedMatrix i +
          ((D i 0 - D 0 i) + (D i 1 - D 1 i) + (D i 2 - D 2 i) + (D i 3 - D 3 i)) / 8 := fun i ↦ by
        rw [hsum, uHat_apply, uHat_apply, Fin.sum_univ_four, Fin.sum_univ_four]
        simp only [antisymmPart_apply, Matrix.add_apply, Fintype.card_fin]; ring
      rw [hu 0, hu 1, uHat_ex1ObservedMatrix] at hlt
      norm_num at hlt
      linarith [(hD_lt 0 0).1, (hD_lt 0 0).2, (hD_lt 0 1).2, (hD_lt 1 0).1, (hD_lt 0 2).2,
        (hD_lt 2 0).1, (hD_lt 0 3).2, (hD_lt 3 0).1, (hD_lt 1 1).1, (hD_lt 1 1).2,
        (hD_lt 1 2).1, (hD_lt 2 1).2, (hD_lt 1 3).1, (hD_lt 3 1).2]
    exact (mem_ex1BothEvent B).mpr ⟨hNA, hWR⟩
  let v : ℝ≥0 := (σ ^ 2).toNNReal
  have hv : v ≠ 0 := fun hv0 ↦ (sq_pos_of_pos hσ).ne' <| by
    simpa [v, Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ)] using congrArg NNReal.toReal hv0
  have hBox_pos : 0 < (Measure.pi fun _ : κ ↦ gaussianReal 0 v) Box := by
    rw [Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro p _ hzero
    have hvol := gaussianReal_absolutelyContinuous' 0 hv hzero
    rw [Real.volume_Ioo] at hvol
    exact (ENNReal.ofReal_pos.mpr (by linarith : 0 < (b₀ p + 0.005) - (b₀ p - 0.005))).ne' hvol
  have hprob_pos : 0 < ex1NoiseLaw σ ex1BothEvent := by
    rw [ex1NoiseLaw_def,
      Measure.map_apply measurable_ex1OffDiagToMatrix measurableSet_ex1BothEvent]
    exact lt_of_lt_of_le hBox_pos (measure_mono hBox_sub)
  rw [ex1BothProb_def, measureReal_def]
  exact ENNReal.toReal_pos hprob_pos.ne' (measure_ne_top _ _)

/-- For every `σ > 0`, `p_{\mathrm{NA}}(\sigma) > 0`. -/
theorem ex1NonAdmissibleProb_pos {σ : ℝ} (hσ : 0 < σ) : 0 < ex1NonAdmissibleProb σ := by
  rw [ex1NonAdmissibleProb_def]; refine lt_of_lt_of_le (ex1BothProb_pos hσ) ?_
  rw [ex1BothProb_def, ex1BothEvent_def]; exact measureReal_mono Set.inter_subset_left

/-- For every `σ > 0`, `p_{\mathrm{WR}}(\sigma) > 0`. -/
theorem ex1WrongRankingProb_pos {σ : ℝ} (hσ : 0 < σ) : 0 < ex1WrongRankingProb σ := by
  rw [ex1WrongRankingProb_def]; refine lt_of_lt_of_le (ex1BothProb_pos hσ) ?_
  rw [ex1BothProb_def, ex1BothEvent_def]; exact measureReal_mono Set.inter_subset_right

end LocalGaussianModel

/-! ### Section 7.2: Fixed Noise and Increasing Scale Deformation -/

section ScaleDeformationStudy

/-- Latent centered score vector `u = (0.30, 0.12, -0.06, -0.36)` of Section 7.2 Step 1. -/
def ex2LatentScores : Fin 4 → ℝ := ![0.30, 0.12, -0.06, -0.36]

/-- Definitional unfolding of `ex2LatentScores`. -/
theorem ex2LatentScores_def : ex2LatentScores = ![0.30, 0.12, -0.06, -0.36] := by rfl

/-- `ex2LatentScores` is centered (`\sum_i u_i = 0`). -/
theorem isCentered_ex2LatentScores : IsCentered ex2LatentScores := by
  rw [isCentered_iff, ex2LatentScores_def, Fin.sum_univ_four]; norm_num

/-- `ex2LatentScores` induces the strict ranking `1 ≻ 2 ≻ 3 ≻ 4` (`StrictAnti`). -/
theorem strictAnti_ex2LatentScores : StrictAnti ex2LatentScores := by
  intro a b hab; rw [ex2LatentScores_def]; fin_cases a <;> fin_cases b <;> simp_all <;> norm_num

/-- Minimum consecutive separation `\mathrm{gap}(u) = 0.18` of `ex2LatentScores`. -/
theorem rankingGap_ex2LatentScores : rankingGap ex2LatentScores = 0.18 := by
  rw [rankingGap_fin4_of_antitone strictAnti_ex2LatentScores.antitone, ex2LatentScores_def]
  norm_num

private lemma sum_sq_ex2LatentScores : ∑ i : Fin 4, ex2LatentScores i ^ 2 = 0.2376 := by
  rw [ex2LatentScores_def, Fin.sum_univ_four]; norm_num

/-- Centered scale-deformation profile `q = (0.08, 0.03, -0.03, -0.08)` of Section 7.2 Step 2. -/
def ex2ScaleProfile : Fin 4 → ℝ := ![0.08, 0.03, -0.03, -0.08]

/-- Definitional unfolding of `ex2ScaleProfile`. -/
theorem ex2ScaleProfile_def : ex2ScaleProfile = ![0.08, 0.03, -0.03, -0.08] := by rfl

/-- `ex2ScaleProfile` is centered (`\sum_i q_i = 0`). -/
theorem isCentered_ex2ScaleProfile : IsCentered ex2ScaleProfile := by
  rw [isCentered_iff, ex2ScaleProfile_def, Fin.sum_univ_four]; norm_num

private lemma norm_ex2ScaleProfile : ‖ex2ScaleProfile‖ = 0.08 := by
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i; rw [ex2ScaleProfile_def]; fin_cases i <;> norm_num
  · have h0 := norm_le_pi_norm ex2ScaleProfile 0
    have hv : ‖ex2ScaleProfile 0‖ = 0.08 := by rw [ex2ScaleProfile_def]; norm_num
    linarith

/-- Supremum-norm separation `2 \|q\|_\infty = 0.16` in Section 7.2 Step 2. -/
theorem two_mul_norm_ex2ScaleProfile : 2 * ‖ex2ScaleProfile‖ = 0.16 := by
  rw [norm_ex2ScaleProfile]; norm_num

/-- Squared Euclidean norm `\|q\|_2^2 = 0.0146` in Section 7.2 Step 5. -/
theorem sum_sq_ex2ScaleProfile : ∑ i : Fin 4, ex2ScaleProfile i ^ 2 = 0.0146 := by
  rw [ex2ScaleProfile_def, Fin.sum_univ_four]; norm_num

/-- One-parameter scale-deformation family `s^{(\tau)} = \tau q` of Section 7.2 Step 2. -/
def ex2ScaleVector (τ : ℝ) : Fin 4 → ℝ := τ • ex2ScaleProfile

/-- Definitional unfolding of `ex2ScaleVector`. -/
theorem ex2ScaleVector_def (τ : ℝ) : ex2ScaleVector τ = τ • ex2ScaleProfile := by rfl

/-- `ex2ScaleVector τ` is centered for every `τ : ℝ`. -/
theorem isCentered_ex2ScaleVector (τ : ℝ) : IsCentered (ex2ScaleVector τ) := by
  rw [isCentered_iff, ex2ScaleVector_def]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    (isCentered_iff ex2ScaleProfile).mp isCentered_ex2ScaleProfile, mul_zero]

/-- Squared Euclidean norm `\|s^{(\tau)}\|_2^2 = 0.0146\,\tau^2` in Section 7.2 Step 5. -/
theorem sum_sq_ex2ScaleVector (τ : ℝ) : ∑ i : Fin 4, ex2ScaleVector τ i ^ 2 = 0.0146 * τ ^ 2 := by
  have hterm : ∀ i : Fin 4, ex2ScaleVector τ i ^ 2 = τ ^ 2 * ex2ScaleProfile i ^ 2 := fun i ↦ by
    rw [ex2ScaleVector_def, Pi.smul_apply, smul_eq_mul]; ring
  simp_rw [hterm, ← Finset.mul_sum, sum_sq_ex2ScaleProfile]; ring

/-- Section 7.2 Step 2 threshold: `2 \|s^{(\tau)}\|_\infty < \mathrm{gap}(u) ↔ |\tau| < 9 / 8`. -/
theorem two_mul_norm_ex2ScaleVector_lt_gap_iff (τ : ℝ) :
    2 * ‖ex2ScaleVector τ‖ < rankingGap ex2LatentScores ↔ |τ| < 9 / 8 := by
  rw [ex2ScaleVector_def, norm_smul, Real.norm_eq_abs, norm_ex2ScaleProfile,
    rankingGap_ex2LatentScores]
  constructor <;> intro h <;> linarith

/-- Section 7.2 Step 2: for `0 ≤ τ < 9 / 8`, `M^{(\tau)}` is ranking-compatible with `u`. -/
theorem isRankingCompatible_ex2 {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ < 9 / 8) :
    IsRankingCompatible (scaleDeformedMatrix ex2LatentScores (ex2ScaleVector τ))
      ex2LatentScores := by
  refine isRankingCompatible_scaleDeformedMatrix ?_
  rw [two_mul_norm_ex2ScaleVector_lt_gap_iff, abs_of_nonneg hτ0]; exact hτ

/-- Observed noisy scale-deformed matrix `X^{(\tau)}(\omega) = M^{(\tau)} + E(\omega)` in
Section 7.2 Step 3. -/
def ex2ObservedMatrix (W : WorkingNoiseSpace (Fin 4)) (τ : ℝ) (ω : W.Ω) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  scaleDeformedMatrix ex2LatentScores (ex2ScaleVector τ) + Matrix.of fun i j ↦ W.ε i j ω

/-- Definitional unfolding of `ex2ObservedMatrix`. -/
theorem ex2ObservedMatrix_def (W : WorkingNoiseSpace (Fin 4)) (τ : ℝ) (ω : W.Ω) :
    ex2ObservedMatrix W τ ω =
      scaleDeformedMatrix ex2LatentScores (ex2ScaleVector τ) + Matrix.of fun i j ↦ W.ε i j ω := by
  rfl

/-- Section 7.2 Step 4: `\widehat u(X^{(\tau)}) = u + \widehat u(E)` identically in `\tau`. -/
theorem uHat_ex2ObservedMatrix_eq (W : WorkingNoiseSpace (Fin 4)) (τ : ℝ) (ω : W.Ω) :
    uHat (ex2ObservedMatrix W τ ω) = ex2LatentScores + uHat (Matrix.of fun i j ↦ W.ε i j ω) := by
  rw [ex2ObservedMatrix_def]
  exact uHat_scaleDeformedMatrix_add isCentered_ex2LatentScores (ex2ScaleVector τ) _

/-- Section 7.2 Step 4: `\mathbb E[\widehat u_i(X^{(\tau)})] = u_i` for every `\tau : ℝ`. -/
theorem integral_uHat_ex2ObservedMatrix (W : WorkingNoiseSpace (Fin 4)) (τ : ℝ) (i : Fin 4) :
    ∫ ω, uHat (ex2ObservedMatrix W τ ω) i ∂W.P = ex2LatentScores i := by
  have hnoise_int : Integrable (fun ω ↦ uHat (Matrix.of fun a b ↦ W.ε a b ω) i) W.P := by
    have hrew : (fun ω ↦ uHat (Matrix.of fun a b ↦ W.ε a b ω) i) = fun ω ↦
        (4⁻¹ : ℝ) * ∑ j : Fin 4, if i ≠ j then (W.ε i j ω - W.ε j i ω) / 2 else 0 := by
      funext ω; rw [uHat_apply, Fintype.card_fin, Nat.cast_ofNat, div_eq_inv_mul]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j <;> simp [hij, antisymmPart_apply]
    rw [hrew]; refine (integrable_finsetSum Finset.univ fun j _ ↦ ?_).const_mul _
    by_cases hij : i = j
    · subst hij; simp
    · have hfn : (fun ω ↦ if i ≠ j then (W.ε i j ω - W.ε j i ω) / 2 else 0) =
          fun ω ↦ (2⁻¹ : ℝ) * (W.ε i j ω - W.ε j i ω) :=
        funext fun ω ↦ by rw [ite_eq_left hij]; ring
      rw [hfn]; exact (((W.memLp_two hij).integrable (by norm_num)).sub
        ((W.memLp_two (Ne.symm hij)).integrable (by norm_num))).const_mul _
  have hsub := integral_uHat_sub W isCentered_ex2LatentScores (ex2ScaleVector τ) i
  simp_rw [← ex2ObservedMatrix_def] at hsub
  have hdiff_int :
      Integrable (fun ω ↦ uHat (ex2ObservedMatrix W τ ω) i - ex2LatentScores i) W.P := by
    have heq : (fun ω ↦ uHat (ex2ObservedMatrix W τ ω) i - ex2LatentScores i) =
        fun ω ↦ uHat (Matrix.of fun a b ↦ W.ε a b ω) i := funext fun ω ↦ by
      rw [uHat_ex2ObservedMatrix_eq, Pi.add_apply, add_sub_cancel_left]
    rwa [heq]
  rw [show (fun ω ↦ uHat (ex2ObservedMatrix W τ ω) i) =
      fun ω ↦ (uHat (ex2ObservedMatrix W τ ω) i - ex2LatentScores i) + ex2LatentScores i from
    funext fun _ ↦ by ring, integral_add hdiff_int (integrable_const _), hsub, integral_const]
  simp

/-- Section 7.2 Step 4: `\widehat E(X^{(\tau)})` is completely invariant with respect to `\tau`. -/
theorem residualMatrix_ex2ObservedMatrix_eq (W : WorkingNoiseSpace (Fin 4)) (τ : ℝ) (ω : W.Ω) :
    residualMatrix (ex2ObservedMatrix W τ ω) = residualMatrix (Matrix.of fun i j ↦ W.ε i j ω) := by
  rw [ex2ObservedMatrix_def]
  exact residualMatrix_scaleDeformedMatrix_add (by decide : 2 < Fintype.card (Fin 4))
    isCentered_ex2LatentScores (isCentered_ex2ScaleVector τ) _

/-- Section 7.2 Step 4: structured calibration outputs (`\widehat\sigma^2`, `\widehat\sigma`,
`\widehat\rho`) on `X^{(\tau)}(\omega)` equal their values at `\tau = 0` pathwise. -/
theorem calibration_ex2ObservedMatrix_eq_zero_tau (W : WorkingNoiseSpace (Fin 4)) (τ : ℝ)
    (ω : W.Ω) :
    sigmaSqHat (ex2ObservedMatrix W τ ω) = sigmaSqHat (ex2ObservedMatrix W 0 ω) ∧
      sigmaHat (ex2ObservedMatrix W τ ω) = sigmaHat (ex2ObservedMatrix W 0 ω) ∧
      rhoHat (ex2ObservedMatrix W τ ω) = rhoHat (ex2ObservedMatrix W 0 ω) := by
  have hres := (residualMatrix_ex2ObservedMatrix_eq W τ ω).trans
    (residualMatrix_ex2ObservedMatrix_eq W 0 ω).symm
  exact ⟨by rw [sigmaSqHat_def, sigmaSqHat_def, hres],
    by rw [sigmaHat_def, sigmaHat_def, sigmaSqHat_def, sigmaSqHat_def, hres],
    by rw [rhoHat_def, rhoHat_def, hres]⟩

/-- Section 7.2 Step 4: when `\sigma_0 = 0.10` and `\rho_0 = 0`,
`\mathbb E[(1 - \widehat\rho)\widehat\sigma^2] = 0.01` uniformly in `\tau`. -/
theorem integral_one_sub_rhoHat_mul_sigmaSqHat_ex2 (W : WorkingNoiseSpace (Fin 4))
    (hσ : W.σ = 0.10) (hρ : W.ρ = 0) (τ : ℝ) :
    ∫ ω, (1 - rhoHat (ex2ObservedMatrix W τ ω)) * sigmaSqHat (ex2ObservedMatrix W τ ω) ∂W.P =
      0.01 := by
  simp_rw [ex2ObservedMatrix_def]
  rw [integral_one_sub_rhoHat_mul_sigmaSqHat (by decide : 2 < Fintype.card (Fin 4)) W
    isCentered_ex2LatentScores (isCentered_ex2ScaleVector τ), hσ, hρ]; norm_num

/-- Equation `\label{eq:IC2brutal_tau}` in Section 7.2 Step 5: for `\sigma_0 = 0.10`,
`\mathbb E[IC_2(\widehat E^{\sharp(\tau)})] = 0.03 + 0.0146\,\tau^2`. -/
theorem integral_IC2_brutal_ex2 (W : WorkingNoiseSpace (Fin 4)) (hσ : W.σ = 0.10) (τ : ℝ) :
    ∫ ω, IC2 (brutalResidualMatrix (ex2ObservedMatrix W τ ω)) ∂W.P = 0.03 + 0.0146 * τ ^ 2 := by
  simp_rw [ex2ObservedMatrix_def]
  rw [integral_IC2_brutalResidualMatrix (by decide : 2 < Fintype.card (Fin 4)) W
    ex2LatentScores (ex2ScaleVector τ), sum_sq_ex2ScaleVector τ, hσ, Fintype.card_fin]; norm_num

/-- Equation `\label{eq:IR2brutal_tau}` in Section 7.2 Step 5: for `\sigma_0 = 0.10` and
`\rho_0 = 0`, `\mathbb E[IR_2(\widehat E^{\sharp(\tau)})] = 0.02 + \frac{0.0584}{3}\,\tau^2`. -/
theorem integral_IR2_brutal_ex2 (W : WorkingNoiseSpace (Fin 4)) (hσ : W.σ = 0.10)
    (hρ : W.ρ = 0) (τ : ℝ) :
    ∫ ω, IR2 (brutalResidualMatrix (ex2ObservedMatrix W τ ω)) ∂W.P =
      0.02 + (0.0584 / 3) * τ ^ 2 := by
  simp_rw [ex2ObservedMatrix_def]
  rw [integral_IR2_brutalResidualMatrix (by decide : 1 < Fintype.card (Fin 4)) W
    ex2LatentScores (isCentered_ex2ScaleVector τ), sum_sq_ex2ScaleVector τ, hσ, hρ,
    Fintype.card_fin]; norm_num; ring

/-- Apparent brutal variance curve `\widehat\sigma_\sharp^2(\tau) = \frac{1}{3}(0.03 +
0.0146\,\tau^2)` in Section 7.2 Step 6. -/
def ex2ApparentSigmaSqBrutal (τ : ℝ) : ℝ := (0.03 + 0.0146 * τ ^ 2) / 3

/-- Definitional unfolding of `ex2ApparentSigmaSqBrutal`. -/
theorem ex2ApparentSigmaSqBrutal_def (τ : ℝ) :
    ex2ApparentSigmaSqBrutal τ = (0.03 + 0.0146 * τ ^ 2) / 3 := by rfl

/-- Apparent brutal standard deviation curve `\widehat\sigma_\sharp(\tau)` in Section 7.2
Step 6. -/
def ex2ApparentSigmaBrutal (τ : ℝ) : ℝ := √(ex2ApparentSigmaSqBrutal τ)

/-- Definitional unfolding of `ex2ApparentSigmaBrutal`. -/
theorem ex2ApparentSigmaBrutal_def (τ : ℝ) :
    ex2ApparentSigmaBrutal τ = √(ex2ApparentSigmaSqBrutal τ) := by rfl

/-- Apparent brutal correlation curve `\widehat\rho_\sharp(\tau)` in Section 7.2 Step 6. -/
def ex2ApparentRhoBrutal (τ : ℝ) : ℝ :=
  (3 / 2 : ℝ) * ((0.02 + (0.0584 / 3) * τ ^ 2) / (0.03 + 0.0146 * τ ^ 2)) - 1

/-- Definitional unfolding of `ex2ApparentRhoBrutal`. -/
theorem ex2ApparentRhoBrutal_def (τ : ℝ) : ex2ApparentRhoBrutal τ =
    (3 / 2 : ℝ) * ((0.02 + (0.0584 / 3) * τ ^ 2) / (0.03 + 0.0146 * τ ^ 2)) - 1 := by rfl

/-- Rational closed form `\widehat\rho_\sharp(\tau) = \frac{73\,\tau^2}{150 + 73\,\tau^2}`. -/
theorem ex2ApparentRhoBrutal_eq (τ : ℝ) :
    ex2ApparentRhoBrutal τ = (73 * τ ^ 2) / (150 + 73 * τ ^ 2) := by
  rw [ex2ApparentRhoBrutal_def]
  have h1 : (0 : ℝ) < 0.03 + 0.0146 * τ ^ 2 := by positivity
  have h2 : (0 : ℝ) < 150 + 73 * τ ^ 2 := by positivity
  field_simp [h1.ne', h2.ne']; ring

/-- Strict monotonicity of `\widehat\sigma_\sharp(\tau)` on `[0, \infty)`. -/
theorem strictMonoOn_ex2ApparentSigmaBrutal :
    StrictMonoOn ex2ApparentSigmaBrutal (Set.Ici 0) := by
  intro a ha b _ hab; rw [ex2ApparentSigmaBrutal_def, ex2ApparentSigmaBrutal_def]
  have ha0 : 0 ≤ a := ha
  have hsq : a ^ 2 < b ^ 2 := by nlinarith
  refine Real.sqrt_lt_sqrt (by rw [ex2ApparentSigmaSqBrutal_def]; positivity) ?_
  rw [ex2ApparentSigmaSqBrutal_def, ex2ApparentSigmaSqBrutal_def]; linarith

/-- Strict monotonicity of `\widehat\rho_\sharp(\tau)` on `[0, \infty)`. -/
theorem strictMonoOn_ex2ApparentRhoBrutal :
    StrictMonoOn ex2ApparentRhoBrutal (Set.Ici 0) := by
  intro a ha b _ hab; rw [ex2ApparentRhoBrutal_eq, ex2ApparentRhoBrutal_eq]
  have ha0 : 0 ≤ a := ha
  have hsq : a ^ 2 < b ^ 2 := by nlinarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith

private lemma uHat_scaleDeformedMatrix_ex2 (τ : ℝ) :
    uHat (scaleDeformedMatrix ex2LatentScores (ex2ScaleVector τ)) = ex2LatentScores := by
  have hz : uHat (0 : Matrix (Fin 4) (Fin 4) ℝ) = 0 := by ext i; simp [uHat_apply]
  have hadd := uHat_scaleDeformedMatrix_add isCentered_ex2LatentScores (ex2ScaleVector τ) 0
  rwa [add_zero, hz, add_zero] at hadd

private lemma sHat_scaleDeformedMatrix_ex2 (τ : ℝ) :
    sHat (scaleDeformedMatrix ex2LatentScores (ex2ScaleVector τ)) = ex2ScaleVector τ := by
  have hz : sHat (0 : Matrix (Fin 4) (Fin 4) ℝ) = 0 := by
    ext i; simp [sHat_apply, symmPart_apply, symmRowSum_def, symmRowSumMean_def]
  have hadd := sHat_scaleDeformedMatrix_add (by decide : 2 < Fintype.card (Fin 4))
    ex2LatentScores (isCentered_ex2ScaleVector τ) 0
  rwa [add_zero, hz, add_zero] at hadd

/-- Population global scale-deformation diagnostic `\Lambda(\tau) = \sqrt{73 / 1188}\,\tau` in
Section 7.2 Step 6. -/
theorem scaleDeformationRatio_ex2 {τ : ℝ} (hτ : 0 ≤ τ) :
    scaleDeformationRatio (scaleDeformedMatrix ex2LatentScores (ex2ScaleVector τ)) =
      √(73 / 1188) * τ := by
  have hu_ne : uHat (scaleDeformedMatrix ex2LatentScores (ex2ScaleVector τ)) ≠ 0 := by
    rw [uHat_scaleDeformedMatrix_ex2]; intro h0
    have h00 : ex2LatentScores 0 = 0 := congrFun h0 0
    rw [ex2LatentScores_def] at h00; norm_num at h00
  rw [scaleDeformationRatio_eq_norm_div hu_ne, uHat_scaleDeformedMatrix_ex2,
    sHat_scaleDeformedMatrix_ex2, sum_sq_ex2ScaleVector τ, sum_sq_ex2LatentScores,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 0.0146), Real.sqrt_sq hτ, mul_div_right_comm,
    ← Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 0.0146)]
  congr 2; norm_num

/-- Population local scale-impact index `\Gamma(\tau) = \frac{8}{9}\,\tau` in Section 7.2
Step 6. -/
theorem scaleImpactIndex_ex2 {τ : ℝ} (hτ : 0 ≤ τ) :
    scaleImpactIndex (scaleDeformedMatrix ex2LatentScores (ex2ScaleVector τ)) = (8 / 9) * τ := by
  rw [scaleImpactIndex_def, uHat_scaleDeformedMatrix_ex2, sHat_scaleDeformedMatrix_ex2,
    ex2ScaleVector_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ, norm_ex2ScaleProfile,
    rankingGap_ex2LatentScores]
  ring

private lemma sqrt_mem_Ioo {a b x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x)
    (h1 : a ^ 2 < x) (h2 : x < b ^ 2) (hb : 0 ≤ b) : √x ∈ Set.Ioo a b :=
  ⟨Real.sqrt_sq ha ▸ Real.sqrt_lt_sqrt (sq_nonneg a) h1,
    Real.sqrt_sq hb ▸ Real.sqrt_lt_sqrt hx h2⟩

/-- Section 7.2 Step 6 table row at `\tau = 0`: `\Lambda(0) = 0`, `\Gamma(0) = 0`,
`\widehat\sigma_\sharp(0) = 0.10`, and `\widehat\rho_\sharp(0) = 0`. -/
theorem ex2_table_at_zero :
    scaleDeformationRatio (scaleDeformedMatrix ex2LatentScores (ex2ScaleVector 0)) = 0 ∧
      scaleImpactIndex (scaleDeformedMatrix ex2LatentScores (ex2ScaleVector 0)) = 0 ∧
      ex2ApparentSigmaBrutal 0 = 0.10 ∧ ex2ApparentRhoBrutal 0 = 0 := by
  rw [scaleDeformationRatio_ex2 le_rfl, scaleImpactIndex_ex2 le_rfl,
    ex2ApparentSigmaBrutal_def, ex2ApparentSigmaSqBrutal_def, ex2ApparentRhoBrutal_eq]
  refine ⟨by ring, by ring, ?_, by norm_num⟩
  rw [show (0.03 + 0.0146 * (0 : ℝ) ^ 2) / 3 = (0.10 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- Section 7.2 Step 6 table row at `\tau = 0.5`: tight numerical enclosures matching
`\Lambda(0.5) \approx 0.124`, `\Gamma(0.5) \approx 0.444`, `\widehat\sigma_\sharp(0.5) \approx
0.106`, and `\widehat\rho_\sharp(0.5) \approx 0.109`. -/
theorem ex2_table_at_half :
    scaleDeformationRatio (scaleDeformedMatrix ex2LatentScores (ex2ScaleVector 0.5)) ∈
        Set.Ioo 0.123 0.124 ∧
      scaleImpactIndex (scaleDeformedMatrix ex2LatentScores (ex2ScaleVector 0.5)) ∈
        Set.Ioo 0.444 0.445 ∧
      ex2ApparentSigmaBrutal 0.5 ∈ Set.Ioo 0.105 0.106 ∧
      ex2ApparentRhoBrutal 0.5 ∈ Set.Ioo 0.108 0.109 := by
  rw [scaleDeformationRatio_ex2 (by norm_num), scaleImpactIndex_ex2 (by norm_num),
    ex2ApparentSigmaBrutal_def, ex2ApparentSigmaSqBrutal_def, ex2ApparentRhoBrutal_eq]
  refine ⟨?_, by simp only [Set.mem_Ioo]; constructor <;> norm_num, ?_,
    by simp only [Set.mem_Ioo]; constructor <;> norm_num⟩
  · have hrew : √(73 / 1188 : ℝ) * 0.5 = √(73 / 4752 : ℝ) := by
      rw [show (0.5 : ℝ) = √(1 / 4 : ℝ) by
        rw [show (1 / 4 : ℝ) = (0.5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        ← Real.sqrt_mul (by norm_num)]
      congr 1; norm_num
    rw [hrew]
    exact sqrt_mem_Ioo (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqrt_mem_Ioo (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Section 7.2 Step 6 table row at `\tau = 1`: tight numerical enclosures matching
`\Lambda(1) \approx 0.248`, `\Gamma(1) \approx 0.889`, `\widehat\sigma_\sharp(1) \approx 0.122`,
and `\widehat\rho_\sharp(1) \approx 0.327`. -/
theorem ex2_table_at_one :
    scaleDeformationRatio (scaleDeformedMatrix ex2LatentScores (ex2ScaleVector 1)) ∈
        Set.Ioo 0.247 0.248 ∧
      scaleImpactIndex (scaleDeformedMatrix ex2LatentScores (ex2ScaleVector 1)) ∈
        Set.Ioo 0.888 0.889 ∧
      ex2ApparentSigmaBrutal 1 ∈ Set.Ioo 0.121 0.122 ∧
      ex2ApparentRhoBrutal 1 ∈ Set.Ioo 0.327 0.328 := by
  rw [scaleDeformationRatio_ex2 zero_le_one, mul_one, scaleImpactIndex_ex2 zero_le_one,
    ex2ApparentSigmaBrutal_def, ex2ApparentSigmaSqBrutal_def, ex2ApparentRhoBrutal_eq]
  refine ⟨?_, by simp only [Set.mem_Ioo]; constructor <;> norm_num, ?_,
    by simp only [Set.mem_Ioo]; constructor <;> norm_num⟩
  · exact sqrt_mem_Ioo (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqrt_mem_Ioo (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end ScaleDeformationStudy

end Papers.arxiv_2604_04588
