module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Magnot, "Noisy Nonreciprocal
   Pairwise Comparisons: Scale Variation, Noise Calibration, and Admissible Ranking Regions",
   arXiv:2604.04588 (v1), https://arxiv.org/abs/2604.04588. Original paper copyright (c) 2026
   Jean-Pierre Magnot, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import PaperLib.Probability.Distributions.ZeroSumGaussian
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Core Definitions for Noisy Nonreciprocal Pairwise Comparisons

Defines the foundational algebraic, geometric, statistical, and probabilistic objects for the
scale-deformed additive pairwise comparison model (`arXiv:2604.04588v1`,
`main_19_.tex`, Sections 1--4).

## Main declarations

* `Papers.«arxiv-2604.04588».IsReciprocal`, `Papers.«arxiv-2604.04588».IsAdditivelyConsistent`:
  reciprocity `a_{ji} = -a_{ij}` and classical additive consistency `a_{ik} = a_{ij} + a_{jk}`
  for pairwise distinct `i, j, k` (`\label{eq:addconsistency}`).
* `Papers.«arxiv-2604.04588».IsCentered`, `Papers.«arxiv-2604.04588».centeredSubmodule`,
  `Papers.«arxiv-2604.04588».centeredEuclideanSubmodule`: the zero-sum hyperplane `\mathcal H`.
* `Papers.«arxiv-2604.04588».rankMatrix`, `Papers.«arxiv-2604.04588».scaleMatrix`,
  `Papers.«arxiv-2604.04588».scaleDeformedMatrix`: the rank-difference matrix `(u_i - u_j)`,
  scale-variation matrix `(s_i + s_j)`, and scale-deformed comparison matrix
  `M^{\mathrm{sd}}_{ij} = u_i - u_j + s_i + s_j` (`\label{eq:scaledeformed}`).
* `Papers.«arxiv-2604.04588».IsRankingCompatible`, `Papers.«arxiv-2604.04588».decreasingScores`,
  `Papers.«arxiv-2604.04588».rankingGap`: strict sign compatibility with a score vector, decreasing
  rearrangement `u_{(1)} ≥ ⋯ ≥ u_{(n)}`, and ranking separation `\mathrm{gap}(u)`.
* `Papers.«arxiv-2604.04588».antisymmPart`, `Papers.«arxiv-2604.04588».symmPart`,
  `Papers.«arxiv-2604.04588».brutalProjection`: antisymmetric part `K = (X - Xᵀ) / 2`
  (brutal reciprocal projection `X^\sharp`) and symmetric part `H = (X + Xᵀ) / 2`.
* `Papers.«arxiv-2604.04588».rankLSObjective`, `Papers.«arxiv-2604.04588».scaleLSObjective`,
  `Papers.«arxiv-2604.04588».uHatOf`, `Papers.«arxiv-2604.04588».uHat`,
  `Papers.«arxiv-2604.04588».symmRowSum`, `Papers.«arxiv-2604.04588».symmRowSumMean`,
  `Papers.«arxiv-2604.04588».sHatOf`, `Papers.«arxiv-2604.04588».sHat`,
  `Papers.«arxiv-2604.04588».fittedMatrix`, `Papers.«arxiv-2604.04588».residualMatrix`,
  `Papers.«arxiv-2604.04588».brutalResidualMatrix`: least-squares objective functionals, explicit
  estimators `\widehat u` (`\label{eq:uhat2}`, `\label{eq:uhat}`) and `\widehat s`
  (`\label{eq:shat2}`, `\label{eq:shat}`), fitted matrix `\widehat M`, structured residual
  `\widehat E` (`\label{eq:residual}`, `\label{eq:estructcorr}`), and brutal residual
  `\widehat E^\sharp` (`\label{eq:ebrutalcorr}`).
* `Papers.«arxiv-2604.04588».frobeniusNorm`, `Papers.«arxiv-2604.04588».IR2`,
  `Papers.«arxiv-2604.04588».IC2`, `Papers.«arxiv-2604.04588».sigmaSqHat`,
  `Papers.«arxiv-2604.04588».sigmaHat`, `Papers.«arxiv-2604.04588».rhoHat`,
  `Papers.«arxiv-2604.04588».scaleDeformationRatio`,
  `Papers.«arxiv-2604.04588».scaleImpactIndex`: residual reciprocity `IR_2` (`\label{eq:IR2corr}`),
  residual triangular defect `IC_2` (`\label{eq:IC2corr}`), effective noise variance
  `\widehat\sigma^2` (`\label{eq:sigmahatcorr}`), opposite-pair residual correlation
  `\widehat\rho` (`\label{eq:rhohatcorr}`), global scale-deformation ratio `\Lambda`
  (`\label{eq:Lambdacorr}`), and local scale-impact index `\Gamma` (`\label{eq:Gammacorr}`).
* `Papers.«arxiv-2604.04588».centeredProjectionCov`, `Papers.«arxiv-2604.04588».popRankingCov`,
  `Papers.«arxiv-2604.04588».sigmaHatU`, `Papers.«arxiv-2604.04588».gaussianRankingLaw`,
  `Papers.«arxiv-2604.04588».rankingRegion`, `Papers.«arxiv-2604.04588».topRankedEvent`,
  `Papers.«arxiv-2604.04588».topKEvent`,
  `Papers.«arxiv-2604.04588».pairwisePrecedenceEvent`,
  `Papers.«arxiv-2604.04588».rankingRegionProb`, `Papers.«arxiv-2604.04588».topRankedProb`,
  `Papers.«arxiv-2604.04588».topKProb`, `Papers.«arxiv-2604.04588».pairwisePrecedenceProb`:
  covariance matrix `\widehat\Sigma_u` (`\label{eq:Sigmahatcorr}`), Gaussian ranking law
  `U^\ast \sim \mathcal N_{\mathcal H}(\widehat u, \widehat\Sigma_u)` (`\label{eq:gaussianucorr}`),
  strict ranking regions `\mathcal R(i_1,\dots,i_n)` (`\label{eq:rankingregioncorr}`), and
  admissible ranking probabilities `\widehat{\mathbb P}(\mathcal R)` (`\label{eq:pregioncorr}`).

## Source correspondence

* `main_19_.tex` (`arXiv:2604.04588v1`), Sections 1--5.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators

namespace Papers.arxiv_2604_04588

/-! ### Reciprocity, Additive Consistency, and Centered Hyperplane -/

section BasicMatrices

variable {ι : Type*}

/-- A square real comparison matrix `A` is reciprocal if `A j i = -A i j` for all `i, j`. -/
def IsReciprocal (A : Matrix ι ι ℝ) : Prop :=
  ∀ i j : ι, A j i = -A i j

/-- Characterization of matrix reciprocity. -/
@[simp, grind =]
theorem isReciprocal_iff (A : Matrix ι ι ℝ) :
    IsReciprocal A ↔ ∀ i j : ι, A j i = -A i j :=
  Iff.rfl

/-- Diagonal entries of a reciprocal real matrix vanish. -/
theorem IsReciprocal.diag_eq_zero {A : Matrix ι ι ℝ} (hA : IsReciprocal A) (i : ι) :
    A i i = 0 := by
  have h := hA i i
  linarith

/-- A square real comparison matrix `A` is additively consistent if `A i k = A i j + A j k` for
all pairwise distinct indices `i, j, k` (`\label{eq:addconsistency}`). -/
def IsAdditivelyConsistent (A : Matrix ι ι ℝ) : Prop :=
  ∀ ⦃i j k : ι⦄, i ≠ j → j ≠ k → i ≠ k → A i k = A i j + A j k

/-- Characterization of classical additive consistency. -/
@[simp, grind =]
theorem isAdditivelyConsistent_iff (A : Matrix ι ι ℝ) :
    IsAdditivelyConsistent A ↔
      ∀ ⦃i j k : ι⦄, i ≠ j → j ≠ k → i ≠ k → A i k = A i j + A j k :=
  Iff.rfl

/-- A score vector `v : ι → ℝ` is centered if `∑ i, v i = 0`. -/
def IsCentered [Fintype ι] (v : ι → ℝ) : Prop :=
  ∑ i : ι, v i = 0

/-- Characterization of centered score vectors. -/
@[simp, grind =]
theorem isCentered_iff [Fintype ι] (v : ι → ℝ) :
    IsCentered v ↔ ∑ i : ι, v i = 0 :=
  Iff.rfl

/-- The centered hyperplane `\mathcal H = {v : ι → ℝ | ∑ i, v i = 0}` as a real submodule. -/
def centeredSubmodule (ι : Type*) [Fintype ι] : Submodule ℝ (ι → ℝ) where
  carrier := {v | ∑ i : ι, v i = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change ∑ i : ι, (a i + b i) = 0
    have ha' : ∑ i : ι, a i = 0 := ha
    have hb' : ∑ i : ι, b i = 0 := hb
    rw [Finset.sum_add_distrib, ha', hb', add_zero]
  smul_mem' c {a} ha := by
    change ∑ i : ι, c * a i = 0
    have ha' : ∑ i : ι, a i = 0 := ha
    rw [← Finset.mul_sum, ha', mul_zero]

/-- Membership characterization in `centeredSubmodule ι`. -/
@[simp, grind =]
theorem mem_centeredSubmodule [Fintype ι] (v : ι → ℝ) :
    v ∈ centeredSubmodule ι ↔ ∑ i : ι, v i = 0 :=
  Iff.rfl

/-- The centered hyperplane `\mathcal H` inside `EuclideanSpace ℝ ι`. -/
def centeredEuclideanSubmodule (ι : Type*) [Fintype ι] : Submodule ℝ (EuclideanSpace ℝ ι) where
  carrier := {v | ∑ i : ι, v i = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change ∑ i : ι, (a i + b i) = 0
    have ha' : ∑ i : ι, a i = 0 := ha
    have hb' : ∑ i : ι, b i = 0 := hb
    rw [Finset.sum_add_distrib, ha', hb', add_zero]
  smul_mem' c {a} ha := by
    change ∑ i : ι, c * a i = 0
    have ha' : ∑ i : ι, a i = 0 := ha
    rw [← Finset.mul_sum, ha', mul_zero]

/-- Membership characterization in `centeredEuclideanSubmodule ι`. -/
@[simp, grind =]
theorem mem_centeredEuclideanSubmodule [Fintype ι] (v : EuclideanSpace ℝ ι) :
    v ∈ centeredEuclideanSubmodule ι ↔ ∑ i : ι, v i = 0 :=
  Iff.rfl

end BasicMatrices

/-! ### Scale-Deformed Matrices, Ranking Compatibility, and Ranking Gap -/

section ScaleDeformed

variable {ι : Type*}

/-- The antisymmetric ranking comparison matrix `U_{ij} = u_i - u_j` induced by `u : ι → ℝ`. -/
def rankMatrix (u : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ u i - u j

/-- Definitional unfolding of `rankMatrix`. -/
theorem rankMatrix_def (u : ι → ℝ) :
    rankMatrix u = Matrix.of fun i j ↦ u i - u j :=
  rfl

/-- Entrywise evaluation of `rankMatrix`. -/
@[simp, grind =]
theorem rankMatrix_apply (u : ι → ℝ) (i j : ι) :
    rankMatrix u i j = u i - u j :=
  rfl

/-- Every `rankMatrix u` is reciprocal. -/
theorem isReciprocal_rankMatrix (u : ι → ℝ) : IsReciprocal (rankMatrix u) := by
  intro i j
  simp [rankMatrix_apply]

/-- Every `rankMatrix u` is additively consistent. -/
theorem isAdditivelyConsistent_rankMatrix (u : ι → ℝ) :
    IsAdditivelyConsistent (rankMatrix u) := by
  intro i j k _ _ _
  simp only [rankMatrix_apply]
  ring

/-- The symmetric scale-variation matrix `S_{ij} = s_i + s_j` induced by `s : ι → ℝ`. -/
def scaleMatrix (s : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ s i + s j

/-- Definitional unfolding of `scaleMatrix`. -/
theorem scaleMatrix_def (s : ι → ℝ) :
    scaleMatrix s = Matrix.of fun i j ↦ s i + s j :=
  rfl

/-- Entrywise evaluation of `scaleMatrix`. -/
@[simp, grind =]
theorem scaleMatrix_apply (s : ι → ℝ) (i j : ι) :
    scaleMatrix s i j = s i + s j :=
  rfl

/-- Every `scaleMatrix s` is symmetric. -/
theorem isSymm_scaleMatrix (s : ι → ℝ) : (scaleMatrix s).IsSymm := by
  ext i j
  simp [scaleMatrix_apply, add_comm]

/-- The scale-deformed comparison matrix `M^{\mathrm{sd}}_{ij} = u_i - u_j + s_i + s_j`
(`\label{eq:scaledeformed}`). -/
def scaleDeformedMatrix (u s : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ u i - u j + s i + s j

/-- Definitional unfolding of `scaleDeformedMatrix`. -/
theorem scaleDeformedMatrix_def (u s : ι → ℝ) :
    scaleDeformedMatrix u s = Matrix.of fun i j ↦ u i - u j + s i + s j :=
  rfl

/-- Entrywise evaluation of `scaleDeformedMatrix`. -/
@[simp, grind =]
theorem scaleDeformedMatrix_apply (u s : ι → ℝ) (i j : ι) :
    scaleDeformedMatrix u s i j = u i - u j + s i + s j :=
  rfl

/-- Decomposition of `scaleDeformedMatrix u s` into `rankMatrix u + scaleMatrix s`. -/
theorem scaleDeformedMatrix_eq_add (u s : ι → ℝ) :
    scaleDeformedMatrix u s = rankMatrix u + scaleMatrix s := by
  ext i j
  simp [scaleDeformedMatrix_apply, rankMatrix_apply, scaleMatrix_apply]
  ring

/-- A comparison matrix `M` is ranking-compatible with a score vector `u` if
`\mathrm{sign}(M_{ij}) = \mathrm{sign}(u_i - u_j)` for all `i ≠ j`. -/
def IsRankingCompatible (M : Matrix ι ι ℝ) (u : ι → ℝ) : Prop :=
  ∀ ⦃i j : ι⦄, i ≠ j → Real.sign (M i j) = Real.sign (u i - u j)

/-- Characterization of ranking compatibility. -/
@[simp, grind =]
theorem isRankingCompatible_iff (M : Matrix ι ι ℝ) (u : ι → ℝ) :
    IsRankingCompatible M u ↔
      ∀ ⦃i j : ι⦄, i ≠ j → Real.sign (M i j) = Real.sign (u i - u j) :=
  Iff.rfl

/-- Decreasing rearrangement `u_{(0)} ≥ u_{(1)} ≥ ⋯ ≥ u_{(n-1)}` of `u : ι → ℝ`. -/
def decreasingScores [Fintype ι] (u : ι → ℝ) : Fin (Fintype.card ι) → ℝ :=
  let f : Fin (Fintype.card ι) → ℝ := u ∘ (Fintype.equivFin ι).symm
  f ∘ Tuple.sortDesc f

/-- Definitional unfolding of `decreasingScores`. -/
theorem decreasingScores_def [Fintype ι] (u : ι → ℝ) :
    decreasingScores u =
      let f : Fin (Fintype.card ι) → ℝ := u ∘ (Fintype.equivFin ι).symm
      f ∘ Tuple.sortDesc f :=
  rfl

/-- `decreasingScores u` is antitone (non-increasing). -/
theorem decreasingScores_antitone [Fintype ι] (u : ι → ℝ) :
    Antitone (decreasingScores u) :=
  Tuple.antitone_sortDesc (u ∘ (Fintype.equivFin ι).symm)

/-- Invariance of `decreasingScores u` under any enumeration `e : ι ≃ Fin (Fintype.card ι)`. -/
theorem decreasingScores_eq_comp_equiv [Fintype ι] (u : ι → ℝ)
    (e : ι ≃ Fin (Fintype.card ι)) :
    decreasingScores u = (u ∘ e.symm) ∘ Tuple.sortDesc (u ∘ e.symm) := by
  let e₀ := Fintype.equivFin ι
  let σ : Equiv.Perm (Fin (Fintype.card ι)) := e₀.symm.trans e
  have hcomp : u ∘ e₀.symm = (u ∘ e.symm) ∘ σ := by
    ext k
    simp [σ, e₀]
  rw [decreasingScores_def, hcomp]
  exact Tuple.comp_perm_comp_sortDesc_eq_comp_sortDesc (f := u ∘ e.symm) (σ := σ)

/-- For `u : Fin n → ℝ`, `decreasingScores u` coincides with `u ∘ Tuple.sortDesc u` up to
the canonical cardinality cast. -/
theorem decreasingScores_fin {n : ℕ} (u : Fin n → ℝ) (k : Fin (Fintype.card (Fin n))) :
    decreasingScores u k =
      u (Fin.cast (Fintype.card_fin n)
        (Tuple.sortDesc (u ∘ Fin.cast (Fintype.card_fin n)) k)) :=
  congrFun
    (decreasingScores_eq_comp_equiv u (Fin.castOrderIso (Fintype.card_fin n)).symm.toEquiv)
    k

/-- When `u : Fin n → ℝ` is already antitone, `decreasingScores u` agrees with `u`. -/
theorem decreasingScores_of_antitone {n : ℕ} {u : Fin n → ℝ} (hu : Antitone u)
    (k : Fin (Fintype.card (Fin n))) :
    decreasingScores u k = u (Fin.cast (Fintype.card_fin n) k) := by
  rw [decreasingScores_fin]
  let e : Fin (Fintype.card (Fin n)) ≃o Fin n := Fin.castOrderIso (Fintype.card_fin n)
  have hanti : Antitone (u ∘ e) := hu.comp_monotone e.monotone
  have huniq : (u ∘ e) ∘ Tuple.sortDesc (u ∘ e) =
      (u ∘ e) ∘ Equiv.refl (Fin (Fintype.card (Fin n))) :=
    Tuple.unique_antitone (Tuple.antitone_sortDesc (u ∘ e)) hanti
  exact congrFun huniq k

/-- Every coordinate `u i` appears in `decreasingScores u`. -/
theorem exists_eq_decreasingScores [Fintype ι] (u : ι → ℝ) (i : ι) :
    ∃ k : Fin (Fintype.card ι), decreasingScores u k = u i := by
  let e₀ := Fintype.equivFin ι
  let perm := Tuple.sortDesc (u ∘ e₀.symm)
  refine ⟨perm.symm (e₀ i), ?_⟩
  simp [decreasingScores_def, e₀, perm]

/-- Every entry of `decreasingScores u` is a coordinate of `u`. -/
theorem exists_eq_of_decreasingScores [Fintype ι] (u : ι → ℝ) (k : Fin (Fintype.card ι)) :
    ∃ i : ι, decreasingScores u k = u i := by
  let e₀ := Fintype.equivFin ι
  let perm := Tuple.sortDesc (u ∘ e₀.symm)
  exact ⟨e₀.symm (perm k), rfl⟩

/-- Minimum consecutive separation `\mathrm{gap}(u) = \min_{1 \le k \le n-1} (u_{(k)} - u_{(k+1)})`
of the decreasing rearrangement of `u : ι → ℝ` (equal to `0` when `Fintype.card ι ≤ 1`). -/
def rankingGap [Fintype ι] (u : ι → ℝ) : ℝ :=
  if h : 1 < Fintype.card ι then
    let s := decreasingScores u
    Finset.univ.inf' ⟨⟨0, Nat.sub_pos_of_lt h⟩, Finset.mem_univ _⟩
      fun k : Fin (Fintype.card ι - 1) ↦
        s ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩ - s ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩
  else 0

/-- Definitional unfolding of `rankingGap`. -/
theorem rankingGap_def [Fintype ι] (u : ι → ℝ) :
    rankingGap u =
      if h : 1 < Fintype.card ι then
        let s := decreasingScores u
        Finset.univ.inf' ⟨⟨0, Nat.sub_pos_of_lt h⟩, Finset.mem_univ _⟩
          fun k : Fin (Fintype.card ι - 1) ↦
            s ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩ - s ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩
      else 0 :=
  rfl

/-- `rankingGap u` is always nonnegative. -/
theorem rankingGap_nonneg [Fintype ι] (u : ι → ℝ) : 0 ≤ rankingGap u := by
  rw [rankingGap_def]
  split_ifs with h
  · refine Finset.le_inf' _ _ fun k _ ↦ ?_
    refine sub_nonneg.mpr (decreasingScores_antitone u ?_)
    exact Fin.mk_le_mk.mpr (Nat.le_succ k.val)
  · exact le_rfl

/-- Whenever `u j < u i`, the score difference `u i - u j` is at least `rankingGap u`. -/
theorem rankingGap_le_sub_of_lt [Fintype ι] {u : ι → ℝ} {i j : ι} (hij : u j < u i) :
    rankingGap u ≤ u i - u j := by
  have hij_ne : i ≠ j := fun h ↦ hij.ne (congrArg u h.symm)
  have hcard : 1 < Fintype.card ι := Fintype.one_lt_card_iff.mpr ⟨i, j, hij_ne⟩
  obtain ⟨a, ha⟩ := exists_eq_decreasingScores u i
  obtain ⟨b, hb⟩ := exists_eq_decreasingScores u j
  have hsba : decreasingScores u b < decreasingScores u a := by rwa [ha, hb]
  have hab : a < b := by
    by_contra hnot
    exact hsba.not_ge (decreasingScores_antitone u (not_lt.mp hnot))
  have ha_sub : a.val < Fintype.card ι - 1 :=
    Nat.lt_sub_of_add_lt (lt_of_le_of_lt hab b.isLt)
  let k : Fin (Fintype.card ι - 1) := ⟨a.val, ha_sub⟩
  rw [rankingGap_def, dite_eq_left hcard]
  have hle : Finset.univ.inf' ⟨⟨0, Nat.sub_pos_of_lt hcard⟩, Finset.mem_univ _⟩
      (fun m : Fin (Fintype.card ι - 1) ↦
        decreasingScores u ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ -
          decreasingScores u ⟨m.val + 1, Nat.add_lt_of_lt_sub m.isLt⟩) ≤
      decreasingScores u ⟨k.val, Nat.lt_of_lt_pred k.isLt⟩ -
        decreasingScores u ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ :=
    Finset.inf'_le _ (Finset.mem_univ k)
  have ha_eq : (⟨k.val, Nat.lt_of_lt_pred k.isLt⟩ : Fin (Fintype.card ι)) = a :=
    Fin.ext rfl
  have hsucc_le : (⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ : Fin (Fintype.card ι)) ≤ b :=
    Fin.mk_le_mk.mpr hab
  have hsb : decreasingScores u b ≤
      decreasingScores u ⟨k.val + 1, Nat.add_lt_of_lt_sub k.isLt⟩ :=
    decreasingScores_antitone u hsucc_le
  rw [ha_eq, ha] at hle
  linarith

end ScaleDeformed

/-! ### Antisymmetric/Symmetric Decomposition and Least-Squares Estimators -/

section DecompositionAndEstimators

variable {ι : Type*}

/-- Antisymmetric part `K = (X - Xᵀ) / 2` of a square matrix `X`. -/
def antisymmPart (X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (2⁻¹ : ℝ) • (X - Xᵀ)

/-- Definitional unfolding of `antisymmPart`. -/
theorem antisymmPart_def (X : Matrix ι ι ℝ) :
    antisymmPart X = (2⁻¹ : ℝ) • (X - Xᵀ) :=
  rfl

/-- Entrywise evaluation of `antisymmPart`. -/
@[simp, grind =]
theorem antisymmPart_apply (X : Matrix ι ι ℝ) (i j : ι) :
    antisymmPart X i j = (X i j - X j i) / 2 := by
  simp [antisymmPart, sub_eq_add_neg, div_eq_mul_inv, mul_comm]

/-- `antisymmPart X` is reciprocal. -/
theorem isReciprocal_antisymmPart (X : Matrix ι ι ℝ) :
    IsReciprocal (antisymmPart X) := by
  intro i j
  simp [antisymmPart_apply]
  ring

/-- Diagonal entries of `antisymmPart X` vanish. -/
theorem antisymmPart_diag (X : Matrix ι ι ℝ) (i : ι) :
    antisymmPart X i i = 0 := by
  simp [antisymmPart_apply]

/-- Symmetric part `H = (X + Xᵀ) / 2` of a square matrix `X`. -/
def symmPart (X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (2⁻¹ : ℝ) • (X + Xᵀ)

/-- Definitional unfolding of `symmPart`. -/
theorem symmPart_def (X : Matrix ι ι ℝ) :
    symmPart X = (2⁻¹ : ℝ) • (X + Xᵀ) :=
  rfl

/-- Entrywise evaluation of `symmPart`. -/
@[simp, grind =]
theorem symmPart_apply (X : Matrix ι ι ℝ) (i j : ι) :
    symmPart X i j = (X i j + X j i) / 2 := by
  simp [symmPart, div_eq_mul_inv, mul_comm]

/-- `symmPart X` is symmetric. -/
theorem isSymm_symmPart (X : Matrix ι ι ℝ) :
    (symmPart X).IsSymm := by
  ext i j
  simp [symmPart_apply, add_comm]

/-- Reconstruction of `X` from its antisymmetric and symmetric parts. -/
theorem antisymmPart_add_symmPart (X : Matrix ι ι ℝ) :
    antisymmPart X + symmPart X = X := by
  ext i j
  simp [antisymmPart_apply, symmPart_apply]
  ring

/-- Brutal reciprocal projection `X^\sharp = (X - Xᵀ) / 2 = K`. -/
def brutalProjection (X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  antisymmPart X

/-- Definitional unfolding of `brutalProjection`. -/
theorem brutalProjection_def (X : Matrix ι ι ℝ) :
    brutalProjection X = antisymmPart X :=
  rfl

/-- Entrywise evaluation of `brutalProjection`. -/
@[simp, grind =]
theorem brutalProjection_apply (X : Matrix ι ι ℝ) (i j : ι) :
    brutalProjection X i j = (X i j - X j i) / 2 :=
  antisymmPart_apply X i j

/-- Least-squares objective `\Phi(u) = \sum_{i ≠ j} (K_{ij} - (u_i - u_j))^2` for latent
ranking estimation. -/
def rankLSObjective [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (u : ι → ℝ) : ℝ :=
  ∑ i : ι, ∑ j : ι, if i ≠ j then (K i j - (u i - u j)) ^ 2 else 0

/-- Definitional unfolding of `rankLSObjective`. -/
theorem rankLSObjective_def [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℝ) (u : ι → ℝ) :
    rankLSObjective K u =
      ∑ i : ι, ∑ j : ι, if i ≠ j then (K i j - (u i - u j)) ^ 2 else 0 :=
  rfl

/-- Least-squares objective `\Psi(s) = \sum_{i ≠ j} (H_{ij} - (s_i + s_j))^2` for scale-deformation
estimation. -/
def scaleLSObjective [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℝ) (s : ι → ℝ) : ℝ :=
  ∑ i : ι, ∑ j : ι, if i ≠ j then (H i j - (s i + s j)) ^ 2 else 0

/-- Definitional unfolding of `scaleLSObjective`. -/
theorem scaleLSObjective_def [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℝ) (s : ι → ℝ) :
    scaleLSObjective H s =
      ∑ i : ι, ∑ j : ι, if i ≠ j then (H i j - (s i + s j)) ^ 2 else 0 :=
  rfl

/-- Row-average estimator `\widehat u_i(K) = \frac{1}{n} \sum_j K_{ij}` applied directly to an
antisymmetric matrix `K`. -/
def uHatOf [Fintype ι] (K : Matrix ι ι ℝ) (i : ι) : ℝ :=
  (∑ j : ι, K i j) / (Fintype.card ι : ℝ)

/-- Definitional unfolding of `uHatOf`. -/
theorem uHatOf_def [Fintype ι] (K : Matrix ι ι ℝ) (i : ι) :
    uHatOf K i = (∑ j : ι, K i j) / (Fintype.card ι : ℝ) :=
  rfl

/-- Entrywise evaluation of `uHatOf`. -/
@[simp, grind =]
theorem uHatOf_apply [Fintype ι] (K : Matrix ι ι ℝ) (i : ι) :
    uHatOf K i = (∑ j : ι, K i j) / (Fintype.card ι : ℝ) :=
  rfl

/-- Least-squares latent ranking estimator `\widehat u_i = \frac{1}{n} \sum_{j=1}^n K_{ij}`
(`\label{eq:uhat2}`, `\label{eq:uhat}`). -/
def uHat [Fintype ι] (X : Matrix ι ι ℝ) (i : ι) : ℝ :=
  uHatOf (antisymmPart X) i

/-- Definitional unfolding of `uHat`. -/
theorem uHat_def [Fintype ι] (X : Matrix ι ι ℝ) (i : ι) :
    uHat X i = uHatOf (antisymmPart X) i :=
  rfl

/-- Entrywise evaluation of `uHat`. -/
@[simp, grind =]
theorem uHat_apply [Fintype ι] (X : Matrix ι ι ℝ) (i : ι) :
    uHat X i = (∑ j : ι, antisymmPart X i j) / (Fintype.card ι : ℝ) :=
  rfl

/-- For any reciprocal matrix `K`, `uHatOf K` is centered (`\sum_i \widehat u_i = 0`). -/
theorem sum_uHatOf_eq_zero [Fintype ι] {K : Matrix ι ι ℝ} (hK : IsReciprocal K) :
    ∑ i : ι, uHatOf K i = 0 := by
  simp only [uHatOf_apply, ← Finset.sum_div]
  have hsum : ∑ i : ι, ∑ j : ι, K i j = 0 := by
    have hswap : ∑ i : ι, ∑ j : ι, K i j = ∑ i : ι, ∑ j : ι, K j i :=
      Finset.sum_comm
    have hneg : ∑ i : ι, ∑ j : ι, K j i = -∑ i : ι, ∑ j : ι, K i j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ hK i j
    linarith
  rw [hsum, zero_div]

/-- The latent ranking estimator `uHat X` is always centered (`\sum_i \widehat u_i = 0`). -/
theorem sum_uHat_eq_zero [Fintype ι] (X : Matrix ι ι ℝ) :
    ∑ i : ι, uHat X i = 0 :=
  sum_uHatOf_eq_zero (isReciprocal_antisymmPart X)

/-- `uHat X` lies in `centeredSubmodule ι`. -/
theorem uHat_mem_centeredSubmodule [Fintype ι] (X : Matrix ι ι ℝ) :
    uHat X ∈ centeredSubmodule ι :=
  sum_uHat_eq_zero X

/-- Off-diagonal row sum `r_i(H) = \sum_{j ≠ i} H_{ij}` of a matrix `H`. -/
def symmRowSum [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℝ) (i : ι) : ℝ :=
  ∑ j : ι, if j ≠ i then H i j else 0

/-- Definitional unfolding of `symmRowSum`. -/
theorem symmRowSum_def [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℝ) (i : ι) :
    symmRowSum H i = ∑ j : ι, if j ≠ i then H i j else 0 :=
  rfl

/-- Mean off-diagonal row sum `\bar r(H) = \frac{1}{n} \sum_{i=1}^n r_i(H)`. -/
def symmRowSumMean [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℝ) : ℝ :=
  (∑ i : ι, symmRowSum H i) / (Fintype.card ι : ℝ)

/-- Definitional unfolding of `symmRowSumMean`. -/
theorem symmRowSumMean_def [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℝ) :
    symmRowSumMean H = (∑ i : ι, symmRowSum H i) / (Fintype.card ι : ℝ) :=
  rfl

/-- Scale-deformation estimator `\widehat s_i(H) = \frac{r_i - \bar r}{n - 2}` applied directly to
a symmetric matrix `H`. -/
def sHatOf [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℝ) (i : ι) : ℝ :=
  (symmRowSum H i - symmRowSumMean H) / ((Fintype.card ι : ℝ) - 2)

/-- Definitional unfolding of `sHatOf`. -/
theorem sHatOf_def [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℝ) (i : ι) :
    sHatOf H i = (symmRowSum H i - symmRowSumMean H) / ((Fintype.card ι : ℝ) - 2) :=
  rfl

/-- Entrywise evaluation of `sHatOf`. -/
@[simp, grind =]
theorem sHatOf_apply [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℝ) (i : ι) :
    sHatOf H i = (symmRowSum H i - symmRowSumMean H) / ((Fintype.card ι : ℝ) - 2) :=
  rfl

/-- Least-squares scale-deformation estimator `\widehat s_i = \frac{r_i - \bar r}{n - 2}`
computed from the symmetric part `H = (X + Xᵀ) / 2` (`\label{eq:shat2}`, `\label{eq:shat}`). -/
def sHat [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℝ) (i : ι) : ℝ :=
  sHatOf (symmPart X) i

/-- Definitional unfolding of `sHat`. -/
theorem sHat_def [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℝ) (i : ι) :
    sHat X i = sHatOf (symmPart X) i :=
  rfl

/-- Entrywise evaluation of `sHat`. -/
@[simp, grind =]
theorem sHat_apply [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℝ) (i : ι) :
    sHat X i =
      (symmRowSum (symmPart X) i - symmRowSumMean (symmPart X)) / ((Fintype.card ι : ℝ) - 2) :=
  rfl

/-- For any matrix `H`, `sHatOf H` is centered (`\sum_i \widehat s_i = 0`). -/
theorem sum_sHatOf_eq_zero [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℝ) :
    ∑ i : ι, sHatOf H i = 0 := by
  by_cases hcard : Fintype.card ι = 0
  · rw [Fintype.card_eq_zero_iff] at hcard
    simp
  · have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard
    simp only [sHatOf_apply, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, symmRowSumMean_def]
    rw [mul_div_cancel_left₀ _ hn, sub_self, zero_div]

/-- The scale-deformation estimator `sHat X` is always centered (`\sum_i \widehat s_i = 0`). -/
theorem sum_sHat_eq_zero [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℝ) :
    ∑ i : ι, sHat X i = 0 :=
  sum_sHatOf_eq_zero (symmPart X)

/-- `sHat X` lies in `centeredSubmodule ι`. -/
theorem sHat_mem_centeredSubmodule [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℝ) :
    sHat X ∈ centeredSubmodule ι :=
  sum_sHat_eq_zero X

/-- Fitted structured comparison matrix `\widehat M_{ij} = \widehat u_i - \widehat u_j +
\widehat s_i + \widehat s_j`. -/
def fittedMatrix [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  scaleDeformedMatrix (uHat X) (sHat X)

/-- Definitional unfolding of `fittedMatrix`. -/
theorem fittedMatrix_def [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℝ) :
    fittedMatrix X = scaleDeformedMatrix (uHat X) (sHat X) :=
  rfl

/-- Entrywise evaluation of `fittedMatrix`. -/
@[simp, grind =]
theorem fittedMatrix_apply [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℝ) (i j : ι) :
    fittedMatrix X i j = uHat X i - uHat X j + sHat X i + sHat X j :=
  rfl

/-- Structured residual matrix `\widehat E = X - \widehat M` (`\label{eq:residual}`,
`\label{eq:estructcorr}`). -/
def residualMatrix [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  X - fittedMatrix X

/-- Definitional unfolding of `residualMatrix`. -/
theorem residualMatrix_def [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℝ) :
    residualMatrix X = X - fittedMatrix X :=
  rfl

/-- Entrywise evaluation of `residualMatrix`. -/
@[simp, grind =]
theorem residualMatrix_apply [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℝ) (i j : ι) :
    residualMatrix X i j = X i j - (uHat X i - uHat X j + sHat X i + sHat X j) := by
  simp [residualMatrix, fittedMatrix_apply]

/-- Unexplained matrix `\widehat E^\sharp = X - \widehat U` under brutal reciprocal projection
(`\label{eq:ebrutalcorr}`). -/
def brutalResidualMatrix [Fintype ι] (X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  X - rankMatrix (uHat X)

/-- Definitional unfolding of `brutalResidualMatrix`. -/
theorem brutalResidualMatrix_def [Fintype ι] (X : Matrix ι ι ℝ) :
    brutalResidualMatrix X = X - rankMatrix (uHat X) :=
  rfl

/-- Entrywise evaluation of `brutalResidualMatrix`. -/
@[simp, grind =]
theorem brutalResidualMatrix_apply [Fintype ι] (X : Matrix ι ι ℝ) (i j : ι) :
    brutalResidualMatrix X i j = X i j - (uHat X i - uHat X j) :=
  rfl

end DecompositionAndEstimators

/-! ### Noise Calibration and Scale-Deformation Indicators -/

section Indicators

variable {ι : Type*} [Fintype ι]

section Frobenius
open scoped Matrix.Norms.Frobenius

/-- Frobenius norm `\|A\|_F` of a square real matrix `A`. -/
def frobeniusNorm (A : Matrix ι ι ℝ) : ℝ :=
  ‖A‖

/-- Definitional unfolding of `frobeniusNorm`. -/
theorem frobeniusNorm_def (A : Matrix ι ι ℝ) :
    frobeniusNorm A = ‖A‖ :=
  rfl

end Frobenius

/-- Expression of `frobeniusNorm A` as `√(∑ i, ∑ j, A i j ^ 2)`. -/
theorem frobeniusNorm_eq_sqrt (A : Matrix ι ι ℝ) :
    frobeniusNorm A = √(∑ i : ι, ∑ j : ι, A i j ^ 2) := by
  have h := Matrix.frobenius_norm_def A
  change frobeniusNorm A = _ at h
  rw [h, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]

/-- Squared Frobenius norm `\|A\|_F^2 = \sum_{i,j} A_{ij}^2`. -/
theorem frobeniusNorm_sq (A : Matrix ι ι ℝ) :
    frobeniusNorm A ^ 2 = ∑ i : ι, ∑ j : ι, A i j ^ 2 := by
  rw [frobeniusNorm_eq_sqrt]
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)

/-- Residual reciprocity indicator `IR_2(Y) = \frac{2}{n(n-1)} \sum_{i < j} (Y_{ij} + Y_{ji})^2`
(`\label{eq:IR2corr}`). -/
def IR2 [DecidableEq ι] (Y : Matrix ι ι ℝ) : ℝ :=
  (∑ i : ι, ∑ j : ι, if i ≠ j then (Y i j + Y j i) ^ 2 else 0) /
    ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))

/-- Definitional unfolding of `IR2`. -/
theorem IR2_def [DecidableEq ι] (Y : Matrix ι ι ℝ) :
    IR2 Y =
      (∑ i : ι, ∑ j : ι, if i ≠ j then (Y i j + Y j i) ^ 2 else 0) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) :=
  rfl

/-- Residual triangular indicator
`IC_2(Y) = \frac{1}{n(n-1)(n-2)} \sum_{i,j,k \text{ distinct}} (Y_{ik} - Y_{ij} - Y_{jk})^2`
(`\label{eq:IC2corr}`). -/
def IC2 [DecidableEq ι] (Y : Matrix ι ι ℝ) : ℝ :=
  (∑ i : ι, ∑ j : ι, ∑ k : ι,
    if i ≠ j ∧ j ≠ k ∧ i ≠ k then (Y i k - Y i j - Y j k) ^ 2 else 0) /
    ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * ((Fintype.card ι : ℝ) - 2))

/-- Definitional unfolding of `IC2`. -/
theorem IC2_def [DecidableEq ι] (Y : Matrix ι ι ℝ) :
    IC2 Y =
      (∑ i : ι, ∑ j : ι, ∑ k : ι,
        if i ≠ j ∧ j ≠ k ∧ i ≠ k then (Y i k - Y i j - Y j k) ^ 2 else 0) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * ((Fintype.card ι : ℝ) - 2)) :=
  rfl

/-- Plug-in estimator `\widehat\sigma^2 = \frac{1}{3} IC_2(\widehat E)` of the residual variance
(`\label{eq:sigmahatcorr}`). -/
def sigmaSqHat [DecidableEq ι] (X : Matrix ι ι ℝ) : ℝ :=
  IC2 (residualMatrix X) / 3

/-- Definitional unfolding of `sigmaSqHat`. -/
theorem sigmaSqHat_def [DecidableEq ι] (X : Matrix ι ι ℝ) :
    sigmaSqHat X = IC2 (residualMatrix X) / 3 :=
  rfl

/-- Effective residual standard deviation estimator `\widehat\sigma = \sqrt{IC_2(\widehat E) / 3}`
(`\label{eq:sigmahatcorr}`). -/
def sigmaHat [DecidableEq ι] (X : Matrix ι ι ℝ) : ℝ :=
  √(sigmaSqHat X)

/-- Definitional unfolding of `sigmaHat`. -/
theorem sigmaHat_def [DecidableEq ι] (X : Matrix ι ι ℝ) :
    sigmaHat X = √(sigmaSqHat X) :=
  rfl

/-- Estimator `\widehat\rho = \frac{3}{2} \frac{IR_2(\widehat E)}{IC_2(\widehat E)} - 1` of
opposite-pair residual dependence (`\label{eq:rhohatcorr}`). -/
def rhoHat [DecidableEq ι] (X : Matrix ι ι ℝ) : ℝ :=
  (3 / 2 : ℝ) * (IR2 (residualMatrix X) / IC2 (residualMatrix X)) - 1

/-- Definitional unfolding of `rhoHat`. -/
theorem rhoHat_def [DecidableEq ι] (X : Matrix ι ι ℝ) :
    rhoHat X = (3 / 2 : ℝ) * (IR2 (residualMatrix X) / IC2 (residualMatrix X)) - 1 :=
  rfl

/-- Global scale-deformation ratio `\Lambda = \|\widehat S\|_F / \|\widehat U\|_F`
(`\label{eq:Lambdacorr}`). -/
def scaleDeformationRatio [DecidableEq ι] (X : Matrix ι ι ℝ) : ℝ :=
  frobeniusNorm (scaleMatrix (sHat X)) / frobeniusNorm (rankMatrix (uHat X))

/-- Definitional unfolding of `scaleDeformationRatio`. -/
theorem scaleDeformationRatio_def [DecidableEq ι] (X : Matrix ι ι ℝ) :
    scaleDeformationRatio X =
      frobeniusNorm (scaleMatrix (sHat X)) / frobeniusNorm (rankMatrix (uHat X)) :=
  rfl

/-- Scale-impact ranking-compatibility index
`\Gamma = \frac{2 \|\widehat s\|_\infty}{\mathrm{gap}(\widehat u)}` (`\label{eq:Gammacorr}`). -/
def scaleImpactIndex [DecidableEq ι] (X : Matrix ι ι ℝ) : ℝ :=
  (2 * ‖sHat X‖) / rankingGap (uHat X)

/-- Definitional unfolding of `scaleImpactIndex`. -/
theorem scaleImpactIndex_def [DecidableEq ι] (X : Matrix ι ι ℝ) :
    scaleImpactIndex X = (2 * ‖sHat X‖) / rankingGap (uHat X) :=
  rfl

end Indicators

/-! ### Covariance Matrix, Gaussian Ranking Law, and Ranking Regions -/

section GaussianAndRegions

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- Centered hyperplane projection covariance matrix `c \left(I - \frac{1}{n} J\right)`. -/
def centeredProjectionCov (c : ℝ) : Matrix ι ι ℝ :=
  c • (1 - ((Fintype.card ι : ℝ)⁻¹) • Matrix.of fun _ _ ↦ 1)

/-- Definitional unfolding of `centeredProjectionCov`. -/
theorem centeredProjectionCov_def (c : ℝ) :
    centeredProjectionCov ι c =
      c • (1 - ((Fintype.card ι : ℝ)⁻¹) • Matrix.of fun _ _ ↦ 1) :=
  rfl

/-- Entrywise evaluation of `centeredProjectionCov`. -/
@[simp, grind =]
theorem centeredProjectionCov_apply (c : ℝ) (i j : ι) :
    centeredProjectionCov ι c i j =
      c * ((if i = j then 1 else 0) - (Fintype.card ι : ℝ)⁻¹) := by
  simp [centeredProjectionCov, Matrix.one_apply]

/-- Population covariance matrix
`\mathrm{Cov}(\widehat u - u) = \frac{(1 - \rho)\sigma^2}{2n}\left(I - \frac{1}{n}J\right)`
of the centered least-squares ranking estimator. -/
def popRankingCov (σ ρ : ℝ) : Matrix ι ι ℝ :=
  centeredProjectionCov ι (((1 - ρ) * σ ^ 2) / (2 * (Fintype.card ι : ℝ)))

/-- Definitional unfolding of `popRankingCov`. -/
theorem popRankingCov_def (σ ρ : ℝ) :
    popRankingCov ι σ ρ =
      centeredProjectionCov ι (((1 - ρ) * σ ^ 2) / (2 * (Fintype.card ι : ℝ))) :=
  rfl

/-- Entrywise evaluation of `popRankingCov`. -/
@[simp, grind =]
theorem popRankingCov_apply (σ ρ : ℝ) (i j : ι) :
    popRankingCov ι σ ρ i j =
      (((1 - ρ) * σ ^ 2) / (2 * (Fintype.card ι : ℝ))) *
        ((if i = j then 1 else 0) - (Fintype.card ι : ℝ)⁻¹) :=
  centeredProjectionCov_apply ι _ i j

variable {ι}

/-- Plug-in covariance estimator
`\widehat\Sigma_u = \frac{(1 - \widehat\rho)\widehat\sigma^2}{2n}\left(I - \frac{1}{n}J\right)`
(`\label{eq:Sigmahatcorr}`). -/
def sigmaHatU (X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  centeredProjectionCov ι (((1 - rhoHat X) * sigmaSqHat X) / (2 * (Fintype.card ι : ℝ)))

/-- Definitional unfolding of `sigmaHatU`. -/
theorem sigmaHatU_def (X : Matrix ι ι ℝ) :
    sigmaHatU X =
      centeredProjectionCov ι (((1 - rhoHat X) * sigmaSqHat X) / (2 * (Fintype.card ι : ℝ))) :=
  rfl

/-- Entrywise evaluation of `sigmaHatU`. -/
@[simp, grind =]
theorem sigmaHatU_apply (X : Matrix ι ι ℝ) (i j : ι) :
    sigmaHatU X i j =
      (((1 - rhoHat X) * sigmaSqHat X) / (2 * (Fintype.card ι : ℝ))) *
        ((if i = j then 1 else 0) - (Fintype.card ι : ℝ)⁻¹) :=
  centeredProjectionCov_apply ι _ i j

/-- Calibrated Gaussian uncertainty law
`U^\ast \sim \mathcal N_{\mathcal H}(\widehat u, \widehat\Sigma_u)` on `EuclideanSpace ℝ ι`
(`\label{eq:gaussianucorr}`). -/
def gaussianRankingLaw (X : Matrix ι ι ℝ) : Measure (EuclideanSpace ℝ ι) :=
  multivariateGaussian (WithLp.toLp 2 (uHat X)) (sigmaHatU X)

/-- Definitional unfolding of `gaussianRankingLaw`. -/
theorem gaussianRankingLaw_def (X : Matrix ι ι ℝ) :
    gaussianRankingLaw X = multivariateGaussian (WithLp.toLp 2 (uHat X)) (sigmaHatU X) :=
  rfl

omit [DecidableEq ι] in
/-- Admissible strict ranking region
`\mathcal R(i_1, \dots, i_n) = \{v \in \mathcal H : v_{i_1} > \cdots > v_{i_n}\}` for an
ordering `perm : Fin (Fintype.card ι) ≃ ι` (`\label{eq:rankingregioncorr}`). -/
def rankingRegion (perm : Fin (Fintype.card ι) ≃ ι) : Set (EuclideanSpace ℝ ι) :=
  {v | v ∈ centeredEuclideanSubmodule ι ∧ StrictAnti (v ∘ perm)}

omit [DecidableEq ι] in
/-- Membership characterization in `rankingRegion perm`. -/
@[simp, grind =]
theorem mem_rankingRegion (perm : Fin (Fintype.card ι) ≃ ι) (v : EuclideanSpace ℝ ι) :
    v ∈ rankingRegion perm ↔ v ∈ centeredEuclideanSubmodule ι ∧ StrictAnti (v ∘ perm) :=
  Iff.rfl

omit [DecidableEq ι] in
/-- Summary event that alternative `i` is strictly ranked first among centered vectors. -/
def topRankedEvent (i : ι) : Set (EuclideanSpace ℝ ι) :=
  {v | v ∈ centeredEuclideanSubmodule ι ∧ ∀ j : ι, j ≠ i → v j < v i}

omit [DecidableEq ι] in
/-- Membership characterization in `topRankedEvent i`. -/
@[simp, grind =]
theorem mem_topRankedEvent (i : ι) (v : EuclideanSpace ℝ ι) :
    v ∈ topRankedEvent i ↔ v ∈ centeredEuclideanSubmodule ι ∧ ∀ j : ι, j ≠ i → v j < v i :=
  Iff.rfl

omit [DecidableEq ι] in
/-- Summary event that alternative `i` belongs to the top `k` alternatives (fewer than `k`
alternatives strictly outrank `i`) among centered vectors. -/
def topKEvent (k : ℕ) (i : ι) : Set (EuclideanSpace ℝ ι) :=
  {v | v ∈ centeredEuclideanSubmodule ι ∧ (Finset.univ.filter fun j : ι ↦ v i < v j).card < k}

omit [DecidableEq ι] in
/-- Membership characterization in `topKEvent k i`. -/
@[simp, grind =]
theorem mem_topKEvent (k : ℕ) (i : ι) (v : EuclideanSpace ℝ ι) :
    v ∈ topKEvent k i ↔
      v ∈ centeredEuclideanSubmodule ι ∧ (Finset.univ.filter fun j : ι ↦ v i < v j).card < k :=
  Iff.rfl

omit [DecidableEq ι] in
/-- Summary event that alternative `i` is strictly ranked above alternative `j` among centered
vectors. -/
def pairwisePrecedenceEvent (i j : ι) : Set (EuclideanSpace ℝ ι) :=
  {v | v ∈ centeredEuclideanSubmodule ι ∧ v j < v i}

omit [DecidableEq ι] in
/-- Membership characterization in `pairwisePrecedenceEvent i j`. -/
@[simp, grind =]
theorem mem_pairwisePrecedenceEvent (i j : ι) (v : EuclideanSpace ℝ ι) :
    v ∈ pairwisePrecedenceEvent i j ↔ v ∈ centeredEuclideanSubmodule ι ∧ v j < v i :=
  Iff.rfl

/-- Estimated ranking-region probability
`\widehat{\mathbb P}(\mathcal R) = \mathbb P(U^\ast \in \mathcal R)` (`\label{eq:pregioncorr}`). -/
def rankingRegionProb (X : Matrix ι ι ℝ) (perm : Fin (Fintype.card ι) ≃ ι) : ℝ :=
  (gaussianRankingLaw X).real (rankingRegion perm)

/-- Definitional unfolding of `rankingRegionProb`. -/
theorem rankingRegionProb_def (X : Matrix ι ι ℝ) (perm : Fin (Fintype.card ι) ≃ ι) :
    rankingRegionProb X perm = (gaussianRankingLaw X).real (rankingRegion perm) :=
  rfl

/-- Estimated probability that alternative `i` is ranked first. -/
def topRankedProb (X : Matrix ι ι ℝ) (i : ι) : ℝ :=
  (gaussianRankingLaw X).real (topRankedEvent i)

/-- Definitional unfolding of `topRankedProb`. -/
theorem topRankedProb_def (X : Matrix ι ι ℝ) (i : ι) :
    topRankedProb X i = (gaussianRankingLaw X).real (topRankedEvent i) :=
  rfl

/-- Estimated probability that alternative `i` belongs to the top `k` alternatives. -/
def topKProb (X : Matrix ι ι ℝ) (k : ℕ) (i : ι) : ℝ :=
  (gaussianRankingLaw X).real (topKEvent k i)

/-- Definitional unfolding of `topKProb`. -/
theorem topKProb_def (X : Matrix ι ι ℝ) (k : ℕ) (i : ι) :
    topKProb X k i = (gaussianRankingLaw X).real (topKEvent k i) :=
  rfl

/-- Estimated pairwise precedence probability `\widehat{\mathbb P}(U^\ast_i > U^\ast_j)`. -/
def pairwisePrecedenceProb (X : Matrix ι ι ℝ) (i j : ι) : ℝ :=
  (gaussianRankingLaw X).real (pairwisePrecedenceEvent i j)

/-- Definitional unfolding of `pairwisePrecedenceProb`. -/
theorem pairwisePrecedenceProb_def (X : Matrix ι ι ℝ) (i j : ι) :
    pairwisePrecedenceProb X i j = (gaussianRankingLaw X).real (pairwisePrecedenceEvent i j) :=
  rfl

end GaussianAndRegions

end Papers.arxiv_2604_04588
