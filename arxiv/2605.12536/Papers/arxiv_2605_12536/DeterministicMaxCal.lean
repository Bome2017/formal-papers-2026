module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kearney, "Information as
   Maximum-Caliber Deviation: A bridge between Integrated Information Theory and the Free Energy
   Principle", arXiv:2605.12536 (v1), https://arxiv.org/abs/2605.12536v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12536.IIT

/-!
# Deterministic Transition Networks and MaxCal Foundations of IIT

Formalization of Section 4.2 (`4-info-dev/4_info_dev.tex`, Sections 4.2.1–4.2.3) of
`arXiv:2605.12536v1`:

1. **Deterministic transition networks**:
   uniform optimality of `maxCalInputDist` for deterministic transition matrices
   (`maxCalInputDist_eq_uniform_of_det`), partition constant `maxCalPartition = |X|`, and path
   entropy bound `pathEntropy_le_log_card_of_det`.
2. **Subsidiary transition networks and unconstrained repertoires (`4_info_dev.tex:284-300`)**:
   `subsidiaryTransitionMatrix` fixing background inputs $\bm{Y}_\bot^t$ and marginalizing over
   $\bm{V}_\bot^{t+1}$, inheriting stochasticity and determinism, and identification of IIT's
   `unconstrainedEffectRepertoire` and `unconstrainedCauseRepertoire` with the MaxCal output and
   input distributions.
3. **Constrained cause support (`4_info_dev.tex:414-425`)**:
   `causeSupport` and `causeSupportFinset`, and uniform optimality of `condCauseDist` on
   `causeSupportFinset` for deterministic transitions.
4. **Deterministic partitioned transition matrices (`4_info_dev.tex:546-561`)**:
   `detPartitionedMatrix` and exact factorization of its uniform MaxCal output marginal into
   disrupted-factor conditional effect distributions
   (`outputMarginal_uniform_detPartitionedMatrix`).

## Main declarations

- `Papers.arxiv_2605_12536.maxCalPartition_eq_card_of_det`,
  `Papers.arxiv_2605_12536.maxCalInputDist_eq_uniform_of_det`,
  `Papers.arxiv_2605_12536.pathEntropy_le_log_card_of_det`.
- `Papers.arxiv_2605_12536.subsidiaryTransitionMatrix`,
  `Papers.arxiv_2605_12536.isStochasticMatrix_subsidiaryTransitionMatrix`,
  `Papers.arxiv_2605_12536.isDeterministicMatrix_subsidiaryTransitionMatrix`,
  `Papers.arxiv_2605_12536.unconstrainedEffectRepertoire_eq_outputMarginal`,
  `Papers.arxiv_2605_12536.maxCalInputDist_subsidiary_eq_unconstrainedCauseRepertoire`.
- `Papers.arxiv_2605_12536.causeSupport`,
  `Papers.arxiv_2605_12536.causeSupportFinset`,
  `Papers.arxiv_2605_12536.condCauseDist_eq_uniform_causeSupport_of_det`.
- `Papers.arxiv_2605_12536.detPartitionedMatrix`,
  `Papers.arxiv_2605_12536.isStochasticMatrix_detPartitionedMatrix`,
  `Papers.arxiv_2605_12536.outputMarginal_uniform_detPartitionedMatrix`.

## Source correspondence

Corresponds to Sections 4.2.1–4.2.3 (`4-info-dev/4_info_dev.tex`) of
`arXiv:2605.12536v1`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped BigOperators
open Finset InformationTheory ProbabilityTheory

namespace Papers.arxiv_2605_12536

section DeterministicMaxCalIIT

variable {ι : Type*} {Ω : ι → Type*}

/-- For any deterministic transition probability matrix `P` (`Basic.lean`), the unconstrained MaxCal
partition constant equals $|X|$ and `maxCalInputDist P` is the uniform distribution on `X`
(`4_info_dev.tex:286`). -/
theorem maxCalPartition_eq_card_of_det {X Y : Type*} [Fintype X] [Fintype Y]
    {P : Matrix X Y ℝ} (hP : IsDeterministicMatrix P) :
    maxCalPartition P = Fintype.card X := by
  rw [maxCalPartition_def]
  simp_rw [rowCondEntropy_eq_zero_of_isDeterministicMatrix hP, Real.exp_zero,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- For a deterministic transition matrix `P`, the unconstrained MaxCal input distribution equals
the uniform distribution on `X` (`4_info_dev.tex:286`). -/
theorem maxCalInputDist_eq_uniform_of_det {X Y : Type*} [Fintype X] [Fintype Y]
    {P : Matrix X Y ℝ} (hP : IsDeterministicMatrix P) (x : X) :
    maxCalInputDist P x = (Fintype.card X : ℝ)⁻¹ := by
  rw [maxCalInputDist_apply, rowCondEntropy_eq_zero_of_isDeterministicMatrix hP x, Real.exp_zero,
    maxCalPartition_eq_card_of_det hP, one_div]

/-- Path entropy under a deterministic transition matrix `P` is bounded by $\log |X|$. -/
theorem pathEntropy_le_log_card_of_det {X Y : Type*} [Fintype X] [Fintype Y]
    {ρ : X → ℝ} {P : Matrix X Y ℝ} (hρ : IsProbDist ρ) (hP : IsDeterministicMatrix P) :
    pathEntropy ρ P ≤ Real.log (Fintype.card X) := by
  rw [pathEntropy_eq_of_isDeterministicMatrix hρ.nonneg hP]
  exact finiteShannonEntropy_le_log_card hρ

/-- Subsidiary transition matrix $\bm{P}_{\bm{Y}}(\cdot, \cdot \mid \bm{y}_{\bot}^t)$
(`4_info_dev.tex:290`): fixes background inputs $\bm{Y}_{\bot}^t$ to `x0` and marginalizes
outputs onto subset `V`. -/
def subsidiaryTransitionMatrix [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ)
    (Y V : Finset ι) (x0 : FullSpace Ω) :
    Matrix (SubsystemSpace Ω Y) (SubsystemSpace Ω V) ℝ :=
  fun y v ↦ subMatrixMarginal P V (spliceSubsystem Y y x0) v

/-- Unfolding lemma for `subsidiaryTransitionMatrix`. -/
lemma subsidiaryTransitionMatrix_def [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ)
    (Y V : Finset ι) (x0 : FullSpace Ω) :
    subsidiaryTransitionMatrix P Y V x0 =
      fun y v ↦ subMatrixMarginal P V (spliceSubsystem Y y x0) v := by rfl

/-- Entrywise evaluation lemma for `subsidiaryTransitionMatrix`. -/
@[grind =]
lemma subsidiaryTransitionMatrix_apply [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ)
    (Y V : Finset ι) (x0 : FullSpace Ω) (y : SubsystemSpace Ω Y) (v : SubsystemSpace Ω V) :
    subsidiaryTransitionMatrix P Y V x0 y v =
      subMatrixMarginal P V (spliceSubsystem Y y x0) v := by rfl

/-- Any row-stochastic full transition matrix induces a row-stochastic subsidiary transition
matrix. -/
theorem isStochasticMatrix_subsidiaryTransitionMatrix [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    {P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ} (hP : IsStochasticMatrix P)
    (Y V : Finset ι) (x0 : FullSpace Ω) :
    IsStochasticMatrix (subsidiaryTransitionMatrix P Y V x0) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun y v ↦ (isProbDist_subMatrixMarginal hP V _).nonneg v, fun y ↦ ?_⟩
  exact (isProbDist_subMatrixMarginal hP V _).sum_eq_one

/-- Determinism passes from the full transition matrix `P` to every subsidiary transition matrix
`subsidiaryTransitionMatrix P Y V x0`. -/
theorem isDeterministicMatrix_subsidiaryTransitionMatrix [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    {P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ} (hP : IsDeterministicMatrix P)
    (Y V : Finset ι) (x0 : FullSpace Ω) :
    IsDeterministicMatrix (subsidiaryTransitionMatrix P Y V x0) := by
  refine ⟨isStochasticMatrix_subsidiaryTransitionMatrix hP.1 Y V x0, fun y ↦ ?_⟩
  obtain ⟨x', hx'⟩ := hP.2 (spliceSubsystem Y y x0)
  refine ⟨restrictSubsystem V x', ?_⟩
  have h1 : subMatrixMarginal P V (spliceSubsystem Y y x0) (restrictSubsystem V x') ≤ 1 :=
    (isProbDist_subMatrixMarginal hP.1 V _).le_one _
  have hle : (1 : ℝ) ≤
      subMatrixMarginal P V (spliceSubsystem Y y x0) (restrictSubsystem V x') := by
    rw [subMatrixMarginal_def, ← hx']
    refine Finset.single_le_sum (f := fun z ↦
        if restrictSubsystem V z = restrictSubsystem V x' then P (spliceSubsystem Y y x0) z else 0)
      (fun z _ ↦ by split_ifs <;> [exact hP.1.nonneg _ z; exact le_rfl])
      (Finset.mem_univ x') |>.trans_eq' ?_
    simp
  exact le_antisymm h1 hle

/-- **MaxCal characterization of IIT unconstrained cause and effect repertoires**
(`4_info_dev.tex:288-295`): equipping the subsidiary network `subsidiaryTransitionMatrix P Y V x0`
with the uniform input distribution `unconstrainedCauseRepertoire Ω Y` produces IIT's
`unconstrainedEffectRepertoire P Y V x0` as its output marginal. -/
theorem unconstrainedEffectRepertoire_eq_outputMarginal [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (Y V : Finset ι) (x0 : FullSpace Ω) :
    outputMarginal (unconstrainedCauseRepertoire Ω Y) (subsidiaryTransitionMatrix P Y V x0) =
      unconstrainedEffectRepertoire P Y V x0 := by
  ext v
  rw [outputMarginal_apply, unconstrainedEffectRepertoire_def, condEffectDist_def]
  let eDiff : SubsystemSpace Ω (Y \ ∅) ≃ SubsystemSpace Ω Y :=
    { toFun := fun w i ↦ w ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, Finset.notMem_empty _⟩⟩
      invFun := fun y i ↦ y ⟨i.1, (Finset.mem_sdiff.mp i.2).1⟩
      left_inv := fun w ↦ by ext ⟨i, hi⟩; rfl
      right_inv := fun y ↦ by ext ⟨i, hi⟩; rfl }
  have hcard : Fintype.card (SubsystemSpace Ω (Y \ ∅)) = Fintype.card (SubsystemSpace Ω Y) :=
    Fintype.card_congr eDiff
  rw [hcard]
  have hsum : (∑ y : SubsystemSpace Ω Y,
        unconstrainedCauseRepertoire Ω Y y * subsidiaryTransitionMatrix P Y V x0 y v) =
      (Fintype.card (SubsystemSpace Ω Y) : ℝ)⁻¹ *
        ∑ y : SubsystemSpace Ω Y, subMatrixMarginal P V (spliceSubsystem Y y x0) v := by
    simp_rw [unconstrainedCauseRepertoire_apply, ← Finset.mul_sum]
    rfl
  rw [hsum]
  congr 1
  rw [← Equiv.sum_comp eDiff.symm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hsp : spliceSubsystem (Y \ ∅) (eDiff.symm y) x0 = spliceSubsystem Y y x0 := by
    ext i
    by_cases hi : i ∈ Y
    · have hi' : i ∈ Y \ ∅ := Finset.mem_sdiff.mpr ⟨hi, Finset.notMem_empty _⟩
      rw [spliceSubsystem_apply_of_mem (Y \ ∅) _ x0 hi', spliceSubsystem_apply_of_mem Y _ x0 hi]
      rfl
    · have hi' : i ∉ Y \ ∅ := fun h ↦ hi (Finset.mem_sdiff.mp h).1
      rw [spliceSubsystem_apply_of_not_mem (Y \ ∅) _ x0 hi',
        spliceSubsystem_apply_of_not_mem Y _ x0 hi]
  rw [hsp]

/-- For deterministic `P`, the unconstrained MaxCal input distribution of
`subsidiaryTransitionMatrix` coincides with IIT's `unconstrainedCauseRepertoire Ω Y`. -/
theorem maxCalInputDist_subsidiary_eq_unconstrainedCauseRepertoire [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    {P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ} (hP : IsDeterministicMatrix P)
    (Y V : Finset ι) (x0 : FullSpace Ω) :
    maxCalInputDist (subsidiaryTransitionMatrix P Y V x0) =
      unconstrainedCauseRepertoire Ω Y := by
  ext y
  rw [maxCalInputDist_eq_uniform_of_det
    (isDeterministicMatrix_subsidiaryTransitionMatrix hP Y V x0) y,
    unconstrainedCauseRepertoire_apply]

/-- Constrained deterministic cause support
$\mathrm{Supp}(\bm{v}^{t+1}) = \{ \bm{y}^t : \bm{P}_{\bm{Y}}(\bm{y}^t, \bm{v}^{t+1} \mid
\bm{y}_{\bot}^t) = 1 \}$ (`4_info_dev.tex:414`). -/
def causeSupport [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (Y V : Finset ι) (xPrev x0 : FullSpace Ω) :
    Set (SubsystemSpace Ω Y) :=
  {y | subsidiaryTransitionMatrix P Y V xPrev y (restrictSubsystem V x0) = 1}

/-- Membership characterization for `causeSupport`. -/
@[grind =]
lemma mem_causeSupport_iff [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] {P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ} {Y V : Finset ι}
    {xPrev x0 : FullSpace Ω} {y : SubsystemSpace Ω Y} :
    y ∈ causeSupport P Y V xPrev x0 ↔
      subsidiaryTransitionMatrix P Y V xPrev y (restrictSubsystem V x0) = 1 := by rfl

/-- Finite subset corresponding to `causeSupport`. -/
def causeSupportFinset [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) (Y V : Finset ι) (xPrev x0 : FullSpace Ω) :
    Finset (SubsystemSpace Ω Y) :=
  by classical exact
    Finset.univ.filter fun y ↦
      subsidiaryTransitionMatrix P Y V xPrev y (restrictSubsystem V x0) = 1

@[simp]
lemma mem_causeSupportFinset_iff [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] {P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ} {Y V : Finset ι}
    {xPrev x0 : FullSpace Ω} {y : SubsystemSpace Ω Y} :
    y ∈ causeSupportFinset P Y V xPrev x0 ↔ y ∈ causeSupport P Y V xPrev x0 := by
  classical simp [causeSupportFinset, causeSupport]

/-- Entrywise membership characterization for `causeSupportFinset`. -/
lemma mem_causeSupportFinset_iff_eq_one [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] {P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ} {Y V : Finset ι}
    {xPrev x0 : FullSpace Ω} {y : SubsystemSpace Ω Y} :
    y ∈ causeSupportFinset P Y V xPrev x0 ↔
      subsidiaryTransitionMatrix P Y V xPrev y (restrictSubsystem V x0) = 1 := by
  exact mem_causeSupportFinset_iff.trans mem_causeSupport_iff

/-- **Constrained MaxEnt characterization of the IIT cause repertoire** (`4_info_dev.tex:414-425`):
for any deterministic matrix `P` and realizable output $\bm{v}^{t+1}$ (`causeSupportFinset`
nonempty), `condCauseDist P Y Y V xPrev x0` is the uniform distribution on
`causeSupportFinset`. -/
theorem condCauseDist_eq_uniform_causeSupport_of_det [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    {P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ} (hP : IsDeterministicMatrix P)
    (Y V : Finset ι) (xPrev x0 : FullSpace Ω)
    (hne : (causeSupportFinset P Y V xPrev x0).Nonempty) (y : SubsystemSpace Ω Y) :
    HasReachableCause P Y Y V xPrev x0 ∧
      IsProbDist (condCauseDist P Y Y V xPrev x0) ∧
      condCauseDist P Y Y V xPrev x0 y =
        if y ∈ causeSupportFinset P Y V xPrev x0 then
          ((causeSupportFinset P Y V xPrev x0).card : ℝ)⁻¹
        else 0 := by
  classical
  have hlik_eq : ∀ u : SubsystemSpace Ω Y,
      causeUnnormLikelihood P Y Y V xPrev x0 u =
        if u ∈ causeSupportFinset P Y V xPrev x0 then 1 else 0 := fun u ↦ by
    have hs : causeUnnormLikelihood P Y Y V xPrev x0 u =
        subsidiaryTransitionMatrix P Y V xPrev u (restrictSubsystem V x0) := by
      rw [causeUnnormLikelihood_def, subsidiaryTransitionMatrix_def]
      have huniq : Unique (SubsystemSpace Ω (Y \ Y)) := by
        rw [Finset.sdiff_self]; exact instUniqueSubsystemSpaceEmpty
      rw [Fintype.sum_unique]
      have hsp : spliceSubsystem (Y \ Y) default xPrev = xPrev := by
        ext i; exact spliceSubsystem_apply_of_not_mem _ _ _ (by simp)
      rw [hsp]
    rw [hs]
    split_ifs with hu
    · exact (mem_causeSupportFinset_iff.mp hu)
    · have hdet := isDeterministicMatrix_subsidiaryTransitionMatrix hP Y V xPrev
      obtain ⟨v₀, hv₀⟩ := hdet.2 u
      by_cases hv : v₀ = restrictSubsystem V x0
      · subst hv; exact absurd (mem_causeSupportFinset_iff.mpr hv₀) hu
      · have hle : (subsidiaryTransitionMatrix P Y V xPrev u) v₀ +
            (subsidiaryTransitionMatrix P Y V xPrev u) (restrictSubsystem V x0) ≤ 1 := by
          rw [← hdet.1.row_sum u]
          exact (Finset.sum_pair hv).symm.trans_le
            (Finset.sum_le_sum_of_subset_of_nonneg (s := {v₀, restrictSubsystem V x0})
              (Finset.subset_univ _) (fun z _ _ ↦ hdet.1.nonneg u z))
        linarith [hdet.1.nonneg u (restrictSubsystem V x0)]
  have hden : (∑ u : SubsystemSpace Ω Y, causeUnnormLikelihood P Y Y V xPrev x0 u) =
      ((causeSupportFinset P Y V xPrev x0).card : ℝ) := by
    simp_rw [hlik_eq, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hreach : HasReachableCause P Y Y V xPrev x0 := by
    rw [hasReachableCause_iff, hden]
    exact Nat.cast_pos.mpr hne.card_pos
  refine ⟨hreach, isProbDist_condCauseDist hP.1 Y Y V xPrev x0 hreach, ?_⟩
  rw [condCauseDist_eq_div_of_hasReachableCause hreach y, hden]
  simp only [hlik_eq]
  split_ifs <;> simp [div_eq_inv_mul]

/-- **Deterministic Partitioned Transition Matrix** $\bm{P}_{\bm{Y}, \mathcal{P}}^{\bm{y}^t}$
(`4_info_dev.tex:549-559`):
$$\bm{P}_{\bm{Y}, \mathcal{P}}^{\bm{y}^t}(\hat{\bm{y}}^t, \hat{\bm{y}}^{t+1}) =
\bm{P}_{\bm{Y}}((\hat{\bm{z}}^t, \bm{z}_{\bot \mid \bm{Y}}^t), \hat{\bm{v}}^{t+1}) \cdot
\bm{P}_{\bm{Y}}((\bm{z}^t, \hat{\bm{z}}_{\bot \mid \bm{Y}}^t), \hat{\bm{v}}_{\bot \mid
\bm{Y}}^{t+1}).$$ -/
def detPartitionedMatrix [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ)
    {Y Z V : Finset ι} (hZ : Z ⊆ Y) (hV : V ⊆ Y) (y0 : FullSpace Ω) :
    Matrix (SubsystemSpace Ω Y) (SubsystemSpace Ω Y) ℝ :=
  fun yIn yOut ↦
    let in1 := (subsystemSplitEquiv hZ).symm
      ((subsystemSplitEquiv hZ yIn).1, restrictSubsystem (Y \ Z) y0)
    let in2 := (subsystemSplitEquiv hZ).symm
      (restrictSubsystem Z y0, (subsystemSplitEquiv hZ yIn).2)
    subsidiaryTransitionMatrix P Y V y0 in1 (subsystemSplitEquiv hV yOut).1 *
      subsidiaryTransitionMatrix P Y (Y \ V) y0 in2 (subsystemSplitEquiv hV yOut).2

/-- Entrywise evaluation lemma for `detPartitionedMatrix`. -/
@[grind =]
lemma detPartitionedMatrix_apply [Fintype ι] [DecidableEq ι] [∀ i, Fintype (Ω i)]
    [∀ i, DecidableEq (Ω i)] (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ)
    {Y Z V : Finset ι} (hZ : Z ⊆ Y) (hV : V ⊆ Y) (y0 : FullSpace Ω)
    (yIn yOut : SubsystemSpace Ω Y) :
    detPartitionedMatrix P hZ hV y0 yIn yOut =
      subsidiaryTransitionMatrix P Y V y0
          ((subsystemSplitEquiv hZ).symm
            ((subsystemSplitEquiv hZ yIn).1, restrictSubsystem (Y \ Z) y0))
          (subsystemSplitEquiv hV yOut).1 *
        subsidiaryTransitionMatrix P Y (Y \ V) y0
          ((subsystemSplitEquiv hZ).symm
            (restrictSubsystem Z y0, (subsystemSplitEquiv hZ yIn).2))
          (subsystemSplitEquiv hV yOut).2 := by rfl

/-- `detPartitionedMatrix` is row-stochastic whenever `P` is row-stochastic. -/
theorem isStochasticMatrix_detPartitionedMatrix [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    {P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ} (hP : IsStochasticMatrix P)
    {Y Z V : Finset ι} (hZ : Z ⊆ Y) (hV : V ⊆ Y) (y0 : FullSpace Ω) :
    IsStochasticMatrix (detPartitionedMatrix P hZ hV y0) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun yIn yOut ↦ mul_nonneg
      ((isStochasticMatrix_subsidiaryTransitionMatrix hP Y V y0).nonneg _ _)
      ((isStochasticMatrix_subsidiaryTransitionMatrix hP Y (Y \ V) y0).nonneg _ _), fun yIn ↦ ?_⟩
  rw [← Equiv.sum_comp (subsystemSplitEquiv hV).symm, Fintype.sum_prod_type]
  have hterm : ∀ (v₁ : SubsystemSpace Ω V) (v₂ : SubsystemSpace Ω (Y \ V)),
      detPartitionedMatrix P hZ hV y0 yIn ((subsystemSplitEquiv hV).symm (v₁, v₂)) =
        subsidiaryTransitionMatrix P Y V y0
            ((subsystemSplitEquiv hZ).symm
              ((subsystemSplitEquiv hZ yIn).1, restrictSubsystem (Y \ Z) y0)) v₁ *
          subsidiaryTransitionMatrix P Y (Y \ V) y0
            ((subsystemSplitEquiv hZ).symm
              (restrictSubsystem Z y0, (subsystemSplitEquiv hZ yIn).2)) v₂ := fun v₁ v₂ ↦ by
    dsimp [detPartitionedMatrix]
    rw [Equiv.apply_symm_apply]
  simp_rw [hterm, ← Finset.mul_sum,
    (isStochasticMatrix_subsidiaryTransitionMatrix hP Y (Y \ V) y0).row_sum, mul_one]
  exact (isStochasticMatrix_subsidiaryTransitionMatrix hP Y V y0).row_sum _

private def sdiffSdiffEquiv [DecidableEq ι] {Y Z : Finset ι} (hZ : Z ⊆ Y) :
    SubsystemSpace Ω (Y \ (Y \ Z)) ≃ SubsystemSpace Ω Z where
  toFun w i := w ⟨i.1, Finset.mem_sdiff.mpr ⟨hZ i.2, fun h ↦ (Finset.mem_sdiff.mp h).2 i.2⟩⟩
  invFun z i := z ⟨i.1, by
    have hi := Finset.mem_sdiff.mp i.2
    by_contra hnot
    exact hi.2 (Finset.mem_sdiff.mpr ⟨hi.1, hnot⟩)⟩
  left_inv _ := by ext ⟨i, hi⟩; rfl
  right_inv _ := by ext ⟨i, hi⟩; rfl

private lemma subsystemSplitEquiv_symm_of_mem [DecidableEq ι] {Y Z : Finset ι} (hZ : Z ⊆ Y)
    (z₁ : SubsystemSpace Ω Z) (z₂ : SubsystemSpace Ω (Y \ Z)) {i : ι} (hiY : i ∈ Y)
    (hiZ : i ∈ Z) : (subsystemSplitEquiv hZ).symm (z₁, z₂) ⟨i, hiY⟩ = z₁ ⟨i, hiZ⟩ := by
  change (if h : i ∈ Z then z₁ ⟨i, h⟩ else z₂ ⟨i, Finset.mem_sdiff.mpr ⟨hiY, h⟩⟩) = z₁ ⟨i, hiZ⟩
  split_ifs; rfl

private lemma subsystemSplitEquiv_symm_of_not_mem [DecidableEq ι] {Y Z : Finset ι} (hZ : Z ⊆ Y)
    (z₁ : SubsystemSpace Ω Z) (z₂ : SubsystemSpace Ω (Y \ Z)) {i : ι} (hiY : i ∈ Y)
    (hiZ : i ∉ Z) : (subsystemSplitEquiv hZ).symm (z₁, z₂) ⟨i, hiY⟩ =
      z₂ ⟨i, Finset.mem_sdiff.mpr ⟨hiY, hiZ⟩⟩ := by
  change (if h : i ∈ Z then z₁ ⟨i, h⟩ else z₂ ⟨i, Finset.mem_sdiff.mpr ⟨hiY, h⟩⟩) =
    z₂ ⟨i, Finset.mem_sdiff.mpr ⟨hiY, hiZ⟩⟩
  split_ifs; rfl

private lemma spliceSubsystem_split_left [DecidableEq ι] {Y Z : Finset ι} (hZ : Z ⊆ Y)
    (y0 : FullSpace Ω) (z₁ : SubsystemSpace Ω Z) :
    spliceSubsystem Y ((subsystemSplitEquiv hZ).symm (z₁, restrictSubsystem (Y \ Z) y0)) y0 =
      spliceSubsystem (Y \ (Y \ Z)) ((sdiffSdiffEquiv hZ).symm z₁) y0 := by
  ext i; by_cases hiY : i ∈ Y
  · by_cases hiZ : i ∈ Z
    · have hi' : i ∈ Y \ (Y \ Z) :=
        Finset.mem_sdiff.mpr ⟨hiY, fun h ↦ (Finset.mem_sdiff.mp h).2 hiZ⟩
      rw [spliceSubsystem_apply_of_mem Y _ y0 hiY,
        spliceSubsystem_apply_of_mem (Y \ (Y \ Z)) _ y0 hi',
        subsystemSplitEquiv_symm_of_mem hZ _ _ hiY hiZ]; rfl
    · have hi' : i ∉ Y \ (Y \ Z) := fun h ↦
        (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mpr ⟨hiY, hiZ⟩)
      rw [spliceSubsystem_apply_of_mem Y _ y0 hiY,
        spliceSubsystem_apply_of_not_mem (Y \ (Y \ Z)) _ y0 hi',
        subsystemSplitEquiv_symm_of_not_mem hZ _ _ hiY hiZ, restrictSubsystem_apply]
  · have hi' : i ∉ Y \ (Y \ Z) := fun h ↦ hiY (Finset.mem_sdiff.mp h).1
    rw [spliceSubsystem_apply_of_not_mem Y _ y0 hiY,
      spliceSubsystem_apply_of_not_mem (Y \ (Y \ Z)) _ y0 hi']

private lemma spliceSubsystem_split_right [DecidableEq ι] {Y Z : Finset ι} (hZ : Z ⊆ Y)
    (y0 : FullSpace Ω) (z₂ : SubsystemSpace Ω (Y \ Z)) :
    spliceSubsystem Y ((subsystemSplitEquiv hZ).symm (restrictSubsystem Z y0, z₂)) y0 =
      spliceSubsystem (Y \ Z) z₂ y0 := by
  ext i; by_cases hiY : i ∈ Y
  · by_cases hiZ : i ∈ Z
    · have hi' : i ∉ Y \ Z := fun h ↦ (Finset.mem_sdiff.mp h).2 hiZ
      rw [spliceSubsystem_apply_of_mem Y _ y0 hiY,
        spliceSubsystem_apply_of_not_mem (Y \ Z) _ y0 hi',
        subsystemSplitEquiv_symm_of_mem hZ _ _ hiY hiZ, restrictSubsystem_apply]
    · have hi' : i ∈ Y \ Z := Finset.mem_sdiff.mpr ⟨hiY, hiZ⟩
      rw [spliceSubsystem_apply_of_mem Y _ y0 hiY,
        spliceSubsystem_apply_of_mem (Y \ Z) _ y0 hi',
        subsystemSplitEquiv_symm_of_not_mem hZ _ _ hiY hiZ]
  · have hi' : i ∉ Y \ Z := fun h ↦ hiY (Finset.mem_sdiff.mp h).1
    rw [spliceSubsystem_apply_of_not_mem Y _ y0 hiY,
      spliceSubsystem_apply_of_not_mem (Y \ Z) _ y0 hi']

private lemma subsystemSplitEquiv_fst_eq [DecidableEq ι] {Y V : Finset ι} (hV : V ⊆ Y)
    (yOut : SubsystemSpace Ω Y) (y0 : FullSpace Ω) :
    (subsystemSplitEquiv hV yOut).1 =
      restrictSubsystem V (spliceSubsystem Y yOut y0) := by
  ext ⟨i, hi⟩; rw [restrictSubsystem_apply, spliceSubsystem_apply_of_mem Y _ y0 (hV hi)]; rfl

private lemma subsystemSplitEquiv_snd_eq [DecidableEq ι] {Y V : Finset ι} (hV : V ⊆ Y)
    (yOut : SubsystemSpace Ω Y) (y0 : FullSpace Ω) :
    (subsystemSplitEquiv hV yOut).2 =
      restrictSubsystem (Y \ V) (spliceSubsystem Y yOut y0) := by
  ext ⟨i, hi⟩
  rw [restrictSubsystem_apply, spliceSubsystem_apply_of_mem Y _ y0 (Finset.mem_sdiff.mp hi).1]
  rfl

private lemma detPartitionedMatrix_left_factor [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) {Y Z V : Finset ι} (hZ : Z ⊆ Y) (hV : V ⊆ Y)
    (y0 : FullSpace Ω) (yOut : SubsystemSpace Ω Y) :
    (Fintype.card (SubsystemSpace Ω Z) : ℝ)⁻¹ *
        ∑ z₁ : SubsystemSpace Ω Z, subsidiaryTransitionMatrix P Y V y0
          ((subsystemSplitEquiv hZ).symm (z₁, restrictSubsystem (Y \ Z) y0))
          (subsystemSplitEquiv hV yOut).1 =
      condEffectDist P Y (Y \ Z) V y0
        (restrictSubsystem V (spliceSubsystem Y yOut y0)) := by
  rw [condEffectDist_def, Fintype.card_congr (sdiffSdiffEquiv hZ),
    ← Equiv.sum_comp (sdiffSdiffEquiv hZ).symm]
  refine congrArg ((Fintype.card (SubsystemSpace Ω Z) : ℝ)⁻¹ * ·)
    (Finset.sum_congr rfl fun z₁ _ ↦ ?_)
  change subMatrixMarginal P V
      (spliceSubsystem Y ((subsystemSplitEquiv hZ).symm (z₁, restrictSubsystem (Y \ Z) y0)) y0)
      (subsystemSplitEquiv hV yOut).1 =
    subMatrixMarginal P V (spliceSubsystem (Y \ (Y \ Z)) ((sdiffSdiffEquiv hZ).symm z₁) y0)
      (restrictSubsystem V (spliceSubsystem Y yOut y0))
  rw [spliceSubsystem_split_left hZ y0 z₁, subsystemSplitEquiv_fst_eq hV yOut y0]

private lemma detPartitionedMatrix_right_factor [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) {Y Z V : Finset ι} (hZ : Z ⊆ Y) (hV : V ⊆ Y)
    (y0 : FullSpace Ω) (yOut : SubsystemSpace Ω Y) :
    (Fintype.card (SubsystemSpace Ω (Y \ Z)) : ℝ)⁻¹ *
        ∑ z₂ : SubsystemSpace Ω (Y \ Z), subsidiaryTransitionMatrix P Y (Y \ V) y0
          ((subsystemSplitEquiv hZ).symm (restrictSubsystem Z y0, z₂))
          (subsystemSplitEquiv hV yOut).2 =
      condEffectDist P Y Z (Y \ V) y0
        (restrictSubsystem (Y \ V) (spliceSubsystem Y yOut y0)) := by
  rw [condEffectDist_def]
  refine congrArg ((Fintype.card (SubsystemSpace Ω (Y \ Z)) : ℝ)⁻¹ * ·)
    (Finset.sum_congr rfl fun z₂ _ ↦ ?_)
  change subMatrixMarginal P (Y \ V)
      (spliceSubsystem Y ((subsystemSplitEquiv hZ).symm (restrictSubsystem Z y0, z₂)) y0)
      (subsystemSplitEquiv hV yOut).2 =
    subMatrixMarginal P (Y \ V) (spliceSubsystem (Y \ Z) z₂ y0)
      (restrictSubsystem (Y \ V) (spliceSubsystem Y yOut y0))
  rw [spliceSubsystem_split_right hZ y0 z₂, subsystemSplitEquiv_snd_eq hV yOut y0]

/-- **MaxCal factorization of `detPartitionedMatrix`** (`4_info_dev.tex:432-437, 546-561`):
equipping `detPartitionedMatrix P hZ hV y0` with the uniform MaxCal input distribution
`unconstrainedCauseRepertoire Ω Y` yields an output marginal equal to the exact product of the two
disrupted-factor conditional effect distributions. -/
theorem outputMarginal_uniform_detPartitionedMatrix [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
    (P : Matrix (FullSpace Ω) (FullSpace Ω) ℝ) {Y Z V : Finset ι} (hZ : Z ⊆ Y) (hV : V ⊆ Y)
    (y0 : FullSpace Ω) (yOut : SubsystemSpace Ω Y) :
    outputMarginal (unconstrainedCauseRepertoire Ω Y) (detPartitionedMatrix P hZ hV y0) yOut =
      condEffectDist P Y (Y \ Z) V y0 (restrictSubsystem V (spliceSubsystem Y yOut y0)) *
        condEffectDist P Y Z (Y \ V) y0
          (restrictSubsystem (Y \ V) (spliceSubsystem Y yOut y0)) := by
  rw [outputMarginal_apply, ← Equiv.sum_comp (subsystemSplitEquiv hZ).symm, Fintype.sum_prod_type]
  have hcard : Fintype.card (SubsystemSpace Ω Y) =
      Fintype.card (SubsystemSpace Ω Z) * Fintype.card (SubsystemSpace Ω (Y \ Z)) :=
    card_subsystemSpace_eq_mul_sdiff hZ
  have hterm : ∀ (z₁ : SubsystemSpace Ω Z) (z₂ : SubsystemSpace Ω (Y \ Z)),
      unconstrainedCauseRepertoire Ω Y ((subsystemSplitEquiv hZ).symm (z₁, z₂)) *
          detPartitionedMatrix P hZ hV y0 ((subsystemSplitEquiv hZ).symm (z₁, z₂)) yOut =
        ((Fintype.card (SubsystemSpace Ω Z) : ℝ)⁻¹ *
            subsidiaryTransitionMatrix P Y V y0
              ((subsystemSplitEquiv hZ).symm (z₁, restrictSubsystem (Y \ Z) y0))
              (subsystemSplitEquiv hV yOut).1) *
          ((Fintype.card (SubsystemSpace Ω (Y \ Z)) : ℝ)⁻¹ *
            subsidiaryTransitionMatrix P Y (Y \ V) y0
              ((subsystemSplitEquiv hZ).symm (restrictSubsystem Z y0, z₂))
              (subsystemSplitEquiv hV yOut).2) := fun z₁ z₂ ↦ by
    dsimp only [detPartitionedMatrix]
    rw [unconstrainedCauseRepertoire_apply, Equiv.apply_symm_apply, hcard, Nat.cast_mul, mul_inv]
    ring
  have hsum_split :
      (∑ z₁ : SubsystemSpace Ω Z, ∑ z₂ : SubsystemSpace Ω (Y \ Z),
          unconstrainedCauseRepertoire Ω Y ((subsystemSplitEquiv hZ).symm (z₁, z₂)) *
            detPartitionedMatrix P hZ hV y0 ((subsystemSplitEquiv hZ).symm (z₁, z₂)) yOut) =
        ((Fintype.card (SubsystemSpace Ω Z) : ℝ)⁻¹ *
            ∑ z₁ : SubsystemSpace Ω Z, subsidiaryTransitionMatrix P Y V y0
              ((subsystemSplitEquiv hZ).symm (z₁, restrictSubsystem (Y \ Z) y0))
              (subsystemSplitEquiv hV yOut).1) *
          ((Fintype.card (SubsystemSpace Ω (Y \ Z)) : ℝ)⁻¹ *
            ∑ z₂ : SubsystemSpace Ω (Y \ Z), subsidiaryTransitionMatrix P Y (Y \ V) y0
              ((subsystemSplitEquiv hZ).symm (restrictSubsystem Z y0, z₂))
              (subsystemSplitEquiv hV yOut).2) := by
    rw [Finset.sum_congr rfl fun z₁ _ ↦ Finset.sum_congr rfl fun z₂ _ ↦ hterm z₁ z₂]
    have hmul : ∀ (A : SubsystemSpace Ω Z → ℝ) (B : SubsystemSpace Ω (Y \ Z) → ℝ),
        (∑ z₁ : SubsystemSpace Ω Z, ∑ z₂ : SubsystemSpace Ω (Y \ Z), A z₁ * B z₂) =
          (∑ z₁ : SubsystemSpace Ω Z, A z₁) * ∑ z₂ : SubsystemSpace Ω (Y \ Z), B z₂ := by
      intro A B; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hmul, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsum_split, detPartitionedMatrix_left_factor P hZ hV y0 yOut,
    detPartitionedMatrix_right_factor P hZ hV y0 yOut]

end DeterministicMaxCalIIT

end Papers.arxiv_2605_12536

end
