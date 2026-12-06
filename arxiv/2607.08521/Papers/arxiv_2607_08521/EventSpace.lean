module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuilong Yang, Zengfu Wang, and Hua Lan,
   "On the Convergence of Belief Propagation for Multipath Data Association in Target Tracking",
   arXiv:2607.08521 (v2), https://arxiv.org/abs/2607.08521. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic

/-!
# MPDA Association Event Space and Factor Graph Factorization (`arXiv:2607.08521v2`)

Formalization of the multipath data association (MPDA) event space, feasibility constraints,
exponential-family variational probability mass function (PMF), factor graph decomposition, and
variable/constraint node cardinalities from Section II.A--B of Kuilong Yang, Zengfu Wang, and
Hua Lan, *"On the Convergence of Belief Propagation for Multipath Data Association in Target
Tracking"* (`arXiv:2607.08521v2`, `MPDA_Kuilong2025.tex`).

## Main declarations

- **Association index set and binary event matrices**:
  `Papers.arxiv_2607_08521.MPDAIndex`, `Papers.arxiv_2607_08521.card_mpdaIndex`,
  `Papers.arxiv_2607_08521.MPDAAssocMatrix`,
  `Papers.arxiv_2607_08521.mpdaAssocMatrixEquiv`,
  `Papers.arxiv_2607_08521.instFintypeMPDAAssocMatrix`,
  `Papers.arxiv_2607_08521.instDecidableEqMPDAAssocMatrix`,
  `Papers.arxiv_2607_08521.card_mpdaAssocMatrix`,
  `Papers.arxiv_2607_08521.MPDAAssocMatrix.zero`.
- **Feasibility constraints and witnesses**:
  `Papers.arxiv_2607_08521.IsFeasibleMPDAEvent`,
  `Papers.arxiv_2607_08521.isFeasibleMPDAEvent_def`,
  `Papers.arxiv_2607_08521.isFeasibleMPDAEvent_iff`,
  `Papers.arxiv_2607_08521.instDecidablePredIsFeasibleMPDAEvent`,
  `Papers.arxiv_2607_08521.not_isFeasibleMPDAEvent_zero_of_target_path`,
  `Papers.arxiv_2607_08521.not_isFeasibleMPDAEvent_zero_of_meas`,
  `Papers.arxiv_2607_08521.FeasibleMPDAEvent`,
  `Papers.arxiv_2607_08521.FeasibleMPDAEvent.allMissed`,
  `Papers.arxiv_2607_08521.instNonemptyFeasibleMPDAEvent`,
  `Papers.arxiv_2607_08521.FeasibleMPDAEvent.singleAssoc`,
  `Papers.arxiv_2607_08521.FeasibleMPDAEvent.singleAssoc_ne_allMissed`.
- **Variational parameters, partition function, and event PMF**:
  `Papers.arxiv_2607_08521.MPDAVariationalParams`,
  `Papers.arxiv_2607_08521.mpdaInnerProd`,
  `Papers.arxiv_2607_08521.mpdaInnerProd_def`,
  `Papers.arxiv_2607_08521.mpdaPartitionFn`,
  `Papers.arxiv_2607_08521.mpdaPartitionFn_def`,
  `Papers.arxiv_2607_08521.mpdaPartitionFn_pos`,
  `Papers.arxiv_2607_08521.mpdaPMF`,
  `Papers.arxiv_2607_08521.mpdaPMF_def`,
  `Papers.arxiv_2607_08521.mpdaPMF_of_feasible`,
  `Papers.arxiv_2607_08521.mpdaPMF_of_not_feasible`,
  `Papers.arxiv_2607_08521.mpdaPMF_nonneg`,
  `Papers.arxiv_2607_08521.sum_mpdaPMF_feasible_eq_one`,
  `Papers.arxiv_2607_08521.sum_mpdaPMF_eq_one`,
  `Papers.arxiv_2607_08521.isProbDist_mpdaPMF`.
- **Factor graph decomposition and node counts**:
  `Papers.arxiv_2607_08521.mpdaTargetPathFactor`,
  `Papers.arxiv_2607_08521.mpdaTargetPathFactor_def`,
  `Papers.arxiv_2607_08521.mpdaMeasFactor`,
  `Papers.arxiv_2607_08521.mpdaMeasFactor_def`,
  `Papers.arxiv_2607_08521.mpdaTargetEvidenceFactor`,
  `Papers.arxiv_2607_08521.mpdaTargetEvidenceFactor_def`,
  `Papers.arxiv_2607_08521.mpdaClutterEvidenceFactor`,
  `Papers.arxiv_2607_08521.mpdaClutterEvidenceFactor_def`,
  `Papers.arxiv_2607_08521.prod_mpdaConstraintFactors_eq_indicator`,
  `Papers.arxiv_2607_08521.prod_mpdaEvidenceFactors_eq_exp_innerProd`,
  `Papers.arxiv_2607_08521.mpdaPMF_eq_factorization`,
  `Papers.arxiv_2607_08521.mpdaFactorGraph_variable_card`,
  `Papers.arxiv_2607_08521.mpdaFactorGraph_factor_card`.

## Source correspondence

`MPDA_Kuilong2025.tex` (Section II.A--B, lines 167--359, and Fig. 1 `Fig/MPDA3.pdf`):
- **Section II.A (lines 167--268)**:
  - Three-way target--measurement--path index set $[\mathfrak{X}_k] \times [\mathfrak{Y}_k] \times
    [\mathfrak{M}_k]$: `Papers.arxiv_2607_08521.MPDAIndex`.
  - MPDA event $A_k = (a_k^{i,j,\tau}) \cup (a_k^{0,j})$ with $a_k^{i,j,\tau}, a_k^{0,j} \in
    \{0, 1\}$ (`none` encoding missed detection $j = 0$, `some j` encoding measurement
    $j \in [\mathfrak{Y}_k]$): `Papers.arxiv_2607_08521.MPDAAssocMatrix`.
  - Row-sum and column-sum feasibility constraints Eqs. (1)--(2)
    and feasible event set $\mathcal{A}_k$: `Papers.arxiv_2607_08521.IsFeasibleMPDAEvent`,
    `Papers.arxiv_2607_08521.FeasibleMPDAEvent`.
  - Variational parameter vector $\chi_k$, inner product $\chi_k^{\mathsf{T}} A_k$, partition
    function $\mathcal{Z}_k(\chi_k) > 0$, and event PMF $q(A_k; \chi_k)$ in
    Eq. (3): `Papers.arxiv_2607_08521.MPDAVariationalParams`,
    `Papers.arxiv_2607_08521.mpdaInnerProd`, `Papers.arxiv_2607_08521.mpdaPartitionFn`,
    `Papers.arxiv_2607_08521.mpdaPartitionFn_pos`, `Papers.arxiv_2607_08521.mpdaPMF`,
    `Papers.arxiv_2607_08521.sum_mpdaPMF_eq_one`, `Papers.arxiv_2607_08521.isProbDist_mpdaPMF`.
- **Section II.B (lines 269--359, Fig. 1)**:
  - Constraint factors $f_{\mathcal{T}_k}(i, \tau)$ (Eq. (5)) and $f_{\mathcal{M}_k}(j)$
    (Eq. (6)): `Papers.arxiv_2607_08521.mpdaTargetPathFactor`,
    `Papers.arxiv_2607_08521.mpdaMeasFactor`.
  - Local evidence factors $f_{\mathcal{E}_k}^{i,j,\tau}$ (Eq. (7)) and
    $f_{\mathcal{E}_k}^{0,j}$ (Eq. (8)):
    `Papers.arxiv_2607_08521.mpdaTargetEvidenceFactor`,
    `Papers.arxiv_2607_08521.mpdaClutterEvidenceFactor`.
  - Factorization Eq. (4) of $q(A_k; \chi_k)$:
    `Papers.arxiv_2607_08521.prod_mpdaConstraintFactors_eq_indicator`,
    `Papers.arxiv_2607_08521.prod_mpdaEvidenceFactors_eq_exp_innerProd`,
    `Papers.arxiv_2607_08521.mpdaPMF_eq_factorization`.
  - Factor graph variable node count $\mathfrak{X}_k \mathfrak{Y}_k \mathfrak{M}_k +
    \mathfrak{X}_k \mathfrak{M}_k + \mathfrak{Y}_k$ and constraint factor count
    $\mathfrak{X}_k \mathfrak{M}_k + \mathfrak{Y}_k$ (lines 334--340):
    `Papers.arxiv_2607_08521.mpdaFactorGraph_variable_card`,
    `Papers.arxiv_2607_08521.mpdaFactorGraph_factor_card`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2607_08521

section EventSpace

/-- Index set $[\mathfrak{X}_k] \times [\mathfrak{Y}_k] \times [\mathfrak{M}_k]$ of non-null
target--measurement--path triplets $(i, j, \tau)$. -/
@[nolint defsWithUnderscore]
abbrev MPDAIndex (X Y M : ℕ) : Type :=
  Fin X × Fin Y × Fin M

/-- Cardinality of the non-null target--measurement--path triplet index set `MPDAIndex X Y M`. -/
lemma card_mpdaIndex (X Y M : ℕ) :
    Fintype.card (MPDAIndex X Y M) = X * Y * M := by
  simp [mul_assoc]

/-- Binary multipath data association (MPDA) event matrix $A_k$ at scan $k$ for $\mathfrak{X}_k$
targets, $\mathfrak{Y}_k$ measurements, and $\mathfrak{M}_k$ propagation paths.

The entry `target i none τ` encodes $a_k^{i,0,\tau} \in \{0, 1\}$ (target $i$ is not detected via
path $\tau$), `target i (some j) τ` encodes $a_k^{i,j,\tau} \in \{0, 1\}$ for
$j \in [\mathfrak{Y}_k]$ (measurement $j$ originates from target $i$ via path $\tau$), and
`clutter j` encodes $a_k^{0,j} \in \{0, 1\}$ (measurement $j$ is clutter). -/
@[ext]
structure MPDAAssocMatrix (X Y M : ℕ) : Type where
  /-- Target--measurement--path binary indicators $a_k^{i,j,\tau} \in \{0, 1\}$, where `none`
  represents missed detection $j = 0$ and `some j` represents measurement $j$. -/
  target : Fin X → Option (Fin Y) → Fin M → Fin 2
  /-- Clutter binary indicators $a_k^{0,j} \in \{0, 1\}$ for each measurement $j$. -/
  clutter : Fin Y → Fin 2

attribute [nolint defsWithUnderscore] MPDAAssocMatrix.target MPDAAssocMatrix.clutter

/-- Explicit equivalence between `MPDAAssocMatrix X Y M` and the product of flat binary tables
`(Fin X × Option (Fin Y) × Fin M → Fin 2) × (Fin Y → Fin 2)`. -/
@[expose, nolint defsWithUnderscore]
def mpdaAssocMatrixEquiv (X Y M : ℕ) :
    MPDAAssocMatrix X Y M ≃ (Fin X × Option (Fin Y) × Fin M → Fin 2) × (Fin Y → Fin 2) where
  toFun A := (fun ⟨i, j, τ⟩ ↦ A.target i j τ, A.clutter)
  invFun p := ⟨fun i j τ ↦ p.1 (i, j, τ), p.2⟩
  left_inv A := by ext <;> rfl
  right_inv p := by ext <;> rfl

/-- Forward evaluation of `mpdaAssocMatrixEquiv`. -/
@[simp]
lemma mpdaAssocMatrixEquiv_apply {X Y M : ℕ} (A : MPDAAssocMatrix X Y M) :
    mpdaAssocMatrixEquiv X Y M A = (fun ⟨i, j, τ⟩ ↦ A.target i j τ, A.clutter) :=
  rfl

/-- Inverse evaluation of `mpdaAssocMatrixEquiv`. -/
@[simp]
lemma mpdaAssocMatrixEquiv_symm_apply {X Y M : ℕ}
    (p : (Fin X × Option (Fin Y) × Fin M → Fin 2) × (Fin Y → Fin 2)) :
    (mpdaAssocMatrixEquiv X Y M).symm p = ⟨fun i j τ ↦ p.1 (i, j, τ), p.2⟩ :=
  rfl

/-- `Fintype` instance on `MPDAAssocMatrix X Y M` via `mpdaAssocMatrixEquiv`. -/
@[nolint defsWithUnderscore]
instance instFintypeMPDAAssocMatrix (X Y M : ℕ) : Fintype (MPDAAssocMatrix X Y M) :=
  Fintype.ofEquiv _ (mpdaAssocMatrixEquiv X Y M).symm

/-- `DecidableEq` instance on `MPDAAssocMatrix X Y M` via `mpdaAssocMatrixEquiv`. -/
@[nolint defsWithUnderscore]
instance instDecidableEqMPDAAssocMatrix (X Y M : ℕ) : DecidableEq (MPDAAssocMatrix X Y M) :=
  Equiv.decidableEq (mpdaAssocMatrixEquiv X Y M)

/-- Total number of unrestricted binary association matrices in `MPDAAssocMatrix X Y M`. -/
lemma card_mpdaAssocMatrix (X Y M : ℕ) :
    Fintype.card (MPDAAssocMatrix X Y M) = 2 ^ (X * Y * M + X * M + Y) := by
  rw [Fintype.card_congr (mpdaAssocMatrixEquiv X Y M)]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_option]
  rw [← pow_add]
  congr 1
  ring

/-- The identically zero MPDA association matrix $A_k = 0$. -/
@[expose, nolint defsWithUnderscore]
def MPDAAssocMatrix.zero (X Y M : ℕ) : MPDAAssocMatrix X Y M where
  target := fun _ _ _ ↦ 0
  clutter := fun _ ↦ 0

/-- Target entries of `MPDAAssocMatrix.zero` vanish. -/
@[simp]
lemma MPDAAssocMatrix.zero_target (X Y M : ℕ) (i : Fin X) (j : Option (Fin Y)) (τ : Fin M) :
    (MPDAAssocMatrix.zero X Y M).target i j τ = 0 :=
  rfl

/-- Clutter entries of `MPDAAssocMatrix.zero` vanish. -/
@[simp]
lemma MPDAAssocMatrix.zero_clutter (X Y M : ℕ) (j : Fin Y) :
    (MPDAAssocMatrix.zero X Y M).clutter j = 0 :=
  rfl

/-- Feasibility predicate for an MPDA event matrix $A_k$:
1. Every target--path pair $(i, \tau)$ is associated with either a missed detection (`none`) or a
   unique measurement (`some j`), i.e., $\sum_{j=0}^{\mathfrak{Y}_k} a_k^{i,j,\tau} = 1$.
2. Every measurement $j$ is either generated by a unique target--path pair $(i, \tau)$ or is
   clutter, i.e., $\sum_{i=1}^{\mathfrak{X}_k} \sum_{\tau=1}^{\mathfrak{M}_k} a_k^{i,j,\tau} +
   a_k^{0,j} = 1$. -/
@[expose, nolint defsWithUnderscore]
def IsFeasibleMPDAEvent {X Y M : ℕ} (A : MPDAAssocMatrix X Y M) : Prop :=
  (∀ i τ, (∑ j : Option (Fin Y), (A.target i j τ : ℕ)) = 1) ∧
    (∀ j : Fin Y,
      (∑ i : Fin X, ∑ τ : Fin M, (A.target i (some j) τ : ℕ)) + (A.clutter j : ℕ) = 1)

/-- Unfolding formula for `IsFeasibleMPDAEvent`. -/
lemma isFeasibleMPDAEvent_def {X Y M : ℕ} (A : MPDAAssocMatrix X Y M) :
    IsFeasibleMPDAEvent A =
      ((∀ i τ, (∑ j : Option (Fin Y), (A.target i j τ : ℕ)) = 1) ∧
        (∀ j : Fin Y,
          (∑ i : Fin X, ∑ τ : Fin M, (A.target i (some j) τ : ℕ)) + (A.clutter j : ℕ) = 1)) :=
  rfl

/-- Equivalence characterization of `IsFeasibleMPDAEvent`. -/
@[simp, grind =]
lemma isFeasibleMPDAEvent_iff {X Y M : ℕ} {A : MPDAAssocMatrix X Y M} :
    IsFeasibleMPDAEvent A ↔
      (∀ i τ, (∑ j : Option (Fin Y), (A.target i j τ : ℕ)) = 1) ∧
        (∀ j : Fin Y,
          (∑ i : Fin X, ∑ τ : Fin M, (A.target i (some j) τ : ℕ)) + (A.clutter j : ℕ) = 1) :=
  Iff.rfl

/-- `DecidablePred` instance for `IsFeasibleMPDAEvent`. -/
@[nolint defsWithUnderscore]
instance instDecidablePredIsFeasibleMPDAEvent (X Y M : ℕ) :
    DecidablePred (@IsFeasibleMPDAEvent X Y M) := fun A ↦
  decidable_of_iff
    ((∀ i τ, (∑ j : Option (Fin Y), (A.target i j τ : ℕ)) = 1) ∧
      (∀ j : Fin Y,
        (∑ i : Fin X, ∑ τ : Fin M, (A.target i (some j) τ : ℕ)) + (A.clutter j : ℕ) = 1))
    isFeasibleMPDAEvent_iff.symm

/-- Whenever $\mathfrak{X}_k > 0$ and $\mathfrak{M}_k > 0$, `MPDAAssocMatrix.zero` violates the
target--path row-sum constraint and is infeasible. -/
theorem not_isFeasibleMPDAEvent_zero_of_target_path {X Y M : ℕ} (hX : 0 < X) (hM : 0 < M) :
    ¬ IsFeasibleMPDAEvent (MPDAAssocMatrix.zero X Y M) := by
  rw [isFeasibleMPDAEvent_iff]
  rintro ⟨hT, _⟩
  have h0 := hT ⟨0, hX⟩ ⟨0, hM⟩
  simp at h0

/-- Whenever $\mathfrak{Y}_k > 0$, `MPDAAssocMatrix.zero` violates the measurement column-sum
constraint and is infeasible. -/
theorem not_isFeasibleMPDAEvent_zero_of_meas {X Y M : ℕ} (hY : 0 < Y) :
    ¬ IsFeasibleMPDAEvent (MPDAAssocMatrix.zero X Y M) := by
  rw [isFeasibleMPDAEvent_iff]
  rintro ⟨_, hM⟩
  have h0 := hM ⟨0, hY⟩
  simp at h0

/-- The set $\mathcal{A}_k$ of all feasible MPDA event matrices at scan $k$. -/
@[nolint defsWithUnderscore]
abbrev FeasibleMPDAEvent (X Y M : ℕ) : Type :=
  { A : MPDAAssocMatrix X Y M // IsFeasibleMPDAEvent A }

/-- Canonical feasible MPDA event in which every target--path pair $(i, \tau)$ is a missed
detection ($a_k^{i,0,\tau} = 1$) and every measurement $j$ is clutter ($a_k^{0,j} = 1$). -/
@[expose, nolint defsWithUnderscore]
def FeasibleMPDAEvent.allMissed (X Y M : ℕ) : FeasibleMPDAEvent X Y M where
  val :=
    { target := fun _ j _ ↦ match j with
        | none => 1
        | some _ => 0
      clutter := fun _ ↦ 1 }
  property := by
    rw [isFeasibleMPDAEvent_iff]
    refine ⟨fun i τ ↦ ?_, fun j ↦ ?_⟩
    · rw [Fintype.sum_option]
      simp
    · simp

/-- Missed-detection entries of `FeasibleMPDAEvent.allMissed` equal $1$. -/
@[simp]
lemma FeasibleMPDAEvent.allMissed_target_none (X Y M : ℕ) (i : Fin X) (τ : Fin M) :
    (FeasibleMPDAEvent.allMissed X Y M).1.target i none τ = 1 :=
  rfl

/-- Measurement-association entries of `FeasibleMPDAEvent.allMissed` equal $0$. -/
@[simp]
lemma FeasibleMPDAEvent.allMissed_target_some (X Y M : ℕ) (i : Fin X) (j : Fin Y) (τ : Fin M) :
    (FeasibleMPDAEvent.allMissed X Y M).1.target i (some j) τ = 0 :=
  rfl

/-- Clutter entries of `FeasibleMPDAEvent.allMissed` equal $1$. -/
@[simp]
lemma FeasibleMPDAEvent.allMissed_clutter (X Y M : ℕ) (j : Fin Y) :
    (FeasibleMPDAEvent.allMissed X Y M).1.clutter j = 1 :=
  rfl

/-- The set of feasible MPDA events is nonempty for all dimensions $\mathfrak{X}_k$,
$\mathfrak{Y}_k$, and $\mathfrak{M}_k$. -/
instance instNonemptyFeasibleMPDAEvent (X Y M : ℕ) : Nonempty (FeasibleMPDAEvent X Y M) :=
  ⟨FeasibleMPDAEvent.allMissed X Y M⟩

/-- Nontrivial feasible MPDA event when $0 < X$, $0 < Y$, and $0 < M$, assigning measurement $0$
to target $0$ on path $0$, missed detections to all other target--path pairs, and clutter to all
other measurements. -/
@[expose, nolint defsWithUnderscore]
def FeasibleMPDAEvent.singleAssoc {X Y M : ℕ} (hX : 0 < X) (hY : 0 < Y) (hM : 0 < M) :
    FeasibleMPDAEvent X Y M where
  val :=
    { target := fun i j τ ↦
        if i = ⟨0, hX⟩ then
          (if τ = ⟨0, hM⟩ then (if j = some ⟨0, hY⟩ then 1 else 0)
           else (if j = none then 1 else 0))
        else
          (if j = none then 1 else 0)
      clutter := fun j ↦ if j = ⟨0, hY⟩ then 0 else 1 }
  property := by
    rw [isFeasibleMPDAEvent_iff]
    refine ⟨fun i τ ↦ ?_, fun j ↦ ?_⟩
    · by_cases hi : i = ⟨0, hX⟩ <;> by_cases hτ : τ = ⟨0, hM⟩ <;>
        simp [hi, hτ, apply_ite Fin.val]
    · by_cases hj : j = ⟨0, hY⟩
      · subst hj
        simp [apply_ite Fin.val]
      · simp [hj]

/-- On `FeasibleMPDAEvent.singleAssoc`, target $0$ is associated with measurement $0$ on path
$0$. -/
@[simp]
lemma FeasibleMPDAEvent.singleAssoc_target_zero_some_zero {X Y M : ℕ}
    (hX : 0 < X) (hY : 0 < Y) (hM : 0 < M) :
    (FeasibleMPDAEvent.singleAssoc hX hY hM).1.target ⟨0, hX⟩ (some ⟨0, hY⟩) ⟨0, hM⟩ = 1 := by
  simp [FeasibleMPDAEvent.singleAssoc]

/-- On `FeasibleMPDAEvent.singleAssoc`, target $0$ is not missed on path $0$. -/
@[simp]
lemma FeasibleMPDAEvent.singleAssoc_target_zero_none {X Y M : ℕ}
    (hX : 0 < X) (hY : 0 < Y) (hM : 0 < M) :
    (FeasibleMPDAEvent.singleAssoc hX hY hM).1.target ⟨0, hX⟩ none ⟨0, hM⟩ = 0 := by
  simp [FeasibleMPDAEvent.singleAssoc]

/-- On `FeasibleMPDAEvent.singleAssoc`, measurement $0$ is not clutter. -/
@[simp]
lemma FeasibleMPDAEvent.singleAssoc_clutter_zero {X Y M : ℕ}
    (hX : 0 < X) (hY : 0 < Y) (hM : 0 < M) :
    (FeasibleMPDAEvent.singleAssoc hX hY hM).1.clutter ⟨0, hY⟩ = 0 := by
  simp [FeasibleMPDAEvent.singleAssoc]

/-- When $0 < X$, $0 < Y$, and $0 < M$, `FeasibleMPDAEvent.singleAssoc` is distinct from
`FeasibleMPDAEvent.allMissed`. -/
theorem FeasibleMPDAEvent.singleAssoc_ne_allMissed {X Y M : ℕ}
    (hX : 0 < X) (hY : 0 < Y) (hM : 0 < M) :
    FeasibleMPDAEvent.singleAssoc hX hY hM ≠ FeasibleMPDAEvent.allMissed X Y M := by
  intro h
  have hval :=
    congrArg (fun A : FeasibleMPDAEvent X Y M ↦ A.1.target ⟨0, hX⟩ (some ⟨0, hY⟩) ⟨0, hM⟩) h
  simp at hval

end EventSpace

section VariationalPMF

/-- Variational log-potential parameter vector $\chi_k$ for MPDA inference at scan $k$, consisting
of target--measurement--path parameters $\chi_k^{i,j,\tau}$ (`none` for missed detection $j = 0$,
`some j` for measurement $j$) and clutter parameters $\chi_k^{0,j}$. -/
@[ext]
structure MPDAVariationalParams (X Y M : ℕ) : Type where
  /-- Target--measurement--path variational parameters $\chi_k^{i,j,\tau} \in \mathbb{R}$. -/
  target : Fin X → Option (Fin Y) → Fin M → ℝ
  /-- Clutter variational parameters $\chi_k^{0,j} \in \mathbb{R}$. -/
  clutter : Fin Y → ℝ

attribute [nolint defsWithUnderscore] MPDAVariationalParams.target MPDAVariationalParams.clutter

/-- Inner product $\chi_k^{\mathsf{T}} A_k$ between the variational parameter vector $\chi_k$ and
the stacked binary association variables of an MPDA event matrix $A_k$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mpdaInnerProd {X Y M : ℕ} (χ : MPDAVariationalParams X Y M)
    (A : MPDAAssocMatrix X Y M) : ℝ :=
  (∑ i : Fin X, ∑ j : Option (Fin Y), ∑ τ : Fin M,
    χ.target i j τ * ((A.target i j τ : ℕ) : ℝ)) +
    ∑ j : Fin Y, χ.clutter j * ((A.clutter j : ℕ) : ℝ)

/-- Unfolding formula for `mpdaInnerProd`. -/
lemma mpdaInnerProd_def {X Y M : ℕ} (χ : MPDAVariationalParams X Y M)
    (A : MPDAAssocMatrix X Y M) :
    mpdaInnerProd χ A =
      (∑ i : Fin X, ∑ j : Option (Fin Y), ∑ τ : Fin M,
        χ.target i j τ * ((A.target i j τ : ℕ) : ℝ)) +
        ∑ j : Fin Y, χ.clutter j * ((A.clutter j : ℕ) : ℝ) :=
  rfl

/-- Normalizing partition function
$\mathcal{Z}_k(\chi_k) = \sum_{A_k \in \mathcal{A}_k} \exp(\chi_k^{\mathsf{T}} A_k)$
over all feasible MPDA events. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mpdaPartitionFn {X Y M : ℕ} (χ : MPDAVariationalParams X Y M) : ℝ :=
  ∑ A : FeasibleMPDAEvent X Y M, Real.exp (mpdaInnerProd χ A.1)

/-- Unfolding formula for `mpdaPartitionFn`. -/
lemma mpdaPartitionFn_def {X Y M : ℕ} (χ : MPDAVariationalParams X Y M) :
    mpdaPartitionFn χ = ∑ A : FeasibleMPDAEvent X Y M, Real.exp (mpdaInnerProd χ A.1) :=
  rfl

/-- The MPDA partition function $\mathcal{Z}_k(\chi_k)$ is strictly positive for every parameter
vector $\chi_k$. -/
theorem mpdaPartitionFn_pos {X Y M : ℕ} (χ : MPDAVariationalParams X Y M) :
    0 < mpdaPartitionFn χ :=
  Finset.sum_pos (fun A _ ↦ Real.exp_pos (mpdaInnerProd χ A.1)) Finset.univ_nonempty

/-- Variational probability mass function
$q(A_k; \chi_k) = \frac{1}{\mathcal{Z}_k(\chi_k)} \exp(\chi_k^{\mathsf{T}} A_k)
\mathbf{1}_{\mathcal{A}_k}(A_k)$
on the space of MPDA event matrices. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mpdaPMF {X Y M : ℕ} (χ : MPDAVariationalParams X Y M)
    (A : MPDAAssocMatrix X Y M) : ℝ :=
  if IsFeasibleMPDAEvent A then Real.exp (mpdaInnerProd χ A) / mpdaPartitionFn χ else 0

/-- Unfolding formula for `mpdaPMF`. -/
lemma mpdaPMF_def {X Y M : ℕ} (χ : MPDAVariationalParams X Y M)
    (A : MPDAAssocMatrix X Y M) :
    mpdaPMF χ A =
      if IsFeasibleMPDAEvent A then Real.exp (mpdaInnerProd χ A) / mpdaPartitionFn χ else 0 :=
  rfl

/-- Evaluation of `mpdaPMF χ A` on a feasible MPDA event $A \in \mathcal{A}_k$. -/
lemma mpdaPMF_of_feasible {X Y M : ℕ} (χ : MPDAVariationalParams X Y M)
    {A : MPDAAssocMatrix X Y M} (hA : IsFeasibleMPDAEvent A) :
    mpdaPMF χ A = Real.exp (mpdaInnerProd χ A) / mpdaPartitionFn χ := by
  simp only [mpdaPMF_def, hA, ↓reduceIte]

/-- Evaluation of `mpdaPMF χ A` on an infeasible MPDA event $A \notin \mathcal{A}_k$. -/
lemma mpdaPMF_of_not_feasible {X Y M : ℕ} (χ : MPDAVariationalParams X Y M)
    {A : MPDAAssocMatrix X Y M} (hA : ¬ IsFeasibleMPDAEvent A) :
    mpdaPMF χ A = 0 := by
  simp only [mpdaPMF_def, hA, ↓reduceIte]

/-- Pointwise nonnegativity of `mpdaPMF χ`. -/
lemma mpdaPMF_nonneg {X Y M : ℕ} (χ : MPDAVariationalParams X Y M)
    (A : MPDAAssocMatrix X Y M) :
    0 ≤ mpdaPMF χ A := by
  by_cases hA : IsFeasibleMPDAEvent A
  · rw [mpdaPMF_of_feasible χ hA]
    exact div_nonneg (Real.exp_pos _).le (mpdaPartitionFn_pos χ).le
  · rw [mpdaPMF_of_not_feasible χ hA]

/-- The sum of `mpdaPMF χ` over all feasible MPDA events equals $1$. -/
theorem sum_mpdaPMF_feasible_eq_one {X Y M : ℕ} (χ : MPDAVariationalParams X Y M) :
    (∑ A : FeasibleMPDAEvent X Y M, mpdaPMF χ A.1) = 1 := by
  have hterm : ∀ A : FeasibleMPDAEvent X Y M,
      mpdaPMF χ A.1 = Real.exp (mpdaInnerProd χ A.1) / mpdaPartitionFn χ :=
    fun A ↦ mpdaPMF_of_feasible χ A.2
  simp_rw [hterm, ← Finset.sum_div, ← mpdaPartitionFn_def]
  exact div_self (mpdaPartitionFn_pos χ).ne'

/-- The total mass of `mpdaPMF χ` over all MPDA event matrices equals $1$. -/
theorem sum_mpdaPMF_eq_one {X Y M : ℕ} (χ : MPDAVariationalParams X Y M) :
    (∑ A : MPDAAssocMatrix X Y M, mpdaPMF χ A) = 1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype IsFeasibleMPDAEvent (mpdaPMF χ)]
  have hzero :
      (∑ A : { A : MPDAAssocMatrix X Y M // ¬ IsFeasibleMPDAEvent A }, mpdaPMF χ A.1) = 0 :=
    Finset.sum_eq_zero fun A _ ↦ mpdaPMF_of_not_feasible χ A.2
  rw [sum_mpdaPMF_feasible_eq_one χ, hzero, add_zero]

/-- The variational MPDA distribution `mpdaPMF χ` is a valid real-valued probability distribution
(`ProbabilityTheory.IsProbDist`) on `MPDAAssocMatrix X Y M`. -/
theorem isProbDist_mpdaPMF {X Y M : ℕ} (χ : MPDAVariationalParams X Y M) :
    ProbabilityTheory.IsProbDist (mpdaPMF χ) :=
  ProbabilityTheory.isProbDist_iff.mpr ⟨mpdaPMF_nonneg χ, sum_mpdaPMF_eq_one χ⟩

end VariationalPMF

section FactorGraph

/-- Target--path constraint factor
$f_{\mathcal{T}_k}(i, \tau) = \mathbf{1}\bigl(\sum_{j=0}^{\mathfrak{Y}_k} a_k^{i,j,\tau} = 1\bigr)$
for target $i$ and propagation path $\tau$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mpdaTargetPathFactor {X Y M : ℕ} (i : Fin X) (τ : Fin M)
    (A : MPDAAssocMatrix X Y M) : ℝ :=
  if (∑ j : Option (Fin Y), (A.target i j τ : ℕ)) = 1 then 1 else 0

/-- Unfolding formula for `mpdaTargetPathFactor`. -/
lemma mpdaTargetPathFactor_def {X Y M : ℕ} (i : Fin X) (τ : Fin M)
    (A : MPDAAssocMatrix X Y M) :
    mpdaTargetPathFactor i τ A =
      if (∑ j : Option (Fin Y), (A.target i j τ : ℕ)) = 1 then 1 else 0 :=
  rfl

/-- Measurement constraint factor
$f_{\mathcal{M}_k}(j) = \mathbf{1}\bigl(\sum_{i=1}^{\mathfrak{X}_k} \sum_{\tau=1}^{\mathfrak{M}_k}
a_k^{i,j,\tau} + a_k^{0,j} = 1\bigr)$
for measurement $j$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mpdaMeasFactor {X Y M : ℕ} (j : Fin Y)
    (A : MPDAAssocMatrix X Y M) : ℝ :=
  if (∑ i : Fin X, ∑ τ : Fin M, (A.target i (some j) τ : ℕ)) + (A.clutter j : ℕ) = 1 then 1
  else 0

/-- Unfolding formula for `mpdaMeasFactor`. -/
lemma mpdaMeasFactor_def {X Y M : ℕ} (j : Fin Y) (A : MPDAAssocMatrix X Y M) :
    mpdaMeasFactor j A =
      if (∑ i : Fin X, ∑ τ : Fin M, (A.target i (some j) τ : ℕ)) + (A.clutter j : ℕ) = 1
      then 1 else 0 :=
  rfl

/-- Local target evidence factor
$f_{\mathcal{E}_k}^{i,j,\tau}(a_k^{i,j,\tau}) = \exp(\chi_k^{i,j,\tau} a_k^{i,j,\tau})$
for target $i$, measurement option $j$, and path $\tau$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mpdaTargetEvidenceFactor {X Y M : ℕ} (χ : MPDAVariationalParams X Y M)
    (i : Fin X) (j : Option (Fin Y)) (τ : Fin M) (a : Fin 2) : ℝ :=
  Real.exp (χ.target i j τ * ((a : ℕ) : ℝ))

/-- Unfolding formula for `mpdaTargetEvidenceFactor`. -/
lemma mpdaTargetEvidenceFactor_def {X Y M : ℕ} (χ : MPDAVariationalParams X Y M)
    (i : Fin X) (j : Option (Fin Y)) (τ : Fin M) (a : Fin 2) :
    mpdaTargetEvidenceFactor χ i j τ a = Real.exp (χ.target i j τ * ((a : ℕ) : ℝ)) :=
  rfl

/-- Evaluation of `mpdaTargetEvidenceFactor` at binary value $0$. -/
@[simp]
lemma mpdaTargetEvidenceFactor_zero {X Y M : ℕ} (χ : MPDAVariationalParams X Y M)
    (i : Fin X) (j : Option (Fin Y)) (τ : Fin M) :
    mpdaTargetEvidenceFactor χ i j τ 0 = 1 := by
  simp [mpdaTargetEvidenceFactor]

/-- Evaluation of `mpdaTargetEvidenceFactor` at binary value $1$. -/
@[simp]
lemma mpdaTargetEvidenceFactor_one {X Y M : ℕ} (χ : MPDAVariationalParams X Y M)
    (i : Fin X) (j : Option (Fin Y)) (τ : Fin M) :
    mpdaTargetEvidenceFactor χ i j τ 1 = Real.exp (χ.target i j τ) := by
  simp [mpdaTargetEvidenceFactor]

/-- Local clutter evidence factor
$f_{\mathcal{E}_k}^{0,j}(a_k^{0,j}) = \exp(\chi_k^{0,j} a_k^{0,j})$
for measurement $j$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mpdaClutterEvidenceFactor {X Y M : ℕ} (χ : MPDAVariationalParams X Y M)
    (j : Fin Y) (a : Fin 2) : ℝ :=
  Real.exp (χ.clutter j * ((a : ℕ) : ℝ))

/-- Unfolding formula for `mpdaClutterEvidenceFactor`. -/
lemma mpdaClutterEvidenceFactor_def {X Y M : ℕ} (χ : MPDAVariationalParams X Y M)
    (j : Fin Y) (a : Fin 2) :
    mpdaClutterEvidenceFactor χ j a = Real.exp (χ.clutter j * ((a : ℕ) : ℝ)) :=
  rfl

/-- Evaluation of `mpdaClutterEvidenceFactor` at binary value $0$. -/
@[simp]
lemma mpdaClutterEvidenceFactor_zero {X Y M : ℕ} (χ : MPDAVariationalParams X Y M)
    (j : Fin Y) :
    mpdaClutterEvidenceFactor χ j 0 = 1 := by
  simp [mpdaClutterEvidenceFactor]

/-- Evaluation of `mpdaClutterEvidenceFactor` at binary value $1$. -/
@[simp]
lemma mpdaClutterEvidenceFactor_one {X Y M : ℕ} (χ : MPDAVariationalParams X Y M)
    (j : Fin Y) :
    mpdaClutterEvidenceFactor χ j 1 = Real.exp (χ.clutter j) := by
  simp [mpdaClutterEvidenceFactor]

/-- The product of all target--path constraint factors $f_{\mathcal{T}_k}(i, \tau)$ and
measurement constraint factors $f_{\mathcal{M}_k}(j)$ equals the feasibility indicator
$\mathbf{1}_{\mathcal{A}_k}(A_k)$. -/
theorem prod_mpdaConstraintFactors_eq_indicator {X Y M : ℕ} (A : MPDAAssocMatrix X Y M) :
    (∏ i : Fin X, ∏ τ : Fin M, mpdaTargetPathFactor i τ A) *
      (∏ j : Fin Y, mpdaMeasFactor j A) =
      if IsFeasibleMPDAEvent A then 1 else 0 := by
  by_cases hA : IsFeasibleMPDAEvent A
  · simp only [hA, ↓reduceIte]
    rcases isFeasibleMPDAEvent_iff.mp hA with ⟨hT, hM⟩
    have hpT : (∏ i : Fin X, ∏ τ : Fin M, mpdaTargetPathFactor i τ A) = 1 :=
      Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun τ _ ↦ by
        simp only [mpdaTargetPathFactor_def, hT i τ, ↓reduceIte]
    have hpM : (∏ j : Fin Y, mpdaMeasFactor j A) = 1 :=
      Finset.prod_eq_one fun j _ ↦ by
        simp only [mpdaMeasFactor_def, hM j, ↓reduceIte]
    rw [hpT, hpM, one_mul]
  · simp only [hA, ↓reduceIte]
    rw [isFeasibleMPDAEvent_iff, not_and_or] at hA
    rcases hA with hT | hM
    · push Not at hT
      rcases hT with ⟨i₀, τ₀, hiτ⟩
      have hzero : mpdaTargetPathFactor i₀ τ₀ A = 0 := by
        simp only [mpdaTargetPathFactor_def, hiτ, ↓reduceIte]
      have hinner : (∏ τ : Fin M, mpdaTargetPathFactor i₀ τ A) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ τ₀) hzero
      have houter : (∏ i : Fin X, ∏ τ : Fin M, mpdaTargetPathFactor i τ A) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) hinner
      rw [houter, zero_mul]
    · push Not at hM
      rcases hM with ⟨j₀, hj⟩
      have hzero : mpdaMeasFactor j₀ A = 0 := by
        simp only [mpdaMeasFactor_def, hj, ↓reduceIte]
      have hprod : (∏ j : Fin Y, mpdaMeasFactor j A) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) hzero
      rw [hprod, mul_zero]

/-- The product of all local target and clutter evidence factors equals
$\exp(\chi_k^{\mathsf{T}} A_k)$. -/
theorem prod_mpdaEvidenceFactors_eq_exp_innerProd {X Y M : ℕ}
    (χ : MPDAVariationalParams X Y M) (A : MPDAAssocMatrix X Y M) :
    (∏ i : Fin X, ∏ τ : Fin M, ∏ j : Option (Fin Y),
      mpdaTargetEvidenceFactor χ i j τ (A.target i j τ)) *
      (∏ j : Fin Y, mpdaClutterEvidenceFactor χ j (A.clutter j)) =
      Real.exp (mpdaInnerProd χ A) := by
  simp only [mpdaTargetEvidenceFactor_def, mpdaClutterEvidenceFactor_def]
  have htarget :
      (∏ i : Fin X, ∏ τ : Fin M, ∏ j : Option (Fin Y),
        Real.exp (χ.target i j τ * ((A.target i j τ : ℕ) : ℝ))) =
        Real.exp (∑ i : Fin X, ∑ j : Option (Fin Y), ∑ τ : Fin M,
          χ.target i j τ * ((A.target i j τ : ℕ) : ℝ)) := by
    simp_rw [← Real.exp_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Finset.sum_comm
  have hclutter :
      (∏ j : Fin Y, Real.exp (χ.clutter j * ((A.clutter j : ℕ) : ℝ))) =
        Real.exp (∑ j : Fin Y, χ.clutter j * ((A.clutter j : ℕ) : ℝ)) := by
    rw [← Real.exp_sum]
  rw [htarget, hclutter, ← Real.exp_add, ← mpdaInnerProd_def]

/-- Factor graph factorization of the MPDA association PMF $q(A_k; \chi_k)$ into target--path
constraint factors $f_{\mathcal{T}_k}(i, \tau)$, measurement constraint factors
$f_{\mathcal{M}_k}(j)$, and local evidence factors $f_{\mathcal{E}_k}^{i,j,\tau}$ and
$f_{\mathcal{E}_k}^{0,j}$. -/
theorem mpdaPMF_eq_factorization {X Y M : ℕ}
    (χ : MPDAVariationalParams X Y M) (A : MPDAAssocMatrix X Y M) :
    mpdaPMF χ A =
      ((∏ i : Fin X, ∏ τ : Fin M, mpdaTargetPathFactor i τ A) *
        (∏ j : Fin Y, mpdaMeasFactor j A) *
        (∏ i : Fin X, ∏ τ : Fin M, ∏ j : Option (Fin Y),
          mpdaTargetEvidenceFactor χ i j τ (A.target i j τ)) *
        (∏ j : Fin Y, mpdaClutterEvidenceFactor χ j (A.clutter j))) /
        mpdaPartitionFn χ := by
  have hnum :
      (∏ i : Fin X, ∏ τ : Fin M, mpdaTargetPathFactor i τ A) *
        (∏ j : Fin Y, mpdaMeasFactor j A) *
        (∏ i : Fin X, ∏ τ : Fin M, ∏ j : Option (Fin Y),
          mpdaTargetEvidenceFactor χ i j τ (A.target i j τ)) *
        (∏ j : Fin Y, mpdaClutterEvidenceFactor χ j (A.clutter j)) =
        (if IsFeasibleMPDAEvent A then (1 : ℝ) else 0) * Real.exp (mpdaInnerProd χ A) := by
    calc
      (∏ i : Fin X, ∏ τ : Fin M, mpdaTargetPathFactor i τ A) *
          (∏ j : Fin Y, mpdaMeasFactor j A) *
          (∏ i : Fin X, ∏ τ : Fin M, ∏ j : Option (Fin Y),
            mpdaTargetEvidenceFactor χ i j τ (A.target i j τ)) *
          (∏ j : Fin Y, mpdaClutterEvidenceFactor χ j (A.clutter j))
        = ((∏ i : Fin X, ∏ τ : Fin M, mpdaTargetPathFactor i τ A) *
            (∏ j : Fin Y, mpdaMeasFactor j A)) *
            ((∏ i : Fin X, ∏ τ : Fin M, ∏ j : Option (Fin Y),
              mpdaTargetEvidenceFactor χ i j τ (A.target i j τ)) *
              (∏ j : Fin Y, mpdaClutterEvidenceFactor χ j (A.clutter j))) := by
            ring
      _ = (if IsFeasibleMPDAEvent A then (1 : ℝ) else 0) * Real.exp (mpdaInnerProd χ A) := by
            rw [prod_mpdaConstraintFactors_eq_indicator, prod_mpdaEvidenceFactors_eq_exp_innerProd]
  rw [hnum]
  by_cases hA : IsFeasibleMPDAEvent A
  · simp only [mpdaPMF_of_feasible χ hA, hA, ↓reduceIte, one_mul]
  · simp only [mpdaPMF_of_not_feasible χ hA, hA, ↓reduceIte, zero_mul, zero_div]

/-- Total number of binary variable nodes in the MPDA factor graph:
$\mathfrak{X}_k \mathfrak{Y}_k \mathfrak{M}_k + \mathfrak{X}_k \mathfrak{M}_k + \mathfrak{Y}_k$. -/
theorem mpdaFactorGraph_variable_card (X Y M : ℕ) :
    Fintype.card ((Fin X × Option (Fin Y) × Fin M) ⊕ Fin Y) = X * Y * M + X * M + Y := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
  ring

/-- Total number of constraint factor nodes $f_{\mathcal{T}_k}(i, \tau)$ and
$f_{\mathcal{M}_k}(j)$ in the MPDA factor graph:
$\mathfrak{X}_k \mathfrak{M}_k + \mathfrak{Y}_k$. -/
theorem mpdaFactorGraph_factor_card (X Y M : ℕ) :
    Fintype.card ((Fin X × Fin M) ⊕ Fin Y) = X * M + Y := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

end FactorGraph

end Papers.arxiv_2607_08521
