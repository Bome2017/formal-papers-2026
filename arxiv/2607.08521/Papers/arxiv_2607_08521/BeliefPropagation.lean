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

public import Papers.arxiv_2607_08521.EventSpace
public import PaperLib.Topology.MetricSpace.ThompsonContraction.Basic
public import PaperLib.Topology.MetricSpace.ThompsonContraction.FractionalLinear

/-!
# MPDA Belief Propagation Operators and Logarithmic Metric (`arXiv:2607.08521v2`)

Formalization of the simplified scalar-ratio belief propagation (BP) message updates, marginal
association beliefs, Algorithm 1 stopping residual, structural equivalence to two-way data
association (DA), and Thompson/logarithmic metric formulation from Section II.C and
Section III.A--B of Kuilong Yang, Zengfu Wang, and Hua Lan, *"On the Convergence of Belief
Propagation for Multipath Data Association in Target Tracking"* (`arXiv:2607.08521v2`,
`MPDA_Kuilong2025.tex`).

## Main declarations

- **Fixed evidence messages and positive-orthant message space**:
  `Papers.arxiv_2607_08521.MPDAEvidenceMessages`,
  `Papers.arxiv_2607_08521.MPDAEvidenceMessages.ofVariationalParams`,
  `Papers.arxiv_2607_08521.MPDAMessageVec`.
- **Synchronous BP message update operators (Eqs. (9), (10), (17))**:
  `Papers.arxiv_2607_08521.mpdaTargetUpdate`,
  `Papers.arxiv_2607_08521.mpdaTargetUpdate_mem_posOrthant`,
  `Papers.arxiv_2607_08521.mpdaTargetUpdate_eq_reciprocalLinearMap`,
  `Papers.arxiv_2607_08521.mpdaMeasUpdate`,
  `Papers.arxiv_2607_08521.mpdaMeasUpdate_mem_posOrthant`,
  `Papers.arxiv_2607_08521.mpdaMeasUpdate_eq_reciprocalLinearMap`,
  `Papers.arxiv_2607_08521.mpdaCombinedUpdate`,
  `Papers.arxiv_2607_08521.mpdaCombinedUpdate_mem_posOrthant`,
  `Papers.arxiv_2607_08521.mpdaIterate`,
  `Papers.arxiv_2607_08521.mpdaIterateM`,
  `Papers.arxiv_2607_08521.mpdaIterateT`,
  `Papers.arxiv_2607_08521.mpdaIterateM_succ`,
  `Papers.arxiv_2607_08521.mpdaIterateT_succ`.
- **Approximate marginal association beliefs (Eq. (11))**:
  `Papers.arxiv_2607_08521.mpdaBelief`,
  `Papers.arxiv_2607_08521.mpdaBelief_mem_Ioo`,
  `Papers.arxiv_2607_08521.continuousOn_mpdaBelief`,
  `Papers.arxiv_2607_08521.continuous_mpdaBelief`.
- **Algorithm 1 $L_\infty$ residual and finite-step termination**:
  `Papers.arxiv_2607_08521.mpdaLinftyDist`,
  `Papers.arxiv_2607_08521.mpdaLinftyDist_eq_dist`,
  `Papers.arxiv_2607_08521.mpdaIterResidual`,
  `Papers.arxiv_2607_08521.tendsto_mpdaIterResidual_zero_of_tendsto`,
  `Papers.arxiv_2607_08521.exists_mpdaAlg1_terminates`.
- **Pseudo-target index equivalences and logarithmic distance (Eq. (12))**:
  `Papers.arxiv_2607_08521.mpdaPseudoTargetEquiv`,
  `Papers.arxiv_2607_08521.mpdaToTwoWayIndexEquiv`,
  `Papers.arxiv_2607_08521.mpdaSinglePathEquiv`,
  `Papers.arxiv_2607_08521.mpdaLogDist`,
  `Papers.arxiv_2607_08521.mpdaProductLogDist`,
  `Papers.arxiv_2607_08521.mpdaProductLogDist_sumElim`,
  `Papers.arxiv_2607_08521.tendsto_mpdaLogDist_zero_iff_mpdaLinftyDist_zero`,
  `Papers.arxiv_2607_08521.tendsto_mpdaProductLogDist_zero_iff_mpdaLinftyDist_zero`.

## Source correspondence

`MPDA_Kuilong2025.tex` (Section II.C and Section III.A--B):
- **Section II.C**:
  - Fixed strictly positive evidence messages $\overline{\mu}_{\mathcal{E}_k}^{i,j,\tau}$,
    $\overline{\mu}_{\mathcal{E}_k}^{i,0,\tau}$, $\overline{\mu}_{\mathcal{E}_k}^{0,j} \in
    \mathbb{R}_{++}$: `Papers.arxiv_2607_08521.MPDAEvidenceMessages`,
    `Papers.arxiv_2607_08521.MPDAEvidenceMessages.ofVariationalParams`.
  - Iterative constraint-message space $\mathbb{R}^{\mathfrak{X}_k \mathfrak{Y}_k \mathfrak{M}_k}$
    and positive orthant $\mathcal{X} = (0, +\infty)^t$:
    `Papers.arxiv_2607_08521.MPDAMessageVec`, `Metric.PosOrthant`.
  - Synchronous BP message updates Eq. (9) and Eq. (10) and their representation as
    reciprocal-linear operators: `Papers.arxiv_2607_08521.mpdaTargetUpdate`,
    `Papers.arxiv_2607_08521.mpdaTargetUpdate_eq_reciprocalLinearMap`,
    `Papers.arxiv_2607_08521.mpdaMeasUpdate`,
    `Papers.arxiv_2607_08521.mpdaMeasUpdate_eq_reciprocalLinearMap`.
  - Combined synchronous BP update $\boldsymbol{F}(\boldsymbol{\mu}^{\mathcal{M}},
    \boldsymbol{\mu}^{\mathcal{T}}) = (\boldsymbol{h}(\boldsymbol{\mu}^{\mathcal{T}}),
    \boldsymbol{g}(\boldsymbol{\mu}^{\mathcal{M}}))$ (Eq. (17)) and iteration sequence
    $\boldsymbol{\mu}^{(n)}$ (Algorithm 1):
    `Papers.arxiv_2607_08521.mpdaCombinedUpdate`, `Papers.arxiv_2607_08521.mpdaIterate`,
    `Papers.arxiv_2607_08521.mpdaIterateM`, `Papers.arxiv_2607_08521.mpdaIterateT`.
  - Approximate marginal association belief $b_A(a_k^{i,j,\tau} = 1)$ (Eq. (11)):
    `Papers.arxiv_2607_08521.mpdaBelief`, `Papers.arxiv_2607_08521.mpdaBelief_mem_Ioo`,
    `Papers.arxiv_2607_08521.continuousOn_mpdaBelief`.
  - Algorithm 1 $L_\infty$ stopping residual $\|\boldsymbol{\mu}^{(n)} -
    \boldsymbol{\mu}^{(n-1)}\|_\infty \le \delta$:
    `Papers.arxiv_2607_08521.mpdaLinftyDist`, `Papers.arxiv_2607_08521.mpdaIterResidual`,
    `Papers.arxiv_2607_08521.tendsto_mpdaIterResidual_zero_of_tendsto`,
    `Papers.arxiv_2607_08521.exists_mpdaAlg1_terminates`.
- **Section III.A--B**:
  - Pseudo-target index equivalence $[\mathfrak{X}_k] \times [\mathfrak{M}_k] \simeq
    [\mathfrak{X}_k \mathfrak{M}_k]$ and single-path reduction $\mathfrak{M}_k = 1$:
    `Papers.arxiv_2607_08521.mpdaPseudoTargetEquiv`,
    `Papers.arxiv_2607_08521.mpdaToTwoWayIndexEquiv`,
    `Papers.arxiv_2607_08521.mpdaSinglePathEquiv`.
  - Logarithmic distance $d(\boldsymbol{\mu}, \tilde{\boldsymbol{\mu}}) = \max_{i,j,\tau}
    |\log(\overline{\mu}_{i,j,\tau} / \tilde{\overline{\mu}}_{i,j,\tau})|$ (Eq. (12)),
    product max-metric, and topological equivalence with $L_\infty$ convergence on compact subsets
    of $(0, +\infty)^t$: `Papers.arxiv_2607_08521.mpdaLogDist`,
    `Papers.arxiv_2607_08521.mpdaProductLogDist`,
    `Papers.arxiv_2607_08521.mpdaProductLogDist_sumElim`,
    `Papers.arxiv_2607_08521.tendsto_mpdaLogDist_zero_iff_mpdaLinftyDist_zero`.
-/

public section

open Filter Topology
open scoped BigOperators

namespace Papers.arxiv_2607_08521

section EvidenceAndMessages

/-- Strictly positive fixed evidence messages $\boldsymbol{\mu}_{\mathcal{E}_k}$ for one
execution of the MPDA belief propagation loop:
- `target i j τ` is $\overline{\mu}_{\mathcal{E}_k}^{i,j,\tau} > 0$,
- `missed i τ` is $\overline{\mu}_{\mathcal{E}_k}^{i,0,\tau} > 0$, and
- `clutter j` is $\overline{\mu}_{\mathcal{E}_k}^{0,j} > 0$. -/
@[ext]
structure MPDAEvidenceMessages (X Y M : ℕ) : Type where
  /-- Target--measurement--path evidence messages
  $\overline{\mu}_{\mathcal{E}_k}^{i,j,\tau} > 0$. -/
  target : Fin X → Fin Y → Fin M → ℝ
  /-- Missed-detection evidence messages $\overline{\mu}_{\mathcal{E}_k}^{i,0,\tau} > 0$. -/
  missed : Fin X → Fin M → ℝ
  /-- Clutter evidence messages $\overline{\mu}_{\mathcal{E}_k}^{0,j} > 0$. -/
  clutter : Fin Y → ℝ
  /-- Strict positivity of target--measurement--path evidence messages. -/
  targetPos : ∀ i j τ, 0 < target i j τ
  /-- Strict positivity of missed-detection evidence messages. -/
  missedPos : ∀ i τ, 0 < missed i τ
  /-- Strict positivity of clutter evidence messages. -/
  clutterPos : ∀ j, 0 < clutter j

attribute [nolint defsWithUnderscore] MPDAEvidenceMessages.target MPDAEvidenceMessages.missed
attribute [nolint defsWithUnderscore] MPDAEvidenceMessages.clutter

/-- Canonical strictly positive evidence messages induced by variational log-potentials
$\chi_k$ via $\overline{\mu}_{\mathcal{E}_k}^{i,j,\tau} = \exp(\chi_k^{i,j,\tau})$,
$\overline{\mu}_{\mathcal{E}_k}^{i,0,\tau} = \exp(\chi_k^{i,0,\tau})$, and
$\overline{\mu}_{\mathcal{E}_k}^{0,j} = \exp(\chi_k^{0,j})$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def MPDAEvidenceMessages.ofVariationalParams {X Y M : ℕ}
    (χ : MPDAVariationalParams X Y M) : MPDAEvidenceMessages X Y M where
  target i j τ := Real.exp (χ.target i (some j) τ)
  missed i τ := Real.exp (χ.target i none τ)
  clutter j := Real.exp (χ.clutter j)
  targetPos _ _ _ := Real.exp_pos _
  missedPos _ _ := Real.exp_pos _
  clutterPos _ := Real.exp_pos _

/-- Target--measurement--path entries of `MPDAEvidenceMessages.ofVariationalParams`. -/
@[simp]
lemma MPDAEvidenceMessages.ofVariationalParams_target {X Y M : ℕ}
    (χ : MPDAVariationalParams X Y M) (i : Fin X) (j : Fin Y) (τ : Fin M) :
    (MPDAEvidenceMessages.ofVariationalParams χ).target i j τ =
      Real.exp (χ.target i (some j) τ) :=
  rfl

/-- Missed-detection entries of `MPDAEvidenceMessages.ofVariationalParams`. -/
@[simp]
lemma MPDAEvidenceMessages.ofVariationalParams_missed {X Y M : ℕ}
    (χ : MPDAVariationalParams X Y M) (i : Fin X) (τ : Fin M) :
    (MPDAEvidenceMessages.ofVariationalParams χ).missed i τ = Real.exp (χ.target i none τ) :=
  rfl

/-- Clutter entries of `MPDAEvidenceMessages.ofVariationalParams`. -/
@[simp]
lemma MPDAEvidenceMessages.ofVariationalParams_clutter {X Y M : ℕ}
    (χ : MPDAVariationalParams X Y M) (j : Fin Y) :
    (MPDAEvidenceMessages.ofVariationalParams χ).clutter j = Real.exp (χ.clutter j) :=
  rfl

/-- Nonemptiness of `MPDAEvidenceMessages X Y M` for all dimensions `X Y M : ℕ`. -/
instance instNonemptyMPDAEvidenceMessages (X Y M : ℕ) :
    Nonempty (MPDAEvidenceMessages X Y M) :=
  ⟨MPDAEvidenceMessages.ofVariationalParams ⟨fun _ _ _ ↦ 0, fun _ ↦ 0⟩⟩

/-- Iterative constraint-message vector
$\boldsymbol{\mu} \in \mathbb{R}^{\mathfrak{X}_k \mathfrak{Y}_k \mathfrak{M}_k}$
representing either $\boldsymbol{\mu}_{\mathcal{T}_k}$ or $\boldsymbol{\mu}_{\mathcal{M}_k}$. -/
@[nolint defsWithUnderscore]
abbrev MPDAMessageVec (X Y M : ℕ) : Type :=
  MPDAIndex X Y M → ℝ

end EvidenceAndMessages

section MessageUpdates

/-- Synchronous target-to-measurement constraint message update $\boldsymbol{g}(\boldsymbol{\mu})$
from Eq. (9):
$$g_{i,j,\tau}(\boldsymbol{\mu}^{\mathcal{M}}) =
\frac{1}{\overline{\mu}_{\mathcal{E}}^{i,0,\tau} +
\sum_{j_1 \neq j} \overline{\mu}_{\mathcal{E}}^{i,j_1,\tau}
\overline{\mu}_{\mathcal{M}}^{i,j_1,\tau}}.$$ -/
@[expose, nolint defsWithUnderscore]
noncomputable def mpdaTargetUpdate {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    (μM : MPDAMessageVec X Y M) : MPDAMessageVec X Y M :=
  fun ⟨i, j, τ⟩ ↦
    1 / (μE.missed i τ + ∑ j₁ ∈ Finset.univ.erase j, μE.target i j₁ τ * μM (i, j₁, τ))

/-- Unfolding formula for `mpdaTargetUpdate`. -/
lemma mpdaTargetUpdate_def {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    (μM : MPDAMessageVec X Y M) :
    mpdaTargetUpdate μE μM = fun ⟨i, j, τ⟩ ↦
      1 / (μE.missed i τ + ∑ j₁ ∈ Finset.univ.erase j, μE.target i j₁ τ * μM (i, j₁, τ)) :=
  rfl

/-- Coordinate evaluation of `mpdaTargetUpdate`. -/
@[simp]
lemma mpdaTargetUpdate_apply {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    (μM : MPDAMessageVec X Y M) (i : Fin X) (j : Fin Y) (τ : Fin M) :
    mpdaTargetUpdate μE μM (i, j, τ) =
      1 / (μE.missed i τ + ∑ j₁ ∈ Finset.univ.erase j, μE.target i j₁ τ * μM (i, j₁, τ)) :=
  rfl

/-- Matrix representation of `mpdaTargetUpdate μE` as a reciprocal-linear operator
`Metric.reciprocalLinearMap aT WT`. -/
theorem mpdaTargetUpdate_eq_reciprocalLinearMap {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M) :
    mpdaTargetUpdate μE =
      Metric.reciprocalLinearMap
        (fun idx : MPDAIndex X Y M ↦ μE.missed idx.1 idx.2.2)
        (fun idx idx₁ : MPDAIndex X Y M ↦
          if idx₁.1 = idx.1 ∧ idx₁.2.2 = idx.2.2 ∧ idx₁.2.1 ≠ idx.2.1 then
            μE.target idx.1 idx₁.2.1 idx.2.2
          else 0) := by
  funext μM ⟨i, j, τ⟩
  rw [mpdaTargetUpdate_apply, Metric.reciprocalLinearMap_apply]
  congr 2
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hsum_i :
      (∑ i₁ : Fin X, ∑ j₁ : Fin Y, ∑ τ₁ : Fin M,
        (if i₁ = i ∧ τ₁ = τ ∧ j₁ ≠ j then μE.target i j₁ τ else 0) * μM (i₁, j₁, τ₁)) =
        ∑ i₁ : Fin X,
          if i₁ = i then
            ∑ j₁ : Fin Y, ∑ τ₁ : Fin M,
              (if τ₁ = τ ∧ j₁ ≠ j then μE.target i j₁ τ else 0) * μM (i, j₁, τ₁)
          else 0 := by
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    by_cases hi : i₁ = i
    · subst hi
      simp only [true_and, ↓reduceIte]
    · simp only [hi, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  rw [hsum_i, Finset.sum_ite_eq' Finset.univ i]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hsum_j :
      (∑ j₁ : Fin Y, ∑ τ₁ : Fin M,
        (if τ₁ = τ ∧ j₁ ≠ j then μE.target i j₁ τ else 0) * μM (i, j₁, τ₁)) =
        ∑ j₁ : Fin Y,
          if j₁ ≠ j then μE.target i j₁ τ * μM (i, j₁, τ) else 0 := by
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    by_cases hj : j₁ = j
    · subst hj
      simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    · simp only [hj, ne_eq, not_false_eq_true, and_true, ↓reduceIte]
      have hsum_τ :
          (∑ τ₁ : Fin M, (if τ₁ = τ then μE.target i j₁ τ else 0) * μM (i, j₁, τ₁)) =
            ∑ τ₁ : Fin M, if τ₁ = τ then μE.target i j₁ τ * μM (i, j₁, τ) else 0 := by
        refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
        by_cases hτ : τ₁ = τ
        · subst hτ
          simp
        · simp [hτ]
      rw [hsum_τ, Finset.sum_ite_eq' Finset.univ τ]
      simp
  rw [hsum_j, ← Finset.sum_filter, Finset.filter_ne']

/-- `mpdaTargetUpdate μE` maps the positive orthant $(0, +\infty)^{\mathfrak{X}_k \mathfrak{Y}_k
\mathfrak{M}_k}$ into itself. -/
theorem mpdaTargetUpdate_mem_posOrthant {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    {μM : MPDAMessageVec X Y M} (hμM : μM ∈ Metric.PosOrthant (MPDAIndex X Y M)) :
    mpdaTargetUpdate μE μM ∈ Metric.PosOrthant (MPDAIndex X Y M) := by
  rw [mpdaTargetUpdate_eq_reciprocalLinearMap]
  refine Metric.reciprocalLinearMap_mem_posOrthant
    (a := fun idx : MPDAIndex X Y M ↦ μE.missed idx.1 idx.2.2)
    (fun idx ↦ μE.missedPos idx.1 idx.2.2) (fun idx idx₁ ↦ ?_) hμM
  split_ifs
  · exact (μE.targetPos _ _ _).le
  · exact le_rfl

/-- Synchronous measurement-to-target constraint message update $\boldsymbol{h}(\boldsymbol{\mu})$
from Eq. (10):
$$h_{i,j,\tau}(\boldsymbol{\mu}^{\mathcal{T}}) =
\frac{1}{\overline{\mu}_{\mathcal{E}}^{0,j} +
\sum_{(i_1,\tau_1) \neq (i,\tau)} \overline{\mu}_{\mathcal{E}}^{i_1,j,\tau_1}
\overline{\mu}_{\mathcal{T}}^{i_1,j,\tau_1}}.$$ -/
@[expose, nolint defsWithUnderscore]
noncomputable def mpdaMeasUpdate {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    (μT : MPDAMessageVec X Y M) : MPDAMessageVec X Y M :=
  fun ⟨i, j, τ⟩ ↦
    1 / (μE.clutter j +
      ∑ p ∈ Finset.univ.erase (i, τ), μE.target p.1 j p.2 * μT (p.1, j, p.2))

/-- Unfolding formula for `mpdaMeasUpdate`. -/
lemma mpdaMeasUpdate_def {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    (μT : MPDAMessageVec X Y M) :
    mpdaMeasUpdate μE μT = fun ⟨i, j, τ⟩ ↦
      1 / (μE.clutter j +
        ∑ p ∈ Finset.univ.erase (i, τ), μE.target p.1 j p.2 * μT (p.1, j, p.2)) :=
  rfl

/-- Coordinate evaluation of `mpdaMeasUpdate`. -/
@[simp]
lemma mpdaMeasUpdate_apply {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    (μT : MPDAMessageVec X Y M) (i : Fin X) (j : Fin Y) (τ : Fin M) :
    mpdaMeasUpdate μE μT (i, j, τ) =
      1 / (μE.clutter j +
        ∑ p ∈ Finset.univ.erase (i, τ), μE.target p.1 j p.2 * μT (p.1, j, p.2)) :=
  rfl

/-- Matrix representation of `mpdaMeasUpdate μE` as a reciprocal-linear operator
`Metric.reciprocalLinearMap aM WM`. -/
theorem mpdaMeasUpdate_eq_reciprocalLinearMap {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M) :
    mpdaMeasUpdate μE =
      Metric.reciprocalLinearMap
        (fun idx : MPDAIndex X Y M ↦ μE.clutter idx.2.1)
        (fun idx idx₁ : MPDAIndex X Y M ↦
          if idx₁.2.1 = idx.2.1 ∧ (idx₁.1, idx₁.2.2) ≠ (idx.1, idx.2.2) then
            μE.target idx₁.1 idx.2.1 idx₁.2.2
          else 0) := by
  funext μT ⟨i, j, τ⟩
  rw [mpdaMeasUpdate_apply, Metric.reciprocalLinearMap_apply]
  congr 2
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hsum_inner :
      (∑ i₁ : Fin X, ∑ j₁ : Fin Y, ∑ τ₁ : Fin M,
        (if j₁ = j ∧ (i₁, τ₁) ≠ (i, τ) then μE.target i₁ j τ₁ else 0) * μT (i₁, j₁, τ₁)) =
        ∑ i₁ : Fin X, ∑ τ₁ : Fin M,
          if (i₁, τ₁) ≠ (i, τ) then μE.target i₁ j τ₁ * μT (i₁, j, τ₁) else 0 := by
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
    by_cases hp : (i₁, τ₁) ≠ (i, τ)
    · simp only [eq_true hp, and_true]
      have hsum_j :
          (∑ j₁ : Fin Y, (if j₁ = j then μE.target i₁ j τ₁ else 0) * μT (i₁, j₁, τ₁)) =
            ∑ j₁ : Fin Y, if j₁ = j then μE.target i₁ j τ₁ * μT (i₁, j, τ₁) else 0 := by
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        by_cases hj : j₁ = j
        · subst hj
          simp
        · simp [hj]
      rw [hsum_j, Finset.sum_ite_eq' Finset.univ j]
      simp only [Finset.mem_univ, ↓reduceIte]
    · simp only [hp, and_false, ↓reduceIte, zero_mul, Finset.sum_const_zero]
  rw [hsum_inner,
    ← Fintype.sum_prod_type (f := fun p : Fin X × Fin M ↦
      if p ≠ (i, τ) then μE.target p.1 j p.2 * μT (p.1, j, p.2) else 0),
    ← Finset.sum_filter, Finset.filter_ne']

/-- `mpdaMeasUpdate μE` maps the positive orthant $(0, +\infty)^{\mathfrak{X}_k \mathfrak{Y}_k
\mathfrak{M}_k}$ into itself. -/
theorem mpdaMeasUpdate_mem_posOrthant {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    {μT : MPDAMessageVec X Y M} (hμT : μT ∈ Metric.PosOrthant (MPDAIndex X Y M)) :
    mpdaMeasUpdate μE μT ∈ Metric.PosOrthant (MPDAIndex X Y M) := by
  rw [mpdaMeasUpdate_eq_reciprocalLinearMap]
  refine Metric.reciprocalLinearMap_mem_posOrthant
    (a := fun idx : MPDAIndex X Y M ↦ μE.clutter idx.2.1)
    (fun idx ↦ μE.clutterPos idx.2.1) (fun idx idx₁ ↦ ?_) hμT
  split_ifs
  · exact (μE.targetPos _ _ _).le
  · exact le_rfl

/-- Combined synchronous BP update operator
$\boldsymbol{F}(\boldsymbol{\mu}^{\mathcal{M}}, \boldsymbol{\mu}^{\mathcal{T}}) =
(\boldsymbol{h}(\boldsymbol{\mu}^{\mathcal{T}}), \boldsymbol{g}(\boldsymbol{\mu}^{\mathcal{M}}))$
on the product space $\mathbb{R}^{\mathfrak{X}_k \mathfrak{Y}_k \mathfrak{M}_k} \times
\mathbb{R}^{\mathfrak{X}_k \mathfrak{Y}_k \mathfrak{M}_k}$ (Eq. (17)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def mpdaCombinedUpdate {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    (z : MPDAIndex X Y M ⊕ MPDAIndex X Y M → ℝ) :
    MPDAIndex X Y M ⊕ MPDAIndex X Y M → ℝ :=
  Sum.elim
    (mpdaMeasUpdate μE fun idx ↦ z (Sum.inr idx))
    (mpdaTargetUpdate μE fun idx ↦ z (Sum.inl idx))

/-- Unfolding formula for `mpdaCombinedUpdate`. -/
lemma mpdaCombinedUpdate_def {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    (z : MPDAIndex X Y M ⊕ MPDAIndex X Y M → ℝ) :
    mpdaCombinedUpdate μE z =
      Sum.elim
        (mpdaMeasUpdate μE fun idx ↦ z (Sum.inr idx))
        (mpdaTargetUpdate μE fun idx ↦ z (Sum.inl idx)) :=
  rfl

/-- Left ($\boldsymbol{\mu}^{\mathcal{M}}$) component of `mpdaCombinedUpdate`. -/
@[simp]
lemma mpdaCombinedUpdate_inl {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    (z : MPDAIndex X Y M ⊕ MPDAIndex X Y M → ℝ) (idx : MPDAIndex X Y M) :
    mpdaCombinedUpdate μE z (Sum.inl idx) =
      mpdaMeasUpdate μE (fun k ↦ z (Sum.inr k)) idx :=
  rfl

/-- Right ($\boldsymbol{\mu}^{\mathcal{T}}$) component of `mpdaCombinedUpdate`. -/
@[simp]
lemma mpdaCombinedUpdate_inr {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    (z : MPDAIndex X Y M ⊕ MPDAIndex X Y M → ℝ) (idx : MPDAIndex X Y M) :
    mpdaCombinedUpdate μE z (Sum.inr idx) =
      mpdaTargetUpdate μE (fun k ↦ z (Sum.inl k)) idx :=
  rfl

/-- Evaluation of `mpdaCombinedUpdate` on a pair `Sum.elim μM μT`. -/
lemma mpdaCombinedUpdate_sumElim {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    (μM μT : MPDAMessageVec X Y M) :
    mpdaCombinedUpdate μE (Sum.elim μM μT) =
      Sum.elim (mpdaMeasUpdate μE μT) (mpdaTargetUpdate μE μM) :=
  rfl

/-- `mpdaCombinedUpdate μE` maps the product positive orthant into itself. -/
theorem mpdaCombinedUpdate_mem_posOrthant {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    {z : MPDAIndex X Y M ⊕ MPDAIndex X Y M → ℝ}
    (hz : z ∈ Metric.PosOrthant (MPDAIndex X Y M ⊕ MPDAIndex X Y M)) :
    mpdaCombinedUpdate μE z ∈ Metric.PosOrthant (MPDAIndex X Y M ⊕ MPDAIndex X Y M) := by
  rw [Metric.mem_posOrthant_iff] at hz ⊢
  rintro (idx | idx)
  · exact mpdaMeasUpdate_mem_posOrthant μE (fun k ↦ hz (Sum.inr k)) idx
  · exact mpdaTargetUpdate_mem_posOrthant μE (fun k ↦ hz (Sum.inl k)) idx

/-- The $n$-th synchronous BP iterate
$\boldsymbol{\mu}^{(n)} = \boldsymbol{F}^n(\boldsymbol{\mu}^{(0)})$ initialized at
$\boldsymbol{\mu}^{(0)} = (\boldsymbol{\mu}_{\mathcal{M}}^{(0)},
\boldsymbol{\mu}_{\mathcal{T}}^{(0)})$ (`Algorithm 1`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def mpdaIterate {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    (μM₀ μT₀ : MPDAMessageVec X Y M) (n : ℕ) :
    MPDAIndex X Y M ⊕ MPDAIndex X Y M → ℝ :=
  (mpdaCombinedUpdate μE)^[n] (Sum.elim μM₀ μT₀)

/-- Unfolding formula for `mpdaIterate`. -/
lemma mpdaIterate_def {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    (μM₀ μT₀ : MPDAMessageVec X Y M) (n : ℕ) :
    mpdaIterate μE μM₀ μT₀ n = (mpdaCombinedUpdate μE)^[n] (Sum.elim μM₀ μT₀) :=
  rfl

/-- Zeroth iterate of `mpdaIterate`. -/
@[simp]
lemma mpdaIterate_zero {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    (μM₀ μT₀ : MPDAMessageVec X Y M) :
    mpdaIterate μE μM₀ μT₀ 0 = Sum.elim μM₀ μT₀ :=
  rfl

/-- Step recurrence for `mpdaIterate`. -/
lemma mpdaIterate_succ {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    (μM₀ μT₀ : MPDAMessageVec X Y M) (n : ℕ) :
    mpdaIterate μE μM₀ μT₀ (n + 1) = mpdaCombinedUpdate μE (mpdaIterate μE μM₀ μT₀ n) :=
  Function.iterate_succ_apply' (mpdaCombinedUpdate μE) n (Sum.elim μM₀ μT₀)

/-- Measurement-to-target message iterate $\boldsymbol{\mu}_{\mathcal{M}}^{(n)}$ at step $n$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mpdaIterateM {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    (μM₀ μT₀ : MPDAMessageVec X Y M) (n : ℕ) : MPDAMessageVec X Y M :=
  fun idx ↦ mpdaIterate μE μM₀ μT₀ n (Sum.inl idx)

/-- Target-to-measurement message iterate $\boldsymbol{\mu}_{\mathcal{T}}^{(n)}$ at step $n$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mpdaIterateT {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    (μM₀ μT₀ : MPDAMessageVec X Y M) (n : ℕ) : MPDAMessageVec X Y M :=
  fun idx ↦ mpdaIterate μE μM₀ μT₀ n (Sum.inr idx)

/-- Zeroth iterate of `mpdaIterateM`. -/
@[simp]
lemma mpdaIterateM_zero {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    (μM₀ μT₀ : MPDAMessageVec X Y M) :
    mpdaIterateM μE μM₀ μT₀ 0 = μM₀ :=
  rfl

/-- Zeroth iterate of `mpdaIterateT`. -/
@[simp]
lemma mpdaIterateT_zero {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    (μM₀ μT₀ : MPDAMessageVec X Y M) :
    mpdaIterateT μE μM₀ μT₀ 0 = μT₀ :=
  rfl

/-- Coupled update recurrence $\boldsymbol{\mu}_{\mathcal{M}}^{(n+1)} =
\boldsymbol{h}(\boldsymbol{\mu}_{\mathcal{T}}^{(n)})$. -/
lemma mpdaIterateM_succ {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    (μM₀ μT₀ : MPDAMessageVec X Y M) (n : ℕ) :
    mpdaIterateM μE μM₀ μT₀ (n + 1) = mpdaMeasUpdate μE (mpdaIterateT μE μM₀ μT₀ n) := by
  ext idx
  change mpdaIterate μE μM₀ μT₀ (n + 1) (Sum.inl idx) = _
  rw [mpdaIterate_succ, mpdaCombinedUpdate_inl]
  rfl

/-- Coupled update recurrence $\boldsymbol{\mu}_{\mathcal{T}}^{(n+1)} =
\boldsymbol{g}(\boldsymbol{\mu}_{\mathcal{M}}^{(n)})$. -/
lemma mpdaIterateT_succ {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    (μM₀ μT₀ : MPDAMessageVec X Y M) (n : ℕ) :
    mpdaIterateT μE μM₀ μT₀ (n + 1) = mpdaTargetUpdate μE (mpdaIterateM μE μM₀ μT₀ n) := by
  ext idx
  change mpdaIterate μE μM₀ μT₀ (n + 1) (Sum.inr idx) = _
  rw [mpdaIterate_succ, mpdaCombinedUpdate_inr]
  rfl

/-- All iterates $\boldsymbol{\mu}^{(n)}$ remain strictly positive when initialized in the
positive orthant. -/
theorem mpdaIterate_mem_posOrthant {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    {μM₀ μT₀ : MPDAMessageVec X Y M}
    (hμM₀ : μM₀ ∈ Metric.PosOrthant (MPDAIndex X Y M))
    (hμT₀ : μT₀ ∈ Metric.PosOrthant (MPDAIndex X Y M)) (n : ℕ) :
    mpdaIterate μE μM₀ μT₀ n ∈ Metric.PosOrthant (MPDAIndex X Y M ⊕ MPDAIndex X Y M) := by
  induction n with
  | zero =>
    rw [mpdaIterate_zero, Metric.sumElim_mem_posOrthant_iff]
    exact ⟨hμM₀, hμT₀⟩
  | succ n ih =>
    rw [mpdaIterate_succ]
    exact mpdaCombinedUpdate_mem_posOrthant μE ih

/-- All measurement-message iterates $\boldsymbol{\mu}_{\mathcal{M}}^{(n)}$ remain in the
positive orthant. -/
theorem mpdaIterateM_mem_posOrthant {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    {μM₀ μT₀ : MPDAMessageVec X Y M}
    (hμM₀ : μM₀ ∈ Metric.PosOrthant (MPDAIndex X Y M))
    (hμT₀ : μT₀ ∈ Metric.PosOrthant (MPDAIndex X Y M)) (n : ℕ) :
    mpdaIterateM μE μM₀ μT₀ n ∈ Metric.PosOrthant (MPDAIndex X Y M) :=
  fun idx ↦ mpdaIterate_mem_posOrthant μE hμM₀ hμT₀ n (Sum.inl idx)

/-- All target-message iterates $\boldsymbol{\mu}_{\mathcal{T}}^{(n)}$ remain in the
positive orthant. -/
theorem mpdaIterateT_mem_posOrthant {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    {μM₀ μT₀ : MPDAMessageVec X Y M}
    (hμM₀ : μM₀ ∈ Metric.PosOrthant (MPDAIndex X Y M))
    (hμT₀ : μT₀ ∈ Metric.PosOrthant (MPDAIndex X Y M)) (n : ℕ) :
    mpdaIterateT μE μM₀ μT₀ n ∈ Metric.PosOrthant (MPDAIndex X Y M) :=
  fun idx ↦ mpdaIterate_mem_posOrthant μE hμM₀ hμT₀ n (Sum.inr idx)

end MessageUpdates

section BeliefsAndAlgorithm1

/-- Approximate marginal association probability $b_A(a_k^{i,j,\tau} = 1)$ from Eq. (11):
$$b_A(a_k^{i,j,\tau} = 1) =
\frac{\overline{\mu}_{\mathcal{E}_k}^{i,j,\tau} \overline{\mu}_{\mathcal{T}_k}^{i,j,\tau}
\overline{\mu}_{\mathcal{M}_k}^{i,j,\tau}}{1 + \overline{\mu}_{\mathcal{E}_k}^{i,j,\tau}
\overline{\mu}_{\mathcal{T}_k}^{i,j,\tau} \overline{\mu}_{\mathcal{M}_k}^{i,j,\tau}}.$$ -/
@[expose, nolint defsWithUnderscore]
noncomputable def mpdaBelief {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    (μT μM : MPDAMessageVec X Y M) (idx : MPDAIndex X Y M) : ℝ :=
  let w := μE.target idx.1 idx.2.1 idx.2.2 * μT idx * μM idx
  w / (1 + w)

/-- Unfolding formula for `mpdaBelief`. -/
lemma mpdaBelief_def {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    (μT μM : MPDAMessageVec X Y M) (idx : MPDAIndex X Y M) :
    mpdaBelief μE μT μM idx =
      (μE.target idx.1 idx.2.1 idx.2.2 * μT idx * μM idx) /
        (1 + μE.target idx.1 idx.2.1 idx.2.2 * μT idx * μM idx) :=
  rfl

/-- For strictly positive messages $\boldsymbol{\mu}^{\mathcal{T}}, \boldsymbol{\mu}^{\mathcal{M}}
\in (0, +\infty)^t$, every approximate marginal association belief lies strictly in $(0, 1)$. -/
theorem mpdaBelief_mem_Ioo {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    {μT μM : MPDAMessageVec X Y M}
    (hμT : μT ∈ Metric.PosOrthant (MPDAIndex X Y M))
    (hμM : μM ∈ Metric.PosOrthant (MPDAIndex X Y M))
    (idx : MPDAIndex X Y M) :
    mpdaBelief μE μT μM idx ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [mpdaBelief_def, Set.mem_Ioo]
  have hw : 0 < μE.target idx.1 idx.2.1 idx.2.2 * μT idx * μM idx :=
    mul_pos (mul_pos (μE.targetPos idx.1 idx.2.1 idx.2.2) (hμT idx)) (hμM idx)
  have hden : 0 < 1 + μE.target idx.1 idx.2.1 idx.2.2 * μT idx * μM idx := by linarith
  refine ⟨div_pos hw hden, ?_⟩
  rw [div_lt_one hden]
  linarith

/-- Continuity of `mpdaBelief` on the product positive orthant. -/
theorem continuousOn_mpdaBelief {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    (idx : MPDAIndex X Y M) :
    ContinuousOn
      (fun p : MPDAMessageVec X Y M × MPDAMessageVec X Y M ↦ mpdaBelief μE p.1 p.2 idx)
      (Metric.PosOrthant (MPDAIndex X Y M) ×ˢ Metric.PosOrthant (MPDAIndex X Y M)) := by
  have hw : Continuous (fun p : MPDAMessageVec X Y M × MPDAMessageVec X Y M ↦
      μE.target idx.1 idx.2.1 idx.2.2 * p.1 idx * p.2 idx) :=
    (continuous_const.mul ((continuous_apply idx).comp continuous_fst)).mul
      ((continuous_apply idx).comp continuous_snd)
  refine hw.continuousOn.div (continuous_const.add hw).continuousOn fun p hp ↦ ?_
  rw [Set.mem_prod] at hp
  rcases hp with ⟨hT, hM⟩
  have hpos : 0 < μE.target idx.1 idx.2.1 idx.2.2 * p.1 idx * p.2 idx :=
    mul_pos (mul_pos (μE.targetPos idx.1 idx.2.1 idx.2.2) (hT idx)) (hM idx)
  linarith

/-- Continuity of `mpdaBelief` as a map on the subtype
`Metric.PosOrthant (MPDAIndex X Y M) × Metric.PosOrthant (MPDAIndex X Y M)`. -/
theorem continuous_mpdaBelief {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    (idx : MPDAIndex X Y M) :
    Continuous
      (fun p : Metric.PosOrthant (MPDAIndex X Y M) × Metric.PosOrthant (MPDAIndex X Y M) ↦
        mpdaBelief μE p.1.1 p.2.1 idx) :=
  (continuousOn_mpdaBelief μE idx).comp_continuous
    (continuous_subtype_val.prodMap continuous_subtype_val)
    fun p ↦ ⟨p.1.2, p.2.2⟩

/-- Coordinatewise $L_\infty$ distance $\|u - v\|_\infty = \sup_k |u_k - v_k|$ on real-valued
vectors indexed by `ι`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mpdaLinftyDist {ι : Type*} (u v : ι → ℝ) : ℝ :=
  ⨆ k, |u k - v k|

/-- Unfolding formula for `mpdaLinftyDist`. -/
lemma mpdaLinftyDist_def {ι : Type*} (u v : ι → ℝ) :
    mpdaLinftyDist u v = ⨆ k, |u k - v k| :=
  rfl

/-- Nonnegativity of `mpdaLinftyDist` on finite index types. -/
theorem mpdaLinftyDist_nonneg {ι : Type*} [Finite ι] (u v : ι → ℝ) :
    0 ≤ mpdaLinftyDist u v := by
  rw [mpdaLinftyDist_def]
  cases isEmpty_or_nonempty ι with
  | inl h =>
    simp
  | inr h =>
    obtain ⟨k₀⟩ := h
    exact le_trans (abs_nonneg _)
      (le_ciSup (f := fun k ↦ |u k - v k|) (Finite.bddAbove_range _) k₀)

/-- Bound characterization `mpdaLinftyDist u v ≤ r ↔ ∀ k, |u k - v k| ≤ r` for `0 ≤ r` on finite
index types. -/
theorem mpdaLinftyDist_le_iff {ι : Type*} [Finite ι] {u v : ι → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    mpdaLinftyDist u v ≤ r ↔ ∀ k, |u k - v k| ≤ r := by
  rw [mpdaLinftyDist_def]
  cases isEmpty_or_nonempty ι with
  | inl h =>
    simp [hr]
  | inr h =>
    exact ciSup_le_iff (Finite.bddAbove_range _)

/-- On finite index types `Fintype ι`, `mpdaLinftyDist u v` agrees with the standard sup-metric
`dist u v`. -/
theorem mpdaLinftyDist_eq_dist {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    mpdaLinftyDist u v = dist u v := by
  refine le_antisymm ?_ ?_
  · rw [mpdaLinftyDist_le_iff dist_nonneg]
    intro k
    simpa [Real.dist_eq] using dist_le_pi_dist u v k
  · rw [dist_pi_le_iff (mpdaLinftyDist_nonneg u v)]
    intro k
    simpa [Real.dist_eq] using (mpdaLinftyDist_le_iff (mpdaLinftyDist_nonneg u v)).mp le_rfl k

/-- Stepwise $L_\infty$ residual
$e^{(n)} = \|\boldsymbol{\mu}^{(n+1)} - \boldsymbol{\mu}^{(n)}\|_\infty$
used in the stopping criterion of Algorithm 1. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mpdaIterResidual {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    (μM₀ μT₀ : MPDAMessageVec X Y M) (n : ℕ) : ℝ :=
  mpdaLinftyDist (mpdaIterate μE μM₀ μT₀ (n + 1)) (mpdaIterate μE μM₀ μT₀ n)

/-- Unfolding formula for `mpdaIterResidual`. -/
lemma mpdaIterResidual_def {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    (μM₀ μT₀ : MPDAMessageVec X Y M) (n : ℕ) :
    mpdaIterResidual μE μM₀ μT₀ n =
      mpdaLinftyDist (mpdaIterate μE μM₀ μT₀ (n + 1)) (mpdaIterate μE μM₀ μT₀ n) :=
  rfl

/-- Nonnegativity of `mpdaIterResidual`. -/
theorem mpdaIterResidual_nonneg {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    (μM₀ μT₀ : MPDAMessageVec X Y M) (n : ℕ) :
    0 ≤ mpdaIterResidual μE μM₀ μT₀ n :=
  mpdaLinftyDist_nonneg _ _

/-- Whenever the synchronous BP iterates $\boldsymbol{\mu}^{(n)}$ converge to
$\boldsymbol{\mu}^*$, the Algorithm 1 residual
$\|\boldsymbol{\mu}^{(n+1)} - \boldsymbol{\mu}^{(n)}\|_\infty$ converges to $0$. -/
theorem tendsto_mpdaIterResidual_zero_of_tendsto {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    {μM₀ μT₀ : MPDAMessageVec X Y M} {z_star : MPDAIndex X Y M ⊕ MPDAIndex X Y M → ℝ}
    (hconv : Tendsto (mpdaIterate μE μM₀ μT₀) atTop (𝓝 z_star)) :
    Tendsto (mpdaIterResidual μE μM₀ μT₀) atTop (𝓝 0) := by
  have hshift : Tendsto (fun n ↦ mpdaIterate μE μM₀ μT₀ (n + 1)) atTop (𝓝 z_star) :=
    (tendsto_add_atTop_iff_nat 1).mpr hconv
  have hdist :
      Tendsto (fun n ↦ mpdaIterResidual μE μM₀ μT₀ n) atTop (𝓝 (dist z_star z_star)) := by
    simpa only [mpdaIterResidual_def, mpdaLinftyDist_eq_dist] using hshift.dist hconv
  simpa only [dist_self] using hdist

/-- Finite-step termination of Algorithm 1: for every convergence threshold
$\delta > 0$, there exists an iteration $N$ with $e^{(N)} \le \delta$. -/
theorem exists_mpdaAlg1_terminates {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    {μM₀ μT₀ : MPDAMessageVec X Y M} {z_star : MPDAIndex X Y M ⊕ MPDAIndex X Y M → ℝ}
    (hconv : Tendsto (mpdaIterate μE μM₀ μT₀) atTop (𝓝 z_star))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, mpdaIterResidual μE μM₀ μT₀ N ≤ δ := by
  have hlim := tendsto_mpdaIterResidual_zero_of_tendsto μE hconv
  have hev : ∀ᶠ n in atTop, mpdaIterResidual μE μM₀ μT₀ n < δ :=
    hlim.eventually (gt_mem_nhds hδ)
  obtain ⟨N, hN⟩ := hev.exists
  exact ⟨N, hN.le⟩

end BeliefsAndAlgorithm1

section TwoWayEquivAndLogMetric

/-- Pseudo-target equivalence $[\mathfrak{X}_k] \times [\mathfrak{M}_k] \simeq
[\mathfrak{X}_k \mathfrak{M}_k]$ treating each target--path pair $(i, \tau)$ as a single
pseudo-target (Section III.A). -/
@[expose, nolint defsWithUnderscore]
def mpdaPseudoTargetEquiv (X M : ℕ) : Fin X × Fin M ≃ Fin (X * M) :=
  finProdFinEquiv

/-- Structural index equivalence `MPDAIndex X Y M ≃ Fin (X * M) × Fin Y × Fin 1` identifying
MPDA message vectors with two-way DA message vectors for $\mathfrak{X}_k \mathfrak{M}_k$
pseudo-targets, $\mathfrak{Y}_k$ measurements, and $1$ path (Section III.A). -/
@[expose, nolint defsWithUnderscore]
def mpdaToTwoWayIndexEquiv (X Y M : ℕ) :
    MPDAIndex X Y M ≃ Fin (X * M) × Fin Y × Fin 1 where
  toFun idx := (mpdaPseudoTargetEquiv X M (idx.1, idx.2.2), idx.2.1, 0)
  invFun p :=
    ((mpdaPseudoTargetEquiv X M).symm p.1 |>.1, p.2.1, (mpdaPseudoTargetEquiv X M).symm p.1 |>.2)
  left_inv idx := by
    rcases idx with ⟨i, j, τ⟩
    simp
  right_inv p := by
    rcases p with ⟨q, j, z⟩
    have hz : (0 : Fin 1) = z := Subsingleton.elim _ _
    simp [hz]

/-- Forward evaluation of `mpdaToTwoWayIndexEquiv`. -/
@[simp]
lemma mpdaToTwoWayIndexEquiv_apply (X Y M : ℕ) (i : Fin X) (j : Fin Y) (τ : Fin M) :
    mpdaToTwoWayIndexEquiv X Y M (i, j, τ) = (mpdaPseudoTargetEquiv X M (i, τ), j, 0) :=
  rfl

/-- Single-path specialization ($\mathfrak{M}_k = 1$): MPDA indices reduce to standard two-way
target--measurement pairs `Fin X × Fin Y` (Section III.A). -/
@[expose, nolint defsWithUnderscore]
def mpdaSinglePathEquiv (X Y : ℕ) : MPDAIndex X Y 1 ≃ Fin X × Fin Y where
  toFun idx := (idx.1, idx.2.1)
  invFun p := (p.1, p.2, 0)
  left_inv idx := by
    rcases idx with ⟨i, j, τ⟩
    have hτ : (0 : Fin 1) = τ := Subsingleton.elim _ _
    simp [hτ]
  right_inv p := rfl

/-- Logarithmic distance $d(\boldsymbol{\mu}, \tilde{\boldsymbol{\mu}}) =
\max_{i,j,\tau} |\log(\overline{\mu}_{i,j,\tau} / \tilde{\overline{\mu}}_{i,j,\tau})|$
on the positive orthant (Eq. (12)), realized via Thompson's metric
`Metric.thompsonDist`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev mpdaLogDist {X Y M : ℕ} (μ μ' : MPDAMessageVec X Y M) : ℝ :=
  Metric.thompsonDist μ μ'

/-- Product logarithmic distance on combined message pairs
$(\boldsymbol{\mu}^{\mathcal{M}}, \boldsymbol{\mu}^{\mathcal{T}})$. -/
@[nolint defsWithUnderscore]
noncomputable abbrev mpdaProductLogDist {X Y M : ℕ}
    (z z' : MPDAIndex X Y M ⊕ MPDAIndex X Y M → ℝ) : ℝ :=
  Metric.thompsonDist z z'

/-- Explicit coordinate-maximum formula (Eq. (12)) for `mpdaLogDist` when the index set
is nonempty ($0 < X$, $0 < Y$, $0 < M$). -/
theorem mpdaLogDist_eq_sup'_abs_log {X Y M : ℕ} (hX : 0 < X) (hY : 0 < Y) (hM : 0 < M)
    {μ μ' : MPDAMessageVec X Y M}
    (hμ : μ ∈ Metric.PosOrthant (MPDAIndex X Y M))
    (hμ' : μ' ∈ Metric.PosOrthant (MPDAIndex X Y M)) :
    mpdaLogDist μ μ' =
      (Finset.univ : Finset (MPDAIndex X Y M)).sup'
        ⟨⟨⟨0, hX⟩, ⟨0, hY⟩, ⟨0, hM⟩⟩, Finset.mem_univ _⟩
        (fun idx ↦ |Real.log (μ idx / μ' idx)|) := by
  have : Nonempty (MPDAIndex X Y M) := ⟨⟨⟨0, hX⟩, ⟨0, hY⟩, ⟨0, hM⟩⟩⟩
  exact Metric.thompsonDist_eq_sup'_abs_log hμ hμ'

/-- Nonnegativity of `mpdaLogDist` on the positive orthant. -/
theorem mpdaLogDist_nonneg {X Y M : ℕ} {μ μ' : MPDAMessageVec X Y M}
    (hμ : μ ∈ Metric.PosOrthant (MPDAIndex X Y M))
    (hμ' : μ' ∈ Metric.PosOrthant (MPDAIndex X Y M)) :
    0 ≤ mpdaLogDist μ μ' :=
  Metric.thompsonDist_nonneg hμ hμ'

/-- Symmetry of `mpdaLogDist`. -/
theorem mpdaLogDist_comm {X Y M : ℕ} (μ μ' : MPDAMessageVec X Y M) :
    mpdaLogDist μ μ' = mpdaLogDist μ' μ :=
  Metric.thompsonDist_comm μ μ'

/-- Identity of indiscernibles for `mpdaLogDist` on the positive orthant. -/
theorem mpdaLogDist_eq_zero_iff {X Y M : ℕ} {μ μ' : MPDAMessageVec X Y M}
    (hμ : μ ∈ Metric.PosOrthant (MPDAIndex X Y M))
    (hμ' : μ' ∈ Metric.PosOrthant (MPDAIndex X Y M)) :
    mpdaLogDist μ μ' = 0 ↔ μ = μ' :=
  Metric.thompsonDist_eq_zero_iff hμ hμ'

/-- Triangle inequality for `mpdaLogDist` on the positive orthant. -/
theorem mpdaLogDist_triangle {X Y M : ℕ} {μ₁ μ₂ μ₃ : MPDAMessageVec X Y M}
    (hμ₁ : μ₁ ∈ Metric.PosOrthant (MPDAIndex X Y M))
    (hμ₂ : μ₂ ∈ Metric.PosOrthant (MPDAIndex X Y M))
    (hμ₃ : μ₃ ∈ Metric.PosOrthant (MPDAIndex X Y M)) :
    mpdaLogDist μ₁ μ₃ ≤ mpdaLogDist μ₁ μ₂ + mpdaLogDist μ₂ μ₃ :=
  Metric.thompsonDist_triangle hμ₁ hμ₂ hμ₃

/-- Decomposition of `mpdaProductLogDist` on combined message pairs `Sum.elim μM μT` as the
maximum of the component logarithmic distances. -/
theorem mpdaProductLogDist_sumElim {X Y M : ℕ}
    {μM μM' μT μT' : MPDAMessageVec X Y M}
    (hμM : μM ∈ Metric.PosOrthant (MPDAIndex X Y M))
    (hμM' : μM' ∈ Metric.PosOrthant (MPDAIndex X Y M))
    (hμT : μT ∈ Metric.PosOrthant (MPDAIndex X Y M))
    (hμT' : μT' ∈ Metric.PosOrthant (MPDAIndex X Y M)) :
    mpdaProductLogDist (Sum.elim μM μT) (Sum.elim μM' μT') =
      max (mpdaLogDist μM μM') (mpdaLogDist μT μT') :=
  Metric.thompsonDist_sumElim_eq_max hμM hμM' hμT hμT'

/-- Equivalence of convergence in the logarithmic metric `mpdaLogDist` and convergence in the
$L_\infty$ norm `mpdaLinftyDist` on the positive orthant (Section III.B). -/
theorem tendsto_mpdaLogDist_zero_iff_mpdaLinftyDist_zero {X Y M : ℕ}
    {α : Type*} {l : Filter α} {u : α → MPDAMessageVec X Y M}
    {u_star : MPDAMessageVec X Y M}
    (hu : ∀ᶠ a in l, u a ∈ Metric.PosOrthant (MPDAIndex X Y M))
    (hu_star : u_star ∈ Metric.PosOrthant (MPDAIndex X Y M)) :
    Tendsto (fun a ↦ mpdaLogDist (u a) u_star) l (𝓝 0) ↔
      Tendsto (fun a ↦ mpdaLinftyDist (u a) u_star) l (𝓝 0) := by
  have hlog :
      Tendsto u l (𝓝 u_star) ↔ Tendsto (fun a ↦ mpdaLogDist (u a) u_star) l (𝓝 0) := by
    rw [Metric.tendsto_thompsonDist_zero_iff hu_star]
    exact and_iff_right hu
  have hlinf :
      Tendsto u l (𝓝 u_star) ↔ Tendsto (fun a ↦ mpdaLinftyDist (u a) u_star) l (𝓝 0) := by
    simp_rw [mpdaLinftyDist_eq_dist]
    exact tendsto_iff_dist_tendsto_zero
  exact hlog.symm.trans hlinf

/-- Product-space equivalence of convergence in `mpdaProductLogDist` and convergence in
`mpdaLinftyDist` on the combined positive orthant. -/
theorem tendsto_mpdaProductLogDist_zero_iff_mpdaLinftyDist_zero {X Y M : ℕ}
    {α : Type*} {l : Filter α}
    {z : α → MPDAIndex X Y M ⊕ MPDAIndex X Y M → ℝ}
    {z_star : MPDAIndex X Y M ⊕ MPDAIndex X Y M → ℝ}
    (hz : ∀ᶠ a in l, z a ∈ Metric.PosOrthant (MPDAIndex X Y M ⊕ MPDAIndex X Y M))
    (hz_star : z_star ∈ Metric.PosOrthant (MPDAIndex X Y M ⊕ MPDAIndex X Y M)) :
    Tendsto (fun a ↦ mpdaProductLogDist (z a) z_star) l (𝓝 0) ↔
      Tendsto (fun a ↦ mpdaLinftyDist (z a) z_star) l (𝓝 0) := by
  have hlog :
      Tendsto z l (𝓝 z_star) ↔ Tendsto (fun a ↦ mpdaProductLogDist (z a) z_star) l (𝓝 0) := by
    rw [Metric.tendsto_thompsonDist_zero_iff hz_star]
    exact and_iff_right hz
  have hlinf :
      Tendsto z l (𝓝 z_star) ↔ Tendsto (fun a ↦ mpdaLinftyDist (z a) z_star) l (𝓝 0) := by
    simp_rw [mpdaLinftyDist_eq_dist]
    exact tendsto_iff_dist_tendsto_zero
  exact hlog.symm.trans hlinf

end TwoWayEquivAndLogMetric

end Papers.arxiv_2607_08521
