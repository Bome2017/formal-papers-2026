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

public import Papers.arxiv_2607_08521.Contraction

/-!
# Global Convergence of Synchronous MPDA Belief Propagation (`arXiv:2607.08521v2`)

Formalization of Section III.D (`Theorem 1`, and `Remark 1`) and Section
IV.A--B (Eq. (19)) of Kuilong Yang, Zengfu
Wang, and Hua Lan, *"On the Convergence of Belief Propagation for Multipath Data Association in
Target Tracking"* (`arXiv:2607.08521v2`, `MPDA_Kuilong2025.tex`):

1. **Degenerate dimension cases** (`lines 883--895`): when $X = 0$, $Y = 0$, or $M = 0$, the
   message space is a subsingleton; when $Y = 1$ or $X M = 1$, the synchronous BP updates stabilize
   in at most two iterations to a unique positive fixed point.
2. **Nondegenerate invariant compact box** ($Y \ge 2$ and $X M \ge 2$, `lines 894--1050`):
   explicit evidence extrema $\kappa_{m,\min}, \kappa_{m,\max}, \kappa_{c,\min}, \kappa_{c,\max},
   \kappa_{e,\max}$, two-step absorbing box bounds $[L_{\mathcal{M}}, U_{\mathcal{M}}]^t \times
   [L_{\mathcal{T}}, U_{\mathcal{T}}]^t$, positive invariance, and synchronous contraction with
   factor $\alpha_{\mathrm{sync}} \in [0, 1)$.
3. **Theorem 1** (`lines 864--1055`): global convergence of the synchronous BP
   iterates $\boldsymbol{\mu}^{(n)}$ from any positive initialization to a unique positive fixed
   point, together with logarithmic-metric convergence, convergence of approximate marginal
   association beliefs Eq. (11), and finite-step termination of Algorithm 1.
4. **Remark 1** (`lines 1060--1089`) & **OTHR Simulation Model**
   (Eq. (19), `lines 1112--1215`): exact equivalence to two-way
   data association when $M = 1$ and global convergence of inner BP iterations for the OTHR radar
   tracking evidence messages.

## Main declarations

- **Degenerate cases (`lines 883--895`)**:
  `Papers.arxiv_2607_08521.mpda_convergence_of_isEmpty`,
  `Papers.arxiv_2607_08521.mpdaTargetUpdate_of_meas_eq_one`,
  `Papers.arxiv_2607_08521.mpda_convergence_of_meas_eq_one`,
  `Papers.arxiv_2607_08521.mpdaMeasUpdate_of_target_mul_path_eq_one`,
  `Papers.arxiv_2607_08521.mpda_convergence_of_target_mul_path_eq_one`.
- **Evidence extrema and explicit invariant compact box (`lines 917--1010`)**:
  `Papers.arxiv_2607_08521.mpdaKappaMMin`, `Papers.arxiv_2607_08521.mpdaKappaMMax`,
  `Papers.arxiv_2607_08521.mpdaKappaCMin`, `Papers.arxiv_2607_08521.mpdaKappaCMax`,
  `Papers.arxiv_2607_08521.mpdaKappaEMax`, `Papers.arxiv_2607_08521.mpdaUpperT`,
  `Papers.arxiv_2607_08521.mpdaUpperM`, `Papers.arxiv_2607_08521.mpdaCoeffBoundM`,
  `Papers.arxiv_2607_08521.mpdaCoeffBoundT`, `Papers.arxiv_2607_08521.mpdaLowerT`,
  `Papers.arxiv_2607_08521.mpdaLowerM`, `Papers.arxiv_2607_08521.mpdaBoxT`,
  `Papers.arxiv_2607_08521.mpdaBoxM`, `Papers.arxiv_2607_08521.mpdaInvariantBox`,
  `Papers.arxiv_2607_08521.mpda_iterate_two_mem_invariantBox`,
  `Papers.arxiv_2607_08521.mpda_combinedUpdate_mapsTo_invariantBox`.
- **Synchronous contraction and Theorem 1 (`lines 864--1055`)**:
  `Papers.arxiv_2607_08521.mpdaSyncContractionFactor`,
  `Papers.arxiv_2607_08521.mpdaSyncContractionFactor_mem_Ico`,
  `Papers.arxiv_2607_08521.mpda_combinedUpdate_contraction_on_invariantBox`,
  `Papers.arxiv_2607_08521.mpda_bp_global_convergence`.
- **Remark 1 (`lines 1060--1089`) and OTHR simulation model (`lines 1112--1215`)**:
  `Papers.arxiv_2607_08521.twoWayAssocPotential`,
  `Papers.arxiv_2607_08521.twoWayTargetToMeasMsg`,
  `Papers.arxiv_2607_08521.twoWayMeasToTargetMsg`,
  `Papers.arxiv_2607_08521.mpdaBelief_eq_twoWayDA`,
  `Papers.arxiv_2607_08521.twoWayTargetToMeasMsg_update_eq`,
  `Papers.arxiv_2607_08521.twoWayMeasToTargetMsg_update_eq`,
  `Papers.arxiv_2607_08521.othrSurveillanceVolume`,
  `Papers.arxiv_2607_08521.othrSurveillanceVolume_pos`,
  `Papers.arxiv_2607_08521.mpdaSimulationEvidence`,
  `Papers.arxiv_2607_08521.mpda_simulation_bp_converges`.

## Source correspondence

`MPDA_Kuilong2025.tex` (Section III.D, lines 858--1089, and Section IV.A--B, lines 1112--1215):
- **Theorem 1 (Eq. (17), lines 864--1055)**:
  - Degenerate cases $X = 0 \lor Y = 0 \lor M = 0$, $Y = 1$, and $X M = 1$ (lines 883--895):
    `Papers.arxiv_2607_08521.mpda_convergence_of_isEmpty`,
    `Papers.arxiv_2607_08521.mpda_convergence_of_meas_eq_one`,
    `Papers.arxiv_2607_08521.mpda_convergence_of_target_mul_path_eq_one`.
  - Evidence extrema $\kappa_{m,\min}, \kappa_{m,\max}, \kappa_{c,\min}, \kappa_{c,\max},
    \kappa_{e,\max}$ (lines 917--935), bounds $U_{\mathcal{T}}, U_{\mathcal{M}},
    \bar{\kappa}^{\mathcal{M}}, \bar{\kappa}^{\mathcal{T}}, L_{\mathcal{T}}, L_{\mathcal{M}}$, and
    two-step absorption into $\hat{\Omega} = \Omega_{\mathcal{M}} \times \Omega_{\mathcal{T}}$
    (lines 947--1010): `Papers.arxiv_2607_08521.mpdaInvariantBox`,
    `Papers.arxiv_2607_08521.mpda_iterate_two_mem_invariantBox`,
    `Papers.arxiv_2607_08521.mpda_combinedUpdate_mapsTo_invariantBox`.
  - Synchronous contraction factor $\alpha_{\mathrm{sync}}$ (lines 1021--1040) and global
    convergence theorem: `Papers.arxiv_2607_08521.mpdaSyncContractionFactor`,
    `Papers.arxiv_2607_08521.mpda_bp_global_convergence`.
- **Remark 1 (`lines 1060--1089`)**:
  - Reduction of MPDA beliefs Eq. (11) and BP updates to two-way DA when $M = 1$:
    `Papers.arxiv_2607_08521.twoWayAssocPotential`,
    `Papers.arxiv_2607_08521.mpdaBelief_eq_twoWayDA`,
    `Papers.arxiv_2607_08521.twoWayTargetToMeasMsg_update_eq`,
    `Papers.arxiv_2607_08521.twoWayMeasToTargetMsg_update_eq`.
- **Section IV.A--B (Eq. (19), `lines 1136--1202`)**:
  - OTHR surveillance volume $V_k = 500 \times 0.24 \times 0.273$ and fixed simulation evidence
    messages $\overline{\mu}_{\mathcal{E}_k}^{i,j,\tau} = p_d^\tau \ell_{\tau,k}^{i,j} /
    (\lambda V_k)$, $\overline{\mu}_{\mathcal{E}_k}^{i,0,\tau} = 1 - p_d^\tau$,
    $\overline{\mu}_{\mathcal{E}_k}^{0,j} = 1 / V_k$:
    `Papers.arxiv_2607_08521.othrSurveillanceVolume`,
    `Papers.arxiv_2607_08521.mpdaSimulationEvidence`,
    `Papers.arxiv_2607_08521.mpda_simulation_bp_converges`.

## Formalization Notes

None.
-/

public section

open Filter Topology
open scoped BigOperators

namespace Papers.arxiv_2607_08521

section DegenerateCases

/-- When `MPDAIndex X Y M` is empty ($X = 0$, $Y = 0$, or $M = 0$), the combined message space is
a subsingleton, `Sum.elim 1 1` is the unique positive fixed point, and every iterate equals it. -/
theorem mpda_convergence_of_isEmpty {X Y M : ℕ} [IsEmpty (MPDAIndex X Y M)]
    (μE : MPDAEvidenceMessages X Y M) :
    ∃! z_star ∈ Metric.PosOrthant (MPDAIndex X Y M ⊕ MPDAIndex X Y M),
      mpdaCombinedUpdate μE z_star = z_star ∧
      ∀ {μM₀ μT₀ : MPDAMessageVec X Y M},
        μM₀ ∈ Metric.PosOrthant (MPDAIndex X Y M) →
        μT₀ ∈ Metric.PosOrthant (MPDAIndex X Y M) →
        Tendsto (mpdaIterate μE μM₀ μT₀) atTop (𝓝 z_star) := by
  have : IsEmpty (MPDAIndex X Y M ⊕ MPDAIndex X Y M) := instIsEmptySum
  let z₁ : MPDAIndex X Y M ⊕ MPDAIndex X Y M → ℝ :=
    Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
  have hsub : ∀ z w : MPDAIndex X Y M ⊕ MPDAIndex X Y M → ℝ, z = w :=
    fun _ _ ↦ funext fun k ↦ isEmptyElim k
  refine ⟨z₁, ⟨fun k ↦ isEmptyElim k, hsub _ _, fun {μM₀ μT₀} _ _ ↦ ?_⟩, fun y _ ↦ hsub y z₁⟩
  rw [show mpdaIterate μE μM₀ μT₀ = fun _ ↦ z₁ from funext fun _ ↦ hsub _ _]
  exact tendsto_const_nhds

/-- When $Y = 1$, the sum over $j_1 \neq j$ in Eq. (9) is empty, so
`mpdaTargetUpdate μE μM (i, j, τ) = 1 / μE.missed i τ` is constant (`lines 883--888`). -/
theorem mpdaTargetUpdate_of_meas_eq_one {X M : ℕ} (μE : MPDAEvidenceMessages X 1 M)
    (μM : MPDAMessageVec X 1 M) (i : Fin X) (j : Fin 1) (τ : Fin M) :
    mpdaTargetUpdate μE μM (i, j, τ) = 1 / μE.missed i τ := by
  rw [mpdaTargetUpdate_apply]
  have herase : (Finset.univ.erase j : Finset (Fin 1)) = ∅ := by
    ext j₁
    simp [Subsingleton.elim j₁ j]
  rw [herase]
  simp

/-- Two-step stabilization and global convergence when $Y = 1$ (`lines 883--891`). -/
theorem mpda_convergence_of_meas_eq_one {X M : ℕ} (μE : MPDAEvidenceMessages X 1 M) :
    ∃! z_star ∈ Metric.PosOrthant (MPDAIndex X 1 M ⊕ MPDAIndex X 1 M),
      mpdaCombinedUpdate μE z_star = z_star ∧
      (∀ y, mpdaCombinedUpdate μE y = y → y = z_star) ∧
      ∀ {μM₀ μT₀ : MPDAMessageVec X 1 M},
        μM₀ ∈ Metric.PosOrthant (MPDAIndex X 1 M) →
        μT₀ ∈ Metric.PosOrthant (MPDAIndex X 1 M) →
        (∀ n : ℕ, 2 ≤ n → mpdaIterate μE μM₀ μT₀ n = z_star) ∧
        Tendsto (mpdaIterate μE μM₀ μT₀) atTop (𝓝 z_star) := by
  let z₁ : MPDAIndex X 1 M ⊕ MPDAIndex X 1 M → ℝ :=
    Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
  have htwo_const : ∀ z w : MPDAIndex X 1 M ⊕ MPDAIndex X 1 M → ℝ,
      mpdaCombinedUpdate μE (mpdaCombinedUpdate μE z) =
        mpdaCombinedUpdate μE (mpdaCombinedUpdate μE w) := by
    intro z w
    ext (⟨i, j, τ⟩ | ⟨i, j, τ⟩)
    · simp only [mpdaCombinedUpdate_inl, mpdaCombinedUpdate_inr]
      congr 1
      ext ⟨i₁, j₁, τ₁⟩
      rw [mpdaTargetUpdate_of_meas_eq_one, mpdaTargetUpdate_of_meas_eq_one]
    · simp only [mpdaCombinedUpdate_inr]
      rw [mpdaTargetUpdate_of_meas_eq_one, mpdaTargetUpdate_of_meas_eq_one]
  set z_star := mpdaCombinedUpdate μE (mpdaCombinedUpdate μE z₁)
  have hz_pos : z_star ∈ Metric.PosOrthant (MPDAIndex X 1 M ⊕ MPDAIndex X 1 M) :=
    mpdaCombinedUpdate_mem_posOrthant μE
      (mpdaCombinedUpdate_mem_posOrthant μE
        (Metric.sumElim_mem_posOrthant_iff.mpr ⟨fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one⟩))
  have hz_fix : mpdaCombinedUpdate μE z_star = z_star :=
    htwo_const (mpdaCombinedUpdate μE z₁) z₁
  have hz_uniq : ∀ y, mpdaCombinedUpdate μE y = y → y = z_star := by
    intro y hy
    rw [← hy, ← hy]
    exact htwo_const y z₁
  refine ⟨z_star, ⟨hz_pos, hz_fix, hz_uniq, ?_⟩, fun y ⟨_, hy_fix, _⟩ ↦ hz_uniq y hy_fix⟩
  intro μM₀ μT₀ _ _
  have hstab : ∀ n : ℕ, 2 ≤ n → mpdaIterate μE μM₀ μT₀ n = z_star := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction k with
    | zero =>
      simp only [Nat.add_zero, mpdaIterate_def, Function.iterate_succ_apply',
        Function.iterate_zero_apply]
      exact htwo_const (Sum.elim μM₀ μT₀) z₁
    | succ k ih =>
      rw [show 2 + (k + 1) = (2 + k) + 1 by omega, mpdaIterate_succ, ih (by omega), hz_fix]
  refine ⟨hstab, tendsto_atTop_of_eventually_const (i₀ := 2) hstab⟩

/-- When $X = 1$ and $M = 1$, the sum over $(i_1, \tau_1) \neq (i, \tau)$ in Eq. (10) is
empty, so `mpdaMeasUpdate μE μT (i, j, τ) = 1 / μE.clutter j` is constant (`lines 891--893`). -/
theorem mpdaMeasUpdate_of_target_mul_path_eq_one {Y : ℕ} (μE : MPDAEvidenceMessages 1 Y 1)
    (μT : MPDAMessageVec 1 Y 1) (i : Fin 1) (j : Fin Y) (τ : Fin 1) :
    mpdaMeasUpdate μE μT (i, j, τ) = 1 / μE.clutter j := by
  rw [mpdaMeasUpdate_apply]
  have herase : (Finset.univ.erase (i, τ) : Finset (Fin 1 × Fin 1)) = ∅ := by
    ext p
    simp [Subsingleton.elim p (i, τ)]
  rw [herase]
  simp

/-- Two-step stabilization and global convergence when $X M = 1$ (`lines 891--893`). -/
theorem mpda_convergence_of_target_mul_path_eq_one {X Y M : ℕ} (hXM : X * M = 1)
    (μE : MPDAEvidenceMessages X Y M) :
    ∃! z_star ∈ Metric.PosOrthant (MPDAIndex X Y M ⊕ MPDAIndex X Y M),
      mpdaCombinedUpdate μE z_star = z_star ∧
      (∀ y, mpdaCombinedUpdate μE y = y → y = z_star) ∧
      ∀ {μM₀ μT₀ : MPDAMessageVec X Y M},
        μM₀ ∈ Metric.PosOrthant (MPDAIndex X Y M) →
        μT₀ ∈ Metric.PosOrthant (MPDAIndex X Y M) →
        (∀ n : ℕ, 2 ≤ n → mpdaIterate μE μM₀ μT₀ n = z_star) ∧
        Tendsto (mpdaIterate μE μM₀ μT₀) atTop (𝓝 z_star) := by
  have hX1 : X = 1 := by rcases X with _ | _ | X <;> rcases M with _ | _ | M <;> simp_all
  have hM1 : M = 1 := by rcases X with _ | _ | X <;> rcases M with _ | _ | M <;> simp_all
  subst hX1 hM1
  let z₁ : MPDAIndex 1 Y 1 ⊕ MPDAIndex 1 Y 1 → ℝ :=
    Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
  have htwo_const : ∀ z w : MPDAIndex 1 Y 1 ⊕ MPDAIndex 1 Y 1 → ℝ,
      mpdaCombinedUpdate μE (mpdaCombinedUpdate μE z) =
        mpdaCombinedUpdate μE (mpdaCombinedUpdate μE w) := by
    intro z w
    ext (⟨i, j, τ⟩ | ⟨i, j, τ⟩)
    · simp only [mpdaCombinedUpdate_inl]
      rw [mpdaMeasUpdate_of_target_mul_path_eq_one, mpdaMeasUpdate_of_target_mul_path_eq_one]
    · simp only [mpdaCombinedUpdate_inr, mpdaCombinedUpdate_inl]
      congr 1
      ext ⟨i₁, j₁, τ₁⟩
      rw [mpdaMeasUpdate_of_target_mul_path_eq_one, mpdaMeasUpdate_of_target_mul_path_eq_one]
  set z_star := mpdaCombinedUpdate μE (mpdaCombinedUpdate μE z₁)
  have hz_pos : z_star ∈ Metric.PosOrthant (MPDAIndex 1 Y 1 ⊕ MPDAIndex 1 Y 1) :=
    mpdaCombinedUpdate_mem_posOrthant μE
      (mpdaCombinedUpdate_mem_posOrthant μE
        (Metric.sumElim_mem_posOrthant_iff.mpr ⟨fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one⟩))
  have hz_fix : mpdaCombinedUpdate μE z_star = z_star :=
    htwo_const (mpdaCombinedUpdate μE z₁) z₁
  have hz_uniq : ∀ y, mpdaCombinedUpdate μE y = y → y = z_star := by
    intro y hy
    rw [← hy, ← hy]
    exact htwo_const y z₁
  refine ⟨z_star, ⟨hz_pos, hz_fix, hz_uniq, ?_⟩, fun y ⟨_, hy_fix, _⟩ ↦ hz_uniq y hy_fix⟩
  intro μM₀ μT₀ _ _
  have hstab : ∀ n : ℕ, 2 ≤ n → mpdaIterate μE μM₀ μT₀ n = z_star := by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction k with
    | zero =>
      simp only [Nat.add_zero, mpdaIterate_def, Function.iterate_succ_apply',
        Function.iterate_zero_apply]
      exact htwo_const (Sum.elim μM₀ μT₀) z₁
    | succ k ih =>
      rw [show 2 + (k + 1) = (2 + k) + 1 by omega, mpdaIterate_succ, ih (by omega), hz_fix]
  refine ⟨hstab, tendsto_atTop_of_eventually_const (i₀ := 2) hstab⟩

end DegenerateCases

section InvariantCompactBox

/-- Minimum missed-detection evidence $\kappa_{m,\min} = \min_{i,\tau}
\overline{\mu}_{\mathcal{E}}^{i,0,\tau}$ (`line 920`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def mpdaKappaMMin {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M) : ℝ :=
  ⨅ p : Fin X × Fin M, μE.missed p.1 p.2

lemma mpdaKappaMMin_def {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M) :
    mpdaKappaMMin μE = ⨅ p : Fin X × Fin M, μE.missed p.1 p.2 :=
  rfl

/-- Maximum missed-detection evidence $\kappa_{m,\max} = \max_{i,\tau}
\overline{\mu}_{\mathcal{E}}^{i,0,\tau}$ (`line 923`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def mpdaKappaMMax {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M) : ℝ :=
  ⨆ p : Fin X × Fin M, μE.missed p.1 p.2

lemma mpdaKappaMMax_def {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M) :
    mpdaKappaMMax μE = ⨆ p : Fin X × Fin M, μE.missed p.1 p.2 :=
  rfl

/-- Minimum clutter evidence $\kappa_{c,\min} = \min_j \overline{\mu}_{\mathcal{E}}^{0,j}$
(`line 926`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def mpdaKappaCMin {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M) : ℝ :=
  ⨅ j : Fin Y, μE.clutter j

lemma mpdaKappaCMin_def {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M) :
    mpdaKappaCMin μE = ⨅ j : Fin Y, μE.clutter j :=
  rfl

/-- Maximum clutter evidence $\kappa_{c,\max} = \max_j \overline{\mu}_{\mathcal{E}}^{0,j}$
(`line 929`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def mpdaKappaCMax {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M) : ℝ :=
  ⨆ j : Fin Y, μE.clutter j

lemma mpdaKappaCMax_def {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M) :
    mpdaKappaCMax μE = ⨆ j : Fin Y, μE.clutter j :=
  rfl

/-- Maximum target-association evidence $\kappa_{e,\max} = \max_{i,j,\tau}
\overline{\mu}_{\mathcal{E}}^{i,j,\tau}$ (`line 932`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def mpdaKappaEMax {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M) : ℝ :=
  ⨆ idx : MPDAIndex X Y M, μE.target idx.1 idx.2.1 idx.2.2

lemma mpdaKappaEMax_def {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M) :
    mpdaKappaEMax μE = ⨆ idx : MPDAIndex X Y M, μE.target idx.1 idx.2.1 idx.2.2 :=
  rfl

theorem mpdaKappaMMin_pos {X Y M : ℕ} (hX : 0 < X) (hM : 0 < M)
    (μE : MPDAEvidenceMessages X Y M) : 0 < mpdaKappaMMin μE := by
  have _ : Nonempty (Fin X × Fin M) := ⟨⟨⟨0, hX⟩, ⟨0, hM⟩⟩⟩
  obtain ⟨p₀, hp₀⟩ := Finite.exists_min fun p : Fin X × Fin M ↦ μE.missed p.1 p.2
  rw [mpdaKappaMMin_def]
  exact lt_of_lt_of_le (μE.missedPos p₀.1 p₀.2) (le_ciInf hp₀)

theorem mpdaKappaMMin_le {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M) (i : Fin X) (τ : Fin M) :
    mpdaKappaMMin μE ≤ μE.missed i τ :=
  ciInf_le (f := fun p : Fin X × Fin M ↦ μE.missed p.1 p.2) (Finite.bddBelow_range _) (i, τ)

theorem le_mpdaKappaMMax {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M) (i : Fin X) (τ : Fin M) :
    μE.missed i τ ≤ mpdaKappaMMax μE :=
  le_ciSup (f := fun p : Fin X × Fin M ↦ μE.missed p.1 p.2) (Finite.bddAbove_range _) (i, τ)

theorem mpdaKappaCMin_pos {X Y M : ℕ} (hY : 0 < Y) (μE : MPDAEvidenceMessages X Y M) :
    0 < mpdaKappaCMin μE := by
  have _ : Nonempty (Fin Y) := ⟨⟨0, hY⟩⟩
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min μE.clutter
  rw [mpdaKappaCMin_def]
  exact lt_of_lt_of_le (μE.clutterPos j₀) (le_ciInf hj₀)

theorem mpdaKappaCMin_le {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M) (j : Fin Y) :
    mpdaKappaCMin μE ≤ μE.clutter j :=
  ciInf_le (Finite.bddBelow_range _) j

theorem le_mpdaKappaCMax {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M) (j : Fin Y) :
    μE.clutter j ≤ mpdaKappaCMax μE :=
  le_ciSup (Finite.bddAbove_range _) j

theorem mpdaKappaEMax_pos {X Y M : ℕ} (hX : 0 < X) (hY : 0 < Y) (hM : 0 < M)
    (μE : MPDAEvidenceMessages X Y M) : 0 < mpdaKappaEMax μE := by
  let idx₀ : MPDAIndex X Y M := ⟨⟨0, hX⟩, ⟨0, hY⟩, ⟨0, hM⟩⟩
  rw [mpdaKappaEMax_def]
  exact lt_of_lt_of_le (μE.targetPos idx₀.1 idx₀.2.1 idx₀.2.2)
    (le_ciSup (f := fun idx : MPDAIndex X Y M ↦ μE.target idx.1 idx.2.1 idx.2.2)
      (Finite.bddAbove_range _) idx₀)

theorem le_mpdaKappaEMax {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M)
    (i : Fin X) (j : Fin Y) (τ : Fin M) :
    μE.target i j τ ≤ mpdaKappaEMax μE :=
  le_ciSup (f := fun idx : MPDAIndex X Y M ↦ μE.target idx.1 idx.2.1 idx.2.2)
    (Finite.bddAbove_range _) (i, j, τ)

/-- Upper box bound $U_{\mathcal{T}} = 1 / \kappa_{m,\min}$ (`line 949`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def mpdaUpperT {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M) : ℝ :=
  1 / mpdaKappaMMin μE

lemma mpdaUpperT_def {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M) :
    mpdaUpperT μE = 1 / mpdaKappaMMin μE :=
  rfl

/-- Upper box bound $U_{\mathcal{M}} = 1 / \kappa_{c,\min}$ (`line 953`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def mpdaUpperM {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M) : ℝ :=
  1 / mpdaKappaCMin μE

lemma mpdaUpperM_def {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M) :
    mpdaUpperM μE = 1 / mpdaKappaCMin μE :=
  rfl

/-- Upper bound $\bar{\kappa}^{\mathcal{M}} = (\mathfrak{Y}_k - 1) \kappa_{e,\max}
U_{\mathcal{M}} / \kappa_{m,\min}$ (`line 967`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def mpdaCoeffBoundM {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M) : ℝ :=
  ((Y - 1 : ℕ) : ℝ) * mpdaKappaEMax μE * mpdaUpperM μE / mpdaKappaMMin μE

lemma mpdaCoeffBoundM_def {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M) :
    mpdaCoeffBoundM μE =
      ((Y - 1 : ℕ) : ℝ) * mpdaKappaEMax μE * mpdaUpperM μE / mpdaKappaMMin μE :=
  rfl

/-- Upper bound $\bar{\kappa}^{\mathcal{T}} = (\mathfrak{X}_k \mathfrak{M}_k - 1)
\kappa_{e,\max} U_{\mathcal{T}} / \kappa_{c,\min}$ (`line 985`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def mpdaCoeffBoundT {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M) : ℝ :=
  ((X * M - 1 : ℕ) : ℝ) * mpdaKappaEMax μE * mpdaUpperT μE / mpdaKappaCMin μE

lemma mpdaCoeffBoundT_def {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M) :
    mpdaCoeffBoundT μE =
      ((X * M - 1 : ℕ) : ℝ) * mpdaKappaEMax μE * mpdaUpperT μE / mpdaKappaCMin μE :=
  rfl

/-- Lower box bound $L_{\mathcal{T}} = 1 / (\kappa_{m,\max} (1 + \bar{\kappa}^{\mathcal{M}}))$
(`line 973`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def mpdaLowerT {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M) : ℝ :=
  1 / (mpdaKappaMMax μE * (1 + mpdaCoeffBoundM μE))

lemma mpdaLowerT_def {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M) :
    mpdaLowerT μE = 1 / (mpdaKappaMMax μE * (1 + mpdaCoeffBoundM μE)) :=
  rfl

/-- Lower box bound $L_{\mathcal{M}} = 1 / (\kappa_{c,\max} (1 + \bar{\kappa}^{\mathcal{T}}))$
(`line 991`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def mpdaLowerM {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M) : ℝ :=
  1 / (mpdaKappaCMax μE * (1 + mpdaCoeffBoundT μE))

lemma mpdaLowerM_def {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M) :
    mpdaLowerM μE = 1 / (mpdaKappaCMax μE * (1 + mpdaCoeffBoundT μE)) :=
  rfl

/-- Strict positivity and strict ordering $0 < L_{\mathcal{T}} < U_{\mathcal{T}}$ when
$2 \le Y$ and $2 \le X M$. -/
theorem mpdaLowerT_pos_and_lt_upperT {X Y M : ℕ} (hY : 2 ≤ Y) (hXM : 2 ≤ X * M)
    (μE : MPDAEvidenceMessages X Y M) :
    0 < mpdaLowerT μE ∧ mpdaLowerT μE < mpdaUpperT μE := by
  have hY0 : 0 < Y := by omega
  have hXM0 : 0 < X * M := by omega
  have hX0 : 0 < X := Nat.pos_of_mul_pos_right hXM0
  have hM0 : 0 < M := Nat.pos_of_mul_pos_left hXM0
  have hm_min : 0 < mpdaKappaMMin μE := mpdaKappaMMin_pos hX0 hM0 μE
  have hm_le : mpdaKappaMMin μE ≤ mpdaKappaMMax μE :=
    (mpdaKappaMMin_le μE ⟨0, hX0⟩ ⟨0, hM0⟩).trans (le_mpdaKappaMMax μE ⟨0, hX0⟩ ⟨0, hM0⟩)
  have hc_min : 0 < mpdaKappaCMin μE := mpdaKappaCMin_pos hY0 μE
  have he_max : 0 < mpdaKappaEMax μE := mpdaKappaEMax_pos hX0 hY0 hM0 μE
  have hY1 : (1 : ℝ) ≤ ((Y - 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hbound_pos : 0 < mpdaCoeffBoundM μE := by
    rw [mpdaCoeffBoundM_def, mpdaUpperM_def]
    positivity
  have hden_lt : mpdaKappaMMin μE < mpdaKappaMMax μE * (1 + mpdaCoeffBoundM μE) := by nlinarith
  rw [mpdaLowerT_def, mpdaUpperT_def]
  exact ⟨one_div_pos.mpr (hm_min.trans hden_lt), one_div_lt_one_div_of_lt hm_min hden_lt⟩

/-- Strict positivity and strict ordering $0 < L_{\mathcal{M}} < U_{\mathcal{M}}$ when
$2 \le Y$ and $2 \le X M$. -/
theorem mpdaLowerM_pos_and_lt_upperM {X Y M : ℕ} (hY : 2 ≤ Y) (hXM : 2 ≤ X * M)
    (μE : MPDAEvidenceMessages X Y M) :
    0 < mpdaLowerM μE ∧ mpdaLowerM μE < mpdaUpperM μE := by
  have hY0 : 0 < Y := by omega
  have hXM0 : 0 < X * M := by omega
  have hX0 : 0 < X := Nat.pos_of_mul_pos_right hXM0
  have hM0 : 0 < M := Nat.pos_of_mul_pos_left hXM0
  have hc_min : 0 < mpdaKappaCMin μE := mpdaKappaCMin_pos hY0 μE
  have hc_le : mpdaKappaCMin μE ≤ mpdaKappaCMax μE :=
    (mpdaKappaCMin_le μE ⟨0, hY0⟩).trans (le_mpdaKappaCMax μE ⟨0, hY0⟩)
  have hm_min : 0 < mpdaKappaMMin μE := mpdaKappaMMin_pos hX0 hM0 μE
  have he_max : 0 < mpdaKappaEMax μE := mpdaKappaEMax_pos hX0 hY0 hM0 μE
  have hXM1 : (1 : ℝ) ≤ ((X * M - 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
  have hbound_pos : 0 < mpdaCoeffBoundT μE := by
    rw [mpdaCoeffBoundT_def, mpdaUpperT_def]
    positivity
  have hden_lt : mpdaKappaCMin μE < mpdaKappaCMax μE * (1 + mpdaCoeffBoundT μE) := by nlinarith
  rw [mpdaLowerM_def, mpdaUpperM_def]
  exact ⟨one_div_pos.mpr (hc_min.trans hden_lt), one_div_lt_one_div_of_lt hc_min hden_lt⟩

/-- Compact coordinate box $\Omega_{\mathcal{T}} = [L_{\mathcal{T}}, U_{\mathcal{T}}]^t$
(`line 978`). -/
@[nolint defsWithUnderscore]
noncomputable abbrev mpdaBoxT {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M) :
    Set (MPDAMessageVec X Y M) :=
  mpdaMessageBox X Y M (mpdaLowerT μE) (mpdaUpperT μE)

/-- Compact coordinate box $\Omega_{\mathcal{M}} = [L_{\mathcal{M}}, U_{\mathcal{M}}]^t$
(`line 996`). -/
@[nolint defsWithUnderscore]
noncomputable abbrev mpdaBoxM {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M) :
    Set (MPDAMessageVec X Y M) :=
  mpdaMessageBox X Y M (mpdaLowerM μE) (mpdaUpperM μE)

/-- Positively invariant product box $\hat{\Omega} = \Omega_{\mathcal{M}} \times
\Omega_{\mathcal{T}}$ (`line 1006`). -/
@[nolint defsWithUnderscore]
noncomputable abbrev mpdaInvariantBox {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M) :
    Set (MPDAIndex X Y M ⊕ MPDAIndex X Y M → ℝ) :=
  Metric.sumElimBox (mpdaBoxM μE) (mpdaBoxT μE)

private lemma mpdaTargetFracCoeff_le_coeffBoundM {X Y M : ℕ} (hX : 0 < X) (hM : 0 < M)
    (μE : MPDAEvidenceMessages X Y M) {μM : MPDAMessageVec X Y M}
    (hμM_nonneg : ∀ k, 0 ≤ μM k) (hμM_le : ∀ k, μM k ≤ mpdaUpperM μE)
    (i : Fin X) (j : Fin Y) (τ : Fin M) :
    mpdaTargetFracCoeff μE μM (i, j, τ) ≤ mpdaCoeffBoundM μE := by
  have hm_min : 0 < mpdaKappaMMin μE := mpdaKappaMMin_pos hX hM μE
  have hsum_nonneg : 0 ≤ ∑ j₁ ∈ Finset.univ.erase j, μE.target i j₁ τ * μM (i, j₁, τ) :=
    Finset.sum_nonneg fun j₁ _ ↦ mul_nonneg (μE.targetPos i j₁ τ).le (hμM_nonneg _)
  have hsum_le :
      (∑ j₁ ∈ Finset.univ.erase j, μE.target i j₁ τ * μM (i, j₁, τ)) ≤
        ((Y - 1 : ℕ) : ℝ) * (mpdaKappaEMax μE * mpdaUpperM μE) := by
    calc
      (∑ j₁ ∈ Finset.univ.erase j, μE.target i j₁ τ * μM (i, j₁, τ))
          ≤ ∑ _j₁ ∈ Finset.univ.erase j, mpdaKappaEMax μE * mpdaUpperM μE :=
        Finset.sum_le_sum fun j₁ _ ↦
          mul_le_mul (le_mpdaKappaEMax μE i j₁ τ) (hμM_le _) (hμM_nonneg _)
            ((μE.targetPos i j₁ τ).le.trans (le_mpdaKappaEMax μE i j₁ τ))
      _ = ((Finset.univ.erase j).card : ℝ) * (mpdaKappaEMax μE * mpdaUpperM μE) := by simp
      _ = ((Y - 1 : ℕ) : ℝ) * (mpdaKappaEMax μE * mpdaUpperM μE) := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
  rw [mpdaTargetFracCoeff_apply, mpdaCoeffBoundM_def]
  calc
    1 / μE.missed i τ * ∑ j₁ ∈ Finset.univ.erase j, μE.target i j₁ τ * μM (i, j₁, τ)
        ≤ 1 / mpdaKappaMMin μE *
            (((Y - 1 : ℕ) : ℝ) * (mpdaKappaEMax μE * mpdaUpperM μE)) :=
      mul_le_mul (one_div_le_one_div_of_le hm_min (mpdaKappaMMin_le μE i τ)) hsum_le hsum_nonneg
        (one_div_nonneg.mpr hm_min.le)
    _ = ((Y - 1 : ℕ) : ℝ) * mpdaKappaEMax μE * mpdaUpperM μE / mpdaKappaMMin μE := by ring

private lemma mpdaMeasFracCoeff_le_coeffBoundT {X Y M : ℕ} (hY : 0 < Y)
    (μE : MPDAEvidenceMessages X Y M) {μT : MPDAMessageVec X Y M}
    (hμT_nonneg : ∀ k, 0 ≤ μT k) (hμT_le : ∀ k, μT k ≤ mpdaUpperT μE)
    (i : Fin X) (j : Fin Y) (τ : Fin M) :
    mpdaMeasFracCoeff μE μT (i, j, τ) ≤ mpdaCoeffBoundT μE := by
  have hc_min : 0 < mpdaKappaCMin μE := mpdaKappaCMin_pos hY μE
  have hsum_nonneg :
      0 ≤ ∑ p ∈ Finset.univ.erase (i, τ), μE.target p.1 j p.2 * μT (p.1, j, p.2) :=
    Finset.sum_nonneg fun p _ ↦ mul_nonneg (μE.targetPos p.1 j p.2).le (hμT_nonneg _)
  have hsum_le :
      (∑ p ∈ Finset.univ.erase (i, τ), μE.target p.1 j p.2 * μT (p.1, j, p.2)) ≤
        ((X * M - 1 : ℕ) : ℝ) * (mpdaKappaEMax μE * mpdaUpperT μE) := by
    calc
      (∑ p ∈ Finset.univ.erase (i, τ), μE.target p.1 j p.2 * μT (p.1, j, p.2))
          ≤ ∑ _p ∈ Finset.univ.erase (i, τ), mpdaKappaEMax μE * mpdaUpperT μE :=
        Finset.sum_le_sum fun p _ ↦
          mul_le_mul (le_mpdaKappaEMax μE p.1 j p.2) (hμT_le _) (hμT_nonneg _)
            ((μE.targetPos p.1 j p.2).le.trans (le_mpdaKappaEMax μE p.1 j p.2))
      _ = ((Finset.univ.erase (i, τ)).card : ℝ) * (mpdaKappaEMax μE * mpdaUpperT μE) := by simp
      _ = ((X * M - 1 : ℕ) : ℝ) * (mpdaKappaEMax μE * mpdaUpperT μE) := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ (i, τ))]
  rw [mpdaMeasFracCoeff_apply, mpdaCoeffBoundT_def]
  calc
    1 / μE.clutter j * ∑ p ∈ Finset.univ.erase (i, τ), μE.target p.1 j p.2 * μT (p.1, j, p.2)
        ≤ 1 / mpdaKappaCMin μE *
            (((X * M - 1 : ℕ) : ℝ) * (mpdaKappaEMax μE * mpdaUpperT μE)) :=
      mul_le_mul (one_div_le_one_div_of_le hc_min (mpdaKappaCMin_le μE j)) hsum_le hsum_nonneg
        (one_div_nonneg.mpr hc_min.le)
    _ = ((X * M - 1 : ℕ) : ℝ) * mpdaKappaEMax μE * mpdaUpperT μE / mpdaKappaCMin μE := by ring

private lemma mpdaTargetUpdate_le_upperT {X Y M : ℕ} (hX : 0 < X) (hM : 0 < M)
    (μE : MPDAEvidenceMessages X Y M) {μM : MPDAMessageVec X Y M}
    (hμM_nonneg : ∀ k, 0 ≤ μM k) (idx : MPDAIndex X Y M) :
    mpdaTargetUpdate μE μM idx ≤ mpdaUpperT μE := by
  rcases idx with ⟨i, j, τ⟩
  have hm_min : 0 < mpdaKappaMMin μE := mpdaKappaMMin_pos hX hM μE
  have hc_nonneg : 0 ≤ mpdaTargetFracCoeff μE μM (i, j, τ) :=
    mpdaTargetFracCoeff_nonneg μE hμM_nonneg (i, j, τ)
  rw [mpdaTargetUpdate_eq_canonical_frac, mpdaUpperT_def]
  calc
    (1 / μE.missed i τ) / (1 + mpdaTargetFracCoeff μE μM (i, j, τ))
        ≤ (1 / μE.missed i τ) / 1 :=
      div_le_div_of_nonneg_left (one_div_nonneg.mpr (μE.missedPos i τ).le) zero_lt_one (by linarith)
    _ = 1 / μE.missed i τ := div_one _
    _ ≤ 1 / mpdaKappaMMin μE := one_div_le_one_div_of_le hm_min (mpdaKappaMMin_le μE i τ)

private lemma mpdaMeasUpdate_le_upperM {X Y M : ℕ} (hY : 0 < Y)
    (μE : MPDAEvidenceMessages X Y M) {μT : MPDAMessageVec X Y M}
    (hμT_nonneg : ∀ k, 0 ≤ μT k) (idx : MPDAIndex X Y M) :
    mpdaMeasUpdate μE μT idx ≤ mpdaUpperM μE := by
  rcases idx with ⟨i, j, τ⟩
  have hc_min : 0 < mpdaKappaCMin μE := mpdaKappaCMin_pos hY μE
  have hc_nonneg : 0 ≤ mpdaMeasFracCoeff μE μT (i, j, τ) :=
    mpdaMeasFracCoeff_nonneg μE hμT_nonneg (i, j, τ)
  rw [mpdaMeasUpdate_eq_canonical_frac, mpdaUpperM_def]
  calc
    (1 / μE.clutter j) / (1 + mpdaMeasFracCoeff μE μT (i, j, τ))
        ≤ (1 / μE.clutter j) / 1 :=
      div_le_div_of_nonneg_left (one_div_nonneg.mpr (μE.clutterPos j).le) zero_lt_one (by linarith)
    _ = 1 / μE.clutter j := div_one _
    _ ≤ 1 / mpdaKappaCMin μE := one_div_le_one_div_of_le hc_min (mpdaKappaCMin_le μE j)

private lemma mpdaTargetUpdate_mem_boxT {X Y M : ℕ} (hY : 2 ≤ Y) (hXM : 2 ≤ X * M)
    (μE : MPDAEvidenceMessages X Y M) {μM : MPDAMessageVec X Y M}
    (hμM_nonneg : ∀ k, 0 ≤ μM k) (hμM_le : ∀ k, μM k ≤ mpdaUpperM μE) :
    mpdaTargetUpdate μE μM ∈ mpdaBoxT μE := by
  have hY0 : 0 < Y := by omega
  have hXM0 : 0 < X * M := by omega
  have hX0 : 0 < X := Nat.pos_of_mul_pos_right hXM0
  have hM0 : 0 < M := Nat.pos_of_mul_pos_left hXM0
  rw [Metric.mem_piIccBox_iff]
  rintro ⟨i, j, τ⟩
  refine ⟨?_, mpdaTargetUpdate_le_upperT hX0 hM0 μE hμM_nonneg (i, j, τ)⟩
  have hc_bound := mpdaTargetFracCoeff_le_coeffBoundM hX0 hM0 μE hμM_nonneg hμM_le i j τ
  have hc_nonneg := mpdaTargetFracCoeff_nonneg μE hμM_nonneg (i, j, τ)
  have hm_le := le_mpdaKappaMMax μE i τ
  have hm_pos := μE.missedPos i τ
  have hden_le : μE.missed i τ * (1 + mpdaTargetFracCoeff μE μM (i, j, τ)) ≤
      mpdaKappaMMax μE * (1 + mpdaCoeffBoundM μE) := by nlinarith
  rw [mpdaTargetUpdate_eq_canonical_frac, mpdaLowerT_def, div_div]
  exact one_div_le_one_div_of_le (by positivity) hden_le

private lemma mpdaMeasUpdate_mem_boxM {X Y M : ℕ} (hY : 2 ≤ Y) (hXM : 2 ≤ X * M)
    (μE : MPDAEvidenceMessages X Y M) {μT : MPDAMessageVec X Y M}
    (hμT_nonneg : ∀ k, 0 ≤ μT k) (hμT_le : ∀ k, μT k ≤ mpdaUpperT μE) :
    mpdaMeasUpdate μE μT ∈ mpdaBoxM μE := by
  have hY0 : 0 < Y := by omega
  have hXM0 : 0 < X * M := by omega
  have hX0 : 0 < X := Nat.pos_of_mul_pos_right hXM0
  have hM0 : 0 < M := Nat.pos_of_mul_pos_left hXM0
  rw [Metric.mem_piIccBox_iff]
  rintro ⟨i, j, τ⟩
  refine ⟨?_, mpdaMeasUpdate_le_upperM hY0 μE hμT_nonneg (i, j, τ)⟩
  have hc_bound := mpdaMeasFracCoeff_le_coeffBoundT hY0 μE hμT_nonneg hμT_le i j τ
  have hc_nonneg := mpdaMeasFracCoeff_nonneg μE hμT_nonneg (i, j, τ)
  have hc_le := le_mpdaKappaCMax μE j
  have hc_pos := μE.clutterPos j
  have hden_le : μE.clutter j * (1 + mpdaMeasFracCoeff μE μT (i, j, τ)) ≤
      mpdaKappaCMax μE * (1 + mpdaCoeffBoundT μE) := by nlinarith
  rw [mpdaMeasUpdate_eq_canonical_frac, mpdaLowerM_def, div_div]
  exact one_div_le_one_div_of_le (by positivity) hden_le

/-- Positive invariance $\boldsymbol{F}(\hat{\Omega}) \subseteq \hat{\Omega}$ (`line 1006`). -/
theorem mpda_combinedUpdate_mapsTo_invariantBox {X Y M : ℕ} (hY : 2 ≤ Y) (hXM : 2 ≤ X * M)
    (μE : MPDAEvidenceMessages X Y M) :
    Set.MapsTo (mpdaCombinedUpdate μE) (mpdaInvariantBox μE) (mpdaInvariantBox μE) := by
  intro z hz
  obtain ⟨hL_M, _⟩ := mpdaLowerM_pos_and_lt_upperM hY hXM μE
  obtain ⟨hL_T, _⟩ := mpdaLowerT_pos_and_lt_upperT hY hXM μE
  rw [Metric.mem_sumElimBox_iff] at hz ⊢
  rcases hz with ⟨hzM, hzT⟩
  rw [Metric.mem_piIccBox_iff] at hzM hzT
  exact ⟨mpdaMeasUpdate_mem_boxM hY hXM μE
      (fun k ↦ hL_T.le.trans (hzT k).1) (fun k ↦ (hzT k).2),
    mpdaTargetUpdate_mem_boxT hY hXM μE
      (fun k ↦ hL_M.le.trans (hzM k).1) (fun k ↦ (hzM k).2)⟩

/-- Two-step absorption (`lines 947--997`): $\boldsymbol{\mu}^{(2)} \in \hat{\Omega}$ for any
positive initialization
$(\boldsymbol{\mu}^{\mathcal{M},(0)}, \boldsymbol{\mu}^{\mathcal{T},(0)})$. -/
theorem mpda_iterate_two_mem_invariantBox {X Y M : ℕ} (hY : 2 ≤ Y) (hXM : 2 ≤ X * M)
    (μE : MPDAEvidenceMessages X Y M) {μM₀ μT₀ : MPDAMessageVec X Y M}
    (hμM₀ : μM₀ ∈ Metric.PosOrthant (MPDAIndex X Y M))
    (hμT₀ : μT₀ ∈ Metric.PosOrthant (MPDAIndex X Y M)) :
    mpdaIterate μE μM₀ μT₀ 2 ∈ mpdaInvariantBox μE := by
  have hY0 : 0 < Y := by omega
  have hXM0 : 0 < X * M := by omega
  have hX0 : 0 < X := Nat.pos_of_mul_pos_right hXM0
  have hM0 : 0 < M := Nat.pos_of_mul_pos_left hXM0
  rw [mpdaIterate_succ, mpdaIterate_succ, mpdaIterate_zero, Metric.mem_sumElimBox_iff]
  exact ⟨mpdaMeasUpdate_mem_boxM hY hXM μE
      (fun k ↦ (mpdaTargetUpdate_mem_posOrthant μE hμM₀ k).le)
      (fun k ↦ mpdaTargetUpdate_le_upperT hX0 hM0 μE (fun i ↦ (hμM₀ i).le) k),
    mpdaTargetUpdate_mem_boxT hY hXM μE
      (fun k ↦ (mpdaMeasUpdate_mem_posOrthant μE hμT₀ k).le)
      (fun k ↦ mpdaMeasUpdate_le_upperM hY0 μE (fun i ↦ (hμT₀ i).le) k)⟩

end InvariantCompactBox

section GlobalConvergence

/-- Synchronous contraction factor $\alpha_{\mathrm{sync}} =
\max\{\alpha(\bar{L}_{\mathcal{M}}, C_{\mathcal{M}}^*),
\alpha(\bar{L}_{\mathcal{T}}, C_{\mathcal{T}}^*)\}$ (`line 1037`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def mpdaSyncContractionFactor {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M) : ℝ :=
  max
    (mpdaContractionFactor (mpdaUpperM μE / mpdaLowerM μE) (mpdaSupCoeffM μE (mpdaUpperM μE)))
    (mpdaContractionFactor (mpdaUpperT μE / mpdaLowerT μE) (mpdaSupCoeffT μE (mpdaUpperT μE)))

lemma mpdaSyncContractionFactor_def {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M) :
    mpdaSyncContractionFactor μE =
      max
        (mpdaContractionFactor (mpdaUpperM μE / mpdaLowerM μE) (mpdaSupCoeffM μE (mpdaUpperM μE)))
        (mpdaContractionFactor (mpdaUpperT μE / mpdaLowerT μE)
          (mpdaSupCoeffT μE (mpdaUpperT μE))) :=
  rfl

/-- Strict sub-unit bound $\alpha_{\mathrm{sync}} \in [0, 1)$ (`line 1039`). -/
theorem mpdaSyncContractionFactor_mem_Ico {X Y M : ℕ} (hY : 2 ≤ Y) (hXM : 2 ≤ X * M)
    (μE : MPDAEvidenceMessages X Y M) :
    mpdaSyncContractionFactor μE ∈ Set.Ico (0 : ℝ) 1 := by
  obtain ⟨hL_M, hLU_M⟩ := mpdaLowerM_pos_and_lt_upperM hY hXM μE
  obtain ⟨hL_T, hLU_T⟩ := mpdaLowerT_pos_and_lt_upperT hY hXM μE
  obtain ⟨hαM, hαT, _, _⟩ := mpda_message_contraction μE hL_M hLU_M hL_T hLU_T
  exact ⟨le_trans hαM.1 (le_max_left _ _), max_lt hαM.2 hαT.2⟩

/-- Contraction of $\boldsymbol{F}$ on $\hat{\Omega}$ in the product logarithmic metric
(Eq. (17), `lines 1021--1040`). -/
theorem mpda_combinedUpdate_contraction_on_invariantBox {X Y M : ℕ} (hY : 2 ≤ Y) (hXM : 2 ≤ X * M)
    (μE : MPDAEvidenceMessages X Y M)
    {z z' : MPDAIndex X Y M ⊕ MPDAIndex X Y M → ℝ}
    (hz : z ∈ mpdaInvariantBox μE) (hz' : z' ∈ mpdaInvariantBox μE) :
    mpdaProductLogDist (mpdaCombinedUpdate μE z) (mpdaCombinedUpdate μE z') ≤
      mpdaSyncContractionFactor μE * mpdaProductLogDist z z' := by
  obtain ⟨hL_M, hLU_M⟩ := mpdaLowerM_pos_and_lt_upperM hY hXM μE
  obtain ⟨hL_T, hLU_T⟩ := mpdaLowerT_pos_and_lt_upperT hY hXM μE
  obtain ⟨hαM, hαT, hg, hh⟩ := mpda_message_contraction μE hL_M hLU_M hL_T hLU_T
  have hz_box : z ∈ Metric.sumElimBox (mpdaBoxM μE) (mpdaBoxT μE) := hz
  have hz'_box : z' ∈ Metric.sumElimBox (mpdaBoxM μE) (mpdaBoxT μE) := hz'
  rw [Metric.mem_sumElimBox_iff] at hz_box hz'_box
  have hzM_pos := Metric.piIccBox_subset_posOrthant hL_M hz_box.1
  have hz'M_pos := Metric.piIccBox_subset_posOrthant hL_M hz'_box.1
  have hzT_pos := Metric.piIccBox_subset_posOrthant hL_T hz_box.2
  have hz'T_pos := Metric.piIccBox_subset_posOrthant hL_T hz'_box.2
  have hz_eq : Sum.elim (fun k ↦ z (Sum.inl k)) (fun k ↦ z (Sum.inr k)) = z :=
    funext fun k ↦ by rcases k with i | j <;> rfl
  have hz'_eq : Sum.elim (fun k ↦ z' (Sum.inl k)) (fun k ↦ z' (Sum.inr k)) = z' :=
    funext fun k ↦ by rcases k with i | j <;> rfl
  have hdist_z : mpdaProductLogDist z z' =
      max (mpdaLogDist (fun k ↦ z (Sum.inl k)) (fun k ↦ z' (Sum.inl k)))
        (mpdaLogDist (fun k ↦ z (Sum.inr k)) (fun k ↦ z' (Sum.inr k))) := by
    rw [← hz_eq, ← hz'_eq]
    exact mpdaProductLogDist_sumElim hzM_pos hz'M_pos hzT_pos hz'T_pos
  have hdist_F : mpdaProductLogDist (mpdaCombinedUpdate μE z) (mpdaCombinedUpdate μE z') =
      max (mpdaLogDist (mpdaMeasUpdate μE fun k ↦ z (Sum.inr k))
            (mpdaMeasUpdate μE fun k ↦ z' (Sum.inr k)))
          (mpdaLogDist (mpdaTargetUpdate μE fun k ↦ z (Sum.inl k))
            (mpdaTargetUpdate μE fun k ↦ z' (Sum.inl k))) :=
    mpdaProductLogDist_sumElim
      (mpdaMeasUpdate_mem_posOrthant μE hzT_pos) (mpdaMeasUpdate_mem_posOrthant μE hz'T_pos)
      (mpdaTargetUpdate_mem_posOrthant μE hzM_pos) (mpdaTargetUpdate_mem_posOrthant μE hz'M_pos)
  rw [hdist_F, hdist_z, mpdaSyncContractionFactor_def]
  refine max_le ?_ ?_
  · calc
      mpdaLogDist (mpdaMeasUpdate μE fun k ↦ z (Sum.inr k))
          (mpdaMeasUpdate μE fun k ↦ z' (Sum.inr k))
          ≤ mpdaContractionFactor (mpdaUpperT μE / mpdaLowerT μE)
              (mpdaSupCoeffT μE (mpdaUpperT μE)) *
              mpdaLogDist (fun k ↦ z (Sum.inr k)) (fun k ↦ z' (Sum.inr k)) :=
        hh _ hz_box.2 _ hz'_box.2
      _ ≤ max (mpdaContractionFactor (mpdaUpperM μE / mpdaLowerM μE)
              (mpdaSupCoeffM μE (mpdaUpperM μE)))
            (mpdaContractionFactor (mpdaUpperT μE / mpdaLowerT μE)
              (mpdaSupCoeffT μE (mpdaUpperT μE))) *
            mpdaLogDist (fun k ↦ z (Sum.inr k)) (fun k ↦ z' (Sum.inr k)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (mpdaLogDist_nonneg hzT_pos hz'T_pos)
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (le_trans hαM.1 (le_max_left _ _))
  · calc
      mpdaLogDist (mpdaTargetUpdate μE fun k ↦ z (Sum.inl k))
          (mpdaTargetUpdate μE fun k ↦ z' (Sum.inl k))
          ≤ mpdaContractionFactor (mpdaUpperM μE / mpdaLowerM μE)
              (mpdaSupCoeffM μE (mpdaUpperM μE)) *
              mpdaLogDist (fun k ↦ z (Sum.inl k)) (fun k ↦ z' (Sum.inl k)) :=
        hg _ hz_box.1 _ hz'_box.1
      _ ≤ max (mpdaContractionFactor (mpdaUpperM μE / mpdaLowerM μE)
              (mpdaSupCoeffM μE (mpdaUpperM μE)))
            (mpdaContractionFactor (mpdaUpperT μE / mpdaLowerT μE)
              (mpdaSupCoeffT μE (mpdaUpperT μE))) *
            mpdaLogDist (fun k ↦ z (Sum.inl k)) (fun k ↦ z' (Sum.inl k)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (mpdaLogDist_nonneg hzM_pos hz'M_pos)
      _ ≤ _ :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (le_trans hαM.1 (le_max_left _ _))

private lemma isOpen_posOrthant_prod (X Y M : ℕ) :
    IsOpen (Metric.PosOrthant (MPDAIndex X Y M) ×ˢ Metric.PosOrthant (MPDAIndex X Y M)) := by
  have hopen : IsOpen (Metric.PosOrthant (MPDAIndex X Y M)) := by
    have heq : Metric.PosOrthant (MPDAIndex X Y M) =
        Set.univ.pi fun _ : MPDAIndex X Y M ↦ Set.Ioi (0 : ℝ) := by
      ext x
      simp [Metric.mem_posOrthant_iff]
    rw [heq]
    exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi
  exact hopen.prod hopen

private theorem mpda_convergence_of_nondegenerate {X Y M : ℕ} (hY : 2 ≤ Y) (hXM : 2 ≤ X * M)
    (μE : MPDAEvidenceMessages X Y M) :
    ∃! z_star ∈ Metric.PosOrthant (MPDAIndex X Y M ⊕ MPDAIndex X Y M),
      mpdaCombinedUpdate μE z_star = z_star ∧
      ∀ {μM₀ μT₀ : MPDAMessageVec X Y M},
        μM₀ ∈ Metric.PosOrthant (MPDAIndex X Y M) →
        μT₀ ∈ Metric.PosOrthant (MPDAIndex X Y M) →
        Tendsto (mpdaIterate μE μM₀ μT₀) atTop (𝓝 z_star) := by
  obtain ⟨hL_M, hLU_M⟩ := mpdaLowerM_pos_and_lt_upperM hY hXM μE
  obtain ⟨hL_T, hLU_T⟩ := mpdaLowerT_pos_and_lt_upperT hY hXM μE
  have hK_ne : (mpdaInvariantBox μE).Nonempty :=
    Metric.nonempty_sumElimBox
      (Metric.nonempty_piIccBox hLU_M.le) (Metric.nonempty_piIccBox hLU_T.le)
  have hK_cl : IsClosed (mpdaInvariantBox μE) :=
    Metric.isClosed_sumElimBox (Metric.isClosed_piIccBox _ _) (Metric.isClosed_piIccBox _ _)
  have hK_sub : mpdaInvariantBox μE ⊆ Metric.PosOrthant (MPDAIndex X Y M ⊕ MPDAIndex X Y M) :=
    Metric.sumElimBox_subset_posOrthant
      (Metric.piIccBox_subset_posOrthant hL_M) (Metric.piIccBox_subset_posOrthant hL_T)
  have habsorb : ∃ m : ℕ, Set.MapsTo ((mpdaCombinedUpdate μE)^[m])
      (Metric.PosOrthant (MPDAIndex X Y M ⊕ MPDAIndex X Y M)) (mpdaInvariantBox μE) := by
    refine ⟨2, fun z hz ↦ ?_⟩
    have hz_eq : Sum.elim (fun k ↦ z (Sum.inl k)) (fun k ↦ z (Sum.inr k)) = z :=
      funext fun k ↦ by rcases k with i | j <;> rfl
    rw [← hz_eq]
    exact mpda_iterate_two_mem_invariantBox hY hXM μE
      (fun i ↦ hz (Sum.inl i)) (fun j ↦ hz (Sum.inr j))
  obtain ⟨z_star, ⟨hz_pos, hz_fix, _, huniq_pos, hconv_all, _⟩, _⟩ :=
    Metric.existsUnique_isFixedPt_of_thompson_eventually_contraction
      hK_ne hK_cl hK_sub (mpda_combinedUpdate_mapsTo_invariantBox hY hXM μE)
      (mpdaSyncContractionFactor_mem_Ico hY hXM μE)
      (fun _ hz _ hz' ↦ mpda_combinedUpdate_contraction_on_invariantBox hY hXM μE hz hz')
      (fun _ hz ↦ mpdaCombinedUpdate_mem_posOrthant μE hz) habsorb
  refine ⟨z_star, ⟨hz_pos, hz_fix, ?_⟩, fun y ⟨hy_pos, hy_fix, _⟩ ↦ huniq_pos y hy_pos hy_fix⟩
  intro μM₀ μT₀ hμM₀ hμT₀
  exact (hconv_all (Sum.elim μM₀ μT₀)
    (Metric.sumElim_mem_posOrthant_iff.mpr ⟨hμM₀, hμT₀⟩)).1

/-- **Theorem 1** (`lines 864--1055`): for all dimensions
$X, Y, M \in \mathbb{N}$ and any strictly positive evidence messages
$\boldsymbol{\mu}_{\mathcal{E}}$, the synchronous BP operator $\boldsymbol{F}$ admits a unique
fixed point $\boldsymbol{\mu}^* \in \mathcal{X} \times \mathcal{X}$ such that, for every
initialization $(\boldsymbol{\mu}^{\mathcal{M},(0)}, \boldsymbol{\mu}^{\mathcal{T},(0)}) \in
\mathcal{X} \times \mathcal{X}$:
1. the synchronous BP iterates $\boldsymbol{\mu}^{(n)}$ converge to $\boldsymbol{\mu}^*$,
2. the logarithmic distance $d_{\max}(\boldsymbol{\mu}^{(n)}, \boldsymbol{\mu}^*)$ converges
   to $0$,
3. the approximate marginal association beliefs $b_A(a_k^{i,j,\tau} = 1)$ (Eq. (11))
   converge to the fixed-point beliefs at every index $(i, j, \tau)$, and
4. Algorithm 1 terminates in finitely many iterations for every tolerance
   $\delta > 0$. -/
theorem mpda_bp_global_convergence {X Y M : ℕ} (μE : MPDAEvidenceMessages X Y M) :
    ∃! z_star ∈ Metric.PosOrthant (MPDAIndex X Y M ⊕ MPDAIndex X Y M),
      mpdaCombinedUpdate μE z_star = z_star ∧
      ∀ {μM₀ μT₀ : MPDAMessageVec X Y M},
        μM₀ ∈ Metric.PosOrthant (MPDAIndex X Y M) →
        μT₀ ∈ Metric.PosOrthant (MPDAIndex X Y M) →
        Tendsto (mpdaIterate μE μM₀ μT₀) atTop (𝓝 z_star) ∧
        Tendsto (fun n ↦ mpdaProductLogDist (mpdaIterate μE μM₀ μT₀ n) z_star) atTop (𝓝 0) ∧
        (∀ idx : MPDAIndex X Y M,
          Tendsto
            (fun n ↦ mpdaBelief μE (mpdaIterateT μE μM₀ μT₀ n) (mpdaIterateM μE μM₀ μT₀ n) idx)
            atTop
            (𝓝 (mpdaBelief μE (fun k ↦ z_star (Sum.inr k)) (fun k ↦ z_star (Sum.inl k)) idx))) ∧
        (∀ {δ : ℝ}, 0 < δ → ∃ N : ℕ, mpdaIterResidual μE μM₀ μT₀ N ≤ δ) := by
  have hbase : ∃! z_star ∈ Metric.PosOrthant (MPDAIndex X Y M ⊕ MPDAIndex X Y M),
      mpdaCombinedUpdate μE z_star = z_star ∧
      ∀ {μM₀ μT₀ : MPDAMessageVec X Y M},
        μM₀ ∈ Metric.PosOrthant (MPDAIndex X Y M) →
        μT₀ ∈ Metric.PosOrthant (MPDAIndex X Y M) →
        Tendsto (mpdaIterate μE μM₀ μT₀) atTop (𝓝 z_star) := by
    by_cases hemp : X = 0 ∨ Y = 0 ∨ M = 0
    · have : IsEmpty (MPDAIndex X Y M) := by
        rcases hemp with rfl | rfl | rfl <;> infer_instance
      exact mpda_convergence_of_isEmpty μE
    · push Not at hemp
      rcases hemp with ⟨hX0, hY0, hM0⟩
      by_cases hY1 : Y = 1
      · subst hY1
        obtain ⟨z_star, ⟨hz_pos, hz_fix, huniq_all, hconv⟩, _⟩ :=
          mpda_convergence_of_meas_eq_one μE
        exact ⟨z_star, ⟨hz_pos, hz_fix, fun hμM₀ hμT₀ ↦ (hconv hμM₀ hμT₀).2⟩,
          fun y ⟨_, hy_fix, _⟩ ↦ huniq_all y hy_fix⟩
      · by_cases hXM1 : X * M = 1
        · obtain ⟨z_star, ⟨hz_pos, hz_fix, huniq_all, hconv⟩, _⟩ :=
            mpda_convergence_of_target_mul_path_eq_one hXM1 μE
          exact ⟨z_star, ⟨hz_pos, hz_fix, fun hμM₀ hμT₀ ↦ (hconv hμM₀ hμT₀).2⟩,
            fun y ⟨_, hy_fix, _⟩ ↦ huniq_all y hy_fix⟩
        · have hY2 : 2 ≤ Y := by omega
          have hXM2 : 2 ≤ X * M := by
            have hpos : 0 < X * M := Nat.mul_pos (Nat.pos_of_ne_zero hX0) (Nat.pos_of_ne_zero hM0)
            omega
          exact mpda_convergence_of_nondegenerate hY2 hXM2 μE
  obtain ⟨z_star, ⟨hz_pos, hz_fix, hconv_all⟩, hz_uniq⟩ := hbase
  refine ⟨z_star, ⟨hz_pos, hz_fix, ?_⟩, ?_⟩
  · intro μM₀ μT₀ hμM₀ hμT₀
    have hconv := hconv_all hμM₀ hμT₀
    have hlog :
        Tendsto (fun n ↦ mpdaProductLogDist (mpdaIterate μE μM₀ μT₀ n) z_star) atTop (𝓝 0) :=
      ((Metric.tendsto_thompsonDist_zero_iff hz_pos).mp hconv).2
    have hbel : ∀ idx : MPDAIndex X Y M,
        Tendsto
          (fun n ↦ mpdaBelief μE (mpdaIterateT μE μM₀ μT₀ n) (mpdaIterateM μE μM₀ μT₀ n) idx)
          atTop
          (𝓝 (mpdaBelief μE (fun k ↦ z_star (Sum.inr k)) (fun k ↦ z_star (Sum.inl k)) idx)) := by
      intro idx
      have hT : Tendsto (mpdaIterateT μE μM₀ μT₀) atTop (𝓝 fun k ↦ z_star (Sum.inr k)) :=
        tendsto_pi_nhds.mpr fun k ↦ (tendsto_pi_nhds.mp hconv) (Sum.inr k)
      have hM : Tendsto (mpdaIterateM μE μM₀ μT₀) atTop (𝓝 fun k ↦ z_star (Sum.inl k)) :=
        tendsto_pi_nhds.mpr fun k ↦ (tendsto_pi_nhds.mp hconv) (Sum.inl k)
      have hcont := (continuousOn_mpdaBelief μE idx).continuousAt
        (x := (fun k ↦ z_star (Sum.inr k), fun k ↦ z_star (Sum.inl k)))
        ((isOpen_posOrthant_prod X Y M).mem_nhds
          ⟨fun k ↦ hz_pos (Sum.inr k), fun k ↦ hz_pos (Sum.inl k)⟩)
      exact hcont.tendsto.comp (hT.prodMk_nhds hM)
    exact ⟨hconv, hlog, hbel, fun hδ ↦ exists_mpdaAlg1_terminates μE hconv hδ⟩
  · intro y ⟨hy_pos, hy_fix, hconv_y⟩
    exact hz_uniq y ⟨hy_pos, hy_fix, fun hμM₀ hμT₀ ↦ (hconv_y hμM₀ hμT₀).1⟩

end GlobalConvergence

section Remark1AndSimulationModel

/-- Two-way DA association potential $\psi_i(j) = \overline{\mu}_{\mathcal{E}}^{i,j,1} /
(\overline{\mu}_{\mathcal{E}}^{i,0,1} \overline{\mu}_{\mathcal{E}}^{0,j})$ for $M = 1$
(`Remark 1`, `lines 1077--1083`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def twoWayAssocPotential {X Y : ℕ} (μE : MPDAEvidenceMessages X Y 1)
    (i : Fin X) (j : Fin Y) : ℝ :=
  μE.target i j 0 / (μE.missed i 0 * μE.clutter j)

lemma twoWayAssocPotential_def {X Y : ℕ} (μE : MPDAEvidenceMessages X Y 1)
    (i : Fin X) (j : Fin Y) :
    twoWayAssocPotential μE i j = μE.target i j 0 / (μE.missed i 0 * μE.clutter j) :=
  rfl

theorem twoWayAssocPotential_pos {X Y : ℕ} (μE : MPDAEvidenceMessages X Y 1)
    (i : Fin X) (j : Fin Y) : 0 < twoWayAssocPotential μE i j :=
  div_pos (μE.targetPos i j 0) (mul_pos (μE.missedPos i 0) (μE.clutterPos j))

/-- Rescaled target-to-measurement message $\nu_{\mathcal{T}}^{i,j} =
\overline{\mu}_{\mathcal{E}}^{i,0,1} \overline{\mu}_{\mathcal{T}}^{i,j,1}$ for $M = 1$
(`Remark 1`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def twoWayTargetToMeasMsg {X Y : ℕ} (μE : MPDAEvidenceMessages X Y 1)
    (μT : MPDAMessageVec X Y 1) (i : Fin X) (j : Fin Y) : ℝ :=
  μE.missed i 0 * μT (i, j, 0)

lemma twoWayTargetToMeasMsg_def {X Y : ℕ} (μE : MPDAEvidenceMessages X Y 1)
    (μT : MPDAMessageVec X Y 1) (i : Fin X) (j : Fin Y) :
    twoWayTargetToMeasMsg μE μT i j = μE.missed i 0 * μT (i, j, 0) :=
  rfl

/-- Rescaled measurement-to-target message $\nu_{\mathcal{M}}^{i,j} =
\overline{\mu}_{\mathcal{E}}^{0,j} \overline{\mu}_{\mathcal{M}}^{i,j,1}$ for $M = 1$
(`Remark 1`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def twoWayMeasToTargetMsg {X Y : ℕ} (μE : MPDAEvidenceMessages X Y 1)
    (μM : MPDAMessageVec X Y 1) (i : Fin X) (j : Fin Y) : ℝ :=
  μE.clutter j * μM (i, j, 0)

lemma twoWayMeasToTargetMsg_def {X Y : ℕ} (μE : MPDAEvidenceMessages X Y 1)
    (μM : MPDAMessageVec X Y 1) (i : Fin X) (j : Fin Y) :
    twoWayMeasToTargetMsg μE μM i j = μE.clutter j * μM (i, j, 0) :=
  rfl

/-- **Remark 1, Belief Identity** (`lines 1072--1084`): for $M = 1$, Eq. (11) coincides
identically with the two-way data association marginal posterior. -/
theorem mpdaBelief_eq_twoWayDA {X Y : ℕ} (μE : MPDAEvidenceMessages X Y 1)
    (μT μM : MPDAMessageVec X Y 1) (i : Fin X) (j : Fin Y) :
    mpdaBelief μE μT μM (i, j, 0) =
      (twoWayAssocPotential μE i j * twoWayTargetToMeasMsg μE μT i j *
        twoWayMeasToTargetMsg μE μM i j) /
        (1 + twoWayAssocPotential μE i j * twoWayTargetToMeasMsg μE μT i j *
          twoWayMeasToTargetMsg μE μM i j) := by
  have hm : μE.missed i 0 ≠ 0 := (μE.missedPos i 0).ne'
  have hc : μE.clutter j ≠ 0 := (μE.clutterPos j).ne'
  have hw :
      twoWayAssocPotential μE i j * twoWayTargetToMeasMsg μE μT i j *
        twoWayMeasToTargetMsg μE μM i j =
        μE.target i j 0 * μT (i, j, 0) * μM (i, j, 0) := by
    rw [twoWayAssocPotential_def, twoWayTargetToMeasMsg_def, twoWayMeasToTargetMsg_def]
    field_simp
  rw [mpdaBelief_def, hw]

/-- **Remark 1, Target-to-Measurement Message Identity** (`lines 1072--1084`): for $M = 1$,
`twoWayTargetToMeasMsg` satisfies the canonical two-way DA sum-product update equation parametrized
solely by `twoWayAssocPotential`. -/
theorem twoWayTargetToMeasMsg_update_eq {X Y : ℕ} (μE : MPDAEvidenceMessages X Y 1)
    (μM : MPDAMessageVec X Y 1) (i : Fin X) (j : Fin Y) :
    twoWayTargetToMeasMsg μE (mpdaTargetUpdate μE μM) i j =
      1 / (1 + ∑ j₁ ∈ Finset.univ.erase j,
        twoWayAssocPotential μE i j₁ * twoWayMeasToTargetMsg μE μM i j₁) := by
  have hm : μE.missed i 0 ≠ 0 := (μE.missedPos i 0).ne'
  have hterm :
      (∑ j₁ ∈ Finset.univ.erase j,
        twoWayAssocPotential μE i j₁ * twoWayMeasToTargetMsg μE μM i j₁) =
        (∑ j₁ ∈ Finset.univ.erase j, μE.target i j₁ 0 * μM (i, j₁, 0)) / μE.missed i 0 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    have hc₁ : μE.clutter j₁ ≠ 0 := (μE.clutterPos j₁).ne'
    rw [twoWayAssocPotential_def, twoWayMeasToTargetMsg_def]
    field_simp
  rw [twoWayTargetToMeasMsg_def, mpdaTargetUpdate_apply, hterm, one_add_div hm,
    one_div_div, mul_one_div]

/-- **Remark 1, Measurement-to-Target Message Identity** (`lines 1072--1084`): for $M = 1$,
`twoWayMeasToTargetMsg` satisfies the canonical two-way DA sum-product update equation parametrized
solely by `twoWayAssocPotential`. -/
theorem twoWayMeasToTargetMsg_update_eq {X Y : ℕ} (μE : MPDAEvidenceMessages X Y 1)
    (μT : MPDAMessageVec X Y 1) (i : Fin X) (j : Fin Y) :
    twoWayMeasToTargetMsg μE (mpdaMeasUpdate μE μT) i j =
      1 / (1 + ∑ i₁ ∈ Finset.univ.erase i,
        twoWayAssocPotential μE i₁ j * twoWayTargetToMeasMsg μE μT i₁ j) := by
  have hc : μE.clutter j ≠ 0 := (μE.clutterPos j).ne'
  have herase :
      (∑ p ∈ Finset.univ.erase (i, (0 : Fin 1)), μE.target p.1 j p.2 * μT (p.1, j, p.2)) =
        ∑ i₁ ∈ Finset.univ.erase i, μE.target i₁ j 0 * μT (i₁, j, 0) := by
    refine Finset.sum_nbij (fun p : Fin X × Fin 1 ↦ p.1) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_erase] at hp ⊢
      refine ⟨fun hi ↦ hp.1 (Prod.ext hi (Subsingleton.elim p.2 0)), Finset.mem_univ _⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext h (Subsingleton.elim p₁.2 p₂.2)
    · intro i₁ hi₁
      rw [Finset.mem_coe, Finset.mem_erase] at hi₁
      refine ⟨(i₁, 0), Finset.mem_coe.mpr
        (Finset.mem_erase.mpr ⟨fun h ↦ hi₁.1 (congrArg Prod.fst h), Finset.mem_univ _⟩), rfl⟩
    · intro p _
      have hp0 : p.2 = 0 := Subsingleton.elim p.2 0
      rw [hp0]
  have hterm :
      (∑ i₁ ∈ Finset.univ.erase i,
        twoWayAssocPotential μE i₁ j * twoWayTargetToMeasMsg μE μT i₁ j) =
        (∑ i₁ ∈ Finset.univ.erase i, μE.target i₁ j 0 * μT (i₁, j, 0)) / μE.clutter j := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    have hm₁ : μE.missed i₁ 0 ≠ 0 := (μE.missedPos i₁ 0).ne'
    rw [twoWayAssocPotential_def, twoWayTargetToMeasMsg_def]
    field_simp
  rw [twoWayMeasToTargetMsg_def, mpdaMeasUpdate_apply, herase, hterm, one_add_div hc,
    div_div_eq_mul_div, one_mul, mul_one_div]

/-- OTHR surveillance volume $V_k = 500\ \mathrm{km} \times 0.24\ \mathrm{km/s} \times
0.273\ \mathrm{rad}$ (`Section IV.A`, `line 1136`). -/
@[expose, nolint defsWithUnderscore]
def othrSurveillanceVolume : ℝ :=
  500 * 0.24 * 0.273

lemma othrSurveillanceVolume_def :
    othrSurveillanceVolume = 500 * 0.24 * 0.273 :=
  rfl

theorem othrSurveillanceVolume_pos : 0 < othrSurveillanceVolume := by
  norm_num [othrSurveillanceVolume_def]

/-- Fixed simulation evidence messages (Eq. (19), `lines 1190--1202`)
for detection probabilities $p_d^\tau \in (0, 1)$, predictive likelihoods $\ell_{\tau,k}^{i,j} > 0$,
clutter density $\lambda > 0$, and surveillance volume $V_k > 0$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mpdaSimulationEvidence {X Y M : ℕ}
    (pd : Fin M → ℝ) (hpd : ∀ τ, pd τ ∈ Set.Ioo (0 : ℝ) 1)
    (lik : Fin X → Fin Y → Fin M → ℝ) (hlik : ∀ i j τ, 0 < lik i j τ)
    {lam V : ℝ} (hlam : 0 < lam) (hV : 0 < V) : MPDAEvidenceMessages X Y M where
  target i j τ := pd τ * lik i j τ / (lam * V)
  missed _ τ := 1 - pd τ
  clutter _ := 1 / V
  targetPos i j τ := div_pos (mul_pos (hpd τ).1 (hlik i j τ)) (mul_pos hlam hV)
  missedPos _ τ := sub_pos.mpr (hpd τ).2
  clutterPos _ := one_div_pos.mpr hV

@[simp]
lemma mpdaSimulationEvidence_target {X Y M : ℕ}
    (pd : Fin M → ℝ) (hpd : ∀ τ, pd τ ∈ Set.Ioo (0 : ℝ) 1)
    (lik : Fin X → Fin Y → Fin M → ℝ) (hlik : ∀ i j τ, 0 < lik i j τ)
    {lam V : ℝ} (hlam : 0 < lam) (hV : 0 < V) (i : Fin X) (j : Fin Y) (τ : Fin M) :
    (mpdaSimulationEvidence pd hpd lik hlik hlam hV).target i j τ =
      pd τ * lik i j τ / (lam * V) :=
  rfl

@[simp]
lemma mpdaSimulationEvidence_missed {X Y M : ℕ}
    (pd : Fin M → ℝ) (hpd : ∀ τ, pd τ ∈ Set.Ioo (0 : ℝ) 1)
    (lik : Fin X → Fin Y → Fin M → ℝ) (hlik : ∀ i j τ, 0 < lik i j τ)
    {lam V : ℝ} (hlam : 0 < lam) (hV : 0 < V) (i : Fin X) (τ : Fin M) :
    (mpdaSimulationEvidence pd hpd lik hlik hlam hV).missed i τ = 1 - pd τ :=
  rfl

@[simp]
lemma mpdaSimulationEvidence_clutter {X Y M : ℕ}
    (pd : Fin M → ℝ) (hpd : ∀ τ, pd τ ∈ Set.Ioo (0 : ℝ) 1)
    (lik : Fin X → Fin Y → Fin M → ℝ) (hlik : ∀ i j τ, 0 < lik i j τ)
    {lam V : ℝ} (hlam : 0 < lam) (hV : 0 < V) (j : Fin Y) :
    (mpdaSimulationEvidence pd hpd lik hlik hlam hV).clutter j = 1 / V :=
  rfl

/-- Global convergence of the inner synchronous BP iterations for the Section IV OTHR simulation
evidence model (Eq. (19), `lines 1190--1205`). -/
theorem mpda_simulation_bp_converges {X Y M : ℕ}
    (pd : Fin M → ℝ) (hpd : ∀ τ, pd τ ∈ Set.Ioo (0 : ℝ) 1)
    (lik : Fin X → Fin Y → Fin M → ℝ) (hlik : ∀ i j τ, 0 < lik i j τ)
    {lam V : ℝ} (hlam : 0 < lam) (hV : 0 < V) :
    let μE := mpdaSimulationEvidence pd hpd lik hlik hlam hV
    ∃! z_star ∈ Metric.PosOrthant (MPDAIndex X Y M ⊕ MPDAIndex X Y M),
      mpdaCombinedUpdate μE z_star = z_star ∧
      ∀ {μM₀ μT₀ : MPDAMessageVec X Y M},
        μM₀ ∈ Metric.PosOrthant (MPDAIndex X Y M) →
        μT₀ ∈ Metric.PosOrthant (MPDAIndex X Y M) →
        Tendsto (mpdaIterate μE μM₀ μT₀) atTop (𝓝 z_star) ∧
        Tendsto (fun n ↦ mpdaProductLogDist (mpdaIterate μE μM₀ μT₀ n) z_star) atTop (𝓝 0) ∧
        (∀ idx : MPDAIndex X Y M,
          Tendsto
            (fun n ↦ mpdaBelief μE (mpdaIterateT μE μM₀ μT₀ n) (mpdaIterateM μE μM₀ μT₀ n) idx)
            atTop
            (𝓝 (mpdaBelief μE (fun k ↦ z_star (Sum.inr k)) (fun k ↦ z_star (Sum.inl k)) idx))) ∧
        (∀ {δ : ℝ}, 0 < δ → ∃ N : ℕ, mpdaIterResidual μE μM₀ μT₀ N ≤ δ) :=
  mpda_bp_global_convergence (mpdaSimulationEvidence pd hpd lik hlik hlam hV)

end Remark1AndSimulationModel

end Papers.arxiv_2607_08521

end
