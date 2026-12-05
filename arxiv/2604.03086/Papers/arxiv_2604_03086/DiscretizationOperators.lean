module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santosh Mohan Rajkumar, Dibyasri Barman,
   Kumar Vikram Singh, Debdipta Goswami, "On Data-Driven Koopman Representations of Nonlinear
   Delay Differential Equations", arXiv:2604.03086 (v2), https://arxiv.org/abs/2604.03086v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Papers.arxiv_2604_03086.HistorySpace

/-!
# Sampling, Piecewise-Affine Reconstruction, and Finite-Dimensional Realization

This module formalizes Section II-B (Finite-Dimensional Realization, including Eqs. (2)–(3) and
Lemma 1) and the operator norm bounds of Appendix V-A of `arXiv:2604.03086v2`:

1. **Continuous linear sampling operator
   $\mathcal{Q} : \mathscr{C} \to_L[\mathbb{R}] \mathbb{R}^{nM}$**:
   evaluation at the uniform grid $\Theta_M = \{\theta_j\}_{j=1}^M \subset [-\tau_d, 0]$ (Eq. (2)),
   the operator norm bound $\|\mathcal{Q}\|_{\infty \to 2} \le \sqrt{M}$, and
   $\mathcal{Q}(W) \subseteq \mathcal{Z}$.
2. **Piecewise-affine reconstruction operator
   $\mathcal{R} : \mathbb{R}^{nM} \to_L[\mathbb{R}] \mathscr{C}$**:
   explicit piecewise-affine formula on each grid subinterval $[\theta_j, \theta_{j+1}]$ (Eq. (3)),
   nodal interpolation $\mathcal{R}(\zeta)(\theta_j) = \zeta_j$, operator norm bound
   $\|\mathcal{R}(\zeta)\|_\infty \le \|\zeta\|_{b,\infty} \le \|\zeta\|$ (hence
   $\|\mathcal{R}\|_{\mathrm{op}} \le 1$), and Fréchet derivatives
   $D\mathcal{R}(\zeta) = \mathcal{R}$ and $D^2\mathcal{R} = 0$.
3. **Lemma 1**:
   * (i) $\mathcal{R}(\mathcal{Z}) \subseteq W$ and global Lipschitz continuity
     $\|\mathcal{R}(\zeta) - \mathcal{R}(\xi)\|_\infty \le \|\zeta - \xi\|_{b,\infty}$;
   * (ii) right-inverse identity $\mathcal{Q} \circ \mathcal{R} = \mathcal{I}_{\mathbb{R}^{nM}}$;
   * (iii) idempotency $\mathcal{P}^2 = \mathcal{P}$ of
     $\mathcal{P} := \mathcal{R} \circ \mathcal{Q}$,
     domain invariance $\mathcal{P}(W) \subseteq W$, and uniform approximation bound
     $\|\eta - \mathcal{P}(\eta)\|_\infty \le L_\theta\,\delta(M)$ for all $\eta \in W$.

## Main declarations

* `Papers.arxiv_2604_03086.samplingCLM`, `Papers.arxiv_2604_03086.norm_samplingCLM_le`,
  `Papers.arxiv_2604_03086.samplingCLM_mem_discretizedDomain`
* `Papers.arxiv_2604_03086.reconstructionCLM`,
  `Papers.arxiv_2604_03086.reconstructionCLM_apply_of_mem_Icc`,
  `Papers.arxiv_2604_03086.reconstructionCLM_apply_gridPoint`
* `Papers.arxiv_2604_03086.fderiv_reconstructionCLM`,
  `Papers.arxiv_2604_03086.iteratedFDeriv_two_reconstructionCLM`
* `Papers.arxiv_2604_03086.reconstructionCLM_mem_operationalDomain`,
  `Papers.arxiv_2604_03086.norm_reconstructionCLM_sub_le`,
  `Papers.arxiv_2604_03086.norm_reconstructionCLM_le_one`
* `Papers.arxiv_2604_03086.samplingCLM_comp_reconstructionCLM`,
  `Papers.arxiv_2604_03086.samplingCLM_reconstructionCLM_apply`
* `Papers.arxiv_2604_03086.projectionCLM`,
  `Papers.arxiv_2604_03086.projectionCLM_comp_projectionCLM`,
  `Papers.arxiv_2604_03086.projectionCLM_mem_operationalDomain`,
  `Papers.arxiv_2604_03086.norm_sub_projectionCLM_le`

## Source correspondence

* Section II-B, Eq. (2) (`main.tex:407–411`): `samplingCLM`,
  `samplingCLM_mem_discretizedDomain`.
* Section II-B, Eq. (3) (`\label{eq:recon}`, `main.tex:413–418`): `reconstructionCLM`,
  `reconstructionCLM_apply_of_mem_Icc`, `fderiv_reconstructionCLM`,
  `iteratedFDeriv_two_reconstructionCLM`.
* Section II-B, Lemma 1 (`\label{lem1}`, `main.tex:421–432`, proof Appendix `main.tex:1240–1310`):
  (i) `reconstructionCLM_mem_operationalDomain`, `norm_reconstructionCLM_sub_le`;
  (ii) `samplingCLM_comp_reconstructionCLM`, `samplingCLM_reconstructionCLM_apply`;
  (iii) `projectionCLM`, `projectionCLM_comp_projectionCLM`,
  `projectionCLM_mem_operationalDomain`, `norm_sub_projectionCLM_le`.
* Appendix V-A (`main.tex:1323`): `norm_samplingLinearMap_le`, `norm_samplingCLM_le`,
  `norm_reconstructionCLM_apply_le`, `norm_reconstructionCLM_le_one`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2604_03086

open Set Function Filter ContinuousMap
open scoped Topology InnerProductSpace

/-! ### 1. Continuous Linear Sampling Operator $\mathcal{Q}$ -/

/-- The linear sampling map $\mathcal{Q}_0 : \mathscr{C} \to \mathbb{R}^{nM}$ evaluating a history
function $\eta \in \mathscr{C}$ at the uniform grid points $\theta_1, \dots, \theta_M$
(Eq. (2), `main.tex:407–411`). -/
noncomputable def samplingLinearMap (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M) :
    HistorySpace τd n →ₗ[ℝ] DiscretizedSpace M n where
  toFun η := WithLp.toLp 2 fun p : Fin M × Fin n ↦ η (gridPoint τd M hτ hM p.1) p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem blockProj_samplingLinearMap (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M)
    (η : HistorySpace τd n) (j : Fin M) :
    blockProj (samplingLinearMap τd M n hτ hM η) j = η (gridPoint τd M hτ hM j) := by
  ext i; rw [blockProj_apply]; rfl

/-- The block supremum norm of $\mathcal{Q}(\eta)$ is bounded by $\|\eta\|_\infty$. -/
theorem blockSupNorm_samplingLinearMap_le (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M)
    (η : HistorySpace τd n) :
    blockSupNorm (samplingLinearMap τd M n hτ hM η) ≤ ‖η‖ := by
  have : NeZero M := ⟨by omega⟩
  rw [blockSupNorm_le_iff]
  intro j
  rw [blockProj_samplingLinearMap]
  exact ContinuousMap.norm_coe_le_norm η (gridPoint τd M hτ hM j)

/-- The Euclidean $2$-norm of $\mathcal{Q}(\eta)$ satisfies
$\|\mathcal{Q}(\eta)\| \le \sqrt{M}\,\|\eta\|_\infty$ (`main.tex:1323`). -/
theorem norm_samplingLinearMap_le (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M)
    (η : HistorySpace τd n) :
    ‖samplingLinearMap τd M n hτ hM η‖ ≤ Real.sqrt M * ‖η‖ :=
  (norm_le_sqrt_mul_blockSupNorm _).trans
    (mul_le_mul_of_nonneg_left (blockSupNorm_samplingLinearMap_le τd M n hτ hM η)
      (Real.sqrt_nonneg M))

/-- The continuous linear sampling operator
$\mathcal{Q} : \mathscr{C} \to_L[\mathbb{R}] \mathbb{R}^{nM}$ (Eq. (2), `main.tex:407–411`). -/
noncomputable def samplingCLM (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M) :
    HistorySpace τd n →L[ℝ] DiscretizedSpace M n :=
  (samplingLinearMap τd M n hτ hM).mkContinuous (Real.sqrt M)
    (norm_samplingLinearMap_le τd M n hτ hM)

/-- Definitional unfolding of `samplingCLM`. -/
theorem samplingCLM_def (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M) :
    samplingCLM τd M n hτ hM =
      (samplingLinearMap τd M n hτ hM).mkContinuous (Real.sqrt M)
        (norm_samplingLinearMap_le τd M n hτ hM) := by rfl

@[simp, grind =]
theorem blockProj_samplingCLM (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M)
    (η : HistorySpace τd n) (j : Fin M) :
    blockProj (samplingCLM τd M n hτ hM η) j = η (gridPoint τd M hτ hM j) := by
  rw [samplingCLM, LinearMap.mkContinuous_apply, blockProj_samplingLinearMap]

theorem blockSupNorm_samplingCLM_le (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M)
    (η : HistorySpace τd n) :
    blockSupNorm (samplingCLM τd M n hτ hM η) ≤ ‖η‖ := by
  rw [samplingCLM, LinearMap.mkContinuous_apply]
  exact blockSupNorm_samplingLinearMap_le τd M n hτ hM η

theorem norm_samplingCLM_apply_le (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M)
    (η : HistorySpace τd n) :
    ‖samplingCLM τd M n hτ hM η‖ ≤ Real.sqrt M * ‖η‖ := by
  rw [samplingCLM, LinearMap.mkContinuous_apply]
  exact norm_samplingLinearMap_le τd M n hτ hM η

/-- Operator norm bound $\|\mathcal{Q}\|_{\infty \to 2} \le \sqrt{M}$ (`main.tex:1323`). -/
theorem norm_samplingCLM_le (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M) :
    ‖samplingCLM τd M n hτ hM‖ ≤ Real.sqrt M :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg M) _

/-- The sampling operator maps the operational domain $W$ into the discretized domain
$\mathcal{Z}$: $\mathcal{Q}(W) \subseteq \mathcal{Z}$ (`main.tex:411`). -/
theorem samplingCLM_mem_discretizedDomain {τd : ℝ} {M n : ℕ} {γ Lθ : ℝ}
    (hτ : 0 < τd) (hM : 2 ≤ M) {η : HistorySpace τd n}
    (hη : η ∈ operationalDomain τd n γ Lθ) :
    samplingCLM τd M n hτ hM η ∈ discretizedDomain τd M n γ Lθ := by
  rw [mem_operationalDomain_iff] at hη
  rw [mem_discretizedDomain_iff]
  refine ⟨(blockSupNorm_samplingCLM_le τd M n hτ hM η).trans hη.1, fun j ↦ ?_⟩
  simp only [blockProj_samplingCLM]
  have hlip := hη.2 (gridPoint τd M hτ hM ⟨j.1 + 1, by omega⟩)
    (gridPoint τd M hτ hM ⟨j.1, by omega⟩)
  have hdiff : |(gridPoint τd M hτ hM ⟨j.1 + 1, by omega⟩ : ℝ) -
      (gridPoint τd M hτ hM ⟨j.1, by omega⟩ : ℝ)| = gridSpacing τd M := by
    rw [coe_gridPoint, coe_gridPoint, gridPointVal_succ_sub,
      abs_of_pos (gridSpacing_pos hτ hM)]
  rwa [hdiff] at hlip

/-! ### 2. Piecewise-Affine Reconstruction Operator $\mathcal{R}$ -/

/-- Clamped piecewise-affine ramp weight
$\alpha_k(\theta) := \min(1, \max(0, (\theta - \theta_k) / \delta(M))) \in [0, 1]$ on the $k$-th
grid subinterval $[\theta_k, \theta_{k+1}]$. -/
noncomputable def segmentRamp (τd : ℝ) (M : ℕ) (k : Fin (M - 1)) (θ : ℝ) : ℝ :=
  min 1 (max 0 ((θ - gridPointVal τd M ⟨k.1, by omega⟩) / gridSpacing τd M))

private lemma continuous_segmentRamp (τd : ℝ) (M : ℕ) (k : Fin (M - 1)) :
    Continuous (segmentRamp τd M k) := by
  change Continuous fun θ ↦
    min 1 (max 0 ((θ - gridPointVal τd M ⟨k.1, by omega⟩) / gridSpacing τd M))
  fun_prop

private lemma segmentRamp_mono {τd : ℝ} {M : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M)
    (k : Fin (M - 1)) {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) :
    segmentRamp τd M k θ₁ ≤ segmentRamp τd M k θ₂ :=
  min_le_min le_rfl (max_le_max le_rfl
    (div_le_div_of_nonneg_right (sub_le_sub_right hθ _) (gridSpacing_pos hτ hM).le))

private lemma segmentRamp_eq_one_of_le {τd : ℝ} {M : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M)
    (k : Fin (M - 1)) {θ : ℝ} (hθ : gridPointVal τd M ⟨k.1 + 1, by omega⟩ ≤ θ) :
    segmentRamp τd M k θ = 1 := by
  have hδ : 0 < gridSpacing τd M := gridSpacing_pos hτ hM
  have h1 : 1 ≤ (θ - gridPointVal τd M ⟨k.1, by omega⟩) / gridSpacing τd M := by
    rw [one_le_div hδ, ← gridPointVal_succ_sub τd M k]; linarith
  rw [segmentRamp, max_eq_right (by linarith), min_eq_left h1]

private lemma segmentRamp_eq_zero_of_le {τd : ℝ} {M : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M)
    (k : Fin (M - 1)) {θ : ℝ} (hθ : θ ≤ gridPointVal τd M ⟨k.1, by omega⟩) :
    segmentRamp τd M k θ = 0 := by
  have h0 : (θ - gridPointVal τd M ⟨k.1, by omega⟩) / gridSpacing τd M ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hθ) (gridSpacing_pos hτ hM).le
  rw [segmentRamp, max_eq_left h0, min_eq_right zero_le_one]

private lemma segmentRamp_eq_of_mem_Icc {τd : ℝ} {M : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M)
    (k : Fin (M - 1)) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (gridPointVal τd M ⟨k.1, by omega⟩)
      (gridPointVal τd M ⟨k.1 + 1, by omega⟩)) :
    segmentRamp τd M k θ = (θ - gridPointVal τd M ⟨k.1, by omega⟩) / gridSpacing τd M := by
  have hδ : 0 < gridSpacing τd M := gridSpacing_pos hτ hM
  have h0 : 0 ≤ (θ - gridPointVal τd M ⟨k.1, by omega⟩) / gridSpacing τd M :=
    div_nonneg (sub_nonneg.mpr hθ.1) hδ.le
  have h1 : (θ - gridPointVal τd M ⟨k.1, by omega⟩) / gridSpacing τd M ≤ 1 := by
    rw [div_le_one hδ, ← gridPointVal_succ_sub τd M k]; linarith [hθ.2]
  rw [segmentRamp, max_eq_right h0, min_eq_right h1]

private lemma gridPointVal_mono {τd : ℝ} {M : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M)
    {a b : ℕ} (hab : a ≤ b) (hb : b < M) :
    gridPointVal τd M ⟨a, lt_of_le_of_lt hab hb⟩ ≤ gridPointVal τd M ⟨b, hb⟩ := by
  simp only [gridPointVal_def, add_le_add_iff_left]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) (gridSpacing_pos hτ hM).le

private lemma sum_segmentRamp_smul_eq_of_mem_Icc {τd : ℝ} {M : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M)
    {V : Type*} [AddCommGroup V] [Module ℝ V] (g : Fin (M - 1) → V) (j : Fin (M - 1)) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (gridPointVal τd M ⟨j.1, by omega⟩)
      (gridPointVal τd M ⟨j.1 + 1, by omega⟩)) :
    ∑ k : Fin (M - 1), segmentRamp τd M k θ • g k =
      (∑ k : Fin (M - 1), if k.1 < j.1 then g k else 0) +
        ((θ - gridPointVal τd M ⟨j.1, by omega⟩) / gridSpacing τd M) • g j := by
  have hterm : ∀ k : Fin (M - 1),
      segmentRamp τd M k θ • g k =
        if k.1 < j.1 then g k
        else if k = j then ((θ - gridPointVal τd M ⟨j.1, by omega⟩) / gridSpacing τd M) • g j
        else 0 := by
    intro k
    rcases lt_trichotomy k.1 j.1 with hlt | heq | hgt
    · have hk1 : gridPointVal τd M ⟨k.1 + 1, by omega⟩ ≤ θ :=
        (gridPointVal_mono hτ hM (Nat.succ_le_of_lt hlt) (by omega)).trans hθ.1
      simp [hlt, segmentRamp_eq_one_of_le hτ hM k hk1]
    · have hkj : k = j := Fin.ext heq
      subst hkj; simp [segmentRamp_eq_of_mem_Icc hτ hM k hθ]
    · have hkj : k ≠ j := fun h ↦ ne_of_gt hgt (congrArg Fin.val h)
      have hk0 : θ ≤ gridPointVal τd M ⟨k.1, by omega⟩ :=
        hθ.2.trans (gridPointVal_mono hτ hM (Nat.succ_le_of_lt hgt) (by omega))
      simp [not_lt_of_gt hgt, hkj, segmentRamp_eq_zero_of_le hτ hM k hk0]
  simp_rw [hterm]
  trans (∑ k : Fin (M - 1), if k.1 < j.1 then g k else 0) +
    (∑ k : Fin (M - 1), if k = j then
      ((θ - gridPointVal τd M ⟨j.1, by omega⟩) / gridSpacing τd M) • g j else 0)
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hlt : k.1 < j.1
    · simp [hlt, show k ≠ j from fun h ↦ ne_of_lt hlt (congrArg Fin.val h)]
    · simp [hlt]
  · simp

/-- The piecewise-affine reconstruction function $\mathcal{R}(\zeta) \in \mathscr{C}$
(Eq. (3), `main.tex:413–418`). -/
noncomputable def reconstructionFun (τd : ℝ) (M n : ℕ) (hM : 2 ≤ M)
    (ζ : DiscretizedSpace M n) : HistorySpace τd n :=
  ⟨fun θ ↦ blockProj ζ ⟨0, by omega⟩ +
      ∑ k : Fin (M - 1), segmentRamp τd M k θ.1 •
        (blockProj ζ ⟨k.1 + 1, by omega⟩ - blockProj ζ ⟨k.1, by omega⟩),
   by
     have hcont : ∀ k : Fin (M - 1),
         Continuous (fun θ : Set.Icc (-τd) 0 ↦ segmentRamp τd M k θ.1) :=
       fun k ↦ (continuous_segmentRamp τd M k).comp continuous_subtype_val
     fun_prop⟩

@[simp, grind =]
theorem reconstructionFun_apply (τd : ℝ) (M n : ℕ) (hM : 2 ≤ M)
    (ζ : DiscretizedSpace M n) (θ : Set.Icc (-τd) 0) :
    reconstructionFun τd M n hM ζ θ =
      blockProj ζ ⟨0, by omega⟩ +
        ∑ k : Fin (M - 1), segmentRamp τd M k θ.1 •
          (blockProj ζ ⟨k.1 + 1, by omega⟩ - blockProj ζ ⟨k.1, by omega⟩) := by rfl

/-- On each subinterval $[\theta_j, \theta_{j+1}]$, `reconstructionFun` agrees with the exact
piecewise-affine interpolation formula Eq. (3) (`\label{eq:recon}`, `main.tex:415`):
$\mathcal{R}(\zeta)(\theta) = \zeta_j +
\frac{\theta - \theta_j}{\delta(M)}(\zeta_{j+1} - \zeta_j)$. -/
theorem reconstructionFun_apply_of_mem_Icc {τd : ℝ} {M n : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M)
    (ζ : DiscretizedSpace M n) (j : Fin (M - 1)) (θ : Set.Icc (-τd) 0)
    (hθ : θ.1 ∈ Set.Icc (gridPointVal τd M ⟨j.1, by omega⟩)
      (gridPointVal τd M ⟨j.1 + 1, by omega⟩)) :
    reconstructionFun τd M n hM ζ θ =
      blockProj ζ ⟨j.1, by omega⟩ +
        ((θ.1 - gridPointVal τd M ⟨j.1, by omega⟩) / gridSpacing τd M) •
          (blockProj ζ ⟨j.1 + 1, by omega⟩ - blockProj ζ ⟨j.1, by omega⟩) := by
  let d : Fin (M - 1) → EuclideanSpace ℝ (Fin n) := fun k ↦
    blockProj ζ ⟨k.1 + 1, by omega⟩ - blockProj ζ ⟨k.1, by omega⟩
  have htele : ∀ (m : ℕ) (hm : m ≤ M - 1),
      blockProj ζ ⟨0, by omega⟩ + (∑ k : Fin (M - 1), if k.1 < m then d k else 0) =
        blockProj ζ ⟨m, by omega⟩ := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hstep : (∑ k : Fin (M - 1), if k.1 < m + 1 then d k else 0) =
          (∑ k : Fin (M - 1), if k.1 < m then d k else 0) + d ⟨m, by omega⟩ := by
        trans (∑ k : Fin (M - 1), if k.1 < m then d k else 0) +
          (∑ k : Fin (M - 1), if k = ⟨m, by omega⟩ then d ⟨m, by omega⟩ else 0)
        · rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rcases lt_trichotomy k.1 m with hlt | heq | hgt
          · simp [hlt, Nat.lt_succ_of_lt hlt,
              show k ≠ ⟨m, by omega⟩ from fun h ↦ ne_of_lt hlt (congrArg Fin.val h)]
          · have hkm : k = ⟨m, by omega⟩ := Fin.ext heq
            simp [hkm]
          · simp [not_lt_of_gt hgt, show ¬ k.1 < m + 1 by omega,
              show k ≠ ⟨m, by omega⟩ from fun h ↦ ne_of_gt hgt (congrArg Fin.val h)]
        · simp
      rw [hstep, ← add_assoc, ih (by omega)]; simp [d]
  rw [reconstructionFun_apply, sum_segmentRamp_smul_eq_of_mem_Icc hτ hM d j hθ, ← add_assoc,
    htele j.1 (le_of_lt j.2)]

/-- Every point $\theta \in [-\tau_d, 0]$ lies in at least one grid subinterval
$[\theta_j, \theta_{j+1}]$ for $j \in \{0, \dots, M-2\}$. -/
theorem exists_gridSubinterval_mem {τd : ℝ} {M : ℕ} (hM : 2 ≤ M)
    (θ : Set.Icc (-τd) 0) :
    ∃ j : Fin (M - 1),
      θ.1 ∈ Set.Icc (gridPointVal τd M ⟨j.1, by omega⟩)
        (gridPointVal τd M ⟨j.1 + 1, by omega⟩) := by
  have hcov : ∀ (m : ℕ) (hm : 1 ≤ m) (hmM : m ≤ M - 1),
      θ.1 ∈ Set.Icc (-τd) (gridPointVal τd M ⟨m, by omega⟩) →
      ∃ j : Fin (M - 1),
        θ.1 ∈ Set.Icc (gridPointVal τd M ⟨j.1, by omega⟩)
          (gridPointVal τd M ⟨j.1 + 1, by omega⟩) := by
    intro m
    induction m with
    | zero => intro hm; omega
    | succ m ih =>
      intro _ hmM hθm
      rcases eq_or_ne m 0 with rfl | hm0
      · exact ⟨⟨0, by omega⟩, by simpa [gridPointVal_def] using hθm⟩
      · rcases le_total θ.1 (gridPointVal τd M ⟨m, by omega⟩) with hle | hge
        · exact ih (by omega) (by omega) ⟨hθm.1, hle⟩
        · exact ⟨⟨m, by omega⟩, hge, hθm.2⟩
  exact hcov (M - 1) (by omega) le_rfl (by rw [gridPointVal_last τd hM]; exact θ.2)

private lemma sum_segmentRamp_eq {τd : ℝ} {M : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M)
    (θ : Set.Icc (-τd) 0) :
    ∑ k : Fin (M - 1), segmentRamp τd M k θ.1 = (θ.1 + τd) / gridSpacing τd M := by
  obtain ⟨j, hj⟩ := exists_gridSubinterval_mem hM θ
  have hsum := sum_segmentRamp_smul_eq_of_mem_Icc hτ hM (fun _ ↦ (1 : ℝ)) j hj
  simp only [smul_eq_mul, mul_one] at hsum
  have hcount : (∑ k : Fin (M - 1), if k.1 < j.1 then (1 : ℝ) else 0) = (j.1 : ℝ) := by
    have hcard : (Finset.univ.filter fun k : Fin (M - 1) ↦ k.1 < j.1) = Finset.Iio j := by
      ext k; simp
    rw [← Finset.sum_filter, hcard, Finset.sum_const, Fin.card_Iio, nsmul_eq_mul, mul_one]
  have hδ : gridSpacing τd M ≠ 0 := (gridSpacing_pos hτ hM).ne'
  rw [hsum, hcount]
  simp only [gridPointVal_def]
  rw [eq_div_iff hδ, add_mul, div_mul_cancel₀ _ hδ]
  ring

/-- The reconstruction map $\mathcal{R}_0 : \mathbb{R}^{nM} \to \mathscr{C}$ as a linear map. -/
noncomputable def reconstructionLinearMap (τd : ℝ) (M n : ℕ) (hM : 2 ≤ M) :
    DiscretizedSpace M n →ₗ[ℝ] HistorySpace τd n where
  toFun := reconstructionFun τd M n hM
  map_add' ζ ξ := by
    ext θ : 1
    simp only [reconstructionFun_apply, ContinuousMap.add_apply, blockProj_add]
    rw [add_add_add_comm, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← smul_add, sub_add_sub_comm]
  map_smul' c ζ := by
    ext θ : 1
    simp only [reconstructionFun_apply, RingHom.id_apply, ContinuousMap.smul_apply, blockProj_smul]
    rw [smul_add, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← smul_sub, smul_comm]

@[simp, grind =]
theorem reconstructionLinearMap_apply (τd : ℝ) (M n : ℕ) (hM : 2 ≤ M)
    (ζ : DiscretizedSpace M n) :
    reconstructionLinearMap τd M n hM ζ = reconstructionFun τd M n hM ζ := by rfl

/-- Uniform norm bound $\|\mathcal{R}(\zeta)\|_\infty \le \|\zeta\|_{b,\infty}$
(Lemma 1(i), `main.tex:424–425, 1256–1272`). -/
theorem norm_reconstructionLinearMap_le_blockSupNorm {τd : ℝ} {M n : ℕ} (hτ : 0 < τd)
    (hM : 2 ≤ M) (ζ : DiscretizedSpace M n) :
    ‖reconstructionLinearMap τd M n hM ζ‖ ≤ blockSupNorm ζ := by
  rw [reconstructionLinearMap_apply, ContinuousMap.norm_le _ (blockSupNorm_nonneg ζ)]
  intro θ
  obtain ⟨j, hj⟩ := exists_gridSubinterval_mem hM θ
  rw [reconstructionFun_apply_of_mem_Icc hτ hM ζ j θ hj]
  set lam := (θ.1 - gridPointVal τd M ⟨j.1, by omega⟩) / gridSpacing τd M
  have hδ : 0 < gridSpacing τd M := gridSpacing_pos hτ hM
  have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hj.1) hδ.le
  have hlam1 : lam ≤ 1 := by
    rw [div_le_one hδ, ← gridPointVal_succ_sub τd M j]; linarith [hj.2]
  have hconv : blockProj ζ ⟨j.1, by omega⟩ +
      lam • (blockProj ζ ⟨j.1 + 1, by omega⟩ - blockProj ζ ⟨j.1, by omega⟩) =
      (1 - lam) • blockProj ζ ⟨j.1, by omega⟩ + lam • blockProj ζ ⟨j.1 + 1, by omega⟩ := by
    rw [sub_smul, one_smul, smul_sub]; abel
  rw [hconv]
  calc
    ‖(1 - lam) • blockProj ζ ⟨j.1, by omega⟩ + lam • blockProj ζ ⟨j.1 + 1, by omega⟩‖
      ≤ (1 - lam) * ‖blockProj ζ ⟨j.1, by omega⟩‖ +
          lam * ‖blockProj ζ ⟨j.1 + 1, by omega⟩‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hlam1),
        Real.norm_of_nonneg hlam0]
    _ ≤ (1 - lam) * blockSupNorm ζ + lam * blockSupNorm ζ :=
      add_le_add
        (mul_le_mul_of_nonneg_left (norm_blockProj_le_blockSupNorm ζ _) (sub_nonneg.mpr hlam1))
        (mul_le_mul_of_nonneg_left (norm_blockProj_le_blockSupNorm ζ _) hlam0)
    _ = blockSupNorm ζ := by ring

/-- The continuous linear piecewise-affine reconstruction operator
$\mathcal{R} : \mathbb{R}^{nM} \to_L[\mathbb{R}] \mathscr{C}$ (Eq. (3),
`main.tex:413–418`). -/
noncomputable def reconstructionCLM (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M) :
    DiscretizedSpace M n →L[ℝ] HistorySpace τd n :=
  (reconstructionLinearMap τd M n hM).mkContinuous 1 fun ζ ↦ by
    rw [one_mul]
    exact (norm_reconstructionLinearMap_le_blockSupNorm hτ hM ζ).trans (blockSupNorm_le_norm ζ)

/-- Definitional unfolding of `reconstructionCLM`. -/
theorem reconstructionCLM_def (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M) :
    reconstructionCLM τd M n hτ hM =
      (reconstructionLinearMap τd M n hM).mkContinuous 1 fun ζ ↦ by
        rw [one_mul]
        exact (norm_reconstructionLinearMap_le_blockSupNorm hτ hM ζ).trans
          (blockSupNorm_le_norm ζ) := by rfl

theorem reconstructionCLM_eq_reconstructionFun (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M)
    (ζ : DiscretizedSpace M n) :
    reconstructionCLM τd M n hτ hM ζ = reconstructionFun τd M n hM ζ := by
  rw [reconstructionCLM, LinearMap.mkContinuous_apply, reconstructionLinearMap_apply]

/-- Exact piecewise-affine formula Eq. (3) (`\label{eq:recon}`, `main.tex:415`) for
$\mathcal{R}(\zeta)(\theta)$ on $[\theta_j, \theta_{j+1}]$. -/
theorem reconstructionCLM_apply_of_mem_Icc {τd : ℝ} {M n : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M)
    (ζ : DiscretizedSpace M n) (j : Fin (M - 1)) (θ : Set.Icc (-τd) 0)
    (hθ : θ.1 ∈ Set.Icc (gridPointVal τd M ⟨j.1, by omega⟩)
      (gridPointVal τd M ⟨j.1 + 1, by omega⟩)) :
    reconstructionCLM τd M n hτ hM ζ θ =
      blockProj ζ ⟨j.1, by omega⟩ +
        ((θ.1 - gridPointVal τd M ⟨j.1, by omega⟩) / gridSpacing τd M) •
          (blockProj ζ ⟨j.1 + 1, by omega⟩ - blockProj ζ ⟨j.1, by omega⟩) := by
  rw [reconstructionCLM_eq_reconstructionFun]
  exact reconstructionFun_apply_of_mem_Icc hτ hM ζ j θ hθ

/-- At every uniform grid point $\theta_j \in \Theta_M$, the reconstructed function evaluates to
$\mathcal{R}(\zeta)(\theta_j) = \zeta_j$ (`main.tex:1274`). -/
@[simp, grind =]
theorem reconstructionCLM_apply_gridPoint {τd : ℝ} {M n : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M)
    (ζ : DiscretizedSpace M n) (j : Fin M) :
    reconstructionCLM τd M n hτ hM ζ (gridPoint τd M hτ hM j) = blockProj ζ j := by
  have hδ : 0 < gridSpacing τd M := gridSpacing_pos hτ hM
  rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt j.2) with hlt | heq
  · have hmem : (gridPoint τd M hτ hM j : ℝ) ∈
        Set.Icc (gridPointVal τd M ⟨j.1, j.2⟩) (gridPointVal τd M ⟨j.1 + 1, by omega⟩) := by
      rw [coe_gridPoint]
      exact ⟨le_rfl, gridPointVal_mono hτ hM (Nat.le_succ j.1) (by omega)⟩
    rw [reconstructionCLM_apply_of_mem_Icc hτ hM ζ ⟨j.1, hlt⟩ (gridPoint τd M hτ hM j) hmem]
    simp
  · have hj_idx : (M - 2) + 1 = j.1 := by omega
    have hj_fin : (⟨(M - 2) + 1, by omega⟩ : Fin M) = j := Fin.ext hj_idx
    have hmem : (gridPoint τd M hτ hM j : ℝ) ∈
        Set.Icc (gridPointVal τd M ⟨M - 2, by omega⟩)
          (gridPointVal τd M ⟨(M - 2) + 1, by omega⟩) := by
      rw [coe_gridPoint, hj_fin]
      exact ⟨gridPointVal_mono hτ hM (by omega) j.2, le_rfl⟩
    rw [reconstructionCLM_apply_of_mem_Icc hτ hM ζ ⟨M - 2, by omega⟩
      (gridPoint τd M hτ hM j) hmem]
    have hdiff : (gridPoint τd M hτ hM j : ℝ) - gridPointVal τd M ⟨M - 2, by omega⟩ =
        gridSpacing τd M := by
      simp only [coe_gridPoint, gridPointVal_def, ← hj_idx, Nat.cast_add, Nat.cast_one]; ring
    rw [hdiff, div_self hδ.ne', one_smul, hj_fin, add_sub_cancel]

/-- The Fréchet derivative of $\mathcal{R}$ at every $\zeta \in \mathbb{R}^{nM}$ equals
$D\mathcal{R}(\zeta) = \mathcal{R}$ (`main.tex:418`). -/
@[grind =]
theorem fderiv_reconstructionCLM (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M)
    (ζ : DiscretizedSpace M n) :
    fderiv ℝ (reconstructionCLM τd M n hτ hM) ζ = reconstructionCLM τd M n hτ hM :=
  ContinuousLinearMap.fderiv _

/-- The second Fréchet derivative of $\mathcal{R}$ vanishes identically: $D^2\mathcal{R} = 0$
(`main.tex:418`). -/
@[simp, grind =]
theorem iteratedFDeriv_two_reconstructionCLM (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M)
    (ζ : DiscretizedSpace M n) :
    iteratedFDeriv ℝ 2 (reconstructionCLM τd M n hτ hM) ζ = 0 := by
  have hconst : fderiv ℝ (iteratedFDeriv ℝ 1 (reconstructionCLM τd M n hτ hM)) ζ = 0 := by
    have heq : iteratedFDeriv ℝ 1 (reconstructionCLM τd M n hτ hM) =
        fun _ ↦ (continuousMultilinearCurryFin1 ℝ (DiscretizedSpace M n)
          (HistorySpace τd n)).symm (reconstructionCLM τd M n hτ hM) := by
      ext x m; simp [iteratedFDeriv_one_apply]
    rw [heq, fderiv_const_apply]
  ext m : 1
  rw [iteratedFDeriv_succ_apply_left, hconst]
  simp

/-! ### 3. Proof of Lemma 1 (`\label{lem1}`, `main.tex:421–432, 1240–1310`) -/

/-- **Lemma 1(i), Lipschitz contraction (`\label{lem1}`, `main.tex:424–425, 1256–1272`)**:
$\|\mathcal{R}(\zeta) - \mathcal{R}(\xi)\|_\infty \le \|\zeta - \xi\|_{b,\infty}$ for all
$\zeta, \xi \in \mathbb{R}^{nM}$. -/
theorem norm_reconstructionCLM_sub_le {τd : ℝ} {M n : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M)
    (ζ ξ : DiscretizedSpace M n) :
    ‖reconstructionCLM τd M n hτ hM ζ - reconstructionCLM τd M n hτ hM ξ‖ ≤
      blockSupNorm (ζ - ξ) := by
  rw [← map_sub, reconstructionCLM, LinearMap.mkContinuous_apply]
  exact norm_reconstructionLinearMap_le_blockSupNorm hτ hM (ζ - ξ)

/-- Norm comparison $\|\mathcal{R}(h)\|_\infty \le \|h\|_{b,\infty} \le \|h\|$ for every
$h \in \mathbb{R}^{nM}$ (`main.tex:1323`). -/
theorem norm_reconstructionCLM_apply_le {τd : ℝ} {M n : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M)
    (h : DiscretizedSpace M n) :
    ‖reconstructionCLM τd M n hτ hM h‖ ≤ blockSupNorm h := by
  rw [reconstructionCLM, LinearMap.mkContinuous_apply]
  exact norm_reconstructionLinearMap_le_blockSupNorm hτ hM h

theorem norm_reconstructionCLM_apply_le_norm {τd : ℝ} {M n : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M)
    (h : DiscretizedSpace M n) :
    ‖reconstructionCLM τd M n hτ hM h‖ ≤ ‖h‖ :=
  (norm_reconstructionCLM_apply_le hτ hM h).trans (blockSupNorm_le_norm h)

/-- The operator norm of $\mathcal{R} : \mathbb{R}^{nM} \to_L[\mathbb{R}] \mathscr{C}$ is bounded
by $1$ (`main.tex:1323`). -/
theorem norm_reconstructionCLM_le_one {τd : ℝ} {M n : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M) :
    ‖reconstructionCLM τd M n hτ hM‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- **Lemma 1(i), domain invariance (`\label{lem1}`, `main.tex:423, 1240–1254`)**:
the reconstruction operator maps $\mathcal{Z}$ into $W$, i.e.,
$\mathcal{R}(\mathcal{Z}) \subseteq W$. -/
theorem reconstructionCLM_mem_operationalDomain {τd : ℝ} {M n : ℕ} {γ Lθ : ℝ}
    (hτ : 0 < τd) (hM : 2 ≤ M) {ζ : DiscretizedSpace M n}
    (hζ : ζ ∈ discretizedDomain τd M n γ Lθ) :
    reconstructionCLM τd M n hτ hM ζ ∈ operationalDomain τd n γ Lθ := by
  rw [mem_discretizedDomain_iff] at hζ
  rw [mem_operationalDomain_iff]
  refine ⟨(norm_reconstructionCLM_apply_le hτ hM ζ).trans hζ.1, fun θ₁ θ₂ ↦ ?_⟩
  have hδ : 0 < gridSpacing τd M := gridSpacing_pos hτ hM
  have hlip_le : ∀ a b : Set.Icc (-τd) 0, a.1 ≤ b.1 →
      ‖reconstructionCLM τd M n hτ hM ζ b - reconstructionCLM τd M n hτ hM ζ a‖ ≤
        Lθ * (b.1 - a.1) := by
    intro a b hab
    have hdiff : reconstructionCLM τd M n hτ hM ζ b - reconstructionCLM τd M n hτ hM ζ a =
        ∑ k : Fin (M - 1), (segmentRamp τd M k b.1 - segmentRamp τd M k a.1) •
          (blockProj ζ ⟨k.1 + 1, by omega⟩ - blockProj ζ ⟨k.1, by omega⟩) := by
      simp only [reconstructionCLM_eq_reconstructionFun, reconstructionFun_apply]
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [← sub_smul]
    rw [hdiff]
    calc
      ‖∑ k : Fin (M - 1), (segmentRamp τd M k b.1 - segmentRamp τd M k a.1) •
          (blockProj ζ ⟨k.1 + 1, by omega⟩ - blockProj ζ ⟨k.1, by omega⟩)‖
        ≤ ∑ k : Fin (M - 1),
            ‖(segmentRamp τd M k b.1 - segmentRamp τd M k a.1) •
              (blockProj ζ ⟨k.1 + 1, by omega⟩ - blockProj ζ ⟨k.1, by omega⟩)‖ :=
        norm_sum_le _ _
      _ = ∑ k : Fin (M - 1),
            (segmentRamp τd M k b.1 - segmentRamp τd M k a.1) *
              ‖blockProj ζ ⟨k.1 + 1, by omega⟩ - blockProj ζ ⟨k.1, by omega⟩‖ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (segmentRamp_mono hτ hM k hab))]
      _ ≤ ∑ k : Fin (M - 1),
            (segmentRamp τd M k b.1 - segmentRamp τd M k a.1) * (Lθ * gridSpacing τd M) :=
        Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (hζ.2 k) (sub_nonneg.mpr (segmentRamp_mono hτ hM k hab))
      _ = ((∑ k : Fin (M - 1), segmentRamp τd M k b.1) -
            (∑ k : Fin (M - 1), segmentRamp τd M k a.1)) * (Lθ * gridSpacing τd M) := by
        rw [← Finset.sum_mul, Finset.sum_sub_distrib]
      _ = ((b.1 + τd) / gridSpacing τd M - (a.1 + τd) / gridSpacing τd M) *
            (Lθ * gridSpacing τd M) := by
        rw [sum_segmentRamp_eq hτ hM b, sum_segmentRamp_eq hτ hM a]
      _ = Lθ * (b.1 - a.1) := by
        have hδne : gridSpacing τd M ≠ 0 := hδ.ne'
        rw [← sub_div, add_sub_add_right_eq_sub, div_eq_mul_inv]
        calc
          (b.1 - a.1) * (gridSpacing τd M)⁻¹ * (Lθ * gridSpacing τd M)
            = Lθ * (b.1 - a.1) * (gridSpacing τd M * (gridSpacing τd M)⁻¹) := by ring
          _ = Lθ * (b.1 - a.1) := by rw [mul_inv_cancel₀ hδne, mul_one]
  rcases le_total θ₁.1 θ₂.1 with hle | hge
  · rw [norm_sub_rev, ← abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hlip_le θ₁ θ₂ hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hge)]
    exact hlip_le θ₂ θ₁ hge

/-- **Lemma 1(ii) (`\label{lem1}`, `main.tex:426, 1274`)**:
the composition $\mathcal{Q} \circ \mathcal{R}$ is the identity operator on $\mathbb{R}^{nM}$
(and in particular on $\mathcal{Z}$). -/
@[simp, grind =]
theorem samplingCLM_comp_reconstructionCLM (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M) :
    (samplingCLM τd M n hτ hM).comp (reconstructionCLM τd M n hτ hM) =
      ContinuousLinearMap.id ℝ (DiscretizedSpace M n) := by
  ext ζ : 1
  refine discretizedSpace_ext_blockProj fun j ↦ ?_
  simp

@[simp, grind =]
theorem samplingCLM_reconstructionCLM_apply (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M)
    (ζ : DiscretizedSpace M n) :
    samplingCLM τd M n hτ hM (reconstructionCLM τd M n hτ hM ζ) = ζ :=
  congrFun (congrArg DFunLike.coe (samplingCLM_comp_reconstructionCLM τd M n hτ hM)) ζ

/-- The continuous linear projection operator $\mathcal{P} := \mathcal{R} \circ \mathcal{Q} :
\mathscr{C} \to_L[\mathbb{R}] \mathscr{C}$ (Lemma 1(iii), `main.tex:427`). -/
noncomputable def projectionCLM (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M) :
    HistorySpace τd n →L[ℝ] HistorySpace τd n :=
  (reconstructionCLM τd M n hτ hM).comp (samplingCLM τd M n hτ hM)

/-- Definitional unfolding of `projectionCLM`. -/
theorem projectionCLM_def (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M) :
    projectionCLM τd M n hτ hM =
      (reconstructionCLM τd M n hτ hM).comp (samplingCLM τd M n hτ hM) := by rfl

@[simp, grind =]
theorem projectionCLM_apply (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M)
    (η : HistorySpace τd n) :
    projectionCLM τd M n hτ hM η =
      reconstructionCLM τd M n hτ hM (samplingCLM τd M n hτ hM η) := by rfl

/-- **Lemma 1(iii), idempotence (`\label{lem1}`, `main.tex:427, 1278–1280`)**:
$\mathcal{P} = \mathcal{R} \circ \mathcal{Q}$ is a projection ($\mathcal{P} \circ \mathcal{P} =
\mathcal{P}$). -/
@[simp, grind =]
theorem projectionCLM_comp_projectionCLM (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M) :
    (projectionCLM τd M n hτ hM).comp (projectionCLM τd M n hτ hM) =
      projectionCLM τd M n hτ hM := by
  ext η : 1; simp [projectionCLM]

@[grind =]
theorem projectionCLM_projectionCLM_apply (τd : ℝ) (M n : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M)
    (η : HistorySpace τd n) :
    projectionCLM τd M n hτ hM (projectionCLM τd M n hτ hM η) =
      projectionCLM τd M n hτ hM η := by
  simp [projectionCLM]

/-- **Lemma 1(iii), domain invariance (`\label{lem1}`, `main.tex:427, 1278`)**:
$\mathcal{P}$ maps the operational domain $W$ into $W$ ($\mathcal{P}(W) \subseteq W$). -/
theorem projectionCLM_mem_operationalDomain {τd : ℝ} {M n : ℕ} {γ Lθ : ℝ}
    (hτ : 0 < τd) (hM : 2 ≤ M) {η : HistorySpace τd n}
    (hη : η ∈ operationalDomain τd n γ Lθ) :
    projectionCLM τd M n hτ hM η ∈ operationalDomain τd n γ Lθ :=
  reconstructionCLM_mem_operationalDomain hτ hM (samplingCLM_mem_discretizedDomain hτ hM hη)

/-- **Lemma 1(iii), uniform approximation bound (`\label{lem1}`, `main.tex:427–431, 1280–1309`)**:
for every $\eta \in W$, $\|\eta - \mathcal{P}(\eta)\|_\infty \le L_\theta\,\delta(M)$. -/
theorem norm_sub_projectionCLM_le {τd : ℝ} {M n : ℕ} {γ Lθ : ℝ}
    (hτ : 0 < τd) (hM : 2 ≤ M) (hL : 0 ≤ Lθ) {η : HistorySpace τd n}
    (hη : η ∈ operationalDomain τd n γ Lθ) :
    ‖η - projectionCLM τd M n hτ hM η‖ ≤ Lθ * gridSpacing τd M := by
  rw [mem_operationalDomain_iff] at hη
  have hδ : 0 < gridSpacing τd M := gridSpacing_pos hτ hM
  rw [ContinuousMap.norm_le _ (mul_nonneg hL hδ.le)]
  intro θ
  obtain ⟨j, hj⟩ := exists_gridSubinterval_mem hM θ
  change ‖η θ - reconstructionCLM τd M n hτ hM (samplingCLM τd M n hτ hM η) θ‖ ≤
    Lθ * gridSpacing τd M
  rw [reconstructionCLM_apply_of_mem_Icc hτ hM (samplingCLM τd M n hτ hM η) j θ hj]
  simp only [blockProj_samplingCLM]
  set θ₀ := gridPoint τd M hτ hM ⟨j.1, by omega⟩
  set θ₁ := gridPoint τd M hτ hM ⟨j.1 + 1, by omega⟩
  set lam := (θ.1 - gridPointVal τd M ⟨j.1, by omega⟩) / gridSpacing τd M
  have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hj.1) hδ.le
  have hlam1 : lam ≤ 1 := by
    rw [div_le_one hδ, ← gridPointVal_succ_sub τd M j]; linarith [hj.2]
  have hsplit : η θ - (η θ₀ + lam • (η θ₁ - η θ₀)) =
      (1 - lam) • (η θ - η θ₀) + lam • (η θ - η θ₁) := by
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hdist0 : |θ.1 - θ₀.1| = lam * gridSpacing τd M := by
    dsimp [θ₀]; rw [coe_gridPoint, abs_of_nonneg (sub_nonneg.mpr hj.1)]
    exact (div_mul_cancel₀ _ hδ.ne').symm
  have hdist1 : |θ.1 - θ₁.1| = (1 - lam) * gridSpacing τd M := by
    dsimp [θ₁]; rw [coe_gridPoint, abs_of_nonpos (sub_nonpos.mpr hj.2)]
    have hstep : gridPointVal τd M ⟨j.1 + 1, by omega⟩ -
        gridPointVal τd M ⟨j.1, by omega⟩ = gridSpacing τd M := gridPointVal_succ_sub τd M j
    dsimp [lam]
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hδ.ne', ← hstep]; ring
  have h2lam : 2 * lam * (1 - lam) ≤ 1 := by nlinarith [sq_nonneg (2 * lam - 1)]
  rw [hsplit]
  calc
    ‖(1 - lam) • (η θ - η θ₀) + lam • (η θ - η θ₁)‖
      ≤ (1 - lam) * ‖η θ - η θ₀‖ + lam * ‖η θ - η θ₁‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hlam1),
        Real.norm_of_nonneg hlam0]
    _ ≤ (1 - lam) * (Lθ * |θ.1 - θ₀.1|) + lam * (Lθ * |θ.1 - θ₁.1|) :=
      add_le_add (mul_le_mul_of_nonneg_left (hη.2 θ θ₀) (sub_nonneg.mpr hlam1))
        (mul_le_mul_of_nonneg_left (hη.2 θ θ₁) hlam0)
    _ = (2 * lam * (1 - lam)) * (Lθ * gridSpacing τd M) := by rw [hdist0, hdist1]; ring
    _ ≤ 1 * (Lθ * gridSpacing τd M) := mul_le_mul_of_nonneg_right h2lam (mul_nonneg hL hδ.le)
    _ = Lθ * gridSpacing τd M := one_mul _

end Papers.arxiv_2604_03086
