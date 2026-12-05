module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry M. Polyakov, "Spectral asymptotics
   for two-term even-order differential operators with homogeneous delay", arXiv:2606.21263v1,
   https://arxiv.org/abs/2606.21263. Original paper copyright (c) 2026 Dmitry M. Polyakov,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_21263.TruncatedTransform

/-!
# Section 7 (Appendix), Part 2: Theorem 11, Block Spectral Decomposition, and Large-$n$ Asymptotics

This module formalizes the second half of Section 7 (Appendix, lines 895–988) and Remark 4
(lines 236–240) of `arXiv:2606.21263v1`:

1. **Theorem 11 (lines 896–918)**: for an arbitrary constant
   $c_0 \in \mathbb{R}$ and any base index $l_0 \in \mathbb{N}$, there exists a cutoff
   $l \ge l_0 + 1$ independent of $\alpha \in (0, 1)$ such that $\mathcal{H}(\alpha)$ is similar
   to $\mathcal{A} - J_l\mathcal{X}_{*,l}$ via $I + \Gamma_l\mathcal{X}_{*,l}$.
2. **Block invariance (Eq. (7.2)) and spectral union decomposition (Eq. (7.3))**:
   invariance of $\mathfrak{H}_{(l)} = \mathrm{Im}\,\mathcal{P}_{(l)}$ and
   $\mathfrak{H}_n = \mathrm{Im}\,\mathcal{P}_n$ ($n \ge l$), and
   $$\sigma(\mathcal{H}(\alpha)) = \sigma(\mathfrak{A}_{(l)}) \cup \{\lambda_{l,n} \mid n \ge l\}.$$
3. **Remark 4 and high-mode eigenvalue asymptotics (lines 967–988)**:
   for arbitrary $c_0 \in \mathbb{R}$, all eigenvalues $\lambda_{N_0, n}$ with $n \ge N_0$ satisfy
   the exact asymptotic expansions (2.4) and (2.6) of Theorem 2 with
   uniform remainder bound $|R_{N_0, n}| \le \frac{80 c_0^3}{\pi^{4k} (\mathrm{idx}(n))^{4k - 2}}$.
-/

public section

namespace Papers.arxiv_2606_21263

open MeasureTheory Set Filter Topology Complex ContinuousLinearMap
open scoped ENNReal NNReal Real InnerProductSpace

/-! ### Section 1: Large Cutoff Smallness and Theorem 11 (Lines 896–918) -/

/-- The large-cutoff contraction condition `9 * (2 / tailSpectralBound bc k l) * max c₀ 0 < 1`
(Strengthening Eq. (7.1) `< 1/4` to ensure the strict contraction on the closed ball
$\overline{B}(\mathcal{B}(\alpha), 3\|\mathcal{B}(\alpha)\|)$ of `theorem4_similarity_on_ball3`;
independent of the delay parameter $\alpha \in (0, 1)$). -/
def IsLargeEnoughCutoff (bc : BoundaryType) (k l : ℕ) (c₀ : ℝ) : Prop :=
  18 * max c₀ 0 / tailSpectralBound bc k l < 1

theorem isLargeEnoughCutoff_def (bc : BoundaryType) (k l : ℕ) (c₀ : ℝ) :
    IsLargeEnoughCutoff bc k l c₀ ↔ 18 * max c₀ 0 / tailSpectralBound bc k l < 1 := by rfl

theorem norm_truncatedDiagTransform_ge_one (bc : BoundaryType) (l : ℕ) :
    1 ≤ ‖truncatedDiagTransform bc l‖ :=
  (norm_truncatedDiagTransform_eq_one bc l).ge

theorem contraction_cond_of_isLargeEnoughCutoff (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {l : ℕ} {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hl : IsLargeEnoughCutoff bc k l c₀) :
    9 * (2 / tailSpectralBound bc k l) * max 1 ‖truncatedDiagTransform bc l‖ *
      ‖perturbationOp V α‖ < 1 := by
  have hc0 : 0 ≤ c₀ := (norm_nonneg (perturbationOp V α)).trans (norm_perturbationOp_le hα hV)
  have hmax : max c₀ 0 = c₀ := max_eq_left hc0
  have hgap : 0 < tailSpectralBound bc k l := tailSpectralBound_pos bc hk l
  have hJ : max 1 ‖truncatedDiagTransform bc l‖ = 1 := by
    rw [norm_truncatedDiagTransform_eq_one, max_self]
  have hB : ‖perturbationOp V α‖ ≤ c₀ := norm_perturbationOp_le hα hV
  have hl' : 18 * c₀ / tailSpectralBound bc k l < 1 := by
    rwa [isLargeEnoughCutoff_def, hmax] at hl
  rw [hJ, mul_one]
  calc 9 * (2 / tailSpectralBound bc k l) * ‖perturbationOp V α‖
      = (18 / tailSpectralBound bc k l) * ‖perturbationOp V α‖ := by ring
    _ ≤ (18 / tailSpectralBound bc k l) * c₀ :=
        mul_le_mul_of_nonneg_left hB (by positivity)
    _ = 18 * c₀ / tailSpectralBound bc k l := by ring
    _ < 1 := hl'

/-- Section 7 lines 911–914: since $\tilde{\gamma}_l^{-1} \to 0$ as $l \to \infty$, for any
constant $c_0 \in \mathbb{R}$ and any base cutoff $l_0 \in \mathbb{N}$ there exists
$N_0 \ge l_0 + 1$ independent of $\alpha \in (0, 1)$ such that `IsLargeEnoughCutoff bc k l c₀`
holds for all $l \ge N_0$. -/
theorem exists_isLargeEnoughCutoff (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    (c₀ : ℝ) (l₀ : ℕ) :
    ∃ N₀ : ℕ, l₀ + 1 ≤ N₀ ∧ ∀ l ≥ N₀, IsLargeEnoughCutoff bc k l c₀ := by
  obtain ⟨M, hM⟩ := exists_nat_gt (18 * max c₀ 0)
  refine ⟨max (l₀ + 1) (M + 1), le_max_left _ _, fun l hl ↦ ?_⟩
  rw [isLargeEnoughCutoff_def]
  have hl1 : 1 ≤ l := by
    have : l₀ + 1 ≤ l := (le_max_left _ _).trans hl
    omega
  have hlM : M + 1 ≤ l := (le_max_right _ _).trans hl
  rw [tailSpectralBound_of_pos bc k hl1]
  have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  have hpi_pow : (1 : ℝ) ≤ Real.pi ^ (2 * k) := one_le_pow₀ hpi1
  have hidx_ge : l ≤ modeNatIndex bc l := modeNatIndex_ge_self bc l
  have hidx1 : (1 : ℝ) ≤ (modeNatIndex bc l : ℝ) := by
    have : 1 ≤ modeNatIndex bc l := hl1.trans hidx_ge
    exact_mod_cast this
  have h2k : 1 ≤ 2 * k - 1 := by omega
  have hpow_ge : (modeNatIndex bc l : ℝ) ≤ (modeNatIndex bc l : ℝ) ^ (2 * k - 1) := by
    calc (modeNatIndex bc l : ℝ)
        = (modeNatIndex bc l : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (modeNatIndex bc l : ℝ) ^ (2 * k - 1) := pow_le_pow_right₀ hidx1 h2k
  have hdenom_ge : (M : ℝ) < Real.pi ^ (2 * k) * (modeNatIndex bc l : ℝ) ^ (2 * k - 1) := by
    have hMl : (M : ℝ) < (modeNatIndex bc l : ℝ) := by
      have : M < modeNatIndex bc l :=
        (Nat.lt_succ_self M).trans_le (hlM.trans hidx_ge)
      exact_mod_cast this
    calc (M : ℝ)
        < (modeNatIndex bc l : ℝ) := hMl
      _ ≤ (modeNatIndex bc l : ℝ) ^ (2 * k - 1) := hpow_ge
      _ = 1 * (modeNatIndex bc l : ℝ) ^ (2 * k - 1) := (one_mul _).symm
      _ ≤ Real.pi ^ (2 * k) * (modeNatIndex bc l : ℝ) ^ (2 * k - 1) :=
          mul_le_mul_of_nonneg_right hpi_pow (by positivity)
  have hdenom_pos : 0 < Real.pi ^ (2 * k) * (modeNatIndex bc l : ℝ) ^ (2 * k - 1) := by
    have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    linarith
  rw [div_lt_one hdenom_pos]
  linarith

/-- The unique fixed point $\mathcal{X}_{*,l} \in B(L^2(0, 1))$ of the nonlinear equation
(5.7) with $(J, \Gamma) = (J_l, \Gamma_l)$ in
$\overline{B}(\mathcal{B}(\alpha), 3\|\mathcal{B}(\alpha)\|)$ (Theorem 11, lines 899–902). -/
noncomputable def truncatedSimilarityFixedPoint (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {l : ℕ} {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hl : IsLargeEnoughCutoff bc k l c₀) :
    L2UnitInterval →L[ℂ] L2UnitInterval :=
  have hadm := isAdmissibleTriple_truncated bc hk l
  similarityFixedPointBall3 (Γ := truncatedFriedrichsTransform bc k l)
    hadm.gamma_pos hadm.norm_gamma_le (contraction_cond_of_isLargeEnoughCutoff bc hk hα hV hl)

theorem truncatedSimilarityFixedPoint_mem_closedBall (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {l : ℕ} {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hl : IsLargeEnoughCutoff bc k l c₀) :
    truncatedSimilarityFixedPoint bc hk hα hV hl ∈
      Metric.closedBall (perturbationOp V α) (3 * ‖perturbationOp V α‖) := by
  have hadm := isAdmissibleTriple_truncated bc hk l
  exact similarityFixedPointBall3_mem_closedBall (Γ := truncatedFriedrichsTransform bc k l)
    hadm.gamma_pos hadm.norm_gamma_le (contraction_cond_of_isLargeEnoughCutoff bc hk hα hV hl)

theorem similarityPhiMap_truncatedSimilarityFixedPoint (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {l : ℕ} {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hl : IsLargeEnoughCutoff bc k l c₀) :
    similarityPhiMap (perturbationOp V α) (truncatedDiagTransform bc l)
      (truncatedFriedrichsTransform bc k l)
      (truncatedSimilarityFixedPoint bc hk hα hV hl) =
      truncatedSimilarityFixedPoint bc hk hα hV hl := by
  have hadm := isAdmissibleTriple_truncated bc hk l
  exact similarityPhiMap_similarityFixedPointBall3 (Γ := truncatedFriedrichsTransform bc k l)
    hadm.gamma_pos hadm.norm_gamma_le (contraction_cond_of_isLargeEnoughCutoff bc hk hα hV hl)

theorem norm_truncatedSimilarityFixedPoint_lt_inv_gamma (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {l : ℕ} {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hl : IsLargeEnoughCutoff bc k l c₀) :
    ‖truncatedSimilarityFixedPoint bc hk hα hV hl‖ < 1 / (2 / tailSpectralBound bc k l) := by
  have hadm := isAdmissibleTriple_truncated bc hk l
  exact norm_similarityFixedPointBall3_lt_inv_gamma (Γ := truncatedFriedrichsTransform bc k l)
    hadm.gamma_pos hadm.norm_gamma_le (contraction_cond_of_isLargeEnoughCutoff bc hk hα hV hl)

/-- The invertible similarity transformation $I + \Gamma_l\mathcal{X}_{*,l}$ of Theorem 11. -/
noncomputable def truncatedSimilarityEquiv (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {l : ℕ} {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hl : IsLargeEnoughCutoff bc k l c₀) :
    L2UnitInterval ≃L[ℂ] L2UnitInterval :=
  (isAdmissibleTriple_truncated bc hk l).similarityEquiv
    (norm_truncatedSimilarityFixedPoint_lt_inv_gamma bc hk hα hV hl)

@[simp] theorem truncatedSimilarityEquiv_apply (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {l : ℕ} {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hl : IsLargeEnoughCutoff bc k l c₀)
    (u : L2UnitInterval) :
    truncatedSimilarityEquiv bc hk hα hV hl u =
      (1 + truncatedFriedrichsTransform bc k l
        (truncatedSimilarityFixedPoint bc hk hα hV hl)) u :=
  (isAdmissibleTriple_truncated bc hk l).similarityEquiv_apply
    (norm_truncatedSimilarityFixedPoint_lt_inv_gamma bc hk hα hV hl) u

/-- The block-diagonalized operator $\mathcal{A} - J_l\mathcal{X}_{*,l}$ similar to
$\mathcal{H}(\alpha) = \mathcal{A} - \mathcal{B}(\alpha)$ (Theorem 11, lines 898–902). -/
noncomputable def blockDiagonalizedDelayOp (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {l : ℕ} {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hl : IsLargeEnoughCutoff bc k l c₀) :
    L2UnitInterval →ₗ.[ℂ] L2UnitInterval :=
  subBoundedLinearPMap (unperturbedOp bc k)
    (truncatedDiagTransform bc l (truncatedSimilarityFixedPoint bc hk hα hV hl))

@[simp] theorem blockDiagonalizedDelayOp_domain (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {l : ℕ} {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hl : IsLargeEnoughCutoff bc k l c₀) :
    (blockDiagonalizedDelayOp bc hk hα hV hl).domain = (unperturbedOp bc k).domain := by rfl

theorem blockDiagonalizedDelayOp_apply (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {l : ℕ} {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hl : IsLargeEnoughCutoff bc k l c₀)
    (u : (blockDiagonalizedDelayOp bc hk hα hV hl).domain) :
    blockDiagonalizedDelayOp bc hk hα hV hl u =
      unperturbedOp bc k ⟨(u : L2UnitInterval), by
        simpa only [blockDiagonalizedDelayOp_domain] using u.2⟩ -
        truncatedDiagTransform bc l
          (truncatedSimilarityFixedPoint bc hk hα hV hl) (u : L2UnitInterval) :=
  subBoundedLinearPMap_apply (unperturbedOp bc k)
    (truncatedDiagTransform bc l (truncatedSimilarityFixedPoint bc hk hα hV hl)) u

theorem similarity_of_isLargeEnoughCutoff (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {l : ℕ} {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hl : IsLargeEnoughCutoff bc k l c₀) :
    let Xstar := truncatedSimilarityFixedPoint bc hk hα hV hl
    AreSimilarLinearPMaps (nonlocalDelayOp bc k V α)
      (blockDiagonalizedDelayOp bc hk hα hV hl)
      (truncatedSimilarityEquiv bc hk hα hV hl) ∧
    similarityPhiMap (perturbationOp V α) (truncatedDiagTransform bc l)
      (truncatedFriedrichsTransform bc k l) Xstar = Xstar ∧
    ‖Xstar - perturbationOp V α‖ ≤ 3 * ‖perturbationOp V α‖ ∧
    ‖Xstar‖ ≤ 4 * c₀ := by
  have hmem := truncatedSimilarityFixedPoint_mem_closedBall bc hk hα hV hl
  have hball : ‖truncatedSimilarityFixedPoint bc hk hα hV hl - perturbationOp V α‖ ≤
      3 * ‖perturbationOp V α‖ := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hmem
  have hnorm : ‖truncatedSimilarityFixedPoint bc hk hα hV hl‖ ≤ 4 * c₀ := by
    have hB : ‖perturbationOp V α‖ ≤ c₀ := norm_perturbationOp_le hα hV
    calc ‖truncatedSimilarityFixedPoint bc hk hα hV hl‖
        = ‖(truncatedSimilarityFixedPoint bc hk hα hV hl - perturbationOp V α) +
            perturbationOp V α‖ := by rw [sub_add_cancel]
      _ ≤ ‖truncatedSimilarityFixedPoint bc hk hα hV hl - perturbationOp V α‖ +
            ‖perturbationOp V α‖ := norm_add_le _ _
      _ ≤ 3 * ‖perturbationOp V α‖ + ‖perturbationOp V α‖ := add_le_add hball le_rfl
      _ = 4 * ‖perturbationOp V α‖ := by ring
      _ ≤ 4 * c₀ := by linarith
  have hfp := similarityPhiMap_truncatedSimilarityFixedPoint bc hk hα hV hl
  have hsim : AreSimilarLinearPMaps (nonlocalDelayOp bc k V α)
      (blockDiagonalizedDelayOp bc hk hα hV hl)
      (truncatedSimilarityEquiv bc hk hα hV hl) := by
    rw [nonlocalDelayOp_eq_subBoundedLinearPMap]
    exact nonlocal_similarity_of_fixedPoint (isAdmissibleTriple_truncated bc hk l) hfp
      (norm_truncatedSimilarityFixedPoint_lt_inv_gamma bc hk hα hV hl)
  exact ⟨hsim, hfp, hball, hnorm⟩

/-- Theorem 11 (lines 896–918): for any constant $c_0 \in \mathbb{R}$ and
any $l_0 \in \mathbb{N}$, there exists a sufficiently large cutoff $l \ge l_0 + 1$ independent of
$\alpha \in (0, 1)$ such that for all $V : \mathbb{R} \to \mathbb{C}$ and $\alpha \in (0, 1)$
satisfying $\|V\|_{L^\infty(0, 1)} \le c_0\sqrt{\alpha}$, the operator $\mathcal{H}(\alpha)$ is
similar to $\mathcal{A} - J_l\mathcal{X}_{*,l}$ via $I + \Gamma_l\mathcal{X}_{*,l}$, where
$\mathcal{X}_{*,l}$ solves Eq. (5.7) with $(J_l, \Gamma_l)$ and satisfies
$\|\mathcal{X}_{*,l} - \mathcal{B}(\alpha)\| \le 3\|\mathcal{B}(\alpha)\|$ and
$\|\mathcal{X}_{*,l}\| \le 4 c_0$ (Eq. (5.8)). -/
theorem theorem7_large_cutoff_similarity (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    (c₀ : ℝ) (l₀ : ℕ) :
    ∃ l : ℕ, l₀ + 1 ≤ l ∧ ∃ hl : IsLargeEnoughCutoff bc k l c₀,
      ∀ (V : ℝ → ℂ) (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
        (hV : SatisfiesPotentialBound V α c₀),
        let Xstar := truncatedSimilarityFixedPoint bc hk hα hV hl
        AreSimilarLinearPMaps (nonlocalDelayOp bc k V α)
          (blockDiagonalizedDelayOp bc hk hα hV hl)
          (truncatedSimilarityEquiv bc hk hα hV hl) ∧
        similarityPhiMap (perturbationOp V α) (truncatedDiagTransform bc l)
          (truncatedFriedrichsTransform bc k l) Xstar = Xstar ∧
        ‖Xstar - perturbationOp V α‖ ≤ 3 * ‖perturbationOp V α‖ ∧
        ‖Xstar‖ ≤ 4 * c₀ := by
  obtain ⟨N₀, hN₀, hcut⟩ := exists_isLargeEnoughCutoff bc hk c₀ l₀
  refine ⟨N₀, hN₀, hcut N₀ le_rfl, fun V α hα hV ↦ ?_⟩
  exact similarity_of_isLargeEnoughCutoff bc hk hα hV (hcut N₀ le_rfl)

/-! ### Section 2: Block Invariance (Eq. (7.2)), Spectral Union (Eq. (7.3)), and
Large-$n$ Eigenvalue Asymptotics (Lines 920–988 & Remark 4) -/

theorem rieszProj_mem_unperturbedOpDomain (bc : BoundaryType) (k n : ℕ)
    (u : L2UnitInterval) :
    rieszProj bc n u ∈ (unperturbedOp bc k).domain := by
  rw [rieszProj_apply, unperturbedOp_domain]
  exact (unperturbedOpDomain bc k).smul_mem _ (modeEigenLp_mem_unperturbedOpDomain bc k n)

theorem unperturbedOp_rieszProj_comm (bc : BoundaryType) (k n : ℕ)
    (u : (unperturbedOp bc k).domain) :
    unperturbedOp bc k ⟨rieszProj bc n (u : L2UnitInterval),
      rieszProj_mem_unperturbedOpDomain bc k n (u : L2UnitInterval)⟩ =
      rieszProj bc n (unperturbedOp bc k u) := by
  have hmem : modeEigenLp bc n ∈ (unperturbedOp bc k).domain := by
    rw [unperturbedOp_domain]
    exact modeEigenLp_mem_unperturbedOpDomain bc k n
  have hsub : (⟨rieszProj bc n (u : L2UnitInterval),
      rieszProj_mem_unperturbedOpDomain bc k n (u : L2UnitInterval)⟩ :
      (unperturbedOp bc k).domain) =
      ⟪modeEigenLp bc n, (u : L2UnitInterval)⟫_ℂ • ⟨modeEigenLp bc n, hmem⟩ :=
    Subtype.ext (rieszProj_apply bc n (u : L2UnitInterval))
  rw [hsub, LinearPMap.map_smul, unperturbedOp_modeEigenLp bc k n, rieszProj_apply,
    inner_modeEigenLp_unperturbedOp, smul_smul, mul_comm]

theorem truncatedRieszProj_mem_unperturbedOpDomain (bc : BoundaryType) (k l : ℕ)
    (u : L2UnitInterval) :
    truncatedRieszProj bc l u ∈ (unperturbedOp bc k).domain := by
  rw [truncatedRieszProj_apply]
  exact Submodule.sum_mem _ fun m _ ↦ rieszProj_mem_unperturbedOpDomain bc k m u

theorem unperturbedOp_truncatedRieszProj_comm (bc : BoundaryType) (k l : ℕ)
    (u : (unperturbedOp bc k).domain) :
    unperturbedOp bc k ⟨truncatedRieszProj bc l (u : L2UnitInterval),
      truncatedRieszProj_mem_unperturbedOpDomain bc k l (u : L2UnitInterval)⟩ =
      truncatedRieszProj bc l (unperturbedOp bc k u) := by
  rw [unperturbedOp_eq_iff]
  intro m
  rw [inner_modeEigenLp_truncatedRieszProj, inner_modeEigenLp_truncatedRieszProj,
    inner_modeEigenLp_unperturbedOp]
  split_ifs
  · rfl
  · ring

theorem rieszProj_mem_blockDiagonalizedDelayOpDomain (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {l : ℕ} {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hl : IsLargeEnoughCutoff bc k l c₀)
    (n : ℕ) (u : L2UnitInterval) :
    rieszProj bc n u ∈ (blockDiagonalizedDelayOp bc hk hα hV hl).domain := by
  rw [blockDiagonalizedDelayOp_domain]
  exact rieszProj_mem_unperturbedOpDomain bc k n u

theorem truncatedRieszProj_mem_blockDiagonalizedDelayOpDomain (bc : BoundaryType) {k : ℕ}
    (hk : 0 < k) {l : ℕ} {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hl : IsLargeEnoughCutoff bc k l c₀)
    (u : L2UnitInterval) :
    truncatedRieszProj bc l u ∈ (blockDiagonalizedDelayOp bc hk hα hV hl).domain := by
  rw [blockDiagonalizedDelayOp_domain]
  exact truncatedRieszProj_mem_unperturbedOpDomain bc k l u

/-- Section 7 lines 925–929: $\mathcal{A} - J_l\mathcal{X}_{*,l}$ commutes with
$\mathcal{P}_{(l)}$ on $\mathfrak{D}(\mathcal{A})$. -/
theorem blockDiagonalizedDelayOp_truncatedRieszProj_comm (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {l : ℕ} {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hl : IsLargeEnoughCutoff bc k l c₀)
    (u : (blockDiagonalizedDelayOp bc hk hα hV hl).domain) :
    blockDiagonalizedDelayOp bc hk hα hV hl ⟨truncatedRieszProj bc l (u : L2UnitInterval),
      truncatedRieszProj_mem_blockDiagonalizedDelayOpDomain bc hk hα hV hl (u : L2UnitInterval)⟩ =
      truncatedRieszProj bc l (blockDiagonalizedDelayOp bc hk hα hV hl u) := by
  rw [blockDiagonalizedDelayOp_apply, blockDiagonalizedDelayOp_apply, map_sub]
  dsimp only
  rw [unperturbedOp_truncatedRieszProj_comm bc k l ⟨(u : L2UnitInterval), by
    simpa only [blockDiagonalizedDelayOp_domain] using u.2⟩]
  congr 1
  exact congrFun (congrArg DFunLike.coe
    (truncatedDiagTransform_comm_truncatedRieszProj bc l _)) (u : L2UnitInterval)

/-- Section 7 lines 925–929: $\mathcal{A} - J_l\mathcal{X}_{*,l}$ commutes with
$\mathcal{P}_n$ ($n \ge l$) on $\mathfrak{D}(\mathcal{A})$. -/
theorem blockDiagonalizedDelayOp_rieszProj_comm_of_le (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {l n : ℕ} (hn : l ≤ n) {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hl : IsLargeEnoughCutoff bc k l c₀)
    (u : (blockDiagonalizedDelayOp bc hk hα hV hl).domain) :
    blockDiagonalizedDelayOp bc hk hα hV hl ⟨rieszProj bc n (u : L2UnitInterval),
      rieszProj_mem_blockDiagonalizedDelayOpDomain bc hk hα hV hl n (u : L2UnitInterval)⟩ =
      rieszProj bc n (blockDiagonalizedDelayOp bc hk hα hV hl u) := by
  rw [blockDiagonalizedDelayOp_apply, blockDiagonalizedDelayOp_apply, map_sub]
  dsimp only
  rw [unperturbedOp_rieszProj_comm bc k n ⟨(u : L2UnitInterval), by
    simpa only [blockDiagonalizedDelayOp_domain] using u.2⟩]
  congr 1
  exact congrFun (congrArg DFunLike.coe
    (truncatedDiagTransform_comm_rieszProj_of_le bc hn _)) (u : L2UnitInterval)

/-- Equation `(7.2)` (lines 935–939): projected eigenvalue equations for
$\mathcal{P}_{(l)} x_0$ and $\mathcal{P}_n x_0$ ($n \ge l$). -/
theorem blockDiagonalizedDelayOp_eigenvector_proj (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {l : ℕ} {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hl : IsLargeEnoughCutoff bc k l c₀)
    {x₀ : (blockDiagonalizedDelayOp bc hk hα hV hl).domain} {μ₀ : ℂ}
    (heig : blockDiagonalizedDelayOp bc hk hα hV hl x₀ = μ₀ • (x₀ : L2UnitInterval)) :
    blockDiagonalizedDelayOp bc hk hα hV hl ⟨truncatedRieszProj bc l (x₀ : L2UnitInterval),
      truncatedRieszProj_mem_blockDiagonalizedDelayOpDomain bc hk hα hV hl
        (x₀ : L2UnitInterval)⟩ =
      μ₀ • truncatedRieszProj bc l (x₀ : L2UnitInterval) ∧
    ∀ n ≥ l, blockDiagonalizedDelayOp bc hk hα hV hl ⟨rieszProj bc n (x₀ : L2UnitInterval),
      rieszProj_mem_blockDiagonalizedDelayOpDomain bc hk hα hV hl n
        (x₀ : L2UnitInterval)⟩ =
      μ₀ • rieszProj bc n (x₀ : L2UnitInterval) := by
  refine ⟨?_, fun n hn ↦ ?_⟩
  · rw [blockDiagonalizedDelayOp_truncatedRieszProj_comm, heig, map_smul]
  · rw [blockDiagonalizedDelayOp_rieszProj_comm_of_le bc hk hn hα hV hl, heig, map_smul]

/-- The $n$-th perturbed eigenvalue
$\lambda_{l,n} = \mu_n - \langle e_n, \mathcal{X}_{*,l} e_n \rangle$ for modes $n \ge l$ under the
cutoff $l$ (Section 7, lines 964–980). -/
noncomputable def truncatedPerturbedEigenvalue (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {l : ℕ} {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hl : IsLargeEnoughCutoff bc k l c₀) (n : ℕ) : ℂ :=
  (modeEigenvalue bc k n : ℂ) -
    ⟪modeEigenLp bc n,
      truncatedSimilarityFixedPoint bc hk hα hV hl (modeEigenLp bc n)⟫_ℂ

/-- For every high mode $n \ge l$, $e_n$ is an eigenvector of $\mathcal{A} - J_l\mathcal{X}_{*,l}$
with eigenvalue $\lambda_{l,n}$ (Section 7, lines 963–966). -/
theorem blockDiagonalizedDelayOp_modeEigenLp_of_le (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {l n : ℕ} (hn : l ≤ n) {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hl : IsLargeEnoughCutoff bc k l c₀) :
    blockDiagonalizedDelayOp bc hk hα hV hl
      ⟨modeEigenLp bc n, by
        rw [blockDiagonalizedDelayOp_domain, unperturbedOp_domain]
        exact modeEigenLp_mem_unperturbedOpDomain bc k n⟩ =
      truncatedPerturbedEigenvalue bc hk hα hV hl n • modeEigenLp bc n := by
  rw [blockDiagonalizedDelayOp_apply, unperturbedOp_modeEigenLp bc k n,
    truncatedDiagTransform_modeEigenLp_of_le bc hn, ← sub_smul]
  rfl

/-- Point spectrum of the finite-block restriction
$\mathfrak{A}_{(l)} = (\mathcal{A} - J_l\mathcal{X}_{*,l})|_{\mathfrak{H}_{(l)}}$
(Section 7, lines 940–943). -/
def finiteBlockPointSpectrum (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {l : ℕ} {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hl : IsLargeEnoughCutoff bc k l c₀) : Set ℂ :=
  {μ₀ : ℂ | ∃ u : (blockDiagonalizedDelayOp bc hk hα hV hl).domain,
    (u : L2UnitInterval) ≠ 0 ∧
    truncatedRieszProj bc l (u : L2UnitInterval) = (u : L2UnitInterval) ∧
    blockDiagonalizedDelayOp bc hk hα hV hl u = μ₀ • (u : L2UnitInterval)}

/-- Equation `(7.3)` (lines 956–966): the spectrum of $\mathcal{H}(\alpha)$
coincides with the union of the finite-block spectrum $\sigma(\mathfrak{A}_{(l)})$ and the
singletons $\{\lambda_{l,n}\}$ for all $n \ge l$. -/
theorem spectrum_nonlocalDelayOp_eq_finiteBlock_union_tail (bc : BoundaryType) {k : ℕ}
    (hk : 0 < k) {l : ℕ} {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hl : IsLargeEnoughCutoff bc k l c₀) :
    (nonlocalDelayOp bc k V α).spectrum =
      finiteBlockPointSpectrum bc hk hα hV hl ∪
        {μ : ℂ | ∃ n ≥ l, truncatedPerturbedEigenvalue bc hk hα hV hl n = μ} := by
  have hc0 : 0 ≤ c₀ := (norm_nonneg (perturbationOp V α)).trans (norm_perturbationOp_le hα hV)
  have hsim := (similarity_of_isLargeEnoughCutoff bc hk hα hV hl).1
  ext μ₀
  rw [mem_spectrum_nonlocalDelayOp_iff_exists_eigenvector bc hk hα hV hc0, Set.mem_union]
  have hiff : (∃ u : (nonlocalDelayOp bc k V α).domain,
      u ≠ 0 ∧ nonlocalDelayOp bc k V α u = μ₀ • (u : L2UnitInterval)) ↔
      (∃ v : (blockDiagonalizedDelayOp bc hk hα hV hl).domain,
        (v : L2UnitInterval) ≠ 0 ∧
        blockDiagonalizedDelayOp bc hk hα hV hl v = μ₀ • (v : L2UnitInterval)) := by
    rw [← exists_eigenvector_iff_of_areSimilarLinearPMaps hsim μ₀]
    exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨u, Subtype.coe_ne_coe.mpr hu, h⟩,
      fun ⟨u, hu, h⟩ ↦ ⟨u, fun h0 ↦ hu (by rw [h0]; rfl), h⟩⟩
  rw [hiff]
  constructor
  · rintro ⟨x₀, hx₀_ne, heig⟩
    have hproj := blockDiagonalizedDelayOp_eigenvector_proj bc hk hα hV hl heig
    rcases exists_projection_ne_zero_of_ne_zero bc l hx₀_ne with hP0 | ⟨n, hn, hPn⟩
    · left
      refine ⟨⟨truncatedRieszProj bc l (x₀ : L2UnitInterval),
        truncatedRieszProj_mem_blockDiagonalizedDelayOpDomain bc hk hα hV hl
          (x₀ : L2UnitInterval)⟩, hP0, ?_, hproj.1⟩
      exact congrFun (congrArg DFunLike.coe (truncatedRieszProj_comp_self bc l)) _
    · right
      refine ⟨n, hn, ?_⟩
      have hcoeff_ne : ⟪modeEigenLp bc n, (x₀ : L2UnitInterval)⟫_ℂ ≠ 0 := by
        intro hc
        apply hPn
        rw [rieszProj_apply, hc, zero_smul]
      have hmem : modeEigenLp bc n ∈ (blockDiagonalizedDelayOp bc hk hα hV hl).domain := by
        rw [blockDiagonalizedDelayOp_domain, unperturbedOp_domain]
        exact modeEigenLp_mem_unperturbedOpDomain bc k n
      have hsub : (⟨rieszProj bc n (x₀ : L2UnitInterval),
          rieszProj_mem_blockDiagonalizedDelayOpDomain bc hk hα hV hl n
            (x₀ : L2UnitInterval)⟩ :
          (blockDiagonalizedDelayOp bc hk hα hV hl).domain) =
          ⟪modeEigenLp bc n, (x₀ : L2UnitInterval)⟫_ℂ • ⟨modeEigenLp bc n, hmem⟩ :=
        Subtype.ext (rieszProj_apply bc n (x₀ : L2UnitInterval))
      have h1 := hproj.2 n hn
      rw [hsub, LinearPMap.map_smul,
        blockDiagonalizedDelayOp_modeEigenLp_of_le bc hk hn hα hV hl, rieszProj_apply,
        smul_comm] at h1
      have h2 := congrArg (fun v ↦ ⟪modeEigenLp bc n, v⟫_ℂ) h1
      simp only [inner_smul_right, inner_modeEigenLp_self, mul_one] at h2
      exact mul_right_cancel₀ hcoeff_ne h2
  · rintro (⟨u, hu_ne, _, heig⟩ | ⟨n, hn, rfl⟩)
    · exact ⟨u, hu_ne, heig⟩
    · refine ⟨⟨modeEigenLp bc n, by
        rw [blockDiagonalizedDelayOp_domain, unperturbedOp_domain]
        exact modeEigenLp_mem_unperturbedOpDomain bc k n⟩, ?_,
        blockDiagonalizedDelayOp_modeEigenLp_of_le bc hk hn hα hV hl⟩
      have hnorm : ‖modeEigenLp bc n‖ = 1 := norm_modeEigenLp bc n
      intro h0
      change modeEigenLp bc n = 0 at h0
      rw [h0, norm_zero] at hnorm
      norm_num at hnorm

/-- Section 7 lines 961–963: since $\mathfrak{H}_{(l)} = \mathrm{Im}\,\mathcal{P}_{(l)} =
\mathrm{span}\{e_m : m < l\}$ has dimension at most $l$ and is invariant under
$\mathcal{A} - J_l\mathcal{X}_{*,l}$, the finite-block point spectrum
$\sigma(\mathfrak{A}_{(l)})$ is finite and contains at most $l$ elements. -/
theorem finite_finiteBlockPointSpectrum_card_le (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {l : ℕ} {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hl : IsLargeEnoughCutoff bc k l c₀) :
    (finiteBlockPointSpectrum bc hk hα hV hl).Finite ∧
      (finiteBlockPointSpectrum bc hk hα hV hl).ncard ≤ l := by
  let V_l : Submodule ℂ L2UnitInterval :=
    Submodule.span ℂ (Set.range (fun i : Fin l ↦ modeEigenLp bc i.1))
  have hV_fin : Module.Finite ℂ V_l :=
    Module.Finite.span_of_finite ℂ (Set.finite_range _)
  have hV_dim : Module.finrank ℂ V_l ≤ l := by
    simpa [Set.finrank, V_l] using
      finrank_range_le_card (R := ℂ) (fun i : Fin l ↦ modeEigenLp bc i.1)
  have hproj_mem : ∀ x : L2UnitInterval, truncatedRieszProj bc l x ∈ V_l := fun x ↦ by
    rw [truncatedRieszProj_apply]
    refine Submodule.sum_mem _ fun m hm ↦ ?_
    rw [rieszProj_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨m, Finset.mem_range.mp hm⟩, rfl⟩)
  have hproj_id : ∀ v ∈ V_l, truncatedRieszProj bc l v = v := fun v hv ↦ by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      exact truncatedRieszProj_modeEigenLp_of_lt bc i.2
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | smul c x _ hx => rw [map_smul, hx]
  have hV_le_dom : V_l ≤ (blockDiagonalizedDelayOp bc hk hα hV hl).domain := by
    refine Submodule.span_le.mpr ?_
    rintro v ⟨i, rfl⟩
    rw [blockDiagonalizedDelayOp_domain, unperturbedOp_domain]
    exact modeEigenLp_mem_unperturbedOpDomain bc k i.1
  have hV_inv : ∀ v (hv : v ∈ V_l),
      blockDiagonalizedDelayOp bc hk hα hV hl ⟨v, hV_le_dom hv⟩ ∈ V_l := fun v hv ↦ by
    let u : (blockDiagonalizedDelayOp bc hk hα hV hl).domain := ⟨v, hV_le_dom hv⟩
    have hcomm := blockDiagonalizedDelayOp_truncatedRieszProj_comm bc hk hα hV hl u
    have hu_eq : (⟨truncatedRieszProj bc l (u : L2UnitInterval),
        truncatedRieszProj_mem_blockDiagonalizedDelayOpDomain bc hk hα hV hl
          (u : L2UnitInterval)⟩ : (blockDiagonalizedDelayOp bc hk hα hV hl).domain) = u :=
      Subtype.ext (hproj_id v hv)
    rw [hu_eq] at hcomm
    change (blockDiagonalizedDelayOp bc hk hα hV hl u : L2UnitInterval) ∈ V_l
    rw [hcomm]
    exact hproj_mem _
  let T_l : Module.End ℂ V_l :=
    { toFun := fun v ↦
        ⟨blockDiagonalizedDelayOp bc hk hα hV hl ⟨v.1, hV_le_dom v.2⟩, hV_inv v.1 v.2⟩
      map_add' := fun v₁ v₂ ↦ Subtype.ext (by
        change (blockDiagonalizedDelayOp bc hk hα hV hl
            ⟨(v₁ + v₂).1, hV_le_dom (v₁ + v₂).2⟩ : L2UnitInterval) =
          blockDiagonalizedDelayOp bc hk hα hV hl ⟨v₁.1, hV_le_dom v₁.2⟩ +
            blockDiagonalizedDelayOp bc hk hα hV hl ⟨v₂.1, hV_le_dom v₂.2⟩
        have hadd : (⟨(v₁ + v₂).1, hV_le_dom (v₁ + v₂).2⟩ :
            (blockDiagonalizedDelayOp bc hk hα hV hl).domain) =
            ⟨v₁.1, hV_le_dom v₁.2⟩ + ⟨v₂.1, hV_le_dom v₂.2⟩ := by
          ext; rfl
        rw [hadd, (blockDiagonalizedDelayOp bc hk hα hV hl).map_add])
      map_smul' := fun c v ↦ Subtype.ext (by
        change (blockDiagonalizedDelayOp bc hk hα hV hl
            ⟨(c • v).1, hV_le_dom (c • v).2⟩ : L2UnitInterval) =
          c • blockDiagonalizedDelayOp bc hk hα hV hl ⟨v.1, hV_le_dom v.2⟩
        have hsmul : (⟨(c • v).1, hV_le_dom (c • v).2⟩ :
            (blockDiagonalizedDelayOp bc hk hα hV hl).domain) =
            c • ⟨v.1, hV_le_dom v.2⟩ := by
          ext; rfl
        rw [hsmul, (blockDiagonalizedDelayOp bc hk hα hV hl).map_smul]) }
  let S := finiteBlockPointSpectrum bc hk hα hV hl
  have hex : ∀ μ : S, ∃ v : V_l, T_l.HasEigenvector μ.1 v := by
    intro μ
    obtain ⟨u, hu_ne, hu_proj, hu_eig⟩ := μ.2
    have hu_mem : (u : L2UnitInterval) ∈ V_l := by
      rw [← hu_proj]
      exact hproj_mem _
    let v : V_l := ⟨(u : L2UnitInterval), hu_mem⟩
    refine ⟨v, ?_⟩
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    refine ⟨Subtype.ext ?_, fun hv0 ↦ hu_ne (congrArg Subtype.val hv0)⟩
    have hu_eq : (⟨v.1, hV_le_dom v.2⟩ : (blockDiagonalizedDelayOp bc hk hα hV hl).domain) = u :=
      Subtype.ext rfl
    change blockDiagonalizedDelayOp bc hk hα hV hl ⟨v.1, hV_le_dom v.2⟩ = μ.1 • v.1
    rw [hu_eq]
    exact hu_eig
  choose xs hxs using hex
  have hli : LinearIndependent ℂ xs := T_l.eigenvectors_linearIndependent S xs hxs
  have hfin_type : Finite S := hli.finite
  have hfin : S.Finite := Set.toFinite S
  refine ⟨hfin, ?_⟩
  let _ : Fintype S := hfin.fintype
  rw [Set.ncard_eq_toFinset_card' S, Set.toFinset_card S]
  exact hli.fintype_card_le_finrank.trans hV_dim

/-- The high-mode asymptotic remainder $R_{l,n}$ for $n \ge l$ (Section 7, lines 971–980). -/
noncomputable def truncatedAsymptoticRemainder (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {l : ℕ} {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hl : IsLargeEnoughCutoff bc k l c₀) (n : ℕ) : ℂ :=
  -⟪modeEigenLp bc n,
      (truncatedSimilarityFixedPoint bc hk hα hV hl - perturbationOp V α -
        (perturbationOp V α).comp
          (truncatedFriedrichsTransform bc k l (perturbationOp V α)))
        (modeEigenLp bc n)⟫_ℂ

/-- Section 7 lines 971–985: for every high mode $n \ge l$, $\lambda_{l,n}$ admits the exact
second-order asymptotic expansion with `firstOrderTerm`, `secondOrderSeriesTerm`, and
`truncatedAsymptoticRemainder`. -/
theorem truncatedPerturbedEigenvalue_eq_expansion (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {l n : ℕ} (hn : l ≤ n) {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hl : IsLargeEnoughCutoff bc k l c₀) :
    truncatedPerturbedEigenvalue bc hk hα hV hl n =
      (modeEigenvalue bc k n : ℂ) + firstOrderTerm bc V α n -
        secondOrderSeriesTerm bc k V α n +
        truncatedAsymptoticRemainder bc hk hα hV hl n := by
  have hΓ_eq : truncatedFriedrichsTransform bc k l (perturbationOp V α) (modeEigenLp bc n) =
      friedrichsTransform bc k (perturbationOp V α) (modeEigenLp bc n) :=
    truncatedFriedrichsTransform_modeEigenLp_of_le bc k hn (perturbationOp V α)
  have h2_eq : ⟪modeEigenLp bc n,
      ((perturbationOp V α).comp
        (truncatedFriedrichsTransform bc k l (perturbationOp V α))) (modeEigenLp bc n)⟫_ℂ =
      secondOrderSeriesTerm bc k V α n := by
    rw [ContinuousLinearMap.comp_apply, hΓ_eq,
      ← (secondOrderOpTerm_eq_secondOrderSeriesTerm bc k V α n).1,
      secondOrderOpTerm_def, ContinuousLinearMap.comp_apply]
  rw [truncatedPerturbedEigenvalue, firstOrderTerm_def, bCoeffMode_def, ← h2_eq,
    truncatedAsymptoticRemainder, sub_apply, sub_apply, inner_sub_right, inner_sub_right]
  ring

private lemma truncatedSimilarityFixedPoint_eq (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {l : ℕ} {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hl : IsLargeEnoughCutoff bc k l c₀) :
    let Xstar := truncatedSimilarityFixedPoint bc hk hα hV hl
    Xstar = (perturbationOp V α).comp (truncatedFriedrichsTransform bc k l Xstar) -
      (truncatedFriedrichsTransform bc k l Xstar).comp (truncatedDiagTransform bc l Xstar) +
      perturbationOp V α := by
  have hfp := (similarity_of_isLargeEnoughCutoff bc hk hα hV hl).2.1
  rw [similarityPhiMap_def] at hfp
  exact hfp.symm

private lemma norm_truncatedSimilarityFixedPoint_le (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {l : ℕ} {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hl : IsLargeEnoughCutoff bc k l c₀) :
    ‖truncatedSimilarityFixedPoint bc hk hα hV hl‖ ≤ 4 * c₀ :=
  (similarity_of_isLargeEnoughCutoff bc hk hα hV hl).2.2.2

/-- High-mode remainder decay estimate for $n \ge \max(l, 1)$ (Section 7, lines 982–988):
$|R_{l,n}| \le \frac{80 c_0^3}{\pi^{4k} (\mathrm{idx}(n))^{4k - 2}}$. -/
theorem norm_truncatedAsymptoticRemainder_le (bc : BoundaryType) {k : ℕ} (hk : 0 < k)
    {l n : ℕ} (hln : l ≤ n) (hn1 : 1 ≤ n)
    {V : ℝ → ℂ} {α c₀ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hV : SatisfiesPotentialBound V α c₀) (hl : IsLargeEnoughCutoff bc k l c₀) :
    ‖truncatedAsymptoticRemainder bc hk hα hV hl n‖ ≤
      80 * c₀ ^ 3 / (Real.pi ^ (4 * k) * (modeNatIndex bc n : ℝ) ^ (4 * k - 2)) := by
  let Xstar := truncatedSimilarityFixedPoint bc hk hα hV hl
  let B := perturbationOp V α
  have hc0 : 0 ≤ c₀ := (norm_nonneg B).trans (norm_perturbationOp_le hα hV)
  have hgap : 0 < modeSpectralGap bc k n := modeSpectralGap_pos bc hk n
  have hXstar_norm : ‖Xstar‖ ≤ 4 * c₀ :=
    norm_truncatedSimilarityFixedPoint_le bc hk hα hV hl
  have hXstar_en : ‖Xstar (modeEigenLp bc n)‖ ≤ 4 * c₀ := by
    calc ‖Xstar (modeEigenLp bc n)‖
        ≤ ‖Xstar‖ * ‖modeEigenLp bc n‖ := Xstar.le_opNorm _
      _ = ‖Xstar‖ := by rw [norm_modeEigenLp, mul_one]
      _ ≤ 4 * c₀ := hXstar_norm
  have hinner_en : ‖⟪modeEigenLp bc n, Xstar (modeEigenLp bc n)⟫_ℂ‖ ≤ 4 * c₀ := by
    calc ‖⟪modeEigenLp bc n, Xstar (modeEigenLp bc n)⟫_ℂ‖
        ≤ ‖modeEigenLp bc n‖ * ‖Xstar (modeEigenLp bc n)‖ := norm_inner_le_norm _ _
      _ = ‖Xstar (modeEigenLp bc n)‖ := by rw [norm_modeEigenLp, one_mul]
      _ ≤ 4 * c₀ := hXstar_en
  have hΓ_en : ‖truncatedFriedrichsTransform bc k l Xstar (modeEigenLp bc n)‖ ≤
      4 * c₀ / modeSpectralGap bc k n := by
    calc ‖truncatedFriedrichsTransform bc k l Xstar (modeEigenLp bc n)‖
        ≤ ‖Xstar (modeEigenLp bc n)‖ / modeSpectralGap bc k n :=
          norm_truncatedFriedrichsTransform_modeEigenLp_le bc hk l Xstar n
      _ ≤ 4 * c₀ / modeSpectralGap bc k n :=
          div_le_div_of_nonneg_right hXstar_en hgap.le
  have hsub_eq : (Xstar - B) (modeEigenLp bc n) =
      B (truncatedFriedrichsTransform bc k l Xstar (modeEigenLp bc n)) -
        ⟪modeEigenLp bc n, Xstar (modeEigenLp bc n)⟫_ℂ •
          truncatedFriedrichsTransform bc k l Xstar (modeEigenLp bc n) := by
    have hfp : Xstar - B =
        B.comp (truncatedFriedrichsTransform bc k l Xstar) -
          (truncatedFriedrichsTransform bc k l Xstar).comp
            (truncatedDiagTransform bc l Xstar) := by
      have h := congrArg
        (fun T : L2UnitInterval →L[ℂ] L2UnitInterval ↦ T - B)
        (truncatedSimilarityFixedPoint_eq bc hk hα hV hl)
      rwa [add_sub_cancel_right] at h
    calc (Xstar - B) (modeEigenLp bc n)
        = (B.comp (truncatedFriedrichsTransform bc k l Xstar) -
            (truncatedFriedrichsTransform bc k l Xstar).comp
              (truncatedDiagTransform bc l Xstar)) (modeEigenLp bc n) := by rw [hfp]
      _ = B (truncatedFriedrichsTransform bc k l Xstar (modeEigenLp bc n)) -
            ⟪modeEigenLp bc n, Xstar (modeEigenLp bc n)⟫_ℂ •
              truncatedFriedrichsTransform bc k l Xstar (modeEigenLp bc n) := by
          rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
            truncatedDiagTransform_modeEigenLp_of_le bc hln, map_smul]
  have h20 : ‖(Xstar - B) (modeEigenLp bc n)‖ ≤ 20 * c₀ ^ 2 / modeSpectralGap bc k n := by
    rw [hsub_eq]
    calc ‖B (truncatedFriedrichsTransform bc k l Xstar (modeEigenLp bc n)) -
            ⟪modeEigenLp bc n, Xstar (modeEigenLp bc n)⟫_ℂ •
              truncatedFriedrichsTransform bc k l Xstar (modeEigenLp bc n)‖
        ≤ ‖B (truncatedFriedrichsTransform bc k l Xstar (modeEigenLp bc n))‖ +
            ‖⟪modeEigenLp bc n, Xstar (modeEigenLp bc n)⟫_ℂ •
              truncatedFriedrichsTransform bc k l Xstar (modeEigenLp bc n)‖ := norm_sub_le _ _
      _ ≤ c₀ * ‖truncatedFriedrichsTransform bc k l Xstar (modeEigenLp bc n)‖ +
            (4 * c₀) * ‖truncatedFriedrichsTransform bc k l Xstar (modeEigenLp bc n)‖ := by
          refine add_le_add (norm_perturbationOp_apply_le hα hV _) ?_
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right hinner_en (norm_nonneg _)
      _ = (5 * c₀) * ‖truncatedFriedrichsTransform bc k l Xstar (modeEigenLp bc n)‖ := by ring
      _ ≤ (5 * c₀) * (4 * c₀ / modeSpectralGap bc k n) :=
          mul_le_mul_of_nonneg_left hΓ_en (by positivity)
      _ = 20 * c₀ ^ 2 / modeSpectralGap bc k n := by ring
  have hΓ_diff_en :
      ‖truncatedFriedrichsTransform bc k l (Xstar - B) (modeEigenLp bc n)‖ ≤
        20 * c₀ ^ 2 / modeSpectralGap bc k n ^ 2 := by
    calc ‖truncatedFriedrichsTransform bc k l (Xstar - B) (modeEigenLp bc n)‖
        ≤ ‖(Xstar - B) (modeEigenLp bc n)‖ / modeSpectralGap bc k n :=
          norm_truncatedFriedrichsTransform_modeEigenLp_le bc hk l (Xstar - B) n
      _ ≤ (20 * c₀ ^ 2 / modeSpectralGap bc k n) / modeSpectralGap bc k n :=
          div_le_div_of_nonneg_right h20 hgap.le
      _ = 20 * c₀ ^ 2 / modeSpectralGap bc k n ^ 2 := by ring
  have hrem_vec : (Xstar - B - B.comp (truncatedFriedrichsTransform bc k l B))
        (modeEigenLp bc n) =
      B (truncatedFriedrichsTransform bc k l (Xstar - B) (modeEigenLp bc n)) -
        ⟪modeEigenLp bc n, Xstar (modeEigenLp bc n)⟫_ℂ •
          truncatedFriedrichsTransform bc k l Xstar (modeEigenLp bc n) := by
    rw [sub_apply, hsub_eq, ContinuousLinearMap.comp_apply, map_sub, sub_apply, map_sub]
    abel
  have hrem_inner : truncatedAsymptoticRemainder bc hk hα hV hl n =
      -⟪modeEigenLp bc n,
          B (truncatedFriedrichsTransform bc k l (Xstar - B) (modeEigenLp bc n))⟫_ℂ := by
    rw [truncatedAsymptoticRemainder, hrem_vec, inner_sub_right, inner_smul_right,
      inner_modeEigenLp_truncatedFriedrichsTransform]
    simp only [true_or, ↓reduceIte, mul_zero, sub_zero]
  have hrem_gap : ‖truncatedAsymptoticRemainder bc hk hα hV hl n‖ ≤
      20 * c₀ ^ 3 / modeSpectralGap bc k n ^ 2 := by
    rw [hrem_inner, norm_neg]
    calc ‖⟪modeEigenLp bc n,
            B (truncatedFriedrichsTransform bc k l (Xstar - B) (modeEigenLp bc n))⟫_ℂ‖
        ≤ ‖modeEigenLp bc n‖ *
            ‖B (truncatedFriedrichsTransform bc k l (Xstar - B) (modeEigenLp bc n))‖ :=
          norm_inner_le_norm _ _
      _ = ‖B (truncatedFriedrichsTransform bc k l (Xstar - B) (modeEigenLp bc n))‖ := by
          rw [norm_modeEigenLp, one_mul]
      _ ≤ c₀ * ‖truncatedFriedrichsTransform bc k l (Xstar - B) (modeEigenLp bc n)‖ :=
          norm_perturbationOp_apply_le hα hV _
      _ ≤ c₀ * (20 * c₀ ^ 2 / modeSpectralGap bc k n ^ 2) :=
          mul_le_mul_of_nonneg_left hΓ_diff_en hc0
      _ = 20 * c₀ ^ 3 / modeSpectralGap bc k n ^ 2 := by ring
  have hinv := inv_modeSpectralGap_le_inv_pi_pow_mul_modeNatIndex_pow bc hk (Or.inr hn1)
  have hinv_sq : 1 / modeSpectralGap bc k n ^ 2 ≤
      1 / (Real.pi ^ (4 * k) * (modeNatIndex bc n : ℝ) ^ (4 * k - 2)) := by
    have hsq := pow_le_pow_left₀ (by positivity) hinv 2
    have hpow_pi : (Real.pi ^ (2 * k)) ^ 2 = Real.pi ^ (4 * k) := by
      rw [← pow_mul]
      congr 1
      omega
    have hpow_idx : ((modeNatIndex bc n : ℝ) ^ (2 * k - 1)) ^ 2 =
        (modeNatIndex bc n : ℝ) ^ (4 * k - 2) := by
      rw [← pow_mul]
      congr 1
      omega
    have h1 : (1 / modeSpectralGap bc k n) ^ 2 = 1 / modeSpectralGap bc k n ^ 2 := by ring
    have h2 : (1 / (Real.pi ^ (2 * k) * (modeNatIndex bc n : ℝ) ^ (2 * k - 1))) ^ 2 =
        1 / (Real.pi ^ (4 * k) * (modeNatIndex bc n : ℝ) ^ (4 * k - 2)) := by
      rw [div_pow, one_pow, mul_pow, hpow_pi, hpow_idx]
    rwa [h1, h2] at hsq
  calc ‖truncatedAsymptoticRemainder bc hk hα hV hl n‖
      ≤ 20 * c₀ ^ 3 / modeSpectralGap bc k n ^ 2 := hrem_gap
    _ ≤ 80 * c₀ ^ 3 / modeSpectralGap bc k n ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        have hc3 : 0 ≤ c₀ ^ 3 := pow_nonneg hc0 3
        linarith
    _ = 80 * c₀ ^ 3 * (1 / modeSpectralGap bc k n ^ 2) := by ring
    _ ≤ 80 * c₀ ^ 3 * (1 / (Real.pi ^ (4 * k) * (modeNatIndex bc n : ℝ) ^ (4 * k - 2))) :=
        mul_le_mul_of_nonneg_left hinv_sq (by positivity)
    _ = 80 * c₀ ^ 3 / (Real.pi ^ (4 * k) * (modeNatIndex bc n : ℝ) ^ (4 * k - 2)) := by ring

/-- Remark 4 (lines 236–240) and Section 7 (Appendix, lines 920–988), Dirichlet
part: for any arbitrary constant $c_0 \in \mathbb{R}$, there exists a cutoff $N_0 \ge 1$
independent of $\alpha \in (0, 1)$ such that for every potential $V$ and $\alpha \in (0, 1)$
satisfying $\|V\|_{L^\infty(0, 1)} \le c_0\sqrt{\alpha}$, the spectrum of the Dirichlet operator
$\mathcal{H}(\alpha)$ splits as $\sigma(\mathfrak{A}_{(N_0)}) \cup \{\lambda_m \mid m \ge N_0\}$
with $\sigma(\mathfrak{A}_{(N_0)})$ finite of cardinality at most $N_0$, and every high-mode
eigenvalue $\lambda_m$ ($m \ge N_0$, setting $n = m + 1$) satisfies the exact uniform asymptotic
expansion (2.4) of Theorem 2 with remainder bound
$|R_m| \le \frac{80 c_0^3}{\pi^{4k} n^{4k - 2}}$. -/
theorem remark4_dirichlet_large_n_asymptotics {k : ℕ} (hk : 0 < k) (c₀ : ℝ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ hN₀ : IsLargeEnoughCutoff .dirichlet k N₀ c₀,
      ∀ (V : ℝ → ℂ) (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
        (hV : SatisfiesPotentialBound V α c₀),
        (nonlocalDelayOp .dirichlet k V α).spectrum =
          finiteBlockPointSpectrum .dirichlet hk hα hV hN₀ ∪
            {μ : ℂ | ∃ m ≥ N₀,
              truncatedPerturbedEigenvalue .dirichlet hk hα hV hN₀ m = μ} ∧
        (finiteBlockPointSpectrum .dirichlet hk hα hV hN₀).Finite ∧
        (finiteBlockPointSpectrum .dirichlet hk hα hV hN₀).ncard ≤ N₀ ∧
        ∀ m ≥ N₀,
          let n := m + 1
          truncatedPerturbedEigenvalue .dirichlet hk hα hV hN₀ m =
            ((Real.pi * (n : ℝ)) ^ (2 * k) : ℂ) +
              2 * (∫ x in (0 : ℝ)..1,
                V x * ((Real.sin (Real.pi * (n : ℝ) * α * x) *
                  Real.sin (Real.pi * (n : ℝ) * x) : ℝ) : ℂ)) -
              (1 / (Real.pi : ℂ) ^ (2 * k)) *
                (∑' j : ℕ,
                  if j = m then (0 : ℂ)
                  else bCoeffDirichlet V α n (j + 1) * bCoeffDirichlet V α (j + 1) n /
                    ((((j + 1 : ℕ) : ℂ) ^ (2 * k)) - ((n : ℂ) ^ (2 * k)))) +
              truncatedAsymptoticRemainder .dirichlet hk hα hV hN₀ m ∧
          ‖truncatedAsymptoticRemainder .dirichlet hk hα hV hN₀ m‖ ≤
            80 * c₀ ^ 3 / (Real.pi ^ (4 * k) * (n : ℝ) ^ (4 * k - 2)) := by
  obtain ⟨N₀, hN₀_ge, hcut⟩ := exists_isLargeEnoughCutoff .dirichlet hk c₀ 0
  refine ⟨N₀, hN₀_ge, hcut N₀ le_rfl, fun V α hα hV ↦ ?_⟩
  have hV_mem : MemLp V ∞ unitIntervalMeasure :=
    ((satisfiesPotentialBound_iff V α c₀).mp hV).1
  obtain ⟨hfin, hcard⟩ :=
    finite_finiteBlockPointSpectrum_card_le .dirichlet hk hα hV (hcut N₀ le_rfl)
  refine ⟨spectrum_nonlocalDelayOp_eq_finiteBlock_union_tail .dirichlet hk hα hV
    (hcut N₀ le_rfl), hfin, hcard, fun m hm ↦ ?_⟩
  dsimp only
  have hm1 : 1 ≤ m := hN₀_ge.trans hm
  have hexp := truncatedPerturbedEigenvalue_eq_expansion .dirichlet hk hm hα hV (hcut N₀ le_rfl)
  rw [modeEigenvalue_def, modeNatIndex_dirichlet, unperturbedEigenvalue_def,
    firstOrderTerm_dirichlet_eq hV_mem hα m,
    secondOrderSeriesTerm_eq_inv_pi_pow_mul_tsum .dirichlet k V α m] at hexp
  have hmu : (((Real.pi * ((m + 1 : ℕ) : ℝ)) ^ (2 * k) : ℝ) : ℂ) =
      ((Real.pi * ((m + 1 : ℕ) : ℝ)) ^ (2 * k) : ℂ) := by
    push_cast
    rfl
  have htsum_eq :
      (∑' j : ℕ,
        if j = m then (0 : ℂ)
        else bCoeffMode .dirichlet V α m j * bCoeffMode .dirichlet V α j m /
          (((modeNatIndex .dirichlet j : ℂ) ^ (2 * k)) -
            ((modeNatIndex .dirichlet m : ℂ) ^ (2 * k)))) =
      (∑' j : ℕ,
        if j = m then (0 : ℂ)
        else bCoeffDirichlet V α (m + 1) (j + 1) * bCoeffDirichlet V α (j + 1) (m + 1) /
          ((((j + 1 : ℕ) : ℂ) ^ (2 * k)) - (((m + 1 : ℕ) : ℂ) ^ (2 * k)))) := by
    refine tsum_congr fun j ↦ ?_
    rw [bCoeffMode_dirichlet_eq_bCoeffDirichlet hV_mem hα m j,
      bCoeffMode_dirichlet_eq_bCoeffDirichlet hV_mem hα j m,
      modeNatIndex_dirichlet, modeNatIndex_dirichlet]
  rw [hmu, htsum_eq] at hexp
  have hrem := norm_truncatedAsymptoticRemainder_le .dirichlet hk hm hm1 hα hV (hcut N₀ le_rfl)
  rw [modeNatIndex_dirichlet] at hrem
  exact ⟨hexp, hrem⟩

/-- Remark 4 (lines 236–240) and Section 7 (Appendix, lines 920–988), Neumann
part: for any arbitrary constant $c_0 \in \mathbb{R}$, there exists a cutoff $N_0 \ge 1$
independent of $\alpha \in (0, 1)$ such that for every potential $V$ and $\alpha \in (0, 1)$
satisfying $\|V\|_{L^\infty(0, 1)} \le c_0\sqrt{\alpha}$, the spectrum of the Neumann operator
$\mathcal{H}(\alpha)$ splits as $\sigma(\mathfrak{A}_{(N_0)}) \cup \{\lambda_n \mid n \ge N_0\}$
with $\sigma(\mathfrak{A}_{(N_0)})$ finite of cardinality at most $N_0$, and every high-mode
eigenvalue $\lambda_n$ ($n \ge N_0 \ge 1$) satisfies the exact uniform asymptotic expansion
(2.6) of Theorem 2 with remainder bound
$|R_n| \le \frac{80 c_0^3}{\pi^{4k} n^{4k - 2}}$. -/
theorem remark4_neumann_large_n_asymptotics {k : ℕ} (hk : 0 < k) (c₀ : ℝ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ hN₀ : IsLargeEnoughCutoff .neumann k N₀ c₀,
      ∀ (V : ℝ → ℂ) (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
        (hV : SatisfiesPotentialBound V α c₀),
        (nonlocalDelayOp .neumann k V α).spectrum =
          finiteBlockPointSpectrum .neumann hk hα hV hN₀ ∪
            {μ : ℂ | ∃ n ≥ N₀,
              truncatedPerturbedEigenvalue .neumann hk hα hV hN₀ n = μ} ∧
        (finiteBlockPointSpectrum .neumann hk hα hV hN₀).Finite ∧
        (finiteBlockPointSpectrum .neumann hk hα hV hN₀).ncard ≤ N₀ ∧
        ∀ n ≥ N₀,
          truncatedPerturbedEigenvalue .neumann hk hα hV hN₀ n =
            ((Real.pi * (n : ℝ)) ^ (2 * k) : ℂ) +
              2 * (∫ x in (0 : ℝ)..1,
                V x * ((Real.cos (Real.pi * (n : ℝ) * α * x) *
                  Real.cos (Real.pi * (n : ℝ) * x) : ℝ) : ℂ)) -
              (1 / (Real.pi : ℂ) ^ (2 * k)) *
                (∑' j : ℕ,
                  if j = n then (0 : ℂ)
                  else bCoeffMode .neumann V α n j * bCoeffMode .neumann V α j n /
                    (((j : ℂ) ^ (2 * k)) - ((n : ℂ) ^ (2 * k)))) +
              truncatedAsymptoticRemainder .neumann hk hα hV hN₀ n ∧
          ‖truncatedAsymptoticRemainder .neumann hk hα hV hN₀ n‖ ≤
            80 * c₀ ^ 3 / (Real.pi ^ (4 * k) * (n : ℝ) ^ (4 * k - 2)) := by
  obtain ⟨N₀, hN₀_ge, hcut⟩ := exists_isLargeEnoughCutoff .neumann hk c₀ 0
  refine ⟨N₀, hN₀_ge, hcut N₀ le_rfl, fun V α hα hV ↦ ?_⟩
  have hV_mem : MemLp V ∞ unitIntervalMeasure :=
    ((satisfiesPotentialBound_iff V α c₀).mp hV).1
  obtain ⟨hfin, hcard⟩ :=
    finite_finiteBlockPointSpectrum_card_le .neumann hk hα hV (hcut N₀ le_rfl)
  refine ⟨spectrum_nonlocalDelayOp_eq_finiteBlock_union_tail .neumann hk hα hV
    (hcut N₀ le_rfl), hfin, hcard, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := hN₀_ge.trans hn
  have hn0 : n ≠ 0 := by omega
  have hexp := truncatedPerturbedEigenvalue_eq_expansion .neumann hk hn hα hV (hcut N₀ le_rfl)
  rw [modeEigenvalue_def, modeNatIndex_neumann, unperturbedEigenvalue_def,
    firstOrderTerm_neumann_eq_of_pos hV_mem hα hn0,
    secondOrderSeriesTerm_eq_inv_pi_pow_mul_tsum .neumann k V α n] at hexp
  have hmu : (((Real.pi * (n : ℝ)) ^ (2 * k) : ℝ) : ℂ) =
      ((Real.pi * (n : ℝ)) ^ (2 * k) : ℂ) := by
    push_cast
    rfl
  have htsum_eq :
      (∑' j : ℕ,
        if j = n then (0 : ℂ)
        else bCoeffMode .neumann V α n j * bCoeffMode .neumann V α j n /
          (((modeNatIndex .neumann j : ℂ) ^ (2 * k)) -
            ((modeNatIndex .neumann n : ℂ) ^ (2 * k)))) =
      (∑' j : ℕ,
        if j = n then (0 : ℂ)
        else bCoeffMode .neumann V α n j * bCoeffMode .neumann V α j n /
          (((j : ℂ) ^ (2 * k)) - ((n : ℂ) ^ (2 * k)))) := by
    refine tsum_congr fun j ↦ ?_
    simp only [modeNatIndex_neumann]
  rw [hmu, htsum_eq] at hexp
  have hrem := norm_truncatedAsymptoticRemainder_le .neumann hk hn hn1 hα hV (hcut N₀ le_rfl)
  rw [modeNatIndex_neumann] at hrem
  exact ⟨hexp, hrem⟩

/-! ### Section 3: Concrete Non-Vacuity Witness (`k = 2`, `α = 1/2`, `c₀ = 1/20`) -/

/-- Concrete non-vacuity witness on the Section 2 example ($k = 2$, $\alpha = 1/2$, $c_0 = 1/20$,
$V(x) = e^{ix}\sqrt{1/2}/20$): verifies simultaneously that all hypotheses of Theorems 1, 2, 10, 11,
and Remark 4 are jointly satisfiable for both Dirichlet and Neumann boundary conditions and yield
concrete non-empty spectra and point spectra. -/
theorem nonvacuity_witness_example_k2 :
    let V : ℝ → ℂ := examplePotential (1 / 2)
    let α : ℝ := 1 / 2
    let c₀ : ℝ := 1 / 20
    let k : ℕ := 2
    ∃ (hk : 0 < k) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hV : SatisfiesPotentialBound V α c₀)
      (hc₀_lt : c₀ < 1 / 8),
      0 < c₀ ∧
      (∀ bc : BoundaryType,
        (shiftedNonlocalDelayOp bc k V α c₀).IsSectorialWithAngle (Real.pi / 4) ∧
        (∀ ζ : ℂ, 0 < ζ.re → ∀ y : L2UnitInterval,
          ∃ x : (shiftedNonlocalDelayOp bc k V α c₀).domain,
            shiftedNonlocalDelayOp bc k V α c₀ x + ζ • (x : L2UnitInterval) = y) ∧
        (∀ z : ℂ, z.re ≤ -c₀ - 1 → z ∈ (nonlocalDelayOp bc k V α).resolventSet) ∧
        (nonlocalDelayOp bc k V α).HasCompactResolvent ∧
        (nonlocalDelayOp bc k V α).spectrum.Countable ∧
        (nonlocalDelayOp bc k V α).spectrum.Nonempty ∧
        (nonlocalDelayOp bc k V α).pointSpectrum.Nonempty ∧
        AreSimilarLinearPMaps (nonlocalDelayOp bc k V α)
          (diagonalizedDelayOp bc hk hα hV hc₀_lt)
          (nonlocalSimilarityEquiv bc hk hα hV hc₀_lt) ∧
        ‖similarityFixedPoint bc hk hα hV hc₀_lt‖ ≤ 4 * c₀ ∧
        (∃ hl : IsLargeEnoughCutoff bc k 1 c₀,
          AreSimilarLinearPMaps (nonlocalDelayOp bc k V α)
            (blockDiagonalizedDelayOp bc hk hα hV hl)
            (truncatedSimilarityEquiv bc hk hα hV hl) ∧
          ‖truncatedSimilarityFixedPoint bc hk hα hV hl‖ ≤ 4 * c₀ ∧
          (nonlocalDelayOp bc k V α).spectrum =
            finiteBlockPointSpectrum bc hk hα hV hl ∪
              {μ : ℂ | ∃ n ≥ 1, truncatedPerturbedEigenvalue bc hk hα hV hl n = μ} ∧
          (finiteBlockPointSpectrum bc hk hα hV hl).Finite ∧
          (finiteBlockPointSpectrum bc hk hα hV hl).ncard ≤ 1) ∧
        (∀ l₀ : ℕ, ∃ l : ℕ, l₀ + 1 ≤ l ∧ ∃ hl : IsLargeEnoughCutoff bc k l c₀,
          AreSimilarLinearPMaps (nonlocalDelayOp bc k V α)
            (blockDiagonalizedDelayOp bc hk hα hV hl)
            (truncatedSimilarityEquiv bc hk hα hV hl) ∧
          ‖truncatedSimilarityFixedPoint bc hk hα hV hl‖ ≤ 4 * c₀)) ∧
      (∀ m : ℕ,
        perturbedEigenvalue .dirichlet hk hα hV hc₀_lt m ∈
          (nonlocalDelayOp .dirichlet k V α).spectrum ∧
        ‖asymptoticRemainder .dirichlet hk hα hV hc₀_lt m‖ ≤
          1 / (100 * Real.pi ^ 8 * ((m + 1 : ℕ) : ℝ) ^ 6)) ∧
      (∀ n : ℕ, 1 ≤ n →
        perturbedEigenvalue .neumann hk hα hV hc₀_lt n ∈
          (nonlocalDelayOp .neumann k V α).spectrum ∧
        ‖asymptoticRemainder .neumann hk hα hV hc₀_lt n‖ ≤
          1 / (100 * Real.pi ^ 8 * (n : ℝ) ^ 6)) ∧
      (perturbedEigenvalue .neumann hk hα hV hc₀_lt 0 ∈
        (nonlocalDelayOp .neumann k V α).spectrum ∧
        ‖asymptoticRemainder .neumann hk hα hV hc₀_lt 0‖ ≤ 1 / (100 * Real.pi ^ 8)) ∧
      (∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ hN₀ : IsLargeEnoughCutoff .dirichlet k N₀ c₀,
        (nonlocalDelayOp .dirichlet k V α).spectrum =
          finiteBlockPointSpectrum .dirichlet hk hα hV hN₀ ∪
            {μ : ℂ | ∃ m ≥ N₀,
              truncatedPerturbedEigenvalue .dirichlet hk hα hV hN₀ m = μ} ∧
        (finiteBlockPointSpectrum .dirichlet hk hα hV hN₀).Finite ∧
        (finiteBlockPointSpectrum .dirichlet hk hα hV hN₀).ncard ≤ N₀ ∧
        ∀ m ≥ N₀,
          ‖truncatedAsymptoticRemainder .dirichlet hk hα hV hN₀ m‖ ≤
            1 / (100 * Real.pi ^ 8 * ((m + 1 : ℕ) : ℝ) ^ 6)) ∧
      (∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ hN₀ : IsLargeEnoughCutoff .neumann k N₀ c₀,
        (nonlocalDelayOp .neumann k V α).spectrum =
          finiteBlockPointSpectrum .neumann hk hα hV hN₀ ∪
            {μ : ℂ | ∃ n ≥ N₀,
              truncatedPerturbedEigenvalue .neumann hk hα hV hN₀ n = μ} ∧
        (finiteBlockPointSpectrum .neumann hk hα hV hN₀).Finite ∧
        (finiteBlockPointSpectrum .neumann hk hα hV hN₀).ncard ≤ N₀ ∧
        ∀ n ≥ N₀,
          ‖truncatedAsymptoticRemainder .neumann hk hα hV hN₀ n‖ ≤
            1 / (100 * Real.pi ^ 8 * (n : ℝ) ^ 6)) := by
  dsimp only
  have hk : 0 < (2 : ℕ) := by decide
  have hα : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hV : SatisfiesPotentialBound (examplePotential (1 / 2)) (1 / 2) (1 / 20) :=
    satisfiesPotentialBound_examplePotential hα
  have hc₀_pos : (0 : ℝ) < 1 / 20 := by norm_num
  have hc₀_lt : (1 / 20 : ℝ) < 1 / 8 := by norm_num
  refine ⟨hk, hα, hV, hc₀_lt, hc₀_pos, fun bc ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := theorem_1_mSectorial_and_compactResolvent bc hk hα hV hc₀_pos
    have h6 := theorem6_similarity_nonlocalDelayOp bc hk hα hV hc₀_lt
    have hspec := spectrum_nonlocalDelayOp_eq_range_perturbedEigenvalue bc hk hα hV hc₀_lt
    have hspec_ne : (nonlocalDelayOp bc 2 (examplePotential (1 / 2)) (1 / 2)).spectrum.Nonempty :=
      ⟨perturbedEigenvalue bc hk hα hV hc₀_lt 0, hspec.1.symm ▸ ⟨0, rfl⟩⟩
    have hpt_ne :
        (nonlocalDelayOp bc 2 (examplePotential (1 / 2)) (1 / 2)).pointSpectrum.Nonempty :=
      ⟨perturbedEigenvalue bc hk hα hV hc₀_lt 0, hspec.2.symm ▸ ⟨0, rfl⟩⟩
    have hl : IsLargeEnoughCutoff bc 2 1 (1 / 20) := by
      rw [isLargeEnoughCutoff_def, tailSpectralBound_of_pos bc 2 le_rfl]
      have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      have hpi4 : (16 : ℝ) ≤ Real.pi ^ (2 * 2) := by
        have : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        rw [this]
        exact pow_le_pow_left₀ zero_le_two hpi 4
      have hidx1 : (1 : ℝ) ≤ (modeNatIndex bc 1 : ℝ) := by
        have : 1 ≤ modeNatIndex bc 1 := le_trans le_rfl (modeNatIndex_ge_self bc 1)
        exact_mod_cast this
      have hidx3 : (1 : ℝ) ≤ (modeNatIndex bc 1 : ℝ) ^ (2 * 2 - 1) := one_le_pow₀ hidx1
      have hden : (16 : ℝ) ≤ Real.pi ^ (2 * 2) * (modeNatIndex bc 1 : ℝ) ^ (2 * 2 - 1) := by
        nlinarith
      rw [div_lt_one (by linarith)]
      have hnum : 18 * max (1 / 20 : ℝ) 0 = 9 / 10 := by norm_num
      rw [hnum]
      exact (by norm_num : (9 / 10 : ℝ) < 16).trans_le hden
    have h7 := similarity_of_isLargeEnoughCutoff bc hk hα hV hl
    obtain ⟨hfin, hcard⟩ := finite_finiteBlockPointSpectrum_card_le bc hk hα hV hl
    refine ⟨h1.1, h1.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, hspec_ne, hpt_ne,
      h6.2.2.2.2.1, h6.2.2.2.1,
      ⟨hl, h7.1, h7.2.2.2, spectrum_nonlocalDelayOp_eq_finiteBlock_union_tail bc hk hα hV hl,
        hfin, hcard⟩,
      fun l₀ ↦ ?_⟩
    obtain ⟨l, hl_ge, hl_cut, hth7⟩ := theorem7_large_cutoff_similarity bc hk (1 / 20) l₀
    have hinst7 := hth7 (examplePotential (1 / 2)) (1 / 2) hα hV
    exact ⟨l, hl_ge, hl_cut, hinst7.1, hinst7.2.2.2⟩
  · intro m
    have h2 := theorem2_dirichlet_asymptotics hk hα hV hc₀_lt m
    refine ⟨h2.1, h2.2.2.trans ?_⟩
    have heq : 80 * (1 / 20 : ℝ) ^ 3 / (Real.pi ^ (4 * 2) * ((m + 1 : ℕ) : ℝ) ^ (4 * 2 - 2)) =
        1 / (100 * Real.pi ^ 8 * ((m + 1 : ℕ) : ℝ) ^ 6) := by
      have hnum : (80 : ℝ) * (1 / 20 : ℝ) ^ 3 = 1 / 100 := by norm_num
      rw [hnum, show 4 * 2 = 8 by rfl, show 4 * 2 - 2 = 6 by rfl, div_div, mul_assoc]
    exact heq.le
  · intro n hn
    have h2 := theorem2_neumann_asymptotics hk hn hα hV hc₀_lt
    refine ⟨h2.1, h2.2.2.trans ?_⟩
    have heq : 80 * (1 / 20 : ℝ) ^ 3 / (Real.pi ^ (4 * 2) * (n : ℝ) ^ (4 * 2 - 2)) =
        1 / (100 * Real.pi ^ 8 * (n : ℝ) ^ 6) := by
      have hnum : (80 : ℝ) * (1 / 20 : ℝ) ^ 3 = 1 / 100 := by norm_num
      rw [hnum, show 4 * 2 = 8 by rfl, show 4 * 2 - 2 = 6 by rfl, div_div, mul_assoc]
    exact heq.le
  · have h2 := theorem2_neumann_asymptotics_zero hk hα hV hc₀_lt
    refine ⟨h2.1, h2.2.2.trans ?_⟩
    have heq : 80 * (1 / 20 : ℝ) ^ 3 / Real.pi ^ (4 * 2) = 1 / (100 * Real.pi ^ 8) := by
      have hnum : (80 : ℝ) * (1 / 20 : ℝ) ^ 3 = 1 / 100 := by norm_num
      rw [hnum, show 4 * 2 = 8 by rfl, div_div]
    exact heq.le
  · obtain ⟨N₀, hN₀_ge, hN₀, hrem⟩ := remark4_dirichlet_large_n_asymptotics hk (1 / 20)
    have hinst := hrem (examplePotential (1 / 2)) (1 / 2) hα hV
    refine ⟨N₀, hN₀_ge, hN₀, hinst.1, hinst.2.1, hinst.2.2.1, fun m hm ↦ ?_⟩
    refine (hinst.2.2.2 m hm).2.trans ?_
    have heq : 80 * (1 / 20 : ℝ) ^ 3 / (Real.pi ^ (4 * 2) * ((m + 1 : ℕ) : ℝ) ^ (4 * 2 - 2)) =
        1 / (100 * Real.pi ^ 8 * ((m + 1 : ℕ) : ℝ) ^ 6) := by
      have hnum : (80 : ℝ) * (1 / 20 : ℝ) ^ 3 = 1 / 100 := by norm_num
      rw [hnum, show 4 * 2 = 8 by rfl, show 4 * 2 - 2 = 6 by rfl, div_div, mul_assoc]
    exact heq.le
  · obtain ⟨N₀, hN₀_ge, hN₀, hrem⟩ := remark4_neumann_large_n_asymptotics hk (1 / 20)
    have hinst := hrem (examplePotential (1 / 2)) (1 / 2) hα hV
    refine ⟨N₀, hN₀_ge, hN₀, hinst.1, hinst.2.1, hinst.2.2.1, fun n hn ↦ ?_⟩
    refine (hinst.2.2.2 n hn).2.trans ?_
    have heq : 80 * (1 / 20 : ℝ) ^ 3 / (Real.pi ^ (4 * 2) * (n : ℝ) ^ (4 * 2 - 2)) =
        1 / (100 * Real.pi ^ 8 * (n : ℝ) ^ 6) := by
      have hnum : (80 : ℝ) * (1 / 20 : ℝ) ^ 3 = 1 / 100 := by norm_num
      rw [hnum, show 4 * 2 = 8 by rfl, show 4 * 2 - 2 = 6 by rfl, div_div, mul_assoc]
    exact heq.le

end Papers.arxiv_2606_21263
