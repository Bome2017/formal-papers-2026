module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyrille Yetuyetu Kesiku, Begonya
   Garcia-Zapirain, "How Quantum Circuits Actually Learn: A Causal Identification of Genuine
   Quantum Contributions", arXiv:2603.16321 (v1), https://arxiv.org/abs/2603.16321. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.HigherMoments
public import Papers.arxiv_2603_16321.CausalDecomposition
public import Papers.arxiv_2603_16321.PairwiseTopology

/-!
# Quantum Contribution Metrics, Intra-Sample Thresholds, and Mediation Regimes

Formalizes Mean Absolute Mediated Contribution (`mamc`), Relative Quantum Contribution (`rqc`),
data-driven intra-sample significance thresholds (`intraSampleThreshold`), the seven interpretable
causal mediation regimes (`MediationRegime`), the nine-cell $(\mathrm{NIE}, \Delta Y)$ plane
classification with excluded degenerate cells (`PlaneMediationRegime`), and the four-qubit pairwise
topology regime trichotomy from Kesiku and Garcia-Zapirain (`arXiv:2603.16321v1`).

## Main declarations

- **Contribution metrics**: `mamc`, `mamc_eq_abs_mul`, `mamc_eq_zero_iff`, `sum_mamc_pos_iff`,
  `abs_indirectEffect_le_sum_mamc`, `mediatorContrast_pairwise_eq_zero`, `mamc_pairwise_eq_zero`,
  `indirectEffect_pairwise_eq_zero`, `rqc`, `rqc_nonneg`, `rqc_le_hundred`, `sum_rqc_eq_hundred`,
  `rqc_eq_hundred_iff`, `rqc_eq_abs_mul_ratio`, `rqc_smul_left`, `rqc_smul_right`.
- **Intra-sample thresholds**: `sampleTotalEffectVec`, `sampleMean_sampleTotalEffectVec`,
  `intraSampleThreshold`, `defaultIntraSampleThreshold`, `intraSampleThreshold_nonneg`,
  `defaultIntraSampleThreshold_le_of_half_le`, `intraSampleThreshold_pos_iff`,
  `intraSampleThreshold_add_baseline_shift`, `intraSampleThreshold_add_treatment_shift`,
  `intraSampleThreshold_smul`, `intraSampleThreshold_pos_smul`.
- **Mediation & plane regimes**: `MediationRegime`, `SatisfiesTableRegime`,
  `satisfiesTableRegime_unique`, `exists_witness_every_tableRegime`, `PlaneMediationRegime`,
  `PlaneMediationRegime.IsExcluded`, `SatisfiesPlaneRegime`, `classifyPlaneRegime`,
  `satisfiesPlaneRegime_iff_classify`, `exists_witness_every_planeRegime`,
  `MediationRegime.toPlane`, `satisfiesPlaneRegime_toPlane`, `not_isExcluded_toPlane`,
  `exists_toPlane_eq_iff_not_isExcluded`, `quantumIdle_direct_neg`,
  `architectureDeleterious_direct_neg`, `pairwise_planeRegime_trichotomy`,
  `pairwise_circuit_planeRegime_trichotomy`, `pairwise_circuit_not_quantumAdvantage`.

## Source correspondence

- `arXiv:2603.16321v1`, Section 2.3 (`eq:MAMC`, `eq:RQC`, Fig. 3): `mamc` and `rqc` API.
- `arXiv:2603.16321v1`, Section 4 (`sec:threshold`): `intraSampleThreshold` and shift/scale API.
- `arXiv:2603.16321v1`, Section 2.4 (`tab1`, Sections 2.4.1--2.4.2, Figs. 4--5) and Section 4:
  `MediationRegime`, `PlaneMediationRegime`, `classifyPlaneRegime`, and pairwise trichotomy.

## Formalization notes
None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2603_16321

/-! ### 1. Mean Absolute Mediated Contribution (MAMC) and Relative Quantum Contribution (RQC) -/

section QuantumContributions

/-- Mean Absolute Mediated Contribution $\overline{\mathcal{E}}_{M_k} = N^{-1} \sum_{s=1}^N
|\alpha_k \beta_k|$ of quantum mediator $k$ across $N$ test samples. -/
noncomputable def mamc (N : ℕ) {K : ℕ} (α β : Fin K → ℝ) (k : Fin K) : ℝ :=
  (N : ℝ)⁻¹ * ∑ _s : Fin N, |α k * β k|
lemma mamc_def (N : ℕ) {K : ℕ} (α β : Fin K → ℝ) (k : Fin K) :
    mamc N α β k = (N : ℝ)⁻¹ * ∑ _s : Fin N, |α k * β k| := by rfl
@[simp, grind =] lemma mamc_apply (N : ℕ) {K : ℕ} (α β : Fin K → ℝ) (k : Fin K) :
    mamc N α β k = (N : ℝ)⁻¹ * ∑ _s : Fin N, |α k * β k| := by rfl

/-- At zero sample size $N = 0$, `mamc` evaluates to $0$. -/
theorem mamc_zero {K : ℕ} (α β : Fin K → ℝ) (k : Fin K) : mamc 0 α β k = 0 := by simp
/-- For $0 < N$, `mamc N α β k = |α k * β k|` since $\alpha_k, \beta_k$ are constant across samples
in the linear structural causal model. -/
theorem mamc_eq_abs_mul {N K : ℕ} (hN : 0 < N) (α β : Fin K → ℝ) (k : Fin K) :
    mamc N α β k = |α k * β k| := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [mamc_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ hN']
/-- Every mediator's `mamc` is nonnegative for all $N$, $\alpha$, and $\beta$. -/
theorem mamc_nonneg (N : ℕ) {K : ℕ} (α β : Fin K → ℝ) (k : Fin K) : 0 ≤ mamc N α β k :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
/-- For $0 < N$, `mamc N α β k = 0` holds iff either $\alpha_k = 0$ or $\beta_k = 0$. -/
theorem mamc_eq_zero_iff {N K : ℕ} (hN : 0 < N) (α β : Fin K → ℝ) (k : Fin K) :
    mamc N α β k = 0 ↔ α k = 0 ∨ β k = 0 := by
  rw [mamc_eq_abs_mul hN, abs_eq_zero, mul_eq_zero]
/-- Symmetry of `mamc` in the path coefficient vectors $\alpha$ and $\beta$. -/
theorem mamc_comm (N : ℕ) {K : ℕ} (α β : Fin K → ℝ) (k : Fin K) :
    mamc N α β k = mamc N β α k := by simp [mul_comm]
/-- Scaling $\alpha$ by $c \in \mathbb{R}$ scales `mamc` by $|c|$. -/
theorem mamc_smul_left (N : ℕ) {K : ℕ} (c : ℝ) (α β : Fin K → ℝ) (k : Fin K) :
    mamc N (c • α) β k = |c| * mamc N α β k := by
  rw [mamc_def, mamc_def]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, abs_mul, ← Finset.mul_sum]; ring
/-- Scaling $\beta$ by $c \in \mathbb{R}$ scales `mamc` by $|c|$. -/
theorem mamc_smul_right (N : ℕ) {K : ℕ} (c : ℝ) (α β : Fin K → ℝ) (k : Fin K) :
    mamc N α (c • β) k = |c| * mamc N α β k := by rw [mamc_comm, mamc_smul_left, mamc_comm]
/-- For $0 < N$, total MAMC is positive iff some mediator $k$ has $\alpha_k \neq 0$ and
$\beta_k \neq 0$. -/
theorem sum_mamc_pos_iff {N K : ℕ} (hN : 0 < N) (α β : Fin K → ℝ) :
    0 < ∑ k : Fin K, mamc N α β k ↔ ∃ k : Fin K, α k ≠ 0 ∧ β k ≠ 0 := by
  simp_rw [mamc_eq_abs_mul hN]
  rw [Finset.sum_pos_iff_of_nonneg fun k _ ↦ abs_nonneg _]
  simp only [Finset.mem_univ, true_and, abs_pos, ne_eq, mul_eq_zero, not_or]
/-- For $0 < N$, the magnitude of the total natural indirect effect $|\sum_k \alpha_k \beta_k|$ is
bounded above by the total MAMC $\sum_k \overline{\mathcal{E}}_{M_k}$. -/
theorem abs_indirectEffect_le_sum_mamc {N K : ℕ} (hN : 0 < N) (α β : Fin K → ℝ) :
    |∑ k : Fin K, α k * β k| ≤ ∑ k : Fin K, mamc N α β k :=
  (Finset.abs_sum_le_sum_abs (fun k ↦ α k * β k) Finset.univ).trans_eq
    (Finset.sum_congr rfl fun k _ ↦ (mamc_eq_abs_mul hN α β k).symm)

/-- For any two four-qubit `pairwise` circuit configurations, the empirical mediator contrast vector
$\alpha$ across $(S_A, \gamma_A, L_A, I(A{:}B))$ vanishes identically. -/
theorem mediatorContrast_pairwise_eq_zero (N d₀ d₁ : ℕ) (x : Fin N → Fin 4 → ℝ)
    (p₀ : Fin N → Fin d₀ → Fin 4 → Fin 3 → ℝ) (p₁ : Fin N → Fin d₁ → Fin 4 → Fin 3 → ℝ) :
    (fun k : Fin 4 ↦ (N : ℝ)⁻¹ * ∑ s : Fin N,
      (mediatorVector (trainedCircuitState .pairwise d₁ (x s) (p₁ s)) k -
        mediatorVector (trainedCircuitState .pairwise d₀ (x s) (p₀ s)) k)) = 0 := by
  ext k; simp [mediatorVector_pairwise]
/-- Every mediator $k \in \mathrm{Fin}\, 4$ has zero `mamc` under any empirical mediator contrast
between four-qubit `pairwise` circuit configurations. -/
theorem mamc_pairwise_eq_zero (N d₀ d₁ : ℕ) (x : Fin N → Fin 4 → ℝ)
    (p₀ : Fin N → Fin d₀ → Fin 4 → Fin 3 → ℝ) (p₁ : Fin N → Fin d₁ → Fin 4 → Fin 3 → ℝ)
    (β : Fin 4 → ℝ) (k : Fin 4) :
    mamc N (fun j : Fin 4 ↦ (N : ℝ)⁻¹ * ∑ s : Fin N,
      (mediatorVector (trainedCircuitState .pairwise d₁ (x s) (p₁ s)) j -
        mediatorVector (trainedCircuitState .pairwise d₀ (x s) (p₀ s)) j)) β k = 0 := by
  rw [mediatorContrast_pairwise_eq_zero]; simp
/-- The aggregated indirect effect $\sum_{k=0}^3 \alpha_k \beta_k$ vanishes identically for any
empirical mediator contrast between four-qubit `pairwise` circuit configurations. -/
theorem indirectEffect_pairwise_eq_zero (N d₀ d₁ : ℕ) (x : Fin N → Fin 4 → ℝ)
    (p₀ : Fin N → Fin d₀ → Fin 4 → Fin 3 → ℝ) (p₁ : Fin N → Fin d₁ → Fin 4 → Fin 3 → ℝ)
    (β : Fin 4 → ℝ) :
    (∑ k : Fin 4,
      (fun j : Fin 4 ↦ (N : ℝ)⁻¹ * ∑ s : Fin N,
        (mediatorVector (trainedCircuitState .pairwise d₁ (x s) (p₁ s)) j -
          mediatorVector (trainedCircuitState .pairwise d₀ (x s) (p₀ s)) j)) k * β k) = 0 := by
  rw [mediatorContrast_pairwise_eq_zero]; simp

/-- Relative Quantum Contribution $\mathrm{RQC}_{M_k} = (\overline{\mathcal{E}}_{M_k} / \sum_j
\overline{\mathcal{E}}_{M_j}) \times 100$ expressing mediator $k$'s percentage share. -/
noncomputable def rqc (N : ℕ) {K : ℕ} (α β : Fin K → ℝ) (k : Fin K) : ℝ :=
  (mamc N α β k / ∑ j : Fin K, mamc N α β j) * 100
lemma rqc_def (N : ℕ) {K : ℕ} (α β : Fin K → ℝ) (k : Fin K) :
    rqc N α β k = (mamc N α β k / ∑ j : Fin K, mamc N α β j) * 100 := by rfl
@[simp, grind =] lemma rqc_apply (N : ℕ) {K : ℕ} (α β : Fin K → ℝ) (k : Fin K) :
    rqc N α β k = (mamc N α β k / ∑ j : Fin K, mamc N α β j) * 100 := by rfl

/-- Every mediator's `rqc` is nonnegative for all $N$, $\alpha$, and $\beta$. -/
theorem rqc_nonneg (N : ℕ) {K : ℕ} (α β : Fin K → ℝ) (k : Fin K) : 0 ≤ rqc N α β k :=
  mul_nonneg
    (div_nonneg (mamc_nonneg N α β k) (Finset.sum_nonneg fun j _ ↦ mamc_nonneg N α β j))
    (by norm_num)
/-- When the total MAMC is positive, each mediator's `rqc` is at most $100$. -/
theorem rqc_le_hundred {N K : ℕ} {α β : Fin K → ℝ}
    (hpos : 0 < ∑ j : Fin K, mamc N α β j) (k : Fin K) : rqc N α β k ≤ 100 := by
  rw [rqc_def]
  have hdiv : mamc N α β k / ∑ j : Fin K, mamc N α β j ≤ 1 :=
    (div_le_one hpos).mpr (Finset.single_le_sum (fun j _ ↦ mamc_nonneg N α β j) (Finset.mem_univ k))
  linarith
/-- When the total MAMC is positive, the `rqc` percentages sum to $100$ across all $K$ mediators. -/
theorem sum_rqc_eq_hundred {N K : ℕ} {α β : Fin K → ℝ}
    (hpos : 0 < ∑ j : Fin K, mamc N α β j) : ∑ k : Fin K, rqc N α β k = 100 := by
  simp_rw [rqc_def]; rw [← Finset.sum_mul, ← Finset.sum_div, div_self hpos.ne', one_mul]
/-- When total MAMC is positive, mediator $k$ has `rqc = 100` iff all $j \neq k$ have zero MAMC. -/
theorem rqc_eq_hundred_iff {N K : ℕ} {α β : Fin K → ℝ}
    (hpos : 0 < ∑ j : Fin K, mamc N α β j) (k : Fin K) :
    rqc N α β k = 100 ↔ ∀ j : Fin K, j ≠ k → mamc N α β j = 0 := by
  rw [rqc_def]
  have h100 : (mamc N α β k / ∑ j : Fin K, mamc N α β j) * 100 = 100 ↔
      mamc N α β k = ∑ j : Fin K, mamc N α β j :=
    ⟨fun h ↦ (div_eq_one_iff_eq hpos.ne').mp (by linarith),
      fun h ↦ by rw [h, div_self hpos.ne', one_mul]⟩
  rw [h100, ← Finset.add_sum_erase Finset.univ (fun j ↦ mamc N α β j) (Finset.mem_univ k)]
  have herase : ∀ j ∈ Finset.univ.erase k, 0 ≤ mamc N α β j := fun j _ ↦ mamc_nonneg N α β j
  refine ⟨fun h j hjk ↦ (Finset.sum_eq_zero_iff_of_nonneg herase).mp (by linarith) j
    (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩), fun h ↦ ?_⟩
  have hz : ∑ x ∈ Finset.univ.erase k, mamc N α β x = 0 :=
    Finset.sum_eq_zero fun j hj ↦ h j (Finset.mem_erase.mp hj).1
  linarith
/-- For $0 < N$, `rqc` equals $(|\alpha_k \beta_k| / \sum_j |\alpha_j \beta_j|) \times 100$. -/
theorem rqc_eq_abs_mul_ratio {N K : ℕ} (hN : 0 < N) (α β : Fin K → ℝ) (k : Fin K) :
    rqc N α β k = (|α k * β k| / ∑ j : Fin K, |α j * β j|) * 100 := by
  rw [rqc_def, mamc_eq_abs_mul hN]; congr 2
  exact Finset.sum_congr rfl fun j _ ↦ mamc_eq_abs_mul hN α β j
/-- Nonzero scalar rescaling of $\alpha$ leaves `rqc` invariant. -/
theorem rqc_smul_left {N K : ℕ} {c : ℝ} (hc : c ≠ 0) (α β : Fin K → ℝ) (k : Fin K) :
    rqc N (c • α) β k = rqc N α β k := by
  simp_rw [rqc_def, mamc_smul_left]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]
/-- Nonzero scalar rescaling of $\beta$ leaves `rqc` invariant. -/
theorem rqc_smul_right {N K : ℕ} {c : ℝ} (hc : c ≠ 0) (α β : Fin K → ℝ) (k : Fin K) :
    rqc N α (c • β) k = rqc N α β k := by
  simp_rw [rqc_def, mamc_smul_right]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]

end QuantumContributions

/-! ### 2. Data-Driven Intra-Sample Significance Threshold -/

section IntraSampleThreshold

/-- Vector of paired sample-level total effects $\Delta Y_s = Y_{s,1} - Y_{s,0}$ across $N$ test
samples. -/
def sampleTotalEffectVec {N : ℕ} (Y : Fin N → Bool → ℝ) : Fin N → ℝ :=
  fun s ↦ sampleTotalEffect (Y s false) (Y s true)
lemma sampleTotalEffectVec_def {N : ℕ} (Y : Fin N → Bool → ℝ) :
    sampleTotalEffectVec Y = fun s ↦ sampleTotalEffect (Y s false) (Y s true) := by rfl
@[simp, grind =] lemma sampleTotalEffectVec_apply {N : ℕ} (Y : Fin N → Bool → ℝ) (s : Fin N) :
    sampleTotalEffectVec Y s = sampleTotalEffect (Y s false) (Y s true) := by rfl
/-- The empirical mean of `sampleTotalEffectVec Y` coincides with `empiricalATE Y`. -/
theorem sampleMean_sampleTotalEffectVec {N : ℕ} (Y : Fin N → Bool → ℝ) :
    ProbabilityTheory.sampleMean (sampleTotalEffectVec Y) = empiricalATE Y := by
  rw [ProbabilityTheory.sampleMean_apply, empiricalATE_def, Fintype.card_fin, div_eq_inv_mul]; rfl

/-- Data-driven intra-sample threshold $\epsilon_{\mathrm{intra}} = c \cdot \mathrm{SD}(\Delta Y)$.
-/
noncomputable def intraSampleThreshold {N : ℕ} (c : ℝ) (Y : Fin N → Bool → ℝ) : ℝ :=
  c * ProbabilityTheory.sampleStdDev (sampleTotalEffectVec Y)
lemma intraSampleThreshold_def {N : ℕ} (c : ℝ) (Y : Fin N → Bool → ℝ) :
    intraSampleThreshold c Y = c * ProbabilityTheory.sampleStdDev (sampleTotalEffectVec Y) := by rfl
@[simp, grind =] lemma intraSampleThreshold_apply {N : ℕ} (c : ℝ) (Y : Fin N → Bool → ℝ) :
    intraSampleThreshold c Y = c * ProbabilityTheory.sampleStdDev (sampleTotalEffectVec Y) := by rfl
/-- Default conservative intra-sample significance threshold at $c = 1/2$ ($0.5$). -/
noncomputable def defaultIntraSampleThreshold {N : ℕ} (Y : Fin N → Bool → ℝ) : ℝ :=
  intraSampleThreshold (1 / 2) Y
lemma defaultIntraSampleThreshold_def {N : ℕ} (Y : Fin N → Bool → ℝ) :
    defaultIntraSampleThreshold Y = intraSampleThreshold (1 / 2) Y := by rfl
@[simp, grind =] lemma defaultIntraSampleThreshold_apply {N : ℕ} (Y : Fin N → Bool → ℝ) :
    defaultIntraSampleThreshold Y = intraSampleThreshold (1 / 2) Y := by rfl

/-- For any nonnegative constant $0 \le c$, `intraSampleThreshold c Y` is nonnegative. -/
theorem intraSampleThreshold_nonneg {N : ℕ} {c : ℝ} (hc : 0 ≤ c) (Y : Fin N → Bool → ℝ) :
    0 ≤ intraSampleThreshold c Y :=
  mul_nonneg hc (ProbabilityTheory.sampleStdDev_nonneg (sampleTotalEffectVec Y))
/-- The default intra-sample threshold ($c = 1/2$) is always nonnegative. -/
theorem defaultIntraSampleThreshold_nonneg {N : ℕ} (Y : Fin N → Bool → ℝ) :
    0 ≤ defaultIntraSampleThreshold Y := intraSampleThreshold_nonneg (by norm_num) Y
/-- For $c \ge 1/2$, `defaultIntraSampleThreshold Y ≤ intraSampleThreshold c Y`. -/
theorem defaultIntraSampleThreshold_le_of_half_le {N : ℕ} {c : ℝ} (hc : 1 / 2 ≤ c)
    (Y : Fin N → Bool → ℝ) : defaultIntraSampleThreshold Y ≤ intraSampleThreshold c Y := by
  rw [defaultIntraSampleThreshold_def, intraSampleThreshold_def, intraSampleThreshold_def]
  exact mul_le_mul_of_nonneg_right hc (ProbabilityTheory.sampleStdDev_nonneg _)
/-- For $0 < c$, `0 < intraSampleThreshold c Y` holds iff two samples have distinct $\Delta Y_s$. -/
theorem intraSampleThreshold_pos_iff {N : ℕ} {c : ℝ} (hc : 0 < c) (Y : Fin N → Bool → ℝ) :
    0 < intraSampleThreshold c Y ↔
      ∃ s₁ s₂ : Fin N, sampleTotalEffectVec Y s₁ ≠ sampleTotalEffectVec Y s₂ := by
  rw [intraSampleThreshold_def, mul_pos_iff_of_pos_left hc, ProbabilityTheory.sampleStdDev_pos_iff]

/-- Sample-specific baseline shifts $b_s$ leave `sampleTotalEffectVec` unchanged. -/
theorem sampleTotalEffectVec_add_baseline_shift {N : ℕ} (Y : Fin N → Bool → ℝ) (b : Fin N → ℝ) :
    sampleTotalEffectVec (fun s t ↦ Y s t + b s) = sampleTotalEffectVec Y := by ext s; simp
/-- Sample-specific baseline shifts $b_s$ leave `intraSampleThreshold` unchanged. -/
theorem intraSampleThreshold_add_baseline_shift {N : ℕ} (c : ℝ) (Y : Fin N → Bool → ℝ)
    (b : Fin N → ℝ) :
    intraSampleThreshold c (fun s t ↦ Y s t + b s) = intraSampleThreshold c Y := by
  rw [intraSampleThreshold_def, sampleTotalEffectVec_add_baseline_shift, intraSampleThreshold_def]

/-- Constant treatment shift $\delta$ on $Y_{s,1}$ shifts `sampleTotalEffectVec` by $+\delta$. -/
theorem sampleTotalEffectVec_add_treatment_shift {N : ℕ} (Y : Fin N → Bool → ℝ) (δ : ℝ) :
    sampleTotalEffectVec (fun s t ↦ Y s t + if t then δ else 0) =
      fun s ↦ sampleTotalEffectVec Y s + δ := by
  ext s
  simp only [sampleTotalEffectVec_apply, sampleTotalEffect_apply, ↓reduceIte, Bool.false_eq_true,
    add_zero]; ring
/-- Constant treatment shift $\delta$ on $Y_{s,1}$ leaves `intraSampleThreshold` invariant. -/
theorem intraSampleThreshold_add_treatment_shift {N : ℕ} (c : ℝ) (Y : Fin N → Bool → ℝ) (δ : ℝ) :
    intraSampleThreshold c (fun s t ↦ Y s t + if t then δ else 0) = intraSampleThreshold c Y := by
  rw [intraSampleThreshold_def, sampleTotalEffectVec_add_treatment_shift,
    ProbabilityTheory.sampleStdDev_add_const, intraSampleThreshold_def]

/-- Scaling paired outcomes by $a \in \mathbb{R}$ scales `sampleTotalEffectVec` by $a$. -/
theorem sampleTotalEffectVec_smul {N : ℕ} (a : ℝ) (Y : Fin N → Bool → ℝ) :
    sampleTotalEffectVec (a • Y) = fun s ↦ a * sampleTotalEffectVec Y s := by
  ext s
  simp only [sampleTotalEffectVec_apply, sampleTotalEffect_apply, Pi.smul_apply, smul_eq_mul]; ring
/-- Scaling paired outcomes by $a \in \mathbb{R}$ scales `intraSampleThreshold c` by $|a|$. -/
theorem intraSampleThreshold_smul {N : ℕ} (a c : ℝ) (Y : Fin N → Bool → ℝ) :
    intraSampleThreshold c (a • Y) = |a| * intraSampleThreshold c Y := by
  rw [intraSampleThreshold_def, sampleTotalEffectVec_smul,
    ProbabilityTheory.sampleStdDev_const_mul, intraSampleThreshold_def]; ring
/-- For $0 \le a$, scaling paired outcomes by $a$ scales `intraSampleThreshold c` by $a$. -/
theorem intraSampleThreshold_pos_smul {N : ℕ} {a : ℝ} (ha : 0 ≤ a) (c : ℝ)
    (Y : Fin N → Bool → ℝ) : intraSampleThreshold c (a • Y) = a * intraSampleThreshold c Y := by
  rw [intraSampleThreshold_smul, abs_of_nonneg ha]

end IntraSampleThreshold

/-! ### 3. Causal Mediation Regimes and Excluded Plane Regimes -/

section CausalMediationRegimes

/-- The seven physically interpretable causal mediation regimes categorizing architectural
interventions by $(\tau, \sum_k \alpha_k \beta_k, \Delta Y)$ relative to threshold $\epsilon$. -/
inductive MediationRegime where
  /-- Positive direct, indirect, and total effects ($\tau, \mathrm{NIE}, \Delta Y > \epsilon$). -/
  | quantumAdvantage
  /-- Beneficial mediation outweighed by $\tau < -\epsilon$ with $\Delta Y < -\epsilon$. -/
  | maskedQuantum
  /-- Negative direct, indirect, and total effects ($\tau, \mathrm{NIE}, \Delta Y < -\epsilon$). -/
  | doubleDetrimental
  /-- Positive $\tau, \Delta Y > \epsilon$ despite negative mediation $\mathrm{NIE} < -\epsilon$. -/
  | classicalDominated
  /-- Negligible direct, indirect, and total effects within $[-\epsilon, \epsilon]$. -/
  | neutral
  /-- Opposing $\tau > \epsilon$ and $\mathrm{NIE} < -\epsilon$ with $|\Delta Y| \le \epsilon$. -/
  | compensatory
  /-- Positive $\tau, \Delta Y > \epsilon$ with negligible $|\mathrm{NIE}| \le \epsilon$. -/
  | classicalScalable
  deriving DecidableEq, Repr

/-- Three-pathway threshold membership predicate for `MediationRegime`. -/
def SatisfiesTableRegime (r : MediationRegime) (ε τ nie ΔY : ℝ) : Prop :=
  match r with
  | .quantumAdvantage => ε < τ ∧ ε < nie ∧ ε < ΔY | .maskedQuantum => τ < -ε ∧ ε < nie ∧ ΔY < -ε
  | .doubleDetrimental => τ < -ε ∧ nie < -ε ∧ ΔY < -ε
  | .classicalDominated => ε < τ ∧ nie < -ε ∧ ε < ΔY
  | .neutral => (-ε ≤ τ ∧ τ ≤ ε) ∧ (-ε ≤ nie ∧ nie ≤ ε) ∧ (-ε ≤ ΔY ∧ ΔY ≤ ε)
  | .compensatory => ε < τ ∧ nie < -ε ∧ (-ε ≤ ΔY ∧ ΔY ≤ ε)
  | .classicalScalable => ε < τ ∧ (-ε ≤ nie ∧ nie ≤ ε) ∧ ε < ΔY
lemma satisfiesTableRegime_def (r : MediationRegime) (ε τ nie ΔY : ℝ) :
    SatisfiesTableRegime r ε τ nie ΔY ↔
      match r with
      | .quantumAdvantage => ε < τ ∧ ε < nie ∧ ε < ΔY | .maskedQuantum => τ < -ε ∧ ε < nie ∧ ΔY < -ε
      | .doubleDetrimental => τ < -ε ∧ nie < -ε ∧ ΔY < -ε
      | .classicalDominated => ε < τ ∧ nie < -ε ∧ ε < ΔY
      | .neutral => (-ε ≤ τ ∧ τ ≤ ε) ∧ (-ε ≤ nie ∧ nie ≤ ε) ∧ (-ε ≤ ΔY ∧ ΔY ≤ ε)
      | .compensatory => ε < τ ∧ nie < -ε ∧ (-ε ≤ ΔY ∧ ΔY ≤ ε)
      | .classicalScalable => ε < τ ∧ (-ε ≤ nie ∧ nie ≤ ε) ∧ ε < ΔY := by rfl
@[simp, grind =] lemma satisfiesTableRegime_quantumAdvantage_iff (ε τ nie ΔY : ℝ) :
    SatisfiesTableRegime .quantumAdvantage ε τ nie ΔY ↔ ε < τ ∧ ε < nie ∧ ε < ΔY := by rfl
@[simp, grind =] lemma satisfiesTableRegime_maskedQuantum_iff (ε τ nie ΔY : ℝ) :
    SatisfiesTableRegime .maskedQuantum ε τ nie ΔY ↔ τ < -ε ∧ ε < nie ∧ ΔY < -ε := by rfl
@[simp, grind =] lemma satisfiesTableRegime_doubleDetrimental_iff (ε τ nie ΔY : ℝ) :
    SatisfiesTableRegime .doubleDetrimental ε τ nie ΔY ↔ τ < -ε ∧ nie < -ε ∧ ΔY < -ε := by rfl
@[simp, grind =] lemma satisfiesTableRegime_classicalDominated_iff (ε τ nie ΔY : ℝ) :
    SatisfiesTableRegime .classicalDominated ε τ nie ΔY ↔ ε < τ ∧ nie < -ε ∧ ε < ΔY := by rfl
@[simp, grind =] lemma satisfiesTableRegime_neutral_iff (ε τ nie ΔY : ℝ) :
    SatisfiesTableRegime .neutral ε τ nie ΔY ↔
      (-ε ≤ τ ∧ τ ≤ ε) ∧ (-ε ≤ nie ∧ nie ≤ ε) ∧ (-ε ≤ ΔY ∧ ΔY ≤ ε) := by rfl
@[simp, grind =] lemma satisfiesTableRegime_compensatory_iff (ε τ nie ΔY : ℝ) :
    SatisfiesTableRegime .compensatory ε τ nie ΔY ↔
      ε < τ ∧ nie < -ε ∧ (-ε ≤ ΔY ∧ ΔY ≤ ε) := by rfl
@[simp, grind =] lemma satisfiesTableRegime_classicalScalable_iff (ε τ nie ΔY : ℝ) :
    SatisfiesTableRegime .classicalScalable ε τ nie ΔY ↔
      ε < τ ∧ (-ε ≤ nie ∧ nie ≤ ε) ∧ ε < ΔY := by rfl

/-- Absolute-value characterization of the `neutral` regime. -/
theorem satisfiesTableRegime_neutral_iff_abs (ε τ nie ΔY : ℝ) :
    SatisfiesTableRegime .neutral ε τ nie ΔY ↔ |τ| ≤ ε ∧ |nie| ≤ ε ∧ |ΔY| ≤ ε := by
  simp only [satisfiesTableRegime_neutral_iff, abs_le]
/-- Absolute-value characterization of the `compensatory` regime. -/
theorem satisfiesTableRegime_compensatory_iff_abs (ε τ nie ΔY : ℝ) :
    SatisfiesTableRegime .compensatory ε τ nie ΔY ↔ ε < τ ∧ nie < -ε ∧ |ΔY| ≤ ε := by
  simp only [satisfiesTableRegime_compensatory_iff, abs_le]
/-- Absolute-value characterization of the `classicalScalable` regime. -/
theorem satisfiesTableRegime_classicalScalable_iff_abs (ε τ nie ΔY : ℝ) :
    SatisfiesTableRegime .classicalScalable ε τ nie ΔY ↔ ε < τ ∧ |nie| ≤ ε ∧ ε < ΔY := by
  simp only [satisfiesTableRegime_classicalScalable_iff, abs_le]

/-- Under $\Delta Y = \tau + \mathrm{NIE}$, `quantumAdvantage` implies $\Delta Y > 2\epsilon$. -/
theorem quantumAdvantage_total_gt_two_mul {ε τ nie ΔY : ℝ}
    (h : SatisfiesTableRegime .quantumAdvantage ε τ nie ΔY) (hdecomp : ΔY = τ + nie) :
    2 * ε < ΔY := by rcases h with ⟨_, _, _⟩; linarith
/-- Under $\Delta Y = \tau + \mathrm{NIE}$, `doubleDetrimental` implies $\Delta Y < -2\epsilon$. -/
theorem doubleDetrimental_total_lt_neg_two_mul {ε τ nie ΔY : ℝ}
    (h : SatisfiesTableRegime .doubleDetrimental ε τ nie ΔY) (hdecomp : ΔY = τ + nie) :
    ΔY < -2 * ε := by rcases h with ⟨_, _, _⟩; linarith
/-- Under $\Delta Y = \tau + \mathrm{NIE}$, `maskedQuantum` implies $\tau < -2\epsilon$. -/
theorem maskedQuantum_direct_lt_neg_two_mul {ε τ nie ΔY : ℝ}
    (h : SatisfiesTableRegime .maskedQuantum ε τ nie ΔY) (hdecomp : ΔY = τ + nie) :
    τ < -2 * ε := by rcases h with ⟨_, _, _⟩; linarith
/-- Under $\Delta Y = \tau + \mathrm{NIE}$, `classicalDominated` implies $\tau > 2\epsilon$. -/
theorem classicalDominated_direct_gt_two_mul {ε τ nie ΔY : ℝ}
    (h : SatisfiesTableRegime .classicalDominated ε τ nie ΔY) (hdecomp : ΔY = τ + nie) :
    2 * ε < τ := by rcases h with ⟨_, _, _⟩; linarith

/-- Joint realizability of all seven causal mediation regimes under $\Delta Y = \tau + \mathrm{nie}$
for every $\epsilon > 0$. -/
theorem exists_witness_every_tableRegime {ε : ℝ} (hε : 0 < ε) (r : MediationRegime) :
    ∃ τ nie : ℝ, SatisfiesTableRegime r ε τ nie (τ + nie) := by
  cases r
  · exact ⟨2 * ε, 2 * ε, by linarith, by linarith, by linarith⟩
  · exact ⟨-4 * ε, 2 * ε, by linarith, by linarith, by linarith⟩
  · exact ⟨-2 * ε, -2 * ε, by linarith, by linarith, by linarith⟩
  · exact ⟨4 * ε, -2 * ε, by linarith, by linarith, by linarith⟩
  · exact ⟨0, 0, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · exact ⟨2 * ε, -2 * ε, by linarith, by linarith, ⟨by linarith, by linarith⟩⟩
  · exact ⟨2 * ε, 0, by linarith, ⟨by linarith, by linarith⟩, by linarith⟩

/-- Exhaustive nine-cell partition of the $(\mathrm{NIE}, \Delta Y)$ plane relative to
$[-\epsilon, \epsilon]$, including excluded cells `quantumIdle` and `architectureDeleterious`. -/
inductive PlaneMediationRegime where
  /-- $\mathrm{NIE} > \epsilon$ and $\Delta Y > \epsilon$. -/
  | quantumAdvantage
  /-- Excluded cell: $\mathrm{NIE} > \epsilon$ and $-\epsilon \le \Delta Y \le \epsilon$. -/
  | quantumIdle
  /-- $\mathrm{NIE} > \epsilon$ and $\Delta Y < -\epsilon$. -/
  | maskedQuantum
  /-- $-\epsilon \le \mathrm{NIE} \le \epsilon$ and $\Delta Y > \epsilon$. -/
  | classicalScalable
  /-- $-\epsilon \le \mathrm{NIE} \le \epsilon$ and $-\epsilon \le \Delta Y \le \epsilon$. -/
  | neutral
  /-- Excluded cell: $-\epsilon \le \mathrm{NIE} \le \epsilon$ and $\Delta Y < -\epsilon$. -/
  | architectureDeleterious
  /-- $\mathrm{NIE} < -\epsilon$ and $\Delta Y > \epsilon$. -/
  | classicalDominated
  /-- $\mathrm{NIE} < -\epsilon$ and $-\epsilon \le \Delta Y \le \epsilon$. -/
  | compensatory
  /-- $\mathrm{NIE} < -\epsilon$ and $\Delta Y < -\epsilon$. -/
  | doubleDetrimental
  deriving DecidableEq, Repr

/-- Predicate identifying the two excluded plane regimes (`quantumIdle`,
`architectureDeleterious`). -/
def PlaneMediationRegime.IsExcluded (r : PlaneMediationRegime) : Prop :=
  r = .quantumIdle ∨ r = .architectureDeleterious
lemma PlaneMediationRegime.isExcluded_def (r : PlaneMediationRegime) :
    r.IsExcluded ↔ r = .quantumIdle ∨ r = .architectureDeleterious := by rfl
@[simp, grind =] lemma PlaneMediationRegime.isExcluded_iff (r : PlaneMediationRegime) :
    r.IsExcluded ↔ r = .quantumIdle ∨ r = .architectureDeleterious := by rfl

/-- Cell membership predicate for the nine-cell $(\mathrm{NIE}, \Delta Y)$ plane partition. -/
def SatisfiesPlaneRegime (r : PlaneMediationRegime) (ε nie ΔY : ℝ) : Prop :=
  match r with
  | .quantumAdvantage => ε < nie ∧ ε < ΔY | .quantumIdle => ε < nie ∧ (-ε ≤ ΔY ∧ ΔY ≤ ε)
  | .maskedQuantum => ε < nie ∧ ΔY < -ε | .classicalScalable => (-ε ≤ nie ∧ nie ≤ ε) ∧ ε < ΔY
  | .neutral => (-ε ≤ nie ∧ nie ≤ ε) ∧ (-ε ≤ ΔY ∧ ΔY ≤ ε)
  | .architectureDeleterious => (-ε ≤ nie ∧ nie ≤ ε) ∧ ΔY < -ε
  | .classicalDominated => nie < -ε ∧ ε < ΔY | .compensatory => nie < -ε ∧ (-ε ≤ ΔY ∧ ΔY ≤ ε)
  | .doubleDetrimental => nie < -ε ∧ ΔY < -ε
lemma satisfiesPlaneRegime_def (r : PlaneMediationRegime) (ε nie ΔY : ℝ) :
    SatisfiesPlaneRegime r ε nie ΔY ↔
      match r with
      | .quantumAdvantage => ε < nie ∧ ε < ΔY | .quantumIdle => ε < nie ∧ (-ε ≤ ΔY ∧ ΔY ≤ ε)
      | .maskedQuantum => ε < nie ∧ ΔY < -ε | .classicalScalable => (-ε ≤ nie ∧ nie ≤ ε) ∧ ε < ΔY
      | .neutral => (-ε ≤ nie ∧ nie ≤ ε) ∧ (-ε ≤ ΔY ∧ ΔY ≤ ε)
      | .architectureDeleterious => (-ε ≤ nie ∧ nie ≤ ε) ∧ ΔY < -ε
      | .classicalDominated => nie < -ε ∧ ε < ΔY | .compensatory => nie < -ε ∧ (-ε ≤ ΔY ∧ ΔY ≤ ε)
      | .doubleDetrimental => nie < -ε ∧ ΔY < -ε := by rfl
@[simp, grind =] lemma satisfiesPlaneRegime_quantumAdvantage_iff (ε nie ΔY : ℝ) :
    SatisfiesPlaneRegime .quantumAdvantage ε nie ΔY ↔ ε < nie ∧ ε < ΔY := by rfl
@[simp, grind =] lemma satisfiesPlaneRegime_quantumIdle_iff (ε nie ΔY : ℝ) :
    SatisfiesPlaneRegime .quantumIdle ε nie ΔY ↔ ε < nie ∧ (-ε ≤ ΔY ∧ ΔY ≤ ε) := by rfl
@[simp, grind =] lemma satisfiesPlaneRegime_maskedQuantum_iff (ε nie ΔY : ℝ) :
    SatisfiesPlaneRegime .maskedQuantum ε nie ΔY ↔ ε < nie ∧ ΔY < -ε := by rfl
@[simp, grind =] lemma satisfiesPlaneRegime_classicalScalable_iff (ε nie ΔY : ℝ) :
    SatisfiesPlaneRegime .classicalScalable ε nie ΔY ↔ (-ε ≤ nie ∧ nie ≤ ε) ∧ ε < ΔY := by rfl
@[simp, grind =] lemma satisfiesPlaneRegime_neutral_iff (ε nie ΔY : ℝ) :
    SatisfiesPlaneRegime .neutral ε nie ΔY ↔
      (-ε ≤ nie ∧ nie ≤ ε) ∧ (-ε ≤ ΔY ∧ ΔY ≤ ε) := by rfl
@[simp, grind =] lemma satisfiesPlaneRegime_architectureDeleterious_iff (ε nie ΔY : ℝ) :
    SatisfiesPlaneRegime .architectureDeleterious ε nie ΔY ↔
      (-ε ≤ nie ∧ nie ≤ ε) ∧ ΔY < -ε := by rfl
@[simp, grind =] lemma satisfiesPlaneRegime_classicalDominated_iff (ε nie ΔY : ℝ) :
    SatisfiesPlaneRegime .classicalDominated ε nie ΔY ↔ nie < -ε ∧ ε < ΔY := by rfl
@[simp, grind =] lemma satisfiesPlaneRegime_compensatory_iff (ε nie ΔY : ℝ) :
    SatisfiesPlaneRegime .compensatory ε nie ΔY ↔ nie < -ε ∧ (-ε ≤ ΔY ∧ ΔY ≤ ε) := by rfl
@[simp, grind =] lemma satisfiesPlaneRegime_doubleDetrimental_iff (ε nie ΔY : ℝ) :
    SatisfiesPlaneRegime .doubleDetrimental ε nie ΔY ↔ nie < -ε ∧ ΔY < -ε := by rfl

/-- Total classifier mapping `(nie, ΔY)` to its cell in `PlaneMediationRegime` at threshold `ε`. -/
noncomputable def classifyPlaneRegime (ε nie ΔY : ℝ) : PlaneMediationRegime :=
  if ε < nie then
    if ε < ΔY then .quantumAdvantage else if ΔY < -ε then .maskedQuantum else .quantumIdle
  else if nie < -ε then
    if ε < ΔY then .classicalDominated else if ΔY < -ε then .doubleDetrimental else .compensatory
  else
    if ε < ΔY then .classicalScalable else if ΔY < -ε then .architectureDeleterious else .neutral
lemma classifyPlaneRegime_def (ε nie ΔY : ℝ) :
    classifyPlaneRegime ε nie ΔY =
      if ε < nie then
        if ε < ΔY then .quantumAdvantage else if ΔY < -ε then .maskedQuantum else .quantumIdle
      else if nie < -ε then
        if ε < ΔY then .classicalDominated
        else if ΔY < -ε then .doubleDetrimental else .compensatory
      else
        if ε < ΔY then .classicalScalable
        else if ΔY < -ε then .architectureDeleterious else .neutral := by rfl
private lemma classifyPlaneRegime_of_nie_gt {ε nie : ℝ} (hnie : ε < nie) (ΔY : ℝ) :
    classifyPlaneRegime ε nie ΔY =
      if ε < ΔY then .quantumAdvantage else if ΔY < -ε then .maskedQuantum else .quantumIdle := by
  rw [classifyPlaneRegime_def]; simp only [hnie, ↓reduceIte]
private lemma classifyPlaneRegime_of_nie_lt {ε nie : ℝ} (hε : 0 ≤ ε) (hnie : nie < -ε) (ΔY : ℝ) :
    classifyPlaneRegime ε nie ΔY =
      if ε < ΔY then .classicalDominated
      else if ΔY < -ε then .doubleDetrimental else .compensatory := by
  have hnot : ¬ (ε < nie) := by linarith
  rw [classifyPlaneRegime_def]; simp only [hnot, hnie, ↓reduceIte]
private lemma classifyPlaneRegime_of_nie_mem {ε nie : ℝ} (hnie : -ε ≤ nie ∧ nie ≤ ε) (ΔY : ℝ) :
    classifyPlaneRegime ε nie ΔY =
      if ε < ΔY then .classicalScalable
      else if ΔY < -ε then .architectureDeleterious else .neutral := by
  rw [classifyPlaneRegime_def]; simp only [not_lt.mpr hnie.2, not_lt.mpr hnie.1, ↓reduceIte]
private lemma classifyPlaneRegime_eq_of_satisfies {r : PlaneMediationRegime} {ε nie ΔY : ℝ}
    (hε : 0 ≤ ε) (h : SatisfiesPlaneRegime r ε nie ΔY) : classifyPlaneRegime ε nie ΔY = r := by
  cases r
  · rw [classifyPlaneRegime_of_nie_gt h.1]; split_ifs <;> first | rfl | linarith [h.2]
  · rw [classifyPlaneRegime_of_nie_gt h.1]; split_ifs <;> first | rfl | linarith [h.2.1, h.2.2]
  · rw [classifyPlaneRegime_of_nie_gt h.1]; split_ifs <;> first | rfl | linarith [h.2]
  · rw [classifyPlaneRegime_of_nie_mem h.1]; split_ifs <;> first | rfl | linarith [h.2]
  · rw [classifyPlaneRegime_of_nie_mem h.1]; split_ifs <;> first | rfl | linarith [h.2.1, h.2.2]
  · rw [classifyPlaneRegime_of_nie_mem h.1]; split_ifs <;> first | rfl | linarith [h.2]
  · rw [classifyPlaneRegime_of_nie_lt hε h.1]; split_ifs <;> first | rfl | linarith [h.2]
  · rw [classifyPlaneRegime_of_nie_lt hε h.1]; split_ifs <;> first | rfl | linarith [h.2.1, h.2.2]
  · rw [classifyPlaneRegime_of_nie_lt hε h.1]; split_ifs <;> first | rfl | linarith [h.2]

/-- `classifyPlaneRegime ε nie ΔY` always satisfies its corresponding plane regime inequalities. -/
theorem satisfiesPlaneRegime_classifyPlaneRegime (ε nie ΔY : ℝ) :
    SatisfiesPlaneRegime (classifyPlaneRegime ε nie ΔY) ε nie ΔY := by
  rw [classifyPlaneRegime_def]; split_ifs <;> simp_all
/-- For $\epsilon \ge 0$, the nine plane mediation regimes are pairwise disjoint. -/
theorem satisfiesPlaneRegime_unique {r₁ r₂ : PlaneMediationRegime} {ε nie ΔY : ℝ} (hε : 0 ≤ ε)
    (h₁ : SatisfiesPlaneRegime r₁ ε nie ΔY) (h₂ : SatisfiesPlaneRegime r₂ ε nie ΔY) : r₁ = r₂ :=
  (classifyPlaneRegime_eq_of_satisfies hε h₁).symm.trans
    (classifyPlaneRegime_eq_of_satisfies hε h₂)
/-- For $\epsilon \ge 0$, `SatisfiesPlaneRegime r ε nie ΔY` holds iff `classifyPlaneRegime`
assigns `(nie, ΔY)` to `r`. -/
theorem satisfiesPlaneRegime_iff_classify {r : PlaneMediationRegime} {ε nie ΔY : ℝ} (hε : 0 ≤ ε) :
    SatisfiesPlaneRegime r ε nie ΔY ↔ classifyPlaneRegime ε nie ΔY = r :=
  ⟨classifyPlaneRegime_eq_of_satisfies hε,
    fun h ↦ h ▸ satisfiesPlaneRegime_classifyPlaneRegime ε nie ΔY⟩

/-- Embedding of the seven interpretable regimes into the nine-cell plane classification. -/
def MediationRegime.toPlane (r : MediationRegime) : PlaneMediationRegime :=
  match r with
  | .quantumAdvantage => .quantumAdvantage | .maskedQuantum => .maskedQuantum
  | .doubleDetrimental => .doubleDetrimental | .classicalDominated => .classicalDominated
  | .neutral => .neutral | .compensatory => .compensatory
  | .classicalScalable => .classicalScalable
lemma MediationRegime.toPlane_def (r : MediationRegime) :
    r.toPlane =
      match r with
      | .quantumAdvantage => .quantumAdvantage | .maskedQuantum => .maskedQuantum
      | .doubleDetrimental => .doubleDetrimental | .classicalDominated => .classicalDominated
      | .neutral => .neutral | .compensatory => .compensatory
      | .classicalScalable => .classicalScalable := by rfl
/-- `MediationRegime.toPlane` is injective. -/
theorem MediationRegime.toPlane_injective : Function.Injective MediationRegime.toPlane := by
  intro r₁ r₂ h; cases r₁ <;> cases r₂ <;> cases h <;> rfl
/-- Every `MediationRegime` configuration satisfies its projected `PlaneMediationRegime` cell. -/
theorem satisfiesPlaneRegime_toPlane {r : MediationRegime} {ε τ nie ΔY : ℝ}
    (h : SatisfiesTableRegime r ε τ nie ΔY) : SatisfiesPlaneRegime r.toPlane ε nie ΔY := by
  cases r <;> exact ⟨h.2.1, h.2.2⟩
/-- For $\epsilon \ge 0$, the seven three-pathway causal mediation regimes are pairwise disjoint. -/
theorem satisfiesTableRegime_unique {r₁ r₂ : MediationRegime} {ε τ nie ΔY : ℝ} (hε : 0 ≤ ε)
    (h₁ : SatisfiesTableRegime r₁ ε τ nie ΔY) (h₂ : SatisfiesTableRegime r₂ ε τ nie ΔY) : r₁ = r₂ :=
  MediationRegime.toPlane_injective
    (satisfiesPlaneRegime_unique hε (satisfiesPlaneRegime_toPlane h₁)
      (satisfiesPlaneRegime_toPlane h₂))
/-- No interpretable `MediationRegime` maps to an excluded plane regime. -/
theorem not_isExcluded_toPlane (r : MediationRegime) : ¬ r.toPlane.IsExcluded := by
  rw [PlaneMediationRegime.isExcluded_iff]; cases r <;> decide
/-- A plane regime lies in the image of `MediationRegime.toPlane` iff it is not excluded. -/
theorem exists_toPlane_eq_iff_not_isExcluded (r : PlaneMediationRegime) :
    (∃ t : MediationRegime, t.toPlane = r) ↔ ¬ r.IsExcluded := by
  refine ⟨fun ⟨t, ht⟩ ↦ ht ▸ not_isExcluded_toPlane t, fun h ↦ ?_⟩
  cases r <;> first
    | exact ⟨.quantumAdvantage, by rfl⟩ | exact ⟨.maskedQuantum, by rfl⟩
    | exact ⟨.classicalScalable, by rfl⟩ | exact ⟨.neutral, by rfl⟩
    | exact ⟨.classicalDominated, by rfl⟩ | exact ⟨.compensatory, by rfl⟩
    | exact ⟨.doubleDetrimental, by rfl⟩ | exact False.elim (h (Or.inl rfl))
    | exact False.elim (h (Or.inr rfl))

/-- Opposing pathway cancellation in `quantumIdle`: `SatisfiesPlaneRegime .quantumIdle ε nie
(τ + nie)` forces $\tau < 0$. -/
theorem quantumIdle_direct_neg {ε τ nie : ℝ}
    (h : SatisfiesPlaneRegime .quantumIdle ε nie (τ + nie)) : τ < 0 := by
  rcases h with ⟨_, _, _⟩; linarith
/-- Architectural degradation in `architectureDeleterious`: `SatisfiesPlaneRegime
.architectureDeleterious ε nie (τ + nie)` forces $\tau < 0$. -/
theorem architectureDeleterious_direct_neg {ε τ nie : ℝ}
    (h : SatisfiesPlaneRegime .architectureDeleterious ε nie (τ + nie)) : τ < 0 := by
  rcases h with ⟨⟨_, _⟩, _⟩; linarith

/-- **Pairwise Plane-Regime Trichotomy**: for $\epsilon \ge 0$ and $\mathrm{NIE} = 0$,
`classifyPlaneRegime ε 0 ΔY` lies in `{.classicalScalable, .neutral, .architectureDeleterious}`. -/
theorem pairwise_planeRegime_trichotomy {ε : ℝ} (hε : 0 ≤ ε) (ΔY : ℝ) :
    classifyPlaneRegime ε 0 ΔY ∈
      ({.classicalScalable, .neutral, .architectureDeleterious} : Set PlaneMediationRegime) := by
  rw [classifyPlaneRegime_of_nie_mem ⟨by linarith, hε⟩]; split_ifs <;> simp
/-- **Four-Qubit Pairwise Circuit Plane-Regime Trichotomy**: for $\epsilon \ge 0$, any empirical
mediator contrast between four-qubit `pairwise` circuits classifies into
`{.classicalScalable, .neutral, .architectureDeleterious}`. -/
theorem pairwise_circuit_planeRegime_trichotomy {ε : ℝ} (hε : 0 ≤ ε) (N d₀ d₁ : ℕ)
    (x : Fin N → Fin 4 → ℝ) (p₀ : Fin N → Fin d₀ → Fin 4 → Fin 3 → ℝ)
    (p₁ : Fin N → Fin d₁ → Fin 4 → Fin 3 → ℝ) (β : Fin 4 → ℝ) (ΔY : ℝ) :
    classifyPlaneRegime ε
      (∑ k : Fin 4,
        (fun j : Fin 4 ↦ (N : ℝ)⁻¹ * ∑ s : Fin N,
          (mediatorVector (trainedCircuitState .pairwise d₁ (x s) (p₁ s)) j -
            mediatorVector (trainedCircuitState .pairwise d₀ (x s) (p₀ s)) j)) k * β k) ΔY ∈
      ({.classicalScalable, .neutral, .architectureDeleterious} : Set PlaneMediationRegime) := by
  rw [indirectEffect_pairwise_eq_zero]; exact pairwise_planeRegime_trichotomy hε ΔY

/-- Joint realizability of all nine $(\mathrm{NIE}, \Delta Y)$ plane mediation regimes under
$\Delta Y = \tau + \mathrm{nie}$ for every $\epsilon > 0$, including the excluded cells
`quantumIdle` and `architectureDeleterious`. -/
theorem exists_witness_every_planeRegime {ε : ℝ} (hε : 0 < ε) (r : PlaneMediationRegime) :
    ∃ τ nie : ℝ, SatisfiesPlaneRegime r ε nie (τ + nie) := by
  cases r
  · exact ⟨2 * ε, 2 * ε, by linarith, by linarith⟩
  · exact ⟨-2 * ε, 2 * ε, by linarith, ⟨by linarith, by linarith⟩⟩
  · exact ⟨-4 * ε, 2 * ε, by linarith, by linarith⟩
  · exact ⟨2 * ε, 0, ⟨by linarith, by linarith⟩, by linarith⟩
  · exact ⟨0, 0, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · exact ⟨-2 * ε, 0, ⟨by linarith, by linarith⟩, by linarith⟩
  · exact ⟨4 * ε, -2 * ε, by linarith, by linarith⟩
  · exact ⟨2 * ε, -2 * ε, by linarith, ⟨by linarith, by linarith⟩⟩
  · exact ⟨-2 * ε, -2 * ε, by linarith, by linarith⟩

/-- For $\epsilon \ge 0$, no empirical mediator contrast between four-qubit `pairwise` circuits
can enter `quantumAdvantage` in either the plane classification or the three-pathway table. -/
theorem pairwise_circuit_not_quantumAdvantage {ε : ℝ} (hε : 0 ≤ ε) (N d₀ d₁ : ℕ)
    (x : Fin N → Fin 4 → ℝ) (p₀ : Fin N → Fin d₀ → Fin 4 → Fin 3 → ℝ)
    (p₁ : Fin N → Fin d₁ → Fin 4 → Fin 3 → ℝ) (β : Fin 4 → ℝ) (τ ΔY : ℝ) :
    let nie := ∑ k : Fin 4,
      (fun j : Fin 4 ↦ (N : ℝ)⁻¹ * ∑ s : Fin N,
        (mediatorVector (trainedCircuitState .pairwise d₁ (x s) (p₁ s)) j -
          mediatorVector (trainedCircuitState .pairwise d₀ (x s) (p₀ s)) j)) k * β k
    classifyPlaneRegime ε nie ΔY ≠ .quantumAdvantage ∧
      ¬ SatisfiesTableRegime .quantumAdvantage ε τ nie ΔY := by
  intro nie
  have hnie : nie = 0 := indirectEffect_pairwise_eq_zero N d₀ d₁ x p₀ p₁ β
  rw [hnie]
  refine ⟨?_, ?_⟩
  · have htri := pairwise_planeRegime_trichotomy hε ΔY
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at htri
    rcases htri with h | h | h <;> simp [h]
  · simp only [satisfiesTableRegime_quantumAdvantage_iff]
    intro ⟨_, h0, _⟩
    linarith

end CausalMediationRegimes

end Papers.arxiv_2603_16321
