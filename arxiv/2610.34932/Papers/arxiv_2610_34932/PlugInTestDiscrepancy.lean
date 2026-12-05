module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saparya Suresh, Sudheesh K. Kattumannil,
   Sujit Ghosh, "A new categorical correlation measure", arXiv:2610.34932 (v1),
   https://arxiv.org/abs/2610.34932v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34932.PlugInTestDecomposition

import PaperLib.Statistics.Survival.GiniMeanDiff
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Plug-In Independence Test Limit Repair and Refutation of Literal Corollary 1

Repaired null weak-limit theorem and general refutation (plus discrete Rademacher and
atomless continuous `Uniform(0, 1)` witnesses) for the plug-in independence test statistic
$n \widehat{\mathrm{CM}}$ (`cmTestStat`) from Section 5 of Suresh, Kattumannil, and Ghosh
(`arXiv:2610.34932v1`, lines 558–562), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). See `PlugInTestDecomposition` for the underlying doubly centered
kernel regularity and exact finite-sample decomposition `cmTestStat_doublyCentered_eq`.

## Main declarations

- `tendstoInDistribution_cmTestStat_of_indepFun`: **Repaired Corollary 1**: under $H_0 : X \perp Y$,
  $X \in L^2(\mu)$, and $p_k > 0$,
  $n \widehat{\mathrm{CM}} \xrightarrow{d} U(R - 1) +
  \sum_{m=0}^\infty \sum_{k=0}^{R-1} \tilde{\lambda}_m \eta_k (Z_{mk}^2 - 1)$.
- `not_tendstoInDistribution_cmTestStat_gaussianWeightedChiSqSum`: **General refutation of
  literal Corollary 1 (`main.tex`, lines 558–562)**: whenever $2 \le R$, $X \perp Y$,
  $X \in L^2(\mu)$, $p_k > 0$, and $0 < U$, `cmTestStat` cannot converge in distribution to any
  `gaussianWeightedChiSqSum w` with $\ell^2$-summable weights `w`.
- `exists_rademacher_cmTestStat_disproof` and `exists_nullSingleton_cmTestStat_disproof`:
  concrete Rademacher and atomless continuous (`NullSingletonClass`) `Uniform(0, 1)` witnesses for
  the repaired limit theorem and literal Corollary 1 refutation.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_34932


/-! ### 3. Repaired Corollary 1 (`tendstoInDistribution_cmTestStat_of_indepFun`) -/

section RepairedCorollaryOne

private lemma tendsto_measureReal_abs_mul_L2_bounded_ge {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {A B : (n : ℕ) → Ω n → ℝ} {C : ℝ}
    (hB_mem : ∀ n, MemLp (B n) 2 (P n))
    (hB_sq : ∀ n, 2 ≤ n → ∫ ω, (B n ω) ^ 2 ∂(P n) ≤ C)
    (hA : ∀ ε > 0, Tendsto (fun n ↦ (P n).real {ω | ε ≤ |A n ω|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤ |A n ω * B n ω|}) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hC_nn : 0 ≤ C := by
    have h0 : 0 ≤ ∫ ω, (B 2 ω) ^ 2 ∂(P 2) := integral_nonneg fun _ ↦ sq_nonneg _
    exact h0.trans (hB_sq 2 le_rfl)
  let M : ℝ := √(2 * (C + 1) / η) + 1
  have hM : 0 < M := by positivity
  have hM_sq : 2 * (C + 1) / η < M ^ 2 := by
    calc 2 * (C + 1) / η = √(2 * (C + 1) / η) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ < M ^ 2 := pow_lt_pow_left₀ (by dsimp [M]; linarith) (Real.sqrt_nonneg _) two_ne_zero
  let δ : ℝ := ε / M
  have hδ : 0 < δ := div_pos hε hM
  filter_upwards [(hA δ hδ).eventually (gt_mem_nhds (half_pos hη)),
    eventually_ge_atTop 2] with n hAn hn2
  have hB_tail : (P n).real {ω | M ≤ |B n ω|} < η / 2 := by
    have hB_sq_int : Integrable (fun ω ↦ (B n ω) ^ 2) (P n) := (hB_mem n).integrable_sq
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
      hB_sq_int (M ^ 2)
    have hsubB : {ω | M ≤ |B n ω|} ⊆ {ω | M ^ 2 ≤ (B n ω) ^ 2} := fun ω hω ↦ by
      rw [Set.mem_ofPred_eq] at hω ⊢
      rw [← sq_abs (B n ω)]
      exact pow_le_pow_left₀ hM.le hω 2
    have hle : (P n).real {ω | M ≤ |B n ω|} ≤ C / M ^ 2 := by
      have hm := (mul_le_mul_of_nonneg_left (measureReal_mono hsubB) (sq_nonneg M)).trans hmarkov
      exact (le_div_iff₀' (sq_pos_of_pos hM)).mpr (hm.trans (hB_sq n hn2))
    have hdiv_lt : C / M ^ 2 < η / 2 := by
      have hmul_gt : 2 * (C + 1) < M ^ 2 * η := (div_lt_iff₀ hη).mp hM_sq
      rw [div_lt_div_iff₀ (sq_pos_of_pos hM) zero_lt_two]
      linarith
    exact hle.trans_lt hdiv_lt
  have hsub : {ω | ε ≤ |A n ω * B n ω|} ⊆ {ω | δ ≤ |A n ω|} ∪ {ω | M ≤ |B n ω|} := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    by_contra! hlt
    have habs : |A n ω * B n ω| < ε := by
      rw [abs_mul]
      calc |A n ω| * |B n ω| < δ * M := mul_lt_mul'' hlt.1 hlt.2 (abs_nonneg _) (abs_nonneg _)
        _ = ε := by dsimp [δ]; field_simp [hM.ne']
    exact not_le_of_gt habs hω
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_lt (by linarith)

private lemma tendsto_measureReal_abs_avg_centeredGX_cat_ge {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hind : IndepFun Prod.fst Prod.snd μ)
    (hX : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) (k : Fin R) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
        {z : Fin n → ℝ × Fin R |
          ε ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, if (z i).2 = k then centeredGX μ (z i).1 else 0|})
      atTop (𝓝 0) := by
  let φ : ℝ × Fin R → ℝ := fun w ↦ if w.2 = k then centeredGX μ w.1 else 0
  have hΔ_mem : MemLp (fun w : ℝ × Fin R ↦ centeredGX μ w.1) 2 μ := memLp_two_centeredGX μ hX
  have hφ_meas : Measurable φ :=
    Measurable.ite (measurable_snd (measurableSet_singleton k))
      (((measurable_gX μ (hX.integrable one_le_two)).comp measurable_fst).sub measurable_const)
      measurable_const
  have hφ_mem : MemLp φ 2 μ := by
    refine hΔ_mem.mono hφ_meas.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
    dsimp only [φ]
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    split_ifs <;> simp
  have hφ_mean : ∫ w, φ w ∂μ = 0 := by
    have hpt : φ = fun w ↦ centeredGX μ w.1 * (if w.2 = k then (1 : ℝ) else 0) := by
      ext w; dsimp [φ]; split_ifs <;> simp
    have hind_φ : IndepFun ((fun x : ℝ ↦ gX μ x - uStatMean μ uKernel) ∘ Prod.fst)
        ((fun y : Fin R ↦ if y = k then (1 : ℝ) else 0) ∘ Prod.snd) μ :=
      hind.comp ((measurable_gX μ (hX.integrable one_le_two)).sub measurable_const)
        (Measurable.of_discrete (f := fun y : Fin R ↦ if y = k then (1 : ℝ) else 0))
    rw [hpt]
    change ∫ w : ℝ × Fin R,
      ((fun x : ℝ ↦ gX μ x - uStatMean μ uKernel) ∘ Prod.fst) w *
        ((fun y : Fin R ↦ if y = k then (1 : ℝ) else 0) ∘ Prod.snd) w ∂μ = 0
    rw [hind_φ.integral_fun_mul_eq_mul_integral hΔ_mem.aestronglyMeasurable
      (integrable_catInd μ k).aestronglyMeasurable,
      show (fun w : ℝ × Fin R ↦ ((fun x ↦ gX μ x - uStatMean μ uKernel) ∘ Prod.fst) w) =
        fun w ↦ centeredGX μ w.1 from rfl,
      integral_centeredGX μ (hX.integrable one_le_two), zero_mul]
  let C : ℝ := ∫ w, (φ w) ^ 2 ∂μ
  have hC_nn : 0 ≤ C := integral_nonneg fun _ ↦ sq_nonneg _
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [eventually_gt_atTop (Nat.ceil (C / (ε ^ 2 * η)) + 1)] with n hn
  let Pn : Measure (Fin n → ℝ × Fin R) := Measure.pi fun _ : Fin n ↦ μ
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let S : (Fin n → ℝ × Fin R) → ℝ := fun z ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, φ (z i)
  have hS_mem : MemLp S 2 Pn :=
    (memLp_finsetSum Finset.univ fun i _ ↦
      hφ_mem.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ μ) i)).const_mul _
  have hS_sq : ∫ z, (S z) ^ 2 ∂Pn = C / (n : ℝ) := by
    simp_rw [S, mul_pow, integral_const_mul]
    have hmean_i (i : Fin n) : ∫ z : Fin n → ℝ × Fin R, φ (z i) ∂Pn = 0 := by
      have hmp := measurePreserving_eval (fun _ : Fin n ↦ μ) i
      rw [← integral_map hmp.measurable.aemeasurable
        (hmp.map_eq.symm ▸ hφ_mem.aestronglyMeasurable), hmp.map_eq, hφ_mean]
    have hmean_sum : ∫ z : Fin n → ℝ × Fin R, ∑ i : Fin n, φ (z i) ∂Pn = 0 := by
      have hint_i (i : Fin n) : Integrable (fun z : Fin n → ℝ × Fin R ↦ φ (z i)) Pn :=
        (hφ_mem.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ μ) i)).integrable
          one_le_two
      rw [integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
      simp_rw [hmean_i, Finset.sum_const_zero]
    have hsum_mem : MemLp (fun z : Fin n → ℝ × Fin R ↦ ∑ i : Fin n, φ (z i)) 2 Pn :=
      memLp_finsetSum Finset.univ fun i _ ↦
        hφ_mem.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ μ) i)
    have hvar_eq :
        ∫ z, (∑ i : Fin n, φ (z i)) ^ 2 ∂Pn =
          Var[fun z : Fin n → ℝ × Fin R ↦ ∑ i : Fin n, φ (z i); Pn] := by
      rw [variance_eq_integral hsum_mem.aemeasurable, hmean_sum]
      simp only [sub_zero]
    rw [hvar_eq,
      show (fun z : Fin n → ℝ × Fin R ↦ ∑ i : Fin n, φ (z i)) =
        ∑ i : Fin n, fun z : Fin n → ℝ × Fin R ↦ φ (z i) from
        funext fun z ↦ (Finset.sum_apply z Finset.univ
          (fun i (w : Fin n → ℝ × Fin R) ↦ φ (w i))).symm,
      variance_sum_pi (fun _ : Fin n ↦ hφ_mem), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul,
      variance_of_integral_eq_zero hφ_mem.aestronglyMeasurable.aemeasurable hφ_mean]
    change (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * C) = C / (n : ℝ)
    field_simp [hn_pos.ne']
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
    ((memLp_two_iff_integrable_sq hS_mem.aestronglyMeasurable).mp hS_mem) (ε ^ 2)
  have hsub : {z : Fin n → ℝ × Fin R | ε ≤ |S z|} ⊆ {z | ε ^ 2 ≤ (S z) ^ 2} := fun z hz ↦ by
    rw [Set.mem_ofPred_eq] at hz ⊢
    rw [← sq_abs (S z)]
    exact pow_le_pow_left₀ hε.le hz 2
  have hle : Pn.real {z | ε ≤ |S z|} ≤ C / ((n : ℝ) * ε ^ 2) := by
    have hm := (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg ε)).trans hmarkov
    rw [hS_sq] at hm
    exact (le_div_iff₀' (sq_pos_of_pos hε)).mpr hm |>.trans_eq (by ring)
  have hn_gt : C / (ε ^ 2 * η) < (n : ℝ) := by
    have h1 : (Nat.ceil (C / (ε ^ 2 * η)) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : _ < n)
    exact (Nat.le_ceil _).trans_lt h1
  have hlt : C / ((n : ℝ) * ε ^ 2) < η := by
    rw [div_lt_iff₀ (mul_pos hn_pos (sq_pos_of_pos hε))]
    have h2 : C < (n : ℝ) * (ε ^ 2 * η) := (div_lt_iff₀ (mul_pos (sq_pos_of_pos hε) hη)).mp hn_gt
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact hle.trans_lt hlt

/-- **Repaired Corollary 1 (`main.tex`, Section 5, lines 558–562)**: under $H_0 : X \perp Y$,
$X \in L^2(\mu)$, and $p_k > 0$ for all $k \in \mathrm{Fin}\,R$, the plug-in independence test
statistic $n \widehat{\mathrm{CM}}$ converges in distribution to the shifted weighted centered
chi-square series
$$U(R - 1) + \sum_{m=0}^\infty \sum_{k=0}^{R-1} \tilde{\lambda}_m \eta_k (Z_{mk}^2 - 1)$$
where $\tilde{\lambda}_m$ are the Hilbert–Schmidt eigenvalues of the **doubly centered** kernel
$\tilde{h}(x_0, x_1) = |x_0 - x_1| - g_X(x_0) - g_X(x_1) + U$ under $\mu_X^{\otimes 2}$ and
$\eta_k$ are the Helmert eigenvalues (`helmertEigenvalue`) of $D_p$. -/
theorem tendstoInDistribution_cmTestStat_of_indepFun {R : ℕ} (μ : Measure (ℝ × Fin R))
    [IsProbabilityMeasure μ] (hind : IndepFun Prod.fst Prod.snd μ)
    (hX2 : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ) (hp : ∀ k : Fin R, 0 < catProb μ k) :
    ∃ (lamTilde : ℕ → ℝ),
      Summable (fun m ↦ lamTilde m ^ 2) ∧
      (∑' m, lamTilde m ^ 2 =
        ∫ x : Fin 2 → ℝ, (centeredAbsDiffKernel μ (x 0) (x 1)) ^ 2
          ∂(Measure.pi fun _ : Fin 2 ↦ μ.map Prod.fst)) ∧
      TendstoInDistribution
        (fun (n : ℕ) (z : Fin n → ℝ × Fin R) ↦ cmTestStat z)
        atTop
        (fun ω ↦ uStatMean μ uKernel * ((R : ℝ) - 1) +
          gaussianWeightedChiSqSum
            (fun q : ℕ × Fin R ↦ lamTilde q.1 * helmertEigenvalue q.2) ω)
        (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
        (Measure.infinitePi fun _ : ℕ × Fin R ↦ gaussianReal (0 : ℝ) 1) := by
  let hT_ker : (Fin 2 → ℝ) → ℝ := fun x ↦ centeredAbsDiffKernel μ (x 0) (x 1)
  have hhT_sym : IsSymmetricKernel hT_ker := isSymmetricKernel_centeredAbsDiffKernel μ
  have hhT2 : MemLp hT_ker 2 (Measure.pi fun _ : Fin 2 ↦ μ.map Prod.fst) :=
    memLp_two_centeredAbsDiffKernel μ hX2
  obtain ⟨lamTilde, hlam_sum, hlam_tsum, htend_lead⟩ :=
    tendstoInDistribution_mul_orderedUStatistic_catWeight_prod μ hind hp hhT_sym hhT2
  refine ⟨lamTilde, hlam_sum, hlam_tsum, ?_⟩
  let shift : ℝ := uStatMean μ uKernel * ((R : ℝ) - 1)
  let baseStat : (n : ℕ) → (Fin n → ℝ × Fin R) → ℝ := fun n z ↦
    (n : ℝ) * orderedUStatistic (fun w : Fin 2 → ℝ × Fin R ↦
      centeredAbsDiffKernel μ (w 0).1 (w 1).1 * catWeight (catProb μ) (w 0).2 (w 1).2) z + shift
  have hbase_tend : TendstoInDistribution baseStat atTop
      (fun ω ↦ shift + gaussianWeightedChiSqSum
        (fun q : ℕ × Fin R ↦ lamTilde q.1 * helmertEigenvalue q.2) ω)
      (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
      (Measure.infinitePi fun _ : ℕ × Fin R ↦ gaussianReal (0 : ℝ) 1) := by
    have hcomp := htend_lead.continuous_comp (g := fun t : ℝ ↦ shift + t)
      (continuous_const.add continuous_id)
    have hbase_eq :
        (fun (n : ℕ) (z : Fin n → ℝ × Fin R) ↦
          ((fun t : ℝ ↦ shift + t) ∘ fun z : Fin n → ℝ × Fin R ↦
            (n : ℝ) * orderedUStatistic (fun w : Fin 2 → ℝ × Fin R ↦
              hT_ker (fun j ↦ (w j).1) * catWeight (catProb μ) (w 0).2 (w 1).2) z) z) =
          baseStat := by
      ext n z
      simp only [Function.comp_apply, baseStat, hT_ker]
      ring
    exact hbase_eq ▸ hcomp
  have hcm_aem (n : ℕ) : AEMeasurable (fun z : Fin n → ℝ × Fin R ↦ cmTestStat z)
      (Measure.pi fun _ : Fin n ↦ μ) := by
    have heq : (fun z : Fin n → ℝ × Fin R ↦ cmTestStat z) = fun z ↦ (n : ℝ) * cmHat z :=
      funext fun z ↦ cmTestStat_def z
    rw [heq]
    exact (measurable_const.mul measurable_cmHat).aemeasurable
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hbase_tend hcm_aem fun ε hε ↦ ?_
  let term1 (k : Fin R) (n : ℕ) (z : Fin n → ℝ × Fin R) : ℝ :=
    ((catProb μ k)⁻¹ - (pHat k z)⁻¹) *
      ((n : ℝ) * orderedUStatistic (centeredSubKernel μ k) z)
  let term2 (k : Fin R) (n : ℕ) (z : Fin n → ℝ × Fin R) : ℝ :=
    (2 * (n : ℝ) / ((n : ℝ) - 1)) * (((pHat k z)⁻¹ - 1) *
      ((n : ℝ)⁻¹ * ∑ i : Fin n, if (z i).2 = k then centeredGX μ (z i).1 else 0))
  let term3 (n : ℕ) : ℝ :=
    uStatMean μ uKernel * ((n : ℝ) * ((R : ℝ) - 1) / ((n : ℝ) - 1)) - shift
  have hterm1_lim (k : Fin R) {δ : ℝ} (hδ : 0 < δ) :
      Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
          {z : Fin n → ℝ × Fin R | δ ≤ |term1 k n z|}) atTop (𝓝 0) := by
    let Ck : ℝ := 4 * ∫ w : Fin 2 → ℝ × Fin R, (centeredSubKernel μ k w) ^ 2
      ∂(Measure.pi fun _ : Fin 2 ↦ μ)
    have hdeg := degenerate_centeredSubKernel_of_indepFun μ hind hX2 k
    have hsym := isSymmetricKernel_centeredSubKernel μ k
    have hmem := memLp_two_centeredSubKernel μ hX2 k
    refine tendsto_measureReal_abs_mul_L2_bounded_ge
      (fun n ↦ (memLp_two_orderedUStatistic_pi μ hmem).const_mul _)
      (fun n hn2 ↦ integral_mul_orderedUStatistic_sq_le_of_degenerate hn2 μ hsym hmem hdeg.1 hdeg.2)
      (fun τ hτ ↦ by
        simpa only [sub_zero, abs_sub_comm] using tendsto_measureReal_abs_inv_sub_ge (hp k)
          (fun σ hσ ↦ tendsto_measureReal_abs_pHat_sub_ge μ k hσ) hτ) hδ
  have hterm2_lim (k : Fin R) {δ : ℝ} (hδ : 0 < δ) :
      Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
          {z : Fin n → ℝ × Fin R | δ ≤ |term2 k n z|}) atTop (𝓝 0) := by
    have hratio : Tendsto (fun n : ℕ ↦ (2 * (n : ℝ) / ((n : ℝ) - 1))) atTop (𝓝 2) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n : ℝ))⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      have hdiv : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (1 - (n : ℝ)⁻¹)) atTop (𝓝 (2 / 1)) :=
        tendsto_const_nhds.div h1 one_ne_zero
      rw [div_one] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      field_simp [hn_pos.ne']
    have hr_prob (τ : ℝ) (hτ : 0 < τ) :
        Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
            {z : Fin n → ℝ × Fin R | τ ≤ |2 * (n : ℝ) / ((n : ℝ) - 1) - 2|}) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro η hη
      filter_upwards [hratio.eventually (Metric.ball_mem_nhds 2 hτ)] with n hn
      have hmem : {z : Fin n → ℝ × Fin R | τ ≤ |2 * (n : ℝ) / ((n : ℝ) - 1) - 2|} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ h ↦ not_le_of_gt (Real.dist_eq _ 2 ▸ hn) h
      rwa [hmem, measureReal_empty, Real.dist_eq, sub_zero, abs_zero]
    have hp_inv_lim (τ : ℝ) (hτ : 0 < τ) :
        Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
            {z : Fin n → ℝ × Fin R | τ ≤ |((pHat k z)⁻¹ - 1) - ((catProb μ k)⁻¹ - 1)|})
          atTop (𝓝 0) := by
      simpa only [show ∀ a b : ℝ, (a - 1) - (b - 1) = a - b from fun _ _ ↦ by ring] using
        tendsto_measureReal_abs_inv_sub_ge (hp k)
          (fun σ hσ ↦ tendsto_measureReal_abs_pHat_sub_ge μ k hσ) hτ
    have hinner (τ : ℝ) (hτ : 0 < τ) :
        Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
            {z : Fin n → ℝ × Fin R |
              τ ≤ |((pHat k z)⁻¹ - 1) *
                ((n : ℝ)⁻¹ * ∑ i : Fin n, if (z i).2 = k then centeredGX μ (z i).1 else 0) -
                ((catProb μ k)⁻¹ - 1) * 0|})
          atTop (𝓝 0) :=
      tendsto_measureReal_abs_mul_tendsto_zero (a := (catProb μ k)⁻¹ - 1) (b := 0) hp_inv_lim
        (fun σ hσ ↦ by
          simpa only [sub_zero] using
            tendsto_measureReal_abs_avg_centeredGX_cat_ge μ hind hX2 k hσ)
        hτ
    simpa only [sub_zero, mul_zero] using
      tendsto_measureReal_abs_mul_tendsto_zero (a := 2) (b := 0) hr_prob
        (fun τ hτ ↦ by simpa only [mul_zero] using hinner τ hτ) hδ
  have hterm3_lim {δ : ℝ} (hδ : 0 < δ) :
      Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
          {z : Fin n → ℝ × Fin R | δ ≤ |term3 n|}) atTop (𝓝 0) := by
    have h3 : Tendsto term3 atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n : ℝ))⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      have hrat : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 1) := by
        have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (1 - (n : ℝ)⁻¹)) atTop (𝓝 (1 / 1)) :=
          tendsto_const_nhds.div h1 one_ne_zero
        rw [div_one] at hdiv
        refine hdiv.congr' ?_
        filter_upwards [eventually_ge_atTop 2] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        field_simp [hn_pos.ne']
      have hmul : Tendsto (fun n : ℕ ↦
          uStatMean μ uKernel * ((R : ℝ) - 1) * ((n : ℝ) / ((n : ℝ) - 1)) - shift)
          atTop (𝓝 (shift * 1 - shift)) :=
        ((tendsto_const_nhds.mul hrat).sub tendsto_const_nhds)
      rw [mul_one, sub_self] at hmul
      refine hmul.congr fun n ↦ ?_
      dsimp only [term3, shift]; ring
    rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [h3.eventually (Metric.ball_mem_nhds 0 hδ)] with n hn
    have hmem : {z : Fin n → ℝ × Fin R | δ ≤ |term3 n|} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h ↦
        not_le_of_gt (by simpa [Real.dist_eq] using hn) h
    rwa [hmem, measureReal_empty, Real.dist_eq, sub_zero, abs_zero]
  have hrem_lim : Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
      {z : Fin n → ℝ × Fin R |
        ε ≤ |(∑ k : Fin R, term1 k n z + ∑ k : Fin R, term2 k n z) + term3 n|})
      atTop (𝓝 0) :=
    tendsto_measureReal_abs_add_ge
      (fun δ hδ ↦ tendsto_measureReal_abs_add_ge
        (fun γ hγ ↦ tendsto_measureReal_abs_finsetSum_ge Finset.univ
          (fun k _ σ hσ ↦ hterm1_lim k hσ) hγ)
        (fun γ hγ ↦ tendsto_measureReal_abs_finsetSum_ge Finset.univ
          (fun k _ σ hσ ↦ hterm2_lim k hσ) hγ)
        hδ)
      (fun δ hδ ↦ hterm3_lim hδ) hε
  have hp_pos_lim : Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ μ).real
      (⋃ k : Fin R, {z : Fin n → ℝ × Fin R | pHat k z ≤ 0})) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_iUnion_fintype_le _) ?_
    have hsum0 : Tendsto
        (fun n : ℕ ↦ ∑ k : Fin R, (Measure.pi fun _ : Fin n ↦ μ).real
          {z : Fin n → ℝ × Fin R | pHat k z ≤ 0}) atTop (𝓝 (∑ _ : Fin R, (0 : ℝ))) := by
      refine tendsto_finsetSum Finset.univ fun k _ ↦ ?_
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun z hz ↦ ?_)
        (tendsto_measureReal_abs_pHat_sub_ge μ k (half_pos (hp k)))
      simp only [Set.mem_ofPred_eq] at hz ⊢
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hp k])]; linarith [hp k]
    simpa only [Finset.sum_const_zero] using hsum0
  rw [← tendsto_add_atTop_iff_nat 2]
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa only [add_zero] using ((tendsto_add_atTop_iff_nat 2).mpr (hrem_lim.add hp_pos_lim)))
  have hsub :
      {z : Fin (n + 2) → ℝ × Fin R | ε ≤ dist (cmTestStat z) (baseStat (n + 2) z)} ⊆
        {z | ε ≤ |(∑ k : Fin R, term1 k (n + 2) z + ∑ k : Fin R, term2 k (n + 2) z) +
          term3 (n + 2)|} ∪
          ⋃ k : Fin R, {z : Fin (n + 2) → ℝ × Fin R | pHat k z ≤ 0} := by
    intro z hz
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion] at hz ⊢
    by_cases hpos : ∀ k : Fin R, 0 < pHat k z
    · left
      have hdecomp := cmTestStat_doublyCentered_eq (n := n + 2) (by omega) μ z hpos
      have hn_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_sub_ne : (((n + 2 : ℕ) : ℝ) - 1) ≠ 0 := by
        have : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
        linarith
      have hterm2_eq :
          (2 / (((n + 2 : ℕ) : ℝ) - 1)) * ∑ k : Fin R, ((pHat k z)⁻¹ - 1) *
              ∑ i : Fin (n + 2), (if (z i).2 = k then centeredGX μ (z i).1 else 0) =
            ∑ k : Fin R, term2 k (n + 2) z := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [term2]
        field_simp [hn_pos.ne', hn_sub_ne]
      have hdist_eq : dist (cmTestStat z) (baseStat (n + 2) z) =
          |(∑ k : Fin R, term1 k (n + 2) z + ∑ k : Fin R, term2 k (n + 2) z) +
            term3 (n + 2)| := by
        rw [Real.dist_eq, hdecomp, hterm2_eq]
        congr 1
        dsimp only [baseStat, term1, term3, shift]
        ring
      rwa [← hdist_eq]
    · right
      push Not at hpos
      exact hpos
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

end RepairedCorollaryOne

/-! ### 4. Refutation of Literal Corollary 1 and Concrete Witnesses -/

section CorollaryOneRefutation

/-- **General refutation of literal Corollary 1 (`main.tex`, Section 5, lines 558–562)**:
for any probability measure $\mu$ on $\mathbb{R} \times \mathrm{Fin}\,R$ with $R \ge 2$,
independent marginals $X \perp Y$, $X \in L^2(\mu)$, strictly positive category probabilities
$p_k > 0$, and non-degenerate marginal Gini mean difference $U = \mathbb{E}|X_1 - X_2| > 0$, and
for **every** index type `ι : Type*` and $\ell^2$-summable weight family `w : ι → ℝ`, the
plug-in test statistic $n \widehat{\mathrm{CM}}$ (`cmTestStat`) does **not** converge in
distribution to the centered chi-square series `gaussianWeightedChiSqSum w`.

In particular, the limit cannot be $\sum_{m=1}^\infty \sum_{k=1}^R \lambda_m \eta_k (Z_{mk}^2 - 1)$
because `cmTestStat` converges to $U(R - 1) + \sum_{m,k} \tilde{\lambda}_m \eta_k (Z_{mk}^2 - 1)$
with strictly positive limit expectation $U(R - 1) > 0$, whereas every `gaussianWeightedChiSqSum w`
has expectation $0$. -/
theorem not_tendstoInDistribution_cmTestStat_gaussianWeightedChiSqSum {R : ℕ}
    (hR : 2 ≤ R) (μ : Measure (ℝ × Fin R)) [IsProbabilityMeasure μ]
    (hind : IndepFun Prod.fst Prod.snd μ)
    (hX2 : MemLp (fun w : ℝ × Fin R ↦ w.1) 2 μ)
    (hp : ∀ k : Fin R, 0 < catProb μ k) (hU : 0 < uStatMean μ uKernel)
    {ι : Type*} (w : ι → ℝ) (hw : Summable (fun i ↦ w i ^ 2)) :
    ¬ TendstoInDistribution
        (fun (n : ℕ) (z : Fin n → ℝ × Fin R) ↦ cmTestStat z)
        atTop (gaussianWeightedChiSqSum w)
        (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
        (Measure.infinitePi fun _ : ι ↦ gaussianReal (0 : ℝ) 1) := by
  intro hbad
  obtain ⟨lamTilde, hlam_sum, _, hrep⟩ :=
    tendstoInDistribution_cmTestStat_of_indepFun μ hind hX2 hp
  let P1 : Measure ((ℕ × Fin R) → ℝ) :=
    Measure.infinitePi fun _ : ℕ × Fin R ↦ gaussianReal (0 : ℝ) 1
  let P2 : Measure (ι → ℝ) := Measure.infinitePi fun _ : ι ↦ gaussianReal (0 : ℝ) 1
  let Z1 : ((ℕ × Fin R) → ℝ) → ℝ := fun ω ↦
    uStatMean μ uKernel * ((R : ℝ) - 1) +
      gaussianWeightedChiSqSum (fun q : ℕ × Fin R ↦ lamTilde q.1 * helmertEigenvalue q.2) ω
  let Z2 : (ι → ℝ) → ℝ := gaussianWeightedChiSqSum w
  have hw_tilde : Summable fun q : ℕ × Fin R ↦ (lamTilde q.1 * helmertEigenvalue q.2) ^ 2 := by
    simp_rw [mul_pow]
    exact hlam_sum.mul_of_nonneg (hasSum_fintype _).summable
      (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)
  have hZ1_mem : MemLp Z1 2 P1 :=
    (memLp_const _).add (memLp_two_gaussianWeightedChiSqSum _)
  have hZ2_mem : MemLp Z2 2 P2 := memLp_two_gaussianWeightedChiSqSum w
  have hpm1_prob : IsProbabilityMeasure (P1.map Z1) :=
    (Measure.isProbabilityMeasure_map_iff hZ1_mem.aestronglyMeasurable.aemeasurable).mpr
      inferInstance
  have hpm2_prob : IsProbabilityMeasure (P2.map Z2) :=
    (Measure.isProbabilityMeasure_map_iff hZ2_mem.aestronglyMeasurable.aemeasurable).mpr
      inferInstance
  let pm1 : ProbabilityMeasure ℝ := ⟨P1.map Z1, hpm1_prob⟩
  let pm2 : ProbabilityMeasure ℝ := ⟨P2.map Z2, hpm2_prob⟩
  have hpm_eq : pm1 = pm2 := tendsto_nhds_unique hrep.tendsto hbad.tendsto
  have hmap_eq : P1.map Z1 = P2.map Z2 := congrArg ProbabilityMeasure.toMeasure hpm_eq
  have hmean1 : ∫ x : ℝ, x ∂(P1.map Z1) = uStatMean μ uKernel * ((R : ℝ) - 1) := by
    change ∫ x : ℝ, (id : ℝ → ℝ) x ∂(P1.map Z1) = _
    rw [integral_map hZ1_mem.aestronglyMeasurable.aemeasurable aestronglyMeasurable_id]
    simp only [id, Z1]
    rw [integral_add (integrable_const _)
      ((memLp_two_gaussianWeightedChiSqSum _).integrable one_le_two),
      integral_const, probReal_univ, one_smul, integral_gaussianWeightedChiSqSum hw_tilde,
      add_zero]
  have hmean2 : ∫ x : ℝ, x ∂(P2.map Z2) = 0 := by
    change ∫ x : ℝ, (id : ℝ → ℝ) x ∂(P2.map Z2) = 0
    rw [integral_map hZ2_mem.aestronglyMeasurable.aemeasurable aestronglyMeasurable_id]
    exact integral_gaussianWeightedChiSqSum hw
  have hR1_pos : (0 : ℝ) < (R : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    linarith
  exact (mul_pos hU hR1_pos).ne' (by rw [← hmean1, hmap_eq, hmean2])

private lemma uniformFin2_prob :
    IsProbabilityMeasure
      ((2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : Fin 2) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 : Fin 2)) :=
  ⟨by simp [ENNReal.inv_two_add_inv_two]⟩

/-- **Concrete discrete counterexample for literal Corollary 1 (`main.tex`, lines 558–562)**:
for $X \sim \mathrm{Rademacher}$ and $Y \sim \mathrm{Uniform}(\mathrm{Fin}\,2)$ independently,
$X \in L^2(\mu)$, $p_0 = p_1 = 1/2 > 0$, $U = 1$, $\sum_m \tilde{\lambda}_m^2 = 1 > 0$,
$n \widehat{\mathrm{CM}} \xrightarrow{d} 1 + \sum_{m,k} \tilde{\lambda}_m \eta_k (Z_{mk}^2 - 1)$,
and `cmTestStat` does not converge to `gaussianWeightedChiSqSum w` for any $\ell^2$ weights `w`. -/
theorem exists_rademacher_cmTestStat_disproof.{u} :
    ∃ (μ : Measure (ℝ × Fin 2)),
      IsProbabilityMeasure μ ∧
      IndepFun Prod.fst Prod.snd μ ∧
      MemLp (fun w : ℝ × Fin 2 ↦ w.1) 2 μ ∧
      (∀ k : Fin 2, 0 < catProb μ k) ∧
      uStatMean μ uKernel = 1 ∧
      ∀ [IsProbabilityMeasure μ],
        (∃ (lamTilde : ℕ → ℝ),
          Summable (fun m ↦ lamTilde m ^ 2) ∧
          ∑' m, lamTilde m ^ 2 = 1 ∧
          TendstoInDistribution
            (fun (n : ℕ) (z : Fin n → ℝ × Fin 2) ↦ cmTestStat z)
            atTop
            (fun ω ↦ 1 + gaussianWeightedChiSqSum
              (fun q : ℕ × Fin 2 ↦ lamTilde q.1 * helmertEigenvalue q.2) ω)
            (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
            (Measure.infinitePi fun _ : ℕ × Fin 2 ↦ gaussianReal (0 : ℝ) 1)) ∧
        (∀ {ι : Type u} (w : ι → ℝ), Summable (fun i ↦ w i ^ 2) →
          ¬ TendstoInDistribution
              (fun (n : ℕ) (z : Fin n → ℝ × Fin 2) ↦ cmTestStat z)
              atTop (gaussianWeightedChiSqSum w)
              (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
              (Measure.infinitePi fun _ : ι ↦ gaussianReal (0 : ℝ) 1)) := by
  let μX : Measure ℝ := rademacherMeasure
  let μY : Measure (Fin 2) :=
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : Fin 2) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 : Fin 2)
  have hμY : IsProbabilityMeasure μY := uniformFin2_prob
  let μ : Measure (ℝ × Fin 2) := μX.prod μY
  have hμ : IsProbabilityMeasure μ := inferInstance
  have hmap_fst : μ.map Prod.fst = μX := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hmap_snd : μ.map Prod.snd = μY := by rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hind : IndepFun Prod.fst Prod.snd μ := by
    refine (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr ?_
    rw [hmap_fst, hmap_snd]
    exact Measure.map_id
  have hμX_mem : MemLp (id : ℝ → ℝ) 2 μX :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr (integrable_pow_rademacherMeasure 2)
  have hX2 : MemLp (fun w : ℝ × Fin 2 ↦ w.1) 2 μ :=
    hμX_mem.comp_measurePreserving (measurePreserving_fst (μ := μX) (ν := μY))
  have hp (k : Fin 2) : 0 < catProb μ k := by
    rw [catProb_def, Measure.real,
      show {w : ℝ × Fin 2 | w.2 = k} = univ ×ˢ {k} by ext w; simp, Measure.prod_prod,
      measure_univ, one_mul]
    fin_cases k <;> simp [μY]
  have hu_mean : uStatMean μ uKernel = 1 := by
    rw [uStatMean_uKernel]
    have hmp : MeasurePreserving (Prod.map (Prod.fst : ℝ × Fin 2 → ℝ) Prod.fst)
        (μ.prod μ) (μX.prod μX) :=
      ⟨measurable_fst.prodMap measurable_fst, by
        rw [← Measure.map_prod_map μ μ measurable_fst measurable_fst, hmap_fst]⟩
    have h_eq : (∫ z : (ℝ × Fin 2) × (ℝ × Fin 2), |z.1.1 - z.2.1| ∂(μ.prod μ)) =
        ∫ p : ℝ × ℝ, |p.1 - p.2| ∂(μX.prod μX) := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by fun_prop)]
      rfl
    rw [h_eq]
    have hm_int : Integrable (fun p : ℝ × ℝ ↦ |p.1 - p.2|) (μX.prod μX) :=
      ((measurePreserving_fst.integrable_comp_of_integrable (integrable_rademacherMeasure id)).sub
        (measurePreserving_snd.integrable_comp_of_integrable
          (integrable_rademacherMeasure id))).abs
    rw [integral_prod _ hm_int]
    have hin (x : ℝ) : ∫ y : ℝ, |x - y| ∂μX = (1 / 2 : ℝ) * |x - 1| + (1 / 2 : ℝ) * |x + 1| := by
      have hid := integral_rademacherMeasure (fun y : ℝ ↦ |x - y|)
      rw [smul_eq_mul, smul_eq_mul] at hid
      simpa [sub_neg_eq_add, add_comm] using hid
    simp_rw [hin]
    have hid2 := integral_rademacherMeasure
      (fun x : ℝ ↦ (1 / 2 : ℝ) * |x - 1| + (1 / 2 : ℝ) * |x + 1|)
    rw [smul_eq_mul, smul_eq_mul] at hid2
    rw [hid2]
    norm_num
  have hgx (x : ℝ) : x = 1 ∨ x = -1 → gX μ x = 1 := by
    intro hx
    rw [gX_def]
    have hmp : MeasurePreserving (Prod.fst : ℝ × Fin 2 → ℝ) μ μX :=
      ⟨measurable_fst, hmap_fst⟩
    have h_eq : (∫ w : ℝ × Fin 2, |x - w.1| ∂μ) = ∫ y : ℝ, |x - y| ∂μX := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by fun_prop)]
    rw [h_eq]
    have hid := integral_rademacherMeasure (fun y : ℝ ↦ |x - y|)
    rw [smul_eq_mul, smul_eq_mul] at hid
    rw [hid]
    rcases hx with rfl | rfl <;> norm_num
  have hT_sq :
      ∫ x : Fin 2 → ℝ, (centeredAbsDiffKernel μ (x 0) (x 1)) ^ 2
        ∂(Measure.pi fun _ : Fin 2 ↦ μ.map Prod.fst) = 1 := by
    have hmp2 := (measurePreserving_finTwoArrow μX).symm
    have hT_meas := measurable_centeredAbsDiffKernel_finTwo μ hX2
    have h_cmp :
        ∫ x : Fin 2 → ℝ, (centeredAbsDiffKernel μ (x 0) (x 1)) ^ 2
            ∂(Measure.pi fun _ : Fin 2 ↦ μX) =
          ∫ p : ℝ × ℝ, (centeredAbsDiffKernel μ p.1 p.2) ^ 2 ∂(μX.prod μX) := by
      rw [← hmp2.map_eq,
        integral_map hmp2.measurable.aemeasurable (hT_meas.pow_const 2).aestronglyMeasurable]
      rfl
    rw [hmap_fst, h_cmp]
    have hae : ∀ᵐ p : ℝ × ℝ ∂(μX.prod μX), (centeredAbsDiffKernel μ p.1 p.2) ^ 2 = 1 := by
      have hrad : ∀ᵐ x : ℝ ∂μX, x = 1 ∨ x = -1 :=
        ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id
      have h0 := measurePreserving_fst (μ := μX) (ν := μX) |>.quasiMeasurePreserving.ae hrad
      have h1 := measurePreserving_snd (μ := μX) (ν := μX) |>.quasiMeasurePreserving.ae hrad
      filter_upwards [h0, h1] with p hp0 hp1
      rw [centeredAbsDiffKernel_def, hgx p.1 hp0, hgx p.2 hp1, hu_mean]
      rcases hp0 with h0' | h0' <;> rcases hp1 with h1' | h1' <;> rw [h0', h1'] <;> norm_num
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  refine ⟨μ, hμ, hind, hX2, hp, hu_mean, fun {hinst} ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨lamTilde, hlam_sum, hlam_tsum, htend⟩ :=
      tendstoInDistribution_cmTestStat_of_indepFun μ hind hX2 hp
    have hshift : uStatMean μ uKernel * ((2 : ℝ) - 1) = 1 := by rw [hu_mean]; norm_num
    have heq :
        (fun ω ↦ uStatMean μ uKernel * ((2 : ℝ) - 1) +
          gaussianWeightedChiSqSum (fun q : ℕ × Fin 2 ↦ lamTilde q.1 * helmertEigenvalue q.2) ω) =
        fun ω ↦ 1 +
          gaussianWeightedChiSqSum (fun q : ℕ × Fin 2 ↦ lamTilde q.1 * helmertEigenvalue q.2) ω :=
      funext fun ω ↦ by rw [hshift]
    exact ⟨lamTilde, hlam_sum, hlam_tsum.trans hT_sq, heq ▸ htend⟩
  · exact fun {ι} w hw ↦
      not_tendstoInDistribution_cmTestStat_gaussianWeightedChiSqSum (R := 2) (by omega) μ hind
        hX2 hp (by rw [hu_mean]; norm_num) w hw

/-- **Concrete atomless continuous counterexample for literal Corollary 1 (`main.tex`, lines
558–562)**: for $X \sim \mathrm{Uniform}(0, 1)$ (satisfying `NullSingletonClass`) and
$Y \sim \mathrm{Uniform}(\mathrm{Fin}\,2)$ independently, $X \in L^2(\mu)$, $p_0 = p_1 = 1/2 > 0$,
$U = 1/3$, $\sum_m \tilde{\lambda}_m^2 > 0$,
$n \widehat{\mathrm{CM}} \xrightarrow{d} \frac{1}{3} +
\sum_{m,k} \tilde{\lambda}_m \eta_k (Z_{mk}^2 - 1)$, and `cmTestStat` does not converge to
`gaussianWeightedChiSqSum w` for any $\ell^2$-summable weight family `w`. -/
theorem exists_nullSingleton_cmTestStat_disproof.{u} :
    ∃ (μ : Measure (ℝ × Fin 2)),
      IsProbabilityMeasure μ ∧
      NullSingletonClass (μ.map Prod.fst) ∧
      IndepFun Prod.fst Prod.snd μ ∧
      MemLp (fun w : ℝ × Fin 2 ↦ w.1) 2 μ ∧
      (∀ k : Fin 2, 0 < catProb μ k) ∧
      uStatMean μ uKernel = 1 / 3 ∧
      ∀ [IsProbabilityMeasure μ],
        (∃ (lamTilde : ℕ → ℝ),
          Summable (fun m ↦ lamTilde m ^ 2) ∧
          0 < ∑' m, lamTilde m ^ 2 ∧
          TendstoInDistribution
            (fun (n : ℕ) (z : Fin n → ℝ × Fin 2) ↦ cmTestStat z)
            atTop
            (fun ω ↦ 1 / 3 + gaussianWeightedChiSqSum
              (fun q : ℕ × Fin 2 ↦ lamTilde q.1 * helmertEigenvalue q.2) ω)
            (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
            (Measure.infinitePi fun _ : ℕ × Fin 2 ↦ gaussianReal (0 : ℝ) 1)) ∧
        (∀ {ι : Type u} (w : ι → ℝ), Summable (fun i ↦ w i ^ 2) →
          ¬ TendstoInDistribution
              (fun (n : ℕ) (z : Fin n → ℝ × Fin 2) ↦ cmTestStat z)
              atTop (gaussianWeightedChiSqSum w)
              (fun n ↦ Measure.pi fun _ : Fin n ↦ μ)
              (Measure.infinitePi fun _ : ι ↦ gaussianReal (0 : ℝ) 1)) := by
  let u0 : Measure ℝ := uniformMeasure (0 : ℝ) 1
  have hu0 : IsProbabilityMeasure u0 := isProbabilityMeasure_uniformMeasure zero_lt_one
  let μY : Measure (Fin 2) :=
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac (0 : Fin 2) + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 : Fin 2)
  have hμY : IsProbabilityMeasure μY := uniformFin2_prob
  let μ : Measure (ℝ × Fin 2) := u0.prod μY
  have hμ : IsProbabilityMeasure μ := inferInstance
  have hmap_fst : μ.map Prod.fst = u0 := by rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hmap_snd : μ.map Prod.snd = μY := by rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hnull : NullSingletonClass (μ.map Prod.fst) := by
    rw [hmap_fst]
    exact ⟨fun x ↦ by
      rw [uniformMeasure_apply, measure_mono_null Set.inter_subset_left Real.volume_singleton,
        mul_zero]⟩
  have hind : IndepFun Prod.fst Prod.snd μ := by
    refine (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr ?_
    rw [hmap_fst, hmap_snd]
    exact Measure.map_id
  have hu0_mem : MemLp (id : ℝ → ℝ) 2 u0 := MemLp.of_bound aestronglyMeasurable_id 1 (by
    filter_upwards [ae_mem_Ioc_uniformMeasure (a := (0 : ℝ)) (b := 1)] with x hx
    rw [id, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hx.1], hx.2⟩)
  have hX2 : MemLp (fun w : ℝ × Fin 2 ↦ w.1) 2 μ :=
    hu0_mem.comp_measurePreserving (measurePreserving_fst (μ := u0) (ν := μY))
  have hp (k : Fin 2) : 0 < catProb μ k := by
    rw [catProb_def, Measure.real,
      show {w : ℝ × Fin 2 | w.2 = k} = univ ×ˢ {k} by ext w; simp, Measure.prod_prod,
      measure_univ, one_mul]
    fin_cases k <;> simp [μY]
  have hu_mean : uStatMean μ uKernel = 1 / 3 := by
    rw [uStatMean_uKernel]
    have hmp : MeasurePreserving (Prod.map (Prod.fst : ℝ × Fin 2 → ℝ) Prod.fst)
        (μ.prod μ) (u0.prod u0) :=
      ⟨measurable_fst.prodMap measurable_fst, by
        rw [← Measure.map_prod_map μ μ measurable_fst measurable_fst, hmap_fst]⟩
    have h_eq : (∫ z : (ℝ × Fin 2) × (ℝ × Fin 2), |z.1.1 - z.2.1| ∂(μ.prod μ)) =
        ∫ p : ℝ × ℝ, |p.1 - p.2| ∂(u0.prod u0) := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by fun_prop)]
      rfl
    rw [h_eq, integral_abs_sub_prod_self u0, giniMeanDiff_uniformMeasure (a := (0 : ℝ)) (b := 1)
      zero_lt_one]
    norm_num
  have hT_pos :
      0 < ∫ x : Fin 2 → ℝ, (centeredAbsDiffKernel μ (x 0) (x 1)) ^ 2
        ∂(Measure.pi fun _ : Fin 2 ↦ μ.map Prod.fst) := by
    have hmp2 := (measurePreserving_finTwoArrow u0).symm
    have hT_meas := measurable_centeredAbsDiffKernel_finTwo μ hX2
    have h_cmp :
        ∫ x : Fin 2 → ℝ, (centeredAbsDiffKernel μ (x 0) (x 1)) ^ 2
            ∂(Measure.pi fun _ : Fin 2 ↦ u0) =
          ∫ p : ℝ × ℝ, (centeredAbsDiffKernel μ p.1 p.2) ^ 2 ∂(u0.prod u0) := by
      rw [← hmp2.map_eq,
        integral_map hmp2.measurable.aemeasurable (hT_meas.pow_const 2).aestronglyMeasurable]
      rfl
    rw [hmap_fst, h_cmp]
    let hT : ℝ × ℝ → ℝ := fun p ↦ centeredAbsDiffKernel μ p.1 p.2
    have hh2_pi : MemLp (fun x : Fin 2 → ℝ ↦ centeredAbsDiffKernel μ (x 0) (x 1)) 2
        (Measure.pi fun _ : Fin 2 ↦ u0) := by
      simpa only [hmap_fst] using memLp_two_centeredAbsDiffKernel μ hX2
    have hh2 : MemLp (fun p : ℝ × ℝ ↦ hT p) 2 (u0.prod u0) :=
      (hh2_pi.comp_measurePreserving hmp2).ae_eq (ae_of_all _ fun _ ↦ rfl)
    have hT_sq_int : Integrable (fun p : ℝ × ℝ ↦ hT p ^ 2) (u0.prod u0) := hh2.integrable_sq
    have hpos_sq : 0 ≤ ∫ p : ℝ × ℝ, hT p ^ 2 ∂(u0.prod u0) := integral_nonneg fun _ ↦ sq_nonneg _
    by_contra! hle
    have hzero : ∫ p : ℝ × ℝ, hT p ^ 2 ∂(u0.prod u0) = 0 := le_antisymm hle hpos_sq
    have hae_sq : (fun p : ℝ × ℝ ↦ hT p ^ 2) =ᵐ[u0.prod u0] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hT_sq_int).mp hzero
    have hae : hT =ᵐ[u0.prod u0] 0 := hae_sq.mono fun p hp ↦ by
      rw [Pi.zero_apply] at hp ⊢
      exact sq_eq_zero_iff.mp hp
    let A : Set ℝ := Set.Ioc 0 (1 / 4)
    let B : Set ℝ := Set.Ioc (3 / 4) 1
    have huA : u0.real A = 1 / 4 := by
      rw [Measure.real, uniformMeasure_apply,
        Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right (by norm_num))]
      simp [Real.volume_Ioc]
    have huB : u0.real B = 1 / 4 := by
      rw [Measure.real, uniformMeasure_apply,
        Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_left (by norm_num))]
      simp [Real.volume_Ioc]
      norm_num
    have hu_prod (S T : Set ℝ) (hS : u0.real S = 1 / 4) (hTm : u0.real T = 1 / 4) :
        (u0.prod u0).real (S ×ˢ T) = 1 / 16 := by
      rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
      change u0.real S * u0.real T = 1 / 16
      rw [hS, hTm]; norm_num
    have hg_int : Integrable (gX μ) u0 := by
      rw [← hmap_fst]
      have h1 := ((memLp_two_gX μ hX2).integrable one_le_two)
      exact (integrable_map_measure (measurable_gX μ
        (hX2.integrable one_le_two)).aestronglyMeasurable measurable_fst.aemeasurable).mpr h1
    have habs_int : Integrable (fun p : ℝ × ℝ ↦ |p.1 - p.2|) (u0.prod u0) :=
      ((hu0_mem.comp_measurePreserving measurePreserving_fst).sub
        (hu0_mem.comp_measurePreserving measurePreserving_snd)).norm.integrable one_le_two
    have hrect_eq (S T : Set ℝ) (hSm : u0.real S = 1 / 4) (hTm : u0.real T = 1 / 4) :
        ∫ p in S ×ˢ T, |p.1 - p.2| ∂(u0.prod u0) =
          (1 / 4 : ℝ) * (∫ x in S, gX μ x ∂u0) + (1 / 4 : ℝ) * (∫ y in T, gX μ y ∂u0) -
            (1 / 48 : ℝ) := by
      have hset0 : ∫ p in S ×ˢ T, hT p ∂(u0.prod u0) = 0 :=
        (integral_congr_ae (ae_restrict_of_ae hae)).trans (integral_zero _ _)
      have hfst_int : Integrable (fun p : ℝ × ℝ ↦ gX μ p.1) ((u0.prod u0).restrict (S ×ˢ T)) :=
        (measurePreserving_fst.integrable_comp_of_integrable hg_int).restrict
      have hsnd_int : Integrable (fun p : ℝ × ℝ ↦ gX μ p.2) ((u0.prod u0).restrict (S ×ˢ T)) :=
        (measurePreserving_snd.integrable_comp_of_integrable hg_int).restrict
      have hconst_int : Integrable (fun _ : ℝ × ℝ ↦ uStatMean μ uKernel)
          ((u0.prod u0).restrict (S ×ˢ T)) := integrable_const _
      have hsub1 : Integrable (fun p : ℝ × ℝ ↦ |p.1 - p.2| - gX μ p.1)
          ((u0.prod u0).restrict (S ×ˢ T)) := habs_int.integrableOn.sub hfst_int
      have hsub12 : Integrable (fun p : ℝ × ℝ ↦ |p.1 - p.2| - gX μ p.1 - gX μ p.2)
          ((u0.prod u0).restrict (S ×ˢ T)) := hsub1.sub hsnd_int
      have hsplit_int :
          ∫ p in S ×ˢ T, hT p ∂(u0.prod u0) =
            (∫ p in S ×ˢ T, |p.1 - p.2| ∂(u0.prod u0)) -
              (∫ p in S ×ˢ T, gX μ p.1 ∂(u0.prod u0)) -
              (∫ p in S ×ˢ T, gX μ p.2 ∂(u0.prod u0)) +
              ∫ _ in S ×ˢ T, uStatMean μ uKernel ∂(u0.prod u0) := by
        rw [show (fun p : ℝ × ℝ ↦ hT p) =
            fun p ↦ (|p.1 - p.2| - gX μ p.1 - gX μ p.2) + uStatMean μ uKernel from
              funext fun p ↦ centeredAbsDiffKernel_def μ p.1 p.2,
          integral_add hsub12 hconst_int, integral_sub hsub1 hsnd_int,
          integral_sub habs_int.integrableOn hfst_int]
      have hfst_eq :
          ∫ p in S ×ˢ T, gX μ p.1 ∂(u0.prod u0) = (1 / 4 : ℝ) * ∫ x in S, gX μ x ∂u0 := by
        rw [← Measure.prod_restrict, integral_fun_fst (f := gX μ), smul_eq_mul,
          measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter, hTm]
      have hsnd_eq :
          ∫ p in S ×ˢ T, gX μ p.2 ∂(u0.prod u0) = (1 / 4 : ℝ) * ∫ y in T, gX μ y ∂u0 := by
        rw [← Measure.prod_restrict, integral_fun_snd (f := gX μ), smul_eq_mul,
          measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter, hSm]
      have hconst_eq :
          ∫ _ in S ×ˢ T, uStatMean μ uKernel ∂(u0.prod u0) = 1 / 48 := by
        rw [integral_const, measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
          hu_prod S T hSm hTm, smul_eq_mul, hu_mean]
        norm_num
      rw [hsplit_int, hfst_eq, hsnd_eq, hconst_eq] at hset0
      linarith
    have hAA : ∫ p in A ×ˢ A, |p.1 - p.2| ∂(u0.prod u0) ≤ 1 / 64 := by
      have hle_c : ∫ p in A ×ˢ A, |p.1 - p.2| ∂(u0.prod u0) ≤
          ∫ _ in A ×ˢ A, (1 / 4 : ℝ) ∂(u0.prod u0) := by
        refine setIntegral_mono_on habs_int.integrableOn integrableOn_const
          (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp_mem ↦ ?_
        rcases hp_mem with ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
        rw [abs_le]; exact ⟨by linarith, by linarith⟩
      refine hle_c.trans_eq ?_
      rw [integral_const, measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
        hu_prod A A huA huA, smul_eq_mul]; norm_num
    have hBB : ∫ p in B ×ˢ B, |p.1 - p.2| ∂(u0.prod u0) ≤ 1 / 64 := by
      have hle_c : ∫ p in B ×ˢ B, |p.1 - p.2| ∂(u0.prod u0) ≤
          ∫ _ in B ×ˢ B, (1 / 4 : ℝ) ∂(u0.prod u0) := by
        refine setIntegral_mono_on habs_int.integrableOn integrableOn_const
          (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp_mem ↦ ?_
        rcases hp_mem with ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
        rw [abs_le]; exact ⟨by linarith, by linarith⟩
      refine hle_c.trans_eq ?_
      rw [integral_const, measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
        hu_prod B B huB huB, smul_eq_mul]; norm_num
    have hAB : 1 / 32 ≤ ∫ p in A ×ˢ B, |p.1 - p.2| ∂(u0.prod u0) := by
      have hge_c : ∫ _ in A ×ˢ B, (1 / 2 : ℝ) ∂(u0.prod u0) ≤
          ∫ p in A ×ˢ B, |p.1 - p.2| ∂(u0.prod u0) := by
        refine setIntegral_mono_on integrableOn_const habs_int.integrableOn
          (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp_mem ↦ ?_
        rcases hp_mem with ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
        exact le_trans (by linarith) (neg_le_abs (p.1 - p.2))
      refine le_trans ?_ hge_c
      rw [integral_const, measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
        hu_prod A B huA huB, smul_eq_mul]; norm_num
    rw [hrect_eq A A huA huA] at hAA; rw [hrect_eq B B huB huB] at hBB
    rw [hrect_eq A B huA huB] at hAB; linarith
  refine ⟨μ, hμ, hnull, hind, hX2, hp, hu_mean, fun {hinst} ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨lamTilde, hlam_sum, hlam_tsum, htend⟩ :=
      tendstoInDistribution_cmTestStat_of_indepFun μ hind hX2 hp
    have hshift : uStatMean μ uKernel * ((2 : ℝ) - 1) = 1 / 3 := by rw [hu_mean]; norm_num
    have heq :
        (fun ω ↦ uStatMean μ uKernel * ((2 : ℝ) - 1) +
          gaussianWeightedChiSqSum (fun q : ℕ × Fin 2 ↦ lamTilde q.1 * helmertEigenvalue q.2) ω) =
        fun ω ↦ 1 / 3 +
          gaussianWeightedChiSqSum (fun q : ℕ × Fin 2 ↦ lamTilde q.1 * helmertEigenvalue q.2) ω :=
      funext fun ω ↦ by rw [hshift]
    exact ⟨lamTilde, hlam_sum, hlam_tsum ▸ hT_pos, heq ▸ htend⟩
  · exact fun {ι} w hw ↦
      not_tendstoInDistribution_cmTestStat_gaussianWeightedChiSqSum (R := 2) (by omega) μ hind
        hX2 hp (by rw [hu_mean]; norm_num) w hw

end CorollaryOneRefutation

end Papers.arxiv_2610_34932
