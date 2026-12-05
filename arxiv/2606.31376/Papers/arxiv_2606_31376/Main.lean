module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Liu, Guorui Ma, Yangrui Xiang, Zhifei
   Yan, "The sharp threshold for rainbow stackings of random edge‐colourings", arXiv:2606.31376,
   https://arxiv.org/abs/2606.31376v1, DOI: https://doi.org/10.1112/blms.70522. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31376.ChromaticBound
public import Papers.arxiv_2606_31376.ThresholdSpacing
public import Papers.arxiv_2606_31376.WeightedSum

/-!
# Sharp Threshold for Rainbow Stackings of Random Edge-Colourings

Synthesis of the second-moment method, the Paley–Zygmund lower bound, the supercritical existence
threshold, the combined sharp threshold theorem, and the asymptotic-density-one exact integer
threshold $\lceil r_0(n) \rceil$ for *The sharp threshold for rainbow stackings of random
edge-colourings* by Hong Liu, Guorui Ma, Yangrui Xiang, and Zhifei Yan
(`rainbow_stacking.tex`, lines 147–207, 339–356, and 957–986),
proved under standard Lean axioms.

## Main declarations

- **Paley–Zygmund inequality & Cauchy–Schwarz lower bound**:
  `sq_integral_rainbowStackingCount_le_prob_mul_second_moment`,
  `sq_integral_div_second_moment_le_rainbowStackingProb`,
  `sq_integral_rainbowStackingCount_le_second_moment`.
- **Supercritical palette asymptotics & second-moment concentration**:
  `eventually_layers_le_supercritical_palette`,
  `eventually_one_le_supercritical_palette`,
  `tendsto_edgeCount_div_supercritical_palette_cube_zero`,
  `eventually_integral_rainbowStackingCount_pos`,
  `tendsto_second_moment_div_sq_first_moment_one`.
- **Supercritical existence & combined sharp threshold**:
  `tendsto_rainbowStackingProb_one`,
  `tendsto_not_hasRainbowStacking_zero`,
  `sharp_threshold_rainbow_stacking`.
- **Window-separated integer threshold & density-one exact threshold**:
  `exact_rounded_threshold_along_separated_set`,
  `tendsto_rainbowStackingProb_roundedThreshold_one_on_exactThresholdNatSet`,
  `tendsto_not_hasRainbowStacking_roundedThreshold_zero_on_exactThresholdNatSet`,
  `exact_rounded_threshold_on_density_one_set`.
- **Joint intended-domain non-vacuity**: `joint_nonvacuity_sharp_threshold`.

## Source correspondence

- Abstract & Section 1 (`\label{thm:main_stacking}`, lines 147–205):
  - Theorem 1.1(b) (`\label{thm:main_stacking}`(b), lines 194–197):
    `tendsto_rainbowStackingProb_one`, `tendsto_not_hasRainbowStacking_zero`.
  - Combined Theorem 1.1 (`\label{thm:main_stacking}`, lines 185–198):
    `sharp_threshold_rainbow_stacking`.
  - Window-separated integer threshold & density-one exact threshold $\lceil r_0(n) \rceil$
    resolving Alon–Defant–Kravitz (lines 160, 200–205):
    `exact_rounded_threshold_along_separated_set`,
    `tendsto_rainbowStackingProb_roundedThreshold_one_on_exactThresholdNatSet`,
    `exact_rounded_threshold_on_density_one_set`.
- Section 3 (`\label{sec:second_moment}`, Proof of Theorem 1.1(b), lines 341–355):
  - Paley–Zygmund inequality $\mathbb{P}(Z > 0) \ge (\mathbb{E} Z)^2 / \mathbb{E}[Z^2]$ and
    $\mathbb{E}[Z^2] \ge (\mathbb{E} Z)^2$ (lines 352–353):
    `sq_integral_rainbowStackingCount_le_prob_mul_second_moment`,
    `sq_integral_div_second_moment_le_rainbowStackingProb`,
    `sq_integral_rainbowStackingCount_le_second_moment`.
  - Supercritical scaling $N / r^3 = o(1)$ and second-moment concentration
    $\mathbb{E}[Z^2] = (1 + o(1)) (\mathbb{E} Z)^2$ (lines 342–352):
    `tendsto_edgeCount_div_supercritical_palette_cube_zero`,
    `tendsto_second_moment_div_sq_first_moment_one`.
- Section 6 (`\label{sec:conclusion}`, lines 959–964):
  `exact_rounded_threshold_on_density_one_set`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2606_31376

/-! ### 1. Paley–Zygmund Inequality for `rainbowStackingCount` -/

section PaleyZygmund

/-- **Paley–Zygmund / Cauchy–Schwarz Inequality** for the total rainbow-stacking count $Z$:
for all $m, n, r \in \mathbb{N}$,
$$(\mathbb{E}[Z])^2 \le \mathbb{P}(Z > 0)\,\mathbb{E}[Z^2]$$
under `uniformEdgeColoringMeasure m n r`. -/
theorem sq_integral_rainbowStackingCount_le_prob_mul_second_moment (m n r : ℕ) :
    (∫ χ, (rainbowStackingCount χ : ℝ) ∂uniformEdgeColoringMeasure m n r) ^ 2 ≤
      rainbowStackingProb m n r *
        ∫ χ, ((rainbowStackingCount χ : ℝ) ^ 2) ∂uniformEdgeColoringMeasure m n r := by
  classical
  rcases eq_or_ne r 0 with rfl | hr0
  · have hsub_case :
        ∀ (hsub : Subsingleton (Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin 0))
          (χ₀ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin 0),
          HasRainbowStacking χ₀ →
          IsProbabilityMeasure (uniformEdgeColoringMeasure m n 0) →
          (∫ χ, (rainbowStackingCount χ : ℝ) ∂uniformEdgeColoringMeasure m n 0) ^ 2 ≤
            rainbowStackingProb m n 0 *
              ∫ χ, ((rainbowStackingCount χ : ℝ) ^ 2) ∂uniformEdgeColoringMeasure m n 0 := by
      intro hsub χ₀ hhas hprob
      have huniv_fin :
          (Finset.univ : Finset (Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin 0)) = {χ₀} := by
        ext χ
        exact iff_of_true (Finset.mem_univ _) (Finset.mem_singleton.mpr (hsub.elim χ χ₀))
      have hprob1 : rainbowStackingProb m n 0 = 1 := by
        rw [rainbowStackingProb_def]
        have hset :
            ({χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin 0 | HasRainbowStacking χ}) =
              Set.univ :=
          Set.eq_univ_of_forall fun χ ↦ hsub.elim χ χ₀ ▸ hhas
        rw [hset, probReal_univ]
      have hsing1 : (uniformEdgeColoringMeasure m n 0).real {χ₀} = 1 := by
        have hset :
            ({χ₀} : Set (Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin 0)) = Set.univ :=
          Set.eq_univ_of_forall fun χ ↦ hsub.elim χ χ₀
        rw [hset, probReal_univ]
      rw [hprob1, one_mul,
        integral_fintype (integrable_uniformEdgeColoringMeasure m n 0 _),
        integral_fintype (integrable_uniformEdgeColoringMeasure m n 0 _),
        huniv_fin, Finset.sum_singleton, Finset.sum_singleton, smul_eq_mul, smul_eq_mul,
        hsing1, one_mul, one_mul]
    rcases eq_or_ne m 0 with rfl | hm0
    · let χ₀ : Fin 0 → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin 0 := Fin.elim0
      have : Nonempty (Fin 0 → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin 0) := ⟨χ₀⟩
      have hprob : IsProbabilityMeasure (uniformEdgeColoringMeasure 0 n 0) := by
        rw [uniformEdgeColoringMeasure_def]; infer_instance
      exact hsub_case inferInstance χ₀ (hasRainbowStacking_of_layers_le_one (Nat.zero_le 1) χ₀)
        hprob
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      rcases le_or_gt n 1 with hn1 | hn2
      · have := isEmpty_completeEdge_of_le_one hn1
        let χ₀ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin 0 := fun _ e ↦ isEmptyElim e
        exact hsub_case inferInstance χ₀ (hasRainbowStacking_of_vertices_le_one hn1 χ₀)
          (isProbabilityMeasure_uniformEdgeColoringMeasure_of_vertices_le_one m hn1 0)
      · simp [uniformEdgeColoringMeasure_zero_of_two_le hm1 hn2]
  · have : NeZero r := ⟨hr0⟩
    let S : Finset (Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r) :=
      Finset.univ.filter HasRainbowStacking
    have hsum1 :
        (∑ χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r,
          (rainbowStackingCount χ : ℝ)) =
          ∑ χ ∈ S, (1 : ℝ) * (rainbowStackingCount χ : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      by_cases hχ : HasRainbowStacking χ
      · simp [hχ]
      · have hz : rainbowStackingCount χ = 0 := rainbowStackingCount_eq_zero_iff.mpr hχ
        simp [hχ, hz]
    have hsum2 :
        (∑ χ ∈ S, (rainbowStackingCount χ : ℝ) ^ 2) =
          ∑ χ : Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin r,
            (rainbowStackingCount χ : ℝ) ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      by_cases hχ : HasRainbowStacking χ
      · simp [hχ]
      · have hz : rainbowStackingCount χ = 0 := rainbowStackingCount_eq_zero_iff.mpr hχ
        simp [hχ, hz]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ))
      (fun χ ↦ (rainbowStackingCount χ : ℝ))
    have hcard : (∑ _χ ∈ S, (1 : ℝ) ^ 2) = (S.card : ℝ) := by simp
    rw [← hsum1, hcard, hsum2] at hcs
    rw [integral_uniformEdgeColoringMeasure_eq_sum,
      integral_uniformEdgeColoringMeasure_eq_sum,
      rainbowStackingProb_eq_card_div, div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right hcs (sq_nonneg _)

/-- Ratio form of the Paley–Zygmund lower bound:
$$(\mathbb{E}[Z])^2 / \mathbb{E}[Z^2] \le \mathbb{P}(Z > 0)$$
for all $m, n, r \in \mathbb{N}$ (holding unconditionally since $0 / 0 = 0 \le \mathbb{P}(Z > 0)$
when $\mathbb{E}[Z^2] = 0$). -/
theorem sq_integral_div_second_moment_le_rainbowStackingProb (m n r : ℕ) :
    (∫ χ, (rainbowStackingCount χ : ℝ) ∂uniformEdgeColoringMeasure m n r) ^ 2 /
        (∫ χ, ((rainbowStackingCount χ : ℝ) ^ 2) ∂uniformEdgeColoringMeasure m n r) ≤
      rainbowStackingProb m n r := by
  have hnonneg :
      0 ≤ ∫ χ, ((rainbowStackingCount χ : ℝ) ^ 2) ∂uniformEdgeColoringMeasure m n r :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hnonneg with hzero | hpos
  · rw [← hzero, div_zero]
    exact rainbowStackingProb_nonneg m n r
  · rw [div_le_iff₀ hpos]
    exact sq_integral_rainbowStackingCount_le_prob_mul_second_moment m n r

/-- Second-moment convexity bound $(\mathbb{E}[Z])^2 \le \mathbb{E}[Z^2]$ under
`uniformEdgeColoringMeasure m n r`. -/
theorem sq_integral_rainbowStackingCount_le_second_moment (m n r : ℕ) :
    (∫ χ, (rainbowStackingCount χ : ℝ) ∂uniformEdgeColoringMeasure m n r) ^ 2 ≤
      ∫ χ, ((rainbowStackingCount χ : ℝ) ^ 2) ∂uniformEdgeColoringMeasure m n r := by
  have hnonneg :
      0 ≤ ∫ χ, ((rainbowStackingCount χ : ℝ) ^ 2) ∂uniformEdgeColoringMeasure m n r :=
    integral_nonneg fun _ ↦ sq_nonneg _
  calc
    (∫ χ, (rainbowStackingCount χ : ℝ) ∂uniformEdgeColoringMeasure m n r) ^ 2
      ≤ rainbowStackingProb m n r *
          ∫ χ, ((rainbowStackingCount χ : ℝ) ^ 2) ∂uniformEdgeColoringMeasure m n r :=
        sq_integral_rainbowStackingCount_le_prob_mul_second_moment m n r
    _ ≤ 1 * ∫ χ, ((rainbowStackingCount χ : ℝ) ^ 2) ∂uniformEdgeColoringMeasure m n r :=
        mul_le_mul_of_nonneg_right (rainbowStackingProb_le_one m n r) hnonneg
    _ = ∫ χ, ((rainbowStackingCount χ : ℝ) ^ 2) ∂uniformEdgeColoringMeasure m n r :=
        one_mul _

end PaleyZygmund

/-! ### 2. Supercritical Palette Scaling and Second-Moment Concentration -/

section SecondMomentConcentration

private lemma eventually_criticalThreshold_le_of_supercritical {m : ℕ}
    {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) {r : ℕ → ℕ}
    (hr : ∀ᶠ n in atTop,
      criticalThreshold m n + ω n / (Real.log (n : ℝ)) ^ 2 ≤ (r n : ℝ)) :
    ∀ᶠ n in atTop, criticalThreshold m n ≤ (r n : ℝ) := by
  filter_upwards [hr, hω.eventually_ge_atTop 0] with n hrn hω0
  have hdiv : 0 ≤ ω n / (Real.log (n : ℝ)) ^ 2 := div_nonneg hω0 (sq_nonneg _)
  linarith

private lemma eventually_entropyThreshold_le_of_supercritical {m : ℕ} (hm : 2 ≤ m)
    {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) {r : ℕ → ℕ}
    (hr : ∀ᶠ n in atTop,
      criticalThreshold m n + ω n / (Real.log (n : ℝ)) ^ 2 ≤ (r n : ℝ)) :
    ∀ᶠ n in atTop, entropyThreshold m n ≤ (r n : ℝ) := by
  have hc_pos : 0 < thresholdConst m := thresholdConst_pos (by omega)
  filter_upwards [eventually_criticalThreshold_le_of_supercritical hω hr] with n hcrit
  rw [criticalThreshold_def] at hcrit
  linarith

/-- Any supercritical palette sequence $r(n) \ge r_0(n) + \omega(n) / (\log n)^2$ with $m \ge 2$
and $\omega(n) \to \infty$ eventually satisfies $m \le r(n)$. -/
theorem eventually_layers_le_supercritical_palette {m : ℕ} (hm : 2 ≤ m)
    {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) {r : ℕ → ℕ}
    (hr : ∀ᶠ n in atTop,
      criticalThreshold m n + ω n / (Real.log (n : ℝ)) ^ 2 ≤ (r n : ℝ)) :
    ∀ᶠ n in atTop, m ≤ r n := by
  have hcrit_top := tendsto_criticalThreshold_atTop (m := m) (by omega)
  filter_upwards [eventually_criticalThreshold_le_of_supercritical hω hr,
      hcrit_top.eventually_ge_atTop (m : ℝ)] with n hle hge
  exact Nat.cast_le.mp (hge.trans hle)

/-- Any supercritical palette sequence $r(n) \ge r_0(n) + \omega(n) / (\log n)^2$ with $m \ge 2$
and $\omega(n) \to \infty$ eventually satisfies $1 \le r(n)$. -/
theorem eventually_one_le_supercritical_palette {m : ℕ} (hm : 2 ≤ m)
    {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) {r : ℕ → ℕ}
    (hr : ∀ᶠ n in atTop,
      criticalThreshold m n + ω n / (Real.log (n : ℝ)) ^ 2 ≤ (r n : ℝ)) :
    ∀ᶠ n in atTop, 1 ≤ r n := by
  filter_upwards [eventually_layers_le_supercritical_palette hm hω hr] with n hmr
  omega

private lemma tendsto_edgeCount_div_entropyThreshold_cube_zero {m : ℕ} (hm : 2 ≤ m) :
    Tendsto (fun n : ℕ ↦ (edgeCount n : ℝ) / (entropyThreshold m n) ^ 3) atTop (𝓝 0) := by
  have hm_ne : ((m : ℝ) / 4) ^ 3 ≠ 0 := by
    have : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    positivity
  have hlog3 : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 3 / (n : ℝ)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using h
  have hrat :
      Tendsto
        (fun n : ℕ ↦
          (((edgeCount n : ℝ) / (n : ℝ) ^ 2) /
              (entropyThreshold m n / ((n : ℝ) / Real.log (n : ℝ))) ^ 3) *
            ((Real.log (n : ℝ)) ^ 3 / (n : ℝ)))
        atTop (𝓝 0) := by
    have hq := tendsto_edgeCount_div_sq.div
      ((tendsto_entropyThreshold_div_div_log m).pow 3) hm_ne
    simpa using hq.mul hlog3
  refine hrat.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn3
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  have hR_ne : entropyThreshold m n ≠ 0 := (entropyThreshold_pos (by omega) (by omega)).ne'
  field_simp

/-- For any supercritical palette sequence $r(n) \ge r_0(n) + \omega(n) / (\log n)^2$ with
$m \ge 2$ and $\omega(n) \to \infty$, the cubic cluster-expansion error parameter satisfies
$N / r(n)^3 \to 0$. -/
theorem tendsto_edgeCount_div_supercritical_palette_cube_zero {m : ℕ} (hm : 2 ≤ m)
    {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) {r : ℕ → ℕ}
    (hr : ∀ᶠ n in atTop,
      criticalThreshold m n + ω n / (Real.log (n : ℝ)) ^ 2 ≤ (r n : ℝ)) :
    Tendsto (fun n ↦ (edgeCount n : ℝ) / (r n : ℝ) ^ 3) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_edgeCount_div_entropyThreshold_cube_zero hm)
    (Eventually.of_forall fun n ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 2,
      eventually_entropyThreshold_le_of_supercritical hm hω hr] with n hn2 hRle
  have hR_pos : 0 < entropyThreshold m n := entropyThreshold_pos (by omega) hn2
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hR_pos 3)
    (pow_le_pow_left₀ hR_pos.le hRle 3)

/-- Under the supercritical palette hypothesis, the first moment $\mathbb{E}[Z]$ is eventually
strictly positive. -/
theorem eventually_integral_rainbowStackingCount_pos {m : ℕ} (hm : 2 ≤ m)
    {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) {r : ℕ → ℕ}
    (hr : ∀ᶠ n in atTop,
      criticalThreshold m n + ω n / (Real.log (n : ℝ)) ^ 2 ≤ (r n : ℝ)) :
    ∀ᶠ n in atTop,
      0 < ∫ χ, (rainbowStackingCount χ : ℝ) ∂uniformEdgeColoringMeasure m n (r n) := by
  filter_upwards [eventually_layers_le_supercritical_palette hm hω hr] with n hmr
  have : NeZero (r n) := ⟨by omega⟩
  rw [integral_rainbowStackingCount]
  exact mul_pos (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) m)
    (expectedStackingProb_pos_of_le hmr)

/-- **Supercritical Second-Moment Concentration**: for fixed $m \ge 2$, $\omega(n) \to \infty$,
and any palette sequence $r(n) \ge r_0(n) + \omega(n) / (\log n)^2$ eventually,
$$\frac{\mathbb{E}[Z^2]}{(\mathbb{E}[Z])^2} \longrightarrow 1 \quad (n \to \infty).$$ -/
theorem tendsto_second_moment_div_sq_first_moment_one {m : ℕ} (hm : 2 ≤ m)
    {ω : ℕ → ℝ} (hω : Tendsto ω atTop atTop) {r : ℕ → ℕ}
    (hr : ∀ᶠ n in atTop,
      criticalThreshold m n + ω n / (Real.log (n : ℝ)) ^ 2 ≤ (r n : ℝ)) :
    Tendsto
      (fun n ↦
        (∫ χ, ((rainbowStackingCount χ : ℝ) ^ 2) ∂uniformEdgeColoringMeasure m n (r n)) /
          (∫ χ, (rainbowStackingCount χ : ℝ) ∂uniformEdgeColoringMeasure m n (r n)) ^ 2)
      atTop (𝓝 1) := by
  have hr_pos := eventually_one_le_supercritical_palette hm hω hr
  have hcub := tendsto_edgeCount_div_supercritical_palette_cube_zero hm hω hr
  obtain ⟨ε, hε_lim, hε_ev⟩ :=
    exists_tendsto_zero_chromaticPolynomial_auxGraph_le hm hr_pos hcub
  have hS_lim :
      Tendsto (fun n ↦ normalizedPermSum m n ((r n : ℝ) - thresholdConst m)) atTop (𝓝 1) :=
    tendsto_normalizedPermSum_sub_thresholdConst_one hm hω hr
  have hupper_lim :
      Tendsto
        (fun n ↦ (1 + ε n) * normalizedPermSum m n ((r n : ℝ) - thresholdConst m))
        atTop (𝓝 1) := by
    have h1 : Tendsto (fun n ↦ 1 + ε n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hε_lim
    simpa using h1.mul hS_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
  · filter_upwards [eventually_integral_rainbowStackingCount_pos hm hω hr] with n hM1_pos
    exact (one_le_div (sq_pos_of_pos hM1_pos)).mpr
      (sq_integral_rainbowStackingCount_le_second_moment m n (r n))
  · filter_upwards [eventually_layers_le_supercritical_palette hm hω hr, hε_ev] with
      n hmr hbound
    have : NeZero (r n) := ⟨by omega⟩
    have hr_cast_pos : (0 : ℝ) < (r n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow_ne : (r n : ℝ) ^ (m * edgeCount n) ≠ 0 := pow_ne_zero _ hr_cast_pos.ne'
    have hE_pos : 0 < expectedStackingProb n m (r n) := expectedStackingProb_pos_of_le hmr
    have hfact_pos : (0 : ℝ) < (n.factorial : ℝ) ^ m :=
      pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) m
    have hterm_le :
        ∀ π : Fin m → Equiv.Perm (Fin n),
          ((r n : ℝ) ^ (m * edgeCount n))⁻¹ *
              Polynomial.aeval (r n : ℝ) (auxGraph π).chromaticPolynomial ≤
            (1 + ε n) * expectedStackingProb n m (r n) ^ 2 *
              Real.exp ((totalWeight π : ℝ) / ((r n : ℝ) - thresholdConst m)) := by
      intro π
      calc
        ((r n : ℝ) ^ (m * edgeCount n))⁻¹ *
            Polynomial.aeval (r n : ℝ) (auxGraph π).chromaticPolynomial
          ≤ ((r n : ℝ) ^ (m * edgeCount n))⁻¹ *
              ((1 + ε n) * (r n : ℝ) ^ (m * edgeCount n) *
                expectedStackingProb n m (r n) ^ 2 *
                Real.exp ((totalWeight π : ℝ) / ((r n : ℝ) - thresholdConst m))) :=
            mul_le_mul_of_nonneg_left (hbound π) (by positivity)
        _ = (1 + ε n) * expectedStackingProb n m (r n) ^ 2 *
              Real.exp ((totalWeight π : ℝ) / ((r n : ℝ) - thresholdConst m)) := by
            field_simp
    have hM2_le :
        ∫ χ, ((rainbowStackingCount χ : ℝ) ^ 2) ∂uniformEdgeColoringMeasure m n (r n) ≤
          ((1 + ε n) * normalizedPermSum m n ((r n : ℝ) - thresholdConst m)) *
            ((n.factorial : ℝ) ^ m * expectedStackingProb n m (r n)) ^ 2 := by
      rw [second_moment_eq_sum_chromaticPolynomial]
      calc
        (n.factorial : ℝ) ^ m *
            ∑ π : Fin m → Equiv.Perm (Fin n),
              ((r n : ℝ) ^ (m * edgeCount n))⁻¹ *
                Polynomial.aeval (r n : ℝ) (auxGraph π).chromaticPolynomial
          ≤ (n.factorial : ℝ) ^ m *
              ∑ π : Fin m → Equiv.Perm (Fin n),
                (1 + ε n) * expectedStackingProb n m (r n) ^ 2 *
                  Real.exp ((totalWeight π : ℝ) / ((r n : ℝ) - thresholdConst m)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ ↦ hterm_le π) hfact_pos.le
        _ = (n.factorial : ℝ) ^ m *
              ((1 + ε n) * expectedStackingProb n m (r n) ^ 2 *
                ∑ π : Fin m → Equiv.Perm (Fin n),
                  Real.exp ((totalWeight π : ℝ) / ((r n : ℝ) - thresholdConst m))) := by
            rw [← Finset.mul_sum]
        _ = ((1 + ε n) * normalizedPermSum m n ((r n : ℝ) - thresholdConst m)) *
              ((n.factorial : ℝ) ^ m * expectedStackingProb n m (r n)) ^ 2 := by
            rw [sum_exp_totalWeight_div_eq_mul_normalizedPermSum]
            ring
    rw [integral_rainbowStackingCount]
    exact (div_le_iff₀ (sq_pos_of_pos (mul_pos hfact_pos hE_pos))).mpr hM2_le

end SecondMomentConcentration

/-! ### 3. Supercritical Existence and Combined Sharp Threshold Theorem -/

section SharpThreshold

/-- **Supercritical Existence Threshold**: for every fixed $m \ge 2$, any function
$\omega : \mathbb{N} \to \mathbb{R}$ satisfying $\omega(n) \to \infty$, and any palette sequence
$r : \mathbb{N} \to \mathbb{N}$ eventually satisfying
$$r(n) \ge \frac{m \binom{n}{2}}{2 \log(n!)} + \frac{2m - 1}{6} + \frac{\omega(n)}{(\log n)^2},$$
the probability that $\chi_1, \dots, \chi_m$ admit a rainbow stacking converges to $1$ as
$n \to \infty$. -/
theorem tendsto_rainbowStackingProb_one {m : ℕ} (hm : 2 ≤ m) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) {r : ℕ → ℕ}
    (hr : ∀ᶠ n in atTop,
      criticalThreshold m n + ω n / (Real.log (n : ℝ)) ^ 2 ≤ (r n : ℝ)) :
    Tendsto (fun n ↦ rainbowStackingProb m n (r n)) atTop (𝓝 1) := by
  have hinv :
      Tendsto
        (fun n ↦
          (∫ χ, (rainbowStackingCount χ : ℝ) ∂uniformEdgeColoringMeasure m n (r n)) ^ 2 /
            (∫ χ, ((rainbowStackingCount χ : ℝ) ^ 2) ∂uniformEdgeColoringMeasure m n (r n)))
        atTop (𝓝 1) := by
    have h := (tendsto_second_moment_div_sq_first_moment_one hm hω hr).inv₀ one_ne_zero
    rw [inv_one] at h
    exact h.congr fun n ↦ inv_div _ _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds
    (Eventually.of_forall fun n ↦
      sq_integral_div_second_moment_le_rainbowStackingProb m n (r n))
    (Eventually.of_forall fun n ↦ rainbowStackingProb_le_one m n (r n))

/-- Complementary failure-probability form in the supercritical regime: when $m \ge 2$,
$\omega(n) \to \infty$, and $r(n) \ge r_0(n) + \omega(n) / (\log n)^2$ eventually, the
probability that $\chi_1, \dots, \chi_m$ admit *no* rainbow stacking converges to $0$. -/
theorem tendsto_not_hasRainbowStacking_zero {m : ℕ} (hm : 2 ≤ m) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) {r : ℕ → ℕ}
    (hr : ∀ᶠ n in atTop,
      criticalThreshold m n + ω n / (Real.log (n : ℝ)) ^ 2 ≤ (r n : ℝ)) :
    Tendsto
      (fun n ↦ (uniformEdgeColoringMeasure m n (r n)).real {χ | ¬ HasRainbowStacking χ})
      atTop (𝓝 0) := by
  have hone := tendsto_rainbowStackingProb_one hm hω hr
  have hsub : Tendsto (fun n ↦ 1 - rainbowStackingProb m n (r n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hone
  refine hsub.congr' ?_
  filter_upwards [eventually_one_le_supercritical_palette hm hω hr] with n hr1
  have : NeZero (r n) := ⟨by omega⟩
  exact (measureReal_not_hasRainbowStacking m n (r n)).symm

/-- **Sharp Threshold for Rainbow Stackings**: for every fixed integer $m \ge 2$ and every
function $\omega : \mathbb{N} \to \mathbb{R}$ with $\omega(n) \to \infty$,
- **(a)** if $r(n) \le \frac{m \binom{n}{2}}{2 \log(n!)} + \frac{2m - 1}{6} -
  \frac{\omega(n)}{(\log n)^2}$ eventually, then
  $\mathbb{P}(\exists\text{ rainbow stacking}) \to 0$;
- **(b)** if $r(n) \ge \frac{m \binom{n}{2}}{2 \log(n!)} + \frac{2m - 1}{6} +
  \frac{\omega(n)}{(\log n)^2}$ eventually, then
  $\mathbb{P}(\exists\text{ rainbow stacking}) \to 1$. -/
theorem sharp_threshold_rainbow_stacking {m : ℕ} (hm : 2 ≤ m) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) :
    (∀ r : ℕ → ℕ,
      (∀ᶠ n in atTop,
        (r n : ℝ) ≤ criticalThreshold m n - ω n / (Real.log (n : ℝ)) ^ 2) →
      Tendsto (fun n ↦ rainbowStackingProb m n (r n)) atTop (𝓝 0)) ∧
    (∀ r : ℕ → ℕ,
      (∀ᶠ n in atTop,
        criticalThreshold m n + ω n / (Real.log (n : ℝ)) ^ 2 ≤ (r n : ℝ)) →
      Tendsto (fun n ↦ rainbowStackingProb m n (r n)) atTop (𝓝 1)) :=
  ⟨fun _ hr ↦ tendsto_rainbowStackingProb_zero hm hω hr,
   fun _ hr ↦ tendsto_rainbowStackingProb_one hm hω hr⟩

end SharpThreshold

/-! ### 4. Exact Integer Threshold $\lceil r_0(n) \rceil$ on Separated and Density-One Sets -/

section ExactIntegerThreshold

/-- **Exact Integer Threshold along any Window-Separated Set**: for any $m \ge 2$, any
$\omega : \mathbb{N} \to \mathbb{R}$ with $\omega(n) \to \infty$, and any subset $S \subseteq
\mathbb{N}$ on which $r_0(n)$ eventually stays at distance at least $\omega(n) / (\log n)^2$ from
every integer, $\lceil r_0(n) \rceil - 1$ has rainbow-stacking probability tending to $0$ while
$\lceil r_0(n) \rceil$ has rainbow-stacking probability tending to $1$ along `atTop ⊓ 𝓟 S`. -/
theorem exact_rounded_threshold_along_separated_set {m : ℕ} (hm : 2 ≤ m) {ω : ℕ → ℝ}
    (hω : Tendsto ω atTop atTop) {S : Set ℕ}
    (hsep : ∀ᶠ n in atTop ⊓ 𝓟 S,
      ∀ k : ℤ, ω n / (Real.log (n : ℝ)) ^ 2 ≤ |criticalThreshold m n - (k : ℝ)|) :
    Tendsto (fun n ↦ rainbowStackingProb m n (roundedThreshold m n - 1))
        (atTop ⊓ 𝓟 S) (𝓝 0) ∧
      Tendsto (fun n ↦ rainbowStackingProb m n (roundedThreshold m n))
        (atTop ⊓ 𝓟 S) (𝓝 1) := by
  classical
  let ω' : ℕ → ℝ := fun n ↦ min (ω n) (Real.log (n : ℝ))
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hω'_top : Tendsto ω' atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    filter_upwards [hω.eventually_ge_atTop B, hlog_top.eventually_ge_atTop B] with n h1 h2
    exact le_min h1 h2
  have hwin_le : ∀ n : ℕ, ω' n / (Real.log (n : ℝ)) ^ 2 ≤ ω n / (Real.log (n : ℝ)) ^ 2 :=
    fun n ↦ div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  let Good : Set ℕ :=
    {n : ℕ |
      1 ≤ criticalThreshold m n ∧
        ∀ k : ℤ, ω' n / (Real.log (n : ℝ)) ^ 2 ≤ |criticalThreshold m n - (k : ℝ)|}
  have hGood_inf : Good ∈ atTop ⊓ 𝓟 S := by
    have hcrit1 : ∀ᶠ n in atTop, 1 ≤ criticalThreshold m n :=
      (tendsto_criticalThreshold_atTop (m := m) (by omega)).eventually_ge_atTop 1
    filter_upwards [Filter.mem_inf_of_left hcrit1, hsep] with n hc1 hk
    exact ⟨hc1, fun k ↦ (hwin_le n).trans (hk k)⟩
  constructor
  · let rSub : ℕ → ℕ := fun n ↦ if n ∈ Good then roundedThreshold m n - 1 else 0
    have hrSub :
        ∀ᶠ n in atTop,
          (rSub n : ℝ) ≤ criticalThreshold m n - ω' n / (Real.log (n : ℝ)) ^ 2 := by
      filter_upwards [(tendsto_criticalThreshold_atTop (m := m) (by omega)).eventually_ge_atTop 2,
          hlog_top.eventually_ge_atTop 1] with n hcrit2 hlog1
      by_cases hn : n ∈ Good
      · simp only [rSub, hn, ↓reduceIte]
        exact roundedThreshold_sub_one_le_criticalThreshold_sub hn.1 hn.2
      · simp only [rSub, hn, ↓reduceIte, Nat.cast_zero]
        have h1 : ω' n / (Real.log (n : ℝ)) ^ 2 ≤ Real.log (n : ℝ) / (Real.log (n : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
        have h2 : Real.log (n : ℝ) / (Real.log (n : ℝ)) ^ 2 ≤ 1 := by
          rw [div_le_one (by positivity)]
          nlinarith
        linarith
    refine ((tendsto_rainbowStackingProb_zero hm hω'_top hrSub).mono_left inf_le_left).congr' ?_
    filter_upwards [hGood_inf] with n hn
    simp only [rSub, hn, ↓reduceIte]
  · let rSup : ℕ → ℕ := fun n ↦
      max (roundedThreshold m n) ⌈criticalThreshold m n + ω' n / (Real.log (n : ℝ)) ^ 2⌉₊
    have hrSup :
        ∀ᶠ n in atTop,
          criticalThreshold m n + ω' n / (Real.log (n : ℝ)) ^ 2 ≤ (rSup n : ℝ) :=
      Eventually.of_forall fun n ↦
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    refine ((tendsto_rainbowStackingProb_one hm hω'_top hrSup).mono_left inf_le_left).congr' ?_
    filter_upwards [hGood_inf] with n hn
    have hle :
        ⌈criticalThreshold m n + ω' n / (Real.log (n : ℝ)) ^ 2⌉₊ ≤ roundedThreshold m n :=
      Nat.ceil_le.mpr (criticalThreshold_add_le_roundedThreshold hn.2)
    simp only [rSup, max_eq_left hle]

/-- **Supercritical Existence along `exactThresholdNatSet`**: for $m \ge 2$, at the rounded
threshold palette size `roundedThreshold m n = ⌈r_0(n)⌉₊`, `rainbowStackingProb m n
(roundedThreshold m n)` converges to `1` as `n → ∞` along `exactThresholdNatSet m`. -/
theorem tendsto_rainbowStackingProb_roundedThreshold_one_on_exactThresholdNatSet {m : ℕ}
    (hm : 2 ≤ m) :
    Tendsto (fun n ↦ rainbowStackingProb m n (roundedThreshold m n))
      (atTop ⊓ 𝓟 (exactThresholdNatSet m)) (𝓝 1) := by
  let rAux : ℕ → ℕ := fun n ↦
    max (roundedThreshold m n)
      ⌈criticalThreshold m n + sqrtLogWindow n / (Real.log (n : ℝ)) ^ 2⌉₊
  have hrAux :
      ∀ᶠ n in atTop,
        criticalThreshold m n + sqrtLogWindow n / (Real.log (n : ℝ)) ^ 2 ≤ (rAux n : ℝ) :=
    Eventually.of_forall fun n ↦
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hfull : Tendsto (fun n ↦ rainbowStackingProb m n (rAux n)) atTop (𝓝 1) :=
    tendsto_rainbowStackingProb_one hm tendsto_sqrtLogWindow_atTop hrAux
  refine (hfull.mono_left inf_le_left).congr' ?_
  have hmem : ∀ᶠ n in atTop ⊓ 𝓟 (exactThresholdNatSet m), n ∈ exactThresholdNatSet m :=
    Filter.mem_inf_of_right (Filter.mem_principal_self _)
  filter_upwards [hmem] with n hn
  have hceil :
      ⌈criticalThreshold m n + sqrtLogWindow n / (Real.log (n : ℝ)) ^ 2⌉₊ ≤
        roundedThreshold m n :=
    Nat.ceil_le.mpr (le_roundedThreshold_of_mem_exactThresholdNatSet hn)
  simp only [rAux, max_eq_left hceil]

/-- Complementary failure-probability form along `exactThresholdNatSet`: for $m \ge 2$, at
`roundedThreshold m n = ⌈r_0(n)⌉₊`, the probability of admitting *no* rainbow stacking converges
to `0` as `n → ∞` along `exactThresholdNatSet m`. -/
theorem tendsto_not_hasRainbowStacking_roundedThreshold_zero_on_exactThresholdNatSet {m : ℕ}
    (hm : 2 ≤ m) :
    Tendsto
      (fun n ↦
        (uniformEdgeColoringMeasure m n (roundedThreshold m n)).real
          {χ | ¬ HasRainbowStacking χ})
      (atTop ⊓ 𝓟 (exactThresholdNatSet m)) (𝓝 0) := by
  have hone := tendsto_rainbowStackingProb_roundedThreshold_one_on_exactThresholdNatSet hm
  have hzero :
      Tendsto (fun n ↦ 1 - rainbowStackingProb m n (roundedThreshold m n))
        (atTop ⊓ 𝓟 (exactThresholdNatSet m)) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hone
  refine hzero.congr' ?_
  have hmem : ∀ᶠ n in atTop ⊓ 𝓟 (exactThresholdNatSet m), n ∈ exactThresholdNatSet m :=
    Filter.mem_inf_of_right (Filter.mem_principal_self _)
  filter_upwards [hmem] with n hn
  have hpos : 1 ≤ roundedThreshold m n := one_le_roundedThreshold_of_mem_exactThresholdNatSet hn
  have : NeZero (roundedThreshold m n) := ⟨by omega⟩
  exact (measureReal_not_hasRainbowStacking m n (roundedThreshold m n)).symm

/-- **Exact Rounded Threshold on a Density-One Set of Integers** (resolving the exact-threshold
problem of Alon, Defant, and Kravitz): for every fixed $m \ge 2$, the subset
`exactThresholdNatSet m` of natural numbers $n$ has natural asymptotic density $1$ (and is
therefore infinite), and along `exactThresholdNatSet m` the integer palette sizes
$\lceil r_0(n) \rceil - 1$ and $\lceil r_0(n) \rceil$ exhibit a $0$-to-$1$ sharp transition for
rainbow stackings. -/
theorem exact_rounded_threshold_on_density_one_set {m : ℕ} (hm : 2 ≤ m) :
    ProbabilityTheory.HasAsymptoticDensity (exactThresholdNatSet m) 1 ∧
      (exactThresholdNatSet m).Infinite ∧
      Tendsto (fun n ↦ rainbowStackingProb m n (roundedThreshold m n - 1))
        (atTop ⊓ 𝓟 (exactThresholdNatSet m)) (𝓝 0) ∧
      Tendsto (fun n ↦ rainbowStackingProb m n (roundedThreshold m n))
        (atTop ⊓ 𝓟 (exactThresholdNatSet m)) (𝓝 1) :=
  ⟨hasAsymptoticDensity_exactThresholdNatSet hm,
   infinite_exactThresholdNatSet hm,
   tendsto_rainbowStackingProb_sub_one_zero_on_exactThresholdNatSet hm,
   tendsto_rainbowStackingProb_roundedThreshold_one_on_exactThresholdNatSet hm⟩

end ExactIntegerThreshold

/-! ### 5. Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuity

/-- **Joint Intended-Domain Non-Vacuity Witness** for `sharp_threshold_rainbow_stacking`: at the
concrete multi-layer count $m = 3 \ge 2$ and diverging window $\omega = \sqrt{\log n}$, the
explicit integer palette sequences
$$r_{\mathrm{sub}}(n) = \left\lfloor r_0(3, n) - \frac{\sqrt{\log n}}{(\log n)^2}\right\rfloor_+,
\qquad
  r_{\mathrm{sup}}(n) = \left\lceil r_0(3, n) + \frac{\sqrt{\log n}}{(\log n)^2}\right\rceil_+$$
simultaneously inhabit `[Nontrivial]` random edge-colouring probability spaces for all large $n$,
satisfy the subcritical and supercritical threshold hypotheses, and realize the $0$ and $1$
limiting probabilities. -/
theorem joint_nonvacuity_sharp_threshold :
    ∃ (m : ℕ) (ω : ℕ → ℝ) (rSub rSup : ℕ → ℕ),
      2 ≤ m ∧
        Tendsto ω atTop atTop ∧
        (∀ᶠ n in atTop, 2 ≤ rSub n) ∧
        (∀ᶠ n in atTop, 2 ≤ rSup n) ∧
        (∀ᶠ n in atTop,
          Nontrivial (Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin (rSub n))) ∧
        (∀ᶠ n in atTop,
          Nontrivial (Fin m → (⊤ : SimpleGraph (Fin n)).edgeSet → Fin (rSup n))) ∧
        (∀ᶠ n in atTop,
          (rSub n : ℝ) ≤ criticalThreshold m n - ω n / (Real.log (n : ℝ)) ^ 2) ∧
        (∀ᶠ n in atTop,
          criticalThreshold m n + ω n / (Real.log (n : ℝ)) ^ 2 ≤ (rSup n : ℝ)) ∧
        Tendsto (fun n ↦ rainbowStackingProb m n (rSub n)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ rainbowStackingProb m n (rSup n)) atTop (𝓝 1) := by
  let rSub : ℕ → ℕ := fun n ↦
    ⌊criticalThreshold 3 n - sqrtLogWindow n / (Real.log (n : ℝ)) ^ 2⌋₊
  let rSup : ℕ → ℕ := fun n ↦
    ⌈criticalThreshold 3 n + sqrtLogWindow n / (Real.log (n : ℝ)) ^ 2⌉₊
  have hm : 2 ≤ (3 : ℕ) := by decide
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hwin_le_one : ∀ᶠ n in atTop, sqrtLogWindow n / (Real.log (n : ℝ)) ^ 2 ≤ 1 := by
    filter_upwards [hlog_top.eventually_ge_atTop 1] with n hlog1
    have hsqrt_le : sqrtLogWindow n ≤ Real.log (n : ℝ) := by
      rw [sqrtLogWindow_def]
      exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    calc
      sqrtLogWindow n / (Real.log (n : ℝ)) ^ 2
        ≤ Real.log (n : ℝ) / (Real.log (n : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_right hsqrt_le (sq_nonneg _)
      _ ≤ 1 := by
          rw [div_le_one (by positivity)]
          nlinarith
  have hsub_ge2_real :
      ∀ᶠ n in atTop,
        (2 : ℝ) ≤ criticalThreshold 3 n - sqrtLogWindow n / (Real.log (n : ℝ)) ^ 2 := by
    filter_upwards [(tendsto_criticalThreshold_atTop (m := 3) (by decide)).eventually_ge_atTop 3,
        hwin_le_one] with n hcrit3 hwin1
    linarith
  have hrSub_ge2 : ∀ᶠ n in atTop, 2 ≤ rSub n := by
    filter_upwards [hsub_ge2_real] with n hge2
    exact Nat.le_floor hge2
  have hrSup_ge2 : ∀ᶠ n in atTop, 2 ≤ rSup n := by
    filter_upwards [(tendsto_criticalThreshold_atTop (m := 3) (by decide)).eventually_ge_atTop 2]
      with n hcrit2
    have hnonneg : 0 ≤ sqrtLogWindow n / (Real.log (n : ℝ)) ^ 2 :=
      div_nonneg (sqrtLogWindow_nonneg n) (sq_nonneg _)
    have h2 : (2 : ℝ) ≤ (rSup n : ℝ) := by
      calc
        (2 : ℝ) ≤ criticalThreshold 3 n + sqrtLogWindow n / (Real.log (n : ℝ)) ^ 2 := by linarith
        _ ≤ (rSup n : ℝ) := Nat.le_ceil _
    exact Nat.cast_le.mp h2
  have hrSub_bound :
      ∀ᶠ n in atTop,
        (rSub n : ℝ) ≤ criticalThreshold 3 n - sqrtLogWindow n / (Real.log (n : ℝ)) ^ 2 := by
    filter_upwards [hsub_ge2_real] with n hge2
    exact Nat.floor_le (by linarith)
  have hrSup_bound :
      ∀ᶠ n in atTop,
        criticalThreshold 3 n + sqrtLogWindow n / (Real.log (n : ℝ)) ^ 2 ≤ (rSup n : ℝ) :=
    Eventually.of_forall fun _ ↦ Nat.le_ceil _
  refine ⟨3, sqrtLogWindow, rSub, rSup, hm, tendsto_sqrtLogWindow_atTop, hrSub_ge2, hrSup_ge2,
    ?_, ?_, hrSub_bound, hrSup_bound,
    tendsto_rainbowStackingProb_zero hm tendsto_sqrtLogWindow_atTop hrSub_bound,
    tendsto_rainbowStackingProb_one hm tendsto_sqrtLogWindow_atTop hrSup_bound⟩
  · filter_upwards [eventually_ge_atTop 2, hrSub_ge2] with n hn2 hr2
    exact nontrivial_edgeColoring_of_two_le (by decide) hn2 hr2
  · filter_upwards [eventually_ge_atTop 2, hrSup_ge2] with n hn2 hr2
    exact nontrivial_edgeColoring_of_two_le (by decide) hn2 hr2

end NonVacuity

end Papers.arxiv_2606_31376

end
