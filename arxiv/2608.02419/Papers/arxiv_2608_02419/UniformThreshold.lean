module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanay Kumar Karmakar, Durga Charan Dalal,
   "Generalised projective integration scheme in equation-free multiscale modelling",
   arXiv:2608.02419, https://arxiv.org/abs/2608.02419. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02419.UniformSplitting

/-!
# Critical Uniform Extrapolation Threshold `R_critical` and Interval Splitting

Formalization of the finite-`M` splitting threshold and Case I positive-root analysis in
`GPI_Scheme.tex`: exact critical peak magnitude at `uniformCritRho`,
existence and uniqueness of `uniformRCrit`, transition of `uniformRealStabilityRegion` from a
single closed interval `[ρ_neg, 1]` to two disjoint intervals `[ρ_neg, ρ_a] ∪ [ρ_b, 1]` at
`R_critical`, and the sharp positive-root classification for even `l` with counterexamples to the
omitted `ρ = 1` root.

## Main declarations

  - `abs_uniformMacroAmp_critRho`, `abs_uniformMacroAmp_critRho_eq_one_iff`,
    `strictMonoOn_abs_uniformMacroAmp_critRho`, `existsUnique_uniformRCrit`, `uniformRCrit`,
    `uniformRCrit_cmp_iff`: critical peak magnitude and unique splitting threshold `R_critical`.
  - `uniformRealStabilityRegion_eq_Icc_of_le`, `isConnected_uniformRealStabilityRegion_of_le`,
    `uniformRealStabilityRegion_eq_union_Icc_of_gt`,
    `not_isPreconnected_uniformRealStabilityRegion_of_gt`: topological transition from one to
    two closed intervals across `R_critical`.
  - `caseI_positive_root_classification_repaired`,
    `caseI_below_crit_positive_root_counterexample`,
    `caseI_above_crit_three_positive_roots_counterexample`: Case I positive-root repair and
    disproof witnesses at `l = 2, M = 2`.

## Source correspondence

- `GPI_Scheme.tex`:
  - `\label{eqn:Stability_Uniform_Root_Finding_Equations_LR1_Tangents}`--
    `\label{eqn:M_gamma_k}` and Case I root-count discussion.

## Formalization Notes

- In `\label{subsubsec:Uni_R_nm}` (Case I, `l_n` even), the text notes `ρ = 1` is a root of
  `\eqref{eqn:Stability_Uniform_Root_Finding_Equations_LR1}` for all `R^n > 0` and later writes
  `0` positive roots for `R < R_critical` and `2` for `R > R_critical`; those counts apply on
  `(0, R / (R + 1))`, while on `(0, ∞)` Case I has `1` root for `R < R_critical`, `2` at
  `R = R_critical`, and `3` for `R > R_critical`. Formalized in
  `caseI_positive_root_classification_repaired` and the `l = 2, M = 2` counterexamples below.
-/

@[expose] public section

namespace Papers.arxiv_2608_02419

/-! ### Tangency, Unique `R_critical`, and Stability Interval Splitting -/

section CriticalRAndIntervalSplitting

/-- Closed-form peak magnitude at `uniformCritRho l M R`. -/
theorem abs_uniformMacroAmp_critRho (l M : ℕ) {R : ℝ} (hR : 0 ≤ R) (hlM : 1 ≤ l + M) :
    |uniformMacroAmp l M R (uniformCritRho l M R)| =
      ((l : ℝ) * R / ((M : ℝ) + l)) ^ l *
        ((M : ℝ) * R / (((M : ℝ) + l) * (R + 1))) ^ M := by
  have hMl : (M : ℝ) + l ≠ 0 := by
    have : 0 < M + l := by omega
    have : (0 : ℝ) < (M : ℝ) + l := by exact_mod_cast this
    exact this.ne'
  have hR1 : R + 1 ≠ 0 := by linarith
  have hlin : (R + 1) * uniformCritRho l M R - R = -((l : ℝ) * R / ((M : ℝ) + l)) := by
    rw [uniformCritRho_apply]; field_simp [hMl, hR1]; ring
  have hrho : uniformCritRho l M R = (M : ℝ) * R / (((M : ℝ) + l) * (R + 1)) := by
    rw [uniformCritRho_apply]; field_simp [hMl, hR1]
  rw [uniformMacroAmp_apply, hlin, hrho, abs_mul, abs_pow, abs_pow, abs_neg,
    abs_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg l) hR) (by linarith)),
    abs_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg M) hR) (by positivity))]

/-- Algebraic identity connecting the peak magnitude at `uniformCritRho` to `(1 + 1 / R) ^ M`. -/
theorem abs_uniformMacroAmp_critRho_mul_pow (l M : ℕ) {R : ℝ} (hR : 0 < R) :
    |uniformMacroAmp l M R (uniformCritRho l M R)| * (1 + 1 / R) ^ M =
      (l : ℝ) ^ l * (R / ((M : ℝ) + l)) ^ l * ((M : ℝ) / ((M : ℝ) + l)) ^ M := by
  rcases eq_or_ne (l + M) 0 with h0 | hne
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h0; simp [uniformMacroAmp_apply]
  · have hlM : 1 ≤ l + M := Nat.one_le_iff_ne_zero.mpr hne
    have hMl : (M : ℝ) + l ≠ 0 := by
      have : 0 < M + l := by omega
      have : (0 : ℝ) < (M : ℝ) + l := by exact_mod_cast this
      exact this.ne'
    have hR1 : R + 1 ≠ 0 := by linarith
    rw [abs_uniformMacroAmp_critRho l M hR.le hlM, mul_assoc, ← mul_pow,
      show ((l : ℝ) * R / ((M : ℝ) + l)) ^ l = (l : ℝ) ^ l * (R / ((M : ℝ) + l)) ^ l by
        rw [mul_div_assoc, mul_pow],
      show (M : ℝ) * R / (((M : ℝ) + l) * (R + 1)) * (1 + 1 / R) = (M : ℝ) / ((M : ℝ) + l) by
        field_simp [hMl, hR1, hR.ne']]

/-- Tangency condition at `uniformCritRho` is equivalent to
`(1 + 1 / R) ^ M = l ^ l * (R / (M + l)) ^ l * (M / (M + l)) ^ M`. -/
theorem abs_uniformMacroAmp_critRho_eq_one_iff (l M : ℕ) {R : ℝ} (hR : 0 < R) :
    |uniformMacroAmp l M R (uniformCritRho l M R)| = 1 ↔
      (1 + 1 / R) ^ M =
        (l : ℝ) ^ l * (R / ((M : ℝ) + l)) ^ l * ((M : ℝ) / ((M : ℝ) + l)) ^ M := by
  have hpow : (1 + 1 / R) ^ M ≠ 0 := by positivity
  rw [← abs_uniformMacroAmp_critRho_mul_pow l M hR]
  exact ⟨fun h ↦ by rw [h, one_mul], fun h ↦ mul_right_cancel₀ hpow (by rw [← h, one_mul])⟩

/-- Strict monotonicity of the critical peak magnitude as a function of `R ≥ 0`. -/
theorem strictMonoOn_abs_uniformMacroAmp_critRho {l M : ℕ} (hl : 1 ≤ l) (hM : 1 ≤ M) :
    StrictMonoOn (fun R : ℝ ↦ |uniformMacroAmp l M R (uniformCritRho l M R)|) (Set.Ici 0) := by
  have hlM : 1 ≤ l + M := Nat.le_add_right_of_le hl
  have hMl_pos : (0 : ℝ) < (M : ℝ) + l := by
    have : 0 < M + l := by omega
    exact_mod_cast this
  intro R₁ hR₁ R₂ hR₂ hlt
  rw [Set.mem_Ici] at hR₁ hR₂
  dsimp only
  rw [abs_uniformMacroAmp_critRho l M hR₁ hlM, abs_uniformMacroAmp_critRho l M hR₂ hlM]
  have h1 : ((l : ℝ) * R₁ / ((M : ℝ) + l)) ^ l < ((l : ℝ) * R₂ / ((M : ℝ) + l)) ^ l :=
    pow_lt_pow_left₀ (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt (Nat.cast_pos.mpr hl))
      hMl_pos) (by positivity) (Nat.pos_iff_ne_zero.mp hl)
  have h2 : ((M : ℝ) * R₁ / (((M : ℝ) + l) * (R₁ + 1))) ^ M <
      ((M : ℝ) * R₂ / (((M : ℝ) + l) * (R₂ + 1))) ^ M := by
    refine pow_lt_pow_left₀ ?_ (by positivity) (Nat.pos_iff_ne_zero.mp hM)
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos (Nat.cast_pos.mpr hM : (0 : ℝ) < M) hMl_pos]
  exact mul_lt_mul' h1.le h2 (by positivity) (pow_pos (div_pos
    (mul_pos (Nat.cast_pos.mpr hl) (lt_of_le_of_lt hR₁ hlt)) hMl_pos) l)

/-- Existence and uniqueness of `R_critical > 0` where the critical peak magnitude equals `1`. -/
theorem existsUnique_uniformRCrit {l M : ℕ} (hl : 1 ≤ l) (hM : 1 ≤ M) :
    ∃! R : ℝ, 0 < R ∧ |uniformMacroAmp l M R (uniformCritRho l M R)| = 1 := by
  let P : ℝ → ℝ := fun R ↦ |uniformMacroAmp l M R (uniformCritRho l M R)|
  have hlM : 1 ≤ l + M := Nat.le_add_right_of_le hl
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hMl_pos : (0 : ℝ) < (M : ℝ) + l := by linarith
  have hP0 : P 0 = 0 := by
    simp [P, zero_pow (Nat.pos_iff_ne_zero.mp hl)]
  let B : ℝ := (2 * (((M : ℝ) + l) / (M : ℝ))) ^ M
  let R_hi : ℝ := max 1 (((M : ℝ) + l) / l * (B + 1))
  have hR_hi_ge1 : 1 ≤ R_hi := le_max_left _ _
  have hR_hi_pos : 0 < R_hi := by linarith
  have hP_hi : 1 < P R_hi := by
    rw [show P R_hi = |uniformMacroAmp l M R_hi (uniformCritRho l M R_hi)| from rfl,
      abs_uniformMacroAmp_critRho l M hR_hi_pos.le hlM]
    have hbase1 : B + 1 ≤ (l : ℝ) * R_hi / ((M : ℝ) + l) := by
      rw [le_div_iff₀ hMl_pos]
      calc (B + 1) * ((M : ℝ) + l) = (l : ℝ) * (((M : ℝ) + l) / l * (B + 1)) := by
            field_simp [hl_pos.ne']
        _ ≤ (l : ℝ) * R_hi := mul_le_mul_of_nonneg_left (le_max_right _ _) hl_pos.le
    have hB_pos : 0 < B := by positivity
    have hfac1 : B + 1 ≤ ((l : ℝ) * R_hi / ((M : ℝ) + l)) ^ l :=
      calc B + 1 ≤ ((l : ℝ) * R_hi / ((M : ℝ) + l)) ^ 1 := by simpa using hbase1
        _ ≤ ((l : ℝ) * R_hi / ((M : ℝ) + l)) ^ l :=
            pow_le_pow_right₀ (by linarith) hl
    have hhalf : (1 : ℝ) / 2 ≤ R_hi / (R_hi + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have hbase2 : (2 * (((M : ℝ) + l) / (M : ℝ)))⁻¹ ≤
        (M : ℝ) * R_hi / (((M : ℝ) + l) * (R_hi + 1)) := by
      rw [show (2 * (((M : ℝ) + l) / (M : ℝ)))⁻¹ = (M : ℝ) / ((M : ℝ) + l) * (1 / 2) by
        field_simp [hM_pos.ne', hMl_pos.ne']]
      calc (M : ℝ) / ((M : ℝ) + l) * (1 / 2)
          ≤ (M : ℝ) / ((M : ℝ) + l) * (R_hi / (R_hi + 1)) :=
            mul_le_mul_of_nonneg_left hhalf (by positivity)
        _ = (M : ℝ) * R_hi / (((M : ℝ) + l) * (R_hi + 1)) := by rw [div_mul_div_comm]
    have hfac2 : B⁻¹ ≤ ((M : ℝ) * R_hi / (((M : ℝ) + l) * (R_hi + 1))) ^ M := by
      have hBinv : B⁻¹ = ((2 * (((M : ℝ) + l) / (M : ℝ)))⁻¹) ^ M := by
        dsimp only [B]; rw [inv_pow]
      rw [hBinv]
      exact pow_le_pow_left₀ (by positivity) hbase2 M
    have hprod_gt : 1 < (B + 1) * B⁻¹ := by
      rw [add_mul, mul_inv_cancel₀ hB_pos.ne']; linarith [inv_pos.mpr hB_pos]
    exact lt_of_lt_of_le hprod_gt (mul_le_mul hfac1 hfac2 (by positivity) (by positivity))
  have hcont : ContinuousOn P (Set.Icc 0 R_hi) := by
    refine ContinuousOn.congr ?_ fun R hR ↦ abs_uniformMacroAmp_critRho l M hR.1 hlM
    exact ContinuousOn.mul (by fun_prop) (ContinuousOn.pow
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun R hR ↦
        mul_ne_zero hMl_pos.ne' (by linarith [hR.1])) M)
  obtain ⟨Rc, hRc_mem, hRc_eq⟩ := intermediate_value_Icc hR_hi_pos.le hcont
    (⟨by rw [hP0]; norm_num, hP_hi.le⟩ : (1 : ℝ) ∈ Set.Icc _ _)
  have hRc_pos : 0 < Rc := lt_of_le_of_ne hRc_mem.1 fun h ↦ by
    rw [← h, hP0] at hRc_eq; exact zero_ne_one hRc_eq
  exact ⟨Rc, ⟨hRc_pos, hRc_eq⟩, fun R ⟨hR_pos, hR_eq⟩ ↦
    (strictMonoOn_abs_uniformMacroAmp_critRho hl hM).injOn hR_pos.le hRc_pos.le
      (hR_eq.trans hRc_eq.symm)⟩

/-- Unique critical extrapolation ratio `R_critical > 0` for `1 ≤ l` and `1 ≤ M` (and `0`
otherwise). -/
noncomputable def uniformRCrit (l M : ℕ) : ℝ :=
  if h : 1 ≤ l ∧ 1 ≤ M then Classical.choose (existsUnique_uniformRCrit h.1 h.2).exists else 0

/-- Positivity `0 < uniformRCrit l M` for `1 ≤ l` and `1 ≤ M`. -/
theorem uniformRCrit_pos {l M : ℕ} (hl : 1 ≤ l) (hM : 1 ≤ M) : 0 < uniformRCrit l M := by
  simp only [uniformRCrit, hl, hM, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_uniformRCrit hl hM).exists).1

/-- Peak equation `|uniformMacroAmp l M (uniformRCrit l M) (uniformCritRho ...)| = 1`. -/
theorem uniformRCrit_spec {l M : ℕ} (hl : 1 ≤ l) (hM : 1 ≤ M) :
    |uniformMacroAmp l M (uniformRCrit l M) (uniformCritRho l M (uniformRCrit l M))| = 1 := by
  simp only [uniformRCrit, hl, hM, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_uniformRCrit hl hM).exists).2

/-- Uniqueness of `uniformRCrit l M` among `R > 0` solving the peak tangency equation. -/
theorem uniformRCrit_unique {l M : ℕ} (hl : 1 ≤ l) (hM : 1 ≤ M) {R : ℝ} (hR : 0 < R)
    (heq : |uniformMacroAmp l M R (uniformCritRho l M R)| = 1) : R = uniformRCrit l M :=
  (existsUnique_uniformRCrit hl hM).unique ⟨hR, heq⟩
    ⟨uniformRCrit_pos hl hM, uniformRCrit_spec hl hM⟩

/-- Comparison of `R > 0` with `uniformRCrit l M` via the peak magnitude at `uniformCritRho`. -/
theorem uniformRCrit_cmp_iff {l M : ℕ} (hl : 1 ≤ l) (hM : 1 ≤ M) {R : ℝ} (hR : 0 < R) :
    (R < uniformRCrit l M ↔ |uniformMacroAmp l M R (uniformCritRho l M R)| < 1) ∧
    (R = uniformRCrit l M ↔ |uniformMacroAmp l M R (uniformCritRho l M R)| = 1) ∧
    (uniformRCrit l M < R ↔ 1 < |uniformMacroAmp l M R (uniformCritRho l M R)|) := by
  have hmono := strictMonoOn_abs_uniformMacroAmp_critRho hl hM
  have hpos := uniformRCrit_pos hl hM
  have hspec := uniformRCrit_spec hl hM
  refine ⟨⟨fun h ↦ hspec ▸ hmono hR.le hpos.le h, fun h ↦ not_le.mp fun hle ↦
      by linarith [hmono.monotoneOn hpos.le hR.le hle]⟩,
    ⟨fun h ↦ h ▸ hspec, uniformRCrit_unique hl hM hR⟩,
    ⟨fun h ↦ hspec ▸ hmono hpos.le hR.le h, fun h ↦ not_le.mp fun hle ↦
      by linarith [hmono.monotoneOn hR.le hpos.le hle]⟩⟩

private lemma stab_neg_iff {l M : ℕ} (hl : 1 ≤ l) (hM : 1 ≤ M) {R : ℝ} (hR : 0 < R)
    {ρ_neg : ℝ} (hneg : ρ_neg < 0) (habs : |uniformMacroAmp l M R ρ_neg| = 1)
    {ρ : ℝ} (hρ : ρ ≤ 0) :
    |uniformMacroAmp l M R ρ| ≤ 1 ↔ ρ_neg ≤ ρ := by
  have hanti := strictAntiOn_abs_uniformMacroAmp_Iic hl hM hR
  exact ⟨fun hle ↦ not_lt.mp fun hlt ↦ by linarith [hanti hρ hneg.le hlt],
    fun hle ↦ (hanti.antitoneOn hneg.le hρ hle).trans habs.le⟩

private lemma stab_right_iff {l M : ℕ} (hl : 1 ≤ l) (hM : 1 ≤ M) {R : ℝ} (hR : 0 < R)
    {ρ : ℝ} (hρ : uniformRootStar R ≤ ρ) :
    |uniformMacroAmp l M R ρ| ≤ 1 ↔ ρ ≤ 1 := by
  have hmono := strictMonoOn_uniformMacroAmp_Ici hl hM hR
  have hstar_lt := (uniformRootStar_mem_Ioo hR).2
  have hnonneg : 0 ≤ uniformMacroAmp l M R ρ := by
    have hlin : 0 ≤ (R + 1) * ρ - R := by
      have := (div_le_iff₀ (by linarith : (0 : ℝ) < R + 1)).mp hρ; linarith
    have hρ_pos : 0 ≤ ρ := ((uniformRootStar_mem_Ioo hR).1.trans_le hρ).le
    rw [uniformMacroAmp_apply]; exact mul_nonneg (pow_nonneg hlin l) (pow_nonneg hρ_pos M)
  rw [abs_of_nonneg hnonneg]
  exact ⟨fun hle ↦ not_lt.mp fun hgt ↦ by
      linarith [hmono hstar_lt.le hρ hgt, uniformMacroAmp_one l M R],
    fun hle ↦ (hmono.monotoneOn hρ hstar_lt.le hle).trans (uniformMacroAmp_one l M R).le⟩

/-- For `0 < R ≤ R_critical`, the real stability set is the single interval `[ρ_neg, 1]`. -/
theorem uniformRealStabilityRegion_eq_Icc_of_le {l M : ℕ} (hl : 1 ≤ l) (hM : 1 ≤ M) {R : ℝ}
    (hR : 0 < R) (hle : R ≤ uniformRCrit l M) :
    ∃ ρ_neg : ℝ, ρ_neg < 0 ∧ uniformRealStabilityRegion l M R = Set.Icc ρ_neg 1 := by
  obtain ⟨ρ_neg, ⟨hneg, habs⟩, _⟩ := existsUnique_neg_abs_uniformMacroAmp_eq_one hl hM hR
  have hc_mem := uniformCritRho_mem_Ioo hl hM hR
  have hc_icc : uniformCritRho l M R ∈ Set.Icc 0 (uniformRootStar R) :=
    Set.Ioo_subset_Icc_self hc_mem
  have hpeak_le : uniformSignedAmp l M R (uniformCritRho l M R) ≤ 1 := by
    rw [← abs_uniformMacroAmp_eq_signed_on_Icc hR hc_icc]
    rcases hle.eq_or_lt with rfl | hlt
    · exact (uniformRCrit_spec hl hM).le
    · exact ((uniformRCrit_cmp_iff hl hM hR).1.mp hlt).le
  have hmono := strictMonoOn_uniformSignedAmp_left hl hM hR
  have hanti := strictAntiOn_uniformSignedAmp_right hl hM hR
  refine ⟨ρ_neg, hneg, Set.ext fun ρ ↦ ?_⟩
  rw [mem_uniformRealStabilityRegion_iff, Set.mem_Icc]
  rcases le_total ρ 0 with h0 | h0
  · rw [stab_neg_iff hl hM hR hneg habs h0]
    exact ⟨fun h ↦ ⟨h, h0.trans zero_le_one⟩, fun h ↦ h.1⟩
  · rcases le_total ρ (uniformRootStar R) with hstar | hstar
    · rw [abs_uniformMacroAmp_eq_signed_on_Icc hR ⟨h0, hstar⟩]
      refine ⟨fun _ ↦ ⟨hneg.le.trans h0, hstar.trans (uniformRootStar_mem_Ioo hR).2.le⟩,
        fun _ ↦ ?_⟩
      rcases le_total ρ (uniformCritRho l M R) with h1 | h2
      · exact (hmono.monotoneOn ⟨h0, h1⟩ ⟨hc_mem.1.le, le_rfl⟩ h1).trans hpeak_le
      · exact (hanti.antitoneOn ⟨le_rfl, hc_mem.2.le⟩ ⟨h2, hstar⟩ h2).trans hpeak_le
    · rw [stab_right_iff hl hM hR hstar]
      exact ⟨fun h ↦ ⟨hneg.le.trans h0, h⟩, fun h ↦ h.2⟩

/-- For `0 < R ≤ R_critical`, the real stability region is connected. -/
theorem isConnected_uniformRealStabilityRegion_of_le {l M : ℕ} (hl : 1 ≤ l) (hM : 1 ≤ M)
    {R : ℝ} (hR : 0 < R) (hle : R ≤ uniformRCrit l M) :
    IsConnected (uniformRealStabilityRegion l M R) := by
  obtain ⟨ρ_neg, hneg, heq⟩ := uniformRealStabilityRegion_eq_Icc_of_le hl hM hR hle
  rw [heq]; exact isConnected_Icc (by linarith)

/-- For `R > R_critical`, the real stability set splits into two disjoint closed intervals
`[ρ_neg, ρ_a] ∪ [ρ_b, 1]` with `ρ_neg < 0 < ρ_a < ρ_c < ρ_b < R / (R + 1) < 1`. -/
theorem uniformRealStabilityRegion_eq_union_Icc_of_gt {l M : ℕ} (hl : 1 ≤ l) (hM : 1 ≤ M)
    {R : ℝ} (hgt : uniformRCrit l M < R) :
    ∃ ρ_neg ρ_a ρ_b : ℝ,
      ρ_neg < 0 ∧ 0 < ρ_a ∧ ρ_a < uniformCritRho l M R ∧ uniformCritRho l M R < ρ_b ∧
      ρ_b < uniformRootStar R ∧ uniformRootStar R < 1 ∧
      uniformRealStabilityRegion l M R = Set.Icc ρ_neg ρ_a ∪ Set.Icc ρ_b 1 := by
  have hR : 0 < R := (uniformRCrit_pos hl hM).trans hgt
  obtain ⟨ρ_neg, ⟨hneg, habs⟩, _⟩ := existsUnique_neg_abs_uniformMacroAmp_eq_one hl hM hR
  obtain ⟨ρ_a, ρ_b, ha_pos, ha_lt, hb_gt, hb_lt, hset⟩ :=
    (uniformLR1_interior_cases hl hM hR).2.2 ((uniformRCrit_cmp_iff hl hM hR).2.2.mp hgt)
  have hc_mem := uniformCritRho_mem_Ioo hl hM hR
  have hstar_lt := (uniformRootStar_mem_Ioo hR).2
  have hsq : (-1 : ℝ) ^ l * (-1 : ℝ) ^ l = 1 := by rw [← mul_pow]; norm_num
  have hsigned : ∀ x ∈ ({ρ_a, ρ_b} : Set ℝ), uniformSignedAmp l M R x = 1 := fun x hx ↦ by
    rw [← hset] at hx
    rw [uniformSignedAmp_eq, uniformLR1_iff.mp hx.2, hsq]
  have hsa := hsigned ρ_a (Set.mem_insert _ _)
  have hsb := hsigned ρ_b (Or.inr rfl)
  have hmono := strictMonoOn_uniformSignedAmp_left hl hM hR
  have hanti := strictAntiOn_uniformSignedAmp_right hl hM hR
  refine ⟨ρ_neg, ρ_a, ρ_b, hneg, ha_pos, ha_lt, hb_gt, hb_lt, hstar_lt, Set.ext fun ρ ↦ ?_⟩
  rw [mem_uniformRealStabilityRegion_iff, Set.mem_union, Set.mem_Icc, Set.mem_Icc]
  rcases le_total ρ 0 with h0 | h0
  · rw [stab_neg_iff hl hM hR hneg habs h0]
    exact ⟨fun h ↦ Or.inl ⟨h, h0.trans ha_pos.le⟩, by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> linarith⟩
  · rcases le_total ρ (uniformRootStar R) with hstar | hstar
    · rw [abs_uniformMacroAmp_eq_signed_on_Icc hR ⟨h0, hstar⟩]
      rcases le_total ρ (uniformCritRho l M R) with hle_c | hge_c
      · refine ⟨fun hs ↦ Or.inl ⟨hneg.le.trans h0, not_lt.mp fun hgt_a ↦ by
            linarith [hmono ⟨ha_pos.le, ha_lt.le⟩ ⟨h0, hle_c⟩ hgt_a]⟩,
          by rintro (⟨_, hle_a⟩ | ⟨hge_b, _⟩)
             · exact hsa ▸ hmono.monotoneOn ⟨h0, hle_c⟩ ⟨ha_pos.le, ha_lt.le⟩ hle_a
             · linarith⟩
      · refine ⟨fun hs ↦ Or.inr ⟨not_lt.mp fun hlt_b ↦ by
            linarith [hanti ⟨hge_c, hstar⟩ ⟨hb_gt.le, hb_lt.le⟩ hlt_b], hstar.trans hstar_lt.le⟩,
          by rintro (⟨_, hle_a⟩ | ⟨hge_b, _⟩)
             · linarith
             · exact hsb ▸ hanti.antitoneOn ⟨hb_gt.le, hb_lt.le⟩ ⟨hge_c, hstar⟩ hge_b⟩
    · rw [stab_right_iff hl hM hR hstar]
      refine ⟨fun h1 ↦ Or.inr ⟨hb_lt.le.trans hstar, h1⟩, ?_⟩
      rintro (⟨_, hle_a⟩ | ⟨_, h1⟩)
      · exact absurd (ha_lt.trans hc_mem.2) (by linarith)
      · exact h1

/-- For `R > R_critical`, the real stability region is disconnected. -/
theorem not_isPreconnected_uniformRealStabilityRegion_of_gt {l M : ℕ} (hl : 1 ≤ l)
    (hM : 1 ≤ M) {R : ℝ} (hgt : uniformRCrit l M < R) :
    ¬ IsPreconnected (uniformRealStabilityRegion l M R) := by
  obtain ⟨ρ_neg, ρ_a, ρ_b, hneg, ha_pos, ha_lt, hb_gt, hb_lt, hstar_lt, heq⟩ :=
    uniformRealStabilityRegion_eq_union_Icc_of_gt hl hM hgt
  intro hpre; rw [heq] at hpre
  have hsub : Set.Icc ρ_neg ρ_a ∪ Set.Icc ρ_b 1 ⊆
      Set.Iio (uniformCritRho l M R) ∪ Set.Ioi (uniformCritRho l M R) := by
    rintro x (hx | hx)
    · exact Or.inl (hx.2.trans_lt ha_lt)
    · exact Or.inr (hb_gt.trans_le hx.1)
  obtain ⟨x, _, hx1, hx2⟩ := hpre _ _ isOpen_Iio isOpen_Ioi hsub
    ⟨0, Or.inl ⟨hneg.le, ha_pos.le⟩, ha_pos.trans ha_lt⟩
    ⟨1, Or.inr ⟨hb_lt.le.trans hstar_lt.le, le_rfl⟩, hb_gt.trans (hb_lt.trans hstar_lt)⟩
  exact (hx1.trans hx2).false

end CriticalRAndIntervalSplitting

/-! ### Case I Positive-Root Repair and Counterexamples -/

section CaseIPositiveRoots

private lemma pos_lr1_split {l M : ℕ} (hl : 1 ≤ l) (hM : 1 ≤ M) (hel : Even l) {R : ℝ}
    (hR : 0 < R) :
    {ρ : ℝ | 0 < ρ ∧ uniformLR1 l M R ρ} =
      {ρ : ℝ | ρ ∈ Set.Ioo 0 (uniformRootStar R) ∧ uniformLR1 l M R ρ} ∪ {1} := by
  have hr := ((uniform_right_roots hl hM hR).1 hel).1
  have hstar := (not_lr_at_zero_and_star hl hM hR).2.1
  have h1 : uniformLR1 l M R 1 := by rw [uniformLR1_iff, uniformMacroAmp_one, hel.neg_one_pow]
  ext ρ; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hρ_pos, hlr1⟩
    rcases lt_trichotomy ρ (uniformRootStar R) with hlt | heq | hgt
    · exact Or.inl ⟨⟨hρ_pos, hlt⟩, hlr1⟩
    · exact absurd (heq ▸ hlr1) hstar
    · have hmem : ρ ∈ {x : ℝ | uniformRootStar R < x ∧ uniformLR1 l M R x} := ⟨hgt, hlr1⟩
      rw [hr] at hmem; exact Or.inr hmem
  · rintro (⟨⟨hρ_pos, _⟩, hlr1⟩ | rfl)
    · exact ⟨hρ_pos, hlr1⟩
    · exact ⟨one_pos, h1⟩

/-- Repaired Case I positive-root classification: for `Even l`, `1 ≤ l`, `1 ≤ M`, `0 < R`,
`LR1` has `1` positive root (`{1}`) for `R < R_critical`, `2` (`{ρ_c, 1}`) at `R = R_critical`,
and `3` (`{ρa, ρb, 1}`) for `R > R_critical`. -/
theorem caseI_positive_root_classification_repaired {l M : ℕ} (hl : 1 ≤ l) (hM : 1 ≤ M)
    (hel : Even l) {R : ℝ} (hR : 0 < R) :
    (R < uniformRCrit l M →
      {ρ : ℝ | 0 < ρ ∧ uniformLR1 l M R ρ} = {1} ∧
      {ρ : ℝ | 0 < ρ ∧ uniformLR1 l M R ρ}.ncard = 1) ∧
    (R = uniformRCrit l M →
      {ρ : ℝ | 0 < ρ ∧ uniformLR1 l M R ρ} = {uniformCritRho l M R, 1} ∧
      {ρ : ℝ | 0 < ρ ∧ uniformLR1 l M R ρ}.ncard = 2) ∧
    (uniformRCrit l M < R →
      ∃ ρa ρb : ℝ, 0 < ρa ∧ ρa < uniformCritRho l M R ∧ uniformCritRho l M R < ρb ∧
        ρb < uniformRootStar R ∧
        {ρ : ℝ | 0 < ρ ∧ uniformLR1 l M R ρ} = {ρa, ρb, 1} ∧
        {ρ : ℝ | 0 < ρ ∧ uniformLR1 l M R ρ}.ncard = 3) := by
  have hc_mem := uniformCritRho_mem_Ioo hl hM hR
  have hstar_lt := (uniformRootStar_mem_Ioo hR).2
  have hcmp := uniformRCrit_cmp_iff hl hM hR
  have hint := uniformLR1_interior_cases hl hM hR
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    have hset : {ρ : ℝ | 0 < ρ ∧ uniformLR1 l M R ρ} = {1} := by
      rw [pos_lr1_split hl hM hel hR, hint.1 (hcmp.1.mp hlt), Set.empty_union]
    exact ⟨hset, by rw [hset, Set.ncard_singleton]⟩
  · intro heq
    have hset : {ρ : ℝ | 0 < ρ ∧ uniformLR1 l M R ρ} = {uniformCritRho l M R, 1} := by
      rw [pos_lr1_split hl hM hel hR, hint.2.1 (hcmp.2.1.mp heq), Set.singleton_union]
    have hc_ne : uniformCritRho l M R ≠ 1 := (hc_mem.2.trans hstar_lt).ne
    exact ⟨hset, by
      rw [hset, Set.ncard_insert_of_notMem (Set.mem_singleton_iff.not.mpr hc_ne),
        Set.ncard_singleton]⟩
  · intro hgt
    obtain ⟨ρa, ρb, ha_pos, ha_lt, hb_gt, hb_lt, hpair⟩ := hint.2.2 (hcmp.2.2.mp hgt)
    have hset : {ρ : ℝ | 0 < ρ ∧ uniformLR1 l M R ρ} = {ρa, ρb, 1} := by
      rw [pos_lr1_split hl hM hel hR, hpair, Set.insert_union, Set.singleton_union]
    have hab : ρa ≠ ρb := (ha_lt.trans hb_gt).ne
    have ha1 : ρa ≠ 1 := ((ha_lt.trans hc_mem.2).trans hstar_lt).ne
    have hb1 : ρb ≠ 1 := (hb_lt.trans hstar_lt).ne
    have hncard : {ρ : ℝ | 0 < ρ ∧ uniformLR1 l M R ρ}.ncard = 3 := by
      rw [hset, Set.ncard_insert_of_notMem (by simp [hab, ha1]),
        Set.ncard_insert_of_notMem (by simp [hb1]), Set.ncard_singleton]
    exact ⟨ρa, ρb, ha_pos, ha_lt, hb_gt, hb_lt, hset, hncard⟩

/-- Counterexample below threshold (`l = 2, M = 2, R = 1`): `1 < R_critical`, yet `ρ = 1 > 0`
solves `LR1`, giving positive root set `{1}` of cardinality `1 ≠ 0`. -/
theorem caseI_below_crit_positive_root_counterexample :
    1 < uniformRCrit 2 2 ∧
    0 < (1 : ℝ) ∧ uniformLR1 2 2 1 1 ∧
    {ρ : ℝ | 0 < ρ ∧ uniformLR1 2 2 1 ρ} = {1} ∧
    {ρ : ℝ | 0 < ρ ∧ uniformLR1 2 2 1 ρ}.ncard = 1 := by
  have hpeak : |uniformMacroAmp 2 2 1 (uniformCritRho 2 2 1)| < 1 := by
    rw [uniformCritRho_apply, uniformMacroAmp_apply]; norm_num
  have hlt : 1 < uniformRCrit 2 2 :=
    (uniformRCrit_cmp_iff (l := 2) (M := 2) (by decide) (by decide) (R := 1) one_pos).1.mpr hpeak
  have hrep := (caseI_positive_root_classification_repaired (l := 2) (M := 2)
    (by decide) (by decide) (by decide) (R := 1) one_pos).1 hlt
  have h1 : uniformLR1 2 2 1 1 := by rw [uniformLR1_iff, uniformMacroAmp_one]; norm_num
  exact ⟨hlt, one_pos, h1, hrep.1, hrep.2⟩

/-- Counterexample above threshold (`l = 2, M = 2, R = 10`): `R_critical < 10`, and `LR1` admits
three distinct positive roots `0 < ρa < ρb < 1`. -/
theorem caseI_above_crit_three_positive_roots_counterexample :
    uniformRCrit 2 2 < 10 ∧
    ∃ ρa ρb : ℝ, 0 < ρa ∧ ρa < uniformCritRho 2 2 10 ∧ uniformCritRho 2 2 10 < ρb ∧
      ρb < uniformRootStar 10 ∧ uniformRootStar 10 < 1 ∧
      uniformLR1 2 2 10 ρa ∧ uniformLR1 2 2 10 ρb ∧ uniformLR1 2 2 10 1 ∧
      {ρ : ℝ | 0 < ρ ∧ uniformLR1 2 2 10 ρ} = {ρa, ρb, 1} ∧
      {ρ : ℝ | 0 < ρ ∧ uniformLR1 2 2 10 ρ}.ncard = 3 := by
  have hpeak : 1 < |uniformMacroAmp 2 2 10 (uniformCritRho 2 2 10)| := by
    rw [uniformCritRho_apply, uniformMacroAmp_apply]; norm_num
  have hgt : uniformRCrit 2 2 < 10 :=
    (uniformRCrit_cmp_iff (l := 2) (M := 2) (by decide) (by decide) (R := 10)
      (by norm_num)).2.2.mpr hpeak
  obtain ⟨ρa, ρb, ha_pos, ha_lt, hb_gt, hb_lt, hset, hcard⟩ :=
    (caseI_positive_root_classification_repaired (l := 2) (M := 2) (by decide) (by decide)
      (by decide) (R := 10) (by norm_num)).2.2 hgt
  have ha_lr1 : uniformLR1 2 2 10 ρa := by
    have : ρa ∈ ({ρa, ρb, 1} : Set ℝ) := Set.mem_insert _ _
    rw [← hset] at this; exact this.2
  have hb_lr1 : uniformLR1 2 2 10 ρb := by
    have : ρb ∈ ({ρa, ρb, 1} : Set ℝ) := Or.inr (Set.mem_insert _ _)
    rw [← hset] at this; exact this.2
  have h1 : uniformLR1 2 2 10 1 := by rw [uniformLR1_iff, uniformMacroAmp_one]; norm_num
  exact ⟨hgt, ρa, ρb, ha_pos, ha_lt, hb_gt, hb_lt, (uniformRootStar_mem_Ioo (by norm_num)).2,
    ha_lr1, hb_lr1, h1, hset, hcard⟩

end CaseIPositiveRoots

end Papers.arxiv_2608_02419
