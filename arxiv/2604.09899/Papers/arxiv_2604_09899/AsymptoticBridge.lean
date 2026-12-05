module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathryn E. Hare, Franklin Mendivil, "The
   attainable almost sure large dimensions", arXiv:2604.09899, https://arxiv.org/abs/2604.09899.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.PhiDimension.Basic
public import Papers.arxiv_2604_09899.Model

/-!
# Geometric and Asymptotic Bridge for Random Moran Measures

Deterministic covering, ball-mass, and word-to-ball scale bridges relating cylinder weights of a
random Moran measure $\mu_{\boldsymbol{\lambda}}$ to the upper and lower $\Phi$-dimension
predicates and SLLN limits along deterministic coding sequences.

## Main declarations

- `hasUpperPhiDimMeasure_of_word_bound`: deterministic `HasUpperPhiDimMeasure` witness from
  logarithmic word ratio inequalities along `IsLargeDimFunction Φ`.
- `hasLowerPhiDimMeasure_of_word_bound`: deterministic `HasLowerPhiDimMeasure` witness from
  logarithmic word ratio inequalities along `IsLargeDimFunction Φ`.
- `le_upperPhiDimMeasure_of_slln`: deterministic SLLN lower bound on
  `upperPhiDimMeasure Φ (moranMeasure M ω)` for any `Φ`.
- `lowerPhiDimMeasure_le_of_slln`: deterministic SLLN upper bound on
  `lowerPhiDimMeasure Φ (moranMeasure M ω)` for any `Φ`.

## Source correspondence

Formalizes the deterministic cylinder-to-ball and strong-law asymptotic reductions underlying
Section 3 (`\label{MainDimThm}`, `\label{SupThm}`, `\label{thm:G(t)=t}`) of
`RangeLargeDimFunc_arxiv.tex` (`arXiv:2604.09899v1`).
-/

public section

open scoped BigOperators ENNReal Function NNReal Topology
open Filter MeasureTheory Metric Set

namespace Papers.arxiv_2604_09899

section MoranGeometryBridge

private noncomputable def codeDiam {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜)
    (u : ℕ → 𝒜) (σ : ℕ → Fin F.K) (n : ℕ) : ℝ :=
  Metric.diam (moranInterval F u n (takeWord σ n))

private noncomputable def codeWeight {𝒜 𝒲 : Type*} [MeasurableSpace 𝒜] [MeasurableSpace 𝒲]
    (M : RandomMoranModel 𝒜 𝒲) (ω : ℕ → 𝒜 × 𝒲) (σ : ℕ → Fin M.K) (n : ℕ) : ℝ≥0∞ :=
  moranMeasure M ω (moranInterval M.toMoranIFSFamily (Prod.fst ∘ ω) n (takeWord σ n))

private lemma takeWord_congr_lt {α : Type*} {σ τ : ℕ → α} :
    ∀ {n : ℕ}, (∀ m < n, σ m = τ m) → takeWord σ n = takeWord τ n
  | 0, _ => Subsingleton.elim _ _
  | n + 1, h => by
    rw [← takeWord_snoc, ← takeWord_snoc,
      takeWord_congr_lt (fun m hm ↦ h m (Nat.lt_succ_of_lt hm)), h n (Nat.lt_succ_self n)]

private lemma codeDiam_succ {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜)
    (u : ℕ → 𝒜) (σ : ℕ → Fin F.K) (n : ℕ) :
    codeDiam F u σ (n + 1) = codeDiam F u σ n * F.ratio (u n) (σ n) := by
  rw [codeDiam, codeDiam, moranInterval_diam_eq, moranInterval_diam_eq, ← moranComp_ratio,
    ← moranComp_ratio, ← takeWord_snoc, moranComp_snoc, UnitSimilarity.comp_ratio,
    MoranIFSFamily.ratio_def]

private lemma codeDiam_eq_prod {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜)
    (u : ℕ → 𝒜) (σ : ℕ → Fin F.K) :
    ∀ n : ℕ, codeDiam F u σ n = ∏ j ∈ Finset.range n, F.ratio (u j) (σ j)
  | 0 => by rw [codeDiam, moranInterval_diam_eq]; simp
  | n + 1 => by rw [codeDiam_succ, codeDiam_eq_prod F u σ n, Finset.prod_range_succ]

private lemma codeWeight_succ {𝒜 𝒲 : Type*} [MeasurableSpace 𝒜] [MeasurableSpace 𝒲]
    (M : RandomMoranModel 𝒜 𝒲) (ω : ℕ → 𝒜 × 𝒲) (σ : ℕ → Fin M.K) (n : ℕ) :
    codeWeight M ω σ (n + 1) = codeWeight M ω σ n * ENNReal.ofReal (M.weight (ω n).2 (σ n)) := by
  rw [codeWeight, codeWeight, moranMeasure_moranInterval, moranMeasure_moranInterval,
    Fin.prod_univ_castSucc]
  have hlast : takeWord σ (n + 1) (Fin.last n) = σ n := by
    rw [← takeWord_snoc, snocWord_last]
  have hinit : ∀ k : Fin n, takeWord σ (n + 1) k.castSucc = takeWord σ n k := fun k ↦
    congrFun (takeWord_succ_init σ n) k
  simp_rw [hlast, hinit]; rfl

private lemma codeWeight_eq_prod {𝒜 𝒲 : Type*} [MeasurableSpace 𝒜] [MeasurableSpace 𝒲]
    (M : RandomMoranModel 𝒜 𝒲) (ω : ℕ → 𝒜 × 𝒲) (σ : ℕ → Fin M.K) :
    ∀ n : ℕ, codeWeight M ω σ n = ∏ j ∈ Finset.range n, ENNReal.ofReal (M.weight (ω j).2 (σ j))
  | 0 => by rw [codeWeight, moranMeasure_moranInterval]; simp
  | n + 1 => by rw [codeWeight_succ, codeWeight_eq_prod M ω σ n, Finset.prod_range_succ]

private lemma codeDiam_zero {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜)
    (u : ℕ → 𝒜) (σ : ℕ → Fin F.K) : codeDiam F u σ 0 = 1 := by
  rw [codeDiam_eq_prod]; simp

private lemma codeDiam_add {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜)
    (u : ℕ → 𝒜) (σ : ℕ → Fin F.K) (N k : ℕ) :
    codeDiam F u σ (N + k) =
      codeDiam F u σ N * ∏ j ∈ Finset.range k, F.ratio (u (N + j)) (σ (N + j)) := by
  rw [codeDiam_eq_prod, Finset.prod_range_add, ← codeDiam_eq_prod]

private lemma codeWeight_add {𝒜 𝒲 : Type*} [MeasurableSpace 𝒜] [MeasurableSpace 𝒲]
    (M : RandomMoranModel 𝒜 𝒲) (ω : ℕ → 𝒜 × 𝒲) (σ : ℕ → Fin M.K) (N k : ℕ) :
    codeWeight M ω σ (N + k) =
      codeWeight M ω σ N *
        ∏ j ∈ Finset.range k, ENNReal.ofReal (M.weight (ω (N + j)).2 (σ (N + j))) := by
  rw [codeWeight_eq_prod, Finset.prod_range_add, ← codeWeight_eq_prod]

private lemma codeDiam_pos {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜)
    (u : ℕ → 𝒜) (σ : ℕ → Fin F.K) (n : ℕ) : 0 < codeDiam F u σ n := by
  rw [codeDiam_eq_prod]; exact Finset.prod_pos fun j _ ↦ F.ratio_pos (u j) (σ j)

private lemma pow_A_le_codeDiam {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜)
    (u : ℕ → 𝒜) (σ : ℕ → Fin F.K) (n : ℕ) : F.A ^ n ≤ codeDiam F u σ n := by
  rw [codeDiam, moranInterval_diam_eq, ← moranComp_ratio]
  exact pow_A_le_moranComp_ratio F u n (takeWord σ n)

private lemma codeDiam_le_pow_B {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜)
    (u : ℕ → 𝒜) (σ : ℕ → Fin F.K) (n : ℕ) : codeDiam F u σ n ≤ F.B ^ n := by
  rw [codeDiam, moranInterval_diam_eq, ← moranComp_ratio]
  exact moranComp_ratio_le_pow_B F u n (takeWord σ n)

private lemma codeDiam_anti {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜)
    (u : ℕ → 𝒜) (σ : ℕ → Fin F.K) {m n : ℕ} (hmn : m ≤ n) :
    codeDiam F u σ n ≤ codeDiam F u σ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [codeDiam_add]
  have hle : ∏ j ∈ Finset.range k, F.ratio (u (m + j)) (σ (m + j)) ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ ↦ (F.ratio_pos _ _).le) fun j _ ↦ (F.ratio_lt_one _ _).le
  exact (mul_le_mul_of_nonneg_left hle (codeDiam_pos F u σ m).le).trans_eq (mul_one _)

private lemma tendsto_codeDiam_zero {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜)
    (u : ℕ → 𝒜) (σ : ℕ → Fin F.K) : Tendsto (codeDiam F u σ) atTop (𝓝 0) :=
  squeeze_zero (fun n ↦ (codeDiam_pos F u σ n).le) (codeDiam_le_pow_B F u σ)
    (tendsto_pow_atTop_nhds_zero_of_lt_one F.B_pos.le F.B_lt_one)

private lemma codeWeight_le_moranMeasure_ball {𝒜 𝒲 : Type*} [MeasurableSpace 𝒜]
    [MeasurableSpace 𝒲] (M : RandomMoranModel 𝒜 𝒲) (ω : ℕ → 𝒜 × 𝒲) (σ : ℕ → Fin M.K)
    {n : ℕ} {r : ℝ} (hr : codeDiam M.toMoranIFSFamily (Prod.fst ∘ ω) σ n < r) :
    codeWeight M ω σ n ≤
      moranMeasure M ω (Metric.ball (moranCode M.toMoranIFSFamily (Prod.fst ∘ ω) σ) r) :=
  measure_mono fun _ hy ↦ Metric.mem_ball.mpr <|
    (Metric.dist_le_diam_of_mem
      (moranInterval_compact M.toMoranIFSFamily (Prod.fst ∘ ω) n (takeWord σ n)).isBounded
      hy (moranCode_mem_moranInterval M.toMoranIFSFamily (Prod.fst ∘ ω) σ n)).trans_lt hr

private lemma dist_moranCode_ge_of_takeWord_ne {𝒜 : Type*} [MeasurableSpace 𝒜]
    (F : MoranIFSFamily 𝒜) (u : ℕ → 𝒜) {σ τ : ℕ → Fin F.K} {n : ℕ}
    (hne : takeWord σ n ≠ takeWord τ n) :
    ∃ m < n, F.τ * codeDiam F u σ m ≤ dist (moranCode F u σ) (moranCode F u τ) := by
  classical
  have hex : ∃ m : ℕ, m < n ∧ σ m ≠ τ m := by
    by_contra h; push Not at h; exact hne (takeWord_congr_lt h)
  let m : ℕ := Nat.find hex
  rcases Nat.find_spec hex with ⟨hm_lt, hm_ne⟩
  have hpre : takeWord σ m = takeWord τ m := takeWord_congr_lt fun j hj ↦ by
    by_contra hj_ne; exact Nat.find_min hex hj ⟨lt_trans hj hm_lt, hj_ne⟩
  have hx : moranCode F u σ ∈ moranInterval F u (m + 1) (snocWord (takeWord σ m) (σ m)) := by
    rw [takeWord_snoc]; exact moranCode_mem_moranInterval F u σ (m + 1)
  have hy : moranCode F u τ ∈ moranInterval F u (m + 1) (snocWord (takeWord σ m) (τ m)) := by
    rw [hpre, takeWord_snoc]; exact moranCode_mem_moranInterval F u τ (m + 1)
  exact ⟨m, hm_lt, moranInterval_sibling_sep F u m (takeWord σ m) hm_ne hx hy⟩

private lemma moranMeasure_ball_le_codeWeight_of_pred {𝒜 𝒲 : Type*} [MeasurableSpace 𝒜]
    [MeasurableSpace 𝒲] (M : RandomMoranModel 𝒜 𝒲) (ω : ℕ → 𝒜 × 𝒲) (σ : ℕ → Fin M.K)
    {n : ℕ} {r : ℝ} (hn : 1 ≤ n)
    (hr : r ≤ M.τ * codeDiam M.toMoranIFSFamily (Prod.fst ∘ ω) σ (n - 1)) :
    moranMeasure M ω (Metric.ball (moranCode M.toMoranIFSFamily (Prod.fst ∘ ω) σ) r) ≤
      codeWeight M ω σ n := by
  let F := M.toMoranIFSFamily
  let u := Prod.fst ∘ ω
  have hsub : Metric.ball (moranCode F u σ) r ∩ moranSet F u ⊆
      moranInterval F u n (takeWord σ n) := by
    rintro y ⟨hy_ball, hy_set⟩
    rw [← range_moranCode_eq_moranSet] at hy_set
    rcases hy_set with ⟨τ, rfl⟩
    by_contra hnot
    have hne : takeWord σ n ≠ takeWord τ n := fun heq ↦
      hnot (heq ▸ moranCode_mem_moranInterval F u τ n)
    rcases dist_moranCode_ge_of_takeWord_ne F u hne with ⟨m, hm_lt, hdist⟩
    have hdiam_le : codeDiam F u σ (n - 1) ≤ codeDiam F u σ m := codeDiam_anti F u σ (by omega)
    have hlt : dist (moranCode F u σ) (moranCode F u τ) < r := by
      rw [dist_comm]; exact Metric.mem_ball.mp hy_ball
    linarith [mul_le_mul_of_nonneg_left hdiam_le M.τ_pos.le]
  have hsplit : moranMeasure M ω (Metric.ball (moranCode F u σ) r) ≤
      moranMeasure M ω (Metric.ball (moranCode F u σ) r ∩ moranSet F u) +
        moranMeasure M ω (moranSet F u)ᶜ :=
    (measure_mono fun y hy ↦ by
      by_cases hys : y ∈ moranSet F u
      · exact Or.inl ⟨hy, hys⟩
      · exact Or.inr hys).trans (measure_union_le _ _)
  rw [moranMeasure_compl_moranSet, add_zero] at hsplit
  exact hsplit.trans (measure_mono hsub)

private lemma moranMeasure_ball_le_codeWeight {𝒜 𝒲 : Type*} [MeasurableSpace 𝒜]
    [MeasurableSpace 𝒲] (M : RandomMoranModel 𝒜 𝒲) (ω : ℕ → 𝒜 × 𝒲) (σ : ℕ → Fin M.K)
    {n : ℕ} {r : ℝ} (hr : r ≤ M.τ * codeDiam M.toMoranIFSFamily (Prod.fst ∘ ω) σ n) :
    moranMeasure M ω (Metric.ball (moranCode M.toMoranIFSFamily (Prod.fst ∘ ω) σ) r) ≤
      codeWeight M ω σ n := by
  rcases n with _ | n
  · rw [codeWeight_eq_prod]; simpa using prob_le_one
  · refine moranMeasure_ball_le_codeWeight_of_pred M ω σ (Nat.succ_pos n) ?_
    have hanti := codeDiam_anti M.toMoranIFSFamily (Prod.fst ∘ ω) σ (Nat.le_succ n)
    simpa only [Nat.add_sub_cancel] using hr.trans (mul_le_mul_of_nonneg_left hanti M.τ_pos.le)

/-- First level `m ≥ 1` where `c * codeDiam F u σ m < r` (for `0 < r < c`). -/
private lemma exists_scale_level {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜)
    (u : ℕ → 𝒜) (σ : ℕ → Fin F.K) {c r : ℝ} (hc : 0 < c) (hr0 : 0 < r) (hrc : r < c) :
    ∃ m : ℕ, 1 ≤ m ∧ c * codeDiam F u σ m < r ∧ r ≤ c * codeDiam F u σ (m - 1) ∧
      (F.A / c) * r ≤ codeDiam F u σ m ∧ codeDiam F u σ m < (1 / c) * r := by
  classical
  have htend : Tendsto (fun m ↦ c * codeDiam F u σ m) atTop (𝓝 0) := by
    simpa using (tendsto_codeDiam_zero F u σ).const_mul c
  have hex : ∃ m : ℕ, c * codeDiam F u σ m < r := (htend.eventually (gt_mem_nhds hr0)).exists
  let m : ℕ := Nat.find hex
  have hm_lt : c * codeDiam F u σ m < r := Nat.find_spec hex
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, codeDiam_zero, mul_one] at hm_lt; linarith
  have hpred : r ≤ c * codeDiam F u σ (m - 1) := not_lt.mp (Nat.find_min hex (by omega))
  refine ⟨m, hm_pos, hm_lt, hpred, ?_, ?_⟩
  · have hsucc : (m - 1) + 1 = m := by omega
    rw [← hsucc, codeDiam_succ]
    have h1 : r / c ≤ codeDiam F u σ (m - 1) := (div_le_iff₀ hc).mpr (by linarith)
    calc (F.A / c) * r = (r / c) * F.A := by ring
      _ ≤ codeDiam F u σ (m - 1) * F.ratio (u (m - 1)) (σ (m - 1)) :=
          mul_le_mul h1 (F.A_le_ratio _ _) F.A_pos.le (codeDiam_pos F u σ _).le
  · rw [one_div, inv_mul_eq_div, lt_div_iff₀ hc]; linarith

private lemma ennreal_mul_div_rpow_eq {C : ℝ} (hC : 0 ≤ C) {r R : ℝ≥0} (hr : 0 < r) (d : ℝ≥0) :
    ENNReal.ofReal C * ((R : ℝ≥0∞) / r) ^ (d : ℝ) =
      ENNReal.ofReal (C * ((R : ℝ) / r) ^ (d : ℝ)) := by
  rw [ENNReal.ofReal_mul hC,
    ← ENNReal.ofReal_rpow_of_nonneg (div_nonneg R.coe_nonneg r.coe_nonneg) d.coe_nonneg,
    ENNReal.ofReal_div_of_pos (NNReal.coe_pos.mpr hr), ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_coe_nnreal]

private lemma tendsto_abs_log_nhdsGT_zero :
    Tendsto (fun t : ℝ ↦ |Real.log t|) (𝓝[>] 0) atTop := by
  have hneg : Tendsto (fun t : ℝ ↦ -Real.log t) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  refine hneg.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [abs_of_neg (Real.log_neg ht.1 ht.2)]

/-- Unified asymptotic scale lemma for `IsLargeDimFunction Φ`: for sufficiently small `R > 0`,
any scale indices `N₁` and `k` matching `R` and `r ≤ R ^ (1 + Φ R)` satisfy `N_min ≤ N₁`,
`R ^ (1 + Φ R) < c₀ * R`, and `M₀ * log (N₁ + 2) ≤ k`. -/
private lemma exists_largeDimFunction_scale_threshold {𝒜 : Type*} [MeasurableSpace 𝒜]
    (F : MoranIFSFamily 𝒜) {Φ : ℝ → ℝ} (hΦ : IsLargeDimFunction Φ)
    {c₀ c₁ c₂ c₃ c₄ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hc₄ : 0 < c₄) {M₀ : ℝ} (hM₀ : 0 < M₀) (N_min : ℕ) :
    ∃ δ > 0, δ ≤ min c₁ 1 ∧ ∀ ⦃R : ℝ⦄, 0 < R → R < δ →
      R ^ (1 + Φ R) < c₀ * R ∧
      ∀ ⦃r : ℝ⦄, 0 < r → r ≤ R ^ (1 + Φ R) →
      ∀ ⦃N₁ k : ℕ⦄, c₂ * R ≤ F.B ^ N₁ → F.A ^ N₁ ≤ c₃ * R →
        (c₂ / c₄) * (R / r) ≤ (F.A ^ k)⁻¹ →
          N_min ≤ N₁ ∧ M₀ * Real.log ((N₁ : ℝ) + 2) ≤ (k : ℝ) := by
  have hlogA_pos : 0 < -Real.log F.A := neg_pos.mpr F.log_A_neg
  have hlogB_pos : 0 < -Real.log F.B := neg_pos.mpr F.log_B_neg
  let C_B : ℝ := 2 / (-Real.log F.B) + 2
  have hCB_pos : 1 < C_B := by dsimp [C_B]; linarith [div_pos zero_lt_two hlogB_pos]
  let K_scale : ℝ :=
    max (|Real.log c₀| + 1) (2 * M₀ * (-Real.log F.A) + 2 * |Real.log (c₂ / c₄)| + 1)
  let L_min : ℝ := max (max 2 (Real.exp (max 1 (Real.log C_B))))
    (max ((N_min : ℝ) * (-Real.log F.A) + |Real.log c₃| + 1) (|Real.log c₂| + 1))
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t < min c₁ 1 ∧ L_min ≤ |Real.log t| ∧
      K_scale ≤ Φ t * |Real.log t| / Real.log |Real.log t| := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hc₁ zero_lt_one),
      tendsto_abs_log_nhdsGT_zero.eventually (eventually_ge_atTop L_min),
      hΦ.2.eventually (eventually_ge_atTop K_scale)] with t ht1 ht2 ht3
    exact ⟨ht1.2, ht2, ht3⟩
  rcases mem_nhdsGT_iff_exists_Ioc_subset.mp hev with ⟨δ₀, hδ₀, hsub⟩
  let δ : ℝ := min δ₀ (min c₁ 1)
  refine ⟨δ, lt_min hδ₀ (lt_min hc₁ zero_lt_one), min_le_right _ _, fun R hR0 hRδ ↦ ?_⟩
  rcases hsub ⟨hR0, (hRδ.trans_le (min_le_left _ _)).le⟩ with ⟨hR_min, hL_le, hK_le⟩
  have habs_logR : |Real.log R| = -Real.log R :=
    abs_of_neg (Real.log_neg hR0 (hR_min.trans_le (min_le_right c₁ 1)))
  have h2_le : (2 : ℝ) ≤ |Real.log R| := ((le_max_left 2 _).trans (le_max_left _ _)).trans hL_le
  have hlog_abs_ge : max 1 (Real.log C_B) ≤ Real.log |Real.log R| :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _)
      (((le_max_right 2 _).trans (le_max_left _ _)).trans hL_le))
  have h1_le : 1 ≤ Real.log |Real.log R| := (le_max_left 1 _).trans hlog_abs_ge
  have hΦ_prod : K_scale * Real.log |Real.log R| ≤ Φ R * |Real.log R| :=
    (le_div_iff₀ (zero_lt_one.trans_le h1_le)).mp hK_le
  have hΦ_ge_c0 : |Real.log c₀| + 1 ≤ Φ R * |Real.log R| :=
    calc |Real.log c₀| + 1 ≤ (|Real.log c₀| + 1) * Real.log |Real.log R| :=
          (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left h1_le (by positivity))
      _ ≤ K_scale * Real.log |Real.log R| :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_lt_one.trans_le h1_le).le
      _ ≤ Φ R * |Real.log R| := hΦ_prod
  have hrpow_lt_c0 : R ^ (1 + Φ R) < c₀ * R := by
    rw [Real.rpow_add hR0, Real.rpow_one, mul_comm R]
    refine mul_lt_mul_of_pos_right ?_ hR0
    rw [Real.rpow_def_of_pos hR0, ← Real.exp_log hc₀, Real.exp_lt_exp,
      show Real.log R * Φ R = -(Φ R * |Real.log R|) by rw [habs_logR]; ring]
    linarith [neg_abs_le (Real.log c₀)]
  refine ⟨hrpow_lt_c0, fun r hr0 hr_le N₁ k hBN hAN hk_inv ↦ ?_⟩
  have hN_min : N_min ≤ N₁ := by
    have hlog := Real.log_le_log (pow_pos F.A_pos N₁) hAN
    rw [Real.log_pow, Real.log_mul hc₃.ne' hR0.ne'] at hlog
    have h1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hL_le
    have h2 : (N_min : ℝ) * (-Real.log F.A) < (N₁ : ℝ) * (-Real.log F.A) := by
      linarith [le_abs_self (Real.log c₃), habs_logR]
    exact Nat.le_of_lt (by exact_mod_cast (mul_lt_mul_iff_left₀ hlogA_pos).mp h2)
  have hlogN₁ : Real.log ((N₁ : ℝ) + 2) ≤ 2 * Real.log |Real.log R| := by
    have hlog := Real.log_le_log (mul_pos hc₂ hR0) hBN
    rw [Real.log_mul hc₂.ne' hR0.ne', Real.log_pow] at hlog
    have hc₂_le := ((le_max_right _ _).trans (le_max_right _ _)).trans hL_le
    have hdiv_B : (N₁ : ℝ) ≤ (2 / (-Real.log F.B)) * |Real.log R| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlogB_pos]
      linarith [neg_abs_le (Real.log c₂), habs_logR]
    have hN₁_upper : (N₁ : ℝ) + 2 ≤ C_B * |Real.log R| := by dsimp [C_B]; linarith
    have hle1 := Real.log_le_log (by positivity) hN₁_upper
    rw [Real.log_mul (by linarith) (by linarith)] at hle1
    linarith [(le_max_right 1 _).trans hlog_abs_ge]
  have hR_div_r : R ^ (-Φ R) ≤ R / r := by
    have h1 := div_le_div_of_nonneg_left hR0.le hr0 hr_le
    have h2 : R / R ^ (1 + Φ R) = R ^ (-Φ R) := by
      rw [div_eq_iff (Real.rpow_pos_of_pos hR0 _).ne', ← Real.rpow_add hR0]
      ring_nf; exact (Real.rpow_one R).symm
    rwa [h2] at h1
  have hlog_k := Real.log_le_log (mul_pos (div_pos hc₂ hc₄) (Real.rpow_pos_of_pos hR0 _))
    ((mul_le_mul_of_nonneg_left hR_div_r (div_pos hc₂ hc₄).le).trans hk_inv)
  rw [Real.log_mul (div_pos hc₂ hc₄).ne' (Real.rpow_pos_of_pos hR0 _).ne',
    Real.log_rpow hR0, Real.log_inv, Real.log_pow] at hlog_k
  have hk_mul : Φ R * |Real.log R| + Real.log (c₂ / c₄) ≤ (k : ℝ) * (-Real.log F.A) := by
    have hrew : -Φ R * Real.log R = Φ R * |Real.log R| := by rw [habs_logR]; ring
    linarith
  have hleK : 2 * M₀ * (-Real.log F.A) + 2 * |Real.log (c₂ / c₄)| ≤ K_scale := by
    have hmax := le_max_right (|Real.log c₀| + 1)
      (2 * M₀ * (-Real.log F.A) + 2 * |Real.log (c₂ / c₄)| + 1)
    linarith
  have hK2 : (2 * M₀ * (-Real.log F.A) + 2 * |Real.log (c₂ / c₄)|) * Real.log |Real.log R| ≤
      Φ R * |Real.log R| :=
    (mul_le_mul_of_nonneg_right hleK (zero_lt_one.trans_le h1_le).le).trans hΦ_prod
  refine ⟨hN_min, (mul_le_mul_iff_left₀ hlogA_pos).mp ?_⟩
  have hmid1 : M₀ * (-Real.log F.A) * Real.log ((N₁ : ℝ) + 2) ≤
      2 * M₀ * (-Real.log F.A) * Real.log |Real.log R| := by
    have : 0 ≤ M₀ * (-Real.log F.A) := mul_nonneg hM₀.le hlogA_pos.le; nlinarith
  have hmid2 : |Real.log (c₂ / c₄)| ≤ 2 * |Real.log (c₂ / c₄)| * Real.log |Real.log R| := by
    have : 0 ≤ |Real.log (c₂ / c₄)| := abs_nonneg _; nlinarith
  linarith [neg_abs_le (Real.log (c₂ / c₄))]

/-- Converts a word log-ratio bound over `[N, N + k)` into a `codeWeight`/`codeDiam` inequality. -/
private lemma codeWeight_ratio_of_log_sum {𝒜 𝒲 : Type*} [MeasurableSpace 𝒜] [MeasurableSpace 𝒲]
    (M : RandomMoranModel 𝒜 𝒲) (ω : ℕ → 𝒜 × 𝒲)
    (hpos : ∀ n (i : Fin M.K), 0 < M.weight (ω n).2 i) (σ : ℕ → Fin M.K) {ψ : ℝ} {N k : ℕ} :
    let F := M.toMoranIFSFamily
    let u := Prod.fst ∘ ω
    (ψ * (∑ j ∈ Finset.range k, Real.log (F.ratio (u (N + j)) (σ (N + j)))) -
        (∑ j ∈ Finset.range k, Real.log (M.weight (ω (N + j)).2 (σ (N + j)))) ≤ 0 →
      codeWeight M ω σ N ≤
        ENNReal.ofReal ((codeDiam F u σ N / codeDiam F u σ (N + k)) ^ ψ) *
          codeWeight M ω σ (N + k)) ∧
    ((∑ j ∈ Finset.range k, Real.log (M.weight (ω (N + j)).2 (σ (N + j)))) -
        ψ * (∑ j ∈ Finset.range k, Real.log (F.ratio (u (N + j)) (σ (N + j)))) ≤ 0 →
      ENNReal.ofReal ((codeDiam F u σ N / codeDiam F u σ (N + k)) ^ ψ) *
          codeWeight M ω σ (N + k) ≤ codeWeight M ω σ N) := by
  intro F u
  let a_prod : ℝ := ∏ j ∈ Finset.range k, F.ratio (u (N + j)) (σ (N + j))
  let p_prod : ℝ := ∏ j ∈ Finset.range k, M.weight (ω (N + j)).2 (σ (N + j))
  have ha_pos : 0 < a_prod := Finset.prod_pos fun j _ ↦ F.ratio_pos _ _
  have hp_pos : 0 < p_prod := Finset.prod_pos fun j _ ↦ hpos _ _
  have hdiv : codeDiam F u σ N / codeDiam F u σ (N + k) = a_prod⁻¹ := by
    rw [codeDiam_add, div_mul_eq_div_div, div_self (codeDiam_pos F u σ N).ne', one_div]
  have hcw : codeWeight M ω σ (N + k) = codeWeight M ω σ N * ENNReal.ofReal p_prod := by
    rw [codeWeight_add, ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (hpos _ _).le]
  have hlog_a : ∑ j ∈ Finset.range k, Real.log (F.ratio (u (N + j)) (σ (N + j))) =
      Real.log a_prod := (Real.log_prod fun j _ ↦ (F.ratio_pos _ _).ne').symm
  have hlog_p : ∑ j ∈ Finset.range k, Real.log (M.weight (ω (N + j)).2 (σ (N + j))) =
      Real.log p_prod := (Real.log_prod fun j _ ↦ (hpos _ _).ne').symm
  rw [hdiv, hcw, hlog_a, hlog_p]
  constructor
  · intro hle
    have h1 : 1 ≤ (a_prod⁻¹) ^ ψ * p_prod := by
      rw [Real.inv_rpow ha_pos.le, inv_mul_eq_div, one_le_div (Real.rpow_pos_of_pos ha_pos ψ),
        Real.rpow_def_of_pos ha_pos, ← Real.exp_log hp_pos, Real.exp_le_exp]
      linarith
    calc codeWeight M ω σ N = codeWeight M ω σ N * 1 := (mul_one _).symm
      _ ≤ codeWeight M ω σ N * ENNReal.ofReal ((a_prod⁻¹) ^ ψ * p_prod) :=
          mul_le_mul_right (ENNReal.one_le_ofReal.mpr h1) _
      _ = ENNReal.ofReal ((a_prod⁻¹) ^ ψ) * (codeWeight M ω σ N * ENNReal.ofReal p_prod) := by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr ha_pos.le) ψ)]; ring
  · intro hle
    have h1 : (a_prod⁻¹) ^ ψ * p_prod ≤ 1 := by
      rw [Real.inv_rpow ha_pos.le, inv_mul_eq_div, div_le_one (Real.rpow_pos_of_pos ha_pos ψ),
        Real.rpow_def_of_pos ha_pos, ← Real.exp_log hp_pos, Real.exp_le_exp]
      linarith
    calc ENNReal.ofReal ((a_prod⁻¹) ^ ψ) * (codeWeight M ω σ N * ENNReal.ofReal p_prod)
        = codeWeight M ω σ N * ENNReal.ofReal ((a_prod⁻¹) ^ ψ * p_prod) := by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.mpr ha_pos.le) ψ)]; ring
      _ ≤ codeWeight M ω σ N * 1 := mul_le_mul_right (ENNReal.ofReal_le_one.mpr h1) _
      _ = codeWeight M ω σ N := mul_one _

/-- Deterministic bridge for `HasUpperPhiDimMeasure` from word log-ratio inequalities. -/
theorem hasUpperPhiDimMeasure_of_word_bound {𝒜 𝒲 : Type*} [MeasurableSpace 𝒜]
    [MeasurableSpace 𝒲] (M : RandomMoranModel 𝒜 𝒲) (ω : ℕ → 𝒜 × 𝒲)
    (hpos : ∀ n (i : Fin M.K), 0 < M.weight (ω n).2 i)
    {ψ M₀ : ℝ} (hψ : 0 ≤ ψ) (hM₀ : 0 < M₀) {N_min : ℕ}
    (hword : ∀ N ≥ N_min, ∀ k : ℕ, 1 ≤ k → M₀ * Real.log ((N : ℝ) + 2) ≤ (k : ℝ) →
      ∀ σ : ℕ → Fin M.K,
        ψ * (∑ j ∈ Finset.range k,
          Real.log (M.toMoranIFSFamily.ratio (ω (N + j)).1 (σ (N + j)))) -
        (∑ j ∈ Finset.range k, Real.log (M.weight (ω (N + j)).2 (σ (N + j)))) ≤ 0)
    {Φ : ℝ → ℝ} (hΦ : IsLargeDimFunction Φ) :
    HasUpperPhiDimMeasure Φ ⟨ψ, hψ⟩ (moranMeasure M ω) := by
  let F := M.toMoranIFSFamily; let u := Prod.fst ∘ ω
  rcases exists_largeDimFunction_scale_threshold F hΦ (div_pos M.A_pos M.τ_pos) M.τ_pos
    (div_pos M.A_pos M.τ_pos) (div_pos one_pos M.τ_pos) one_pos hM₀ N_min with
    ⟨δ, hδ_pos, hδ_le, hscale⟩
  have hc_pos : 0 < 1 / (M.τ * M.A) := div_pos one_pos (mul_pos M.τ_pos M.A_pos)
  let C₂ : ℝ := (1 / (M.τ * M.A)) ^ ψ
  refine ⟨δ, hδ_pos, C₂, Real.rpow_pos_of_pos hc_pos ψ, fun x hx r R hr hR hrR hR_min ↦ ?_⟩
  rw [support_moranMeasure_eq_moranSet M ω hpos, ← range_moranCode_eq_moranSet] at hx
  rcases hx with ⟨σ, rfl⟩
  have hR_lt_δ : (R : ℝ) < δ := hR_min.trans_le (min_le_left δ 1)
  have hR0 : (0 : ℝ) < R := NNReal.coe_pos.mpr hR; have hr0 : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
  rcases exists_scale_level F u σ M.τ_pos hR0
    ((hR_lt_δ.trans_le hδ_le).trans_le (min_le_left M.τ 1)) with
    ⟨N₁, hN₁_pos, _, hN₀_ge, hLN₁_ge, hLN₁_lt⟩
  rcases hscale hR0 hR_lt_δ with ⟨hrpow_lt, hscale_k⟩
  have hr_lt_LN₁ : (r : ℝ) < codeDiam F u σ N₁ := (hrR.trans_lt hrpow_lt).trans_le hLN₁_ge
  have hr_lt_1 : (r : ℝ) < 1 := hr_lt_LN₁.trans_le (by
    simpa [codeDiam_zero] using codeDiam_anti F u σ (Nat.zero_le N₁))
  rcases exists_scale_level F u σ one_pos hr0 hr_lt_1 with ⟨n, _, hn_lt', _, hLn_ge', _⟩
  have hn_lt : codeDiam F u σ n < r := by simpa using hn_lt'
  have hLn_ge : M.A * r ≤ codeDiam F u σ n := by simpa using hLn_ge'
  have hN₁_lt_n : N₁ < n := by by_contra h; push Not at h; linarith [codeDiam_anti F u σ h]
  let k : ℕ := n - N₁
  have hn_eq : N₁ + k = n := by omega
  have ha_ge : F.A ^ k ≤ ∏ j ∈ Finset.range k, F.ratio (u (N₁ + j)) (σ (N₁ + j)) := by
    calc F.A ^ k = ∏ _j ∈ Finset.range k, F.A := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ M.A_pos.le) fun j _ ↦ F.A_le_ratio _ _
  have hdiam_div : codeDiam F u σ N₁ / codeDiam F u σ n =
      (∏ j ∈ Finset.range k, F.ratio (u (N₁ + j)) (σ (N₁ + j)))⁻¹ := by
    rw [← hn_eq, codeDiam_add, div_mul_eq_div_div, div_self (codeDiam_pos F u σ N₁).ne', one_div]
  have hk_inv : ((M.A / M.τ) / 1) * ((R : ℝ) / r) ≤ (F.A ^ k)⁻¹ := by
    calc ((M.A / M.τ) / 1) * ((R : ℝ) / r) = ((M.A / M.τ) * R) / r := by ring
      _ ≤ codeDiam F u σ N₁ / codeDiam F u σ n :=
          div_le_div₀ (codeDiam_pos F u σ N₁).le hLN₁_ge (codeDiam_pos F u σ n) hn_lt.le
      _ ≤ (F.A ^ k)⁻¹ := hdiam_div ▸ inv_anti₀ (pow_pos M.A_pos k) ha_ge
  rcases hscale_k hr0 hrR (hLN₁_ge.trans (codeDiam_le_pow_B F u σ N₁))
    ((pow_A_le_codeDiam F u σ N₁).trans hLN₁_lt.le) hk_inv with ⟨hN_min_le, hk_log⟩
  have hcw := (codeWeight_ratio_of_log_sum M ω hpos σ).1
    (hword N₁ hN_min_le k (by omega) hk_log σ)
  rw [hn_eq] at hcw
  have hratio_le : codeDiam F u σ N₁ / codeDiam F u σ n ≤ (1 / (M.τ * M.A)) * ((R : ℝ) / r) :=
    calc codeDiam F u σ N₁ / codeDiam F u σ n
        ≤ ((1 / M.τ) * (R : ℝ)) / (M.A * r) :=
          div_le_div₀ (mul_nonneg (one_div_nonneg.mpr M.τ_pos.le) R.coe_nonneg)
            hLN₁_lt.le (mul_pos M.A_pos hr0) hLn_ge
      _ = (1 / (M.τ * M.A)) * ((R : ℝ) / r) := by ring
  have hrpow_le : (codeDiam F u σ N₁ / codeDiam F u σ n) ^ ψ ≤ C₂ * ((R : ℝ) / r) ^ ψ :=
    (Real.rpow_le_rpow (div_nonneg (codeDiam_pos F u σ N₁).le (codeDiam_pos F u σ n).le)
      hratio_le hψ).trans_eq (Real.mul_rpow hc_pos.le (div_nonneg R.coe_nonneg r.coe_nonneg))
  let d_nn : ℝ≥0 := ⟨ψ, hψ⟩
  calc moranMeasure M ω (Metric.ball (moranCode F u σ) R)
      ≤ codeWeight M ω σ N₁ := moranMeasure_ball_le_codeWeight_of_pred M ω σ hN₁_pos hN₀_ge
    _ ≤ ENNReal.ofReal ((codeDiam F u σ N₁ / codeDiam F u σ n) ^ ψ) * codeWeight M ω σ n := hcw
    _ ≤ ENNReal.ofReal (C₂ * ((R : ℝ) / r) ^ (d_nn : ℝ)) *
          moranMeasure M ω (Metric.ball (moranCode F u σ) r) :=
        mul_le_mul (ENNReal.ofReal_le_ofReal hrpow_le)
          (codeWeight_le_moranMeasure_ball M ω σ hn_lt) zero_le zero_le
    _ = ENNReal.ofReal C₂ * ((R : ℝ≥0∞) / r) ^ (d_nn : ℝ) *
          moranMeasure M ω (Metric.ball (moranCode F u σ) r) := by
        rw [← ennreal_mul_div_rpow_eq (Real.rpow_pos_of_pos hc_pos ψ).le hr d_nn]

/-- Deterministic bridge for `HasLowerPhiDimMeasure` from word log-ratio inequalities. -/
theorem hasLowerPhiDimMeasure_of_word_bound {𝒜 𝒲 : Type*} [MeasurableSpace 𝒜]
    [MeasurableSpace 𝒲] (M : RandomMoranModel 𝒜 𝒲) (ω : ℕ → 𝒜 × 𝒲)
    (hpos : ∀ n (i : Fin M.K), 0 < M.weight (ω n).2 i)
    {ψ M₀ : ℝ} (hψ : 0 ≤ ψ) (hM₀ : 0 < M₀) {N_min : ℕ}
    (hword : ∀ N ≥ N_min, ∀ k : ℕ, 1 ≤ k → M₀ * Real.log ((N : ℝ) + 2) ≤ (k : ℝ) →
      ∀ σ : ℕ → Fin M.K,
        (∑ j ∈ Finset.range k, Real.log (M.weight (ω (N + j)).2 (σ (N + j)))) -
        ψ * (∑ j ∈ Finset.range k,
          Real.log (M.toMoranIFSFamily.ratio (ω (N + j)).1 (σ (N + j)))) ≤ 0)
    {Φ : ℝ → ℝ} (hΦ : IsLargeDimFunction Φ) :
    HasLowerPhiDimMeasure Φ ⟨ψ, hψ⟩ (moranMeasure M ω) := by
  let F := M.toMoranIFSFamily; let u := Prod.fst ∘ ω
  have hsupp_eq : (moranMeasure M ω).support = moranSet F u :=
    support_moranMeasure_eq_moranSet M ω hpos
  rcases exists_largeDimFunction_scale_threshold F hΦ (mul_pos M.τ_pos M.A_pos) M.A_pos
    M.A_pos one_pos (div_pos one_pos M.τ_pos) hM₀ N_min with ⟨δ, hδ_pos, _, hscale⟩
  have hτA_pos : 0 < M.τ * M.A := mul_pos M.τ_pos M.A_pos
  let C₂ : ℝ := (M.τ * M.A) ^ ψ
  refine ⟨hsupp_eq ▸ moranSet_nonempty F u, δ, hδ_pos, C₂, Real.rpow_pos_of_pos hτA_pos ψ,
    fun x hx r R hr hR hrR hR_min ↦ ?_⟩
  rw [hsupp_eq, ← range_moranCode_eq_moranSet] at hx
  rcases hx with ⟨σ, rfl⟩
  have hR_lt_δ : (R : ℝ) < δ := hR_min.trans_le (min_le_left δ 1)
  have hR0 : (0 : ℝ) < R := NNReal.coe_pos.mpr hR; have hr0 : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
  rcases exists_scale_level F u σ one_pos hR0 (hR_min.trans_le (min_le_right δ 1)) with
    ⟨N₁, _, hN₁_lt', _, hLN₁_ge', _⟩
  have hN₁_lt : codeDiam F u σ N₁ < R := by simpa using hN₁_lt'
  have hLN₁_ge : M.A * R ≤ codeDiam F u σ N₁ := by simpa using hLN₁_ge'
  rcases hscale hR0 hR_lt_δ with ⟨hrpow_lt, hscale_k⟩
  have hr_lt_τLN₁ : (r : ℝ) < M.τ * codeDiam F u σ N₁ := by
    linarith [hrR.trans_lt hrpow_lt, mul_le_mul_of_nonneg_left hLN₁_ge M.τ_pos.le]
  have hr_lt_τ : (r : ℝ) < M.τ := hr_lt_τLN₁.trans_le (by
    simpa [codeDiam_zero] using mul_le_mul_of_nonneg_left (codeDiam_anti F u σ (Nat.zero_le N₁))
      M.τ_pos.le)
  rcases exists_scale_level F u σ M.τ_pos hr0 hr_lt_τ with ⟨n, hn_pos, hn_lt, hn_pred_ge, _, hLn_lt⟩
  have hN₁_lt_n : N₁ < n := by
    by_contra h; push Not at h
    linarith [mul_le_mul_of_nonneg_left (codeDiam_anti F u σ h) M.τ_pos.le]
  let k : ℕ := n - N₁
  have hn_eq : N₁ + k = n := by omega
  have ha_ge : F.A ^ k ≤ ∏ j ∈ Finset.range k, F.ratio (u (N₁ + j)) (σ (N₁ + j)) := by
    calc F.A ^ k = ∏ _j ∈ Finset.range k, F.A := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ M.A_pos.le) fun j _ ↦ F.A_le_ratio _ _
  have hdiam_div : codeDiam F u σ N₁ / codeDiam F u σ n =
      (∏ j ∈ Finset.range k, F.ratio (u (N₁ + j)) (σ (N₁ + j)))⁻¹ := by
    rw [← hn_eq, codeDiam_add, div_mul_eq_div_div, div_self (codeDiam_pos F u σ N₁).ne', one_div]
  have hk_inv : (M.A / (1 / M.τ)) * ((R : ℝ) / r) ≤ (F.A ^ k)⁻¹ := by
    calc (M.A / (1 / M.τ)) * ((R : ℝ) / r) = (M.A * R) / ((1 / M.τ) * r) := by ring
      _ ≤ codeDiam F u σ N₁ / codeDiam F u σ n :=
          div_le_div₀ (codeDiam_pos F u σ N₁).le hLN₁_ge (codeDiam_pos F u σ n) hLn_lt.le
      _ ≤ (F.A ^ k)⁻¹ := hdiam_div ▸ inv_anti₀ (pow_pos M.A_pos k) ha_ge
  rcases hscale_k hr0 hrR (hLN₁_ge.trans (codeDiam_le_pow_B F u σ N₁))
    (by rw [one_mul]; exact (pow_A_le_codeDiam F u σ N₁).trans hN₁_lt.le) hk_inv with
    ⟨hN_min_le, hk_log⟩
  have hcw := (codeWeight_ratio_of_log_sum M ω hpos σ).2
    (hword N₁ hN_min_le k (by omega) hk_log σ)
  rw [hn_eq] at hcw
  have hratio_ge : (M.τ * M.A) * ((R : ℝ) / r) ≤ codeDiam F u σ N₁ / codeDiam F u σ n :=
    calc (M.τ * M.A) * ((R : ℝ) / r) = (M.A * (R : ℝ)) / ((1 / M.τ) * r) := by
          field_simp [M.τ_pos.ne']
      _ ≤ codeDiam F u σ N₁ / codeDiam F u σ n :=
          div_le_div₀ (codeDiam_pos F u σ N₁).le hLN₁_ge (codeDiam_pos F u σ n) hLn_lt.le
  have hrpow_ge : C₂ * ((R : ℝ) / r) ^ ψ ≤ (codeDiam F u σ N₁ / codeDiam F u σ n) ^ ψ :=
    (Real.mul_rpow hτA_pos.le (div_nonneg R.coe_nonneg r.coe_nonneg)).symm.trans_le
      (Real.rpow_le_rpow (mul_nonneg hτA_pos.le (div_nonneg R.coe_nonneg r.coe_nonneg))
        hratio_ge hψ)
  let d_nn : ℝ≥0 := ⟨ψ, hψ⟩
  calc ENNReal.ofReal C₂ * ((R : ℝ≥0∞) / r) ^ (d_nn : ℝ) *
        moranMeasure M ω (Metric.ball (moranCode F u σ) r)
      = ENNReal.ofReal (C₂ * ((R : ℝ) / r) ^ (d_nn : ℝ)) *
          moranMeasure M ω (Metric.ball (moranCode F u σ) r) := by
        rw [ennreal_mul_div_rpow_eq (Real.rpow_pos_of_pos hτA_pos ψ).le hr d_nn]
    _ ≤ ENNReal.ofReal ((codeDiam F u σ N₁ / codeDiam F u σ n) ^ ψ) * codeWeight M ω σ n :=
        mul_le_mul (ENNReal.ofReal_le_ofReal hrpow_ge)
          (moranMeasure_ball_le_codeWeight_of_pred M ω σ hn_pos hn_pred_ge) zero_le zero_le
    _ ≤ codeWeight M ω σ N₁ := hcw
    _ ≤ moranMeasure M ω (Metric.ball (moranCode F u σ) R) :=
        codeWeight_le_moranMeasure_ball M ω σ hN₁_lt

private lemma tendsto_shifted_avg_of_cesaro {s : ℕ → ℝ} {L : ℝ}
    (hs : Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, s i) / (n : ℝ)) atTop (𝓝 L))
    {k : ℕ → ℕ} (hk : ∀ N : ℕ, N ^ 2 + 1 ≤ k N) :
    Tendsto (fun N : ℕ ↦ (∑ j ∈ Finset.range (k N), s (N + j)) / (k N : ℝ)) atTop (𝓝 L) := by
  have hs_Nk := hs.comp (tendsto_atTop_mono (fun N ↦ Nat.le_add_right N (k N)) tendsto_id)
  have hratio_zero : Tendsto (fun N : ℕ ↦ (N : ℝ) / (k N : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun N ↦ by positivity) ?_
      tendsto_one_div_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hkN_ge : (N : ℝ) ^ 2 ≤ (k N : ℝ) := by exact_mod_cast (Nat.le_succ _).trans (hk N)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    calc (N : ℝ) / (k N : ℝ) ≤ (N : ℝ) / (N : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left hN_pos.le (sq_pos_of_pos hN_pos) hkN_ge
      _ = 1 / (N : ℝ) := by field_simp [hN_pos.ne']
  have hratio_one : Tendsto (fun N : ℕ ↦ ((N + k N : ℕ) : ℝ) / (k N : ℝ)) atTop (𝓝 1) := by
    have heq : (fun N : ℕ ↦ ((N + k N : ℕ) : ℝ) / (k N : ℝ)) =
        fun N : ℕ ↦ (N : ℝ) / (k N : ℝ) + 1 := by
      ext N
      have hk_ne : (k N : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_pos _) (hk N))).ne'
      push_cast; field_simp [hk_ne]
    rw [heq]; simpa using hratio_zero.add tendsto_const_nhds
  refine (show Tendsto (fun N : ℕ ↦
      (((N + k N : ℕ) : ℝ) / (k N : ℝ)) *
        ((∑ i ∈ Finset.range (N + k N), s i) / ((N + k N : ℕ) : ℝ)) -
      ((N : ℝ) / (k N : ℝ)) * ((∑ i ∈ Finset.range N, s i) / (N : ℝ))) atTop (𝓝 L) by
    simpa using (hratio_one.mul hs_Nk).sub (hratio_zero.mul hs)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hk_ne : (k N : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_pos _) (hk N))).ne'
  have hNk_ne : ((N + k N : ℕ) : ℝ) ≠ 0 := by positivity
  have hdiff : ∑ j ∈ Finset.range (k N), s (N + j) =
      (∑ i ∈ Finset.range (N + k N), s i) - ∑ i ∈ Finset.range N, s i := by
    linarith [Finset.sum_range_add s N (k N)]
  rw [hdiff]; field_simp [hN_ne, hk_ne, hNk_ne]

private lemma codeWeight_pos_and_ne_top {𝒜 𝒲 : Type*} [MeasurableSpace 𝒜] [MeasurableSpace 𝒲]
    (M : RandomMoranModel 𝒜 𝒲) (ω : ℕ → 𝒜 × 𝒲)
    (hpos : ∀ n (i : Fin M.K), 0 < M.weight (ω n).2 i) (σ : ℕ → Fin M.K) (N : ℕ) :
    0 < codeWeight M ω σ N ∧ codeWeight M ω σ N ≠ ⊤ := by
  rw [codeWeight_eq_prod]
  exact ⟨pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦
      (ENNReal.ofReal_pos.mpr (hpos j _)).ne'),
    ne_of_lt (ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top)⟩

/-- Shared SLLN limit deduction from eventual product inequalities along `(N, k N)`. -/
private lemma slln_limit_of_prod_bound {𝒜 𝒲 : Type*} [MeasurableSpace 𝒜] [MeasurableSpace 𝒲]
    (M : RandomMoranModel 𝒜 𝒲) (ω : ℕ → 𝒜 × 𝒲)
    (hpos : ∀ n (i : Fin M.K), 0 < M.weight (ω n).2 i) (σ : ℕ → Fin M.K)
    {yMean zMean C : ℝ} {d : ℝ≥0} (hz_neg : zMean < 0) (hC : 0 < C)
    (hy : Tendsto (fun n : ℕ ↦
      (∑ i ∈ Finset.range n, Real.log (M.weight (ω i).2 (σ i))) / (n : ℝ)) atTop (𝓝 yMean))
    (hz : Tendsto (fun n : ℕ ↦
      (∑ i ∈ Finset.range n,
        Real.log (M.toMoranIFSFamily.ratio (ω i).1 (σ i))) / (n : ℝ)) atTop (𝓝 zMean))
    {k : ℕ → ℕ} (hk : ∀ N : ℕ, N ^ 2 + 1 ≤ k N) :
    ((∀ᶠ N : ℕ in atTop,
      1 ≤ C * ((∏ j ∈ Finset.range (k N), M.toMoranIFSFamily.ratio (ω (N + j)).1 (σ (N + j)))⁻¹) ^
        (d : ℝ) * (∏ j ∈ Finset.range (k N), M.weight (ω (N + j)).2 (σ (N + j)))) →
      yMean / zMean ≤ (d : ℝ)) ∧
    ((∀ᶠ N : ℕ in atTop,
      C * ((∏ j ∈ Finset.range (k N), M.toMoranIFSFamily.ratio (ω (N + j)).1 (σ (N + j)))⁻¹) ^
        (d : ℝ) * (∏ j ∈ Finset.range (k N), M.weight (ω (N + j)).2 (σ (N + j))) ≤ 1) →
      (d : ℝ) ≤ yMean / zMean) := by
  let F := M.toMoranIFSFamily
  have hratio_lim : Tendsto (fun N : ℕ ↦
      ((∑ j ∈ Finset.range (k N), Real.log (M.weight (ω (N + j)).2 (σ (N + j)))) / (k N : ℝ)) /
      ((∑ j ∈ Finset.range (k N), Real.log (F.ratio (ω (N + j)).1 (σ (N + j)))) / (k N : ℝ)))
      atTop (𝓝 (yMean / zMean)) :=
    (tendsto_shifted_avg_of_cesaro hy hk).div (tendsto_shifted_avg_of_cesaro hz hk) hz_neg.ne
  have herr_zero : Tendsto (fun N : ℕ ↦ |Real.log C| / ((k N : ℝ) * (-Real.log F.B)))
      atTop (𝓝 0) := by
    have hk_top : Tendsto (fun N : ℕ ↦ (k N : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp <| tendsto_atTop_mono
        (fun N ↦ (show N ≤ N ^ 2 + 1 by nlinarith).trans (hk N)) tendsto_id
    exact tendsto_const_nhds.div_atTop (hk_top.atTop_mul_const (neg_pos.mpr F.log_B_neg))
  have hstep : ∀ N : ℕ,
      let S_a := ∑ j ∈ Finset.range (k N), Real.log (F.ratio (ω (N + j)).1 (σ (N + j)))
      let S_p := ∑ j ∈ Finset.range (k N), Real.log (M.weight (ω (N + j)).2 (σ (N + j)))
      0 < -S_a ∧ (k N : ℝ) * (-Real.log F.B) ≤ -S_a ∧
      (S_p / (k N : ℝ)) / (S_a / (k N : ℝ)) = (-S_p) / (-S_a) ∧
      Real.log (C * ((∏ j ∈ Finset.range (k N), F.ratio (ω (N + j)).1 (σ (N + j)))⁻¹) ^ (d : ℝ) *
        (∏ j ∈ Finset.range (k N), M.weight (ω (N + j)).2 (σ (N + j)))) =
        Real.log C + (d : ℝ) * (-S_a) + S_p := fun N ↦ by
    let a_prod := ∏ j ∈ Finset.range (k N), F.ratio (ω (N + j)).1 (σ (N + j))
    let p_prod := ∏ j ∈ Finset.range (k N), M.weight (ω (N + j)).2 (σ (N + j))
    have ha_pos : 0 < a_prod := Finset.prod_pos fun j _ ↦ F.ratio_pos _ _
    have hp_pos : 0 < p_prod := Finset.prod_pos fun j _ ↦ hpos _ _
    have hk_pos : (0 : ℝ) < (k N : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_pos _) (hk N))
    have hsum_le : ∑ j ∈ Finset.range (k N), Real.log (F.ratio (ω (N + j)).1 (σ (N + j))) ≤
        (k N : ℝ) * Real.log F.B :=
      (Finset.sum_le_sum fun j _ ↦ F.log_ratio_le_log_B _ _).trans_eq (by simp)
    have hB_pos : 0 < (k N : ℝ) * (-Real.log F.B) := mul_pos hk_pos (neg_pos.mpr F.log_B_neg)
    refine ⟨by linarith, by linarith, by field_simp [hk_pos.ne'], ?_⟩
    rw [Real.log_mul (mul_pos hC (Real.rpow_pos_of_pos (inv_pos.mpr ha_pos) _)).ne' hp_pos.ne',
      Real.log_mul hC.ne' (Real.rpow_pos_of_pos (inv_pos.mpr ha_pos) _).ne',
      Real.log_rpow (inv_pos.mpr ha_pos), Real.log_inv,
      Real.log_prod fun j _ ↦ (F.ratio_pos _ _).ne', Real.log_prod fun j _ ↦ (hpos _ _).ne']
  constructor
  · intro hev
    refine le_of_tendsto_of_tendsto hratio_lim
      (by simpa using tendsto_const_nhds.add herr_zero) (hev.mono fun N hN ↦ ?_)
    rcases hstep N with ⟨hden_pos, hden_ge, hdiv_eq, hlog_eq⟩
    have hlog := Real.log_nonneg hN
    rw [hlog_eq] at hlog
    dsimp only
    rw [hdiv_eq]
    have hkB_pos : 0 < (k N : ℝ) * (-Real.log F.B) :=
      mul_pos (Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_pos _) (hk N))) (neg_pos.mpr F.log_B_neg)
    have h1 : (-∑ j ∈ Finset.range (k N), Real.log (M.weight (ω (N + j)).2 (σ (N + j)))) /
        (-∑ j ∈ Finset.range (k N), Real.log (F.ratio (ω (N + j)).1 (σ (N + j)))) ≤
        (d : ℝ) + |Real.log C| /
          (-∑ j ∈ Finset.range (k N), Real.log (F.ratio (ω (N + j)).1 (σ (N + j)))) := by
      rw [div_le_iff₀ hden_pos, add_mul, div_mul_cancel₀ _ hden_pos.ne']
      linarith [le_abs_self (Real.log C)]
    rw [← mul_neg]
    exact h1.trans (add_le_add_right (div_le_div_of_nonneg_left (abs_nonneg _) hkB_pos hden_ge) _)
  · intro hev
    refine le_of_tendsto_of_tendsto
      (by simpa using tendsto_const_nhds.sub herr_zero) hratio_lim (hev.mono fun N hN ↦ ?_)
    rcases hstep N with ⟨hden_pos, hden_ge, hdiv_eq, hlog_eq⟩
    have ha_pos : 0 < ∏ j ∈ Finset.range (k N), F.ratio (ω (N + j)).1 (σ (N + j)) :=
      Finset.prod_pos fun j _ ↦ F.ratio_pos _ _
    have hp_pos : 0 < ∏ j ∈ Finset.range (k N), M.weight (ω (N + j)).2 (σ (N + j)) :=
      Finset.prod_pos fun j _ ↦ hpos _ _
    have hlog := Real.log_nonpos
      (mul_pos (mul_pos hC (Real.rpow_pos_of_pos (inv_pos.mpr ha_pos) _)) hp_pos).le hN
    rw [hlog_eq] at hlog
    dsimp only
    rw [hdiv_eq]
    have hkB_pos : 0 < (k N : ℝ) * (-Real.log F.B) :=
      mul_pos (Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_pos _) (hk N))) (neg_pos.mpr F.log_B_neg)
    have h1 : (d : ℝ) - |Real.log C| /
          (-∑ j ∈ Finset.range (k N), Real.log (F.ratio (ω (N + j)).1 (σ (N + j)))) ≤
        (-∑ j ∈ Finset.range (k N), Real.log (M.weight (ω (N + j)).2 (σ (N + j)))) /
        (-∑ j ∈ Finset.range (k N), Real.log (F.ratio (ω (N + j)).1 (σ (N + j)))) := by
      rw [le_div_iff₀ hden_pos, sub_mul, div_mul_cancel₀ _ hden_pos.ne']
      linarith [neg_abs_le (Real.log C)]
    rw [← mul_neg]
    exact (sub_le_sub_left (div_le_div_of_nonneg_left (abs_nonneg _) hkB_pos hden_ge) _).trans h1

/-- Chooses `k N ≥ N^2 + 1` satisfying `cr * L_{N+k} ≤ (cR * L_N)^(1 + Φ(cR * L_N))`. -/
private lemma exists_slln_scale_seq {𝒜 : Type*} [MeasurableSpace 𝒜] (F : MoranIFSFamily 𝒜)
    (u : ℕ → 𝒜) (σ : ℕ → Fin F.K) {cR cr C₁ : ℝ} (hcR : 0 < cR) (hC₁ : 0 < C₁)
    (Φ : ℝ → ℝ) :
    ∃ (N₀ : ℕ) (k : ℕ → ℕ), (∀ N ≥ N₀, cR * codeDiam F u σ N < min C₁ 1) ∧
      (∀ N : ℕ, N ^ 2 + 1 ≤ k N) ∧
      (∀ N : ℕ, cr * codeDiam F u σ (N + k N) ≤
        (cR * codeDiam F u σ N) ^ (1 + Φ (cR * codeDiam F u σ N))) := by
  have hRN : Tendsto (fun N ↦ cR * codeDiam F u σ N) atTop (𝓝 0) := by
    simpa using (tendsto_codeDiam_zero F u σ).const_mul cR
  rcases (hRN.eventually (gt_mem_nhds (lt_min hC₁ zero_lt_one))).exists_forall_of_atTop with
    ⟨N₀, hN₀⟩
  have hk_ex : ∀ N : ℕ, ∃ k : ℕ, N ^ 2 + 1 ≤ k ∧
      cr * codeDiam F u σ (N + k) ≤
        (cR * codeDiam F u σ N) ^ (1 + Φ (cR * codeDiam F u σ N)) := fun N ↦ by
    have hpow : 0 < (cR * codeDiam F u σ N) ^ (1 + Φ (cR * codeDiam F u σ N)) :=
      Real.rpow_pos_of_pos (mul_pos hcR (codeDiam_pos F u σ N)) _
    have htend_k : Tendsto (fun k ↦ cr * codeDiam F u σ (N + k)) atTop (𝓝 0) := by
      simpa using ((tendsto_codeDiam_zero F u σ).comp
        (tendsto_atTop_mono (fun k ↦ Nat.le_add_left k N) tendsto_id)).const_mul cr
    rcases (htend_k.eventually (ge_mem_nhds hpow)).exists_forall_of_atTop with ⟨K₀, hK₀⟩
    exact ⟨max (N ^ 2 + 1) K₀, le_max_left _ _, hK₀ _ (le_max_right _ _)⟩
  choose k hk_ge hk_r using hk_ex
  exact ⟨N₀, k, hN₀, hk_ge, hk_r⟩

/-- Deterministic SLLN lower bound on `upperPhiDimMeasure Φ (moranMeasure M ω)` for any `Φ`. -/
theorem le_upperPhiDimMeasure_of_slln {𝒜 𝒲 : Type*} [MeasurableSpace 𝒜]
    [MeasurableSpace 𝒲] (M : RandomMoranModel 𝒜 𝒲) (ω : ℕ → 𝒜 × 𝒲)
    (hpos : ∀ n (i : Fin M.K), 0 < M.weight (ω n).2 i)
    (σ : ℕ → Fin M.K) {yMean zMean : ℝ} (hz_neg : zMean < 0)
    (hy : Tendsto (fun n : ℕ ↦
      (∑ i ∈ Finset.range n, Real.log (M.weight (ω i).2 (σ i))) / (n : ℝ)) atTop (𝓝 yMean))
    (hz : Tendsto (fun n : ℕ ↦
      (∑ i ∈ Finset.range n,
        Real.log (M.toMoranIFSFamily.ratio (ω i).1 (σ i))) / (n : ℝ)) atTop (𝓝 zMean))
    (Φ : ℝ → ℝ) :
    ENNReal.ofReal (yMean / zMean) ≤ upperPhiDimMeasure Φ (moranMeasure M ω) := by
  let F := M.toMoranIFSFamily; let u := Prod.fst ∘ ω
  refine le_upperPhiDimMeasure_iff.mpr fun d ⟨C₁, hC₁, C₂, hC₂, hup⟩ ↦ ?_
  by_contra hlt; push Not at hlt
  have hd_lt : (d : ℝ) < yMean / zMean := ENNReal.coe_lt_ofReal.mp hlt
  have hx_supp : moranCode F u σ ∈ (moranMeasure M ω).support := by
    rw [support_moranMeasure_eq_moranSet M ω hpos]; exact moranCode_mem_moranSet F u σ
  rcases exists_slln_scale_seq F u σ (cr := M.τ) zero_lt_two hC₁ Φ with ⟨N₀, k, hN₀, hk_ge, hk_r⟩
  have h2τ : 0 < 2 / M.τ := div_pos zero_lt_two M.τ_pos
  have hle := (slln_limit_of_prod_bound (d := d) M ω hpos σ hz_neg
    (mul_pos hC₂ (Real.rpow_pos_of_pos h2τ (d : ℝ))) hy hz hk_ge).1 ?_
  · linarith
  filter_upwards [eventually_ge_atTop N₀] with N hN
  let R_val := 2 * codeDiam F u σ N; let r_val := M.τ * codeDiam F u σ (N + k N)
  have hR_pos : 0 < R_val := mul_pos zero_lt_two (codeDiam_pos F u σ N)
  have hr_pos : 0 < r_val := mul_pos M.τ_pos (codeDiam_pos F u σ _)
  let R_nn := Real.toNNReal R_val; let r_nn := Real.toNNReal r_val
  have hR_coe : (R_nn : ℝ) = R_val := Real.coe_toNNReal _ hR_pos.le
  have hr_coe : (r_nn : ℝ) = r_val := Real.coe_toNNReal _ hr_pos.le
  have hr_nn_pos : 0 < r_nn := Real.toNNReal_pos.mpr hr_pos
  have hup_N := hup hx_supp hr_nn_pos (Real.toNNReal_pos.mpr hR_pos)
    (by rw [hr_coe, hR_coe]; exact hk_r N) (by rw [hR_coe]; exact hN₀ N hN)
  let a_prod := ∏ j ∈ Finset.range (k N), F.ratio (u (N + j)) (σ (N + j))
  let p_prod := ∏ j ∈ Finset.range (k N), M.weight (ω (N + j)).2 (σ (N + j))
  have ha_pos : 0 < a_prod := Finset.prod_pos fun j _ ↦ F.ratio_pos _ _
  rcases codeWeight_pos_and_ne_top M ω hpos σ N with ⟨hcw_pos, hcw_top⟩
  have hcw_add : codeWeight M ω σ (N + k N) = codeWeight M ω σ N * ENNReal.ofReal p_prod := by
    rw [codeWeight_add, ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (hpos _ _).le]
  have hchain : codeWeight M ω σ N * 1 ≤ codeWeight M ω σ N *
      (ENNReal.ofReal (C₂ * ((R_nn : ℝ) / r_nn) ^ (d : ℝ)) * ENNReal.ofReal p_prod) := by
    rw [mul_one]
    calc codeWeight M ω σ N
        ≤ moranMeasure M ω (Metric.ball (moranCode F u σ) R_nn) := by
            rw [hR_coe]
            exact codeWeight_le_moranMeasure_ball M ω σ
              (by dsimp [R_val]; linarith [codeDiam_pos F u σ N])
      _ ≤ ENNReal.ofReal C₂ * ((R_nn : ℝ≥0∞) / r_nn) ^ (d : ℝ) *
            moranMeasure M ω (Metric.ball (moranCode F u σ) r_nn) := hup_N
      _ ≤ ENNReal.ofReal (C₂ * ((R_nn : ℝ) / r_nn) ^ (d : ℝ)) * codeWeight M ω σ (N + k N) := by
            rw [ennreal_mul_div_rpow_eq hC₂.le hr_nn_pos d]
            exact mul_le_mul_right
              (by rw [hr_coe]; exact moranMeasure_ball_le_codeWeight M ω σ le_rfl) _
      _ = _ := by rw [hcw_add]; ring
  have h1 := (ENNReal.mul_le_mul_iff_right hcw_pos.ne' hcw_top).mp hchain
  rw [← ENNReal.ofReal_mul (by positivity), hR_coe, hr_coe] at h1
  have hreal := ENNReal.one_le_ofReal.mp h1
  have hRr : R_val / r_val = (2 / M.τ) * a_prod⁻¹ := by
    dsimp [R_val, r_val]; rw [codeDiam_add]
    change (2 * codeDiam F u σ N) / (M.τ * (codeDiam F u σ N * a_prod)) = (2 / M.τ) * a_prod⁻¹
    field_simp [(codeDiam_pos F u σ N).ne', M.τ_pos.ne', ha_pos.ne']
  rw [hRr, Real.mul_rpow h2τ.le (inv_nonneg.mpr ha_pos.le), ← mul_assoc] at hreal
  exact hreal

/-- Deterministic SLLN upper bound on `lowerPhiDimMeasure Φ (moranMeasure M ω)` for any `Φ`. -/
theorem lowerPhiDimMeasure_le_of_slln {𝒜 𝒲 : Type*} [MeasurableSpace 𝒜]
    [MeasurableSpace 𝒲] (M : RandomMoranModel 𝒜 𝒲) (ω : ℕ → 𝒜 × 𝒲)
    (hpos : ∀ n (i : Fin M.K), 0 < M.weight (ω n).2 i)
    (σ : ℕ → Fin M.K) {yMean zMean : ℝ} (hz_neg : zMean < 0)
    (hy : Tendsto (fun n : ℕ ↦
      (∑ i ∈ Finset.range n, Real.log (M.weight (ω i).2 (σ i))) / (n : ℝ)) atTop (𝓝 yMean))
    (hz : Tendsto (fun n : ℕ ↦
      (∑ i ∈ Finset.range n,
        Real.log (M.toMoranIFSFamily.ratio (ω i).1 (σ i))) / (n : ℝ)) atTop (𝓝 zMean))
    (Φ : ℝ → ℝ) :
    lowerPhiDimMeasure Φ (moranMeasure M ω) ≤ ENNReal.ofReal (yMean / zMean) := by
  let F := M.toMoranIFSFamily; let u := Prod.fst ∘ ω
  refine lowerPhiDimMeasure_le_iff.mpr fun d ⟨_, C₁, hC₁, C₂, hC₂, hlow⟩ ↦ ?_
  by_contra hgt; push Not at hgt
  have hd_gt : yMean / zMean < (d : ℝ) := by
    by_cases h0 : 0 ≤ yMean / zMean
    · exact (ENNReal.ofReal_lt_coe_iff h0).mp hgt
    · push Not at h0; exact lt_of_lt_of_le h0 d.coe_nonneg
  have hx_supp : moranCode F u σ ∈ (moranMeasure M ω).support := by
    rw [support_moranMeasure_eq_moranSet M ω hpos]; exact moranCode_mem_moranSet F u σ
  rcases exists_slln_scale_seq F u σ (cr := 2) M.τ_pos hC₁ Φ with ⟨N₀, k, hN₀, hk_ge, hk_r⟩
  have hτ2 : 0 < M.τ / 2 := half_pos M.τ_pos
  have hge := (slln_limit_of_prod_bound (d := d) M ω hpos σ hz_neg
    (mul_pos hC₂ (Real.rpow_pos_of_pos hτ2 (d : ℝ))) hy hz hk_ge).2 ?_
  · linarith
  filter_upwards [eventually_ge_atTop N₀] with N hN
  let R_val := M.τ * codeDiam F u σ N; let r_val := 2 * codeDiam F u σ (N + k N)
  have hR_pos : 0 < R_val := mul_pos M.τ_pos (codeDiam_pos F u σ N)
  have hr_pos : 0 < r_val := mul_pos zero_lt_two (codeDiam_pos F u σ _)
  let R_nn := Real.toNNReal R_val; let r_nn := Real.toNNReal r_val
  have hR_coe : (R_nn : ℝ) = R_val := Real.coe_toNNReal _ hR_pos.le
  have hr_coe : (r_nn : ℝ) = r_val := Real.coe_toNNReal _ hr_pos.le
  have hr_nn_pos : 0 < r_nn := Real.toNNReal_pos.mpr hr_pos
  have hlow_N := hlow hx_supp hr_nn_pos (Real.toNNReal_pos.mpr hR_pos)
    (by rw [hr_coe, hR_coe]; exact hk_r N) (by rw [hR_coe]; exact hN₀ N hN)
  let a_prod := ∏ j ∈ Finset.range (k N), F.ratio (u (N + j)) (σ (N + j))
  let p_prod := ∏ j ∈ Finset.range (k N), M.weight (ω (N + j)).2 (σ (N + j))
  have ha_pos : 0 < a_prod := Finset.prod_pos fun j _ ↦ F.ratio_pos _ _
  rcases codeWeight_pos_and_ne_top M ω hpos σ N with ⟨hcw_pos, hcw_top⟩
  have hcw_add : codeWeight M ω σ (N + k N) = codeWeight M ω σ N * ENNReal.ofReal p_prod := by
    rw [codeWeight_add, ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (hpos _ _).le]
  have hchain : codeWeight M ω σ N *
      (ENNReal.ofReal (C₂ * ((R_nn : ℝ) / r_nn) ^ (d : ℝ)) * ENNReal.ofReal p_prod) ≤
      codeWeight M ω σ N * 1 := by
    rw [mul_one]
    calc codeWeight M ω σ N *
          (ENNReal.ofReal (C₂ * ((R_nn : ℝ) / r_nn) ^ (d : ℝ)) * ENNReal.ofReal p_prod)
        = ENNReal.ofReal (C₂ * ((R_nn : ℝ) / r_nn) ^ (d : ℝ)) * codeWeight M ω σ (N + k N) := by
            rw [hcw_add]; ring
      _ ≤ ENNReal.ofReal C₂ * ((R_nn : ℝ≥0∞) / r_nn) ^ (d : ℝ) *
            moranMeasure M ω (Metric.ball (moranCode F u σ) r_nn) := by
            rw [ennreal_mul_div_rpow_eq hC₂.le hr_nn_pos d]
            exact mul_le_mul_right (by
              rw [hr_coe]
              exact codeWeight_le_moranMeasure_ball M ω σ
                (by dsimp [r_val]; linarith [codeDiam_pos F u σ (N + k N)])) _
      _ ≤ moranMeasure M ω (Metric.ball (moranCode F u σ) R_nn) := hlow_N
      _ ≤ codeWeight M ω σ N := by rw [hR_coe]; exact moranMeasure_ball_le_codeWeight M ω σ le_rfl
  have h1 := (ENNReal.mul_le_mul_iff_right hcw_pos.ne' hcw_top).mp hchain
  rw [← ENNReal.ofReal_mul (by positivity), hR_coe, hr_coe] at h1
  have hreal := ENNReal.ofReal_le_one.mp h1
  have hRr : R_val / r_val = (M.τ / 2) * a_prod⁻¹ := by
    dsimp [R_val, r_val]; rw [codeDiam_add]
    change (M.τ * codeDiam F u σ N) / (2 * (codeDiam F u σ N * a_prod)) = (M.τ / 2) * a_prod⁻¹
    field_simp [(codeDiam_pos F u σ N).ne', ha_pos.ne']
  rw [hRr, Real.mul_rpow hτ2.le (inv_nonneg.mpr ha_pos.le), ← mul_assoc] at hreal
  exact hreal

end MoranGeometryBridge

end Papers.arxiv_2604_09899
