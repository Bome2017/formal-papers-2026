module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calvin Ang, Sungyoon Kim, Mert Pilanci,
   "Optimal Scalar Quantization for Matrix Multiplication: Closed-Form Density and Phase
   Transition", arXiv:2603.19559 (v1), https://arxiv.org/abs/2603.19559. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19559.CellMomentBounds
public import Papers.arxiv_2603_19559.CompandingQuantizer
public import Papers.arxiv_2603_19559.ScalarHighRate
public import Papers.arxiv_2603_19559.VarianceDecomposition

/-!
# Asymptotic First-Moment and Mixed-Quartic Interpolation Limits

This module formalizes the weighted first-moment limit (`lem:first_moment`, Appendix A.3) and
the interpolated $(3/2, 1/2)$ mixed quartic-error limit of `arXiv:2603.19559v1` under standard
Lean axioms:

- `Papers.«arxiv-2603.19559».lem_first_moment_tendsto`: the weighted first-moment bound
  $\mathbb{E}[g(X)(X - Q_{K,\lambda}(X))] = o(1/K)$ combining interior-cell bounds on
  $[-M, M]$ with tail integrability of $|g f| / \lambda$.
- `Papers.«arxiv-2603.19559».compandingQuantizer_abs_le_of_integrable_sq`: uniform $O(\sqrt{K})$
  range truncation for companding quantizers whose point density has finite second moment.
- `Papers.«arxiv-2603.19559».abs_integral_quantError_sq_mul_quantError_sq_le_interp` and
  `Papers.«arxiv-2603.19559».tendsto_integral_quantError_sq_mul_quantError_sq_div`:
  $(3/2, 1/2)$ interpolation showing $\mathbb{E}[e_X^2 e_Y^2] = O((K_X K_Y)^{-5/4}) =
  o(K_X^{-2} + K_Y^{-2})$ without requiring integrability of $f_{X,Y}/(\lambda_X^2\lambda_Y^2)$.
-/

@[expose] public section

namespace Papers.arxiv_2603_19559

open MeasureTheory Filter Topology Set

/-! ### Part 1: Filter & Tail Integrability Helpers -/

/-- For an integrable real function on `ℝ`, the complement integral outside `[-M, M]` tends to
`0` as `M → ∞`. -/
theorem tendsto_setIntegral_compl_Icc_zero {g : ℝ → ℝ} (hg : Integrable g) :
    Tendsto (fun M : ℝ ↦ ∫ x in (Set.Icc (-M) M)ᶜ, g x) atTop (𝓝 0) := by
  have hIcc : Tendsto (fun M : ℝ ↦ ∫ x in Set.Icc (-M) M, g x) atTop (𝓝 (∫ x : ℝ, g x)) := by
    have h_eq : (fun M : ℝ ↦ ∫ x in Set.Icc (-M) M, g x) =
        fun M : ℝ ↦ ∫ x : ℝ, (Set.Icc (-M) M).indicator g x := by
      ext M; exact (integral_indicator measurableSet_Icc).symm
    rw [h_eq]
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖g x‖)
      (Eventually.of_forall fun _ ↦ hg.aestronglyMeasurable.indicator measurableSet_Icc)
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun x ↦ norm_indicator_le_norm_self g x)
      hg.norm (Eventually.of_forall fun x ↦ ?_)
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop |x|] with M hM
    exact (Set.indicator_of_mem (abs_le.1 hM) g).symm
  have hcompl : (fun M : ℝ ↦ ∫ x in (Set.Icc (-M) M)ᶜ, g x) =
      fun M : ℝ ↦ (∫ x : ℝ, g x) - ∫ x in Set.Icc (-M) M, g x := by
    ext M
    linarith [integral_add_compl (s := Set.Icc (-M) M) measurableSet_Icc hg]
  rw [hcompl]
  simpa using (tendsto_const_nhds (x := ∫ x : ℝ, g x)).sub hIcc

/-- For an integrable function on `ℝ × ℝ`, the complement integral outside `[-M, M]^2` tends
to `0` as `M → ∞`. -/
theorem tendsto_setIntegral_compl_prod_Icc_zero {g : ℝ × ℝ → ℝ} (hg : Integrable g) :
    Tendsto (fun M : ℝ ↦ ∫ p in (Set.Icc (-M) M ×ˢ Set.Icc (-M) M)ᶜ, g p) atTop (𝓝 0) := by
  have hBox : Tendsto (fun M : ℝ ↦ ∫ p in Set.Icc (-M) M ×ˢ Set.Icc (-M) M, g p)
      atTop (𝓝 (∫ p : ℝ × ℝ, g p)) := by
    have h_eq : (fun M : ℝ ↦ ∫ p in Set.Icc (-M) M ×ˢ Set.Icc (-M) M, g p) =
        fun M : ℝ ↦ ∫ p : ℝ × ℝ, (Set.Icc (-M) M ×ˢ Set.Icc (-M) M).indicator g p := by
      ext M; exact (integral_indicator (measurableSet_Icc.prod measurableSet_Icc)).symm
    rw [h_eq]
    refine tendsto_integral_filter_of_dominated_convergence (fun p ↦ ‖g p‖)
      (Eventually.of_forall fun _ ↦
        hg.aestronglyMeasurable.indicator (measurableSet_Icc.prod measurableSet_Icc))
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun p ↦ norm_indicator_le_norm_self g p)
      hg.norm (Eventually.of_forall fun p ↦ ?_)
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [eventually_ge_atTop (max |p.1| |p.2|)] with M hM
    have hp1 : p.1 ∈ Set.Icc (-M) M := abs_le.1 ((le_max_left _ _).trans hM)
    have hp2 : p.2 ∈ Set.Icc (-M) M := abs_le.1 ((le_max_right _ _).trans hM)
    exact (Set.indicator_of_mem (Set.mem_prod.2 ⟨hp1, hp2⟩) g).symm
  have hcompl : (fun M : ℝ ↦ ∫ p in (Set.Icc (-M) M ×ˢ Set.Icc (-M) M)ᶜ, g p) =
      fun M : ℝ ↦ (∫ p : ℝ × ℝ, g p) - ∫ p in Set.Icc (-M) M ×ˢ Set.Icc (-M) M, g p := by
    ext M
    linarith [integral_add_compl (s := Set.Icc (-M) M ×ˢ Set.Icc (-M) M)
      (measurableSet_Icc.prod measurableSet_Icc) hg]
  rw [hcompl]
  simpa using (tendsto_const_nhds (x := ∫ p : ℝ × ℝ, g p)).sub hBox

/-- Half-sum bound for reciprocal products: `1 / (K₁ K₂) ≤ (1 / 2) (1 / K₁^2 + 1 / K₂^2)`. -/
theorem one_div_mul_le_half_inv_sq_add_inv_sq (a b : ℝ) :
    1 / (a * b) ≤ (1 / 2) * (1 / a ^ 2 + 1 / b ^ 2) := by
  have hsq : 0 ≤ (1 / a - 1 / b) ^ 2 := sq_nonneg (1 / a - 1 / b)
  have hid : (1 / a - 1 / b) ^ 2 = (1 / a ^ 2 + 1 / b ^ 2) - 2 / (a * b) := by ring
  have h2 : 2 / (a * b) = 2 * (1 / (a * b)) := by ring
  linarith

/-- On `ℕ × ℕ`, `1 / (K₁ * K₂)` is `o(1 / K₁ + 1 / K₂)` along `atTop ×ˢ atTop`. -/
theorem tendsto_inv_mul_div_inv_add_inv (C : ℝ) :
    Tendsto (fun K : ℕ × ℕ ↦
      (C / ((K.1 : ℝ) * (K.2 : ℝ))) / (1 / (K.1 : ℝ) + 1 / (K.2 : ℝ)))
      (atTop ×ˢ atTop) (𝓝 0) := by
  have h1 : Tendsto (fun K : ℕ ↦ 1 / (K : ℝ)) atTop (𝓝 0) := by
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hupper : Tendsto (fun K : ℕ × ℕ ↦ |C| * (1 / (K.1 : ℝ))) (atTop ×ˢ atTop) (𝓝 0) := by
    simpa using (h1.comp tendsto_fst).const_mul |C|
  refine squeeze_zero_norm' ?_ hupper
  filter_upwards [prod_mem_prod (eventually_ge_atTop 1) (eventually_ge_atTop 1)] with K hK
  have hK1 : (0 : ℝ) < (K.1 : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one hK.1)
  have hK2 : (0 : ℝ) < (K.2 : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one hK.2)
  set u : ℝ := 1 / (K.1 : ℝ)
  set v : ℝ := 1 / (K.2 : ℝ)
  have hu : 0 < u := by positivity
  have hv : 0 < v := by positivity
  have hv_le : v ≤ 1 := by
    dsimp [v]; rw [div_le_one hK2]; exact_mod_cast hK.2
  have huv : 1 / ((K.1 : ℝ) * (K.2 : ℝ)) = u * v := by dsimp [u, v]; ring
  rw [Real.norm_eq_abs, show C / ((K.1 : ℝ) * (K.2 : ℝ)) = C * (u * v) by rw [← huv]; ring,
    mul_div_assoc, abs_mul, abs_of_pos (div_pos (mul_pos hu hv) (add_pos hu hv))]
  have hfrac : u * v / (u + v) ≤ u := by
    rw [div_le_iff₀ (add_pos hu hv)]
    have hmul : u * v ≤ u * 1 := mul_le_mul_of_nonneg_left hv_le hu.le
    nlinarith [sq_pos_of_pos hu]
  exact mul_le_mul_of_nonneg_left hfrac (abs_nonneg C)

/-- Asymmetric order bound: `(C / (K₁^2 K₂)) / (1/K₁^2 + 1/K₂^2) → 0` along `atTop ×ˢ atTop`. -/
theorem tendsto_inv_sq_mul_inv_div_add (C : ℝ) :
    Tendsto (fun K : ℕ × ℕ ↦
      (C / ((K.1 : ℝ) ^ 2 * (K.2 : ℝ))) / (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2))
      (atTop ×ˢ atTop) (𝓝 0) := by
  have h1 : Tendsto (fun K : ℕ ↦ 1 / (K : ℝ)) atTop (𝓝 0) := by
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hupper : Tendsto (fun K : ℕ × ℕ ↦ |C| * (1 / (K.2 : ℝ))) (atTop ×ˢ atTop) (𝓝 0) := by
    simpa using (h1.comp tendsto_snd).const_mul |C|
  refine squeeze_zero_norm' ?_ hupper
  filter_upwards [prod_mem_prod (eventually_ge_atTop 1) (eventually_ge_atTop 1)] with K hK
  have hK1 : (0 : ℝ) < (K.1 : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one hK.1)
  have hK2 : (0 : ℝ) < (K.2 : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one hK.2)
  set u : ℝ := 1 / (K.1 : ℝ) ^ 2
  set v : ℝ := 1 / (K.2 : ℝ)
  have hu : 0 < u := by positivity
  have hv : 0 < v := by positivity
  have hv2 : 0 < 1 / (K.2 : ℝ) ^ 2 := by positivity
  have huv : 1 / ((K.1 : ℝ) ^ 2 * (K.2 : ℝ)) = u * v := by dsimp [u, v]; ring
  rw [Real.norm_eq_abs, show C / ((K.1 : ℝ) ^ 2 * (K.2 : ℝ)) = C * (u * v) by rw [← huv]; ring,
    mul_div_assoc, abs_mul, abs_of_pos (div_pos (mul_pos hu hv) (add_pos hu hv2))]
  have hfrac : u * v / (u + 1 / (K.2 : ℝ) ^ 2) ≤ v := by
    rw [div_le_iff₀ (add_pos hu hv2)]
    nlinarith
  exact mul_le_mul_of_nonneg_left hfrac (abs_nonneg C)

/-- Symmetric order bound: `(C / (K₁ K₂^2)) / (1/K₁^2 + 1/K₂^2) → 0` along `atTop ×ˢ atTop`. -/
theorem tendsto_inv_mul_inv_sq_div_add (C : ℝ) :
    Tendsto (fun K : ℕ × ℕ ↦
      (C / ((K.1 : ℝ) * (K.2 : ℝ) ^ 2)) / (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2))
      (atTop ×ˢ atTop) (𝓝 0) := by
  have hswap := (tendsto_inv_sq_mul_inv_div_add C).comp
    (tendsto_snd.prodMk tendsto_fst)
  refine hswap.congr fun K ↦ ?_
  dsimp only [Function.comp_def]
  ring_nf

/-! ### Part 2: Lemma 3 Weighted First-Moment Limit `o(1 / K)` -/

theorem cellBoundary_le_cellBoundary' {lam : ℝ → ℝ} (hlam : IsPointDensity lam)
    {K u v : ℕ} (hu0 : 0 < u) (hvK : v < K) (huv : u ≤ v) :
    cellBoundary lam K u ≤ cellBoundary lam K v := by
  have hK : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (lt_trans hu0 (lt_of_le_of_lt huv hvK))
  rw [← (strictMono_compressorCDF hlam).le_iff_le,
    compressorCDF_cellBoundary hlam hu0 (lt_of_le_of_lt huv hvK),
    compressorCDF_cellBoundary hlam (lt_of_lt_of_le hu0 huv) hvK, div_le_div_iff_of_pos_right hK]
  exact Nat.cast_le.2 huv

private theorem integrableOn_compander_product {lam q : ℝ → ℝ} (hlam : IsPointDensity lam)
    (hq : Continuous q) (K : ℕ) (hK1 : 1 ≤ K) (a b : ℝ) :
    IntegrableOn (fun x ↦ q x * (x - compandingQuantizer lam K x)) (Set.Icc a b) := by
  obtain ⟨S, _, hS⟩ := exists_finset_range_compandingQuantizer_subset hlam hK1
  have hS_ne : S.Nonempty := ⟨compandingQuantizer lam K 0, hS ⟨0, rfl⟩⟩
  let C_S : ℝ := S.sup' hS_ne fun s ↦ |s|
  have hQ_bd : ∀ x, |compandingQuantizer lam K x| ≤ C_S :=
    fun x ↦ Finset.le_sup' (fun s ↦ |s|) (hS ⟨x, rfl⟩)
  have h_dom : Continuous (fun x : ℝ ↦ |q x| * (|x| + C_S)) := by fun_prop
  have h_meas : Measurable (fun x ↦ q x * (x - compandingQuantizer lam K x)) :=
    hq.measurable.mul (measurable_id.sub (measurable_compandingQuantizer hlam K))
  refine h_dom.integrableOn_Icc.mono' h_meas.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left
    ((abs_sub x (compandingQuantizer lam K x)).trans (add_le_add_right (hQ_bd x) |x|))
    (abs_nonneg _)

theorem setIntegral_Icc_compander_split {lam q : ℝ → ℝ} (hlam : IsPointDensity lam)
    (hq : Continuous q) {K i0 i1 : ℕ} (hi01 : 1 < i0) (hi0_le_i1 : i0 ≤ i1) (hi1K : i1 < K) :
    (∫ x in Set.Icc (cellBoundary lam K (i0 - 1)) (cellBoundary lam K i1),
      q x * (x - compandingQuantizer lam K x)) =
      ∑ i ∈ Finset.Icc i0 i1,
        ∫ x in cellBoundary lam K (i - 1)..cellBoundary lam K i,
          q x * (x - reproPoint lam K i) := by
  have hK1 : 1 ≤ K := by omega
  let F : ℝ → ℝ := fun x ↦ q x * (x - compandingQuantizer lam K x)
  have h_cell_eq : ∀ i, 1 < i → i < K →
      (∫ x in Set.Icc (cellBoundary lam K (i - 1)) (cellBoundary lam K i), F x) =
        ∫ x in cellBoundary lam K (i - 1)..cellBoundary lam K i,
          q x * (x - reproPoint lam K i) := by
    intro i hi1' hiK'
    have hab_i : cellBoundary lam K (i - 1) ≤ cellBoundary lam K i :=
      (cellBoundary_lt_cellBoundary hlam hi1' hiK').le
    rw [integral_Icc_eq_integral_Ico, intervalIntegral.integral_of_le hab_i,
      ← integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ico]
    refine setIntegral_congr_fun measurableSet_Ico fun x hx ↦ ?_
    change q x * (x - compandingQuantizer lam K x) = q x * (x - reproPoint lam K i)
    rw [compandingQuantizer_eq_reproPoint hlam hi1' hiK' hx]
  have h_ind : ∀ {k : ℕ}, i0 ≤ k → k ≤ i1 →
      (∫ x in Set.Icc (cellBoundary lam K (i0 - 1)) (cellBoundary lam K k), F x) =
        ∑ i ∈ Finset.Icc i0 k,
          ∫ x in cellBoundary lam K (i - 1)..cellBoundary lam K i,
            q x * (x - reproPoint lam K i) := by
    intro k hk0 hk1
    induction k, hk0 using Nat.le_induction with
    | base =>
      rw [Finset.Icc_self, Finset.sum_singleton]
      exact h_cell_eq i0 hi01 (lt_of_le_of_lt hi0_le_i1 hi1K)
    | succ m hm ih =>
      have h_b_le1 : cellBoundary lam K (i0 - 1) ≤ cellBoundary lam K m :=
        cellBoundary_le_cellBoundary' hlam (by omega) (by omega) (by omega)
      have h_b_le2 : cellBoundary lam K m ≤ cellBoundary lam K (m + 1) :=
        cellBoundary_le_cellBoundary' hlam (by omega) (by omega) (by omega)
      have h_adj := intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Icc_of_le h_b_le1).2
          (integrableOn_compander_product hlam hq K hK1 _ _))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le h_b_le2).2
          (integrableOn_compander_product hlam hq K hK1 _ _))
      rw [intervalIntegral.integral_of_le h_b_le1, intervalIntegral.integral_of_le h_b_le2,
        intervalIntegral.integral_of_le (h_b_le1.trans h_b_le2), ← integral_Icc_eq_integral_Ioc,
        ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc] at h_adj
      rw [← h_adj, ih (le_of_lt hk1), Finset.sum_Icc_succ_top (Nat.le_succ_of_le hm)]
      have hc := h_cell_eq (m + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hc
      exact congrArg (_ + ·) hc
  exact h_ind hi0_le_i1 le_rfl

/-- Appendix A.3 Lemma 3 (`\label{lem:first_moment}`) in general `o(1 / K)` form: for any
point density `lam` satisfying `HasRegularCompandingTail`, any `ContDiff ℝ 2` weight `q`, if
`|q| / lam` is integrable on `ℝ`, then `K * ∫ x, q x * (x - compandingQuantizer lam K x) → 0`
as `K → ∞`. -/
theorem lem_first_moment_tendsto {lam q : ℝ → ℝ} (hlam : IsPointDensity lam)
    (htail : HasRegularCompandingTail lam) (hq : ContDiff ℝ 2 q)
    (hq_int : Integrable (fun x : ℝ ↦ |q x| / lam x)) :
    Tendsto (fun K : ℕ ↦ (K : ℝ) * ∫ x : ℝ, q x * (x - compandingQuantizer lam K x))
      atTop (𝓝 0) := by
  obtain ⟨c, hc_pos, h_err⟩ := abs_sub_compandingQuantizer_le hlam htail
  have htail_lim : Tendsto (fun M : ℝ ↦
      (1 / (2 * c)) * ∫ x in (Set.Icc (-M) M)ᶜ, |q x| / lam x) atTop (𝓝 0) := by
    simpa using (tendsto_setIntegral_compl_Icc_zero hq_int).const_mul (1 / (2 * c))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M0, hM0⟩ := Metric.tendsto_atTop.1 htail_lim (ε / 2) (half_pos hε)
  let M : ℝ := max M0 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right M0 1)
  have hM_tail_lt : (1 / (2 * c)) * ∫ x in (Set.Icc (-M) M)ᶜ, |q x| / lam x < ε / 2 := by
    have hd := hM0 M (le_max_left M0 1)
    rw [Real.dist_eq, sub_zero] at hd
    exact (abs_lt.1 hd).2
  obtain ⟨_, K_M1, _, hKM1_ge, h_cell_bounds⟩ :=
    exists_reproPoint_sub_cellMidpoint_bound hlam hM_pos
  obtain ⟨_, C_sum, K_M2, _, hC_sum_pos, hKM2_ge, h_first_mom⟩ :=
    exists_interior_cell_first_moment_bound hlam hq hM_pos
  let C_comp : ℝ := C_sum * (2 * M + 2)
  have hC_comp_pos : 0 < C_comp := by positivity
  let K_eps : ℕ := Nat.ceil (2 * C_comp / ε) + 1
  refine ⟨max (max K_M1 K_M2) K_eps, fun K hK ↦ ?_⟩
  have hK1 : K_M1 ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK
  have hK2 : K_M2 ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK
  have hKeps : K_eps ≤ K := le_trans (le_max_right _ _) hK
  have hK_ge2 : 2 ≤ K := le_trans hKM1_ge hK1
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le (by decide : 0 < 2) hK_ge2)
  obtain ⟨h_cov, _⟩ := h_cell_bounds K hK1
  obtain ⟨i0, ⟨hi01, hi0K⟩, hi0_mem⟩ := h_cov (-M) ⟨le_rfl, by linarith⟩
  obtain ⟨i1, ⟨hi11, hi1K⟩, hi1_mem⟩ := h_cov M ⟨by linarith, le_rfl⟩
  have hi0_le_i1 : i0 ≤ i1 := by
    have hcdf := strictMono_compressorCDF hlam
      (hi0_mem.1.trans_lt ((by linarith : -M < M).trans hi1_mem.2))
    rw [compressorCDF_cellBoundary hlam (Nat.sub_pos_of_lt hi01)
      (lt_trans (Nat.sub_lt (zero_lt_one.trans hi01) zero_lt_one) hi0K),
      compressorCDF_cellBoundary hlam (zero_lt_one.trans hi11) hi1K,
      div_lt_div_iff_of_pos_right hK_pos] at hcdf
    have : i0 - 1 < i1 := Nat.cast_lt.1 hcdf
    omega
  set a0 : ℝ := cellBoundary lam K (i0 - 1)
  set b1 : ℝ := cellBoundary lam K i1
  have h_all_ne : ∀ i ∈ Finset.Icc i0 i1, (quantCell lam K i ∩ Set.Icc (-M) M).Nonempty := by
    intro i hi; rw [Finset.mem_Icc] at hi
    rcases eq_or_lt_of_le hi.1 with rfl | hgt
    · exact ⟨-M, hi0_mem, le_rfl, by linarith⟩
    · refine ⟨cellBoundary lam K (i - 1),
        ⟨le_rfl, cellBoundary_lt_cellBoundary hlam (by omega) (by omega)⟩,
        hi0_mem.2.le.trans (cellBoundary_le_cellBoundary' hlam (by omega) (by omega) (by omega)),
        (cellBoundary_le_cellBoundary' hlam (by omega) (by omega) (by omega)).trans hi1_mem.1⟩
  have h_comp_bd : |∫ x in Set.Icc a0 b1, q x * (x - compandingQuantizer lam K x)| ≤
      C_comp / (K : ℝ) ^ 2 := by
    rw [setIntegral_Icc_compander_split hlam hq.continuous hi01 hi0_le_i1 hi1K]
    exact (h_first_mom K hK2).2 i0 i1 hi01 hi0_le_i1 hi1K h_all_ne
  let F : ℝ → ℝ := fun x ↦ q x * (x - compandingQuantizer lam K x)
  have hF_meas : Measurable F :=
    hq.continuous.measurable.mul (measurable_id.sub (measurable_compandingQuantizer hlam K))
  have hF_pt : ∀ x : ℝ, ‖F x‖ ≤ (1 / (2 * c * (K : ℝ))) * (|q x| / lam x) := by
    intro x
    change ‖q x * (x - compandingQuantizer lam K x)‖ ≤ (1 / (2 * c * (K : ℝ))) * (|q x| / lam x)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left (h_err K hK_ge2 x) (abs_nonneg (q x))).trans_eq (by ring)
  have hF_int : Integrable F :=
    (hq_int.const_mul (1 / (2 * c * (K : ℝ)))).mono' hF_meas.aestronglyMeasurable
      (Eventually.of_forall hF_pt)
  have h_sub_compl : (Set.Icc a0 b1)ᶜ ⊆ (Set.Icc (-M) M)ᶜ := by
    intro x hx hxM
    exact hx ⟨hi0_mem.1.trans hxM.1, hxM.2.trans hi1_mem.2.le⟩
  have h_tail_bd : |∫ x in (Set.Icc a0 b1)ᶜ, F x| < (ε / 2) / (K : ℝ) := by
    have h1 : |∫ x in (Set.Icc a0 b1)ᶜ, F x| ≤
        (1 / (2 * c * (K : ℝ))) * ∫ x in (Set.Icc a0 b1)ᶜ, |q x| / lam x := by
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans
        ((integral_mono hF_int.integrableOn.norm (hq_int.integrableOn.const_mul _) hF_pt).trans_eq
          (integral_const_mul _ _))
    have h2 : (∫ x in (Set.Icc a0 b1)ᶜ, |q x| / lam x) ≤
        ∫ x in (Set.Icc (-M) M)ᶜ, |q x| / lam x :=
      setIntegral_mono_set hq_int.integrableOn
        (Eventually.of_forall fun x ↦ div_nonneg (abs_nonneg _) (hlam.nonneg x))
        h_sub_compl.eventuallySubset
    have h3 : (1 / (2 * c * (K : ℝ))) * (∫ x in (Set.Icc a0 b1)ᶜ, |q x| / lam x) ≤
        ((1 / (2 * c)) * ∫ x in (Set.Icc (-M) M)ᶜ, |q x| / lam x) / (K : ℝ) := by
      calc
        (1 / (2 * c * (K : ℝ))) * (∫ x in (Set.Icc a0 b1)ᶜ, |q x| / lam x)
          ≤ (1 / (2 * c * (K : ℝ))) * ∫ x in (Set.Icc (-M) M)ᶜ, |q x| / lam x :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ((1 / (2 * c)) * ∫ x in (Set.Icc (-M) M)ᶜ, |q x| / lam x) / (K : ℝ) := by ring
    exact h1.trans_lt (h3.trans_lt (div_lt_div_of_pos_right hM_tail_lt hK_pos))
  have h_split := integral_add_compl measurableSet_Icc hF_int (s := Set.Icc a0 b1)
  have h_total_bd : |∫ x : ℝ, F x| < C_comp / (K : ℝ) ^ 2 + (ε / 2) / (K : ℝ) := by
    rw [← h_split]
    exact (abs_add_le _ _).trans_lt (add_lt_add_of_le_of_lt h_comp_bd h_tail_bd)
  have h_K_mul : |(K : ℝ) * ∫ x : ℝ, F x| < C_comp / (K : ℝ) + ε / 2 := by
    rw [abs_mul, abs_of_pos hK_pos]
    have hm := mul_lt_mul_of_pos_left h_total_bd hK_pos
    exact hm.trans_eq (by field_simp)
  have h_K_eps : C_comp / (K : ℝ) < ε / 2 := by
    have hgt : 2 * C_comp / ε < (K : ℝ) := (Nat.le_ceil _).trans_lt
      (lt_of_lt_of_le (by dsimp [K_eps]; push_cast; linarith) (Nat.cast_le.2 hKeps))
    rw [div_lt_iff₀ hK_pos]
    have := (div_lt_iff₀ hε).1 hgt
    linarith
  rw [Real.dist_eq, sub_zero]
  exact h_K_mul.trans (by linarith)

/-! ### Part 3: Second-Moment Range Truncation & `(3/2, 1/2)` Interpolation for `E[e_X^2 e_Y^2]` -/

/-- For a point density `lam` with finite second moment `∫ t^2 λ(t) dt < ∞`, the companding
quantizer output is uniformly bounded by `C * √K` for all `K ≥ 1`. -/
theorem compandingQuantizer_abs_le_of_integrable_sq {lam : ℝ → ℝ} (hlam : IsPointDensity lam)
    (hlam2 : Integrable (fun t : ℝ ↦ t ^ 2 * lam t)) :
    ∃ C > 0, ∀ K ≥ 1, ∀ x : ℝ, |compandingQuantizer lam K x| ≤ C * Real.sqrt (K : ℝ) := by
  let M2 : ℝ := ∫ t : ℝ, t ^ 2 * lam t
  have hM2_nonneg : 0 ≤ M2 := integral_nonneg fun t ↦ mul_nonneg (sq_nonneg t) (hlam.nonneg t)
  let m0 : ℝ := |compressorInv lam (1 / 2)|
  let C : ℝ := Real.sqrt (2 * M2 + m0 ^ 2) + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun K hK x ↦ ?_⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one hK)
  have hK1_real : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.2 hK
  have hcdf := compressorCDF_mem_Ioo hlam x
  let m : ℤ := Int.floor ((K : ℝ) * compressorCDF lam x)
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Int.floor_nonneg.2 (mul_pos hK_pos hcdf.1).le
  have hmK : (m : ℝ) ≤ (K : ℝ) - 1 := by
    have : m < (K : ℤ) := by rw [Int.floor_lt, Int.cast_natCast]; nlinarith [hcdf.2]
    exact_mod_cast (by omega : m ≤ (K : ℤ) - 1)
  have hu_low : ((1 : ℕ) : ℝ) - 1 / 2 ≤ (m : ℝ) + 1 / 2 := by push_cast; linarith
  have hu_high : (m : ℝ) + 1 / 2 ≤ (K : ℝ) - 1 / 2 := by linarith
  have h_Ioo_1 : (((1 : ℕ) : ℝ) - 1 / 2) / (K : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    push_cast; exact ⟨div_pos (by norm_num) hK_pos, (div_lt_one hK_pos).2 (by linarith)⟩
  have h_Ioo_m : ((m : ℝ) + 1 / 2) / (K : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith) hK_pos, (div_lt_one hK_pos).2 (by linarith)⟩
  have h_Ioo_K : ((K : ℝ) - 1 / 2) / (K : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith) hK_pos, (div_lt_one hK_pos).2 (by linarith)⟩
  have hr1_le : reproPoint lam K 1 ≤ compandingQuantizer lam K x := by
    rw [reproPoint_def, compandingQuantizer_def]
    exact (strictMonoOn_compressorInv hlam).monotoneOn h_Ioo_1 h_Ioo_m
      (div_le_div_of_nonneg_right hu_low hK_pos.le)
  have hle_rK : compandingQuantizer lam K x ≤ reproPoint lam K K := by
    rw [reproPoint_def, compandingQuantizer_def]
    exact (strictMonoOn_compressorInv hlam).monotoneOn h_Ioo_m h_Ioo_K
      (div_le_div_of_nonneg_right hu_high hK_pos.le)
  have h_half_Ioo : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hr1_sq : reproPoint lam K 1 ^ 2 ≤ (2 * M2 + m0 ^ 2) * (K : ℝ) := by
    set r1 := reproPoint lam K 1
    rcases le_or_gt 0 r1 with hr1_nonneg | hr1_neg
    · have hr1_le_half : r1 ≤ compressorInv lam (1 / 2) := by
        rw [show r1 = compressorInv lam (((1 : ℕ) - 1 / 2) / (K : ℝ)) from rfl]
        refine (strictMonoOn_compressorInv hlam).monotoneOn h_Ioo_1 h_half_Ioo ?_
        rw [Nat.cast_one, show (1 - 1 / 2 : ℝ) / (K : ℝ) = 1 / (2 * (K : ℝ)) by ring,
          one_div_le_one_div (by positivity) (by norm_num)]
        linarith
      have h_abs : |r1| ≤ m0 := by
        rw [abs_of_nonneg hr1_nonneg]; exact hr1_le_half.trans (le_abs_self _)
      have hsq : r1 ^ 2 ≤ m0 ^ 2 := by
        rw [← sq_abs r1]; exact pow_le_pow_left₀ (abs_nonneg r1) h_abs 2
      have hk_m0 : m0 ^ 2 ≤ m0 ^ 2 * (K : ℝ) := le_mul_of_one_le_right (sq_nonneg _) hK1_real
      nlinarith [mul_nonneg hM2_nonneg hK_pos.le]
    · have hcdf_r1 : compressorCDF lam r1 = 1 / (2 * (K : ℝ)) := by
        have h := compressorCDF_reproPoint hlam le_rfl hK
        rw [Nat.cast_one] at h; rw [h]; ring
      have h_markov : r1 ^ 2 * compressorCDF lam r1 ≤ M2 := by
        rw [compressorCDF_def, ← integral_const_mul]
        have h_mono : (∫ t in Set.Iic r1, r1 ^ 2 * lam t) ≤ ∫ t in Set.Iic r1, t ^ 2 * lam t := by
          refine setIntegral_mono_on (hlam.integrable.integrableOn.const_mul _)
            hlam2.integrableOn measurableSet_Iic fun t ht ↦ ?_
          have ht_le : t ≤ r1 := ht
          have hr1_abs : |r1| ≤ |t| := by
            rw [abs_of_neg hr1_neg, abs_of_neg (lt_of_le_of_lt ht_le hr1_neg)]; linarith
          exact mul_le_mul_of_nonneg_right
            (by rw [← sq_abs r1, ← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg _) hr1_abs 2)
            (hlam.nonneg t)
        exact h_mono.trans (setIntegral_le_integral hlam2
          (Eventually.of_forall fun t ↦ mul_nonneg (sq_nonneg t) (hlam.nonneg t)))
      rw [hcdf_r1] at h_markov
      have h_le_2M2 : r1 ^ 2 ≤ 2 * M2 * (K : ℝ) := by
        calc
          r1 ^ 2 = r1 ^ 2 * (1 / (2 * (K : ℝ))) * (2 * (K : ℝ)) := by field_simp
          _ ≤ M2 * (2 * (K : ℝ)) := mul_le_mul_of_nonneg_right h_markov (by positivity)
          _ = 2 * M2 * (K : ℝ) := by ring
      nlinarith [sq_nonneg m0, hK_pos]
  have hrK_sq : reproPoint lam K K ^ 2 ≤ (2 * M2 + m0 ^ 2) * (K : ℝ) := by
    set rK := reproPoint lam K K
    have h_half_le_rK : compressorInv lam (1 / 2) ≤ rK := by
      rw [show rK = compressorInv lam (((K : ℝ) - 1 / 2) / (K : ℝ)) from rfl]
      refine (strictMonoOn_compressorInv hlam).monotoneOn h_half_Ioo h_Ioo_K ?_
      rw [le_div_iff₀ hK_pos]; linarith
    rcases le_or_gt rK 0 with hrK_nonpos | hrK_pos
    · have h_abs : |rK| ≤ m0 := by
        rw [abs_of_nonpos hrK_nonpos]; exact (neg_le_neg h_half_le_rK).trans (neg_le_abs _)
      have hsq : rK ^ 2 ≤ m0 ^ 2 := by
        rw [← sq_abs rK]; exact pow_le_pow_left₀ (abs_nonneg rK) h_abs 2
      have hk_m0 : m0 ^ 2 ≤ m0 ^ 2 * (K : ℝ) := le_mul_of_one_le_right (sq_nonneg _) hK1_real
      nlinarith [mul_nonneg hM2_nonneg hK_pos.le]
    · have hcdf_rK : 1 - compressorCDF lam rK = 1 / (2 * (K : ℝ)) := by
        rw [compressorCDF_reproPoint hlam hK le_rfl]; field_simp; ring
      have h_tail_eq : 1 - compressorCDF lam rK = ∫ t in (Set.Iic rK)ᶜ, lam t := by
        linarith [hlam.integral_eq_one,
          integral_add_compl (s := Set.Iic rK) measurableSet_Iic hlam.integrable,
          compressorCDF_def lam rK]
      have h_markov : rK ^ 2 * (1 - compressorCDF lam rK) ≤ M2 := by
        rw [h_tail_eq, ← integral_const_mul]
        have h_mono : (∫ t in (Set.Iic rK)ᶜ, rK ^ 2 * lam t) ≤
            ∫ t in (Set.Iic rK)ᶜ, t ^ 2 * lam t := by
          refine setIntegral_mono_on (hlam.integrable.integrableOn.const_mul _)
            hlam2.integrableOn measurableSet_Iic.compl fun t ht ↦ ?_
          have hlt : rK < t := by simpa [Set.mem_Iic] using ht
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hrK_pos.le hlt.le 2) (hlam.nonneg t)
        exact h_mono.trans (setIntegral_le_integral hlam2
          (Eventually.of_forall fun t ↦ mul_nonneg (sq_nonneg t) (hlam.nonneg t)))
      rw [hcdf_rK] at h_markov
      have h_le_2M2 : rK ^ 2 ≤ 2 * M2 * (K : ℝ) := by
        calc
          rK ^ 2 = rK ^ 2 * (1 / (2 * (K : ℝ))) * (2 * (K : ℝ)) := by field_simp
          _ ≤ M2 * (2 * (K : ℝ)) := mul_le_mul_of_nonneg_right h_markov (by positivity)
          _ = 2 * M2 * (K : ℝ) := by ring
      nlinarith [sq_nonneg m0, hK_pos]
  have hQ_sq : compandingQuantizer lam K x ^ 2 ≤ C ^ 2 * (K : ℝ) := by
    have h1 : compandingQuantizer lam K x ^ 2 ≤
        max (reproPoint lam K 1 ^ 2) (reproPoint lam K K ^ 2) := by
      rcases le_total 0 (compandingQuantizer lam K x) with hnn | hnp
      · exact le_max_of_le_right (pow_le_pow_left₀ hnn hle_rK 2)
      · rw [← neg_sq (compandingQuantizer lam K x), ← neg_sq (reproPoint lam K 1)]
        exact le_max_of_le_left (pow_le_pow_left₀ (neg_nonneg.2 hnp) (neg_le_neg hr1_le) 2)
    have h2 : max (reproPoint lam K 1 ^ 2) (reproPoint lam K K ^ 2) ≤ (2 * M2 + m0 ^ 2) * (K : ℝ) :=
      max_le hr1_sq hrK_sq
    have hC_ge : 2 * M2 + m0 ^ 2 ≤ C ^ 2 := by
      have hsq : Real.sqrt (2 * M2 + m0 ^ 2) ≤ C := by dsimp [C]; linarith
      calc
        2 * M2 + m0 ^ 2 = Real.sqrt (2 * M2 + m0 ^ 2) ^ 2 :=
          (Real.sq_sqrt (by positivity)).symm
        _ ≤ C ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hC_ge hK_pos.le))
  rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq hC_pos.le, ← Real.sqrt_mul (sq_nonneg C)]
  exact Real.sqrt_le_sqrt (by rwa [sq_abs])

private theorem sq_eq_rpow_three_half_mul_half {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 = u ^ ((3 : ℝ) / 2) * u ^ ((1 : ℝ) / 2) := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp
  · rw [← Real.rpow_add hpos, show (3 : ℝ) / 2 + 1 / 2 = (2 : ℝ) by norm_num,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private theorem rpow_half_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ ((1 : ℝ) / 2) ≤ a ^ ((1 : ℝ) / 2) + b ^ ((1 : ℝ) / 2) := by
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
  refine Real.sqrt_le_sqrt ?_
  rw [add_pow_two, Real.sq_sqrt ha, Real.sq_sqrt hb]
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]

/-- Interpolated `(3/2, 1/2)` mixed quartic-error bound: under `HasRegularCompandingTail`, finite
second moments for `lamX` and `lamY`, and integrability of `(|x|^{1/2}+1)(|y|^{1/2}+1) fXY /
(λ_X^{3/2} λ_Y^{3/2})`, we have `0 ≤ E[e_X^2 e_Y^2] ≤ C (K_X K_Y)^{-5/4}` for all
`K_X, K_Y ≥ 2`. -/
theorem abs_integral_quantError_sq_mul_quantError_sq_le_interp {lamX lamY : ℝ → ℝ}
    (hlamX : IsPointDensity lamX) (htailX : HasRegularCompandingTail lamX)
    (hlamX2 : Integrable (fun t : ℝ ↦ t ^ 2 * lamX t))
    (hlamY : IsPointDensity lamY) (htailY : HasRegularCompandingTail lamY)
    (hlamY2 : Integrable (fun t : ℝ ↦ t ^ 2 * lamY t))
    (fXY : ℝ → ℝ → ℝ) (hfXY_nonneg : ∀ p : ℝ × ℝ, 0 ≤ fXY p.1 p.2)
    (hInt : Integrable (fun p : ℝ × ℝ ↦
      (|p.1| ^ ((1 : ℝ) / 2) + 1) * (|p.2| ^ ((1 : ℝ) / 2) + 1) * fXY p.1 p.2 /
        (lamX p.1 ^ ((3 : ℝ) / 2) * lamY p.2 ^ ((3 : ℝ) / 2)))) :
    ∃ C > 0, ∀ K_X ≥ 2, ∀ K_Y ≥ 2,
      0 ≤ (∫ p : ℝ × ℝ, quantError (compandingQuantizer lamX K_X) p.1 ^ 2 *
        quantError (compandingQuantizer lamY K_Y) p.2 ^ 2 * fXY p.1 p.2) ∧
      (∫ p : ℝ × ℝ, quantError (compandingQuantizer lamX K_X) p.1 ^ 2 *
        quantError (compandingQuantizer lamY K_Y) p.2 ^ 2 * fXY p.1 p.2) ≤
        C * ((K_X : ℝ) * (K_Y : ℝ)) ^ (-(5 : ℝ) / 4) := by
  obtain ⟨cX, hcX_pos, hbdX⟩ := abs_sub_compandingQuantizer_le hlamX htailX
  obtain ⟨cY, hcY_pos, hbdY⟩ := abs_sub_compandingQuantizer_le hlamY htailY
  obtain ⟨CqX, hCqX_pos, hqX_bd⟩ := compandingQuantizer_abs_le_of_integrable_sq hlamX hlamX2
  obtain ⟨CqY, hCqY_pos, hqY_bd⟩ := compandingQuantizer_abs_le_of_integrable_sq hlamY hlamY2
  let dom : ℝ × ℝ → ℝ := fun p ↦
    (|p.1| ^ ((1 : ℝ) / 2) + 1) * (|p.2| ^ ((1 : ℝ) / 2) + 1) * fXY p.1 p.2 /
      (lamX p.1 ^ ((3 : ℝ) / 2) * lamY p.2 ^ ((3 : ℝ) / 2))
  have hdom_nonneg : ∀ p : ℝ × ℝ, 0 ≤ dom p := fun p ↦
    div_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (hfXY_nonneg p))
      (mul_pos (Real.rpow_pos_of_pos (hlamX.pos p.1) _)
        (Real.rpow_pos_of_pos (hlamY.pos p.2) _)).le
  let AX : ℝ := (2 * cX) ^ (-(3 : ℝ) / 2) * max 1 (CqX ^ ((1 : ℝ) / 2))
  let AY : ℝ := (2 * cY) ^ (-(3 : ℝ) / 2) * max 1 (CqY ^ ((1 : ℝ) / 2))
  let C : ℝ := AX * AY * (∫ p : ℝ × ℝ, dom p) + 1
  have hAX_pos : 0 < AX := by positivity
  have hAY_pos : 0 < AY := by positivity
  have hC_pos : 0 < C := by
    dsimp [C]; have : 0 ≤ ∫ p : ℝ × ℝ, dom p := integral_nonneg hdom_nonneg; positivity
  refine ⟨C, hC_pos, fun K_X hKX K_Y hKY ↦ ?_⟩
  have hKX_ge1 : 1 ≤ K_X := by omega
  have hKY_ge1 : 1 ≤ K_Y := by omega
  have hKX_pos : (0 : ℝ) < (K_X : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one hKX_ge1)
  have hKY_pos : (0 : ℝ) < (K_Y : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one hKY_ge1)
  have hKX1 : (1 : ℝ) ≤ (K_X : ℝ) := Nat.one_le_cast.2 hKX_ge1
  have hKY1 : (1 : ℝ) ≤ (K_Y : ℝ) := Nat.one_le_cast.2 hKY_ge1
  have hfXY_aemeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ fXY p.1 p.2) volume := by
    have hnum : Continuous (fun p : ℝ × ℝ ↦
        (|p.1| ^ ((1 : ℝ) / 2) + 1) * (|p.2| ^ ((1 : ℝ) / 2) + 1)) :=
      ((continuous_abs.comp continuous_fst).rpow_const (fun _ ↦ Or.inr (by norm_num)) |>.add
        continuous_const).mul
        ((continuous_abs.comp continuous_snd).rpow_const (fun _ ↦ Or.inr (by norm_num)) |>.add
          continuous_const)
    have hden : Continuous (fun p : ℝ × ℝ ↦
        lamX p.1 ^ ((3 : ℝ) / 2) * lamY p.2 ^ ((3 : ℝ) / 2)) :=
      ((hlamX.continuous.comp continuous_fst).rpow_const (fun _ ↦ Or.inr (by norm_num))).mul
        ((hlamY.continuous.comp continuous_snd).rpow_const (fun _ ↦ Or.inr (by norm_num)))
    have hnum_inv : Continuous (fun p : ℝ × ℝ ↦
        ((|p.1| ^ ((1 : ℝ) / 2) + 1) * (|p.2| ^ ((1 : ℝ) / 2) + 1))⁻¹) :=
      hnum.inv₀ fun p ↦ by positivity
    refine ((hInt.aestronglyMeasurable.mul hden.aestronglyMeasurable).mul
      hnum_inv.aestronglyMeasurable).congr (Eventually.of_forall fun p ↦ ?_)
    dsimp [dom]
    have hd_ne : lamX p.1 ^ ((3 : ℝ) / 2) * lamY p.2 ^ ((3 : ℝ) / 2) ≠ 0 :=
      mul_ne_zero (Real.rpow_pos_of_pos (hlamX.pos p.1) _).ne'
        (Real.rpow_pos_of_pos (hlamY.pos p.2) _).ne'
    have hn_ne : (|p.1| ^ ((1 : ℝ) / 2) + 1) * (|p.2| ^ ((1 : ℝ) / 2) + 1) ≠ 0 := by positivity
    rw [div_mul_cancel₀ _ hd_ne]
    field_simp [hn_ne]
  let g : ℝ × ℝ → ℝ := fun p ↦
    quantError (compandingQuantizer lamX K_X) p.1 ^ 2 *
      quantError (compandingQuantizer lamY K_Y) p.2 ^ 2 * fXY p.1 p.2
  have hg_nonneg : ∀ p : ℝ × ℝ, 0 ≤ g p :=
    fun p ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hfXY_nonneg p)
  have hg_aemeas : AEStronglyMeasurable g volume := by
    have hqX : Measurable (fun p : ℝ × ℝ ↦ quantError (compandingQuantizer lamX K_X) p.1 ^ 2) := by
      simp_rw [quantError_def]
      exact (measurable_fst.sub ((measurable_compandingQuantizer hlamX K_X).comp
        measurable_fst)).pow_const 2
    have hqY : Measurable (fun p : ℝ × ℝ ↦ quantError (compandingQuantizer lamY K_Y) p.2 ^ 2) := by
      simp_rw [quantError_def]
      exact (measurable_snd.sub ((measurable_compandingQuantizer hlamY K_Y).comp
        measurable_snd)).pow_const 2
    exact (hqX.mul hqY).aestronglyMeasurable.mul hfXY_aemeas
  have h_one_dim : ∀ {lam : ℝ → ℝ} (hlam : IsPointDensity lam) {c Cq : ℝ}
      (hc : 0 < c) (hCq : 0 < Cq) {K : ℕ} (hK : 2 ≤ K)
      (herr : ∀ x, |x - compandingQuantizer lam K x| ≤ 1 / (2 * c * (K : ℝ) * lam x))
      (hqb : ∀ x, |compandingQuantizer lam K x| ≤ Cq * Real.sqrt (K : ℝ)) (x : ℝ),
      quantError (compandingQuantizer lam K) x ^ 2 ≤
        ((2 * c) ^ (-(3 : ℝ) / 2) * max 1 (Cq ^ ((1 : ℝ) / 2))) *
          (K : ℝ) ^ (-(5 : ℝ) / 4) * ((|x| ^ ((1 : ℝ) / 2) + 1) / lam x ^ ((3 : ℝ) / 2)) := by
    intro lam hlam c Cq hc hCq K hK herr hqb x
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le (by decide : 0 < 2) hK)
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.2 (by omega)
    have hlam_nn : 0 ≤ lam x := hlam.nonneg x
    rw [quantError_def, ← sq_abs, sq_eq_rpow_three_half_mul_half (abs_nonneg _)]
    have h32 : |x - compandingQuantizer lam K x| ^ ((3 : ℝ) / 2) ≤
        (2 * c) ^ (-(3 : ℝ) / 2) * (K : ℝ) ^ (-(3 : ℝ) / 2) * lam x ^ (-(3 : ℝ) / 2) := by
      have hrp := Real.rpow_le_rpow (abs_nonneg _) (herr x) (by norm_num : (0 : ℝ) ≤ 3 / 2)
      have hprod_nn : 0 ≤ 2 * c * (K : ℝ) * lam x := by positivity
      have heq : (1 / (2 * c * (K : ℝ) * lam x)) ^ ((3 : ℝ) / 2) =
          (2 * c) ^ (-(3 : ℝ) / 2) * (K : ℝ) ^ (-(3 : ℝ) / 2) * lam x ^ (-(3 : ℝ) / 2) := by
        rw [one_div, Real.inv_rpow hprod_nn, Real.mul_rpow (by positivity) hlam_nn,
          Real.mul_rpow (by positivity) hK_pos.le, mul_inv, mul_inv,
          ← Real.rpow_neg (by positivity), ← Real.rpow_neg hK_pos.le,
          ← Real.rpow_neg hlam_nn]
        ring_nf
      exact hrp.trans_eq heq
    have h12_abs : |x - compandingQuantizer lam K x| ≤
        |x| + Cq * (K : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      exact (abs_sub x (compandingQuantizer lam K x)).trans (add_le_add_right (hqb x) |x|)
    have h12 : |x - compandingQuantizer lam K x| ^ ((1 : ℝ) / 2) ≤
        max 1 (Cq ^ ((1 : ℝ) / 2)) * (K : ℝ) ^ ((1 : ℝ) / 4) * (|x| ^ ((1 : ℝ) / 2) + 1) := by
      have h1 := Real.rpow_le_rpow (abs_nonneg _) h12_abs (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have h2 := rpow_half_add_le (abs_nonneg x)
        (mul_nonneg hCq.le (Real.rpow_nonneg hK_pos.le ((1 : ℝ) / 2)))
      have h3 : (Cq * (K : ℝ) ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 2) =
          Cq ^ ((1 : ℝ) / 2) * (K : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [Real.mul_rpow hCq.le (Real.rpow_nonneg hK_pos.le ((1 : ℝ) / 2)),
          ← Real.rpow_mul hK_pos.le]
        norm_num
      have hK_14_ge : 1 ≤ (K : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hK1 (by norm_num)
      have hM_ge : 1 ≤ max 1 (Cq ^ ((1 : ℝ) / 2)) := le_max_left _ _
      have hC_le : Cq ^ ((1 : ℝ) / 2) ≤ max 1 (Cq ^ ((1 : ℝ) / 2)) := le_max_right _ _
      have h_ax : |x| ^ ((1 : ℝ) / 2) ≤
          max 1 (Cq ^ ((1 : ℝ) / 2)) * (K : ℝ) ^ ((1 : ℝ) / 4) * |x| ^ ((1 : ℝ) / 2) := by
        calc
          |x| ^ ((1 : ℝ) / 2) = 1 * 1 * |x| ^ ((1 : ℝ) / 2) := by ring
          _ ≤ max 1 (Cq ^ ((1 : ℝ) / 2)) * (K : ℝ) ^ ((1 : ℝ) / 4) * |x| ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hM_ge hK_14_ge zero_le_one (by positivity))
              (Real.rpow_nonneg (abs_nonneg x) _)
      have h_bx : Cq ^ ((1 : ℝ) / 2) * (K : ℝ) ^ ((1 : ℝ) / 4) ≤
          max 1 (Cq ^ ((1 : ℝ) / 2)) * (K : ℝ) ^ ((1 : ℝ) / 4) * 1 := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hK_pos.le _)
      rw [h3] at h2
      exact (h1.trans h2).trans (by linarith)
    have hlam_rpow_nn : 0 ≤ lam x ^ (-(3 : ℝ) / 2) := Real.rpow_nonneg hlam_nn _
    have hmul := mul_le_mul h32 h12 (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
    have hK_exp : (K : ℝ) ^ (-(3 : ℝ) / 2) * (K : ℝ) ^ ((1 : ℝ) / 4) =
        (K : ℝ) ^ (-(5 : ℝ) / 4) := by
      rw [← Real.rpow_add hK_pos]; congr 1; norm_num
    have hlam_inv : lam x ^ (-(3 : ℝ) / 2) = (lam x ^ ((3 : ℝ) / 2))⁻¹ := by
      rw [neg_div, Real.rpow_neg (hlam.nonneg x)]
    refine hmul.trans_eq ?_
    calc
      (2 * c) ^ (-(3 : ℝ) / 2) * (K : ℝ) ^ (-(3 : ℝ) / 2) * lam x ^ (-(3 : ℝ) / 2) *
          (max 1 (Cq ^ ((1 : ℝ) / 2)) * (K : ℝ) ^ ((1 : ℝ) / 4) * (|x| ^ ((1 : ℝ) / 2) + 1))
        = ((2 * c) ^ (-(3 : ℝ) / 2) * max 1 (Cq ^ ((1 : ℝ) / 2))) *
            ((K : ℝ) ^ (-(3 : ℝ) / 2) * (K : ℝ) ^ ((1 : ℝ) / 4)) *
            ((|x| ^ ((1 : ℝ) / 2) + 1) * lam x ^ (-(3 : ℝ) / 2)) := by ring
      _ = ((2 * c) ^ (-(3 : ℝ) / 2) * max 1 (Cq ^ ((1 : ℝ) / 2))) *
            (K : ℝ) ^ (-(5 : ℝ) / 4) * ((|x| ^ ((1 : ℝ) / 2) + 1) / lam x ^ ((3 : ℝ) / 2)) := by
          rw [hK_exp, hlam_inv, ← div_eq_mul_inv]
  have hpt : ∀ p : ℝ × ℝ,
      g p ≤ (AX * AY * ((K_X : ℝ) * (K_Y : ℝ)) ^ (-(5 : ℝ) / 4)) * dom p := by
    intro p; dsimp [g, dom, AX, AY]
    have h1 := h_one_dim hlamX hcX_pos hCqX_pos hKX (hbdX K_X hKX) (hqX_bd K_X hKX_ge1) p.1
    have h2 := h_one_dim hlamY hcY_pos hCqY_pos hKY (hbdY K_Y hKY) (hqY_bd K_Y hKY_ge1) p.2
    have hlamX_nn : 0 ≤ lamX p.1 := hlamX.nonneg p.1
    have hlamY_nn : 0 ≤ lamY p.2 := hlamY.nonneg p.2
    have hprod := mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
    have hK_mul : (K_X : ℝ) ^ (-(5 : ℝ) / 4) * (K_Y : ℝ) ^ (-(5 : ℝ) / 4) =
        ((K_X : ℝ) * (K_Y : ℝ)) ^ (-(5 : ℝ) / 4) :=
      (Real.mul_rpow hKX_pos.le hKY_pos.le).symm
    refine (mul_le_mul_of_nonneg_right hprod (hfXY_nonneg p)).trans_eq ?_
    calc
      (2 * cX) ^ (-(3 : ℝ) / 2) * max 1 (CqX ^ ((1 : ℝ) / 2)) * (K_X : ℝ) ^ (-(5 : ℝ) / 4) *
          ((|p.1| ^ ((1 : ℝ) / 2) + 1) / lamX p.1 ^ ((3 : ℝ) / 2)) *
          ((2 * cY) ^ (-(3 : ℝ) / 2) * max 1 (CqY ^ ((1 : ℝ) / 2)) * (K_Y : ℝ) ^ (-(5 : ℝ) / 4) *
            ((|p.2| ^ ((1 : ℝ) / 2) + 1) / lamY p.2 ^ ((3 : ℝ) / 2))) * fXY p.1 p.2
        = ((2 * cX) ^ (-(3 : ℝ) / 2) * max 1 (CqX ^ ((1 : ℝ) / 2))) *
            ((2 * cY) ^ (-(3 : ℝ) / 2) * max 1 (CqY ^ ((1 : ℝ) / 2))) *
            ((K_X : ℝ) ^ (-(5 : ℝ) / 4) * (K_Y : ℝ) ^ (-(5 : ℝ) / 4)) *
            ((|p.1| ^ ((1 : ℝ) / 2) + 1) * (|p.2| ^ ((1 : ℝ) / 2) + 1) * fXY p.1 p.2 /
              (lamX p.1 ^ ((3 : ℝ) / 2) * lamY p.2 ^ ((3 : ℝ) / 2))) := by ring
      _ = _ := by rw [hK_mul]
  have hmaj_int : Integrable (fun p : ℝ × ℝ ↦
      (AX * AY * ((K_X : ℝ) * (K_Y : ℝ)) ^ (-(5 : ℝ) / 4)) * dom p) := hInt.const_mul _
  have hg_int : Integrable g := by
    refine hmaj_int.mono' hg_aemeas (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg p)]; exact hpt p
  refine ⟨integral_nonneg hg_nonneg, ?_⟩
  calc
    (∫ p : ℝ × ℝ, g p) ≤
        ∫ p : ℝ × ℝ, (AX * AY * ((K_X : ℝ) * (K_Y : ℝ)) ^ (-(5 : ℝ) / 4)) * dom p :=
      integral_mono hg_int hmaj_int hpt
    _ = AX * AY * ((K_X : ℝ) * (K_Y : ℝ)) ^ (-(5 : ℝ) / 4) * (∫ p : ℝ × ℝ, dom p) :=
      integral_const_mul _ _
    _ = (AX * AY * (∫ p : ℝ × ℝ, dom p)) * ((K_X : ℝ) * (K_Y : ℝ)) ^ (-(5 : ℝ) / 4) := by ring
    _ ≤ C * ((K_X : ℝ) * (K_Y : ℝ)) ^ (-(5 : ℝ) / 4) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
      dsimp [C]; linarith

/-- Asymptotic negligibility of `(K₁ K₂)^{-5/4}` relative to `K₁^{-2} + K₂^{-2}` along
`atTop ×ˢ atTop`. -/
theorem tendsto_rpow_neg_five_fourth_div_add (C : ℝ) :
    Tendsto (fun K : ℕ × ℕ ↦
      (C * ((K.1 : ℝ) * (K.2 : ℝ)) ^ (-(5 : ℝ) / 4)) /
        (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2)) (atTop ×ˢ atTop) (𝓝 0) := by
  have hprod : Tendsto (fun K : ℕ × ℕ ↦ (K.1 : ℝ) * (K.2 : ℝ)) (atTop ×ˢ atTop) atTop := by
    rw [tendsto_atTop]
    intro B
    let N : ℕ := Nat.ceil (max B 1) + 1
    filter_upwards [prod_mem_prod (eventually_ge_atTop N) (eventually_ge_atTop N)] with K hK
    have hN2 : (1 : ℝ) ≤ (K.2 : ℝ) := by
      have : 1 ≤ N := Nat.le_add_left 1 _
      exact_mod_cast this.trans hK.2
    have hB1 : B ≤ (K.1 : ℝ) := by
      have h1 : B ≤ max B 1 := le_max_left B 1
      have h2 : max B 1 ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by dsimp [N]; push_cast; linarith)
      have h3 : (N : ℝ) ≤ (K.1 : ℝ) := Nat.cast_le.2 hK.1
      linarith
    nlinarith [show (0 : ℝ) ≤ 1 by norm_num]
  have hrpow : Tendsto (fun K : ℕ × ℕ ↦ ((K.1 : ℝ) * (K.2 : ℝ)) ^ (-(1 / 4 : ℝ)))
      (atTop ×ˢ atTop) (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hprod
  have hupper : Tendsto (fun K : ℕ × ℕ ↦
      (|C| / 2) * ((K.1 : ℝ) * (K.2 : ℝ)) ^ (-(1 / 4 : ℝ))) (atTop ×ˢ atTop) (𝓝 0) := by
    simpa using hrpow.const_mul (|C| / 2)
  refine squeeze_zero_norm' ?_ hupper
  filter_upwards [prod_mem_prod (eventually_ge_atTop 1) (eventually_ge_atTop 1)] with K hK
  have hK1 : (0 : ℝ) < (K.1 : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one hK.1)
  have hK2 : (0 : ℝ) < (K.2 : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one hK.2)
  have hprod_pos : 0 < (K.1 : ℝ) * (K.2 : ℝ) := mul_pos hK1 hK2
  have hdenom_pos : 0 < 1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2 := by positivity
  have hsplit : ((K.1 : ℝ) * (K.2 : ℝ)) ^ (-(5 : ℝ) / 4) =
      (1 / ((K.1 : ℝ) * (K.2 : ℝ))) * ((K.1 : ℝ) * (K.2 : ℝ)) ^ (-(1 / 4 : ℝ)) := by
    rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add hprod_pos]; congr 1; norm_num
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hdenom_pos, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hprod_pos.le _), hsplit]
  have hhalf := one_div_mul_le_half_inv_sq_add_inv_sq (K.1 : ℝ) (K.2 : ℝ)
  have hdiv : (1 / ((K.1 : ℝ) * (K.2 : ℝ))) / (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2) ≤ 1 / 2 :=
    (div_le_iff₀ hdenom_pos).2 (by linarith)
  calc
    |C| * ((1 / ((K.1 : ℝ) * (K.2 : ℝ))) * ((K.1 : ℝ) * (K.2 : ℝ)) ^ (-(1 / 4 : ℝ))) /
        (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2)
      = |C| * ((1 / ((K.1 : ℝ) * (K.2 : ℝ))) / (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2)) *
          ((K.1 : ℝ) * (K.2 : ℝ)) ^ (-(1 / 4 : ℝ)) := by ring
    _ ≤ |C| * (1 / 2) * ((K.1 : ℝ) * (K.2 : ℝ)) ^ (-(1 / 4 : ℝ)) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (abs_nonneg C))
          (Real.rpow_nonneg hprod_pos.le _)
    _ = (|C| / 2) * ((K.1 : ℝ) * (K.2 : ℝ)) ^ (-(1 / 4 : ℝ)) := by ring

/-- Combined mixed-quartic limit `E[e_X^2 e_Y^2] = o(K_X^{-2} + K_Y^{-2})`. -/
theorem tendsto_integral_quantError_sq_mul_quantError_sq_div {lamX lamY : ℝ → ℝ}
    (hlamX : IsPointDensity lamX) (htailX : HasRegularCompandingTail lamX)
    (hlamX2 : Integrable (fun t : ℝ ↦ t ^ 2 * lamX t))
    (hlamY : IsPointDensity lamY) (htailY : HasRegularCompandingTail lamY)
    (hlamY2 : Integrable (fun t : ℝ ↦ t ^ 2 * lamY t))
    (fXY : ℝ → ℝ → ℝ) (hfXY_nonneg : ∀ p : ℝ × ℝ, 0 ≤ fXY p.1 p.2)
    (hInt : Integrable (fun p : ℝ × ℝ ↦
      (|p.1| ^ ((1 : ℝ) / 2) + 1) * (|p.2| ^ ((1 : ℝ) / 2) + 1) * fXY p.1 p.2 /
        (lamX p.1 ^ ((3 : ℝ) / 2) * lamY p.2 ^ ((3 : ℝ) / 2)))) :
    Tendsto (fun K : ℕ × ℕ ↦
      (∫ p : ℝ × ℝ, quantError (compandingQuantizer lamX K.1) p.1 ^ 2 *
        quantError (compandingQuantizer lamY K.2) p.2 ^ 2 * fXY p.1 p.2) /
        (1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2)) (atTop ×ˢ atTop) (𝓝 0) := by
  obtain ⟨C, hC_pos, hbd⟩ :=
    abs_integral_quantError_sq_mul_quantError_sq_le_interp hlamX htailX hlamX2 hlamY htailY hlamY2
      fXY hfXY_nonneg hInt
  refine squeeze_zero_norm' ?_ (tendsto_rpow_neg_five_fourth_div_add C)
  filter_upwards [prod_mem_prod (eventually_ge_atTop 2) (eventually_ge_atTop 2)] with K hK
  obtain ⟨h0, h1⟩ := hbd K.1 hK.1 K.2 hK.2
  have hK1 : (0 : ℝ) < (K.1 : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le (by decide : 0 < 2) hK.1)
  have hK2 : (0 : ℝ) < (K.2 : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le (by decide : 0 < 2) hK.2)
  have hdenom : 0 < 1 / (K.1 : ℝ) ^ 2 + 1 / (K.2 : ℝ) ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg h0, abs_of_pos hdenom]
  exact div_le_div_of_nonneg_right h1 hdenom.le

end Papers.arxiv_2603_19559
