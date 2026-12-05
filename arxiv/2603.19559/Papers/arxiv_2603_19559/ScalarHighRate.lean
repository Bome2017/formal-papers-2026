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

public import Papers.arxiv_2603_19559.CompandingQuantizer

/-!
# Weighted Scalar High-Rate Quantization Converse and Bennett Integral Limit

This module formalizes the general $K$-level converse lower bound, the Bennett high-rate integral
limit for companding quantizers, and the weighted scalar high-rate quantization theorem from
Appendix B (`\label{app:proof_scalar_theorem}`) of `arXiv:2603.19559v1` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2603.19559».exists_partition_sum_cube_le_truncatedDistortion`: compact-interval
  converse partition lower bound (Lemma 7, `\label{lem:compact_lower_bound}`).
- `Papers.«arxiv-2603.19559».modulusCubeRoot`,
  `Papers.«arxiv-2603.19559».truncatedIntegralConst_sub_le_sum_min_cubeRoot`: modulus of
  continuity approximation of $\int_{-M}^M h^{1/3}$ (Lemma 8, `\label{lem:min_integral_approx}`).
- `Papers.«arxiv-2603.19559».eventually_truncatedIntegralConst_cubed_le_optimalWeightedDistortion`:
  compact-set converse constant (Lemma 9, `\label{lem:compact_converse_constant}`).
- `Papers.«arxiv-2603.19559».HasRegularCompandingTail`,
  `Papers.«arxiv-2603.19559».abs_sub_compandingQuantizer_le`: tail regularity condition and global
  pointwise companding error bound.
- `Papers.«arxiv-2603.19559».tendsto_truncatedDistortion_compandingQuantizer`,
  `Papers.«arxiv-2603.19559».tendsto_weightedDistortion_compandingQuantizer`: Bennett integral
  limit for companders (Lemma 6, `\label{lem:bennett_limit}`).
- `Papers.«arxiv-2603.19559».tendsto_optimalWeightedDistortion`: weighted scalar high-rate
  constant and optimal companding point density (Theorem 3, `\label{thm:scalar_highrate}`).
-/

@[expose] public section

namespace Papers.arxiv_2603_19559

open MeasureTheory Filter Topology Set
/-! ### General $K$-Level Converse -/
private theorem sum_fin_sub : ∀ (L : ℕ) (f : Fin (L + 1) → ℝ), (∑ ℓ : Fin L, (f ℓ.succ - f
    ℓ.castSucc)) = f (Fin.last L) - f 0
  | 0, f => by simp
  | L + 1, f => by
    rw [Fin.sum_univ_castSucc]; have h_step : ∀ i : Fin L, f i.castSucc.succ = f i.succ.castSucc :=
      fun i ↦ congrArg f (Fin.castSucc_succ i).symm; simp_rw [h_step]; rw [sum_fin_sub L (fun i ↦ f
      i.castSucc)]; simp only [Fin.castSucc_zero, Fin.succ_last]; ring
private theorem sum_fin_setIntegral_Icc {g : ℝ → ℝ} : ∀ (L : ℕ) (f : Fin (L + 1) → ℝ), Monotone f →
    IntegrableOn g (Set.Icc (f 0) (f (Fin.last L))) → (∑ ℓ : Fin L, ∫ x in Set.Icc (f ℓ.castSucc) (f
    ℓ.succ), g x) = ∫ x in Set.Icc (f 0) (f (Fin.last L)), g x
  | 0, f, _, _ => by simp [MeasureTheory.integral_Icc_eq_integral_Ioc]
  | L + 1, f, hf_mono, hg_int => by
    rw [Fin.sum_univ_castSucc]; have h0_le : f 0 ≤ f (Fin.last L).castSucc := hf_mono (Fin.zero_le
      _); have hL_le : f (Fin.last L).castSucc ≤ f (Fin.last (L + 1)) := hf_mono (Fin.le_last _);
      have h_sub1 : Set.Icc (f 0) (f (Fin.last L).castSucc) ⊆ Set.Icc (f 0) (f (Fin.last (L + 1)))
      := Set.Icc_subset_Icc_right hL_le; have h_step : ∀ i : Fin L, f i.castSucc.succ = f
      i.succ.castSucc := fun i ↦ congrArg f (Fin.castSucc_succ i).symm; simp_rw [h_step]; have h_ih
      := sum_fin_setIntegral_Icc L (fun i ↦ f i.castSucc) (fun i j hij ↦ hf_mono
      (Fin.castSucc_le_castSucc_iff.2 hij)) (hg_int.mono_set h_sub1); simp only [Fin.castSucc_zero]
      at h_ih; rw [h_ih]; simp only [Fin.succ_last, integral_Icc_eq_integral_Ioc, ←
      intervalIntegral.integral_of_le h0_le, ← intervalIntegral.integral_of_le hL_le, ←
      intervalIntegral.integral_of_le (h0_le.trans hL_le)]; exact
      intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le h0_le).2 (hg_int.mono_set h_sub1))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hL_le).2 (hg_int.mono_set
      (Set.Icc_subset_Icc_left h0_le)))
/-- Single-interval unweighted second-moment lower bound: for $a \le b$ and any $r \in \mathbb{R}$,
$\int_a^b (x - r)^2\,\mathrm{d}x \ge (b - a)^3 / 12$. -/
theorem div_twelve_cube_le_integral_Icc_sub_sq {a b : ℝ} (hab : a ≤ b) (r : ℝ) : (b - a) ^ 3 / 12 ≤
    ∫ x in Set.Icc a b, (x - r) ^ 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, integral_sub_repro_sq];
    nlinarith [sub_nonneg.2 hab, sq_nonneg ((a + b) / 2 - r)]
/-- Single-interval weighted second-moment lower bound: if $h(x) \ge h_{\min} \ge 0$ on $[a, b]$,
then $\int_a^b h(x)(x - r)^2\,\mathrm{d}x \ge \frac{h_{\min}}{12} (b - a)^3$. -/
theorem mul_cube_div_twelve_le_integral_Icc_weighted_sub_sq {h : ℝ → ℝ} (hh_cont : Continuous h) {a
    b h_min : ℝ} (hab : a ≤ b) (hh_min_nonneg : 0 ≤ h_min) (hh_min : ∀ x ∈ Set.Icc a b, h_min ≤ h x)
    (r : ℝ) : (h_min / 12) * (b - a) ^ 3 ≤ ∫ x in Set.Icc a b, h x * (x - r) ^ 2 := by
  have h_cont_rhs : Continuous (fun x : ℝ ↦ h x * (x - r) ^ 2) := (by fun_prop); have h_cont_lhs :
    Continuous (fun x : ℝ ↦ h_min * (x - r) ^ 2) := (by fun_prop); have h_mono : (∫ x in Set.Icc a
    b, h_min * (x - r) ^ 2) ≤ ∫ x in Set.Icc a b, h x * (x - r) ^ 2 := setIntegral_mono_on
    h_cont_lhs.integrableOn_Icc h_cont_rhs.integrableOn_Icc measurableSet_Icc fun x hx ↦
    mul_le_mul_of_nonneg_right (hh_min x hx) (sq_nonneg _); rw [integral_const_mul] at h_mono;
    linarith [mul_le_mul_of_nonneg_left (div_twelve_cube_le_integral_Icc_sub_sq hab r)
    hh_min_nonneg]
/-- For any $M > 0$, continuous $h > 0$, and $K$-level quantizer $Q$, there exist
$1 \le L \le K$ and a partition $-M = p_0 \le p_1 \le \dots \le p_L = M$ of $[-M, M]$ such that
$D_M(Q) \ge \frac{1}{12} \sum_{\ell=1}^L (\inf_{J_\ell} h) |J_\ell|^3$. -/
theorem exists_partition_sum_cube_le_truncatedDistortion {h Q : ℝ → ℝ} (hh_cont : Continuous h)
    (hh_pos : ∀ x, 0 < h x) {M : ℝ} (hM : 0 < M) {K : ℕ} (hQ : IsKLevelQuantizer K Q) : ∃ (L : ℕ),
    (1 ≤ L ∧ L ≤ K) ∧ ∃ pts : Fin (L + 1) → ℝ, pts 0 = -M ∧ pts (Fin.last L) = M ∧ Monotone pts ∧ (1
    / 12) * ∑ ℓ : Fin L, (sInf (h '' Set.Icc (pts ℓ.castSucc) (pts ℓ.succ))) * (pts ℓ.succ - pts
    ℓ.castSucc) ^ 3 ≤ truncatedDistortion h M Q := by
  rcases hQ with ⟨hQ_meas, S, hS_card, hS_range⟩; have hS_ne : S.Nonempty := ⟨Q 0, hS_range ⟨0,
    rfl⟩⟩; set L : ℕ := S.card; have hL_ge : 1 ≤ L := Finset.Nonempty.card_pos hS_ne; let r : Fin L
    ↪o ℝ := S.orderEmbOfFin rfl; have hr_range : Set.range r = (S : Set ℝ) :=
    Finset.range_orderEmbOfFin S rfl; let pts : Fin (L + 1) → ℝ := fun i ↦ if i.val = 0 then -M else
    if hi : i.val < L then max (-M) (min M ((r ⟨i.val - 1, by omega⟩ + r ⟨i.val, hi⟩) / 2)) else M;
    have hpts0 : pts 0 = -M := (by
      simp [pts]);
    have hptsL : pts (Fin.last L) = M := (by
      dsimp [pts]
      split_ifs <;> first | rfl | omega);
    have hpts_bounds : ∀ i : Fin (L + 1), -M ≤ pts i ∧
    pts i ≤ M := by
    intro i; dsimp [pts]; split_ifs
    · exact ⟨le_rfl, by linarith⟩
    · exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
    · exact ⟨by linarith, le_rfl⟩
  have hpts_mono : Monotone pts := by
    intro i j hij; have hij_val : i.val ≤ j.val := hij; dsimp [pts]; split_ifs
    · exact le_rfl
    · exact le_max_left _ _
    · linarith
    · omega
    · apply max_le_max_left (-M); apply min_le_min_left M; have h1 : r ⟨i.val - 1, by omega⟩ ≤ r
        ⟨j.val - 1, by omega⟩ := r.monotone (Fin.mk_le_mk.2 (by omega)); have h2 : r ⟨i.val, by
        omega⟩ ≤ r ⟨j.val, by omega⟩ := r.monotone (Fin.mk_le_mk.2 hij_val); linarith
    · exact max_le (by linarith) (min_le_left _ _)
    · omega
    · omega
    · exact le_rfl
  refine ⟨L, ⟨hL_ge, hS_card⟩, pts, hpts0, hptsL, hpts_mono, ?_⟩; have h_int_Q : IntegrableOn (fun x
    ↦ h x * (x - Q x) ^ 2) (Set.Icc (pts 0) (pts (Fin.last L))) := (by
      rw [hpts0, hptsL]
      exact integrableOn_weighted_sq_of_range_subset hh_cont hQ_meas hS_range (-M) M);
    have h_sum_eq :=
    sum_fin_setIntegral_Icc L pts hpts_mono h_int_Q; rw [hpts0, hptsL] at h_sum_eq; rw
    [truncatedDistortion_def, ← h_sum_eq, Finset.mul_sum]; refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  set a := pts ℓ.castSucc; set b := pts ℓ.succ; have hab : a ≤ b := hpts_mono (Fin.castSucc_le_succ
    ℓ); have h_min_nonneg : 0 ≤ sInf (h '' Set.Icc a b) := (by
      refine Real.sInf_nonneg ?_
      rintro _ ⟨x, _, rfl⟩
      exact (hh_pos x).le);
    have h_min_le : ∀ x ∈ Set.Icc a b, sInf (h '' Set.Icc a b) ≤
    h x := (by
      intro x hx
      refine csInf_le ⟨0, ?_⟩ ⟨x, hx, rfl⟩
      rintro _ ⟨y, _, rfl⟩
      exact (hh_pos y).le);
    rcases eq_or_lt_of_le hab with heq | hlt
  · rw [heq, sub_self]; have h_zero : (1 / 12 : ℝ) * (sInf (h '' Set.Icc b b) * (0 : ℝ) ^ 3) = 0 :=
      (by ring); rw [h_zero]; exact setIntegral_nonneg measurableSet_Icc fun x _ ↦ mul_nonneg
      (hh_pos x).le (sq_nonneg _)
  · have ha_lt_M : a < M := hlt.trans_le (hpts_bounds ℓ.succ).2; have hM_lt_b : -M < b :=
      (hpts_bounds ℓ.castSucc).1.trans_lt hlt; have h_nn_on_J : ∀ x ∈ Set.Icc a b, (x - r ℓ) ^ 2 ≤
      (x - Q x) ^ 2 := by
      intro x hx; have hQx_mem : Q x ∈ Set.range r := (by rw [hr_range]; exact hS_range ⟨x, rfl⟩);
        rcases hQx_mem with ⟨j, hj_eq⟩; rw [← hj_eq]; rcases lt_trichotomy j ℓ with hjlt | rfl |
        hjgt
      · have hℓ_pos : 0 < ℓ.val := Nat.zero_lt_of_lt hjlt; have ha_def : a = max (-M) (min M ((r
          ⟨ℓ.val - 1, by omega⟩ + r ℓ) / 2)) := (by
            dsimp [a, pts]
            split_ifs <;> first | rfl | omega);
          have h_mid_le_a : (r ⟨ℓ.val - 1, by omega⟩ + r ℓ) / 2 ≤ a := (by
            have h_min_eq : min M ((r ⟨ℓ.val - 1, by omega⟩ + r ℓ) / 2) = (r ⟨ℓ.val - 1, by omega⟩
              + r ℓ) / 2 := (by
              by_contra h_not
              have hM_le : M ≤ (r ⟨ℓ.val - 1, by omega⟩ + r ℓ) / 2 := le_of_not_ge fun hle ↦ h_not
                (min_eq_right hle)
              have : a = M := (by rw [ha_def, min_eq_left hM_le, max_eq_right (by linarith)])
              exact ha_lt_M.ne this)
            rw [ha_def, h_min_eq]
            exact le_max_right _ _);
          have hr_le : r j ≤ r ⟨ℓ.val - 1, by omega⟩ := r.monotone
          (Fin.mk_le_mk.2 (by omega)); have hr_lt : r j < r ℓ := r.strictMono hjlt; nlinarith [hx.1,
          h_mid_le_a, hr_le, hr_lt]
      · exact le_rfl
      · have hℓ_succ_ltL : ℓ.val + 1 < L := (Nat.succ_le_of_lt hjgt).trans_lt j.isLt; have hb_def :
          b = max (-M) (min M ((r ℓ + r ⟨ℓ.val + 1, hℓ_succ_ltL⟩) / 2)) := (by
            dsimp [b, pts]
            split_ifs
            congr 5);
          have hb_le_mid : b ≤ (r ℓ + r ⟨ℓ.val + 1, hℓ_succ_ltL⟩) / 2 := (by
            have h_max_eq : max (-M) (min M ((r ℓ + r ⟨ℓ.val + 1, hℓ_succ_ltL⟩) / 2)) = min M ((r ℓ
              + r ⟨ℓ.val + 1, hℓ_succ_ltL⟩) / 2) := (by
              by_contra h_not
              have h_le_M : min M ((r ℓ + r ⟨ℓ.val + 1, hℓ_succ_ltL⟩) / 2) ≤ -M := le_of_not_ge fun
                hle ↦ h_not (max_eq_right hle)
              have : b = -M := (by rw [hb_def, max_eq_left h_le_M])
              exact hM_lt_b.ne' this)
            rw [hb_def, h_max_eq]
            exact min_le_right _ _);
          have hr_ge : r ⟨ℓ.val + 1, hℓ_succ_ltL⟩ ≤ r j
          := r.monotone (Fin.mk_le_mk.2 (by omega)); have hr_lt : r ℓ < r j := r.strictMono hjgt;
          nlinarith [hx.2, hb_le_mid, hr_ge, hr_lt]
    have h_step1 := mul_cube_div_twelve_le_integral_Icc_weighted_sub_sq hh_cont hab h_min_nonneg
      h_min_le (r ℓ); have h_cont_r : Continuous (fun x : ℝ ↦ h x * (x - r ℓ) ^ 2) := (by fun_prop);
      have h_step2 : (∫ x in Set.Icc a b, h x * (x - r ℓ) ^ 2) ≤ ∫ x in Set.Icc a b, h x * (x - Q x)
      ^ 2 := setIntegral_mono_on h_cont_r.integrableOn_Icc (integrableOn_weighted_sq_of_range_subset
      hh_cont hQ_meas hS_range a b) measurableSet_Icc fun x hx ↦ mul_le_mul_of_nonneg_left
      (h_nn_on_J x hx) (hh_pos x).le; linarith
/-- Modulus of continuity of $h^{1/3}$ on $[-M, M]$:
$\omega_M(\delta) = \sup_{x, y \in [-M, M], |x - y| \le \delta} |h(x)^{1/3} - h(y)^{1/3}|$. -/
noncomputable def modulusCubeRoot (h : ℝ → ℝ) (M δ : ℝ) : ℝ := sSup {d : ℝ | ∃ x ∈ Set.Icc (-M) M, ∃
    y ∈ Set.Icc (-M) M,
    |x - y| ≤ δ ∧ d = |(h x) ^ ((1 : ℝ) / 3) - (h y) ^ ((1 : ℝ) / 3)|}
@[simp] theorem modulusCubeRoot_def (h : ℝ → ℝ) (M δ : ℝ) : modulusCubeRoot h M δ = sSup {d : ℝ | ∃
    x ∈ Set.Icc (-M) M, ∃ y ∈ Set.Icc (-M) M,
        |x - y| ≤ δ ∧ d = |(h x) ^ ((1 : ℝ) / 3) - (h y) ^ ((1 : ℝ) / 3)|} := rfl
private theorem bddAbove_modulusCubeRoot_set {h : ℝ → ℝ} (hh_cont : Continuous h) (M δ : ℝ) :
    BddAbove {d : ℝ | ∃ x ∈ Set.Icc (-M) M, ∃ y ∈ Set.Icc (-M) M,
      |x - y| ≤ δ ∧ d = |(h x) ^ ((1 : ℝ) / 3) - (h y) ^ ((1 : ℝ) / 3)|} := by
  have h_cont : Continuous (fun x : ℝ ↦ |(h x) ^ ((1 : ℝ) / 3)|) := (hh_cont.rpow_const fun _ ↦
    Or.inr (by norm_num)).abs; rcases (Set.Icc (-M) M).eq_empty_or_nonempty with hemp | hne
  · refine ⟨0, ?_⟩; rintro _ ⟨x, hx, _⟩; rw [hemp] at hx; exact False.elim hx
  · obtain ⟨x_max, _, hx_max⟩ := isCompact_Icc.exists_isMaxOn hne h_cont.continuousOn; refine ⟨2 *
      |(h x_max) ^ ((1 : ℝ) / 3)|, ?_⟩
    rintro _ ⟨x, hx, y, hy, _, rfl⟩
    have h1 : |(h x) ^ ((1 : ℝ) / 3)| ≤ |(h x_max) ^ ((1 : ℝ) / 3)| := hx_max hx; have h2 : |(h y) ^
      ((1 : ℝ) / 3)| ≤ |(h x_max) ^ ((1 : ℝ) / 3)| := hx_max hy; linarith [abs_sub ((h x) ^ ((1 : ℝ)
      / 3)) ((h y) ^ ((1 : ℝ) / 3))]
theorem abs_cubeRoot_sub_le_modulusCubeRoot {h : ℝ → ℝ} (hh_cont : Continuous h) {M δ x y : ℝ} (hx :
    x ∈ Set.Icc (-M) M) (hy : y ∈ Set.Icc (-M) M) (hxy : |x - y| ≤ δ) :
    |(h x) ^ ((1 : ℝ) / 3) - (h y) ^ ((1 : ℝ) / 3)| ≤ modulusCubeRoot h M δ :=
  le_csSup (bddAbove_modulusCubeRoot_set hh_cont M δ) ⟨x, hx, y, hy, hxy, rfl⟩
theorem modulusCubeRoot_nonneg {h : ℝ → ℝ} (hh_cont : Continuous h) {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤
    δ) : 0 ≤ modulusCubeRoot h M δ := by
  have h0 : (0 : ℝ) ∈ Set.Icc (-M) M := ⟨by linarith, hM⟩; simpa using
    abs_cubeRoot_sub_le_modulusCubeRoot hh_cont h0 h0 (by simpa using hδ)
/-- For any partition $-M = p_0 \le p_1 \le \dots \le p_L = M$ of $[-M, M]$ with mesh at most
$\delta$,
$\sum_{\ell=1}^L (\inf_{J_\ell} h)^{1/3} |J_\ell| \ge I_M - 2M \omega_M(\delta)$. -/
theorem truncatedIntegralConst_sub_le_sum_min_cubeRoot {h : ℝ → ℝ} (hh_cont : Continuous h) (hh_pos
    : ∀ x, 0 < h x) {M δ : ℝ} {L : ℕ} (pts : Fin (L + 1) → ℝ) (hpts0 : pts 0 = -M) (hptsL : pts
    (Fin.last L) = M) (hpts_mono : Monotone pts) (hmesh : ∀ ℓ : Fin L, pts ℓ.succ - pts ℓ.castSucc ≤
    δ) : truncatedIntegralConst h M - 2 * M * modulusCubeRoot h M δ ≤ ∑ ℓ : Fin L, (sInf (h ''
    Set.Icc (pts ℓ.castSucc) (pts ℓ.succ))) ^ ((1 : ℝ) / 3) * (pts ℓ.succ - pts ℓ.castSucc) := by
  have h_cont_cr : Continuous (fun x : ℝ ↦ (h x) ^ ((1 : ℝ) / 3)) := hh_cont.rpow_const fun _ ↦
    Or.inr (by norm_num); have h_int_cr : IntegrableOn (fun x : ℝ ↦ (h x) ^ ((1 : ℝ) / 3)) (Set.Icc
    (pts 0) (pts (Fin.last L))) := h_cont_cr.integrableOn_Icc; have h_sum_int :=
    sum_fin_setIntegral_Icc L pts hpts_mono h_int_cr; rw [hpts0, hptsL] at h_sum_int; have h_sum_len
    := sum_fin_sub L pts; rw [hpts0, hptsL] at h_sum_len; have h2M : 2 * M * modulusCubeRoot h M δ =
    ∑ ℓ : Fin L, modulusCubeRoot h M δ * (pts ℓ.succ - pts ℓ.castSucc) := (by
      rw [← Finset.mul_sum, h_sum_len]
      ring);
    rw [truncatedIntegralConst_def, ← h_sum_int, h2M, ← Finset.sum_sub_distrib];
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  set a := pts ℓ.castSucc; set b := pts ℓ.succ; have hab : a ≤ b := hpts_mono (Fin.castSucc_le_succ
    ℓ); have ha_ge : -M ≤ a := (by rw [← hpts0]; exact hpts_mono (Fin.zero_le _)); have hb_le : b ≤
    M := (by rw [← hptsL]; exact hpts_mono (Fin.le_last _)); have hJ_sub : Set.Icc a b ⊆ Set.Icc
    (-M) M := fun x hx ↦ ⟨ha_ge.trans hx.1, hx.2.trans hb_le⟩; have hJ_ne : (Set.Icc a b).Nonempty
    := ⟨a, le_rfl, hab⟩; obtain ⟨y, hy_mem, hy_min⟩ := isCompact_Icc.exists_isMinOn hJ_ne
    hh_cont.continuousOn; have h_inf_eq : sInf (h '' Set.Icc a b) = h y := by
    apply le_antisymm
    · refine csInf_le ⟨0, ?_⟩ ⟨y, hy_mem, rfl⟩; rintro _ ⟨z, _, rfl⟩; exact (hh_pos z).le
    · refine le_csInf ⟨h y, y, hy_mem, rfl⟩ ?_; rintro _ ⟨z, hz, rfl⟩; exact hy_min hz
  rw [h_inf_eq]; have h_pt : ∀ x ∈ Set.Icc a b, (h x) ^ ((1 : ℝ) / 3) - modulusCubeRoot h M δ ≤ (h
    y) ^ ((1 : ℝ) / 3) := (by
      intro x hx
      have hxy : |x - y| ≤ δ := (by
        have : |x - y| ≤ b - a := (by
          rw [abs_le]
          constructor <;> linarith [hx.1, hx.2, hy_mem.1, hy_mem.2])
        exact this.trans (hmesh ℓ))
      have h_abs := abs_cubeRoot_sub_le_modulusCubeRoot hh_cont (hJ_sub hx) (hJ_sub hy_mem) hxy
      linarith [(abs_le.1 h_abs).2]);
    have h_cont_const : Continuous (fun _ : ℝ ↦
    modulusCubeRoot h M δ) := continuous_const; have h_cont_sub : Continuous (fun x : ℝ ↦ (h x) ^
    ((1 : ℝ) / 3) - modulusCubeRoot h M δ) := h_cont_cr.sub h_cont_const; have h_cont_rhs :
    Continuous (fun _ : ℝ ↦ (h y) ^ ((1 : ℝ) / 3)) := continuous_const; have h_int_le :=
    setIntegral_mono_on (h_cont_sub.integrableOn_Icc (μ := volume)) (h_cont_rhs.integrableOn_Icc (μ
    := volume)) measurableSet_Icc h_pt; rw [integral_sub (h_cont_cr.integrableOn_Icc (μ := volume))
    (h_cont_const.integrableOn_Icc (μ := volume)), setIntegral_const, Real.volume_real_Icc_of_le
    hab, smul_eq_mul, setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul, mul_comm (b -
    a), mul_comm (b - a)] at h_int_le; exact h_int_le
/-- Finite Hölder inequality for cubes: for $a_1, \dots, a_L \ge 0$ with $L \le K$,
$(\sum_{\ell=1}^L a_\ell)^3 \le K^2 \sum_{\ell=1}^L a_\ell^3$. -/
theorem sum_cubed_le_sq_mul_sum_cube {L K : ℕ} (hLK : L ≤ K) {a : Fin L → ℝ} (ha : ∀ ℓ, 0 ≤ a ℓ) :
    (∑ ℓ : Fin L, a ℓ) ^ 3 ≤ (K : ℝ) ^ 2 * ∑ ℓ : Fin L, (a ℓ) ^ 3 := by
  set S : ℝ := ∑ ℓ : Fin L, a ℓ; have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun ℓ _ ↦ ha ℓ; have
    h_sum_cube_nonneg : 0 ≤ ∑ ℓ : Fin L, (a ℓ) ^ 3 := Finset.sum_nonneg fun ℓ _ ↦ pow_nonneg (ha ℓ)
    3; rcases eq_or_lt_of_le hS_nonneg with hS_zero | hS_pos
  · rw [← hS_zero]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; exact
      mul_nonneg (sq_nonneg _) h_sum_cube_nonneg
  · have hL_pos : 0 < L := (by by_contra! hL0; interval_cases L; simp [S] at hS_pos); have
      hL_real_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 hL_pos; have hv : 0 < S / (L : ℝ) := div_pos
      hS_pos hL_real_pos; have h_pt : ∀ ℓ : Fin L, 3 * a ℓ ≤ ((L : ℝ) ^ 2 / S ^ 2) * (a ℓ) ^ 3 + 2 *
      (S / (L : ℝ)) := (by
        intro ℓ
        have hy := young_cube_div_sq (ha ℓ) hv
        have h_eq : (a ℓ) ^ 3 / (S / (L : ℝ)) ^ 2 + 2 * (S / (L : ℝ)) = ((L : ℝ) ^ 2 / S ^ 2) * (a
          ℓ) ^ 3 + 2 * (S / (L : ℝ)) := (by
          have hS_ne : S ≠ 0 := hS_pos.ne'
          have hL_ne : (L : ℝ) ≠ 0 := hL_real_pos.ne'
          field_simp)
        linarith);
      have h_sum := Finset.sum_le_sum (s := Finset.univ) fun (ℓ : Fin L) _ ↦
      h_pt ℓ; rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h_sum; have hL_cancel : (L : ℝ) * (2 * (S
      / (L : ℝ))) = 2 * S := (by have hL_ne : (L : ℝ) ≠ 0 := hL_real_pos.ne'; field_simp); rw
      [hL_cancel] at h_sum; change 3 * S ≤ ((L : ℝ) ^ 2 / S ^ 2) * (∑ ℓ : Fin L, (a ℓ) ^ 3) + 2 * S
      at h_sum; have h_sub : S ≤ ((L : ℝ) ^ 2 / S ^ 2) * (∑ ℓ : Fin L, (a ℓ) ^ 3) := (by linarith);
      have hS_ne : S ≠ 0 := hS_pos.ne'; have hL_le_K : (L : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := pow_le_pow_left₀
      hL_real_pos.le (Nat.cast_le.2 hLK) 2; exact (((by ring : S ^ 3 = S ^ 2 * S).trans_le
      (mul_le_mul_of_nonneg_left h_sub (sq_pos_of_pos hS_pos).le)).trans_eq (by field_simp)).trans
      (mul_le_mul_of_nonneg_right hL_le_K h_sum_cube_nonneg)
private theorem integrable_weighted_sq_of_isKLevelQuantizer {h Q : ℝ → ℝ} (hh_cont : Continuous h)
    (hh_pos : ∀ x, 0 < h x) (hh_int : Integrable h) (hhx2_int : Integrable (fun x ↦ h x * x ^ 2)) {K
    : ℕ} (hQ : IsKLevelQuantizer K Q) : Integrable (fun x ↦ h x * (x - Q x) ^ 2) := by
  rcases hQ with ⟨hQ_meas, S, _, hS_range⟩; have hS_ne : S.Nonempty := ⟨Q 0, hS_range ⟨0, rfl⟩⟩; let
    C_S : ℝ := S.sup' hS_ne fun s ↦ |s|; have hQ_bound : ∀ x, |Q x| ≤ C_S := fun x ↦ Finset.le_sup'
    (fun s ↦ |s|) (hS_range ⟨x, rfl⟩); have h_dom : Integrable (fun x ↦ 2 * (h x * x ^ 2) + (2 * C_S
    ^ 2) * h x) := (hhx2_int.const_mul 2).add (hh_int.const_mul (2 * C_S ^ 2)); refine h_dom.mono'
    (hh_cont.aestronglyMeasurable.mul ((measurable_id.sub hQ_meas).pow_const
    2).aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_); rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (hh_pos x).le (sq_nonneg _))]; have h_sq : (x - Q x) ^ 2 ≤ 2 * x ^ 2 + 2 * C_S ^ 2
    := (by
      have h1 : |Q x| ≤ C_S := hQ_bound x
      have h2 : 0 ≤ |Q x| := abs_nonneg _
      have h3 : (Q x) ^ 2 ≤ C_S ^ 2 := (by rw [← sq_abs (Q x)]; nlinarith)
      nlinarith [sq_nonneg (x + Q x)]);
    nlinarith [hh_pos x]
private theorem truncatedDistortion_le_weightedDistortion {h Q : ℝ → ℝ} (hh_cont : Continuous h)
    (hh_pos : ∀ x, 0 < h x) (hh_int : Integrable h) (hhx2_int : Integrable (fun x ↦ h x * x ^ 2)) {K
    : ℕ} (hQ : IsKLevelQuantizer K Q) (M : ℝ) : truncatedDistortion h M Q ≤ weightedDistortion h Q
    := setIntegral_le_integral (integrable_weighted_sq_of_isKLevelQuantizer hh_cont hh_pos hh_int
    hhx2_int hQ) (Eventually.of_forall fun x ↦ mul_nonneg (hh_pos x).le (sq_nonneg _))
/-- Compact-interval converse lower bound: for any continuous $h > 0$ with $\int h < \infty$ and
$\int h(x) x^2 < \infty$, any $M > 0$, and any $\varepsilon > 0$, eventually for all large $K$,
$K^2 D_K^\star \ge I_M^3 / 12 - \varepsilon$. -/
theorem eventually_truncatedIntegralConst_cubed_le_optimalWeightedDistortion {h : ℝ → ℝ} (hh_cont :
    Continuous h) (hh_pos : ∀ x, 0 < h x) (hh_int : Integrable h) (hhx2_int : Integrable (fun x ↦ h
    x * x ^ 2)) {M : ℝ} (hM : 0 < M) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ K : ℕ in atTop,
    (truncatedIntegralConst h M) ^ 3 / 12 - ε ≤ (K : ℝ) ^ 2 * optimalWeightedDistortion h K := by
  set I_M : ℝ := truncatedIntegralConst h M; have h_cube_mono : Monotone (fun u : ℝ ↦ u ^ 3 / 12) :=
    (by intro u v huv; nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg (u + v)]); have h_cont_poly :
    Continuous (fun t : ℝ ↦ (I_M - 2 * M * t) ^ 3 / 12) := (by fun_prop); obtain ⟨η, hη_pos,
    hη_ball⟩ := Metric.continuousAt_iff.1 h_cont_poly.continuousAt ε hε; have hη_bound : I_M ^ 3 /
    12 - ε ≤ (I_M - 2 * M * (η / 2)) ^ 3 / 12 := (by
      have hlt := hη_ball (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hη_pos)]; linarith)
      simp only [mul_zero, sub_zero, Real.dist_eq] at hlt
      linarith [(abs_lt.1 hlt).1]);
    have h_cr_cont : Continuous (fun x : ℝ ↦ (h x) ^ ((1 : ℝ)
    / 3)) := hh_cont.rpow_const fun _ ↦ Or.inr (by norm_num); have h_uc := (isCompact_Icc (a := -M)
    (b := M)).uniformContinuousOn_of_continuous h_cr_cont.continuousOn; obtain ⟨δ0, hδ0_pos, hδ0_uc⟩
    := Metric.uniformContinuousOn_iff.1 h_uc (η / 2) (half_pos hη_pos); set δ : ℝ := δ0 / 2; have
    hδ_pos : 0 < δ := half_pos hδ0_pos; have h_mod_le : modulusCubeRoot h M δ ≤ η / 2 := by
    refine csSup_le ⟨0, 0, ⟨by linarith, by linarith⟩, 0, ⟨by linarith, by linarith⟩, by simp
      [hδ_pos.le], by simp⟩ ?_
    rintro _ ⟨x, hx, y, hy, hxy, rfl⟩; rw [← Real.dist_eq]
    exact (hδ0_uc x hx y hy (by rw [Real.dist_eq]; exact hxy.trans_lt (half_lt_self hδ0_pos))).le
  have h_IM_mod : I_M ^ 3 / 12 - ε ≤ (I_M - 2 * M * modulusCubeRoot h M δ) ^ 3 / 12 :=
    hη_bound.trans (h_cube_mono (by
      linarith [mul_le_mul_of_nonneg_left h_mod_le (by
        positivity : (0 : ℝ) ≤ 2 * M)])); have hI_ne : (Set.Icc (-M) M).Nonempty := ⟨0, by
          linarith, by linarith⟩;
    obtain ⟨x_min, _, hx_min⟩ := isCompact_Icc.exists_isMinOn hI_ne hh_cont.continuousOn; let h_min
    : ℝ := h x_min
  have hh_min_pos : 0 < h_min := hh_pos x_min
  have h_c1_pos : 0 < (h_min / 12) * δ ^ 3 := (by positivity); let K0 : ℕ := max 1 (Nat.ceil
    (Real.sqrt ((|I_M ^ 3 / 12 - ε| + 1) / ((h_min / 12) * δ ^ 3)))); filter_upwards
    [eventually_ge_atTop K0] with K hK; have hK1 : 1 ≤ K := le_trans (le_max_left 1 _) hK; have
    hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one hK1); have hK2_pos
    : 0 < (K : ℝ) ^ 2 := sq_pos_of_pos hK_pos; have h_Q_bound : ∀ Q : ℝ → ℝ, IsKLevelQuantizer K Q →
    (I_M ^ 3 / 12 - ε) / (K : ℝ) ^ 2 ≤ weightedDistortion h Q := by
    intro Q hQ; rw [div_le_iff₀ hK2_pos, mul_comm (weightedDistortion h Q)]; have h_trunc_le :=
      truncatedDistortion_le_weightedDistortion hh_cont hh_pos hh_int hhx2_int hQ M; obtain ⟨L, ⟨_,
      hLK⟩, pts, hpts0, hptsL, hpts_mono, h_part_le⟩ :=
      exists_partition_sum_cube_le_truncatedDistortion hh_cont hh_pos hM hQ; let m_ℓ : Fin L → ℝ :=
      fun ℓ ↦ sInf (h '' Set.Icc (pts ℓ.castSucc) (pts ℓ.succ)); let d_ℓ : Fin L → ℝ := fun ℓ ↦ pts
      ℓ.succ - pts ℓ.castSucc; have hm_nonneg : ∀ ℓ : Fin L, 0 ≤ m_ℓ ℓ := (by
        intro ℓ
        refine Real.sInf_nonneg ?_
        rintro _ ⟨x, _, rfl⟩
        exact (hh_pos x).le);
      have hd_nonneg : ∀ ℓ : Fin L,
      0 ≤ d_ℓ ℓ := fun ℓ ↦ sub_nonneg.2 (hpts_mono (Fin.castSucc_le_succ ℓ)); change (1 / 12) * ∑ ℓ
      : Fin L, m_ℓ ℓ * d_ℓ ℓ ^ 3 ≤ truncatedDistortion h M Q at h_part_le; by_cases h_mesh : ∀ ℓ :
      Fin L, pts ℓ.succ - pts ℓ.castSucc ≤ δ
    · have h_lem8 := truncatedIntegralConst_sub_le_sum_min_cubeRoot hh_cont hh_pos pts hpts0 hptsL
        hpts_mono h_mesh; let a : Fin L → ℝ := fun ℓ ↦ (m_ℓ ℓ) ^ ((1 : ℝ) / 3) * d_ℓ ℓ; have
        ha_nonneg : ∀ ℓ : Fin L, 0 ≤ a ℓ := fun ℓ ↦ mul_nonneg (Real.rpow_nonneg (hm_nonneg ℓ) _)
        (hd_nonneg ℓ); have ha_cube : ∀ ℓ : Fin L, (a ℓ) ^ 3 = m_ℓ ℓ * d_ℓ ℓ ^ 3 := (by
          intro ℓ
          dsimp [a]
          rw [mul_pow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (hm_nonneg ℓ)]
          norm_num);
        have h_holder := sum_cubed_le_sq_mul_sum_cube hLK ha_nonneg; simp_rw [ha_cube] at h_holder;
        have h_cube_le : (I_M - 2 * M * modulusCubeRoot h M δ) ^ 3 / 12 ≤ (∑ ℓ : Fin L, a ℓ) ^ 3 /
        12 := h_cube_mono h_lem8; have h_trunc_mul := mul_le_mul_of_nonneg_left (h_part_le.trans
        h_trunc_le) hK2_pos.le; linarith
    · push Not at h_mesh; rcases h_mesh with ⟨ℓ0, hℓ0⟩; have h_single := Finset.single_le_sum (fun ℓ
        _ ↦ mul_nonneg (hm_nonneg ℓ) (pow_nonneg (hd_nonneg ℓ) 3)) (Finset.mem_univ ℓ0); have
        h_inf_ge : h_min ≤ m_ℓ ℓ0 := by
        have ha_ge : -M ≤ pts ℓ0.castSucc := (by rw [← hpts0]; exact hpts_mono (Fin.zero_le _));
          have hb_le : pts ℓ0.succ ≤ M := (by rw [← hptsL]; exact hpts_mono (Fin.le_last _)); have
          hab : pts ℓ0.castSucc ≤ pts ℓ0.succ := hpts_mono (Fin.castSucc_le_succ ℓ0); refine
          le_csInf ⟨h (pts ℓ0.castSucc), pts ℓ0.castSucc, ⟨le_rfl, hab⟩, rfl⟩ ?_
        rintro _ ⟨x, hx, rfl⟩; exact hx_min ⟨ha_ge.trans hx.1, hx.2.trans hb_le⟩
      have h_prod_ge : h_min * δ ^ 3 ≤ m_ℓ ℓ0 * d_ℓ ℓ0 ^ 3 := mul_le_mul h_inf_ge (pow_le_pow_left₀
        hδ_pos.le hℓ0.le 3) (by positivity) (hh_min_pos.le.trans h_inf_ge); have h_wd_ge : (h_min /
        12) * δ ^ 3 ≤ weightedDistortion h Q := (by linarith); have hK_ge_sqrt : Real.sqrt ((|I_M ^
        3 / 12 - ε| + 1) / ((h_min / 12) * δ ^ 3)) ≤ (K : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2
        (le_trans (le_max_right 1 _) hK)); have hK2_ge : (|I_M ^ 3 / 12 - ε| + 1) / ((h_min / 12) *
          δ ^ 3) ≤ (K : ℝ) ^ 2 := (by
          rw [← Real.sq_sqrt (show 0 ≤ (|I_M ^ 3 / 12 - ε| + 1) / ((h_min / 12) * δ ^ 3) by
            positivity)]
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hK_ge_sqrt 2);
        linarith [(div_le_iff₀ h_c1_pos).1 hK2_ge,
        mul_le_mul_of_nonneg_left h_wd_ge hK2_pos.le, le_abs_self (I_M ^ 3 / 12 - ε)]
  have h_ne : {d : ℝ | ∃ Q : ℝ → ℝ, IsKLevelQuantizer K Q ∧ d = weightedDistortion h Q}.Nonempty :=
    ⟨weightedDistortion h (fun _ ↦ 0), fun _ ↦ 0, ⟨measurable_const, {0}, by simp [hK1], (by
      rintro _ ⟨x, rfl⟩
      simp)⟩, rfl⟩; exact (div_le_iff₀' hK2_pos).1 (le_csInf h_ne fun d ⟨Q, hQ, hd⟩ ↦ hd ▸
    h_Q_bound Q hQ)

/-! ### Bennett High-Rate Integral Limit and Optimal Scalar High-Rate Theorem -/
/-- Companding tail regularity condition: there exists $c > 0$ such that for all $x, y \in
\mathbb{R}$ with $G(x)/2 \le G(y) \le 1 - (1 - G(x))/2$, we have $\lambda(y) \ge c \lambda(x)$. -/
def HasRegularCompandingTail (lam : ℝ → ℝ) : Prop := ∃ c > 0, ∀ x y : ℝ, compressorCDF lam x / 2 ≤
    compressorCDF lam y → compressorCDF lam y ≤ 1 - (1 - compressorCDF lam x) / 2 → c * lam x ≤ lam
    y
private theorem exists_compressorCDF_sub_eq_mul_sub {lam : ℝ → ℝ} (hlam : IsPointDensity lam) (a b :
    ℝ) : ∃ y, min a b ≤ y ∧ y ≤ max a b ∧ compressorCDF lam a - compressorCDF lam b = lam y * (a -
    b) := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · obtain ⟨y, hy, hderiv⟩ := exists_hasDerivAt_eq_slope (compressorCDF lam) lam hlt
      (continuous_compressorCDF hlam).continuousOn (fun z _ ↦ hasDerivAt_compressorCDF hlam z);
      refine ⟨y, by rw [min_eq_left hlt.le]; exact hy.1.le, by rw [max_eq_right hlt.le]; exact
      hy.2.le, ?_⟩; have h1 : lam y * (b - a) = compressorCDF lam b - compressorCDF lam a := (by
        rw [hderiv, div_mul_cancel₀ _ (sub_pos.2 hlt).ne']);
      linarith
  · exact ⟨a, by simp, by simp, by ring⟩
  · obtain ⟨y, hy, hderiv⟩ := exists_hasDerivAt_eq_slope (compressorCDF lam) lam hgt
      (continuous_compressorCDF hlam).continuousOn (fun z _ ↦ hasDerivAt_compressorCDF hlam z);
      refine ⟨y, by rw [min_eq_right hgt.le]; exact hy.1.le, by rw [max_eq_left hgt.le]; exact
      hy.2.le, ?_⟩; rw [hderiv, div_mul_cancel₀ _ (sub_pos.2 hgt).ne']
/-- Under `HasRegularCompandingTail`, the companding quantization error is globally bounded by
$|x - Q_{K,\lambda}(x)| \le 1 / (2 c K \lambda(x))$ for all $K \ge 2$ and $x \in \mathbb{R}$. -/
theorem abs_sub_compandingQuantizer_le {lam : ℝ → ℝ} (hlam : IsPointDensity lam) (htail :
    HasRegularCompandingTail lam) : ∃ c > 0, ∀ K ≥ 2, ∀ x : ℝ,
      |x - compandingQuantizer lam K x| ≤ 1 / (2 * c * (K : ℝ) * lam x) := by
  rcases htail with ⟨c, hc_pos, htail_c⟩; refine ⟨c, hc_pos, fun K hK x ↦ ?_⟩; have hK_ge2 : (2 : ℝ)
    ≤ (K : ℝ) := Nat.ofNat_le_cast.2 hK; have hK_pos : (0 : ℝ) < (K : ℝ) := (by linarith); set u : ℝ
    := compressorCDF lam x; have hu : 0 < u ∧ u < 1 := compressorCDF_mem_Ioo hlam x; set m : ℤ :=
    Int.floor ((K : ℝ) * u); have hm_le : (m : ℝ) ≤ (K : ℝ) * u := Int.floor_le ((K : ℝ) * u); have
    hm_lt : (K : ℝ) * u < (m : ℝ) + 1 := Int.lt_floor_add_one ((K : ℝ) * u); have hm_nonneg : (0 :
    ℝ) ≤ (m : ℝ) := by
    exact_mod_cast Int.floor_nonneg.2 (mul_pos hK_pos hu.1).le
  have hm_ub : (m : ℝ) ≤ (K : ℝ) - 1 := by
    have : m < (K : ℤ) := (by rw [Int.floor_lt, Int.cast_natCast]; nlinarith [hu.2]); have : m ≤ (K
      : ℤ) - 1 := (by omega)
    exact_mod_cast this
  set v : ℝ := ((m : ℝ) + 1 / 2) / (K : ℝ); have hv_Ioo : v ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos (by
    linarith) hK_pos, (div_lt_one hK_pos).2 (by linarith)⟩; set q : ℝ := compandingQuantizer lam K
    x; have hcdf_q : compressorCDF lam q = v := compressorCDF_compressorInv hlam hv_Ioo; have
    huv_diff : |u - v| ≤ 1 / (2 * (K : ℝ)) := (by
      have h1 : |(K : ℝ) * u - ((m : ℝ) + 1 / 2)| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
      have h2 : u - v = ((K : ℝ) * u - ((m : ℝ) + 1 / 2)) / (K : ℝ) := (by dsimp [v]; field_simp)
      rw [h2, abs_div, abs_of_pos hK_pos, div_le_iff₀ hK_pos]
      exact h1.trans_eq (by field_simp));
    have hv_low : u / 2 ≤ v := by
    rcases le_or_gt (1 : ℝ) (m : ℝ) with hm1 | hm1
    · rw [le_div_iff₀ hK_pos]; linarith
    · have hm0 : (m : ℝ) = 0 := by
        have h_lt1 : m < 1 := (by
          exact_mod_cast hm1);
        have h_ge0 : 0 ≤ m := (by exact_mod_cast hm_nonneg); have : m = 0 := (by omega)
        exact_mod_cast this
      rw [le_div_iff₀ hK_pos]; linarith
  have hv_high : v ≤ 1 - (1 - u) / 2 := by
    rcases le_or_gt (m : ℝ) ((K : ℝ) - 2) with hm2 | hm2
    · rw [div_le_iff₀ hK_pos]; linarith
    · have hmK1 : (m : ℝ) = (K : ℝ) - 1 := by
        have h_gt : (K : ℤ) - 2 < m := (by
          exact_mod_cast hm2);
        have h_le : m ≤ (K : ℤ) - 1 := (by
          exact_mod_cast hm_ub);
        have : m = (K : ℤ) - 1 := (by omega)
        exact_mod_cast this
      rw [div_le_iff₀ hK_pos]; linarith
  obtain ⟨y, hy1, hy2, hy_eq⟩ := exists_compressorCDF_sub_eq_mul_sub hlam x q; rw [hcdf_q] at hy_eq;
    have hcdf_y_low : u / 2 ≤ compressorCDF lam y := by
    have h_min : min u v ≤ compressorCDF lam y := by
      rw [← hcdf_q]; rcases le_total x q with hxq | hqx
      · rw [min_eq_left hxq] at hy1; rw [min_eq_left ((strictMono_compressorCDF hlam).monotone
          hxq)]; exact (strictMono_compressorCDF hlam).monotone hy1
      · rw [min_eq_right hqx] at hy1; rw [min_eq_right ((strictMono_compressorCDF hlam).monotone
          hqx)]; exact (strictMono_compressorCDF hlam).monotone hy1
    exact (le_min (by linarith [hu.1]) hv_low).trans h_min
  have hcdf_y_high : compressorCDF lam y ≤ 1 - (1 - u) / 2 := by
    have h_max : compressorCDF lam y ≤ max u v := by
      rw [← hcdf_q]; rcases le_total x q with hxq | hqx
      · rw [max_eq_right hxq] at hy2; rw [max_eq_right ((strictMono_compressorCDF hlam).monotone
          hxq)]; exact (strictMono_compressorCDF hlam).monotone hy2
      · rw [max_eq_left hqx] at hy2; rw [max_eq_left ((strictMono_compressorCDF hlam).monotone
          hqx)]; exact (strictMono_compressorCDF hlam).monotone hy2
    exact h_max.trans (max_le (by linarith [hu.2]) hv_high)
  have hlam_y : c * lam x ≤ lam y := htail_c x y hcdf_y_low hcdf_y_high; have h_abs_eq : lam y * |x
    - q| = |u - v| := (by rw [← abs_of_pos (hlam.pos y), ← abs_mul, ← hy_eq]); have h_mul_le : (c *
    lam x) * |x - q| ≤ 1 / (2 * (K : ℝ)) := (mul_le_mul_of_nonneg_right hlam_y (abs_nonneg _)).trans
    (h_abs_eq.trans_le huv_diff); have h_clam_pos : 0 < c * lam x := mul_pos hc_pos (hlam.pos x); rw
    [← le_div_iff₀' h_clam_pos] at h_mul_le; exact h_mul_le.trans_eq (by rw [div_div]; ring)
private theorem abs_setIntegral_sub_le_of_abs_sub_le {f g : ℝ → ℝ} {a b B : ℝ} (hab : a ≤ b) (hf :
    Continuous f) (hg : Continuous g) (hB : ∀ x ∈ Set.Icc a b, |f x - g x| ≤ B) :
    |(∫ x in Set.Icc a b, f x) - (∫ x in Set.Icc a b, g x)| ≤ B * (b - a) := by
  have hc : Continuous (fun _ : ℝ ↦ B) := continuous_const; have h1 : (∫ x in Set.Icc a b, (g x -
    B)) ≤ ∫ x in Set.Icc a b, f x := setIntegral_mono_on ((hg.sub hc).integrableOn_Icc (μ :=
    volume)) (hf.integrableOn_Icc (μ := volume)) measurableSet_Icc fun x hx ↦ by linarith [(abs_le.1
    (hB x hx)).1]
  have h2 : (∫ x in Set.Icc a b, f x) ≤ ∫ x in Set.Icc a b, (g x + B) := setIntegral_mono_on
    (hf.integrableOn_Icc (μ := volume)) ((hg.add hc).integrableOn_Icc (μ := volume))
    measurableSet_Icc fun x hx ↦ by linarith [(abs_le.1 (hB x hx)).2]
  rw [integral_sub (hg.integrableOn_Icc (μ := volume)) (hc.integrableOn_Icc (μ := volume)),
    setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul, mul_comm (b - a)] at h1; rw
    [integral_add (hg.integrableOn_Icc (μ := volume)) (hc.integrableOn_Icc (μ := volume)),
    setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul, mul_comm (b - a)] at h2; exact
    abs_le.2 ⟨by linarith, by linarith⟩
private theorem setIntegral_Icc_split_three {g : ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) (hg : IntegrableOn g (Set.Icc a d)) : (∫ x in Set.Icc a d, g x) = (∫ x in Set.Icc
    a b, g x) + (∫ x in Set.Icc b c, g x) + (∫ x in Set.Icc c d, g x) := by
  let f : Fin 4 → ℝ := ![a, b, c, d]; have hf : Monotone f := (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;> linarith);
  have h := sum_fin_setIntegral_Icc 3 f hf hg; rw
    [Fin.sum_univ_three] at h; simpa [f] using h.symm
/-- Truncated Bennett high-rate integral limit on any compact interval $[-M, M]$ ($M > 0$):
$\lim_{K \to \infty} K^2 D_M(Q_{K,\lambda}) =
\frac{1}{12} \int_{-M}^M \frac{h(x)}{\lambda(x)^2}\,\mathrm{d}x$. -/
theorem tendsto_truncatedDistortion_compandingQuantizer {h lam : ℝ → ℝ} (hh_cont : Continuous h)
    (hh_pos : ∀ x, 0 < h x) (hlam : IsPointDensity lam) {M : ℝ} (hM : 0 < M) : Tendsto (fun K : ℕ ↦
    (K : ℝ) ^ 2 * truncatedDistortion h M (compandingQuantizer lam K)) atTop (𝓝 ((1 / 12) * ∫ x in
    Set.Icc (-M) M, h x / (lam x) ^ 2)) := by
  let I_big : Set ℝ := Set.Icc (-M - 1) (M + 1); have hI_ne : I_big.Nonempty := ⟨0, by linarith, by
    linarith⟩; obtain ⟨x_min, _, hx_min⟩ := isCompact_Icc.exists_isMinOn hI_ne
    hlam.continuous.continuousOn; obtain ⟨x_max, _, hx_max⟩ := isCompact_Icc.exists_isMaxOn hI_ne
    hh_cont.continuousOn; set lam_min : ℝ := lam x_min; set h_max : ℝ := h x_max; have hlam_min_pos
    : 0 < lam_min := hlam.pos x_min
  have hh_max_pos : 0 < h_max := hh_pos x_max; let g : ℝ → ℝ := fun x ↦ h x / (lam x) ^ 2; have
    hg_cont : Continuous g := hh_cont.div (hlam.continuous.pow 2) fun x ↦ pow_ne_zero 2
    (hlam.ne_zero x); have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦ div_nonneg (hh_pos x).le (sq_nonneg
    _); obtain ⟨C_M, K_M, hCM_pos, hKM_ge, h_cell_bounds⟩ :=
    exists_reproPoint_sub_cellMidpoint_bound hlam hM; rw [Metric.tendsto_atTop]; intro ε hε; let
    C_fac : ℝ := (1 / lam_min ^ 2 + 1 + 1 / 12) * (2 * M + 2); have hC_fac_pos : 0 < C_fac := (by
      positivity);
    set η : ℝ := (ε / 2) / C_fac; have hη_pos : 0 < η := div_pos (half_pos hε)
    hC_fac_pos; have h_uc_h := (isCompact_Icc (a := -M - 1) (b := M +
    1)).uniformContinuousOn_of_continuous hh_cont.continuousOn; have h_uc_g := (isCompact_Icc (a :=
    -M - 1) (b := M + 1)).uniformContinuousOn_of_continuous hg_cont.continuousOn; obtain ⟨δ1,
    hδ1_pos, hδ1_uc⟩ := Metric.uniformContinuousOn_iff.1 h_uc_h η hη_pos; obtain ⟨δ2, hδ2_pos,
    hδ2_uc⟩ := Metric.uniformContinuousOn_iff.1 h_uc_g η hη_pos; set δ : ℝ := min δ1 δ2 / 2; have
    hδ_pos : 0 < δ := half_pos (lt_min hδ1_pos hδ2_pos); let K1 : ℕ := Nat.ceil (1 / (δ * lam_min))
    + 1; let K2 : ℕ := Nat.ceil (Real.sqrt (h_max * C_M ^ 2 / (η * lam_min ^ 4))) + 1; let K3 : ℕ :=
    Nat.ceil (8 * h_max / (ε * lam_min ^ 3)) + 1; refine ⟨max (max K_M K1) (max K2 K3), fun K hK ↦
    ?_⟩; have hK_KM : K_M ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK; have
    hK_K1 : K1 ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK; have hK_K2 : K2 ≤
    K := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hK; have hK_K3 : K3 ≤ K :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hK; have hK1_le : 1 ≤ K := le_trans
    (by omega : 1 ≤ K_M) hK_KM; have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le
    Nat.zero_lt_one hK1_le); have hK_δ : 1 / ((K : ℝ) * lam_min) ≤ δ := (by
      have hgt : 1 / (δ * lam_min) < (K : ℝ) := (Nat.le_ceil _).trans_lt (lt_of_lt_of_le (by
        dsimp [K1]
        push_cast
        linarith) (Nat.cast_le.2 hK_K1))
      rw [div_le_iff₀ (mul_pos hK_pos hlam_min_pos)]
      have := (div_lt_iff₀ (mul_pos hδ_pos hlam_min_pos)).1 hgt
      nlinarith);
    have hK_η : h_max * C_M ^ 2 / ((K
    : ℝ) ^ 2 * lam_min ^ 4) ≤ η := (by
      have hgt : Real.sqrt (h_max * C_M ^ 2 / (η * lam_min ^ 4)) < (K : ℝ) := (Nat.le_ceil
        _).trans_lt (lt_of_lt_of_le (by
        dsimp [K2]
        push_cast
        linarith) (Nat.cast_le.2 hK_K2))
      have h_nonneg : 0 ≤ h_max * C_M ^ 2 / (η * lam_min ^ 4) := (by positivity)
      have h_sq : h_max * C_M ^ 2 / (η * lam_min ^ 4) ≤ (K : ℝ) ^ 2 := (by
        rw [← Real.sq_sqrt h_nonneg]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hgt.le 2)
      rw [div_le_iff₀ (by positivity)]
      have := (div_le_iff₀ (by positivity)).1 h_sq
      nlinarith);
    have hK_bd : 4 *
    (h_max / lam_min ^ 2) * (1 / ((K : ℝ) * lam_min)) < ε / 2 := (by
      have hgt : 8 * h_max / (ε * lam_min ^ 3) < (K : ℝ) := (Nat.le_ceil _).trans_lt
        (lt_of_lt_of_le (by
        dsimp [K3]
        push_cast
        linarith) (Nat.cast_le.2 hK_K3))
      have h1 := (div_lt_iff₀ (by positivity)).1 hgt
      have h2 : 4 * (h_max / lam_min ^ 2) * (1 / ((K : ℝ) * lam_min)) = (4 * h_max) / ((K : ℝ) *
        lam_min ^ 3) := (by
        ring)
      rw [h2, div_lt_iff₀ (by positivity)]
      nlinarith);
    obtain ⟨h_cov, h_int_cell⟩ :=
    h_cell_bounds K hK_KM; obtain ⟨i0, ⟨hi01, hi0K⟩, hi0_mem⟩ := h_cov (-M) ⟨le_rfl, by linarith⟩;
    obtain ⟨i1, ⟨hi11, hi1K⟩, hi1_mem⟩ := h_cov M ⟨by linarith, le_rfl⟩; have hi0_le_i1 : i0 ≤ i1 :=
    (by
      have hcdf := strictMono_compressorCDF hlam (hi0_mem.1.trans_lt ((by
        linarith : -M < M).trans hi1_mem.2))
      rw [compressorCDF_cellBoundary hlam (Nat.sub_pos_of_lt hi01) (lt_trans (Nat.sub_lt
        (zero_lt_one.trans hi01) zero_lt_one) hi0K), compressorCDF_cellBoundary hlam
        (zero_lt_one.trans hi11) hi1K, div_lt_div_iff_of_pos_right hK_pos] at hcdf
      have : i0 - 1 < i1 := Nat.cast_lt.1 hcdf
      omega);
    set L : ℕ := i1 - i0 + 1; have hL_eq : L + i0 = i1 + 1 := (by omega); have hL_pos
    : 0 < L := (by omega); let p : Fin (L + 1) → ℝ := fun j ↦ cellBoundary lam K (i0 - 1 + j.val);
    have hp_eq : ∀ j : Fin (L + 1), p j = cellBoundary lam K (i0 - 1 + j.val) := fun _ ↦ rfl; have
    hp0 : p 0 = cellBoundary lam K (i0 - 1) := (by rw [hp_eq]; simp); have hpL : p (Fin.last L) =
    cellBoundary lam K i1 := (by rw [hp_eq, Fin.val_last]; congr 1; omega); have hp_mono : Monotone
    p := (by
      intro j1 j2 hj
      have hj_val : j1.val ≤ j2.val := hj
      have hj2_lt : j2.val < L + 1 := j2.isLt
      rw [hp_eq, hp_eq, ← (strictMono_compressorCDF hlam).le_iff_le, compressorCDF_cellBoundary
        hlam (by
        omega) (by
          omega), compressorCDF_cellBoundary hlam (by
            omega) (by omega), div_le_div_iff_of_pos_right hK_pos]
      exact Nat.cast_le.2 (by omega));
    have
    hcell_ne : ∀ ℓ : Fin L, (quantCell lam K (i0 + ℓ.val) ∩ Set.Icc (-M) M).Nonempty := by
    intro ℓ; have hℓ_lt : ℓ.val < L := ℓ.isLt; rcases Nat.eq_zero_or_pos ℓ.val with h0 | hpos
    · exact ⟨-M, by simpa [h0] using hi0_mem, le_rfl, by linarith⟩
    · refine ⟨cellBoundary lam K (i0 + ℓ.val - 1), ⟨le_rfl, cellBoundary_lt_cellBoundary hlam (by
        omega) (by omega)⟩, ?_⟩; have h1 : p ⟨1, by omega⟩ ≤ p ℓ.castSucc := hp_mono (Fin.mk_le_mk.2
        hpos); have h2 : p ℓ.castSucc ≤ p ⟨L - 1, by omega⟩ := hp_mono (Fin.mk_le_mk.2 (by omega));
        have hp1 : p ⟨1, by omega⟩ = cellBoundary lam K i0 := (by
          rw [hp_eq]
          change cellBoundary lam K (i0 - 1 + 1) = _
          congr 1
          omega);
        have hpℓ : p ℓ.castSucc = cellBoundary lam K (i0 +
        ℓ.val - 1) := (by rw [hp_eq, Fin.val_castSucc]; congr 1; omega); have hpL1 : p ⟨L - 1, by
        omega⟩ = cellBoundary lam K (i1 - 1) := (by
          rw [hp_eq]
          change cellBoundary lam K (i0 - 1 + (L - 1)) = _
          congr 1
          omega);
        rw [hp1, hpℓ] at h1; rw [hpℓ, hpL1] at h2; exact
        ⟨hi0_mem.2.le.trans h1, h2.trans hi1_mem.1⟩
  let F_K : ℝ → ℝ := fun x ↦ h x * (x - compandingQuantizer lam K x) ^ 2; have hFK_nonneg : ∀ x, 0 ≤
    F_K x := fun x ↦ mul_nonneg (hh_pos x).le (sq_nonneg _); set B_cell : ℝ := (h_max / lam_min ^ 2)
    * (1 / ((K : ℝ) * lam_min)); have h_cell_est : ∀ ℓ : Fin L,
      |(K : ℝ) ^ 2 * (∫ x in Set.Icc (p ℓ.castSucc) (p ℓ.succ), F_K x) -
        (1 / 12) * (∫ x in Set.Icc (p ℓ.castSucc) (p ℓ.succ), g x)| ≤
        (1 / lam_min ^ 2 + 1 + 1 / 12) * η * (p ℓ.succ - p ℓ.castSucc) ∧
      (K : ℝ) ^ 2 * (∫ x in Set.Icc (p ℓ.castSucc) (p ℓ.succ), F_K x) ≤ B_cell ∧
      (1 / 12) * (∫ x in Set.Icc (p ℓ.castSucc) (p ℓ.succ), g x) ≤ B_cell := by
    intro ℓ; have hℓ_lt : ℓ.val < L := ℓ.isLt; set i : ℕ := i0 + ℓ.val; have hi_def : i = i0 + ℓ.val
      := rfl; have hi1' : 1 < i := (by
        omega);
      have hiK' : i < K := (by
        omega);
      set a := p ℓ.castSucc; set b := p ℓ.succ; set r := reproPoint lam K i; set Δ := cellWidth lam
      K i
    have ha_eq : a = cellBoundary lam K (i - 1) := by
      change p ℓ.castSucc = cellBoundary lam K (i0 + ℓ.val - 1)
      rw [hp_eq, Fin.val_castSucc]
      congr 1
      omega
    have hb_eq : b = cellBoundary lam K i := by
      change p ℓ.succ = cellBoundary lam K (i0 + ℓ.val)
      rw [hp_eq, Fin.val_succ]
      congr 1
      omega
    have hΔ_eq : b - a = Δ := by rw [ha_eq, hb_eq]; rfl
    have hab : a ≤ b := hp_mono
      (Fin.castSucc_le_succ ℓ); obtain ⟨hsub_I, _, _, h_mom2⟩ := h_int_cell i hi1' hiK' (hcell_ne
      ℓ); obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_cellWidth_eq hlam hi1' hiK'; have hξ_Icc : ξ ∈ Set.Icc
      a b := (by rw [ha_eq, hb_eq]; exact ⟨hξ_mem.1, hξ_mem.2.le⟩); have hJ_big : Set.Icc a b ⊆
      I_big := (by rw [ha_eq, hb_eq]; exact hsub_I); have hΔ_le_inv : Δ ≤ 1 / ((K : ℝ) * lam_min) :=
      (by
        rw [show Δ = cellWidth lam K i from rfl, hξ_eq]
        exact one_div_le_one_div_of_le (mul_pos hK_pos hlam_min_pos) (mul_le_mul_of_nonneg_left
          (hx_min (hJ_big hξ_Icc)) hK_pos.le));
      have
      hΔ_le_δ : Δ ≤ δ := hΔ_le_inv.trans hK_δ; have hΔ_pos : 0 < Δ := cellWidth_pos hlam hi1' hiK';
      have hK2_Δ2 : (K : ℝ) ^ 2 * Δ ^ 2 ≤ 1 / lam_min ^ 2 := (by
        have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΔ_pos.le hΔ_le_inv 2)
          (sq_pos_of_pos hK_pos).le
        have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
        have hlam_ne : lam_min ≠ 0 := hlam_min_pos.ne'
        exact h2.trans_eq (by field_simp));
      have h_q_repro : (∫ x in Set.Icc a b, F_K x) = ∫ x in Set.Icc a
      b, h x * (x - r) ^ 2 := by
      rw [integral_Icc_eq_integral_Ico, integral_Icc_eq_integral_Ico]; refine setIntegral_congr_fun
        measurableSet_Ico fun x hx ↦ ?_
      rw [ha_eq, hb_eq] at hx
      change h x * (x - compandingQuantizer lam K x) ^ 2 = h x * (x - reproPoint lam K i) ^ 2
      rw [compandingQuantizer_eq_reproPoint hlam hi1' hiK' hx]
    have hr_mem : r ∈ Set.Icc a b := (by
      rw [ha_eq, hb_eq]
      have hm := reproPoint_mem_quantCell hlam hi1' hiK'
      exact ⟨hm.1, hm.2.le⟩);
    have h_xr_sq : ∀ x ∈ Set.Icc a b, (x - r) ^ 2 ≤ Δ ^ 2 :=
      (by
        intro x hx
        rw [← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        rw [abs_le, ← hΔ_eq]
        constructor <;> linarith [hx.1, hx.2, hr_mem.1, hr_mem.2]);
      rw [h_q_repro]; refine
      ⟨?_, ?_, ?_⟩
    · have h_diff_h : ∀ x ∈ Set.Icc a b,
          |h x * (x - r) ^ 2 - h ξ * (x - r) ^ 2| ≤ η * Δ ^ 2 := by
        intro x hx; have hxy : dist x ξ < δ1 := (by
          rw [Real.dist_eq]
          have : |x - ξ| ≤ Δ := (by
            rw [abs_le, ← hΔ_eq]
            constructor <;> linarith [hx.1, hx.2, hξ_Icc.1, hξ_Icc.2])
          exact this.trans_lt (hΔ_le_δ.trans_lt ((half_lt_self (lt_min hδ1_pos hδ2_pos)).trans_le
            (min_le_left _ _))));
        have hh_le : |h x - h ξ| ≤ η := (by
          rw [← Real.dist_eq]
          exact (hδ1_uc x (hJ_big hx) ξ (hJ_big hξ_Icc) hxy).le);
        rw [← sub_mul, abs_mul, abs_of_nonneg
          (sq_nonneg (x - r))]; exact mul_le_mul hh_le (h_xr_sq x hx) (sq_nonneg _) hη_pos.le
      have h_est1 := abs_setIntegral_sub_le_of_abs_sub_le hab (by fun_prop) (by fun_prop) h_diff_h
      rw [integral_const_mul, hΔ_eq] at h_est1
      have h_diff_g : ∀ x ∈ Set.Icc a b, |g x - g ξ| ≤ η := by
        intro x hx; have hxy : dist x ξ < δ2 := (by
          rw [Real.dist_eq]
          have : |x - ξ| ≤ Δ := (by
            rw [abs_le, ← hΔ_eq]
            constructor <;> linarith [hx.1, hx.2, hξ_Icc.1, hξ_Icc.2])
          exact this.trans_lt (hΔ_le_δ.trans_lt ((half_lt_self (lt_min hδ1_pos hδ2_pos)).trans_le
            (min_le_right _ _))));
        rw [← Real.dist_eq]; exact (hδ2_uc x (hJ_big hx) ξ (hJ_big hξ_Icc) hxy).le
      have h_est3 := abs_setIntegral_sub_le_of_abs_sub_le hab hg_cont continuous_const h_diff_g
      rw [setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul, hΔ_eq] at h_est3
      have h_int_eq : (∫ x in Set.Icc a b, (x - r) ^ 2) = ∫ x in cellBoundary lam K (i -
        1)..cellBoundary lam K i, (x - r) ^ 2 := (by
        rw [ha_eq, hb_eq, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (ha_eq ▸
          hb_eq ▸ hab)])
      rw [← h_int_eq] at h_mom2
      have h_alg : (K : ℝ) ^ 2 * (h ξ * (Δ ^ 3 / 12)) = (1 / 12) * (Δ * g ξ) := by
        dsimp [g, Δ]; have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'; have hlam_ne : lam ξ ≠ 0 :=
          hlam.ne_zero ξ
        calc
          (K : ℝ) ^ 2 * (h ξ * (cellWidth lam K i ^ 3 / 12))
            = ((1 / 12) * cellWidth lam K i * h ξ) * ((K : ℝ) ^ 2 * (1 / ((K : ℝ) * lam ξ)) ^ 2) :=
            by rw [← hξ_eq]; ring
          _ = (1 / 12) * (cellWidth lam K i * (h ξ / (lam ξ) ^ 2)) := by field_simp
      have h_est2 :
          |(K : ℝ) ^ 2 * (h ξ * ∫ x in Set.Icc a b, (x - r) ^ 2) -
            (K : ℝ) ^ 2 * (h ξ * (Δ ^ 3 / 12))| ≤ η * Δ := by
        rw [← mul_sub, ← mul_sub, ← mul_assoc, abs_mul, abs_of_pos (mul_pos (sq_pos_of_pos hK_pos)
          (hh_pos ξ))]; have h_step1 : (K : ℝ) ^ 2 * h ξ * |(∫ x in Set.Icc a b, (x - r) ^ 2) - Δ ^
          3 / 12| ≤ (K : ℝ) ^ 2 * h_max * (C_M ^ 2 * Δ ^ 5) := mul_le_mul (mul_le_mul_of_nonneg_left
          (hx_max (hJ_big hξ_Icc)) (sq_pos_of_pos hK_pos).le) h_mom2 (abs_nonneg _) (by positivity);
          have h_Δ4 : Δ ^ 4 ≤ 1 / ((K : ℝ) ^ 4 * lam_min ^ 4) := (pow_le_pow_left₀ hΔ_pos.le
          hΔ_le_inv 4).trans_eq (by ring); have h_step2 : (K : ℝ) ^ 2 * h_max * (C_M ^ 2 * Δ ^ 5) ≤
          (h_max * C_M ^ 2 / ((K : ℝ) ^ 2 * lam_min ^ 4)) * Δ := (by
            rw [show Δ ^ 5 = Δ ^ 4 * Δ by ring]
            have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_Δ4 (by
              positivity : (0 : ℝ) ≤ (K : ℝ) ^ 2 * h_max * C_M ^ 2)) hΔ_pos.le
            have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
            have hlam_ne : lam_min ≠ 0 := hlam_min_pos.ne'
            exact (le_trans (by ring_nf; exact le_rfl) hm).trans_eq (by field_simp));
          exact (h_step1.trans h_step2).trans
          (mul_le_mul_of_nonneg_right hK_η hΔ_pos.le)
      have h_est1_K :
          |(K : ℝ) ^ 2 * (∫ x in Set.Icc a b, h x * (x - r) ^ 2) -
            (K : ℝ) ^ 2 * (h ξ * ∫ x in Set.Icc a b, (x - r) ^ 2)| ≤
            (1 / lam_min ^ 2) * η * Δ := by
        rw [← mul_sub, abs_mul, abs_of_pos (sq_pos_of_pos hK_pos)]
        calc
          (K : ℝ) ^ 2 * |(∫ x in Set.Icc a b, h x * (x - r) ^ 2) -
              h ξ * ∫ x in Set.Icc a b, (x - r) ^ 2|
            ≤ ((K : ℝ) ^ 2 * Δ ^ 2) * (η * Δ) :=
              (mul_le_mul_of_nonneg_left h_est1 (sq_pos_of_pos hK_pos).le).trans_eq (by ring)
          _ ≤ (1 / lam_min ^ 2) * η * Δ :=
              (mul_le_mul_of_nonneg_right hK2_Δ2 (by positivity)).trans_eq (by ring)
      have h_est3_12 :
          |(1 / 12) * (Δ * g ξ) - (1 / 12) * ∫ x in Set.Icc a b, g x| ≤ (1 / 12) * η * Δ := by
        rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 12), abs_sub_comm]; linarith
          [mul_le_mul_of_nonneg_left h_est3 (by norm_num : (0 : ℝ) ≤ 1 / 12)]
      rw [hΔ_eq]
      have h_tri1 := abs_sub_le ((K : ℝ) ^ 2 * ∫ x in Set.Icc a b, h x * (x - r) ^ 2)
        ((K : ℝ) ^ 2 * (h ξ * ∫ x in Set.Icc a b, (x - r) ^ 2))
        ((1 / 12) * ∫ x in Set.Icc a b, g x)
      have h_tri2 := abs_sub_le ((K : ℝ) ^ 2 * (h ξ * ∫ x in Set.Icc a b, (x - r) ^ 2))
        ((K : ℝ) ^ 2 * (h ξ * (Δ ^ 3 / 12)))
        ((1 / 12) * ∫ x in Set.Icc a b, g x)
      rw [h_alg] at h_tri2 h_est2
      linarith
    · have h_cont_lhs : Continuous (fun x : ℝ ↦ h x * (x - r) ^ 2) := (by fun_prop); have h_cont_rhs
        : Continuous (fun _ : ℝ ↦ h_max * Δ ^ 2) := continuous_const; have h_int_le :=
        setIntegral_mono_on (h_cont_lhs.integrableOn_Icc (μ := volume)) (h_cont_rhs.integrableOn_Icc
        (μ := volume)) measurableSet_Icc fun x hx ↦ mul_le_mul (hx_max (hJ_big hx)) (h_xr_sq x hx)
        (sq_nonneg _) hh_max_pos.le; rw [setIntegral_const, Real.volume_real_Icc_of_le hab,
        smul_eq_mul, hΔ_eq] at h_int_le
      calc
        (K : ℝ) ^ 2 * ∫ x in Set.Icc a b, h x * (x - r) ^ 2
          ≤ h_max * ((K : ℝ) ^ 2 * Δ ^ 2) * Δ :=
            (mul_le_mul_of_nonneg_left h_int_le (sq_pos_of_pos hK_pos).le).trans_eq (by ring)
        _ ≤ B_cell := (mul_le_mul (mul_le_mul_of_nonneg_left hK2_Δ2 hh_max_pos.le)
            hΔ_le_inv hΔ_pos.le (by positivity)).trans_eq (by dsimp [B_cell]; ring)
    · have hc : Continuous (fun _ : ℝ ↦ h_max / lam_min ^ 2) := continuous_const; have h_int_le :=
        setIntegral_mono_on (hg_cont.integrableOn_Icc (μ := volume)) (hc.integrableOn_Icc (μ :=
        volume)) measurableSet_Icc fun x hx ↦ div_le_div₀ hh_max_pos.le (hx_max (hJ_big hx))
        (sq_pos_of_pos hlam_min_pos) (pow_le_pow_left₀ hlam_min_pos.le (hx_min (hJ_big hx)) 2); rw
        [setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul, hΔ_eq] at h_int_le; have
        h_prod := (h_int_le.trans (mul_le_mul_of_nonneg_right hΔ_le_inv (by positivity))).trans_eq
        (mul_comm _ _); have hB_pos : 0 ≤ B_cell := (by dsimp [B_cell]; positivity); dsimp [B_cell]
        at hB_pos ⊢; linarith
  have h_Q_int : ∀ a b : ℝ, IntegrableOn F_K (Set.Icc a b) := (by
    intro a b
    rcases exists_finset_range_compandingQuantizer_subset hlam hK1_le with ⟨S, _, hS⟩
    exact integrableOn_weighted_sq_of_range_subset hh_cont (measurable_compandingQuantizer hlam K)
      hS a b);
  have h_sum_Q := sum_fin_setIntegral_Icc L p hp_mono (h_Q_int (p 0) (p (Fin.last L))); have
    h_sum_g := sum_fin_setIntegral_Icc L p hp_mono (hg_cont.integrableOn_Icc (μ := volume)); have
    h_sum_len := sum_fin_sub L p; have h_len_le : p (Fin.last L) - p 0 ≤ 2 * M + 2 := (by
      have h0_big := (h_int_cell i0 hi01 hi0K ⟨-M, hi0_mem, le_rfl, by linarith⟩).1 ⟨le_rfl,
        (cellBoundary_lt_cellBoundary hlam hi01 hi0K).le⟩
      have h1_big := (h_int_cell i1 hi11 hi1K ⟨M, hi1_mem, by linarith, le_rfl⟩).1
        ⟨(cellBoundary_lt_cellBoundary hlam hi11 hi1K).le, le_rfl⟩
      rw [hp0, hpL]
      linarith [h0_big.1, h1_big.2]);
    have h_main_diff :
      |(K : ℝ) ^ 2 * (∫ x in Set.Icc (p 0) (p (Fin.last L)), F_K x) -
        (1 / 12) * (∫ x in Set.Icc (p 0) (p (Fin.last L)), g x)| ≤ ε / 2 := by
    rw [← h_sum_Q, ← h_sum_g, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc
      |∑ ℓ : Fin L, ((K : ℝ) ^ 2 * (∫ x in Set.Icc (p ℓ.castSucc) (p ℓ.succ), F_K x) -
          (1 / 12) * (∫ x in Set.Icc (p ℓ.castSucc) (p ℓ.succ), g x))|
        ≤ ∑ ℓ : Fin L, (1 / lam_min ^ 2 + 1 + 1 / 12) * η * (p ℓ.succ - p ℓ.castSucc) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ (h_cell_est ℓ).1)
      _ = (1 / lam_min ^ 2 + 1 + 1 / 12) * η * (p (Fin.last L) - p 0) := by
          rw [← Finset.mul_sum, h_sum_len]
      _ ≤ (1 / lam_min ^ 2 + 1 + 1 / 12) * η * (2 * M + 2) :=
          mul_le_mul_of_nonneg_left h_len_le (by positivity)
      _ = ε / 2 := by
          rw [show (1 / lam_min ^ 2 + 1 + 1 / 12) * η * (2 * M + 2) = η * C_fac by
            dsimp [C_fac]; ring]
          exact div_mul_cancel₀ _ hC_fac_pos.ne'
  have hp0_le_M : p 0 ≤ -M := (by rw [hp0]; exact hi0_mem.1); have hM_le_pL : M ≤ p (Fin.last L) :=
    (by
      rw [hpL]
      exact hi1_mem.2.le);
    have h_split_Q := setIntegral_Icc_split_three hp0_le_M (by
      linarith) hM_le_pL (h_Q_int (p 0) (p (Fin.last L))); have h_split_g :=
    setIntegral_Icc_split_three hp0_le_M (by linarith) hM_le_pL (hg_cont.integrableOn_Icc (μ :=
    volume)); let ℓ0 : Fin L := ⟨0, hL_pos⟩; let ℓ1 : Fin L := ⟨L - 1, Nat.sub_lt hL_pos
    Nat.zero_lt_one⟩; have h_sub0 : Set.Icc (p 0) (-M) ⊆ Set.Icc (p ℓ0.castSucc) (p ℓ0.succ) := (by
      have h1 : p ℓ0.castSucc = p 0 := rfl
      have h2 : p ℓ0.succ = cellBoundary lam K i0 := (by
        rw [hp_eq, Fin.val_succ]
        change cellBoundary lam K (i0 - 1 + (0 + 1)) = _
        congr 1
        omega)
      rw [h1, h2]
      exact Set.Icc_subset_Icc_right hi0_mem.2.le);
    have h_sub1 : Set.Icc M (p (Fin.last L))
    ⊆ Set.Icc (p ℓ1.castSucc) (p ℓ1.succ) := (by
      have h1 : p ℓ1.castSucc = cellBoundary lam K (i1 - 1) := (by
        rw [hp_eq, Fin.val_castSucc]
        change cellBoundary lam K (i0 - 1 + (L - 1)) = _
        congr 1
        omega)
      have h2 : p ℓ1.succ = p (Fin.last L) := (by
        rw [hpL, hp_eq, Fin.val_succ]
        change cellBoundary lam K (i0 - 1 + (L - 1 + 1)) = _
        congr 1
        omega)
      rw [h1, h2]
      exact Set.Icc_subset_Icc_left hi1_mem.1);
  have h_bd_Q1 : (K : ℝ) ^ 2 * (∫ x in Set.Icc (p 0) (-M), F_K x) ≤ B_cell :=
    (mul_le_mul_of_nonneg_left (setIntegral_mono_set (h_Q_int _ _)
      (Eventually.of_forall hFK_nonneg) h_sub0.eventuallySubset)
      (sq_pos_of_pos hK_pos).le).trans (h_cell_est ℓ0).2.1
  have h_bd_Q2 : (K : ℝ) ^ 2 * (∫ x in Set.Icc M (p (Fin.last L)), F_K x) ≤ B_cell :=
    (mul_le_mul_of_nonneg_left (setIntegral_mono_set (h_Q_int _ _)
      (Eventually.of_forall hFK_nonneg) h_sub1.eventuallySubset)
      (sq_pos_of_pos hK_pos).le).trans (h_cell_est ℓ1).2.1
  have h_bd_g1 : (1 / 12) * (∫ x in Set.Icc (p 0) (-M), g x) ≤ B_cell :=
    (mul_le_mul_of_nonneg_left (setIntegral_mono_set (hg_cont.integrableOn_Icc (μ := volume))
      (Eventually.of_forall hg_nonneg) h_sub0.eventuallySubset)
      (by positivity)).trans (h_cell_est ℓ0).2.2
  have h_bd_g2 : (1 / 12) * (∫ x in Set.Icc M (p (Fin.last L)), g x) ≤ B_cell :=
    (mul_le_mul_of_nonneg_left (setIntegral_mono_set (hg_cont.integrableOn_Icc (μ := volume))
      (Eventually.of_forall hg_nonneg) h_sub1.eventuallySubset)
      (by positivity)).trans (h_cell_est ℓ1).2.2
  have h_Q_nonneg1 : 0 ≤ (K : ℝ) ^ 2 * ∫ x in Set.Icc (p 0) (-M), F_K x :=
    mul_nonneg (sq_pos_of_pos hK_pos).le
      (setIntegral_nonneg measurableSet_Icc fun x _ ↦ hFK_nonneg x)
  have h_Q_nonneg2 : 0 ≤ (K : ℝ) ^ 2 * ∫ x in Set.Icc M (p (Fin.last L)), F_K x :=
    mul_nonneg (sq_pos_of_pos hK_pos).le
      (setIntegral_nonneg measurableSet_Icc fun x _ ↦ hFK_nonneg x)
  have h_g_nonneg1 : 0 ≤ (1 / 12) * ∫ x in Set.Icc (p 0) (-M), g x :=
    mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Icc fun x _ ↦ hg_nonneg x)
  have h_g_nonneg2 : 0 ≤ (1 / 12) * ∫ x in Set.Icc M (p (Fin.last L)), g x :=
    mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Icc fun x _ ↦ hg_nonneg x)
  rw [Real.dist_eq, truncatedDistortion_def, abs_lt]
  change -ε < (K : ℝ) ^ 2 * (∫ x in Set.Icc (-M) M, F_K x) -
      (1 / 12) * (∫ x in Set.Icc (-M) M, g x) ∧
    (K : ℝ) ^ 2 * (∫ x in Set.Icc (-M) M, F_K x) -
      (1 / 12) * (∫ x in Set.Icc (-M) M, g x) < ε
  rw [h_split_Q, h_split_g] at h_main_diff
  have h_main_bounds := abs_le.1 h_main_diff
  constructor <;> linarith
private theorem tendsto_setIntegral_Icc_of_integrable {g : ℝ → ℝ} (hg : Integrable g) : Tendsto (fun
    M : ℝ ↦ ∫ x in Set.Icc (-M) M, g x) atTop (𝓝 (∫ x : ℝ, g x)) := by
  have h_eq : (fun M : ℝ ↦ ∫ x in Set.Icc (-M) M, g x) = fun M : ℝ ↦ ∫ x : ℝ, (Set.Icc (-M)
    M).indicator g x := (by ext M; exact (integral_indicator measurableSet_Icc).symm); rw [h_eq];
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖g x‖) (Eventually.of_forall
    fun _ ↦ hg.aestronglyMeasurable.indicator measurableSet_Icc) (Eventually.of_forall fun _ ↦
    Eventually.of_forall fun x ↦ norm_indicator_le_norm_self g x) hg.norm (Eventually.of_forall fun
    x ↦ ?_); refine Tendsto.congr' ?_ tendsto_const_nhds; filter_upwards [eventually_ge_atTop |x|]
    with M hM; exact (Set.indicator_of_mem (abs_le.1 hM) g).symm
/-- Global Bennett high-rate integral limit for companding quantizers under
`HasRegularCompandingTail`:
$\lim_{K \to \infty} K^2 D(Q_{K,\lambda}) =
\frac{1}{12} \int_{\mathbb{R}} \frac{h(x)}{\lambda(x)^2}\,\mathrm{d}x$. -/
theorem tendsto_weightedDistortion_compandingQuantizer {h lam : ℝ → ℝ} (hh_cont : Continuous h)
    (hh_pos : ∀ x, 0 < h x) (hlam : IsPointDensity lam) (htail : HasRegularCompandingTail lam)
    (hben_int : Integrable (fun x ↦ h x / (lam x) ^ 2)) : Tendsto (fun K : ℕ ↦ (K : ℝ) ^ 2 *
    weightedDistortion h (compandingQuantizer lam K)) atTop (𝓝 ((1 / 12) * bennettFunctional h lam))
    := by
  obtain ⟨c, hc_pos, h_err_bd⟩ := abs_sub_compandingQuantizer_le hlam htail; let g : ℝ → ℝ := fun x
    ↦ h x / (lam x) ^ 2; have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦ div_nonneg (hh_pos x).le
    (sq_nonneg _); have h_pt_bd : ∀ (K : ℕ), 2 ≤ K → ∀ x : ℝ, (K : ℝ) ^ 2 * (h x * (x -
    compandingQuantizer lam K x) ^ 2) ≤ (1 / (4 * c ^ 2)) * g x := (by
      intro K hK x
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le (by decide : 0 < 2) hK)
      have h_sq : (x - compandingQuantizer lam K x) ^ 2 ≤ (1 / (2 * c * (K : ℝ) * lam x)) ^ 2 := (by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h_err_bd K hK x) 2)
      have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
      have hc_ne : c ≠ 0 := hc_pos.ne'
      have hlam_ne : lam x ≠ 0 := hlam.ne_zero x
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_sq (hh_pos x).le)
        (sq_pos_of_pos hK_pos).le).trans_eq (by
        dsimp [g]
        field_simp
        ring));
    rw [Metric.tendsto_atTop]; intro ε hε;
    let C_tail : ℝ := 1 / (4 * c ^ 2) + 1 / 12; have hC_tail_pos : 0 < C_tail := (by positivity);
    obtain ⟨M0, hM0⟩ := Metric.tendsto_atTop.1 (tendsto_setIntegral_Icc_of_integrable hben_int) ((ε
    / 2) / C_tail) (div_pos (half_pos hε) hC_tail_pos); let M : ℝ := max M0 1; have hM_pos : 0 < M
    := lt_of_lt_of_le one_pos (le_max_right M0 1); have h_M_tail : bennettFunctional h lam - ∫ x in
    Set.Icc (-M) M, g x < (ε / 2) / C_tail := (by
      have hd := hM0 M (le_max_left M0 1)
      rw [Real.dist_eq] at hd
      have h_bd := (abs_lt.1 hd).1
      change -((ε / 2) / C_tail) < (∫ x in Set.Icc (-M) M, g x) - bennettFunctional h lam at h_bd
      linarith);
    obtain ⟨K0, hK0⟩ :=
    Metric.tendsto_atTop.1 (tendsto_truncatedDistortion_compandingQuantizer hh_cont hh_pos hlam
    hM_pos) (ε / 2) (half_pos hε); refine ⟨max K0 2, fun K hK ↦ ?_⟩; have hK_K0 : K0 ≤ K := le_trans
    (le_max_left K0 2) hK; have hK_2 : 2 ≤ K := le_trans (le_max_right K0 2) hK; have hK_pos : (0 :
    ℝ) < (K : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le (by decide : 0 < 2) hK_2); let f_K : ℝ → ℝ := fun
    x ↦ (K : ℝ) ^ 2 * (h x * (x - compandingQuantizer lam K x) ^ 2); have hfK_nonneg : ∀ x, 0 ≤ f_K
    x := fun x ↦ mul_nonneg (sq_pos_of_pos hK_pos).le (mul_nonneg (hh_pos x).le (sq_nonneg _)); have
    hfK_int : Integrable f_K := (by
      have h_meas : Measurable f_K := measurable_const.mul (hh_cont.measurable.mul
        ((measurable_id.sub (measurable_compandingQuantizer hlam K)).pow_const 2))
      refine (hben_int.const_mul (1 / (4 * c ^ 2))).mono' h_meas.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hfK_nonneg x)]
      exact h_pt_bd K hK_2 x);
    have h_tail_fK : 0 ≤ (K : ℝ) ^ 2 * weightedDistortion h (compandingQuantizer
    lam K) - (K : ℝ) ^ 2 * truncatedDistortion h M (compandingQuantizer lam K) ∧ (K : ℝ) ^ 2 *
    weightedDistortion h (compandingQuantizer lam K) - (K : ℝ) ^ 2 * truncatedDistortion h M
    (compandingQuantizer lam K) ≤ (1 / (4 * c ^ 2)) * (bennettFunctional h lam - ∫ x in Set.Icc (-M)
    M, g x) := by
    have h_wd_eq : (K : ℝ) ^ 2 * weightedDistortion h (compandingQuantizer lam K) = ∫ x, f_K x :=
      (by dsimp only [f_K]; rw [weightedDistortion_def, integral_const_mul]); have h_td_eq : (K : ℝ)
      ^ 2 * truncatedDistortion h M (compandingQuantizer lam K) = ∫ x, (Set.Icc (-M) M).indicator
      f_K x := (by
        dsimp only [f_K]
        rw [truncatedDistortion_def, ← integral_const_mul, ← integral_indicator measurableSet_Icc]);
      rw [h_wd_eq, h_td_eq, ← integral_indicator measurableSet_Icc (f := g),
      bennettFunctional_def, ← integral_sub hfK_int (hfK_int.indicator measurableSet_Icc), ←
      integral_sub hben_int (hben_int.indicator measurableSet_Icc), ← integral_const_mul]; refine
      ⟨integral_nonneg fun x ↦ by by_cases hx : x ∈ Set.Icc (-M) M <;> simp [hx, hfK_nonneg x],
      integral_mono (hfK_int.sub (hfK_int.indicator measurableSet_Icc)) ((hben_int.sub
      (hben_int.indicator measurableSet_Icc)).const_mul _) fun x ↦ ?_⟩; by_cases hx : x ∈ Set.Icc
      (-M) M
    · simp [hx]
    · simp only [hx, not_false_eq_true, Set.indicator_of_notMem, sub_zero]; exact h_pt_bd K hK_2 x
  have h_g_le : (∫ x in Set.Icc (-M) M, g x) ≤ bennettFunctional h lam := setIntegral_le_integral
    hben_int (Eventually.of_forall hg_nonneg); have h_trunc_close := hK0 K hK_K0; rw [Real.dist_eq]
    at h_trunc_close ⊢; have h_tail_sum : (1 / (4 * c ^ 2)) * (bennettFunctional h lam - ∫ x in
    Set.Icc (-M) M, g x) + (1 / 12) * (bennettFunctional h lam - ∫ x in Set.Icc (-M) M, g x) < ε / 2
    := (by
      rw [show (1 / (4 * c ^ 2)) * (bennettFunctional h lam - ∫ x in Set.Icc (-M) M, g x) + (1 /
        12) * (bennettFunctional h lam - ∫ x in Set.Icc (-M) M, g x) = C_tail * (bennettFunctional
        h lam - ∫ x in Set.Icc (-M) M, g x) by dsimp [C_tail]; ring]
      exact (lt_div_iff₀' hC_tail_pos).1 h_M_tail);
    rw [abs_lt] at h_trunc_close ⊢; constructor <;> linarith [h_tail_fK.1, h_tail_fK.2,
    h_g_le, h_tail_sum]
/-- Weighted scalar high-rate quantization theorem: for any continuous weight function $h > 0$
with $\int h < \infty$, $\int h(x) x^2 < \infty$, and $\int h^{1/3} < \infty$ whose optimal
companding density $\lambda^\star(x) = h(x)^{1/3} / \int h^{1/3}$ is a point density satisfying
`HasRegularCompandingTail`,
$\lim_{K \to \infty} K^2 D_K^\star = \frac{1}{12} (\int_{\mathbb{R}} h(x)^{1/3}\,\mathrm{d}x)^3$
and the companding quantizer $Q_{K,\lambda^\star}$ achieves this optimal high-rate constant. -/
theorem tendsto_optimalWeightedDistortion {h : ℝ → ℝ} (hh_cont : Continuous h) (hh_pos : ∀ x, 0 < h
    x) (hh_int : Integrable h) (hhx2_int : Integrable (fun x ↦ h x * x ^ 2)) (hh_cr_int : Integrable
    (fun x ↦ (h x) ^ ((1 : ℝ) / 3))) (hlam_opt : IsPointDensity (optimalScalarDensity h)) (htail_opt
    : HasRegularCompandingTail (optimalScalarDensity h)) : Tendsto (fun K : ℕ ↦ (K : ℝ) ^ 2 *
    optimalWeightedDistortion h K) atTop (𝓝 ((scalarIntegralConst h) ^ 3 / 12)) ∧ Tendsto (fun K : ℕ
    ↦ (K : ℝ) ^ 2 * weightedDistortion h (compandingQuantizer (optimalScalarDensity h) K)) atTop (𝓝
    ((scalarIntegralConst h) ^ 3 / 12)) := by
  set I : ℝ := scalarIntegralConst h
  have hben_eq : (fun x : ℝ ↦ h x / (optimalScalarDensity h x) ^ 2) =
      fun x : ℝ ↦ I ^ 2 * (h x) ^ ((1 : ℝ) / 3) := by
    ext x
    rw [optimalScalarDensity_def, div_pow, ← show I = scalarIntegralConst h from rfl]
    have hx_pos : 0 < h x := hh_pos x
    have h_ne : (h x) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
    have h_cube : ((h x) ^ ((1 : ℝ) / 3)) ^ 3 = h x := by
      rw [← Real.rpow_natCast ((h x) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hx_pos.le]
      norm_num
    nth_rw 1 [← h_cube]
    field_simp
  have hben_int : Integrable (fun x ↦ h x / (optimalScalarDensity
    h x) ^ 2) := (by rw [hben_eq]; exact hh_cr_int.const_mul (I ^ 2)); have h_ach :=
    tendsto_weightedDistortion_compandingQuantizer hh_cont hh_pos hlam_opt htail_opt hben_int; have
    h_eq_lim : (1 / 12 : ℝ) * (scalarIntegralConst h) ^ 3 = I ^ 3 / 12 := (by dsimp [I]; ring); rw
    [bennettFunctional_optimalScalarDensity hh_pos, h_eq_lim] at h_ach; refine ⟨?_, h_ach⟩; rw
    [Metric.tendsto_atTop]; intro ε hε; have h_IM_tendsto : Tendsto (fun M : ℝ ↦
    (truncatedIntegralConst h M) ^ 3 / 12) atTop (𝓝 (I ^ 3 / 12)) :=
    ((tendsto_setIntegral_Icc_of_integrable hh_cr_int).pow 3).div_const 12; obtain ⟨M0, hM0⟩ :=
    (Metric.tendsto_atTop.1 h_IM_tendsto) (ε / 2) (half_pos hε); let M : ℝ := max M0 1; have hM_pos
    : 0 < M := lt_of_lt_of_le one_pos (le_max_right M0 1); have h_IM_close : I ^ 3 / 12 - ε / 2 <
    (truncatedIntegralConst h M) ^ 3 / 12 := (by
      have hd := hM0 M (le_max_left M0 1)
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.1 hd).1]);
  rcases eventually_atTop.1
    (eventually_truncatedIntegralConst_cubed_le_optimalWeightedDistortion hh_cont hh_pos hh_int
      hhx2_int hM_pos (half_pos hε)) with ⟨K1, hK1⟩
  rcases (Metric.tendsto_atTop.1 h_ach) ε hε with ⟨K2, hK2⟩
  refine ⟨max (max K1 K2) 1, fun K hK ↦ ?_⟩
  have hK_K1 : K1 ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK
  have hK_K2 : K2 ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK
  have hK_1 : 1 ≤ K := le_trans (le_max_right _ _) hK
  have h_low := hK1 K hK_K1
  have h_high := hK2 K hK_K2
  have h_opt_le : optimalWeightedDistortion h K ≤
      weightedDistortion h (compandingQuantizer (optimalScalarDensity h) K) := by
    refine csInf_le ⟨0, ?_⟩ ⟨compandingQuantizer (optimalScalarDensity h) K,
      isKLevelQuantizer_compandingQuantizer hlam_opt hK_1, rfl⟩
    rintro _ ⟨Q, _, rfl⟩
    exact integral_nonneg fun x ↦ mul_nonneg (hh_pos x).le (sq_nonneg _)
  have h_opt_mul_le := mul_le_mul_of_nonneg_left h_opt_le (sq_nonneg (K : ℝ))
  rw [Real.dist_eq, abs_lt] at h_high ⊢
  constructor <;> linarith

end Papers.arxiv_2603_19559
