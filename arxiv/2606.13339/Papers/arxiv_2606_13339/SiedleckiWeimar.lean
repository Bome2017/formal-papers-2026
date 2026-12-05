module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zirong Liu, Heping Wang, "A Note About
   Algebraic $(s, t)$-Weak Tractability Of Linear Tensor Product Problems In The Worst-Case
   Setting", arXiv:2606.13339, https://arxiv.org/abs/2606.13339. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13339.MainTheorem

/-!
# Siedlecki–Weimar (`[SW15]`) Tractability Classification and Bounds

Formalization under standard Lean axioms of Section 1.2 (`[SW15, Theorems 3.9, 3.10, Lemma 3.12]`)
of `wt8.tex` (lines 442–501) for algebraic $(s, t)$-weak tractability (`ALG-(s, t)-WT`) of
compact linear tensor product problems $S = (S_d)_{d \in \mathbb{N}_+}$ under `ErrorCriterion.abs`
and $\Lambda^{\mathrm{all}}$ across all regimes of $\lambda_1$:
* $\lambda_1 < 1$ (`(1.2)`): `ALG-(s, t)-WT` under `ABS` iff $\lambda_n = o((\ln n)^{-2/s})$.
* $\lambda_1 = 1$: for top multiplicity $m = 1$, iff $\lambda_n = o((\ln n)^{-2/s})$; for $m > 1$,
  iff $t > 1$ and $\lambda_n = o((\ln n)^{-2/s})$.
* $\lambda_1 > 1$: `[SW15]` necessary and sufficient conditions in terms of $t > 1$ and
  $\max_{\ell = 1, \dots, d} \ell \ln n^{\mathrm{ABS}}((\varepsilon / \lambda_1^{d/2})^{1/\ell},
  S_1')$, plus `[SW15, Lemma 3.12]` ($\lim_{j \to \infty} (\ln \lambda_j^{-1})^t / \ln j = \infty$).

## Main declarations
* `Papers.«arxiv-2606.13339».isAlgWeaklyTractable_abs_imp_hasPolyLogDecay`,
  `Papers.«arxiv-2606.13339».isAlgWeaklyTractable_abs_of_lt_one_of_hasPolyLogDecay`,
  `Papers.«arxiv-2606.13339».isAlgWeaklyTractable_abs_iff_of_lt_one`
* `Papers.«arxiv-2606.13339».isAlgWeaklyTractable_abs_iff_of_eq_one_of_topMultiplicity_eq_one`,
  `Papers.«arxiv-2606.13339».isAlgWeaklyTractable_abs_iff_of_eq_one_of_one_lt_topMultiplicity`
* `Papers.«arxiv-2606.13339».swMaxTerm`, `Papers.«arxiv-2606.13339».swMaxTerm_def`,
  `Papers.«arxiv-2606.13339».swMaxTerm_nonneg`,
  `Papers.«arxiv-2606.13339».swMaxTerm_le_log_infoComplexity_abs`,
  `Papers.«arxiv-2606.13339».isAlgWeaklyTractable_abs_imp_swMaxTerm`,
  `Papers.«arxiv-2606.13339».isAlgWeaklyTractable_abs_of_swMaxTerm`,
  `Papers.«arxiv-2606.13339».isAlgWeaklyTractable_abs_imp_hasLogDecay`

## Source correspondence
`wt8.tex`, Section 1.2 (lines 442–501).
-/

@[expose] public section

open Filter Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2606_13339

section SiedleckiWeimar

variable {H₁ G₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup G₁] [InnerProductSpace ℝ G₁]

/-! ### Auxiliary Asymptotic, Combinatorial, and Counting Bounds -/

private lemma tendsto_pnat_coe_real_atTop : Tendsto (fun d : ℕ+ ↦ (d : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop.mpr fun N ↦
    eventually_atTop.mpr ⟨N.succPNat, fun _ hd ↦ le_trans (Nat.le_succ N) hd⟩)

private lemma ncard_box_pnat_eq (d : ℕ+) (B : ℕ) :
    {bsj : Fin d → ℕ+ | ∀ k : Fin d, (bsj k : ℕ) ≤ B}.ncard = B ^ (d : ℕ) := by
  let ι : (Fin d → Fin B) → (Fin d → ℕ+) := fun f k ↦ ⟨(f k : ℕ) + 1, Nat.succ_pos _⟩
  have hinj : Function.Injective ι := fun f g h ↦ funext fun k ↦
    Fin.ext (Nat.succ.inj (Subtype.mk.inj (congr_fun h k)))
  have heq : {bsj : Fin d → ℕ+ | ∀ k : Fin d, (bsj k : ℕ) ≤ B} = Set.range ι := by
    ext bsj; simp only [Set.mem_ofPred_eq, Set.mem_range]; constructor
    · intro h; refine ⟨fun k ↦ ⟨(bsj k : ℕ) - 1, by have := (bsj k).pos; have := h k; omega⟩, ?_⟩
      funext k; apply PNat.coe_injective
      change (bsj k : ℕ) - 1 + 1 = (bsj k : ℕ); have hpos := (bsj k).pos; have hk := h k; omega
    · rintro ⟨f, rfl⟩ k; exact Nat.succ_le_of_lt (f k).isLt
  rw [heq, Set.ncard_range_of_injective hinj, Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin]

private lemma log_nat_mul_prod_le {N A B : ℕ} (hA : 0 < A) (hB : 0 < B) (s : Finset ℕ)
    (f : ℕ → ℕ) (hf : ∀ k ∈ s, 0 < f k) (hle : N ≤ A * B * ∏ k ∈ s, f k) :
    Real.log (N : ℝ) ≤ Real.log (A : ℝ) + Real.log (B : ℝ) + ∑ k ∈ s, Real.log (f k : ℝ) := by
  rcases eq_or_ne N 0 with rfl | hne
  · rw [Nat.cast_zero, Real.log_zero]
    have := Real.log_natCast_nonneg A; have := Real.log_natCast_nonneg B
    have : 0 ≤ ∑ k ∈ s, Real.log (f k : ℝ) := Finset.sum_nonneg fun _ _ ↦ Real.log_natCast_nonneg _
    positivity
  · have h1 := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)) (Nat.cast_le.mpr hle)
    push_cast at h1
    have hprod_ne : (∏ k ∈ s, (f k : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k hk ↦ (Nat.cast_pos.mpr (hf k hk)).ne'
    rw [Real.log_mul (mul_ne_zero (Nat.cast_pos.mpr hA).ne' (Nat.cast_pos.mpr hB).ne') hprod_ne,
      Real.log_mul (Nat.cast_pos.mpr hA).ne' (Nat.cast_pos.mpr hB).ne',
      Real.log_prod fun k hk ↦ (Nat.cast_pos.mpr (hf k hk)).ne'] at h1
    exact h1

private lemma log_le_rpow_const {u α : ℝ} (hu : 1 ≤ u) (hα : 0 < α) :
    Real.log u ≤ (1 / α) * u ^ α := by
  have h1 : Real.log (u ^ α) ≤ u ^ α :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hu) α)).trans
      (by linarith)
  rw [Real.log_rpow (zero_lt_one.trans_le hu)] at h1
  calc Real.log u = (1 / α) * (α * Real.log u) := by field_simp
    _ ≤ (1 / α) * u ^ α := mul_le_mul_of_nonneg_left h1 (by positivity)

private lemma tendsto_log_rpow_nhdsGT_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (fun x : ℝ ↦ Real.log x⁻¹ * x ^ α) (𝓝[>] 0) (𝓝 0) := by
  have hc : Tendsto (fun x : ℝ ↦ x ^ (α / 2)) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (Real.continuousAt_rpow_const 0 (α / 2)
      (Or.inr (by positivity))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [Real.zero_rpow (by positivity)] at h1
  have h0 : Tendsto (fun x : ℝ ↦ (2 / α) * x ^ (α / 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hc.const_mul (2 / α)
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  have hx1 : 1 ≤ x⁻¹ := (one_lt_inv₀ hx.1).mpr hx.2 |>.le
  rw [Real.norm_of_nonneg (mul_nonneg (Real.log_nonneg hx1) (Real.rpow_nonneg hx.1.le _))]
  have hl := log_le_rpow_const hx1 (half_pos hα)
  have h2 : (1 : ℝ) / (α / 2) = 2 / α := by field_simp
  rw [h2, Real.inv_rpow hx.1.le] at hl
  calc Real.log x⁻¹ * x ^ α ≤ ((2 / α) * (x ^ (α / 2))⁻¹) * x ^ α :=
        mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg hx.1.le _)
    _ = (2 / α) * x ^ (α / 2) := by
        rw [mul_assoc, ← Real.rpow_neg hx.1.le, ← Real.rpow_add hx.1]; congr 2; ring

private lemma infoComplexity_abs_normalizedOp_one_eq_jCount {S₁ : H₁ →L[ℝ] G₁}
    (hS₁ : IsCompactOperator S₁) (hpos1 : 0 < univariateEigenvalue S₁ 1)
    {x : ℝ} (hx : 0 < x) :
    infoComplexity .abs x (normalizedOp S₁) = jCount (univariateEigenvalue S₁) x := by
  change infoComplexity .abs x (tensorOp (normalizedOp S₁) 1) = _
  rw [(infoComplexity_abs_tensorOp_normalizedOp_eq_nor S₁ hpos1 x 1).1,
    (infoComplexity_abs_tensorOp_normalizedOp_eq_nor S₁ hpos1 x 1).2]
  exact infoComplexity_nor_one_eq_jCount hS₁ hpos1 hx

private lemma div_rpow_mem_Ioo {a ε r : ℝ} (ha : 1 < a) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hr : 0 < r) :
    ε / a ^ r ∈ Set.Ioo (0 : ℝ) 1 := by
  have hgt : 1 < a ^ r := Real.one_lt_rpow ha hr
  exact ⟨div_pos hε.1 (zero_lt_one.trans hgt),
    by rw [div_lt_one (zero_lt_one.trans hgt)]; linarith [hε.2]⟩

private lemma tendsto_dim_mul_log_div_rpow_add_rpow {s t : ℝ} (hs : 0 < s) (ht : 1 < t)
    {c : ℝ} (hc : 1 ≤ c) :
    Tendsto
      (fun p : IBCDomain ↦
        (p.2 : ℝ) * Real.log (c * (p.2 : ℝ)) / (((p.1 : ℝ)⁻¹) ^ s + (p.2 : ℝ) ^ t))
      tractabilityFilter (𝓝 0) := by
  have ht1_pos : 0 < t - 1 := sub_pos.mpr ht
  have hdim_lim :
      Tendsto (fun d : ℕ+ ↦ (d : ℝ) * Real.log (c * (d : ℝ)) / (d : ℝ) ^ t) atTop (𝓝 0) := by
    have h0 : Tendsto (fun d : ℕ+ ↦ (2 / (t - 1)) *
        (c ^ ((t - 1) / 2) / (d : ℝ) ^ ((t - 1) / 2))) atTop (𝓝 0) := by
      have hinv := (tendsto_const_nhds (x := c ^ ((t - 1) / 2))).div_atTop
        ((tendsto_rpow_atTop (half_pos ht1_pos)).comp tendsto_pnat_coe_real_atTop)
      simpa using hinv.const_mul (2 / (t - 1))
    refine squeeze_zero' (Eventually.of_forall fun d ↦ ?_) (Eventually.of_forall fun d ↦ ?_) h0
    · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast d.pos
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by nlinarith)))
        (Real.rpow_nonneg (Nat.cast_nonneg _) t)
    · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast d.pos
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr d.pos
      have hl := log_le_rpow_const (by nlinarith : 1 ≤ c * (d : ℝ)) (half_pos ht1_pos)
      have h2 : (1 : ℝ) / ((t - 1) / 2) = 2 / (t - 1) := by field_simp
      rw [h2, Real.mul_rpow (by positivity) hd_pos.le] at hl
      have hdiv_eq : (d : ℝ) * Real.log (c * (d : ℝ)) / (d : ℝ) ^ t =
          Real.log (c * (d : ℝ)) / (d : ℝ) ^ (t - 1) := by
        have hdt : (d : ℝ) / (d : ℝ) ^ t = ((d : ℝ) ^ (t - 1))⁻¹ := by
          nth_rw 1 [← Real.rpow_one (d : ℝ)]
          rw [div_eq_mul_inv, ← Real.rpow_neg hd_pos.le, ← Real.rpow_add hd_pos,
            show (1 : ℝ) + -t = -(t - 1) by ring, Real.rpow_neg hd_pos.le]
        rw [mul_comm (d : ℝ), mul_div_assoc, hdt, div_eq_mul_inv]
      have hpow_div : (d : ℝ) ^ ((t - 1) / 2) / (d : ℝ) ^ (t - 1) =
          ((d : ℝ) ^ ((t - 1) / 2))⁻¹ := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hd_pos.le, ← Real.rpow_neg hd_pos.le,
          ← Real.rpow_add hd_pos]; congr 1; ring
      rw [hdiv_eq]
      calc Real.log (c * (d : ℝ)) / (d : ℝ) ^ (t - 1)
          ≤ ((2 / (t - 1)) * (c ^ ((t - 1) / 2) * (d : ℝ) ^ ((t - 1) / 2))) /
              (d : ℝ) ^ (t - 1) :=
            div_le_div_of_nonneg_right hl (Real.rpow_nonneg hd_pos.le _)
        _ = (2 / (t - 1)) * (c ^ ((t - 1) / 2) / (d : ℝ) ^ ((t - 1) / 2)) := by
            rw [mul_div_assoc (2 / (t - 1)), mul_div_assoc (c ^ _), hpow_div, ← div_eq_mul_inv]
  rw [tendsto_tractabilityFilter_nhds_zero_iff]; intro η hη
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.mp ((tendsto_order.mp hdim_lim).2 η hη)
  let K₀ : ℝ := (D₀ : ℝ) * Real.log (c * (D₀ : ℝ))
  have hK₀_nn : 0 ≤ K₀ := by
    have hd1 : (1 : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast D₀.pos
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by nlinarith))
  refine ⟨(D₀ : ℝ) + ((K₀ + 1) / η) ^ (1 / s) + 1, fun ε hε d hR ↦ ?_⟩
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast d.pos
  rw [abs_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by nlinarith)))
    (add_pos (Real.rpow_pos_of_pos (inv_pos.mpr hε.1) s)
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr d.pos) t)).le)]
  rcases le_or_gt D₀ d with hd0 | hd0
  · calc (d : ℝ) * Real.log (c * (d : ℝ)) / ((ε⁻¹) ^ s + (d : ℝ) ^ t)
        ≤ (d : ℝ) * Real.log (c * (d : ℝ)) / (d : ℝ) ^ t :=
          div_le_div_of_nonneg_left
            (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by nlinarith)))
            (Real.rpow_pos_of_pos (Nat.cast_pos.mpr d.pos) t)
            (le_add_of_nonneg_left (Real.rpow_nonneg (inv_nonneg.mpr hε.1.le) s))
      _ < η := hD₀ d hd0
  · have hd_le : (d : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast hd0.le
    have hnum_le : (d : ℝ) * Real.log (c * (d : ℝ)) ≤ K₀ :=
      mul_le_mul hd_le (Real.log_le_log (by positivity)
        (mul_le_mul_of_nonneg_left hd_le (by positivity)))
        (Real.log_nonneg (by nlinarith)) (Nat.cast_nonneg _)
    have hεs_gt : (K₀ + 1) / η < (ε⁻¹) ^ s := by
      have h1 := Real.rpow_lt_rpow (by positivity) (by linarith : ((K₀ + 1) / η) ^ (1 / s) < ε⁻¹) hs
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hs.ne', Real.rpow_one] at h1
    calc (d : ℝ) * Real.log (c * (d : ℝ)) / ((ε⁻¹) ^ s + (d : ℝ) ^ t)
        ≤ K₀ / (ε⁻¹) ^ s :=
          div_le_div₀ hK₀_nn hnum_le (Real.rpow_pos_of_pos (inv_pos.mpr hε.1) s)
            (le_add_of_nonneg_right (Real.rpow_nonneg (Nat.cast_nonneg _) t))
      _ < η := by
          rw [div_lt_iff₀ (Real.rpow_pos_of_pos (inv_pos.mpr hε.1) s)]
          have := (div_lt_iff₀ hη).mp hεs_gt; nlinarith

private lemma tendsto_polyLogCounting_of_isAlgWeaklyTractable_abs {S₁ : H₁ →L[ℝ] G₁}
    (hS₁ : IsCompactOperator S₁) (hpos1 : 0 < univariateEigenvalue S₁ 1)
    (hle1 : univariateEigenvalue S₁ 1 ≤ 1) {s t : ℝ} (hs : 0 < s)
    (hWT : IsAlgWeaklyTractable .abs s t S₁) :
    Tendsto
      (fun x : ℝ ↦ x ^ s * Real.log (jCount (univariateEigenvalue S₁) x : ℝ))
      (𝓝[>] 0) (𝓝 0) := by
  let c : ℝ := (univariateEigenvalue S₁ 1) ^ ((1 : ℝ) / 2)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hpos1 _
  have hc_le1 : c ≤ 1 := Real.rpow_le_one hpos1.le hle1 (by norm_num)
  have hslice := Tendsto.comp_fixed_dim ((isAlgWeaklyTractable_iff .abs s t S₁).mp hWT) 1
  have hmap :
      Tendsto
        (fun x : ℝ ↦
          if hx : x ∈ Set.Ioo (0 : ℝ) 1 then
            (⟨c * x, mul_pos hc_pos hx.1, by nlinarith [hx.1, hx.2]⟩ : Set.Ioo (0 : ℝ) 1)
          else ⟨1 / 2, by norm_num, by norm_num⟩)
        (𝓝[Set.Ioo (0 : ℝ) 1] 0) (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) := by
    rw [tendsto_comap_iff]
    have hmul : Tendsto (fun x : ℝ ↦ c * x) (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun x : ℝ ↦ c * x) (𝓝 0) (𝓝 (c * 0)) := tendsto_const_nhds.mul tendsto_id
        rw [mul_zero] at h0; exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx; exact mul_pos hc_pos hx.1
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx; simp only [Function.comp_apply, dite_eq_left hx]
  have hcomp := (hslice.comp hmap).const_mul (c⁻¹ ^ s + 1)
  rw [mul_zero] at hcomp; rw [← nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
  refine squeeze_zero_norm' ?_ hcomp
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hn_eq :
      infoComplexity .abs (c * x) (tensorOp S₁ 1) = jCount (univariateEigenvalue S₁) x := by
    rw [infoComplexity_abs_tensorOp_eq_nor S₁ hpos1 (c * x) 1]
    have hpow : (univariateEigenvalue S₁ 1) ^ (((1 : ℕ+) : ℝ) / 2) = c := by
      dsimp only [c]; norm_num
    rw [hpow, mul_div_cancel_left₀ x hc_pos.ne']
    exact infoComplexity_nor_one_eq_jCount hS₁ hpos1 hx.1
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx.1.le s) (Real.log_natCast_nonneg _))]
  simp only [Function.comp_apply, dite_eq_left hx]; rw [hn_eq]
  have hxinv_s_ge1 : 1 ≤ (x⁻¹) ^ s := Real.one_le_rpow ((one_lt_inv₀ hx.1).mpr hx.2).le hs.le
  have hden_le : ((c * x)⁻¹) ^ s + ((1 : ℕ+) : ℝ) ^ t ≤ (c⁻¹ ^ s + 1) * (x⁻¹) ^ s := by
    have h1 : ((1 : ℕ+) : ℝ) ^ t = 1 := by simp
    rw [h1, mul_inv, Real.mul_rpow (inv_nonneg.mpr hc_pos.le) (inv_nonneg.mpr hx.1.le)]
    nlinarith [Real.rpow_nonneg (inv_nonneg.mpr hc_pos.le) s]
  calc x ^ s * Real.log (jCount (univariateEigenvalue S₁) x : ℝ)
      = Real.log (jCount (univariateEigenvalue S₁) x : ℝ) / (x⁻¹) ^ s := by
        rw [Real.inv_rpow hx.1.le, div_inv_eq_mul, mul_comm]
    _ = (c⁻¹ ^ s + 1) *
          (Real.log (jCount (univariateEigenvalue S₁) x : ℝ) / ((c⁻¹ ^ s + 1) * (x⁻¹) ^ s)) := by
        field_simp
    _ ≤ (c⁻¹ ^ s + 1) *
          (Real.log (jCount (univariateEigenvalue S₁) x : ℝ) /
            (((c * x)⁻¹) ^ s + ((1 : ℕ+) : ℝ) ^ t)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (Real.log_natCast_nonneg _)
            (add_pos (Real.rpow_pos_of_pos (inv_pos.mpr (mul_pos hc_pos hx.1)) s) (by simp))
            hden_le) (by positivity)

private lemma exists_bdd_polyLogCounting {lam : ℕ+ → ℝ} (hanti : Antitone lam)
    (htend : Tendsto lam atTop (𝓝 0)) {s : ℝ} (hs : 0 < s)
    (hlim : Tendsto (fun x : ℝ ↦ x ^ s * Real.log (jCount lam x : ℝ)) (𝓝[>] 0) (𝓝 0)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ x ^ s * Real.log (jCount lam x : ℝ) ∧ x ^ s * Real.log (jCount lam x : ℝ) ≤ M := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp ((tendsto_order.mp hlim).2 1 zero_lt_one))
  let δ₀ : ℝ := min (δ / 2) (1 / 2)
  have hδ₀_mem : δ₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min (half_pos hδ_pos) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  let M : ℝ := max 1 (Real.log (jCount lam δ₀ : ℝ))
  refine ⟨M, zero_le_one.trans (le_max_left _ _), fun x hx ↦ ?_⟩
  refine ⟨mul_nonneg (Real.rpow_nonneg hx.1.le s) (Real.log_natCast_nonneg _), ?_⟩
  rcases lt_or_ge x δ₀ with hlt | hge
  · have hdist : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
      exact hlt.trans_le ((min_le_left _ _).trans (half_le_self hδ_pos.le))
    exact (hδ hdist hx.1).le.trans (le_max_left _ _)
  · have hj_le := antitoneOn_jCount_Ioo hanti htend hδ₀_mem hx hge
    have hlog_le : Real.log (jCount lam x : ℝ) ≤ Real.log (jCount lam δ₀ : ℝ) := by
      rcases eq_or_ne (jCount lam x) 0 with h0 | hne
      · rw [h0, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg _
      · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)) (Nat.cast_le.mpr hj_le)
    calc x ^ s * Real.log (jCount lam x : ℝ)
        ≤ 1 * Real.log (jCount lam δ₀ : ℝ) :=
          mul_le_mul (Real.rpow_le_one hx.1.le hx.2.le hs.le) hlog_le
            (Real.log_natCast_nonneg _) zero_le_one
      _ ≤ M := by rw [one_mul]; exact le_max_right _ _

private lemma tendsto_log_mul_log_div_rpow_add_rpow {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Tendsto
      (fun p : IBCDomain ↦
        Real.log (p.1 : ℝ)⁻¹ * Real.log (p.2 : ℝ) / (((p.1 : ℝ)⁻¹) ^ s + (p.2 : ℝ) ^ t))
      tractabilityFilter (𝓝 0) := by
  let α : ℝ := min (s / 2) (t / 2)
  have hα : 0 < α := lt_min (half_pos hs) (half_pos ht)
  rw [tendsto_tractabilityFilter_nhds_zero_iff]; intro δ hδ
  let C : ℝ := 16 / (s * t)
  have hC : 0 < C := by positivity
  refine ⟨2 * (C / δ) ^ (1 / α) + 2, fun ε hε d hR ↦ ?_⟩
  have hx1 : 1 ≤ ε⁻¹ := (one_lt_inv₀ hε.1).mpr hε.2 |>.le
  have hy1 : 1 ≤ (d : ℝ) := by exact_mod_cast d.pos
  rw [abs_of_nonneg (div_nonneg (mul_nonneg (Real.log_nonneg hx1) (Real.log_nonneg hy1))
    (add_pos (Real.rpow_pos_of_pos (inv_pos.mpr hε.1) s)
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr d.pos) t)).le)]
  let u : ℝ := (ε⁻¹) ^ (s / 2); let v : ℝ := (d : ℝ) ^ (t / 2)
  have hlu : Real.log ε⁻¹ ≤ (4 / s) * (ε⁻¹) ^ (s / 4) := by
    have h1 := log_le_rpow_const hx1 (by positivity : 0 < s / 4)
    have h2 : (1 : ℝ) / (s / 4) = 4 / s := by field_simp
    rwa [h2] at h1
  have hlv : Real.log (d : ℝ) ≤ (4 / t) * (d : ℝ) ^ (t / 4) := by
    have h1 := log_le_rpow_const hy1 (by positivity : 0 < t / 4)
    have h2 : (1 : ℝ) / (t / 4) = 4 / t := by field_simp
    rwa [h2] at h1
  have hsq_u : ((ε⁻¹) ^ (s / 4)) ^ 2 = u := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hε.1.le)]; congr 1; ring
  have hsq_v : ((d : ℝ) ^ (t / 4)) ^ 2 = v := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; ring
  have hprod_le : Real.log ε⁻¹ * Real.log (d : ℝ) ≤ (C / 2) * (u + v) := by
    have h1 : Real.log ε⁻¹ * Real.log (d : ℝ) ≤ C * ((ε⁻¹) ^ (s / 4) * (d : ℝ) ^ (t / 4)) := by
      calc Real.log ε⁻¹ * Real.log (d : ℝ)
          ≤ ((4 / s) * (ε⁻¹) ^ (s / 4)) * ((4 / t) * (d : ℝ) ^ (t / 4)) :=
            mul_le_mul hlu hlv (Real.log_nonneg hy1) (by positivity)
        _ = C * ((ε⁻¹) ^ (s / 4) * (d : ℝ) ^ (t / 4)) := by dsimp only [C]; ring
    have h3 : 2 * ((ε⁻¹) ^ (s / 4) * (d : ℝ) ^ (t / 4)) ≤ u + v := by
      rw [← hsq_u, ← hsq_v]; nlinarith [sq_nonneg ((ε⁻¹) ^ (s / 4) - (d : ℝ) ^ (t / 4))]
    linarith [mul_le_mul_of_nonneg_left h3 (half_pos hC).le]
  have hden_ge : (1 / 2 : ℝ) * (u + v) ^ 2 ≤ (ε⁻¹) ^ s + (d : ℝ) ^ t := by
    have hus : u ^ 2 = (ε⁻¹) ^ s := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hε.1.le)]; congr 1; ring
    have hvt : v ^ 2 = (d : ℝ) ^ t := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1; ring
    rw [← hus, ← hvt]; nlinarith [sq_nonneg (u - v)]
  have huv_ge : ((ε⁻¹ + (d : ℝ)) / 2) ^ α ≤ u + v := by
    have hmax : (ε⁻¹ + (d : ℝ)) / 2 ≤ max ε⁻¹ (d : ℝ) := by
      rcases le_total ε⁻¹ (d : ℝ) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    calc ((ε⁻¹ + (d : ℝ)) / 2) ^ α ≤ (max ε⁻¹ (d : ℝ)) ^ α :=
          Real.rpow_le_rpow (by positivity) hmax hα.le
      _ ≤ u + v := by
          rcases le_total ε⁻¹ (d : ℝ) with h | h
          · rw [max_eq_right h]
            exact (Real.rpow_le_rpow_of_exponent_le hy1 (min_le_right _ _)).trans
              (le_add_of_nonneg_left (by positivity))
          · rw [max_eq_left h]
            exact (Real.rpow_le_rpow_of_exponent_le hx1 (min_le_left _ _)).trans
              (le_add_of_nonneg_right (by positivity))
  have hC_lt : C / δ < ((ε⁻¹ + (d : ℝ)) / 2) ^ α := by
    have h1 := Real.rpow_lt_rpow (by positivity)
      (by linarith : (C / δ) ^ (1 / α) < (ε⁻¹ + (d : ℝ)) / 2) hα
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one] at h1
  calc Real.log ε⁻¹ * Real.log (d : ℝ) / ((ε⁻¹) ^ s + (d : ℝ) ^ t)
      ≤ ((C / 2) * (u + v)) / ((1 / 2 : ℝ) * (u + v) ^ 2) :=
        div_le_div₀ (by positivity) hprod_le (by positivity) hden_ge
    _ = C / (u + v) := by field_simp
    _ < δ := by rw [div_lt_iff₀ (by positivity)]; nlinarith [(div_lt_iff₀ hδ).mp hC_lt]

private lemma tendsto_nat_mul_rpow_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * r ^ n) atTop (𝓝 0) := by
  rcases hr0.eq_or_lt with rfl | hr_pos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn; simp [Nat.ne_of_gt hn]
  · let δ : ℝ := r⁻¹ - 1
    have hδ : 0 < δ := sub_pos.mpr ((one_lt_inv₀ hr_pos).mpr hr1)
    have hinv_eq : r⁻¹ = 1 + δ := by dsimp only [δ]; ring
    have hlim : Tendsto (fun n : ℕ ↦ (4 : ℝ) / ((n : ℝ) * δ ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_pos hδ))
    refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_ hlim
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hn1 : 1 ≤ n := le_trans (by omega) hn2
    have hbin : ((n.choose 2 : ℕ) : ℝ) * δ ^ 2 ≤ (1 + δ) ^ n := by
      have hsum := add_pow δ (1 : ℝ) n
      have hterm := Finset.single_le_sum (f := fun m ↦ δ ^ m * (1 : ℝ) ^ (n - m) * (n.choose m))
        (fun m _ ↦ by positivity) (Finset.mem_range.mpr (by omega : 2 < n + 1))
      simp only [one_pow, mul_one] at hsum hterm
      rw [mul_comm (δ ^ 2)] at hterm
      rw [add_comm (1 : ℝ) δ, hsum]
      linarith
    have hchoose : (n : ℝ) * ((n : ℝ) - 1) / 2 = ((n.choose 2 : ℕ) : ℝ) := by
      rw [Nat.choose_two_right, Nat.cast_div (Even.two_dvd (Nat.even_mul_pred_self n)) two_ne_zero,
        Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_one, Nat.cast_ofNat]
    have hr_pow : r ^ n = ((1 + δ) ^ n)⁻¹ := by
      have h1 : (r⁻¹) ^ n = (1 + δ) ^ n := by rw [hinv_eq]
      rw [inv_pow] at h1; exact inv_eq_iff_eq_inv.mp h1
    rw [hr_pow]
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    rw [← div_eq_mul_inv, div_le_div_iff₀ (pow_pos (by linarith) n) (by positivity)]
    have hsq_le : (n : ℝ) ^ 2 ≤ 4 * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by nlinarith
    have h1 := mul_le_mul_of_nonneg_right hsq_le (sq_nonneg δ)
    rw [mul_assoc 4, hchoose] at h1
    calc (n : ℝ) * ((n : ℝ) * δ ^ 2) = (n : ℝ) ^ 2 * δ ^ 2 := by ring
      _ ≤ 4 * (((n.choose 2 : ℕ) : ℝ) * δ ^ 2) := h1
      _ ≤ 4 * (1 + δ) ^ n := by linarith

/-! ### Case 1: $\lambda_1 < 1$ (`wt8.tex` lines 455–458, equation `(1.2)`) -/

/-- **Necessity in `(1.2)` (`wt8.tex` lines 455–458).** -/
theorem isAlgWeaklyTractable_abs_imp_hasPolyLogDecay {S₁ : H₁ →L[ℝ] G₁}
    (hS₁ : IsCompactOperator S₁) (hlam1 : univariateEigenvalue S₁ 1 < 1)
    {s t : ℝ} (hs : 0 < s) (hWT : IsAlgWeaklyTractable .abs s t S₁) :
    HasPolyLogDecay (univariateEigenvalue S₁) s := by
  rcases (univariateEigenvalue_nonneg S₁ 1).eq_or_lt with hzero | hpos1
  · rw [hasPolyLogDecay_iff]
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have hn0 : univariateEigenvalue S₁ n = 0 :=
      le_antisymm ((antitone_univariateEigenvalue S₁ (one_le : (1 : ℕ+) ≤ n)).trans hzero.symm.le)
        (univariateEigenvalue_nonneg S₁ n)
    simp [hn0]
  · rw [hasPolyLogDecay_iff_tendsto_jCount (antitone_univariateEigenvalue S₁)
      (tendsto_univariateEigenvalue_atTop_zero hS₁) hpos1 hs]
    exact tendsto_polyLogCounting_of_isAlgWeaklyTractable_abs hS₁ hpos1 hlam1.le hs hWT

/-- **Sufficiency in `(1.2)` (`wt8.tex` lines 455–458).** -/
theorem isAlgWeaklyTractable_abs_of_lt_one_of_hasPolyLogDecay {S₁ : H₁ →L[ℝ] G₁}
    (hS₁ : IsCompactOperator S₁) (hlam1 : univariateEigenvalue S₁ 1 < 1)
    {s t : ℝ} (hs : 0 < s)
    (hdec : HasPolyLogDecay (univariateEigenvalue S₁) s) :
    IsAlgWeaklyTractable .abs s t S₁ := by
  rw [isAlgWeaklyTractable_iff]
  rcases (univariateEigenvalue_nonneg S₁ 1).eq_or_lt with hzero | hpos1
  · refine tendsto_const_nhds.congr fun p ↦ ?_
    have hnorm1 : ‖S₁‖ = 0 := sq_eq_zero_iff.mp (by rw [← univariateEigenvalue_one, ← hzero])
    have hnormd : ‖tensorOp S₁ p.2‖ = 0 := by rw [norm_tensorOp, hnorm1, zero_pow p.2.pos.ne']
    have hn0 : infoComplexity .abs (p.1 : ℝ) (tensorOp S₁ p.2) = 0 := by
      rw [infoComplexity_def, Nat.sInf_eq_zero]; left
      rw [Set.mem_ofPred_eq, critFactor_abs, mul_one, worstCaseError_eq_singularValue,
        show (0 : ℕ) = 0 from rfl, ContinuousLinearMap.singularValue_zero, coe_nnNorm, hnormd]
      exact p.1.2.1.le
    simp [hn0]
  · have hlim := (hasPolyLogDecay_iff_tendsto_jCount (antitone_univariateEigenvalue S₁)
      (tendsto_univariateEigenvalue_atTop_zero hS₁) hpos1 hs).mp hdec
    obtain ⟨M, hM, hbM⟩ := exists_bdd_polyLogCounting (antitone_univariateEigenvalue S₁)
      (tendsto_univariateEigenvalue_atTop_zero hS₁) hs hlim
    let lam1 : ℝ := univariateEigenvalue S₁ 1; let r : ℝ := lam1 ^ (s / 2)
    have hr_pos : 0 < r := Real.rpow_pos_of_pos hpos1 _
    have hr_lt1 : r < 1 := Real.rpow_lt_one hpos1.le hlam1 (half_pos hs)
    have hr_lim := tendsto_nat_mul_rpow_of_lt_one hr_pos.le hr_lt1
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_order.mp hr_lim).2 1 zero_lt_one)
    let C₁ : ℝ := r⁻¹ + (N₁ : ℝ); have hC₁ : 0 < C₁ := by positivity
    have hC₁_bd : ∀ d : ℕ+, (d : ℝ) * r ^ ((d : ℕ) - 1) ≤ C₁ := by
      intro d; rcases le_or_gt N₁ (d : ℕ) with hd | hd
      · have h1 : ((d : ℕ) : ℝ) * r ^ (d : ℕ) ≤ 1 := (hN₁ (d : ℕ) hd).le
        have hpow : r ^ (d : ℕ) = r ^ ((d : ℕ) - 1) * r := by
          conv_lhs => rw [← Nat.sub_add_cancel d.pos, pow_succ]
        rw [show (d : ℝ) * r ^ ((d : ℕ) - 1) = (((d : ℕ) : ℝ) * r ^ (d : ℕ)) * r⁻¹ by
          rw [hpow]; field_simp]
        exact (mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hr_pos.le)).trans
          (by dsimp only [C₁]; linarith [Nat.cast_nonneg (α := ℝ) N₁])
      · calc (d : ℝ) * r ^ ((d : ℕ) - 1) ≤ (N₁ : ℝ) * 1 :=
              mul_le_mul (by exact_mod_cast hd.le) (pow_le_one₀ hr_pos.le hr_lt1.le)
                (pow_nonneg hr_pos.le _) (Nat.cast_nonneg _)
          _ ≤ C₁ := by dsimp only [C₁]; linarith [inv_pos.mpr hr_pos]
    rw [tendsto_tractabilityFilter_nhds_zero_iff]; intro η hη
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp ((tendsto_order.mp hlim).2 (η / (C₁ + 1)) (by positivity)))
    obtain ⟨D₁, hD₁⟩ := eventually_atTop.mp
      ((tendsto_order.mp hr_lim).2 (η * r / (M + 1)) (by positivity))
    let D₁p : ℕ+ := (D₁ + 1).succPNat; let ε₀ : ℝ := (δ₀ / 2) * lam1 ^ ((D₁p : ℝ) / 2)
    have hε₀_pos : 0 < ε₀ := mul_pos (half_pos hδ₀_pos) (Real.rpow_pos_of_pos hpos1 _)
    refine ⟨(D₁p : ℝ) + ε₀⁻¹ + 1, fun ε hε d hR ↦ ?_⟩
    have hden_pos : 0 < (ε⁻¹) ^ s + (d : ℝ) ^ t :=
      add_pos (Real.rpow_pos_of_pos (inv_pos.mpr hε.1) s)
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr d.pos) t)
    rw [abs_of_nonneg (div_nonneg (Real.log_natCast_nonneg _) hden_pos.le)]
    rcases le_or_gt (lam1 ^ (d : ℕ)) (ε ^ 2) with htriv | hgt
    · have hn0 : infoComplexity .abs ε (tensorOp S₁ d) = 0 := by
        rw [infoComplexity_def, Nat.sInf_eq_zero]; left
        rw [Set.mem_ofPred_eq, critFactor_abs, mul_one, ← initialError_def,
          (initialError_tensorOp_eq S₁ d).2]
        have hsq : (lam1 ^ ((d : ℝ) / 2)) ^ 2 ≤ ε ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hpos1.le,
            show ((d : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((d : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_natCast]; exact htriv
        nlinarith [Real.rpow_nonneg hpos1.le ((d : ℝ) / 2), hε.1]
      simp [hn0, hη]
    · let εd : ℝ := ε / lam1 ^ (((d : ℝ) - 1) / 2)
      have hpow_d1_pos : 0 < lam1 ^ (((d : ℝ) - 1) / 2) := Real.rpow_pos_of_pos hpos1 _
      have hpow_d1_sq : (lam1 ^ (((d : ℝ) - 1) / 2)) ^ 2 = lam1 ^ ((d : ℕ) - 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpos1.le,
          show (((d : ℝ) - 1) / 2) * ((2 : ℕ) : ℝ) = ((d : ℕ) - 1 : ℕ) by
            rw [Nat.cast_sub d.pos]; push_cast; ring, Real.rpow_natCast]
      have hεd_mem : εd ∈ Set.Ioo (0 : ℝ) 1 := by
        refine ⟨div_pos hε.1 hpow_d1_pos, (div_lt_one hpow_d1_pos).mpr ?_⟩
        have hsq : ε ^ 2 < (lam1 ^ (((d : ℝ) - 1) / 2)) ^ 2 := by
          rw [hpow_d1_sq]
          exact hgt.trans_le (pow_le_pow_of_le_one hpos1.le hlam1.le (Nat.sub_le _ _))
        nlinarith [hε.1, hpow_d1_pos]
      have hcard_le : infoComplexity .abs ε (tensorOp S₁ d) ≤
          (jCount (univariateEigenvalue S₁) εd) ^ (d : ℕ) := by
        have hcri : 0 < critFactor .abs (tensorOp S₁ d) := by simp
        rw [infoComplexity_eq_ncard hS₁ .abs hε.1 d hcri]
        simp only [critFactor_abs, one_pow, mul_one, tensorProductEigenvalue_def]
        let J := jCount (univariateEigenvalue S₁) εd
        have hsub : {bsj : Fin d → ℕ+ | ε ^ 2 < ∏ k : Fin d, univariateEigenvalue S₁ (bsj k)} ⊆
            {bsj : Fin d → ℕ+ | ∀ k : Fin d, (bsj k : ℕ) ≤ J} := by
          intro bsj hbsj k₀; simp only [Set.mem_ofPred_eq] at hbsj ⊢
          rw [le_jCount_iff_lt_lam (antitone_univariateEigenvalue S₁)
            (tendsto_univariateEigenvalue_atTop_zero hS₁) hεd_mem]
          have herase : (∏ k ∈ Finset.univ.erase k₀, univariateEigenvalue S₁ (bsj k)) ≤
              lam1 ^ ((d : ℕ) - 1) := by
            have hcard : (Finset.univ.erase k₀ : Finset (Fin d)).card = (d : ℕ) - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin]
            rw [← hcard]
            exact (Finset.prod_le_prod₀ (fun k _ ↦ univariateEigenvalue_nonneg S₁ (bsj k))
              (fun k _ ↦ antitone_univariateEigenvalue S₁ (one_le : (1 : ℕ+) ≤ bsj k))).trans_eq
              (Finset.prod_const _)
          have h1 : εd ^ 2 * lam1 ≤ ε ^ 2 / lam1 ^ ((d : ℕ) - 1) := by
            dsimp only [εd]; rw [div_pow, hpow_d1_sq]
            exact mul_le_of_le_one_right (div_nonneg (sq_nonneg ε) (pow_nonneg hpos1.le _)) hlam1.le
          have h2 : ε ^ 2 / lam1 ^ ((d : ℕ) - 1) < univariateEigenvalue S₁ (bsj k₀) := by
            rw [div_lt_iff₀ (pow_pos hpos1 _)]
            refine hbsj.trans_le ?_
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
            exact mul_le_mul_of_nonneg_left herase (univariateEigenvalue_nonneg S₁ _)
          exact h1.trans_lt h2
        have hfin_box : {bsj : Fin d → ℕ+ | ∀ k : Fin d, (bsj k : ℕ) ≤ J}.Finite :=
          (Set.Finite.pi fun _ : Fin d ↦
            (Set.finite_le_nat J).preimage PNat.coe_injective.injOn).subset
            fun bsj hbsj k _ ↦ hbsj k
        exact ((Set.ncard_le_ncard hsub hfin_box).trans_eq (ncard_box_pnat_eq d J))
      have hlog_le : Real.log (infoComplexity .abs ε (tensorOp S₁ d) : ℝ) ≤
          (d : ℝ) * Real.log (jCount (univariateEigenvalue S₁) εd : ℝ) := by
        rcases eq_or_ne (infoComplexity .abs ε (tensorOp S₁ d)) 0 with h0 | hne
        · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
        · have h1 := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne))
            (Nat.cast_le.mpr hcard_le)
          push_cast at h1; rwa [Real.log_pow] at h1
      have hεd_pow : εd ^ s * ((ε⁻¹) ^ s) = r ^ (-(((d : ℝ) - 1))) := by
        dsimp only [εd, r]
        rw [div_eq_mul_inv, Real.mul_rpow hε.1.le (inv_nonneg.mpr hpow_d1_pos.le),
          Real.inv_rpow hpow_d1_pos.le, Real.inv_rpow hε.1.le,
          mul_assoc, mul_comm ((lam1 ^ (((d : ℝ) - 1) / 2)) ^ s)⁻¹, ← mul_assoc,
          mul_inv_cancel₀ (Real.rpow_pos_of_pos hε.1 s).ne', one_mul,
          ← Real.rpow_neg hpow_d1_pos.le, ← Real.rpow_mul hpos1.le, ← Real.rpow_mul hpos1.le]
        congr 1; ring
      have hr_cancel : r ^ (-(((d : ℝ) - 1))) * r ^ ((d : ℕ) - 1) = 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hr_pos, Nat.cast_sub d.pos, Nat.cast_one,
          neg_add_cancel, Real.rpow_zero]
      have hquot :
          Real.log (infoComplexity .abs ε (tensorOp S₁ d) : ℝ) / ((ε⁻¹) ^ s + (d : ℝ) ^ t) ≤
          (εd ^ s * Real.log (jCount (univariateEigenvalue S₁) εd : ℝ)) *
            ((d : ℝ) * r ^ ((d : ℕ) - 1)) := by
        calc Real.log (infoComplexity .abs ε (tensorOp S₁ d) : ℝ) / ((ε⁻¹) ^ s + (d : ℝ) ^ t)
            ≤ ((d : ℝ) * Real.log (jCount (univariateEigenvalue S₁) εd : ℝ)) / (ε⁻¹) ^ s :=
              div_le_div₀ (by positivity) hlog_le (Real.rpow_pos_of_pos (inv_pos.mpr hε.1) s)
                (le_add_of_nonneg_right (by positivity))
          _ = ((d : ℝ) * Real.log (jCount (univariateEigenvalue S₁) εd : ℝ)) *
                (r ^ (-(((d : ℝ) - 1))) * r ^ ((d : ℕ) - 1)) / (ε⁻¹) ^ s := by
              rw [hr_cancel, mul_one]
          _ = ((εd ^ s * Real.log (jCount (univariateEigenvalue S₁) εd : ℝ)) *
                ((d : ℝ) * r ^ ((d : ℕ) - 1))) * ((ε⁻¹) ^ s) / (ε⁻¹) ^ s := by
              rw [← hεd_pow]; ring
          _ = _ := mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (inv_pos.mpr hε.1) s).ne'
      rcases le_or_gt D₁p d with hd_ge | hd_lt
      · have h1 := hD₁ (d : ℕ) (le_trans (by change D₁ ≤ D₁ + 2; omega)
          ((PNat.coe_le_coe D₁p d).mpr hd_ge))
        have heq : (d : ℝ) * r ^ ((d : ℕ) - 1) * r = ((d : ℕ) : ℝ) * r ^ (d : ℕ) := by
          rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel d.pos]
        rw [lt_div_iff₀ (by positivity)] at h1
        have h2 : (d : ℝ) * r ^ ((d : ℕ) - 1) < η / (M + 1) := by
          rw [lt_div_iff₀ (by positivity)]; nlinarith [hr_pos]
        calc _ ≤ _ := hquot
          _ ≤ M * (η / (M + 1)) := mul_le_mul (hbM _ hεd_mem).2 h2.le (by positivity) hM
          _ < η := by rw [mul_div, div_lt_iff₀ (by positivity)]; nlinarith
      · have hd_real : (d : ℝ) < (D₁p : ℝ) := by exact_mod_cast hd_lt
        have hε_lt : ε < ε₀ := (inv_lt_inv₀ hε₀_pos hε.1).mp (by linarith)
        have hpow_ge : lam1 ^ ((D₁p : ℝ) / 2) ≤ lam1 ^ (((d : ℝ) - 1) / 2) :=
          Real.rpow_le_rpow_of_exponent_ge hpos1 hlam1.le (by linarith)
        have hεd_lt : εd < δ₀ := by
          calc εd ≤ ε₀ / lam1 ^ (((d : ℝ) - 1) / 2) :=
                div_le_div_of_nonneg_right hε_lt.le hpow_d1_pos.le
            _ ≤ ε₀ / lam1 ^ ((D₁p : ℝ) / 2) :=
                div_le_div_of_nonneg_left hε₀_pos.le (Real.rpow_pos_of_pos hpos1 _) hpow_ge
            _ = δ₀ / 2 := mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hpos1 _).ne'
            _ < δ₀ := half_lt_self hδ₀_pos
        have hdist : dist εd 0 < δ₀ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hεd_mem.1]; exact hεd_lt
        calc _ ≤ _ := hquot
          _ ≤ (η / (C₁ + 1)) * C₁ :=
              mul_le_mul (hδ₀ hdist hεd_mem.1).le (hC₁_bd d) (by positivity) (by positivity)
          _ < η := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith

/-- **Complete characterization `(1.2)` when $\lambda_1 < 1$ (`wt8.tex` lines 455–458).** -/
theorem isAlgWeaklyTractable_abs_iff_of_lt_one {S₁ : H₁ →L[ℝ] G₁}
    (hS₁ : IsCompactOperator S₁) (hlam1 : univariateEigenvalue S₁ 1 < 1)
    {s t : ℝ} (hs : 0 < s) :
    IsAlgWeaklyTractable .abs s t S₁ ↔ HasPolyLogDecay (univariateEigenvalue S₁) s :=
  ⟨isAlgWeaklyTractable_abs_imp_hasPolyLogDecay hS₁ hlam1 hs,
   isAlgWeaklyTractable_abs_of_lt_one_of_hasPolyLogDecay hS₁ hlam1 hs⟩

/-! ### Case 2: $\lambda_1 = 1$ (`wt8.tex` lines 459–471) -/

omit [CompleteSpace H₁] in
private lemma exists_truncIndex_le_mul_log {S₁ : H₁ →L[ℝ] G₁} (hS₁ : IsCompactOperator S₁)
    (hpos1 : 0 < univariateEigenvalue S₁ 1) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ d : ℕ+,
      (truncIndex S₁ ε d : ℝ) ≤ C₂ * Real.log ε⁻¹ := by
  let lam := univariateEigenvalue S₁; let m := topMultiplicity S₁
  rcases le_or_gt (lam (m + 1)) 0 with hm_le | hm_pos
  · exact ⟨0, le_rfl, fun ε _ d ↦ by
      rw [truncIndex_def, seqTruncIndex_eq_zero_of_nonpos hm_le]; simp⟩
  · have hm_lt : lam (m + 1) < lam 1 := univariateEigenvalue_topMultiplicity_add_one_lt hS₁ hpos1
    let r : ℝ := lam (m + 1) / lam 1
    have hlog_r : 0 < Real.log r⁻¹ :=
      Real.log_pos ((one_lt_inv₀ (div_pos hm_pos hpos1)).mpr ((div_lt_one hpos1).mpr hm_lt))
    refine ⟨2 / Real.log r⁻¹, by positivity, fun ε hε d ↦ ?_⟩
    have hdef := seqTruncIndex_eq_min_ceil_sub_one_of_pos hm_pos ε d
    change seqTruncIndex lam m ε d = _ at hdef
    have hle1 : (truncIndex S₁ ε d : ℝ) ≤
        ((Nat.ceil (Real.log (ε ^ (-2 : ℝ)) / Real.log r⁻¹) - 1 : ℕ) : ℝ) := by
      change (seqTruncIndex lam m ε d : ℝ) ≤ _; rw [hdef]; exact Nat.cast_le.mpr (min_le_right _ _)
    have hsub : ((Nat.ceil (Real.log (ε ^ (-2 : ℝ)) / Real.log r⁻¹) - 1 : ℕ) : ℝ) =
        (Nat.ceil (Real.log (ε ^ (-2 : ℝ)) / Real.log r⁻¹) : ℝ) - 1 := by
      rw [Nat.cast_sub (one_le_ceil_log_ratio hm_pos hm_lt hε), Nat.cast_one]
    have hq_nn : 0 ≤ Real.log (ε ^ (-2 : ℝ)) / Real.log r⁻¹ :=
      div_nonneg (Real.log_nonneg
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε.1 hε.2.le (by norm_num))) hlog_r.le
    have hceil_lt := Nat.ceil_lt_add_one hq_nn
    have hlog_eq : Real.log (ε ^ (-2 : ℝ)) = 2 * Real.log ε⁻¹ := by
      rw [Real.log_rpow hε.1, Real.log_inv]; ring
    calc (truncIndex S₁ ε d : ℝ) ≤ (Nat.ceil (Real.log (ε ^ (-2 : ℝ)) / Real.log r⁻¹) : ℝ) - 1 := by
          linarith
      _ ≤ Real.log (ε ^ (-2 : ℝ)) / Real.log r⁻¹ := by linarith
      _ = (2 / Real.log r⁻¹) * Real.log ε⁻¹ := by rw [hlog_eq]; ring

private lemma descFactorial_le_pow_self (n k : ℕ) : n.descFactorial k ≤ n ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.descFactorial_succ, pow_succ']; exact Nat.mul_le_mul (Nat.sub_le n k) ih

private lemma isAlgWeaklyTractable_abs_of_eq_one_of_hasPolyLogDecay {S₁ : H₁ →L[ℝ] G₁}
    (hS₁ : IsCompactOperator S₁) (hlam1 : univariateEigenvalue S₁ 1 = 1)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hdec : HasPolyLogDecay (univariateEigenvalue S₁) s)
    (hdim : topMultiplicity S₁ = 1 ∨ 1 < t) :
    IsAlgWeaklyTractable .abs s t S₁ := by
  have hpos1 : 0 < univariateEigenvalue S₁ 1 := by linarith
  have hlim := (hasPolyLogDecay_iff_tendsto_jCount (antitone_univariateEigenvalue S₁)
    (tendsto_univariateEigenvalue_atTop_zero hS₁) hpos1 hs).mp hdec
  obtain ⟨C₂, hC₂, ha_bd⟩ := exists_truncIndex_le_mul_log hS₁ hpos1
  rw [isAlgWeaklyTractable_iff]
  have h1 :
      Tendsto
        (fun p : IBCDomain ↦
          (p.2 : ℝ) * Real.log (topMultiplicity S₁ : ℝ) / (((p.1 : ℝ)⁻¹) ^ s + (p.2 : ℝ) ^ t))
        tractabilityFilter (𝓝 0) := by
    rcases hdim with hm1 | ht1
    · refine tendsto_const_nhds.congr fun p ↦ by simp [hm1]
    · have hm1 : (1 : ℝ) ≤ (topMultiplicity S₁ : ℝ) := by exact_mod_cast (topMultiplicity S₁).pos
      refine squeeze_zero'
        (Eventually.of_forall fun p ↦
          div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
            (add_pos (Real.rpow_pos_of_pos (inv_pos.mpr p.1.2.1) s)
              (Real.rpow_pos_of_pos (Nat.cast_pos.mpr p.2.pos) t)).le)
        (Eventually.of_forall fun p ↦ ?_)
        (tendsto_dim_mul_log_div_rpow_add_rpow hs ht1 hm1)
      have hd1 : (1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast p.2.pos
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by positivity) (le_mul_of_one_le_right (by positivity) hd1))
        (Nat.cast_nonneg _))
        (add_pos (Real.rpow_pos_of_pos (inv_pos.mpr p.1.2.1) s)
          (Real.rpow_pos_of_pos (Nat.cast_pos.mpr p.2.pos) t)).le
  have h2 :
      Tendsto
        (fun p : IBCDomain ↦
          (truncIndex S₁ p.1 p.2 : ℝ) * Real.log (p.2 : ℝ) / (((p.1 : ℝ)⁻¹) ^ s + (p.2 : ℝ) ^ t))
        tractabilityFilter (𝓝 0) := by
    have hbase := (tendsto_log_mul_log_div_rpow_add_rpow hs ht).const_mul C₂
    rw [mul_zero] at hbase
    refine squeeze_zero' (Eventually.of_forall fun p ↦ div_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
        (add_pos (Real.rpow_pos_of_pos (inv_pos.mpr p.1.2.1) s)
          (Real.rpow_pos_of_pos (Nat.cast_pos.mpr p.2.pos) t)).le)
      (Eventually.of_forall fun p ↦ ?_) hbase
    have hden_pos : 0 < ((p.1 : ℝ)⁻¹) ^ s + (p.2 : ℝ) ^ t :=
      add_pos (Real.rpow_pos_of_pos (inv_pos.mpr p.1.2.1) s)
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr p.2.pos) t)
    calc (truncIndex S₁ p.1 p.2 : ℝ) * Real.log (p.2 : ℝ) / (((p.1 : ℝ)⁻¹) ^ s + (p.2 : ℝ) ^ t)
        ≤ (C₂ * Real.log (p.1 : ℝ)⁻¹) * Real.log (p.2 : ℝ) /
            (((p.1 : ℝ)⁻¹) ^ s + (p.2 : ℝ) ^ t) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (ha_bd p.1 p.1.2 p.2) (Real.log_natCast_nonneg _))
            hden_pos.le
      _ = C₂ * (Real.log (p.1 : ℝ)⁻¹ * Real.log (p.2 : ℝ) /
            (((p.1 : ℝ)⁻¹) ^ s + (p.2 : ℝ) ^ t)) := by ring
  let N_sum : ℝ → ℕ+ → ℝ := fun ε d ↦
    ∑ k ∈ Finset.Icc 1 (truncIndex S₁ ε d),
      Real.log (jCount (univariateEigenvalue S₁) (ε ^ (1 / (k : ℝ))) : ℝ)
  let B_eps : ℝ → ℝ := fun ε ↦
    Real.log (jCount (univariateEigenvalue S₁) ε : ℝ) +
      C₂ * Real.log ε⁻¹ * Real.log (jCount (univariateEigenvalue S₁) (ε ^ ((1 : ℝ) / 2)) : ℝ)
  have hB_nn : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ B_eps ε := by
    intro ε hε; dsimp only [B_eps]
    exact add_nonneg (Real.log_natCast_nonneg _)
      (mul_nonneg (mul_nonneg hC₂ (Real.log_nonneg ((one_lt_inv₀ hε.1).mpr hε.2).le))
        (Real.log_natCast_nonneg _))
  have hN_le_B : ∀ (ε : ℝ) (hε : ε ∈ Set.Ioo 0 1) (d : ℕ+), N_sum ε d ≤ B_eps ε := by
    intro ε hε d; dsimp only [N_sum, B_eps]; let a := truncIndex S₁ ε d
    rcases eq_or_ne a 0 with ha0 | hane
    · have ha0' : truncIndex S₁ ε d = 0 := ha0
      simp only [ha0', Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty]
      exact hB_nn ε hε
    · have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr hane
      have hsplit : Finset.Icc 1 a = insert 1 (Finset.Icc 2 a) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      change (∑ k ∈ Finset.Icc 1 a, _) ≤ _
      rw [hsplit, Finset.sum_insert (by simp : 1 ∉ Finset.Icc 2 a)]
      simp only [Nat.cast_one, div_one, Real.rpow_one]
      have hhalf_mem : ε ^ ((1 : ℝ) / 2) ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨Real.rpow_pos_of_pos hε.1 _, Real.rpow_lt_one hε.1.le hε.2 (by positivity)⟩
      have hterm2 : ∀ k ∈ Finset.Icc 2 a,
          Real.log (jCount (univariateEigenvalue S₁) (ε ^ (1 / (k : ℝ))) : ℝ) ≤
            Real.log (jCount (univariateEigenvalue S₁) (ε ^ ((1 : ℝ) / 2)) : ℝ) := by
        intro k hk; have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        have hxk_mem : ε ^ (1 / (k : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨Real.rpow_pos_of_pos hε.1 _, Real.rpow_lt_one hε.1.le hε.2 (one_div_pos.mpr hk_pos)⟩
        have hj_le := antitoneOn_jCount_Ioo (antitone_univariateEigenvalue S₁)
          (tendsto_univariateEigenvalue_atTop_zero hS₁) hhalf_mem hxk_mem
          (Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2.le
            (div_le_div_of_nonneg_left zero_le_one zero_lt_two hk_ge2))
        rcases eq_or_ne (jCount (univariateEigenvalue S₁) (ε ^ (1 / (k : ℝ)))) 0 with h0 | hne
        · rw [h0, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg _
        · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)) (Nat.cast_le.mpr hj_le)
      have htail :
          (∑ k ∈ Finset.Icc 2 a,
            Real.log (jCount (univariateEigenvalue S₁) (ε ^ (1 / (k : ℝ))) : ℝ)) ≤
            C₂ * Real.log ε⁻¹ *
              Real.log (jCount (univariateEigenvalue S₁) (ε ^ ((1 : ℝ) / 2)) : ℝ) := by
        calc ∑ k ∈ Finset.Icc 2 a,
              Real.log (jCount (univariateEigenvalue S₁) (ε ^ (1 / (k : ℝ))) : ℝ)
            ≤ ∑ _k ∈ Finset.Icc 2 a,
                Real.log (jCount (univariateEigenvalue S₁) (ε ^ ((1 : ℝ) / 2)) : ℝ) :=
              Finset.sum_le_sum hterm2
          _ = ((Finset.Icc 2 a).card : ℝ) *
                Real.log (jCount (univariateEigenvalue S₁) (ε ^ ((1 : ℝ) / 2)) : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (a : ℝ) * Real.log (jCount (univariateEigenvalue S₁) (ε ^ ((1 : ℝ) / 2)) : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
              rw [Nat.card_Icc]; exact_mod_cast (show a + 1 - 2 ≤ a by omega)
          _ ≤ (C₂ * Real.log ε⁻¹) *
                Real.log (jCount (univariateEigenvalue S₁) (ε ^ ((1 : ℝ) / 2)) : ℝ) :=
              mul_le_mul_of_nonneg_right (ha_bd ε hε d) (Real.log_natCast_nonneg _)
      linarith
  let g : ℝ → ℝ := fun ε ↦
    ε ^ s * Real.log (jCount (univariateEigenvalue S₁) ε : ℝ) +
      C₂ * (Real.log ε⁻¹ * ε ^ (s / 2)) *
        ((ε ^ ((1 : ℝ) / 2)) ^ s *
          Real.log (jCount (univariateEigenvalue S₁) (ε ^ ((1 : ℝ) / 2)) : ℝ))
  have hg_lim : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have hhalf_map : Tendsto (fun x : ℝ ↦ x ^ ((1 : ℝ) / 2)) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc :=
          (Real.continuousAt_rpow_const 0 ((1 : ℝ) / 2) (Or.inr (by positivity))).tendsto
        have hc' := hc.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        rwa [Real.zero_rpow (by positivity)] at hc'
      · filter_upwards [self_mem_nhdsWithin] with x hx; exact Real.rpow_pos_of_pos hx _
    have h2 : Tendsto (fun x : ℝ ↦ C₂ * (Real.log x⁻¹ * x ^ (s / 2)) *
        ((x ^ ((1 : ℝ) / 2)) ^ s *
          Real.log (jCount (univariateEigenvalue S₁) (x ^ ((1 : ℝ) / 2)) : ℝ)))
        (𝓝[>] 0) (𝓝 0) := by
      have hmul := ((tendsto_log_rpow_nhdsGT_zero (half_pos hs)).const_mul C₂).mul
        (hlim.comp hhalf_map)
      rwa [mul_zero] at hmul
    have hadd := hlim.add h2; rwa [add_zero] at hadd
  have hB_eq_g : ∀ ε : ℝ, 0 < ε → B_eps ε / (ε⁻¹) ^ s = g ε := by
    intro ε hε
    have hpow_half : ε ^ (s / 2) * (ε ^ ((1 : ℝ) / 2)) ^ s = ε ^ s := by
      rw [← Real.rpow_mul hε.le, ← Real.rpow_add hε]; congr 1; ring
    dsimp only [B_eps, g]; rw [Real.inv_rpow hε.le, div_inv_eq_mul, mul_comm]
    calc ε ^ s * (Real.log (jCount (univariateEigenvalue S₁) ε : ℝ) +
            C₂ * Real.log ε⁻¹ *
              Real.log (jCount (univariateEigenvalue S₁) (ε ^ ((1 : ℝ) / 2)) : ℝ))
        = ε ^ s * Real.log (jCount (univariateEigenvalue S₁) ε : ℝ) +
            C₂ * Real.log ε⁻¹ * (ε ^ (s / 2) * (ε ^ ((1 : ℝ) / 2)) ^ s) *
              Real.log (jCount (univariateEigenvalue S₁) (ε ^ ((1 : ℝ) / 2)) : ℝ) := by
          rw [hpow_half]; ring
      _ = _ := by ring
  have h3 :
      Tendsto
        (fun p : IBCDomain ↦ N_sum p.1 p.2 / (((p.1 : ℝ)⁻¹) ^ s + (p.2 : ℝ) ^ t))
        tractabilityFilter (𝓝 0) := by
    rw [tendsto_tractabilityFilter_nhds_zero_iff]; intro η hη
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp ((tendsto_order.mp hg_lim).2 η hη))
    let ε₀ : ℝ := min (1 / 2) (δ₁ / 2)
    have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (half_pos hδ₁_pos)
    have hε₀_lt1 : ε₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let K₀ : ℝ := B_eps ε₀; have hK₀_nn : 0 ≤ K₀ := hB_nn ε₀ ⟨hε₀_pos, hε₀_lt1⟩
    refine ⟨((K₀ + 1) / η) ^ (1 / t) + ε₀⁻¹ + 1, fun ε hε d hR ↦ ?_⟩
    have hden_pos : 0 < (ε⁻¹) ^ s + (d : ℝ) ^ t :=
      add_pos (Real.rpow_pos_of_pos (inv_pos.mpr hε.1) s)
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr d.pos) t)
    dsimp only [N_sum]
    rw [abs_of_nonneg
      (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.log_natCast_nonneg _) hden_pos.le)]
    rcases lt_or_ge ε ε₀ with hlt | hge
    · have hdist : dist ε 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]
        exact hlt.trans_le ((min_le_right _ _).trans (half_le_self hδ₁_pos.le))
      calc N_sum ε d / ((ε⁻¹) ^ s + (d : ℝ) ^ t)
          ≤ B_eps ε / (ε⁻¹) ^ s :=
            div_le_div₀ (hB_nn ε hε) (hN_le_B ε hε d) (Real.rpow_pos_of_pos (inv_pos.mpr hε.1) s)
              (le_add_of_nonneg_right (by positivity))
        _ = g ε := hB_eq_g ε hε.1
        _ < η := hδ₁ hdist hε.1
    · have hinv : ε⁻¹ ≤ ε₀⁻¹ := (inv_le_inv₀ hε.1 hε₀_pos).mpr hge
      have hdt_gt : (K₀ + 1) / η < (d : ℝ) ^ t := by
        have h1 := Real.rpow_lt_rpow (by positivity)
          (by linarith : ((K₀ + 1) / η) ^ (1 / t) < (d : ℝ)) ht
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel ht.ne', Real.rpow_one] at h1
      have hj1 := antitoneOn_jCount_Ioo (antitone_univariateEigenvalue S₁)
        (tendsto_univariateEigenvalue_atTop_zero hS₁) ⟨hε₀_pos, hε₀_lt1⟩ hε hge
      have hhalf0 : ε₀ ^ ((1 : ℝ) / 2) ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨Real.rpow_pos_of_pos hε₀_pos _, Real.rpow_lt_one hε₀_pos.le hε₀_lt1 (by positivity)⟩
      have hhalf : ε ^ ((1 : ℝ) / 2) ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨Real.rpow_pos_of_pos hε.1 _, Real.rpow_lt_one hε.1.le hε.2 (by positivity)⟩
      have hj2 := antitoneOn_jCount_Ioo (antitone_univariateEigenvalue S₁)
        (tendsto_univariateEigenvalue_atTop_zero hS₁) hhalf0 hhalf
        (Real.rpow_le_rpow hε₀_pos.le hge (by positivity))
      have hlj1 : Real.log (jCount (univariateEigenvalue S₁) ε : ℝ) ≤
          Real.log (jCount (univariateEigenvalue S₁) ε₀ : ℝ) := by
        rcases eq_or_ne (jCount (univariateEigenvalue S₁) ε) 0 with h0 | hne
        · rw [h0, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg _
        · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)) (Nat.cast_le.mpr hj1)
      have hlj2 : Real.log (jCount (univariateEigenvalue S₁) (ε ^ ((1 : ℝ) / 2)) : ℝ) ≤
          Real.log (jCount (univariateEigenvalue S₁) (ε₀ ^ ((1 : ℝ) / 2)) : ℝ) := by
        rcases eq_or_ne (jCount (univariateEigenvalue S₁) (ε ^ ((1 : ℝ) / 2))) 0 with h0 | hne
        · rw [h0, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg _
        · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)) (Nat.cast_le.mpr hj2)
      have hB_le : B_eps ε ≤ K₀ := by
        dsimp only [K₀, B_eps]
        have hmul_le := mul_le_mul
          (mul_le_mul_of_nonneg_left (Real.log_le_log (inv_pos.mpr hε.1) hinv) hC₂)
          hlj2 (Real.log_natCast_nonneg _)
          (mul_nonneg hC₂ (Real.log_nonneg ((one_lt_inv₀ hε₀_pos).mpr hε₀_lt1).le))
        linarith
      calc N_sum ε d / ((ε⁻¹) ^ s + (d : ℝ) ^ t)
          ≤ K₀ / (d : ℝ) ^ t :=
            div_le_div₀ hK₀_nn ((hN_le_B ε hε d).trans hB_le)
              (Real.rpow_pos_of_pos (Nat.cast_pos.mpr d.pos) t)
              (le_add_of_nonneg_left (Real.rpow_nonneg (inv_nonneg.mpr hε.1.le) s))
        _ < η := by
            rw [div_lt_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr d.pos) t)]
            have := (div_lt_iff₀ hη).mp hdt_gt; nlinarith
  have hsum_lim := (h1.add h2).add h3; rw [zero_add, zero_add] at hsum_lim
  refine squeeze_zero' (Eventually.of_forall fun p ↦ div_nonneg (Real.log_natCast_nonneg _)
      (add_pos (Real.rpow_pos_of_pos (inv_pos.mpr p.1.2.1) s)
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr p.2.pos) t)).le)
    (Eventually.of_forall fun p ↦ ?_) hsum_lim
  have hcard_le :
      infoComplexity .abs (p.1 : ℝ) (tensorOp S₁ p.2) ≤
        (p.2 : ℕ).descFactorial (truncIndex S₁ p.1 p.2) *
          (topMultiplicity S₁ : ℕ) ^ ((p.2 : ℕ) - truncIndex S₁ p.1 p.2) *
          ∏ k ∈ Finset.Icc 1 (truncIndex S₁ p.1 p.2),
            jCount (univariateEigenvalue S₁) ((p.1 : ℝ) ^ (1 / (k : ℝ))) := by
    rw [infoComplexity_abs_tensorOp_eq_nor S₁ hpos1 (p.1 : ℝ) p.2]
    have hdiv : (p.1 : ℝ) / (univariateEigenvalue S₁ 1) ^ ((p.2 : ℝ) / 2) = (p.1 : ℝ) := by
      rw [hlam1, Real.one_rpow, div_one]
    rw [hdiv, ← (infoComplexity_abs_tensorOp_normalizedOp_eq_nor S₁ hpos1 (p.1 : ℝ) p.2).2]
    exact infoComplexity_nor_normalizedOp_le hS₁ hpos1 p.1.2 p.2
  have hlog1 := log_nat_mul_prod_le (Nat.descFactorial_pos.mpr (seqTruncIndex_le_dim _ _ _ _))
    (pow_pos (topMultiplicity S₁).pos _) (Finset.Icc 1 (truncIndex S₁ p.1 p.2))
    (fun k ↦ jCount (univariateEigenvalue S₁) ((p.1 : ℝ) ^ (1 / (k : ℝ))))
    (fun k hk ↦ one_le_jCount (antitone_univariateEigenvalue S₁)
      (tendsto_univariateEigenvalue_atTop_zero hS₁) hpos1
      ⟨Real.rpow_pos_of_pos p.1.2.1 _, Real.rpow_lt_one p.1.2.1.le p.1.2.2
        (one_div_pos.mpr (by exact_mod_cast Nat.succ_le_iff.mp (Finset.mem_Icc.mp hk).1))⟩)
    hcard_le
  change Real.log (infoComplexity .abs (p.1 : ℝ) (tensorOp S₁ p.2) : ℝ) ≤
    Real.log (((p.2 : ℕ).descFactorial (truncIndex S₁ p.1 p.2) : ℕ) : ℝ) +
      Real.log (((topMultiplicity S₁ : ℕ) ^ ((p.2 : ℕ) - truncIndex S₁ p.1 p.2) : ℕ) : ℝ) +
      N_sum p.1 p.2 at hlog1
  have hdesc_le : Real.log (((p.2 : ℕ).descFactorial (truncIndex S₁ p.1 p.2) : ℕ) : ℝ) ≤
      (truncIndex S₁ p.1 p.2 : ℝ) * Real.log (p.2 : ℝ) := by
    have hle := Real.log_le_log (Nat.cast_pos.mpr
        (Nat.descFactorial_pos.mpr (seqTruncIndex_le_dim _ _ _ _)))
      (Nat.cast_le.mpr (descFactorial_le_pow_self (p.2 : ℕ) (truncIndex S₁ p.1 p.2)))
    push_cast at hle; rwa [Real.log_pow] at hle
  have hm_pow_le :
      Real.log (((topMultiplicity S₁ : ℕ) ^ ((p.2 : ℕ) - truncIndex S₁ p.1 p.2) : ℕ) : ℝ) ≤
      (p.2 : ℝ) * Real.log (topMultiplicity S₁ : ℝ) := by
    push_cast; rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (p.2 : ℕ) _)
      (Real.log_natCast_nonneg _)
  calc Real.log (infoComplexity .abs (p.1 : ℝ) (tensorOp S₁ p.2) : ℝ) /
          (((p.1 : ℝ)⁻¹) ^ s + (p.2 : ℝ) ^ t)
      ≤ ((p.2 : ℝ) * Real.log (topMultiplicity S₁ : ℝ) +
            (truncIndex S₁ p.1 p.2 : ℝ) * Real.log (p.2 : ℝ) + N_sum p.1 p.2) /
          (((p.1 : ℝ)⁻¹) ^ s + (p.2 : ℝ) ^ t) :=
        div_le_div_of_nonneg_right (by linarith)
          (add_pos (Real.rpow_pos_of_pos (inv_pos.mpr p.1.2.1) s)
            (Real.rpow_pos_of_pos (Nat.cast_pos.mpr p.2.pos) t)).le
    _ = _ := by ring

/-- **Characterization `(1)` when $\lambda_1 = 1$ and $m = 1$ (`wt8.tex` lines 461–464).** -/
theorem isAlgWeaklyTractable_abs_iff_of_eq_one_of_topMultiplicity_eq_one {S₁ : H₁ →L[ℝ] G₁}
    (hS₁ : IsCompactOperator S₁) (hlam1 : univariateEigenvalue S₁ 1 = 1)
    (hm : topMultiplicity S₁ = 1) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    IsAlgWeaklyTractable .abs s t S₁ ↔ HasPolyLogDecay (univariateEigenvalue S₁) s := by
  have hpos1 : 0 < univariateEigenvalue S₁ 1 := by linarith
  refine ⟨fun hWT ↦ ?_, fun hdec ↦
    isAlgWeaklyTractable_abs_of_eq_one_of_hasPolyLogDecay hS₁ hlam1 hs ht hdec (Or.inl hm)⟩
  rw [hasPolyLogDecay_iff_tendsto_jCount (antitone_univariateEigenvalue S₁)
    (tendsto_univariateEigenvalue_atTop_zero hS₁) hpos1 hs]
  exact tendsto_polyLogCounting_of_isAlgWeaklyTractable_abs hS₁ hpos1 hlam1.le hs hWT

/-- **Characterization `(2)` when $\lambda_1 = 1$ and $m > 1$ (`wt8.tex` lines 465–471).** -/
theorem isAlgWeaklyTractable_abs_iff_of_eq_one_of_one_lt_topMultiplicity {S₁ : H₁ →L[ℝ] G₁}
    (hS₁ : IsCompactOperator S₁) (hlam1 : univariateEigenvalue S₁ 1 = 1)
    (hm : 1 < topMultiplicity S₁) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    IsAlgWeaklyTractable .abs s t S₁ ↔
      1 < t ∧ HasPolyLogDecay (univariateEigenvalue S₁) s := by
  have hpos1 : 0 < univariateEigenvalue S₁ 1 := by linarith
  refine ⟨fun hWT ↦ ⟨?_, ?_⟩, fun ⟨ht1, hdec⟩ ↦
    isAlgWeaklyTractable_abs_of_eq_one_of_hasPolyLogDecay hS₁ hlam1 hs ht hdec (Or.inr ht1)⟩
  · have hlam2 : univariateEigenvalue S₁ 2 = 1 :=
      (univariateEigenvalue_eq_one_of_le_topMultiplicity S₁
        (PNat.add_one_le_iff.mpr hm)).trans hlam1
    have heps : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    have hslice :=
      Tendsto.comp_fixed_eps ((isAlgWeaklyTractable_iff .abs s t S₁).mp hWT) ⟨1 / 2, heps⟩
    have hhalf_inv : ((1 / 2 : ℝ))⁻¹ = 2 := by norm_num
    simp only [hhalf_inv] at hslice
    have hpow_le : ∀ d : ℕ+, 2 ^ (d : ℕ) ≤ infoComplexity .abs (1 / 2) (tensorOp S₁ d) := by
      intro d; have hcri : 0 < critFactor .abs (tensorOp S₁ d) := by simp
      rw [infoComplexity_eq_ncard hS₁ .abs (by norm_num) d hcri]
      simp only [critFactor_abs, one_pow, mul_one, tensorProductEigenvalue_def]
      have hsub : {bsj : Fin d → ℕ+ | ∀ k : Fin d, (bsj k : ℕ) ≤ 2} ⊆
          {bsj : Fin d → ℕ+ | (1 / 2 : ℝ) ^ 2 < ∏ k : Fin d, univariateEigenvalue S₁ (bsj k)} := by
        intro bsj hbsj; simp only [Set.mem_ofPred_eq] at hbsj ⊢
        have hprod : (∏ k : Fin d, univariateEigenvalue S₁ (bsj k)) = 1 := by
          calc ∏ k : Fin d, univariateEigenvalue S₁ (bsj k)
              = ∏ _k : Fin d, (1 : ℝ) := Finset.prod_congr rfl fun k _ ↦ by
                have h1 := (bsj k).pos; have h2 := hbsj k
                have hval : (bsj k : ℕ) = 1 ∨ (bsj k : ℕ) = 2 := by omega
                rcases hval with h | h
                · have hk1 : bsj k = 1 := PNat.eq h; rw [hk1, hlam1]
                · have hk2 : bsj k = 2 := PNat.eq h; rw [hk2, hlam2]
            _ = 1 := by simp
        rw [hprod]; norm_num
      exact (ncard_box_pnat_eq d 2).symm.le.trans (Set.ncard_le_ncard hsub
        (finite_superlevel_tensorProductEigenvalue hS₁ d (by norm_num)))
    by_contra! ht_le1
    have hd_real := tendsto_pnat_coe_real_atTop
    have hlin_lim :
        Tendsto (fun d : ℕ+ ↦ ((d : ℝ) * Real.log 2) / ((2 : ℝ) ^ s + (d : ℝ)))
          atTop (𝓝 (Real.log 2)) := by
      have hden : Tendsto (fun d : ℕ+ ↦ (2 : ℝ) ^ s / (d : ℝ) + 1) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds.div_atTop hd_real).add tendsto_const_nhds
      have hquot : Tendsto (fun d : ℕ+ ↦ Real.log 2 / ((2 : ℝ) ^ s / (d : ℝ) + 1))
          atTop (𝓝 (Real.log 2 / 1)) := tendsto_const_nhds.div hden one_ne_zero
      rw [div_one] at hquot; refine hquot.congr' ?_
      filter_upwards with d; have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr d.pos).ne'; field_simp
    have hle_ev :
        ∀ d : ℕ+, ((d : ℝ) * Real.log 2) / ((2 : ℝ) ^ s + (d : ℝ)) ≤
            Real.log (infoComplexity .abs (1 / 2) (tensorOp S₁ d) : ℝ) /
              ((2 : ℝ) ^ s + (d : ℝ) ^ t) := by
      intro d; have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast d.pos
      have hlog_le : (d : ℝ) * Real.log 2 ≤
          Real.log (infoComplexity .abs (1 / 2) (tensorOp S₁ d) : ℝ) := by
        have h1 := Real.log_le_log (Nat.cast_pos.mpr (pow_pos zero_lt_two (d : ℕ)))
          (Nat.cast_le.mpr (hpow_le d))
        push_cast at h1; rwa [Real.log_pow] at h1
      have hdt_le : (d : ℝ) ^ t ≤ (d : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le hd1 ht_le1
      have hden1 : 0 < (2 : ℝ) ^ s + (d : ℝ) ^ t := by positivity
      calc ((d : ℝ) * Real.log 2) / ((2 : ℝ) ^ s + (d : ℝ))
          ≤ ((d : ℝ) * Real.log 2) / ((2 : ℝ) ^ s + (d : ℝ) ^ t) :=
            div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two))
              hden1 (by linarith)
        _ ≤ Real.log (infoComplexity .abs (1 / 2) (tensorOp S₁ d) : ℝ) /
              ((2 : ℝ) ^ s + (d : ℝ) ^ t) := div_le_div_of_nonneg_right hlog_le hden1.le
    have hlim_le := le_of_tendsto_of_tendsto hlin_lim hslice (Eventually.of_forall hle_ev)
    linarith [Real.log_pos one_lt_two]
  · rw [hasPolyLogDecay_iff_tendsto_jCount (antitone_univariateEigenvalue S₁)
      (tendsto_univariateEigenvalue_atTop_zero hS₁) hpos1 hs]
    exact tendsto_polyLogCounting_of_isAlgWeaklyTractable_abs hS₁ hpos1 hlam1.le hs hWT

/-! ### Case 3: $\lambda_1 > 1$ Siedlecki–Weimar Bounds & `[SW15, Lemma 3.12]`
(`wt8.tex` lines 472–500) -/

/-- The Siedlecki–Weimar maximum functional (`wt8.tex` lines 476 and 483):
$\max_{\ell = 1, \dots, d} \ell \ln n^{\mathrm{ABS}}((\varepsilon / \lambda_1^{d/2})^{1/\ell},
S_1')$. -/
noncomputable def swMaxTerm (S₁ : H₁ →L[ℝ] G₁) (ε : ℝ) (d : ℕ+) : ℝ :=
  ((Finset.Icc 1 (d : ℕ)).image (fun l : ℕ ↦
    (l : ℝ) * Real.log (infoComplexity .abs
      ((ε / (univariateEigenvalue S₁ 1) ^ ((d : ℝ) / 2)) ^ (1 / (l : ℝ)))
      (normalizedOp S₁) : ℝ))).max'
    (Finset.image_nonempty.mpr (Finset.nonempty_Icc.mpr d.pos))

omit [CompleteSpace H₁] in
/-- Definitional formula for `swMaxTerm`. -/
theorem swMaxTerm_def (S₁ : H₁ →L[ℝ] G₁) (ε : ℝ) (d : ℕ+) :
    swMaxTerm S₁ ε d =
      ((Finset.Icc 1 (d : ℕ)).image (fun l : ℕ ↦
        (l : ℝ) * Real.log (infoComplexity .abs
          ((ε / (univariateEigenvalue S₁ 1) ^ ((d : ℝ) / 2)) ^ (1 / (l : ℝ)))
          (normalizedOp S₁) : ℝ))).max'
        (Finset.image_nonempty.mpr (Finset.nonempty_Icc.mpr d.pos)) := rfl

omit [CompleteSpace H₁] in
private lemma mul_log_infoComplexity_le_swMaxTerm (S₁ : H₁ →L[ℝ] G₁) (ε : ℝ) (d : ℕ+)
    {l : ℕ} (hl : l ∈ Finset.Icc 1 (d : ℕ)) :
    (l : ℝ) * Real.log (infoComplexity .abs
      ((ε / (univariateEigenvalue S₁ 1) ^ ((d : ℝ) / 2)) ^ (1 / (l : ℝ)))
      (normalizedOp S₁) : ℝ) ≤ swMaxTerm S₁ ε d := by
  rw [swMaxTerm_def]
  exact Finset.le_max' _ _
    (Finset.mem_image_of_mem (fun l : ℕ ↦ (l : ℝ) * Real.log (infoComplexity .abs
      ((ε / (univariateEigenvalue S₁ 1) ^ ((d : ℝ) / 2)) ^ (1 / (l : ℝ)))
      (normalizedOp S₁) : ℝ)) hl)

omit [CompleteSpace H₁] in
/-- Nonnegativity of `swMaxTerm`. -/
theorem swMaxTerm_nonneg (S₁ : H₁ →L[ℝ] G₁) (ε : ℝ) (d : ℕ+) : 0 ≤ swMaxTerm S₁ ε d :=
  (mul_nonneg (Nat.cast_nonneg 1) (Real.log_natCast_nonneg _)).trans
    (mul_log_infoComplexity_le_swMaxTerm S₁ ε d
      (Finset.mem_Icc.mpr ⟨le_rfl, d.pos⟩ : (1 : ℕ) ∈ Finset.Icc 1 (d : ℕ)))

private lemma pow_lt_fin_prod {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) {g : Fin n → ℝ}
    (hg : ∀ r : Fin n, a < g r) : a ^ n < ∏ r : Fin n, g r := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [pow_succ', Fin.prod_univ_succ]
    by_cases hn0 : n = 0
    · subst hn0; simp only [pow_zero, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      exact hg 0
    · exact mul_lt_mul'' (hg 0) (ih (by omega) (fun r ↦ hg r.succ))
        ha.le (pow_pos ha n).le

/-- Pointwise lower bound (`wt8.tex` line 476). -/
theorem swMaxTerm_le_log_infoComplexity_abs {S₁ : H₁ →L[ℝ] G₁} (hS₁ : IsCompactOperator S₁)
    (hlam1 : 1 < univariateEigenvalue S₁ 1) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (d : ℕ+) :
    swMaxTerm S₁ ε d ≤ Real.log (infoComplexity .abs ε (tensorOp S₁ d) : ℝ) := by
  have hpos1 : 0 < univariateEigenvalue S₁ 1 := zero_lt_one.trans hlam1
  let ε' : ℝ := ε / (univariateEigenvalue S₁ 1) ^ ((d : ℝ) / 2)
  have hε'_mem : ε' ∈ Set.Ioo (0 : ℝ) 1 := div_rpow_mem_Ioo hlam1 hε (by positivity)
  rw [swMaxTerm_def, Finset.max'_le_iff]
  intro y hy; obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨hl1, hld⟩ := Finset.mem_Icc.mp hl
  have hl_pos : (0 : ℝ) < (l : ℝ) := by positivity
  let xl : ℝ := ε' ^ (1 / (l : ℝ))
  have hxl_mem : xl ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hε'_mem.1 _,
      Real.rpow_lt_one hε'_mem.1.le hε'_mem.2 (one_div_pos.mpr hl_pos)⟩
  change (l : ℝ) * Real.log (infoComplexity .abs xl (normalizedOp S₁) : ℝ) ≤ _
  rw [infoComplexity_abs_normalizedOp_one_eq_jCount hS₁ hpos1 hxl_mem.1]
  let Jl : Set ℕ+ := {j : ℕ+ | xl ^ 2 * univariateEigenvalue S₁ 1 < univariateEigenvalue S₁ j}
  have hJl_fin : Jl.Finite := finite_superlevel_lam (antitone_univariateEigenvalue S₁)
    (tendsto_univariateEigenvalue_atTop_zero hS₁) hxl_mem
  have hpow_le : (jCount (univariateEigenvalue S₁) xl) ^ l ≤
      infoComplexity .abs ε (tensorOp S₁ d) := by
    have hcri : 0 < critFactor .abs (tensorOp S₁ d) := by simp
    rw [infoComplexity_eq_ncard hS₁ .abs hε.1 d hcri, jCount_of_mem_Ioo hxl_mem]
    simp only [critFactor_abs, one_pow, mul_one, tensorProductEigenvalue_def]
    let embed : (Fin l → ↑Jl) → (Fin d → ℕ+) := fun f k ↦
      if hk : (k : ℕ) < l then (f ⟨k, hk⟩).1 else 1
    have h_emb_eq : ∀ (f : Fin l → ↑Jl) (r : Fin l),
        embed f ⟨r.1, lt_of_lt_of_le r.2 hld⟩ = (f r).1 := by
      intro f r; dsimp only [embed]; rw [dite_eq_left r.2]
    have hinj : Function.Injective embed := fun f₁ f₂ heq ↦ funext fun r ↦ by
      have h1 := congr_fun heq ⟨r.1, lt_of_lt_of_le r.2 hld⟩
      rw [h_emb_eq, h_emb_eq] at h1
      exact Subtype.ext (show (f₁ r).val = (f₂ r).val from h1)
    have hmem : ∀ f : Fin l → ↑Jl, embed f ∈
        {bsj : Fin d → ℕ+ | ε ^ 2 < ∏ k : Fin d, univariateEigenvalue S₁ (bsj k)} := by
      intro f; simp only [Set.mem_ofPred_eq]
      let gIdx : Fin l → Fin d := fun r ↦ ⟨r.1, lt_of_lt_of_le r.2 hld⟩
      have hgInj : Function.Injective gIdx := fun a b h ↦ Fin.ext (Fin.mk.inj h)
      let S : Finset (Fin d) := Finset.univ.image gIdx
      have hS_iff : ∀ k : Fin d, k ∈ S ↔ (k : ℕ) < l := by
        intro k; simp only [S, gIdx, Finset.mem_image, Finset.mem_univ, true_and]; constructor
        · rintro ⟨r, rfl⟩; exact r.2
        · intro hk; exact ⟨⟨k.1, hk⟩, Fin.ext rfl⟩
      have hsplit_prod :
          (∏ k : Fin d, univariateEigenvalue S₁ (embed f k)) =
            (∏ r : Fin l, univariateEigenvalue S₁ (f r).1) *
              (univariateEigenvalue S₁ 1) ^ ((d : ℕ) - l) := by
        rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
        congr 1
        · rw [Finset.prod_image (fun _ _ _ _ h ↦ hgInj h)]
          exact Finset.prod_congr rfl fun r _ ↦ by dsimp only [gIdx]; rw [h_emb_eq]
        · have hcongr :
              (∏ k ∈ Finset.univ \ S, univariateEigenvalue S₁ (embed f k)) =
                ∏ _k ∈ Finset.univ \ S, univariateEigenvalue S₁ 1 :=
            Finset.prod_congr rfl fun k hk ↦ by
              have hnot : ¬ (k : ℕ) < l := fun hlt ↦
                (Finset.mem_sdiff.mp hk).2 ((hS_iff k).mpr hlt)
              dsimp only [embed]; rw [dite_eq_right hnot]
          rw [hcongr, Finset.prod_const, Finset.card_sdiff, Finset.inter_eq_left.mpr
            (Finset.subset_univ S), Finset.card_image_of_injective _ hgInj,
            Finset.card_univ, Fintype.card_fin, Finset.card_univ, Fintype.card_fin]
      rw [hsplit_prod]
      have hhead_gt : (xl ^ 2 * univariateEigenvalue S₁ 1) ^ l <
          ∏ r : Fin l, univariateEigenvalue S₁ (f r).1 :=
        pow_lt_fin_prod hl1 (mul_pos (sq_pos_of_pos hxl_mem.1) hpos1) (fun r ↦ (f r).2)
      have hxl_pow : (xl ^ 2 * univariateEigenvalue S₁ 1) ^ l *
          (univariateEigenvalue S₁ 1) ^ ((d : ℕ) - l) = ε ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm 2 l, pow_mul, mul_assoc, ← pow_add,
          Nat.add_sub_of_le hld]
        have hxll : xl ^ l = ε' := by
          dsimp only [xl]; rw [← Real.rpow_natCast, ← Real.rpow_mul hε'_mem.1.le,
            one_div_mul_cancel hl_pos.ne', Real.rpow_one]
        rw [hxll]; dsimp only [ε']
        rw [div_pow, ← Real.rpow_natCast ((univariateEigenvalue S₁ 1) ^ ((d : ℝ) / 2)),
          ← Real.rpow_mul hpos1.le,
          show ((d : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((d : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast, div_mul_cancel₀ _ (pow_pos hpos1 _).ne']
      calc ε ^ 2 = (xl ^ 2 * univariateEigenvalue S₁ 1) ^ l *
              (univariateEigenvalue S₁ 1) ^ ((d : ℕ) - l) := hxl_pow.symm
        _ < (∏ r : Fin l, univariateEigenvalue S₁ (f r).1) *
              (univariateEigenvalue S₁ 1) ^ ((d : ℕ) - l) :=
            mul_lt_mul_of_pos_right hhead_gt (pow_pos hpos1 _)
    have : Finite ↑Jl := hJl_fin.to_subtype
    have hfin_sup :
        {bsj : Fin d → ℕ+ | ε ^ 2 < ∏ k : Fin d, univariateEigenvalue S₁ (bsj k)}.Finite := by
      convert finite_superlevel_tensorProductEigenvalue hS₁ d (sq_pos_of_pos hε.1) using 1
      ext bsj; simp [tensorProductEigenvalue_def]
    have : Finite ↑{bsj : Fin d → ℕ+ | ε ^ 2 < ∏ k : Fin d, univariateEigenvalue S₁ (bsj k)} :=
      hfin_sup.to_subtype
    let := Fintype.ofFinite ↑Jl
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    have hcard_dom : Nat.card (Fin l → ↑Jl) = (Nat.card ↑Jl) ^ l := by
      rw [Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [← hcard_dom]
    exact Nat.card_le_card_of_injective (fun f ↦ ⟨embed f, hmem f⟩)
      (fun f₁ f₂ heq ↦ hinj (Subtype.mk.inj heq))
  have hj1 := one_le_jCount (antitone_univariateEigenvalue S₁)
    (tendsto_univariateEigenvalue_atTop_zero hS₁) hpos1 hxl_mem
  have hlog_le := Real.log_le_log (Nat.cast_pos.mpr (pow_pos hj1 l)) (Nat.cast_le.mpr hpow_le)
  push_cast at hlog_le; rwa [Real.log_pow] at hlog_le

/-- **Necessity in `[SW15]` for $\lambda_1 > 1$ (`wt8.tex` lines 472–478).** -/
theorem isAlgWeaklyTractable_abs_imp_swMaxTerm {S₁ : H₁ →L[ℝ] G₁} (hS₁ : IsCompactOperator S₁)
    (hlam1 : 1 < univariateEigenvalue S₁ 1) (hlam2 : 0 < univariateEigenvalue S₁ 2)
    {s t : ℝ} (ht : 0 < t) (hWT : IsAlgWeaklyTractable .abs s t S₁) :
    1 < t ∧
      Tendsto
        (fun p : IBCDomain ↦ swMaxTerm S₁ p.1 p.2 / (((p.1 : ℝ)⁻¹) ^ s + (p.2 : ℝ) ^ t))
        tractabilityFilter (𝓝 0) := by
  have hden_pos : ∀ p : IBCDomain, 0 < ((p.1 : ℝ)⁻¹) ^ s + (p.2 : ℝ) ^ t := fun p ↦
    add_pos (Real.rpow_pos_of_pos (inv_pos.mpr p.1.2.1) s)
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr p.2.pos) t)
  refine ⟨(isAlgWeaklyTractable_abs_imp hS₁ hlam1 hlam2 ht hWT).1, ?_⟩
  refine squeeze_zero'
    (Eventually.of_forall fun p ↦ div_nonneg (swMaxTerm_nonneg S₁ p.1 p.2) (hden_pos p).le)
    (Eventually.of_forall fun p ↦
      div_le_div_of_nonneg_right (swMaxTerm_le_log_infoComplexity_abs hS₁ hlam1 p.1.2 p.2)
        (hden_pos p).le)
    ((isAlgWeaklyTractable_iff .abs s t S₁).mp hWT)

private lemma harmonic_sum_Icc_le (d : ℕ+) :
    ∑ k ∈ Finset.Icc 1 (d : ℕ), (1 / (k : ℝ)) ≤ 1 + Real.log (d : ℝ) := by
  have hnat : ∀ n : ℕ,
      ∑ k ∈ Finset.Icc 1 (n + 1), (1 / (k : ℝ)) ≤ 1 + Real.log ((n + 1 : ℕ) : ℝ) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have hsplit : Finset.Icc 1 (n + 1 + 1) = insert (n + 1 + 1) (Finset.Icc 1 (n + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp : n + 1 + 1 ∉ Finset.Icc 1 (n + 1))]
      have hpos_n1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have hpos_n2 : (0 : ℝ) < ((n + 1 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
      have hlog_step :
          1 / ((n + 1 + 1 : ℕ) : ℝ) ≤
            Real.log ((n + 1 + 1 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) := by
        rw [← Real.log_div hpos_n2.ne' hpos_n1.ne']
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hpos_n2 hpos_n1)
        have heq : 1 - (((n + 1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))⁻¹ =
            1 / ((n + 1 + 1 : ℕ) : ℝ) := by push_cast; field_simp; ring
        rwa [heq] at h1
      linarith
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero d.pos.ne'
  have hd_eq : (d : ℝ) = ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn
  calc ∑ k ∈ Finset.Icc 1 (d : ℕ), (1 / (k : ℝ))
      = ∑ k ∈ Finset.Icc 1 (n + 1), (1 / (k : ℝ)) := by rw [hn]
    _ ≤ 1 + Real.log ((n + 1 : ℕ) : ℝ) := hnat n
    _ = 1 + Real.log (d : ℝ) := by rw [hd_eq]

private lemma swMaxTerm_one_le_two {S₁ : H₁ →L[ℝ] G₁} (hS₁ : IsCompactOperator S₁)
    (hlam1 : 1 < univariateEigenvalue S₁ 1) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    swMaxTerm S₁ ε 1 ≤ swMaxTerm S₁ ε 2 := by
  have hpos1 : 0 < univariateEigenvalue S₁ 1 := zero_lt_one.trans hlam1
  let ε₁ : ℝ := ε / (univariateEigenvalue S₁ 1) ^ (((1 : ℕ+) : ℝ) / 2)
  let ε₂ : ℝ := ε / (univariateEigenvalue S₁ 1) ^ (((2 : ℕ+) : ℝ) / 2)
  have hε₁_mem : ε₁ ∈ Set.Ioo (0 : ℝ) 1 := div_rpow_mem_Ioo hlam1 hε (by positivity)
  have hε₂_mem : ε₂ ∈ Set.Ioo (0 : ℝ) 1 := div_rpow_mem_Ioo hlam1 hε (by positivity)
  have hsw1_le : swMaxTerm S₁ ε 1 ≤ Real.log (jCount (univariateEigenvalue S₁) ε₁ : ℝ) := by
    rw [swMaxTerm_def, Finset.max'_le_iff]
    intro y hy; obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hy
    have hl1 : l = 1 := by simp only [Finset.mem_Icc, PNat.val_ofNat] at hl; omega
    subst hl1; simp only [Nat.cast_one, div_one, Real.rpow_one, one_mul]
    rw [infoComplexity_abs_normalizedOp_one_eq_jCount hS₁ hpos1 hε₁_mem.1]
  have hj_le := antitoneOn_jCount_Ioo (antitone_univariateEigenvalue S₁)
    (tendsto_univariateEigenvalue_atTop_zero hS₁) hε₂_mem hε₁_mem
    (div_le_div_of_nonneg_left hε.1.le (Real.rpow_pos_of_pos hpos1 _)
      (Real.rpow_le_rpow_of_exponent_le hlam1.le (by norm_num)))
  have hlog_le := Real.log_le_log
    (Nat.cast_pos.mpr (one_le_jCount (antitone_univariateEigenvalue S₁)
      (tendsto_univariateEigenvalue_atTop_zero hS₁) hpos1 hε₁_mem))
    (Nat.cast_le.mpr hj_le)
  have h2_ge : Real.log (jCount (univariateEigenvalue S₁) ε₂ : ℝ) ≤ swMaxTerm S₁ ε 2 := by
    have h1 := mul_log_infoComplexity_le_swMaxTerm S₁ ε 2 (Finset.mem_Icc.mpr ⟨le_rfl, by decide⟩)
    simp only [Nat.cast_one, div_one, Real.rpow_one, one_mul] at h1
    rwa [infoComplexity_abs_normalizedOp_one_eq_jCount hS₁ hpos1 hε₂_mem.1] at h1
  exact hsw1_le.trans (hlog_le.trans h2_ge)

/-- **Sufficiency in `[SW15]` for $\lambda_1 > 1$ (`wt8.tex` lines 479–486).** -/
theorem isAlgWeaklyTractable_abs_of_swMaxTerm {S₁ : H₁ →L[ℝ] G₁} (hS₁ : IsCompactOperator S₁)
    (hlam1 : 1 < univariateEigenvalue S₁ 1) {s t : ℝ} (hs : 0 < s) (ht : 1 < t)
    (hlim :
      Tendsto
        (fun p : IBCDomain ↦
          Real.log (p.2 : ℝ) * swMaxTerm S₁ p.1 p.2 / (((p.1 : ℝ)⁻¹) ^ s + (p.2 : ℝ) ^ t))
        tractabilityFilter (𝓝 0)) :
    IsAlgWeaklyTractable .abs s t S₁ := by
  have hpos1 : 0 < univariateEigenvalue S₁ 1 := zero_lt_one.trans hlam1
  have hden_pos : ∀ (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (d : ℕ+), 0 < (ε⁻¹) ^ s + (d : ℝ) ^ t :=
    fun ε hε d ↦ add_pos (Real.rpow_pos_of_pos (inv_pos.mpr hε.1) s)
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr d.pos) t)
  rw [isAlgWeaklyTractable_iff]
  have hm1 : (1 : ℝ) ≤ (topMultiplicity S₁ : ℝ) := by exact_mod_cast (topMultiplicity S₁).pos
  have hdim_lim := tendsto_dim_mul_log_div_rpow_add_rpow hs ht hm1
  have hsw_lim :
      Tendsto
        (fun p : IBCDomain ↦
          (1 + Real.log (p.2 : ℝ)) * swMaxTerm S₁ p.1 p.2 / (((p.1 : ℝ)⁻¹) ^ s + (p.2 : ℝ) ^ t))
        tractabilityFilter (𝓝 0) := by
    rw [tendsto_tractabilityFilter_nhds_zero_iff]; intro η hη
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    let C : ℝ := max ((Real.log 2)⁻¹ * (1 + (2 : ℝ) ^ t)) (1 + (Real.log 2)⁻¹)
    have hC_pos : 0 < C := by positivity
    obtain ⟨R₁, hR₁⟩ := tendsto_tractabilityFilter_nhds_zero_iff.mp hlim (η / C) (by positivity)
    refine ⟨R₁, fun ε hε d hR ↦ ?_⟩
    rw [abs_of_nonneg (div_nonneg (mul_nonneg (by linarith [Real.log_natCast_nonneg (d : ℕ)])
      (swMaxTerm_nonneg S₁ ε d)) (hden_pos ε hε d).le)]
    rcases eq_or_ne d 1 with rfl | hd1
    · simp only [PNat.val_ofNat, Nat.cast_one, add_zero, Real.log_one, Real.one_rpow, one_mul]
        at hR ⊢
      have hR2 : R₁ ≤ ε⁻¹ + ((2 : ℕ+) : ℝ) := by change R₁ ≤ ε⁻¹ + (2 : ℝ); linarith
      have h2_bound := lt_of_le_of_lt (le_abs_self _) (hR₁ ε hε 2 hR2)
      have ha_nn : 0 ≤ (ε⁻¹) ^ s := Real.rpow_nonneg (inv_nonneg.mpr hε.1.le) s
      have hb_nn : 0 ≤ (2 : ℝ) ^ t := Real.rpow_nonneg zero_le_two t
      have h2t : ((2 : ℕ+) : ℝ) ^ t = (2 : ℝ) ^ t := rfl
      have hden_ratio :
          ((ε⁻¹) ^ s + ((2 : ℕ+) : ℝ) ^ t) / ((ε⁻¹) ^ s + 1) ≤ 1 + (2 : ℝ) ^ t := by
        rw [h2t, div_le_iff₀ (by positivity)]
        have hprod_nn : 0 ≤ (2 : ℝ) ^ t * (ε⁻¹) ^ s := mul_nonneg hb_nn ha_nn
        linarith [show (1 + (2 : ℝ) ^ t) * ((ε⁻¹) ^ s + 1) =
          (ε⁻¹) ^ s + (2 : ℝ) ^ t + ((2 : ℝ) ^ t * (ε⁻¹) ^ s + 1) by ring]
      have h2cast : ((2 : ℕ+) : ℝ) = 2 := rfl
      have hne2 : (ε⁻¹) ^ s + (2 : ℝ) ^ t ≠ 0 := by positivity
      have hfactor :
          swMaxTerm S₁ ε 2 / ((ε⁻¹) ^ s + 1) =
            ((Real.log 2)⁻¹ * (((ε⁻¹) ^ s + ((2 : ℕ+) : ℝ) ^ t) / ((ε⁻¹) ^ s + 1))) *
              (Real.log ((2 : ℕ+) : ℝ) * swMaxTerm S₁ ε 2 /
                ((ε⁻¹) ^ s + ((2 : ℕ+) : ℝ) ^ t)) := by
        rw [h2cast]
        have hne1 : (ε⁻¹) ^ s + 1 ≠ 0 := by positivity
        field_simp [hne2, hne1, hlog2_pos.ne']
      calc swMaxTerm S₁ ε 1 / ((ε⁻¹) ^ s + 1)
          ≤ swMaxTerm S₁ ε 2 / ((ε⁻¹) ^ s + 1) :=
            div_le_div_of_nonneg_right (swMaxTerm_one_le_two hS₁ hlam1 hε) (by linarith)
        _ = ((Real.log 2)⁻¹ * (((ε⁻¹) ^ s + ((2 : ℕ+) : ℝ) ^ t) / ((ε⁻¹) ^ s + 1))) *
              (Real.log ((2 : ℕ+) : ℝ) * swMaxTerm S₁ ε 2 /
                ((ε⁻¹) ^ s + ((2 : ℕ+) : ℝ) ^ t)) := hfactor
        _ ≤ C * (Real.log ((2 : ℕ+) : ℝ) * swMaxTerm S₁ ε 2 /
              ((ε⁻¹) ^ s + ((2 : ℕ+) : ℝ) ^ t)) :=
            mul_le_mul_of_nonneg_right
              ((mul_le_mul_of_nonneg_left hden_ratio (inv_nonneg.mpr hlog2_pos.le)).trans
                (le_max_left _ _))
              (div_nonneg (mul_nonneg (Real.log_natCast_nonneg 2) (swMaxTerm_nonneg S₁ ε 2))
                (hden_pos ε hε 2).le)
        _ < C * (η / C) := mul_lt_mul_of_pos_left h2_bound hC_pos
        _ = η := mul_div_cancel₀ _ hC_pos.ne'
    · have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by
        have : (d : ℕ) ≠ 1 := fun h ↦ hd1 (PNat.eq h)
        have : 2 ≤ (d : ℕ) := by have := d.pos; omega
        exact_mod_cast this
      have hlog_ge : Real.log 2 ≤ Real.log (d : ℝ) := Real.log_le_log zero_lt_two hd_ge2
      have h1_le : 1 ≤ (Real.log 2)⁻¹ * Real.log (d : ℝ) := by
        rw [← div_eq_inv_mul, le_div_iff₀ hlog2_pos]; linarith
      have hd_bound := lt_of_le_of_lt (le_abs_self _) (hR₁ ε hε d hR)
      calc (1 + Real.log (d : ℝ)) * swMaxTerm S₁ ε d / ((ε⁻¹) ^ s + (d : ℝ) ^ t)
          ≤ ((1 + (Real.log 2)⁻¹) * Real.log (d : ℝ)) * swMaxTerm S₁ ε d /
              ((ε⁻¹) ^ s + (d : ℝ) ^ t) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith) (swMaxTerm_nonneg S₁ ε d))
              (hden_pos ε hε d).le
        _ = (1 + (Real.log 2)⁻¹) *
              (Real.log (d : ℝ) * swMaxTerm S₁ ε d / ((ε⁻¹) ^ s + (d : ℝ) ^ t)) := by ring
        _ ≤ C * (Real.log (d : ℝ) * swMaxTerm S₁ ε d / ((ε⁻¹) ^ s + (d : ℝ) ^ t)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _)
              (div_nonneg (mul_nonneg (Real.log_natCast_nonneg (d : ℕ)) (swMaxTerm_nonneg S₁ ε d))
                (hden_pos ε hε d).le)
        _ < C * (η / C) := mul_lt_mul_of_pos_left hd_bound hC_pos
        _ = η := mul_div_cancel₀ _ hC_pos.ne'
  have hsum_lim := hdim_lim.add hsw_lim; rw [zero_add] at hsum_lim
  refine squeeze_zero' (Eventually.of_forall fun p ↦ div_nonneg (Real.log_natCast_nonneg _)
      (hden_pos p.1 p.1.2 p.2).le) (Eventually.of_forall fun p ↦ ?_) hsum_lim
  let ε' : ℝ := (p.1 : ℝ) / (univariateEigenvalue S₁ 1) ^ ((p.2 : ℝ) / 2)
  have hε'_mem : ε' ∈ Set.Ioo (0 : ℝ) 1 := div_rpow_mem_Ioo hlam1 p.1.2 (by positivity)
  have hcard_le : infoComplexity .abs (p.1 : ℝ) (tensorOp S₁ p.2) ≤
      (p.2 : ℕ).factorial * (topMultiplicity S₁ : ℕ) ^ (p.2 : ℕ) *
        ∏ k ∈ Finset.Icc 1 (p.2 : ℕ), jCount (univariateEigenvalue S₁) (ε' ^ (1 / (k : ℝ))) := by
    rw [infoComplexity_abs_tensorOp_eq_nor S₁ hpos1 (p.1 : ℝ) p.2,
      ← (infoComplexity_abs_tensorOp_normalizedOp_eq_nor S₁ hpos1 ε' p.2).2]
    exact infoComplexity_nor_normalizedOp_le_factorial hS₁ hpos1 hε'_mem p.2
  have hlog1 := log_nat_mul_prod_le (Nat.factorial_pos _) (pow_pos (topMultiplicity S₁).pos _)
    (Finset.Icc 1 (p.2 : ℕ)) (fun k ↦ jCount (univariateEigenvalue S₁) (ε' ^ (1 / (k : ℝ))))
    (fun k hk ↦ one_le_jCount (antitone_univariateEigenvalue S₁)
      (tendsto_univariateEigenvalue_atTop_zero hS₁) hpos1
      ⟨Real.rpow_pos_of_pos hε'_mem.1 _, Real.rpow_lt_one hε'_mem.1.le hε'_mem.2
        (one_div_pos.mpr (by exact_mod_cast Nat.succ_le_iff.mp (Finset.mem_Icc.mp hk).1))⟩)
    hcard_le
  have hfac_log : Real.log ((p.2 : ℕ).factorial : ℝ) ≤ (p.2 : ℝ) * Real.log (p.2 : ℝ) := by
    have hle := Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos _))
      (Nat.cast_le.mpr (Nat.factorial_le_pow (p.2 : ℕ)))
    push_cast at hle; rwa [Real.log_pow] at hle
  have hmd_log : (p.2 : ℝ) * Real.log (p.2 : ℝ) +
      Real.log (((topMultiplicity S₁ : ℕ) ^ (p.2 : ℕ) : ℕ) : ℝ) =
      (p.2 : ℝ) * Real.log ((topMultiplicity S₁ : ℝ) * (p.2 : ℝ)) := by
    push_cast; rw [Real.log_pow, Real.log_mul (Nat.cast_pos.mpr (topMultiplicity S₁).pos).ne'
      (Nat.cast_pos.mpr p.2.pos).ne']; ring
  have hsum_sw :
      (∑ k ∈ Finset.Icc 1 (p.2 : ℕ),
        Real.log (jCount (univariateEigenvalue S₁) (ε' ^ (1 / (k : ℝ))) : ℝ)) ≤
        (1 + Real.log (p.2 : ℝ)) * swMaxTerm S₁ p.1 p.2 := by
    calc ∑ k ∈ Finset.Icc 1 (p.2 : ℕ),
          Real.log (jCount (univariateEigenvalue S₁) (ε' ^ (1 / (k : ℝ))) : ℝ)
        ≤ ∑ k ∈ Finset.Icc 1 (p.2 : ℕ), (1 / (k : ℝ)) * swMaxTerm S₁ p.1 p.2 := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_pos : (0 : ℝ) < (k : ℝ) := by
            exact_mod_cast Nat.succ_le_iff.mp (Finset.mem_Icc.mp hk).1
          have hle_sw := mul_log_infoComplexity_le_swMaxTerm S₁ p.1 p.2 hk
          rw [infoComplexity_abs_normalizedOp_one_eq_jCount hS₁ hpos1
            (Real.rpow_pos_of_pos hε'_mem.1 _)] at hle_sw
          rw [one_div_mul_eq_div, le_div_iff₀ hk_pos, mul_comm]; exact hle_sw
      _ = (∑ k ∈ Finset.Icc 1 (p.2 : ℕ), (1 / (k : ℝ))) * swMaxTerm S₁ p.1 p.2 :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (1 + Real.log (p.2 : ℝ)) * swMaxTerm S₁ p.1 p.2 :=
          mul_le_mul_of_nonneg_right (harmonic_sum_Icc_le p.2) (swMaxTerm_nonneg S₁ p.1 p.2)
  calc Real.log (infoComplexity .abs (p.1 : ℝ) (tensorOp S₁ p.2) : ℝ) /
          (((p.1 : ℝ)⁻¹) ^ s + (p.2 : ℝ) ^ t)
      ≤ ((p.2 : ℝ) * Real.log ((topMultiplicity S₁ : ℝ) * (p.2 : ℝ)) +
            (1 + Real.log (p.2 : ℝ)) * swMaxTerm S₁ p.1 p.2) /
          (((p.1 : ℝ)⁻¹) ^ s + (p.2 : ℝ) ^ t) :=
        div_le_div_of_nonneg_right (by linarith) (hden_pos p.1 p.1.2 p.2).le
    _ = _ := add_div _ _ _

/-- **Siedlecki–Weimar `[SW15, Lemma 3.12]` (`wt8.tex` lines 493–497).** -/
theorem isAlgWeaklyTractable_abs_imp_hasLogDecay {S₁ : H₁ →L[ℝ] G₁} (hS₁ : IsCompactOperator S₁)
    (hlam1 : 1 < univariateEigenvalue S₁ 1) (hlam2 : 0 < univariateEigenvalue S₁ 2)
    {s t : ℝ} (ht : 0 < t) (hWT : IsAlgWeaklyTractable .abs s t S₁) :
    HasLogDecay (univariateEigenvalue S₁) t :=
  (isAlgWeaklyTractable_abs_imp hS₁ hlam1 hlam2 ht hWT).2

end SiedleckiWeimar

end Papers.arxiv_2606_13339
