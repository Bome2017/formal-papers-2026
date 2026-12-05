module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vsevolod Ivanov Ivanov, "Optimality
   conditions via exact penalty functions", arXiv:2602.17795, https://arxiv.org/abs/2602.17795v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_17795.Defs

import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Exact Penalization for Local and Isolated Local Minimizers

Formalization of the exact penalty theorems of Vsevolod Ivanov Ivanov,
*Optimality conditions via exact penalty functions* (`arXiv:2602.17795`, Sections 2 and 4):

1. **Theorem 2.1 (`\label{th-penalty}`, `exists_int_isLocalMinOn_penaltyObj`)**: Under closedness of
   $X$, local Lipschitz continuity of $f$ on $N_\delta(\bar x) \cap X$, lower semicontinuity of
   $g_i$, Hadamard differentiability of $h_j$ on $X$, and the directional penalty constraint
   qualification $d(x) \le -a < 0$ on $N_\delta(\bar x) \setminus S$, there exists an integer $s$
   such that every local minimizer $\bar x$ of `(P)` is a local minimizer of $F(\cdot, \gamma)$ on
   $G$ for all $\gamma > s$.
2. **Theorem 4.2 (`\label{th4.2}`, `exists_int_isIsolatedLocalMinOn_penaltyObj`)**: Under the same
   hypotheses together with $\bar x$ being an isolated local minimizer of `(P)`, there exists an
   integer $s$ such that $\bar x$ is an isolated local minimizer of $F(\cdot, \gamma)$ on $G$ for
   all $\gamma > s$.

## Main declarations

- `Papers.arxiv_2602_17795.exists_int_isLocalMinOn_penaltyObj_of_isClosed_ineqSet`.
- `Papers.arxiv_2602_17795.exists_int_isLocalMinOn_penaltyObj` (Theorem 2.1).
- `Papers.arxiv_2602_17795.exists_int_isIsolatedLocalMinOn_penaltyObj_of_isClosed_ineqSet`.
- `Papers.arxiv_2602_17795.exists_int_isIsolatedLocalMinOn_penaltyObj` (Theorem 4.2).

## Source correspondence

Anchored to `PENALTY_NEW.tex`:
- Theorem 2.1 (`\label{th-penalty}`, lines 249–362): `exists_int_isLocalMinOn_penaltyObj`.
- Theorem 4.2 (`\label{th4.2}`, lines 554–593): `exists_int_isIsolatedLocalMinOn_penaltyObj`.

## Formalization notes

See `Papers/arxiv_2602_17795/README.md` (`## Formalization Notes`) for notes on the proof of
Theorem 4.2 via the perturbed objective $\tilde f(x) = f(x) - A\|x - \bar x\|$.
-/

@[expose] public section

open Filter Set VariationalAnalysis
open scoped Topology BigOperators InnerProductSpace

namespace Papers.arxiv_2602_17795

private lemma mem_posTangentConeAt_iff_exists_seq_pos {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {x u : E} :
    u ∈ posTangentConeAt S x ↔
      ∃ (t : ℕ → ℝ) (w : ℕ → E), (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧
        Tendsto w atTop (𝓝 u) ∧ ∀ n, x + t n • w n ∈ S := by
  constructor
  · intro hu
    have : (hadamardWithinFilter S x u).NeBot := neBot_hadamardWithinFilter_iff.mpr hu
    have h0 : lowerHadamardDeriv (fun _ : E ↦ (0 : ℝ)) S x u < ⊤ := by
      rw [lowerHadamardDeriv_def]
      have hq : hadamardQuotient (fun _ : E ↦ (0 : ℝ)) x = fun _ ↦ (0 : EReal) := by
        ext p
        simp [hadamardQuotient_apply]
      rw [hq, (tendsto_const_nhds (x := (0 : EReal))).liminf_eq]
      exact EReal.zero_lt_top
    obtain ⟨t, w, ht_pos, ht0, hw, hS, _⟩ := exists_seq_tendsto_of_lowerHadamardDeriv_lt h0
    exact ⟨t, w, ht_pos, ht0, hw, hS⟩
  · rintro ⟨t, w, ht_pos, ht0, hw, hS⟩
    have hle := lowerHadamardDeriv_le_of_tendsto (fun _ : E ↦ (0 : ℝ)) ht_pos ht0 hw
      (Eventually.of_forall hS) (L := 0) (by simp)
    exact mem_posTangentConeAt_of_lowerHadamardDeriv_lt_top (hle.trans_lt EReal.zero_lt_top)

/-- Core exact-penalty theorem assuming `IsClosed (ineqSet X g)` directly (covering both
globally lower semicontinuous $g_i$ and functions $g_i$ Hadamard differentiable on closed $X$). -/
theorem exists_int_isLocalMinOn_penaltyObj_of_isClosed_ineqSet {l m q : ℕ}
    {f : EuclideanSpace ℝ (Fin l) → ℝ} {X : Set (EuclideanSpace ℝ (Fin l))}
    {g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ} {h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin l)} (hG : IsClosed (ineqSet X g))
    (hmin : IsLocalMinimizer f X g h xBar) {δ : ℝ} (hδ : 0 < δ) {L : NNReal}
    (hfLip : LipschitzOnWith L f (normBall xBar δ ∩ X))
    (hh : ∀ j : Fin q, HadamardDifferentiableOn (h j) X)
    (hcq : SatisfiesPenaltyCQ X g h xBar δ) :
    ∃ s : ℤ, ∀ γ : ℝ, (s : ℝ) < γ →
      IsLocalMinOn (fun x ↦ penaltyObj f h xBar x γ) (ineqSet X g) xBar := by
  obtain ⟨hxBar, hlocal⟩ := hmin
  have hh0 : ∀ j : Fin q, h j xBar = 0 := (mem_feasibleSet_iff.mp hxBar).2.2
  obtain ⟨δ₀, hδ₀, hmin_ball⟩ := isLocalMinOn_iff_ball.mp hlocal
  let δ₁ : ℝ := min δ (δ₀ / 2)
  have hδ₁ : 0 < δ₁ := lt_min hδ (half_pos hδ₀)
  have hδ₁_le_δ : δ₁ ≤ δ := min_le_left _ _
  have hδ₁_lt_δ₀ : δ₁ < δ₀ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₀)
  have hball_sub : normBall xBar δ₁ ⊆ normBall xBar δ :=
    Metric.closedBall_subset_closedBall hδ₁_le_δ
  have hfLip₁ : LipschitzOnWith L f (normBall xBar δ₁ ∩ X) :=
    hfLip.mono (inter_subset_inter_left _ hball_sub)
  have hmin₁ : ∀ x ∈ feasibleSet X g h ∩ normBall xBar δ₁, f xBar ≤ f x := by
    intro x ⟨hxS, hxB⟩
    refine hmin_ball x hxS ?_
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (mem_normBall_iff.mp hxB) hδ₁_lt_δ₀
  obtain ⟨a, ha, hd_le⟩ := hcq
  have hd_le₁ : ∀ x ∈ normBall xBar δ₁ \ feasibleSet X g h,
      penaltyRateInf X g h x ≤ ((-a : ℝ) : EReal) :=
    fun x ⟨hxB, hxnotS⟩ ↦ hd_le x ⟨hball_sub hxB, hxnotS⟩
  have hh_diff : HadamardDifferentiableOn (eqPenalty h) X := hadamardDifferentiableOn_eqPenalty hh
  have hh_cont : ContinuousOn (eqPenalty h) X := hh_diff.continuousOn
  have hG₁_comp : IsCompact (localIneqSet X g xBar δ₁) :=
    isCompact_localIneqSet_of_isClosed hG xBar δ₁
  have hG₁_sub_BX : localIneqSet X g xBar δ₁ ⊆ normBall xBar δ₁ ∩ X := fun x hx ↦
    ⟨hx.2, hx.1.1⟩
  have hG₁_sub_X : localIneqSet X g xBar δ₁ ⊆ X := fun x hx ↦ hx.1.1
  have hxBar_G₁ : xBar ∈ localIneqSet X g xBar δ₁ :=
    ⟨feasibleSet_subset_ineqSet X g h hxBar, mem_normBall_iff.mpr (by simp [hδ₁.le])⟩
  suffices hglobal : ∃ N : ℕ, ∀ γ : ℝ, (N : ℝ) < γ →
      ∀ x ∈ localIneqSet X g xBar δ₁, penaltyObj f h xBar xBar γ ≤ penaltyObj f h xBar x γ by
    obtain ⟨N, hN⟩ := hglobal
    refine ⟨(N : ℤ), fun γ hγ ↦ ?_⟩
    rw [Int.cast_natCast] at hγ
    rw [isLocalMinOn_iff_ball]
    refine ⟨δ₁, hδ₁, fun x hxG hxdist ↦ hN γ hγ x ⟨hxG, ?_⟩⟩
    rw [mem_normBall_iff, ← dist_eq_norm]
    exact hxdist.le
  by_contra! hcontra
  choose γ hγ x hx_mem hx_lt using hcontra
  have hF_cont : ∀ k : ℕ, ContinuousOn (fun z ↦ penaltyObj f h xBar z (γ k))
      (localIneqSet X g xBar δ₁) := by
    intro k
    refine ((hfLip₁.continuousOn.mono hG₁_sub_BX).add
      (continuousOn_const.mul (hh_cont.mono hG₁_sub_X))).add ?_
    exact (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).continuousOn
  have hex_min : ∀ k : ℕ, ∃ y ∈ localIneqSet X g xBar δ₁,
      IsMinOn (fun z ↦ penaltyObj f h xBar z (γ k)) (localIneqSet X g xBar δ₁) y :=
    fun k ↦ hG₁_comp.exists_isMinOn ⟨xBar, hxBar_G₁⟩ (hF_cont k)
  choose y hy_mem hy_min using hex_min
  have hy_lt : ∀ k : ℕ, penaltyObj f h xBar (y k) (γ k) < f xBar := by
    intro k
    calc
      penaltyObj f h xBar (y k) (γ k) ≤ penaltyObj f h xBar (x k) (γ k) := hy_min k (hx_mem k)
      _ < penaltyObj f h xBar xBar (γ k) := hx_lt k
      _ = f xBar := penaltyObj_self_of_forall_eq_zero f hh0 (γ k)
  have hy_ne : ∀ k : ℕ, y k ≠ xBar := by
    intro k heq
    have hlt := hy_lt k
    rw [heq, penaltyObj_self_of_forall_eq_zero f hh0 (γ k)] at hlt
    exact lt_irrefl _ hlt
  have hy_tendsto : Tendsto y atTop (𝓝 xBar) := by
    refine tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
    obtain ⟨yStar, hyStar_mem, ψ, hψ, hsub_lim⟩ :=
      hG₁_comp.tendsto_subseq fun m ↦ hy_mem (φ m)
    let η : ℕ → ℕ := φ ∘ ψ
    have hη_atTop : Tendsto η atTop atTop := hφ.comp hψ.tendsto_atTop
    have hy_sub : Tendsto (fun m ↦ y (η m)) atTop (𝓝 yStar) := hsub_lim
    have hf_sub : Tendsto (fun m ↦ f (y (η m))) atTop (𝓝 (f yStar)) :=
      (hfLip₁.continuousOn.mono hG₁_sub_BX yStar hyStar_mem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_sub
          (Eventually.of_forall fun m ↦ hy_mem (η m)))
    have hγ_sub : Tendsto (fun m ↦ γ (η m)) atTop atTop :=
      tendsto_atTop_mono (fun m ↦ (hγ (η m)).le) (tendsto_natCast_atTop_atTop.comp hη_atTop)
    have hh_zero_lim : Tendsto (fun m ↦ eqPenalty h (y (η m))) atTop (𝓝 0) := by
      have hupper : Tendsto (fun m ↦ (f xBar - f (y (η m))) / γ (η m)) atTop (𝓝 0) :=
        (tendsto_const_nhds.sub hf_sub).div_atTop hγ_sub
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
        (fun m ↦ eqPenalty_nonneg h (y (η m))) (fun m ↦ ?_)
      have hγ_pos : 0 < γ (η m) :=
        lt_of_le_of_lt (Nat.cast_nonneg _) (hγ (η m))
      have hle1 : f (y (η m)) + γ (η m) * eqPenalty h (y (η m)) ≤ f xBar := by
        have hnorm_nonneg : 0 ≤ (1 / 2 : ℝ) * ‖y (η m) - xBar‖ ^ 2 := by positivity
        linarith [hy_lt (η m), penaltyObj_apply f h xBar (y (η m)) (γ (η m))]
      rw [le_div_iff₀ hγ_pos, mul_comm]
      linarith
    have hh_yStar_lim : Tendsto (fun m ↦ eqPenalty h (y (η m))) atTop (𝓝 (eqPenalty h yStar)) :=
      (hh_cont yStar hyStar_mem.1.1).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_sub
          (Eventually.of_forall fun m ↦ (hy_mem (η m)).1.1))
    have hh_yStar : eqPenalty h yStar = 0 := tendsto_nhds_unique hh_yStar_lim hh_zero_lim
    have hyStar_feas : yStar ∈ feasibleSet X g h ∩ normBall xBar δ₁ :=
      ⟨⟨hyStar_mem.1, hh_yStar⟩, hyStar_mem.2⟩
    have hf_le : f xBar ≤ f yStar := hmin₁ yStar hyStar_feas
    have hquad_lim : Tendsto (fun m ↦ f (y (η m)) + (1 / 2 : ℝ) * ‖y (η m) - xBar‖ ^ 2)
        atTop (𝓝 (f yStar + (1 / 2 : ℝ) * ‖yStar - xBar‖ ^ 2)) :=
      hf_sub.add (tendsto_const_nhds.mul ((hy_sub.sub tendsto_const_nhds).norm.pow 2))
    have hquad_le : f yStar + (1 / 2 : ℝ) * ‖yStar - xBar‖ ^ 2 ≤ f xBar := by
      refine le_of_tendsto' hquad_lim fun m ↦ ?_
      have hγ_nonneg : 0 ≤ γ (η m) * eqPenalty h (y (η m)) :=
        mul_nonneg (lt_of_le_of_lt (Nat.cast_nonneg _) (hγ (η m))).le
          (eqPenalty_nonneg h (y (η m)))
      linarith [hy_lt (η m), penaltyObj_apply f h xBar (y (η m)) (γ (η m))]
    have hnorm_zero : ‖yStar - xBar‖ = 0 := by
      nlinarith [sq_nonneg ‖yStar - xBar‖]
    have hyStar_eq : yStar = xBar := sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
    exact ⟨ψ, hyStar_eq ▸ hy_sub⟩
  by_cases hinf : ∃ᶠ k in atTop, y k ∉ feasibleSet X g h
  · have hball_ev : ∀ᶠ k in atTop, ‖y k - xBar‖ < δ₁ := by
      simpa [dist_eq_norm] using (Metric.tendsto_atTop.mp hy_tendsto) δ₁ hδ₁
    have hγ_atTop : Tendsto γ atTop atTop :=
      tendsto_atTop_mono (fun k ↦ (hγ k).le) tendsto_natCast_atTop_atTop
    have hbig_ev : ∀ᶠ k in atTop, 2 * (L : ℝ) - (a / 4) * γ k + 2 * δ₁ + 1 < 0 := by
      have ha4 : 0 < a / 4 := by positivity
      have hlim : Tendsto (fun k ↦ 2 * (L : ℝ) + -(a / 4 * γ k) + 2 * δ₁ + 1) atTop atBot :=
        ((tendsto_const_nhds.add_atBot
          (tendsto_neg_atTop_atBot.comp (hγ_atTop.const_mul_atTop ha4))).atBot_add
          tendsto_const_nhds).atBot_add tendsto_const_nhds
      exact (hlim.eventually_lt_atBot 0).mono fun _ h ↦ by linarith
    obtain ⟨k, hyk_notS, hyk_ball, hγk_big⟩ :=
      (hinf.and_eventually (hball_ev.and hbig_ev)).exists
    have hyk_diff : y k ∈ normBall xBar δ₁ \ feasibleSet X g h :=
      ⟨mem_normBall_iff.mpr hyk_ball.le, hyk_notS⟩
    have hrate_lt : penaltyRateInf X g h (y k) < ((-a / 2 : ℝ) : EReal) := by
      refine (hd_le₁ (y k) hyk_diff).trans_lt ?_
      rw [EReal.coe_lt_coe_iff]
      linarith
    obtain ⟨u, hu_tanG, hu_norm, hu_deriv⟩ := exists_unit_tangent_of_penaltyRateInf_lt hrate_lt
    have hu_tanX : u ∈ posTangentConeAt X (y k) := by
      obtain ⟨t, w, ht_pos, ht0, hw, hG⟩ := mem_posTangentConeAt_iff_exists_seq_pos.mp hu_tanG
      exact mem_posTangentConeAt_iff_exists_seq_pos.mpr
        ⟨t, w, ht_pos, ht0, hw, fun n ↦ ineqSet_subset X g (hG n)⟩
    obtain ⟨dh, hdh⟩ := hh_diff (y k) (hy_mem k).1.1 u hu_tanX
    have hdh_lt : dh < -a / 2 := by
      rw [hdh.lowerHadamardDeriv_eq hu_tanX, EReal.coe_lt_coe_iff] at hu_deriv
      exact hu_deriv
    obtain ⟨t, w, ht_pos, ht0, hw, hG_seq⟩ := mem_posTangentConeAt_iff_exists_seq_pos.mp hu_tanG
    have hw_norm_lim : Tendsto (fun n ↦ ‖w n‖) atTop (𝓝 1) := by
      simpa [hu_norm] using hw.norm
    have hw_le2 : ∀ᶠ n in atTop, ‖w n‖ ≤ 2 :=
      (tendsto_order.mp hw_norm_lim).2 2 (by norm_num) |>.mono fun _ h ↦ h.le
    have hstep_lim : Tendsto (fun n ↦ y k + t n • w n) atTop (𝓝 (y k)) := by
      simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (ht0.smul hw)
    have hstep_ball : ∀ᶠ n in atTop, y k + t n • w n ∈ normBall xBar δ₁ := by
      have hdist_lim : Tendsto (fun n ↦ ‖(y k + t n • w n) - xBar‖) atTop (𝓝 ‖y k - xBar‖) :=
        (hstep_lim.sub tendsto_const_nhds).norm
      exact ((tendsto_order.mp hdist_lim).2 δ₁ hyk_ball).mono fun _ h ↦ mem_normBall_iff.mpr h.le
    have hh_quot_lim : Tendsto
        (fun n ↦ (t n)⁻¹ * (eqPenalty h (y k + t n • w n) - eqPenalty h (y k))) atTop (𝓝 dh) :=
      hdh.tendsto_seq ht_pos ht0 hw (Eventually.of_forall fun n ↦ ineqSet_subset X g (hG_seq n))
    have hh_drop : ∀ᶠ n in atTop,
        eqPenalty h (y k + t n • w n) - eqPenalty h (y k) ≤ -(a / 4) * t n := by
      have hev : ∀ᶠ n in atTop,
          (t n)⁻¹ * (eqPenalty h (y k + t n • w n) - eqPenalty h (y k)) < -a / 4 :=
        (tendsto_order.mp hh_quot_lim).2 (-a / 4) (by linarith)
      filter_upwards [hev] with n hn
      have hmul := mul_lt_mul_of_pos_left hn (ht_pos n)
      rw [← mul_assoc, mul_inv_cancel₀ (ht_pos n).ne', one_mul] at hmul
      linarith
    have ht_le_half : ∀ᶠ n in atTop, t n ≤ 1 / 2 :=
      ((tendsto_order.mp ht0).2 (1 / 2) (by norm_num)).mono fun _ h ↦ h.le
    have hquot_F_le : ∀ᶠ n in atTop,
        (((t n)⁻¹ * (penaltyObj f h xBar (y k + t n • w n) (γ k) -
          penaltyObj f h xBar (y k) (γ k)) : ℝ) : EReal) ≤
          ((2 * (L : ℝ) - (a / 4) * γ k + 2 * δ₁ + 1 : ℝ) : EReal) := by
      filter_upwards [hw_le2, hstep_ball, hh_drop, ht_le_half] with n hwn hbn hhn htn
      rw [EReal.coe_le_coe_iff]
      have hf_diff : |f (y k + t n • w n) - f (y k)| ≤ 2 * (L : ℝ) * t n := by
        have hlip := hfLip₁.dist_le_mul (y k + t n • w n) ⟨hbn, ineqSet_subset X g (hG_seq n)⟩
          (y k) ⟨(hy_mem k).2, (hy_mem k).1.1⟩
        rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (ht_pos n).le] at hlip
        calc
          |f (y k + t n • w n) - f (y k)| ≤ (L : ℝ) * (t n * ‖w n‖) := hlip
          _ ≤ (L : ℝ) * (t n * 2) := by
            have ht_nonneg : 0 ≤ t n := (ht_pos n).le
            gcongr
          _ = 2 * (L : ℝ) * t n := by ring
      have hf_upper : f (y k + t n • w n) - f (y k) ≤ 2 * (L : ℝ) * t n :=
        (le_abs_self _).trans hf_diff
      have hnorm_diff :
          (1 / 2 : ℝ) * ‖(y k + t n • w n) - xBar‖ ^ 2 - (1 / 2 : ℝ) * ‖y k - xBar‖ ^ 2 ≤
            (2 * δ₁ + 1) * t n := by
        have hsub : (y k + t n • w n) - xBar = (y k - xBar) + t n • w n := by abel
        rw [hsub, norm_add_sq_real, norm_smul, Real.norm_of_nonneg (ht_pos n).le,
          inner_smul_right]
        have hcs : ⟪y k - xBar, w n⟫_ℝ ≤ 2 * δ₁ := by
          calc
            ⟪y k - xBar, w n⟫_ℝ ≤ ‖y k - xBar‖ * ‖w n‖ := real_inner_le_norm _ _
            _ ≤ δ₁ * 2 := mul_le_mul (mem_normBall_iff.mp (hy_mem k).2) hwn (norm_nonneg _)
              hδ₁.le
            _ = 2 * δ₁ := by ring
        have hw_sq : ‖w n‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (w n)]
        have ht_sq : (t n) ^ 2 ≤ t n := by nlinarith [ht_pos n]
        have hinner_mul : t n * ⟪y k - xBar, w n⟫_ℝ ≤ t n * (2 * δ₁) :=
          mul_le_mul_of_nonneg_left hcs (ht_pos n).le
        nlinarith [ht_pos n]
      have hγk_nonneg : 0 ≤ γ k := (lt_of_le_of_lt (Nat.cast_nonneg k) (hγ k)).le
      have hγ_mul : γ k * (eqPenalty h (y k + t n • w n) - eqPenalty h (y k)) ≤
          γ k * (-(a / 4) * t n) :=
        mul_le_mul_of_nonneg_left hhn hγk_nonneg
      have hF_diff :
          penaltyObj f h xBar (y k + t n • w n) (γ k) - penaltyObj f h xBar (y k) (γ k) ≤
            (2 * (L : ℝ) - (a / 4) * γ k + 2 * δ₁ + 1) * t n := by
        simp only [penaltyObj_apply]
        linarith
      calc
        (t n)⁻¹ * (penaltyObj f h xBar (y k + t n • w n) (γ k) -
            penaltyObj f h xBar (y k) (γ k))
          ≤ (t n)⁻¹ * ((2 * (L : ℝ) - (a / 4) * γ k + 2 * δ₁ + 1) * t n) :=
            mul_le_mul_of_nonneg_left hF_diff (inv_nonneg.mpr (ht_pos n).le)
        _ = 2 * (L : ℝ) - (a / 4) * γ k + 2 * δ₁ + 1 := by
            rw [mul_comm _ (t n), ← mul_assoc, inv_mul_cancel₀ (ht_pos n).ne', one_mul]
    have hderiv_F_lt :
        lowerHadamardDeriv (fun z ↦ penaltyObj f h xBar z (γ k))
          (localIneqSet X g xBar δ₁) (y k) u < 0 := by
      have hstep_G₁ : ∀ᶠ n in atTop, y k + t n • w n ∈ localIneqSet X g xBar δ₁ :=
        hstep_ball.mono fun n hn ↦ ⟨hG_seq n, hn⟩
      have hlim_le : liminf (fun n ↦ (((t n)⁻¹ * (penaltyObj f h xBar (y k + t n • w n) (γ k) -
          penaltyObj f h xBar (y k) (γ k)) : ℝ) : EReal)) atTop ≤
          ((2 * (L : ℝ) - (a / 4) * γ k + 2 * δ₁ + 1 : ℝ) : EReal) :=
        liminf_le_of_frequently_le hquot_F_le.frequently ⟨⊥, Eventually.of_forall fun _ ↦ bot_le⟩
      refine (lowerHadamardDeriv_le_liminf_of_tendsto
        (fun z ↦ penaltyObj f h xBar z (γ k)) ht_pos ht0 hw hstep_G₁).trans_lt ?_
      refine hlim_le.trans_lt ?_
      rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]
      exact hγk_big
    have hderiv_F_nonneg :
        0 ≤ lowerHadamardDeriv (fun z ↦ penaltyObj f h xBar z (γ k))
          (localIneqSet X g xBar δ₁) (y k) u :=
      lowerHadamardDeriv_nonneg_of_isLocalMinOn (hy_min k).isLocalMinOn u
    exact not_lt_of_ge hderiv_F_nonneg hderiv_F_lt
  · rw [Filter.not_frequently] at hinf
    push Not at hinf
    obtain ⟨k, hykS⟩ := hinf.exists
    have hf_le : f xBar ≤ f (y k) := hmin₁ (y k) ⟨hykS, (hy_mem k).2⟩
    have hh_zero : eqPenalty h (y k) = 0 := hykS.2
    have hlt := hy_lt k
    simp only [penaltyObj_apply, hh_zero, mul_zero, add_zero] at hlt
    have hnorm_nonneg : 0 ≤ (1 / 2 : ℝ) * ‖y k - xBar‖ ^ 2 := by positivity
    linarith

/-- **Theorem 2.1** (`\label{th-penalty}` of `arXiv:2602.17795`): Let $\bar x$ be a local
minimizer of `(P)`, $X$ be closed, $f$ be $L$-Lipschitz on $N_\delta(\bar x) \cap X$ for some
$\delta > 0$, $g_i$ ($i = 1, \dots, m$) be lower semicontinuous, and $h_j$ ($j = 1, \dots, q$) be
Hadamard differentiable on $X$. Suppose there exists $a > 0$ with $d(x) \le -a$ for all
$x \in N_\delta(\bar x) \setminus S$. Then there exists an integer $s$ such that $\bar x$ is a
local minimizer of $F(\cdot, \gamma)$ on $G$ for all $\gamma > s$. -/
theorem exists_int_isLocalMinOn_penaltyObj {l m q : ℕ}
    {f : EuclideanSpace ℝ (Fin l) → ℝ} {X : Set (EuclideanSpace ℝ (Fin l))}
    {g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ} {h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin l)} (hX : IsClosed X)
    (hmin : IsLocalMinimizer f X g h xBar) {δ : ℝ} (hδ : 0 < δ) {L : NNReal}
    (hfLip : LipschitzOnWith L f (normBall xBar δ ∩ X))
    (hg : ∀ i : Fin m, LowerSemicontinuous (g i))
    (hh : ∀ j : Fin q, HadamardDifferentiableOn (h j) X)
    (hcq : SatisfiesPenaltyCQ X g h xBar δ) :
    ∃ s : ℤ, ∀ γ : ℝ, (s : ℝ) < γ →
      IsLocalMinOn (fun x ↦ penaltyObj f h xBar x γ) (ineqSet X g) xBar :=
  exists_int_isLocalMinOn_penaltyObj_of_isClosed_ineqSet (isClosed_ineqSet hX hg)
    hmin hδ hfLip hh hcq

/-- Core isolated-local-minimizer exact-penalty theorem assuming `IsClosed (ineqSet X g)`. -/
theorem exists_int_isIsolatedLocalMinOn_penaltyObj_of_isClosed_ineqSet {l m q : ℕ}
    {f : EuclideanSpace ℝ (Fin l) → ℝ} {X : Set (EuclideanSpace ℝ (Fin l))}
    {g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ} {h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin l)} (hG : IsClosed (ineqSet X g))
    (hiso : IsIsolatedLocalMinimizer f X g h xBar) {δ : ℝ} (hδ : 0 < δ) {L : NNReal}
    (hfLip : LipschitzOnWith L f (normBall xBar δ ∩ X))
    (hh : ∀ j : Fin q, HadamardDifferentiableOn (h j) X)
    (hcq : SatisfiesPenaltyCQ X g h xBar δ) :
    ∃ s : ℤ, ∀ γ : ℝ, (s : ℝ) < γ →
      ∃ A : ℝ, 0 < A ∧ ∃ η : ℝ, 0 < η ∧
        ∀ x ∈ ineqSet X g ∩ normBall xBar η,
          penaltyObj f h xBar xBar γ + A * ‖x - xBar‖ ≤ penaltyObj f h xBar x γ := by
  obtain ⟨hxBar, A, hA, δ₀, hδ₀, hiso_bound⟩ := hiso
  let fTil : EuclideanSpace ℝ (Fin l) → ℝ := fun x ↦ f x - A * ‖x - xBar‖
  have hfTil_min : IsLocalMinimizer fTil X g h xBar := by
    refine ⟨hxBar, ?_⟩
    rw [isLocalMinOn_iff_ball]
    refine ⟨δ₀, hδ₀, fun x hxS hxdist ↦ ?_⟩
    have hxB : x ∈ normBall xBar δ₀ :=
      mem_normBall_iff.mpr (le_of_lt (by simpa [dist_eq_norm] using hxdist))
    have hb := hiso_bound x ⟨hxS, hxB⟩
    simp only [fTil, sub_self, norm_zero, mul_zero, sub_zero]
    linarith
  let LA : NNReal := ⟨A, hA.le⟩
  have hnorm_lip : LipschitzOnWith LA (fun x ↦ A * ‖x - xBar‖) (normBall xBar δ ∩ X) := by
    intro x _ y _
    simp only [edist_dist, dist_eq_norm]
    have htri : |A * ‖x - xBar‖ - A * ‖y - xBar‖| ≤ A * ‖x - y‖ := by
      calc
        |A * ‖x - xBar‖ - A * ‖y - xBar‖| = A * |‖x - xBar‖ - ‖y - xBar‖| := by
          rw [← mul_sub, abs_mul, abs_of_pos hA]
        _ ≤ A * ‖(x - xBar) - (y - xBar)‖ :=
          mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) hA.le
        _ = A * ‖x - y‖ := by
          have hsub : (x - xBar) - (y - xBar) = x - y := by abel
          rw [hsub]
    have hLA : ENNReal.ofReal A = (LA : ENNReal) := ENNReal.ofReal_coe_nnreal (p := LA)
    calc
      ENNReal.ofReal |A * ‖x - xBar‖ - A * ‖y - xBar‖| ≤ ENNReal.ofReal (A * ‖x - y‖) :=
        ENNReal.ofReal_le_ofReal htri
      _ = (LA : ENNReal) * ENNReal.ofReal ‖x - y‖ := by
        rw [ENNReal.ofReal_mul hA.le, hLA]
  have hfTil_lip : LipschitzOnWith (L + LA) fTil (normBall xBar δ ∩ X) :=
    hfLip.sub hnorm_lip
  obtain ⟨s, hs⟩ :=
    exists_int_isLocalMinOn_penaltyObj_of_isClosed_ineqSet hG hfTil_min hδ hfTil_lip hh hcq
  refine ⟨s, fun γ hγ ↦ ?_⟩
  obtain ⟨η₀, hη₀, hmin_F⟩ := isLocalMinOn_iff_ball.mp (hs γ hγ)
  refine ⟨A, hA, η₀ / 2, half_pos hη₀, fun x ⟨hxG, hxB⟩ ↦ ?_⟩
  have hxdist : dist x xBar < η₀ := by
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (mem_normBall_iff.mp hxB) (half_lt_self hη₀)
  have hle := hmin_F x hxG hxdist
  simp only [penaltyObj_apply, fTil, sub_self, norm_zero, mul_zero, sub_zero] at hle ⊢
  linarith

/-- **Theorem 4.2** (`\label{th4.2}` of `arXiv:2602.17795`): Under the hypotheses of Theorem 2.1,
if $\bar x$ is an isolated local minimizer of `(P)`, then there exists an integer $s$ such that
$\bar x$ is an isolated local minimizer of $F(\cdot, \gamma)$ on $G$ for all $\gamma > s$. -/
theorem exists_int_isIsolatedLocalMinOn_penaltyObj {l m q : ℕ}
    {f : EuclideanSpace ℝ (Fin l) → ℝ} {X : Set (EuclideanSpace ℝ (Fin l))}
    {g : Fin m → EuclideanSpace ℝ (Fin l) → ℝ} {h : Fin q → EuclideanSpace ℝ (Fin l) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin l)} (hX : IsClosed X)
    (hiso : IsIsolatedLocalMinimizer f X g h xBar) {δ : ℝ} (hδ : 0 < δ) {L : NNReal}
    (hfLip : LipschitzOnWith L f (normBall xBar δ ∩ X))
    (hg : ∀ i : Fin m, LowerSemicontinuous (g i))
    (hh : ∀ j : Fin q, HadamardDifferentiableOn (h j) X)
    (hcq : SatisfiesPenaltyCQ X g h xBar δ) :
    ∃ s : ℤ, ∀ γ : ℝ, (s : ℝ) < γ →
      ∃ A : ℝ, 0 < A ∧ ∃ η : ℝ, 0 < η ∧
        ∀ x ∈ ineqSet X g ∩ normBall xBar η,
          penaltyObj f h xBar xBar γ + A * ‖x - xBar‖ ≤ penaltyObj f h xBar x γ :=
  exists_int_isIsolatedLocalMinOn_penaltyObj_of_isClosed_ineqSet (isClosed_ineqSet hX hg)
    hiso hδ hfLip hh hcq

end Papers.arxiv_2602_17795
