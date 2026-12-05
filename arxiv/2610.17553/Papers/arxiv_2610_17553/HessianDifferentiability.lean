module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Cai, César Herrera, "Efficient
   Shallow Ritz Method: 1D Semi-Linear Diffusion-Reaction and Allen-Cahn Equations",
   arXiv:2610.17553, https://arxiv.org/abs/2610.17553. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_17553.HessianFactorization

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Second-Order Differentiability and Hessian Continuity (Sections 3.1, 3.4)

Fréchet and coordinate partial derivatives of `gradC` and `gradB`, together with continuity of
the diagonal Hessian blocks `hessian11` and `hessian22` at an interior breakpoint configuration
`bStar`, derived directly from coefficient regularity (`a ∈ C¹([0, 1])`, `r₁, r₂, f ∈ C([0, 1])`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `hasFDerivAt_gradB_c` (`∂_c ∇_b F(c, b) = H_{21}(c, b)`).
* `hasDerivAt_gradB_coordB`, `hasFDerivAt_gradB_b` (`∂_b ∇_b F(c, b) = H_{22}(c, b)`).
* `hasDerivAt_gradC_coordB`, `hasFDerivAt_gradC_b` (`∂_b ∇_c F(c, b) = H_{12}(c, b)`).
* `hasFDerivAt_gradC`, `hasFDerivAt_gradB`, `continuousAt_hessian11`, `continuousAt_hessian22`:
  joint Fréchet differentiability of `(∇_c F, ∇_b F)` and continuity of `H_{11}, H_{22}` used
  in Theorems 3.1 and 3.2.

## Source correspondence

`main.tex` (Sections 3.1 and 3.4, lines 479–547, 824–888):
`\label{hessianc}`,
`\label{thmDR}`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators Matrix

namespace Papers.arxiv_2610_17553

local instance instIsFiniteMeasureIooUnitHdiff :
    IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  isFiniteMeasure_restrict.2 (by simp)
private abbrev μ₀ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

private lemma iInt_eq (g : ℝ → ℝ) : ∫ x in (0 : ℝ)..1, g x = ∫ x, g x ∂μ₀ := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

private lemma ii_Ioo {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Ioo (0 : ℝ) 1) volume) :
    IntervalIntegrable g volume 0 1 := by
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr ?_
  rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]; exact hg

private lemma memLp_top_congr {g h : ℝ → ℝ} (hg : MemLp g ⊤ μ₀) (hgh : ∀ x, g x = h x) :
    MemLp h ⊤ μ₀ := by rwa [show h = g from funext fun x ↦ (hgh x).symm]

private lemma memLp_top_mul {g h : ℝ → ℝ} (hg : MemLp g ⊤ μ₀) (hh : MemLp h ⊤ μ₀) :
    MemLp (fun x ↦ g x * h x) ⊤ μ₀ := by
  refine MemLp.of_bound (hg.aestronglyMeasurable.mul hh.aestronglyMeasurable)
    (‖hg.toLp g‖ * ‖hh.toLp h‖) ?_
  filter_upwards [hg.coeFn_toLp, hh.coeFn_toLp, Lp.ae_norm_le_norm_top (hg.toLp g),
    Lp.ae_norm_le_norm_top (hh.toLp h)] with x hgx hhx hg_le hh_le
  rw [hgx, Real.norm_eq_abs] at hg_le; rw [hhx, Real.norm_eq_abs] at hh_le
  rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul hg_le hh_le (abs_nonneg _) (norm_nonneg _)

private lemma memLp_top_pow {g : ℝ → ℝ} (hg : MemLp g ⊤ μ₀) :
    ∀ k : ℕ, MemLp (fun x ↦ g x ^ k) ⊤ μ₀
  | 0 => by simpa only [pow_zero] using memLp_const (1 : ℝ)
  | k + 1 => by simpa only [pow_succ'] using memLp_top_mul hg (memLp_top_pow hg k)

private lemma continuousOn_memLp_top {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    MemLp g ⊤ μ₀ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hg.norm
  exact MemLp.of_bound (hg.aestronglyMeasurable measurableSet_Icc |>.mono_measure
    (Measure.restrict_mono Set.Ioo_subset_Icc_self le_rfl)) C <|
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hx ↦ hC ⟨_, Set.Ioo_subset_Icc_self hx, rfl⟩

private lemma continuous_memLp_top {g : ℝ → ℝ} (hg : Continuous g) : MemLp g ⊤ μ₀ :=
  continuousOn_memLp_top hg.continuousOn

private lemma ii_val_mul {g h : ℝ → ℝ} (hg : MemLp g ⊤ μ₀) (hh : MemLp h ⊤ μ₀) :
    IntervalIntegrable (fun x ↦ g x * h x) volume 0 1 :=
  ii_Ioo ((memLp_top_mul hg hh).integrable le_top)

private lemma memLp_reluBasisFull {n : ℕ} (b : Fin n → ℝ) (i : Fin (n + 1)) :
    MemLp (reluBasisFull b i) ⊤ μ₀ := continuous_memLp_top (by
  rw [show reluBasisFull b i = fun x ↦ FreeKnotSpline.relu (x - mkKnotVec b i.castSucc) from
    funext (reluBasisFull_apply b i)]; fun_prop)

private lemma memLp_heavisideInt {n : ℕ} (b : Fin n → ℝ) (i : Fin n) :
    MemLp (heavisideInt b i) ⊤ μ₀ := by
  rw [show heavisideInt b i = heavisideFull b i.succ from
    funext (heavisideInt_eq_heavisideFull_succ b i)]; exact memLp_heavisideFull b i.succ

private lemma hasDerivAt_integral_left_of_continuousOn {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 1) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hcont : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    HasDerivAt (fun t ↦ ∫ x in t..1, g x) (-g t₀) t₀ := by
  have hcat : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ContinuousAt g x := fun x hx ↦
    (hcont x (Set.Ioo_subset_Icc_self hx)).continuousAt (Icc_mem_nhds hx.1 hx.2)
  have h1 := intervalIntegral.integral_hasDerivAt_right
    (hg.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ht₀.1.le ht₀.2.le)))
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hcat t₀ ht₀) (hcat t₀ ht₀)
  have hev : (fun t ↦ ∫ x in t..1, g x) =ᶠ[𝓝 t₀]
      fun t ↦ (∫ x in (0 : ℝ)..1, g x) - ∫ x in (0 : ℝ)..t, g x := by
    filter_upwards [Ioo_mem_nhds ht₀.1 ht₀.2] with t ht
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hg.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ht.1.le ht.2.le)))
      (hg.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le ht.1.le ht.2.le)))
    linarith
  exact ((h1.const_sub (∫ x in (0 : ℝ)..1, g x)).congr_of_eventuallyEq hev).congr_deriv (by ring)

private lemma hasDerivAt_integral_right_of_continuousOn {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 1) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hcont : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    HasDerivAt (fun t ↦ ∫ x in (0 : ℝ)..t, g x) (g t₀) t₀ :=
  have hcat : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ContinuousAt g x := fun x hx ↦
    (hcont x (Set.Ioo_subset_Icc_self hx)).continuousAt (Icc_mem_nhds hx.1 hx.2)
  intervalIntegral.integral_hasDerivAt_right
    (hg.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ht₀.1.le ht₀.2.le)))
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hcat t₀ ht₀) (hcat t₀ ht₀)

/-! ### 1. General Finite-Dimensional Jacobian Assembly from Coordinate Partials -/

private lemma coord_telescoping_bound {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (df : (Fin d → ℝ) → Fin d → ℝ) {v₀ v : Fin d → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hpart : ∀ (k : Fin d) (t : ℝ), t ∈ Set.uIcc (v₀ k) (v k) →
      HasDerivAt
        (fun s ↦ f (Function.update (fun r : Fin d ↦ if r.val < k.val then v r else v₀ r) k s))
        (df (Function.update (fun r : Fin d ↦ if r.val < k.val then v r else v₀ r) k t) k) t)
    (hosc : ∀ (k : Fin d) (t : ℝ), t ∈ Set.uIcc (v₀ k) (v k) →
      |df (Function.update (fun r : Fin d ↦ if r.val < k.val then v r else v₀ r) k t) k -
        df v₀ k| ≤ η) :
    |f v - f v₀ - ∑ k : Fin d, df v₀ k * (v k - v₀ k)| ≤ (d : ℝ) * η * ‖v - v₀‖ := by
  let step (r : ℕ) : Fin d → ℝ := fun k ↦ if k.val < r then v k else v₀ k
  have hstep_zero : step 0 = v₀ := by ext k; simp [step]
  have hstep_d : step d = v := by ext k; simp [step, k.isLt]
  have hstep_upd : ∀ k : Fin d,
      step (k.val + 1) = Function.update (step k.val) k (v k) := fun k ↦ by
    ext s; dsimp only [step]
    by_cases hsk : s = k
    · subst hsk; simp
    · rw [Function.update_of_ne hsk]
      have hne : s.val ≠ k.val := fun h ↦ hsk (Fin.ext h)
      have hiff : s.val < k.val + 1 ↔ s.val < k.val := by omega
      simp [hiff]
  have hstep_at : ∀ k : Fin d, step k.val k = v₀ k := fun k ↦ by simp [step]
  have hcoord : ∀ k : Fin d,
      |f (step (k.val + 1)) - f (step k.val) - df v₀ k * (v k - v₀ k)| ≤ η * ‖v - v₀‖ := fun k ↦ by
    let φ : ℝ → ℝ := fun s ↦ f (Function.update (step k.val) k s) - df v₀ k * s
    have hφ_deriv : ∀ t ∈ Set.uIcc (v₀ k) (v k),
        HasDerivWithinAt φ (df (Function.update (step k.val) k t) k - df v₀ k)
          (Set.uIcc (v₀ k) (v k)) t := fun t ht ↦ by
      have hd1 := hpart k t ht
      have hd2 : HasDerivAt (fun s : ℝ ↦ df v₀ k * s) (df v₀ k) t := by
        simpa using (hasDerivAt_id t).const_mul (df v₀ k)
      exact (hd1.sub hd2).hasDerivWithinAt
    have hφ_norm : ∀ t ∈ Set.uIcc (v₀ k) (v k),
        ‖df (Function.update (step k.val) k t) k - df v₀ k‖ ≤ η := fun t ht ↦ by
      rw [Real.norm_eq_abs]; exact hosc k t ht
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ_deriv hφ_norm
      (convex_uIcc _ _) right_mem_uIcc left_mem_uIcc
    have hφ_end : φ (v k) - φ (v₀ k) =
        f (step (k.val + 1)) - f (step k.val) - df v₀ k * (v k - v₀ k) := by
      have hupd0 : Function.update (step k.val) k (v₀ k) = step k.val := by
        rw [← hstep_at k, Function.update_eq_self]
      dsimp only [φ]; rw [hstep_upd k, hupd0]; ring
    rw [norm_sub_rev, hφ_end, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    refine hmvt.trans (mul_le_mul_of_nonneg_left ?_ hη)
    rw [abs_sub_comm, ← Real.norm_eq_abs]; exact norm_le_pi_norm (v - v₀) k
  have htele : f v - f v₀ - ∑ k : Fin d, df v₀ k * (v k - v₀ k) =
      ∑ k : Fin d, (f (step (k.val + 1)) - f (step k.val) - df v₀ k * (v k - v₀ k)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Fin.sum_univ_eq_sum_range (fun r ↦ f (step (r + 1))) d,
      Fin.sum_univ_eq_sum_range (fun r ↦ f (step r)) d,
      ← Finset.sum_sub_distrib, Finset.sum_range_sub (fun r ↦ f (step r)) d, hstep_d, hstep_zero]
  rw [htele]
  calc |∑ k : Fin d, (f (step (k.val + 1)) - f (step k.val) - df v₀ k * (v k - v₀ k))|
      ≤ ∑ k : Fin d, |f (step (k.val + 1)) - f (step k.val) - df v₀ k * (v k - v₀ k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin d, η * ‖v - v₀‖ := Finset.sum_le_sum fun k _ ↦ hcoord k
    _ = (d : ℝ) * η * ‖v - v₀‖ := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

private lemma step_ball_le {d : ℕ} (v₀ v : Fin d → ℝ) (k : Fin d) {t : ℝ}
    (ht : t ∈ Set.uIcc (v₀ k) (v k)) :
    ‖Function.update (fun r : Fin d ↦ if r.val < k.val then v r else v₀ r) k t - v₀‖ ≤
      ‖v - v₀‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro s; simp only [Pi.sub_apply]
  by_cases hsk : s = k
  · subst hsk; rw [Function.update_self, Real.norm_eq_abs]
    exact (Set.abs_sub_left_of_mem_uIcc ht).trans (by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (v - v₀) s)
  · rw [Function.update_of_ne hsk]
    split_ifs with hlt
    · simpa using norm_le_pi_norm (v - v₀) s
    · simp [norm_nonneg]

/-- Assemble a joint Fréchet derivative on `(Fin (n + 1) → ℝ) × (Fin n → ℝ)` from continuous
coordinate partial derivatives on an open neighborhood `U` of `bStar`. -/
theorem hasFDerivAt_of_coord_partials {n m : ℕ}
    (G : (Fin (n + 1) → ℝ) × (Fin n → ℝ) → (Fin m → ℝ))
    (Jc : (Fin (n + 1) → ℝ) × (Fin n → ℝ) → Matrix (Fin m) (Fin (n + 1)) ℝ)
    (Jb : (Fin (n + 1) → ℝ) × (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ)
    {U : Set (Fin n → ℝ)} (hU_open : IsOpen U)
    {cStar : Fin (n + 1) → ℝ} {bStar : Fin n → ℝ} (hbStar : bStar ∈ U)
    (hpartC : ∀ (c : Fin (n + 1) → ℝ) (b : Fin n → ℝ), b ∈ U →
      ∀ (i : Fin m) (k : Fin (n + 1)),
        HasDerivAt (fun t ↦ G (Function.update c k t, b) i) (Jc (c, b) i k) (c k))
    (hpartB : ∀ (c : Fin (n + 1) → ℝ) (b : Fin n → ℝ), b ∈ U →
      ∀ (i : Fin m) (j : Fin n),
        HasDerivAt (fun t ↦ G (c, Function.update b j t) i) (Jb (c, b) i j) (b j))
    (hcontJc : ContinuousAt Jc (cStar, bStar))
    (hcontJb : ContinuousAt Jb (cStar, bStar)) :
    HasFDerivAt G
      ((Matrix.toLin' (Jc (cStar, bStar))).comp (LinearMap.fst ℝ _ _) +
        (Matrix.toLin' (Jb (cStar, bStar))).comp (LinearMap.snd ℝ _ _)).toContinuousLinearMap
      (cStar, bStar) := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hballU⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds hbStar)
  let M : ℝ := 3 * (n + 1 : ℝ) + (n : ℝ)
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  let η : ℝ := ε / M
  have hη_pos : 0 < η := div_pos hε hM_pos
  have hJc_ev : ∀ᶠ θ in 𝓝 (cStar, bStar),
      ∀ (i : Fin m) (k : Fin (n + 1)), |Jc θ i k - Jc (cStar, bStar) i k| ≤ η := by
    refine Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun k ↦ ?_
    have hcoord : ContinuousAt (fun θ ↦ Jc θ i k) (cStar, bStar) :=
      (continuous_apply k).continuousAt.comp ((continuous_apply i).continuousAt.comp hcontJc)
    obtain ⟨δc, hδc, hballc⟩ := Metric.continuousAt_iff.mp hcoord η hη_pos
    exact Filter.Eventually.mono (Metric.ball_mem_nhds _ hδc) fun θ hθ ↦ by
      simpa [Real.dist_eq] using (hballc hθ).le
  have hJb_ev : ∀ᶠ θ in 𝓝 (cStar, bStar),
      ∀ (i : Fin m) (j : Fin n), |Jb θ i j - Jb (cStar, bStar) i j| ≤ η := by
    refine Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ ?_
    have hcoord : ContinuousAt (fun θ ↦ Jb θ i j) (cStar, bStar) :=
      (continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp hcontJb)
    obtain ⟨δb, hδb, hballb⟩ := Metric.continuousAt_iff.mp hcoord η hη_pos
    exact Filter.Eventually.mono (Metric.ball_mem_nhds _ hδb) fun θ hθ ↦ by
      simpa [Real.dist_eq] using (hballb hθ).le
  obtain ⟨δ₁, hδ₁, hballJ⟩ := Metric.mem_nhds_iff.mp (hJc_ev.and hJb_ev)
  filter_upwards [Metric.ball_mem_nhds (cStar, bStar) (lt_min hδ₀ hδ₁)] with θ hθ
  have hdist : ‖θ - (cStar, bStar)‖ < min δ₀ δ₁ := by simpa [dist_eq_norm] using hθ
  have hc_dist : ‖θ.1 - cStar‖ < min δ₀ δ₁ :=
    (le_max_left _ _).trans_lt (by simpa [Prod.norm_def] using hdist)
  have hb_dist : ‖θ.2 - bStar‖ < min δ₀ δ₁ :=
    (le_max_right _ _).trans_lt (by simpa [Prod.norm_def] using hdist)
  have hb'_U : θ.2 ∈ U := hballU (by
    rw [Metric.mem_ball, dist_eq_norm]; exact hb_dist.trans_le (min_le_left _ _))
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hε.le (norm_nonneg _))]
  intro i
  rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs]
  have hbdC := coord_telescoping_bound (fun c ↦ G (c, θ.2) i)
    (fun c k ↦ Jc (c, θ.2) i k) (v₀ := cStar) (v := θ.1) (mul_nonneg zero_le_two hη_pos.le)
    (fun k t _ ↦ by
      let y := Function.update (fun r : Fin (n + 1) ↦ if r.val < k.val then θ.1 r else cStar r) k t
      have hd1 := hpartC y θ.2 hb'_U i k
      have hy_upd : Function.update y k =
          Function.update (fun r : Fin (n + 1) ↦ if r.val < k.val then θ.1 r else cStar r) k := by
        ext s; dsimp only [y]; rw [Function.update_idem]
      have hyt : y k = t := by simp [y]
      rwa [hy_upd, hyt] at hd1)
    (fun k t ht ↦ by
      let y := Function.update (fun r : Fin (n + 1) ↦ if r.val < k.val then θ.1 r else cStar r) k t
      have h1 : |Jc (y, θ.2) i k - Jc (cStar, bStar) i k| ≤ η :=
        (hballJ (by
          rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm]
          exact max_lt
            ((step_ball_le cStar θ.1 k ht).trans_lt (hc_dist.trans_le (min_le_right _ _)))
            (hb_dist.trans_le (min_le_right _ _)))).1 i k
      have h2 : |Jc (cStar, θ.2) i k - Jc (cStar, bStar) i k| ≤ η :=
        (hballJ (by
          rw [Metric.mem_ball, Prod.dist_eq, dist_self, dist_eq_norm]
          exact max_lt hδ₁ (hb_dist.trans_le (min_le_right _ _)))).1 i k
      dsimp only [y] at h1
      linarith [abs_sub_le
        (Jc (Function.update (fun r : Fin (n + 1) ↦ if r.val < k.val then θ.1 r else cStar r) k t,
          θ.2) i k)
        (Jc (cStar, bStar) i k) (Jc (cStar, θ.2) i k),
        abs_sub_comm (Jc (cStar, bStar) i k) (Jc (cStar, θ.2) i k)])
  have hbdB := coord_telescoping_bound (fun b ↦ G (cStar, b) i)
    (fun b j ↦ Jb (cStar, b) i j) (v₀ := bStar) (v := θ.2) hη_pos.le
    (fun j t ht ↦ by
      let y := Function.update (fun r : Fin n ↦ if r.val < j.val then θ.2 r else bStar r) j t
      have hy_U : y ∈ U := hballU (by
        rw [Metric.mem_ball, dist_eq_norm]
        exact (step_ball_le bStar θ.2 j ht).trans_lt (hb_dist.trans_le (min_le_left _ _)))
      have hd1 := hpartB cStar y hy_U i j
      have hy_upd : Function.update y j =
          Function.update (fun r : Fin n ↦ if r.val < j.val then θ.2 r else bStar r) j := by
        ext s; dsimp only [y]; rw [Function.update_idem]
      have hyt : y j = t := by simp [y]
      rwa [hy_upd, hyt] at hd1)
    (fun j t ht ↦ by
      let y := Function.update (fun r : Fin n ↦ if r.val < j.val then θ.2 r else bStar r) j t
      have h1 : |Jb (cStar, y) i j - Jb (cStar, bStar) i j| ≤ η :=
        (hballJ (by
          rw [Metric.mem_ball, Prod.dist_eq, dist_self, dist_eq_norm]
          exact max_lt hδ₁
            ((step_ball_le bStar θ.2 j ht).trans_lt (hb_dist.trans_le (min_le_right _ _))))).2 i j
      have h2 : |Jb (cStar, bStar) i j - Jb (cStar, bStar) i j| ≤ η := by simp [hη_pos.le]
      dsimp only [y] at h1
      linarith [abs_sub_le
        (Jb (cStar, Function.update (fun r : Fin n ↦ if r.val < j.val then θ.2 r else bStar r) j t)
          i j)
        (Jb (cStar, bStar) i j) (Jb (cStar, bStar) i j)])
  let errC := G (θ.1, θ.2) i - G (cStar, θ.2) i -
    ∑ k : Fin (n + 1), Jc (cStar, θ.2) i k * (θ.1 k - cStar k)
  let errB := G (cStar, θ.2) i - G (cStar, bStar) i -
    ∑ j : Fin n, Jb (cStar, bStar) i j * (θ.2 j - bStar j)
  let errX := ∑ k : Fin (n + 1), (Jc (cStar, θ.2) i k - Jc (cStar, bStar) i k) * (θ.1 k - cStar k)
  have hlin : (((Matrix.toLin' (Jc (cStar, bStar))).comp (LinearMap.fst ℝ _ _) +
        (Matrix.toLin' (Jb (cStar, bStar))).comp (LinearMap.snd ℝ _ _)).toContinuousLinearMap
        (θ - (cStar, bStar))) i =
      (∑ k : Fin (n + 1), Jc (cStar, bStar) i k * (θ.1 k - cStar k)) +
        ∑ j : Fin n, Jb (cStar, bStar) i j * (θ.2 j - bStar j) := by
    simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.add_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, Matrix.toLin'_apply,
      Pi.add_apply, Matrix.mulVec, dotProduct, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
  have hsumC : ∑ k : Fin (n + 1), Jc (cStar, bStar) i k * (θ.1 k - cStar k) =
      (∑ k : Fin (n + 1), Jc (cStar, θ.2) i k * (θ.1 k - cStar k)) - errX := by
    dsimp only [errX]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
  have hsplit : G θ i - G (cStar, bStar) i -
      (((Matrix.toLin' (Jc (cStar, bStar))).comp (LinearMap.fst ℝ _ _) +
        (Matrix.toLin' (Jb (cStar, bStar))).comp (LinearMap.snd ℝ _ _)).toContinuousLinearMap
        (θ - (cStar, bStar))) i = errC + errB + errX := by
    rw [hlin, hsumC]; dsimp only [errC, errB]; ring
  have hcross_sum : |errX| ≤ ((n + 1 : ℕ) : ℝ) * η * ‖θ.1 - cStar‖ := by
    dsimp only [errX]
    calc |∑ k : Fin (n + 1), (Jc (cStar, θ.2) i k - Jc (cStar, bStar) i k) * (θ.1 k - cStar k)|
        ≤ ∑ k : Fin (n + 1), |(Jc (cStar, θ.2) i k - Jc (cStar, bStar) i k) * (θ.1 k - cStar k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin (n + 1), η * ‖θ.1 - cStar‖ := Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul]
          refine mul_le_mul ((hballJ (by
            rw [Metric.mem_ball, Prod.dist_eq, dist_self, dist_eq_norm]
            exact max_lt hδ₁ (hb_dist.trans_le (min_le_right _ _)))).1 i k) ?_
            (abs_nonneg _) hη_pos.le
          rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (θ.1 - cStar) k
      _ = ((n + 1 : ℕ) : ℝ) * η * ‖θ.1 - cStar‖ := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  rw [hsplit]
  have h1_le : ((n + 1 : ℕ) : ℝ) * η * ‖θ.1 - cStar‖ ≤
      ((n + 1 : ℕ) : ℝ) * η * ‖θ - (cStar, bStar)‖ :=
    mul_le_mul_of_nonneg_left (by simp [Prod.norm_def]) (by positivity)
  have h2_le : (n : ℝ) * η * ‖θ.2 - bStar‖ ≤ (n : ℝ) * η * ‖θ - (cStar, bStar)‖ :=
    mul_le_mul_of_nonneg_left (by simp [Prod.norm_def]) (by positivity)
  calc |errC + errB + errX|
      ≤ |errC| + |errB| + |errX| := by
        linarith [abs_add_le (errC + errB) errX, abs_add_le errC errB]
    _ ≤ ((n + 1 : ℕ) : ℝ) * (2 * η) * ‖θ.1 - cStar‖ + (n : ℝ) * η * ‖θ.2 - bStar‖ +
          ((n + 1 : ℕ) : ℝ) * η * ‖θ.1 - cStar‖ := add_le_add (add_le_add hbdC hbdB) hcross_sum
    _ ≤ ((n + 1 : ℕ) : ℝ) * (2 * η) * ‖θ - (cStar, bStar)‖ + (n : ℝ) * η * ‖θ - (cStar, bStar)‖ +
          ((n + 1 : ℕ) : ℝ) * η * ‖θ - (cStar, bStar)‖ := by linarith
    _ = M * η * ‖θ - (cStar, bStar)‖ := by dsimp only [M]; push_cast; ring
    _ = ε * ‖θ - (cStar, bStar)‖ := by
          dsimp only [η]; have hne : M ≠ 0 := ne_of_gt hM_pos; field_simp [hne]

/-! ### 2. Partial and Fréchet Derivatives `∂_c ∇_b F = H_{21}` -/

private lemma abs_reluBasisFull_le_of_mem_Ioo {n : ℕ} (b : Fin n → ℝ) (k : Fin (n + 1))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    |reluBasisFull b k x| ≤ 1 + ‖mkKnotVec b‖ := by
  have h0 : 0 ≤ reluBasisFull b k x := by
    rw [reluBasisFull_apply, FreeKnotSpline.relu_def]; exact le_max_left (0 : ℝ) _
  rw [abs_of_nonneg h0, reluBasisFull_apply, FreeKnotSpline.relu_def]
  refine max_le (add_nonneg zero_le_one (norm_nonneg _)) ?_
  have hk_le : |mkKnotVec b k.castSucc| ≤ ‖mkKnotVec b‖ := by
    simpa using norm_le_pi_norm (mkKnotVec b) k.castSucc
  linarith [hx.2, (abs_le.mp hk_le).1]

private lemma memLp_hessianWeight_loc {n : ℕ} {r₁ r₂ : ℝ → ℝ}
    (hr₁ : MemLp r₁ ⊤ μ₀) (hr₂ : MemLp r₂ ⊤ μ₀) (α : ℝ) (c : Fin (n + 1) → ℝ) (b : Fin n → ℝ) :
    MemLp (hessianWeight r₁ r₂ α c b) ⊤ μ₀ := by
  have hu_mem : MemLp (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c)) ⊤ μ₀ :=
    continuous_memLp_top (FreeKnotSpline.continuous_reluExpansion _ _)
  have h1 : MemLp
      (fun x ↦ 3 * (r₁ x * (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c) x) ^ 2) +
        r₂ x) ⊤ μ₀ :=
    (memLp_top_mul (memLp_const (3 : ℝ)) (memLp_top_mul hr₁ (memLp_top_pow hu_mem 2))).add hr₂
  convert h1 using 1
  ext x; rw [hessianWeight_apply]; ring

/-- Fréchet derivative of `c ↦ gradB a r₁ r₂ f α β c b` with respect to the linear weights `c`,
yielding `hessian21`. -/
theorem hasFDerivAt_gradB_c {n : ℕ} {r₁ r₂ : ℝ → ℝ} (a f : ℝ → ℝ)
    (hr₁ : MemLp r₁ ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hr₂ : MemLp r₂ ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hf : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume)
    (α β : ℝ) (c : Fin (n + 1) → ℝ) {b : Fin n → ℝ}
    (hb : Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1) :
    HasFDerivAt (fun c' ↦ gradB a r₁ r₂ f α β c' b)
      (Matrix.toLin' (hessian21 a r₁ r₂ f α β c b)).toContinuousLinearMap c := by
  let uExp := FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c)
  have hu_mem : MemLp uExp ⊤ μ₀ :=
    continuous_memLp_top (FreeKnotSpline.continuous_reluExpansion _ _)
  let M : ℝ := 1 + ‖mkKnotVec b‖
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  let K : ℝ :=
    (∑ j : Fin n, |c j.succ| + 1) * (n + 1 : ℝ) ^ 2 * M ^ 2 * ‖hr₁.toLp r₁‖ *
      (3 * ‖hu_mem.toLp uExp‖ + (n + 1 : ℝ) * M) +
    (n + 1 : ℝ) * M * ‖hr₁.toLp r₁‖ *
      (3 * ‖hu_mem.toLp uExp‖ ^ 2 + 3 * ‖hu_mem.toLp uExp‖ * ((n + 1 : ℝ) * M) +
        ((n + 1 : ℝ) * M) ^ 2) +
    ‖hr₂.toLp r₂‖ * ((n + 1 : ℝ) * M) +
    (∑ j : Fin n, |a (b j)| + 1) * (n + 2 : ℝ)
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  have hK1_pos : 0 < K + 1 := add_pos_of_nonneg_of_pos hK_nn zero_lt_one
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds c (lt_min zero_lt_one (div_pos hε hK1_pos))] with c' hc'
  have hdist : ‖c' - c‖ < min 1 (ε / (K + 1)) := by simpa [dist_eq_norm] using hc'
  let h : Fin (n + 1) → ℝ := c' - c
  have hh1 : ‖h‖ ≤ 1 := (le_of_lt hdist).trans (min_le_left _ _)
  let wExp := FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec 0 h)
  have hw_eq : ∀ x, wExp x = ∑ k : Fin (n + 1), h k * reluBasisFull b k x := fun x ↦ by
    dsimp only [wExp]; rw [FreeKnotSpline.reluExpansion_eq_add_sum, mkCoeffVec_zero, zero_add]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [mkCoeffVec_succ, reluBasisFull_apply]
  have hc'_eq : c' = c + h := (add_sub_cancel c c').symm
  have hsum_exp : ∀ x, FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c') x =
      uExp x + wExp x := fun x ↦ by
    have hcoeff : mkCoeffVec α c' = mkCoeffVec α c + mkCoeffVec 0 h := by
      ext k; obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ k
      · simp [mkCoeffVec_zero]
      · simp [mkCoeffVec_succ, hc'_eq]
    rw [hcoeff, FreeKnotSpline.reluExpansion_add]
  have hr_top : MemLp (hessianWeight r₁ r₂ α c b) ⊤ μ₀ :=
    memLp_hessianWeight_loc hr₁ hr₂ α c b
  have hbj_Icc : ∀ j : Fin n, b j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
    have h0 := mkKnotVec_mem_Icc hb j.castSucc.succ
    rwa [mkKnotVec_interior] at h0
  have hw_bd : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |wExp x| ≤ (n + 1 : ℝ) * M * ‖h‖ := fun x hx ↦ by
    rw [hw_eq x]
    calc |∑ k : Fin (n + 1), h k * reluBasisFull b k x|
        ≤ ∑ k : Fin (n + 1), |h k * reluBasisFull b k x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin (n + 1), ‖h‖ * M := Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm h k)
            (abs_reluBasisFull_le_of_mem_Ioo b k hx) (abs_nonneg _) (norm_nonneg _)
      _ = (n + 1 : ℝ) * M * ‖h‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_add,
            Nat.cast_one, nsmul_eq_mul]; ring
  have hcoord : ∀ j : Fin n,
      |gradB a r₁ r₂ f α β c' b j - gradB a r₁ r₂ f α β c b j -
        (Matrix.toLin' (hessian21 a r₁ r₂ f α β c b) h) j| ≤ K * ‖h‖ ^ 2 := fun j ↦ by
    have hbj := hbj_Icc j
    have hcross_w : ((crossMassInt (hessianWeight r₁ r₂ α c b) b)ᵀ *ᵥ h) j =
        ∫ x in (b j)..1, hessianWeight r₁ r₂ α c b x * wExp x := by
      rw [Matrix.mulVec, dotProduct]
      have h_int : ∀ k : Fin (n + 1), Integrable
          (fun x ↦ (hessianWeight r₁ r₂ α c b x * reluBasisFull b k x * heavisideInt b j x) * h k)
          μ₀ := fun k ↦
        ((memLp_top_mul (memLp_top_mul hr_top (memLp_reluBasisFull b k))
          (memLp_heavisideInt b j)).mul_const (h k)).integrable le_top
      simp_rw [Matrix.transpose_apply, crossMassInt_apply, iInt_eq, ← integral_mul_const]
      rw [← integral_finsetSum _ fun k _ ↦ h_int k]
      have hint_eq : ∫ x, (∑ k : Fin (n + 1),
          (hessianWeight r₁ r₂ α c b x * reluBasisFull b k x * heavisideInt b j x) * h k) ∂μ₀ =
          ∫ x, hessianWeight r₁ r₂ α c b x * wExp x * heavisideInt b j x ∂μ₀ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [hw_eq x, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hint_eq, intervalIntegral.integral_of_le hbj.2]
      have hinter_ioc : Set.Ioc (b j) 1 ∩ Set.Ioo (0 : ℝ) 1 = Set.Ioo (b j) 1 := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo]; constructor
        · rintro ⟨⟨h1, _⟩, ⟨_, h2⟩⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.le⟩, ⟨hbj.1.trans_lt h1, h2⟩⟩
      have hae_pt : ∀ᵐ x ∂volume, x ≠ b j := by rw [ae_iff]; simp
      have hae_all : Set.indicator (Set.Ioc (b j) 1)
          (fun x ↦ hessianWeight r₁ r₂ α c b x * wExp x) =ᵐ[μ₀]
          fun x ↦ hessianWeight r₁ r₂ α c b x * wExp x * heavisideInt b j x := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo,
          ae_restrict_of_ae hae_pt] with x hx hne
        rw [Set.indicator_apply, heavisideInt_apply]
        rcases lt_trichotomy (b j) x with hlt | heq | hgt
        · have hmem : x ∈ Set.Ioc (b j) 1 := ⟨hlt, hx.2.le⟩
          simp only [hmem, ↓reduceIte, heaviside_of_pos (sub_pos.mpr hlt), mul_one]
        · exact absurd heq.symm hne
        · have hmem : x ∉ Set.Ioc (b j) 1 := fun hmem ↦ not_lt.mpr hgt.le hmem.1
          simp only [hmem, ↓reduceIte, heaviside_of_neg (sub_neg.mpr hgt), mul_zero]
      rw [integral_Ioc_eq_integral_Ioo]
      have h1 : ∫ x in Set.Ioo (b j) 1, hessianWeight r₁ r₂ α c b x * wExp x =
          ∫ x, Set.indicator (Set.Ioc (b j) 1)
            (fun y ↦ hessianWeight r₁ r₂ α c b y * wExp y) x ∂μ₀ := by
        dsimp only [μ₀]
        rw [integral_indicator measurableSet_Ioc,
          Measure.restrict_restrict measurableSet_Ioc, hinter_ioc]
      exact (integral_congr_ae hae_all).symm.trans h1.symm
    have hjump_w : ((crossJumpMat a b)ᵀ *ᵥ h) j = a (b j) * interiorLeftRightSlope h j := by
      rw [Matrix.mulVec, dotProduct, interiorLeftRightSlope_def]
      simp_rw [Matrix.transpose_apply, crossJumpMat_apply]
      have hpull : ∑ i : Fin (n + 1), a (b j) * heavisideFull b i (b j) * h i =
          a (b j) * ∑ i : Fin (n + 1), heavisideFull b i (b j) * h i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hpull]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin (n + 1) ↦ i.val ≤ j.val)]
      have hle_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i.val ≤ j.val),
          heavisideFull b i (b j) * h i =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i.val ≤ j.val), h i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hle : i.val ≤ j.val := (Finset.mem_filter.mp hi).2
        by_cases heq : i.val = j.val
        · have hi_eq : i = j.castSucc := Fin.ext heq
          subst hi_eq
          have hlt : mkKnotVec b j.castSucc.castSucc < b j := by
            simpa [mkKnotVec_interior] using hb.strictMono (Fin.castSucc_lt_succ (i := j.castSucc))
          rw [heavisideFull_apply, heaviside_of_pos (sub_pos.mpr hlt), one_mul]
        · have hlt : i.castSucc < j.castSucc.succ := by
            rw [Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_castSucc]; omega
          have hbi : mkKnotVec b i.castSucc < b j := by
            simpa [mkKnotVec_interior] using hb.strictMono hlt
          rw [heavisideFull_apply, heaviside_of_pos (sub_pos.mpr hbi), one_mul]
      have hgt_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ ¬ i.val ≤ j.val),
          heavisideFull b i (b j) * h i = h j.succ / 2 := by
        have hfilt : Finset.univ.filter (fun i : Fin (n + 1) ↦ ¬ i.val ≤ j.val) =
            insert j.succ (Finset.univ.filter
              (fun i : Fin (n + 1) ↦ ¬ i.val ≤ j.val ∧ i ≠ j.succ)) := by
          ext i; have hj_succ : j.succ.val = j.val + 1 := Fin.val_succ j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, hj_succ]; omega
        rw [hfilt, Finset.sum_insert (by simp)]
        have h_at : heavisideFull b j.succ (b j) * h j.succ = h j.succ / 2 := by
          rw [heavisideFull_apply, ← Fin.succ_castSucc, mkKnotVec_interior, sub_self,
            heaviside_zero]; ring
        have h_rest : ∑ i ∈ Finset.univ.filter
            (fun i : Fin (n + 1) ↦ ¬ i.val ≤ j.val ∧ i ≠ j.succ),
            heavisideFull b i (b j) * h i = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
            have hne : i.val ≠ j.val + 1 := fun h ↦ h2 (Fin.ext h)
            have hlt : j.castSucc.succ < i.castSucc := by
              rw [Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_castSucc]; omega
            have hbi : b j < mkKnotVec b i.castSucc := by
              simpa [mkKnotVec_interior] using hb.strictMono hlt
            rw [heavisideFull_apply, heaviside_of_neg (sub_neg.mpr hbi), zero_mul]
        rw [h_at, h_rest, add_zero]
      rw [hle_sum, hgt_sum]
    have hw_mem : MemLp wExp ⊤ μ₀ :=
      continuous_memLp_top (FreeKnotSpline.continuous_reluExpansion _ _)
    have hf_ii : IntervalIntegrable f volume (b j) 1 :=
      (ii_Ioo hf).mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hbj.1 hbj.2))
    have hi1 : IntervalIntegrable
        (fun x ↦ reactionHat r₁ r₂
          (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c')) x) volume (b j) 1 := by
      have hu'_mem : MemLp (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c')) ⊤ μ₀ :=
        continuous_memLp_top (FreeKnotSpline.continuous_reluExpansion _ _)
      exact ((ii_val_mul hr₁ (memLp_top_pow hu'_mem 3)).add
        (ii_val_mul hr₂ hu'_mem)).mono_set
        (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hbj.1 hbj.2))
    have hi2 : IntervalIntegrable (fun x ↦ reactionHat r₁ r₂ uExp x) volume (b j) 1 :=
      ((ii_val_mul hr₁ (memLp_top_pow hu_mem 3)).add
        (ii_val_mul hr₂ hu_mem)).mono_set
        (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hbj.1 hbj.2))
    have hi3 : IntervalIntegrable (fun x ↦ hessianWeight r₁ r₂ α c b x * wExp x)
        volume (b j) 1 :=
      (ii_val_mul hr_top hw_mem).mono_set
        (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hbj.1 hbj.2))
    let rem1 (x : ℝ) : ℝ := r₁ x * (3 * uExp x * (wExp x) ^ 2 + (wExp x) ^ 3)
    have hslope_diff : interiorLeftRightSlope c' j - interiorLeftRightSlope c j =
        interiorLeftRightSlope h j := by
      simp only [interiorLeftRightSlope_def, hc'_eq, Pi.add_apply, Finset.sum_add_distrib]; ring
    have ha_slope : a (b j) * interiorLeftRightSlope c' j - a (b j) * interiorLeftRightSlope c j =
        a (b j) * interiorLeftRightSlope h j := by
      linear_combination a (b j) * hslope_diff
    have hres_diff1 :
        breakpointResidual a r₁ r₂ f α c' b j - breakpointResidual a r₁ r₂ f α c b j +
          ((∫ x in (b j)..1, hessianWeight r₁ r₂ α c b x * wExp x) +
            a (b j) * interiorLeftRightSlope h j) =
        -(∫ x in (b j)..1, rem1 x) := by
      rw [breakpointResidual_apply, breakpointResidual_apply,
        intervalIntegral.integral_sub hf_ii hi1, intervalIntegral.integral_sub hf_ii hi2,
        ← ha_slope]
      have hint_comb :
          (∫ x in (b j)..1, reactionHat r₁ r₂ uExp x) -
            (∫ x in (b j)..1, reactionHat r₁ r₂
              (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c')) x) +
            (∫ x in (b j)..1, hessianWeight r₁ r₂ α c b x * wExp x) =
          -(∫ x in (b j)..1, rem1 x) := by
        rw [← intervalIntegral.integral_sub hi2 hi1,
          ← intervalIntegral.integral_add (hi2.sub hi1) hi3, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [reactionHat_def, reactionHat_def, hessianWeight_apply]; dsimp only [rem1]
        rw [hsum_exp x]; ring
      linarith
    have hlin_vec : (Matrix.toLin' (hessian21 a r₁ r₂ f α β c b) h) j =
        h j.succ * (breakpointResidual a r₁ r₂ f α c b j + β) -
          c j.succ * ((∫ x in (b j)..1, hessianWeight r₁ r₂ α c b x * wExp x) +
            a (b j) * interiorLeftRightSlope h j) := by
      rw [Matrix.toLin'_apply, hessian21_def, hessian12_def, Matrix.transpose_sub,
        Matrix.transpose_mul, Matrix.transpose_add, Matrix.diagonal_transpose, Matrix.sub_mulVec,
        Pi.sub_apply, ← Matrix.mulVec_mulVec, Matrix.add_mulVec]
      simp only [Matrix.mulVec_diagonal, Pi.add_apply]
      rw [hcross_w, hjump_w]
      have hres_term : ((residualOffDiag a r₁ r₂ f α β c b)ᵀ *ᵥ h) j =
          h j.succ * (breakpointResidual a r₁ r₂ f α c b j + β) := by
        rw [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single j.succ
          (fun i _ hi ↦ by simp [residualOffDiag_apply, hi])
          (fun hmem ↦ absurd (Finset.mem_univ _) hmem)]
        simp [residualOffDiag_apply]; ring
      rw [hres_term]; ring
    have htot_eq : gradB a r₁ r₂ f α β c' b j - gradB a r₁ r₂ f α β c b j -
        (Matrix.toLin' (hessian21 a r₁ r₂ f α β c b) h) j =
        -(c j.succ * ∫ x in (b j)..1, rem1 x) +
          h j.succ * (breakpointResidual a r₁ r₂ f α c' b j -
            breakpointResidual a r₁ r₂ f α c b j) := by
      rw [gradB_apply, gradB_apply, hlin_vec, hc'_eq, Pi.add_apply, ← hc'_eq]
      linear_combination (c j.succ) * hres_diff1
    have hsub_Ioo : Set.Ioo (b j) 1 ⊆ Set.Ioo 0 1 := Set.Ioo_subset_Ioo_left hbj.1
    have hmeas : volume.real (Set.Ioo (b j) 1) ≤ 1 := by
      rw [Real.volume_real_Ioo_of_le hbj.2]; linarith [hbj.1]
    have hbound_Ioo : ∀ {g : ℝ → ℝ} {C : ℝ}, MemLp g ⊤ μ₀ → 0 ≤ C →
        (∀ᵐ x ∂(volume.restrict (Set.Ioo (b j) 1)), |g x| ≤ C) →
        |∫ x in (b j)..1, g x| ≤ C := fun {g C} hg_mem hC hpt ↦ by
      rw [intervalIntegral.integral_of_le hbj.2, integral_Ioc_eq_integral_Ioo]
      refine (abs_integral_le_integral_abs).trans ?_
      have hconst : ∫ _x in Set.Ioo (b j) 1, C = C * volume.real (Set.Ioo (b j) 1) := by
        simp [integral_const, smul_eq_mul, mul_comm]
      calc ∫ x in Set.Ioo (b j) 1, |g x|
          ≤ C * volume.real (Set.Ioo (b j) 1) := by
              rw [← hconst]
              exact integral_mono_ae
                (IntegrableOn.mono_set (hg_mem.integrable le_top).norm hsub_Ioo)
                (integrableOn_const (hs := measure_Ioo_lt_top.ne)) hpt
        _ ≤ C * 1 := by gcongr
        _ = C := mul_one C
    have hrem1_bd : |∫ x in (b j)..1, rem1 x| ≤
        (n + 1 : ℝ) ^ 2 * M ^ 2 * ‖hr₁.toLp r₁‖ *
          (3 * ‖hu_mem.toLp uExp‖ + (n + 1 : ℝ) * M) * ‖h‖ ^ 2 := by
      refine hbound_Ioo (memLp_top_mul hr₁
        (memLp_top_congr (((memLp_top_mul hu_mem (memLp_top_pow hw_mem 2)).const_mul 3).add
          (memLp_top_pow hw_mem 3))
          (fun x ↦ by dsimp only [Pi.add_apply]; ring))) (by positivity) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_Ioo hr₁.coeFn_toLp,
        ae_restrict_of_ae_restrict_of_subset hsub_Ioo (Lp.ae_norm_le_norm_top (hr₁.toLp r₁)),
        ae_restrict_of_ae_restrict_of_subset hsub_Ioo hu_mem.coeFn_toLp,
        ae_restrict_of_ae_restrict_of_subset hsub_Ioo
          (Lp.ae_norm_le_norm_top (hu_mem.toLp uExp)),
        ae_restrict_mem measurableSet_Ioo] with x hrx hr_le hux hu_le hxIoo
      rw [hrx, Real.norm_eq_abs] at hr_le
      rw [hux, Real.norm_eq_abs] at hu_le
      have hwx := hw_bd x (hsub_Ioo hxIoo)
      have hwx2 : |wExp x| ^ 2 ≤ ((n + 1 : ℝ) * M) ^ 2 * ‖h‖ ^ 2 := by
        calc |wExp x| ^ 2 ≤ ((n + 1 : ℝ) * M * ‖h‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hwx 2
          _ = ((n + 1 : ℝ) * M) ^ 2 * ‖h‖ ^ 2 := by ring
      have hwx3 : |wExp x| ^ 3 ≤ ((n + 1 : ℝ) * M) ^ 3 * ‖h‖ ^ 2 := by
        calc |wExp x| ^ 3 = |wExp x| ^ 2 * |wExp x| := by ring
          _ ≤ (((n + 1 : ℝ) * M) ^ 2 * ‖h‖ ^ 2) * ((n + 1 : ℝ) * M * ‖h‖) :=
              mul_le_mul hwx2 hwx (abs_nonneg _) (by positivity)
          _ ≤ (((n + 1 : ℝ) * M) ^ 2 * ‖h‖ ^ 2) * ((n + 1 : ℝ) * M * 1) := by gcongr
          _ = ((n + 1 : ℝ) * M) ^ 3 * ‖h‖ ^ 2 := by ring
      dsimp only [rem1]; rw [abs_mul]
      have habs_in : |3 * uExp x * wExp x ^ 2 + wExp x ^ 3| ≤
          (n + 1 : ℝ) ^ 2 * M ^ 2 * (3 * ‖hu_mem.toLp uExp‖ + (n + 1 : ℝ) * M) * ‖h‖ ^ 2 := by
        have h1 := abs_add_le (3 * uExp x * wExp x ^ 2) (wExp x ^ 3)
        simp only [abs_mul, abs_pow, Nat.abs_ofNat] at h1
        calc |3 * uExp x * wExp x ^ 2 + wExp x ^ 3|
            ≤ 3 * |uExp x| * |wExp x| ^ 2 + |wExp x| ^ 3 := h1
          _ ≤ 3 * ‖hu_mem.toLp uExp‖ * (((n + 1 : ℝ) * M) ^ 2 * ‖h‖ ^ 2) +
              ((n + 1 : ℝ) * M) ^ 3 * ‖h‖ ^ 2 := by gcongr
          _ = (n + 1 : ℝ) ^ 2 * M ^ 2 *
              (3 * ‖hu_mem.toLp uExp‖ + (n + 1 : ℝ) * M) * ‖h‖ ^ 2 := by ring
      calc |r₁ x| * |3 * uExp x * wExp x ^ 2 + wExp x ^ 3|
          ≤ ‖hr₁.toLp r₁‖ * ((n + 1 : ℝ) ^ 2 * M ^ 2 *
              (3 * ‖hu_mem.toLp uExp‖ + (n + 1 : ℝ) * M) * ‖h‖ ^ 2) :=
            mul_le_mul hr_le habs_in (abs_nonneg _) (norm_nonneg _)
        _ = (n + 1 : ℝ) ^ 2 * M ^ 2 * ‖hr₁.toLp r₁‖ *
              (3 * ‖hu_mem.toLp uExp‖ + (n + 1 : ℝ) * M) * ‖h‖ ^ 2 := by ring
    have hres_bd : |breakpointResidual a r₁ r₂ f α c' b j -
        breakpointResidual a r₁ r₂ f α c b j| ≤
        ((n + 1 : ℝ) * M * ‖hr₁.toLp r₁‖ *
          (3 * ‖hu_mem.toLp uExp‖ ^ 2 + 3 * ‖hu_mem.toLp uExp‖ * ((n + 1 : ℝ) * M) +
            ((n + 1 : ℝ) * M) ^ 2) +
          ‖hr₂.toLp r₂‖ * ((n + 1 : ℝ) * M) +
          (∑ i : Fin n, |a (b i)| + 1) * (n + 2 : ℝ)) * ‖h‖ := by
      rw [breakpointResidual_apply, breakpointResidual_apply,
        intervalIntegral.integral_sub hf_ii hi1, intervalIntegral.integral_sub hf_ii hi2]
      have hint_diff : (∫ x in (b j)..1, reactionHat r₁ r₂
            (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c')) x) -
          (∫ x in (b j)..1, reactionHat r₁ r₂ uExp x) =
          ∫ x in (b j)..1,
            (r₁ x * (3 * uExp x ^ 2 + 3 * uExp x * wExp x + wExp x ^ 2) * wExp x +
              r₂ x * wExp x) := by
        rw [← intervalIntegral.integral_sub hi1 hi2]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [reactionHat_def, reactionHat_def, hsum_exp x]; ring
      have hslope_le : |interiorLeftRightSlope h j| ≤ (n + 2 : ℝ) * ‖h‖ := by
        rw [interiorLeftRightSlope_def]
        have hs1 : |∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i.val ≤ j.val), h i| ≤
            ∑ _ ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i.val ≤ j.val), ‖h‖ :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm h i)
        have hs2 : (Finset.univ.filter (fun i : Fin (n + 1) ↦ i.val ≤ j.val)).card ≤ n + 1 :=
          (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin (n + 1))
        have hs3 : |h j.succ / 2| ≤ ‖h‖ := by
          rw [abs_div, abs_two]
          linarith [show |h j.succ| ≤ ‖h‖ by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm h j.succ, norm_nonneg h]
        calc |(∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i.val ≤ j.val), h i) +
              h j.succ / 2|
            ≤ |∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i.val ≤ j.val), h i| +
              |h j.succ / 2| := abs_add_le _ _
          _ ≤ (Finset.univ.filter (fun i : Fin (n + 1) ↦ i.val ≤ j.val)).card * ‖h‖ + ‖h‖ := by
              simpa only [Finset.sum_const, nsmul_eq_mul] using add_le_add hs1 hs3
          _ ≤ (n + 1 : ℝ) * ‖h‖ + ‖h‖ := by gcongr; exact_mod_cast hs2
          _ = (n + 2 : ℝ) * ‖h‖ := by ring
      have hint_le : |(∫ x in (b j)..1, reactionHat r₁ r₂
            (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c')) x) -
          (∫ x in (b j)..1, reactionHat r₁ r₂ uExp x)| ≤
          ((n + 1 : ℝ) * M * ‖hr₁.toLp r₁‖ *
            (3 * ‖hu_mem.toLp uExp‖ ^ 2 + 3 * ‖hu_mem.toLp uExp‖ * ((n + 1 : ℝ) * M) +
              ((n + 1 : ℝ) * M) ^ 2) +
            ‖hr₂.toLp r₂‖ * ((n + 1 : ℝ) * M)) * ‖h‖ := by
        rw [hint_diff]
        refine hbound_Ioo (memLp_top_congr ((memLp_top_mul
          (memLp_top_mul hr₁
            (((memLp_top_pow hu_mem 2).const_mul 3).add
              (((memLp_top_mul hu_mem hw_mem).const_mul 3).add (memLp_top_pow hw_mem 2))))
          hw_mem).add (memLp_top_mul hr₂ hw_mem))
          (fun x ↦ by dsimp only [Pi.add_apply]; ring)) (by positivity) ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_Ioo hr₁.coeFn_toLp,
          ae_restrict_of_ae_restrict_of_subset hsub_Ioo (Lp.ae_norm_le_norm_top (hr₁.toLp r₁)),
          ae_restrict_of_ae_restrict_of_subset hsub_Ioo hr₂.coeFn_toLp,
          ae_restrict_of_ae_restrict_of_subset hsub_Ioo (Lp.ae_norm_le_norm_top (hr₂.toLp r₂)),
          ae_restrict_of_ae_restrict_of_subset hsub_Ioo hu_mem.coeFn_toLp,
          ae_restrict_of_ae_restrict_of_subset hsub_Ioo
            (Lp.ae_norm_le_norm_top (hu_mem.toLp uExp)),
          ae_restrict_mem measurableSet_Ioo] with x hrx1 hr1_le hrx2 hr2_le hux hu_le hxIoo
        rw [hrx1, Real.norm_eq_abs] at hr1_le
        rw [hrx2, Real.norm_eq_abs] at hr2_le
        rw [hux, Real.norm_eq_abs] at hu_le
        have hwx := hw_bd x (hsub_Ioo hxIoo)
        have hwx1 : |wExp x| ≤ (n + 1 : ℝ) * M := by
          calc |wExp x| ≤ (n + 1 : ℝ) * M * ‖h‖ := hwx
            _ ≤ (n + 1 : ℝ) * M * 1 := by gcongr
            _ = (n + 1 : ℝ) * M := by ring
        have hpoly : |3 * uExp x ^ 2 + 3 * uExp x * wExp x + wExp x ^ 2| ≤
            3 * ‖hu_mem.toLp uExp‖ ^ 2 + 3 * ‖hu_mem.toLp uExp‖ * ((n + 1 : ℝ) * M) +
              ((n + 1 : ℝ) * M) ^ 2 := by
          have h1 := abs_add_le (3 * uExp x ^ 2 + 3 * uExp x * wExp x) (wExp x ^ 2)
          have h2 := abs_add_le (3 * uExp x ^ 2) (3 * uExp x * wExp x)
          simp only [abs_mul, abs_pow, Nat.abs_ofNat] at h1 h2
          calc |3 * uExp x ^ 2 + 3 * uExp x * wExp x + wExp x ^ 2|
              ≤ 3 * |uExp x| ^ 2 + 3 * |uExp x| * |wExp x| + |wExp x| ^ 2 := by linarith
            _ ≤ 3 * ‖hu_mem.toLp uExp‖ ^ 2 + 3 * ‖hu_mem.toLp uExp‖ * ((n + 1 : ℝ) * M) +
                ((n + 1 : ℝ) * M) ^ 2 := by gcongr
        have hterm1 : |r₁ x * (3 * uExp x ^ 2 + 3 * uExp x * wExp x + wExp x ^ 2) * wExp x| ≤
            ‖hr₁.toLp r₁‖ *
              (3 * ‖hu_mem.toLp uExp‖ ^ 2 + 3 * ‖hu_mem.toLp uExp‖ * ((n + 1 : ℝ) * M) +
                ((n + 1 : ℝ) * M) ^ 2) * ((n + 1 : ℝ) * M * ‖h‖) := by
          rw [abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul hr1_le hpoly (abs_nonneg _) (norm_nonneg _)) hwx
            (abs_nonneg _) (by positivity)
        have hterm2 : |r₂ x * wExp x| ≤ ‖hr₂.toLp r₂‖ * ((n + 1 : ℝ) * M * ‖h‖) := by
          rw [abs_mul]; exact mul_le_mul hr2_le hwx (abs_nonneg _) (norm_nonneg _)
        calc |r₁ x * (3 * uExp x ^ 2 + 3 * uExp x * wExp x + wExp x ^ 2) * wExp x +
              r₂ x * wExp x|
            ≤ |r₁ x * (3 * uExp x ^ 2 + 3 * uExp x * wExp x + wExp x ^ 2) * wExp x| +
              |r₂ x * wExp x| := abs_add_le _ _
          _ ≤ ((n + 1 : ℝ) * M * ‖hr₁.toLp r₁‖ *
                (3 * ‖hu_mem.toLp uExp‖ ^ 2 + 3 * ‖hu_mem.toLp uExp‖ * ((n + 1 : ℝ) * M) +
                  ((n + 1 : ℝ) * M) ^ 2) +
                ‖hr₂.toLp r₂‖ * ((n + 1 : ℝ) * M)) * ‖h‖ := by linarith
      have haj_le : |a (b j)| ≤ ∑ i : Fin n, |a (b i)| + 1 :=
        (Finset.single_le_sum (fun i _ ↦ abs_nonneg (a (b i))) (Finset.mem_univ j)).trans
          (by linarith)
      have habs_sub : |((∫ x in (b j)..1, f x) - ∫ x in (b j)..1, reactionHat r₁ r₂
            (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c')) x) -
          a (b j) * interiorLeftRightSlope c' j -
          (((∫ x in (b j)..1, f x) - ∫ x in (b j)..1, reactionHat r₁ r₂ uExp x) -
            a (b j) * interiorLeftRightSlope c j)| ≤
          |(∫ x in (b j)..1, reactionHat r₁ r₂
              (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c')) x) -
            (∫ x in (b j)..1, reactionHat r₁ r₂ uExp x)| +
          |a (b j)| * |interiorLeftRightSlope h j| := by
        rw [show ((∫ x in (b j)..1, f x) - ∫ x in (b j)..1, reactionHat r₁ r₂
              (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c')) x) -
            a (b j) * interiorLeftRightSlope c' j -
            (((∫ x in (b j)..1, f x) - ∫ x in (b j)..1, reactionHat r₁ r₂ uExp x) -
              a (b j) * interiorLeftRightSlope c j) =
            -((∫ x in (b j)..1, reactionHat r₁ r₂
                (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c')) x) -
              (∫ x in (b j)..1, reactionHat r₁ r₂ uExp x)) +
            (-(a (b j) * interiorLeftRightSlope h j)) by
            rw [← hslope_diff]; ring]
        exact (abs_add_le _ _).trans (by simp only [abs_neg, abs_mul, le_refl])
      refine habs_sub.trans ?_
      calc |(∫ x in (b j)..1, reactionHat r₁ r₂
              (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c')) x) -
            (∫ x in (b j)..1, reactionHat r₁ r₂ uExp x)| +
          |a (b j)| * |interiorLeftRightSlope h j|
          ≤ ((n + 1 : ℝ) * M * ‖hr₁.toLp r₁‖ *
              (3 * ‖hu_mem.toLp uExp‖ ^ 2 + 3 * ‖hu_mem.toLp uExp‖ * ((n + 1 : ℝ) * M) +
                ((n + 1 : ℝ) * M) ^ 2) +
              ‖hr₂.toLp r₂‖ * ((n + 1 : ℝ) * M)) * ‖h‖ +
            (∑ i : Fin n, |a (b i)| + 1) * ((n + 2 : ℝ) * ‖h‖) :=
              add_le_add hint_le (mul_le_mul haj_le hslope_le (abs_nonneg _) (by positivity))
        _ = ((n + 1 : ℝ) * M * ‖hr₁.toLp r₁‖ *
              (3 * ‖hu_mem.toLp uExp‖ ^ 2 + 3 * ‖hu_mem.toLp uExp‖ * ((n + 1 : ℝ) * M) +
                ((n + 1 : ℝ) * M) ^ 2) +
              ‖hr₂.toLp r₂‖ * ((n + 1 : ℝ) * M) +
              (∑ i : Fin n, |a (b i)| + 1) * (n + 2 : ℝ)) * ‖h‖ := by ring
    have hcj_le : |c j.succ| ≤ ∑ i : Fin n, |c i.succ| + 1 :=
      (Finset.single_le_sum (fun i _ ↦ abs_nonneg (c i.succ)) (Finset.mem_univ j)).trans
        (by linarith)
    have hhj_le : |h j.succ| ≤ ‖h‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm h j.succ
    rw [htot_eq]
    calc |-(c j.succ * ∫ x in (b j)..1, rem1 x) +
          h j.succ * (breakpointResidual a r₁ r₂ f α c' b j -
            breakpointResidual a r₁ r₂ f α c b j)|
        ≤ |c j.succ| * |∫ x in (b j)..1, rem1 x| +
          |h j.succ| * |breakpointResidual a r₁ r₂ f α c' b j -
            breakpointResidual a r₁ r₂ f α c b j| :=
          (abs_add_le _ _).trans (by simp only [abs_neg, abs_mul, le_refl])
      _ ≤ (∑ i : Fin n, |c i.succ| + 1) * ((n + 1 : ℝ) ^ 2 * M ^ 2 * ‖hr₁.toLp r₁‖ *
            (3 * ‖hu_mem.toLp uExp‖ + (n + 1 : ℝ) * M) * ‖h‖ ^ 2) +
          ‖h‖ * (((n + 1 : ℝ) * M * ‖hr₁.toLp r₁‖ *
            (3 * ‖hu_mem.toLp uExp‖ ^ 2 + 3 * ‖hu_mem.toLp uExp‖ * ((n + 1 : ℝ) * M) +
              ((n + 1 : ℝ) * M) ^ 2) +
            ‖hr₂.toLp r₂‖ * ((n + 1 : ℝ) * M) +
            (∑ i : Fin n, |a (b i)| + 1) * (n + 2 : ℝ)) * ‖h‖) :=
          add_le_add (mul_le_mul hcj_le hrem1_bd (abs_nonneg _) (by positivity))
            (mul_le_mul hhj_le hres_bd (abs_nonneg _) (norm_nonneg _))
      _ = K * ‖h‖ ^ 2 := by dsimp only [K]; ring
  have hnorm_le : ‖gradB a r₁ r₂ f α β c' b - gradB a r₁ r₂ f α β c b -
      (Matrix.toLin' (hessian21 a r₁ r₂ f α β c b)).toContinuousLinearMap (c' - c)‖ ≤
      K * ‖c' - c‖ ^ 2 := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    change |gradB a r₁ r₂ f α β c' b j - gradB a r₁ r₂ f α β c b j -
      (Matrix.toLin' (hessian21 a r₁ r₂ f α β c b) h) j| ≤ K * ‖h‖ ^ 2
    exact hcoord j
  have hle2 : ‖c' - c‖ ≤ ε / (K + 1) := (le_of_lt hdist).trans (min_le_right _ _)
  have hne : K + 1 ≠ 0 := ne_of_gt hK1_pos
  have hmul : K * ‖c' - c‖ ≤ (K + 1) * (ε / (K + 1)) :=
    mul_le_mul (by linarith) hle2 (norm_nonneg _) (le_of_lt hK1_pos)
  refine hnorm_le.trans ?_
  calc K * ‖c' - c‖ ^ 2 = (K * ‖c' - c‖) * ‖c' - c‖ := by ring
    _ ≤ ((K + 1) * (ε / (K + 1))) * ‖c' - c‖ := mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
    _ = ε * ‖c' - c‖ := by field_simp [hne]

private lemma hasDerivAt_update_pi {m : ℕ} (v : Fin m → ℝ) (k : Fin m) :
    HasDerivAt (fun t ↦ Function.update v k t) (Pi.single k 1) (v k) := by
  have heq : (fun t ↦ Function.update v k t) = fun t ↦ v + (t - v k) • Pi.single k 1 := by
    ext t i; simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik]
  rw [heq]
  simpa using (((hasDerivAt_id (v k)).sub_const (v k)).smul_const
    (Pi.single k (1 : ℝ))).const_add v

/-- Coordinate partial derivative `∂_{c_k} (∇_b F(c, b))_j = H_{21}(c, b)_{jk}`. -/
theorem hasDerivAt_gradB_coordC {n : ℕ} {r₁ r₂ : ℝ → ℝ} (a f : ℝ → ℝ)
    (hr₁ : MemLp r₁ ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hr₂ : MemLp r₂ ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hf : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume)
    (α β : ℝ) (c : Fin (n + 1) → ℝ) {b : Fin n → ℝ}
    (hb : Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1)
    (j : Fin n) (k : Fin (n + 1)) :
    HasDerivAt (fun t ↦ gradB a r₁ r₂ f α β (Function.update c k t) b j)
      (hessian21 a r₁ r₂ f α β c b j k) (c k) := by
  have hbase : HasFDerivAt (fun c' ↦ gradB a r₁ r₂ f α β c' b)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (hessian21 a r₁ r₂ f α β c b)))
      (Function.update c k (c k)) := by
    simpa using hasFDerivAt_gradB_c a f hr₁ hr₂ hf α β c hb
  have hfderiv := hbase.comp_hasDerivAt (c k) (hasDerivAt_update_pi c k)
  have heval :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).hasFDerivAt.comp_hasDerivAt
      (c k) hfderiv
  refine heval.congr_deriv ?_
  simp [Matrix.toLin'_apply, Matrix.mulVec_single]

/-- Coordinate partial derivative `∂_{c_k} (∇_c F(c, b))_i = H_{11}(c, b)_{ik}`. -/
theorem hasDerivAt_gradC_coordC {n : ℕ} {r₁ r₂ f : ℝ → ℝ} (a : ℝ → ℝ)
    (hr₁ : MemLp r₁ ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (hr₂ : MemLp r₂ ⊤ (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (α β : ℝ) (c : Fin (n + 1) → ℝ) (b : Fin n → ℝ)
    (i k : Fin (n + 1)) :
    HasDerivAt (fun t ↦ gradC a r₁ r₂ f α β (Function.update c k t) b i)
      (hessian11 a r₁ r₂ α c b i k) (c k) := by
  have hbase : HasFDerivAt (fun c' ↦ gradC a r₁ r₂ f α β c' b)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (hessian11 a r₁ r₂ α c b)))
      (Function.update c k (c k)) := by
    simpa using hasFDerivAt_gradC_c (f := f) a hr₁ hr₂ α β c b
  have hfderiv := hbase.comp_hasDerivAt (c k) (hasDerivAt_update_pi c k)
  have heval :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
      (c k) hfderiv
  refine heval.congr_deriv ?_
  simp [Matrix.toLin'_apply, Matrix.mulVec_single]

/-! ### 3. Breakpoint Partial Derivatives of `∇_b F` -/

private lemma hasDerivAt_poly_integral_left {p₀ p₁ p₂ p₃ : ℝ → ℝ}
    (hp₀ : IntervalIntegrable p₀ volume 0 1) (hp₁ : IntervalIntegrable p₁ volume 0 1)
    (hp₂ : IntervalIntegrable p₂ volume 0 1) (hp₃ : IntervalIntegrable p₃ volume 0 1)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hc₀ : ContinuousOn p₀ (Set.Icc (0 : ℝ) 1)) (hc₁ : ContinuousOn p₁ (Set.Icc (0 : ℝ) 1))
    (hc₂ : ContinuousOn p₂ (Set.Icc (0 : ℝ) 1)) (hc₃ : ContinuousOn p₃ (Set.Icc (0 : ℝ) 1)) :
    HasDerivAt
      (fun t ↦ (∫ x in t..1, p₀ x) + t * (∫ x in t..1, p₁ x) +
        t ^ 2 * (∫ x in t..1, p₂ x) + t ^ 3 * (∫ x in t..1, p₃ x))
      (-(p₀ t₀ + t₀ * p₁ t₀ + t₀ ^ 2 * p₂ t₀ + t₀ ^ 3 * p₃ t₀) +
        ((∫ x in t₀..1, p₁ x) + 2 * t₀ * (∫ x in t₀..1, p₂ x) +
          3 * t₀ ^ 2 * (∫ x in t₀..1, p₃ x))) t₀ := by
  have d0 := hasDerivAt_integral_left_of_continuousOn hp₀ ht₀ hc₀
  have d1 := (hasDerivAt_id t₀).mul (hasDerivAt_integral_left_of_continuousOn hp₁ ht₀ hc₁)
  have d2 := ((hasDerivAt_id t₀).pow 2).mul (hasDerivAt_integral_left_of_continuousOn hp₂ ht₀ hc₂)
  have d3 := ((hasDerivAt_id t₀).pow 3).mul (hasDerivAt_integral_left_of_continuousOn hp₃ ht₀ hc₃)
  refine (((d0.add d1).add d2).add d3).congr_deriv ?_
  simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat]; ring

private lemma hasDerivAt_poly_integral_fixed {p₀ p₁ p₂ p₃ : ℝ → ℝ} (q : ℝ) (t₀ : ℝ) :
    HasDerivAt
      (fun t ↦ (∫ x in q..1, p₀ x) + t * (∫ x in q..1, p₁ x) +
        t ^ 2 * (∫ x in q..1, p₂ x) + t ^ 3 * (∫ x in q..1, p₃ x))
      ((∫ x in q..1, p₁ x) + 2 * t₀ * (∫ x in q..1, p₂ x) +
        3 * t₀ ^ 2 * (∫ x in q..1, p₃ x)) t₀ := by
  have d0 := hasDerivAt_const t₀ (∫ x in q..1, p₀ x)
  have d1 := (hasDerivAt_id t₀).mul_const (∫ x in q..1, p₁ x)
  have d2 := ((hasDerivAt_id t₀).pow 2).mul_const (∫ x in q..1, p₂ x)
  have d3 := ((hasDerivAt_id t₀).pow 3).mul_const (∫ x in q..1, p₃ x)
  refine (((d0.add d1).add d2).add d3).congr_deriv ?_
  simp only [id_eq, Nat.cast_ofNat]; ring

private lemma ii_congr_eq {g h : ℝ → ℝ} {a b : ℝ} (hg : IntervalIntegrable g volume a b)
    (hgh : ∀ x, g x = h x) : IntervalIntegrable h volume a b := by
  rwa [show h = g from funext fun x ↦ (hgh x).symm]

private lemma ii_congr_Ioc_of_le {g h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b) (hgh : ∀ x ∈ Set.Ioc a b, g x = h x) :
    IntervalIntegrable h volume a b :=
  ⟨hg.1.congr_fun hgh measurableSet_Ioc,
   hg.2.congr_fun (fun _ hx ↦ absurd (hx.1.trans_le hx.2) (not_lt.mpr hab)) measurableSet_Ioc⟩

/-- Leibniz rule for a quartic-in-parameter integrand on the variable interval `[t, 1]`. -/
theorem hasDerivAt_poly4_integral_left {q₀ q₁ q₂ q₃ q₄ : ℝ → ℝ}
    (hq₀ : IntervalIntegrable q₀ volume 0 1) (hq₁ : IntervalIntegrable q₁ volume 0 1)
    (hq₂ : IntervalIntegrable q₂ volume 0 1) (hq₃ : IntervalIntegrable q₃ volume 0 1)
    (hq₄ : IntervalIntegrable q₄ volume 0 1)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hc₀ : ContinuousOn q₀ (Set.Icc (0 : ℝ) 1)) (hc₁ : ContinuousOn q₁ (Set.Icc (0 : ℝ) 1))
    (hc₂ : ContinuousOn q₂ (Set.Icc (0 : ℝ) 1)) (hc₃ : ContinuousOn q₃ (Set.Icc (0 : ℝ) 1))
    (hc₄ : ContinuousOn q₄ (Set.Icc (0 : ℝ) 1)) :
    HasDerivAt
      (fun t ↦ (∫ x in t..1, q₀ x) + t * (∫ x in t..1, q₁ x) +
        t ^ 2 * (∫ x in t..1, q₂ x) + t ^ 3 * (∫ x in t..1, q₃ x) +
        t ^ 4 * (∫ x in t..1, q₄ x))
      (-(q₀ t₀ + t₀ * q₁ t₀ + t₀ ^ 2 * q₂ t₀ + t₀ ^ 3 * q₃ t₀ + t₀ ^ 4 * q₄ t₀) +
        ((∫ x in t₀..1, q₁ x) + 2 * t₀ * (∫ x in t₀..1, q₂ x) +
          3 * t₀ ^ 2 * (∫ x in t₀..1, q₃ x) + 4 * t₀ ^ 3 * (∫ x in t₀..1, q₄ x))) t₀ := by
  have d0 := hasDerivAt_integral_left_of_continuousOn hq₀ ht₀ hc₀
  have d1 := (hasDerivAt_id t₀).mul (hasDerivAt_integral_left_of_continuousOn hq₁ ht₀ hc₁)
  have d2 := ((hasDerivAt_id t₀).pow 2).mul (hasDerivAt_integral_left_of_continuousOn hq₂ ht₀ hc₂)
  have d3 := ((hasDerivAt_id t₀).pow 3).mul (hasDerivAt_integral_left_of_continuousOn hq₃ ht₀ hc₃)
  have d4 := ((hasDerivAt_id t₀).pow 4).mul (hasDerivAt_integral_left_of_continuousOn hq₄ ht₀ hc₄)
  refine ((((d0.add d1).add d2).add d3).add d4).congr_deriv ?_
  simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat]; ring

/-- Updating interior breakpoint `j` corresponds to updating `mkKnotVec` at `j.castSucc.succ`. -/
theorem mkKnotVec_update {n : ℕ} (b : Fin n → ℝ) (j : Fin n) (t : ℝ) :
    mkKnotVec (Function.update b j t) = Function.update (mkKnotVec b) j.castSucc.succ t := by
  ext k
  obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ k
  · rw [mkKnotVec_zero, Function.update_of_ne (Fin.succ_ne_zero _).symm, mkKnotVec_zero]
  · obtain ⟨m, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
    · rw [mkKnotVec_interior]
      by_cases hm : m = j
      · subst hm; simp
      · have hne : m.castSucc.succ ≠ j.castSucc.succ := fun h ↦
          hm (Fin.ext (by simpa using congrArg Fin.val h))
        rw [Function.update_of_ne hm, Function.update_of_ne hne, mkKnotVec_interior]
    · rw [Fin.succ_last, mkKnotVec_last, ← Fin.succ_last,
        Function.update_of_ne (Fin.ne_of_gt (Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_last j))),
        Fin.succ_last, mkKnotVec_last]

/-- Piece-wise linear representation of `u_n(x; c, b[k ↦ t])` for `x ≥ t`. -/
theorem reluExpansion_update_ge {n : ℕ} (α : ℝ) (c : Fin (n + 1) → ℝ) (b : Fin n → ℝ)
    (k : Fin n) {t x : ℝ} (htx : t ≤ x) :
    FreeKnotSpline.reluExpansion (mkKnotVec (Function.update b k t)) (mkCoeffVec α c) x =
      (α + ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ k.succ),
        c i * FreeKnotSpline.relu (x - mkKnotVec b i.castSucc)) + c k.succ * x - c k.succ * t := by
  rw [FreeKnotSpline.reluExpansion_eq_add_sum, mkCoeffVec_zero,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (n + 1) ↦ i ≠ k.succ)]
  have hfn : Finset.univ.filter (fun i : Fin (n + 1) ↦ ¬ i ≠ k.succ) = {k.succ} := by ext i; simp
  rw [hfn, Finset.sum_singleton, mkCoeffVec_succ, ← Fin.succ_castSucc, mkKnotVec_interior,
    Function.update_self, FreeKnotSpline.relu_of_nonneg (sub_nonneg.mpr htx)]
  have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ k.succ),
      mkCoeffVec α c i.succ *
        FreeKnotSpline.relu (x - mkKnotVec (Function.update b k t) i.castSucc) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ k.succ),
        c i * FreeKnotSpline.relu (x - mkKnotVec b i.castSucc) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hne : i.castSucc ≠ k.castSucc.succ := fun h ↦
      hi (Fin.ext (by simpa using congrArg Fin.val h))
    rw [mkCoeffVec_succ, mkKnotVec_update, Function.update_of_ne hne]
  rw [hsum]; ring

/-- Piece-wise linear representation of `u_n(x; c, b[k ↦ t])` for `x ≤ t`. -/
theorem reluExpansion_update_le_eq_uMinus {n : ℕ} (α : ℝ) (c : Fin (n + 1) → ℝ)
    (b : Fin n → ℝ) (k : Fin n) {t x : ℝ} (hxt : x ≤ t) :
    FreeKnotSpline.reluExpansion (mkKnotVec (Function.update b k t)) (mkCoeffVec α c) x =
      α + ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ k.succ),
        c i * FreeKnotSpline.relu (x - mkKnotVec b i.castSucc) := by
  rw [FreeKnotSpline.reluExpansion_eq_add_sum, mkCoeffVec_zero,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (n + 1) ↦ i ≠ k.succ)]
  have hfn : Finset.univ.filter (fun i : Fin (n + 1) ↦ ¬ i ≠ k.succ) = {k.succ} := by ext i; simp
  rw [hfn, Finset.sum_singleton, mkCoeffVec_succ, ← Fin.succ_castSucc, mkKnotVec_interior,
    Function.update_self, FreeKnotSpline.relu_of_nonpos (sub_nonpos.mpr hxt), mul_zero, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  have hne : i.castSucc ≠ k.castSucc.succ := fun h ↦
    hi (Fin.ext (by simpa using congrArg Fin.val h))
  rw [mkCoeffVec_succ, mkKnotVec_update, Function.update_of_ne hne]

/-- Derivative with respect to breakpoint `b_k` of a weighted reaction integral on `[q, 1]`
when `q ≠ b_k`. -/
theorem hasDerivAt_integral_reaction_shift_weighted {n : ℕ} {r₁ r₂ w : ℝ → ℝ}
    (hr₁ : ContinuousOn r₁ (Set.Icc (0 : ℝ) 1)) (hr₂ : ContinuousOn r₂ (Set.Icc (0 : ℝ) 1))
    (hw : Continuous w)
    (α : ℝ) (c : Fin (n + 1) → ℝ) {b : Fin n → ℝ}
    (hb : Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1)
    (k : Fin n) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) (hqk : q ≠ b k) :
    HasDerivAt (fun t ↦ ∫ x in q..1,
        w x * reactionHat r₁ r₂
          (FreeKnotSpline.reluExpansion (mkKnotVec (Function.update b k t)) (mkCoeffVec α c)) x)
      (-c k.succ * ∫ x in max q (b k)..1, w x * hessianWeight r₁ r₂ α c b x) (b k) := by
  have hbk_Ioo : b k ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by simpa using hb.strictMono (Fin.succ_pos k.castSucc),
     by simpa using hb.strictMono (Fin.castSucc_lt_last k.succ)⟩
  have hxm : mkKnotVec b k.castSucc.castSucc < b k := by
    simpa [mkKnotVec_interior] using hb.strictMono (Fin.castSucc_lt_succ (i := k.castSucc))
  have hxp : b k < mkKnotVec b k.succ.succ := by
    simpa [← Fin.succ_castSucc, mkKnotVec_interior] using
      hb.strictMono (Fin.castSucc_lt_succ (i := k.succ))
  let uMinus (x : ℝ) : ℝ := α + ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ k.succ),
    c i * FreeKnotSpline.relu (x - mkKnotVec b i.castSucc)
  let uPlus (x : ℝ) : ℝ := uMinus x + c k.succ * x
  let u0 : ℝ → ℝ := FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c)
  have huMinus_cont : Continuous uMinus := by dsimp only [uMinus]; fun_prop
  have huPlus_cont : Continuous uPlus := huMinus_cont.add (continuous_const.mul continuous_id)
  have hu0_eq_plus : ∀ x : ℝ, b k ≤ x → u0 x = uPlus x - c k.succ * b k := fun x hx ↦ by
    have h := reluExpansion_update_ge α c b k hx
    rwa [Function.update_eq_self] at h
  have hu0_at_bk : u0 (b k) = uMinus (b k) := by
    have h := hu0_eq_plus (b k) le_rfl; dsimp only [uPlus] at h; linarith
  let p₀ (x : ℝ) : ℝ := w x * (r₁ x * (uPlus x) ^ 3 + r₂ x * uPlus x)
  let p₁ (x : ℝ) : ℝ := w x * (-c k.succ * (3 * r₁ x * (uPlus x) ^ 2 + r₂ x))
  let p₂ (x : ℝ) : ℝ := w x * (3 * (c k.succ) ^ 2 * r₁ x * uPlus x)
  let p₃ (x : ℝ) : ℝ := w x * (-(c k.succ) ^ 3 * r₁ x)
  have hr₁_mem := continuousOn_memLp_top hr₁
  have hr₂_mem := continuousOn_memLp_top hr₂
  have hw_mem := continuous_memLp_top hw
  have huPlus_mem := continuous_memLp_top huPlus_cont
  have hp₀_ii : IntervalIntegrable p₀ volume 0 1 :=
    ii_val_mul hw_mem ((memLp_top_mul hr₁_mem (memLp_top_pow huPlus_mem 3)).add
      (memLp_top_mul hr₂_mem huPlus_mem))
  have hp₁_ii : IntervalIntegrable p₁ volume 0 1 :=
    ii_congr_eq (ii_val_mul hw_mem
      ((((memLp_top_mul hr₁_mem (memLp_top_pow huPlus_mem 2)).const_mul 3).add
        (memLp_top_mul hr₂_mem (memLp_const 1))).const_mul (-c k.succ)))
      (fun x ↦ by dsimp only [p₁]; simp only [Pi.add_apply]; ring)
  have hp₂_ii : IntervalIntegrable p₂ volume 0 1 :=
    ii_congr_eq (ii_val_mul hw_mem ((memLp_top_mul hr₁_mem huPlus_mem).const_mul
      (3 * (c k.succ) ^ 2)))
      (fun x ↦ by dsimp only [p₂]; ring)
  have hp₃_ii : IntervalIntegrable p₃ volume 0 1 :=
    ii_congr_eq (ii_val_mul hw_mem ((memLp_top_mul hr₁_mem (memLp_const 1)).const_mul
      (-(c k.succ) ^ 3)))
      (fun x ↦ by dsimp only [p₃]; ring)
  have hpoly_id : ∀ (t x : ℝ),
      w x * reactionHat r₁ r₂ (fun y ↦ uPlus y - c k.succ * t) x =
        p₀ x + t * p₁ x + t ^ 2 * p₂ x + t ^ 3 * p₃ x := fun t x ↦ by
    rw [reactionHat_def]; dsimp only [p₀, p₁, p₂, p₃]; ring
  have hcomb_int : ∀ s ∈ Set.Icc (0 : ℝ) 1, b k ≤ s →
      (∫ x in s..1, p₁ x) + 2 * b k * (∫ x in s..1, p₂ x) +
        3 * (b k) ^ 2 * (∫ x in s..1, p₃ x) =
        -c k.succ * ∫ x in s..1, w x * hessianWeight r₁ r₂ α c b x := fun s hs hsb ↦ by
    have hsub_s := Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hs.1 hs.2)
    have h1 := hp₁_ii.mono_set hsub_s
    have h2 := (hp₂_ii.mono_set hsub_s).const_mul (2 * b k)
    have h3 := (hp₃_ii.mono_set hsub_s).const_mul (3 * (b k) ^ 2)
    rw [← intervalIntegral.integral_const_mul (2 * b k),
      ← intervalIntegral.integral_const_mul (3 * (b k) ^ 2),
      ← intervalIntegral.integral_add h1 h2, ← intervalIntegral.integral_add (h1.add h2) h3,
      ← intervalIntegral.integral_const_mul (-c k.succ)]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hs.2] at hx
    have hu0x := hu0_eq_plus x (hsb.trans hx.1)
    dsimp only [u0] at hu0x
    rw [hessianWeight_apply, hu0x]
    dsimp only [p₁, p₂, p₃]; ring
  have hr1_c : ContinuousAt r₁ (b k) :=
    (hr₁ (b k) (Set.Ioo_subset_Icc_self hbk_Ioo)).continuousAt (Icc_mem_nhds hbk_Ioo.1 hbk_Ioo.2)
  have hr2_c : ContinuousAt r₂ (b k) :=
    (hr₂ (b k) (Set.Ioo_subset_Icc_self hbk_Ioo)).continuousAt (Icc_mem_nhds hbk_Ioo.1 hbk_Ioo.2)
  have hp₀_c : ContinuousOn p₀ (Set.Icc (0 : ℝ) 1) := by dsimp only [p₀]; fun_prop
  have hp₁_c : ContinuousOn p₁ (Set.Icc (0 : ℝ) 1) := by dsimp only [p₁]; fun_prop
  have hp₂_c : ContinuousOn p₂ (Set.Icc (0 : ℝ) 1) := by dsimp only [p₂]; fun_prop
  have hp₃_c : ContinuousOn p₃ (Set.Icc (0 : ℝ) 1) := by dsimp only [p₃]; fun_prop
  rcases lt_or_gt_of_ne hqk with hq_lt | hq_gt
  · have hmax : max q (b k) = b k := max_eq_right hq_lt.le
    rw [hmax]
    let gL : ℝ → ℝ := fun x ↦ w x * reactionHat r₁ r₂ uMinus x
    have hgL_cont : ContinuousOn gL (Set.Icc (0 : ℝ) 1) := by
      dsimp only [gL]
      exact hw.continuousOn.mul ((hr₁.mul (huMinus_cont.continuousOn.pow 3)).add
        (hr₂.mul huMinus_cont.continuousOn))
    have hgL_ii : IntervalIntegrable gL volume 0 1 :=
      ii_Ioo ((continuousOn_memLp_top hgL_cont).integrable le_top)
    have hdL := (hasDerivAt_integral_right_of_continuousOn hgL_ii hbk_Ioo hgL_cont).sub_const
      (∫ x in (0 : ℝ)..q, gL x)
    have hdR := hasDerivAt_poly_integral_left hp₀_ii hp₁_ii hp₂_ii hp₃_ii hbk_Ioo
      hp₀_c hp₁_c hp₂_c hp₃_c
    have hev : (fun t ↦ ∫ x in q..1,
          w x * reactionHat r₁ r₂
            (FreeKnotSpline.reluExpansion (mkKnotVec (Function.update b k t))
              (mkCoeffVec α c)) x) =ᶠ[𝓝 (b k)]
        fun t ↦ ((∫ x in (0 : ℝ)..t, gL x) - ∫ x in (0 : ℝ)..q, gL x) +
          ((∫ x in t..1, p₀ x) + t * (∫ x in t..1, p₁ x) +
            t ^ 2 * (∫ x in t..1, p₂ x) + t ^ 3 * (∫ x in t..1, p₃ x)) := by
      filter_upwards [Ioo_mem_nhds (max_lt hq_lt hxm) hxp] with t ht
      have hqt : q < t := (le_max_left _ _).trans_lt ht.1
      have ht1 : t < 1 := ht.2.trans_le (by
        rw [← mkKnotVec_last b]; exact hb.isIntervalSubdivision.monotone (Fin.le_last _))
      have hq_mem_0t : q ∈ Set.uIcc (0 : ℝ) t :=
        Set.mem_uIcc_of_le hq.1 hqt.le
      have h0t_sub := Set.uIcc_subset_uIcc_left
        (Set.mem_uIcc_of_le (hq.1.trans hqt.le) ht1.le)
      have hadj_gL := intervalIntegral.integral_add_adjacent_intervals
        ((hgL_ii.mono_set h0t_sub).mono_set (Set.uIcc_subset_uIcc_left hq_mem_0t))
        ((hgL_ii.mono_set h0t_sub).mono_set (Set.uIcc_subset_uIcc_right hq_mem_0t))
      have hint_L : ∫ x in q..t,
            w x * reactionHat r₁ r₂
              (FreeKnotSpline.reluExpansion (mkKnotVec (Function.update b k t))
                (mkCoeffVec α c)) x =
          (∫ x in (0 : ℝ)..t, gL x) - ∫ x in (0 : ℝ)..q, gL x := by
        have h1 : ∫ x in q..t,
              w x * reactionHat r₁ r₂
                (FreeKnotSpline.reluExpansion (mkKnotVec (Function.update b k t))
                  (mkCoeffVec α c)) x =
            ∫ x in q..t, gL x := by
          refine intervalIntegral.integral_congr fun x hx ↦ ?_
          rw [Set.uIcc_of_le hqt.le] at hx
          dsimp only [gL]
          rw [reactionHat_def, reactionHat_def, reluExpansion_update_le_eq_uMinus α c b k hx.2]
        linarith
      have hint_R : ∫ x in t..1,
            w x * reactionHat r₁ r₂
              (FreeKnotSpline.reluExpansion (mkKnotVec (Function.update b k t))
                (mkCoeffVec α c)) x =
          (∫ x in t..1, p₀ x) + t * (∫ x in t..1, p₁ x) +
            t ^ 2 * (∫ x in t..1, p₂ x) + t ^ 3 * (∫ x in t..1, p₃ x) := by
        have hcongr : ∫ x in t..1,
              w x * reactionHat r₁ r₂
                (FreeKnotSpline.reluExpansion (mkKnotVec (Function.update b k t))
                  (mkCoeffVec α c)) x =
            ∫ x in t..1, (p₀ x + t * p₁ x + t ^ 2 * p₂ x + t ^ 3 * p₃ x) := by
          refine intervalIntegral.integral_congr fun x hx ↦ ?_
          rw [Set.uIcc_of_le ht1.le] at hx
          rw [← hpoly_id t x, reactionHat_def, reactionHat_def,
            reluExpansion_update_ge α c b k hx.1]
        have ht1_sub := Set.uIcc_subset_uIcc_right
          (Set.mem_uIcc_of_le (hq.1.trans hqt.le) ht1.le)
        have h0 := hp₀_ii.mono_set ht1_sub
        have h1 := (hp₁_ii.mono_set ht1_sub).const_mul t
        have h2 := (hp₂_ii.mono_set ht1_sub).const_mul (t ^ 2)
        have h3 := (hp₃_ii.mono_set ht1_sub).const_mul (t ^ 3)
        rw [hcongr, intervalIntegral.integral_add ((h0.add h1).add h2) h3,
          intervalIntegral.integral_add (h0.add h1) h2, intervalIntegral.integral_add h0 h1,
          intervalIntegral.integral_const_mul t, intervalIntegral.integral_const_mul (t ^ 2),
          intervalIntegral.integral_const_mul (t ^ 3)]
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨hq.1.trans hqt.le, ht1.le⟩
      have ht_mem_q1 : t ∈ Set.uIcc q 1 := Set.mem_uIcc_of_le hqt.le ht1.le
      have htot_ii : IntervalIntegrable
          (fun x ↦ w x * reactionHat r₁ r₂
            (FreeKnotSpline.reluExpansion (mkKnotVec (Function.update b k t))
              (mkCoeffVec α c)) x)
          volume q 1 := by
        have h1 : IntervalIntegrable
            (fun x ↦ w x * reactionHat r₁ r₂
              (FreeKnotSpline.reluExpansion (mkKnotVec (Function.update b k t))
                (mkCoeffVec α c)) x)
            volume q t :=
          ii_congr_Ioc_of_le hqt.le
            ((hgL_ii.mono_set
                (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ht_mem.1 ht_mem.2))).mono_set
              (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hq.1 hqt.le)))
            (fun x hx ↦ by
              dsimp only [gL]
              rw [reactionHat_def, reactionHat_def, reluExpansion_update_le_eq_uMinus α c b k hx.2])
        have h2 : IntervalIntegrable
            (fun x ↦ w x * reactionHat r₁ r₂
              (FreeKnotSpline.reluExpansion (mkKnotVec (Function.update b k t))
                (mkCoeffVec α c)) x)
            volume t 1 :=
          ii_congr_Ioc_of_le ht1.le
            ((((hp₀_ii.add (hp₁_ii.const_mul t)).add (hp₂_ii.const_mul (t ^ 2))).add
              (hp₃_ii.const_mul (t ^ 3))).mono_set
              (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le ht_mem.1 ht_mem.2)))
            (fun x hx ↦ by
              rw [← hpoly_id t x, reactionHat_def, reactionHat_def,
                reluExpansion_update_ge α c b k hx.1.le])
        exact h1.trans h2
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (htot_ii.mono_set (Set.uIcc_subset_uIcc_left ht_mem_q1))
        (htot_ii.mono_set (Set.uIcc_subset_uIcc_right ht_mem_q1))
      rw [← hadj, hint_L, hint_R]
    refine ((hdL.add hdR).congr_of_eventuallyEq (hev.mono fun t ht ↦ by
      dsimp only [Pi.add_apply]; exact ht)).congr_deriv ?_
    have hcancel : gL (b k) =
        p₀ (b k) + b k * p₁ (b k) + (b k) ^ 2 * p₂ (b k) + (b k) ^ 3 * p₃ (b k) := by
      rw [← hpoly_id (b k) (b k)]; dsimp only [gL]
      rw [reactionHat_def, reactionHat_def, ← hu0_at_bk, hu0_eq_plus (b k) le_rfl]
    rw [hcomb_int (b k) (Set.Ioo_subset_Icc_self hbk_Ioo) le_rfl, hcancel]
    ring
  · have hmax : max q (b k) = q := max_eq_left hq_gt.le
    rw [hmax]
    have hdF := hasDerivAt_poly_integral_fixed (p₀ := p₀) (p₁ := p₁) (p₂ := p₂) (p₃ := p₃) q (b k)
    have hev : (fun t ↦ ∫ x in q..1,
          w x * reactionHat r₁ r₂
            (FreeKnotSpline.reluExpansion (mkKnotVec (Function.update b k t))
              (mkCoeffVec α c)) x) =ᶠ[𝓝 (b k)]
        fun t ↦ (∫ x in q..1, p₀ x) + t * (∫ x in q..1, p₁ x) +
          t ^ 2 * (∫ x in q..1, p₂ x) + t ^ 3 * (∫ x in q..1, p₃ x) := by
      filter_upwards [Ioo_mem_nhds hxm hq_gt] with t ht
      have hcongr : ∫ x in q..1,
            w x * reactionHat r₁ r₂
              (FreeKnotSpline.reluExpansion (mkKnotVec (Function.update b k t))
                (mkCoeffVec α c)) x =
          ∫ x in q..1, (p₀ x + t * p₁ x + t ^ 2 * p₂ x + t ^ 3 * p₃ x) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le hq.2] at hx
        rw [← hpoly_id t x, reactionHat_def, reactionHat_def,
          reluExpansion_update_ge α c b k (ht.2.le.trans hx.1)]
      have hq_sub := Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hq.1 hq.2)
      have h0 := hp₀_ii.mono_set hq_sub
      have h1 := (hp₁_ii.mono_set hq_sub).const_mul t
      have h2 := (hp₂_ii.mono_set hq_sub).const_mul (t ^ 2)
      have h3 := (hp₃_ii.mono_set hq_sub).const_mul (t ^ 3)
      rw [hcongr, intervalIntegral.integral_add ((h0.add h1).add h2) h3,
        intervalIntegral.integral_add (h0.add h1) h2, intervalIntegral.integral_add h0 h1,
        intervalIntegral.integral_const_mul t, intervalIntegral.integral_const_mul (t ^ 2),
        intervalIntegral.integral_const_mul (t ^ 3)]
    refine (hdF.congr_of_eventuallyEq hev).congr_deriv ?_
    exact hcomb_int q hq hq_gt.le

private lemma stiffMatInt_eq_integral_max {n : ℕ} {r : ℝ → ℝ}
    (_hr : IntervalIntegrable r volume 0 1) {b : Fin n → ℝ}
    (hb : Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1) (j k : Fin n) :
    stiffMatInt r b j k = ∫ x in max (b j) (b k)..1, r x := by
  have hbj : b j ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by simpa using hb.strictMono (Fin.succ_pos j.castSucc),
     by simpa using hb.strictMono (Fin.castSucc_lt_last j.succ)⟩
  have hbk : b k ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨by simpa using hb.strictMono (Fin.succ_pos k.castSucc),
     by simpa using hb.strictMono (Fin.castSucc_lt_last k.succ)⟩
  have hm_ge : 0 ≤ max (b j) (b k) := le_max_of_le_left hbj.1.le
  have hm_le : max (b j) (b k) ≤ 1 := max_le hbj.2.le hbk.2.le
  rw [stiffMatInt_apply, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le hm_le, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo,
    ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae ?_
  have hae1 : ∀ᵐ x ∂volume, x ≠ b j := by rw [ae_iff]; simp
  have hae2 : ∀ᵐ x ∂volume, x ≠ b k := by rw [ae_iff]; simp
  filter_upwards [hae1, hae2] with x hxj hxk
  simp only [Set.indicator_apply, Set.mem_Ioo, heavisideInt_apply]
  split_ifs with hx01 hmx1 hmx2
  · rw [heaviside_of_pos (sub_pos.mpr ((le_max_left _ _).trans_lt hmx1.1)),
      heaviside_of_pos (sub_pos.mpr ((le_max_right _ _).trans_lt hmx1.1))]; ring
  · rcases le_max_iff.mp (not_lt.mp (fun h ↦ hmx1 ⟨h, hx01.2⟩)) with hle1 | hle2
    · rw [heaviside_of_neg (sub_neg.mpr (lt_of_le_of_ne hle1 hxj))]; ring
    · rw [heaviside_of_neg (sub_neg.mpr (lt_of_le_of_ne hle2 hxk))]; ring
  · exfalso; exact hx01 ⟨hm_ge.trans_lt hmx2.1, hmx2.2⟩
  · rfl

/-- Coordinate partial derivative `∂_{b_k} (∇_b F(c, b))_j = H_{22}(c, b)_{jk}`. -/
theorem hasDerivAt_gradB_coordB {n : ℕ} {a a' r₁ r₂ f : ℝ → ℝ}
    (_ha' : ContinuousOn a' (Set.Icc (0 : ℝ) 1))
    (hda : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt a (a' x) x)
    (hr₁ : ContinuousOn r₁ (Set.Icc (0 : ℝ) 1)) (hr₂ : ContinuousOn r₂ (Set.Icc (0 : ℝ) 1))
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (α β : ℝ) (c : Fin (n + 1) → ℝ) {b : Fin n → ℝ}
    (hb : Order.IsStrictIntervalSubdivision (mkKnotVec b) 0 1)
    (j k : Fin n) :
    HasDerivAt (fun t ↦ gradB a r₁ r₂ f α β c (Function.update b k t) j)
      (hessian22 a' r₁ r₂ f α c b j k) (b k) := by
  have hr₁_mem := continuousOn_memLp_top hr₁
  have hr₂_mem := continuousOn_memLp_top hr₂
  have hf_ii : IntervalIntegrable f volume 0 1 :=
    ii_Ioo ((continuousOn_memLp_top hf).integrable le_top)
  have hu0_mem : MemLp (FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c)) ⊤ μ₀ :=
    continuous_memLp_top (FreeKnotSpline.continuous_reluExpansion _ _)
  have hw_ii : IntervalIntegrable (hessianWeight r₁ r₂ α c b) volume 0 1 :=
    ii_congr_eq ((ii_val_mul hr₁_mem (memLp_top_pow hu0_mem 2)).const_mul 3 |>.add
      (ii_val_mul hr₂_mem (memLp_const 1)))
      (fun x ↦ by rw [hessianWeight_apply]; ring)
  by_cases hjk : j = k
  · subst hjk
    have hbk_Ioo : b j ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by simpa using hb.strictMono (Fin.succ_pos j.castSucc),
       by simpa using hb.strictMono (Fin.castSucc_lt_last j.succ)⟩
    have hxm : mkKnotVec b j.castSucc.castSucc < b j := by
      simpa [mkKnotVec_interior] using hb.strictMono (Fin.castSucc_lt_succ (i := j.castSucc))
    have hxp : b j < mkKnotVec b j.succ.succ := by
      simpa [← Fin.succ_castSucc, mkKnotVec_interior] using
        hb.strictMono (Fin.castSucc_lt_succ (i := j.succ))
    have h0_le : 0 ≤ mkKnotVec b j.castSucc.castSucc := by
      rw [← mkKnotVec_zero b]; exact hb.isIntervalSubdivision.monotone (Fin.zero_le _)
    have h_le1 : mkKnotVec b j.succ.succ ≤ 1 := by
      rw [← mkKnotVec_last b]; exact hb.isIntervalSubdivision.monotone (Fin.le_last _)
    have hd_f := hasDerivAt_integral_left_of_continuousOn hf_ii hbk_Ioo hf
    have hd_a := (hda (b j) hbk_Ioo).mul_const (interiorLeftRightSlope c j)
    let uMinus (x : ℝ) : ℝ := α + ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ i ≠ j.succ),
      c i * FreeKnotSpline.relu (x - mkKnotVec b i.castSucc)
    let uPlus (x : ℝ) : ℝ := uMinus x + c j.succ * x
    let u0 : ℝ → ℝ := FreeKnotSpline.reluExpansion (mkKnotVec b) (mkCoeffVec α c)
    have huMinus_cont : Continuous uMinus := by dsimp only [uMinus]; fun_prop
    have huPlus_cont : Continuous uPlus := huMinus_cont.add (continuous_const.mul continuous_id)
    have hu0_eq_plus : ∀ x : ℝ, b j ≤ x → u0 x = uPlus x - c j.succ * b j := fun x hx ↦ by
      have h := reluExpansion_update_ge α c b j hx; rwa [Function.update_eq_self] at h
    let p₀ (x : ℝ) : ℝ := r₁ x * (uPlus x) ^ 3 + r₂ x * uPlus x
    let p₁ (x : ℝ) : ℝ := -c j.succ * (3 * r₁ x * (uPlus x) ^ 2 + r₂ x)
    let p₂ (x : ℝ) : ℝ := 3 * (c j.succ) ^ 2 * r₁ x * uPlus x
    let p₃ (x : ℝ) : ℝ := -(c j.succ) ^ 3 * r₁ x
    have huPlus_mem := continuous_memLp_top huPlus_cont
    have hp₀_ii : IntervalIntegrable p₀ volume 0 1 :=
      (ii_val_mul hr₁_mem (memLp_top_pow huPlus_mem 3)).add (ii_val_mul hr₂_mem huPlus_mem)
    have hp₁_ii : IntervalIntegrable p₁ volume 0 1 :=
      ii_congr_eq ((((ii_val_mul hr₁_mem (memLp_top_pow huPlus_mem 2)).const_mul 3).add
        (ii_val_mul hr₂_mem (memLp_const 1))).const_mul (-c j.succ))
        (fun x ↦ by dsimp only [p₁]; ring)
    have hp₂_ii : IntervalIntegrable p₂ volume 0 1 :=
      ii_congr_eq ((ii_val_mul hr₁_mem huPlus_mem).const_mul (3 * (c j.succ) ^ 2))
        (fun x ↦ by dsimp only [p₂]; ring)
    have hp₃_ii : IntervalIntegrable p₃ volume 0 1 :=
      ii_congr_eq ((ii_val_mul hr₁_mem (memLp_const 1)).const_mul (-(c j.succ) ^ 3))
        (fun x ↦ by dsimp only [p₃]; ring)
    have hp₀_c : ContinuousOn p₀ (Set.Icc (0 : ℝ) 1) := by dsimp only [p₀]; fun_prop
    have hp₁_c : ContinuousOn p₁ (Set.Icc (0 : ℝ) 1) := by dsimp only [p₁]; fun_prop
    have hp₂_c : ContinuousOn p₂ (Set.Icc (0 : ℝ) 1) := by dsimp only [p₂]; fun_prop
    have hp₃_c : ContinuousOn p₃ (Set.Icc (0 : ℝ) 1) := by dsimp only [p₃]; fun_prop
    have hd_r := hasDerivAt_poly_integral_left hp₀_ii hp₁_ii hp₂_ii hp₃_ii hbk_Ioo
      hp₀_c hp₁_c hp₂_c hp₃_c
    have hev : (fun t ↦ ∫ x in (Function.update b j t j)..1,
          reactionHat r₁ r₂
            (FreeKnotSpline.reluExpansion (mkKnotVec (Function.update b j t))
              (mkCoeffVec α c)) x) =ᶠ[𝓝 (b j)]
        fun t ↦ (∫ x in t..1, p₀ x) + t * (∫ x in t..1, p₁ x) +
          t ^ 2 * (∫ x in t..1, p₂ x) + t ^ 3 * (∫ x in t..1, p₃ x) := by
      filter_upwards [Ioo_mem_nhds hxm hxp] with t ht
      have ht0 : 0 ≤ t := h0_le.trans ht.1.le; have ht1 : t ≤ 1 := ht.2.le.trans h_le1
      rw [Function.update_self]
      have hcongr : ∫ x in t..1,
            reactionHat r₁ r₂
              (FreeKnotSpline.reluExpansion (mkKnotVec (Function.update b j t))
                (mkCoeffVec α c)) x =
          ∫ x in t..1, (p₀ x + t * p₁ x + t ^ 2 * p₂ x + t ^ 3 * p₃ x) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [Set.uIcc_of_le ht1] at hx
        rw [reactionHat_def, reluExpansion_update_ge α c b j hx.1]
        dsimp only [p₀, p₁, p₂, p₃]; ring
      have ht_sub := Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le ht0 ht1)
      have h0 := hp₀_ii.mono_set ht_sub
      have h1 := (hp₁_ii.mono_set ht_sub).const_mul t
      have h2 := (hp₂_ii.mono_set ht_sub).const_mul (t ^ 2)
      have h3 := (hp₃_ii.mono_set ht_sub).const_mul (t ^ 3)
      rw [hcongr, intervalIntegral.integral_add ((h0.add h1).add h2) h3,
        intervalIntegral.integral_add (h0.add h1) h2, intervalIntegral.integral_add h0 h1,
        intervalIntegral.integral_const_mul t, intervalIntegral.integral_const_mul (t ^ 2),
        intervalIntegral.integral_const_mul (t ^ 3)]
    have hd_int_sub : HasDerivAt
        (fun t ↦ ∫ x in (Function.update b j t j)..1,
          (f x - reactionHat r₁ r₂
            (FreeKnotSpline.reluExpansion (mkKnotVec (Function.update b j t)) (mkCoeffVec α c)) x))
        (-f (b j) -
          (-(p₀ (b j) + b j * p₁ (b j) + (b j) ^ 2 * p₂ (b j) + (b j) ^ 3 * p₃ (b j)) +
            ((∫ x in (b j)..1, p₁ x) + 2 * b j * (∫ x in (b j)..1, p₂ x) +
              3 * (b j) ^ 2 * (∫ x in (b j)..1, p₃ x)))) (b j) := by
      refine (hd_f.sub (hd_r.congr_of_eventuallyEq hev)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hxm hxp] with t ht
      have ht0 : 0 ≤ t := h0_le.trans ht.1.le; have ht1 : t ≤ 1 := ht.2.le.trans h_le1
      simp only [Pi.sub_apply, Function.update_self]
      have ht_sub := Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le ht0 ht1)
      have h2 := ii_congr_Ioc_of_le
        (h := reactionHat r₁ r₂
          (FreeKnotSpline.reluExpansion (mkKnotVec (Function.update b j t)) (mkCoeffVec α c)))
        ht1
        ((((hp₀_ii.add (hp₁_ii.const_mul t)).add (hp₂_ii.const_mul (t ^ 2))).add
          (hp₃_ii.const_mul (t ^ 3))).mono_set ht_sub)
        (fun x hx ↦ by
          rw [reactionHat_def, reluExpansion_update_ge α c b j hx.1.le]
          dsimp only [p₀, p₁, p₂, p₃]; ring)
      rw [intervalIntegral.integral_sub (hf_ii.mono_set ht_sub) h2]
    have hd_q : HasDerivAt
        (fun t ↦ breakpointResidual a r₁ r₂ f α c (Function.update b j t) j + β)
        ((-f (b j) -
          (-(p₀ (b j) + b j * p₁ (b j) + (b j) ^ 2 * p₂ (b j) + (b j) ^ 3 * p₃ (b j)) +
            ((∫ x in (b j)..1, p₁ x) + 2 * b j * (∫ x in (b j)..1, p₂ x) +
              3 * (b j) ^ 2 * (∫ x in (b j)..1, p₃ x)))) -
          a' (b j) * interiorLeftRightSlope c j) (b j) := by
      refine ((hd_int_sub.sub hd_a).add_const β).congr_of_eventuallyEq ?_
      filter_upwards with t
      simp only [Pi.sub_apply, breakpointResidual_apply, Function.update_self]
    rw [show (fun t ↦ gradB a r₁ r₂ f α β c (Function.update b j t) j) =
        fun t ↦ c j.succ * (breakpointResidual a r₁ r₂ f α c (Function.update b j t) j + β) from
      funext fun t ↦ gradB_apply a r₁ r₂ f α β c (Function.update b j t) j]
    refine (hd_q.const_mul (c j.succ)).congr_deriv ?_
    have hp_val : p₀ (b j) + b j * p₁ (b j) + (b j) ^ 2 * p₂ (b j) + (b j) ^ 3 * p₃ (b j) =
        reactionHat r₁ r₂ u0 (b j) := by
      rw [reactionHat_def, hu0_eq_plus (b j) le_rfl]; dsimp only [p₀, p₁, p₂, p₃]; ring
    have hp_int : (∫ x in (b j)..1, p₁ x) + 2 * b j * (∫ x in (b j)..1, p₂ x) +
        3 * (b j) ^ 2 * (∫ x in (b j)..1, p₃ x) =
        -c j.succ * stiffMatInt (hessianWeight r₁ r₂ α c b) b j j := by
      rw [stiffMatInt_eq_integral_max hw_ii hb j j, max_self]
      have hbj_sub := Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hbk_Ioo.1.le hbk_Ioo.2.le)
      have h1 := hp₁_ii.mono_set hbj_sub
      have h2 := (hp₂_ii.mono_set hbj_sub).const_mul (2 * b j)
      have h3 := (hp₃_ii.mono_set hbj_sub).const_mul (3 * (b j) ^ 2)
      rw [← intervalIntegral.integral_const_mul (2 * b j),
        ← intervalIntegral.integral_const_mul (3 * (b j) ^ 2),
        ← intervalIntegral.integral_add h1 h2, ← intervalIntegral.integral_add (h1.add h2) h3,
        ← intervalIntegral.integral_const_mul (-c j.succ)]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hbk_Ioo.2.le] at hx
      have hu0x := hu0_eq_plus x hx.1; dsimp only [u0] at hu0x
      rw [hessianWeight_apply, hu0x]; dsimp only [p₁, p₂, p₃]; ring
    rw [hp_val, hp_int]
    simp only [hessian22_def, diagSensitivity_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.add_apply, mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    dsimp only [u0]; ring
  · have hbj_Ioo : b j ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by simpa using hb.strictMono (Fin.succ_pos j.castSucc),
       by simpa using hb.strictMono (Fin.castSucc_lt_last j.succ)⟩
    have hjbk : b j ≠ b k := fun h ↦ hjk (Fin.ext (by
      simpa using congrArg Fin.val (hb.strictMono.injective
        (a₁ := j.succ.castSucc) (a₂ := k.succ.castSucc) (by simpa using h))))
    have hd_r := hasDerivAt_integral_reaction_shift_weighted (w := fun _ ↦ (1 : ℝ)) hr₁ hr₂
      continuous_const α c hb k (Set.Ioo_subset_Icc_self hbj_Ioo) hjbk
    have hgradB_fn : (fun t ↦ gradB a r₁ r₂ f α β c (Function.update b k t) j) =
        fun t ↦ c j.succ * ((∫ x in (b j)..1, f x) -
          (∫ x in (b j)..1, 1 * reactionHat r₁ r₂
            (FreeKnotSpline.reluExpansion (mkKnotVec (Function.update b k t))
              (mkCoeffVec α c)) x) -
          a (b j) * interiorLeftRightSlope c j + β) := by
      ext t; rw [gradB_apply, breakpointResidual_apply, Function.update_of_ne hjk]
      have hbj_sub := Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hbj_Ioo.1.le hbj_Ioo.2.le)
      have hu_t_mem := continuous_memLp_top (FreeKnotSpline.continuous_reluExpansion
        (mkKnotVec (Function.update b k t)) (mkCoeffVec α c))
      have h2 := (ii_congr_eq ((ii_val_mul hr₁_mem (memLp_top_pow hu_t_mem 3)).add
        (ii_val_mul hr₂_mem hu_t_mem))
        (fun x ↦ (reactionHat_apply r₁ r₂ _ x).symm)).mono_set hbj_sub
      rw [intervalIntegral.integral_sub (hf_ii.mono_set hbj_sub) h2]; simp only [one_mul]
    rw [hgradB_fn]
    refine (((((hasDerivAt_const (b k) (∫ x in (b j)..1, f x)).sub hd_r).sub_const
      (a (b j) * interiorLeftRightSlope c j)).add_const β).const_mul (c j.succ)).congr_deriv ?_
    simp only [one_mul]; rw [← stiffMatInt_eq_integral_max hw_ii hb j k]
    simp only [hessian22_def, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.add_apply,
      mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hjk]
    ring

end Papers.arxiv_2610_17553
