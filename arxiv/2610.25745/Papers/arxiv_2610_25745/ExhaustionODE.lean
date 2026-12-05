module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuerong Bian, Xu Xu, "Combinatorial Calabi
   flows on infinitely triangulated surfaces", arXiv:2610.25745,
   https://arxiv.org/abs/2610.25745. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25745.Surface

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Finite-Ball ODE Existence, Diagonal Arzelà–Ascoli Limit, and $C^\infty$ Bootstrap

Provides the analytic exhaustion engine shared by both the Euclidean and hyperbolic combinatorial
Calabi flows:

1. `Papers.arxiv_2610_25745.exists_finite_ball_ode_solution`: one-shot Picard–Lindelöf
   existence and $C^\infty([0, T])$ regularity on finite vertex subsets `S : Finset V`, preserving
   the `a priori` bound `|u t i| ≤ M₁ * t ≤ δ₀ / 2`.
2. `Papers.arxiv_2610_25745.exists_diagonal_subseq_tendstoUniformly`: uniform $C^1$
   Arzelà–Ascoli compactness and Cantor diagonal extraction on countable vertex sets `V`, passing
   the derivative relation to the limit via the Fundamental Theorem of Calculus.
3. `Papers.arxiv_2610_25745.contDiffOn_infty_of_local_rhs`: coordinate-wise $C^\infty$
   bootstrap for infinite systems whose right-hand side at each vertex depends smoothly on
   finitely many coordinates.

## Source correspondence

Corresponds to the finite-exhaustion Picard–Lindelöf construction, $C^1([0, T])$ diagonal
Arzelà–Ascoli extraction, local-RHS limit passage, and $C^\infty_t$ regularity bootstrap in
the proofs of Theorem `thm:vxste`(a) and Theorem `thm:vxste`(b) of Yuerong Bian and Xu Xu,
*Combinatorial Calabi Flows on Infinitely Triangulated Surfaces* (`arXiv:2610.25745v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_25745

open Filter Metric Set Topology
open scoped ContDiff NNReal

section ExhaustionODESection

/-! ### 1. Mean-Value Lipschitz Bound and Finite-Ball Picard–Lindelöf Existence -/

/-- Mean value Lipschitz bound on a closed interval `[a, b]` from a bounded derivative within
`[a, b]`. -/
theorem lipschitz_on_Icc_of_hasDerivWithinAt_bound {a b C : ℝ} {f f' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hbound : ∀ t ∈ Icc a b, |f' t| ≤ C) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |f s - f t| ≤ C * |s - t| := by
  intro s hs t ht
  simpa [Real.norm_eq_abs] using
    (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
      (fun x hx ↦ by simpa [Real.norm_eq_abs] using hbound x hx) ht hs

/-- One-shot finite-dimensional Picard–Lindelöf existence and $C^\infty$ regularity on
`[0, T_target]` for the truncated system supported on a finite vertex set `S : Finset V` with
zero boundary data outside `S`. -/
theorem exists_finite_ball_ode_solution {V : Type*} (S : Finset V)
    {δ₀ T_target M₁ : ℝ} (hδ₀ : 0 < δ₀) (hT : 0 < T_target) (hM₁ : 0 ≤ M₁)
    (hMT : M₁ * T_target ≤ δ₀ / 2) (F : (V → ℝ) → V → ℝ)
    (hF_cd : ∀ w₀ ∈ Metric.ball (0 : S → ℝ) δ₀, ∀ i : S,
      ContDiffAt ℝ ((⊤ : ℕ∞) : ℕ∞ω)
        (fun w : S → ℝ ↦ F (Function.extend Subtype.val w 0) i.1) w₀)
    (hF_bound : ∀ w : S → ℝ, (∀ i : S, |w i| ≤ (3 / 4 : ℝ) * δ₀) →
      ∀ i : S, |F (Function.extend Subtype.val w 0) i.1| ≤ M₁) :
    ∃ u : ℝ → V → ℝ,
      (∀ i : V, ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ u t i) (Icc 0 T_target)) ∧
      (∀ i : V, u 0 i = 0) ∧
      (∀ t ∈ Icc 0 T_target, ∀ i : V, |u t i| ≤ M₁ * t) ∧
      (∀ i ∈ S, ∀ t ∈ Icc 0 T_target,
        HasDerivWithinAt (fun s ↦ u s i) (F (u t) i) (Icc 0 T_target) t) ∧
      (∀ i ∉ S, ∀ t : ℝ, u t i = 0) := by
  classical
  let G : (S → ℝ) → (S → ℝ) := fun w i ↦ F (Function.extend Subtype.val w 0) i.1
  let a : ℝ≥0 := ⟨(3 / 4 : ℝ) * δ₀, by positivity⟩
  let L : ℝ≥0 := ⟨M₁, hM₁⟩
  have ha_eq : (a : ℝ) = (3 / 4 : ℝ) * δ₀ := rfl
  have hL_eq : (L : ℝ) = M₁ := rfl
  have hsub_ball : Metric.closedBall (0 : S → ℝ) (a : ℝ) ⊆ Metric.ball (0 : S → ℝ) δ₀ := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hG_cd : ∀ w₀ ∈ Metric.ball (0 : S → ℝ) δ₀, ContDiffAt ℝ ((⊤ : ℕ∞) : ℕ∞ω) G w₀ :=
    fun w₀ hw₀ ↦ contDiffAt_pi.mpr (hF_cd w₀ hw₀)
  have hG_diff : ∀ w ∈ Metric.closedBall (0 : S → ℝ) (a : ℝ), DifferentiableAt ℝ G w :=
    fun w hw ↦ (hG_cd w (hsub_ball hw)).differentiableAt (by simp)
  have hG_fderiv_cont : ContinuousOn (fun w ↦ ‖fderiv ℝ G w‖₊)
      (Metric.closedBall (0 : S → ℝ) (a : ℝ)) := by
    intro w hw
    have hcont : ContinuousAt (fderiv ℝ G) w :=
      (hG_cd w (hsub_ball hw)).continuousAt_fderiv (by simp)
    exact (continuous_nnNorm.continuousAt.comp hcont).continuousWithinAt
  have hcomp : IsCompact (Metric.closedBall (0 : S → ℝ) (a : ℝ)) :=
    isCompact_closedBall (0 : S → ℝ) (a : ℝ)
  have hne : (Metric.closedBall (0 : S → ℝ) (a : ℝ)).Nonempty :=
    ⟨0, Metric.mem_closedBall_self a.2⟩
  obtain ⟨w_max, _, hw_max⟩ := hcomp.exists_isMaxOn hne hG_fderiv_cont
  let K : ℝ≥0 := ‖fderiv ℝ G w_max‖₊
  have hG_lip : LipschitzOnWith K G (Metric.closedBall (0 : S → ℝ) (a : ℝ)) :=
    (convex_closedBall (0 : S → ℝ) (a : ℝ)).lipschitzOnWith_of_nnNorm_fderiv_le hG_diff
      (fun w hw ↦ hw_max hw)
  have hG_bound : ∀ w ∈ Metric.closedBall (0 : S → ℝ) (a : ℝ), ‖G w‖ ≤ (L : ℝ) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    refine (pi_norm_le_iff_of_nonneg L.2).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs]
    refine hF_bound w (fun j ↦ ?_) i
    exact ((Real.norm_eq_abs (w j) ▸ norm_le_pi_norm w j).trans hw).trans_eq ha_eq
  let t₀ : Icc (0 : ℝ) T_target := ⟨0, left_mem_Icc.mpr hT.le⟩
  have hm : L * max (T_target - t₀) (t₀ - 0) ≤ a - 0 := by
    change (L : ℝ) * max (T_target - 0) (0 - 0) ≤ (a : ℝ) - 0
    rw [sub_zero, sub_zero, max_eq_left hT.le, sub_zero, hL_eq, ha_eq]
    linarith
  have hpl : IsPicardLindelof (fun _ ↦ G) t₀ 0 a 0 L K :=
    IsPicardLindelof.of_time_independent hG_bound hG_lip hm
  obtain ⟨β, hβ⟩ :=
    ODE.FunSpace.exists_isFixedPt_next hpl (Metric.mem_closedBall_self (0 : ℝ≥0).2)
  let α : ℝ → (S → ℝ) := β.compProj
  have hα0 : α 0 = 0 := by
    change β.compProj (t₀ : ℝ) = 0
    rw [ODE.FunSpace.compProj_val, ← hβ, ODE.FunSpace.next_apply₀]
  have hα_deriv : ∀ t ∈ Icc 0 T_target, HasDerivWithinAt α (G (α t)) (Icc 0 T_target) t := by
    intro t ht
    refine (ODE.hasDerivWithinAt_picard_Icc t₀.2 hpl.continuousOn_uncurry
      β.continuous_compProj.continuousOn
      (fun _ _ ↦ β.compProj_mem_closedBall hpl.mul_max_le) 0 ht).congr_of_mem
      (fun t' ht' ↦ ?_) ht
    change ODE.FunSpace.compProj β t' =
      ODE.picard (fun _ ↦ G) (t₀ : ℝ) 0 (ODE.FunSpace.compProj β) t'
    nth_rw 1 [← hβ]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]
  have hα_norm : ∀ t ∈ Icc 0 T_target, ‖α t‖ ≤ M₁ * t := by
    intro t ht
    have hdist : dist (α t) (α 0) ≤ (L : ℝ) * dist (⟨t, ht⟩ : Icc 0 T_target) t₀ := by
      have h1 : α t = β ⟨t, ht⟩ := ODE.FunSpace.compProj_of_mem ht
      have h2 : α 0 = β t₀ := by
        change β.compProj (t₀ : ℝ) = β t₀
        exact ODE.FunSpace.compProj_val
      rw [h1, h2]
      exact β.lipschitzWith.dist_le_mul ⟨t, ht⟩ t₀
    rw [hα0, dist_zero_right, Subtype.dist_eq, Real.dist_eq] at hdist
    change ‖α t‖ ≤ M₁ * |t - 0| at hdist
    rwa [sub_zero, abs_of_nonneg ht.1] at hdist
  have hG_cdOn : ContDiffOn ℝ (⊤ : ℕ∞) G (Metric.ball (0 : S → ℝ) δ₀) :=
    fun w hw ↦ (hG_cd w hw).contDiffWithinAt
  have hα_cd : ContDiffOn ℝ (⊤ : ℕ∞) α (Icc 0 T_target) := by
    refine ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt
      (u := Metric.ball (0 : S → ℝ) δ₀) ?_ hα_deriv (fun t ht ↦ ?_)
    · exact hG_cdOn.comp contDiff_snd.contDiffOn mapsTo_snd_prod
    · rw [Metric.mem_ball, dist_zero_right]
      exact (hα_norm t ht).trans_lt (by nlinarith [ht.2])
  let u : ℝ → V → ℝ := fun t ↦ Function.extend Subtype.val (α t) 0
  have hu_mem : ∀ (i : V) (hi : i ∈ S) (t : ℝ), u t i = α t ⟨i, hi⟩ :=
    fun i hi t ↦ Subtype.val_injective.extend_apply (α t) 0 ⟨i, hi⟩
  have hu_nmem : ∀ (i : V), i ∉ S → ∀ t : ℝ, u t i = 0 := by
    intro i hi t
    refine Function.extend_apply' (f := Subtype.val) (α t) 0 i ?_
    rintro ⟨⟨j, hj⟩, rfl⟩
    exact hi hj
  refine ⟨u, fun i ↦ ?_, fun i ↦ ?_, fun t ht i ↦ ?_, fun i hi t ht ↦ ?_, hu_nmem⟩
  · by_cases hi : i ∈ S
    · have heq : (fun t ↦ u t i) = fun t ↦ α t ⟨i, hi⟩ := funext fun t ↦ hu_mem i hi t
      rw [heq]
      exact (contDiff_apply ℝ (fun _ : S ↦ ℝ) ⟨i, hi⟩).comp_contDiffOn hα_cd
    · have heq : (fun t ↦ u t i) = fun _ ↦ (0 : ℝ) := funext fun t ↦ hu_nmem i hi t
      rw [heq]
      exact contDiffOn_const
  · by_cases hi : i ∈ S
    · rw [hu_mem i hi 0, hα0]; rfl
    · exact hu_nmem i hi 0
  · by_cases hi : i ∈ S
    · rw [hu_mem i hi t, ← Real.norm_eq_abs]
      exact (norm_le_pi_norm (α t) ⟨i, hi⟩).trans (hα_norm t ht)
    · rw [hu_nmem i hi t, abs_zero]
      exact mul_nonneg hM₁ ht.1
  · have heq : (fun s ↦ u s i) = fun s ↦ α s ⟨i, hi⟩ := funext fun s ↦ hu_mem i hi s
    rw [heq]
    have hproj : HasDerivWithinAt (fun s ↦ α s ⟨i, hi⟩) (G (α t) ⟨i, hi⟩) (Icc 0 T_target) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) ⟨i, hi⟩
        ).hasFDerivAt.comp_hasDerivWithinAt t (hα_deriv t ht)
    simpa [G, u] using hproj

/-! ### 2. Arzelà–Ascoli and Cantor Diagonal Subsequence Extraction -/

/-- Uniform convergence on a set preserves pointwise constant values. -/
theorem eq_of_tendstoUniformlyOn_apply {α β : Type*} [UniformSpace β] [T2Space β]
    {F : ℕ → α → β} {g : α → β} {s : Set α} {t : α} {c : β}
    (hunif : TendstoUniformlyOn F g Filter.atTop s) (ht : t ∈ s) (hc : ∀ n, F n t = c) :
    g t = c :=
  tendsto_nhds_unique (hunif.tendsto_at ht) (tendsto_const_nhds.congr (fun n ↦ (hc n).symm))

/-- Single-coordinate Arzelà–Ascoli extraction in `C([0, T_end], ℝ × ℝ)` along an arbitrary
subsequence `ψ : ℕ → ℕ`. -/
private theorem exists_subseq_tendstoUniformlyOn_pair {T_end M₀ M₁ M₂ : ℝ}
    (u_seq du_seq : ℕ → ℝ → ℝ) (ψ : ℕ → ℕ)
    (hu_bound : ∀ n, ∀ t ∈ Icc 0 T_end, |u_seq n t| ≤ M₀)
    (hu_lip : ∀ n, ∀ s ∈ Icc 0 T_end, ∀ t ∈ Icc 0 T_end, |u_seq n s - u_seq n t| ≤ M₁ * |s - t|)
    (hdu_bound : ∀ n, ∀ t ∈ Icc 0 T_end, |du_seq n t| ≤ M₁)
    (hdu_lip : ∀ n, ∀ s ∈ Icc 0 T_end, ∀ t ∈ Icc 0 T_end,
      |du_seq n s - du_seq n t| ≤ M₂ * |s - t|) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∃ f g : ℝ → ℝ,
      TendstoUniformlyOn (fun m t ↦ u_seq (ψ (χ m)) t) f Filter.atTop (Icc 0 T_end) ∧
      TendstoUniformlyOn (fun m t ↦ du_seq (ψ (χ m)) t) g Filter.atTop (Icc 0 T_end) := by
  let I : Type := Icc (0 : ℝ) T_end
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let L_pair : ℝ≥0 := ⟨max (max M₁ M₂) 0, le_max_right _ _⟩
  have hpair_lip : ∀ m : ℕ,
      LipschitzWith L_pair (fun t : I ↦ (u_seq (ψ m) t.1, du_seq (ψ m) t.1)) := by
    intro m
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, Subtype.dist_eq, Real.dist_eq]
    have h1 := (hu_lip (ψ m) s.1 s.2 t.1 t.2).trans
      (mul_le_mul_of_nonneg_right ((le_max_left M₁ M₂).trans (le_max_left _ 0)) (abs_nonneg _))
    have h2 := (hdu_lip (ψ m) s.1 s.2 t.1 t.2).trans
      (mul_le_mul_of_nonneg_right ((le_max_right M₁ M₂).trans (le_max_left _ 0)) (abs_nonneg _))
    exact max_le h1 h2
  let pair : ℕ → C(I, ℝ × ℝ) :=
    fun m ↦ ⟨fun t : I ↦ (u_seq (ψ m) t.1, du_seq (ψ m) t.1), (hpair_lip m).continuous⟩
  have hpair_equi : Equicontinuous fun m ↦ ⇑(pair m) :=
    (LipschitzWith.uniformEquicontinuous _ L_pair hpair_lip).equicontinuous
  have hcomp_range : IsCompact (closure (Set.range pair)) := by
    refine ArzelaAscoli.isCompact_closure_range_of_equicontinuous hpair_equi fun t ↦ ?_
    refine ⟨Icc (-M₀) M₀ ×ˢ Icc (-M₁) M₁, isCompact_Icc.prod isCompact_Icc, fun m ↦ ?_⟩
    exact ⟨abs_le.mp (hu_bound (ψ m) t.1 t.2), abs_le.mp (hdu_bound (ψ m) t.1 t.2)⟩
  obtain ⟨g_lim, -, χ, hχ, hlim⟩ :=
    hcomp_range.tendsto_subseq (fun m ↦ subset_closure (mem_range_self m))
  have hunif : TendstoUniformly (fun m t ↦ pair (χ m) t) g_lim Filter.atTop :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mp hlim
  let f : ℝ → ℝ := fun t ↦ if ht : t ∈ Icc 0 T_end then (g_lim ⟨t, ht⟩).1 else 0
  let g : ℝ → ℝ := fun t ↦ if ht : t ∈ Icc 0 T_end then (g_lim ⟨t, ht⟩).2 else 0
  refine ⟨χ, hχ, f, g, ?_, ?_⟩
  · rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    have heq : f ∘ (Subtype.val : I → ℝ) = fun t : I ↦ (g_lim t).1 := by
      ext t
      dsimp [f]
      split_ifs with h
      · rfl
      · exact (h t.2).elim
    rw [heq]
    exact uniformContinuous_fst.comp_tendstoUniformly hunif
  · rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    have heq : g ∘ (Subtype.val : I → ℝ) = fun t : I ↦ (g_lim t).2 := by
      ext t
      dsimp [g]
      split_ifs with h
      · rfl
      · exact (h t.2).elim
    rw [heq]
    exact uniformContinuous_snd.comp_tendstoUniformly hunif

/-- Arzelà–Ascoli compactness and Cantor diagonal subsequence extraction for a countable family of
$C^1$ curves with uniform bounds on `u_seq`, `du_seq`, and the Lipschitz modulus of `du_seq` on
`[0, T_end]`. -/
theorem exists_diagonal_subseq_tendstoUniformly {V : Type*} [Countable V]
    {T_end M₀ M₁ M₂ : ℝ} (hT : 0 ≤ T_end) (u_seq du_seq : ℕ → ℝ → V → ℝ)
    (hu_bound : ∀ n i, ∀ t ∈ Icc 0 T_end, |u_seq n t i| ≤ M₀)
    (hderiv : ∀ n i, ∀ t ∈ Icc 0 T_end,
      HasDerivWithinAt (fun s ↦ u_seq n s i) (du_seq n t i) (Icc 0 T_end) t)
    (hdu_bound : ∀ n i, ∀ t ∈ Icc 0 T_end, |du_seq n t i| ≤ M₁)
    (hdu_lip : ∀ n i, ∀ s ∈ Icc 0 T_end, ∀ t ∈ Icc 0 T_end,
      |du_seq n s i - du_seq n t i| ≤ M₂ * |s - t|) :
    ∃ (φ : ℕ → ℕ) (u_lim du_lim : ℝ → V → ℝ),
      StrictMono φ ∧
      (∀ i : V, TendstoUniformlyOn (fun n t ↦ u_seq (φ n) t i)
        (fun t ↦ u_lim t i) Filter.atTop (Icc 0 T_end)) ∧
      (∀ i : V, TendstoUniformlyOn (fun n t ↦ du_seq (φ n) t i)
        (fun t ↦ du_lim t i) Filter.atTop (Icc 0 T_end)) ∧
      (∀ i : V, ∀ t ∈ Icc 0 T_end, |u_lim t i| ≤ M₀) ∧
      (∀ i : V, ∀ t ∈ Icc 0 T_end, |du_lim t i| ≤ M₁) ∧
      (∀ i : V, ∀ s ∈ Icc 0 T_end, ∀ t ∈ Icc 0 T_end,
        |du_lim s i - du_lim t i| ≤ M₂ * |s - t|) ∧
      (∀ i : V, ∀ t ∈ Icc 0 T_end,
        HasDerivWithinAt (fun s ↦ u_lim s i) (du_lim t i) (Icc 0 T_end) t) := by
  by_cases hV : Nonempty V
  · obtain ⟨e, he⟩ := exists_surjective_nat V
    have hu_lip : ∀ i n, ∀ s ∈ Icc 0 T_end, ∀ t ∈ Icc 0 T_end,
        |u_seq n s i - u_seq n t i| ≤ M₁ * |s - t| :=
      fun i n ↦ lipschitz_on_Icc_of_hasDerivWithinAt_bound (hderiv n i) (hdu_bound n i)
    have step : ∀ (i : V) (ψ : ℕ → ℕ), ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∃ f g : ℝ → ℝ,
        TendstoUniformlyOn (fun m t ↦ u_seq (ψ (χ m)) t i) f Filter.atTop (Icc 0 T_end) ∧
        TendstoUniformlyOn (fun m t ↦ du_seq (ψ (χ m)) t i) g Filter.atTop (Icc 0 T_end) :=
      fun i ψ ↦ exists_subseq_tendstoUniformlyOn_pair (fun n t ↦ u_seq n t i)
        (fun n t ↦ du_seq n t i) ψ (fun n ↦ hu_bound n i) (hu_lip i)
        (fun n ↦ hdu_bound n i) (fun n ↦ hdu_lip n i)
    let diagStep : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} :=
      Nat.rec ⟨id, strictMono_id⟩ fun k prev ↦
        ⟨prev.1 ∘ (step (e k) prev.1).choose,
          prev.2.comp (step (e k) prev.1).choose_spec.1⟩
    let ψ : ℕ → ℕ → ℕ := fun k ↦ (diagStep k).1
    have hψ_strict : ∀ k, StrictMono (ψ k) := fun k ↦ (diagStep k).2
    let χ : ℕ → ℕ → ℕ := fun k ↦ (step (e k) (ψ k)).choose
    have hχ_strict : ∀ k, StrictMono (χ k) := fun k ↦ (step (e k) (ψ k)).choose_spec.1
    have hψ_succ : ∀ k n, ψ (k + 1) n = ψ k (χ k n) := fun _ _ ↦ rfl
    let φ : ℕ → ℕ := fun n ↦ ψ n n
    have hφ_strict : StrictMono φ := by
      refine strictMono_nat_of_lt_succ fun n ↦ ?_
      change ψ n n < ψ (n + 1) (n + 1)
      rw [hψ_succ n (n + 1)]
      exact hψ_strict n (lt_of_lt_of_le (Nat.lt_succ_self n) ((hχ_strict n).id_le (n + 1)))
    have htail : ∀ d a m : ℕ, ∃ j : ℕ, m ≤ j ∧ ψ (a + d) m = ψ a j := by
      intro d
      induction d with
      | zero => exact fun a m ↦ ⟨m, le_rfl, rfl⟩
      | succ d ih =>
        intro a m
        rw [← Nat.add_assoc, hψ_succ (a + d) m]
        obtain ⟨j, hj1, hj2⟩ := ih a (χ (a + d) m)
        exact ⟨j, ((hχ_strict (a + d)).id_le m).trans hj1, hj2⟩
    have hdiag_conv : ∀ i : V, ∃ f g : ℝ → ℝ,
        TendstoUniformlyOn (fun n t ↦ u_seq (φ n) t i) f Filter.atTop (Icc 0 T_end) ∧
        TendstoUniformlyOn (fun n t ↦ du_seq (φ n) t i) g Filter.atTop (Icc 0 T_end) := by
      intro i
      obtain ⟨k, rfl⟩ := he i
      obtain ⟨_, f, g, hf, hg⟩ := (step (e k) (ψ k)).choose_spec
      refine ⟨f, g, ?_, ?_⟩
      · rw [Metric.tendstoUniformlyOn_iff] at hf ⊢
        intro ε hε
        obtain ⟨N, hN⟩ := eventually_atTop.mp (hf ε hε)
        refine eventually_atTop.mpr ⟨max (k + 1) N, fun n hn t ht ↦ ?_⟩
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ((le_max_left (k + 1) N).trans hn)
        have hφn : ∃ j ≥ n, φ n = ψ (k + 1) j := by
          obtain ⟨j, hj1, hj2⟩ := htail d (k + 1) n
          exact ⟨j, hj1, by simpa [φ, ← hd] using hj2⟩
        obtain ⟨j, hjn, hjeq⟩ := hφn
        rw [hjeq]
        exact hN j ((le_max_right (k + 1) N).trans (hn.trans hjn)) t ht
      · rw [Metric.tendstoUniformlyOn_iff] at hg ⊢
        intro ε hε
        obtain ⟨N, hN⟩ := eventually_atTop.mp (hg ε hε)
        refine eventually_atTop.mpr ⟨max (k + 1) N, fun n hn t ht ↦ ?_⟩
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ((le_max_left (k + 1) N).trans hn)
        have hφn : ∃ j ≥ n, φ n = ψ (k + 1) j := by
          obtain ⟨j, hj1, hj2⟩ := htail d (k + 1) n
          exact ⟨j, hj1, by simpa [φ, ← hd] using hj2⟩
        obtain ⟨j, hjn, hjeq⟩ := hφn
        rw [hjeq]
        exact hN j ((le_max_right (k + 1) N).trans (hn.trans hjn)) t ht
    let u_lim : ℝ → V → ℝ := fun t i ↦ (hdiag_conv i).choose t
    let du_lim : ℝ → V → ℝ := fun t i ↦ (hdiag_conv i).choose_spec.choose t
    have hu_unif : ∀ i : V,
        TendstoUniformlyOn (fun n t ↦ u_seq (φ n) t i)
          (fun t ↦ u_lim t i) Filter.atTop (Icc 0 T_end) :=
      fun i ↦ (hdiag_conv i).choose_spec.choose_spec.1
    have hdu_unif : ∀ i : V,
        TendstoUniformlyOn (fun n t ↦ du_seq (φ n) t i)
          (fun t ↦ du_lim t i) Filter.atTop (Icc 0 T_end) :=
      fun i ↦ (hdiag_conv i).choose_spec.choose_spec.2
    have hu_lim_bound : ∀ i : V, ∀ t ∈ Icc 0 T_end, |u_lim t i| ≤ M₀ := by
      intro i t ht
      have htend := (continuous_abs.tendsto (u_lim t i)).comp ((hu_unif i).tendsto_at ht)
      exact le_of_tendsto htend (Eventually.of_forall fun n ↦ hu_bound (φ n) i t ht)
    have hdu_lim_bound : ∀ i : V, ∀ t ∈ Icc 0 T_end, |du_lim t i| ≤ M₁ := by
      intro i t ht
      have htend := (continuous_abs.tendsto (du_lim t i)).comp ((hdu_unif i).tendsto_at ht)
      exact le_of_tendsto htend (Eventually.of_forall fun n ↦ hdu_bound (φ n) i t ht)
    have hdu_lim_lip : ∀ i : V, ∀ s ∈ Icc 0 T_end, ∀ t ∈ Icc 0 T_end,
        |du_lim s i - du_lim t i| ≤ M₂ * |s - t| := by
      intro i s hs t ht
      have htend := (continuous_abs.tendsto (du_lim s i - du_lim t i)).comp
        (((hdu_unif i).tendsto_at hs).sub ((hdu_unif i).tendsto_at ht))
      exact le_of_tendsto htend (Eventually.of_forall fun n ↦ hdu_lip (φ n) i s hs t ht)
    have h_lip_cont : ∀ (f : ℝ → ℝ) (s : Set ℝ),
        (∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ M₂ * |x - y|) → ContinuousOn f s := by
      intro f s hf
      refine Metric.continuousOn_iff.mpr fun t ht ε hε ↦
        ⟨ε / (max M₂ 0 + 1), div_pos hε (by positivity), fun x hx hxt ↦ ?_⟩
      rw [Real.dist_eq] at hxt ⊢
      calc |f x - f t| ≤ M₂ * |x - t| := hf x hx t ht
        _ ≤ max M₂ 0 * |x - t| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
        _ ≤ max M₂ 0 * (ε / (max M₂ 0 + 1)) :=
            mul_le_mul_of_nonneg_left hxt.le (le_max_right _ _)
        _ < ε := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            nlinarith [le_max_right M₂ 0]
    have hdu_lim_cont : ∀ i : V, ContinuousOn (fun t ↦ du_lim t i) (Icc 0 T_end) := fun i ↦
      h_lip_cont _ _ (hdu_lim_lip i)
    have hlim_deriv : ∀ i : V, ∀ t ∈ Icc 0 T_end,
        HasDerivWithinAt (fun s ↦ u_lim s i) (du_lim t i) (Icc 0 T_end) t := by
      intro i t ht
      have hftc_lim : ∀ s ∈ Icc 0 T_end,
          u_lim s i = u_lim 0 i + ∫ τ in (0 : ℝ)..s, du_lim τ i := by
        intro s hs
        have hsub : uIcc (0 : ℝ) s ⊆ Icc 0 T_end := uIcc_subset_Icc (left_mem_Icc.mpr hT) hs
        have hdu_cont : ∀ n : ℕ, ContinuousOn (fun τ ↦ du_seq (φ n) τ i) (uIcc 0 s) :=
          fun n ↦ h_lip_cont _ _ fun a ha b hb ↦ hdu_lip (φ n) i a (hsub ha) b (hsub hb)
        have hint_n : ∀ n : ℕ,
            ∫ τ in (0 : ℝ)..s, du_seq (φ n) τ i = u_seq (φ n) s i - u_seq (φ n) 0 i := by
          intro n
          refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs.1
            ((HasDerivWithinAt.continuousOn (hderiv (φ n) i)).mono
              (Icc_subset_Icc le_rfl hs.2))
            (fun τ hτ ↦ ?_) (hdu_cont n).intervalIntegrable
          exact ((hderiv (φ n) i τ ⟨hτ.1.le, hτ.2.le.trans hs.2⟩).hasDerivAt
            (Icc_mem_nhds hτ.1 (hτ.2.trans_le hs.2))).hasDerivWithinAt
        have hLHS : Filter.Tendsto (fun n ↦ ∫ τ in (0 : ℝ)..s, du_seq (φ n) τ i) Filter.atTop
            (𝓝 (∫ τ in (0 : ℝ)..s, du_lim τ i)) :=
          ((hdu_unif i).mono hsub).tendsto_intervalIntegral_of_continuousOn
            (Eventually.of_forall hdu_cont)
        have hRHS : Filter.Tendsto (fun n ↦ u_seq (φ n) s i - u_seq (φ n) 0 i) Filter.atTop
            (𝓝 (u_lim s i - u_lim 0 i)) :=
          ((hu_unif i).tendsto_at hs).sub ((hu_unif i).tendsto_at (left_mem_Icc.mpr hT))
        have heq_int : ∫ τ in (0 : ℝ)..s, du_lim τ i = u_lim s i - u_lim 0 i :=
          tendsto_nhds_unique (hLHS.congr fun n ↦ hint_n n) hRHS
        linarith
      have : Fact (t ∈ Icc 0 T_end) := ⟨ht⟩
      have hderiv_int : HasDerivWithinAt (fun s ↦ u_lim 0 i + ∫ τ in (0 : ℝ)..s, du_lim τ i)
          (du_lim t i) (Icc 0 T_end) t := by
        refine HasDerivWithinAt.const_add (u_lim 0 i) ?_
        exact intervalIntegral.integral_hasDerivWithinAt_right
          ((hdu_lim_cont i).mono (uIcc_subset_Icc (left_mem_Icc.mpr hT) ht)).intervalIntegrable
          ((hdu_lim_cont i).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
          (hdu_lim_cont i t ht)
      exact hderiv_int.congr hftc_lim (hftc_lim t ht)
    exact ⟨φ, u_lim, du_lim, hφ_strict, hu_unif, hdu_unif, hu_lim_bound, hdu_lim_bound,
      hdu_lim_lip, hlim_deriv⟩
  · refine ⟨id, fun _ _ ↦ 0, fun _ _ ↦ 0, strictMono_id, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals exact fun i ↦ (hV ⟨i⟩).elim

/-- Passes a finite-stencil continuous right-hand side `F` to the pointwise limit along a
subsequence `φ`. -/
theorem limit_eq_local_rhs {V : Type*} {F : (V → ℝ) → V → ℝ}
    {u_seq du_seq : ℕ → ℝ → V → ℝ} {u_lim du_lim : ℝ → V → ℝ} {φ : ℕ → ℕ}
    {t : ℝ} {i : V} (S : Finset V)
    (hlocal : ∀ w₁ w₂ : V → ℝ, (∀ j ∈ S, w₁ j = w₂ j) → F w₁ i = F w₂ i)
    (hcont : ContinuousAt
      (fun w : S → ℝ ↦ F (Function.extend Subtype.val w 0) i) (fun j : S ↦ u_lim t j.1))
    (hevent : ∀ᶠ n in Filter.atTop, du_seq (φ n) t i = F (u_seq (φ n) t) i)
    (hu_conv : ∀ j ∈ S,
      Filter.Tendsto (fun n ↦ u_seq (φ n) t j) Filter.atTop (𝓝 (u_lim t j)))
    (hdu_conv : Filter.Tendsto (fun n ↦ du_seq (φ n) t i) Filter.atTop (𝓝 (du_lim t i))) :
    du_lim t i = F (u_lim t) i := by
  have hu_pi : Filter.Tendsto (fun n (j : S) ↦ u_seq (φ n) t j.1) Filter.atTop
      (𝓝 (fun j : S ↦ u_lim t j.1)) :=
    tendsto_pi_nhds.mpr fun j ↦ hu_conv j.1 j.2
  have hF_conv : Filter.Tendsto
      (fun n ↦ F (Function.extend Subtype.val (fun j : S ↦ u_seq (φ n) t j.1) 0) i)
      Filter.atTop (𝓝 (F (Function.extend Subtype.val (fun j : S ↦ u_lim t j.1) 0) i)) :=
    hcont.tendsto.comp hu_pi
  have hF_eq : ∀ u : V → ℝ,
      F (Function.extend Subtype.val (fun j : S ↦ u j.1) 0) i = F u i := fun u ↦
    hlocal _ u fun j hj ↦ Subtype.val_injective.extend_apply (fun k : S ↦ u k.1) 0 ⟨j, hj⟩
  simp_rw [hF_eq] at hF_conv
  exact tendsto_nhds_unique (hdu_conv.congr' hevent) hF_conv

/-! ### 3. Coordinate-Wise $C^\infty$ Bootstrap -/

/-- If `u : ℝ → V → ℝ` solves `du_i/dt = F(u)_i` on `[0, T_end]` and for each vertex `i`, `F(·)_i`
depends smoothly on finitely many coordinates `S_i`, then every coordinate `t ↦ u t i` is
`C^\infty` on `[0, T_end]`. -/
theorem contDiffOn_infty_of_local_rhs {V : Type*} {T_end : ℝ} (hT : 0 ≤ T_end)
    (F : (V → ℝ) → V → ℝ) (u : ℝ → V → ℝ)
    (hderiv : ∀ i : V, ∀ t ∈ Icc 0 T_end,
      HasDerivWithinAt (fun s ↦ u s i) (F (u t) i) (Icc 0 T_end) t)
    (hlocal : ∀ i : V, ∃ S : Finset V,
      (∀ w₁ w₂ : V → ℝ, (∀ j ∈ S, w₁ j = w₂ j) → F w₁ i = F w₂ i) ∧
      ∀ t ∈ Icc 0 T_end, ContDiffAt ℝ ((⊤ : ℕ∞) : ℕ∞ω)
        (fun w : S → ℝ ↦ F (Function.extend Subtype.val w 0) i) (fun j : S ↦ u t j.1)) :
    ∀ i : V, ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ u t i) (Icc 0 T_end) := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · intro i t ht
    rw [Icc_self] at ht ⊢
    rw [eq_of_mem_singleton ht]
    exact contDiffWithinAt_singleton
  · have hU : UniqueDiffOn ℝ (Icc 0 T_end) := uniqueDiffOn_Icc hT_pos
    have hk : ∀ k : ℕ, ∀ i : V, ContDiffOn ℝ k (fun t ↦ u t i) (Icc 0 T_end) := by
      intro k
      induction k with
      | zero =>
        intro i
        exact contDiffOn_zero.mpr (HasDerivWithinAt.continuousOn (hderiv i))
      | succ k ih =>
        intro i
        rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_derivWithin hU]
        refine ⟨fun t ht ↦ (hderiv i t ht).differentiableWithinAt,
          fun h ↦ absurd h (WithTop.coe_ne_top), ?_⟩
        obtain ⟨S, hloc, hsmooth⟩ := hlocal i
        let g : (S → ℝ) → ℝ := fun w ↦ F (Function.extend Subtype.val w 0) i
        let proj : ℝ → (S → ℝ) := fun t j ↦ u t j.1
        have hproj_cd : ContDiffOn ℝ k proj (Icc 0 T_end) :=
          contDiffOn_pi.mpr fun j ↦ ih j.1
        have hg_comp : ContDiffOn ℝ k (g ∘ proj) (Icc 0 T_end) := by
          intro t ht
          have hgk : ContDiffAt ℝ k g (proj t) :=
            (hsmooth t ht).of_le (WithTop.coe_le_coe.mpr le_top)
          exact hgk.contDiffWithinAt.comp t (hproj_cd t ht) (fun _ _ ↦ mem_univ _)
        have hgp_eq : g ∘ proj = fun t ↦ F (u t) i := by
          ext t
          exact hloc _ (u t) fun j hj ↦
            Subtype.val_injective.extend_apply (proj t) 0 ⟨j, hj⟩
        rw [hgp_eq] at hg_comp
        refine hg_comp.congr fun t ht ↦ ?_
        exact (hderiv i t ht).derivWithin (hU.uniqueDiffWithinAt ht)
    intro i
    exact contDiffOn_infty.mpr fun k ↦ hk k i

end ExhaustionODESection

end Papers.arxiv_2610_25745
