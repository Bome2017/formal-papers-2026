module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishad Shahmurov, "Vorticity-Response
   Blowup in Axisymmetric Models", arXiv:2604.09949, https://arxiv.org/abs/2604.09949. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_09949.LocalExistence
public import Papers.arxiv_2604_09949.ViscousConeDefs

import Papers.arxiv_2604_09949.LocalExistenceHelper
import Papers.arxiv_2604_09949.ViscousCone
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Smooth Two-Channel Cone Solutions, Shifting, and Gluing

Formalizes joint `C^\infty([0, T) \times \mathbb{R})` regularity, time-slice conversion,
cone invariance, local existence, time-shifting, uniqueness, and gluing for smooth viscous
two-channel solutions from Section 4 and Appendix A of Rishad Shahmurov, *"Vorticity-Response
Blowup in Axisymmetric Models"* (`arXiv:2604.09949`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_09949.IsSmoothTwoChannelSolutionOn`,
  `Papers.arxiv_2604_09949.IsSmoothViscousConeSolutionOn`: smooth classical two-channel and
  viscous-cone solution predicates on `[0, T)`.
* `Papers.arxiv_2604_09949.IsSmoothTwoChannelSolutionOn.isClassicalTwoChannelOn`,
  `Papers.arxiv_2604_09949.IsSmoothTwoChannelSolutionOn.isSmoothTwoChannelData_at`,
  `Papers.arxiv_2604_09949.IsSmoothTwoChannelSolutionOn.isInViscousCone`: restriction,
  slice data extraction, and cone invariance on `[0, T)`.
* `Papers.arxiv_2604_09949.exists_local_isSmoothTwoChannelSolutionOn`,
  `Papers.arxiv_2604_09949.isSmoothTwoChannelSolutionOn_shift`,
  `Papers.arxiv_2604_09949.eq_on_Ico_of_isSmoothTwoChannelSolutionOn`,
  `Papers.arxiv_2604_09949.isSmoothTwoChannelSolutionOn_glue`: local smooth existence,
  time-shifting, uniqueness, and gluing.

## Source correspondence

* Source: `arXiv:2604.09949` (`main.tex`), Section 4 (`lem:cone`, `thm:main`) and Appendix A
  (`prop:continue`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_09949

open Filter MeasureTheory Set Topology
open scoped Interval

section IcoSmoothness

private lemma hasDerivAt_time_of_cd {T : Set ℝ} (hT : IsOpen T) {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (T ×ˢ univ)) {t : ℝ} (ht : t ∈ T) (x : ℝ) :
    HasDerivAt (fun s ↦ f s x) (timeDeriv f t x) t := by
  rw [timeDeriv_def]
  exact (((hf.contDiffAt ((hT.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).differentiableAt
    one_ne_zero).comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).differentiableAt).hasDerivAt

/-- Spatial slice regularity `ContDiffAt ℝ m (f t) x` extracted from joint `ContDiffOn`
regularity on `T ×ˢ univ` for an open set `T`. -/
theorem contDiffAt_space_of_cd {T : Set ℝ} (hT : IsOpen T) {f : ℝ → ℝ → ℝ}
    {m : WithTop ℕ∞} (hf : ContDiffOn ℝ m (Function.uncurry f) (T ×ˢ univ))
    {t : ℝ} (ht : t ∈ T) (x : ℝ) : ContDiffAt ℝ m (f t) x :=
  (hf.contDiffAt ((hT.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).comp x
    (contDiffAt_const.prodMk contDiffAt_id)

private lemma contDiffOn_iteratedDeriv_space {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S)
    (hslice : ∀ p ∈ S, ∀ y, (p.1, y) ∈ S) {f : ℝ → ℝ → ℝ} {n k : ℕ}
    (hf : ContDiffOn ℝ ((n + k : ℕ) : WithTop ℕ∞) (Function.uncurry f) S) :
    ContDiffOn ℝ (k : WithTop ℕ∞) (Function.uncurry fun s y ↦ iteratedDeriv n (f s) y) S := by
  induction n generalizing k with
  | zero => simpa [Function.uncurry_def] using hf
  | succ n ih =>
    have ih' := ih (k := k + 1) (by
      rwa [show ((n + (k + 1) : ℕ) : WithTop ℕ∞) = ((n + 1 + k : ℕ) : _) by congr 1; omega])
    refine ((ih'.fderivWithin hS (by norm_cast)).clm_apply
      (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr fun p hp ↦ ?_
    have hd : HasDerivAt (fun y ↦ iteratedDeriv n (f p.1) y)
        (fderivWithin ℝ (Function.uncurry fun s y ↦ iteratedDeriv n (f s) y) S p (0, 1)) p.2 := by
      simpa [Function.comp_def] using (ih'.differentiableOn (by norm_cast) p hp
        ).hasFDerivWithinAt.comp_hasDerivAt p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2
        ).hasDerivAt (Eventually.of_forall (hslice p hp))
    rw [Function.uncurry_apply_pair, iteratedDeriv_succ, hd.deriv]

private lemma timeDeriv_iteratedDeriv_comm {T : Set ℝ} (hT : IsOpen T) {f : ℝ → ℝ → ℝ} {n : ℕ}
    (hf : ContDiffOn ℝ ((n + 2 : ℕ) : WithTop ℕ∞) (Function.uncurry f) (T ×ˢ univ))
    {t : ℝ} (ht : t ∈ T) (x : ℝ) :
    timeDeriv (fun s y ↦ iteratedDeriv n (f s) y) t x = iteratedDeriv n (timeDeriv f t) x := by
  induction n generalizing x with
  | zero => simp [timeDeriv_def]
  | succ n ih =>
    have hAt : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ iteratedDeriv n (f p.1) p.2) (t, x) :=
      (contDiffOn_iteratedDeriv_space (hT.uniqueDiffOn.prod uniqueDiffOn_univ)
        (fun _ hp y ↦ ⟨hp.1, mem_univ y⟩) (hf.of_le (by norm_cast; omega))).contDiffAt
        ((hT.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
    have hswap := timeDeriv_spaceDeriv_eq_spaceDeriv_timeDeriv
      (f := fun s y ↦ iteratedDeriv n (f s) y) hAt
    rw [spaceDeriv_def] at hswap
    rw [show timeDeriv (fun s y ↦ iteratedDeriv (n + 1) (f s) y) t x = timeDeriv
      (spaceDeriv (fun s y ↦ iteratedDeriv n (f s) y)) t x by
        simp only [timeDeriv_def, iteratedDeriv_succ, spaceDeriv_def],
      hswap, funext fun y ↦ ih (hf.of_le (by norm_cast; omega)) y, iteratedDeriv_succ]

private lemma contDiffOn_Ico_succ_of_hasPartials {δ : ℝ} {f Ft Fx : ℝ → ℝ → ℝ} {n : ℕ}
    (hc : ContinuousOn (Function.uncurry f) (Ico 0 δ ×ˢ univ))
    (hct : ContinuousOn (Function.uncurry Ft) (Ico 0 δ ×ˢ univ))
    (hdt : ∀ t ∈ Ioo 0 δ, ∀ x, HasDerivAt (fun s ↦ f s x) (Ft t x) t)
    (hdx : ∀ t ∈ Ico 0 δ, ∀ x, HasDerivAt (f t) (Fx t x) x)
    (hFt_cd : ContDiffOn ℝ n (Function.uncurry Ft) (Ico 0 δ ×ˢ univ))
    (hFx_cd : ContDiffOn ℝ n (Function.uncurry Fx) (Ico 0 δ ×ˢ univ)) :
    ContDiffOn ℝ (n + 1 : ℕ) (Function.uncurry f) (Ico 0 δ ×ˢ univ) := by
  let S : Set (ℝ × ℝ) := Ico 0 δ ×ˢ univ
  have hS_uniq : UniqueDiffOn ℝ S := (uniqueDiffOn_Ico 0 δ).prod uniqueDiffOn_univ
  have hFt_w : ∀ p ∈ S, HasDerivWithinAt (fun s ↦ f s p.2) (Ft p.1 p.2) (Ico 0 δ) p.1 := by
    intro p hp; have hδ := hp.1.1.trans_lt hp.1.2
    rcases hp.1.1.eq_or_lt with hp0 | hp_pos
    · rw [← hp0, hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
      obtain ⟨r, hr, hb⟩ := Metric.nhdsWithin_basis_ball.mem_iff.mp
        ((hct.comp (continuousOn_id.prodMk continuousOn_const) fun _ hs ↦ ⟨hs, mem_univ p.2⟩)
          0 ⟨le_rfl, hδ⟩ (Metric.ball_mem_nhds _ hε))
      refine ⟨min r δ, lt_min hr hδ, fun s hs hdist ↦ ?_⟩
      obtain ⟨c, hcm, hce⟩ := exists_hasDerivAt_eq_slope (fun τ ↦ f τ p.2) (fun τ ↦ Ft τ p.2)
        (hs.1.1.lt_of_ne (Ne.symm (mem_singleton_iff.not.mp hs.2)))
        (hc.comp (continuousOn_id.prodMk continuousOn_const)
          fun _ hτ ↦ ⟨⟨hτ.1, hτ.2.trans_lt hs.1.2⟩, mem_univ _⟩)
        fun τ hτ ↦ hdt τ ⟨hτ.1, hτ.2.trans hs.1.2⟩ p.2
      rw [slope_def_field, sub_zero, show (f s p.2 - f 0 p.2) / s = Ft c p.2 by
        simpa only [slope_def_field, sub_zero] using hce.symm]
      exact hb ⟨Metric.mem_ball.mpr (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hcm.1]
        exact hcm.2.trans ((abs_lt.mp (by simpa [Real.dist_eq] using hdist)).2.trans_le
          (min_le_left _ _))), ⟨hcm.1.le, hcm.2.trans hs.1.2⟩⟩
    · exact (hdt p.1 ⟨hp_pos, hp.1.2⟩ p.2).hasDerivWithinAt
  have hfd : ∀ p ∈ S, HasFDerivWithinAt (Function.uncurry f) (Ft p.1 p.2 •
      ContinuousLinearMap.fst ℝ ℝ ℝ + Fx p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) S p := by
    intro p hp; rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨r₁, hr₁, hb₁⟩ := Metric.nhdsWithin_basis_ball.mem_iff.mp
      (hFx_cd.continuousOn p hp (Metric.ball_mem_nhds _ hε2))
    obtain ⟨r₂, hr₂, hb₂⟩ := Metric.nhdsWithin_basis_ball.mem_iff.mp
      ((Asymptotics.isLittleO_iff.mp (hasDerivWithinAt_iff_isLittleO.mp (hFt_w p hp))) hε2)
    refine Metric.nhdsWithin_basis_ball.mem_iff.mpr ⟨min r₁ r₂, lt_min hr₁ hr₂, fun q hq ↦ ?_⟩
    have hqn : ‖q - p‖ < min r₁ r₂ := by simpa [dist_eq_norm] using hq.1
    have h1 := norm_fst_le (q - p); have h2 := norm_snd_le (q - p)
    have hp1 : ‖f q.1 p.2 - f p.1 p.2 - Ft p.1 p.2 * (q.1 - p.1)‖ ≤ (ε / 2) * ‖q - p‖ := by
      have h3 := hb₂ ⟨Metric.mem_ball.mpr (by
        rw [dist_eq_norm]; exact h1.trans_lt (hqn.trans_le (min_le_right _ _))), hq.2.1⟩
      dsimp only [mem_ofPred_eq] at h3; rw [smul_eq_mul, mul_comm (q.1 - p.1)] at h3
      exact h3.trans (mul_le_mul_of_nonneg_left h1 hε2.le)
    have hp2 : ‖f q.1 q.2 - f q.1 p.2 - Fx p.1 p.2 * (q.2 - p.2)‖ ≤ (ε / 2) * ‖q - p‖ := by
      let g : ℝ → ℝ := fun y ↦ f q.1 y - Fx p.1 p.2 * y
      have hdg : ∀ y ∈ uIcc p.2 q.2, HasDerivAt g (Fx q.1 y - Fx p.1 p.2) y := fun y _ ↦ by
        simpa [g] using (hdx q.1 hq.2.1 y).fun_sub ((hasDerivAt_id y).const_mul (Fx p.1 p.2))
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := g) (C := ε / 2)
        (fun y hy ↦ (hdg y hy).differentiableAt) (fun y hy ↦ by
          rw [(hdg y hy).deriv, ← dist_eq_norm]
          have hy_le : |y - p.2| ≤ ‖q - p‖ := (by
            rcases mem_uIcc.mp hy with ⟨_, _⟩ | ⟨_, _⟩ <;> rw [abs_le] <;> constructor <;>
              linarith [le_abs_self (q.2 - p.2), neg_abs_le (q.2 - p.2)] :
              |y - p.2| ≤ |q.2 - p.2|).trans (by simpa [Real.norm_eq_abs] using h2)
          exact (Metric.mem_ball.mp (hb₁ ⟨Metric.mem_ball.mpr (by
              rw [dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
                Real.norm_eq_abs, Real.norm_eq_abs]
              exact (max_le (by simpa [Real.norm_eq_abs] using h1) hy_le).trans_lt
                (hqn.trans_le (min_le_left _ _))),
            ⟨hq.2.1, mem_univ y⟩⟩) : dist (Function.uncurry Fx (q.1, y)) _ < _).le)
        (convex_uIcc p.2 q.2) left_mem_uIcc right_mem_uIcc
      rw [show g q.2 - g p.2 = f q.1 q.2 - f q.1 p.2 - Fx p.1 p.2 * (q.2 - p.2) by
        dsimp only [g]; ring] at hmvt
      exact hmvt.trans (mul_le_mul_of_nonneg_left h2 hε2.le)
    have hsp : Function.uncurry f q - Function.uncurry f p - ((Ft p.1 p.2 •
        ContinuousLinearMap.fst ℝ ℝ ℝ + Fx p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) (q - p)) =
        (f q.1 p.2 - f p.1 p.2 - Ft p.1 p.2 * (q.1 - p.1)) +
        (f q.1 q.2 - f q.1 p.2 - Fx p.1 p.2 * (q.2 - p.2)) := by
      change f q.1 q.2 - f p.1 p.2 - (Ft p.1 p.2 * (q.1 - p.1) + Fx p.1 p.2 * (q.2 - p.2)) = _
      ring
    dsimp only [mem_ofPred_eq]; rw [hsp]
    linarith [norm_add_le (f q.1 p.2 - f p.1 p.2 - Ft p.1 p.2 * (q.1 - p.1))
      (f q.1 q.2 - f q.1 p.2 - Fx p.1 p.2 * (q.2 - p.2))]
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderivWithin hS_uniq]
  exact ⟨fun p hp ↦ (hfd p hp).differentiableWithinAt, by simp,
    ((hFt_cd.smul contDiffOn_const).add (hFx_cd.smul contDiffOn_const)).congr
      fun p hp ↦ (hfd p hp).fderivWithin (hS_uniq p hp)⟩

private lemma continuousOn_Ico_iteratedDeriv_of_bdd {δ : ℝ} {f : ℝ → ℝ → ℝ}
    (hf_cd : ∀ t ∈ Ico 0 δ, ContDiff ℝ (⊤ : ℕ∞) (f t))
    (hf_cont : ContinuousOn (Function.uncurry f) (Ico 0 δ ×ˢ univ))
    (hf_bdd : ∀ k : ℕ, ∃ M : ℝ, ∀ t ∈ Ico 0 δ, ∀ x : ℝ, |iteratedDeriv k (f t) x| ≤ M) :
    ∀ k : ℕ, ContinuousOn (Function.uncurry fun t x ↦ iteratedDeriv k (f t) x)
      (Ico 0 δ ×ˢ univ) := by
  intro k; induction k with
  | zero => simpa [Function.uncurry_def, iteratedDeriv_zero] using hf_cont
  | succ k ih =>
    obtain ⟨M_raw, hM_raw⟩ := hf_bdd (k + 2); set M : ℝ := max M_raw 0
    let g := fun t x ↦ iteratedDeriv k (f t) x; let g' := fun t x ↦ iteratedDeriv (k + 1) (f t) x
    have hdiff_quot : ∀ {h : ℝ}, 0 < h → ∀ t ∈ Ico 0 δ, ∀ x : ℝ,
        |(g t (x + h) - g t x) / h - g' t x| ≤ M * h := fun {h} hh t ht x ↦ by
      have hcd : ContDiff ℝ ((k + 2 : ℕ) : ℕ∞) (f t) := (hf_cd t ht).of_le (by simp)
      have hd : ∀ j ≤ k + 1, ∀ y, HasDerivAt (fun z ↦ iteratedDeriv j (f t) z)
          (iteratedDeriv (j + 1) (f t) y) y := fun j _ y ↦
        ((hcd.differentiable_iteratedDeriv j (by norm_cast; omega)) y).hasDerivAt.congr_deriv
          (congrFun (iteratedDeriv_succ (f := f t)) y).symm
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (g t) (g' t) (by linarith : x < x + h)
        ((hcd.continuous_iteratedDeriv k (by norm_cast; omega)).continuousOn)
        fun y _ ↦ hd k (Nat.le_succ k) y
      rw [add_sub_cancel_left] at hslope
      have hm := Convex.norm_image_sub_le_of_norm_deriv_le (f := g' t) (C := M)
        (fun y _ ↦ (hd (k + 1) le_rfl y).differentiableAt) (fun y _ ↦ by
          rw [(hd (k + 1) le_rfl y).deriv, Real.norm_eq_abs]
          exact (hM_raw t ht y).trans (le_max_left _ _))
        (convex_Icc x (x + h)) (left_mem_Icc.mpr (by linarith)) (Ioo_subset_Icc_self hc)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hc.1)] at hm
      rw [← hslope]
      exact hm.trans (mul_le_mul_of_nonneg_left (by linarith [hc.2]) (le_max_right _ _))
    intro p hp; rw [Metric.continuousWithinAt_iff]; intro ε hε
    set h : ℝ := ε / (3 * (M + 1)); have hh : 0 < h := div_pos hε (by positivity)
    have hMh : M * h < ε / 3 := (mul_lt_mul_of_pos_right (by linarith : M < M + 1) hh).trans_eq
      (by have : (M + 1 : ℝ) ≠ 0 := by linarith [le_max_right M_raw 0]
          dsimp only [h]; field_simp)
    let Q : ℝ × ℝ → ℝ := fun q ↦ (g q.1 (q.2 + h) - g q.1 q.2) / h
    have hQ : ContinuousOn Q (Ico 0 δ ×ˢ univ) :=
      ((ih.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
        fun q (hq : q ∈ Ico 0 δ ×ˢ univ) ↦ ⟨hq.1, mem_univ _⟩).sub ih).div_const h
    obtain ⟨r, hr, hball⟩ := Metric.continuousWithinAt_iff.mp (hQ p hp) (ε / 3) (by positivity)
    refine ⟨r, hr, fun q hq hdist ↦ ?_⟩
    have hq_sub := hball hq hdist; rw [Real.dist_eq] at hq_sub ⊢
    have h1 := hdiff_quot hh q.1 hq.1 q.2; have h2 := hdiff_quot hh p.1 hp.1 p.2
    rw [abs_sub_comm] at h1; dsimp only [Function.uncurry_def]
    rw [show g' q.1 q.2 - g' p.1 p.2 = (g' q.1 q.2 - Q q) + (Q q - Q p) + (Q p - g' p.1 p.2) by
      ring]
    linarith [abs_add_le (g' q.1 q.2 - Q q) (Q q - Q p),
      abs_add_le ((g' q.1 q.2 - Q q) + (Q q - Q p)) (Q p - g' p.1 p.2)]

private lemma contDiffOn_Ico_intervalIntegral_zero {δ : ℝ} {m : ℕ} {g : ℝ → ℝ → ℝ}
    (hg : ContDiffOn ℝ m (Function.uncurry g) (Ico 0 δ ×ˢ univ)) :
    ContDiffOn ℝ m (fun p : ℝ × ℝ ↦ ∫ y in (0 : ℝ)..p.2, g p.1 y) (Ico 0 δ ×ˢ univ) := by
  let μ : Measure (Icc (0 : ℝ) 1) := Measure.comap Subtype.val volume
  have hμ : IsFiniteMeasure μ := ⟨by
    dsimp only [μ]; rw [Measure.comap_apply _ Subtype.val_injective
      (fun s hs ↦ measurableSet_Icc.subtype_image hs) _ MeasurableSet.univ, Subtype.coe_image_univ]
    exact measure_Icc_lt_top⟩
  let S : Set (ℝ × ℝ) := Ico 0 δ ×ˢ univ
  have hS_uniq : UniqueDiffOn ℝ S := (uniqueDiffOn_Ico 0 δ).prod uniqueDiffOn_univ
  have hG : ContDiffOn ℝ (m : ℕ∞) (fun q : (ℝ × ℝ) × ℝ ↦ g q.1.1 (q.1.2 * q.2)) (S ×ˢ univ) :=
    hg.comp ((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.comp contDiff_fst).mul contDiff_snd)).contDiffOn
      fun _ hq ↦ ⟨hq.1.1, mem_univ _⟩
  have hint := ((convex_Ico 0 δ).prod convex_univ).contDiffOn_integral_smul_of_contDiffOn (μ := μ)
    (g := fun _ : Icc (0 : ℝ) 1 ↦ (1 : ℝ)) (integrable_const (1 : ℝ)) continuous_subtype_val
    hS_uniq (hS_uniq.prod uniqueDiffOn_univ) hG fun _ hp _ ↦ ⟨hp, mem_univ _⟩
  exact (contDiffOn_snd.mul (hint.of_le (by simp))).congr fun p _ ↦ by
    have h1 := intervalIntegral.smul_integral_comp_mul_left
      (f := g p.1) (a := (0 : ℝ)) (b := 1) p.2
    rw [mul_zero, mul_one, smul_eq_mul, intervalIntegral.integral_of_le zero_le_one,
      ← integral_Icc_eq_integral_Ioc, ← integral_subtype_comap measurableSet_Icc] at h1
    simpa only [one_smul, μ] using h1.symm

private lemma contDiffOn_Ico_of_local_twoChannel {ν δ : ℝ} {aPos aNeg V : ℝ → ℝ → ℝ}
    {aPos₀ aNeg₀ : ℝ → ℝ} (hPDE : IsTwoChannelModel ν (Ioo 0 δ) aPos aNeg V)
    (hp0 : aPos 0 = aPos₀) (hn0 : aNeg 0 = aNeg₀) (hData : IsSmoothTwoChannelData aPos₀ aNeg₀)
    (hp_cont : ContinuousOn (Function.uncurry aPos) (Icc 0 δ ×ˢ univ))
    (hn_cont : ContinuousOn (Function.uncurry aNeg) (Icc 0 δ ×ˢ univ))
    (hV_cont : ContinuousOn (Function.uncurry V) (Icc 0 δ ×ˢ univ))
    (hp_cd : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry aPos) (Ioo 0 δ ×ˢ univ))
    (hn_cd : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry aNeg) (Ioo 0 δ ×ˢ univ))
    (hV_cd : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry V) (Ioo 0 δ ×ˢ univ))
    (hCk : ∀ k : ℕ, ∃ Mk : ℝ, ∀ t ∈ Icc 0 δ, ∀ x : ℝ,
      |iteratedDeriv k (aPos t) x| ≤ Mk ∧ |iteratedDeriv k (aNeg t) x| ≤ Mk)
    (hV_int : ∀ t ∈ Icc 0 δ, ∀ x : ℝ, V t x = ∫ y in (0 : ℝ)..x, (aPos t y + aNeg t y)) :
    ∀ m : ℕ, ContDiffOn ℝ m (Function.uncurry aPos) (Ico 0 δ ×ˢ univ) ∧
      ContDiffOn ℝ m (Function.uncurry aNeg) (Ico 0 δ ×ˢ univ) ∧
      ContDiffOn ℝ m (Function.uncurry V) (Ico 0 δ ×ˢ univ) := by
  have hdata' := (isSmoothTwoChannelData_iff aPos₀ aNeg₀).mp hData
  have hch_sl : ∀ {f : ℝ → ℝ → ℝ} {f₀ : ℝ → ℝ}, f 0 = f₀ → ContDiff ℝ (⊤ : ℕ∞) f₀ →
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry f) (Ioo 0 δ ×ˢ univ) →
      ∀ t ∈ Ico 0 δ, ContDiff ℝ (⊤ : ℕ∞) (f t) := fun hf0 hf0_cd hf_cd t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · rwa [hf0]
    · exact contDiffOn_univ.mp (hf_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun x _ ↦ ⟨⟨ht_pos, ht.2⟩, mem_univ x⟩)
  have hp_slice := hch_sl hp0 hdata'.1 hp_cd; have hn_slice := hch_sl hn0 hdata'.2.1 hn_cd
  have hp_sp_cont := continuousOn_Ico_iteratedDeriv_of_bdd hp_slice
    (hp_cont.mono (prod_mono_left Ico_subset_Icc_self))
    fun k ↦ ⟨(hCk k).choose, fun t ht x ↦ ((hCk k).choose_spec t (Ico_subset_Icc_self ht) x).1⟩
  have hn_sp_cont := continuousOn_Ico_iteratedDeriv_of_bdd hn_slice
    (hn_cont.mono (prod_mono_left Ico_subset_Icc_self))
    fun k ↦ ⟨(hCk k).choose, fun t ht x ↦ ((hCk k).choose_spec t (Ico_subset_Icc_self ht) x).2⟩
  have hV_iter : ∀ k : ℕ, ∀ t ∈ Ico 0 δ, ∀ x : ℝ,
      iteratedDeriv (k + 1) (V t) x = iteratedDeriv k (aPos t) x + iteratedDeriv k (aNeg t) x :=
    fun k t ht x ↦ by
      have hc := (hp_slice t ht).continuous.add (hn_slice t ht).continuous
      have hd : ∀ y, HasDerivAt (V t) (aPos t y + aNeg t y) y := fun y ↦ by
        rw [show V t = fun z ↦ ∫ w in (0 : ℝ)..z, (aPos t w + aNeg t w) from
          funext (hV_int t (Ico_subset_Icc_self ht))]
        exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (μ := volume) 0 y)
          (hc.stronglyMeasurableAtFilter volume (𝓝 y)) hc.continuousAt
      rw [iteratedDeriv_succ', show deriv (V t) = fun y ↦ aPos t y + aNeg t y from
        funext fun y ↦ (hd y).deriv, iteratedDeriv_fun_add
        ((hp_slice t ht).of_le (by simp)).contDiffAt ((hn_slice t ht).of_le (by simp)).contDiffAt]
  have hV_sp_cont : ∀ k : ℕ, ContinuousOn (Function.uncurry fun t x ↦ iteratedDeriv k (V t) x)
      (Ico 0 δ ×ˢ univ) := fun k ↦ match k with
    | 0 => by simpa [Function.uncurry_def, iteratedDeriv_zero] using
        hV_cont.mono (prod_mono_left Ico_subset_Icc_self)
    | k + 1 => ((hp_sp_cont k).add (hn_sp_cont k)).congr fun p hp ↦ hV_iter k p.1 hp.1 p.2
  have hPDE_eq := ((isTwoChannelModel_iff ν (Ioo 0 δ) aPos aNeg V).mp hPDE).1
  let FtOp (aS : ℝ → ℝ → ℝ) (k : ℕ) (t x : ℝ) : ℝ := ν * iteratedDeriv (k + 2) (aS t) x -
    (∑ l ∈ Finset.range (k + 1), (k.choose l : ℝ) * iteratedDeriv l (V t) x *
      iteratedDeriv (k - l + 1) (aS t) x) +
    (∑ l ∈ Finset.range (k + 1), (k.choose l : ℝ) * iteratedDeriv l (aS t) x *
      iteratedDeriv (k - l) (aS t) x)
  have hIter_dt : ∀ (aS : ℝ → ℝ → ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry aS) (Ioo 0 δ ×ˢ univ) →
      (∀ t ∈ Ioo 0 δ, ∀ x, timeDeriv aS t x + V t x * spaceDeriv aS t x =
        aS t x ^ 2 + ν * spaceDeriv2 aS t x) →
      ∀ (k : ℕ) {t : ℝ}, t ∈ Ioo 0 δ → ∀ x : ℝ,
        HasDerivAt (fun s ↦ iteratedDeriv k (aS s) x) (FtOp aS k t x) t := by
    intro aS ha_cd heq k t ht x
    have hk_cd : ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry fun s y ↦ iteratedDeriv k (aS s) y)
        (Ioo 0 δ ×ˢ univ) := contDiffOn_infty.mpr fun N ↦ contDiffOn_iteratedDeriv_space
      (isOpen_Ioo.uniqueDiffOn.prod uniqueDiffOn_univ)
      (fun _ hp y ↦ ⟨hp.1, mem_univ y⟩) (ha_cd.of_le (by simp))
    refine (hasDerivAt_time_of_cd isOpen_Ioo (hk_cd.of_le (by simp)) ht x).congr_deriv ?_
    rw [timeDeriv_iteratedDeriv_comm isOpen_Ioo (ha_cd.of_le (by simp)) ht x]
    have ha_sl := contDiffAt_space_of_cd isOpen_Ioo ha_cd ht x
    have hV_sl := contDiffAt_space_of_cd isOpen_Ioo hV_cd ht x
    have hd_sl : ContDiffAt ℝ (⊤ : ℕ∞) (deriv (aS t)) x :=
      (ha_sl.fderiv_right (m := (⊤ : ℕ∞)) le_rfl).clm_apply (contDiffAt_const (c := (1 : ℝ)))
    have hd2_eq : deriv (deriv (aS t)) = iteratedDeriv 2 (aS t) :=
      funext fun y ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hd2_sl : ContDiffAt ℝ (⊤ : ℕ∞) (iteratedDeriv 2 (aS t)) x :=
      hd2_eq ▸ (hd_sl.fderiv_right (m := (⊤ : ℕ∞)) le_rfl).clm_apply
        (contDiffAt_const (c := (1 : ℝ)))
    have h2k : iteratedDeriv k (fun y ↦ ν * iteratedDeriv 2 (aS t) y) x =
        ν * iteratedDeriv (k + 2) (aS t) x := by
      rw [iteratedDeriv_const_mul_field]; congr 1
      clear hk_cd ha_sl hV_sl hd_sl hd2_sl; induction k generalizing x with
      | zero => simp [iteratedDeriv_zero]
      | succ k ihk => rw [iteratedDeriv_succ, funext ihk, show k + 1 + 2 = k + 2 + 1 by omega]
                      exact (congrFun iteratedDeriv_succ x).symm
    have hVk : iteratedDeriv k (fun y ↦ V t y * deriv (aS t) y) x = ∑ l ∈ Finset.range (k + 1),
        (k.choose l : ℝ) * iteratedDeriv l (V t) x * iteratedDeriv (k - l + 1) (aS t) x := by
      change iteratedDeriv k (V t * deriv (aS t)) x = _
      rw [iteratedDeriv_mul (hV_sl.of_le (by simp)) (hd_sl.of_le (by simp))]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [← iteratedDeriv_succ']
    have hsqk : iteratedDeriv k (fun y ↦ aS t y ^ 2) x = ∑ l ∈ Finset.range (k + 1),
        (k.choose l : ℝ) * iteratedDeriv l (aS t) x * iteratedDeriv (k - l) (aS t) x := by
      rw [show (fun y ↦ aS t y ^ 2) = aS t * aS t from funext fun y ↦ sq _,
        iteratedDeriv_mul (ha_sl.of_le (by simp)) (ha_sl.of_le (by simp))]
    rw [show timeDeriv aS t = fun y ↦ ν * iteratedDeriv 2 (aS t) y -
        V t y * deriv (aS t) y + aS t y ^ 2 from funext fun y ↦ by
          have hy := heq t ht y; rw [spaceDeriv_def, spaceDeriv2_def, hd2_eq] at hy; linarith]
    dsimp only [FtOp]
    rw [iteratedDeriv_fun_add (((contDiffAt_const.mul hd2_sl).sub (hV_sl.mul hd_sl)).of_le
      (by simp)) ((ha_sl.pow 2).of_le (by simp)), iteratedDeriv_fun_sub
      ((contDiffAt_const.mul hd2_sl).of_le (by simp)) ((hV_sl.mul hd_sl).of_le (by simp)),
      h2k, hVk, hsqk]
  have hAll : ∀ m k : ℕ,
      ContDiffOn ℝ m (Function.uncurry fun t x ↦ iteratedDeriv k (aPos t) x) (Ico 0 δ ×ˢ univ) ∧
      ContDiffOn ℝ m (Function.uncurry fun t x ↦ iteratedDeriv k (aNeg t) x) (Ico 0 δ ×ˢ univ) ∧
      ContDiffOn ℝ m (Function.uncurry fun t x ↦ iteratedDeriv k (V t) x) (Ico 0 δ ×ˢ univ) := by
    intro m; induction m with
    | zero => intro k; rw [Nat.cast_zero]
              exact ⟨contDiffOn_zero.mpr (hp_sp_cont k), contDiffOn_zero.mpr (hn_sp_cont k),
                contDiffOn_zero.mpr (hV_sp_cont k)⟩
    | succ m ih =>
      have hStep_ch : ∀ (aS : ℝ → ℝ → ℝ), (∀ t ∈ Ico 0 δ, ContDiff ℝ (⊤ : ℕ∞) (aS t)) →
          (∀ (k : ℕ) {t : ℝ}, t ∈ Ioo 0 δ → ∀ x : ℝ,
            HasDerivAt (fun s ↦ iteratedDeriv k (aS s) x) (FtOp aS k t x) t) →
          (∀ k : ℕ, ContDiffOn ℝ m (Function.uncurry fun t x ↦ iteratedDeriv k (aS t) x)
            (Ico 0 δ ×ˢ univ)) → ∀ k : ℕ, ContDiffOn ℝ (m + 1 : ℕ)
            (Function.uncurry fun t x ↦ iteratedDeriv k (aS t) x) (Ico 0 δ ×ˢ univ) :=
        fun aS ha_sl hdt ha_ih k ↦ by
        have hFt_cd : ContDiffOn ℝ m (Function.uncurry (FtOp aS k)) (Ico 0 δ ×ˢ univ) :=
          ((contDiffOn_const.mul (ha_ih (k + 2))).sub (ContDiffOn.sum fun l _ ↦
            (contDiffOn_const.mul (ih l).2.2).mul (ha_ih (k - l + 1)))).add
            (ContDiffOn.sum fun l _ ↦ (contDiffOn_const.mul (ha_ih l)).mul (ha_ih (k - l)))
        exact contDiffOn_Ico_succ_of_hasPartials (ha_ih k).continuousOn hFt_cd.continuousOn
          (fun t ht x ↦ hdt k ht x) (fun t ht x ↦ ((ha_sl t ht).differentiable_iteratedDeriv k
            (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k)) x).hasDerivAt.congr_deriv
            (congrFun (iteratedDeriv_succ (f := aS t)) x).symm) hFt_cd (ha_ih (k + 1))
      have hp_succ := hStep_ch aPos hp_slice
        (hIter_dt aPos hp_cd fun t ht x ↦ (hPDE_eq t ht x).1) (fun j ↦ (ih j).1)
      have hn_succ := hStep_ch aNeg hn_slice
        (hIter_dt aNeg hn_cd fun t ht x ↦ (hPDE_eq t ht x).2.1) (fun j ↦ (ih j).2.1)
      have hV0_succ : ContDiffOn ℝ (m + 1 : ℕ) (Function.uncurry V) (Ico 0 δ ×ˢ univ) :=
        (contDiffOn_Ico_intervalIntegral_zero (g := fun t x ↦ aPos t x + aNeg t x)
          (((hp_succ 0).add (hn_succ 0)).congr fun _ _ ↦ by
            simp [Function.uncurry_def, iteratedDeriv_zero])).congr fun p hp ↦ by
          rw [Function.uncurry_apply_pair]; exact hV_int p.1 (Ico_subset_Icc_self hp.1) p.2
      intro k; refine ⟨hp_succ k, hn_succ k, ?_⟩
      cases k with
      | zero => simpa [Function.uncurry_def, iteratedDeriv_zero] using hV0_succ
      | succ r => exact ((hp_succ r).add (hn_succ r)).congr fun p hp ↦ hV_iter r p.1 hp.1 p.2
  intro m; simpa [Function.uncurry_def, iteratedDeriv_zero] using hAll m 0

end IcoSmoothness

section SmoothConeSolutions

/-- Smooth classical solution of the viscous two-channel Riccati--diffusion system
`(eq:twochannel)` on `[0, T)` with integrable spatial slices and uniform `W^{1,1}` and `C^k`
bounds on every compact subinterval `[0, T_1] \subset [0, T)`. -/
structure IsSmoothTwoChannelSolutionOn (ν T : ℝ) (aPos aNeg V : ℝ → ℝ → ℝ) : Prop where
  sol : IsTwoChannelModel ν (Ioo 0 T) aPos aNeg V
  smooth_pos : ∀ m : ℕ, ContDiffOn ℝ m (Function.uncurry aPos) (Ico 0 T ×ˢ univ)
  smooth_neg : ∀ m : ℕ, ContDiffOn ℝ m (Function.uncurry aNeg) (Ico 0 T ×ˢ univ)
  smooth_vel : ∀ m : ℕ, ContDiffOn ℝ m (Function.uncurry V) (Ico 0 T ×ˢ univ)
  int_slices : ∀ t ∈ Ico 0 T,
    Integrable (aPos t) ∧ Integrable (aNeg t) ∧
    Integrable (spaceDeriv aPos t) ∧ Integrable (spaceDeriv aNeg t)
  int_bdd : ∀ T₁ ∈ Ioo 0 T, ∃ L : ℝ, ∀ t ∈ Icc 0 T₁,
    (∫ x, |aPos t x|) ≤ L ∧ (∫ x, |aNeg t x|) ≤ L ∧
    (∫ x, |spaceDeriv aPos t x|) ≤ L ∧ (∫ x, |spaceDeriv aNeg t x|) ≤ L
  bdd_derivs : ∀ T₁ ∈ Ioo 0 T, ∀ k : ℕ, ∃ B : ℝ, ∀ t ∈ Icc 0 T₁, ∀ x : ℝ,
    |iteratedDeriv k (aPos t) x| ≤ B ∧ |iteratedDeriv k (aNeg t) x| ≤ B

/-- Smooth classical two-channel solution on `[0, T)` remaining inside the viscous cone. -/
def IsSmoothViscousConeSolutionOn (ν T : ℝ) (aPos aNeg V : ℝ → ℝ → ℝ) : Prop :=
  IsSmoothTwoChannelSolutionOn ν T aPos aNeg V ∧ IsInViscousCone (Ico 0 T) aPos aNeg V

/-- Unfolding equivalence for `IsSmoothViscousConeSolutionOn`. -/
@[simp]
theorem isSmoothViscousConeSolutionOn_iff (ν T : ℝ) (aPos aNeg V : ℝ → ℝ → ℝ) :
    IsSmoothViscousConeSolutionOn ν T aPos aNeg V ↔
      IsSmoothTwoChannelSolutionOn ν T aPos aNeg V ∧ IsInViscousCone (Ico 0 T) aPos aNeg V := by
  rfl

/-- Smooth spatial slice `ContDiff ℝ (⊤ : ℕ∞) (f t)` for `t ∈ [0, T)` extracted from
joint `C^m` regularity on `[0, T) × \mathbb{R}` for every `m : ℕ`. -/
theorem slice_cd_of_Ico {T : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ∀ m : ℕ, ContDiffOn ℝ m (Function.uncurry f) (Ico 0 T ×ˢ univ))
    {t : ℝ} (ht : t ∈ Ico 0 T) : ContDiff ℝ (⊤ : ℕ∞) (f t) :=
  contDiff_infty.mpr fun m ↦ contDiffOn_univ.mp
    ((hf m).comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ _ ↦ ⟨ht, mem_univ _⟩)

/-- Time differentiability and first/second spatial differentiability at `t ∈ (0, T)` from
joint `C^3` regularity on `[0, T) × \mathbb{R}`. -/
theorem partials_diff_of_Ico {T : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 (Function.uncurry f) (Ico 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    (∀ x, DifferentiableAt ℝ (fun s ↦ f s x) t) ∧ Differentiable ℝ (f t) ∧
    Differentiable ℝ (spaceDeriv f t) := by
  have hf_ioo := hf.mono (prod_mono_left Ioo_subset_Ico_self)
  have hcd3 : ContDiff ℝ 3 (f t) := contDiffOn_univ.mp
    (hf_ioo.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ _ ↦ ⟨ht, mem_univ _⟩)
  refine ⟨fun x ↦ (hasDerivAt_time_of_cd isOpen_Ioo
      (hf_ioo.of_le (by norm_num)) ht x).differentiableAt, hcd3.differentiable (by norm_num), ?_⟩
  rw [show spaceDeriv f t = deriv (f t) from funext (spaceDeriv_def f t)]
  exact ((contDiff_succ_iff_deriv (n := 2)).mp hcd3).2.2.differentiable (by norm_num)

private lemma spaceDeriv_contOn_of_Ico {T T₁ : ℝ} (hT₁ : T₁ < T) {f : ℝ → ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ico 0 T ×ˢ univ)) :
    ContinuousOn (Function.uncurry (spaceDeriv f)) (Icc 0 T₁ ×ˢ univ) :=
  ((contDiffOn_iteratedDeriv_space (n := 1) (k := 0)
    ((uniqueDiffOn_Ico 0 T).prod uniqueDiffOn_univ)
    (fun _ hp y ↦ ⟨hp.1, mem_univ y⟩) hf).continuousOn.mono
    (prod_mono_left (Icc_subset_Ico_right hT₁))).congr fun _ _ ↦ by
      dsimp only [Function.uncurry_def]; rw [iteratedDeriv_one, spaceDeriv_def]

/-- Congruence of `spaceDeriv` and `spaceDeriv2` from equality of time slices. -/
theorem spaceDeriv_slice_eq {f g : ℝ → ℝ → ℝ} {s t : ℝ} (hfg : f s = g t) :
    (∀ x, spaceDeriv f s x = spaceDeriv g t x ∧ spaceDeriv2 f s x = spaceDeriv2 g t x) ∧
    spaceDeriv f s = spaceDeriv g t :=
  ⟨fun _ ↦ ⟨by simp only [spaceDeriv_def, hfg], by simp only [spaceDeriv2_def, hfg]⟩,
   funext fun _ ↦ by simp only [spaceDeriv_def, hfg]⟩

/-- Transfers pointwise two-channel PDE validity from a time-shifted triple `(bP, bN, W)`
matching `(aP, aN, V)` on a neighborhood of `t`. -/
theorem twoChannel_eq_of_nhds {ν r t : ℝ} {aP aN V bP bN W : ℝ → ℝ → ℝ}
    (heq : ∀ᶠ s in 𝓝 t, aP s = bP (s - r) ∧ aN s = bN (s - r) ∧ V s = W (s - r))
    (hpde : ∀ x, timeDeriv bP (t - r) x + W (t - r) x * spaceDeriv bP (t - r) x =
        bP (t - r) x ^ 2 + ν * spaceDeriv2 bP (t - r) x ∧
      timeDeriv bN (t - r) x + W (t - r) x * spaceDeriv bN (t - r) x =
        bN (t - r) x ^ 2 + ν * spaceDeriv2 bN (t - r) x ∧
      spaceDeriv W (t - r) x = bP (t - r) x + bN (t - r) x) (hW0 : W (t - r) 0 = 0) :
    (∀ x, timeDeriv aP t x + V t x * spaceDeriv aP t x =
        aP t x ^ 2 + ν * spaceDeriv2 aP t x ∧
      timeDeriv aN t x + V t x * spaceDeriv aN t x =
        aN t x ^ 2 + ν * spaceDeriv2 aN t x ∧
      spaceDeriv V t x = aP t x + aN t x) ∧ V t 0 = 0 := by
  have ht := heq.self_of_nhds
  have hdt : ∀ {f g : ℝ → ℝ → ℝ}, (∀ᶠ s in 𝓝 t, f s = g (s - r)) → ∀ x,
      timeDeriv f t x = timeDeriv g (t - r) x := fun {f g} h x ↦ by
    rw [timeDeriv_def, timeDeriv_def,
      Filter.EventuallyEq.deriv_eq (Filter.Eventually.mono h fun _ hs ↦ congrFun hs x)]
    simpa using deriv_comp_sub_const (f := fun s ↦ g s x) r t
  refine ⟨fun x ↦ ?_, by rw [ht.2.2, hW0]⟩
  rw [hdt (Filter.Eventually.mono heq fun _ h ↦ h.1) x,
    hdt (Filter.Eventually.mono heq fun _ h ↦ h.2.1) x, (spaceDeriv_slice_eq ht.1).1 x |>.1,
    (spaceDeriv_slice_eq ht.1).1 x |>.2, (spaceDeriv_slice_eq ht.2.1).1 x |>.1,
    (spaceDeriv_slice_eq ht.2.1).1 x |>.2, (spaceDeriv_slice_eq ht.2.2).1 x |>.1,
    congrFun ht.1 x, congrFun ht.2.1 x, congrFun ht.2.2 x]
  exact hpde x

/-- Channel-exchange symmetry for `IsSmoothTwoChannelSolutionOn`. -/
theorem IsSmoothTwoChannelSolutionOn.swap {ν T : ℝ} {aPos aNeg V : ℝ → ℝ → ℝ}
    (h : IsSmoothTwoChannelSolutionOn ν T aPos aNeg V) :
    IsSmoothTwoChannelSolutionOn ν T aNeg aPos V :=
  have hP := (isTwoChannelModel_iff ..).mp h.sol
  { sol := (isTwoChannelModel_iff ..).mpr ⟨fun t ht x ↦
      let hs := hP.1 t ht x; ⟨hs.2.1, hs.1, by rw [hs.2.2, add_comm]⟩, hP.2⟩
    smooth_pos := h.smooth_neg, smooth_neg := h.smooth_pos, smooth_vel := h.smooth_vel
    int_slices := fun t ht ↦ let hs := h.int_slices t ht; ⟨hs.2.1, hs.1, hs.2.2.2, hs.2.2.1⟩
    int_bdd := fun T₁ hT₁ ↦ let ⟨L, hL⟩ := h.int_bdd T₁ hT₁; ⟨L, fun t ht ↦
      let hs := hL t ht; ⟨hs.2.1, hs.1, hs.2.2.2, hs.2.2.1⟩⟩
    bdd_derivs := fun T₁ hT₁ k ↦ let ⟨B, hB⟩ := h.bdd_derivs T₁ hT₁ k
      ⟨B, fun t ht x ↦ ⟨(hB t ht x).2, (hB t ht x).1⟩⟩ }

/-- Restriction of a smooth two-channel solution on `[0, T)` to `[0, T')` for `T' ≤ T`. -/
theorem IsSmoothTwoChannelSolutionOn.restrict {ν T T' : ℝ} (hT' : T' ≤ T)
    {aPos aNeg V : ℝ → ℝ → ℝ} (h : IsSmoothTwoChannelSolutionOn ν T aPos aNeg V) :
    IsSmoothTwoChannelSolutionOn ν T' aPos aNeg V :=
  have hico := Ico_subset_Ico_right hT'; have hioo := Ioo_subset_Ioo_right hT'
  have hP := (isTwoChannelModel_iff ..).mp h.sol
  { sol := (isTwoChannelModel_iff ..).mpr
      ⟨fun t ht ↦ hP.1 t (hioo ht), fun t ht ↦ hP.2 t (hioo ht)⟩
    smooth_pos := fun m ↦ (h.smooth_pos m).mono (prod_mono_left hico)
    smooth_neg := fun m ↦ (h.smooth_neg m).mono (prod_mono_left hico)
    smooth_vel := fun m ↦ (h.smooth_vel m).mono (prod_mono_left hico)
    int_slices := fun t ht ↦ h.int_slices t (hico ht)
    int_bdd := fun T₁ hT₁ ↦ h.int_bdd T₁ ⟨hT₁.1, hT₁.2.trans_le hT'⟩
    bdd_derivs := fun T₁ hT₁ ↦ h.bdd_derivs T₁ ⟨hT₁.1, hT₁.2.trans_le hT'⟩ }

/-- Restriction of a smooth two-channel solution on `[0, T)` to any compact subinterval `[0, T_1]`
with `0 < T_1 < T` yields `IsClassicalTwoChannelOn`. -/
theorem IsSmoothTwoChannelSolutionOn.isClassicalTwoChannelOn {ν T T₁ : ℝ}
    {aPos aNeg V : ℝ → ℝ → ℝ} (h : IsSmoothTwoChannelSolutionOn ν T aPos aNeg V)
    (hT₁ : T₁ ∈ Ioo 0 T) : IsClassicalTwoChannelOn ν T₁ aPos aNeg V := by
  have hsub_icc : Icc 0 T₁ ⊆ Ico 0 T := Icc_subset_Ico_right hT₁.2
  have hsub_ioo : Ioo 0 T₁ ⊆ Ioo 0 T := Ioo_subset_Ioo_right hT₁.2.le
  have hV_cd1 := (h.smooth_vel 1).mono (prod_mono_left Ioo_subset_Ico_self)
  have hPDE := (isTwoChannelModel_iff ..).mp h.sol
  have hp3 := fun t (ht : t ∈ Ioo 0 T₁) ↦ partials_diff_of_Ico (h.smooth_pos 3) (hsub_ioo ht)
  have hn3 := fun t (ht : t ∈ Ioo 0 T₁) ↦ partials_diff_of_Ico (h.smooth_neg 3) (hsub_ioo ht)
  obtain ⟨L, hL⟩ := h.int_bdd T₁ hT₁; obtain ⟨B0, hB0⟩ := h.bdd_derivs T₁ hT₁ 0
  obtain ⟨B1, hB1⟩ := h.bdd_derivs T₁ hT₁ 1; obtain ⟨B2, hB2⟩ := h.bdd_derivs T₁ hT₁ 2
  have hV_bdd : ∀ t ∈ Ioo 0 T₁, ∀ x, |V t x| ≤ 2 * L := fun t ht x ↦ by
    have ht_icc := Ioo_subset_Icc_self ht; have hsi := h.int_slices t (hsub_icc ht_icc)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := V t)
      (f' := fun y ↦ aPos t y + aNeg t y) (a := 0) (b := x) (fun y _ ↦ by
        have hv := (hPDE.1 t (hsub_ioo ht) y).2.2; rw [spaceDeriv_def] at hv; rw [← hv]
        exact ((contDiffAt_space_of_cd isOpen_Ioo hV_cd1 (hsub_ioo ht) y).differentiableAt
          one_ne_zero).hasDerivAt)
      (((hp3 t ht).2.1.continuous.add (hn3 t ht).2.1.continuous).intervalIntegrable 0 x)
    rw [hPDE.2 t (hsub_ioo ht), sub_zero] at hftc
    have hsum : Integrable (fun y ↦ aPos t y + aNeg t y) := hsi.1.add hsi.2.1
    have htri : ∫ y, |aPos t y + aNeg t y| ≤ (∫ y, |aPos t y|) + ∫ y, |aNeg t y| :=
      (integral_mono hsum.abs (hsi.1.abs.add hsi.2.1.abs) fun _ ↦ abs_add_le _ _).trans_eq
        (integral_add hsi.1.abs hsi.2.1.abs)
    have hab := abs_intervalIntegral_zero_le_integral_abs hsum x; rw [hftc] at hab
    linarith [(hL t ht_icc).1, (hL t ht_icc).2.1]
  have h2_eq : ∀ (g : ℝ → ℝ → ℝ) t x, spaceDeriv2 g t x = iteratedDeriv 2 (g t) x :=
    fun _ _ _ ↦ by rw [spaceDeriv2_def, iteratedDeriv_succ, iteratedDeriv_one]
  have hdt_bd : ∀ t ∈ Ioo 0 T₁, ∀ x, |timeDeriv aPos t x| ≤ B0 ^ 2 + |ν| * B2 + 2 * L * B1 ∧
      |timeDeriv aNeg t x| ≤ B0 ^ 2 + |ν| * B2 + 2 * L * B1 := fun t ht x ↦ by
    have ht_icc := Ioo_subset_Icc_self ht
    have h0 := hB0 t ht_icc x; have h1 := hB1 t ht_icc x; have h2 := hB2 t ht_icc x
    simp only [iteratedDeriv_zero, iteratedDeriv_one, ← spaceDeriv_def, ← h2_eq] at h0 h1 h2
    have hch : ∀ {u uxx ux v : ℝ}, |u| ≤ B0 → |ux| ≤ B1 → |uxx| ≤ B2 → |v| ≤ 2 * L →
        |u ^ 2 + ν * uxx - v * ux| ≤ B0 ^ 2 + |ν| * B2 + 2 * L * B1 :=
      fun {u uxx ux v} hu hx hxx hv ↦
        (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
          (abs_pow u 2 ▸ pow_le_pow_left₀ (abs_nonneg u) hu 2)
          (abs_mul ν uxx ▸ mul_le_mul_of_nonneg_left hxx (abs_nonneg ν))))
          (abs_mul v ux ▸ mul_le_mul hv hx (abs_nonneg ux) (by linarith [abs_nonneg v])))
    exact ⟨(eq_sub_of_add_eq (hPDE.1 t (hsub_ioo ht) x).1).symm ▸
        hch h0.1 h1.1 h2.1 (hV_bdd t ht x),
      (eq_sub_of_add_eq (hPDE.1 t (hsub_ioo ht) x).2.1).symm ▸ hch h0.2 h1.2 h2.2 (hV_bdd t ht x)⟩
  exact
    { sol := (isTwoChannelModel_iff ..).mpr
        ⟨fun t ht ↦ hPDE.1 t (hsub_ioo ht), fun t ht ↦ hPDE.2 t (hsub_ioo ht)⟩
      cont_pos := (h.smooth_pos 0).continuousOn.mono (prod_mono_left hsub_icc)
      cont_neg := (h.smooth_neg 0).continuousOn.mono (prod_mono_left hsub_icc)
      cont_vel := (h.smooth_vel 0).continuousOn.mono (prod_mono_left hsub_icc)
      diff_t_pos := fun t ht ↦ (hp3 t ht).1, diff_t_neg := fun t ht ↦ (hn3 t ht).1
      diff_x_pos := fun t ht ↦ (hp3 t ht).2.1, diff_x_neg := fun t ht ↦ (hn3 t ht).2.1
      diff_xx_pos := fun t ht ↦ (hp3 t ht).2.2, diff_xx_neg := fun t ht ↦ (hn3 t ht).2.2
      diff_x_vel := fun t ht x ↦
        (contDiffAt_space_of_cd isOpen_Ioo hV_cd1 (hsub_ioo ht) x).differentiableAt one_ne_zero
      bdd_pos := ⟨B0, fun t ht x ↦ by simpa [iteratedDeriv_zero] using (hB0 t ht x).1⟩
      bdd_neg := ⟨B0, fun t ht x ↦ by simpa [iteratedDeriv_zero] using (hB0 t ht x).2⟩
      bdd_x_pos := ⟨B1, fun t ht x ↦ by
        simpa [iteratedDeriv_one, spaceDeriv_def] using (hB1 t (Ioo_subset_Icc_self ht) x).1⟩
      bdd_x_neg := ⟨B1, fun t ht x ↦ by
        simpa [iteratedDeriv_one, spaceDeriv_def] using (hB1 t (Ioo_subset_Icc_self ht) x).2⟩
      bdd_xx_pos := ⟨B2, fun t ht x ↦ h2_eq aPos t x ▸ (hB2 t (Ioo_subset_Icc_self ht) x).1⟩
      bdd_xx_neg := ⟨B2, fun t ht x ↦ h2_eq aNeg t x ▸ (hB2 t (Ioo_subset_Icc_self ht) x).2⟩
      bdd_t_pos := ⟨_, fun t ht x ↦ (hdt_bd t ht x).1⟩
      bdd_t_neg := ⟨_, fun t ht x ↦ (hdt_bd t ht x).2⟩
      int_pos := ⟨L, fun t ht ↦ ⟨(h.int_slices t (hsub_icc ht)).1, (hL t ht).1⟩⟩
      int_neg := ⟨L, fun t ht ↦ ⟨(h.int_slices t (hsub_icc ht)).2.1, (hL t ht).2.1⟩⟩
      int_x_pos := ⟨L, fun t ht ↦ ⟨(h.int_slices t (hsub_icc (Ioo_subset_Icc_self ht))).2.2.1,
        (hL t (Ioo_subset_Icc_self ht)).2.2.1⟩⟩
      int_x_neg := ⟨L, fun t ht ↦ ⟨(h.int_slices t (hsub_icc (Ioo_subset_Icc_self ht))).2.2.2,
        (hL t (Ioo_subset_Icc_self ht)).2.2.2⟩⟩ }

/-- Every time slice `(aPos t, aNeg t)` of a smooth two-channel solution on `[0, T)` satisfies
`IsSmoothTwoChannelData`. -/
theorem IsSmoothTwoChannelSolutionOn.isSmoothTwoChannelData_at {ν T : ℝ}
    {aPos aNeg V : ℝ → ℝ → ℝ} (h : IsSmoothTwoChannelSolutionOn ν T aPos aNeg V)
    {t : ℝ} (ht : t ∈ Ico 0 T) : IsSmoothTwoChannelData (aPos t) (aNeg t) := by
  have hT₁ : (t + T) / 2 ∈ Ioo 0 T := ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩
  obtain ⟨ip, in_, idp, idn⟩ := h.int_slices t ht
  rw [isSmoothTwoChannelData_iff,
    show deriv (aPos t) = spaceDeriv aPos t from funext fun x ↦ (spaceDeriv_def aPos t x).symm,
    show deriv (aNeg t) = spaceDeriv aNeg t from funext fun x ↦ (spaceDeriv_def aNeg t x).symm]
  exact ⟨slice_cd_of_Ico h.smooth_pos ht, slice_cd_of_Ico h.smooth_neg ht, ip, in_, idp, idn,
    fun k ↦ ⟨(h.bdd_derivs _ hT₁ k).choose,
      fun x ↦ (h.bdd_derivs _ hT₁ k).choose_spec t ⟨ht.1, by linarith [ht.2]⟩ x⟩⟩

/-- Cone invariance and Fujita supersolution properties on `[0, T)` for any smooth two-channel
solution with `\nu \ge 0` starting in the cone. -/
theorem IsSmoothTwoChannelSolutionOn.cone_and_fujita {ν T : ℝ} (hν : 0 ≤ ν) (hT : 0 < T)
    {aPos aNeg V : ℝ → ℝ → ℝ} (h : IsSmoothTwoChannelSolutionOn ν T aPos aNeg V)
    (hp₀ : IsConeProfile (aPos 0)) (hn₀ : IsConeProfile (aNeg 0)) :
    IsInViscousCone (Ico 0 T) aPos aNeg V ∧
      IsFujitaSupersolution ν (Ioo 0 T) aPos ∧ IsFujitaSupersolution ν (Ioo 0 T) aNeg := by
  have hdata0 := (isSmoothTwoChannelData_iff (aPos 0) (aNeg 0)).mp
    (h.isSmoothTwoChannelData_at ⟨le_rfl, hT⟩)
  have hci : ∀ {t : ℝ}, t ∈ Ico 0 T → IsInViscousCone (Icc 0 ((t + T) / 2)) aPos aNeg V ∧
      IsFujitaSupersolution ν (Ioo 0 ((t + T) / 2)) aPos ∧
      IsFujitaSupersolution ν (Ioo 0 ((t + T) / 2)) aNeg := fun {t} ht ↦
    have hT₁ : (t + T) / 2 ∈ Ioo 0 T := ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩
    let r := cone_invariance_of_isTwoChannelModel hν hT₁.1 (h.isClassicalTwoChannelOn hT₁)
      ((h.smooth_pos 3).mono (prod_mono_left ((Ioo_subset_Ioo_right hT₁.2.le).trans
        Ioo_subset_Ico_self))) ((h.smooth_neg 3).mono (prod_mono_left
        ((Ioo_subset_Ioo_right hT₁.2.le).trans Ioo_subset_Ico_self)))
      (spaceDeriv_contOn_of_Ico hT₁.2 (h.smooth_pos 1))
      (spaceDeriv_contOn_of_Ico hT₁.2 (h.smooth_neg 1))
      hp₀ hn₀ (hdata0.1.differentiable (by simp)) (hdata0.2.1.differentiable (by simp))
    ⟨r.1, r.2.2⟩
  rw [isInViscousCone_iff, isFujitaSupersolution_iff, isFujitaSupersolution_iff]
  exact ⟨⟨fun t ht ↦ ((isInViscousCone_iff ..).mp (hci ht).1).1 t ⟨ht.1, by linarith [ht.2]⟩,
      fun t ht ↦ ((isInViscousCone_iff ..).mp (hci ht).1).2.1 t ⟨ht.1, by linarith [ht.2]⟩,
      fun t ht ↦ ((isInViscousCone_iff ..).mp (hci ht).1).2.2 t ⟨ht.1, by linarith [ht.2]⟩⟩,
    fun t ht ↦ (isFujitaSupersolution_iff ..).mp (hci (Ioo_subset_Ico_self ht)).2.1 t
      ⟨ht.1, by linarith [ht.2]⟩,
    fun t ht ↦ (isFujitaSupersolution_iff ..).mp (hci (Ioo_subset_Ico_self ht)).2.2 t
      ⟨ht.1, by linarith [ht.2]⟩⟩

/-- Cone invariance for any smooth two-channel solution on `[0, T)` (`\nu \ge 0`) whose initial
channels are cone profiles. -/
theorem IsSmoothTwoChannelSolutionOn.isInViscousCone {ν T : ℝ} (hν : 0 ≤ ν) (hT : 0 < T)
    {aPos aNeg V : ℝ → ℝ → ℝ} (h : IsSmoothTwoChannelSolutionOn ν T aPos aNeg V)
    (hp₀ : IsConeProfile (aPos 0)) (hn₀ : IsConeProfile (aNeg 0)) :
    IsInViscousCone (Ico 0 T) aPos aNeg V :=
  (h.cone_and_fujita hν hT hp₀ hn₀).1

/-- Local-in-time existence of an `IsSmoothTwoChannelSolutionOn ν δ` solution with lifespan `δ > 0`
depending only on `\nu > 0` and the `W^{1,1} \cap W^{1,\infty}` initial bound `B_0`. -/
theorem exists_local_isSmoothTwoChannelSolutionOn {ν B₀ : ℝ} (hν : 0 < ν) (hB₀ : 0 < B₀) :
    ∃ δ > 0, ∀ {aPos₀ aNeg₀ : ℝ → ℝ}, IsSmoothTwoChannelData aPos₀ aNeg₀ →
      (∀ x, |aPos₀ x| ≤ B₀ ∧ |aNeg₀ x| ≤ B₀) → (∫ x, |aPos₀ x|) ≤ B₀ → (∫ x, |aNeg₀ x|) ≤ B₀ →
      (∀ x, |deriv aPos₀ x| ≤ B₀ ∧ |deriv aNeg₀ x| ≤ B₀) →
      (∫ x, |deriv aPos₀ x|) ≤ B₀ → (∫ x, |deriv aNeg₀ x|) ≤ B₀ →
      ∃ aPos aNeg V : ℝ → ℝ → ℝ,
        IsSmoothTwoChannelSolutionOn ν δ aPos aNeg V ∧ aPos 0 = aPos₀ ∧ aNeg 0 = aNeg₀ := by
  obtain ⟨δ, hδ, hLoc⟩ := exists_local_smooth_twoChannel_solution hν hB₀
  refine ⟨δ, hδ, fun hData h0 h1 h2 h3 h4 h5 ↦ ?_⟩
  obtain ⟨aPos, aNeg, V, hpde, hp0, hn0, hpc, hnc, hVc, _, _, hpcd, hncd, hVcd,
    hint, hL1, hCk, _, hVint⟩ := hLoc hData h0 h1 h2 h3 h4 h5
  have hsm := contDiffOn_Ico_of_local_twoChannel hpde hp0 hn0 hData hpc hnc hVc hpcd hncd hVcd
    hCk hVint
  exact ⟨aPos, aNeg, V,
    { sol := hpde, smooth_pos := fun m ↦ (hsm m).1, smooth_neg := fun m ↦ (hsm m).2.1,
      smooth_vel := fun m ↦ (hsm m).2.2, int_slices := fun t ht ↦ hint t (Ico_subset_Icc_self ht),
      int_bdd := fun _ hT₁ ↦
        ⟨hL1.choose, fun t ht ↦ hL1.choose_spec t (Icc_subset_Icc_right hT₁.2.le ht)⟩,
      bdd_derivs := fun _ hT₁ k ↦ ⟨(hCk k).choose, fun t ht x ↦
        (hCk k).choose_spec t (Icc_subset_Icc_right hT₁.2.le ht) x⟩ }, hp0, hn0⟩

/-- Forward time-shift invariance for `IsSmoothTwoChannelSolutionOn`. -/
theorem isSmoothTwoChannelSolutionOn_shift {ν T t₀ : ℝ} (ht₀ : t₀ ∈ Ico 0 T)
    {aPos aNeg V : ℝ → ℝ → ℝ} (h : IsSmoothTwoChannelSolutionOn ν T aPos aNeg V) :
    IsSmoothTwoChannelSolutionOn ν (T - t₀)
      (fun s x ↦ aPos (t₀ + s) x) (fun s x ↦ aNeg (t₀ + s) x) (fun s x ↦ V (t₀ + s) x) := by
  have hsh : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ (t₀ + p.1, p.2)) :=
    (contDiff_const.add contDiff_fst).prodMk contDiff_snd
  have hPDE := (isTwoChannelModel_iff ..).mp h.sol
  have hico : ∀ {s}, s ∈ Ico 0 (T - t₀) → t₀ + s ∈ Ico 0 T := fun hs ↦
    ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2]⟩
  have hioo : ∀ {s}, s ∈ Ioo 0 (T - t₀) → t₀ + s ∈ Ioo 0 T := fun hs ↦
    ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2]⟩
  have hdt : ∀ (f : ℝ → ℝ → ℝ) s x, timeDeriv (fun r y ↦ f (t₀ + r) y) s x =
      timeDeriv f (t₀ + s) x := fun f s x ↦ by
    rw [timeDeriv_def, timeDeriv_def]; simpa using deriv_comp_const_add (f := fun r ↦ f r x) t₀ s
  have hsp : ∀ (f : ℝ → ℝ → ℝ) s, spaceDeriv (fun r y ↦ f (t₀ + r) y) s =
      spaceDeriv f (t₀ + s) := fun _ _ ↦ funext fun _ ↦ by simp only [spaceDeriv_def]
  have hsp2 : ∀ (f : ℝ → ℝ → ℝ) s x, spaceDeriv2 (fun r y ↦ f (t₀ + r) y) s x =
      spaceDeriv2 f (t₀ + s) x := fun _ _ _ ↦ by simp only [spaceDeriv2_def]
  exact
    { sol := (isTwoChannelModel_iff ..).mpr ⟨fun s hs x ↦ by
        rw [hdt, hdt, hsp, hsp, hsp, hsp2, hsp2]; exact hPDE.1 _ (hioo hs) x,
        fun s hs ↦ hPDE.2 _ (hioo hs)⟩
      smooth_pos := fun m ↦ (h.smooth_pos m).comp (hsh.of_le (by simp)).contDiffOn
        fun _ hp ↦ ⟨hico hp.1, mem_univ _⟩
      smooth_neg := fun m ↦ (h.smooth_neg m).comp (hsh.of_le (by simp)).contDiffOn
        fun _ hp ↦ ⟨hico hp.1, mem_univ _⟩
      smooth_vel := fun m ↦ (h.smooth_vel m).comp (hsh.of_le (by simp)).contDiffOn
        fun _ hp ↦ ⟨hico hp.1, mem_univ _⟩
      int_slices := fun s hs ↦ by rw [hsp, hsp]; exact h.int_slices _ (hico hs)
      int_bdd := fun T₁ hT₁ ↦ let ⟨L, hL⟩ := h.int_bdd (t₀ + T₁) (hioo hT₁); ⟨L, fun s hs ↦ by
        rw [hsp, hsp]; exact hL (t₀ + s) ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2]⟩⟩
      bdd_derivs := fun T₁ hT₁ k ↦ let ⟨B, hB⟩ := h.bdd_derivs (t₀ + T₁) (hioo hT₁) k
        ⟨B, fun s hs x ↦ hB (t₀ + s) ⟨by linarith [ht₀.1, hs.1], by linarith [hs.2]⟩ x⟩ }

/-- Uniqueness of smooth two-channel solutions on the overlap `[0, T_1) \cap [0, T_2)`. -/
theorem eq_on_Ico_of_isSmoothTwoChannelSolutionOn {ν T₁ T₂ : ℝ} (hν : 0 ≤ ν)
    {aPos₁ aNeg₁ V₁ aPos₂ aNeg₂ V₂ : ℝ → ℝ → ℝ}
    (h₁ : IsSmoothTwoChannelSolutionOn ν T₁ aPos₁ aNeg₁ V₁)
    (h₂ : IsSmoothTwoChannelSolutionOn ν T₂ aPos₂ aNeg₂ V₂)
    (hp₀ : ∀ x, aPos₁ 0 x = aPos₂ 0 x) (hn₀ : ∀ x, aNeg₁ 0 x = aNeg₂ 0 x)
    {t : ℝ} (ht1 : t ∈ Ico 0 T₁) (ht2 : t ∈ Ico 0 T₂) (x : ℝ) :
    aPos₁ t x = aPos₂ t x ∧ aNeg₁ t x = aNeg₂ t x ∧ V₁ t x = V₂ t x :=
  have hτ : 0 < (t + min T₁ T₂) / 2 := by linarith [ht1.1, lt_min ht1.2 ht2.2]
  eq_of_isTwoChannelModel_eq_initial hν hτ
    (h₁.isClassicalTwoChannelOn ⟨hτ, by linarith [ht1.2, min_le_left T₁ T₂]⟩)
    (h₂.isClassicalTwoChannelOn ⟨hτ, by linarith [ht2.2, min_le_right T₁ T₂]⟩)
    hp₀ hn₀ t ⟨ht1.1, by linarith [lt_min ht1.2 ht2.2]⟩ x

private lemma contDiffOn_Ico_glue {T t₀ T' : ℝ} (ht₀ : t₀ ∈ Ico 0 T)
    {f₁ f₂ : ℝ × ℝ → ℝ} {m : ℕ}
    (hf₁ : ContDiffOn ℝ m f₁ (Ico 0 T ×ˢ univ)) (hf₂ : ContDiffOn ℝ m f₂ (Ico t₀ T' ×ˢ univ))
    (heq : ∀ t ∈ Ico t₀ T, ∀ x : ℝ, f₁ (t, x) = f₂ (t, x)) :
    ContDiffOn ℝ m (fun p : ℝ × ℝ ↦ if p.1 < T then f₁ p else f₂ p) (Ico 0 T' ×ˢ univ) := by
  intro p hp; by_cases hpT : p.1 < T
  · have hO : Iio T ×ˢ univ ∈ 𝓝 p := (isOpen_Iio.prod isOpen_univ).mem_nhds ⟨hpT, mem_univ _⟩
    have hmem : Ico 0 T ×ˢ univ ∈ 𝓝[Ico 0 T' ×ˢ univ] p := mem_nhdsWithin.mpr ⟨_,
      isOpen_Iio.prod isOpen_univ, ⟨hpT, mem_univ _⟩,
      fun _ hq ↦ ⟨⟨hq.2.1.1, hq.1.1⟩, mem_univ _⟩⟩
    refine ((hf₁ p ⟨⟨hp.1.1, hpT⟩, mem_univ _⟩).mono_of_mem_nhdsWithin
      hmem).congr_of_eventuallyEq
      (by filter_upwards [nhdsWithin_le_nhds hO] with q hq
          have hqT : q.1 < T := hq.1; simp [hqT]) (by simp [hpT])
  · push Not at hpT; have ht₀_lt : t₀ < p.1 := ht₀.2.trans_le hpT
    have hO2 : Ioo t₀ T' ×ˢ univ ∈ 𝓝 p :=
      (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨ht₀_lt, hp.1.2⟩, mem_univ _⟩
    have hmem : Ico t₀ T' ×ˢ univ ∈ 𝓝[Ico 0 T' ×ˢ univ] p := mem_nhdsWithin.mpr ⟨_,
      isOpen_Ioi.prod isOpen_univ, ⟨ht₀_lt, mem_univ _⟩,
      fun _ hq ↦ ⟨⟨hq.1.1.le, hq.2.1.2⟩, mem_univ _⟩⟩
    refine ((hf₂ p ⟨⟨ht₀_lt.le, hp.1.2⟩, mem_univ _⟩).mono_of_mem_nhdsWithin
      hmem).congr_of_eventuallyEq (by
        filter_upwards [nhdsWithin_le_nhds hO2] with q hq
        by_cases hqT : q.1 < T
        · simp only [hqT, ↓reduceIte]; exact heq q.1 ⟨hq.1.1.le, hqT⟩ q.2
        · simp [hqT]) (by simp [not_lt.mpr hpT])

/-- Glues a smooth two-channel solution on `[0, T)` with a restarted smooth solution on
`[0, δ)` starting at `t₀ ∈ [0, T)` with `T < t₀ + δ`. -/
theorem isSmoothTwoChannelSolutionOn_glue {ν T t₀ δ : ℝ} (hν : 0 ≤ ν)
    (ht₀ : t₀ ∈ Ico 0 T) (hT_lt : T < t₀ + δ)
    {aPos₁ aNeg₁ V₁ aPos₂ aNeg₂ V₂ : ℝ → ℝ → ℝ}
    (h₁ : IsSmoothTwoChannelSolutionOn ν T aPos₁ aNeg₁ V₁)
    (h₂ : IsSmoothTwoChannelSolutionOn ν δ aPos₂ aNeg₂ V₂)
    (hp_init : ∀ x, aPos₂ 0 x = aPos₁ t₀ x) (hn_init : ∀ x, aNeg₂ 0 x = aNeg₁ t₀ x) :
    IsSmoothTwoChannelSolutionOn ν (t₀ + δ)
      (fun t x ↦ if t < T then aPos₁ t x else aPos₂ (t - t₀) x)
      (fun t x ↦ if t < T then aNeg₁ t x else aNeg₂ (t - t₀) x)
      (fun t x ↦ if t < T then V₁ t x else V₂ (t - t₀) x) := by
  let aPos' : ℝ → ℝ → ℝ := fun t x ↦ if t < T then aPos₁ t x else aPos₂ (t - t₀) x
  let aNeg' : ℝ → ℝ → ℝ := fun t x ↦ if t < T then aNeg₁ t x else aNeg₂ (t - t₀) x
  let V' : ℝ → ℝ → ℝ := fun t x ↦ if t < T then V₁ t x else V₂ (t - t₀) x
  suffices h : IsSmoothTwoChannelSolutionOn ν (t₀ + δ) aPos' aNeg' V' from h
  have hoverlap : ∀ t ∈ Ico t₀ T, ∀ x : ℝ, aPos₁ t x = aPos₂ (t - t₀) x ∧
      aNeg₁ t x = aNeg₂ (t - t₀) x ∧ V₁ t x = V₂ (t - t₀) x := fun t ht x ↦ by
    simpa only [add_sub_cancel] using eq_on_Ico_of_isSmoothTwoChannelSolutionOn hν
      (isSmoothTwoChannelSolutionOn_shift ht₀ h₁) h₂ (fun y ↦ by rw [add_zero, hp_init y])
      (fun y ↦ by rw [add_zero, hn_init y]) ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
      ⟨sub_nonneg.mpr ht.1, by linarith [ht.2, hT_lt]⟩ x
  have h2_back : ∀ {g : ℝ → ℝ → ℝ} m, ContDiffOn ℝ m (Function.uncurry g) (Ico 0 δ ×ˢ univ) →
      ContDiffOn ℝ m (Function.uncurry fun t x ↦ g (t - t₀) x) (Ico t₀ (t₀ + δ) ×ˢ univ) :=
    fun m hg ↦ hg.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contDiffOn
      fun p hp ↦ ⟨⟨sub_nonneg.mpr hp.1.1, by linarith [hp.1.2]⟩, mem_univ _⟩
  have hhead : ∀ {t}, t < T → aPos' t = aPos₁ t ∧ aNeg' t = aNeg₁ t ∧ V' t = V₁ t := fun htT ↦
    ⟨funext fun _ ↦ by simp [aPos', htT], funext fun _ ↦ by simp [aNeg', htT],
     funext fun _ ↦ by simp [V', htT]⟩
  have htail : ∀ {t}, t₀ < t →
      aPos' t = aPos₂ (t - t₀) ∧ aNeg' t = aNeg₂ (t - t₀) ∧ V' t = V₂ (t - t₀) := fun {t} ht ↦ by
    by_cases htT : t < T
    · exact ⟨funext fun x ↦ by simp [aPos', htT, (hoverlap t ⟨ht.le, htT⟩ x).1],
        funext fun x ↦ by simp [aNeg', htT, (hoverlap t ⟨ht.le, htT⟩ x).2.1],
        funext fun x ↦ by simp [V', htT, (hoverlap t ⟨ht.le, htT⟩ x).2.2]⟩
    · exact ⟨funext fun _ ↦ by simp [aPos', htT], funext fun _ ↦ by simp [aNeg', htT],
        funext fun _ ↦ by simp [V', htT]⟩
  have hPDE₁ := (isTwoChannelModel_iff ..).mp h₁.sol
  have hPDE₂ := (isTwoChannelModel_iff ..).mp h₂.sol
  have hT_mid : (t₀ + T) / 2 ∈ Ioo 0 T := ⟨by linarith [ht₀.1, ht₀.2], by linarith [ht₀.2]⟩
  have hglue_Icc : ∀ {P : ℝ → ℝ → Prop},
      (∀ T₁ ∈ Ioo 0 T, ∃ M : ℝ, ∀ t ∈ Icc 0 T₁, P t M) →
      (∀ T₁ ∈ Ioo 0 δ, ∃ M : ℝ, ∀ s ∈ Ioo 0 T₁, P (t₀ + s) M) →
      (∀ {t M₁ M₂}, P t M₁ → M₁ ≤ M₂ → P t M₂) →
      ∀ T₁ ∈ Ioo 0 (t₀ + δ), ∃ M : ℝ, ∀ t ∈ Icc 0 T₁, P t M := fun hP₁ hP₂ hmono T₁ hT₁ ↦ by
    by_cases hT₁_lt : T₁ < T
    · exact hP₁ T₁ ⟨hT₁.1, hT₁_lt⟩
    · obtain ⟨M₁, hM₁⟩ := hP₁ ((t₀ + T) / 2) hT_mid
      obtain ⟨M₂, hM₂⟩ := hP₂ ((T₁ - t₀ + δ) / 2)
        ⟨by linarith [ht₀.2, hT₁_lt], by linarith [hT₁.2]⟩
      refine ⟨max M₁ M₂, fun t ht ↦ ?_⟩; by_cases ht_m : t ≤ (t₀ + T) / 2
      · exact hmono (hM₁ t ⟨ht.1, ht_m⟩) (le_max_left _ _)
      · have h := hM₂ (t - t₀) ⟨by linarith [ht₀.2, ht_m], by linarith [ht.2, hT₁.2]⟩
        rw [add_sub_cancel] at h; exact hmono h (le_max_right _ _)
  have hsol_pt : ∀ t ∈ Ioo 0 (t₀ + δ), (∀ x, timeDeriv aPos' t x + V' t x * spaceDeriv aPos' t x =
        aPos' t x ^ 2 + ν * spaceDeriv2 aPos' t x ∧
      timeDeriv aNeg' t x + V' t x * spaceDeriv aNeg' t x =
        aNeg' t x ^ 2 + ν * spaceDeriv2 aNeg' t x ∧
      spaceDeriv V' t x = aPos' t x + aNeg' t x) ∧ V' t 0 = 0 := fun t ht ↦ by
    by_cases htT : t < T
    · exact twoChannel_eq_of_nhds (r := 0) (Filter.eventually_of_mem (Iio_mem_nhds htT)
        fun s hs ↦ by simpa only [sub_zero] using hhead hs)
        (by simp only [sub_zero]; exact hPDE₁.1 t ⟨ht.1, htT⟩)
        (by simp only [sub_zero]; exact hPDE₁.2 t ⟨ht.1, htT⟩)
    · have ht₀_lt : t₀ < t := ht₀.2.trans_le (not_lt.mp htT)
      exact twoChannel_eq_of_nhds (r := t₀) (Filter.eventually_of_mem (Ioi_mem_nhds ht₀_lt)
        fun _ hs ↦ htail hs) (hPDE₂.1 (t - t₀) ⟨sub_pos.mpr ht₀_lt, by linarith [ht.2]⟩)
        (hPDE₂.2 (t - t₀) ⟨sub_pos.mpr ht₀_lt, by linarith [ht.2]⟩)
  exact
    { sol := (isTwoChannelModel_iff ..).mpr
        ⟨fun t ht ↦ (hsol_pt t ht).1, fun t ht ↦ (hsol_pt t ht).2⟩
      smooth_pos := fun m ↦ contDiffOn_Ico_glue ht₀ (h₁.smooth_pos m)
        (h2_back m (h₂.smooth_pos m)) fun t ht x ↦ (hoverlap t ht x).1
      smooth_neg := fun m ↦ contDiffOn_Ico_glue ht₀ (h₁.smooth_neg m)
        (h2_back m (h₂.smooth_neg m)) fun t ht x ↦ (hoverlap t ht x).2.1
      smooth_vel := fun m ↦ contDiffOn_Ico_glue ht₀ (h₁.smooth_vel m)
        (h2_back m (h₂.smooth_vel m)) fun t ht x ↦ (hoverlap t ht x).2.2
      int_slices := fun t ht ↦ by
        by_cases htT : t < T
        · obtain ⟨hp, hn, _⟩ := hhead htT
          rw [hp, hn, (spaceDeriv_slice_eq hp).2, (spaceDeriv_slice_eq hn).2]
          exact h₁.int_slices t ⟨ht.1, htT⟩
        · have ht₀_lt : t₀ < t := ht₀.2.trans_le (not_lt.mp htT)
          obtain ⟨hp, hn, _⟩ := htail ht₀_lt
          rw [hp, hn, (spaceDeriv_slice_eq hp).2, (spaceDeriv_slice_eq hn).2]
          exact h₂.int_slices (t - t₀) ⟨sub_nonneg.mpr ht₀_lt.le, by linarith [ht.2]⟩
      int_bdd := hglue_Icc
        (fun T₁ hT₁ ↦ let ⟨L, hL⟩ := h₁.int_bdd T₁ hT₁; ⟨L, fun t ht ↦ by
          obtain ⟨hp, hn, _⟩ := hhead (ht.2.trans_lt hT₁.2)
          rw [hp, hn, (spaceDeriv_slice_eq hp).2, (spaceDeriv_slice_eq hn).2]; exact hL t ht⟩)
        (fun T₁ hT₁ ↦ let ⟨L, hL⟩ := h₂.int_bdd T₁ hT₁; ⟨L, fun s hs ↦ by
          obtain ⟨hp, hn, _⟩ := htail (by linarith [hs.1] : t₀ < t₀ + s)
          rw [hp, hn, (spaceDeriv_slice_eq hp).2, (spaceDeriv_slice_eq hn).2, add_sub_cancel_left]
          exact hL s (Ioo_subset_Icc_self hs)⟩)
        (fun h hle ↦ ⟨h.1.trans hle, h.2.1.trans hle, h.2.2.1.trans hle, h.2.2.2.trans hle⟩)
      bdd_derivs := fun T₁ hT₁ k ↦ hglue_Icc
        (fun U₁ hU₁ ↦ let ⟨B, hB⟩ := h₁.bdd_derivs U₁ hU₁ k; ⟨B, fun t ht x ↦ by
          obtain ⟨hp, hn, _⟩ := hhead (ht.2.trans_lt hU₁.2); rw [hp, hn]; exact hB t ht x⟩)
        (fun U₁ hU₁ ↦ let ⟨B, hB⟩ := h₂.bdd_derivs U₁ hU₁ k; ⟨B, fun s hs x ↦ by
          obtain ⟨hp, hn, _⟩ := htail (by linarith [hs.1] : t₀ < t₀ + s)
          rw [hp, hn, add_sub_cancel_left]; exact hB s (Ioo_subset_Icc_self hs) x⟩)
        (fun h hle x ↦ ⟨(h x).1.trans hle, (h x).2.trans hle⟩) T₁ hT₁ }

end SmoothConeSolutions

end Papers.arxiv_2604_09949

end
