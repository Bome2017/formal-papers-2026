module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengyuan Deng, Jie Gao, Kevin Lu, Feng
   Luo, Cheng Xin, "Locality Sensitive Hashing in Hyperbolic Space", arXiv:2603.19724v1,
   https://arxiv.org/abs/2603.19724v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19724.Defs
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Metric Geometry of the Poincaré Upper Half-Space `ℍ^{m+1}`

Compactness of closed hyperbolic balls and geodesic convexity / existence of midpoints in
`HyperbolicHalfSpace m`. Used by both the high-dimensional LSH upper bound (`HyperbolicHighDim`)
and the tiny-`p₂` counterexample in the lower-bound analysis (`LowerBound`).

## Main results

* `Papers.«arxiv-2603.19724».isCompact_closedBall_basepoint`: every closed hyperbolic ball
  `closedBall (basepoint m) R₀ ⊆ HyperbolicHalfSpace m` is compact.
* `Papers.«arxiv-2603.19724».exists_midpoint_closedBall`: every two points in
  `closedBall (basepoint m) R₀` have a hyperbolic midpoint inside `closedBall (basepoint m) R₀`.
* `Papers.«arxiv-2603.19724».exists_midpoint`: every two points in `HyperbolicHalfSpace m` have a
  hyperbolic midpoint.
-/

public section

namespace Papers.arxiv_2603_19724

open Real Set Metric
open scoped RealInnerProductSpace

/-- Every closed hyperbolic ball `closedBall (basepoint m) R₀` in `HyperbolicHalfSpace m` is
compact (hence totally bounded), because it embeds homeomorphically onto a closed subset of the
compact Euclidean box `[e^{-R₀}, e^{R₀}] × closedBall 0 (sinh R₀)`. -/
theorem isCompact_closedBall_basepoint {m : ℕ} (R₀ : ℝ) :
    IsCompact (closedBall (HyperbolicHalfSpace.basepoint m) R₀) := by
  by_cases hR₀ : R₀ < 0
  · rw [closedBall_eq_empty.mpr hR₀]; exact isCompact_empty
  push Not at hR₀
  let emb : HyperbolicHalfSpace m → ℝ × EuclideanSpace ℝ (Fin m) := fun p => (p.height, p.horiz)
  have hemb_cont : Continuous emb := by
    rw [continuous_iff_continuousAt]
    intro p
    rw [Metric.continuousAt_iff]
    intro ε hε
    set δ := min (1 / 2) (ε / (4 * (p.height + 1)))
    have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith [p.height_pos]))
    refine ⟨δ, hδ, fun q hq => ?_⟩
    have hcosh : Real.cosh (dist q p) ≤ Real.cosh δ :=
      Real.cosh_strictMonoOn.monotoneOn dist_nonneg hδ.le hq.le
    rw [HyperbolicHalfSpace.cosh_dist] at hcosh
    have hq_pos := q.height_pos
    have hp_pos := p.height_pos
    have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
    have hcosh_le : Real.cosh δ - 1 ≤ δ ^ 2 := by
      have h1 : Real.exp δ ≤ 1 + δ + δ ^ 2 := by
        have hb := Real.exp_bound' hδ.le (by linarith : δ ≤ 1) (n := 2) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
        norm_num at hb
        nlinarith
      have h2 : Real.exp (-δ) ≤ 1 - δ + δ ^ 2 := by
        rw [Real.exp_neg]
        have h1d : 0 < 1 + δ := by linarith
        have hexp : 1 + δ ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
        have hinv : (Real.exp δ)⁻¹ ≤ (1 + δ)⁻¹ := inv_anti₀ h1d hexp
        have hpoly : (1 + δ)⁻¹ ≤ 1 - δ + δ ^ 2 := by
          rw [inv_le_iff_one_le_mul₀ h1d]
          nlinarith [pow_nonneg hδ.le 3]
        exact hinv.trans hpoly
      rw [Real.cosh_eq]; linarith
    have hnum : ‖q.horiz - p.horiz‖ ^ 2 + (q.height - p.height) ^ 2 ≤
        2 * q.height * p.height * δ ^ 2 := by
      have h1 : (‖q.horiz - p.horiz‖ ^ 2 + (q.height - p.height) ^ 2) / (2 * q.height * p.height) ≤
          Real.cosh δ - 1 := by linarith
      rw [div_le_iff₀ (by positivity)] at h1
      nlinarith [mul_pos hq_pos hp_pos]
    have hq_le : q.height ≤ 2 * p.height := by
      have hδsq : δ ^ 2 ≤ 1 / 4 := by nlinarith
      have : (q.height - p.height) ^ 2 ≤ 2 * q.height * p.height * (1 / 4) := by
        nlinarith [sq_nonneg ‖q.horiz - p.horiz‖, mul_pos hq_pos hp_pos]
      nlinarith
    have hsq_bound : ‖q.horiz - p.horiz‖ ^ 2 + (q.height - p.height) ^ 2 ≤
        4 * p.height ^ 2 * δ ^ 2 := by nlinarith [mul_pos hp_pos (pow_pos hδ 2)]
    have h2pδ_nn : 0 ≤ 2 * p.height * δ := by positivity
    have h1 : |q.height - p.height| ≤ 2 * p.height * δ := by
      have h1sq : |q.height - p.height| ^ 2 ≤ (2 * p.height * δ) ^ 2 := by
        rw [sq_abs]; nlinarith [sq_nonneg ‖q.horiz - p.horiz‖]
      nlinarith [abs_nonneg (q.height - p.height)]
    have h2 : ‖q.horiz - p.horiz‖ ≤ 2 * p.height * δ := by
      have h2sq : ‖q.horiz - p.horiz‖ ^ 2 ≤ (2 * p.height * δ) ^ 2 := by
        nlinarith [sq_nonneg (q.height - p.height)]
      nlinarith [norm_nonneg (q.horiz - p.horiz)]
    have hbound : 2 * p.height * δ < ε := by
      have hδ2 : δ ≤ ε / (4 * (p.height + 1)) := min_le_right _ _
      have h4 : 0 < 4 * (p.height + 1) := by linarith
      have : 2 * p.height * δ ≤ 2 * p.height * (ε / (4 * (p.height + 1))) :=
        mul_le_mul_of_nonneg_left hδ2 (by linarith)
      have hlt : 2 * p.height * (ε / (4 * (p.height + 1))) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ h4]; nlinarith
      linarith
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_eq_norm]
    exact ⟨lt_of_le_of_lt h1 hbound, lt_of_le_of_lt h2 hbound⟩
  set box : Set (ℝ × EuclideanSpace ℝ (Fin m)) :=
    Icc (Real.exp (-R₀)) (Real.exp R₀) ×ˢ closedBall 0 (Real.sinh R₀)
  have hbox_comp : IsCompact box := isCompact_Icc.prod (isCompact_closedBall _ _)
  let invBox : ℝ × EuclideanSpace ℝ (Fin m) → HyperbolicHalfSpace m := fun q =>
    if hq : 0 < q.1 then ⟨q.1, q.2, hq⟩ else HyperbolicHalfSpace.basepoint m
  have hinv_cont : ContinuousOn invBox box := by
    intro q hq
    have hq1 : 0 < q.1 := lt_of_lt_of_le (Real.exp_pos _) hq.1.1
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hcont_dist : ContinuousAt (fun x : ℝ × EuclideanSpace ℝ (Fin m) =>
        Real.arcosh (1 + (‖x.2 - q.2‖ ^ 2 + (x.1 - q.1) ^ 2) / (2 * x.1 * q.1))) q := by
      have hf : ContinuousAt (fun x : ℝ × EuclideanSpace ℝ (Fin m) =>
          1 + (‖x.2 - q.2‖ ^ 2 + (x.1 - q.1) ^ 2) / (2 * x.1 * q.1)) q := by
        refine continuousAt_const.add ?_
        refine (((continuous_snd.sub continuous_const).norm.pow 2).add
          ((continuous_fst.sub continuous_const).pow 2)).continuousAt.div
          ((continuous_const.mul continuous_fst).mul continuous_const).continuousAt ?_
        positivity
      have h0 : (1 : ℝ) + (‖q.2 - q.2‖ ^ 2 + (q.1 - q.1) ^ 2) / (2 * q.1 * q.1) = 1 := by simp
      rw [Metric.continuousAt_iff] at hf ⊢
      intro η hη
      obtain ⟨r₁, hr₁, hr₁_spec⟩ := (Metric.continuousWithinAt_iff.mp
        (Real.continuousOn_arcosh 1 (le_refl 1))) η hη
      obtain ⟨r₂, hr₂, hr₂_spec⟩ := hf r₁ hr₁
      refine ⟨min r₂ (q.1 / 2), lt_min hr₂ (half_pos hq1), fun x hx => ?_⟩
      have hx_q1 : 0 < x.1 := by
        have hd : |x.1 - q.1| < q.1 / 2 := by
          have := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hx (min_le_right _ _))
          simpa [Prod.dist_eq, Real.dist_eq] using this
        linarith [(abs_lt.mp hd).1]
      have hx_ge1 : 1 ≤ 1 + (‖x.2 - q.2‖ ^ 2 + (x.1 - q.1) ^ 2) / (2 * x.1 * q.1) := by
        have : 0 ≤ (‖x.2 - q.2‖ ^ 2 + (x.1 - q.1) ^ 2) / (2 * x.1 * q.1) := by positivity
        linarith
      have hclose := hr₂_spec (lt_of_lt_of_le hx (min_le_left _ _))
      rw [h0] at hclose ⊢
      exact hr₁_spec hx_ge1 hclose
    obtain ⟨δ, hδ, hδ_spec⟩ := (Metric.continuousAt_iff.mp hcont_dist) ε hε
    refine ⟨min δ (q.1 / 2), lt_min hδ (half_pos hq1), fun x hx hxd => ?_⟩
    have hx1 : 0 < x.1 := lt_of_lt_of_le (Real.exp_pos _) hx.1.1
    have hval : dist (invBox x) (invBox q) =
        Real.arcosh (1 + (‖x.2 - q.2‖ ^ 2 + (x.1 - q.1) ^ 2) / (2 * x.1 * q.1)) := by
      simp only [invBox, hx1, hq1, ↓reduceDIte, HyperbolicHalfSpace.dist_eq_arcosh]
    have hspec := hδ_spec (lt_of_lt_of_le hxd (min_le_left _ _))
    have h0 : Real.arcosh (1 + (‖q.2 - q.2‖ ^ 2 + (q.1 - q.1) ^ 2) / (2 * q.1 * q.1)) = 0 := by
      simp [Real.arcosh_zero]
    rw [h0, Real.dist_eq, sub_zero, abs_of_nonneg (by
      apply Real.arcosh_nonneg
      have : 0 ≤ (‖x.2 - q.2‖ ^ 2 + (x.1 - q.1) ^ 2) / (2 * x.1 * q.1) := by positivity
      linarith)] at hspec
    rwa [hval]
  have hsub_box : emb '' closedBall (HyperbolicHalfSpace.basepoint m) R₀ ⊆ box := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨h1, h2, h3⟩ := HyperbolicHalfSpace.mem_closedBall_basepoint_bounds hR₀ hp
    exact ⟨⟨h1, h2⟩, by simpa [mem_closedBall_zero_iff] using h3⟩
  have himg_closed : IsClosed (emb '' closedBall (HyperbolicHalfSpace.basepoint m) R₀) := by
    have heq : emb '' closedBall (HyperbolicHalfSpace.basepoint m) R₀ =
        box ∩ {q : ℝ × EuclideanSpace ℝ (Fin m) |
          dist (invBox q) (HyperbolicHalfSpace.basepoint m) ≤ R₀} := by
      ext q
      constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨hsub_box ⟨p, hp, rfl⟩, ?_⟩
        simp only [Set.mem_ofPred_eq, invBox, emb, p.height_pos, ↓reduceDIte]
        exact mem_closedBall.mp hp
      · rintro ⟨hqb, hqd⟩
        have hq1 : 0 < q.1 := lt_of_lt_of_le (Real.exp_pos _) hqb.1.1
        refine ⟨⟨q.1, q.2, hq1⟩, ?_, rfl⟩
        simpa [invBox, hq1, mem_closedBall] using hqd
    rw [heq]
    have hcont_d : ContinuousOn (fun q => dist (invBox q) (HyperbolicHalfSpace.basepoint m)) box :=
      (continuous_id.dist continuous_const).comp_continuousOn hinv_cont
    exact hcont_d.preimage_isClosed_of_isClosed hbox_comp.isClosed isClosed_Iic
  have hcomp_img : IsCompact (emb '' closedBall (HyperbolicHalfSpace.basepoint m) R₀) :=
    hbox_comp.of_isClosed_subset himg_closed hsub_box
  have hinv_img : invBox '' (emb '' closedBall (HyperbolicHalfSpace.basepoint m) R₀) =
      closedBall (HyperbolicHalfSpace.basepoint m) R₀ := by
    ext p
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      simpa [invBox, emb, q.height_pos] using hq
    · intro hp
      exact ⟨emb p, ⟨p, hp, rfl⟩, by simp [invBox, emb, p.height_pos]⟩
  rw [← hinv_img]
  exact hcomp_img.image_of_continuousOn (hinv_cont.mono hsub_box)

/-- Hyperbolic midpoint in `HyperbolicHalfSpace m`: every two points `p, q` in
`closedBall (basepoint m) R₀` have a midpoint `mid ∈ closedBall (basepoint m) R₀` with
`dist p mid = dist p q / 2` and `dist mid q = dist p q / 2`. -/
theorem exists_midpoint_closedBall {m : ℕ} {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    {p q : HyperbolicHalfSpace m}
    (hp : p ∈ closedBall (HyperbolicHalfSpace.basepoint m) R₀)
    (hq : q ∈ closedBall (HyperbolicHalfSpace.basepoint m) R₀) :
    ∃ mid ∈ closedBall (HyperbolicHalfSpace.basepoint m) R₀,
      dist p mid = dist p q / 2 ∧ dist mid q = dist p q / 2 := by
  set v : EuclideanSpace ℝ (Fin m) := q.horiz - p.horiz
  set L := ‖v‖
  by_cases hL : L = 0
  · have hv0 : p.horiz = q.horiz := (sub_eq_zero.mp (norm_eq_zero.mp hL)).symm
    set mid : HyperbolicHalfSpace m := ⟨√(p.height * q.height), p.horiz,
      Real.sqrt_pos.mpr (mul_pos p.height_pos q.height_pos)⟩
    have hdist_vert (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
        dist (⟨a, p.horiz, ha⟩ : HyperbolicHalfSpace m) ⟨b, p.horiz, hb⟩ =
          |Real.log a - Real.log b| := by
      have hcosh : Real.cosh |Real.log a - Real.log b| = 1 + (a - b) ^ 2 / (2 * a * b) := by
        rw [Real.cosh_abs, Real.cosh_eq, Real.exp_sub, neg_sub, Real.exp_sub,
          Real.exp_log ha, Real.exp_log hb]
        field_simp; ring
      rw [← Real.cosh_injOn.eq_iff dist_nonneg (abs_nonneg _), HyperbolicHalfSpace.cosh_dist,
        hcosh]
      simp
    have hq_eq : q = ⟨q.height, p.horiz, q.height_pos⟩ := HyperbolicHalfSpace.ext rfl hv0.symm
    have hpm : dist p mid = dist p q / 2 := by
      rw [hq_eq, hdist_vert p.height √(p.height * q.height) p.height_pos mid.height_pos,
        hdist_vert p.height q.height p.height_pos q.height_pos,
        Real.log_sqrt (mul_pos p.height_pos q.height_pos).le,
        Real.log_mul p.height_pos.ne' q.height_pos.ne',
        show Real.log p.height - (Real.log p.height + Real.log q.height) / 2 =
          (Real.log p.height - Real.log q.height) / 2 by ring,
        abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have hmq : dist mid q = dist p q / 2 := by
      rw [hq_eq, hdist_vert √(p.height * q.height) q.height mid.height_pos q.height_pos,
        hdist_vert p.height q.height p.height_pos q.height_pos,
        Real.log_sqrt (mul_pos p.height_pos q.height_pos).le,
        Real.log_mul p.height_pos.ne' q.height_pos.ne',
        show (Real.log p.height + Real.log q.height) / 2 - Real.log q.height =
          (Real.log p.height - Real.log q.height) / 2 by ring,
        abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have hmid_mem : mid ∈ closedBall (HyperbolicHalfSpace.basepoint m) R₀ := by
      rw [mem_closedBall, ← Real.cosh_strictMonoOn.le_iff_le dist_nonneg hR₀,
        HyperbolicHalfSpace.cosh_dist]
      have hcp : 1 + (‖p.horiz‖ ^ 2 + (p.height - 1) ^ 2) / (2 * p.height) ≤ Real.cosh R₀ := by
        have := Real.cosh_strictMonoOn.monotoneOn dist_nonneg hR₀ (mem_closedBall.mp hp)
        rw [HyperbolicHalfSpace.cosh_dist] at this
        simpa [HyperbolicHalfSpace.height_basepoint, HyperbolicHalfSpace.horiz_basepoint] using this
      have hcq : 1 + (‖p.horiz‖ ^ 2 + (q.height - 1) ^ 2) / (2 * q.height) ≤ Real.cosh R₀ := by
        have := Real.cosh_strictMonoOn.monotoneOn dist_nonneg hR₀ (mem_closedBall.mp hq)
        rw [HyperbolicHalfSpace.cosh_dist, ← hv0] at this
        simpa [HyperbolicHalfSpace.height_basepoint, HyperbolicHalfSpace.horiz_basepoint] using this
      simp only [HyperbolicHalfSpace.height_basepoint, HyperbolicHalfSpace.horiz_basepoint,
        sub_zero, mul_one]
      have hp0 := p.height_pos
      have hq0 := q.height_pos
      have hsq_pq : 0 < √(p.height * q.height) := Real.sqrt_pos.mpr (mul_pos hp0 hq0)
      have hp1 : ‖p.horiz‖ ^ 2 + p.height ^ 2 + 1 ≤ 2 * Real.cosh R₀ * p.height := by
        have h : (‖p.horiz‖ ^ 2 + (p.height - 1) ^ 2) / (2 * p.height) ≤ Real.cosh R₀ - 1 := by
          linarith
        rw [div_le_iff₀ (by positivity)] at h; linarith
      have hq1 : ‖p.horiz‖ ^ 2 + q.height ^ 2 + 1 ≤ 2 * Real.cosh R₀ * q.height := by
        have h : (‖p.horiz‖ ^ 2 + (q.height - 1) ^ 2) / (2 * q.height) ≤ Real.cosh R₀ - 1 := by
          linarith
        rw [div_le_iff₀ (by positivity)] at h; linarith
      have hcs : (‖p.horiz‖ ^ 2 + 1 + p.height * q.height) ^ 2 ≤
          (‖p.horiz‖ ^ 2 + p.height ^ 2 + 1) * (‖p.horiz‖ ^ 2 + q.height ^ 2 + 1) := by
        nlinarith [sq_nonneg (p.height - q.height), sq_nonneg ‖p.horiz‖]
      have hprod : (‖p.horiz‖ ^ 2 + p.height ^ 2 + 1) * (‖p.horiz‖ ^ 2 + q.height ^ 2 + 1) ≤
          (2 * Real.cosh R₀ * √(p.height * q.height)) ^ 2 := by
        have h1 : (2 * Real.cosh R₀ * √(p.height * q.height)) ^ 2 =
            (2 * Real.cosh R₀ * p.height) * (2 * Real.cosh R₀ * q.height) := by
          rw [mul_pow, Real.sq_sqrt (mul_pos hp0 hq0).le]; ring
        rw [h1]
        exact mul_le_mul hp1 hq1 (by positivity) (by positivity)
      have hlin : ‖p.horiz‖ ^ 2 + 1 + p.height * q.height ≤
          2 * Real.cosh R₀ * √(p.height * q.height) := by
        have hsq_le := hcs.trans hprod
        have hnn1 : 0 ≤ ‖p.horiz‖ ^ 2 + 1 + p.height * q.height := by positivity
        have hnn2 : 0 ≤ 2 * Real.cosh R₀ * √(p.height * q.height) := by positivity
        nlinarith
      have hmid_eq : 1 + (‖mid.horiz‖ ^ 2 + (mid.height - 1) ^ 2) / (2 * mid.height) =
          (‖p.horiz‖ ^ 2 + 1 + p.height * q.height) / (2 * √(p.height * q.height)) := by
        dsimp only [mid]
        have hsq : √(p.height * q.height) ^ 2 = p.height * q.height :=
          Real.sq_sqrt (mul_pos hp0 hq0).le
        field_simp [hsq_pq.ne']
        linarith
      rw [hmid_eq, div_le_iff₀ (by positivity)]
      linarith
    exact ⟨mid, hmid_mem, hpm, hmq⟩
  · have hLpos : 0 < L := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hL)
    set u : EuclideanSpace ℝ (Fin m) := L⁻¹ • v
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hLpos.le, inv_mul_cancel₀ hLpos.ne']
    let emb2 : HyperbolicHalfSpace 1 → HyperbolicHalfSpace m :=
      fun w => ⟨w.height, p.horiz + w.horiz 0 • u, w.height_pos⟩
    have hemb2_iso : Isometry emb2 := Isometry.of_dist_eq fun a b => by
      rw [HyperbolicHalfSpace.dist_eq_arcosh, HyperbolicHalfSpace.dist_eq_arcosh]
      congr 2
      have h1 : (p.horiz + a.horiz 0 • u) - (p.horiz + b.horiz 0 • u) =
          (a.horiz 0 - b.horiz 0) • u := by
        rw [add_sub_add_left_eq_sub, ← sub_smul]
      have h2 : ‖a.horiz - b.horiz‖ ^ 2 = (a.horiz 0 - b.horiz 0) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]; simp
      dsimp only [emb2]
      rw [h1, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs, h2]
    set p1 : HyperbolicHalfSpace 1 := ⟨p.height, 0, p.height_pos⟩
    set q1 : HyperbolicHalfSpace 1 := ⟨q.height, WithLp.toLp 2 (fun _ => L), q.height_pos⟩
    have hp1_eq : emb2 p1 = p := by
      ext
      · rfl
      · simp [emb2, p1]
    have hq1_eq : emb2 q1 = q := by
      apply HyperbolicHalfSpace.ext
      · rfl
      · change p.horiz + L • (L⁻¹ • (q.horiz - p.horiz)) = q.horiz
        rw [smul_smul, mul_inv_cancel₀ hLpos.ne', one_smul, add_sub_cancel]
    set pd := halfSpaceOneIsoPoincareDisk2 p1
    set qd := halfSpaceOneIsoPoincareDisk2 q1
    set pH := poincareToHyperboloid pd
    set qH := poincareToHyperboloid qd
    set r := dist pd qd
    set c2 := 2 * Real.cosh (r / 2)
    have hc2 : 0 < c2 := by positivity
    have hpxy : -minkowskiInner pH.toVec qH.toVec = Real.cosh r :=
      neg_minkowskiInner_poincareToHyperboloid pd qd
    have hdouble : 2 + 2 * Real.cosh r = c2 ^ 2 := by
      have h := Real.cosh_two_mul (r / 2)
      rw [show 2 * (r / 2) = r by ring] at h
      dsimp only [c2]; linarith [h, Real.cosh_sq_sub_sinh_sq (r / 2)]
    set mH : Hyperboloid2 := {
      x₀ := (pH.x₀ + qH.x₀) / c2
      x₁ := (pH.x₁ + qH.x₁) / c2
      x₂ := (pH.x₂ + qH.x₂) / c2
      x₀_pos := div_pos (add_pos pH.x₀_pos qH.x₀_pos) hc2
      on_sheet := by
        have hc2ne : c2 ≠ 0 := hc2.ne'
        have hp_s := pH.on_sheet
        have hq_s := qH.on_sheet
        simp only [minkowskiInner_eq, Hyperboloid2.toVec_fst, Hyperboloid2.toVec_snd_fst,
          Hyperboloid2.toVec_snd_snd] at hpxy
        field_simp
        nlinarith [hp_s, hq_s, hpxy, hdouble]
    }
    set md : PoincareDisk2 := poincareToHyperboloid.symm mH
    set m1 : HyperbolicHalfSpace 1 := halfSpaceOneIsoPoincareDisk2.symm md
    set mid : HyperbolicHalfSpace m := emb2 m1
    have hmd_p : dist pd md = r / 2 := by
      rw [← Real.cosh_injOn.eq_iff dist_nonneg (by positivity : 0 ≤ r / 2),
        ← neg_minkowskiInner_poincareToHyperboloid]
      simp only [md, Equiv.apply_symm_apply, mH, minkowskiInner_eq, Hyperboloid2.toVec_fst,
        Hyperboloid2.toVec_snd_fst, Hyperboloid2.toVec_snd_snd]
      have hp_s := pH.on_sheet
      simp only [minkowskiInner_eq, Hyperboloid2.toVec_fst, Hyperboloid2.toVec_snd_fst,
        Hyperboloid2.toVec_snd_snd] at hpxy
      have hc2ne : c2 ≠ 0 := hc2.ne'
      have hdouble2 : 1 + Real.cosh r = 2 * Real.cosh (r / 2) ^ 2 := by linarith
      dsimp only [c2] at hc2ne ⊢
      field_simp
      nlinarith [hp_s, hpxy, hdouble2]
    have hmd_q : dist md qd = r / 2 := by
      rw [dist_comm, ← Real.cosh_injOn.eq_iff dist_nonneg (by positivity : 0 ≤ r / 2),
        ← neg_minkowskiInner_poincareToHyperboloid]
      simp only [md, Equiv.apply_symm_apply, mH, minkowskiInner_eq, Hyperboloid2.toVec_fst,
        Hyperboloid2.toVec_snd_fst, Hyperboloid2.toVec_snd_snd]
      have hq_s := qH.on_sheet
      simp only [minkowskiInner_eq, Hyperboloid2.toVec_fst, Hyperboloid2.toVec_snd_fst,
        Hyperboloid2.toVec_snd_snd] at hpxy
      have hc2ne : c2 ≠ 0 := hc2.ne'
      have hdouble2 : 1 + Real.cosh r = 2 * Real.cosh (r / 2) ^ 2 := by linarith
      dsimp only [c2] at hc2ne ⊢
      field_simp
      nlinarith [hq_s, hpxy, hdouble2]
    have hpm : dist p mid = dist p q / 2 := by
      have h1 : dist p mid = dist pd md := by
        rw [← hp1_eq, hemb2_iso.dist_eq, ← halfSpaceOneIsoPoincareDisk2.dist_eq]
        simp [pd, m1]
      have h2 : dist p q = r := by
        rw [← hp1_eq, ← hq1_eq, hemb2_iso.dist_eq, ← halfSpaceOneIsoPoincareDisk2.dist_eq]
      rw [h1, h2, hmd_p]
    have hmq : dist mid q = dist p q / 2 := by
      have h1 : dist mid q = dist md qd := by
        rw [← hq1_eq, hemb2_iso.dist_eq, ← halfSpaceOneIsoPoincareDisk2.dist_eq]
        simp [qd, m1]
      have h2 : dist p q = r := by
        rw [← hp1_eq, ← hq1_eq, hemb2_iso.dist_eq, ← halfSpaceOneIsoPoincareDisk2.dist_eq]
      rw [h1, h2, hmd_q]
    have hlin_cosh (w : HyperbolicHalfSpace 1) :
        let H := poincareToHyperboloid (halfSpaceOneIsoPoincareDisk2 w)
        Real.cosh (dist (emb2 w) (HyperbolicHalfSpace.basepoint m)) =
          H.x₀ - ⟪p.horiz, u⟫ * H.x₂ + (‖p.horiz‖ ^ 2 / 2) * (H.x₀ - H.x₁) := by
      intro H
      obtain ⟨hx0, hx1, hx2⟩ := poincareToHyperboloid_halfSpaceOne w
      have hy : 0 < w.height := w.height_pos
      rw [HyperbolicHalfSpace.cosh_dist]
      simp only [HyperbolicHalfSpace.height_basepoint, HyperbolicHalfSpace.horiz_basepoint,
        sub_zero, mul_one, emb2]
      have hnsq : ‖p.horiz + w.horiz 0 • u‖ ^ 2 =
          ‖p.horiz‖ ^ 2 + 2 * ⟪p.horiz, u⟫ * w.horiz 0 + w.horiz 0 ^ 2 := by
        rw [norm_add_sq_real, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs,
          real_inner_smul_right]
        ring
      rw [hnsq, hx0, hx1, hx2]
      field_simp [hy.ne']
      ring
    have hmid_mem : mid ∈ closedBall (HyperbolicHalfSpace.basepoint m) R₀ := by
      rw [mem_closedBall, ← Real.cosh_strictMonoOn.le_iff_le dist_nonneg hR₀]
      have hm_lin := hlin_cosh m1
      have hp_lin := hlin_cosh p1
      have hq_lin := hlin_cosh q1
      rw [hp1_eq] at hp_lin
      rw [hq1_eq] at hq_lin
      have hmid_eq : poincareToHyperboloid (halfSpaceOneIsoPoincareDisk2 m1) = mH := by
        simp [m1, md]
      rw [hmid_eq] at hm_lin
      have hcp : Real.cosh (dist p (HyperbolicHalfSpace.basepoint m)) ≤ Real.cosh R₀ :=
        Real.cosh_strictMonoOn.monotoneOn dist_nonneg hR₀ (mem_closedBall.mp hp)
      have hcq : Real.cosh (dist q (HyperbolicHalfSpace.basepoint m)) ≤ Real.cosh R₀ :=
        Real.cosh_strictMonoOn.monotoneOn dist_nonneg hR₀ (mem_closedBall.mp hq)
      have hcomb : Real.cosh (dist mid (HyperbolicHalfSpace.basepoint m)) =
          (Real.cosh (dist p (HyperbolicHalfSpace.basepoint m)) +
            Real.cosh (dist q (HyperbolicHalfSpace.basepoint m))) / c2 := by
        dsimp only [mid]
        rw [hm_lin, hp_lin, hq_lin]
        change (pH.x₀ + qH.x₀) / c2 - ⟪p.horiz, u⟫ * ((pH.x₂ + qH.x₂) / c2) +
            ‖p.horiz‖ ^ 2 / 2 * ((pH.x₀ + qH.x₀) / c2 - (pH.x₁ + qH.x₁) / c2) =
          ((pH.x₀ - ⟪p.horiz, u⟫ * pH.x₂ + ‖p.horiz‖ ^ 2 / 2 * (pH.x₀ - pH.x₁)) +
            (qH.x₀ - ⟪p.horiz, u⟫ * qH.x₂ + ‖p.horiz‖ ^ 2 / 2 * (qH.x₀ - qH.x₁))) / c2
        field_simp [hc2.ne']
        ring
      have hc2_ge2 : 2 ≤ c2 := by dsimp only [c2]; linarith [Real.one_le_cosh (r / 2)]
      rw [hcomb, div_le_iff₀ hc2]
      nlinarith [Real.cosh_pos R₀]
    exact ⟨mid, hmid_mem, hpm, hmq⟩

/-- Every pair of points `p, q` in `HyperbolicHalfSpace m` has a hyperbolic midpoint. -/
theorem exists_midpoint {m : ℕ} (p q : HyperbolicHalfSpace m) :
    ∃ mid : HyperbolicHalfSpace m, dist p mid = dist p q / 2 ∧ dist mid q = dist p q / 2 := by
  set R₀ := max (dist p (HyperbolicHalfSpace.basepoint m))
    (dist q (HyperbolicHalfSpace.basepoint m))
  have hR₀ : 0 ≤ R₀ := le_trans dist_nonneg (le_max_left _ _)
  obtain ⟨mid, _, h1, h2⟩ := exists_midpoint_closedBall hR₀
    (mem_closedBall.mpr (le_max_left _ _)) (mem_closedBall.mpr (le_max_right _ _))
  exact ⟨mid, h1, h2⟩

end Papers.arxiv_2603_19724
