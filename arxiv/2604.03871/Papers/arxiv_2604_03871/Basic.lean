module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianwei Li, Daniel Ovalle, Barnabas Poczos,
   Carl Laird, Ignacio Grossmann, Javier Pena, "Efficient Convexification of Kolmogorov-Arnold
   Networks with Polynomial Functional Forms Via a Continuous Graham Scan Approach",
   arXiv:2604.03871, https://arxiv.org/abs/2604.03871. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.NonconvexEnvelope
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Background Definitions: Convex Envelopes, Restricted Conjugates, and Discrete Graham Scan

Formalizes Section 2 of `arXiv:2604.03871`:
- Interval ordering `IntervalLe` (`\label{assump:note}` item (5)).
- Convex relaxations, convex envelopes, and concave envelopes over intervals (`\label{assump:note}`
  item (2)), built directly on `Convex.IsConvexMinorantOn`, `Convex.IsConvexEnvelopeOn`, and
  `Convex.convexEnvelopeOf`.
- Restricted Legendre--Fenchel convex conjugate `restrictedConj` (`\label{assump:note}` items
  (3)-(4)) with attainment, continuity, and convexity on compact sets.
- Classical discrete Graham scan for the lower convex hull of sorted planar points.
-/

public section

namespace Papers.arxiv_2604_03871

open Set Filter Topology

/-! ### 1. Interval Ordering (`\label{assump:note}` item (5)) -/

/-- Elementwise interval ordering `S ≤ T`: every `s ∈ S` satisfies `s ≤ t` for every `t ∈ T`. -/
@[expose] def IntervalLe (S T : Set ℝ) : Prop :=
  ∀ s ∈ S, ∀ t ∈ T, s ≤ t

theorem intervalLe_def (S T : Set ℝ) :
    IntervalLe S T ↔ ∀ s ∈ S, ∀ t ∈ T, s ≤ t := Iff.rfl

theorem intervalLe_Icc_iff {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    IntervalLe (Icc a b) (Icc c d) ↔ b ≤ c := by
  refine ⟨fun h ↦ h b ⟨hab, le_rfl⟩ c ⟨le_rfl, hcd⟩, fun hbc s hs t ht ↦ ?_⟩
  exact hs.2.trans (hbc.trans ht.1)

theorem disjoint_and_intervalLe_Icc_iff {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    Disjoint (Icc a b) (Icc c d) ∧ IntervalLe (Icc a b) (Icc c d) ↔ b < c := by
  rw [intervalLe_Icc_iff hab hcd]
  refine ⟨fun ⟨hdisj, hbc⟩ ↦ lt_of_le_of_ne hbc fun heq ↦ ?_, fun hbc ↦ ⟨?_, hbc.le⟩⟩
  · subst heq
    exact Set.disjoint_left.mp hdisj ⟨hab, le_rfl⟩ ⟨le_rfl, hcd⟩
  · rw [Set.disjoint_left]
    intro x hx1 hx2
    linarith [hx1.2, hx2.1]

/-! ### 2. Convex Relaxations, Convex Envelopes, and Concave Envelopes -/

/-- `g` is a convex relaxation of `f` over `I` (`\label{assump:note}` item (2)). -/
abbrev IsConvexRelaxation (I : Set ℝ) (f g : ℝ → ℝ) : Prop :=
  Convex.IsConvexMinorantOn I f g

/-- `g` is the tightest convex relaxation (convex envelope) of `f` over `I`. -/
abbrev IsConvexEnvelope (I : Set ℝ) (f g : ℝ → ℝ) : Prop :=
  Convex.IsConvexEnvelopeOn I f g

/-- Canonical convex envelope `e_I f` of `f` over `I`. -/
@[expose] noncomputable def convexEnv (I : Set ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Convex.convexEnvelopeOf I f x

theorem convexEnv_def (I : Set ℝ) (f : ℝ → ℝ) (x : ℝ) :
    convexEnv I f x = Convex.convexEnvelopeOf I f x := rfl

/-- Canonical concave envelope `E_I f(x) := - e_I(-f)(x)` of `f` over `I`. -/
@[expose] noncomputable def concaveEnv (I : Set ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -Convex.convexEnvelopeOf I (fun y ↦ -f y) x

theorem concaveEnv_def (I : Set ℝ) (f : ℝ → ℝ) (x : ℝ) :
    concaveEnv I f x = -Convex.convexEnvelopeOf I (fun y ↦ -f y) x := rfl

theorem convexEnv_le_of_mem {I : Set ℝ} {f : ℝ → ℝ} (hb : BddBelow (f '' I))
    {x : ℝ} (hx : x ∈ I) : convexEnv I f x ≤ f x :=
  Convex.convexEnvelopeOf_le_of_mem hb hx

theorem le_convexEnv_of_mem {I : Set ℝ} {f g : ℝ → ℝ} (hI : Convex ℝ I)
    (hg : IsConvexRelaxation I f g) {x : ℝ} (hx : x ∈ I) : g x ≤ convexEnv I f x := by
  have hx' : x ∈ convexHull ℝ I := by rwa [hI.convexHull_eq]
  exact Convex.le_convexEnvelopeOf_of_mem ((Convex.isConvexMinorantOf_of_convex hI).mpr hg) hx'

theorem convexOn_convexEnv {I : Set ℝ} {f : ℝ → ℝ} (hI : Convex ℝ I) (hb : BddBelow (f '' I)) :
    ConvexOn ℝ I (convexEnv I f) := by
  have hc := Convex.convexOn_convexEnvelopeOf hb
  rwa [hI.convexHull_eq] at hc

theorem isConvexEnvelope_convexEnv {I : Set ℝ} {f : ℝ → ℝ} (hI : Convex ℝ I)
    (hb : BddBelow (f '' I)) : IsConvexEnvelope I f (convexEnv I f) :=
  (Convex.isConvexEnvelopeOf_of_convex hI).mp (Convex.isConvexEnvelopeOf_convexEnvelopeOf hb)

theorem IsConvexEnvelope.eqOn_convexEnv {I : Set ℝ} {f g : ℝ → ℝ} (hI : Convex ℝ I)
    (hg : IsConvexEnvelope I f g) : EqOn g (convexEnv I f) I := by
  have heq := ((Convex.isConvexEnvelopeOf_of_convex hI).mpr hg).eqOn_convexEnvelopeOf
  rwa [hI.convexHull_eq] at heq

theorem le_concaveEnv_of_mem {I : Set ℝ} {f : ℝ → ℝ} (hb : BddAbove (f '' I))
    {x : ℝ} (hx : x ∈ I) : f x ≤ concaveEnv I f x := by
  have hb' : BddBelow ((fun y ↦ -f y) '' I) := by
    obtain ⟨M, hM⟩ := hb
    exact ⟨-M, by rintro _ ⟨y, hy, rfl⟩; exact neg_le_neg (hM ⟨y, hy, rfl⟩)⟩
  have h := Convex.convexEnvelopeOf_le_of_mem hb' hx
  rw [concaveEnv_def]
  linarith

theorem concaveEnv_le_of_mem {I : Set ℝ} {f h : ℝ → ℝ} (hI : Convex ℝ I)
    (hh : ConcaveOn ℝ I h) (hle : ∀ x ∈ I, f x ≤ h x) {x : ℝ} (hx : x ∈ I) :
    concaveEnv I f x ≤ h x := by
  have hm : IsConvexRelaxation I (fun y ↦ -f y) (fun y ↦ -h y) :=
    ⟨hh.neg, fun y hy ↦ neg_le_neg (hle y hy)⟩
  have hle' := le_convexEnv_of_mem hI hm hx
  rw [convexEnv_def] at hle'
  rw [concaveEnv_def]
  linarith

theorem concaveOn_concaveEnv {I : Set ℝ} {f : ℝ → ℝ} (hI : Convex ℝ I) (hb : BddAbove (f '' I)) :
    ConcaveOn ℝ I (concaveEnv I f) := by
  have hb' : BddBelow ((fun y ↦ -f y) '' I) := by
    obtain ⟨M, hM⟩ := hb
    exact ⟨-M, by rintro _ ⟨y, hy, rfl⟩; exact neg_le_neg (hM ⟨y, hy, rfl⟩)⟩
  exact (convexOn_convexEnv hI hb').neg.congr fun x _ ↦ by
    simp [concaveEnv_def, convexEnv_def]

/-- For a continuous function on `[a, b]`, its convex envelope agrees with `f` at `a`. -/
theorem convexEnv_Icc_left {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    convexEnv (Icc a b) f a = f a := by
  have hb : BddBelow (f '' Icc a b) := isCompact_Icc.bddBelow_image hf
  refine le_antisymm (convexEnv_le_of_mem hb ⟨le_rfl, hab⟩) ?_
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [convexEnv_def]
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨M, hM⟩ := hb
    have hcont := (hf a ⟨le_rfl, hab⟩).eventually (Metric.ball_mem_nhds (f a) hε)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hcont
    obtain ⟨δ, hδ, hball⟩ := hcont
    set s : ℝ := -max 0 ((f a - ε - M) / δ)
    have hs_nonpos : s ≤ 0 := neg_nonpos.mpr (le_max_left _ _)
    have hs_bound : f a - ε + s * δ ≤ M := by
      have h1 : (f a - ε - M) / δ ≤ -s := by simp [s]
      have h2 : f a - ε - M ≤ -s * δ := (div_le_iff₀ hδ).mp h1
      linarith
    let g : ℝ → ℝ := fun x ↦ f a - ε + s * (x - a)
    have hg_conv : ConvexOn ℝ (Icc a b) g := by
      refine ⟨convex_Icc a b, fun x _ y _ u v _ _ huv ↦ ?_⟩
      dsimp [g]
      calc f a - ε + s * (u * x + v * y - a)
          = (u + v) * (f a - ε - s * a) + s * (u * x + v * y) := by rw [huv]; ring
        _ ≤ u * (f a - ε + s * (x - a)) + v * (f a - ε + s * (y - a)) := by
            linarith [show (u + v) * (f a - ε - s * a) + s * (u * x + v * y) =
              u * (f a - ε + s * (x - a)) + v * (f a - ε + s * (y - a)) by ring]
    have hg_le : ∀ x ∈ Icc a b, g x ≤ f x := by
      intro x hx
      by_cases hxa : x - a < δ
      · have hdist : dist x a < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
          exact hxa
        have hfx := Real.dist_eq (f x) (f a) ▸ Metric.mem_ball.mp (hball hdist hx)
        have hfa : f a - ε ≤ f x := by linarith [(abs_sub_lt_iff.mp hfx).2]
        have hmul : s * (x - a) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hs_nonpos (sub_nonneg.mpr hx.1)
        dsimp [g]
        linarith
      · push Not at hxa
        have hmul : s * (x - a) ≤ s * δ := mul_le_mul_of_nonpos_left hxa hs_nonpos
        have hfx : M ≤ f x := hM ⟨x, hx, rfl⟩
        dsimp [g]
        linarith
    have hga : g a ≤ convexEnv (Icc a b) f a :=
      le_convexEnv_of_mem (convex_Icc a b) ⟨hg_conv, hg_le⟩ ⟨le_rfl, hab⟩
    dsimp [g] at hga
    simp only [sub_self, mul_zero, add_zero] at hga
    linarith

/-- For a continuous function on `[a, b]`, its convex envelope agrees with `f` at `b`. -/
theorem convexEnv_Icc_right {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    convexEnv (Icc a b) f b = f b := by
  have hb : BddBelow (f '' Icc a b) := isCompact_Icc.bddBelow_image hf
  refine le_antisymm (convexEnv_le_of_mem hb ⟨hab, le_rfl⟩) ?_
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [convexEnv_def]
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨M, hM⟩ := hb
    have hcont := (hf b ⟨hab, le_rfl⟩).eventually (Metric.ball_mem_nhds (f b) hε)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hcont
    obtain ⟨δ, hδ, hball⟩ := hcont
    set s : ℝ := max 0 ((f b - ε - M) / δ)
    have hs_nonneg : 0 ≤ s := le_max_left _ _
    have hs_bound : f b - ε - s * δ ≤ M := by
      have h1 : (f b - ε - M) / δ ≤ s := le_max_right _ _
      have h2 : f b - ε - M ≤ s * δ := (div_le_iff₀ hδ).mp h1
      linarith
    let g : ℝ → ℝ := fun x ↦ f b - ε + s * (x - b)
    have hg_conv : ConvexOn ℝ (Icc a b) g := by
      refine ⟨convex_Icc a b, fun x _ y _ u v _ _ huv ↦ ?_⟩
      dsimp [g]
      calc f b - ε + s * (u * x + v * y - b)
          = (u + v) * (f b - ε - s * b) + s * (u * x + v * y) := by rw [huv]; ring
        _ ≤ u * (f b - ε + s * (x - b)) + v * (f b - ε + s * (y - b)) := by
            linarith [show (u + v) * (f b - ε - s * b) + s * (u * x + v * y) =
              u * (f b - ε + s * (x - b)) + v * (f b - ε + s * (y - b)) by ring]
    have hg_le : ∀ x ∈ Icc a b, g x ≤ f x := by
      intro x hx
      by_cases hbx : b - x < δ
      · have hdist : dist x b < δ := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.2)]
          exact hbx
        have hfx := Real.dist_eq (f x) (f b) ▸ Metric.mem_ball.mp (hball hdist hx)
        have hfb : f b - ε ≤ f x := by linarith [(abs_sub_lt_iff.mp hfx).2]
        have hmul : s * (x - b) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hs_nonneg (sub_nonpos.mpr hx.2)
        dsimp [g]
        linarith
      · push Not at hbx
        have hmul : s * (x - b) ≤ -s * δ := by nlinarith
        have hfx : M ≤ f x := hM ⟨x, hx, rfl⟩
        dsimp [g]
        linarith
    have hgb : g b ≤ convexEnv (Icc a b) f b :=
      le_convexEnv_of_mem (convex_Icc a b) ⟨hg_conv, hg_le⟩ ⟨hab, le_rfl⟩
    dsimp [g] at hgb
    simp only [sub_self, mul_zero, add_zero] at hgb
    linarith

/-! ### 3. Restricted Convex Conjugate (`\label{assump:note}` items (3)-(4)) -/

/-- Convex conjugate `f|_I^*(s) := sup_{x ∈ I} (s * x - f x)` of `f` restricted to `I`. -/
@[expose] noncomputable def restrictedConj (I : Set ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  sSup ((fun x ↦ s * x - f x) '' I)

theorem restrictedConj_def (I : Set ℝ) (f : ℝ → ℝ) (s : ℝ) :
    restrictedConj I f s = sSup ((fun x ↦ s * x - f x) '' I) := rfl

theorem bddAbove_restrictedConj_image {I : Set ℝ} {f : ℝ → ℝ}
    (hI : IsCompact I) (hf : ContinuousOn f I) (s : ℝ) :
    BddAbove ((fun x ↦ s * x - f x) '' I) :=
  hI.bddAbove_image ((continuous_const.mul continuous_id).continuousOn.sub hf)

theorem exists_argmax_restrictedConj {I : Set ℝ} {f : ℝ → ℝ}
    (hne : I.Nonempty) (hI : IsCompact I) (hf : ContinuousOn f I) (s : ℝ) :
    ∃ x₀ ∈ I, restrictedConj I f s = s * x₀ - f x₀ ∧ ∀ x ∈ I, s * x - f x ≤ s * x₀ - f x₀ := by
  have hcont : ContinuousOn (fun x ↦ s * x - f x) I :=
    (continuous_const.mul continuous_id).continuousOn.sub hf
  obtain ⟨x₀, hx₀, hmax⟩ := hI.exists_isMaxOn hne hcont
  refine ⟨x₀, hx₀, ?_, fun x hx ↦ hmax hx⟩
  exact le_antisymm
    (csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hmax hx))
    (le_csSup (bddAbove_restrictedConj_image hI hf s) ⟨x₀, hx₀, rfl⟩)

theorem le_restrictedConj {I : Set ℝ} {f : ℝ → ℝ}
    (hI : IsCompact I) (hf : ContinuousOn f I) {x : ℝ} (hx : x ∈ I) (s : ℝ) :
    s * x - f x ≤ restrictedConj I f s :=
  le_csSup (bddAbove_restrictedConj_image hI hf s) ⟨x, hx, rfl⟩

theorem restrictedConj_le_iff {I : Set ℝ} {f : ℝ → ℝ}
    (hne : I.Nonempty) (hI : IsCompact I) (hf : ContinuousOn f I) (s c : ℝ) :
    restrictedConj I f s ≤ c ↔ ∀ x ∈ I, s * x - f x ≤ c := by
  refine ⟨fun h x hx ↦ (le_restrictedConj hI hf hx s).trans h, fun h ↦ ?_⟩
  exact csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

theorem continuous_restrictedConj {I : Set ℝ} {f : ℝ → ℝ}
    (hne : I.Nonempty) (hI : IsCompact I) (hf : ContinuousOn f I) :
    Continuous (restrictedConj I f) := by
  obtain ⟨R, hR⟩ := hI.isBounded.subset_closedBall 0
  have hR0 : 0 ≤ R := by
    obtain ⟨x, hx⟩ := hne
    have h1 := Metric.mem_closedBall.mp (hR hx)
    rw [Real.dist_eq, sub_zero] at h1
    exact (abs_nonneg x).trans h1
  refine Metric.continuous_iff.mpr fun s ε hε ↦ ?_
  refine ⟨ε / (R + 1), div_pos hε (by linarith), fun t ht ↦ ?_⟩
  rw [Real.dist_eq] at ht ⊢
  obtain ⟨xt, hxt, hteq, _⟩ := exists_argmax_restrictedConj hne hI hf t
  obtain ⟨xs, hxs, hseq, _⟩ := exists_argmax_restrictedConj hne hI hf s
  have hxtR : |xt| ≤ R := by
    have h1 := Metric.mem_closedBall.mp (hR hxt)
    rwa [Real.dist_eq, sub_zero] at h1
  have hxsR : |xs| ≤ R := by
    have h1 := Metric.mem_closedBall.mp (hR hxs)
    rwa [Real.dist_eq, sub_zero] at h1
  have h1 : restrictedConj I f t - restrictedConj I f s ≤ R * |t - s| := by
    have hle := le_restrictedConj hI hf hxt s
    rw [hteq]
    have hmul : (t - s) * xt ≤ R * |t - s| := by
      calc (t - s) * xt ≤ |(t - s) * xt| := le_abs_self _
        _ = |t - s| * |xt| := abs_mul _ _
        _ ≤ |t - s| * R := mul_le_mul_of_nonneg_left hxtR (abs_nonneg _)
        _ = R * |t - s| := mul_comm _ _
    linarith
  have h2 : restrictedConj I f s - restrictedConj I f t ≤ R * |t - s| := by
    have hle := le_restrictedConj hI hf hxs t
    rw [hseq]
    have hmul : (s - t) * xs ≤ R * |t - s| := by
      calc (s - t) * xs ≤ |(s - t) * xs| := le_abs_self _
        _ = |t - s| * |xs| := by rw [abs_mul, abs_sub_comm]
        _ ≤ |t - s| * R := mul_le_mul_of_nonneg_left hxsR (abs_nonneg _)
        _ = R * |t - s| := mul_comm _ _
    linarith
  have habs : |restrictedConj I f t - restrictedConj I f s| ≤ R * |t - s| :=
    abs_le.mpr ⟨by linarith, h1⟩
  have hlt : R * |t - s| < ε := by
    have hmul : |t - s| * (R + 1) < ε := (lt_div_iff₀ (by linarith)).mp ht
    nlinarith [abs_nonneg (t - s)]
  linarith

/-! ### 4. Classical Discrete Graham Scan -/

/-- Slope of the line segment connecting two planar points `p` and `q`. -/
@[expose] noncomputable def segmentSlope (p q : ℝ × ℝ) : ℝ :=
  (q.2 - p.2) / (q.1 - p.1)

theorem segmentSlope_def (p q : ℝ × ℝ) :
    segmentSlope p q = (q.2 - p.2) / (q.1 - p.1) := rfl

/-- Pop loop of the classical discrete Graham scan: pops segments
whose slope exceeds `segmentSlope l.1 q`, updating the left vertex of the new segment. -/
noncomputable def discreteGrahamPop :
    List ((ℝ × ℝ) × (ℝ × ℝ)) → (ℝ × ℝ) → (ℝ × ℝ) → List ((ℝ × ℝ) × (ℝ × ℝ))
  | [], p, q => [(p, q)]
  | (a, b) :: rest, p, q =>
      if segmentSlope a b > segmentSlope p q then
        discreteGrahamPop rest a q
      else
        (p, q) :: (a, b) :: rest

/-- Classical Graham scan algorithm for the lower convex hull of a sorted sequence of 2D points,
returning the stack of hull segments from right to left. -/
noncomputable def discreteGrahamScan : List (ℝ × ℝ) → List ((ℝ × ℝ) × (ℝ × ℝ))
  | [] => []
  | [_] => []
  | p₀ :: p₁ :: rest =>
      let step (acc : List ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) (q : ℝ × ℝ) :=
        (discreteGrahamPop acc.1 acc.2 q, q)
      (rest.foldl step ([(p₀, p₁)], p₁)).1

theorem discreteGrahamPop_ne_nil (S : List ((ℝ × ℝ) × (ℝ × ℝ))) (p q : ℝ × ℝ) :
    discreteGrahamPop S p q ≠ [] := by
  induction S generalizing p with
  | nil => simp [discreteGrahamPop]
  | cons seg rest ih =>
      rcases seg with ⟨a, b⟩
      dsimp [discreteGrahamPop]
      split_ifs
      · exact ih a
      · simp

end Papers.arxiv_2604_03871

