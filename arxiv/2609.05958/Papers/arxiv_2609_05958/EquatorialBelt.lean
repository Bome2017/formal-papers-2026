/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Zeng, "Single Lie Brackets on Closed
   Manifolds", arXiv:2609.05958, https://arxiv.org/abs/2609.05958. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import Papers.arxiv_2609_05958.FiniteTransport
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Geometry.Manifold.Diffeomorph.PointMotion
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Morse.Generic.Relative
import TauCeti.Geometry.Manifold.Morse.LocalDiffeomorph
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Section.Support
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Canonical Equatorial Belt Preparation

Formalization of Section 5 (Lemma 5.1 and Proposition 5.2) of Zeyu Zeng, *Single Lie Brackets
on Closed Manifolds* (`arXiv:2609.05958`, `main.tex`,
lines 763–813): preparing a Morse function agreeing with the `t`-coordinate near an equatorial
sphere `A = {t = 0, |u| = R}` with all critical points relocated into the inner Euclidean ball
`B_{R/4}`, and constructing a global exterior solution `(Y₀, Z₀)` to `[Y₀, Z₀] = X` on
`M \ B_{R/2}` with reference germ `(X, tX)` near `A`.

## Main declarations

- `Manifold.euclidBall`, `Manifold.euclidBall_def`, `Manifold.mem_euclidBall_iff`,
  `Manifold.isOpen_euclidBall`:
  open Euclidean radius ball `{p : ℝ × EuclideanSpace ℝ (Fin m) | p.1 ^ 2 + ‖p.2‖ ^ 2 < r ^ 2}`.
- `Manifold.euclidClosedBall`, `Manifold.euclidClosedBall_def`,
  `Manifold.mem_euclidClosedBall_iff`, `Manifold.isCompact_euclidClosedBall`:
  closed Euclidean radius ball `{p : ℝ × EuclideanSpace ℝ (Fin m) | p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ r ^ 2}`.
- `Manifold.equatorSet`, `Manifold.equatorSet_def`, `Manifold.mem_equatorSet_iff`,
  `Manifold.isCompact_equatorSet`:
  equatorial sphere `{p : ℝ × EuclideanSpace ℝ (Fin m) | p.1 = 0 ∧ ‖p.2‖ = R}`.
- `Manifold.exists_isMorse_near_equator`:
  relative Morse preparation near the equator (`\label{lem:morse}`).
- `VectorField.exists_exterior_solution`:
  exterior solution canonical near the equator (`\label{prop:exterior}`).

## Source correspondence

- Section 5, Lemma 5.1 (`\label{lem:morse}`, lines 765–784):
  `Manifold.exists_isMorse_near_equator`.
- Section 5, Proposition 5.2 (`\label{prop:exterior}`, lines 786–813):
  `VectorField.exists_exterior_solution`.
-/

public section

noncomputable section

open Bundle Filter Function Manifold Metric Set Topology
open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney

namespace Papers.arxiv_2609_05958

open _root_.Manifold _root_.VectorField

namespace Manifold

section EuclidHelpers

/-- Open Euclidean ball `{p : ℝ × EuclideanSpace ℝ (Fin m) | p.1 ^ 2 + ‖p.2‖ ^ 2 < r ^ 2}` of
radius `r` in `(t, u)` coordinates. -/
def euclidBall (m : ℕ) (r : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin m)) :=
  {p | p.1 ^ 2 + ‖p.2‖ ^ 2 < r ^ 2}

/-- Definitional expansion of `Manifold.euclidBall`. -/
theorem euclidBall_def (m : ℕ) (r : ℝ) :
    euclidBall m r = {p : ℝ × EuclideanSpace ℝ (Fin m) | p.1 ^ 2 + ‖p.2‖ ^ 2 < r ^ 2} := by
  rw [euclidBall]

/-- Membership characterization for `Manifold.euclidBall`. -/
@[simp, grind =]
theorem mem_euclidBall_iff (m : ℕ) (r : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin m)) :
    p ∈ euclidBall m r ↔ p.1 ^ 2 + ‖p.2‖ ^ 2 < r ^ 2 := by
  rw [euclidBall_def, mem_ofPred_eq]

/-- `Manifold.euclidBall m r` is open in `ℝ × EuclideanSpace ℝ (Fin m)`. -/
theorem isOpen_euclidBall (m : ℕ) (r : ℝ) : IsOpen (euclidBall m r) := by
  rw [euclidBall_def]
  exact isOpen_lt
    ((continuous_fst.pow 2).add ((continuous_norm.comp continuous_snd).pow 2))
    continuous_const

/-- Closed Euclidean ball `{p : ℝ × EuclideanSpace ℝ (Fin m) | p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ r ^ 2}` of
radius `r` in `(t, u)` coordinates. -/
def euclidClosedBall (m : ℕ) (r : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin m)) :=
  {p | p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ r ^ 2}

/-- Definitional expansion of `Manifold.euclidClosedBall`. -/
theorem euclidClosedBall_def (m : ℕ) (r : ℝ) :
    euclidClosedBall m r = {p : ℝ × EuclideanSpace ℝ (Fin m) | p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ r ^ 2} := by
  rw [euclidClosedBall]

/-- Membership characterization for `Manifold.euclidClosedBall`. -/
@[simp, grind =]
theorem mem_euclidClosedBall_iff (m : ℕ) (r : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin m)) :
    p ∈ euclidClosedBall m r ↔ p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ r ^ 2 := by
  rw [euclidClosedBall_def, mem_ofPred_eq]

/-- `Manifold.euclidClosedBall m r` is compact in `ℝ × EuclideanSpace ℝ (Fin m)`. -/
theorem isCompact_euclidClosedBall (m : ℕ) (r : ℝ) : IsCompact (euclidClosedBall m r) := by
  have hclosed : IsClosed (euclidClosedBall m r) := by
    rw [euclidClosedBall_def]
    exact isClosed_le
      ((continuous_fst.pow 2).add ((continuous_norm.comp continuous_snd).pow 2))
      continuous_const
  have hbox : IsCompact (Icc (-|r|) |r| ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) |r|) :=
    isCompact_Icc.prod (isCompact_closedBall 0 |r|)
  refine hbox.of_isClosed_subset hclosed fun p hp ↦ ?_
  rw [mem_euclidClosedBall_iff] at hp
  have h1 : |p.1| ≤ |r| := sq_le_sq.1 ((le_add_of_nonneg_right (sq_nonneg _)).trans hp)
  have h2 : ‖p.2‖ ≤ |r| := by
    simpa [abs_of_nonneg (norm_nonneg p.2)] using
      sq_le_sq.1 ((le_add_of_nonneg_left (sq_nonneg _)).trans hp)
  exact ⟨abs_le.1 h1, by simpa [Metric.mem_closedBall, dist_zero_right] using h2⟩

/-- Equatorial sphere `{p : ℝ × EuclideanSpace ℝ (Fin m) | p.1 = 0 ∧ ‖p.2‖ = R}` in `(t, u)`
coordinates. -/
def equatorSet (m : ℕ) (R : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin m)) :=
  {p | p.1 = 0 ∧ ‖p.2‖ = R}

/-- Definitional expansion of `Manifold.equatorSet`. -/
theorem equatorSet_def (m : ℕ) (R : ℝ) :
    equatorSet m R = {p : ℝ × EuclideanSpace ℝ (Fin m) | p.1 = 0 ∧ ‖p.2‖ = R} := by
  rw [equatorSet]

/-- Membership characterization for `Manifold.equatorSet`. -/
@[simp, grind =]
theorem mem_equatorSet_iff (m : ℕ) (R : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin m)) :
    p ∈ equatorSet m R ↔ p.1 = 0 ∧ ‖p.2‖ = R := by
  rw [equatorSet_def, mem_ofPred_eq]

/-- `Manifold.equatorSet m R` is compact in `ℝ × EuclideanSpace ℝ (Fin m)`. -/
theorem isCompact_equatorSet (m : ℕ) (R : ℝ) : IsCompact (equatorSet m R) := by
  have hclosed : IsClosed (equatorSet m R) := by
    rw [equatorSet_def]
    exact (isClosed_eq continuous_fst continuous_const).inter
      (isClosed_eq (continuous_norm.comp continuous_snd) continuous_const)
  have hbox : IsCompact (({0} : Set ℝ) ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) |R|) :=
    isCompact_singleton.prod (isCompact_closedBall 0 |R|)
  refine hbox.of_isClosed_subset hclosed fun p hp ↦ ?_
  rw [mem_equatorSet_iff] at hp
  exact ⟨hp.1, by simp [Metric.mem_closedBall, dist_zero_right, hp.2, le_abs_self]⟩

end EuclidHelpers

section MorsePreparation

private def tubeRadSq {m : ℕ} (R : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin m)) : ℝ :=
  p.1 ^ 2 + (‖p.2‖ - R) ^ 2

private lemma tubeRadSq_nonneg {m : ℕ} (R : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin m)) :
    0 ≤ tubeRadSq R p :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma continuous_tubeRadSq {m : ℕ} (R : ℝ) :
    Continuous (tubeRadSq (m := m) R) :=
  (continuous_fst.pow 2).add (((continuous_norm.comp continuous_snd).sub continuous_const).pow 2)

private def closedTube {m : ℕ} (R r : ℝ) : Set (ℝ × EuclideanSpace ℝ (Fin m)) :=
  {p | tubeRadSq R p ≤ r ^ 2}

private lemma mem_closedTube_iff {m : ℕ} (R r : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin m)) :
    p ∈ closedTube R r ↔ tubeRadSq R p ≤ r ^ 2 :=
  Iff.rfl

private lemma isClosed_closedTube {m : ℕ} (R r : ℝ) :
    IsClosed (closedTube (m := m) R r) :=
  isClosed_le (continuous_tubeRadSq R) continuous_const

private lemma norm_snd_bounds_of_mem_closedTube {m : ℕ} {R r : ℝ} (hr0 : 0 ≤ r)
    {p : ℝ × EuclideanSpace ℝ (Fin m)} (hp : p ∈ closedTube R r) :
    |p.1| ≤ r ∧ |‖p.2‖ - R| ≤ r := by
  rw [closedTube, mem_ofPred_eq, tubeRadSq] at hp
  have h1 : |p.1| ≤ |r| := sq_le_sq.1 ((le_add_of_nonneg_right (sq_nonneg _)).trans hp)
  have h2 : |‖p.2‖ - R| ≤ |r| := sq_le_sq.1 ((le_add_of_nonneg_left (sq_nonneg _)).trans hp)
  rw [abs_of_nonneg hr0] at h1 h2
  exact ⟨h1, h2⟩

private lemma closedTube_subset_euclidBall {m : ℕ} {R r : ℝ} (hR : 0 < R) (hr0 : 0 ≤ r)
    (hr : r < R / 4) :
    closedTube (m := m) R r ⊆ euclidBall m (2 * R) := by
  intro p hp
  obtain ⟨h1, h2⟩ := norm_snd_bounds_of_mem_closedTube hr0 hp
  rw [mem_euclidBall_iff]
  have ha := abs_lt.1 (h1.trans_lt hr)
  have hp1_lt : p.1 ^ 2 < (R / 4) ^ 2 := by nlinarith [ha.1, ha.2]
  have hp2_lt : ‖p.2‖ ^ 2 < (5 * R / 4) ^ 2 := by nlinarith [norm_nonneg p.2, (abs_le.1 h2).2]
  nlinarith

private lemma isCompact_closedTube {m : ℕ} {R r : ℝ} (hR : 0 < R) (hr0 : 0 ≤ r)
    (hr : r < R / 4) :
    IsCompact (closedTube (m := m) R r) :=
  (isCompact_euclidClosedBall m (2 * R)).of_isClosed_subset (isClosed_closedTube R r)
    ((closedTube_subset_euclidBall hR hr0 hr).trans fun p hp ↦
      ((mem_euclidBall_iff m (2 * R) p).1 hp).le)

private lemma closedTube_disjoint_euclidClosedBall {m : ℕ} {R r : ℝ} (hR : 0 < R) (hr0 : 0 ≤ r)
    (hr : r < R / 4) :
    Disjoint (closedTube (m := m) R r) (euclidClosedBall m (R / 4)) := by
  rw [disjoint_left]
  intro p hp_tube hp_ball
  obtain ⟨_, h2⟩ := norm_snd_bounds_of_mem_closedTube hr0 hp_tube
  rw [mem_euclidClosedBall_iff] at hp_ball
  have hhi : ‖p.2‖ ≤ R / 4 := by
    have := sq_le_sq.1 ((le_add_of_nonneg_left (sq_nonneg _)).trans hp_ball)
    rwa [abs_of_nonneg (norm_nonneg p.2), abs_of_nonneg (by positivity : 0 ≤ R / 4)] at this
  linarith [(abs_le.1 h2).1]

private lemma equatorSet_subset_closedTube {m : ℕ} (R r : ℝ) :
    equatorSet m R ⊆ closedTube R r := by
  intro p hp
  rw [mem_equatorSet_iff] at hp
  rw [closedTube, mem_ofPred_eq, tubeRadSq, hp.1, hp.2, sub_self]
  nlinarith [sq_nonneg r]

private lemma tubeRadSq_eq_zero_iff {m : ℕ} {R : ℝ} {p : ℝ × EuclideanSpace ℝ (Fin m)} :
    tubeRadSq R p = 0 ↔ p ∈ equatorSet m R := by
  rw [tubeRadSq, mem_equatorSet_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2, sub_self]; ring⟩
  exact ⟨sq_eq_zero_iff.1 (le_antisymm ((le_add_of_nonneg_right (sq_nonneg _)).trans h.le)
      (sq_nonneg _)),
    sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm ((le_add_of_nonneg_left (sq_nonneg _)).trans h.le)
      (sq_nonneg _)))⟩

private def tubeScaleCoord {m : ℕ} (R c : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin m)) :
    ℝ × EuclideanSpace ℝ (Fin m) :=
  (c * p.1, ((R + c * (‖p.2‖ - R)) / ‖p.2‖) • p.2)

private lemma tubeRadSq_tubeScaleCoord {m : ℕ} {R c s : ℝ} {p : ℝ × EuclideanSpace ℝ (Fin m)}
    (hs_pos : 0 < s) (hs_eq : s ^ 2 = tubeRadSq R p) (hc_nonneg : 0 ≤ c)
    (hnorm_pos : 0 < ‖p.2‖) (hcs_lt : c * s < R) :
    tubeRadSq R (tubeScaleCoord R c p) = (c * s) ^ 2 := by
  have h_diff_le : |‖p.2‖ - R| ≤ s := by
    have := sq_le_sq.1 (hs_eq ▸ le_add_of_nonneg_left (sq_nonneg _) : (‖p.2‖ - R) ^ 2 ≤ s ^ 2)
    rwa [abs_of_pos hs_pos] at this
  have hc_abs : |c * (‖p.2‖ - R)| ≤ c * s := by
    rw [abs_mul, abs_of_nonneg hc_nonneg]
    exact mul_le_mul_of_nonneg_left h_diff_le hc_nonneg
  have hrad_pos : 0 < R + c * (‖p.2‖ - R) := by linarith [(abs_le.1 hc_abs).1]
  dsimp only [tubeScaleCoord, tubeRadSq]
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hrad_pos.le hnorm_pos.le),
    div_mul_cancel₀ _ hnorm_pos.ne', add_sub_cancel_left]
  calc (c * p.1) ^ 2 + (c * (‖p.2‖ - R)) ^ 2
      = c ^ 2 * tubeRadSq R p := by rw [tubeRadSq]; ring
    _ = (c * s) ^ 2 := by rw [← hs_eq, mul_pow]

private def tubePushCoord {m : ℕ} (R ρ : ℝ) (p : ℝ × EuclideanSpace ℝ (Fin m)) :
    ℝ × EuclideanSpace ℝ (Fin m) :=
  let s := Real.sqrt (tubeRadSq R p)
  if tubeRadSq R p ≤ (2 * ρ) ^ 2 then tubeScaleCoord R ((ρ + s / 2) / s) p else p

private lemma tubePushCoord_of_ge {m : ℕ} {R ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R / 8)
    {p : ℝ × EuclideanSpace ℝ (Fin m)} (hp : (2 * ρ) ^ 2 ≤ tubeRadSq R p) :
    tubePushCoord R ρ p = p := by
  rcases eq_or_lt_of_le hp with heq | hlt
  · dsimp only [tubePushCoord]
    rw [ite_eq_left_iff.2 fun h ↦ (h heq.symm.le).elim]
    have hs : Real.sqrt (tubeRadSq R p) = 2 * ρ := by rw [← heq, Real.sqrt_sq (by positivity)]
    have hc : (ρ + Real.sqrt (tubeRadSq R p) / 2) / Real.sqrt (tubeRadSq R p) = 1 := by
      rw [hs]; field_simp; ring
    obtain ⟨_, h2⟩ := norm_snd_bounds_of_mem_closedTube (by positivity) (heq.symm.le : p ∈ _)
    have hnorm_pos : 0 < ‖p.2‖ := by linarith [(abs_le.1 h2).1]
    rw [hc]
    dsimp only [tubeScaleCoord]
    rw [one_mul, one_mul, add_sub_cancel, div_self hnorm_pos.ne', one_smul]
  · exact ite_eq_right_iff.2 fun hle ↦ (hlt.not_ge hle).elim

private lemma tubeRadSq_tubePushCoord {m : ℕ} {R ρ : ℝ} (hρ : 0 < ρ)
    (hρR : ρ < R / 8) {p : ℝ × EuclideanSpace ℝ (Fin m)}
    (hp_not_eq : p ∉ equatorSet m R) (hp_tube : p ∈ closedTube R (2 * ρ)) :
    tubeRadSq R (tubePushCoord R ρ p) = (ρ + Real.sqrt (tubeRadSq R p) / 2) ^ 2 := by
  have hs_sq_pos : 0 < tubeRadSq R p :=
    (tubeRadSq_nonneg R p).lt_of_ne' (mt tubeRadSq_eq_zero_iff.1 hp_not_eq)
  set s := Real.sqrt (tubeRadSq R p)
  have hs_pos : 0 < s := Real.sqrt_pos.2 hs_sq_pos
  have hs_le : s ≤ 2 * ρ := Real.sqrt_sq (by positivity : 0 ≤ 2 * ρ) ▸ Real.sqrt_le_sqrt hp_tube
  obtain ⟨_, h2⟩ := norm_snd_bounds_of_mem_closedTube (by positivity : 0 ≤ 2 * ρ) hp_tube
  have hpush : tubePushCoord R ρ p = tubeScaleCoord R ((ρ + s / 2) / s) p :=
    ite_eq_left_iff.2 fun h ↦ (h hp_tube).elim
  rw [hpush, tubeRadSq_tubeScaleCoord hs_pos (Real.sq_sqrt hs_sq_pos.le) (by positivity)
    (by linarith [(abs_le.1 h2).1]) (by linarith [div_mul_cancel₀ (ρ + s / 2) hs_pos.ne']),
    div_mul_cancel₀ _ hs_pos.ne']

private lemma tubeRadSq_tubePushCoord_gt {m : ℕ} {R ρ : ℝ} (hρ : 0 < ρ)
    (hρR : ρ < R / 8) {p : ℝ × EuclideanSpace ℝ (Fin m)} (hp : p ∉ equatorSet m R) :
    ρ ^ 2 < tubeRadSq R (tubePushCoord R ρ p) := by
  by_cases h_in : p ∈ closedTube R (2 * ρ)
  · rw [tubeRadSq_tubePushCoord hρ hρR hp h_in]
    have hs_pos : 0 < Real.sqrt (tubeRadSq R p) :=
      Real.sqrt_pos.2 ((tubeRadSq_nonneg R p).lt_of_ne' (mt tubeRadSq_eq_zero_iff.1 hp))
    nlinarith
  · have hgt : (2 * ρ) ^ 2 < tubeRadSq R p := not_le.1 ((mem_closedTube_iff R (2 * ρ) p).not.1 h_in)
    rw [tubePushCoord_of_ge hρ hρR hgt.le]
    nlinarith

private lemma tubePushCoord_mem_closedTube {m : ℕ} {R ρ : ℝ} (hρ : 0 < ρ)
    (hρR : ρ < R / 8) {p : ℝ × EuclideanSpace ℝ (Fin m)}
    (hp_not_eq : p ∉ equatorSet m R) (hp_tube : p ∈ closedTube R (2 * ρ)) :
    tubePushCoord R ρ p ∈ closedTube R (2 * ρ) := by
  rw [mem_closedTube_iff, tubeRadSq_tubePushCoord hρ hρR hp_not_eq hp_tube]
  have hs_le : Real.sqrt (tubeRadSq R p) ≤ 2 * ρ :=
    Real.sqrt_sq (by positivity : 0 ≤ 2 * ρ) ▸ Real.sqrt_le_sqrt hp_tube
  nlinarith [Real.sqrt_nonneg (tubeRadSq R p)]

private lemma continuousOn_tubePushCoord {m : ℕ} {R ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R / 8) :
    ContinuousOn (tubePushCoord (m := m) R ρ) (equatorSet m R)ᶜ := by
  let S : Set (ℝ × EuclideanSpace ℝ (Fin m)) := (equatorSet m R)ᶜ
  let C₁ : Set (ℝ × EuclideanSpace ℝ (Fin m)) := S ∩ closedTube R (2 * ρ)
  let C₂ : Set (ℝ × EuclideanSpace ℝ (Fin m)) := S ∩ {p | (2 * ρ) ^ 2 ≤ tubeRadSq R p}
  have hS_union : (equatorSet m R)ᶜ = C₁ ∪ C₂ := by
    ext p
    exact ⟨fun hp ↦ (le_total (tubeRadSq R p) ((2 * ρ) ^ 2)).imp (⟨hp, ·⟩) (⟨hp, ·⟩),
      fun hp ↦ hp.elim And.left And.left⟩
  let f₁ : ℝ × EuclideanSpace ℝ (Fin m) → ℝ × EuclideanSpace ℝ (Fin m) := fun p ↦
    let s := Real.sqrt (tubeRadSq R p)
    tubeScaleCoord R ((ρ + s / 2) / s) p
  have hf₁_cont : ContinuousOn f₁ C₁ := by
    have hs : ContinuousOn (fun p ↦ Real.sqrt (tubeRadSq R p)) C₁ :=
      (Real.continuous_sqrt.comp (continuous_tubeRadSq R)).continuousOn
    have hs_ne : ∀ p ∈ C₁, Real.sqrt (tubeRadSq R p) ≠ 0 := fun p hp ↦
      (Real.sqrt_pos.2 ((tubeRadSq_nonneg R p).lt_of_ne' (mt tubeRadSq_eq_zero_iff.1 hp.1))).ne'
    have hc : ContinuousOn (fun p ↦
        (ρ + Real.sqrt (tubeRadSq R p) / 2) / Real.sqrt (tubeRadSq R p)) C₁ :=
      (continuousOn_const.add (hs.div_const 2)).div hs hs_ne
    have hnorm : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ ‖p.2‖) C₁ :=
      (continuous_norm.comp continuous_snd).continuousOn
    have hnorm_ne : ∀ p ∈ C₁, ‖p.2‖ ≠ 0 := fun p hp ↦ by
      obtain ⟨_, h2⟩ := norm_snd_bounds_of_mem_closedTube (by positivity : 0 ≤ 2 * ρ) hp.2
      exact (by linarith [(abs_le.1 h2).1] : 0 < ‖p.2‖).ne'
    have hrad : ContinuousOn (fun p ↦
        (R + ((ρ + Real.sqrt (tubeRadSq R p) / 2) / Real.sqrt (tubeRadSq R p)) *
          (‖p.2‖ - R)) / ‖p.2‖) C₁ :=
      (continuousOn_const.add (hc.mul (hnorm.sub continuousOn_const))).div hnorm hnorm_ne
    exact (hc.mul continuous_fst.continuousOn).prodMk (hrad.smul continuous_snd.continuousOn)
  have h1 : ContinuousOn (tubePushCoord (m := m) R ρ) C₁ :=
    hf₁_cont.congr fun p hp ↦ ite_eq_left_iff.2 fun h ↦ (h hp.2).elim
  have h2 : ContinuousOn (tubePushCoord (m := m) R ρ) C₂ :=
    continuousOn_id.congr fun p hp ↦ tubePushCoord_of_ge hρ hρR hp.2
  rw [hS_union]
  intro p hp
  have h_pS : p ∈ S := hp.elim And.left And.left
  refine ContinuousWithinAt.union ?_ ?_
  · by_cases hp1 : p ∈ C₁
    · exact h1 p hp1
    · exact continuousWithinAt_of_notMem_closure fun hcl ↦ hp1
        ⟨h_pS, (isClosed_closedTube R (2 * ρ)).closure_subset (closure_mono inter_subset_right hcl)⟩
  · by_cases hp2 : p ∈ C₂
    · exact h2 p hp2
    · exact continuousWithinAt_of_notMem_closure fun hcl ↦ hp2 ⟨h_pS,
        (isClosed_le continuous_const (continuous_tubeRadSq R)).closure_subset
          (closure_mono inter_subset_right hcl)⟩

private lemma joinedIn_self_tubePushCoord {m : ℕ} {R ρ : ℝ} (hρ : 0 < ρ)
    (hρR : ρ < R / 8) {D : Set (ℝ × EuclideanSpace ℝ (Fin m))}
    {p : ℝ × EuclideanSpace ℝ (Fin m)} (hp_out : ρ ^ 2 < tubeRadSq R p)
    (hD_sup : closedTube R (2 * ρ) \ closedTube R ρ ⊆ D) (hpD : p ∈ D) :
    JoinedIn D p (tubePushCoord R ρ p) := by
  by_cases h_le : tubeRadSq R p ≤ (2 * ρ) ^ 2
  · have hs_sq_pos : 0 < tubeRadSq R p := (sq_nonneg ρ).trans_lt hp_out
    let s := Real.sqrt (tubeRadSq R p)
    have hs_pos : 0 < s := Real.sqrt_pos.2 hs_sq_pos
    have hs_gt : ρ < s := Real.sqrt_sq hρ.le ▸ Real.sqrt_lt_sqrt (sq_nonneg ρ) hp_out
    have hs_le : s ≤ 2 * ρ := Real.sqrt_sq (by positivity : 0 ≤ 2 * ρ) ▸ Real.sqrt_le_sqrt h_le
    obtain ⟨_, h2⟩ := norm_snd_bounds_of_mem_closedTube (by positivity : 0 ≤ 2 * ρ) h_le
    have hnorm_pos : 0 < ‖p.2‖ := by linarith [(abs_le.1 h2).1]
    let c : ℝ → ℝ := fun τ ↦ ((1 - τ) * s + τ * (ρ + s / 2)) / s
    let γ_fn : ℝ → ℝ × EuclideanSpace ℝ (Fin m) := fun τ ↦ tubeScaleCoord R (c τ) p
    have hγ0 : γ_fn 0 = p := by
      have hc0 : c 0 = 1 := by simp [c, hs_pos.ne']
      dsimp only [γ_fn, tubeScaleCoord]
      rw [hc0, one_mul, one_mul, add_sub_cancel, div_self hnorm_pos.ne', one_smul]
    have hγ1 : γ_fn 1 = tubePushCoord R ρ p := by
      dsimp only [tubePushCoord]
      rw [ite_eq_left_iff.2 fun h ↦ (h h_le).elim]
      simp [γ_fn, c, s]
    have hγ_mem : ∀ τ ∈ unitInterval, γ_fn τ ∈ D := by
      intro τ hτ
      have hr_τ : ρ < (1 - τ) * s + τ * (ρ + s / 2) := by nlinarith [sub_nonneg.2 hτ.2, hτ.1]
      have hr_le : (1 - τ) * s + τ * (ρ + s / 2) ≤ 2 * ρ := by nlinarith [sub_nonneg.2 hτ.2, hτ.1]
      have hcs_eq : c τ * s = (1 - τ) * s + τ * (ρ + s / 2) := div_mul_cancel₀ _ hs_pos.ne'
      have hrad_eq : tubeRadSq R (γ_fn τ) = ((1 - τ) * s + τ * (ρ + s / 2)) ^ 2 := by
        rw [tubeRadSq_tubeScaleCoord hs_pos (Real.sq_sqrt hs_sq_pos.le)
          (div_nonneg (hρ.trans hr_τ).le hs_pos.le) hnorm_pos (by linarith), hcs_eq]
      exact hD_sup ⟨by rw [mem_closedTube_iff, hrad_eq]; nlinarith,
        by rw [mem_closedTube_iff, hrad_eq, not_le]; nlinarith⟩
    refine ⟨⟨⟨fun τ : unitInterval ↦ γ_fn τ, ?_⟩, hγ0, hγ1⟩, fun τ ↦ hγ_mem τ τ.2⟩
    have hc_cont : Continuous fun τ : unitInterval ↦ c τ := by dsimp only [c]; fun_prop
    dsimp only [γ_fn, tubeScaleCoord]
    fun_prop
  · rw [tubePushCoord_of_ge hρ hρR (not_le.1 h_le).le]
    exact JoinedIn.refl hpD

private lemma isLocalDiffeomorphAt_chart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {m : ℕ} (ψ : OpenPartialHomeomorph M (ℝ × EuclideanSpace ℝ (Fin m)))
    (hψ_smooth : ContMDiffOn I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) ∞ ψ ψ.source)
    (hψ_inv : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) I ∞ ψ.symm ψ.target)
    {y : M} (hy : y ∈ ψ.source) :
    IsLocalDiffeomorphAt I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) ∞ ψ y :=
  TauCeti.isLocalDiffeomorphAt_of_eqOn
    (Φ := { toPartialEquiv := ψ.toPartialEquiv
            open_source := ψ.open_source
            open_target := ψ.open_target
            contMDiffOn_toFun := hψ_smooth
            contMDiffOn_invFun := hψ_inv }) hy (fun _ _ ↦ rfl)

private lemma finrank_eq_add_one_of_chart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {m : ℕ} (ψ : OpenPartialHomeomorph M (ℝ × EuclideanSpace ℝ (Fin m)))
    (hψ_smooth : ContMDiffOn I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) ∞ ψ ψ.source)
    (hψ_inv : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) I ∞ ψ.symm ψ.target)
    {p₀ : ℝ × EuclideanSpace ℝ (Fin m)} (hp₀ : p₀ ∈ ψ.target) :
    Module.finrank ℝ E = m + 1 := by
  let x₀ := ψ.symm p₀
  let e := (isLocalDiffeomorphAt_chart ψ hψ_smooth hψ_inv (ψ.map_target hp₀))
    |>.mfderivToContinuousLinearEquiv (by simp)
  have heq := e.toLinearEquiv.finrank_eq
  have hL : Module.finrank ℝ (TangentSpace I x₀) = Module.finrank ℝ E := rfl
  have hR : Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) (ψ x₀)) =
      Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin m)) := rfl
  rw [hL, hR, Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin, add_comm] at heq
  exact heq

private lemma contMDiff_cutoff_extension
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {U : Set M} [DecidablePred (· ∈ U)] (hU : IsOpen U) {χ g : M → ℝ}
    (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hχ_supp : tsupport χ ⊆ U)
    (hg : ContMDiffOn I 𝓘(ℝ) ∞ g U) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ if x ∈ U then χ x * g x else 0) := by
  intro x
  by_cases hx : x ∈ U
  · refine ((hχ x).mul (hg.contMDiffAt (hU.mem_nhds hx))).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hx] with y hy
    exact ite_eq_left_iff.2 fun h ↦ (h hy).elim
  · have hχ0 : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hx (hχ_supp h)
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hχ0] with y hy
    by_cases hyU : y ∈ U
    · rw [ite_eq_left_iff.2 fun h ↦ (h hyU).elim, hy, Pi.zero_apply, zero_mul]
    · exact ite_eq_right_iff.2 fun h ↦ (hyU h).elim

private lemma exists_smooth_chart_fst_extension
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    {m : ℕ} (ψ : OpenPartialHomeomorph M (ℝ × EuclideanSpace ℝ (Fin m)))
    (hψ_smooth : ContMDiffOn I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) ∞ ψ ψ.source)
    {K_chart : Set (ℝ × EuclideanSpace ℝ (Fin m))} (hK_cpt : IsCompact K_chart)
    (hK_tgt : K_chart ⊆ ψ.target) :
    ∃ (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) (W : Set M),
      IsOpen W ∧ ψ.symm '' K_chart ⊆ W ∧ W ⊆ ψ.source ∧
      ∀ x ∈ W, f x = (ψ x).1 := by
  classical
  let K_M : Set M := ψ.symm '' K_chart
  have hK_M_cpt : IsCompact K_M :=
    hK_cpt.image_of_continuousOn (ψ.continuousOn_symm.mono hK_tgt)
  have hK_M_src : K_M ⊆ ψ.source := by rintro _ ⟨p, hp, rfl⟩; exact ψ.map_target (hK_tgt hp)
  obtain ⟨χ, hχ_smooth, hχ_one, _, hχ_supp, _⟩ :=
    hK_M_cpt.exists_contMDiff_one_nhds_tsupport_subset I ψ.open_source hK_M_src
  let f_fn : M → ℝ := fun x ↦ if x ∈ ψ.source then χ x * (ψ x).1 else 0
  have hf_smooth : ContMDiff I 𝓘(ℝ) ∞ f_fn :=
    contMDiff_cutoff_extension ψ.open_source hχ_smooth hχ_supp
      (contDiff_fst.contMDiff.comp_contMDiffOn hψ_smooth)
  refine ⟨⟨f_fn, hf_smooth⟩, ψ.source ∩ interior {x | χ x = 1},
    ψ.open_source.inter isOpen_interior,
    fun x hx ↦ ⟨hK_M_src hx, subset_interior_iff_mem_nhdsSet.2 hχ_one hx⟩,
    inter_subset_left, fun x hx ↦ ?_⟩
  dsimp only [ContMDiffMap.coeFn_mk, f_fn]
  rw [ite_eq_left_iff.2 fun h ↦ (h hx.1).elim, interior_subset hx.2, one_mul]

private lemma mfderiv_chart_fst_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {m : ℕ} (ψ : OpenPartialHomeomorph M (ℝ × EuclideanSpace ℝ (Fin m)))
    (hψ_smooth : ContMDiffOn I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) ∞ ψ ψ.source)
    (hψ_inv : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) I ∞ ψ.symm ψ.target)
    {f : M → ℝ} {y : M} (hy : y ∈ ψ.source) (hf : f =ᶠ[𝓝 y] fun z ↦ (ψ z).1) :
    mfderiv I 𝓘(ℝ) f y ≠ 0 := by
  let e := (isLocalDiffeomorphAt_chart ψ hψ_smooth hψ_inv hy)
    |>.mfderivToContinuousLinearEquiv (by simp)
  let v : TangentSpace I y := e.symm ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin m)))
  have hψ_diff : MDifferentiableAt I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) ψ y :=
    ((hψ_smooth.mdifferentiableOn (by simp)).mdifferentiableAt (ψ.open_source.mem_nhds hy))
  have hfst_diff : MDifferentiableAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) 𝓘(ℝ) Prod.fst (ψ y) :=
    (contDiff_fst.contMDiff (n := ∞)).mdifferentiable (by simp) (ψ y)
  have hderiv : mvfderiv I f y v = 1 := by
    rw [mvfderiv_apply_eq_mfderiv_apply, hf.mfderiv_eq]
    change NormedSpace.fromTangentSpace _ (mfderiv I 𝓘(ℝ) (Prod.fst ∘ ψ) y v) = (1 : ℝ)
    rw [mfderiv_comp y hfst_diff hψ_diff, ContinuousLinearMap.comp_apply]
    have hev : mfderiv I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) ψ y v = (1, 0) :=
      e.apply_symm_apply _
    rw [hev, mfderiv_eq_fderiv, hasFDerivAt_fst.fderiv]
    rfl
  intro h0
  have hmv0 : mvfderiv I f y = 0 := by simp [mvfderiv, h0]
  rw [hmv0, zero_apply] at hderiv
  exact zero_ne_one hderiv

private lemma isPreconnected_compl_of_forall_nhds_punctured
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {S : Set X} (hS : IsClosed S)
    (hloc : ∀ x ∈ S, ∀ U ∈ 𝓝 x, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsConnected (V \ S)) :
    IsPreconnected Sᶜ := by
  classical
  have hDense : Dense Sᶜ := by
    rw [dense_iff_inter_open]
    intro O hO ⟨z, hzO⟩
    by_cases hzS : z ∈ S
    · obtain ⟨V, _, _, hVO, hV_conn⟩ := hloc z hzS O (hO.mem_nhds hzO)
      obtain ⟨w, hwV, hwnS⟩ := hV_conn.nonempty
      exact ⟨w, hVO hwV, hwnS⟩
    · exact ⟨z, hzO, hzS⟩
  choose V hV_open hxV _ hV_conn using fun x : S ↦ hloc x.1 x.2 univ univ_mem
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv hcov hdisj
  have hVS_sub (x : S) : V x \ S ⊆ Sᶜ := fun _ h ↦ h.2
  have hside (x : S) : V x \ S ⊆ u ∨ V x \ S ⊆ v :=
    isPreconnected_iff_subset_of_disjoint.1 (hV_conn x).isPreconnected u v hu hv
      ((hVS_sub x).trans hcov)
      (subset_empty_iff.1 <| hdisj ▸ inter_subset_inter_left _ (hVS_sub x))
  let U' : Set X := (u \ S) ∪ ⋃ (x : S) (_ : V x \ S ⊆ u), V x
  let V' : Set X := (v \ S) ∪ ⋃ (x : S) (_ : ¬V x \ S ⊆ u), V x
  have hU'_open : IsOpen U' :=
    (hu.sdiff hS).union (isOpen_iUnion fun x ↦ isOpen_iUnion fun _ ↦ hV_open x)
  have hV'_open : IsOpen V' :=
    (hv.sdiff hS).union (isOpen_iUnion fun x ↦ isOpen_iUnion fun _ ↦ hV_open x)
  have hcov' : (univ : Set X) ⊆ U' ∪ V' := by
    intro y _
    by_cases hy : y ∈ S
    · by_cases hsub : V ⟨y, hy⟩ \ S ⊆ u
      · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨⟨y, hy⟩, hsub, hxV ⟨y, hy⟩⟩))
      · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨⟨y, hy⟩, hsub, hxV ⟨y, hy⟩⟩))
    · rcases hcov hy with hyu | hyv
      · exact Or.inl (Or.inl ⟨hyu, hy⟩)
      · exact Or.inr (Or.inl ⟨hyv, hy⟩)
  have hdisj' : univ ∩ (U' ∩ V') = ∅ := by
    rw [univ_inter, eq_empty_iff_forall_notMem]
    intro z ⟨hzU, hzV⟩
    by_cases hznS : z ∈ S
    · obtain ⟨x, hsubx, hx⟩ := mem_iUnion₂.1 (hzU.resolve_left fun h ↦ h.2 hznS)
      obtain ⟨y, hsuby, hy⟩ := mem_iUnion₂.1 (hzV.resolve_left fun h ↦ h.2 hznS)
      obtain ⟨w, ⟨hwx, hwy⟩, hwnS⟩ :=
        hDense.inter_open_nonempty (V x ∩ V y) ((hV_open x).inter (hV_open y)) ⟨z, hx, hy⟩
      exact (eq_empty_iff_forall_notMem.1 hdisj) w
        ⟨hwnS, hsubx ⟨hwx, hwnS⟩, (hside y).resolve_left hsuby ⟨hwy, hwnS⟩⟩
    · have hzu : z ∈ u := hzU.elim And.left fun h ↦
        let ⟨x, hsx, hx⟩ := mem_iUnion₂.1 h; hsx ⟨hx, hznS⟩
      have hzv : z ∈ v := hzV.elim And.left fun h ↦
        let ⟨y, hsy, hy⟩ := mem_iUnion₂.1 h; (hside y).resolve_left hsy ⟨hy, hznS⟩
      exact (eq_empty_iff_forall_notMem.1 hdisj) z ⟨hznS, hzu, hzv⟩
  rcases isPreconnected_iff_subset_of_disjoint.1 isPreconnected_univ U' V' hU'_open hV'_open
      hcov' hdisj' with hsubU | hsubV
  · exact Or.inl fun y hy ↦ (hsubU (mem_univ y)).elim And.left fun h ↦
      let ⟨x, hsx, hx⟩ := mem_iUnion₂.1 h; hsx ⟨hx, hy⟩
  · exact Or.inr fun y hy ↦ (hsubV (mem_univ y)).elim And.left fun h ↦
      let ⟨x, hsx, hx⟩ := mem_iUnion₂.1 h; (hside x).resolve_left hsx ⟨hx, hy⟩

private lemma joinedIn_prod_fst {m : ℕ} {S : Set (ℝ × EuclideanSpace ℝ (Fin m))}
    {t₁ t₂ : ℝ} {u : EuclideanSpace ℝ (Fin m)}
    (hseg : ∀ τ ∈ unitInterval, ((1 - (τ : ℝ)) * t₁ + (τ : ℝ) * t₂, u) ∈ S) :
    JoinedIn S (t₁, u) (t₂, u) :=
  ⟨⟨⟨fun τ ↦ ((1 - (τ : ℝ)) * t₁ + (τ : ℝ) * t₂, u), by fun_prop⟩, by simp, by simp⟩,
    fun τ ↦ hseg τ τ.2⟩

private lemma joinedIn_prod_snd {m : ℕ} {S : Set (ℝ × EuclideanSpace ℝ (Fin m))}
    {t : ℝ} {u₁ u₂ : EuclideanSpace ℝ (Fin m)}
    (hseg : ∀ τ ∈ unitInterval, (t, (1 - (τ : ℝ)) • u₁ + (τ : ℝ) • u₂) ∈ S) :
    JoinedIn S (t, u₁) (t, u₂) :=
  ⟨⟨⟨fun τ ↦ (t, (1 - (τ : ℝ)) • u₁ + (τ : ℝ) • u₂), by fun_prop⟩, by simp, by simp⟩,
    fun τ ↦ hseg τ τ.2⟩

private lemma isPathConnected_box_sdiff_equator {m : ℕ} {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    {u₀ : EuclideanSpace ℝ (Fin m)} (hu₀ : ‖u₀‖ = R) :
    IsPathConnected ((Ioo (-δ) δ ×ˢ Metric.ball u₀ δ) \ equatorSet m R) := by
  let B : Set (ℝ × EuclideanSpace ℝ (Fin m)) := Ioo (-δ) δ ×ˢ Metric.ball u₀ δ
  let S := B \ equatorSet m R
  let p₀ : ℝ × EuclideanSpace ℝ (Fin m) := (δ / 2, u₀)
  have hδ2_Ioo : δ / 2 ∈ Ioo (-δ) δ := ⟨by linarith, by linarith⟩
  have hu₀_ball : u₀ ∈ Metric.ball u₀ δ := Metric.mem_ball_self hδ
  have hp₀ : p₀ ∈ S := ⟨⟨hδ2_Ioo, hu₀_ball⟩, fun h ↦ by
    have h1 : δ / 2 = 0 := ((mem_equatorSet_iff m R p₀).1 h).1
    linarith⟩
  let u₁ : EuclideanSpace ℝ (Fin m) := (1 + δ / (2 * R)) • u₀
  have hu₁_ball : u₁ ∈ Metric.ball u₀ δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : u₁ - u₀ = (δ / (2 * R)) • u₀ := by
      rw [show u₁ = (1 + δ / (2 * R)) • u₀ from rfl, add_smul, one_smul, add_sub_cancel_left]
    rw [hsub, norm_smul, hu₀, Real.norm_of_nonneg (by positivity)]
    have hdiv : δ / (2 * R) * R = δ / 2 := by field_simp
    linarith
  have hu₁_norm : ‖u₁‖ ≠ R := by
    rw [norm_smul, hu₀, Real.norm_of_nonneg (by positivity)]
    have hdiv : (1 + δ / (2 * R)) * R = R + δ / 2 := by field_simp
    linarith
  refine ⟨p₀, hp₀, fun p ⟨⟨ht, hu⟩, hp_ne⟩ ↦ ?_⟩
  have seg_t : ∀ {a b : ℝ}, a ∈ Ioo (-δ) δ → b ∈ Ioo (-δ) δ → ∀ τ ∈ unitInterval,
      (1 - (τ : ℝ)) * a + (τ : ℝ) * b ∈ Ioo (-δ) δ := fun ha hb τ hτ ↦
    convex_Ioo (-δ) δ ha hb (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 (τ : ℝ))
  have seg_u : ∀ {a b : EuclideanSpace ℝ (Fin m)},
      a ∈ Metric.ball u₀ δ → b ∈ Metric.ball u₀ δ → ∀ τ ∈ unitInterval,
      (1 - (τ : ℝ)) • a + (τ : ℝ) • b ∈ Metric.ball u₀ δ := fun ha hb τ hτ ↦
    convex_ball u₀ δ ha hb (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 (τ : ℝ))
  rcases lt_trichotomy p.1 0 with ht_neg | ht_zero | ht_pos
  · have h1 : JoinedIn S (p.1, p.2) (p.1, u₁) :=
      joinedIn_prod_snd fun τ hτ ↦ ⟨⟨ht, seg_u hu hu₁_ball τ hτ⟩, fun h ↦
        ht_neg.ne ((mem_equatorSet_iff m R _).1 h).1⟩
    have h2 : JoinedIn S (p.1, u₁) (δ / 2, u₁) :=
      joinedIn_prod_fst fun τ hτ ↦ ⟨⟨seg_t ht hδ2_Ioo τ hτ, hu₁_ball⟩, fun h ↦
        hu₁_norm ((mem_equatorSet_iff m R _).1 h).2⟩
    have h3 : JoinedIn S (δ / 2, u₁) p₀ :=
      joinedIn_prod_snd fun τ hτ ↦ ⟨⟨hδ2_Ioo, seg_u hu₁_ball hu₀_ball τ hτ⟩, fun h ↦ by
        have h0 : δ / 2 = 0 := ((mem_equatorSet_iff m R _).1 h).1
        linarith⟩
    exact ((h1.trans h2).trans h3).symm
  · have hu_norm : ‖p.2‖ ≠ R := fun h ↦ hp_ne ((mem_equatorSet_iff m R p).2 ⟨ht_zero, h⟩)
    have h1 : JoinedIn S (p.1, p.2) (δ / 2, p.2) :=
      joinedIn_prod_fst fun τ hτ ↦ ⟨⟨seg_t ht hδ2_Ioo τ hτ, hu⟩, fun h ↦
        hu_norm ((mem_equatorSet_iff m R _).1 h).2⟩
    have h2 : JoinedIn S (δ / 2, p.2) p₀ :=
      joinedIn_prod_snd fun τ hτ ↦ ⟨⟨hδ2_Ioo, seg_u hu hu₀_ball τ hτ⟩, fun h ↦ by
        have h0 : δ / 2 = 0 := ((mem_equatorSet_iff m R _).1 h).1
        linarith⟩
    exact (h1.trans h2).symm
  · have h1 : JoinedIn S (p.1, p.2) (p.1, u₀) :=
      joinedIn_prod_snd fun τ hτ ↦ ⟨⟨ht, seg_u hu hu₀_ball τ hτ⟩, fun h ↦
        ht_pos.ne' ((mem_equatorSet_iff m R _).1 h).1⟩
    have h2 : JoinedIn S (p.1, u₀) p₀ :=
      joinedIn_prod_fst fun τ hτ ↦ by
        refine ⟨⟨seg_t ht hδ2_Ioo τ hτ, hu₀_ball⟩, fun h ↦ ?_⟩
        have h0_eq : (1 - (τ : ℝ)) * p.1 + (τ : ℝ) * (δ / 2) = 0 :=
          ((mem_equatorSet_iff m R _).1 h).1
        rcases eq_or_lt_of_le hτ.1 with h0 | h0
        · rw [← h0] at h0_eq; linarith
        · linarith [mul_nonneg (sub_nonneg.2 hτ.2) ht_pos.le, mul_pos h0 (half_pos hδ)]
    exact (h1.trans h2).symm

private lemma exists_open_sdiff_singleton_isConnected
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (hrank : 1 < Module.rank ℝ E) (x : M) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsConnected (V \ {x}) := by
  let c := extChartAt I x
  have hmem : c.target ∩ c.symm ⁻¹' (c.source ∩ U) ∈ 𝓝 (c x) :=
    Filter.inter_mem (extChartAt_target_mem_nhds x)
      ((continuousAt_extChartAt_symm x).preimage_mem_nhds
        (by rw [extChartAt_to_inv]; exact Filter.inter_mem (extChartAt_source_mem_nhds x) hU))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 hmem
  let B := Metric.ball (c x) r
  have hB_tgt : B ⊆ c.target := fun z hz ↦ (hr_sub hz).1
  let V := c.symm '' B
  have hV_eq : V = c.source ∩ c ⁻¹' B := by
    ext y
    refine ⟨?_, fun ⟨hy_src, hyB⟩ ↦ ⟨c y, hyB, c.left_inv hy_src⟩⟩
    rintro ⟨z, hzB, rfl⟩
    exact ⟨c.map_target (hB_tgt hzB), by rw [mem_preimage, c.right_inv (hB_tgt hzB)]; exact hzB⟩
  have hsdiff : V \ {x} = c.symm '' (B \ {c x}) := by
    ext y
    refine ⟨fun ⟨⟨z, hzB, hz_eq⟩, hyx⟩ ↦ ⟨z, ⟨hzB, fun hzx ↦ hyx ?_⟩, hz_eq⟩, ?_⟩
    · rw [← hz_eq, hzx]; exact extChartAt_to_inv x
    · rintro ⟨z, ⟨hzB, hzx⟩, rfl⟩
      exact ⟨⟨z, hzB, rfl⟩, fun h_eq ↦ hzx (c.right_inv (hB_tgt hzB) ▸ congrArg c h_eq)⟩
  refine ⟨V, hV_eq ▸ isOpen_extChartAt_preimage' x Metric.isOpen_ball,
    ⟨c x, Metric.mem_ball_self hr_pos, extChartAt_to_inv x⟩,
    by rintro _ ⟨z, hzB, rfl⟩; exact (hr_sub hzB).2.2, ?_⟩
  rw [hsdiff]
  exact (TauCeti.isConnected_ball_sdiff_singleton hrank (c x) hr_pos).image _
    ((continuousOn_extChartAt_symm x).mono (sdiff_subset.trans hB_tgt))

private lemma isPathConnected_compl_equator_union_finite
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [ConnectedSpace M]
    (hrank : 1 < Module.rank ℝ E) {m : ℕ} {R : ℝ} (hR : 0 < R)
    (ψ : OpenPartialHomeomorph M (ℝ × EuclideanSpace ℝ (Fin m)))
    (hψ_ball : euclidClosedBall m (2 * R) ⊆ ψ.target)
    (F : Finset M) :
    IsPathConnected ((ψ.symm '' equatorSet m R ∪ (F : Set M))ᶜ) := by
  have : LocallyPathConnectedSpace M := I.locallyPathConnectedSpace_of_chartedSpace M
  let A : Set M := ψ.symm '' equatorSet m R
  let S : Set M := A ∪ (F : Set M)
  have hA_sub_tgt : equatorSet m R ⊆ ψ.target := fun p hp ↦ hψ_ball <| by
    rw [mem_equatorSet_iff] at hp
    rw [mem_euclidClosedBall_iff, hp.1, hp.2]
    nlinarith
  have hA_cpt : IsCompact A :=
    (isCompact_equatorSet m R).image_of_continuousOn (ψ.continuousOn_symm.mono hA_sub_tgt)
  have hS_closed : IsClosed S := hA_cpt.isClosed.union F.finite_toSet.isClosed
  have hloc : ∀ x ∈ S, ∀ U ∈ 𝓝 x, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsConnected (V \ S) := by
    intro x hxS U hU_nhds
    by_cases hxA : x ∈ A
    · obtain ⟨p, hpA, rfl⟩ := hxA
      have hp_tgt : p ∈ ψ.target := hA_sub_tgt hpA
      have hU0_nhds : (ψ.source \ ((F : Set M) \ {ψ.symm p})) ∩ U ∈ 𝓝 (ψ.symm p) :=
        Filter.inter_mem ((ψ.open_source.sdiff F.finite_toSet.sdiff.isClosed).mem_nhds
          ⟨ψ.map_target hp_tgt, fun h ↦ h.2 rfl⟩) hU_nhds
      have hpre_nhds :
          ψ.symm ⁻¹' ((ψ.source \ ((F : Set M) \ {ψ.symm p})) ∩ U) ∩ ψ.target ∈ 𝓝 p :=
        Filter.inter_mem
          ((ψ.continuousOn_symm.continuousAt (ψ.open_target.mem_nhds hp_tgt)).preimage_mem_nhds
            hU0_nhds) (ψ.open_target.mem_nhds hp_tgt)
      have hp_eq := (mem_equatorSet_iff m R p).1 hpA
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.1 hpre_nhds
      let B : Set (ℝ × EuclideanSpace ℝ (Fin m)) := Ioo (-r) r ×ˢ Metric.ball p.2 r
      have hB_ball : B ⊆ Metric.ball p r := by
        intro q ⟨hq1, hq2⟩
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨by rw [Real.dist_eq, hp_eq.1, sub_zero, abs_lt]; exact hq1, hq2⟩
      have hB_sub := hB_ball.trans hr_sub
      have hB_tgt : B ⊆ ψ.target := fun q hq ↦ (hB_sub hq).2
      let V : Set M := ψ.symm '' B
      have hV_eq : V = ψ.source ∩ ψ ⁻¹' B := by
        ext y
        refine ⟨?_, fun ⟨hy_src, hyB⟩ ↦ ⟨ψ y, hyB, ψ.left_inv hy_src⟩⟩
        rintro ⟨q, hqB, rfl⟩
        exact ⟨ψ.map_target (hB_tgt hqB), by rw [mem_preimage, ψ.right_inv (hB_tgt hqB)]; exact hqB⟩
      have hsdiff : V \ S = ψ.symm '' (B \ equatorSet m R) := by
        ext y
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨q, hqB, rfl⟩, hyS⟩
          exact ⟨q, ⟨hqB, fun hqA ↦ hyS (Or.inl ⟨q, hqA, rfl⟩)⟩, rfl⟩
        · rintro ⟨q, ⟨hqB, hq_nA⟩, rfl⟩
          refine ⟨⟨q, hqB, rfl⟩, fun hyS ↦ ?_⟩
          rcases hyS with ⟨q', hq'A, h_eq⟩ | hyF
          · exact hq_nA (ψ.symm.injOn (hB_tgt hqB) (hA_sub_tgt hq'A) h_eq.symm ▸ hq'A)
          · by_cases hqp : ψ.symm q = ψ.symm p
            · exact hq_nA (ψ.symm.injOn (hB_tgt hqB) hp_tgt hqp ▸ hpA)
            · exact (hB_sub hqB).1.1.2 ⟨hyF, hqp⟩
      refine ⟨V, hV_eq ▸ ψ.isOpen_inter_preimage (isOpen_Ioo.prod Metric.isOpen_ball),
        ⟨p, ⟨by rw [hp_eq.1]; exact ⟨by linarith, hr_pos⟩, Metric.mem_ball_self hr_pos⟩, rfl⟩,
        by rintro _ ⟨q, hqB, rfl⟩; exact (hB_sub hqB).1.2, ?_⟩
      rw [hsdiff]
      exact (isPathConnected_box_sdiff_equator hR hr_pos hp_eq.2).isConnected.image _
        (ψ.continuousOn_symm.mono (sdiff_subset.trans hB_tgt))
    · have hS_other_closed : IsClosed (A ∪ ((F : Set M) \ {x})) :=
        hA_cpt.isClosed.union F.finite_toSet.sdiff.isClosed
      obtain ⟨V, hV_open, hxV, hV_sub, hV_conn⟩ :=
        exists_open_sdiff_singleton_isConnected (I := I) hrank x
          (Filter.inter_mem (hS_other_closed.isOpen_compl.mem_nhds
            (by rintro (h | ⟨_, hne⟩); exacts [hxA h, hne rfl])) hU_nhds)
      have hsdiff : V \ S = V \ {x} := by
        ext y
        refine ⟨fun ⟨hyV, hyS⟩ ↦ ⟨hyV, fun hyx ↦ hyS (hyx ▸ hxS)⟩, fun ⟨hyV, hyx⟩ ↦ ⟨hyV, ?_⟩⟩
        rintro (hyA | hyF)
        · exact (hV_sub hyV).1 (Or.inl hyA)
        · exact (hV_sub hyV).1 (Or.inr ⟨hyF, hyx⟩)
      exact ⟨V, hV_open, hxV, fun y hy ↦ (hV_sub hy).2, hsdiff ▸ hV_conn⟩
  have hpre : IsPreconnected Sᶜ := isPreconnected_compl_of_forall_nhds_punctured hS_closed hloc
  have hne : Sᶜ.Nonempty := by
    obtain ⟨x₀⟩ := ConnectedSpace.toNonempty (α := M)
    by_cases hx₀ : x₀ ∈ S
    · obtain ⟨V, _, _, _, hV_conn⟩ := hloc x₀ hx₀ univ univ_mem
      obtain ⟨w, _, hw⟩ := hV_conn.nonempty
      exact ⟨w, hw⟩
    · exact ⟨x₀, hx₀⟩
  exact hS_closed.isOpen_compl.isConnected_iff_isPathConnected.1 ⟨hne, hpre⟩

private lemma isPathConnected_compl_tube_union_finite
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [ConnectedSpace M]
    (hrank : 1 < Module.rank ℝ E) {m : ℕ} {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hρR : ρ < R / 8)
    (ψ : OpenPartialHomeomorph M (ℝ × EuclideanSpace ℝ (Fin m)))
    (hψ_ball : euclidClosedBall m (2 * R) ⊆ ψ.target)
    {F : Finset M} (hF_disj : Disjoint (ψ.symm '' closedTube (m := m) R (2 * ρ)) (F : Set M)) :
    IsPathConnected ((ψ.symm '' closedTube (m := m) R ρ ∪ (F : Set M))ᶜ) := by
  classical
  let A : Set M := ψ.symm '' equatorSet m R
  let N_bar : Set M := ψ.symm '' closedTube (m := m) R ρ
  let N_two : Set M := ψ.symm '' closedTube (m := m) R (2 * ρ)
  let U_AF : Set M := (A ∪ (F : Set M))ᶜ
  let U_NF : Set M := (N_bar ∪ (F : Set M))ᶜ
  have h2ρ_lt : 2 * ρ < R / 4 := by linarith
  have htube2_tgt : closedTube (m := m) R (2 * ρ) ⊆ ψ.target :=
    (closedTube_subset_euclidBall hR (by positivity) h2ρ_lt).trans fun p hp ↦
      hψ_ball ((mem_euclidBall_iff m (2 * R) p).1 hp).le
  have htube1_sub2 : closedTube (m := m) R ρ ⊆ closedTube (m := m) R (2 * ρ) := fun p hp ↦ by
    rw [mem_closedTube_iff] at hp ⊢; nlinarith
  have htube1_tgt : closedTube (m := m) R ρ ⊆ ψ.target := htube1_sub2.trans htube2_tgt
  have hpc_AF : IsPathConnected U_AF :=
    isPathConnected_compl_equator_union_finite (I := I) hrank hR ψ hψ_ball F
  let P_fn : M → M := fun x ↦
    if x ∈ ψ.source ∧ tubeRadSq R (ψ x) ≤ (2 * ρ) ^ 2 then
      ψ.symm (tubePushCoord R ρ (ψ x))
    else x
  have hP_cont : ContinuousOn P_fn U_AF := by
    let O₁ : Set M := U_AF ∩ ψ.source
    let O₂ : Set M := U_AF ∩ N_twoᶜ
    have hN_two_closed : IsClosed N_two :=
      ((isCompact_closedTube hR (by positivity) h2ρ_lt).image_of_continuousOn
        (ψ.continuousOn_symm.mono htube2_tgt)).isClosed
    have hcov : U_AF ⊆ ψ.source ∪ N_twoᶜ := fun x _ ↦
      (em (x ∈ ψ.source)).imp id fun hx ⟨p, hp, hxp⟩ ↦ hx (hxp ▸ ψ.map_target (htube2_tgt hp))
    have hP_O₁ : ContinuousOn P_fn O₁ := by
      have h_eq : EqOn P_fn (fun x ↦ ψ.symm (tubePushCoord R ρ (ψ x))) O₁ := by
        intro x ⟨_, hx_src⟩
        dsimp only [P_fn]
        by_cases h_le : tubeRadSq R (ψ x) ≤ (2 * ρ) ^ 2
        · exact ite_eq_left_iff.2 fun h ↦ (h ⟨hx_src, h_le⟩).elim
        · rw [ite_eq_right_iff.2 fun h ↦ (h_le h.2).elim,
            tubePushCoord_of_ge hρ hρR (not_le.1 h_le).le, ψ.left_inv hx_src]
      refine ContinuousOn.congr ?_ h_eq
      have hψ_maps : MapsTo ψ O₁ (equatorSet m R)ᶜ := fun x ⟨hxU, hx_src⟩ h_eq_set ↦
        hxU (Or.inl ⟨ψ x, h_eq_set, ψ.left_inv hx_src⟩)
      have hpush_maps : MapsTo (fun x ↦ tubePushCoord R ρ (ψ x)) O₁ ψ.target := by
        intro x ⟨hxU, hx_src⟩
        dsimp only
        by_cases h_in : ψ x ∈ closedTube R (2 * ρ)
        · exact htube2_tgt (tubePushCoord_mem_closedTube hρ hρR (hψ_maps ⟨hxU, hx_src⟩) h_in)
        · have hgt := not_le.1 ((mem_closedTube_iff R (2 * ρ) (ψ x)).not.1 h_in)
          rw [tubePushCoord_of_ge hρ hρR hgt.le]
          exact ψ.map_source hx_src
      exact ψ.continuousOn_symm.comp
        ((continuousOn_tubePushCoord hρ hρR).comp (ψ.continuousOn.mono inter_subset_right) hψ_maps)
        hpush_maps
    have hP_O₂ : ContinuousOn P_fn O₂ :=
      continuousOn_id.congr fun x ⟨_, hx_nN⟩ ↦
        ite_eq_right_iff.2 fun ⟨hx_src, hle⟩ ↦ (hx_nN ⟨ψ x, hle, ψ.left_inv hx_src⟩).elim
    intro x hxU
    rcases hcov hxU with hx1 | hx2
    · exact (hP_O₁ x ⟨hxU, hx1⟩).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ψ.open_source.mem_nhds hx1)))
    · have h_nhds2 := hN_two_closed.isOpen_compl.mem_nhds hx2
      exact (hP_O₂ x ⟨hxU, hx2⟩).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds h_nhds2))
  have hP_maps : MapsTo P_fn U_AF U_NF := by
    intro x hxU
    have hx_nA : x ∉ A := fun h ↦ hxU (Or.inl h)
    have hx_nF : x ∉ (F : Set M) := fun h ↦ hxU (Or.inr h)
    by_cases h_cond : x ∈ ψ.source ∧ tubeRadSq R (ψ x) ≤ (2 * ρ) ^ 2
    · obtain ⟨hx_src, h_le⟩ := h_cond
      have hPx : P_fn x = ψ.symm (tubePushCoord R ρ (ψ x)) :=
        ite_eq_left_iff.2 fun h ↦ (h ⟨hx_src, h_le⟩).elim
      rw [hPx]
      have hψx_nA : ψ x ∉ equatorSet m R := fun h ↦ hx_nA ⟨ψ x, h, ψ.left_inv hx_src⟩
      have hq_mem2 := tubePushCoord_mem_closedTube hρ hρR hψx_nA h_le
      have hq_gt := tubeRadSq_tubePushCoord_gt hρ hρR hψx_nA
      rintro (⟨q', hq'1, h_eq⟩ | hF_mem)
      · rw [ψ.symm.injOn (htube2_tgt hq_mem2) (htube1_tgt hq'1) h_eq.symm] at hq_gt
        exact hq_gt.not_ge hq'1
      · exact disjoint_left.1 hF_disj ⟨tubePushCoord R ρ (ψ x), hq_mem2, rfl⟩ hF_mem
    · have hPx : P_fn x = x := ite_eq_right_iff.2 fun h ↦ (h_cond h).elim
      rw [hPx]
      rintro (⟨q', hq'1, rfl⟩ | hF_mem)
      · exact h_cond ⟨ψ.map_target (htube1_tgt hq'1),
          (ψ.right_inv (htube1_tgt hq'1)).symm ▸ htube1_sub2 hq'1⟩
      · exact hx_nF hF_mem
  have hjoined_self : ∀ x ∈ U_NF, JoinedIn U_NF x (P_fn x) := by
    intro x hxUN
    by_cases h_cond : x ∈ ψ.source ∧ tubeRadSq R (ψ x) ≤ (2 * ρ) ^ 2
    · obtain ⟨hx_src, h_le⟩ := h_cond
      have hPx : P_fn x = ψ.symm (tubePushCoord R ρ (ψ x)) :=
        ite_eq_left_iff.2 fun h ↦ (h ⟨hx_src, h_le⟩).elim
      rw [hPx]
      have hgt : ρ ^ 2 < tubeRadSq R (ψ x) :=
        by_contra fun hle1 ↦ hxUN (Or.inl ⟨ψ x, not_lt.1 hle1, ψ.left_inv hx_src⟩)
      let D_coord := closedTube (m := m) R (2 * ρ) \ closedTube R ρ
      have hD_maps : MapsTo ψ.symm D_coord U_NF := by
        intro q ⟨hq2, hq1⟩
        rintro (⟨q', hq'1, h_eq⟩ | hF_mem)
        · exact hq1 (ψ.symm.injOn (htube2_tgt hq2) (htube1_tgt hq'1) h_eq.symm ▸ hq'1)
        · exact disjoint_left.1 hF_disj ⟨q, hq2, rfl⟩ hF_mem
      obtain ⟨γ, hγ⟩ := joinedIn_self_tubePushCoord hρ hρR hgt Subset.rfl ⟨h_le, not_le.2 hgt⟩
      exact ⟨⟨⟨fun τ ↦ ψ.symm (γ τ),
        (ψ.continuousOn_symm.mono (sdiff_subset.trans htube2_tgt)).comp_continuous γ.continuous
          hγ⟩, by simp [ψ.left_inv hx_src], by simp⟩, fun τ ↦ hD_maps (hγ τ)⟩
    · have hPx : P_fn x = x := ite_eq_right_iff.2 fun h ↦ (h_cond h).elim
      rw [hPx]
      exact JoinedIn.refl hxUN
  have hUN_sub_UAF : U_NF ⊆ U_AF := fun x hxUN ↦ by
    rintro (⟨p, hpA, rfl⟩ | hxF)
    · exact hxUN (Or.inl ⟨p, equatorSet_subset_closedTube R ρ hpA, rfl⟩)
    · exact hxUN (Or.inr hxF)
  have himg_pc : IsPathConnected (P_fn '' U_AF) := hpc_AF.image' hP_cont
  obtain ⟨z₀, hz₀_AF⟩ := hpc_AF.nonempty
  refine ⟨P_fn z₀, hP_maps hz₀_AF, fun y hyUN ↦ ?_⟩
  exact ((himg_pc.joinedIn _ (mem_image_of_mem P_fn hz₀_AF) _
    (mem_image_of_mem P_fn (hUN_sub_UAF hyUN))).mono hP_maps.image_subset).trans
    (hjoined_self y hyUN).symm

private lemma exists_diffeomorph_move_point_in_open
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    {U : Set M} (hU : IsOpen U) (hU_pc : IsPathConnected U) {x₀ y₀ : M} (hx₀ : x₀ ∈ U)
    (hy₀ : y₀ ∈ U) :
    ∃ (Φ : M ≃ₘ⟮I, I⟯ M) (K : Set M),
      IsCompact K ∧ K ⊆ U ∧ Φ x₀ = y₀ ∧ EqOn Φ id Kᶜ := by
  let Orb : Set M := {z ∈ U | ∃ (Φ : M ≃ₘ⟮I, I⟯ M) (K : Set M),
    IsCompact K ∧ K ⊆ U ∧ Φ x₀ = z ∧ EqOn Φ id Kᶜ}
  have hx₀_orb : x₀ ∈ Orb :=
    ⟨hx₀, Diffeomorph.refl I M ∞, ∅, isCompact_empty, empty_subset U, rfl, fun _ _ ↦ rfl⟩
  have hOrb_open : IsOpen Orb := by
    rw [isOpen_iff_forall_mem_open]
    rintro z ⟨hzU, Φ₁, K₁, hK₁_cpt, hK₁_sub, hΦ₁_x₀, hΦ₁_id⟩
    obtain ⟨W, hW_open, hzW, K₂, S, f_mv, hK₂_cpt, hK₂_sub, _, _, hS_eq, _, hS_id⟩ :=
      TauCeti.exists_contMDiff_family_apply_eq (I := I) (n := ⊤) le_top hU hzU
    refine ⟨W ∩ U, ?_, hW_open.inter hU, hzW, hzU⟩
    intro w ⟨hwW, hwU⟩
    refine ⟨hwU, Φ₁.trans (S (f_mv w)), K₁ ∪ K₂, hK₁_cpt.union hK₂_cpt,
      union_subset hK₁_sub hK₂_sub, ?_, ?_⟩
    · simp only [Diffeomorph.coe_trans, comp_apply, hΦ₁_x₀, hS_eq w hwW]
    · intro q hq
      simp only [Diffeomorph.coe_trans, comp_apply, id_eq]
      rw [hΦ₁_id (fun h ↦ hq (Or.inl h)), id_eq, hS_id (f_mv w) (fun h ↦ hq (Or.inr h)), id_eq]
  have hCompl_open : IsOpen (U \ Orb) := by
    rw [isOpen_iff_forall_mem_open]
    rintro z ⟨hzU, hz_nOrb⟩
    obtain ⟨W, hW_open, hzW, K₂, S, f_mv, hK₂_cpt, hK₂_sub, _, _, hS_eq, _, hS_id⟩ :=
      TauCeti.exists_contMDiff_family_apply_eq (I := I) (n := ⊤) le_top hU hzU
    refine ⟨W ∩ U, ?_, hW_open.inter hU, hzW, hzU⟩
    rintro w ⟨hwW, hwU⟩
    refine ⟨hwU, fun ⟨_, Φ₁, K₁, hK₁_cpt, hK₁_sub, hΦ₁_x₀, hΦ₁_id⟩ ↦ hz_nOrb ?_⟩
    refine ⟨hzU, Φ₁.trans (S (f_mv w)).symm, K₁ ∪ K₂, hK₁_cpt.union hK₂_cpt,
      union_subset hK₁_sub hK₂_sub, ?_, ?_⟩
    · simp only [Diffeomorph.coe_trans, comp_apply, hΦ₁_x₀]
      exact (S (f_mv w)).symm_apply_eq.2 (hS_eq w hwW).symm
    · intro q hq
      simp only [Diffeomorph.coe_trans, comp_apply, id_eq]
      rw [hΦ₁_id (fun h ↦ hq (Or.inl h)), id_eq]
      exact (S (f_mv w)).symm_apply_eq.2 (hS_id (f_mv w) (fun h ↦ hq (Or.inr h))).symm
  have hdisj : U ∩ (Orb ∩ (U \ Orb)) = ∅ :=
    eq_empty_iff_forall_notMem.2 fun _ ⟨_, hyO, _, hynO⟩ ↦ hynO hyO
  have hsub : U ⊆ Orb :=
    (isPreconnected_iff_subset_of_disjoint.1 hU_pc.isConnected.isPreconnected Orb (U \ Orb)
      hOrb_open hCompl_open (fun y hy ↦ (em (y ∈ Orb)).imp id fun h ↦ ⟨hy, h⟩) hdisj)
      |>.resolve_right fun h_all ↦ (h_all hx₀).2 hx₀_orb
  obtain ⟨_, Φ, K, hK_cpt, hK_sub, hΦ, hΦ_id⟩ := hsub hy₀
  exact ⟨Φ, K, hK_cpt, hK_sub, hΦ, hΦ_id⟩

private lemma exists_diffeomorph_move_finset_off_tube
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [ConnectedSpace M]
    [IsManifold I ∞ M]
    (hrank : 1 < Module.rank ℝ E) {m : ℕ} {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hρR : ρ < R / 8)
    (ψ : OpenPartialHomeomorph M (ℝ × EuclideanSpace ℝ (Fin m)))
    (hψ_ball : euclidClosedBall m (2 * R) ⊆ ψ.target) :
    ∀ (C : Finset M), Disjoint (ψ.symm '' closedTube (m := m) R ρ) (C : Set M) →
      ∃ (Φ : M ≃ₘ⟮I, I⟯ M) (K : Set M),
        IsCompact K ∧ Disjoint (ψ.symm '' closedTube (m := m) R ρ) K ∧
        EqOn Φ id Kᶜ ∧ (∀ x ∈ C, Φ x ∈ ψ.symm '' euclidBall m (R / 4)) := by
  classical
  let N_bar : Set M := ψ.symm '' closedTube (m := m) R ρ
  let N_two : Set M := ψ.symm '' closedTube (m := m) R (2 * ρ)
  let B_tgt : Set M := ψ.symm '' euclidBall m (R / 4)
  have h2ρ_lt : 2 * ρ < R / 4 := by linarith
  have htube2_tgt : closedTube (m := m) R (2 * ρ) ⊆ ψ.target :=
    (closedTube_subset_euclidBall hR (by positivity) h2ρ_lt).trans fun p hp ↦
      hψ_ball ((mem_euclidBall_iff m (2 * R) p).1 hp).le
  have htube1_sub2 : closedTube (m := m) R ρ ⊆ closedTube (m := m) R (2 * ρ) := fun p hp ↦ by
    rw [mem_closedTube_iff] at hp ⊢; nlinarith
  have hN_bar_closed : IsClosed N_bar :=
    ((isCompact_closedTube hR hρ.le (h2ρ_lt.trans' (by linarith))).image_of_continuousOn
      (ψ.continuousOn_symm.mono (htube1_sub2.trans htube2_tgt))).isClosed
  have hB4_tgt : euclidBall m (R / 4) ⊆ ψ.target := fun p hp ↦ hψ_ball <| by
    rw [mem_euclidBall_iff] at hp
    rw [mem_euclidClosedBall_iff]
    nlinarith [hp]
  have hB_disj_N2 : Disjoint N_two B_tgt := by
    rw [disjoint_left]
    rintro _ ⟨p, hp_t, rfl⟩ ⟨q, hq_b, h_eq⟩
    have hpq : p = q := ψ.symm.injOn (htube2_tgt hp_t) (hB4_tgt hq_b) h_eq.symm
    rw [← hpq] at hq_b
    exact disjoint_left.1 (closedTube_disjoint_euclidClosedBall hR (by positivity) h2ρ_lt)
      hp_t ((mem_euclidBall_iff m (R / 4) p).1 hq_b).le
  have hB_inf : B_tgt.Infinite := by
    let f_ray : ℕ → M := fun j ↦
      ψ.symm ((R / (8 * ((j : ℝ) + 1)), (0 : EuclideanSpace ℝ (Fin m))))
    have h_ray_ball : ∀ j : ℕ, (R / (8 * ((j : ℝ) + 1)), (0 : EuclideanSpace ℝ (Fin m))) ∈
        euclidBall m (R / 4) := fun j ↦ by
      rw [mem_euclidBall_iff]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)
      have hlt : R / (8 * ((j : ℝ) + 1)) < R / 4 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      nlinarith [show 0 ≤ R / (8 * ((j : ℝ) + 1)) by positivity]
    have h_ray_inj : Function.Injective f_ray := by
      intro i j hij
      have h1 : R / (8 * ((i : ℝ) + 1)) = R / (8 * ((j : ℝ) + 1)) :=
        congrArg Prod.fst (ψ.symm.injOn (hB4_tgt (h_ray_ball i)) (hB4_tgt (h_ray_ball j)) hij)
      rw [div_eq_div_iff (by positivity : (8 * ((i : ℝ) + 1)) ≠ 0)
        (by positivity : (8 * ((j : ℝ) + 1)) ≠ 0)] at h1
      exact Nat.cast_injective (by nlinarith : (i : ℝ) = (j : ℝ))
    have h_range_sub : range f_ray ⊆ B_tgt :=
      range_subset_iff.2 fun j ↦ ⟨_, h_ray_ball j, rfl⟩
    exact (infinite_range_of_injective h_ray_inj).mono h_range_sub
  intro C
  induction C using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨Diffeomorph.refl I M ∞, ∅, isCompact_empty, Set.disjoint_empty _,
      fun _ _ ↦ rfl, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | insert c C hc_nmem ih =>
    intro hC_disj
    have hC_sub_disj : Disjoint N_bar (C : Set M) :=
      hC_disj.mono_right (Finset.coe_subset.2 (Finset.subset_insert c C))
    obtain ⟨Φ₁, K₁, hK₁_cpt, hK₁_disj, hΦ₁_id, hΦ₁_mem⟩ := ih hC_sub_disj
    let F_img : Finset M := C.image Φ₁
    have hF_disj : Disjoint N_two (F_img : Set M) := by
      rw [Finset.coe_image, disjoint_left]
      rintro y hyN2 ⟨z, hzC, rfl⟩
      exact disjoint_left.1 hB_disj_N2 hyN2 (hΦ₁_mem z hzC)
    let c' : M := Φ₁ c
    have hc'_not_F : c' ∉ (F_img : Set M) := by
      rw [Finset.coe_image]
      rintro ⟨z, hzC, h_eq⟩
      exact hc_nmem (Φ₁.injective h_eq ▸ hzC)
    have hc'_not_N : c' ∉ N_bar := by
      intro hc'N
      have hc'nK₁ : c' ∉ K₁ := disjoint_left.1 hK₁_disj hc'N
      exact disjoint_left.1 hC_disj (Φ₁.injective (hΦ₁_id hc'nK₁).symm ▸ hc'N)
        (Finset.mem_insert_self c C)
    let U' : Set M := (N_bar ∪ (F_img : Set M))ᶜ
    have hU'_open : IsOpen U' :=
      (hN_bar_closed.union F_img.finite_toSet.isClosed).isOpen_compl
    have hU'_pc : IsPathConnected U' :=
      isPathConnected_compl_tube_union_finite (I := I) hrank hR hρ hρR ψ hψ_ball hF_disj
    have hc'_U' : c' ∈ U' := fun h ↦ h.elim hc'_not_N hc'_not_F
    obtain ⟨y_dest, hy_B, hy_not_F⟩ := (hB_inf.sdiff F_img.finite_toSet).nonempty
    have hy_U' : y_dest ∈ U' := by
      rintro (hyN | hyF)
      · exact disjoint_left.1 hB_disj_N2 (Set.image_mono htube1_sub2 hyN) hy_B
      · exact hy_not_F hyF
    obtain ⟨Φ₂, K₂, hK₂_cpt, hK₂_sub, hΦ₂_c', hΦ₂_id⟩ :=
      exists_diffeomorph_move_point_in_open (I := I) hU'_open hU'_pc hc'_U' hy_U'
    have hK₂_disj_N : Disjoint N_bar K₂ :=
      disjoint_left.2 fun z hzN hzK₂ ↦ (hK₂_sub hzK₂) (Or.inl hzN)
    refine ⟨Φ₁.trans Φ₂, K₁ ∪ K₂, hK₁_cpt.union hK₂_cpt, hK₁_disj.union_right hK₂_disj_N, ?_, ?_⟩
    · intro q hq
      simp only [Diffeomorph.coe_trans, comp_apply, id_eq]
      rw [hΦ₁_id (fun h ↦ hq (Or.inl h)), id_eq, hΦ₂_id (fun h ↦ hq (Or.inr h)), id_eq]
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hxC
      · simp only [Diffeomorph.coe_trans, comp_apply, show Φ₁ x = c' from rfl, hΦ₂_c']
        exact hy_B
      · simp only [Diffeomorph.coe_trans, comp_apply]
        have hx_F : Φ₁ x ∈ (F_img : Set M) := Finset.mem_coe.2 (Finset.mem_image_of_mem _ hxC)
        rw [hΦ₂_id fun hK₂ ↦ (hK₂_sub hK₂) (Or.inr hx_F), id_eq]
        exact hΦ₁_mem x hxC

/-- **Relative Morse preparation near the equator**: on a closed connected smooth boundaryless
manifold `M` of dimension `n = m + 1 ≥ 2`, if a smooth chart `ψ` contains the closed Euclidean ball
`euclidClosedBall m (2 * R)` (`R > 0`) in `(t, u)` coordinates, there exists a global Morse function
`f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯` equal to `(ψ ·).1` on a neighborhood of the equator
`ψ.symm '' equatorSet m R` whose critical points all lie in `ψ.symm '' euclidBall m (R / 4)`. -/
theorem exists_isMorse_near_equator
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M]
    {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (ψ : OpenPartialHomeomorph M (ℝ × EuclideanSpace ℝ (Fin m)))
    (hψ_smooth : ContMDiffOn I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) ∞ ψ ψ.source)
    (hψ_inv : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) I ∞ ψ.symm ψ.target)
    (hψ_ball : euclidClosedBall m (2 * R) ⊆ ψ.target) :
    ∃ f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯,
      TauCeti.IsMorse I f ∧
      (∀ᶠ x in 𝓝ˢ (ψ.symm '' equatorSet m R), f x = (ψ x).1) ∧
      TauCeti.criticalPoints I f ⊆ ψ.symm '' euclidBall m (R / 4) := by
  have h0_tgt : (0 : ℝ × EuclideanSpace ℝ (Fin m)) ∈ ψ.target := hψ_ball <| by
    rw [mem_euclidClosedBall_iff]
    simp only [Prod.fst_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Prod.snd_zero, norm_zero, add_zero]
    positivity
  have : Nonempty M := ⟨ψ.symm 0⟩
  have : FiniteDimensional ℝ E := FiniteDimensional.of_locallyCompact_manifold M I
  have hfinrank : Module.finrank ℝ E = m + 1 :=
    finrank_eq_add_one_of_chart ψ hψ_smooth hψ_inv h0_tgt
  have hrank : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank, hfinrank]
    exact_mod_cast Nat.succ_lt_succ hm
  let C_prot : Set M := ψ.symm '' euclidClosedBall m (2 * R)
  have hC_prot_cpt : IsCompact C_prot :=
    (isCompact_euclidClosedBall m (2 * R)).image_of_continuousOn
      (ψ.continuousOn_symm.mono hψ_ball)
  obtain ⟨f_base, W, hW_open, hCW, hW_src, hf_base_eq⟩ :=
    exists_smooth_chart_fst_extension ψ hψ_smooth (isCompact_euclidClosedBall m (2 * R)) hψ_ball
  have hf_base_morse : TauCeti.IsMorseOn I f_base (univ ∩ C_prot) := by
    rw [TauCeti.isMorseOn_iff_criticalPoints]
    refine ⟨f_base.contMDiff.contMDiffOn, fun y hy hcrit ↦ ?_⟩
    have hyW : y ∈ W := hCW hy.2
    have hev : (f_base : M → ℝ) =ᶠ[𝓝 y] fun z ↦ (ψ z).1 :=
      eventuallyEq_of_mem (hW_open.mem_nhds hyW) hf_base_eq
    exact (mfderiv_chart_fst_ne_zero ψ hψ_smooth hψ_inv (hW_src hyW) hev
      (TauCeti.mem_criticalPoints_iff_mfderiv_eq_zero.1 hcrit)).elim
  obtain ⟨f₀, -, hf₀_morse_univ, -, hf₀_supp⟩ :=
    f_base.exists_isMorseOn_hasCompactSupport_sub_compl isCompact_univ hC_prot_cpt.isClosed
      hf_base_morse (univ_mem : Set.univ ∈ 𝓝 f_base)
  have hf₀_morse : TauCeti.IsMorse I f₀ := TauCeti.isMorseOn_univ.1 hf₀_morse_univ
  let d_fn : M → ℝ := fun z ↦ f₀ z - f_base z
  let W₀ : Set M := W ∩ (tsupport d_fn)ᶜ
  have hW₀_open : IsOpen W₀ := hW_open.inter (isClosed_tsupport d_fn).isOpen_compl
  have hCW₀ : C_prot ⊆ W₀ := fun y hy ↦ ⟨hCW hy, fun hmem ↦ hf₀_supp hmem hy⟩
  have hf₀_eq_W₀ : ∀ y ∈ W₀, f₀ y = (ψ y).1 := by
    intro y ⟨hyW, hy_nsupp⟩
    have hsub0 : f₀ y - f_base y = 0 := image_eq_zero_of_notMem_tsupport (f := d_fn) hy_nsupp
    linarith [hf_base_eq y hyW]
  have hcrit_disj_W₀ : Disjoint W₀ (TauCeti.criticalPoints I f₀) := by
    rw [disjoint_left]
    intro y hyW₀ hcrit
    have hev : (f₀ : M → ℝ) =ᶠ[𝓝 y] fun z ↦ (ψ z).1 :=
      eventuallyEq_of_mem (hW₀_open.mem_nhds hyW₀) hf₀_eq_W₀
    exact mfderiv_chart_fst_ne_zero ψ hψ_smooth hψ_inv (hW_src hyW₀.1) hev
      (TauCeti.mem_criticalPoints_iff_mfderiv_eq_zero.1 hcrit)
  let ρ : ℝ := R / 16
  have hρ_pos : 0 < ρ := by positivity
  have hρ_lt : ρ < R / 8 := by dsimp only [ρ]; linarith
  let N_bar : Set M := ψ.symm '' closedTube (m := m) R ρ
  have htube_sub_2R : closedTube (m := m) R ρ ⊆ euclidClosedBall m (2 * R) :=
    (closedTube_subset_euclidBall hR hρ_pos.le (by linarith)).trans fun p hp ↦
      ((mem_euclidBall_iff m (2 * R) p).1 hp).le
  have hN_bar_sub_C : N_bar ⊆ C_prot := Set.image_mono htube_sub_2R
  have hcrit_fin : (TauCeti.criticalPoints I f₀).Finite := hf₀_morse.finite_criticalPoints
  let C_fin : Finset M := hcrit_fin.toFinset
  have hN_disj_C : Disjoint N_bar (C_fin : Set M) :=
    hcrit_fin.coe_toFinset.symm ▸ hcrit_disj_W₀.mono_left (hN_bar_sub_C.trans hCW₀)
  obtain ⟨Φ, K, hK_cpt, hN_disj_K, hΦ_id, hΦ_mem⟩ :=
    exists_diffeomorph_move_finset_off_tube I hrank hR hρ_pos hρ_lt ψ hψ_ball C_fin hN_disj_C
  let f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ := f₀.comp (Φ.symm : C^∞⟮I, M; I, M⟯)
  have hf_coe : (f : M → ℝ) = f₀ ∘ Φ.symm := rfl
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [TauCeti.isMorse_iff]
    refine ⟨f.contMDiff, fun x hcrit_coord ↦ ?_⟩
    have hx_crit : x ∈ TauCeti.criticalPoints I f :=
      TauCeti.mem_criticalPoints_iff_fderiv_comp_extChartAt_symm_eq_zero.2 hcrit_coord
    rw [hf_coe] at hx_crit ⊢
    have hloc_symm : IsLocalDiffeomorphAt I I ∞ Φ.symm x := Φ.symm.isLocalDiffeomorph x
    exact (hloc_symm.isManifoldNondegenerateCriticalPoint_comp_iff (by simp)).2
      (hf₀_morse.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
        ((hloc_symm.mem_criticalPoints_comp_iff (by simp)).1 hx_crit))
  · let V_eq : Set M := W₀ ∩ Kᶜ
    have hV_eq_open : IsOpen V_eq := hW₀_open.inter hK_cpt.isClosed.isOpen_compl
    have hA_sub_N : ψ.symm '' equatorSet m R ⊆ N_bar :=
      Set.image_mono (equatorSet_subset_closedTube R ρ)
    have hA_sub_V : ψ.symm '' equatorSet m R ⊆ V_eq := fun x hx ↦
      ⟨hCW₀ (hN_bar_sub_C (hA_sub_N hx)), disjoint_left.1 hN_disj_K (hA_sub_N hx)⟩
    refine eventually_of_mem (hV_eq_open.mem_nhdsSet.2 hA_sub_V) fun x ⟨hxW₀, hxnK⟩ ↦ ?_
    change f₀ (Φ.symm x) = (ψ x).1
    have hsymm_x : Φ.symm x = x := Φ.symm_apply_eq.2 (hΦ_id hxnK).symm
    rw [hsymm_x]
    exact hf₀_eq_W₀ x hxW₀
  · intro x hx_crit
    rw [hf_coe] at hx_crit
    have hy_C : Φ.symm x ∈ C_fin := hcrit_fin.mem_toFinset.2
      (((Φ.symm.isLocalDiffeomorph x).mem_criticalPoints_comp_iff (by simp)).1 hx_crit)
    simpa only [Φ.apply_symm_apply] using hΦ_mem (Φ.symm x) hy_C

end MorsePreparation

end Manifold

namespace VectorField

open Manifold

section ExteriorSolution

private lemma exists_normalized_gradient_field
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [CompactSpace M]
    {K O_in : Set M} (hK : IsCompact K) (hO_in : IsOpen O_in) (hKO : K ⊆ O_in)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hreg : ∀ x ∈ O_in, x ∉ TauCeti.criticalPoints I f) :
    ∃ (S₀ : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯) (O : Set M),
      IsOpen O ∧ K ⊆ O ∧ O ⊆ O_in ∧ ∀ x ∈ O, mvfderiv I f x (S₀ x) = 1 := by
  classical
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I (∞ + 1) M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨g⟩ := TauCeti.nonempty_contMDiffRiemannianMetric (IB := I) (n := ⊤) (F := E)
    (E := fun x : M ↦ TangentSpace I x)
  let f_g : TauCeti.WithMetric g → ℝ := f ∘ TauCeti.WithMetric.ofWithMetric
  have hf_g : ContMDiff I 𝓘(ℝ) (∞ + 1) f_g :=
    (hf.comp TauCeti.WithMetric.contMDiff_ofWithMetric).of_le (by simp)
  let G_g : Π z : TauCeti.WithMetric g, TangentSpace I z := TauCeti.Manifold.mgradient I f_g
  let sq_g : TauCeti.WithMetric g → ℝ := fun z ↦ ‖G_g z‖ ^ 2
  have hG_g_smooth : ContMDiff I I.tangent ∞
      (fun z : TauCeti.WithMetric g ↦ (⟨z, G_g z⟩ : TangentBundle I (TauCeti.WithMetric g))) :=
    TauCeti.Manifold.contMDiff_mgradient hf_g
  have hsq_g_smooth : ContMDiff I 𝓘(ℝ) ∞ sq_g :=
    TauCeti.Manifold.contMDiff_norm_sq_mgradient hf_g
  let toWM := TauCeti.WithMetric.toWithMetric g
  let ofWM : TauCeti.WithMetric g → M := TauCeti.WithMetric.ofWithMetric
  let sq_M : M → ℝ := sq_g ∘ toWM
  have hsq_M_smooth : ContMDiff I 𝓘(ℝ) ∞ sq_M :=
    hsq_g_smooth.comp TauCeti.WithMetric.contMDiff_toWithMetric
  let G_M : Π x : M, TangentSpace I x := fun x ↦ mfderiv I I ofWM (toWM x) (G_g (toWM x))
  have hG_M_smooth : ContMDiff I I.tangent ∞ (fun x : M ↦ (⟨x, G_M x⟩ : TangentBundle I M)) :=
    ((TauCeti.WithMetric.contMDiff_ofWithMetric (g := g) (k := ∞)
      |>.contMDiff_tangentMap (m := ∞) (by simp)).comp
      (hG_g_smooth.comp TauCeti.WithMetric.contMDiff_toWithMetric)).congr fun _ ↦ rfl
  have hsq_pos : ∀ x ∈ O_in, sq_M x ≠ 0 := by
    intro x hxO h0
    have hmv0 : mvfderiv I f_g (toWM x) = 0 :=
      TauCeti.Manifold.mgradient_eq_zero_iff.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 h0))
    refine hreg x hxO (TauCeti.mem_criticalPoints.2 (ContinuousLinearMap.ext fun v ↦ ?_))
    rw [zero_apply]
    have hv := DFunLike.congr_fun hmv0 (mfderiv I I toWM x v)
    rwa [TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply,
      TauCeti.WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric] at hv
  obtain ⟨ρ_cut, hρ_smooth, hρ_one, _, hρ_supp, _⟩ :=
    hK.exists_contMDiff_one_nhds_tsupport_subset I hO_in hKO
  let coeff : M → ℝ := fun x ↦ if x ∈ O_in then ρ_cut x * (sq_M x)⁻¹ else 0
  have hcoeff_smooth : ContMDiff I 𝓘(ℝ) ∞ coeff :=
    Manifold.contMDiff_cutoff_extension hO_in hρ_smooth hρ_supp
      (hsq_M_smooth.contMDiffOn.inv₀ hsq_pos)
  let S₀ : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ :=
    ⟨fun x ↦ coeff x • G_M x, hcoeff_smooth.smul_section hG_M_smooth⟩
  let O : Set M := O_in ∩ interior {x | ρ_cut x = 1}
  refine ⟨S₀, O, hO_in.inter isOpen_interior,
    fun x hx ↦ ⟨hKO hx, subset_interior_iff_mem_nhdsSet.2 hρ_one hx⟩,
    inter_subset_left, fun x hx ↦ ?_⟩
  have hcoeff_x : coeff x = (sq_M x)⁻¹ := by
    dsimp only [coeff]
    rw [ite_eq_left_iff.2 fun h ↦ (h hx.1).elim, interior_subset hx.2, one_mul]
  change mvfderiv I f x (coeff x • G_M x) = 1
  rw [map_smul, smul_eq_mul, hcoeff_x]
  have hdf_G : mvfderiv I f x (G_M x) = sq_M x := by
    have h1 := TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply f (toWM x) (G_g (toWM x))
    change mvfderiv I f_g (toWM x) (G_g (toWM x)) = mvfderiv I f x (G_M x) at h1
    rw [← h1, TauCeti.Manifold.mvfderiv_apply_mgradient, real_inner_self_eq_norm_sq]
    rfl
  rw [hdf_G, inv_mul_cancel₀ (hsq_pos x hx.1)]

/-- **Exterior solution canonical near the equator**: on a closed connected smooth boundaryless
manifold `M` of dimension `n = m + 1 ≥ 2`, if a smooth chart `ψ` contains the closed Euclidean ball
`euclidClosedBall m (2 * R)` (`R > 0`) in `(t, u)` coordinates and `X` is a global smooth vector
field satisfying `dψ(X) = (1, 0)` on `ψ.source` (i.e. `X = ∂_t`), there exist global smooth vector
fields `Y₀, Z₀` satisfying `[Y₀, Z₀] = X` near `(ψ.symm '' euclidBall m (R / 2))ᶜ` and agreeing
with the reference pair `(X, (ψ ·).1 • X)` on a neighborhood of the equator
`ψ.symm '' equatorSet m R`. -/
theorem exists_exterior_solution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M]
    {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R)
    (ψ : OpenPartialHomeomorph M (ℝ × EuclideanSpace ℝ (Fin m)))
    (hψ_smooth : ContMDiffOn I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) ∞ ψ ψ.source)
    (hψ_inv : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) I ∞ ψ.symm ψ.target)
    (hψ_ball : euclidClosedBall m (2 * R) ⊆ ψ.target)
    (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯)
    (hX_chart : ∀ y ∈ ψ.source,
      mfderiv I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) ψ y (X y) = (1, 0)) :
    ∃ Y₀ Z₀ : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯,
      (∀ᶠ x in 𝓝ˢ (ψ.symm '' euclidBall m (R / 2))ᶜ,
        VectorField.mlieBracket I Y₀ Z₀ x = X x) ∧
      (∀ᶠ x in 𝓝ˢ (ψ.symm '' equatorSet m R),
        Y₀ x = X x ∧ Z₀ x = (ψ x).1 • X x) := by
  have h0_tgt : (0 : ℝ × EuclideanSpace ℝ (Fin m)) ∈ ψ.target := hψ_ball <| by
    rw [mem_euclidClosedBall_iff]
    simp only [Prod.fst_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Prod.snd_zero, norm_zero, add_zero]
    positivity
  have : Nonempty M := ⟨ψ.symm 0⟩
  have : FiniteDimensional ℝ E := FiniteDimensional.of_locallyCompact_manifold M I
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨f, _, hf_eq_A, hf_crit⟩ :=
    Manifold.exists_isMorse_near_equator hm hR ψ hψ_smooth hψ_inv hψ_ball
  let B_half : Set M := ψ.symm '' Manifold.euclidBall m (R / 2)
  have hB_half_tgt : Manifold.euclidBall m (R / 2) ⊆ ψ.target := fun p hp ↦ hψ_ball <| by
    rw [Manifold.mem_euclidBall_iff] at hp
    rw [Manifold.mem_euclidClosedBall_iff]; nlinarith [hp]
  have hB_half_eq : B_half = ψ.source ∩ ψ ⁻¹' Manifold.euclidBall m (R / 2) := by
    ext y
    refine ⟨?_, fun ⟨hy_src, hyB⟩ ↦ ⟨ψ y, hyB, ψ.left_inv hy_src⟩⟩
    rintro ⟨p, hp, rfl⟩
    exact ⟨ψ.map_target (hB_half_tgt hp),
      by rw [mem_preimage, ψ.right_inv (hB_half_tgt hp)]; exact hp⟩
  have hB_half_open : IsOpen B_half :=
    hB_half_eq ▸ ψ.isOpen_inter_preimage (Manifold.isOpen_euclidBall m (R / 2))
  let K : Set M := B_halfᶜ
  have hK_cpt : IsCompact K := hB_half_open.isClosed_compl.isCompact
  let B_third : Set M := ψ.symm '' Manifold.euclidClosedBall m (R / 3)
  have hB_third_tgt : Manifold.euclidClosedBall m (R / 3) ⊆ ψ.target := fun p hp ↦ hψ_ball <| by
    rw [Manifold.mem_euclidClosedBall_iff] at hp ⊢; nlinarith [hp]
  have hB_third_cpt : IsCompact B_third :=
    (Manifold.isCompact_euclidClosedBall m (R / 3)).image_of_continuousOn
      (ψ.continuousOn_symm.mono hB_third_tgt)
  let O_in : Set M := B_thirdᶜ
  have hO_in_open : IsOpen O_in := hB_third_cpt.isClosed.isOpen_compl
  have hKO_in : K ⊆ O_in := by
    rintro x hxK ⟨p, hp3, rfl⟩
    refine hxK ⟨p, ?_, rfl⟩
    rw [Manifold.mem_euclidClosedBall_iff] at hp3
    rw [Manifold.mem_euclidBall_iff]; nlinarith [hp3]
  have hreg_O_in : ∀ x ∈ O_in, x ∉ TauCeti.criticalPoints I f := by
    intro x hxO hx_crit
    obtain ⟨p, hp4, rfl⟩ := hf_crit hx_crit
    refine hxO ⟨p, ?_, rfl⟩
    rw [Manifold.mem_euclidBall_iff] at hp4
    rw [Manifold.mem_euclidClosedBall_iff]; nlinarith [hp4]
  obtain ⟨S₀, O, hO_open, hKO, _, hS₀_f⟩ :=
    exists_normalized_gradient_field hK_cpt hO_in_open hKO_in f.contMDiff hreg_O_in
  let A : Set M := ψ.symm '' Manifold.equatorSet m R
  have hA_tgt : Manifold.equatorSet m R ⊆ ψ.target := fun p hp ↦ hψ_ball <| by
    rw [Manifold.mem_equatorSet_iff] at hp
    rw [Manifold.mem_euclidClosedBall_iff, hp.1, hp.2]; nlinarith
  have hA_cpt : IsCompact A :=
    (Manifold.isCompact_equatorSet m R).image_of_continuousOn (ψ.continuousOn_symm.mono hA_tgt)
  have hAK : A ⊆ K := by
    rintro _ ⟨p, hpA, rfl⟩ ⟨q, hqB, h_eq⟩
    have hpq : p = q := ψ.symm.injOn (hA_tgt hpA) (hB_half_tgt hqB) h_eq.symm
    rw [← hpq, Manifold.mem_euclidBall_iff] at hqB
    obtain ⟨hp1, hp2⟩ := (Manifold.mem_equatorSet_iff m R p).1 hpA
    rw [hp1, hp2] at hqB; nlinarith
  obtain ⟨U_fA, hU_fA_open, hAU_fA, hf_eq_on⟩ := eventually_nhdsSet_iff_exists.1 hf_eq_A
  let W_A : Set M := ψ.source ∩ O ∩ U_fA
  have hW_A_open : IsOpen W_A := (ψ.open_source.inter hO_open).inter hU_fA_open
  have hAW_A : A ⊆ W_A := fun x hxA ↦
    ⟨⟨by obtain ⟨p, hpA, rfl⟩ := hxA; exact ψ.map_target (hA_tgt hpA), hKO (hAK hxA)⟩, hAU_fA hxA⟩
  have hX_t : ∀ y ∈ ψ.source, mvfderiv I (fun z ↦ (ψ z).1) y (X y) = 1 := by
    intro y hy
    have hψ_diff : MDifferentiableAt I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) ψ y :=
      ((hψ_smooth.mdifferentiableOn (by simp)).mdifferentiableAt (ψ.open_source.mem_nhds hy))
    have hfst_diff : MDifferentiableAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) 𝓘(ℝ) Prod.fst (ψ y) :=
      (contDiff_fst.contMDiff (n := ∞)).mdifferentiable (by simp) (ψ y)
    rw [mvfderiv_apply_eq_mfderiv_apply]
    change NormedSpace.fromTangentSpace _ (mfderiv I 𝓘(ℝ) (Prod.fst ∘ ψ) y (X y)) = (1 : ℝ)
    rw [mfderiv_comp y hfst_diff hψ_diff, ContinuousLinearMap.comp_apply, hX_chart y hy,
      mfderiv_eq_fderiv, hasFDerivAt_fst.fderiv]
    rfl
  obtain ⟨χ_fn, hχ_smooth, hχ_one, _, hχ_supp, _⟩ :=
    hA_cpt.exists_contMDiff_one_nhds_tsupport_subset I hW_A_open hAW_A
  let χ : C^∞⟮I, M; ℝ⟯ := ⟨χ_fn, hχ_smooth⟩
  let one_sub_χ : C^∞⟮I, M; ℝ⟯ := ⟨fun x ↦ 1 - χ_fn x, contMDiff_const.sub hχ_smooth⟩
  let S : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ := χ • X + one_sub_χ • S₀
  have hSf : ∀ x ∈ O, mvfderiv I f x (S x) = 1 := by
    intro x hxO
    rw [ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.smul_apply,
      ContMDiffSection.smul_apply]
    change mvfderiv I f x (χ_fn x • X x + (1 - χ_fn x) • S₀ x) = 1
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hS₀_f x hxO, mul_one]
    by_cases hχ0 : χ_fn x = 0
    · rw [hχ0, zero_mul, sub_zero, zero_add]
    · have hxW_A : x ∈ W_A := hχ_supp (subset_tsupport χ_fn hχ0)
      have hev : (f : M → ℝ) =ᶠ[𝓝 x] fun z ↦ (ψ z).1 :=
        eventuallyEq_of_mem (hU_fA_open.mem_nhds hxW_A.2) hf_eq_on
      have hXf : mvfderiv I f x (X x) = 1 := by
        rw [hev.mvfderiv_eq]
        exact hX_t x hxW_A.1.1
      rw [hXf, mul_one, add_sub_cancel]
  obtain ⟨t_ext, W_t, hW_t_open, hAW_t, hW_t_src, ht_ext_eq⟩ :=
    Manifold.exists_smooth_chart_fst_extension ψ hψ_smooth
      (Manifold.isCompact_equatorSet m R) hA_tgt
  let neg_t : C^∞⟮I, M; ℝ⟯ := ⟨fun x ↦ -(t_ext x), t_ext.contMDiff.neg⟩
  let D_bar : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ := neg_t • X
  let V_ref : Set M := W_A ∩ interior {x | χ_fn x = 1} ∩ W_t
  have hV_ref_open : IsOpen V_ref := (hW_A_open.inter isOpen_interior).inter hW_t_open
  have hAV_ref : A ⊆ V_ref := fun x hxA ↦
    ⟨⟨hAW_A hxA, subset_interior_iff_mem_nhdsSet.2 hχ_one hxA⟩, hAW_t hxA⟩
  have hS_eq_X : EqOn (⇑S) (⇑X) V_ref := by
    intro x ⟨⟨_, hx_int⟩, _⟩
    have hχ1 : χ_fn x = 1 := interior_subset hx_int
    rw [ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.smul_apply,
      ContMDiffSection.smul_apply]
    change χ_fn x • X x + (1 - χ_fn x) • S₀ x = X x
    rw [hχ1, one_smul, sub_self, zero_smul, add_zero]
  have hD_bar_bracket : ∀ x ∈ V_ref, VectorField.mlieBracket I D_bar S x = X x := by
    intro x hxV
    have hS_ev : (⇑S) =ᶠ[𝓝 x] (⇑X) :=
      eventuallyEq_of_mem (hV_ref_open.mem_nhds hxV) hS_eq_X
    rw [EventuallyEq.rfl.mlieBracket_vectorField_eq hS_ev]
    have hneg_t_ev : (fun z ↦ -(t_ext z)) =ᶠ[𝓝 x] fun z ↦ -((ψ z).1) := by
      filter_upwards [hW_t_open.mem_nhds hxV.2] with z hz
      exact congrArg Neg.neg (ht_ext_eq z hz)
    have hneg_t_diff : MDiffAt (fun z ↦ -(t_ext z)) x :=
      (t_ext.contMDiff.neg x).mdifferentiableAt (by simp)
    have hD_coe : (⇑D_bar) = (fun z ↦ -(t_ext z)) • ⇑X := by
      ext z; exact ContMDiffSection.smul_apply neg_t X z
    rw [hD_coe, mlieBracket_smul_left hneg_t_diff X.mdifferentiableAt, mlieBracket_self,
      Pi.zero_apply, smul_zero, add_zero]
    have hd_neg : mvfderiv I (fun z ↦ -(t_ext z)) x (X x) = -1 := by
      have hneg_eq : (fun z ↦ -((ψ z).1)) = -(fun z ↦ (ψ z).1) := rfl
      rw [hneg_t_ev.mvfderiv_eq, hneg_eq, mvfderiv_neg, neg_apply, hX_t x (hW_t_src hxV.2)]
    rw [hd_neg, neg_neg, one_smul]
  let br_sec : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ :=
    ⟨fun x ↦ VectorField.mlieBracket I D_bar S x,
      VectorField.contMDiff_mlieBracket D_bar.contMDiff S.contMDiff⟩
  let E_vf : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯ := X - br_sec
  have hAf : ∀ x ∈ A, f x = 0 := by
    rintro x hxA
    obtain ⟨p, hpA, rfl⟩ := hxA
    rw [hf_eq_on (ψ.symm p) (hAU_fA ⟨p, hpA, rfl⟩), ψ.right_inv (hA_tgt hpA)]
    exact ((Manifold.mem_equatorSet_iff m R p).1 hpA).1
  have hE₀ : ∀ᶠ x in 𝓝ˢ A, E_vf x = 0 := by
    refine eventually_of_mem (hV_ref_open.mem_nhdsSet.2 hAV_ref) fun x hxV ↦ ?_
    rw [ContMDiffSection.coe_sub, Pi.sub_apply]
    exact sub_eq_zero.2 (hD_bar_bracket x hxV).symm
  obtain ⟨C, U_C, V_C, hUC_open, hKUC, hC_br, hVC_open, hAVC, hC_zero⟩ :=
    VectorField.exists_mlieBracket_eq_near_relative hK_cpt hO_open hKO f.contMDiff S hSf E_vf
      hA_cpt hAK hAf hE₀
  refine ⟨S, -(D_bar + C), ?_, ?_⟩
  · refine eventually_of_mem (hUC_open.mem_nhdsSet.2 hKUC) fun x hxU ↦ ?_
    have hZ_coe : (⇑(-(D_bar + C))) = -⇑(D_bar + C) := rfl
    rw [hZ_coe, mlieBracket_neg_right, mlieBracket_swap_apply, neg_neg]
    have hDC_coe : (⇑(D_bar + C)) = ⇑D_bar + ⇑C := rfl
    rw [hDC_coe, mlieBracket_add_left D_bar.mdifferentiableAt C.mdifferentiableAt, hC_br x hxU,
      ContMDiffSection.coe_sub, Pi.sub_apply]
    change VectorField.mlieBracket I D_bar S x + (X x - VectorField.mlieBracket I D_bar S x) = X x
    abel
  · let V_A : Set M := V_ref ∩ V_C
    have hVA_open : IsOpen V_A := hV_ref_open.inter hVC_open
    have hAVA : A ⊆ V_A := fun x hxA ↦ ⟨hAV_ref hxA, hAVC hxA⟩
    refine eventually_of_mem (hVA_open.mem_nhdsSet.2 hAVA) fun x ⟨hxV_ref, hxVC⟩ ↦ ?_
    refine ⟨hS_eq_X hxV_ref, ?_⟩
    rw [ContMDiffSection.coe_neg, Pi.neg_apply, ContMDiffSection.coe_add, Pi.add_apply,
      hC_zero x hxVC, add_zero, ContMDiffSection.smul_apply]
    change -((-(t_ext x)) • X x) = (ψ x).1 • X x
    rw [neg_smul, neg_neg, ht_ext_eq x hxV_ref.2]

end ExteriorSolution

end VectorField

end Papers.arxiv_2609_05958
