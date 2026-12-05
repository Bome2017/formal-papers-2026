module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Marvin Marchione, Enzo Orsingher,
   "Dirichlet problems and exit distributions for the telegraph process and its planar
   extensions", arXiv:2605.05430, https://arxiv.org/abs/2605.05430. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_05430.TelegraphProcess

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Planar Finite-Velocity Orthogonal Random Motion and Strip Exit Foundations

Canonical construction, abstract characterization, horizontal-strip first exit times, uniform
geometric tail bounds, and exit-time integrability for the planar random motion with four orthogonal
directions in Section 4 of `arXiv:2605.05430`.

## Main declarations

* `planarOrthoDir`, `planarOrthoDir_eq_cos_sin`, `planarOrthoDir_periodicity`.
* `BoolSeqSpace`, `equiprobBoolSeqProb`, `PlanarWalkSpace`, `planarWalkProb`,
  `planarWalkShift`, `measurePreserving_planarWalkShift`, `planarWalkSplit`,
  `map_planarWalkSplit`, `planarDirSeq`, `planarInterarrivals`, `planarPosOfSeq`,
  `planarOrthoPos`, `planarOrthoX`, `planarOrthoY`, `canonicalPlanarCount`,
  `canonicalPlanarDir`, `IsPlanarOrthogonalProcess`, `isPlanarOrthogonalProcess_canonical`,
  `IsPlanarOrthogonalProcess.hasLaw_count_poissonMeasure`,
  `IsPlanarOrthogonalProcess.exists_canonical_coupling`,
  `IsPlanarOrthogonalProcess.map_exitTime_eq_canonical`.
* `horizontalStrip`, `canonicalPlanarStripExitTime`,
  `canonicalPlanarStripExitTime_independent_x`,
  `exists_uniform_geometric_tail_canonicalPlanarStripExitTime`,
  `ae_canonicalPlanarStripExitTime_lt_top`,
  `integrable_canonicalPlanarStripExitTime_and_uniform_bound`,
  `integrable_canonicalPlanarStripExitTime`.
* `planarStripExitPos`, `planarStripLowerProb`, `planarStripLowerProbUncond`,
  `planarStripMeanExitTime`, `planarStripMeanExitTimeUncond`.

## Source correspondence

Formalizes Section 4 (`L436–466`, `L608–610`, `L627–634`, `L662–668`) of `arXiv:2605.05430`:
* Orthogonal directions `d_j = (cos(π j / 2), sin(π j / 2))`: `planarOrthoDir_eq_cos_sin`,
  `planarOrthoDir_periodicity`.
* `\label{bsg}`, `\label{stripdefinition}`: `horizontalStrip`, `canonicalPlanarStripExitTime`.
* `\label{nikol}`, `\label{academi}`: `planarStripLowerProb`, `planarStripLowerProbUncond`,
  `planarStripLowerProb_independent_x`.
* `\label{bbhb}`, `\label{unchg}`: `planarStripMeanExitTime`, `planarStripMeanExitTimeUncond`,
  `planarStripMeanExitTime_independent_x`.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_05430

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Orthogonal Directions and Deterministic Planar Piecewise-Linear Path -/

section OrthogonalDirections

/-- The four orthogonal unit directions `d_0 = (1, 0)`, `d_1 = (0, 1)`, `d_2 = (-1, 0)`,
`d_3 = (0, -1)` in `ℝ × ℝ`. -/
def planarOrthoDir (j : Fin 4) : ℝ × ℝ :=
  match j with
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 0)
  | 3 => (0, -1)

@[simp, grind =] theorem planarOrthoDir_zero : planarOrthoDir 0 = (1, 0) := rfl
@[simp, grind =] theorem planarOrthoDir_one : planarOrthoDir 1 = (0, 1) := rfl
@[simp, grind =] theorem planarOrthoDir_two : planarOrthoDir 2 = (-1, 0) := rfl
@[simp, grind =] theorem planarOrthoDir_three : planarOrthoDir 3 = (0, -1) := rfl

/-- Trigonometric characterization `d_j = (cos(π j / 2), sin(π j / 2))` for `j : Fin 4`. -/
theorem planarOrthoDir_eq_cos_sin (j : Fin 4) :
    planarOrthoDir j = (Real.cos (Real.pi * (j : ℕ) / 2), Real.sin (Real.pi * (j : ℕ) / 2)) := by
  fin_cases j
  · simp
  · simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  · simp [Real.cos_pi, Real.sin_pi]
  · have h3 : Real.pi * ((⟨3, by decide⟩ : Fin 4) : ℕ) / 2 = Real.pi + Real.pi / 2 := by
      change Real.pi * (3 : ℝ) / 2 = _; ring
    rw [h3, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.sin_pi, Real.cos_pi]; simp

/-- Periodicity `d_{j + 4n} = d_j` for all integers `n : ℤ`. -/
theorem planarOrthoDir_periodicity (j : Fin 4) (n : ℤ) :
    (Real.cos (Real.pi * ((j : ℤ) + 4 * n) / 2), Real.sin (Real.pi * ((j : ℤ) + 4 * n) / 2)) =
      planarOrthoDir j := by
  have harg : Real.pi * ((j : ℤ) + 4 * n) / 2 = Real.pi * (j : ℕ) / 2 + n * (2 * Real.pi) := by
    push_cast; ring
  rw [harg, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, ← planarOrthoDir_eq_cos_sin]

/-- Direction sequence `planarDirSeq j₀ b n` turning counterclockwise (`+1` mod `4`) when `b n` is
`true` and clockwise (`-1 = +3` mod `4`) when `b n` is `false`. -/
def planarDirSeq (j₀ : Fin 4) (b : ℕ → Bool) : ℕ → Fin 4
  | 0 => j₀
  | n + 1 => planarDirSeq j₀ b n + if b n then 1 else 3

@[simp, grind =]
theorem planarDirSeq_zero (j₀ : Fin 4) (b : ℕ → Bool) : planarDirSeq j₀ b 0 = j₀ := rfl

@[simp, grind =]
theorem planarDirSeq_succ (j₀ : Fin 4) (b : ℕ → Bool) (n : ℕ) :
    planarDirSeq j₀ b (n + 1) = planarDirSeq j₀ b n + if b n then 1 else 3 := rfl

theorem planarDirSeq_shift (j₀ : Fin 4) (b : ℕ → Bool) (n : ℕ) :
    planarDirSeq j₀ b (n + 1) = planarDirSeq (j₀ + if b 0 then 1 else 3) (seqShift b) n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [planarDirSeq_succ, ih, planarDirSeq_succ, seqShift_apply]

theorem abs_planarOrthoDir_snd_vertical_pair (j₀ : Fin 4) (b : ℕ → Bool) (m : ℕ) :
    let idx := if (planarDirSeq j₀ b (2 * m)).val % 2 = 1 then 2 * m else 2 * m + 1
    |(planarOrthoDir (planarDirSeq j₀ b idx)).2| = 1 := by
  dsimp only
  split_ifs with h
  · generalize planarDirSeq j₀ b (2 * m) = d at h ⊢; fin_cases d <;> simp at h ⊢
  · rw [planarDirSeq_succ]
    generalize planarDirSeq j₀ b (2 * m) = d at h ⊢; cases b (2 * m) <;> fin_cases d <;> simp at h ⊢

/-- One-dimensional piecewise-linear trajectory with initial position `x₀`, step velocities `v`,
and jump interarrivals `T`. -/
noncomputable def piecewiseLinearOfSeq (x₀ : ℝ) (v : ℕ → ℝ) (T : ℕ → ℝ≥0) (t : ℝ≥0) : ℝ :=
  let k := telegraphCountOfSeq T t
  x₀ + (∑ i ∈ Finset.range k, v i * (T i : ℝ)) +
    v k * ((t : ℝ) - (∑ i ∈ Finset.range k, T i : ℝ≥0))

private lemma arrival_eq_sum_range (T : ℕ → ℝ≥0) (n : ℕ) :
    TauCeti.Probability.arrival (fun i (_ : Unit) ↦ T i) n () = ∑ i ∈ Finset.range n, T i := by
  rw [TauCeti.Probability.arrival_def]

private lemma tendsto_arrival_iff_sum (T : ℕ → ℝ≥0) :
    Tendsto (fun n ↦ TauCeti.Probability.arrival (fun i (_ : Unit) ↦ T i) n ()) atTop atTop ↔
      Tendsto (fun n ↦ ∑ i ∈ Finset.range n, T i) atTop atTop := by
  simp_rw [arrival_eq_sum_range]

private lemma sum_range_seqShift (T : ℕ → ℝ≥0) (n : ℕ) :
    T 0 + ∑ i ∈ Finset.range n, seqShift T i = ∑ i ∈ Finset.range (n + 1), T i := by
  rw [Finset.sum_range_succ']; simp only [seqShift_apply, add_comm]

private lemma tendsto_sum_range_seqShift {T : ℕ → ℝ≥0}
    (hT : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, T i) atTop atTop) :
    Tendsto (fun n ↦ ∑ i ∈ Finset.range n, seqShift T i) atTop atTop := by
  refine tendsto_atTop.mpr fun b ↦ ?_
  filter_upwards [(tendsto_atTop.1 (hT.comp (tendsto_add_atTop_nat 1))) (T 0 + b)] with n hn
  dsimp only [Function.comp_apply] at hn; rw [← sum_range_seqShift T n] at hn
  exact le_of_add_le_add_left hn

private lemma piecewiseLinearOfSeq_eq_sum_min {x₀ : ℝ} {v : ℕ → ℝ} {T : ℕ → ℝ≥0}
    (hT : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, T i) atTop atTop)
    {t : ℝ≥0} {M : ℕ} (htM : t < ∑ i ∈ Finset.range M, T i) :
    piecewiseLinearOfSeq x₀ v T t =
      x₀ + ∑ i ∈ Finset.range M,
        v i * ((min t (∑ r ∈ Finset.range (i + 1), T r) -
          ∑ r ∈ Finset.range i, T r : ℝ≥0) : ℝ) := by
  let S : ℕ → ℝ≥0 := fun n ↦ ∑ r ∈ Finset.range n, T r
  let f : ℕ → ℝ := fun i ↦ v i * ((min t (S (i + 1)) - S i : ℝ≥0) : ℝ)
  set k := telegraphCountOfSeq T t
  have hk_eq : k = TauCeti.Probability.renewalCountNat (fun i (_ : Unit) ↦ T i) t () := rfl
  have hk_bounds : S k ≤ t ∧ t < S (k + 1) := by
    simpa only [arrival_eq_sum_range] using
      (TauCeti.Probability.renewalCountNat_eq_iff (T := fun i (_ : Unit) ↦ T i)
        ((tendsto_arrival_iff_sum T).mpr hT)).1 hk_eq.symm
  have hkM : k < M := by
    by_contra! hMk
    exact (htM.trans_le ((Finset.sum_le_sum_of_subset
      (Finset.range_mono hMk)).trans hk_bounds.1)).false
  have hleft : ∑ i ∈ Finset.range k, f i = ∑ i ∈ Finset.range k, v i * (T i : ℝ) :=
    Finset.sum_congr rfl fun i hi ↦ by
      have hi_le : S (i + 1) ≤ t := (Finset.sum_le_sum_of_subset
        (Finset.range_mono (Finset.mem_range.mp hi))).trans hk_bounds.1
      dsimp only [f]
      rw [min_eq_right hi_le, show S (i + 1) = S i + T i from Finset.sum_range_succ _ i,
        add_tsub_cancel_left]
  have hmid : f k = v k * ((t : ℝ) - (S k : ℝ)) := by
    simp only [f, min_eq_left hk_bounds.2.le, NNReal.coe_sub hk_bounds.1]
  have hright : ∑ i ∈ Finset.Ico (k + 1) M, f i = 0 := Finset.sum_eq_zero fun i hi ↦ by
    have hti : t ≤ S i := hk_bounds.2.le.trans
      (Finset.sum_le_sum_of_subset (Finset.range_mono (Finset.mem_Ico.mp hi).1))
    simp only [f, tsub_eq_zero_of_le ((min_le_left t _).trans hti), NNReal.coe_zero, mul_zero]
  change x₀ + (∑ i ∈ Finset.range k, v i * (T i : ℝ)) + v k * ((t : ℝ) - (S k : ℝ)) =
    x₀ + ∑ i ∈ Finset.range M, f i
  rw [← Finset.sum_range_add_sum_Ico f hkM, Finset.sum_range_succ, hleft, hmid, hright,
    add_zero, add_assoc]

private lemma piecewiseLinearOfSeq_of_le_head {x₀ : ℝ} {v : ℕ → ℝ} {T : ℕ → ℝ≥0} {t : ℝ≥0}
    (ht : t ≤ T 0) :
    piecewiseLinearOfSeq x₀ v T t = x₀ + v 0 * (t : ℝ) := by
  by_cases hT : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, T i) atTop atTop
  · obtain ⟨M, hM⟩ := (tendsto_atTop.1 hT (t + 1)).exists
    have htM : t < ∑ i ∈ Finset.range M, T i := lt_of_lt_of_le (lt_add_one t) hM
    have hMpos : 0 < M := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at htM
    rw [piecewiseLinearOfSeq_eq_sum_min hT htM, ← Nat.sub_add_cancel hMpos, Finset.sum_range_succ']
    have htail : ∑ i ∈ Finset.range (M - 1), v (i + 1) *
        ((min t (∑ r ∈ Finset.range (i + 2), T r) - ∑ r ∈ Finset.range (i + 1), T r : ℝ≥0) : ℝ) =
        0 := Finset.sum_eq_zero fun i _ ↦ by
      have hti := ht.trans (Finset.single_le_sum (fun _ _ ↦ bot_le)
        (Finset.mem_range.mpr (Nat.succ_pos i)))
      simp [tsub_eq_zero_of_le ((min_le_left t _).trans hti)]
    rw [htail, zero_add]; simp [min_eq_left ht]
  · have hk : telegraphCountOfSeq T t = 0 :=
      TauCeti.Probability.renewalCountNat_eq_zero_of_not_tendsto _
        ((tendsto_arrival_iff_sum T).not.mpr hT) t
    simp [piecewiseLinearOfSeq, hk]

private lemma piecewiseLinearOfSeq_arrival {x₀ : ℝ} {v : ℕ → ℝ} {T : ℕ → ℝ≥0}
    (hT : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, T i) atTop atTop) (m : ℕ) :
    piecewiseLinearOfSeq x₀ v T (∑ i ∈ Finset.range m, T i) =
      x₀ + ∑ i ∈ Finset.range m, v i * (T i : ℝ) := by
  let S : ℕ → ℝ≥0 := fun n ↦ ∑ i ∈ Finset.range n, T i
  obtain ⟨M, hM⟩ := (tendsto_atTop.1 hT (S m + 1)).exists
  have hlt : S m < S M := lt_of_lt_of_le (lt_add_one (S m)) hM
  have hmM : m < M := by
    by_contra! hMm; exact hlt.not_ge (Finset.sum_le_sum_of_subset (Finset.range_mono hMm))
  rw [piecewiseLinearOfSeq_eq_sum_min hT hlt, ← Finset.sum_range_add_sum_Ico _ hmM.le]
  have h1 : ∑ i ∈ Finset.range m, v i *
      ((min (S m) (∑ r ∈ Finset.range (i + 1), T r) - ∑ r ∈ Finset.range i, T r : ℝ≥0) : ℝ) =
      ∑ i ∈ Finset.range m, v i * (T i : ℝ) := Finset.sum_congr rfl fun i hi ↦ by
    rw [min_eq_right (Finset.sum_le_sum_of_subset (Finset.range_mono (Finset.mem_range.mp hi))),
      Finset.sum_range_succ, add_tsub_cancel_left]
  have h2 : ∑ i ∈ Finset.Ico m M, v i *
      ((min (S m) (∑ r ∈ Finset.range (i + 1), T r) - ∑ r ∈ Finset.range i, T r : ℝ≥0) : ℝ) =
      0 := Finset.sum_eq_zero fun i hi ↦ by
    rw [tsub_eq_zero_of_le ((min_le_left _ _).trans
      (Finset.sum_le_sum_of_subset (Finset.range_mono (Finset.mem_Ico.mp hi).1))),
      NNReal.coe_zero, mul_zero]
  rw [h1, h2, add_zero]

private lemma piecewiseLinearOfSeq_shift {x₀ : ℝ} {v : ℕ → ℝ} {T : ℕ → ℝ≥0} {t : ℝ≥0}
    (hT : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, T i) atTop atTop) (ht : T 0 ≤ t) :
    piecewiseLinearOfSeq x₀ v T t =
      piecewiseLinearOfSeq (x₀ + v 0 * (T 0 : ℝ)) (fun n ↦ v (n + 1)) (seqShift T) (t - T 0) := by
  obtain ⟨M, hM⟩ := (tendsto_atTop.1 (hT.comp (tendsto_add_atTop_nat 1)) (t + 1)).exists
  have htM : t < ∑ i ∈ Finset.range (M + 1), T i := lt_of_lt_of_le (lt_add_one t) hM
  have htMs : t - T 0 < ∑ i ∈ Finset.range M, seqShift T i :=
    (tsub_lt_iff_left ht).mpr (sum_range_seqShift T M ▸ htM)
  rw [piecewiseLinearOfSeq_eq_sum_min hT htM,
    piecewiseLinearOfSeq_eq_sum_min (tendsto_sum_range_seqShift hT) htMs, Finset.sum_range_succ']
  have hhead : v 0 * ((min t (∑ r ∈ Finset.range 1, T r) - ∑ r ∈ Finset.range 0, T r : ℝ≥0) : ℝ) =
      v 0 * (T 0 : ℝ) := by simp [min_eq_right ht]
  have htail : ∑ i ∈ Finset.range M, v (i + 1) *
      ((min t (∑ r ∈ Finset.range (i + 2), T r) - ∑ r ∈ Finset.range (i + 1), T r : ℝ≥0) : ℝ) =
      ∑ i ∈ Finset.range M, v (i + 1) *
        ((min (t - T 0) (∑ r ∈ Finset.range (i + 1), seqShift T r) -
          ∑ r ∈ Finset.range i, seqShift T r : ℝ≥0) : ℝ) := Finset.sum_congr rfl fun i _ ↦ by
    rw [show min t (∑ r ∈ Finset.range (i + 2), T r) - ∑ r ∈ Finset.range (i + 1), T r =
        min (t - T 0) (∑ r ∈ Finset.range (i + 1), seqShift T r) -
          ∑ r ∈ Finset.range i, seqShift T r from by
      rw [← sum_range_seqShift T (i + 1), ← sum_range_seqShift T i]
      conv_lhs => rw [show t = T 0 + (t - T 0) from (add_tsub_cancel_of_le ht).symm]
      rw [min_add_add_left, add_tsub_add_eq_tsub_left]]
  rw [htail, add_comm (∑ i ∈ Finset.range M, _), hhead, add_assoc]

private lemma continuous_piecewiseLinearOfSeq (x₀ : ℝ) (v : ℕ → ℝ) (T : ℕ → ℝ≥0) :
    Continuous (piecewiseLinearOfSeq x₀ v T) := by
  by_cases hT : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, T i) atTop atTop
  · refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
    obtain ⟨M, hM⟩ := (tendsto_atTop.1 hT (t₀ + 1)).exists
    have htM : t₀ < ∑ i ∈ Finset.range M, T i := lt_of_lt_of_le (lt_add_one t₀) hM
    let g : ℝ≥0 → ℝ := fun t ↦ x₀ + ∑ i ∈ Finset.range M,
      v i * ((min t (∑ r ∈ Finset.range (i + 1), T r) - ∑ r ∈ Finset.range i, T r : ℝ≥0) : ℝ)
    refine (by dsimp only [g]; fun_prop : Continuous g).continuousAt.congr ?_
    filter_upwards [Iio_mem_nhds htM] with t ht
    exact (piecewiseLinearOfSeq_eq_sum_min hT ht).symm
  · have hlin : piecewiseLinearOfSeq x₀ v T = fun t : ℝ≥0 ↦ x₀ + v 0 * (t : ℝ) := by
      ext t
      have hk : telegraphCountOfSeq T t = 0 :=
        TauCeti.Probability.renewalCountNat_eq_zero_of_not_tendsto _
          ((tendsto_arrival_iff_sum T).not.mpr hT) t
      simp [piecewiseLinearOfSeq, hk]
    rw [hlin]; fun_prop

private lemma measurable_piecewiseLinearOfSeq (v : (ℕ → Bool) → ℕ → ℝ)
    (hv : ∀ n, Measurable (fun b ↦ v b n)) (t : ℝ≥0) :
    Measurable
      (fun q : ℝ × (ℕ → ℝ≥0) × (ℕ → Bool) ↦ piecewiseLinearOfSeq q.1 (v q.2.2) q.2.1 t) := by
  let F : ((ℕ → ℝ≥0) × (ℕ → Bool)) → ℕ → ℝ := fun p k ↦
    (∑ i ∈ Finset.range k, v p.2 i * (p.1 i : ℝ)) +
      v p.2 k * ((t : ℝ) - (∑ i ∈ Finset.range k, p.1 i : ℝ≥0))
  have hF (k : ℕ) : Measurable (fun p ↦ F p k) := by
    dsimp only [F]
    exact (Finset.measurable_sum _ fun i _ ↦ ((hv i).comp measurable_snd).mul
        ((measurable_pi_apply i).comp measurable_fst).coe_nnreal_real).add
      (((hv k).comp measurable_snd).mul (measurable_const.sub (Finset.measurable_sum _ fun i _ ↦
        (measurable_pi_apply i).comp measurable_fst).coe_nnreal_real))
  have hidx : Measurable (fun p : (ℕ → ℝ≥0) × (ℕ → Bool) ↦
      F p (telegraphCountOfSeq p.1 t)) := by
    intro (s' : Set ℝ) hs'
    have hpre : (fun p : (ℕ → ℝ≥0) × (ℕ → Bool) ↦ F p (telegraphCountOfSeq p.1 t)) ⁻¹' s' =
        ⋃ k : ℕ, {p | telegraphCountOfSeq p.1 t = k} ∩ (fun p ↦ F p k) ⁻¹' s' := by ext p; simp
    rw [hpre]
    exact MeasurableSet.iUnion fun k ↦
      (((measurable_telegraphCountOfSeq t).comp measurable_fst) (measurableSet_singleton k)).inter
        (hF k hs')
  rw [show (fun q : ℝ × (ℕ → ℝ≥0) × (ℕ → Bool) ↦ piecewiseLinearOfSeq q.1 (v q.2.2) q.2.1 t) =
      fun q ↦ q.1 + F q.2 (telegraphCountOfSeq q.2.1 t) by
        ext q; simp [piecewiseLinearOfSeq, F, add_assoc]]
  exact measurable_fst.add (hidx.comp measurable_snd)

/-- Piecewise-linear planar trajectory starting at `(x, y)` with constant speed `c`, initial
direction `j₀ : Fin 4`, interarrival sequence `T : ℕ → ℝ≥0`, and turn sequence `b : ℕ → Bool`. -/
noncomputable def planarPosOfSeq (x y c : ℝ) (j₀ : Fin 4) (T : ℕ → ℝ≥0)
    (b : ℕ → Bool) (t : ℝ≥0) : ℝ × ℝ :=
  (piecewiseLinearOfSeq x (fun i ↦ c * (planarOrthoDir (planarDirSeq j₀ b i)).1) T t,
   piecewiseLinearOfSeq y (fun i ↦ c * (planarOrthoDir (planarDirSeq j₀ b i)).2) T t)

@[simp, grind =]
theorem planarPosOfSeq_zero (x y c : ℝ) (j₀ : Fin 4) (T : ℕ → ℝ≥0) (b : ℕ → Bool) :
    planarPosOfSeq x y c j₀ T b 0 = (x, y) := by
  simp [planarPosOfSeq, piecewiseLinearOfSeq_of_le_head zero_le]

theorem planarPosOfSeq_of_le_head {x y c : ℝ} {j₀ : Fin 4} {T : ℕ → ℝ≥0} {b : ℕ → Bool}
    {t : ℝ≥0} (ht : t ≤ T 0) :
    planarPosOfSeq x y c j₀ T b t =
      (x + c * (planarOrthoDir j₀).1 * (t : ℝ), y + c * (planarOrthoDir j₀).2 * (t : ℝ)) := by
  simp [planarPosOfSeq, piecewiseLinearOfSeq_of_le_head ht]

theorem planarPosOfSeq_add_x (x y Δx c : ℝ) (j₀ : Fin 4) (T : ℕ → ℝ≥0) (b : ℕ → Bool)
    (t : ℝ≥0) :
    planarPosOfSeq (x + Δx) y c j₀ T b t =
      (Δx + (planarPosOfSeq x y c j₀ T b t).1, (planarPosOfSeq x y c j₀ T b t).2) := by
  simp only [planarPosOfSeq, piecewiseLinearOfSeq]
  ext
  · dsimp only; ring
  · rfl

theorem planarPosOfSeq_arrival {x y c : ℝ} {j₀ : Fin 4} {T : ℕ → ℝ≥0} {b : ℕ → Bool}
    (hT : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, T i) atTop atTop) (m : ℕ) :
    planarPosOfSeq x y c j₀ T b (∑ i ∈ Finset.range m, T i) =
      (x + ∑ i ∈ Finset.range m, c * (planarOrthoDir (planarDirSeq j₀ b i)).1 * (T i : ℝ),
       y + ∑ i ∈ Finset.range m, c * (planarOrthoDir (planarDirSeq j₀ b i)).2 * (T i : ℝ)) := by
  simp [planarPosOfSeq, piecewiseLinearOfSeq_arrival hT m]

theorem planarPosOfSeq_shift {x y c : ℝ} {j₀ : Fin 4} {T : ℕ → ℝ≥0} {b : ℕ → Bool} {t : ℝ≥0}
    (hT : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, T i) atTop atTop) (ht : T 0 ≤ t) :
    planarPosOfSeq x y c j₀ T b t =
      planarPosOfSeq (x + c * (planarOrthoDir j₀).1 * (T 0 : ℝ))
        (y + c * (planarOrthoDir j₀).2 * (T 0 : ℝ)) c
        (j₀ + if b 0 then 1 else 3) (seqShift T) (seqShift b) (t - T 0) := by
  simp only [planarPosOfSeq]
  ext
  · rw [piecewiseLinearOfSeq_shift
      (v := fun i ↦ c * (planarOrthoDir (planarDirSeq j₀ b i)).1) hT ht]
    simp only [planarDirSeq_zero, planarDirSeq_shift]
  · rw [piecewiseLinearOfSeq_shift
      (v := fun i ↦ c * (planarOrthoDir (planarDirSeq j₀ b i)).2) hT ht]
    simp only [planarDirSeq_zero, planarDirSeq_shift]

theorem continuous_planarPosOfSeq (x y c : ℝ) (j₀ : Fin 4) (T : ℕ → ℝ≥0) (b : ℕ → Bool) :
    Continuous (planarPosOfSeq x y c j₀ T b) :=
  (continuous_piecewiseLinearOfSeq _ _ _).prodMk (continuous_piecewiseLinearOfSeq _ _ _)

theorem measurable_planarPosOfSeq (c : ℝ) (j₀ : Fin 4) (t : ℝ≥0) :
    Measurable (fun q : (ℝ × ℝ) × (ℕ → ℝ≥0) × (ℕ → Bool) ↦
      planarPosOfSeq q.1.1 q.1.2 c j₀ q.2.1 q.2.2 t) := by
  have hdir (i : ℕ) : Measurable (fun b : ℕ → Bool ↦ planarDirSeq j₀ b i) := by
    induction i with
    | zero => exact measurable_const
    | succ k ih =>
      simp only [planarDirSeq_succ]
      exact ih.add (Measurable.ite (measurableSet_eq_fun (measurable_pi_apply k) measurable_const)
        measurable_const measurable_const)
  have hm1 := measurable_piecewiseLinearOfSeq
    (fun b i ↦ c * (planarOrthoDir (planarDirSeq j₀ b i)).1) (fun i ↦ measurable_const.mul
      ((measurable_fst.comp (Measurable.of_discrete : Measurable planarOrthoDir)).comp (hdir i))) t
  have hm2 := measurable_piecewiseLinearOfSeq
    (fun b i ↦ c * (planarOrthoDir (planarDirSeq j₀ b i)).2) (fun i ↦ measurable_const.mul
      ((measurable_snd.comp (Measurable.of_discrete : Measurable planarOrthoDir)).comp (hdir i))) t
  exact (hm1.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
    (hm2.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

end OrthogonalDirections

/-! ### 2. Canonical Planar Orthogonal Process and Abstract Characterization -/

section CanonicalPlanarProcess

/-- Sample space of i.i.d. Bernoulli(1/2) turn sequences `ℕ → Bool`. -/
abbrev BoolSeqSpace : Type := ℕ → Bool

/-- Canonical product probability measure on `BoolSeqSpace` with i.i.d. `equiprobBoolProb`
coordinates. -/
noncomputable def equiprobBoolSeqProb : Measure BoolSeqSpace :=
  Measure.infinitePi (fun _ : ℕ ↦ equiprobBoolProb)

theorem equiprobBoolSeqProb_def :
    equiprobBoolSeqProb = Measure.infinitePi (fun _ : ℕ ↦ equiprobBoolProb) := rfl

instance instIsProbabilityMeasureEquiprobBoolSeqProb :
    IsProbabilityMeasure equiprobBoolSeqProb := by
  rw [equiprobBoolSeqProb_def]; infer_instance

/-- Canonical product sample space `UnitExpSpace × BoolSeqSpace` for the planar orthogonal
random motion. -/
abbrev PlanarWalkSpace : Type := UnitExpSpace × BoolSeqSpace

/-- Product probability measure `unitExpProb.prod equiprobBoolSeqProb` on `PlanarWalkSpace`. -/
noncomputable def planarWalkProb : Measure PlanarWalkSpace :=
  unitExpProb.prod equiprobBoolSeqProb

theorem planarWalkProb_def : planarWalkProb = unitExpProb.prod equiprobBoolSeqProb := rfl

instance instIsProbabilityMeasurePlanarWalkProb : IsProbabilityMeasure planarWalkProb := by
  rw [planarWalkProb_def]; infer_instance

private lemma unitExpProb_coord_hasLaw (i : ℕ) :
    HasLaw (fun ω : UnitExpSpace ↦ ω i) (TauCeti.Probability.nnrealExpMeasure 1) unitExpProb := by
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
  rw [unitExpProb_def]
  exact (measurePreserving_eval_infinitePi
    (fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure 1) i).hasLaw

private lemma unitExpProb_iIndepFun :
    iIndepFun (fun (i : ℕ) (ω : UnitExpSpace) ↦ ω i) unitExpProb := by
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
  rw [unitExpProb_def]
  exact iIndepFun_infinitePi (X := fun _ (u : ℝ≥0) ↦ u) fun _ ↦ measurable_id

/-- Left shift on `PlanarWalkSpace`, advancing both waiting times and turn choices by one step. -/
def planarWalkShift (z : PlanarWalkSpace) : PlanarWalkSpace :=
  (seqShift z.1, seqShift z.2)

@[simp, grind =]
theorem planarWalkShift_apply (z : PlanarWalkSpace) :
    planarWalkShift z = (seqShift z.1, seqShift z.2) := rfl

@[fun_prop]
theorem measurable_planarWalkShift : Measurable planarWalkShift :=
  (measurable_seqShift.comp measurable_fst).prodMk (measurable_seqShift.comp measurable_snd)

theorem measurePreserving_planarWalkShift :
    MeasurePreserving planarWalkShift planarWalkProb planarWalkProb :=
  measurePreserving_seqShift_unitExpProb.prod
    (measurePreserving_seqShift_infinitePi equiprobBoolProb)

/-- Splits `z : PlanarWalkSpace` into its first waiting-time/turn pair `(z.1 0, z.2 0)` and
shifted tail `planarWalkShift z`. -/
def planarWalkSplit (z : PlanarWalkSpace) : (ℝ≥0 × Bool) × PlanarWalkSpace :=
  ((z.1 0, z.2 0), planarWalkShift z)

@[simp, grind =]
theorem planarWalkSplit_apply (z : PlanarWalkSpace) :
    planarWalkSplit z = ((z.1 0, z.2 0), planarWalkShift z) := rfl

@[fun_prop]
theorem measurable_planarWalkSplit : Measurable planarWalkSplit :=
  (((measurable_pi_apply 0).comp measurable_fst).prodMk
    ((measurable_pi_apply 0).comp measurable_snd)).prodMk measurable_planarWalkShift

theorem map_planarWalkSplit :
    planarWalkProb.map planarWalkSplit =
      ((TauCeti.Probability.nnrealExpMeasure 1).prod equiprobBoolProb).prod planarWalkProb := by
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
  symm; refine Measure.prod_eq fun A B hA hB ↦ ?_
  rw [Measure.map_apply measurable_planarWalkSplit (hA.prod hB), planarWalkProb_def,
    Measure.prod_apply_symm (measurable_planarWalkSplit (hA.prod hB)), Measure.prod_apply hA]
  have hinner (b : BoolSeqSpace) :
      unitExpProb ((fun ω : UnitExpSpace ↦ (ω, b)) ⁻¹' (planarWalkSplit ⁻¹' (A ×ˢ B))) =
        ∫⁻ u, A.indicator (fun _ ↦ unitExpProb ((fun ω ↦ (ω, seqShift b)) ⁻¹' B)) (u, b 0)
          ∂TauCeti.Probability.nnrealExpMeasure 1 := by
    let S : Set (ℝ≥0 × UnitExpSpace) :=
      {p | (p.1, b 0) ∈ A ∧ p.2 ∈ (fun ω : UnitExpSpace ↦ (ω, seqShift b)) ⁻¹' B}
    have hS : MeasurableSet S :=
      ((measurable_fst.prodMk measurable_const) hA).inter
        (measurable_snd (measurable_prodMk_right hB))
    have hpre : (fun ω : UnitExpSpace ↦ (ω, b)) ⁻¹' (planarWalkSplit ⁻¹' (A ×ˢ B)) =
        seqSplit ⁻¹' S := by
      ext ω; simp [S, planarWalkSplit_apply, planarWalkShift_apply, seqSplit_apply]
    rw [hpre, ← Measure.map_apply measurable_seqSplit hS, map_seqSplit_unitExpProb,
      Measure.prod_apply hS]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : (u, b 0) ∈ A
    · have heq : Prod.mk u ⁻¹' S = (fun ω : UnitExpSpace ↦ (ω, seqShift b)) ⁻¹' B := by
        ext ω; simp [S, hu]
      simp [hu, heq]
    · have heq : Prod.mk u ⁻¹' S = ∅ := by
        ext ω; simp only [mem_preimage, mem_empty_iff_false, iff_false, S]
        exact fun h ↦ hu h.1
      simp [hu, heq]
  simp_rw [hinner]
  have hmeas_g (u : ℝ≥0) : Measurable (fun q : Bool × BoolSeqSpace ↦
      A.indicator (fun _ ↦ unitExpProb ((fun ω ↦ (ω, q.2)) ⁻¹' B)) (u, q.1)) :=
    ((measurable_measure_prodMk_right hB).comp measurable_snd).indicator
      ((measurable_const.prodMk measurable_fst) hA)
  have hmeas_all : Measurable (fun q : BoolSeqSpace × ℝ≥0 ↦
      A.indicator (fun _ ↦ unitExpProb ((fun ω ↦ (ω, seqShift q.1)) ⁻¹' B)) (q.2, q.1 0)) :=
    ((measurable_measure_prodMk_right hB).comp (measurable_seqShift.comp measurable_fst)).indicator
      ((measurable_snd.prodMk ((measurable_pi_apply 0).comp measurable_fst)) hA)
  rw [lintegral_lintegral_swap hmeas_all.aemeasurable,
    ← lintegral_mul_const' _ _ (measure_ne_top _ B)]
  refine lintegral_congr fun u ↦ ?_
  have hmap_b : ∫⁻ b : BoolSeqSpace,
      A.indicator (fun _ ↦ unitExpProb ((fun ω ↦ (ω, seqShift b)) ⁻¹' B)) (u, b 0)
        ∂equiprobBoolSeqProb =
      ∫⁻ q : Bool × BoolSeqSpace,
        A.indicator (fun _ ↦ unitExpProb ((fun ω ↦ (ω, q.2)) ⁻¹' B)) (u, q.1)
          ∂(equiprobBoolSeqProb.map seqSplit) :=
    (lintegral_map (hmeas_g u) measurable_seqSplit).symm
  rw [hmap_b, equiprobBoolSeqProb_def, map_seqSplit_infinitePi equiprobBoolProb,
    lintegral_prod _ (hmeas_g u).aemeasurable, mul_comm,
    ← lintegral_indicator_const (measurable_prodMk_left hA)]
  refine lintegral_congr fun c ↦ ?_
  by_cases huc : (u, c) ∈ A
  · simp [huc, ← equiprobBoolSeqProb_def, Measure.prod_apply_symm hB]
  · simp [huc]

/-- Homogeneous Poisson interarrival times `(ω n : ℝ≥0) / Real.toNNReal lam` on `UnitExpSpace`. -/
noncomputable def planarInterarrivals (lam : ℝ) (ω : UnitExpSpace) (n : ℕ) : ℝ≥0 :=
  ω n / Real.toNNReal lam

@[simp, grind =]
theorem planarInterarrivals_apply (lam : ℝ) (ω : UnitExpSpace) (n : ℕ) :
    planarInterarrivals lam ω n = ω n / Real.toNNReal lam := rfl

@[fun_prop]
theorem measurable_planarInterarrivals (lam : ℝ) (n : ℕ) :
    Measurable (fun ω : UnitExpSpace ↦ planarInterarrivals lam ω n) :=
  (measurable_pi_apply n).div_const _

theorem ae_planarInterarrivals_pos_and_tendsto {lam : ℝ} (hlam : 0 < lam) :
    ∀ᵐ ω ∂unitExpProb, (∀ n, 0 < ω n) ∧
      (∀ n, 0 < planarInterarrivals lam ω n) ∧
      Tendsto (fun m ↦ ∑ i ∈ Finset.range m, planarInterarrivals lam ω i) atTop atTop := by
  simpa only [telegraphInterarrivals_apply, telegraphRate_eq_self, planarInterarrivals_apply] using
    ae_interarrivals_pos_and_tendsto 0 hlam hlam

/-- Canonical planar orthogonal position process `(X(t), Y(t))` on `PlanarWalkSpace`. -/
noncomputable def planarOrthoPos (x y c lam : ℝ) (j₀ : Fin 4) (t : ℝ≥0)
    (z : PlanarWalkSpace) : ℝ × ℝ :=
  planarPosOfSeq x y c j₀ (planarInterarrivals lam z.1) z.2 t

@[simp, grind =]
theorem planarOrthoPos_apply (x y c lam : ℝ) (j₀ : Fin 4) (t : ℝ≥0) (z : PlanarWalkSpace) :
    planarOrthoPos x y c lam j₀ t z =
      planarPosOfSeq x y c j₀ (planarInterarrivals lam z.1) z.2 t := rfl

/-- First coordinate `X(t)` of the canonical planar orthogonal process. -/
noncomputable def planarOrthoX (x y c lam : ℝ) (j₀ : Fin 4) (t : ℝ≥0)
    (z : PlanarWalkSpace) : ℝ :=
  (planarOrthoPos x y c lam j₀ t z).1

@[simp, grind =]
theorem planarOrthoX_apply (x y c lam : ℝ) (j₀ : Fin 4) (t : ℝ≥0) (z : PlanarWalkSpace) :
    planarOrthoX x y c lam j₀ t z = (planarOrthoPos x y c lam j₀ t z).1 := rfl

/-- Second coordinate `Y(t)` of the canonical planar orthogonal process. -/
noncomputable def planarOrthoY (x y c lam : ℝ) (j₀ : Fin 4) (t : ℝ≥0)
    (z : PlanarWalkSpace) : ℝ :=
  (planarOrthoPos x y c lam j₀ t z).2

@[simp, grind =]
theorem planarOrthoY_apply (x y c lam : ℝ) (j₀ : Fin 4) (t : ℝ≥0) (z : PlanarWalkSpace) :
    planarOrthoY x y c lam j₀ t z = (planarOrthoPos x y c lam j₀ t z).2 := rfl

theorem planarOrthoX_add_x (x y Δx c lam : ℝ) (j₀ : Fin 4) (t : ℝ≥0) (z : PlanarWalkSpace) :
    planarOrthoX (x + Δx) y c lam j₀ t z = Δx + planarOrthoX x y c lam j₀ t z := by
  simp [planarOrthoX_apply, planarOrthoPos_apply, planarPosOfSeq_add_x]

theorem planarOrthoY_independent_x (x₁ x₂ y c lam : ℝ) (j₀ : Fin 4) (t : ℝ≥0)
    (z : PlanarWalkSpace) :
    planarOrthoY x₁ y c lam j₀ t z = planarOrthoY x₂ y c lam j₀ t z := by
  have h1 := planarPosOfSeq_add_x 0 y x₁ c j₀ (planarInterarrivals lam z.1) z.2 t
  have h2 := planarPosOfSeq_add_x 0 y x₂ c j₀ (planarInterarrivals lam z.1) z.2 t
  simp only [zero_add] at h1 h2
  simp [planarOrthoY_apply, planarOrthoPos_apply, h1, h2]

theorem continuous_planarOrthoPos (x y c lam : ℝ) (j₀ : Fin 4) (z : PlanarWalkSpace) :
    Continuous (planarOrthoPos x y c lam j₀ · z) :=
  continuous_planarPosOfSeq x y c j₀ (planarInterarrivals lam z.1) z.2

theorem measurable_planarOrthoPos_uncurry (c lam : ℝ) (j₀ : Fin 4) (t : ℝ≥0) :
    Measurable (fun q : (ℝ × ℝ) × PlanarWalkSpace ↦
      planarOrthoPos q.1.1 q.1.2 c lam j₀ t q.2) :=
  (measurable_planarPosOfSeq c j₀ t).comp
    (measurable_fst.prodMk
      ((measurable_pi_iff.mpr fun n ↦
        (measurable_planarInterarrivals lam n).comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd)))

theorem measurable_planarOrthoPos_prod (c lam : ℝ) (j₀ : Fin 4) :
    Measurable (fun q : ℝ≥0 × (ℝ × ℝ) × PlanarWalkSpace ↦
      planarOrthoPos q.2.1.1 q.2.1.2 c lam j₀ q.1 q.2.2) :=
  measurable_uncurry_of_continuous_of_measurable
    (u := fun t (p : (ℝ × ℝ) × PlanarWalkSpace) ↦ planarOrthoPos p.1.1 p.1.2 c lam j₀ t p.2)
    (fun p ↦ continuous_planarOrthoPos p.1.1 p.1.2 c lam j₀ p.2)
    (fun t ↦ measurable_planarOrthoPos_uncurry c lam j₀ t)

/-- Canonical Poisson direction-change count process `N(t)` on `PlanarWalkSpace`. -/
noncomputable def canonicalPlanarCount (lam : ℝ) (t : ℝ≥0) (z : PlanarWalkSpace) : ℕ :=
  telegraphCountOfSeq (planarInterarrivals lam z.1) t

@[simp, grind =]
theorem canonicalPlanarCount_apply (lam : ℝ) (t : ℝ≥0) (z : PlanarWalkSpace) :
    canonicalPlanarCount lam t z = telegraphCountOfSeq (planarInterarrivals lam z.1) t := rfl

@[fun_prop]
theorem measurable_canonicalPlanarCount (lam : ℝ) (t : ℝ≥0) :
    Measurable (canonicalPlanarCount lam t) :=
  (measurable_telegraphCountOfSeq t).comp
    ((measurable_pi_iff.mpr fun n ↦ measurable_planarInterarrivals lam n).comp measurable_fst)

/-- Canonical direction index process `D(t) ∈ Fin 4` on `PlanarWalkSpace`. -/
noncomputable def canonicalPlanarDir (lam : ℝ) (j₀ : Fin 4) (t : ℝ≥0)
    (z : PlanarWalkSpace) : Fin 4 :=
  planarDirSeq j₀ z.2 (canonicalPlanarCount lam t z)

@[simp, grind =]
theorem canonicalPlanarDir_apply (lam : ℝ) (j₀ : Fin 4) (t : ℝ≥0) (z : PlanarWalkSpace) :
    canonicalPlanarDir lam j₀ t z = planarDirSeq j₀ z.2 (canonicalPlanarCount lam t z) := rfl

/-- Abstract characterization of a planar finite-velocity orthogonal random motion `(X, Y, D, N)`
starting at `(x, y)` with initial direction `j₀ : Fin 4`, speed `c > 0`, and Poisson turn rate
`lam > 0` (`L438–439`). -/
def IsPlanarOrthogonalProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω → ℝ) (D : ℝ≥0 → Ω → Fin 4) (N : ℝ≥0 → Ω → ℕ)
    (x y : ℝ) (j₀ : Fin 4) (c lam : ℝ) : Prop :=
  IsProbabilityMeasure P ∧ 0 < c ∧ 0 < lam ∧
    ∃ (T : ℕ → Ω → ℝ≥0) (B : ℕ → Ω → Bool),
      (∀ n, Measurable (T n)) ∧ (∀ n, Measurable (B n)) ∧
      iIndepFun T P ∧ iIndepFun B P ∧
      IndepFun (fun ω n ↦ T n ω) (fun ω n ↦ B n ω) P ∧
      (∀ n, HasLaw (fun ω ↦ (T n ω : ℝ)) (expMeasure lam) P) ∧
      (∀ n, HasLaw (B n) equiprobBoolProb P) ∧
      (∀ᵐ ω ∂P, ∀ t, (X t ω, Y t ω) = planarPosOfSeq x y c j₀ (fun n ↦ T n ω) (fun n ↦ B n ω) t ∧
        D t ω = planarDirSeq j₀ (fun n ↦ B n ω) (telegraphCountOfSeq (fun n ↦ T n ω) t) ∧
        N t ω = telegraphCountOfSeq (fun n ↦ T n ω) t)

/-- Canonical realization of `IsPlanarOrthogonalProcess` on `PlanarWalkSpace` under
`planarWalkProb`. -/
theorem isPlanarOrthogonalProcess_canonical (x y : ℝ) (j₀ : Fin 4) {c lam : ℝ}
    (hc : 0 < c) (hlam : 0 < lam) :
    IsPlanarOrthogonalProcess planarWalkProb
      (planarOrthoX x y c lam j₀) (planarOrthoY x y c lam j₀)
      (canonicalPlanarDir lam j₀) (canonicalPlanarCount lam) x y j₀ c lam := by
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
  have hmp1 : MeasurePreserving (Prod.fst : PlanarWalkSpace → UnitExpSpace)
      planarWalkProb unitExpProb := MeasureTheory.measurePreserving_fst
  have hmp2 : MeasurePreserving (Prod.snd : PlanarWalkSpace → BoolSeqSpace)
      planarWalkProb equiprobBoolSeqProb := MeasureTheory.measurePreserving_snd
  refine ⟨inferInstance, hc, hlam,
    fun n z ↦ planarInterarrivals lam z.1 n, fun n z ↦ z.2 n,
    fun n ↦ (measurable_planarInterarrivals lam n).comp measurable_fst,
    fun n ↦ (measurable_pi_apply n).comp measurable_snd, ?_, ?_, ?_, fun n ↦ ?_, fun n ↦ ?_,
    Eventually.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩⟩
  · have hfst : Measurable (Prod.fst : PlanarWalkSpace → UnitExpSpace) := measurable_fst
    have hindep1' : iIndepFun (fun (n : ℕ) (z : PlanarWalkSpace) ↦ z.1 n) planarWalkProb := by
      change iIndepFun (fun n ↦ (fun ω : UnitExpSpace ↦ ω n) ∘ Prod.fst) planarWalkProb
      rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun n ↦ (measurable_pi_apply n).comp hfst)]
      change Measure.map Prod.fst planarWalkProb = Measure.infinitePi fun n ↦
        Measure.map ((fun ω : UnitExpSpace ↦ ω n) ∘ Prod.fst) planarWalkProb
      rw [hmp1.map_eq, ← Measure.map_id (μ := unitExpProb)]
      change Measure.map (fun ω (i : ℕ) ↦ ω i) unitExpProb = _
      rw [(iIndepFun_iff_map_fun_eq_infinitePi_map measurable_pi_apply).mp unitExpProb_iIndepFun]
      congr 1; funext n; rw [← Measure.map_map (measurable_pi_apply n) hfst, hmp1.map_eq]
    exact hindep1'.comp (fun _ u ↦ u / Real.toNNReal lam) (fun _ ↦ measurable_id.div_const _)
  · have hindep2 : iIndepFun (fun (n : ℕ) (b : BoolSeqSpace) ↦ b n) equiprobBoolSeqProb := by
      rw [equiprobBoolSeqProb_def]
      exact iIndepFun_infinitePi (X := fun _ (u : Bool) ↦ u) fun _ ↦ measurable_id
    have hsnd : Measurable (Prod.snd : PlanarWalkSpace → BoolSeqSpace) := measurable_snd
    change iIndepFun (fun n ↦ (fun b : BoolSeqSpace ↦ b n) ∘ Prod.snd) planarWalkProb
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun n ↦ (measurable_pi_apply n).comp hsnd)]
    change Measure.map Prod.snd planarWalkProb = Measure.infinitePi fun n ↦
      Measure.map ((fun b : BoolSeqSpace ↦ b n) ∘ Prod.snd) planarWalkProb
    rw [hmp2.map_eq, ← Measure.map_id (μ := equiprobBoolSeqProb)]
    change Measure.map (fun b (i : ℕ) ↦ b i) equiprobBoolSeqProb = _
    rw [(iIndepFun_iff_map_fun_eq_infinitePi_map measurable_pi_apply).mp hindep2]
    congr 1; funext n; rw [← Measure.map_map (measurable_pi_apply n) hsnd, hmp2.map_eq]
  · have hindep_prod : IndepFun (Prod.fst : PlanarWalkSpace → UnitExpSpace)
        (Prod.snd : PlanarWalkSpace → BoolSeqSpace) planarWalkProb := by
      rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
        measurable_snd.aemeasurable]
      simp [planarWalkProb_def]
    exact hindep_prod.comp
      (measurable_pi_iff.mpr fun n ↦ measurable_planarInterarrivals lam n) measurable_id
  · exact (show (fun z : PlanarWalkSpace ↦ (planarInterarrivals lam z.1 n : ℝ)) =
        (fun u : ℝ≥0 ↦ (u : ℝ) / lam) ∘ (fun ω : UnitExpSpace ↦ ω n) ∘ Prod.fst from by
      ext z; simp [planarInterarrivals_apply, NNReal.coe_div, Real.coe_toNNReal _ hlam.le]) ▸
      ((hasLaw_nnrealExp_div hlam).comp (unitExpProb_coord_hasLaw n)).comp hmp1.hasLaw
  · have hcoord : HasLaw (fun b : BoolSeqSpace ↦ b n) equiprobBoolProb equiprobBoolSeqProb := by
      rw [equiprobBoolSeqProb_def]
      exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ equiprobBoolProb) n).hasLaw
    exact hcoord.comp hmp2.hasLaw

/-- In any planar orthogonal process, `N(t)` is a homogeneous Poisson process with rate `lam`. -/
theorem IsPlanarOrthogonalProcess.hasLaw_count_poissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : ℝ≥0 → Ω → ℝ} {D : ℝ≥0 → Ω → Fin 4} {N : ℝ≥0 → Ω → ℕ}
    {x y : ℝ} {j₀ : Fin 4} {c lam : ℝ}
    (h : IsPlanarOrthogonalProcess P X Y D N x y j₀ c lam) (t : ℝ≥0) :
    HasLaw (N t) (poissonMeasure (Real.toNNReal lam * t)) P := by
  rcases h with ⟨hP, _, hlam, T, _, hT, _, hindepT, _, _, hlawT, _, hae⟩
  have hlawT' (n : ℕ) : HasLaw (fun ω ↦ (T n ω : ℝ))
      (expMeasure ((Real.toNNReal lam : ℝ≥0) : ℝ)) P := by
    simpa [Real.coe_toNNReal _ hlam.le] using hlawT n
  refine (TauCeti.Probability.hasLaw_renewalCountNat_poissonMeasure hindepT hlawT' t).congr ?_
  filter_upwards [hae] with ω hω
  rw [(hω t).2.2, telegraphCountOfSeq_seq]

private lemma exists_measurePreserving_canonical_of_isPlanarOrthogonalProcess
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : ℝ≥0 → Ω → ℝ} {D : ℝ≥0 → Ω → Fin 4} {N : ℝ≥0 → Ω → ℕ}
    {x y : ℝ} {j₀ : Fin 4} {c lam : ℝ}
    (h : IsPlanarOrthogonalProcess P X Y D N x y j₀ c lam) :
    ∃ Φ : Ω → PlanarWalkSpace, MeasurePreserving Φ P planarWalkProb ∧
      ∀ᵐ ω ∂P, ∀ t, (X t ω, Y t ω) = planarOrthoPos x y c lam j₀ t (Φ ω) := by
  rcases h with ⟨hP, _, hlam, T, B, hT, hB, hindepT, hindepB, hindepTB, hlawT, hlawB, hae⟩
  let Φ₁ : Ω → UnitExpSpace := fun ω n ↦ T n ω * Real.toNNReal lam
  let Φ₂ : Ω → BoolSeqSpace := fun ω n ↦ B n ω
  let Φ : Ω → PlanarWalkSpace := fun ω ↦ (Φ₁ ω, Φ₂ ω)
  have hΦ₁_meas : Measurable Φ₁ := measurable_pi_iff.mpr fun n ↦ (hT n).mul_const _
  have hΦ₂_meas : Measurable Φ₂ := measurable_pi_iff.mpr hB
  have hΦ₁_indep : iIndepFun (fun n ω ↦ Φ₁ ω n) P :=
    hindepT.comp (fun _ u ↦ u * Real.toNNReal lam) (fun _ ↦ measurable_id.mul_const _)
  have hΦ₁_law (n : ℕ) : HasLaw (fun ω ↦ Φ₁ ω n) (TauCeti.Probability.nnrealExpMeasure 1) P := by
    have hreal : HasLaw (fun ω ↦ (Φ₁ ω n : ℝ)) (expMeasure 1) P := by
      rw [show (fun ω ↦ (Φ₁ ω n : ℝ)) = (fun s : ℝ ↦ lam * s) ∘ fun ω ↦ (T n ω : ℝ) from by
        ext ω; simp [Φ₁, NNReal.coe_mul, Real.coe_toNNReal _ hlam.le, mul_comm]]
      have hl := (hasLaw_map (measurable_const_mul lam).aemeasurable).comp (hlawT n)
      rwa [TauCeti.Probability.expMeasure_map_const_mul hlam, div_self hlam.ne'] at hl
    rw [show (fun ω ↦ Φ₁ ω n) = Real.toNNReal ∘ fun ω ↦ (Φ₁ ω n : ℝ) by ext ω; simp,
      TauCeti.Probability.nnrealExpMeasure_def]
    exact (hasLaw_map measurable_real_toNNReal.aemeasurable).comp hreal
  have hmap₁ : P.map Φ₁ = unitExpProb := by
    rw [hΦ₁_indep.map_fun_eq_infinitePi_map (fun n ↦ (hT n).mul_const _), unitExpProb_def]
    congr 1; funext n; exact (hΦ₁_law n).map_eq
  have hmap₂ : P.map Φ₂ = equiprobBoolSeqProb := by
    rw [hindepB.map_fun_eq_infinitePi_map hB, equiprobBoolSeqProb_def]
    congr 1; funext n; exact (hlawB n).map_eq
  have hindepΦ : IndepFun Φ₁ Φ₂ P :=
    hindepTB.comp (measurable_pi_iff.mpr fun n ↦ (measurable_pi_apply n).mul_const _) measurable_id
  have hmapΦ : P.map Φ = planarWalkProb := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map
      hΦ₁_meas.aemeasurable hΦ₂_meas.aemeasurable).mp hindepΦ, hmap₁, hmap₂, planarWalkProb_def]
  refine ⟨Φ, ⟨hΦ₁_meas.prodMk hΦ₂_meas, hmapΦ⟩, ?_⟩
  filter_upwards [hae] with ω hω r
  have hseq : planarInterarrivals lam (Φ ω).1 = fun n ↦ T n ω := by
    funext n
    have hr := Real.toNNReal_pos.mpr hlam
    simp only [planarInterarrivals_apply, Φ, Φ₁, mul_div_cancel_right₀ _ hr.ne']
  have hBseq : (Φ ω).2 = fun n ↦ B n ω := rfl
  simp only [(hω r).1, planarOrthoPos_apply, hseq, hBseq]

/-- Existence of a measure-preserving coupling between any `IsPlanarOrthogonalProcess` realization
and the canonical `planarWalkProb` process on `PlanarWalkSpace`. -/
theorem IsPlanarOrthogonalProcess.exists_canonical_coupling
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : ℝ≥0 → Ω → ℝ} {D : ℝ≥0 → Ω → Fin 4} {N : ℝ≥0 → Ω → ℕ}
    {x y : ℝ} {j₀ : Fin 4} {c lam : ℝ}
    (h : IsPlanarOrthogonalProcess P X Y D N x y j₀ c lam) (U : Set (ℝ × ℝ)) :
    ∃ Φ : Ω → PlanarWalkSpace, MeasurePreserving Φ P planarWalkProb ∧
      (∀ᵐ ω ∂P, ∀ t, (X t ω, Y t ω) = planarOrthoPos x y c lam j₀ t (Φ ω)) ∧
      (strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω)) U =ᵐ[P]
        strictFirstExitTime (planarOrthoPos x y c lam j₀) U ∘ Φ) := by
  obtain ⟨Φ, hΦ, hae⟩ := exists_measurePreserving_canonical_of_isPlanarOrthogonalProcess h
  refine ⟨Φ, hΦ, hae, ?_⟩
  filter_upwards [hae] with ω hω
  simp only [Function.comp_apply, strictFirstExitTime_apply]
  congr 1; ext t
  constructor <;> rintro ⟨r, hr, hrt, hr_not⟩ <;>
    exact ⟨r, hr, hrt, by simpa [hω r] using hr_not⟩

/-- Law invariance of the first exit time from any set `U : Set (ℝ × ℝ)` across all
`IsPlanarOrthogonalProcess` realizations. -/
theorem IsPlanarOrthogonalProcess.map_exitTime_eq_canonical {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : ℝ≥0 → Ω → ℝ} {D : ℝ≥0 → Ω → Fin 4} {N : ℝ≥0 → Ω → ℕ}
    {x y : ℝ} {j₀ : Fin 4} {c lam : ℝ}
    (h : IsPlanarOrthogonalProcess P X Y D N x y j₀ c lam) (U : Set (ℝ × ℝ))
    (hm : Measurable (strictFirstExitTime (planarOrthoPos x y c lam j₀) U)) :
    P.map (strictFirstExitTime (fun t ω ↦ (X t ω, Y t ω)) U) =
      planarWalkProb.map (strictFirstExitTime (planarOrthoPos x y c lam j₀) U) := by
  obtain ⟨Φ, hΦ, _, hτ⟩ := h.exists_canonical_coupling U
  rw [Measure.map_congr hτ, ← Measure.map_map hm hΦ.measurable, hΦ.map_eq]

end CanonicalPlanarProcess

/-! ### 3. Horizontal Strip Exit Time, Tail Bound, Finiteness, and Integrability -/

section HorizontalStripExit

/-- Infinite horizontal strip `Γ = {(x, y) ∈ ℝ² : 0 ≤ y ≤ L}` (`\label{stripdefinition}`). -/
def horizontalStrip (L : ℝ) : Set (ℝ × ℝ) := {p | p.2 ∈ Set.Icc 0 L}

@[simp, grind =]
theorem mem_horizontalStrip {L : ℝ} {p : ℝ × ℝ} : p ∈ horizontalStrip L ↔ p.2 ∈ Set.Icc 0 L :=
  Iff.rfl

theorem isClosed_horizontalStrip (L : ℝ) : IsClosed (horizontalStrip L) :=
  isClosed_Icc.preimage continuous_snd

/-- Canonical first exit time `τ` (`\label{bsg}`) of the planar orthogonal process starting at
`(x, y)` with initial direction `j₀` from `horizontalStrip L`. -/
noncomputable def canonicalPlanarStripExitTime (L c lam x y : ℝ) (j₀ : Fin 4) :
    PlanarWalkSpace → WithTop ℝ≥0 :=
  strictFirstExitTime (planarOrthoPos x y c lam j₀) (horizontalStrip L)

@[simp, grind =]
theorem canonicalPlanarStripExitTime_apply (L c lam x y : ℝ) (j₀ : Fin 4)
    (z : PlanarWalkSpace) :
    canonicalPlanarStripExitTime L c lam x y j₀ z =
      strictFirstExitTime (planarOrthoPos x y c lam j₀) (horizontalStrip L) z := rfl

theorem canonicalPlanarStripExitTime_independent_x (L c lam x₁ x₂ y : ℝ) (j₀ : Fin 4) :
    canonicalPlanarStripExitTime L c lam x₁ y j₀ =
      canonicalPlanarStripExitTime L c lam x₂ y j₀ := by
  ext z
  simp only [canonicalPlanarStripExitTime_apply, strictFirstExitTime_apply, mem_horizontalStrip,
    ← planarOrthoY_apply, planarOrthoY_independent_x x₁ x₂ y c lam j₀]

theorem measurable_canonicalPlanarStripExitTime_uncurry (L c lam : ℝ) (j₀ : Fin 4) :
    Measurable (fun q : (ℝ × ℝ) × PlanarWalkSpace ↦
      canonicalPlanarStripExitTime L c lam q.1.1 q.1.2 j₀ q.2) :=
  measurable_strictFirstExitTime_uncurry_of_isClosed (isClosed_horizontalStrip L)
    (fun (p : ℝ × ℝ) z ↦ continuous_planarOrthoPos p.1 p.2 c lam j₀ z)
    (fun t ↦ measurable_planarOrthoPos_uncurry c lam j₀ t)

@[fun_prop]
theorem measurable_canonicalPlanarStripExitTime (L c lam x y : ℝ) (j₀ : Fin 4) :
    Measurable (canonicalPlanarStripExitTime L c lam x y j₀) :=
  (measurable_canonicalPlanarStripExitTime_uncurry L c lam j₀).comp
    ((measurable_const : Measurable fun _ : PlanarWalkSpace ↦ (x, y)).prodMk measurable_id)

theorem measurable_canonicalPlanarStripExitTime_y_uncurry (L c lam x : ℝ) (j₀ : Fin 4) :
    Measurable (fun q : ℝ × PlanarWalkSpace ↦
      canonicalPlanarStripExitTime L c lam x q.1 j₀ q.2) :=
  (measurable_canonicalPlanarStripExitTime_uncurry L c lam j₀).comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

private lemma unitExpProb_sum_gt_four_mul_le_exp (n : ℕ) :
    unitExpProb {ω : UnitExpSpace | 4 * (n : ℝ) < ∑ i ∈ Finset.range n, (ω i : ℝ)} ≤
      ENNReal.ofReal ((2 * Real.exp (-2)) ^ n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
  let f : ℝ≥0 → ℝ := fun u ↦ Real.exp ((1 / 2 : ℝ) * (u : ℝ))
  have hf_meas : Measurable f := by fun_prop
  have hl_one : HasLaw (fun u : ℝ≥0 ↦ (u : ℝ)) (expMeasure 1)
      (TauCeti.Probability.nnrealExpMeasure 1) := by simpa using hasLaw_nnrealExp_div one_pos
  have hf_int_one : Integrable f (TauCeti.Probability.nnrealExpMeasure 1) := by
    rw [show f = (fun x : ℝ ↦ Real.exp ((1 / 2 : ℝ) * x)) ∘ fun u : ℝ≥0 ↦ (u : ℝ) from rfl,
      ← integrable_map_measure (by fun_prop) hl_one.aemeasurable, hl_one.map_eq]
    exact (TauCeti.Probability.integrable_exp_mul_expMeasure_iff one_pos).mpr (by norm_num)
  have hf_mean : ∫ u, f u ∂TauCeti.Probability.nnrealExpMeasure 1 = 2 := by
    rw [show f = (fun x : ℝ ↦ Real.exp ((1 / 2 : ℝ) * x)) ∘ fun u : ℝ≥0 ↦ (u : ℝ) from rfl,
      hl_one.integral_comp (by fun_prop : Measurable fun x : ℝ ↦
        Real.exp ((1 / 2 : ℝ) * x)).aestronglyMeasurable]
    have hmgf := TauCeti.Probability.mgf_id_expMeasure one_pos (by norm_num : (1 / 2 : ℝ) < 1)
    simp only [mgf, id_eq] at hmgf; linarith
  let proj : UnitExpSpace → Fin n → ℝ≥0 := fun ω i ↦ ω i.1
  let Pprod : (Fin n → ℝ≥0) → ℝ := fun x ↦ ∏ i : Fin n, f (x i)
  have hproj : Measurable proj := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hPprod : Measurable Pprod :=
    Finset.measurable_fun_prod _ fun i _ ↦ hf_meas.comp (measurable_pi_apply i)
  have hmap_pi : unitExpProb.map proj =
      Measure.pi (fun _ : Fin n ↦ TauCeti.Probability.nnrealExpMeasure 1) := by
    rw [(unitExpProb_iIndepFun.precomp (g := (Fin.val : Fin n → ℕ))
      Fin.val_injective).map_fun_eq_pi_map (fun i : Fin n ↦ (measurable_pi_apply i.1).aemeasurable)]
    congr 1; funext i; exact (unitExpProb_coord_hasLaw i.1).map_eq
  have hprod_int : Integrable (fun ω : UnitExpSpace ↦ ∏ i : Fin n, f (ω i.1)) unitExpProb :=
    (integrable_map_measure hPprod.aestronglyMeasurable hproj.aemeasurable).mp
      (hmap_pi ▸ Integrable.fin_nat_prod fun _ ↦ hf_int_one)
  have hprod_eval : ∫ ω : UnitExpSpace, (∏ i : Fin n, f (ω i.1)) ∂unitExpProb = 2 ^ n := by
    rw [show (fun ω ↦ ∏ i : Fin n, f (ω i.1)) = fun ω ↦ Pprod (proj ω) from rfl,
      ← integral_map hproj.aemeasurable hPprod.aestronglyMeasurable, hmap_pi,
      MeasureTheory.integral_fin_nat_prod_eq_prod (μ := fun _ : Fin n ↦
        TauCeti.Probability.nnrealExpMeasure 1) (fun _ ↦ f)]
    simp [hf_mean]
  have hsub : {ω : UnitExpSpace | 4 * (n : ℝ) < ∑ i ∈ Finset.range n, (ω i : ℝ)} ⊆
      {ω : UnitExpSpace | Real.exp (2 * (n : ℝ)) ≤ ∏ i : Fin n, f (ω i.1)} := by
    intro ω hω; simp only [mem_ofPred_eq] at hω ⊢
    rw [show ∏ i : Fin n, f (ω i.1) =
        Real.exp ((1 / 2 : ℝ) * ∑ i ∈ Finset.range n, (ω i : ℝ)) by
      simp only [f, ← Real.exp_sum, ← Finset.mul_sum,
        Fin.sum_univ_eq_sum_range (fun i ↦ (ω i : ℝ)) n], Real.exp_le_exp]
    linarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω ↦ Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _)
    hprod_int (Real.exp (2 * (n : ℝ)))
  have h1 := (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_nonneg _)).trans
    (hmarkov.trans_eq hprod_eval)
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal (((le_div_iff₀' (Real.exp_pos _)).mpr h1).trans_eq ?_)
  rw [mul_pow, Real.exp_neg, mul_comm (2 : ℝ) (n : ℝ), Real.exp_nat_mul, div_eq_mul_inv, inv_pow]

/-- Uniform geometric tail bound on `canonicalPlanarStripExitTime` over `y ∈ [0, L]` and
`j₀ : Fin 4`. -/
theorem exists_uniform_geometric_tail_canonicalPlanarStripExitTime
    {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c) (hlam : 0 < lam) :
    ∃ L₀ > 0, ∃ p₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ (j₀ : Fin 4) (x y : ℝ), y ∈ Set.Icc 0 L →
      ∀ n : ℕ,
        planarWalkProb {z | ((n : ℝ≥0) * Real.toNNReal L₀ : WithTop ℝ≥0) <
          canonicalPlanarStripExitTime L c lam x y j₀ z} ≤
          2 * ENNReal.ofReal ((1 - p₀) ^ n) := by
  let L₀ : ℝ := 8 / lam
  have hL₀ : 0 < L₀ := div_pos (by norm_num) hlam
  let δ : ℝ := L / c
  have hδ : 0 < δ := div_pos hL hc
  let q₁ : ℝ := 2 * Real.exp (-2)
  have hq₁_pos : 0 < q₁ := by positivity
  have hq₁_lt : q₁ < 1 := by
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have hexp2 : (4 : ℝ) < Real.exp 2 := by
      calc (4 : ℝ) = 2 * 2 := by norm_num
        _ < Real.exp 1 * Real.exp 1 := mul_lt_mul hexp1 hexp1.le (by norm_num) (Real.exp_pos 1).le
        _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    rw [show q₁ = 2 / Real.exp 2 by simp [q₁, Real.exp_neg, div_eq_mul_inv]]
    exact (div_lt_one (Real.exp_pos 2)).mpr (by linarith)
  let q₂ : ℝ := 1 - Real.exp (-(lam * δ))
  have hq₂_nn : 0 ≤ q₂ := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  let q : ℝ := max q₁ q₂
  have hq_lt : q < 1 := max_lt hq₁_lt (sub_lt_self 1 (Real.exp_pos _))
  refine ⟨L₀, hL₀, 1 - q, ⟨sub_pos.mpr hq_lt,
    sub_lt_self 1 (lt_of_lt_of_le hq₁_pos (le_max_left _ _))⟩, fun j₀ x y hy n ↦ ?_⟩
  rw [sub_sub_cancel]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · calc planarWalkProb _ ≤ 1 := prob_le_one
      _ ≤ 2 * ENNReal.ofReal (q ^ 0) := by simp
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
  let idx : BoolSeqSpace → ℕ → ℕ := fun b m ↦
    if (planarDirSeq j₀ b (2 * m)).val % 2 = 1 then 2 * m else 2 * m + 1
  have hidx_inj (b : BoolSeqSpace) : Function.Injective (idx b) := by
    intro m₁ m₂ heq
    have h1 : 2 * m₁ ≤ idx b m₁ ∧ idx b m₁ ≤ 2 * m₁ + 1 := by dsimp only [idx]; split_ifs <;> omega
    have h2 : 2 * m₂ ≤ idx b m₂ ∧ idx b m₂ ≤ 2 * m₂ + 1 := by dsimp only [idx]; split_ifs <;> omega
    omega
  have hidx_lt (b : BoolSeqSpace) {m : ℕ} (hm : m < n) : idx b m < 2 * n := by
    dsimp only [idx]; split_ifs <;> omega
  let E_sum : Set UnitExpSpace :=
    {ω | 4 * ((2 * n : ℕ) : ℝ) < ∑ i ∈ Finset.range (2 * n), (ω i : ℝ)}
  let E_vert : BoolSeqSpace → Set UnitExpSpace := fun b ↦
    ⋂ m ∈ Finset.range n, {ω | (ω (idx b m) : ℝ) ≤ lam * δ}
  let S_tail : Set PlanarWalkSpace :=
    {z | ((n : ℝ≥0) * Real.toNNReal L₀ : WithTop ℝ≥0) <
      canonicalPlanarStripExitTime L c lam x y j₀ z}
  have hS_meas : MeasurableSet S_tail :=
    measurableSet_lt measurable_const (measurable_canonicalPlanarStripExitTime L c lam x y j₀)
  have h4_nn : 0 ≤ 4 / lam := div_nonneg (by norm_num) hlam.le
  have hL₀_eq : ((n : ℝ≥0) * Real.toNNReal L₀ : WithTop ℝ≥0) =
      (((2 * n : ℕ) : ℝ≥0) * Real.toNNReal (4 / lam) : WithTop ℝ≥0) := by
    rw [← WithTop.coe_mul, ← WithTop.coe_mul, WithTop.coe_inj]
    apply NNReal.eq
    simp only [NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal L₀ hL₀.le,
      Real.coe_toNNReal (4 / lam) h4_nn, L₀]
    push_cast; field_simp [hlam.ne']; norm_num
  have hslice (b : BoolSeqSpace) :
      unitExpProb ((·, b) ⁻¹' S_tail) ≤ 2 * ENNReal.ofReal (q ^ n) := by
    have hsub : ((·, b) ⁻¹' S_tail) ∩
        {ω | (∀ i, 0 < ω i) ∧ (∀ i, 0 < planarInterarrivals lam ω i) ∧
          Tendsto (fun m ↦ ∑ i ∈ Finset.range m, planarInterarrivals lam ω i) atTop atTop} ⊆
        E_sum ∪ E_vert b := by
      intro ω ⟨hτ, _, _, htend⟩
      rw [mem_preimage, mem_ofPred_eq, hL₀_eq] at hτ
      let T := planarInterarrivals lam ω
      by_cases hsum : ((2 * n : ℕ) : ℝ≥0) * Real.toNNReal (4 / lam) <
          ∑ i ∈ Finset.range (2 * n), T i
      · left
        have hreal : ((2 * n : ℕ) : ℝ) * (4 / lam) <
            ∑ i ∈ Finset.range (2 * n), (T i : ℝ) := by
          have h := NNReal.coe_lt_coe.mpr hsum
          simp only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_sum,
            Real.coe_toNNReal (4 / lam) h4_nn] at h
          exact h
        have hT_le : ∑ i ∈ Finset.range (2 * n), (T i : ℝ) =
            (∑ i ∈ Finset.range (2 * n), (ω i : ℝ)) / lam := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [T, planarInterarrivals_apply, NNReal.coe_div, Real.coe_toNNReal _ hlam.le]
        have hmul := mul_lt_mul_of_pos_left (hreal.trans_eq hT_le) hlam
        rwa [mul_div_cancel₀ _ hlam.ne',
          show lam * (((2 * n : ℕ) : ℝ) * (4 / lam)) = 4 * ((2 * n : ℕ) : ℝ) by
            field_simp [hlam.ne']] at hmul
      · right
        have hSn_lt : ((∑ i ∈ Finset.range (2 * n), T i : ℝ≥0) : WithTop ℝ≥0) <
            canonicalPlanarStripExitTime L c lam x y j₀ (ω, b) :=
          lt_of_le_of_lt (WithTop.coe_le_coe.mpr (not_lt.mp hsum)) hτ
        simp only [E_vert, mem_iInter, mem_ofPred_eq, Finset.mem_range]
        intro m hm
        have hk_lt : idx b m < 2 * n := hidx_lt b hm
        have hX0 : planarOrthoPos x y c lam j₀ 0 (ω, b) ∈ horizontalStrip L := by
          simpa [planarOrthoPos_apply, planarPosOfSeq_zero, mem_horizontalStrip] using hy
        have hYi := mem_of_lt_strictFirstExitTime_of_mem hX0 (lt_of_le_of_lt (WithTop.coe_le_coe.mpr
          (Finset.sum_le_sum_of_subset (Finset.range_mono hk_lt.le))) hSn_lt)
        have hYi1 := mem_of_lt_strictFirstExitTime_of_mem hX0
          (lt_of_le_of_lt (WithTop.coe_le_coe.mpr
            (Finset.sum_le_sum_of_subset (Finset.range_mono hk_lt))) hSn_lt)
        rw [mem_horizontalStrip, ← planarOrthoY_apply] at hYi hYi1
        have hdiff : planarOrthoY x y c lam j₀ (∑ r ∈ Finset.range (idx b m + 1), T r) (ω, b) -
            planarOrthoY x y c lam j₀ (∑ r ∈ Finset.range (idx b m), T r) (ω, b) =
            c * (planarOrthoDir (planarDirSeq j₀ b (idx b m))).2 * (T (idx b m) : ℝ) := by
          rw [planarOrthoY_apply, planarOrthoPos_apply, planarPosOfSeq_arrival htend,
            planarOrthoY_apply, planarOrthoPos_apply, planarPosOfSeq_arrival htend]
          dsimp only; rw [Finset.sum_range_succ]; ring
        have habs : c * (T (idx b m) : ℝ) ≤ L := by
          calc c * (T (idx b m) : ℝ)
              = |c * (planarOrthoDir (planarDirSeq j₀ b (idx b m))).2 * (T (idx b m) : ℝ)| := by
                rw [abs_mul, abs_mul, abs_of_pos hc, abs_planarOrthoDir_snd_vertical_pair j₀ b m,
                  mul_one, abs_of_nonneg (NNReal.coe_nonneg _)]
            _ = |planarOrthoY x y c lam j₀ (∑ r ∈ Finset.range (idx b m + 1), T r) (ω, b) -
                  planarOrthoY x y c lam j₀ (∑ r ∈ Finset.range (idx b m), T r) (ω, b)| := by
                rw [hdiff]
            _ ≤ L := by rw [abs_le]; constructor <;> linarith [hYi.1, hYi.2, hYi1.1, hYi1.2]
        have hc_Ti : (T (idx b m) : ℝ) ≤ δ := (le_div_iff₀' hc).mpr habs
        rw [show (T (idx b m) : ℝ) = (ω (idx b m) : ℝ) / lam by
          simp [T, planarInterarrivals_apply, NNReal.coe_div, Real.coe_toNNReal _ hlam.le],
          div_le_iff₀ hlam] at hc_Ti
        exact hc_Ti.trans_eq (mul_comm _ _)
    have hE_sum : unitExpProb E_sum ≤ ENNReal.ofReal (q ^ n) := by
      refine (unitExpProb_sum_gt_four_mul_le_exp (2 * n)).trans (ENNReal.ofReal_le_ofReal ?_)
      calc q₁ ^ (2 * n) = (q₁ ^ 2) ^ n := pow_mul q₁ 2 n
        _ ≤ q₁ ^ n := pow_le_pow_left₀ (by positivity) (by nlinarith [hq₁_pos, hq₁_lt]) n
        _ ≤ q ^ n := pow_le_pow_left₀ hq₁_pos.le (le_max_left _ _) n
    have hE_vert : unitExpProb (E_vert b) ≤ ENNReal.ofReal (q ^ n) := by
      have hind := (unitExpProb_iIndepFun.precomp (hidx_inj b)).meas_biInter (S := Finset.range n)
        fun _ _ ↦ ⟨{u : ℝ≥0 | (u : ℝ) ≤ lam * δ},
          measurableSet_le measurable_coe_nnreal_real measurable_const, rfl⟩
      rw [show E_vert b = ⋂ m ∈ Finset.range n, (fun ω : UnitExpSpace ↦ ω (idx b m)) ⁻¹'
        {u : ℝ≥0 | (u : ℝ) ≤ lam * δ} from rfl, hind]
      have hterm (m : ℕ) : unitExpProb ((fun ω : UnitExpSpace ↦ ω (idx b m)) ⁻¹'
          {u : ℝ≥0 | (u : ℝ) ≤ lam * δ}) = ENNReal.ofReal q₂ := by
        rw [← Measure.map_apply (measurable_pi_apply (idx b m))
          (measurableSet_le measurable_coe_nnreal_real measurable_const),
          (unitExpProb_coord_hasLaw (idx b m)).map_eq,
          show {u : ℝ≥0 | (u : ℝ) ≤ lam * δ} = {u : ℝ≥0 | lam * δ < (u : ℝ)}ᶜ by ext u; simp,
          measure_compl (measurableSet_lt measurable_const measurable_coe_nnreal_real)
            (measure_ne_top _ _), measure_univ]
        have hgt := probReal_nnrealExp_div_gt one_pos (mul_pos hlam hδ).le
        simp only [div_one, one_mul] at hgt
        rw [← ofReal_measureReal, hgt, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_sub _ (Real.exp_nonneg _)]
      rw [Finset.prod_congr rfl fun m _ ↦ hterm m, Finset.prod_const, Finset.card_range,
        ← ENNReal.ofReal_pow hq₂_nn]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hq₂_nn (le_max_right _ _) n)
    calc unitExpProb ((·, b) ⁻¹' S_tail)
        = unitExpProb (((·, b) ⁻¹' S_tail) ∩ {ω | (∀ i, 0 < ω i) ∧
            (∀ i, 0 < planarInterarrivals lam ω i) ∧ Tendsto
              (fun m ↦ ∑ i ∈ Finset.range m, planarInterarrivals lam ω i) atTop atTop}) :=
            (measure_inter_conull (ae_iff.mp (ae_planarInterarrivals_pos_and_tendsto hlam))).symm
      _ ≤ unitExpProb E_sum + unitExpProb (E_vert b) :=
            (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (q ^ n) + ENNReal.ofReal (q ^ n) := add_le_add hE_sum hE_vert
      _ = 2 * ENNReal.ofReal (q ^ n) := (two_mul _).symm
  rw [planarWalkProb_def, Measure.prod_apply_symm hS_meas]
  calc ∫⁻ b, unitExpProb ((·, b) ⁻¹' S_tail) ∂equiprobBoolSeqProb
      ≤ ∫⁻ _, (2 * ENNReal.ofReal (q ^ n)) ∂equiprobBoolSeqProb := lintegral_mono hslice
    _ = 2 * ENNReal.ofReal (q ^ n) := by simp

/-- Almost sure finiteness of `canonicalPlanarStripExitTime` for `y ∈ [0, L]`. -/
theorem ae_canonicalPlanarStripExitTime_lt_top {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (j₀ : Fin 4) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    ∀ᵐ z ∂planarWalkProb, canonicalPlanarStripExitTime L c lam x y j₀ z < ⊤ := by
  obtain ⟨L₀, _, p₀, hp₀, hbound⟩ :=
    exists_uniform_geometric_tail_canonicalPlanarStripExitTime hL hc hlam
  have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp (by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hp₀.2.le) (sub_lt_self 1 hp₀.1)))
  simp only [ENNReal.ofReal_zero] at h1
  have htend : Tendsto (fun n : ℕ ↦ (2 : ℝ≥0∞) * ENNReal.ofReal ((1 - p₀) ^ n)) atTop (𝓝 0) :=
    h1.congr fun n ↦ by
      rw [Function.comp_apply, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  simp only [ae_iff, not_lt_top_iff]
  exact le_bot_iff.mp (ge_of_tendsto htend (Eventually.of_forall fun n ↦
    (measure_mono fun z hz ↦ by
      rw [mem_ofPred_eq] at hz ⊢; rw [hz]; exact WithTop.coe_lt_top _).trans (hbound j₀ x y hy n)))

/-- Integrability and uniform expectation bound for `canonicalPlanarStripExitTime` over
`y ∈ [0, L]` and `j₀ : Fin 4`. -/
theorem integrable_canonicalPlanarStripExitTime_and_uniform_bound
    {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c) (hlam : 0 < lam) :
    ∃ M₀ ≥ 0, ∀ (j₀ : Fin 4) (x y : ℝ), y ∈ Set.Icc 0 L →
      Integrable (fun z ↦ (((canonicalPlanarStripExitTime L c lam x y j₀ z).untopD 0 : ℝ≥0) : ℝ))
          planarWalkProb ∧
        ∫ z, (((canonicalPlanarStripExitTime L c lam x y j₀ z).untopD 0 : ℝ≥0) : ℝ)
          ∂planarWalkProb ≤ M₀ := by
  obtain ⟨L₀, hL₀, p₀, hp₀, hbound⟩ :=
    exists_uniform_geometric_tail_canonicalPlanarStripExitTime hL hc hlam
  let M₀ : ℝ := 2 * L₀ / p₀
  have hM₀_nn : 0 ≤ M₀ := div_nonneg (mul_nonneg (by norm_num) hL₀.le) hp₀.1.le
  refine ⟨M₀, hM₀_nn, fun j₀ x y hy ↦ ?_⟩
  let f : PlanarWalkSpace → ℝ := fun z ↦
    (((canonicalPlanarStripExitTime L c lam x y j₀ z).untopD 0 : ℝ≥0) : ℝ)
  have hf_meas : Measurable f :=
    ((measurable_canonicalPlanarStripExitTime L c lam x y j₀).untopD 0).coe_nnreal_real
  have hpw (z : PlanarWalkSpace) : ENNReal.ofReal (f z) ≤ ∑' n : ℕ,
      ENNReal.ofReal L₀ * {z' | (n : ℝ) * L₀ < f z'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) z := by
    by_cases hf0 : f z = 0
    · simp [hf0]
    · have hf_pos : 0 < f z := lt_of_le_of_ne (NNReal.coe_nonneg _) (Ne.symm hf0)
      let m : ℕ := Nat.ceil (f z / L₀)
      have hm_pos : 0 < m := Nat.ceil_pos.mpr (div_pos hf_pos hL₀)
      have hge : ∑ n ∈ Finset.range m,
          ENNReal.ofReal L₀ * {z' | (n : ℝ) * L₀ < f z'}.indicator (fun _ ↦ 1) z =
          ∑ _n ∈ Finset.range m, ENNReal.ofReal L₀ := Finset.sum_congr rfl fun n hn ↦ by
        have hn_lt : (n : ℝ) < f z / L₀ :=
          (by exact_mod_cast Nat.le_pred_of_lt (Finset.mem_range.mp hn) :
            (n : ℝ) ≤ ((m - 1 : ℕ) : ℝ)).trans_lt (by simpa [Nat.cast_sub hm_pos] using
            (sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (div_pos hf_pos hL₀).le)))
        simp [Set.indicator_of_mem (show z ∈ {z' | (n : ℝ) * L₀ < f z'} from
          (lt_div_iff₀ hL₀).mp hn_lt)]
      calc ENNReal.ofReal (f z) ≤ ENNReal.ofReal ((m : ℝ) * L₀) :=
            ENNReal.ofReal_le_ofReal ((div_le_iff₀ hL₀).mp (Nat.le_ceil _))
        _ = ∑ _n ∈ Finset.range m, ENNReal.ofReal L₀ := by
            simp [ENNReal.ofReal_mul (Nat.cast_nonneg m)]
        _ = _ := hge.symm
        _ ≤ _ := sum_le_tsum (Finset.range m)
  have hlin_le : ∫⁻ z, ENNReal.ofReal (f z) ∂planarWalkProb ≤ ENNReal.ofReal M₀ := by
    have h1 : ∫⁻ z, ENNReal.ofReal (f z) ∂planarWalkProb ≤ ∑' n : ℕ,
        ENNReal.ofReal L₀ * planarWalkProb {z' | (n : ℝ) * L₀ < f z'} := by
      refine (lintegral_mono hpw).trans_eq ?_
      rw [lintegral_tsum fun n ↦ (Measurable.const_mul (measurable_const.indicator
        (measurableSet_lt measurable_const hf_meas)) _).aemeasurable]
      refine tsum_congr fun n ↦ ?_
      have hSn : MeasurableSet {z' | (n : ℝ) * L₀ < f z'} :=
        measurableSet_lt measurable_const hf_meas
      rw [lintegral_const_mul _ (measurable_const.indicator hSn),
        lintegral_indicator hSn, lintegral_one, Measure.restrict_apply_univ]
    have hsub (n : ℕ) : {z' | (n : ℝ) * L₀ < f z'} ⊆
        {z | ((n : ℝ≥0) * Real.toNNReal L₀ : WithTop ℝ≥0) <
          canonicalPlanarStripExitTime L c lam x y j₀ z} := by
      intro z hz; simp only [mem_ofPred_eq, f] at hz
      cases hτ : canonicalPlanarStripExitTime L c lam x y j₀ z with
      | top =>
        rw [hτ] at hz; simp only [WithTop.untopD_top, NNReal.coe_zero] at hz
        exact absurd hz (not_lt_of_ge (mul_nonneg (Nat.cast_nonneg n) hL₀.le))
      | coe r =>
        rw [hτ] at hz; simp only [WithTop.untopD_coe] at hz
        rw [mem_ofPred_eq, hτ, ← WithTop.coe_mul, WithTop.coe_lt_coe]
        exact NNReal.coe_lt_coe.mp (show (((n : ℝ≥0) * Real.toNNReal L₀ : ℝ≥0) : ℝ) < r from by
          simpa [NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal _ hL₀.le] using hz)
    have hterm (n : ℕ) : ENNReal.ofReal L₀ * planarWalkProb {z' | (n : ℝ) * L₀ < f z'} ≤
        ENNReal.ofReal (2 * L₀) * ENNReal.ofReal ((1 - p₀) ^ n) := by
      refine (mul_le_mul_of_nonneg_left ((measure_mono (hsub n)).trans (hbound j₀ x y hy n))
        bot_le).trans_eq ?_
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring
    refine (h1.trans (tsum_le_tsum hterm)).trans_eq ?_
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ pow_nonneg
      (sub_nonneg.mpr hp₀.2.le) n) (summable_geometric_of_lt_one (sub_nonneg.mpr hp₀.2.le)
        (sub_lt_self 1 hp₀.1)), tsum_geometric_of_lt_one (sub_nonneg.mpr hp₀.2.le)
        (sub_lt_self 1 hp₀.1), sub_sub_cancel, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
  refine ⟨⟨hf_meas.aestronglyMeasurable, by
    dsimp only [HasFiniteIntegral]
    rw [show ∫⁻ z, ‖f z‖ₑ ∂planarWalkProb = ∫⁻ z, ENNReal.ofReal (f z) ∂planarWalkProb from
      lintegral_congr fun z ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (NNReal.coe_nonneg _)]]
    exact hlin_le.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _) hf_meas.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hM₀_nn hlin_le

theorem integrable_canonicalPlanarStripExitTime {L c lam : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hlam : 0 < lam) (j₀ : Fin 4) (x : ℝ) {y : ℝ} (hy : y ∈ Set.Icc 0 L) :
    Integrable (fun z ↦ (((canonicalPlanarStripExitTime L c lam x y j₀ z).untopD 0 : ℝ≥0) : ℝ))
      planarWalkProb :=
  ((integrable_canonicalPlanarStripExitTime_and_uniform_bound hL hc hlam).choose_spec.2 j₀ x y hy).1

end HorizontalStripExit

/-! ### 4. Lower-Boundary Exit Probabilities and Mean Exit Times -/

section StripProbabilitiesAndMeanExitTime

/-- Exit position `(X(τ), Y(τ))` of the canonical planar orthogonal process from
`horizontalStrip L`. -/
noncomputable def planarStripExitPos (L c lam x y : ℝ) (j₀ : Fin 4)
    (z : PlanarWalkSpace) : ℝ × ℝ :=
  planarOrthoPos x y c lam j₀ ((canonicalPlanarStripExitTime L c lam x y j₀ z).untopD 0) z

theorem planarStripExitPos_apply (L c lam x y : ℝ) (j₀ : Fin 4)
    (z : PlanarWalkSpace) :
    planarStripExitPos L c lam x y j₀ z =
      planarOrthoPos x y c lam j₀ ((canonicalPlanarStripExitTime L c lam x y j₀ z).untopD 0) z :=
  rfl

theorem measurable_planarStripExitPos_uncurry (L c lam : ℝ) (j₀ : Fin 4) :
    Measurable
      (fun q : (ℝ × ℝ) × PlanarWalkSpace ↦ planarStripExitPos L c lam q.1.1 q.1.2 j₀ q.2) :=
  (measurable_planarOrthoPos_prod c lam j₀).comp
    (((measurable_canonicalPlanarStripExitTime_uncurry L c lam j₀).untopD 0).prodMk measurable_id)

@[fun_prop]
theorem measurable_planarStripExitPos (L c lam x y : ℝ) (j₀ : Fin 4) :
    Measurable (planarStripExitPos L c lam x y j₀) :=
  (measurable_planarStripExitPos_uncurry L c lam j₀).comp
    ((measurable_const : Measurable fun _ : PlanarWalkSpace ↦ (x, y)).prodMk measurable_id)

/-- Conditional probability `p_j(x, y) = ℙ(Y(τ) = 0 | X(0) = x, Y(0) = y, D(0) = d_j)` of
exiting `horizontalStrip L` through its lower boundary `{y = 0}` (`\label{nikol}`). -/
noncomputable def planarStripLowerProb (L c lam : ℝ) (j₀ : Fin 4) (x y : ℝ) : ℝ :=
  planarWalkProb.real {z | (planarStripExitPos L c lam x y j₀ z).2 = 0}

theorem planarStripLowerProb_apply (L c lam : ℝ) (j₀ : Fin 4) (x y : ℝ) :
    planarStripLowerProb L c lam j₀ x y =
      planarWalkProb.real {z | (planarStripExitPos L c lam x y j₀ z).2 = 0} := rfl

theorem planarStripLowerProb_nonneg (L c lam : ℝ) (j₀ : Fin 4) (x y : ℝ) :
    0 ≤ planarStripLowerProb L c lam j₀ x y := measureReal_nonneg

theorem planarStripLowerProb_le_one (L c lam : ℝ) (j₀ : Fin 4) (x y : ℝ) :
    planarStripLowerProb L c lam j₀ x y ≤ 1 := measureReal_le_one

theorem planarStripLowerProb_independent_x (L c lam : ℝ) (j₀ : Fin 4) (x₁ x₂ y : ℝ) :
    planarStripLowerProb L c lam j₀ x₁ y = planarStripLowerProb L c lam j₀ x₂ y := by
  simp only [planarStripLowerProb, planarStripExitPos,
    canonicalPlanarStripExitTime_independent_x L c lam x₁ x₂ y j₀,
    ← planarOrthoY_apply, planarOrthoY_independent_x x₁ x₂ y c lam j₀]

theorem measurable_planarStripLowerProb_y (L c lam : ℝ) (j₀ : Fin 4) (x : ℝ) :
    Measurable (fun y : ℝ ↦ planarStripLowerProb L c lam j₀ x y) := by
  let S : Set (ℝ × PlanarWalkSpace) := {q | (planarStripExitPos L c lam x q.1 j₀ q.2).2 = 0}
  have hS : MeasurableSet S :=
    (measurable_snd.comp ((measurable_planarStripExitPos_uncurry L c lam j₀).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))) (measurableSet_singleton 0)
  rw [show (fun y : ℝ ↦ planarStripLowerProb L c lam j₀ x y) =
      fun y ↦ (planarWalkProb (Prod.mk y ⁻¹' S)).toReal from by
    ext y; simp [planarStripLowerProb, measureReal_def, S]]
  exact (measurable_measure_prodMk_left hS).ennreal_toReal

/-- Unconditional probability `p(x, y) = (1/4) ∑_{j=0}^3 p_j(x, y)` of exiting
`horizontalStrip L` through its lower boundary. -/
noncomputable def planarStripLowerProbUncond (L c lam x y : ℝ) : ℝ :=
  (planarStripLowerProb L c lam 0 x y + planarStripLowerProb L c lam 1 x y +
    planarStripLowerProb L c lam 2 x y + planarStripLowerProb L c lam 3 x y) / 4

theorem planarStripLowerProbUncond_apply (L c lam x y : ℝ) :
    planarStripLowerProbUncond L c lam x y =
      (planarStripLowerProb L c lam 0 x y + planarStripLowerProb L c lam 1 x y +
        planarStripLowerProb L c lam 2 x y + planarStripLowerProb L c lam 3 x y) / 4 := rfl

/-- Conditional mean first exit time `h_j(x, y) = 𝔼[τ | X(0) = x, Y(0) = y, D(0) = d_j]` from
`horizontalStrip L` (`\label{bbhb}`). -/
noncomputable def planarStripMeanExitTime (L c lam : ℝ) (j₀ : Fin 4) (x y : ℝ) : ℝ :=
  ∫ z, (((canonicalPlanarStripExitTime L c lam x y j₀ z).untopD 0 : ℝ≥0) : ℝ) ∂planarWalkProb

theorem planarStripMeanExitTime_apply (L c lam : ℝ) (j₀ : Fin 4) (x y : ℝ) :
    planarStripMeanExitTime L c lam j₀ x y =
      ∫ z, (((canonicalPlanarStripExitTime L c lam x y j₀ z).untopD 0 : ℝ≥0) : ℝ)
        ∂planarWalkProb := rfl

theorem planarStripMeanExitTime_nonneg (L c lam : ℝ) (j₀ : Fin 4) (x y : ℝ) :
    0 ≤ planarStripMeanExitTime L c lam j₀ x y :=
  integral_nonneg fun _ ↦ NNReal.coe_nonneg _

theorem planarStripMeanExitTime_independent_x (L c lam : ℝ) (j₀ : Fin 4) (x₁ x₂ y : ℝ) :
    planarStripMeanExitTime L c lam j₀ x₁ y = planarStripMeanExitTime L c lam j₀ x₂ y := by
  simp only [planarStripMeanExitTime, canonicalPlanarStripExitTime_independent_x L c lam x₁ x₂ y j₀]

theorem measurable_planarStripMeanExitTime_y (L c lam : ℝ) (j₀ : Fin 4) (x : ℝ) :
    Measurable (fun y : ℝ ↦ planarStripMeanExitTime L c lam j₀ x y) :=
  ((((measurable_canonicalPlanarStripExitTime_y_uncurry L c lam x j₀).untopD
    0).coe_nnreal_real).stronglyMeasurable.integral_prod_right' (ν := planarWalkProb)).measurable

/-- Unconditional mean first exit time `h(x, y) = (1/4) ∑_{j=0}^3 h_j(x, y)` from
`horizontalStrip L` (`\label{unchg}`). -/
noncomputable def planarStripMeanExitTimeUncond (L c lam x y : ℝ) : ℝ :=
  (planarStripMeanExitTime L c lam 0 x y + planarStripMeanExitTime L c lam 1 x y +
    planarStripMeanExitTime L c lam 2 x y + planarStripMeanExitTime L c lam 3 x y) / 4

theorem planarStripMeanExitTimeUncond_apply (L c lam x y : ℝ) :
    planarStripMeanExitTimeUncond L c lam x y =
      (planarStripMeanExitTime L c lam 0 x y + planarStripMeanExitTime L c lam 1 x y +
        planarStripMeanExitTime L c lam 2 x y + planarStripMeanExitTime L c lam 3 x y) / 4 := rfl

end StripProbabilitiesAndMeanExitTime

end Papers.arxiv_2605_05430

end
