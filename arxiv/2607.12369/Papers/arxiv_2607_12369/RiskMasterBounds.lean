module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imon Banerjee, Jiaqi Lei, Sanjay Mehrotra,
   "Nonparametric Multi Change Point Detection for Markov Chains via Adaptive Clustering",
   arXiv:2607.12369 (v1), https://arxiv.org/abs/2607.12369. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12369.DeterministicRisk
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Deterministic Master Risk Lower Bounds, Pigeonhole Localization, and Helly Approximation

Establishes the master deterministic risk inequalities, pigeonhole localization into
missed-change-point sets, and Fubini/Helly uniform squared-CDF jump approximation for
Banerjee, Lei, and Mehrotra, *"Nonparametric Multi Change Point Detection for Markov Chains via
Adaptive Clustering"* (`arXiv:2607.12369v1`), under standard Lean axioms:

1. Maximum within-segment `L²` empirical distribution deviation `maxSegmentDeviation` and
   union-bound threshold criteria over ordered subblocks `(m, k, l)`.
2. Sharp multi-segment refinement lower bounds (`-(K + L + 1) * maxSegmentDeviation`) for arbitrary
   monotone candidate partitions `τ'` against true change points `τ`.
3. Missed-change-point signal lower bounds
   (`(d / 4) * empSqJump - (K + L + 7) * maxSegmentDeviation`) for any candidate partition omitting
   `[τ r - d, τ r + d]`.
4. Pigeonhole localization into `missedChangePointSet` when `L < K` or `τ' ∉ changePointBall`.
5. Uniform Kolmogorov–Smirnov / Fubini bound comparing empirical squared CDF jumps against
   `adjacentCdfSqDist` with constant `4`.

## Main declarations

- `maxSegmentDeviation`, `maxSegmentDeviation_nonneg`,
  `segmentCdfDeviation_le_maxSegmentDeviation`, `maxSegmentDeviation_le_of_forall`,
  `lt_maxSegmentDeviation_iff`: maximum within-segment `L²` deviation and subblock upper/lower
  criteria.
- `clusterVarRisk_sub_ge_neg_mul_maxSegmentDeviation`: master risk lower bound for arbitrary
  monotone candidate change-point tuples.
- `clusterVarRisk_sub_ge_signal_of_mem_missedChangePointSet`: master signal-minus-deviation risk
  lower bound when a true change point `τ r` is missed by `d`.
- `mem_iUnion_missedChangePointSet_of_lt`,
  `mem_iUnion_missedChangePointSet_of_notMem_changePointBall`: pigeonhole localization lemmas.
- `abs_empirical_sq_cdf_sub_adjacentCdfSqDist_le`: uniform Fubini/Helly approximation of empirical
  squared CDF jumps against `adjacentCdfSqDist`.

## Source correspondence

- `preprint.tex` (`arXiv:2607.12369v1`):
  - Appendix A.1 (`\label{sec:prf_KLDbd}`, `\eqref{eq:KLD-boundsmall}`, `lines 1206–1245`):
    `maxSegmentDeviation`, `maxSegmentDeviation_le_of_forall`, `lt_maxSegmentDeviation_iff`.
  - Appendix A.1 (`\eqref{eq:estimation_ball}`, `\eqref{triangle_Rn}`, `\eqref{eq:TK-decomp}`,
    `\eqref{eq:signalequation1}`, `\eqref{eq:signalequation2}`, `\eqref{eq:loss-gain}`,
    `lines 920–1068, 1120–1182`): `clusterVarRisk_sub_ge_neg_mul_maxSegmentDeviation`,
    `clusterVarRisk_sub_ge_signal_of_mem_missedChangePointSet`,
    `mem_iUnion_missedChangePointSet_of_lt`,
    `mem_iUnion_missedChangePointSet_of_notMem_changePointBall`,
    `abs_empirical_sq_cdf_sub_adjacentCdfSqDist_le`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_12369

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Maximum Within-Segment Empirical Deviation -/

section MaxSegmentDeviation

private lemma fold_max_zero_nonneg {α : Type*} (s : Finset α) (f : α → ℝ) :
    0 ≤ s.fold max 0 f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact le_max_of_le_right ih

private lemma le_fold_max_zero {α : Type*} {s : Finset α} {f : α → ℝ} {a : α}
    (ha : a ∈ s) :
    f a ≤ s.fold max 0 f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at ha
  | insert b s hb ih =>
    rw [Finset.fold_insert hb]
    rcases Finset.mem_insert.mp ha with rfl | hmem
    · exact le_max_left _ _
    · exact (ih hmem).trans (le_max_right _ _)

private lemma fold_max_zero_le {α : Type*} (s : Finset α) (f : α → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ a ∈ s, f a ≤ B) :
    s.fold max 0 f ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact max_le (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Maximum within-segment `L²(F̂_n)` empirical distribution deviation
`max_{m : Fin (K + 1)} max_{τ_m ≤ k ≤ l ≤ τ_{m+1}} ξ_m(k, l)` across all segments of
`extendEndpoints n τ` and reference functions `F_seg`. -/
def maxSegmentDeviation {n K : ℕ} (x : Fin n → ℝ) (τ : Fin K → ℕ)
    (F_seg : Fin (K + 1) → ℝ → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin (K + 1))).sup' Finset.univ_nonempty fun m ↦
    (((Finset.Icc (extendEndpoints n τ m.castSucc) (extendEndpoints n τ m.succ)) ×ˢ
      (Finset.Icc (extendEndpoints n τ m.castSucc) (extendEndpoints n τ m.succ))).filter
        fun p : ℕ × ℕ ↦ p.1 ≤ p.2).fold max 0
      (fun p ↦ segmentCdfDeviation x (F_seg m) p.1 p.2)

lemma maxSegmentDeviation_def {n K : ℕ} (x : Fin n → ℝ) (τ : Fin K → ℕ)
    (F_seg : Fin (K + 1) → ℝ → ℝ) :
    maxSegmentDeviation x τ F_seg =
      (Finset.univ : Finset (Fin (K + 1))).sup' Finset.univ_nonempty fun m ↦
        (((Finset.Icc (extendEndpoints n τ m.castSucc) (extendEndpoints n τ m.succ)) ×ˢ
          (Finset.Icc (extendEndpoints n τ m.castSucc) (extendEndpoints n τ m.succ))).filter
            fun p : ℕ × ℕ ↦ p.1 ≤ p.2).fold max 0
          (fun p ↦ segmentCdfDeviation x (F_seg m) p.1 p.2) :=
  rfl

/-- `maxSegmentDeviation` is always nonnegative. -/
theorem maxSegmentDeviation_nonneg {n K : ℕ} (x : Fin n → ℝ) (τ : Fin K → ℕ)
    (F_seg : Fin (K + 1) → ℝ → ℝ) :
    0 ≤ maxSegmentDeviation x τ F_seg := by
  let g : Fin (K + 1) → ℝ := fun m ↦
    (((Finset.Icc (extendEndpoints n τ m.castSucc) (extendEndpoints n τ m.succ)) ×ˢ
      (Finset.Icc (extendEndpoints n τ m.castSucc) (extendEndpoints n τ m.succ))).filter
        fun p : ℕ × ℕ ↦ p.1 ≤ p.2).fold max 0
      (fun p ↦ segmentCdfDeviation x (F_seg m) p.1 p.2)
  have h0 : 0 ≤ g 0 := fold_max_zero_nonneg _ _
  exact h0.trans (Finset.le_sup' (f := g) (Finset.mem_univ (0 : Fin (K + 1))))

/-- Every subblock `[k, l)` (`k ≤ l`) contained in segment `m` of `extendEndpoints n τ` has
`segmentCdfDeviation` bounded above by `maxSegmentDeviation x τ F_seg`. -/
theorem segmentCdfDeviation_le_maxSegmentDeviation {n K : ℕ} (x : Fin n → ℝ) (τ : Fin K → ℕ)
    (F_seg : Fin (K + 1) → ℝ → ℝ) (m : Fin (K + 1)) {k l : ℕ}
    (hk : extendEndpoints n τ m.castSucc ≤ k) (hkl : k ≤ l)
    (hl : l ≤ extendEndpoints n τ m.succ) :
    segmentCdfDeviation x (F_seg m) k l ≤ maxSegmentDeviation x τ F_seg := by
  rw [maxSegmentDeviation_def]
  have hmem : (k, l) ∈
      (((Finset.Icc (extendEndpoints n τ m.castSucc) (extendEndpoints n τ m.succ)) ×ˢ
        (Finset.Icc (extendEndpoints n τ m.castSucc) (extendEndpoints n τ m.succ))).filter
          fun p : ℕ × ℕ ↦ p.1 ≤ p.2) := by
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨hk, hkl.trans hl⟩, ⟨hk.trans hkl, hl⟩⟩, hkl⟩
  exact (le_fold_max_zero (f := fun p : ℕ × ℕ ↦ segmentCdfDeviation x (F_seg m) p.1 p.2)
    hmem).trans (Finset.le_sup' (f := fun m : Fin (K + 1) ↦
      (((Finset.Icc (extendEndpoints n τ m.castSucc) (extendEndpoints n τ m.succ)) ×ˢ
        (Finset.Icc (extendEndpoints n τ m.castSucc) (extendEndpoints n τ m.succ))).filter
          fun p : ℕ × ℕ ↦ p.1 ≤ p.2).fold max 0
        (fun p ↦ segmentCdfDeviation x (F_seg m) p.1 p.2)) (Finset.mem_univ m))

/-- Upper-bound criterion for `maxSegmentDeviation`: if `0 ≤ B` and every nonempty subblock
`k < l` inside each segment `m` has `segmentCdfDeviation ≤ B`, then
`maxSegmentDeviation x τ F_seg ≤ B`. -/
theorem maxSegmentDeviation_le_of_forall {n K : ℕ} (x : Fin n → ℝ) (τ : Fin K → ℕ)
    (F_seg : Fin (K + 1) → ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ (m : Fin (K + 1)) (k l : ℕ),
      extendEndpoints n τ m.castSucc ≤ k → k < l → l ≤ extendEndpoints n τ m.succ →
        segmentCdfDeviation x (F_seg m) k l ≤ B) :
    maxSegmentDeviation x τ F_seg ≤ B := by
  rw [maxSegmentDeviation_def, Finset.sup'_le_iff]
  intro m _
  refine fold_max_zero_le _ _ hB fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
  rcases hp.2.eq_or_lt with heq | hlt
  · simp [segmentCdfDeviation_def, heq, hB]
  · exact h m p.1 p.2 hp.1.1.1 hlt hp.1.2.2

/-- Strict exceedance characterization for `maxSegmentDeviation` (`0 ≤ B`), suitable for union
bounds over nonempty subblocks `k < l` within segments `m : Fin (K + 1)`. -/
theorem lt_maxSegmentDeviation_iff {n K : ℕ} (x : Fin n → ℝ) (τ : Fin K → ℕ)
    (F_seg : Fin (K + 1) → ℝ → ℝ) {B : ℝ} (hB : 0 ≤ B) :
    B < maxSegmentDeviation x τ F_seg ↔
      ∃ (m : Fin (K + 1)) (k l : ℕ),
        extendEndpoints n τ m.castSucc ≤ k ∧ k < l ∧ l ≤ extendEndpoints n τ m.succ ∧
          B < segmentCdfDeviation x (F_seg m) k l := by
  refine not_iff_not.mp ?_
  push Not
  exact ⟨fun h m k l hk hkl hl ↦
      (segmentCdfDeviation_le_maxSegmentDeviation x τ F_seg m hk hkl.le hl).trans h,
    maxSegmentDeviation_le_of_forall x τ F_seg hB⟩

end MaxSegmentDeviation

/-! ### 2. Multi-Segment Refinement Calculus and Master Risk Lower Bounds -/

section MasterRiskLowerBounds

private lemma downward_closed_iff_lt_card {L : ℕ} (P : Fin L → Prop) [DecidablePred P]
    (hdown : ∀ {i j : Fin L}, i ≤ j → P j → P i) (j : Fin L) :
    P j ↔ j.1 < (Finset.univ.filter P).card := by
  induction L with
  | zero => exact j.elim0
  | succ L ih =>
    by_cases h0 : P 0
    · let P' : Fin L → Prop := fun r ↦ P r.succ
      have hdown' : ∀ {i j : Fin L}, i ≤ j → P' j → P' i :=
        fun hij hp ↦ hdown (Fin.succ_le_succ_iff.mpr hij) hp
      have hset : Finset.univ.filter P =
          insert 0 ((Finset.univ.filter P').map ⟨Fin.succ, Fin.succ_injective L⟩) := by
        ext i
        exact Fin.cases (by simp [h0]) (fun r ↦ by simp [P', Fin.succ_ne_zero]) i
      have hcard : (Finset.univ.filter P).card = 1 + (Finset.univ.filter P').card := by
        rw [hset, Finset.card_insert_of_notMem (by simp [Fin.succ_ne_zero]), Finset.card_map]
        omega
      rw [hcard]
      refine Fin.cases (by simp [h0]) (fun r ↦ ?_) j
      rw [Fin.val_succ, show P r.succ = P' r from rfl, ih P' hdown' r]
      omega
    · have hemp : Finset.univ.filter P = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun i _ hi ↦ h0 (hdown (Fin.zero_le i) hi)
      rw [hemp, Finset.card_empty]
      exact ⟨fun hj ↦ absurd (hdown (Fin.zero_le j) hj) h0, fun hlt ↦ by omega⟩

private def spliceMid {L₁ L₂ : ℕ} (τ₁ : Fin L₁ → ℕ) (c : ℕ) (τ₂ : Fin L₂ → ℕ)
    (k : Fin (L₁ + 1 + L₂)) : ℕ :=
  if h1 : k.1 < L₁ then τ₁ ⟨k.1, h1⟩
  else if _ : k.1 = L₁ then c
  else τ₂ ⟨k.1 - (L₁ + 1), by omega⟩

private lemma extendSegmentEndpoints_spliceMid_left {L₁ L₂ : ℕ} (a b c : ℕ)
    (τ₁ : Fin L₁ → ℕ) (τ₂ : Fin L₂ → ℕ) {k : ℕ} (hk : k < L₁ + 1 + L₂ + 2)
    (hle : k ≤ L₁ + 1) :
    extendSegmentEndpoints a b (spliceMid τ₁ c τ₂) ⟨k, hk⟩ =
      extendSegmentEndpoints a c τ₁ ⟨k, by omega⟩ := by
  cases k with
  | zero => rfl
  | succ j =>
    rcases (Nat.le_of_succ_le_succ hle).eq_or_lt with hj | hlt
    · let p : Fin (L₁ + 1 + L₂) := ⟨L₁, by omega⟩
      have hp : (⟨j + 1, hk⟩ : Fin (L₁ + 1 + L₂ + 2)) = p.castSucc.succ :=
        Fin.ext (by dsimp [p]; omega)
      have hlast : (⟨j + 1, by omega⟩ : Fin (L₁ + 2)) = Fin.last (L₁ + 1) :=
        Fin.ext (by dsimp; omega)
      rw [hp, hlast, extendSegmentEndpoints_castSucc_succ, extendSegmentEndpoints_last]
      simp [spliceMid, p]
    · let p : Fin (L₁ + 1 + L₂) := ⟨j, by omega⟩
      let q : Fin L₁ := ⟨j, hlt⟩
      have hp : (⟨j + 1, hk⟩ : Fin (L₁ + 1 + L₂ + 2)) = p.castSucc.succ := Fin.ext rfl
      have hq : (⟨j + 1, by omega⟩ : Fin (L₁ + 2)) = q.castSucc.succ := Fin.ext rfl
      rw [hp, hq, extendSegmentEndpoints_castSucc_succ, extendSegmentEndpoints_castSucc_succ]
      simp [spliceMid, dite_eq_left hlt, p, q]

private lemma extendSegmentEndpoints_spliceMid_right {L₁ L₂ : ℕ} (a b c : ℕ)
    (τ₁ : Fin L₁ → ℕ) (τ₂ : Fin L₂ → ℕ) {k : ℕ} (hk : k < L₂ + 2) :
    extendSegmentEndpoints a b (spliceMid τ₁ c τ₂) ⟨L₁ + 1 + k, by omega⟩ =
      extendSegmentEndpoints c b τ₂ ⟨k, hk⟩ := by
  cases k with
  | zero =>
    let p : Fin (L₁ + 1 + L₂) := ⟨L₁, by omega⟩
    have hp : (⟨L₁ + 1 + 0, by omega⟩ : Fin (L₁ + 1 + L₂ + 2)) = p.castSucc.succ := Fin.ext rfl
    have h0 : (⟨0, hk⟩ : Fin (L₂ + 2)) = 0 := rfl
    rw [hp, h0, extendSegmentEndpoints_castSucc_succ, extendSegmentEndpoints_zero]
    simp [spliceMid, p]
  | succ j =>
    rcases (Nat.le_of_succ_le_succ (Nat.lt_succ_iff.mp hk)).eq_or_lt with hj | hlt
    · subst hj
      have hl1 : (⟨L₁ + 1 + (j + 1), by omega⟩ : Fin (L₁ + 1 + j + 2)) =
          Fin.last (L₁ + 1 + j + 1) := Fin.ext (by dsimp; omega)
      have hl2 : (⟨j + 1, hk⟩ : Fin (j + 2)) = Fin.last (j + 1) := Fin.ext rfl
      rw [hl1, hl2, extendSegmentEndpoints_last, extendSegmentEndpoints_last]
    · let p : Fin (L₁ + 1 + L₂) := ⟨L₁ + 1 + j, by omega⟩
      let q : Fin L₂ := ⟨j, hlt⟩
      have hp : (⟨L₁ + 1 + (j + 1), by omega⟩ : Fin (L₁ + 1 + L₂ + 2)) = p.castSucc.succ :=
        Fin.ext (by dsimp [p]; omega)
      have hq : (⟨j + 1, hk⟩ : Fin (L₂ + 2)) = q.castSucc.succ := Fin.ext rfl
      have hn1 : ¬ p.1 < L₁ := by dsimp [p]; omega
      have hn2 : ¬ p.1 = L₁ := by dsimp [p]; omega
      rw [hp, hq, extendSegmentEndpoints_castSucc_succ, extendSegmentEndpoints_castSucc_succ]
      dsimp [spliceMid]
      rw [dite_eq_right hn1, dite_eq_right hn2]
      exact congrArg τ₂ (Fin.ext (by dsimp [p, q]; omega))

private lemma betweenClusterVar_extendSegmentEndpoints_spliceMid {n L₁ L₂ : ℕ} (x : Fin n → ℝ)
    (a b c : ℕ) (τ₁ : Fin L₁ → ℕ) (τ₂ : Fin L₂ → ℕ) :
    betweenClusterVar x (extendSegmentEndpoints a b (spliceMid τ₁ c τ₂)) =
      betweenClusterVar x (extendSegmentEndpoints a c τ₁) +
        betweenClusterVar x (extendSegmentEndpoints c b τ₂) := by
  let E_all := extendSegmentEndpoints a b (spliceMid τ₁ c τ₂)
  let E₁ := extendSegmentEndpoints a c τ₁
  let E₂ := extendSegmentEndpoints c b τ₂
  let f_all : ℕ → ℝ := fun k ↦
    if hk : k < L₁ + 1 + L₂ + 1 then
      singleSegmentVar x (E_all ⟨k, by omega⟩) (E_all ⟨k + 1, by omega⟩) else 0
  let f₁ : ℕ → ℝ := fun k ↦
    if hk : k < L₁ + 1 then singleSegmentVar x (E₁ ⟨k, by omega⟩) (E₁ ⟨k + 1, by omega⟩) else 0
  let f₂ : ℕ → ℝ := fun k ↦
    if hk : k < L₂ + 1 then singleSegmentVar x (E₂ ⟨k, by omega⟩) (E₂ ⟨k + 1, by omega⟩) else 0
  have hall : betweenClusterVar x E_all =
      (∑ k ∈ Finset.range (L₁ + 1), f_all k) +
        ∑ r ∈ Finset.range (L₂ + 1), f_all (L₁ + 1 + r) := by
    have h1 : betweenClusterVar x E_all = ∑ k ∈ Finset.range (L₁ + 1 + L₂ + 1), f_all k := by
      rw [betweenClusterVar_def, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [f_all]
      rw [dite_eq_left j.2]
      rfl
    rw [h1, show L₁ + 1 + L₂ + 1 = (L₁ + 1) + (L₂ + 1) by omega, Finset.sum_range_add]
  have h1 : betweenClusterVar x E₁ = ∑ k ∈ Finset.range (L₁ + 1), f₁ k := by
    rw [betweenClusterVar_def, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ by dsimp [f₁]; rw [dite_eq_left j.2]; rfl
  have h2 : betweenClusterVar x E₂ = ∑ r ∈ Finset.range (L₂ + 1), f₂ r := by
    rw [betweenClusterVar_def, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ by dsimp [f₂]; rw [dite_eq_left j.2]; rfl
  rw [hall, h1, h2]
  congr 1
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    dsimp [f_all, f₁, E_all, E₁]
    rw [dite_eq_left (by omega), dite_eq_left hk,
      extendSegmentEndpoints_spliceMid_left a b c τ₁ τ₂ (by omega) (by omega),
      extendSegmentEndpoints_spliceMid_left a b c τ₁ τ₂ (by omega) (by omega)]
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    dsimp [f_all, f₂, E_all, E₂]
    rw [dite_eq_left (by omega), dite_eq_left hr,
      extendSegmentEndpoints_spliceMid_right a b c τ₁ τ₂ (by omega),
      show (⟨L₁ + 1 + r + 1, by omega⟩ : Fin (L₁ + 1 + L₂ + 2)) =
          ⟨L₁ + 1 + (r + 1), by omega⟩ from Fin.ext (by dsimp; omega),
      extendSegmentEndpoints_spliceMid_right a b c τ₁ τ₂ (by omega)]

private lemma extendSegmentEndpoints_tail_succ {M : ℕ} (a b : ℕ) (τ_base : Fin (M + 1) → ℕ)
    (r : Fin (M + 2)) :
    extendSegmentEndpoints (τ_base 0) b (Fin.tail τ_base) r =
      extendSegmentEndpoints a b τ_base r.succ := by
  cases r using Fin.cases with
  | zero =>
    have h1 : (0 : Fin (M + 2)).succ = (0 : Fin (M + 1)).castSucc.succ := rfl
    rw [extendSegmentEndpoints_zero, h1, extendSegmentEndpoints_castSucc_succ]
  | succ q =>
    cases q using Fin.lastCases with
    | last =>
      have hl1 : (Fin.last M).succ = Fin.last (M + 1) := Fin.ext (by simp)
      have hl2 : (Fin.last (M + 1)).succ = Fin.last (M + 2) := Fin.ext (by simp)
      rw [hl1, hl2, extendSegmentEndpoints_last, extendSegmentEndpoints_last]
    | cast u =>
      have hu : u.castSucc.succ.succ = u.succ.castSucc.succ := rfl
      rw [extendSegmentEndpoints_castSucc_succ, hu, extendSegmentEndpoints_castSucc_succ]
      rfl

private lemma betweenClusterVar_extendSegmentEndpoints_cons {n M : ℕ} (x : Fin n → ℝ)
    (a b : ℕ) (τ_base : Fin (M + 1) → ℕ) :
    betweenClusterVar x (extendSegmentEndpoints a b τ_base) =
      singleSegmentVar x a (τ_base 0) +
        betweenClusterVar x (extendSegmentEndpoints (τ_base 0) b (Fin.tail τ_base)) := by
  rw [betweenClusterVar_def, betweenClusterVar_def, Fin.sum_univ_succ]
  congr 1
  · have h0 : (0 : Fin (M + 2)).castSucc = 0 := rfl
    have h1 : (0 : Fin (M + 2)).succ = (0 : Fin (M + 1)).castSucc.succ := rfl
    rw [h0, h1, extendSegmentEndpoints_zero, extendSegmentEndpoints_castSucc_succ]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcs : j.succ.castSucc = j.castSucc.succ := rfl
    rw [hcs, extendSegmentEndpoints_tail_succ, extendSegmentEndpoints_tail_succ]

private lemma betweenClusterVar_congr_fin {n M₁ M₂ : ℕ} (x : Fin n → ℝ) (hM : M₁ = M₂)
    (a b : ℕ) (τ₁ : Fin M₁ → ℕ) (τ₂ : Fin M₂ → ℕ)
    (hτ : ∀ k : ℕ, (hk₁ : k < M₁) → τ₁ ⟨k, hk₁⟩ = τ₂ ⟨k, hM ▸ hk₁⟩) :
    betweenClusterVar x (extendSegmentEndpoints a b τ₁) =
      betweenClusterVar x (extendSegmentEndpoints a b τ₂) := by
  subst hM
  have heq : τ₁ = τ₂ := funext fun i ↦ hτ i.1 i.2
  rw [heq]

private def spliceStepEquiv {M L L₁ L₂ : ℕ} (hL : L₁ + L₂ = L)
    (e_mr : Fin (M + L₂) ≃ Fin (M + L₂)) :
    Fin ((M + 1) + L) ≃ Fin ((M + 1) + L) where
  toFun k :=
    if _ : k.1 < L₁ then ⟨(M + 1) + k.1, by omega⟩
    else if _ : k.1 = L₁ then ⟨0, by omega⟩
    else if _ : (e_mr ⟨k.1 - (L₁ + 1), by omega⟩).1 < M then
      ⟨(e_mr ⟨k.1 - (L₁ + 1), by omega⟩).1 + 1, by omega⟩
    else ⟨(M + 1) + L₁ + ((e_mr ⟨k.1 - (L₁ + 1), by omega⟩).1 - M), by omega⟩
  invFun idx :=
    if _ : idx.1 = 0 then ⟨L₁, by omega⟩
    else if _ : idx.1 < M + 1 then
      ⟨L₁ + 1 + (e_mr.symm ⟨idx.1 - 1, by omega⟩).1, by omega⟩
    else if _ : idx.1 < (M + 1) + L₁ then ⟨idx.1 - (M + 1), by omega⟩
    else ⟨L₁ + 1 + (e_mr.symm ⟨M + (idx.1 - ((M + 1) + L₁)), by omega⟩).1, by omega⟩
  left_inv k := by
    dsimp only
    by_cases hk1 : k.1 < L₁
    · rw [dite_eq_left hk1]
      ext; dsimp only; split_ifs <;> (dsimp only; omega)
    · by_cases hk2 : k.1 = L₁
      · rw [dite_eq_right hk1, dite_eq_left hk2]
        ext; dsimp only; split_ifs <;> (dsimp only; omega)
      · rw [dite_eq_right hk1, dite_eq_right hk2]
        by_cases hr : (e_mr ⟨k.1 - (L₁ + 1), by omega⟩).1 < M
        · rw [dite_eq_left hr]
          have hn0 : ¬ ((⟨(e_mr ⟨k.1 - (L₁ + 1), by omega⟩).1 + 1, by omega⟩ :
              Fin ((M + 1) + L)).1 = 0) := by dsimp; omega
          have hym : (⟨(e_mr ⟨k.1 - (L₁ + 1), by omega⟩).1 + 1, by omega⟩ :
              Fin ((M + 1) + L)).1 < M + 1 := by dsimp; omega
          rw [dite_eq_right hn0, dite_eq_left hym]
          ext; dsimp only
          let q : Fin (M + L₂) := ⟨k.1 - (L₁ + 1), by omega⟩
          have hmk : (⟨(e_mr q).1 + 1 - 1, by omega⟩ : Fin (M + L₂)) = e_mr q :=
            Fin.ext rfl
          change L₁ + 1 + (e_mr.symm ⟨(e_mr q).1 + 1 - 1, _⟩).1 = k.1
          rw [hmk, e_mr.symm_apply_apply]
          dsimp [q]
          omega
        · rw [dite_eq_right hr]
          have hn0 : ¬ ((⟨(M + 1) + L₁ + ((e_mr ⟨k.1 - (L₁ + 1), by omega⟩).1 - M),
              by omega⟩ : Fin ((M + 1) + L)).1 = 0) := by dsimp; omega
          have hnm : ¬ ((⟨(M + 1) + L₁ + ((e_mr ⟨k.1 - (L₁ + 1), by omega⟩).1 - M),
              by omega⟩ : Fin ((M + 1) + L)).1 < M + 1) := by dsimp; omega
          have hnl : ¬ ((⟨(M + 1) + L₁ + ((e_mr ⟨k.1 - (L₁ + 1), by omega⟩).1 - M),
              by omega⟩ : Fin ((M + 1) + L)).1 < (M + 1) + L₁) := by dsimp; omega
          rw [dite_eq_right hn0, dite_eq_right hnm, dite_eq_right hnl]
          ext; dsimp only
          let q : Fin (M + L₂) := ⟨k.1 - (L₁ + 1), by omega⟩
          have hmk : (⟨M + ((M + 1) + L₁ + ((e_mr q).1 - M) - ((M + 1) + L₁)),
              by omega⟩ : Fin (M + L₂)) = e_mr q := Fin.ext (by dsimp [q]; omega)
          change L₁ + 1 + (e_mr.symm ⟨M + ((M + 1) + L₁ + ((e_mr q).1 - M) -
              ((M + 1) + L₁)), _⟩).1 = k.1
          rw [hmk, e_mr.symm_apply_apply]
          dsimp [q]
          omega
  right_inv idx := by
    dsimp only
    by_cases hz : idx.1 = 0
    · rw [dite_eq_left hz]
      ext; dsimp only; split_ifs <;> (dsimp only; omega)
    · by_cases hm_idx : idx.1 < M + 1
      · rw [dite_eq_right hz, dite_eq_left hm_idx]
        let r0 : Fin (M + L₂) := ⟨idx.1 - 1, by omega⟩
        have hn1 : ¬ ((⟨L₁ + 1 + (e_mr.symm r0).1, by omega⟩ :
            Fin ((M + 1) + L)).1 < L₁) := by dsimp; omega
        have hn2 : ¬ ((⟨L₁ + 1 + (e_mr.symm r0).1, by omega⟩ :
            Fin ((M + 1) + L)).1 = L₁) := by dsimp; omega
        rw [dite_eq_right hn1, dite_eq_right hn2]
        have hmk : (⟨(⟨L₁ + 1 + (e_mr.symm r0).1, by omega⟩ : Fin ((M + 1) + L)).1 -
            (L₁ + 1), by omega⟩ : Fin (M + L₂)) = e_mr.symm r0 :=
          Fin.ext (by dsimp; omega)
        have happ : e_mr (e_mr.symm r0) = r0 := e_mr.apply_symm_apply r0
        have hr0 : (e_mr ⟨(⟨L₁ + 1 + (e_mr.symm r0).1, by omega⟩ :
            Fin ((M + 1) + L)).1 - (L₁ + 1), by omega⟩).1 < M := by
          rw [hmk, happ]; dsimp [r0]; omega
        rw [dite_eq_left hr0]
        ext; dsimp only
        rw [hmk, happ]; dsimp [r0]; omega
      · by_cases hl_idx : idx.1 < (M + 1) + L₁
        · rw [dite_eq_right hz, dite_eq_right hm_idx, dite_eq_left hl_idx]
          ext; dsimp only; split_ifs <;> (dsimp only; omega)
        · rw [dite_eq_right hz, dite_eq_right hm_idx, dite_eq_right hl_idx]
          let r1 : Fin (M + L₂) := ⟨M + (idx.1 - ((M + 1) + L₁)), by omega⟩
          have hn1 : ¬ ((⟨L₁ + 1 + (e_mr.symm r1).1, by omega⟩ :
              Fin ((M + 1) + L)).1 < L₁) := by dsimp; omega
          have hn2 : ¬ ((⟨L₁ + 1 + (e_mr.symm r1).1, by omega⟩ :
              Fin ((M + 1) + L)).1 = L₁) := by dsimp; omega
          rw [dite_eq_right hn1, dite_eq_right hn2]
          have hmk : (⟨(⟨L₁ + 1 + (e_mr.symm r1).1, by omega⟩ : Fin ((M + 1) + L)).1 -
              (L₁ + 1), by omega⟩ : Fin (M + L₂)) = e_mr.symm r1 :=
            Fin.ext (by dsimp; omega)
          have happ : e_mr (e_mr.symm r1) = r1 := e_mr.apply_symm_apply r1
          have hr1 : ¬ ((e_mr ⟨(⟨L₁ + 1 + (e_mr.symm r1).1, by omega⟩ :
              Fin ((M + 1) + L)).1 - (L₁ + 1), by omega⟩).1 < M) := by
            rw [hmk, happ]; dsimp [r1]; omega
          rw [dite_eq_right hr1]
          ext; dsimp only
          rw [hmk, happ]; dsimp [r1]; omega

private lemma spliceStepEquiv_apply {M L L₁ L₂ : ℕ} (hL : L₁ + L₂ = L)
    (e_mr : Fin (M + L₂) ≃ Fin (M + L₂)) (k : Fin ((M + 1) + L)) :
    spliceStepEquiv hL e_mr k =
      if _ : k.1 < L₁ then ⟨(M + 1) + k.1, by omega⟩
      else if _ : k.1 = L₁ then ⟨0, by omega⟩
      else if _ : (e_mr ⟨k.1 - (L₁ + 1), by omega⟩).1 < M then
        ⟨(e_mr ⟨k.1 - (L₁ + 1), by omega⟩).1 + 1, by omega⟩
      else ⟨(M + 1) + L₁ + ((e_mr ⟨k.1 - (L₁ + 1), by omega⟩).1 - M), by omega⟩ :=
  rfl

private lemma exists_merged_refinement_bound {n M L : ℕ} (x : Fin n → ℝ)
    (a b : ℕ) (hab : a ≤ b)
    {τ_base : Fin M → ℕ} (hbase_mono : Monotone τ_base)
    (hbase_mem : ∀ i, a ≤ τ_base i ∧ τ_base i ≤ b)
    {τ' : Fin L → ℕ} (hmono' : Monotone τ')
    (hmem' : ∀ j, a ≤ τ' j ∧ τ' j ≤ b)
    (G : Fin (M + 1) → ℝ → ℝ) {D : ℝ}
    (S : Finset (Fin (M + 1)))
    (hno_pts : ∀ m : Fin (M + 1), m ∉ S →
      ∀ j : Fin L,
        ¬ (extendSegmentEndpoints a b τ_base m.castSucc ≤ τ' j ∧
           τ' j ≤ extendSegmentEndpoints a b τ_base m.succ))
    (hdev : ∀ m ∈ S, ∀ k l : ℕ,
      extendSegmentEndpoints a b τ_base m.castSucc ≤ k → k ≤ l →
        l ≤ extendSegmentEndpoints a b τ_base m.succ →
        segmentCdfDeviation x (G m) k l ≤ D) :
    ∃ (τ_merged : Fin (M + L) → ℕ) (e : Fin (M + L) ≃ Fin (M + L)),
      Monotone τ_merged ∧
      (∀ k, a ≤ τ_merged k ∧ τ_merged k ≤ b) ∧
      (Fin.append τ_base τ') ∘ e = τ_merged ∧
      -((S.card + L : ℕ) : ℝ) * D ≤
        betweenClusterVar x (extendSegmentEndpoints a b τ_merged) -
          betweenClusterVar x (extendSegmentEndpoints a b τ_base) := by
  induction M generalizing a L with
  | zero =>
    let e0 : Fin (0 + L) ≃ Fin L := finCongr (Nat.zero_add L)
    let τ_merged : Fin (0 + L) → ℕ := τ' ∘ e0
    have hm_mono : Monotone τ_merged := fun i j hij ↦ hmono' (Fin.le_def.mpr (Fin.le_def.mp hij))
    have hm_mem : ∀ k, a ≤ τ_merged k ∧ τ_merged k ≤ b := fun k ↦ hmem' (e0 k)
    have hcomp : (Fin.append τ_base τ') ∘ Equiv.refl (Fin (0 + L)) = τ_merged := by
      ext k
      have hk : k = Fin.natAdd 0 (e0 k) := Fin.ext (by simp [e0])
      calc Fin.append τ_base τ' k
          = Fin.append τ_base τ' (Fin.natAdd 0 (e0 k)) := congrArg (Fin.append τ_base τ') hk
        _ = τ' (e0 k) := Fin.append_right τ_base τ' (e0 k)
    refine ⟨τ_merged, Equiv.refl _, hm_mono, hm_mem, hcomp, ?_⟩
    have hbase_var : betweenClusterVar x (extendSegmentEndpoints a b τ_base) =
        singleSegmentVar x a b := by
      rw [betweenClusterVar_def, Fin.sum_univ_one]
      have h0 : (0 : Fin 1).castSucc = 0 := rfl
      have h1 : (0 : Fin 1).succ = Fin.last 1 := rfl
      rw [h0, h1, extendSegmentEndpoints_zero, extendSegmentEndpoints_last]
    rw [hbase_var, betweenClusterVar_congr_fin x (Nat.zero_add L) a b τ_merged τ' (fun _ _ ↦ rfl)]
    by_cases h0S : (0 : Fin (0 + 1)) ∈ S
    · have hcard : S.card = 1 := by
        have hS_eq : S = Finset.univ := by
          ext m
          have hm0 : m = 0 := Fin.ext (by omega)
          subst hm0
          simp [h0S]
        rw [hS_eq]; simp
      let t_seg := extendSegmentEndpoints a b τ'
      have ht_mono : Monotone t_seg := monotone_extendSegmentEndpoints hab hmono' hmem'
      have hdrop := singleSegmentVar_sub_betweenClusterVar_le_sum_deviation x (G 0) ht_mono
        (extendSegmentEndpoints_zero a b τ') (extendSegmentEndpoints_last a b τ')
      have hsum_le : ∑ j : Fin (L + 1), segmentCdfDeviation x (G 0) (t_seg j.castSucc)
          (t_seg j.succ) ≤ ((L + 1 : ℕ) : ℝ) * D := by
        calc ∑ j : Fin (L + 1), segmentCdfDeviation x (G 0) (t_seg j.castSucc) (t_seg j.succ)
            ≤ ∑ _j : Fin (L + 1), D := Finset.sum_le_sum fun j _ ↦
              hdev 0 h0S _ _ (by simpa [t_seg] using ht_mono (Fin.zero_le j.castSucc))
                (ht_mono j.castSucc_le_succ) (by
                  have hl : (0 : Fin 1).succ = Fin.last 1 := rfl
                  rw [hl, extendSegmentEndpoints_last]
                  simpa [t_seg] using ht_mono (Fin.le_last j.succ))
          _ = ((L + 1 : ℕ) : ℝ) * D := by simp
      rw [hcard, show ((1 + L : ℕ) : ℝ) = ((L + 1 : ℕ) : ℝ) by push_cast; ring]
      linarith
    · have hS_emp : S = ∅ := by
        ext m
        have hm0 : m = 0 := Fin.ext (by omega)
        subst hm0
        simp [h0S]
      have hL0 : L = 0 := by
        by_contra hL
        let j0 : Fin L := ⟨0, Nat.pos_of_ne_zero hL⟩
        have h00 : (0 : Fin 1).castSucc = 0 := rfl
        have hl : (0 : Fin 1).succ = Fin.last 1 := rfl
        have hcontra := hno_pts 0 h0S j0
        rw [h00, hl, extendSegmentEndpoints_zero, extendSegmentEndpoints_last] at hcontra
        exact hcontra (hmem' j0)
      subst hL0
      have hemp_var : betweenClusterVar x (extendSegmentEndpoints a b τ') =
          singleSegmentVar x a b := by
        rw [betweenClusterVar_def, Fin.sum_univ_one]
        have h0 : (0 : Fin 1).castSucc = 0 := rfl
        have h1 : (0 : Fin 1).succ = Fin.last 1 := rfl
        rw [h0, h1, extendSegmentEndpoints_zero, extendSegmentEndpoints_last]
      rw [hS_emp, Finset.card_empty, hemp_var]
      simp
  | succ M ih =>
    let c : ℕ := τ_base 0
    have hac : a ≤ c := (hbase_mem 0).1
    have hcb : c ≤ b := (hbase_mem 0).2
    have htail_mono : Monotone (Fin.tail τ_base) :=
      fun i j hij ↦ hbase_mono (Fin.succ_le_succ_iff.mpr hij)
    have htail_mem : ∀ i : Fin M, c ≤ Fin.tail τ_base i ∧ Fin.tail τ_base i ≤ b :=
      fun i ↦ ⟨hbase_mono (Fin.zero_le i.succ), (hbase_mem i.succ).2⟩
    let P : Fin L → Prop := fun j ↦ τ' j ≤ c
    have hdown : ∀ {i j : Fin L}, i ≤ j → P j → P i := fun hij hp ↦ (hmono' hij).trans hp
    let L₁ : ℕ := (Finset.univ.filter P).card
    have hL₁_le : L₁ ≤ L := by simpa using Finset.card_filter_le (Finset.univ : Finset (Fin L)) P
    let L₂ : ℕ := L - L₁
    have hL_sum : L₁ + L₂ = L := Nat.add_sub_of_le hL₁_le
    have hP_iff : ∀ j : Fin L, τ' j ≤ c ↔ j.1 < L₁ := downward_closed_iff_lt_card P hdown
    let τ'_left : Fin L₁ → ℕ := fun i ↦ τ' ⟨i.1, by omega⟩
    let τ'_right : Fin L₂ → ℕ := fun i ↦ τ' ⟨L₁ + i.1, by omega⟩
    have hleft_mono : Monotone τ'_left :=
      fun i j hij ↦ hmono' (Fin.le_def.mpr (Fin.le_def.mp hij))
    have hleft_mem : ∀ i : Fin L₁, a ≤ τ'_left i ∧ τ'_left i ≤ c :=
      fun i ↦ ⟨(hmem' ⟨i.1, by omega⟩).1, (hP_iff ⟨i.1, by omega⟩).mpr i.2⟩
    have hright_mono : Monotone τ'_right :=
      fun i j hij ↦ hmono' (Fin.le_def.mpr (Nat.add_le_add_left (Fin.le_def.mp hij) L₁))
    have hright_mem : ∀ i : Fin L₂, c ≤ τ'_right i ∧ τ'_right i ≤ b := fun i ↦ by
      refine ⟨?_, (hmem' ⟨L₁ + i.1, by omega⟩).2⟩
      have hnot : ¬ (τ' ⟨L₁ + i.1, by omega⟩ ≤ c) := by rw [hP_iff]; dsimp; omega
      dsimp [τ'_right]
      omega
    let S_right : Finset (Fin (M + 1)) := Finset.univ.filter fun m' ↦ m'.succ ∈ S
    let G_right : Fin (M + 1) → ℝ → ℝ := fun m' ↦ G m'.succ
    have hno_right : ∀ m' : Fin (M + 1), m' ∉ S_right →
        ∀ j : Fin L₂,
          ¬ (extendSegmentEndpoints c b (Fin.tail τ_base) m'.castSucc ≤ τ'_right j ∧
             τ'_right j ≤ extendSegmentEndpoints c b (Fin.tail τ_base) m'.succ) := by
      intro m' hm' j
      have hm'_not : m'.succ ∉ S := by simpa [S_right] using hm'
      have hcs : m'.castSucc.succ = m'.succ.castSucc := rfl
      rw [extendSegmentEndpoints_tail_succ a, extendSegmentEndpoints_tail_succ a, hcs]
      exact hno_pts m'.succ hm'_not ⟨L₁ + j.1, by omega⟩
    have hdev_right : ∀ m' ∈ S_right, ∀ k l : ℕ,
        extendSegmentEndpoints c b (Fin.tail τ_base) m'.castSucc ≤ k → k ≤ l →
          l ≤ extendSegmentEndpoints c b (Fin.tail τ_base) m'.succ →
          segmentCdfDeviation x (G_right m') k l ≤ D := by
      intro m' hm' k l hk hkl hl
      have hm'_in : m'.succ ∈ S := (Finset.mem_filter.mp hm').2
      have hcs : m'.castSucc.succ = m'.succ.castSucc := rfl
      rw [extendSegmentEndpoints_tail_succ a, hcs] at hk
      rw [extendSegmentEndpoints_tail_succ a] at hl
      exact hdev m'.succ hm'_in k l hk hkl hl
    obtain ⟨τ_mr, e_mr, hmr_mono, hmr_mem, hmr_comp, hmr_bnd⟩ :=
      ih c hcb htail_mono htail_mem hright_mono hright_mem G_right S_right hno_right hdev_right
    have hlen_merged : L₁ + 1 + (M + L₂) = (M + 1) + L := by omega
    let τ_spliced : Fin (L₁ + 1 + (M + L₂)) → ℕ := spliceMid τ'_left c τ_mr
    let τ_merged : Fin ((M + 1) + L) → ℕ := τ_spliced ∘ finCongr hlen_merged.symm
    have hm_mono : Monotone τ_merged := by
      intro i j hij
      have hij_val : i.1 ≤ j.1 := Fin.le_def.mp hij
      simp only [τ_merged, Function.comp_apply, finCongr_apply, Fin.val_cast, τ_spliced,
        spliceMid]
      split_ifs with hi1 hj1 hj2 hi2 hj1' hj2' hj1'' hj2''
      · exact hleft_mono (Fin.le_def.mpr hij_val)
      · exact (hleft_mem ⟨i.1, hi1⟩).2
      · exact (hleft_mem ⟨i.1, hi1⟩).2.trans (hmr_mem ⟨j.1 - (L₁ + 1), by omega⟩).1
      · omega
      · exact le_rfl
      · exact (hmr_mem ⟨j.1 - (L₁ + 1), by omega⟩).1
      · omega
      · omega
      · exact hmr_mono (Fin.le_def.mpr (by dsimp; omega))
    have hm_mem : ∀ k : Fin ((M + 1) + L), a ≤ τ_merged k ∧ τ_merged k ≤ b := by
      intro k
      simp only [τ_merged, Function.comp_apply, finCongr_apply, Fin.val_cast, τ_spliced,
        spliceMid]
      split_ifs with hk1
      · exact ⟨(hleft_mem ⟨k.1, hk1⟩).1, (hleft_mem ⟨k.1, hk1⟩).2.trans hcb⟩
      · exact ⟨hac, hcb⟩
      · exact ⟨hac.trans (hmr_mem ⟨k.1 - (L₁ + 1), by omega⟩).1,
          (hmr_mem ⟨k.1 - (L₁ + 1), by omega⟩).2⟩
    let e_step := spliceStepEquiv hL_sum e_mr
    have hcomp_step : (Fin.append τ_base τ') ∘ e_step = τ_merged := by
      ext k
      simp only [Function.comp_apply, τ_merged, finCongr_apply, Fin.val_cast, τ_spliced, spliceMid]
      by_cases hk1 : k.1 < L₁
      · have he : e_step k = Fin.natAdd (M + 1) ⟨k.1, by omega⟩ := by
          dsimp only [e_step]; rw [spliceStepEquiv_apply, dite_eq_left hk1]; rfl
        rw [he, Fin.append_right, dite_eq_left hk1]
      · by_cases hk2 : k.1 = L₁
        · have he : e_step k = Fin.castAdd L (0 : Fin (M + 1)) := by
            dsimp only [e_step]
            rw [spliceStepEquiv_apply, dite_eq_right hk1, dite_eq_left hk2]; rfl
          rw [he, Fin.append_left, dite_eq_right hk1, dite_eq_left hk2]
        · rw [dite_eq_right hk1, dite_eq_right hk2]
          let q : Fin (M + L₂) := ⟨k.1 - (L₁ + 1), by omega⟩
          have hmr_q : Fin.append (Fin.tail τ_base) τ'_right (e_mr q) = τ_mr q :=
            congrFun hmr_comp q
          by_cases hr : (e_mr q).1 < M
          · have he : e_step k = Fin.castAdd L (⟨(e_mr q).1, hr⟩ : Fin M).succ := by
              dsimp only [e_step]
              rw [spliceStepEquiv_apply, dite_eq_right hk1, dite_eq_right hk2, dite_eq_left hr]
              rfl
            have he_mr : e_mr q = Fin.castAdd L₂ ⟨(e_mr q).1, hr⟩ := Fin.ext rfl
            rw [he_mr, Fin.append_left] at hmr_q
            rw [he, Fin.append_left]
            exact hmr_q
          · have he : e_step k =
                Fin.natAdd (M + 1) ⟨L₁ + ((e_mr q).1 - M), by omega⟩ := by
              dsimp only [e_step]
              rw [spliceStepEquiv_apply, dite_eq_right hk1, dite_eq_right hk2, dite_eq_right hr]
              exact Fin.ext (by dsimp [q]; omega)
            have he_mr : e_mr q = Fin.natAdd M ⟨(e_mr q).1 - M, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [he_mr, Fin.append_right] at hmr_q
            rw [he, Fin.append_right]
            exact hmr_q
    refine ⟨τ_merged, e_step, hm_mono, hm_mem, hcomp_step, ?_⟩
    rw [betweenClusterVar_congr_fin x hlen_merged.symm a b τ_merged τ_spliced (fun _ _ ↦ rfl),
      betweenClusterVar_extendSegmentEndpoints_spliceMid,
      betweenClusterVar_extendSegmentEndpoints_cons]
    have hcard_S : S.card = (if (0 : Fin (M + 2)) ∈ S then 1 else 0) + S_right.card := by
      have hmap : S.erase 0 = S_right.map ⟨Fin.succ, Fin.succ_injective (M + 1)⟩ := by
        ext m
        exact Fin.cases (by simp [Fin.succ_ne_zero])
          (fun m' ↦ by simp [S_right, Fin.succ_ne_zero]) m
      have herase : (S.erase 0).card = S_right.card := by rw [hmap, Finset.card_map]
      by_cases h0S : (0 : Fin (M + 2)) ∈ S
      · rw [ite_eq_left h0S, ← herase]
        have hadd := Finset.card_erase_add_one h0S
        omega
      · rw [ite_eq_right h0S, zero_add, ← herase, Finset.erase_eq_of_notMem h0S]
    by_cases h0S : (0 : Fin (M + 2)) ∈ S
    · let t_left := extendSegmentEndpoints a c τ'_left
      have ht_left : Monotone t_left := monotone_extendSegmentEndpoints hac hleft_mono hleft_mem
      have hdrop_left := singleSegmentVar_sub_betweenClusterVar_le_sum_deviation x (G 0) ht_left
        (extendSegmentEndpoints_zero a c τ'_left) (extendSegmentEndpoints_last a c τ'_left)
      have hsum_left : ∑ j : Fin (L₁ + 1), segmentCdfDeviation x (G 0) (t_left j.castSucc)
          (t_left j.succ) ≤ ((L₁ + 1 : ℕ) : ℝ) * D := by
        calc ∑ j : Fin (L₁ + 1), segmentCdfDeviation x (G 0) (t_left j.castSucc) (t_left j.succ)
            ≤ ∑ _j : Fin (L₁ + 1), D := Finset.sum_le_sum fun j _ ↦
              hdev 0 h0S _ _ (by simpa [t_left] using ht_left (Fin.zero_le j.castSucc))
                (ht_left j.castSucc_le_succ) (by
                  have h01 : (0 : Fin (M + 2)).succ = (0 : Fin (M + 1)).castSucc.succ := rfl
                  rw [h01, extendSegmentEndpoints_castSucc_succ]
                  simpa [t_left] using ht_left (Fin.le_last j.succ))
          _ = ((L₁ + 1 : ℕ) : ℝ) * D := by simp
      have hcoef : ((S.card + L : ℕ) : ℝ) =
          ((L₁ + 1 : ℕ) : ℝ) + ((S_right.card + L₂ : ℕ) : ℝ) := by
        rw [hcard_S, ite_eq_left h0S]
        have hnat : 1 + S_right.card + L = (L₁ + 1) + (S_right.card + L₂) := by omega
        exact_mod_cast hnat
      rw [hcoef]
      linarith
    · have hL₁_zero : L₁ = 0 := by
        have hemp : Finset.univ.filter P = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro j _ hj
          have h00 : (0 : Fin (M + 2)).castSucc = 0 := rfl
          have h01 : (0 : Fin (M + 2)).succ = (0 : Fin (M + 1)).castSucc.succ := rfl
          have hnot := hno_pts 0 h0S j
          rw [h00, extendSegmentEndpoints_zero, h01, extendSegmentEndpoints_castSucc_succ] at hnot
          exact hnot ⟨(hmem' j).1, hj⟩
        exact congrArg Finset.card hemp
      have hleft_eq : betweenClusterVar x (extendSegmentEndpoints a c τ'_left) =
          singleSegmentVar x a c := by
        let τ_emp : Fin 0 → ℕ := Fin.elim0
        rw [betweenClusterVar_congr_fin x hL₁_zero a c τ'_left τ_emp
            (fun k hk ↦ absurd (hL₁_zero ▸ hk) (Nat.not_lt_zero k)),
          betweenClusterVar_def, Fin.sum_univ_one]
        have h0 : (0 : Fin 1).castSucc = 0 := rfl
        have h1 : (0 : Fin 1).succ = Fin.last 1 := rfl
        rw [h0, h1, extendSegmentEndpoints_zero, extendSegmentEndpoints_last]
      have hcoef : ((S.card + L : ℕ) : ℝ) = ((S_right.card + L₂ : ℕ) : ℝ) := by
        rw [hcard_S, ite_eq_right h0S, zero_add]
        have hnat : S_right.card + L = S_right.card + L₂ := by omega
        exact_mod_cast hnat
      rw [hleft_eq, hcoef]
      linarith

/-- Master deterministic risk lower bound for arbitrary monotone candidate change-point tuples:
for `τ : Fin K → ℕ` and `τ' : Fin L → ℕ` monotone and bounded by `n`,
`clusterVarRisk x τ' - clusterVarRisk x τ ≥ -(K + L + 1) * maxSegmentDeviation x τ F_seg`. -/
theorem clusterVarRisk_sub_ge_neg_mul_maxSegmentDeviation {n K L : ℕ} (x : Fin n → ℝ)
    (F_seg : Fin (K + 1) → ℝ → ℝ) {τ : Fin K → ℕ} (hτ_mono : Monotone τ)
    (hτ_bnd : ∀ i, τ i ≤ n) {τ' : Fin L → ℕ} (hτ'_mono : Monotone τ')
    (hτ'_bnd : ∀ j, τ' j ≤ n) :
    -((K + L + 1 : ℕ) : ℝ) * maxSegmentDeviation x τ F_seg ≤
      clusterVarRisk x τ' - clusterVarRisk x τ := by
  obtain ⟨τ_merged, e, hm_mono, _, hcomp, hbnd⟩ :=
    exists_merged_refinement_bound x 0 n (Nat.zero_le n) hτ_mono
      (fun i ↦ ⟨Nat.zero_le _, hτ_bnd i⟩) hτ'_mono (fun j ↦ ⟨Nat.zero_le _, hτ'_bnd j⟩) F_seg
      Finset.univ (fun m hm ↦ absurd (Finset.mem_univ m) hm)
      (fun m _ k l hk hkl hl ↦ segmentCdfDeviation_le_maxSegmentDeviation x τ F_seg m hk hkl hl)
  have hcard : (Finset.univ : Finset (Fin (K + 1))).card + L = K + L + 1 := by simp; omega
  rw [hcard] at hbnd
  have hrisk_merged : betweenClusterVar x (extendSegmentEndpoints 0 n τ_merged) ≤
      clusterVarRisk x τ' := by
    calc betweenClusterVar x (extendSegmentEndpoints 0 n τ_merged)
        = clusterVarRisk x τ_merged := rfl
      _ = unorderedClusterVarRisk x τ_merged := (unorderedClusterVarRisk_of_monotone x hm_mono).symm
      _ = unorderedClusterVarRisk x (Fin.append τ τ') := by
          rw [← hcomp, unorderedClusterVarRisk_comp_equiv]
      _ = unorderedClusterVarRisk x (Fin.append τ' τ) := unorderedClusterVarRisk_append_comm x τ τ'
      _ ≤ clusterVarRisk x τ' :=
          unorderedClusterVarRisk_append_le_clusterVarRisk x hτ'_mono hτ'_bnd hτ_bnd
  have hbase_eq : betweenClusterVar x (extendSegmentEndpoints 0 n τ) = clusterVarRisk x τ := rfl
  linarith

private lemma betweenClusterVar_extendSegmentEndpoints_pair {n : ℕ} (x : Fin n → ℝ)
    (a b c₁ c₂ : ℕ) :
    betweenClusterVar x
        (extendSegmentEndpoints a b (fun q : Fin 2 ↦ if q.1 = 0 then c₁ else c₂)) =
      singleSegmentVar x a c₁ + singleSegmentVar x c₁ c₂ + singleSegmentVar x c₂ b := by
  rw [betweenClusterVar_def, Fin.sum_univ_three]
  have h00 : (0 : Fin 3).castSucc = 0 := rfl
  have h01 : (0 : Fin 3).succ = (0 : Fin 2).castSucc.succ := rfl
  have h10 : (1 : Fin 3).castSucc = (0 : Fin 2).castSucc.succ := rfl
  have h11 : (1 : Fin 3).succ = (1 : Fin 2).castSucc.succ := rfl
  have h20 : (2 : Fin 3).castSucc = (1 : Fin 2).castSucc.succ := rfl
  have h21 : (2 : Fin 3).succ = Fin.last 3 := rfl
  rw [h00, h01, h10, h11, h20, h21, extendSegmentEndpoints_zero,
    extendSegmentEndpoints_castSucc_succ, extendSegmentEndpoints_castSucc_succ,
    extendSegmentEndpoints_last]
  simp

private lemma betweenClusterVar_extendSegmentEndpoints_one {n : ℕ} (x : Fin n → ℝ)
    (a b c : ℕ) :
    betweenClusterVar x (extendSegmentEndpoints a b (fun _ : Fin 1 ↦ c)) =
      singleSegmentVar x a c + singleSegmentVar x c b := by
  rw [betweenClusterVar_def, Fin.sum_univ_two]
  have h00 : (0 : Fin 2).castSucc = 0 := rfl
  have h01 : (0 : Fin 2).succ = (0 : Fin 1).castSucc.succ := rfl
  have h10 : (1 : Fin 2).castSucc = (0 : Fin 1).castSucc.succ := rfl
  have h11 : (1 : Fin 2).succ = Fin.last 2 := rfl
  rw [h00, h01, h10, h11, extendSegmentEndpoints_zero, extendSegmentEndpoints_castSucc_succ,
    extendSegmentEndpoints_last]

private def unsplitWindowTuple {K' : ℕ} (τ : Fin (K' + 1) → ℕ) (r : Fin (K' + 1)) (d : ℕ) :
    Fin (K' + 2) → ℕ :=
  insertSegmentPoints
    (fun i : Fin K' ↦ if i.1 < r.1 then τ ⟨i.1, by omega⟩ else τ ⟨i.1 + 1, by omega⟩)
    r (fun q : Fin 2 ↦ if q.1 = 0 then τ r - d else τ r + d)

private lemma unsplitWindowTuple_apply {K' : ℕ} (τ : Fin (K' + 1) → ℕ) (r : Fin (K' + 1))
    (d : ℕ) (i : Fin (K' + 2)) :
    unsplitWindowTuple τ r d i =
      if _ : i.1 < r.1 then τ ⟨i.1, by omega⟩
      else if _ : i.1 = r.1 then τ r - d
      else if _ : i.1 = r.1 + 1 then τ r + d
      else τ ⟨i.1 - 1, by omega⟩ := by
  simp only [unsplitWindowTuple, insertSegmentPoints_def]
  by_cases h1 : i.1 < r.1
  · rw [dite_eq_left h1, dite_eq_left h1, ite_eq_left h1]
  · by_cases h2 : i.1 = r.1
    · rw [dite_eq_right h1, dite_eq_left (by omega), dite_eq_right h1, dite_eq_left h2]
      simp [h2]
    · by_cases h3 : i.1 = r.1 + 1
      · rw [dite_eq_right h1, dite_eq_left (by omega), dite_eq_right h1, dite_eq_right h2,
          dite_eq_left h3]
        simp [h3]
      · rw [dite_eq_right h1, dite_eq_right (by omega), dite_eq_right h1, dite_eq_right h2,
          dite_eq_right h3, ite_eq_right (by omega)]
        exact congrArg τ (Fin.ext (by dsimp; omega))

private lemma extendEndpoints_unsplitWindowTuple {n K' : ℕ} (τ : Fin (K' + 1) → ℕ)
    (r : Fin (K' + 1)) (d : ℕ) {k : ℕ} (hk : k < K' + 4) :
    extendSegmentEndpoints 0 n (unsplitWindowTuple τ r d) ⟨k, hk⟩ =
      if _ : k ≤ r.1 then extendEndpoints n τ ⟨k, by omega⟩
      else if _ : k = r.1 + 1 then τ r - d
      else if _ : k = r.1 + 2 then τ r + d
      else extendEndpoints n τ ⟨k - 1, by omega⟩ := by
  cases k with
  | zero => rfl
  | succ j =>
    by_cases hlast : j = K' + 2
    · have hl1 : (⟨j + 1, hk⟩ : Fin (K' + 4)) = Fin.last (K' + 3) := Fin.ext (by simp [hlast])
      have hl2 : (⟨j + 1 - 1, by omega⟩ : Fin (K' + 3)) = Fin.last (K' + 2) :=
        Fin.ext (by simp [hlast])
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        hl1, hl2, extendSegmentEndpoints_last, extendEndpoints_last]
    · let p : Fin (K' + 2) := ⟨j, by omega⟩
      have hp : (⟨j + 1, hk⟩ : Fin (K' + 4)) = p.castSucc.succ := Fin.ext rfl
      rw [hp, extendSegmentEndpoints_castSucc_succ, unsplitWindowTuple_apply]
      by_cases h1 : j < r.1
      · let q : Fin (K' + 1) := ⟨j, by omega⟩
        have hq : (⟨j + 1, by omega⟩ : Fin (K' + 3)) = q.castSucc.succ := Fin.ext rfl
        have hp1 : p.1 < r.1 := h1
        rw [dite_eq_left hp1, dite_eq_left (by omega), hq, extendEndpoints_castSucc_succ]
      · have hnp1 : ¬ p.1 < r.1 := h1
        by_cases h2 : j = r.1
        · have hp2 : p.1 = r.1 := h2
          rw [dite_eq_right hnp1, dite_eq_left hp2, dite_eq_right (by omega),
            dite_eq_left (by omega)]
        · have hnp2 : ¬ p.1 = r.1 := h2
          by_cases h3 : j = r.1 + 1
          · have hp3 : p.1 = r.1 + 1 := h3
            rw [dite_eq_right hnp1, dite_eq_right hnp2, dite_eq_left hp3,
              dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
          · have hnp3 : ¬ p.1 = r.1 + 1 := h3
            let q : Fin (K' + 1) := ⟨j - 1, by omega⟩
            have hq : (⟨j + 1 - 1, by omega⟩ : Fin (K' + 3)) = q.castSucc.succ :=
              Fin.ext (by dsimp [q]; omega)
            rw [dite_eq_right hnp1, dite_eq_right hnp2, dite_eq_right hnp3,
              dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
              hq, extendEndpoints_castSucc_succ]

private lemma clusterVarRisk_unsplitWindowTuple_sub_ge {n K' : ℕ} (x : Fin n → ℝ)
    (F_seg : Fin (K' + 2) → ℝ → ℝ) {τ : Fin (K' + 1) → ℕ} {d : ℕ} (hd1 : 1 ≤ d)
    (hd_gap : d ≤ minSegmentGap n τ) (r : Fin (K' + 1)) :
    ((d : ℝ) / 4) *
        ((n : ℝ)⁻¹ * ∑ j : Fin n, (F_seg r.castSucc (x j) - F_seg r.succ (x j)) ^ 2) -
      6 * maxSegmentDeviation x τ F_seg ≤
        clusterVarRisk x (unsplitWindowTuple τ r d) - clusterVarRisk x τ := by
  have ⟨_, hE_strict, _⟩ := mem_strictChangePointFinset_of_one_le_minSegmentGap (hd1.trans hd_gap)
  let E := extendEndpoints n τ
  let D := maxSegmentDeviation x τ F_seg
  let a_L := E r.castSucc.castSucc
  let b_R := E r.succ.succ
  have hgap_L : d ≤ τ r - a_L := by
    simpa [E, a_L] using hd_gap.trans (minSegmentGap_le_sub n τ r.castSucc)
  have hgap_R : d ≤ b_R - τ r := by
    have h := hd_gap.trans (minSegmentGap_le_sub n τ r.succ)
    have hcs : r.succ.castSucc = r.castSucc.succ := rfl
    rwa [hcs, extendEndpoints_castSucc_succ] at h
  have haL_lt : a_L < τ r := by simpa [E, a_L] using hE_strict r.castSucc.castSucc_lt_succ
  have hτr_lt : τ r < b_R := by
    have hcs : r.succ.castSucc = r.castSucc.succ := rfl
    have h := hE_strict r.succ.castSucc_lt_succ
    rwa [hcs, extendEndpoints_castSucc_succ] at h
  have hd_le_τr : d ≤ τ r := by omega
  have haL_le_win : a_L ≤ τ r - d := by omega
  have hwin_le_bR : τ r + d ≤ b_R := by omega
  let τ_del : Fin K' → ℕ := fun i ↦
    if i.1 < r.1 then τ ⟨i.1, by omega⟩ else τ ⟨i.1 + 1, by omega⟩
  have hins_one : insertSegmentPoints τ_del r (fun _ : Fin 1 ↦ τ r) = τ := by
    ext i
    simp only [insertSegmentPoints_def]
    by_cases h1 : i.1 < r.1
    · rw [dite_eq_left h1]; dsimp [τ_del]; rw [ite_eq_left h1]
    · by_cases h2 : i.1 < r.1 + 1
      · rw [dite_eq_right h1, dite_eq_left h2]
        exact congrArg τ (Fin.ext (by omega))
      · rw [dite_eq_right h1, dite_eq_right h2]; dsimp [τ_del]; rw [ite_eq_right (by omega)]
        exact congrArg τ (Fin.ext (by dsimp; omega))
  have hdel_left : extendEndpoints n τ_del r.castSucc = a_L := by
    cases r using Fin.cases with
    | zero => rfl
    | succ q =>
      have h1 : q.succ.castSucc = q.castSucc.succ := rfl
      rw [h1, extendEndpoints_castSucc_succ]
      dsimp [a_L, E]
      rw [extendEndpoints_castSucc_succ]
      dsimp [τ_del]
      rw [ite_eq_left (by simp)]
      exact congrArg τ (Fin.ext rfl)
  have hdel_right : extendEndpoints n τ_del r.succ = b_R := by
    by_cases hlast : r.1 = K'
    · have hr1 : r.succ = Fin.last (K' + 1) := Fin.ext (by simp [hlast])
      have hr2 : r.succ.succ = Fin.last (K' + 2) := Fin.ext (by simp [hlast])
      rw [hr1, extendEndpoints_last]; dsimp [b_R, E]; rw [hr2, extendEndpoints_last]
    · let q : Fin K' := ⟨r.1, by omega⟩
      let q' : Fin (K' + 1) := ⟨r.1 + 1, by omega⟩
      have hr1 : r.succ = q.castSucc.succ := Fin.ext rfl
      have hr2 : r.succ.succ = q'.castSucc.succ := Fin.ext rfl
      rw [hr1, extendEndpoints_castSucc_succ]; dsimp [b_R, E]
      rw [hr2, extendEndpoints_castSucc_succ]; dsimp [τ_del]
      rw [ite_eq_right (by dsimp [q]; omega)]
  have hsub_τ := clusterVarRisk_insertSegmentPoints_sub x τ_del r (fun _ : Fin 1 ↦ τ r)
  rw [hins_one, hdel_left, hdel_right, betweenClusterVar_extendSegmentEndpoints_one] at hsub_τ
  have hsub_u := clusterVarRisk_insertSegmentPoints_sub x τ_del r
    (fun q : Fin 2 ↦ if q.1 = 0 then τ r - d else τ r + d)
  rw [hdel_left, hdel_right, betweenClusterVar_extendSegmentEndpoints_pair] at hsub_u
  have hsig := singleSegmentVar_symm_window_sub_ge_signal x (F_seg r.castSucc) (F_seg r.succ)
    hd1 hd_le_τr
  have hdev_wL : segmentCdfDeviation x (F_seg r.castSucc) (τ r - d) (τ r) ≤ D :=
    segmentCdfDeviation_le_maxSegmentDeviation x τ F_seg r.castSucc haL_le_win (by omega) (by simp)
  have hdev_wR : segmentCdfDeviation x (F_seg r.succ) (τ r) (τ r + d) ≤ D := by
    have hcs : r.succ.castSucc = r.castSucc.succ := rfl
    exact segmentCdfDeviation_le_maxSegmentDeviation x τ F_seg r.succ
      (by rw [hcs, extendEndpoints_castSucc_succ]) (by omega) hwin_le_bR
  have hsplit_L : singleSegmentVar x a_L (τ r) -
      (singleSegmentVar x a_L (τ r - d) + singleSegmentVar x (τ r - d) (τ r)) ≤ 2 * D := by
    let tL := extendSegmentEndpoints a_L (τ r) (fun _ : Fin 1 ↦ τ r - d)
    have htL : Monotone tL := monotone_extendSegmentEndpoints haL_lt.le monotone_const
      (fun _ ↦ ⟨haL_le_win, by omega⟩)
    have hdL := singleSegmentVar_sub_betweenClusterVar_le_sum_deviation x (F_seg r.castSucc) htL
      (extendSegmentEndpoints_zero a_L (τ r) _) (extendSegmentEndpoints_last a_L (τ r) _)
    rw [betweenClusterVar_extendSegmentEndpoints_one, Fin.sum_univ_two] at hdL
    have h0 : segmentCdfDeviation x (F_seg r.castSucc) (tL (0 : Fin 2).castSucc)
        (tL (0 : Fin 2).succ) = segmentCdfDeviation x (F_seg r.castSucc) a_L (τ r - d) := rfl
    have h1 : segmentCdfDeviation x (F_seg r.castSucc) (tL (1 : Fin 2).castSucc)
        (tL (1 : Fin 2).succ) = segmentCdfDeviation x (F_seg r.castSucc) (τ r - d) (τ r) := rfl
    rw [h0, h1] at hdL
    linarith [segmentCdfDeviation_le_maxSegmentDeviation x τ F_seg r.castSucc le_rfl haL_le_win
      (by simp)]
  have hsplit_R : singleSegmentVar x (τ r) b_R -
      (singleSegmentVar x (τ r) (τ r + d) + singleSegmentVar x (τ r + d) b_R) ≤ 2 * D := by
    let tR := extendSegmentEndpoints (τ r) b_R (fun _ : Fin 1 ↦ τ r + d)
    have htR : Monotone tR := monotone_extendSegmentEndpoints hτr_lt.le monotone_const
      (fun _ ↦ ⟨by omega, hwin_le_bR⟩)
    have hdR := singleSegmentVar_sub_betweenClusterVar_le_sum_deviation x (F_seg r.succ) htR
      (extendSegmentEndpoints_zero (τ r) b_R _) (extendSegmentEndpoints_last (τ r) b_R _)
    rw [betweenClusterVar_extendSegmentEndpoints_one, Fin.sum_univ_two] at hdR
    have h0 : segmentCdfDeviation x (F_seg r.succ) (tR (0 : Fin 2).castSucc)
        (tR (0 : Fin 2).succ) = segmentCdfDeviation x (F_seg r.succ) (τ r) (τ r + d) := rfl
    have h1 : segmentCdfDeviation x (F_seg r.succ) (tR (1 : Fin 2).castSucc)
        (tR (1 : Fin 2).succ) = segmentCdfDeviation x (F_seg r.succ) (τ r + d) b_R := rfl
    rw [h0, h1] at hdR
    have hcs : r.succ.castSucc = r.castSucc.succ := rfl
    linarith [segmentCdfDeviation_le_maxSegmentDeviation x τ F_seg r.succ
      (by rw [hcs, extendEndpoints_castSucc_succ]; omega) hwin_le_bR le_rfl]
  change _ ≤ clusterVarRisk x (insertSegmentPoints τ_del r _) - clusterVarRisk x τ
  linarith

/-- Master deterministic risk lower bound for candidate partitions missing a true change point
`τ r` by at least `d` (`1 ≤ d ≤ minSegmentGap n τ`): the candidate clustering-variance risk exceeds
`clusterVarRisk x τ` by at least `(d / 4)` times the empirical squared jump between
`F_seg r.castSucc` and `F_seg r.succ` minus `(K + L + 7) * maxSegmentDeviation x τ F_seg`. -/
theorem clusterVarRisk_sub_ge_signal_of_mem_missedChangePointSet {n K L : ℕ} (x : Fin n → ℝ)
    (F_seg : Fin (K + 1) → ℝ → ℝ) {τ : Fin K → ℕ} {d : ℕ} (hd1 : 1 ≤ d)
    (hd_gap : d ≤ minSegmentGap n τ) (r : Fin K) {τ' : Fin L → ℕ}
    (hτ' : τ' ∈ missedChangePointSet n L (τ r) (d : ℝ)) :
    ((d : ℝ) / 4) * ((n : ℝ)⁻¹ * ∑ j : Fin n, (F_seg r.castSucc (x j) - F_seg r.succ (x j)) ^ 2) -
        ((K + L + 7 : ℕ) : ℝ) * maxSegmentDeviation x τ F_seg ≤
      clusterVarRisk x τ' - clusterVarRisk x τ := by
  cases K with
  | zero => exact r.elim0
  | succ K' =>
    have ⟨_, hE_strict, hτ_mem⟩ :=
      mem_strictChangePointFinset_of_one_le_minSegmentGap (hd1.trans hd_gap)
    have hτ_strict := (mem_strictChangePointFinset_iff.mp hτ_mem).1
    have hτ_bnd : ∀ i, τ i ≤ n := fun i ↦ ((mem_strictChangePointFinset_iff.mp hτ_mem).2 i).2.le
    have hτ'_mem := (mem_missedChangePointSet_iff.mp hτ').1
    have hτ'_mono : Monotone τ' := (mem_strictChangePointFinset_iff.mp hτ'_mem).1.monotone
    have hτ'_bnd : ∀ j, τ' j ≤ n :=
      fun j ↦ ((mem_strictChangePointFinset_iff.mp hτ'_mem).2 j).2.le
    have hτ'_miss : ∀ j : Fin L, (d : ℝ) < |(τ' j : ℝ) - (τ r : ℝ)| :=
      (mem_missedChangePointSet_iff.mp hτ').2
    let E := extendEndpoints n τ
    let D := maxSegmentDeviation x τ F_seg
    have hgap_L : d ≤ τ r - E r.castSucc.castSucc := by
      simpa [E] using hd_gap.trans (minSegmentGap_le_sub n τ r.castSucc)
    have hgap_R : d ≤ E r.succ.succ - τ r := by
      have h := hd_gap.trans (minSegmentGap_le_sub n τ r.succ)
      have hcs : r.succ.castSucc = r.castSucc.succ := rfl
      rwa [hcs, extendEndpoints_castSucc_succ] at h
    have hd_le_τr : d ≤ τ r := by omega
    have hwin_le_bR : τ r + d ≤ E r.succ.succ := by omega
    have hbR_le_n : E r.succ.succ ≤ n :=
      extendEndpoints_le_of_mem_strictChangePointFinset hτ_mem r.succ.succ
    let τ_unsplit := unsplitWindowTuple τ r d
    have hunsplit_ge := clusterVarRisk_unsplitWindowTuple_sub_ge x F_seg hd1 hd_gap r
    have hunsplit_mono : Monotone τ_unsplit := by
      intro i j hij
      have hij_val : i.1 ≤ j.1 := Fin.le_def.mp hij
      dsimp only [τ_unsplit]
      rw [unsplitWindowTuple_apply τ r d i, unsplitWindowTuple_apply τ r d j]
      have hleft_le_win (u : Fin (K' + 1)) (hu : u.1 < r.1) : τ u ≤ τ r - d := by
        have hle : u.castSucc.succ ≤ r.castSucc.castSucc := Fin.le_def.mpr (by dsimp; omega)
        have hv : τ u ≤ E r.castSucc.castSucc := by simpa [E] using hE_strict.monotone hle
        omega
      have hright_ge_win (u : Fin (K' + 1)) (hu : r.1 < u.1) : τ r + d ≤ τ u := by
        have hle : r.succ.succ ≤ u.castSucc.succ := Fin.le_def.mpr (by dsimp; omega)
        have hv : E r.succ.succ ≤ τ u := by simpa [E] using hE_strict.monotone hle
        omega
      split_ifs with hi1 hj1 hj2 hj3 hi2
      · exact hτ_strict.monotone (Fin.le_def.mpr hij_val)
      · exact hleft_le_win ⟨i.1, by omega⟩ hi1
      · exact (hleft_le_win ⟨i.1, by omega⟩ hi1).trans (by omega)
      · exact hτ_strict.monotone (Fin.le_def.mpr (by dsimp; omega))
      · omega
      · exact le_rfl
      · omega
      · exact (by omega : τ r - d ≤ τ r + d).trans
          (hright_ge_win ⟨j.1 - 1, by omega⟩ (by dsimp; omega))
      · omega
      · omega
      · exact le_rfl
      · exact hright_ge_win ⟨j.1 - 1, by omega⟩ (by dsimp; omega)
      · omega
      · omega
      · omega
      · exact hτ_strict.monotone (Fin.le_def.mpr (by dsimp; omega))
    have hunsplit_bnd : ∀ i, τ_unsplit i ≤ n := fun i ↦ by
      dsimp only [τ_unsplit]
      rw [unsplitWindowTuple_apply τ r d i]
      split_ifs
      · exact hτ_bnd _
      · exact (Nat.sub_le _ _).trans (hτ_bnd r)
      · exact hwin_le_bR.trans hbR_le_n
      · exact hτ_bnd _
    let E_u := extendSegmentEndpoints 0 n τ_unsplit
    let m_win : Fin (K' + 3) := ⟨r.1 + 1, by omega⟩
    let S_u : Finset (Fin (K' + 3)) := Finset.univ.erase m_win
    let origSeg : Fin (K' + 3) → Fin (K' + 2) := fun m ↦
      if _ : m.1 ≤ r.1 then ⟨m.1, by omega⟩ else ⟨m.1 - 1, by omega⟩
    let G_u : Fin (K' + 3) → ℝ → ℝ := fun m ↦ F_seg (origSeg m)
    have hno_u : ∀ m : Fin (K' + 3), m ∉ S_u →
        ∀ j : Fin L, ¬ (E_u m.castSucc ≤ τ' j ∧ τ' j ≤ E_u m.succ) := by
      intro m hm j ⟨hle1, hle2⟩
      have hm_eq : m = m_win := by
        by_contra hne; exact hm (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ m⟩)
      subst hm_eq
      have h1 : E_u m_win.castSucc = τ r - d := by
        have hv := extendEndpoints_unsplitWindowTuple (n := n) τ r d (k := r.1 + 1) (by omega)
        rw [dite_eq_right (by omega), dite_eq_left rfl] at hv; exact hv
      have h2 : E_u m_win.succ = τ r + d := by
        have hv := extendEndpoints_unsplitWindowTuple (n := n) τ r d (k := r.1 + 2) (by omega)
        rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left rfl] at hv; exact hv
      rw [h1] at hle1; rw [h2] at hle2
      have hle1' : ((τ r - d : ℕ) : ℝ) ≤ (τ' j : ℝ) := by exact_mod_cast hle1
      have hle2' : (τ' j : ℝ) ≤ ((τ r + d : ℕ) : ℝ) := by exact_mod_cast hle2
      rw [Nat.cast_sub hd_le_τr] at hle1'; rw [Nat.cast_add] at hle2'
      have habs : |(τ' j : ℝ) - (τ r : ℝ)| ≤ (d : ℝ) :=
        abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      linarith [hτ'_miss j]
    have hdev_u : ∀ m ∈ S_u, ∀ k l : ℕ,
        E_u m.castSucc ≤ k → k ≤ l → l ≤ E_u m.succ →
          segmentCdfDeviation x (G_u m) k l ≤ D := by
      intro m hm k l hk hkl hl
      have hm_ne : m.1 ≠ r.1 + 1 := fun heq ↦ (Finset.mem_erase.mp hm).1 (Fin.ext heq)
      have hm_cs : (⟨m.1, by omega⟩ : Fin (K' + 4)) = m.castSucc := Fin.ext rfl
      have hm_s : (⟨m.1 + 1, by omega⟩ : Fin (K' + 4)) = m.succ := Fin.ext rfl
      by_cases hle_r : m.1 ≤ r.1
      · have horig : origSeg m = ⟨m.1, by omega⟩ := by simp [origSeg, hle_r]
        have horig_cs : (⟨m.1, by omega⟩ : Fin (K' + 3)) = (origSeg m).castSucc :=
          Fin.ext (by simp [horig])
        have hL_eq : E_u m.castSucc = extendEndpoints n τ (origSeg m).castSucc := by
          have hv := extendEndpoints_unsplitWindowTuple (n := n) τ r d (k := m.1) (by omega)
          rw [dite_eq_left hle_r, hm_cs, horig_cs] at hv
          exact hv
        have hR_le : E_u m.succ ≤ extendEndpoints n τ (origSeg m).succ := by
          have hv := extendEndpoints_unsplitWindowTuple (n := n) τ r d (k := m.1 + 1) (by omega)
          rcases hle_r.eq_or_lt with heq | hlt
          · rw [dite_eq_right (by omega), dite_eq_left (by omega), hm_s] at hv
            have hs : (origSeg m).succ = r.castSucc.succ := Fin.ext (by simp [horig, heq])
            have hv' : E_u m.succ = τ r - d := hv
            rw [hv', hs, extendEndpoints_castSucc_succ]
            omega
          · have horig_s : (⟨m.1 + 1, by omega⟩ : Fin (K' + 3)) = (origSeg m).succ :=
              Fin.ext (by simp [horig])
            rw [dite_eq_left (by omega), hm_s, horig_s] at hv
            exact hv.le
        exact segmentCdfDeviation_le_maxSegmentDeviation x τ F_seg (origSeg m)
          (hL_eq ▸ hk) hkl (hl.trans hR_le)
      · have hgt_r : r.1 + 2 ≤ m.1 := by omega
        have horig : origSeg m = ⟨m.1 - 1, by omega⟩ := by simp [origSeg, hle_r]
        have hR_eq : E_u m.succ = extendEndpoints n τ (origSeg m).succ := by
          have hv := extendEndpoints_unsplitWindowTuple (n := n) τ r d (k := m.1 + 1) (by omega)
          have horig_s : (⟨m.1 + 1 - 1, by omega⟩ : Fin (K' + 3)) = (origSeg m).succ :=
            Fin.ext (by simp [horig]; omega)
          rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
            hm_s, horig_s] at hv
          exact hv
        have hL_ge : extendEndpoints n τ (origSeg m).castSucc ≤ E_u m.castSucc := by
          have hv := extendEndpoints_unsplitWindowTuple (n := n) τ r d (k := m.1) (by omega)
          rcases hgt_r.eq_or_lt with heq | hlt
          · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left heq.symm,
              hm_cs] at hv
            have hs : (origSeg m).castSucc = r.castSucc.succ :=
              Fin.ext (by simp [horig]; omega)
            have hv' : E_u m.castSucc = τ r + d := hv
            rw [hv', hs, extendEndpoints_castSucc_succ]
            omega
          · have horig_cs : (⟨m.1 - 1, by omega⟩ : Fin (K' + 3)) = (origSeg m).castSucc :=
              Fin.ext (by simp [horig])
            rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
              hm_cs, horig_cs] at hv
            exact hv.symm.le
        exact segmentCdfDeviation_le_maxSegmentDeviation x τ F_seg (origSeg m)
          (hL_ge.trans hk) hkl (hR_eq ▸ hl)
    obtain ⟨τ_merged, e, hm_mono, _, hcomp, hbnd_u⟩ :=
      exists_merged_refinement_bound x 0 n (Nat.zero_le n) hunsplit_mono
        (fun i ↦ ⟨Nat.zero_le _, hunsplit_bnd i⟩) hτ'_mono (fun j ↦ ⟨Nat.zero_le _, hτ'_bnd j⟩)
        G_u S_u hno_u hdev_u
    have hcard_Su : S_u.card + L = K' + 1 + L + 1 := by
      have hc : S_u.card = K' + 2 := by simp [S_u]
      omega
    rw [hcard_Su] at hbnd_u
    have hrisk_merged : betweenClusterVar x (extendSegmentEndpoints 0 n τ_merged) ≤
        clusterVarRisk x τ' := by
      calc betweenClusterVar x (extendSegmentEndpoints 0 n τ_merged)
          = clusterVarRisk x τ_merged := rfl
        _ = unorderedClusterVarRisk x τ_merged :=
            (unorderedClusterVarRisk_of_monotone x hm_mono).symm
        _ = unorderedClusterVarRisk x (Fin.append τ_unsplit τ') := by
            rw [← hcomp, unorderedClusterVarRisk_comp_equiv]
        _ = unorderedClusterVarRisk x (Fin.append τ' τ_unsplit) :=
            unorderedClusterVarRisk_append_comm x τ_unsplit τ'
        _ ≤ clusterVarRisk x τ' :=
            unorderedClusterVarRisk_append_le_clusterVarRisk x hτ'_mono hτ'_bnd hunsplit_bnd
    have hunsplit_eq : betweenClusterVar x (extendSegmentEndpoints 0 n τ_unsplit) =
        clusterVarRisk x τ_unsplit := rfl
    rw [show ((K' + 1 + L + 7 : ℕ) : ℝ) = 6 + ((K' + 1 + L + 1 : ℕ) : ℝ) by push_cast; ring]
    linarith

end MasterRiskLowerBounds

/-! ### 3. Pigeonhole Localization into Missed-Change-Point Sets -/

section PigeonholeLocalization

private lemma minSegmentGap_le_sub_of_lt {n K : ℕ} {τ : Fin K → ℕ}
    (hgap : 1 ≤ minSegmentGap n τ) {r₁ r₂ : Fin K} (hlt : r₁ < r₂) :
    (minSegmentGap n τ : ℝ) ≤ (τ r₂ : ℝ) - (τ r₁ : ℝ) := by
  have ⟨_, _, hτ_mem⟩ := mem_strictChangePointFinset_of_one_le_minSegmentGap hgap
  have hτ_strict := (mem_strictChangePointFinset_iff.mp hτ_mem).1
  let q : Fin K := ⟨r₁.1 + 1, by omega⟩
  have hqr₂ : q ≤ r₂ := Fin.le_def.mpr (by dsimp [q]; exact hlt)
  have hle_q : τ q ≤ τ r₂ := hτ_strict.monotone hqr₂
  have hstep := minSegmentGap_le_sub n τ r₁.succ
  have hcs : r₁.succ.castSucc = r₁.castSucc.succ := rfl
  have hss : r₁.succ.succ = q.castSucc.succ := Fin.ext rfl
  rw [hcs, hss, extendEndpoints_castSucc_succ, extendEndpoints_castSucc_succ] at hstep
  have hle_r₁ : τ r₁ ≤ τ r₂ := hτ_strict.monotone hlt.le
  have hnat : minSegmentGap n τ ≤ τ r₂ - τ r₁ := by omega
  have hcast : ((minSegmentGap n τ : ℕ) : ℝ) ≤ ((τ r₂ - τ r₁ : ℕ) : ℝ) := by exact_mod_cast hnat
  rwa [Nat.cast_sub hle_r₁] at hcast

private lemma eq_of_abs_sub_le_half_minSegmentGap {n K : ℕ} {τ : Fin K → ℕ} {δ : ℝ}
    (hgap : 1 ≤ minSegmentGap n τ) (hδ : 2 * δ < (minSegmentGap n τ : ℝ))
    {m : ℕ} {r₁ r₂ : Fin K}
    (h₁ : |(m : ℝ) - (τ r₁ : ℝ)| ≤ δ) (h₂ : |(m : ℝ) - (τ r₂ : ℝ)| ≤ δ) :
    r₁ = r₂ := by
  rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
  · linarith [minSegmentGap_le_sub_of_lt hgap hlt, (abs_sub_le_iff.mp h₁).1,
      (abs_sub_le_iff.mp h₂).2]
  · exact heq
  · linarith [minSegmentGap_le_sub_of_lt hgap hgt, (abs_sub_le_iff.mp h₂).1,
      (abs_sub_le_iff.mp h₁).2]

/-- Pigeonhole under-segmentation lemma: if `L < K`, `1 ≤ minSegmentGap n τ`, and
`2 * δ < minSegmentGap n τ`, then every `τ' ∈ strictChangePointFinset n L` misses at least one true
change point `τ r` by strictly more than `δ`. -/
theorem mem_iUnion_missedChangePointSet_of_lt {n K L : ℕ} {τ : Fin K → ℕ}
    {τ' : Fin L → ℕ} {δ : ℝ} (hLK : L < K) (hτ' : τ' ∈ strictChangePointFinset n L)
    (hgap : 1 ≤ minSegmentGap n τ) (hδ : 2 * δ < (minSegmentGap n τ : ℝ)) :
    ∃ r : Fin K, τ' ∈ missedChangePointSet n L (τ r) δ := by
  by_contra hno
  push Not at hno
  have hex : ∀ r : Fin K, ∃ s : Fin L, |(τ' s : ℝ) - (τ r : ℝ)| ≤ δ := by
    intro r
    have hr := (mem_missedChangePointSet_iff.not.mp (hno r))
    push Not at hr
    exact hr hτ'
  choose g hg using hex
  have hinj : Function.Injective g := fun r₁ r₂ heq ↦
    eq_of_abs_sub_le_half_minSegmentGap hgap hδ (hg r₁) (heq ▸ hg r₂)
  have hcard : K ≤ L := by simpa using Fintype.card_le_of_injective g hinj
  omega

private lemma strictMono_fin_eq_id {K : ℕ} {g : Fin K → Fin K} (hg : StrictMono g) :
    ∀ r : Fin K, g r = r := by
  have hge : ∀ r : Fin K, r ≤ g r := hg.id_le
  have hle_nat : ∀ k : ℕ, (hk : k < K) → (g ⟨K - 1 - k, by omega⟩).1 ≤ K - 1 - k := by
    intro k
    induction k with
    | zero => intro hk; exact Nat.le_sub_one_of_lt (g ⟨K - 1, by omega⟩).2
    | succ k ih =>
      intro hk
      have hlt_idx : (⟨K - 1 - (k + 1), by omega⟩ : Fin K) < ⟨K - 1 - k, by omega⟩ :=
        Fin.lt_def.mpr (by dsimp; omega)
      have hlt_g : (g ⟨K - 1 - (k + 1), by omega⟩).1 < (g ⟨K - 1 - k, by omega⟩).1 := hg hlt_idx
      have hprev := ih (by omega)
      omega
  intro r
  apply le_antisymm _ (hge r)
  have h1 := hle_nat (K - 1 - r.1) (by omega)
  have hidx : (⟨K - 1 - (K - 1 - r.1), by omega⟩ : Fin K) = r := Fin.ext (by dsimp; omega)
  rw [hidx] at h1
  exact Fin.le_def.mpr (by omega)

/-- Exact-count localization dichotomy: if `1 ≤ minSegmentGap n τ`, `2 * δ < minSegmentGap n τ`,
`τ' ∈ strictChangePointFinset n K`, and `τ' ∉ changePointBall n τ δ`, then `τ'` misses at least one
true change point `τ r` by strictly more than `δ`. -/
theorem mem_iUnion_missedChangePointSet_of_notMem_changePointBall {n K : ℕ} {τ τ' : Fin K → ℕ}
    {δ : ℝ} (hτ' : τ' ∈ strictChangePointFinset n K) (hnot : τ' ∉ changePointBall n τ δ)
    (hgap : 1 ≤ minSegmentGap n τ) (hδ : 2 * δ < (minSegmentGap n τ : ℝ)) :
    ∃ r : Fin K, τ' ∈ missedChangePointSet n K (τ r) δ := by
  by_contra hno
  push Not at hno
  have hex : ∀ r : Fin K, ∃ s : Fin K, |(τ' s : ℝ) - (τ r : ℝ)| ≤ δ := by
    intro r
    have hr := (mem_missedChangePointSet_iff.not.mp (hno r))
    push Not at hr
    exact hr hτ'
  choose g hg using hex
  have hτ'_strict := (mem_strictChangePointFinset_iff.mp hτ').1
  have hg_mono : StrictMono g := by
    intro r₁ r₂ hlt
    have hsep := minSegmentGap_le_sub_of_lt hgap hlt
    have h₁ := abs_sub_le_iff.mp (hg r₁)
    have h₂ := abs_sub_le_iff.mp (hg r₂)
    have hlt_val : (τ' (g r₁) : ℝ) < (τ' (g r₂) : ℝ) := by linarith
    have hlt_nat : τ' (g r₁) < τ' (g r₂) := by exact_mod_cast hlt_val
    exact hτ'_strict.lt_iff_lt.mp hlt_nat
  have hgid := strictMono_fin_eq_id hg_mono
  refine hnot (mem_changePointBall_iff.mpr ⟨hτ', fun r ↦ ?_⟩)
  simpa [hgid r] using hg r

end PigeonholeLocalization

/-! ### 4. Uniform Fubini / Helly Approximation of Empirical Squared CDF Jumps -/

section HellySquaredCdfBound

private lemma cdf_eq_measureReal_Iio_of_continuous {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hcont : Continuous (cdf ν)) (u : ℝ) :
    cdf ν u = ν.real (Set.Iio u) := by
  let s : ℕ → Set ℝ := fun m ↦ Set.Iic (u - 1 / ((m : ℝ) + 1))
  have hs_mono : Monotone s := by
    intro m₁ m₂ hm y hy
    have hm_cast : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hm
    have hpos₁ : 0 < (m₁ : ℝ) + 1 := by positivity
    have hdiv : 1 / ((m₂ : ℝ) + 1) ≤ 1 / ((m₁ : ℝ) + 1) :=
      one_div_le_one_div_of_le hpos₁ hm_cast
    exact Set.mem_Iic.mpr ((Set.mem_Iic.mp hy).trans (by linarith))
  have hs_iUnion : (⋃ m : ℕ, s m) = Set.Iio u := by
    ext y
    simp only [Set.mem_iUnion, s, Set.mem_Iic, Set.mem_Iio]
    refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun hy ↦ ?_⟩
    · have hpos : 0 < 1 / ((m : ℝ) + 1) := by positivity
      linarith
    · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hy)
      exact ⟨m, by linarith⟩
  have hmeas_tendsto : Tendsto (fun m ↦ ν (s m)) atTop (𝓝 (ν (Set.Iio u))) := by
    rw [← hs_iUnion]
    exact MeasureTheory.tendsto_measure_iUnion_atTop hs_mono
  have hreal_tendsto : Tendsto (fun m ↦ ν.real (s m)) atTop (𝓝 (ν.real (Set.Iio u))) :=
    (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp hmeas_tendsto
  have harg_tendsto : Tendsto (fun m : ℕ ↦ u - 1 / ((m : ℝ) + 1)) atTop (𝓝 u) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hcdf_tendsto : Tendsto (fun m : ℕ ↦ cdf ν (u - 1 / ((m : ℝ) + 1))) atTop (𝓝 (cdf ν u)) :=
    (hcont.tendsto u).comp harg_tendsto
  have heq_seq : (fun m : ℕ ↦ cdf ν (u - 1 / ((m : ℝ) + 1))) = fun m ↦ ν.real (s m) :=
    funext fun m ↦ cdf_eq_real ν (u - 1 / ((m : ℝ) + 1))
  rw [heq_seq] at hcdf_tendsto
  exact tendsto_nhds_unique hcdf_tendsto hreal_tendsto

private lemma integral_cdf_mul_cdf_eq_prod {ν₁ ν₂ Q : Measure ℝ}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] [IsProbabilityMeasure Q]
    (hcont₁ : Continuous (cdf ν₁)) (hcont₂ : Continuous (cdf ν₂)) :
    ∫ u, cdf ν₁ u * cdf ν₂ u ∂Q =
      ∫ z : ℝ × ℝ, (1 - cdf Q (max z.1 z.2)) ∂(ν₁.prod ν₂) := by
  let S : Set (ℝ × (ℝ × ℝ)) := {p | max p.2.1 p.2.2 < p.1}
  have hS_meas : MeasurableSet S :=
    measurableSet_lt ((measurable_fst.comp measurable_snd).max (measurable_snd.comp measurable_snd))
      measurable_fst
  let f : ℝ × (ℝ × ℝ) → ℝ := S.indicator 1
  have hf_int : Integrable f (Q.prod (ν₁.prod ν₂)) := by
    refine (integrable_const (1 : ℝ)).mono'
      (measurable_const.indicator hS_meas).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    by_cases hp : p ∈ S <;> simp [f, hp]
  have hfub := MeasureTheory.integral_prod f hf_int
  have hinner_left (u : ℝ) :
      ∫ z : ℝ × ℝ, f (u, z) ∂(ν₁.prod ν₂) = cdf ν₁ u * cdf ν₂ u := by
    have hfn : (fun z : ℝ × ℝ ↦ f (u, z)) =
        (Set.Iio u ×ˢ Set.Iio u).indicator (1 : ℝ × ℝ → ℝ) := by
      ext z
      by_cases hz : z.1 < u ∧ z.2 < u <;> simp [f, S, max_lt_iff, hz]
    rw [hfn, integral_indicator_one (measurableSet_Iio.prod measurableSet_Iio),
      Measure.real, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real, ← Measure.real,
      ← cdf_eq_measureReal_Iio_of_continuous hcont₁ u,
      ← cdf_eq_measureReal_Iio_of_continuous hcont₂ u]
  have hinner_right (z : ℝ × ℝ) :
      ∫ u : ℝ, f (u, z) ∂Q = 1 - cdf Q (max z.1 z.2) := by
    have hfn : (fun u : ℝ ↦ f (u, z)) = (Set.Ioi (max z.1 z.2)).indicator (1 : ℝ → ℝ) := by
      ext u
      by_cases hu : z.1 < u ∧ z.2 < u <;> simp [f, S, max_lt_iff, hu]
    have hcompl : (Set.Iic (max z.1 z.2))ᶜ = Set.Ioi (max z.1 z.2) := Set.compl_Iic
    rw [hfn, integral_indicator_one measurableSet_Ioi, ← hcompl,
      probReal_compl_eq_one_sub measurableSet_Iic, cdf_eq_real]
  have hfub' := MeasureTheory.integral_prod_symm f hf_int
  rw [hfub] at hfub'
  simp_rw [hinner_left, hinner_right] at hfub'
  exact hfub'

private lemma bddAbove_abs_cdf_sub_on_Icc (Q₁ Q₂ : Measure ℝ) :
    BddAbove (Set.range fun v : Set.Icc (0 : ℝ) 1 ↦ |cdf Q₁ (v : ℝ) - cdf Q₂ (v : ℝ)|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨v, rfl⟩
  exact abs_sub_le_iff.mpr
    ⟨by linarith [cdf_le_one Q₁ (v : ℝ), cdf_nonneg Q₂ (v : ℝ)],
     by linarith [cdf_le_one Q₂ (v : ℝ), cdf_nonneg Q₁ (v : ℝ)]⟩

private lemma abs_integral_cdf_mul_cdf_sub_le {ν₁ ν₂ Q₁ Q₂ : Measure ℝ}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (hcont₁ : Continuous (cdf ν₁)) (hcont₂ : Continuous (cdf ν₂))
    (hν₁ : ν₁ (Set.Icc (0 : ℝ) 1) = 1) (hν₂ : ν₂ (Set.Icc (0 : ℝ) 1) = 1) :
    |(∫ u, cdf ν₁ u * cdf ν₂ u ∂Q₁) - ∫ u, cdf ν₁ u * cdf ν₂ u ∂Q₂| ≤
      ⨆ v : Set.Icc (0 : ℝ) 1, |cdf Q₁ (v : ℝ) - cdf Q₂ (v : ℝ)| := by
  let Δ := ⨆ v : Set.Icc (0 : ℝ) 1, |cdf Q₁ (v : ℝ) - cdf Q₂ (v : ℝ)|
  rw [integral_cdf_mul_cdf_eq_prod hcont₁ hcont₂ (Q := Q₁),
    integral_cdf_mul_cdf_eq_prod hcont₁ hcont₂ (Q := Q₂)]
  have hint (Q : Measure ℝ) [IsProbabilityMeasure Q] :
      Integrable (fun z : ℝ × ℝ ↦ 1 - cdf Q (max z.1 z.2)) (ν₁.prod ν₂) := by
    have hm : Measurable (fun z : ℝ × ℝ ↦ 1 - cdf Q (max z.1 z.2)) :=
      measurable_const.sub ((cdf Q).mono.measurable.comp (measurable_fst.max measurable_snd))
    refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    have h0 := cdf_nonneg Q (max z.1 z.2)
    have h1 := cdf_le_one Q (max z.1 z.2)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  rw [← integral_sub (hint Q₁) (hint Q₂)]
  have hdiff : (fun z : ℝ × ℝ ↦ (1 - cdf Q₁ (max z.1 z.2)) - (1 - cdf Q₂ (max z.1 z.2))) =
      fun z ↦ cdf Q₂ (max z.1 z.2) - cdf Q₁ (max z.1 z.2) := funext fun _ ↦ by ring
  rw [hdiff]
  have hprod_one : (ν₁.prod ν₂) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Measure.prod_prod, hν₁, hν₂, mul_one]
  have hae_mem : ∀ᵐ z ∂(ν₁.prod ν₂), z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 :=
    ae_iff.mpr ((prob_compl_eq_zero_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr hprod_one)
  have hae_bound : ∀ᵐ z ∂(ν₁.prod ν₂),
      ‖cdf Q₂ (max z.1 z.2) - cdf Q₁ (max z.1 z.2)‖ ≤ Δ := by
    filter_upwards [hae_mem] with z hz
    have hmax_mem : max z.1 z.2 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_trans hz.1.1 (le_max_left _ _), max_le hz.1.2 hz.2.2⟩
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact le_ciSup (bddAbove_abs_cdf_sub_on_Icc Q₁ Q₂) ⟨max z.1 z.2, hmax_mem⟩
  calc |∫ z : ℝ × ℝ, (cdf Q₂ (max z.1 z.2) - cdf Q₁ (max z.1 z.2)) ∂(ν₁.prod ν₂)|
      = ‖∫ z : ℝ × ℝ, (cdf Q₂ (max z.1 z.2) - cdf Q₁ (max z.1 z.2)) ∂(ν₁.prod ν₂)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ _z : ℝ × ℝ, Δ ∂(ν₁.prod ν₂) :=
        norm_integral_le_of_norm_le (integrable_const Δ) hae_bound
    _ = Δ := by simp

private lemma integrable_cdf_mul_cdf {ν₁ ν₂ Q : Measure ℝ} [IsFiniteMeasure Q] :
    Integrable (fun u : ℝ ↦ cdf ν₁ u * cdf ν₂ u) Q := by
  have hm : Measurable (fun u : ℝ ↦ cdf ν₁ u * cdf ν₂ u) :=
    ((cdf ν₁).mono.measurable).mul ((cdf ν₂).mono.measurable)
  refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  have h10 := cdf_nonneg ν₁ u
  have h11 := cdf_le_one ν₁ u
  have h20 := cdf_nonneg ν₂ u
  have h21 := cdf_le_one ν₂ u
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h10 h20)]
  nlinarith

/-- Uniform Fubini/Helly bound on empirical squared CDF jumps: for probability measures
`μ₁, μ₂, F` concentrated on `[0, 1]` with continuous `cdf μ₁` and `cdf μ₂`, the empirical average
`n⁻¹ ∑_j (cdf μ₁ (x j) - cdf μ₂ (x j)) ^ 2` differs from `adjacentCdfSqDist μ₁ μ₂ F` by at most
`4` times the `[0, 1]` Kolmogorov–Smirnov discrepancy between `segmentEmpiricalCdf x 0 n` and
`cdf F`. -/
theorem abs_empirical_sq_cdf_sub_adjacentCdfSqDist_le {n : ℕ} [NeZero n] (x : Fin n → ℝ)
    {μ₁ μ₂ F : Measure ℝ} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure F] (hcont₁ : Continuous (cdf μ₁)) (hcont₂ : Continuous (cdf μ₂))
    (hμ₁ : μ₁ (Set.Icc (0 : ℝ) 1) = 1) (hμ₂ : μ₂ (Set.Icc (0 : ℝ) 1) = 1)
    (hF : F (Set.Icc (0 : ℝ) 1) = 1) :
    |(n : ℝ)⁻¹ * (∑ j : Fin n, (cdf μ₁ (x j) - cdf μ₂ (x j)) ^ 2) -
        adjacentCdfSqDist μ₁ μ₂ F| ≤
      4 * ⨆ v : Set.Icc (0 : ℝ) 1, |segmentEmpiricalCdf x 0 n (v : ℝ) - cdf F (v : ℝ)| := by
  let Q₁ : Measure ℝ := (empiricalMeasureOfFintype x : Measure ℝ)
  have hemp_int : (n : ℝ)⁻¹ * (∑ j : Fin n, (cdf μ₁ (x j) - cdf μ₂ (x j)) ^ 2) =
      ∫ u, (cdf μ₁ u - cdf μ₂ u) ^ 2 ∂Q₁ := by
    dsimp [Q₁]
    rw [← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
      toFiniteMeasure_empiricalMeasureOfFintype,
      integral_empiricalFiniteMeasure_of_measurableSingletonClass]
    simp [Fintype.card_fin, smul_eq_mul]
  have hF_restr : F.restrict (Set.Icc (0 : ℝ) 1) = F :=
    Measure.restrict_eq_self_of_ae_mem
      (ae_iff.mpr ((prob_compl_eq_zero_iff measurableSet_Icc).mpr hF))
  have hadj_int : adjacentCdfSqDist μ₁ μ₂ F = ∫ u, (cdf μ₁ u - cdf μ₂ u) ^ 2 ∂F := by
    rw [adjacentCdfSqDist_def, hF_restr]
  have hexpand (Q : Measure ℝ) [IsProbabilityMeasure Q] :
      ∫ u, (cdf μ₁ u - cdf μ₂ u) ^ 2 ∂Q =
        (∫ u, cdf μ₁ u * cdf μ₁ u ∂Q) + (∫ u, cdf μ₂ u * cdf μ₂ u ∂Q) -
          2 * ∫ u, cdf μ₁ u * cdf μ₂ u ∂Q := by
    have hi11 : Integrable (fun u : ℝ ↦ cdf μ₁ u * cdf μ₁ u) Q := integrable_cdf_mul_cdf
    have hi22 : Integrable (fun u : ℝ ↦ cdf μ₂ u * cdf μ₂ u) Q := integrable_cdf_mul_cdf
    have hi12 : Integrable (fun u : ℝ ↦ cdf μ₁ u * cdf μ₂ u) Q := integrable_cdf_mul_cdf
    calc ∫ u, (cdf μ₁ u - cdf μ₂ u) ^ 2 ∂Q
        = ∫ u, ((cdf μ₁ u * cdf μ₁ u + cdf μ₂ u * cdf μ₂ u) -
            2 * (cdf μ₁ u * cdf μ₂ u)) ∂Q :=
          integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
      _ = ∫ u, (cdf μ₁ u * cdf μ₁ u + cdf μ₂ u * cdf μ₂ u) ∂Q -
            ∫ u, 2 * (cdf μ₁ u * cdf μ₂ u) ∂Q :=
          integral_sub (hi11.add hi22) (hi12.const_mul 2)
      _ = (∫ u, cdf μ₁ u * cdf μ₁ u ∂Q) + (∫ u, cdf μ₂ u * cdf μ₂ u ∂Q) -
            2 * ∫ u, cdf μ₁ u * cdf μ₂ u ∂Q := by
          rw [integral_add hi11 hi22, integral_const_mul]
  have hsup_eq : (⨆ v : Set.Icc (0 : ℝ) 1, |cdf Q₁ (v : ℝ) - cdf F (v : ℝ)|) =
      ⨆ v : Set.Icc (0 : ℝ) 1, |segmentEmpiricalCdf x 0 n (v : ℝ) - cdf F (v : ℝ)| :=
    iSup_congr fun v ↦ by rw [segmentEmpiricalCdf_zero_full x (v : ℝ), empiricalCdfOfFintype_def]
  have hb11 := abs_integral_cdf_mul_cdf_sub_le (Q₁ := Q₁) (Q₂ := F) hcont₁ hcont₁ hμ₁ hμ₁
  have hb22 := abs_integral_cdf_mul_cdf_sub_le (Q₁ := Q₁) (Q₂ := F) hcont₂ hcont₂ hμ₂ hμ₂
  have hb12 := abs_integral_cdf_mul_cdf_sub_le (Q₁ := Q₁) (Q₂ := F) hcont₁ hcont₂ hμ₁ hμ₂
  rw [hsup_eq] at hb11 hb22 hb12
  rw [hemp_int, hadj_int, hexpand Q₁, hexpand F]
  have h1 := abs_sub_le_iff.mp hb11
  have h2 := abs_sub_le_iff.mp hb22
  have h3 := abs_sub_le_iff.mp hb12
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end HellySquaredCdfBound

end Papers.arxiv_2607_12369
