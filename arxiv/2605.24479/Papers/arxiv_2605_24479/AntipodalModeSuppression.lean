/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarong Deng, Liu Chang, Quanshun Yang,
   "Single-Chord Augmentation of Weighted Cycles for Algebraic Connectivity and Network
   Coherence", arXiv:2605.24479, https://arxiv.org/abs/2605.24479. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_24479.Defs
public import Papers.arxiv_2605_24479.RankOneSpectral

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Near-Antipodal Chord Existence, Admissibility, and Second-Mode Suppression

Formalization of Appendix A.3 of Jiarong Deng, Liu Chang, and Quanshun Yang, *Single-Chord
Augmentation of Weighted Cycles for Algebraic Connectivity and Network Coherence*, under standard
Lean axioms: near-antipodal vertex existence and finite maximizers on `nearAntipodalChords c ζ`,
cycle-graph admissibility when `ζ ≤ totalRes c / 8`, sinusoidal-mode Fiedler-jump lower bounds,
and second-mode jump-ratio suppression at first-mode maximizers.

## Main declarations (in `Papers.«arxiv-2605.24479»`)

- **Near-antipodal existence & maximizers**: `exists_nearAntipodal_vertex`,
  `nearAntipodalChords_nonempty`, `exists_max_nearAntipodalChord`,
  `exists_max_nearAntipodalChord_of_maxEdgeRes_le`.
- **Admissibility**: `directedArcRes_succ`, `maxEdgeRes_le_totalRes_div_eight`,
  `mem_admissibleChords_of_nearAntipodal_interval`,
  `mem_admissibleChords_of_mem_nearAntipodalChords`,
  `mem_admissibleChords_of_nearAntipodal_eight_mul_le`.
- **First-mode jump & second-mode suppression**:
  `exists_comparison_pair_and_beta1_lower_of_sin_approx`, `beta_ratio_le_of_sin_cos_approx`,
  `modalBeta_antipodal_suppression`.

## Source correspondence

Corresponds to `Manuscript_0521.tex`, Appendix A.3 & Section 4.3:
- `\label{cor:near_antipodal_det}`: `exists_nearAntipodal_vertex`, `nearAntipodalChords_nonempty`,
  `exists_max_nearAntipodalChord`.
- Section 4.3 admissibility: `maxEdgeRes_le_totalRes_div_eight`,
  `mem_admissibleChords_of_nearAntipodal_interval`,
  `mem_admissibleChords_of_mem_nearAntipodalChords`.
- `\label{lem:beta1_lower_disc}` (`\eqref{eq:beta1_lower_disc}`,
  `\eqref{eq:beta1_comparison_pair}`): `exists_comparison_pair_and_beta1_lower_of_sin_approx`.
- `\label{lem:beta_ratio_disc}` (`\eqref{eq:beta_ratio_disc}`):
  `beta_ratio_le_of_sin_cos_approx`, `modalBeta_antipodal_suppression`.
-/

public section

open ElectricalNetwork

namespace Papers.arxiv_2605_24479

/-! ### 1. Near-Antipodal Pair Existence and Finite Maximizers -/

section NearAntipodalExistence

variable {n : ℕ}

private lemma exists_prefixRes_cell (c : Fin n → ℝ) {a b : ℕ} (hab : a < b) {t : ℝ}
    (ha : prefixRes c a ≤ t) (hb : t ≤ prefixRes c b) :
    ∃ j : ℕ, a ≤ j ∧ j < b ∧ prefixRes c j ≤ t ∧ t ≤ prefixRes c (j + 1) := by
  induction b with
  | zero => omega
  | succ b' ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
    · exact ⟨a, le_rfl, Nat.lt_succ_self a, ha, hb⟩
    · rcases le_or_gt t (prefixRes c b') with hle | hgt
      · obtain ⟨j, haj, hjb, hj1, hj2⟩ := ih hlt hle
        exact ⟨j, haj, Nat.lt_succ_of_lt hjb, hj1, hj2⟩
      · exact ⟨b', hlt.le, Nat.lt_succ_self b', hgt.le, hb⟩

/-- For every vertex `p` on a weighted cycle with positive conductances `c`, there exists a vertex
`q` whose cycle resistance distance from `p` lies within `maxEdgeRes c` of `totalRes c / 2`. -/
theorem exists_nearAntipodal_vertex {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (p : Fin n) :
    ∃ q : Fin n, |cycleResDist c p q - totalRes c / 2| ≤ maxEdgeRes c := by
  have hn : 0 < n := p.pos
  have hS : 0 < totalRes c := totalRes_pos hn hc
  have ha : prefixRes c p.val ≤ prefixRes c p.val + totalRes c / 2 := by linarith
  have hb : prefixRes c p.val + totalRes c / 2 ≤ prefixRes c (p.val + n) := by
    rw [prefixRes_add_n]; linarith
  obtain ⟨j, hpj, hjpn, hj_lo, hj_hi⟩ := exists_prefixRes_cell c (by omega) ha hb
  have hstep : prefixRes c (j + 1) - prefixRes c j ≤ maxEdgeRes c := by
    rw [prefixRes_succ hn]; linarith [edgeRes_le_maxEdgeRes c ⟨j % n, Nat.mod_lt j hn⟩]
  have hj_dev : |(prefixRes c j - prefixRes c p.val) - totalRes c / 2| ≤ maxEdgeRes c :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  let q : Fin n := ⟨j % n, Nat.mod_lt j hn⟩
  refine ⟨q, ?_⟩
  rw [abs_cycleResDist_sub_half_eq]
  rcases lt_or_ge j n with hjn | hnj
  · have hq : q.val = j := Nat.mod_eq_of_lt hjn
    have hmono : prefixRes c p.val ≤ prefixRes c j := prefixRes_mono (fun i ↦ (hc i).le) hpj
    rwa [hq, abs_sub_comm (prefixRes c p.val) (prefixRes c j),
      abs_of_nonneg (sub_nonneg.mpr hmono)]
  · have hk_lt : j - n < p.val := by omega
    have hq : q.val = j - n := by
      change j % n = j - n
      conv_lhs => rw [← Nat.sub_add_cancel hnj]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (lt_trans hk_lt p.isLt)]
    have hpref_j : prefixRes c j = prefixRes c q.val + totalRes c := by
      rw [show j = q.val + n by omega, prefixRes_add_n]
    have hmono : prefixRes c q.val ≤ prefixRes c p.val :=
      prefixRes_mono (fun i ↦ (hc i).le) (by omega)
    rw [abs_of_nonneg (sub_nonneg.mpr hmono),
      show (prefixRes c p.val - prefixRes c q.val) - totalRes c / 2 =
        -((prefixRes c j - prefixRes c p.val) - totalRes c / 2) by linarith, abs_neg]
    exact hj_dev

/-- Whenever `[NeZero n]`, all conductances are positive, and `maxEdgeRes c ≤ ζ`, the
near-antipodal candidate set `nearAntipodalChords c ζ` is nonempty. -/
theorem nearAntipodalChords_nonempty [NeZero n] {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) {ζ : ℝ}
    (hζ : maxEdgeRes c ≤ ζ) : (nearAntipodalChords c ζ).Nonempty := by
  obtain ⟨q, hq⟩ := exists_nearAntipodal_vertex hc (0 : Fin n)
  exact ⟨((0 : Fin n), q), mem_nearAntipodalChords_iff.mpr (hq.trans hζ)⟩

/-- On any nonempty near-antipodal candidate set `nearAntipodalChords c ζ`, there exists a pair
`(pHat, qHat)` maximizing the absolute jump `|u₁ p - u₁ q|`. -/
theorem exists_max_nearAntipodalChord {c : Fin n → ℝ} {ζ : ℝ}
    (hA : (nearAntipodalChords c ζ).Nonempty) (u₁ : Fin n → ℝ) :
    ∃ pHat qHat : Fin n, (pHat, qHat) ∈ nearAntipodalChords c ζ ∧
      ∀ pq ∈ nearAntipodalChords c ζ, |u₁ pq.1 - u₁ pq.2| ≤ |u₁ pHat - u₁ qHat| := by
  obtain ⟨⟨pHat, qHat⟩, hmem, hmax⟩ :=
    Finset.exists_max_image (nearAntipodalChords c ζ) (fun pq ↦ |u₁ pq.1 - u₁ pq.2|) hA
  exact ⟨pHat, qHat, hmem, hmax⟩

/-- Whenever `[NeZero n]`, all conductances are positive, and `maxEdgeRes c ≤ ζ`, there exists a
pair `(pHat, qHat) ∈ nearAntipodalChords c ζ` maximizing `|u₁ p - u₁ q|`. -/
theorem exists_max_nearAntipodalChord_of_maxEdgeRes_le [NeZero n] {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) {ζ : ℝ} (hζ : maxEdgeRes c ≤ ζ) (u₁ : Fin n → ℝ) :
    ∃ pHat qHat : Fin n, (pHat, qHat) ∈ nearAntipodalChords c ζ ∧
      ∀ pq ∈ nearAntipodalChords c ζ, |u₁ pq.1 - u₁ pq.2| ≤ |u₁ pHat - u₁ qHat| :=
  exists_max_nearAntipodalChord (nearAntipodalChords_nonempty hc hζ) u₁

end NearAntipodalExistence

/-! ### 2. Admissibility of Near-Antipodal Chords -/

section NearAntipodalAdmissibility

variable {n : ℕ}

/-- On a cycle of order `2 ≤ n`, the directed arc resistance from `p` to `p + 1` equals the
single edge resistance `edgeRes c p`. -/
theorem directedArcRes_succ [NeZero n] (hn : 2 ≤ n) (c : Fin n → ℝ) (p : Fin n) :
    directedArcRes c p (p + 1) = edgeRes c p := by
  rcases lt_or_eq_of_le (show p.val + 1 ≤ n by omega) with hlt | heq
  · have hp1 : (p + 1 : Fin n).val = p.val + 1 := by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt hlt]
    rw [directedArcRes_eq_sub_prefixRes c (Fin.le_def.mpr (by omega)), hp1, prefixRes_succ_fin,
      add_sub_cancel_left]
  · have hp1 : (p + 1 : Fin n).val = 0 := by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n), heq, Nat.mod_self]
    rw [directedArcRes_of_gt c (Fin.lt_def.mpr (by omega))]
    have hIci : Finset.Ici p = {p} := by
      ext s; simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
      have hs := s.isLt; omega
    have hIio : Finset.Iio (p + 1) = ∅ := by ext s; simp [Fin.lt_def, hp1]
    rw [hIci, hIio, Finset.sum_singleton, Finset.sum_empty, add_zero]

private lemma cycleResDist_succ_le_maxEdgeRes [NeZero n] (hn : 2 ≤ n) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) (p : Fin n) : cycleResDist c p (p + 1) ≤ maxEdgeRes c := by
  rw [cycleResDist_eq_min_directedArcRes hc]
  exact (min_le_left _ _).trans ((directedArcRes_succ hn c p).le.trans (edgeRes_le_maxEdgeRes c p))

private lemma mem_admissibleChords_of_maxEdgeRes_lt [NeZero n] (hn : 3 ≤ n) {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) {ζ : ℝ} (hζ : ζ ≤ totalRes c / 8)
    (hmax : maxEdgeRes c < (3 / 8 : ℝ) * totalRes c) {p q : Fin n}
    (hpq : (p, q) ∈ nearAntipodalChords c ζ) :
    s(p, q) ∈ admissibleChords n ∧ p ≠ q ∧ q ≠ p + 1 ∧ p ≠ q + 1 := by
  have hS_pos : 0 < totalRes c := totalRes_pos (by omega) hc
  have hdist_lo : (3 / 8 : ℝ) * totalRes c ≤ cycleResDist c p q := by
    linarith [(abs_le.mp (mem_nearAntipodalChords_iff.mp hpq)).1]
  have hdist_gt : maxEdgeRes c < cycleResDist c p q := lt_of_lt_of_le hmax hdist_lo
  have hp_ne_q : p ≠ q := fun heq ↦ by
    subst heq; rw [cycleResDist_self (fun i ↦ (hc i).le)] at hdist_lo; linarith
  have hq_ne_succ : q ≠ p + 1 := fun heq ↦ by
    subst heq; exact not_le_of_gt hdist_gt (cycleResDist_succ_le_maxEdgeRes (by omega) hc p)
  have hp_ne_succ : p ≠ q + 1 := fun heq ↦ by
    subst heq; rw [cycleResDist_symm] at hdist_gt
    exact not_le_of_gt hdist_gt (cycleResDist_succ_le_maxEdgeRes (by omega) hc q)
  have hnadj : ¬ (SimpleGraph.cycleGraph n).Adj p q := by
    rw [← weightedCycleNetwork_supportGraph hn c hc, ResistorNetwork.supportGraph_adj,
      weightedCycleNetwork_conductance]
    simp [hq_ne_succ, hp_ne_succ]
  exact ⟨mem_admissibleChords_mk_iff.mpr ⟨hp_ne_q, hnadj⟩, hp_ne_q, hq_ne_succ, hp_ne_succ⟩

/-- Under `IsBoundedConductance κ c` and `8 * κ ≤ n`, `maxEdgeRes c ≤ totalRes c / 8`. -/
theorem maxEdgeRes_le_totalRes_div_eight {κ : ℝ} {c : Fin n → ℝ}
    (hc : IsBoundedConductance κ c) (hnκ : 8 * κ ≤ (n : ℝ)) :
    maxEdgeRes c ≤ totalRes c / 8 := by
  by_cases hn : 0 < n
  · have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one (hc.one_le_kappa hn)
    have hS : 8 ≤ totalRes c := ((le_div_iff₀ hκ_pos).mpr hnκ).trans hc.totalRes_bounds.1
    linarith [hc.maxEdgeRes_le_one]
  · obtain rfl : n = 0 := by omega
    simp

/-- Whenever all conductances are positive and `maxEdgeRes c ≤ ζ ≤ totalRes c / 8`, every
`(p, q) ∈ nearAntipodalChords c ζ` defines an admissible nonadjacent chord. -/
theorem mem_admissibleChords_of_nearAntipodal_interval [NeZero n] {c : Fin n → ℝ}
    (hc : ∀ i, 0 < c i) {ζ : ℝ} (hζ_lo : maxEdgeRes c ≤ ζ) (hζ_hi : ζ ≤ totalRes c / 8)
    {p q : Fin n} (hpq : (p, q) ∈ nearAntipodalChords c ζ) :
    s(p, q) ∈ admissibleChords n ∧ p ≠ q ∧ q ≠ p + 1 ∧ p ≠ q + 1 := by
  have hS_pos : 0 < totalRes c := totalRes_pos p.pos hc
  have hmax_le : maxEdgeRes c ≤ totalRes c / 8 := hζ_lo.trans hζ_hi
  have hS_le : totalRes c ≤ (n : ℝ) * maxEdgeRes c := by
    rw [totalRes_def]
    exact (Finset.sum_le_sum fun i _ ↦ edgeRes_le_maxEdgeRes c i).trans_eq (by simp)
  have hn8 : 8 ≤ n := by exact_mod_cast (show (8 : ℝ) ≤ (n : ℝ) by nlinarith)
  exact mem_admissibleChords_of_maxEdgeRes_lt (by omega) hc hζ_hi (by linarith) hpq

/-- Under `IsBoundedConductance κ c`, `ζ ≤ totalRes c / 8`, and `(8 / 3) * κ < n`, every
`(p, q) ∈ nearAntipodalChords c ζ` is an admissible chord (`s(p, q) ∈ admissibleChords n`,
`p ≠ q`, `q ≠ p + 1`, `p ≠ q + 1`). -/
theorem mem_admissibleChords_of_mem_nearAntipodalChords [NeZero n] {κ ζ : ℝ} {c : Fin n → ℝ}
    (hc : IsBoundedConductance κ c) (hζ : ζ ≤ totalRes c / 8)
    (hnκ : (8 / 3 : ℝ) * κ < (n : ℝ)) {p q : Fin n}
    (hpq : (p, q) ∈ nearAntipodalChords c ζ) :
    s(p, q) ∈ admissibleChords n ∧ p ≠ q ∧ q ≠ p + 1 ∧ p ≠ q + 1 := by
  have hκ1 : 1 ≤ κ := hc.one_le_kappa p.pos
  have hn3 : 3 ≤ n := by
    by_contra hlt; linarith [show (n : ℝ) ≤ 2 by exact_mod_cast (show n ≤ 2 by omega)]
  have hdiv : 1 < (3 / 8 : ℝ) * ((n : ℝ) / κ) := by
    rw [show (3 / 8 : ℝ) * ((n : ℝ) / κ) = (3 * (n : ℝ)) / (8 * κ) by ring,
      one_lt_div (by positivity)]
    linarith
  have hmax : maxEdgeRes c < (3 / 8 : ℝ) * totalRes c :=
    hc.maxEdgeRes_le_one.trans_lt
      (hdiv.trans_le (mul_le_mul_of_nonneg_left hc.totalRes_bounds.1 (by norm_num)))
  exact mem_admissibleChords_of_maxEdgeRes_lt hn3 hc.pos hζ hmax hpq

/-- Specialization of `mem_admissibleChords_of_mem_nearAntipodalChords` under `8 * κ ≤ n`. -/
theorem mem_admissibleChords_of_nearAntipodal_eight_mul_le [NeZero n] {κ ζ : ℝ} {c : Fin n → ℝ}
    (hc : IsBoundedConductance κ c) (hζ : ζ ≤ totalRes c / 8) (hnκ : 8 * κ ≤ (n : ℝ))
    {p q : Fin n} (hpq : (p, q) ∈ nearAntipodalChords c ζ) :
    s(p, q) ∈ admissibleChords n ∧ p ≠ q ∧ q ≠ p + 1 ∧ p ≠ q + 1 := by
  have hκ1 : 1 ≤ κ := hc.one_le_kappa p.pos
  exact mem_admissibleChords_of_mem_nearAntipodalChords hc hζ (by linarith) hpq

end NearAntipodalAdmissibility

/-! ### 3. Sinusoidal-Mode Fiedler Jump Lower Bound -/

section FiedlerJumpLowerBound

variable {n : ℕ}

private lemma abs_eq_one_of_sign {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : |σ| = 1 := by
  rcases hσ with rfl | rfl <;> norm_num

private lemma sqrt_div_le_sqrt_two_div_mul_sqrt (δ : ℝ) (hn : 0 < (n : ℝ)) :
    Real.sqrt (δ / (n : ℝ)) ≤ Real.sqrt (2 / (n : ℝ)) * Real.sqrt δ := by
  have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have h1 : Real.sqrt (δ / (n : ℝ)) ≤ Real.sqrt 2 * Real.sqrt (δ / (n : ℝ)) := by
    nlinarith [Real.sqrt_nonneg (δ / (n : ℝ))]
  refine h1.trans_eq ?_
  rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by positivity),
    show (2 : ℝ) * (δ / (n : ℝ)) = 2 / (n : ℝ) * δ by ring]

private lemma abs_mode_diff_bounds {u : Fin n → ℝ} {p q : Fin n} {A σ vp vq E : ℝ} (hA : 0 ≤ A)
    (hσ : σ = 1 ∨ σ = -1) (hp : |u p - σ * A * vp| ≤ E) (hq : |u q - σ * A * vq| ≤ E) :
    A * |vp - vq| - 2 * E ≤ |u p - u q| ∧ |u p - u q| ≤ A * |vp - vq| + 2 * E := by
  set m := σ * A * vp - σ * A * vq
  set ep := u p - σ * A * vp
  set eq := u q - σ * A * vq
  have hmain : |m| = A * |vp - vq| := by
    rw [show m = σ * (A * (vp - vq)) by dsimp [m]; ring,
      abs_mul, abs_eq_one_of_sign hσ, one_mul, abs_mul, abs_of_nonneg hA]
  have hm_eq : m = ((u p - u q) + (-ep)) + eq := by dsimp [m, ep, eq]; ring
  have hu_eq : u p - u q = (m + ep) + (-eq) := by dsimp [m, ep, eq]; ring
  have ht1 := abs_add_le ((u p - u q) + (-ep)) eq
  have ht2 := abs_add_le (u p - u q) (-ep)
  have ht3 := abs_add_le (m + ep) (-eq)
  have ht4 := abs_add_le m ep
  rw [← hm_eq, hmain] at ht1
  rw [abs_neg] at ht2 ht3
  rw [← hu_eq] at ht3
  rw [hmain] at ht4
  exact ⟨by linarith, by linarith⟩

private lemma exists_antipodal_phase_shift {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) {ζ : ℝ}
    {p q : Fin n} (hpq : (p, q) ∈ nearAntipodalChords c ζ) (φ : ℝ) :
    ∃ ε : ℝ, |ε| ≤ 2 * Real.pi * (ζ / totalRes c) ∧
      Real.sin (2 * Real.pi * prefixRes c p.val / totalRes c + φ) -
          Real.sin (2 * Real.pi * prefixRes c q.val / totalRes c + φ) =
        Real.sin (2 * Real.pi * prefixRes c p.val / totalRes c + φ) +
          Real.sin (2 * Real.pi * prefixRes c p.val / totalRes c + φ + ε) := by
  have hS : 0 < totalRes c := totalRes_pos p.pos hc
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hdist := mem_nearAntipodalChords_iff.mp hpq
  rw [abs_cycleResDist_sub_half_eq] at hdist
  set θp := 2 * Real.pi * prefixRes c p.val / totalRes c + φ
  set θq := 2 * Real.pi * prefixRes c q.val / totalRes c + φ
  rcases le_or_gt (prefixRes c p.val) (prefixRes c q.val) with hpq_le | hqp_lt
  · rw [abs_sub_comm (prefixRes c p.val) (prefixRes c q.val),
      abs_of_nonneg (sub_nonneg.mpr hpq_le)] at hdist
    refine ⟨(θq - θp) - Real.pi, ?_, ?_⟩
    · have hε : (θq - θp) - Real.pi =
          (2 * Real.pi / totalRes c) * ((prefixRes c q.val - prefixRes c p.val) - totalRes c / 2) :=
        by dsimp only [θp, θq]; field_simp [hS.ne']; ring
      rw [hε, abs_mul, abs_of_pos (div_pos h2pi hS)]
      exact (mul_le_mul_of_nonneg_left hdist (by positivity)).trans_eq (by ring)
    · conv_lhs => rw [show θq = (θp + ((θq - θp) - Real.pi)) + Real.pi by ring]
      rw [Real.sin_add_pi, sub_neg_eq_add]
  · rw [abs_of_pos (sub_pos.mpr hqp_lt)] at hdist
    refine ⟨(θq - θp) + Real.pi, ?_, ?_⟩
    · have hε : (θq - θp) + Real.pi =
          -(2 * Real.pi / totalRes c) *
            ((prefixRes c p.val - prefixRes c q.val) - totalRes c / 2) := by
        dsimp only [θp, θq]; field_simp [hS.ne']; ring
      rw [hε, abs_mul, abs_neg, abs_of_pos (div_pos h2pi hS)]
      exact (mul_le_mul_of_nonneg_left hdist (by positivity)).trans_eq (by ring)
    · conv_lhs => rw [show θq = (θp + ((θq - θp) + Real.pi)) - Real.pi by ring]
      rw [Real.sin_sub_pi, sub_neg_eq_add]

private lemma exists_comparison_pair_sin_diff [NeZero n] {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    {ζ : ℝ} (hζ_lo : maxEdgeRes c ≤ ζ) (hζ_hi : ζ ≤ totalRes c / 8) (φ : ℝ) :
    ∃ pStar qStar : Fin n, (pStar, qStar) ∈ nearAntipodalChords c ζ ∧
      2 * (1 - 5 * Real.pi ^ 2 * (ζ / totalRes c) ^ 2) ≤
        Real.sin (2 * Real.pi * prefixRes c pStar.val / totalRes c + φ) -
          Real.sin (2 * Real.pi * prefixRes c qStar.val / totalRes c + φ) ∧
      (1 / 2 : ℝ) ≤
        Real.sin (2 * Real.pi * prefixRes c pStar.val / totalRes c + φ) -
          Real.sin (2 * Real.pi * prefixRes c qStar.val / totalRes c + φ) := by
  have hn : 0 < n := NeZero.pos n
  have hS : 0 < totalRes c := totalRes_pos hn hc
  have h2pi : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌈(φ - Real.pi / 2) / (2 * Real.pi)⌉
  let target : ℝ := Real.pi / 2 + (k : ℝ) * (2 * Real.pi)
  have htar_lo : φ ≤ target := by
    have h := (div_le_iff₀ h2pi).mp (Int.le_ceil ((φ - Real.pi / 2) / (2 * Real.pi)))
    dsimp only [target]; linarith
  have htar_hi : target ≤ φ + 2 * Real.pi := by
    have h1 := mul_le_mul_of_nonneg_right
      (Int.ceil_lt_add_one ((φ - Real.pi / 2) / (2 * Real.pi))).le h2pi.le
    rw [add_mul, div_mul_cancel₀ _ h2pi.ne', one_mul] at h1
    dsimp only [target]; linarith
  let t : ℝ := (target - φ) * totalRes c / (2 * Real.pi)
  have ht0 : prefixRes c 0 ≤ t := by
    rw [prefixRes_zero]; exact div_nonneg (mul_nonneg (by linarith) hS.le) h2pi.le
  have htn : t ≤ prefixRes c n := by rw [prefixRes_n_eq_totalRes, div_le_iff₀ h2pi]; nlinarith
  obtain ⟨j, _, hjn, hj_lo, hj_hi⟩ := exists_prefixRes_cell c hn ht0 htn
  let pStar : Fin n := ⟨j, hjn⟩
  have hp_step : t - prefixRes c pStar.val ≤ ζ := by
    have hsucc := prefixRes_succ_fin c pStar
    have hedge : edgeRes c pStar ≤ ζ := (edgeRes_le_maxEdgeRes c pStar).trans hζ_lo
    change prefixRes c (j + 1) = prefixRes c j + edgeRes c pStar at hsucc
    change t - prefixRes c j ≤ ζ; linarith
  let θ : Fin n → ℝ := fun i ↦ 2 * Real.pi * prefixRes c i.val / totalRes c + φ
  let δ_p : ℝ := θ pStar - target
  have hδp_abs : |δ_p| ≤ 2 * Real.pi * (ζ / totalRes c) := by
    have htar_eq : target = 2 * Real.pi * t / totalRes c + φ := by
      dsimp only [t]; field_simp [hS.ne', h2pi.ne']; ring
    have hδp_eq : δ_p = -(2 * Real.pi / totalRes c) * (t - prefixRes c pStar.val) := by
      dsimp only [δ_p, θ]; rw [htar_eq]; ring
    rw [hδp_eq, abs_mul, abs_neg, abs_of_pos (div_pos h2pi hS),
      abs_of_nonneg (sub_nonneg.mpr hj_lo)]
    exact (mul_le_mul_of_nonneg_left hp_step (by positivity)).trans_eq (by ring)
  obtain ⟨qStar, hq_dist⟩ := exists_nearAntipodal_vertex hc pStar
  have hpq_mem : (pStar, qStar) ∈ nearAntipodalChords c ζ :=
    mem_nearAntipodalChords_iff.mpr (hq_dist.trans hζ_lo)
  obtain ⟨ε, hε_abs, hsin_diff⟩ := exists_antipodal_phase_shift hc hpq_mem φ
  change Real.sin (θ pStar) - Real.sin (θ qStar) = Real.sin (θ pStar) + Real.sin (θ pStar + ε)
    at hsin_diff
  have hsin_p : Real.sin (θ pStar) = Real.cos δ_p := by
    rw [show θ pStar = (δ_p + Real.pi / 2) + (k : ℝ) * (2 * Real.pi) by dsimp [δ_p, target]; ring,
      Real.sin_add_int_mul_two_pi, Real.sin_add_pi_div_two]
  have hsin_p_eps : Real.sin (θ pStar + ε) = Real.cos (δ_p + ε) := by
    rw [show θ pStar + ε = ((δ_p + ε) + Real.pi / 2) + (k : ℝ) * (2 * Real.pi) by
        dsimp [δ_p, target]; ring,
      Real.sin_add_int_mul_two_pi, Real.sin_add_pi_div_two]
  have hsum_abs : |δ_p + ε| ≤ 4 * Real.pi * (ζ / totalRes c) :=
    (abs_add_le δ_p ε).trans (by linarith)
  have hcos1_quad : 1 - 2 * Real.pi ^ 2 * (ζ / totalRes c) ^ 2 ≤ Real.cos δ_p := by
    have hsq : δ_p ^ 2 ≤ (2 * Real.pi * (ζ / totalRes c)) ^ 2 := by
      rw [← sq_abs δ_p]; exact pow_le_pow_left₀ (abs_nonneg _) hδp_abs 2
    linarith [Real.one_sub_sq_div_two_le_cos (x := δ_p)]
  have hcos2_quad : 1 - 8 * Real.pi ^ 2 * (ζ / totalRes c) ^ 2 ≤ Real.cos (δ_p + ε) := by
    have hsq : (δ_p + ε) ^ 2 ≤ (4 * Real.pi * (ζ / totalRes c)) ^ 2 := by
      rw [← sq_abs (δ_p + ε)]; exact pow_le_pow_left₀ (abs_nonneg _) hsum_abs 2
    linarith [Real.one_sub_sq_div_two_le_cos (x := δ_p + ε)]
  have hζS_hi : ζ / totalRes c ≤ 1 / 8 := by rw [div_le_iff₀ hS]; linarith
  have hδp_pi4 : |δ_p| ≤ Real.pi / 4 := by nlinarith [Real.pi_pos]
  have hsum_pi2 : |δ_p + ε| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hcos1_lin : (1 / 2 : ℝ) ≤ Real.cos δ_p := by
    rw [← Real.cos_abs]
    have hmul : 2 / Real.pi * |δ_p| ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hδp_pi4 (by positivity)).trans_eq
        (by field_simp [Real.pi_pos.ne']; ring)
    linarith [Real.one_sub_mul_le_cos (abs_nonneg δ_p) (by linarith [Real.pi_pos])]
  have hcos2_lin : 0 ≤ Real.cos (δ_p + ε) := by
    rw [← Real.cos_abs]
    have hmul : 2 / Real.pi * |δ_p + ε| ≤ 1 :=
      (mul_le_mul_of_nonneg_left hsum_pi2 (by positivity)).trans_eq
        (by field_simp [Real.pi_pos.ne'])
    linarith [Real.one_sub_mul_le_cos (abs_nonneg (δ_p + ε)) hsum_pi2]
  refine ⟨pStar, qStar, hpq_mem, ?_, ?_⟩ <;>
    { change _ ≤ Real.sin (θ pStar) - Real.sin (θ qStar)
      rw [hsin_diff, hsin_p, hsin_p_eps]; linarith }

/-- **Sinusoidal-mode Fiedler jump lower bound**: for every `C₁ ≥ 0`, there exist `δ₁ > 0`,
`c_β > 0`, and `C_β > 0` such that whenever `[NeZero n]`, all conductances are positive,
`discParam c ≤ δ₁`, `maxEdgeRes c ≤ ζ ≤ totalRes c / 8`, `σ ∈ {1, -1}`, and `u₁` satisfies the
sinusoidal arclength supremum bound: (1) some `(pStar, qStar) ∈ nearAntipodalChords c ζ` satisfies
`|u₁ pStar - u₁ qStar| ≥ 2 * √(2 / n) * (1 - C_β * ((ζ / totalRes c)² + √(discParam c)))`; and
(2) every maximizer `(pHat, qHat) ∈ nearAntipodalChords c ζ` satisfies
`(u₁ pHat - u₁ qHat)² ≥ c_β / n`. -/
theorem exists_comparison_pair_and_beta1_lower_of_sin_approx {C₁ : ℝ} (hC₁ : 0 ≤ C₁) :
    ∃ δ₁ > 0, ∃ c_β > 0, ∃ C_β > 0,
      ∀ {n : ℕ} [NeZero n] {c : Fin n → ℝ} (_hc : ∀ i, 0 < c i) (_hδ : discParam c ≤ δ₁)
        {ζ : ℝ} (_hζ_lo : maxEdgeRes c ≤ ζ) (_hζ_hi : ζ ≤ totalRes c / 8)
        (φ σ : ℝ) (_hσ : σ = 1 ∨ σ = -1) (u₁ : Fin n → ℝ)
        (_hu₁ : ∀ i : Fin n,
          |u₁ i - σ * Real.sqrt (2 / (n : ℝ)) *
            Real.sin (2 * Real.pi * prefixRes c i.val / totalRes c + φ)| ≤
            C₁ * Real.sqrt (discParam c / (n : ℝ))),
        (∃ pStar qStar : Fin n, (pStar, qStar) ∈ nearAntipodalChords c ζ ∧
          2 * Real.sqrt (2 / (n : ℝ)) *
              (1 - C_β * ((ζ / totalRes c) ^ 2 + Real.sqrt (discParam c))) ≤
            |u₁ pStar - u₁ qStar|) ∧
        (∀ pHat qHat : Fin n, (pHat, qHat) ∈ nearAntipodalChords c ζ →
          (∀ pq ∈ nearAntipodalChords c ζ, |u₁ pq.1 - u₁ pq.2| ≤ |u₁ pHat - u₁ qHat|) →
          c_β / (n : ℝ) ≤ (u₁ pHat - u₁ qHat) ^ 2) := by
  let δ₁ : ℝ := (1 / (8 * (C₁ + 1))) ^ 2
  let c_β : ℝ := 1 / 8
  let C_β : ℝ := max (5 * Real.pi ^ 2) (C₁ + 1)
  refine ⟨δ₁, by positivity, c_β, by norm_num, C_β,
    lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro n _ c hc hδ ζ hζ_lo hζ_hi φ σ hσ u₁ hu₁
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  set A := Real.sqrt (2 / (n : ℝ))
  have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
  obtain ⟨pStar, qStar, hpq_mem, hsin_quad, hsin_lin⟩ :=
    exists_comparison_pair_sin_diff hc hζ_lo hζ_hi φ
  have herr_le : C₁ * Real.sqrt (discParam c / (n : ℝ)) ≤ A * (C₁ * Real.sqrt (discParam c)) :=
    (mul_le_mul_of_nonneg_left (sqrt_div_le_sqrt_two_div_mul_sqrt _ hn_pos) hC₁).trans_eq (by ring)
  have hrev_tri :=
    (abs_mode_diff_bounds hA_nn hσ ((hu₁ pStar).trans herr_le) ((hu₁ qStar).trans herr_le)).1
  have hu_comp_quad : 2 * A * (1 - C_β * ((ζ / totalRes c) ^ 2 + Real.sqrt (discParam c))) ≤
      |u₁ pStar - u₁ qStar| := by
    have hsin_abs := hsin_quad.trans (le_abs_self _)
    have hC1_le : C₁ ≤ C_β := (by linarith : C₁ ≤ C₁ + 1).trans (le_max_right _ _)
    have hcomb : 5 * Real.pi ^ 2 * (ζ / totalRes c) ^ 2 + C₁ * Real.sqrt (discParam c) ≤
        C_β * ((ζ / totalRes c) ^ 2 + Real.sqrt (discParam c)) := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right hC1_le (Real.sqrt_nonneg _))
    nlinarith
  have hu_comp_lin : (1 / 4 : ℝ) * A ≤ |u₁ pStar - u₁ qStar| := by
    have hsin_abs := hsin_lin.trans (le_abs_self _)
    have hsqrt_δ : Real.sqrt (discParam c) ≤ 1 / (8 * (C₁ + 1)) :=
      (Real.sqrt_le_sqrt hδ).trans_eq (Real.sqrt_sq (by positivity))
    have h1 : C₁ * Real.sqrt (discParam c) ≤ (C₁ + 1) * (1 / (8 * (C₁ + 1))) :=
      mul_le_mul (by linarith) hsqrt_δ (Real.sqrt_nonneg _) (by positivity)
    have h2 : (C₁ + 1) * (1 / (8 * (C₁ + 1))) = 1 / 8 := by
      field_simp [show C₁ + 1 ≠ 0 by linarith]
    nlinarith
  refine ⟨⟨pStar, qStar, hpq_mem, hu_comp_quad⟩, fun pHat qHat hpHat_mem hmax ↦ ?_⟩
  have hpHat_lo : (1 / 4 : ℝ) * A ≤ |u₁ pHat - u₁ qHat| :=
    hu_comp_lin.trans (hmax (pStar, qStar) hpq_mem)
  have hsq : ((1 / 4 : ℝ) * A) ^ 2 ≤ (u₁ pHat - u₁ qHat) ^ 2 := by
    rw [← sq_abs (u₁ pHat - u₁ qHat)]; exact pow_le_pow_left₀ (by positivity) hpHat_lo 2
  have hAsq : ((1 / 4 : ℝ) * A) ^ 2 = c_β / (n : ℝ) := by
    dsimp only [A, c_β]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  linarith

end FiedlerJumpLowerBound

/-! ### 4. Second-Mode Ratio Suppression and Modal-Jump Specialization -/

section SecondModeSuppression

variable {n : ℕ}

private lemma sin_sub_sq_add_cos_sub_sq_le_four (α β : ℝ) :
    (Real.sin α - Real.sin β) ^ 2 + (Real.cos α - Real.cos β) ^ 2 ≤ 4 := by
  nlinarith [Real.sin_sq_add_cos_sq α, Real.sin_sq_add_cos_sq β,
    Real.cos_sub α β, Real.neg_one_le_cos (α - β)]

private lemma four_mul_one_sub_two_le_sq {y E : ℝ} (hy : 2 * (1 - E) ≤ |y|) :
    4 * (1 - 2 * E) ≤ y ^ 2 := by
  rcases le_or_gt 0 (1 - E) with hnn | hneg
  · have hsq : (2 * (1 - E)) ^ 2 ≤ y ^ 2 := by
      rw [← sq_abs y]; exact pow_le_pow_left₀ (by positivity) hy 2
    nlinarith [sq_nonneg E]
  · nlinarith [sq_nonneg y]

/-- **Second-mode ratio suppression**: for any `C₁ ≥ 0` and `C₂ : ℝ`, there exist `δ₂ > 0` and
`C_rat > 0` such that whenever `[NeZero n]`, all conductances are positive, `discParam c ≤ δ₂`,
`maxEdgeRes c ≤ ζ ≤ totalRes c / 8`, `u₁` and `u₂` satisfy the sinusoidal and cosinusoidal
arclength supremum bounds with constants `C₁` and `C₂`, and `(pHat, qHat) ∈ nearAntipodalChords c ζ`
maximizes `|u₁ p - u₁ q|` over `nearAntipodalChords c ζ`, both the multiplicative bound and the
ratio bound hold for `(u₂ pHat - u₂ qHat)²` relative to `(u₁ pHat - u₁ qHat)²`. -/
theorem beta_ratio_le_of_sin_cos_approx {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (C₂ : ℝ) :
    ∃ δ₂ > 0, ∃ C_rat > 0,
      ∀ {n : ℕ} [NeZero n] {c : Fin n → ℝ} (_hc : ∀ i, 0 < c i) (_hδ : discParam c ≤ δ₂)
        {ζ : ℝ} (_hζ_lo : maxEdgeRes c ≤ ζ) (_hζ_hi : ζ ≤ totalRes c / 8)
        (φ σ τ : ℝ) (_hσ : σ = 1 ∨ σ = -1) (_hτ : τ = 1 ∨ τ = -1) (u₁ u₂ : Fin n → ℝ)
        (_hu₁ : ∀ i : Fin n,
          |u₁ i - σ * Real.sqrt (2 / (n : ℝ)) *
            Real.sin (2 * Real.pi * prefixRes c i.val / totalRes c + φ)| ≤
            C₁ * Real.sqrt (discParam c / (n : ℝ)))
        (_hu₂ : ∀ i : Fin n,
          |u₂ i - τ * Real.sqrt (2 / (n : ℝ)) *
            Real.cos (2 * Real.pi * prefixRes c i.val / totalRes c + φ)| ≤
            C₂ * Real.sqrt (discParam c / (n : ℝ)))
        (pHat qHat : Fin n) (_hpHat_mem : (pHat, qHat) ∈ nearAntipodalChords c ζ)
        (_hmax : ∀ pq ∈ nearAntipodalChords c ζ, |u₁ pq.1 - u₁ pq.2| ≤ |u₁ pHat - u₁ qHat|),
        (u₂ pHat - u₂ qHat) ^ 2 ≤
          C_rat * ((ζ / totalRes c) ^ 2 + Real.sqrt (discParam c)) * (u₁ pHat - u₁ qHat) ^ 2 ∧
        (u₂ pHat - u₂ qHat) ^ 2 / (u₁ pHat - u₁ qHat) ^ 2 ≤
          C_rat * ((ζ / totalRes c) ^ 2 + Real.sqrt (discParam c)) := by
  obtain ⟨δ₁, hδ₁_pos, c_β, hcβ_pos, C_β, hCβ_pos, hbeta1⟩ :=
    exists_comparison_pair_and_beta1_lower_of_sin_approx hC₁
  let M : ℝ := 32 * C_β + 32 * C₁ + 8 * C₂ ^ 2
  let C_rat : ℝ := M / c_β
  have hM_pos : 0 < M := by positivity
  refine ⟨min δ₁ 1, lt_min hδ₁_pos zero_lt_one, C_rat, div_pos hM_pos hcβ_pos, ?_⟩
  intro n _ c hc hδ ζ hζ_lo hζ_hi φ σ τ hσ hτ u₁ u₂ hu₁ hu₂ pHat qHat hpHat_mem hmax
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hδ_nn : 0 ≤ discParam c := discParam_nonneg (fun i ↦ (hc i).le)
  obtain ⟨⟨pStar, qStar, hpq_mem, hcomp⟩, hlower⟩ :=
    hbeta1 hc (hδ.trans (min_le_left _ _)) hζ_lo hζ_hi φ σ hσ u₁ hu₁
  have hu₁_sq_lo : c_β / (n : ℝ) ≤ (u₁ pHat - u₁ qHat) ^ 2 := hlower pHat qHat hpHat_mem hmax
  have hu₁_sq_pos : 0 < (u₁ pHat - u₁ qHat) ^ 2 :=
    lt_of_lt_of_le (div_pos hcβ_pos hn_pos) hu₁_sq_lo
  set A := Real.sqrt (2 / (n : ℝ))
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (by positivity)
  let θ : Fin n → ℝ := fun i ↦ 2 * Real.pi * prefixRes c i.val / totalRes c + φ
  have herr_u₁ : C₁ * Real.sqrt (discParam c / (n : ℝ)) ≤ A * (C₁ * Real.sqrt (discParam c)) :=
    (mul_le_mul_of_nonneg_left (sqrt_div_le_sqrt_two_div_mul_sqrt _ hn_pos) hC₁).trans_eq (by ring)
  have hu₁_hat_lo := hcomp.trans (hmax (pStar, qStar) hpq_mem)
  have hu₁_hat_hi :=
    (abs_mode_diff_bounds hA_pos.le hσ ((hu₁ pHat).trans herr_u₁) ((hu₁ qHat).trans herr_u₁)).2
  let E : ℝ :=
    C_β * ((ζ / totalRes c) ^ 2 + Real.sqrt (discParam c)) + C₁ * Real.sqrt (discParam c)
  have hsin_hat_lo : 2 * (1 - E) ≤ |Real.sin (θ pHat) - Real.sin (θ qHat)| :=
    le_of_mul_le_mul_left (a := A) (by dsimp only [E]; linarith) hA_pos
  have hcos_sq_hi : (Real.cos (θ pHat) - Real.cos (θ qHat)) ^ 2 ≤ 8 * E := by
    linarith [four_mul_one_sub_two_le_sq hsin_hat_lo,
      sin_sub_sq_add_cos_sub_sq_le_four (θ pHat) (θ qHat)]
  have hu₂_hat_hi := (abs_mode_diff_bounds hA_pos.le hτ (hu₂ pHat) (hu₂ qHat)).2
  have hu₂_sq_raw :
      (u₂ pHat - u₂ qHat) ^ 2 ≤
        (4 / (n : ℝ)) * (Real.cos (θ pHat) - Real.cos (θ qHat)) ^ 2 +
          8 * C₂ ^ 2 * (discParam c / (n : ℝ)) := by
    set X := A * |Real.cos (θ pHat) - Real.cos (θ qHat)|
    set Y := 2 * (C₂ * Real.sqrt (discParam c / (n : ℝ)))
    have hsq1 : (u₂ pHat - u₂ qHat) ^ 2 ≤ (X + Y) ^ 2 := by
      rw [← sq_abs (u₂ pHat - u₂ qHat)]; exact pow_le_pow_left₀ (abs_nonneg _) hu₂_hat_hi 2
    have hsq2 : (X + Y) ^ 2 ≤ 2 * X ^ 2 + 2 * Y ^ 2 := by nlinarith [sq_nonneg (X - Y)]
    have hX2 : 2 * X ^ 2 = (4 / (n : ℝ)) * (Real.cos (θ pHat) - Real.cos (θ qHat)) ^ 2 := by
      dsimp only [X, A]; rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]; ring
    have hY2 : 2 * Y ^ 2 = 8 * C₂ ^ 2 * (discParam c / (n : ℝ)) := by
      dsimp only [Y]; rw [show (2 * (C₂ * Real.sqrt (discParam c / (n : ℝ)))) ^ 2 =
        4 * C₂ ^ 2 * Real.sqrt (discParam c / (n : ℝ)) ^ 2 by ring, Real.sq_sqrt (by positivity)]
      ring
    linarith
  have hδ_le_sqrt : discParam c ≤ Real.sqrt (discParam c) := by
    have hsqrt_le1 : Real.sqrt (discParam c) ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (hδ.trans (min_le_right _ _))
    nlinarith [Real.sq_sqrt hδ_nn, Real.sqrt_nonneg (discParam c)]
  have hu₂_sq_M :
      (u₂ pHat - u₂ qHat) ^ 2 ≤
        M * ((ζ / totalRes c) ^ 2 + Real.sqrt (discParam c)) / (n : ℝ) := by
    have hnum_le : 4 * (Real.cos (θ pHat) - Real.cos (θ qHat)) ^ 2 + 8 * C₂ ^ 2 * discParam c ≤
        M * ((ζ / totalRes c) ^ 2 + Real.sqrt (discParam c)) := by
      have h4cos : 4 * (Real.cos (θ pHat) - Real.cos (θ qHat)) ^ 2 ≤
          32 * C_β * ((ζ / totalRes c) ^ 2 + Real.sqrt (discParam c)) +
            32 * C₁ * Real.sqrt (discParam c) := by dsimp only [E] at hcos_sq_hi; linarith
      have h8C2 : 8 * C₂ ^ 2 * discParam c ≤ 8 * C₂ ^ 2 * Real.sqrt (discParam c) :=
        mul_le_mul_of_nonneg_left hδ_le_sqrt (by positivity)
      have hnn1 : 0 ≤ (ζ / totalRes c) ^ 2 := sq_nonneg _
      have hnn2 : 0 ≤ 32 * C₁ + 8 * C₂ ^ 2 := by positivity
      dsimp only [M]; nlinarith
    have hdiv_le := div_le_div_of_nonneg_right hnum_le hn_pos.le
    have hrew : (4 / (n : ℝ)) * (Real.cos (θ pHat) - Real.cos (θ qHat)) ^ 2 +
        8 * C₂ ^ 2 * (discParam c / (n : ℝ)) =
        (4 * (Real.cos (θ pHat) - Real.cos (θ qHat)) ^ 2 + 8 * C₂ ^ 2 * discParam c) / (n : ℝ) :=
      by ring
    linarith
  have hinv_n : 1 / (n : ℝ) ≤ (u₁ pHat - u₁ qHat) ^ 2 / c_β := by
    rw [div_le_div_iff₀ hn_pos hcβ_pos]; linarith [(div_le_iff₀ hn_pos).mp hu₁_sq_lo]
  have hmul_bound :
      (u₂ pHat - u₂ qHat) ^ 2 ≤
        C_rat * ((ζ / totalRes c) ^ 2 + Real.sqrt (discParam c)) * (u₁ pHat - u₁ qHat) ^ 2 := by
    have hfac_nn : 0 ≤ M * ((ζ / totalRes c) ^ 2 + Real.sqrt (discParam c)) :=
      mul_nonneg hM_pos.le (add_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
    calc (u₂ pHat - u₂ qHat) ^ 2
        ≤ M * ((ζ / totalRes c) ^ 2 + Real.sqrt (discParam c)) * (1 / (n : ℝ)) := by
          rw [mul_one_div]; exact hu₂_sq_M
      _ ≤ M * ((ζ / totalRes c) ^ 2 + Real.sqrt (discParam c)) * ((u₁ pHat - u₁ qHat) ^ 2 / c_β) :=
          mul_le_mul_of_nonneg_left hinv_n hfac_nn
      _ = C_rat * ((ζ / totalRes c) ^ 2 + Real.sqrt (discParam c)) * (u₁ pHat - u₁ qHat) ^ 2 := by
          dsimp only [C_rat]; ring
  exact ⟨hmul_bound, (div_le_iff₀ hu₁_sq_pos).mpr hmul_bound⟩

/-- Unified modal-jump package in terms of `modalBeta` for `3 ≤ n` and `IsBoundedConductance κ c`:
combines nonemptiness and admissibility of `nearAntipodalChords c ζ`, the comparison-pair lower
bound, the `c_β / n` maximizer lower bound, and second-mode suppression. -/
theorem modalBeta_antipodal_suppression {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (C₂ : ℝ) :
    ∃ δ₀ > 0, ∃ c_β > 0, ∃ C_β > 0, ∃ C_rat > 0,
      ∀ {n : ℕ} (hn : 3 ≤ n) {κ : ℝ} {c : Fin n → ℝ} (_hc : IsBoundedConductance κ c)
        (_hδ : discParam c ≤ δ₀) {ζ : ℝ} (_hζ_lo : maxEdgeRes c ≤ ζ)
        (_hζ_hi : ζ ≤ totalRes c / 8) (φ σ τ : ℝ) (_hσ : σ = 1 ∨ σ = -1) (_hτ : τ = 1 ∨ τ = -1)
        (u : Fin n → Fin n → ℝ)
        (_hu₁ : ∀ i : Fin n,
          |u ⟨1, by omega⟩ i - σ * Real.sqrt (2 / (n : ℝ)) *
            Real.sin (2 * Real.pi * prefixRes c i.val / totalRes c + φ)| ≤
            C₁ * Real.sqrt (discParam c / (n : ℝ)))
        (_hu₂ : ∀ i : Fin n,
          |u ⟨2, by omega⟩ i - τ * Real.sqrt (2 / (n : ℝ)) *
            Real.cos (2 * Real.pi * prefixRes c i.val / totalRes c + φ)| ≤
            C₂ * Real.sqrt (discParam c / (n : ℝ))),
        (nearAntipodalChords c ζ).Nonempty ∧
        (∀ pq ∈ nearAntipodalChords c ζ, s(pq.1, pq.2) ∈ admissibleChords n) ∧
        (∃ pStar qStar : Fin n, (pStar, qStar) ∈ nearAntipodalChords c ζ ∧
          2 * Real.sqrt (2 / (n : ℝ)) *
              (1 - C_β * ((ζ / totalRes c) ^ 2 + Real.sqrt (discParam c))) ≤
            |modalBeta u pStar qStar ⟨1, by omega⟩|) ∧
        (∀ pHat qHat : Fin n, (pHat, qHat) ∈ nearAntipodalChords c ζ →
          (∀ pq ∈ nearAntipodalChords c ζ,
            |modalBeta u pq.1 pq.2 ⟨1, by omega⟩| ≤ |modalBeta u pHat qHat ⟨1, by omega⟩|) →
          c_β / (n : ℝ) ≤ modalBeta u pHat qHat ⟨1, by omega⟩ ^ 2 ∧
          modalBeta u pHat qHat ⟨2, by omega⟩ ^ 2 ≤
            C_rat * ((ζ / totalRes c) ^ 2 + Real.sqrt (discParam c)) *
              modalBeta u pHat qHat ⟨1, by omega⟩ ^ 2 ∧
          modalBeta u pHat qHat ⟨2, by omega⟩ ^ 2 / modalBeta u pHat qHat ⟨1, by omega⟩ ^ 2 ≤
            C_rat * ((ζ / totalRes c) ^ 2 + Real.sqrt (discParam c))) := by
  obtain ⟨δ₁, hδ₁_pos, c_β, hcβ_pos, C_β, hCβ_pos, hbeta1⟩ :=
    exists_comparison_pair_and_beta1_lower_of_sin_approx hC₁
  obtain ⟨δ₂, hδ₂_pos, C_rat, hCrat_pos, hrat⟩ := beta_ratio_le_of_sin_cos_approx hC₁ C₂
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, c_β, hcβ_pos, C_β, hCβ_pos, C_rat, hCrat_pos, ?_⟩
  intro n hn κ c hc hδ ζ hζ_lo hζ_hi φ σ τ hσ hτ u hu₁ hu₂
  let _ : NeZero n := ⟨by omega⟩
  have h1 := hbeta1 hc.pos (hδ.trans (min_le_left _ _)) hζ_lo hζ_hi φ σ hσ (u ⟨1, by omega⟩) hu₁
  refine ⟨nearAntipodalChords_nonempty hc.pos hζ_lo,
    fun pq hpq ↦ (mem_admissibleChords_of_nearAntipodal_interval hc.pos hζ_lo hζ_hi hpq).1,
    ?_, ?_⟩
  · obtain ⟨pStar, qStar, hpq_mem, hcomp⟩ := h1.1
    exact ⟨pStar, qStar, hpq_mem, by rwa [modalBeta_def]⟩
  · intro pHat qHat hpHat_mem hmax
    simp only [modalBeta_def] at hmax ⊢
    have hlo := h1.2 pHat qHat hpHat_mem hmax
    have hr := hrat hc.pos (hδ.trans (min_le_right _ _)) hζ_lo hζ_hi φ σ τ hσ hτ
      (u ⟨1, by omega⟩) (u ⟨2, by omega⟩) hu₁ hu₂ pHat qHat hpHat_mem hmax
    exact ⟨hlo, hr.1, hr.2⟩

end SecondModeSuppression

end Papers.arxiv_2605_24479

end
