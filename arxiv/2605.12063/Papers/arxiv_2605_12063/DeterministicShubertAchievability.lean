module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malhar A. Managoli, Vinod M. Prabhakaran,
   "Memory Constrained Adversarial Hypothesis Testing", arXiv:2605.12063 (v2),
   https://arxiv.org/abs/2605.12063. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_12063/README.md.
-/

public import Papers.arxiv_2605_12063.DeterministicBergAchievability
import Papers.arxiv_2605_12063.DeterministicCoupling
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Shubert–Anderson Automaton and Deterministic Binary Achievability

Formalizes `fig:automata_Shubert`, reversal symmetry, harmonic absorption, Theorem 5, and
Theorem 7 of Managoli and Prabhakaran (`arXiv:2605.12063v2`)
under standard Lean axioms.

## Main declarations
* `adv_bin_det_achievability_real`, `adv_bin_det_achievability`: asymmetric composite Bernoulli
  interval deterministic exponent lower bound.
* `shubertDFSM`, `isMonotoneDFSM_shubertDFSM`, `shubertDFSM_trans_rev`,
  `stateProb_shubertDFSM_rev`: Shubert–Anderson `(2 * c + 3)`-state automaton, joint monotonicity,
  and bit-flip reversal symmetry.
* `shubertHarmonic`, `branchAsymptoticError_shubertDFSM_one`,
  `branchAsymptoticError_shubertDFSM_zero`, `shubertDFSM_singleton_risk_le`: harmonic absorption
  and transient decay bounds.
* `shubertExponent`, `realDetErrorExponent_sym_ber_ge`, `nonAdv_sym_bin_det_achievability`,
  `adv_bin_det_sym_achievability_real`, `adv_bin_det_sym_achievability`: symmetric singleton and
  composite Bernoulli interval exponent lower bounds.

## Source correspondence
* `journal_version.tex` (`arXiv:2605.12063v2`), Section VII:
  - Theorem 5 (`\label{thm:non_adv_sym_bin_det_achievability}`, lines 659–666) &
    `fig:automata_Shubert` (lines 780–847): `shubertDFSM`, `shubertExponent`,
    `nonAdv_sym_bin_det_achievability`.
  - Theorem 7 (`\label{thm:adv_bin_det_achievability}`, lines 680–848):
    `adv_bin_det_achievability`, `adv_bin_det_sym_achievability`.

## Formalization notes
None.
-/

public section
namespace Papers.arxiv_2605_12063
open Finset Filter ProbabilityTheory Topology
open scoped ENNReal NNReal

/-! ### Section 1: Adversarial Binary Asymmetric Case -/

private lemma ber_exponents_of_eventually {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q)
    (hq1 : q < 1) {P0 P1 : Set (Fin 2 → ℝ)} (h0 : berDist p ∈ P0) (h1 : berDist q ∈ P1)
    (hP0 : P0 ⊆ probSimplex (Fin 2)) (hP1 : P1 ⊆ probSimplex (Fin 2)) {E : ℝ}
    (hE : ∀ L < E, ∀ᶠ S : ℕ in atTop, detMinimaxRisk P0 P1 S ≤ Real.exp (-L * (S : ℝ))) :
    E ≤ realDetErrorExponent P0 P1 ∧ (E : EReal) ≤ detErrorExponent P0 P1 :=
  ⟨le_realDetErrorExponent_ber_of_eventually_le_exp hp0 hp1 hq0 hq1 h0 h1 hP0 hP1 hE,
    le_detErrorExponent_ber_of_eventually_le_exp hp0 hp1 hq0 hq1 h0 h1 hP0 hP1 hE⟩
private lemma adv_berg_exponents {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q < 1) :
    bergExponent p q ≤ realDetErrorExponent (berIntervalP0 p) (berIntervalP1 q) ∧
      (bergExponent p q : EReal) ≤ detErrorExponent (berIntervalP0 p) (berIntervalP1 q) := by
  have hP0 := (isHypothesisSet_berIntervalP0 hp0.le (hpq.trans hq1).le).subset_probSimplex
  have hP1 := (isHypothesisSet_berIntervalP1 (hp0.trans hpq).le hq1.le).subset_probSimplex
  exact ber_exponents_of_eventually hp0 (hpq.trans hq1) (hp0.trans hpq) hq1
    (berDist_mem_berIntervalP0 hp0.le) (berDist_mem_berIntervalP1 hq1.le) hP0 hP1 fun _ hL ↦
      (bergDFSM_eventual_risk_bound hp0 hpq hq1 hL).mono fun _ ⟨a, b, ha, hb, hS, hrisk⟩ ↦ by
        subst hS; exact (detMinimaxRisk_le ⟨berDist p, berDist_mem_berIntervalP0 hp0.le⟩
          ⟨berDist q, berDist_mem_berIntervalP1 hq1.le⟩ hP0 hP1 (bergDFSM a b ha hb)).trans
          ((detectorRisk_berInterval_le_singleton_of_isMonotoneDFSM (isMonotoneDFSM_bergDFSM a b
            ha hb) hp0.le (hpq.trans hq1).le (hp0.trans hpq).le hq1.le).trans hrisk)

/-- Real-valued deterministic error-exponent lower bound `bergExponent p q` for composite binary
intervals `(berIntervalP0 p, berIntervalP1 q)` when `0 < p < q < 1`. -/
theorem adv_bin_det_achievability_real {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q < 1) :
    bergExponent p q ≤ realDetErrorExponent (berIntervalP0 p) (berIntervalP1 q) :=
  (adv_berg_exponents hp0 hpq hq1).1

/-- Extended-real deterministic error-exponent lower bound `(bergExponent p q : EReal)` for
composite binary intervals `(berIntervalP0 p, berIntervalP1 q)` when `0 < p < q < 1`. -/
theorem adv_bin_det_achievability {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q < 1) :
    (bergExponent p q : EReal) ≤ detErrorExponent (berIntervalP0 p) (berIntervalP1 q) :=
  (adv_berg_exponents hp0 hpq hq1).2

/-! ### Section 2: Shubert–Anderson (1973) Automaton and Reversal Symmetry -/

/-- The Shubert–Anderson (1973) `(2 * c + 3)`-state deterministic FSM (`fig:automata_Shubert`). -/
def shubertDFSM (c k : ℕ) (hk : k ≤ c) : DFSM (2 * c + 3) (Fin 2) where
  trans s x := have hs_lt := s.isLt
    if s.val = 0 then ⟨0, by omega⟩ else if htop : s.val = 2 * c + 2 then ⟨2 * c + 2, by omega⟩
    else if x = 1 then if c + 1 ≤ s.val then ⟨s.val + 1, by omega⟩
      else ⟨max (s.val + 1) (c + 1 - k), by have hkc := hk; omega⟩
    else if s.val ≤ c + 1 then ⟨s.val - 1, by omega⟩ else ⟨min (s.val - 1) (c + 1 + k), by omega⟩
  decide s := if c + 1 ≤ s.val then 1 else 0
  init := ⟨c + 1, by omega⟩

private lemma shubertDFSM_trans_val (c k : ℕ) (hk : k ≤ c) (s : Fin (2 * c + 3)) (x : Fin 2) :
    ((shubertDFSM c k hk).trans s x).val =
      if s.val = 0 then 0 else if s.val = 2 * c + 2 then 2 * c + 2
      else if x = 1 then if c + 1 ≤ s.val then s.val + 1 else max (s.val + 1) (c + 1 - k)
      else if s.val ≤ c + 1 then s.val - 1 else min (s.val - 1) (c + 1 + k) := by
  dsimp [shubertDFSM]; split_ifs <;> rfl

@[simp] theorem shubertDFSM_decide (c k : ℕ) (hk : k ≤ c) (s : Fin (2 * c + 3)) :
    (shubertDFSM c k hk).decide s = if c + 1 ≤ s.val then 1 else 0 := by rfl
@[simp] theorem shubertDFSM_init (c k : ℕ) (hk : k ≤ c) :
    (shubertDFSM c k hk).init = ⟨c + 1, by omega⟩ := by rfl

/-- The Shubert–Anderson automaton is jointly monotone. -/
theorem isMonotoneDFSM_shubertDFSM (c k : ℕ) (hk : k ≤ c) :
    IsMonotoneDFSM (shubertDFSM c k hk) where
  trans_mono_state {s s'} hs x := by
    have := s.isLt; have := s'.isLt; rw [Fin.le_def] at hs ⊢
    fin_cases x <;> simp only [shubertDFSM_trans_val] <;> split_ifs <;> omega
  trans_mono_input s := by
    have := s.isLt; rw [Fin.le_def]; simp only [shubertDFSM_trans_val]; split_ifs <;> omega
  decide_mono {s s'} hs := by
    rw [Fin.le_def] at hs; simp only [shubertDFSM_decide]; split_ifs <;> omega

/-- State-reversal equivariance of `shubertDFSM` under bit-flipping `x ↦ 1 - x`. -/
theorem shubertDFSM_trans_rev (c k : ℕ) (hk : k ≤ c) (s : Fin (2 * c + 3)) (x : Fin 2) :
    (shubertDFSM c k hk).trans (Fin.rev s) (1 - x) =
      Fin.rev ((shubertDFSM c k hk).trans s x) := by
  have := s.isLt; fin_cases x <;> ext <;>
    simp only [Fin.val_rev, shubertDFSM_trans_val] <;> split_ifs <;> omega

/-- Reversal symmetry of `shubertDFSM` occupation probabilities (`Ber(p)` vs `Ber(1 - p)`). -/
theorem stateProb_shubertDFSM_rev (c k : ℕ) (hk : k ≤ c) {P0 P1 : Set (Fin 2 → ℝ)} {p : ℝ}
    (hp : berDist p ∈ P0) (hq : berDist (1 - p) ∈ P1) : ∀ (n : ℕ) (s : Fin (2 * c + 3)),
      stateProb (shubertDFSM c k hk).toDetector
          (constAdvStrategy _ (berDist p) hp) n (Fin.rev s) =
        stateProb (shubertDFSM c k hk).toDetector (constAdvStrategy _ (berDist (1 - p)) hq) n s
  | 0, s => by
      have := s.isLt; simp only [stateProb_zero, DFSM.toDetector_init, shubertDFSM_init,
        Fin.ext_iff, Fin.val_rev]
      split_ifs <;> first | rfl | omega
  | n + 1, s => by
      rw [stateProb_constAdvStrategy_succ, stateProb_constAdvStrategy_succ,
        ← Equiv.sum_comp (Fin.revPerm (n := 2 * c + 3))]
      refine sum_congr rfl fun u _ ↦ ?_
      have h0 : (shubertDFSM c k hk).trans (Fin.rev u) 0 = _ := shubertDFSM_trans_rev c k hk u 1
      have h1 : (shubertDFSM c k hk).trans (Fin.rev u) 1 = _ := shubertDFSM_trans_rev c k hk u 0
      simp only [Fin.revPerm_apply, stateProb_shubertDFSM_rev c k hk hp hq n u]
      congr 1; simp only [Fin.sum_univ_two, berDist_apply_zero, berDist_apply_one,
        DFSM.toDetector_trans, h0, h1, Fin.rev_inj]; ring

/-! ### Section 3: Exact Harmonic Absorption and Transient Decay -/

/-- Exact probability of absorption at state `0` from state `s` under i.i.d. `Ber(1 - p)`. -/
noncomputable def shubertHarmonic (c k : ℕ) (p : ℝ) (s : Fin (2 * c + 3)) : ℝ :=
  let q := 1 - p; let ρ := q / p; let sS2k := ∑ m ∈ Icc 1 (2 * k), ρ ^ m
  let sDenom := p ^ (c - k) * (1 + q ^ (c - k) * sS2k) + q ^ (c - k) * ρ ^ (2 * k + 1)
  let sA := p ^ (c - k) / sDenom; let sB := sA * (1 + q ^ (c - k) * sS2k)
  if s.val = 2 * c + 2 then 0 else if c + 1 + k < s.val then sA * (1 - q ^ (2 * c + 2 - s.val))
  else if c + 1 - k ≤ s.val then sA * (1 + q ^ (c - k) * ∑ m ∈ Icc 1 (c + 1 + k - s.val), ρ ^ m)
  else sB + p ^ s.val * (1 - sB)

theorem shubertHarmonic_def (c k : ℕ) (p : ℝ) (s : Fin (2 * c + 3)) :
    shubertHarmonic c k p s =
      let q := 1 - p; let ρ := q / p; let sS2k := ∑ m ∈ Icc 1 (2 * k), ρ ^ m
      let sDenom := p ^ (c - k) * (1 + q ^ (c - k) * sS2k) + q ^ (c - k) * ρ ^ (2 * k + 1)
      let sA := p ^ (c - k) / sDenom; let sB := sA * (1 + q ^ (c - k) * sS2k)
      if s.val = 2 * c + 2 then 0
      else if c + 1 + k < s.val then sA * (1 - q ^ (2 * c + 2 - s.val))
      else if c + 1 - k ≤ s.val then sA * (1 + q ^ (c - k) * ∑ m ∈ Icc 1 (c + 1 + k - s.val),
        ρ ^ m) else sB + p ^ s.val * (1 - sB) := by rfl

private noncomputable def shS (p : ℝ) (u : ℕ) : ℝ := ∑ m ∈ Icc 1 u, ((1 - p) / p) ^ m
private noncomputable def shDenom (c k : ℕ) (p : ℝ) : ℝ := p ^ (c - k) *
  (1 + (1 - p) ^ (c - k) * shS p (2 * k)) + (1 - p) ^ (c - k) * ((1 - p) / p) ^ (2 * k + 1)
private noncomputable def shA (c k : ℕ) (p : ℝ) : ℝ := p ^ (c - k) / shDenom c k p
private noncomputable def shB (c k : ℕ) (p : ℝ) : ℝ :=
  shA c k p * (1 + (1 - p) ^ (c - k) * shS p (2 * k))
private lemma shS_succ (p : ℝ) (u : ℕ) : shS p (u + 1) = shS p u + ((1 - p) / p) ^ (u + 1) := by
  dsimp [shS]; rw [Finset.sum_Icc_succ_top (by omega)]
private lemma shS_nonneg {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2) (u : ℕ) : 0 ≤ shS p u :=
  sum_nonneg fun _ _ ↦ pow_nonneg (div_nonneg (by linarith) hp0.le) _
private lemma shS_recurrence {p : ℝ} (hp0 : 0 < p) (u : ℕ) (hu : 1 ≤ u) :
    p * shS p (u + 1) + (1 - p) * shS p (u - 1) = shS p u := by
  have hp_ne := hp0.ne'; rw [shS_succ p u, show shS p u = shS p (u - 1) + ((1 - p) / p) ^ u by
    simpa [Nat.sub_add_cancel hu] using shS_succ p (u - 1), pow_succ ((1 - p) / p) u]
  field_simp; ring
private lemma shHarmonic_pos_aux (c k : ℕ) {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2) :
    0 < shDenom c k p ∧ 0 < shA c k p ∧ shA c k p ≤ shB c k p ∧ shB c k p < 1 ∧
      1 - shB c k p = (1 - p) ^ (c - k) * ((1 - p) / p) ^ (2 * k + 1) / shDenom c k p := by
  have hq0 : 0 < 1 - p := (by linarith); have hS0 := shS_nonneg hp0 hp_half (2 * k)
  have hden : 0 < shDenom c k p := add_pos (mul_pos (pow_pos hp0 _) (by positivity))
    (mul_pos (pow_pos hq0 _) (pow_pos (div_pos hq0 hp0) _))
  have hsub : 1 - shB c k p = (1 - p) ^ (c - k) * ((1 - p) / p) ^ (2 * k + 1) / shDenom c k p := by
    have hne := hden.ne'; dsimp [shB, shA]; field_simp; dsimp [shDenom]; ring
  exact ⟨hden, div_pos (pow_pos hp0 _) hden, le_mul_of_one_le_right
    (div_pos (pow_pos hp0 _) hden).le (by nlinarith [pow_pos hq0 (c - k)]),
    by linarith [show 0 < 1 - shB c k p from hsub ▸ by positivity], hsub⟩
private lemma shubertHarmonic_ge_hi {c k : ℕ} {p : ℝ} {s : Fin (2 * c + 3)}
    (hs : c + 1 + k < s.val) :
    shubertHarmonic c k p s = shA c k p * (1 - (1 - p) ^ (2 * c + 2 - s.val)) := by
  dsimp [shubertHarmonic, shA, shDenom, shS]; by_cases htop : s.val = 2 * c + 2 <;> simp [htop, hs]
private lemma shubertHarmonic_mid {c k : ℕ} (hk : k ≤ c) {p : ℝ} {s : Fin (2 * c + 3)}
    (hs1 : c + 1 - k ≤ s.val) (hs2 : s.val ≤ c + 1 + k) : shubertHarmonic c k p s =
      shA c k p * (1 + (1 - p) ^ (c - k) * shS p (c + 1 + k - s.val)) := by
  dsimp [shubertHarmonic, shA, shDenom, shS]
  simp [show s.val ≠ 2 * c + 2 by omega, show ¬ c + 1 + k < s.val by omega, hs1]
private lemma shubertHarmonic_lo {c k : ℕ} {p : ℝ} {s : Fin (2 * c + 3)} (hs : s.val < c + 1 - k) :
    shubertHarmonic c k p s = shB c k p + p ^ s.val * (1 - shB c k p) := by
  dsimp [shubertHarmonic, shB, shA, shDenom, shS]; simp [show s.val ≠ 2 * c + 2 by omega,
    show ¬ c + 1 + k < s.val by omega, show ¬ c + 1 - k ≤ s.val by omega]
private lemma shubertHarmonic_mem_Icc (c k : ℕ) (hk : k ≤ c) {p : ℝ} (hp0 : 0 < p)
    (hp_half : p < 1 / 2) (s : Fin (2 * c + 3)) :
    0 ≤ shubertHarmonic c k p s ∧ shubertHarmonic c k p s ≤ 1 := by
  obtain ⟨_, hA0, hAB, hB1, _⟩ := shHarmonic_pos_aux c k hp0 hp_half
  have hq0 : 0 < 1 - p := by linarith
  by_cases hhi : c + 1 + k < s.val
  · rw [shubertHarmonic_ge_hi hhi]
    have hq1 : (1 - p) ^ (2 * c + 2 - s.val) ≤ 1 := pow_le_one₀ hq0.le (by linarith)
    exact ⟨mul_nonneg hA0.le (sub_nonneg.mpr hq1), (mul_le_of_le_one_left (sub_nonneg.mpr hq1)
      (hAB.trans hB1.le)).trans (sub_le_self 1 (pow_nonneg hq0.le _))⟩
  · by_cases hmid : c + 1 - k ≤ s.val
    · rw [shubertHarmonic_mid hk hmid (by omega)]
      have hqck := pow_nonneg hq0.le (c - k)
      have hle : shS p (c + 1 + k - s.val) ≤ shS p (2 * k) := sum_le_sum_of_subset_of_nonneg
        (Icc_subset_Icc_right (by omega)) fun _ _ _ ↦ pow_nonneg (div_nonneg hq0.le hp0.le) _
      exact ⟨mul_nonneg hA0.le (add_nonneg zero_le_one (mul_nonneg hqck
        (shS_nonneg hp0 hp_half _))), (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hle hqck)) hA0.le).trans hB1.le⟩
    · rw [shubertHarmonic_lo (by omega)]
      have hp1 : p ^ s.val ≤ 1 := pow_le_one₀ hp0.le (by linarith)
      exact ⟨add_nonneg (hA0.le.trans hAB) (mul_nonneg (pow_nonneg hp0.le _) (by linarith)), by
        linarith [mul_le_of_le_one_left (by linarith : 0 ≤ 1 - shB c k p) hp1]⟩

/-- Non-negativity of `shubertHarmonic`. -/
theorem shubertHarmonic_nonneg (c k : ℕ) (hk : k ≤ c) {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2)
    (s : Fin (2 * c + 3)) : 0 ≤ shubertHarmonic c k p s :=
  (shubertHarmonic_mem_Icc c k hk hp0 hp_half s).1
/-- Upper bound `shubertHarmonic c k p s ≤ 1`. -/
theorem shubertHarmonic_le_one (c k : ℕ) (hk : k ≤ c) {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2)
    (s : Fin (2 * c + 3)) : shubertHarmonic c k p s ≤ 1 :=
  (shubertHarmonic_mem_Icc c k hk hp0 hp_half s).2

/-- Harmonicity of `shubertHarmonic` under `shubertDFSM` transitions and `Ber(1 - p)` inputs. -/
theorem shubertHarmonic_eq_expected {c k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ c) {p : ℝ}
    (hp0 : 0 < p) (hp_half : p < 1 / 2) (s : Fin (2 * c + 3)) :
    shubertHarmonic c k p s = p * shubertHarmonic c k p ((shubertDFSM c k hk).trans s 0) +
      (1 - p) * shubertHarmonic c k p ((shubertDFSM c k hk).trans s 1) := by
  obtain ⟨hden, _, _, _, h1B⟩ := shHarmonic_pos_aux c k hp0 hp_half
  have hp_ne := hp0.ne'; have hden_ne := hden.ne'; have hs_lt := s.isLt
  have hS0 : shS p 0 = 0 := by simp [shS]
  have htr (x v) (hv : v < 2 * c + 3) (h : (if s.val = 0 then 0 else if s.val = 2 * c + 2 then
      2 * c + 2 else if x = 1 then if c + 1 ≤ s.val then s.val + 1 else max (s.val + 1)
      (c + 1 - k) else if s.val ≤ c + 1 then s.val - 1 else min (s.val - 1) (c + 1 + k)) = v) :
      (shubertDFSM c k hk).trans s x = ⟨v, hv⟩ :=
    Fin.ext ((shubertDFSM_trans_val c k hk s x).trans h)
  have hm {v hv} (h1 : c + 1 - k ≤ v) (h2 : v ≤ c + 1 + k) : shubertHarmonic c k p ⟨v, hv⟩ =
      shA c k p * (1 + (1 - p) ^ (c - k) * shS p (c + 1 + k - v)) := shubertHarmonic_mid hk h1 h2
  have hl {v hv} (h1 : v < c + 1 - k) : shubertHarmonic c k p ⟨v, hv⟩ =
      shB c k p + p ^ v * (1 - shB c k p) := shubertHarmonic_lo h1
  have hh {v hv} (h1 : c + 1 + k < v) : shubertHarmonic c k p ⟨v, hv⟩ =
      shA c k p * (1 - (1 - p) ^ (2 * c + 2 - v)) := shubertHarmonic_ge_hi h1
  by_cases hs_end : s.val = 0 ∨ s.val = 2 * c + 2
  · simp_rw [show ∀ x, (shubertDFSM c k hk).trans s x = s from fun x ↦
      Fin.ext (by rw [shubertDFSM_trans_val]; rcases hs_end with h | h <;> simp [h])]; ring
  · by_cases hlo : s.val < c + 1 - k
    · rw [htr 0 (s.val - 1) (by omega) (by split_ifs <;> omega), htr 1 (c + 1 - k) (by omega)
        (by split_ifs <;> omega), shubertHarmonic_lo hlo, hl (by omega), hm (by omega) (by omega),
        show c + 1 + k - (c + 1 - k) = 2 * k by omega,
        show p ^ s.val = p * p ^ (s.val - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
      change shB c k p + _ = p * (shB c k p + _) + (1 - p) * shB c k p; ring
    · by_cases hbdL : s.val = c + 1 - k
      · have hS2k : shS p (2 * k) = shS p (2 * k - 1) + ((1 - p) / p) ^ (2 * k) := by
          simpa [Nat.sub_add_cancel (by omega : 1 ≤ 2 * k)] using shS_succ p (2 * k - 1)
        rw [htr 0 (c - k) (by omega) (by split_ifs <;> omega), htr 1 (c + 2 - k) (by omega)
          (by split_ifs <;> omega), shubertHarmonic_mid hk (by omega) (by omega), hl (by omega),
          hm (by omega) (by omega), show c + 1 + k - s.val = 2 * k by omega, show c + 1 + k -
          (c + 2 - k) = 2 * k - 1 by omega, h1B, shB, shA, hS2k, pow_succ]; field_simp; ring
      · by_cases hmid : s.val < c + 1 + k
        · set u := c + 1 + k - s.val
          rw [htr 0 (s.val - 1) (by omega) (by split_ifs <;> omega), htr 1 (s.val + 1) (by omega)
            (by split_ifs <;> omega), shubertHarmonic_mid hk (by omega) (by omega), hm (by omega)
            (by omega), hm (by omega) (by omega), show c + 1 + k - (s.val - 1) = u + 1 by omega,
            show c + 1 + k - (s.val + 1) = u - 1 by omega, ← shS_recurrence hp0 u (by omega)]; ring
        · by_cases hbdR : s.val = c + 1 + k
          · rw [htr 0 (c + k) (by omega) (by split_ifs <;> omega), htr 1 (c + 2 + k) (by omega)
              (by split_ifs <;> omega), shubertHarmonic_mid hk (by omega) (by omega),
              hm (by omega) (by omega), hh (by omega), show c + 1 + k - s.val = 0 by omega,
              show c + 1 + k - (c + k) = 1 by omega, show 2 * c + 2 - (c + 2 + k) = c - k by omega,
              hS0, show shS p 1 = (1 - p) / p from by simp [shS]]; field_simp; ring
          · rw [htr 0 (c + 1 + k) (by omega) (by split_ifs <;> omega), htr 1 (s.val + 1)
              (by omega) (by split_ifs <;> omega), shubertHarmonic_ge_hi (by omega),
              hm (by omega) (by omega), hh (by omega), Nat.sub_self, hS0,
              show 2 * c + 2 - s.val = (2 * c + 2 - (s.val + 1)) + 1 by omega, pow_succ']; ring

private lemma sum_stateProb_mul_step {S : ℕ} (D : DFSM S (Fin 2)) {P : Set (Fin 2 → ℝ)}
    {r : ℝ} (hr : berDist r ∈ P) (n : ℕ) (φ : Fin S → ℝ) :
    ∑ t : Fin S, stateProb D.toDetector (constAdvStrategy S (berDist r) hr) (n + 1) t * φ t =
      ∑ s : Fin S, stateProb D.toDetector (constAdvStrategy S (berDist r) hr) n s *
        ((1 - r) * φ (D.trans s 0) + r * φ (D.trans s 1)) := by
  simp_rw [stateProb_constAdvStrategy_succ, sum_mul]; rw [sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_; simp_rw [mul_sum, sum_mul]; rw [sum_comm]
  simp only [DFSM.toDetector_trans, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq,
    mem_univ, ↓reduceIte, Fin.sum_univ_two, berDist_apply_zero, berDist_apply_one]; ring

/-- Conservation of `shubertHarmonic` along `shubertDFSM` under `Ber(1 - p)`. -/
theorem sum_stateProb_mul_shubertHarmonic {c k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ c)
    {P : Set (Fin 2 → ℝ)} {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2)
    (hq : berDist (1 - p) ∈ P) (n : ℕ) :
    ∑ s : Fin (2 * c + 3), stateProb (shubertDFSM c k hk).toDetector
        (constAdvStrategy _ (berDist (1 - p)) hq) n s * shubertHarmonic c k p s =
      shubertHarmonic c k p ⟨c + 1, by omega⟩ := by
  induction n with | zero => simp [stateProb_zero, shubertDFSM_init] | succ n ih =>
    rw [sum_stateProb_mul_step (shubertDFSM c k hk) hq n (shubertHarmonic c k p)]
    simpa [show 1 - (1 - p) = p by ring, ← shubertHarmonic_eq_expected hk1 hk hp0 hp_half] using ih

private lemma sum_stateProb_mul_dpValue_add {S : ℕ} (D : DFSM S (Fin 2)) {P : Set (Fin 2 → ℝ)}
    {r : ℝ} (hr : berDist r ∈ P) (φ : Fin S → ℝ) (n : ℕ) : ∀ m : ℕ,
    ∑ t, stateProb D.toDetector (constAdvStrategy S (berDist r) hr) (n + m) t * φ t =
      ∑ s, stateProb D.toDetector (constAdvStrategy S (berDist r) hr) n s * dpValue D r φ m s
  | 0 => by simp only [add_zero, dpValue_zero]
  | m + 1 => by
      rw [show n + (m + 1) = (n + 1) + m by omega, sum_stateProb_mul_dpValue_add D hr φ (n + 1) m]
      simp only [dpValue_succ]; exact sum_stateProb_mul_step D hr n (dpValue D r φ m)
private lemma dpValue_nonneg {S : ℕ} (D : DFSM S (Fin 2)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {φ : Fin S → ℝ} (hφ : ∀ s, 0 ≤ φ s) : ∀ m s, 0 ≤ dpValue D r φ m s
  | 0, s => (dpValue_zero D r φ s).symm ▸ hφ s
  | m + 1, s => (dpValue_succ D r φ m s).symm ▸ add_nonneg (mul_nonneg (sub_nonneg.mpr hr1)
      (dpValue_nonneg D hr0 hr1 hφ m _)) (mul_nonneg hr0 (dpValue_nonneg D hr0 hr1 hφ m _))
private lemma dpValue_add_le_one {S : ℕ} (D : DFSM S (Fin 2)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {φ ψ : Fin S → ℝ} (hsum : ∀ s, φ s + ψ s ≤ 1) :
    ∀ m s, dpValue D r φ m s + dpValue D r ψ m s ≤ 1
  | 0, s => (dpValue_zero D r φ s).symm ▸ (dpValue_zero D r ψ s).symm ▸ hsum s
  | m + 1, s => by
      simp only [dpValue_succ]; linarith [mul_le_mul_of_nonneg_left (dpValue_add_le_one D hr0 hr1
        hsum m (D.trans s 0)) (sub_nonneg.mpr hr1), mul_le_mul_of_nonneg_left
        (dpValue_add_le_one D hr0 hr1 hsum m (D.trans s 1)) hr0]
private lemma dpValue_fixed {S : ℕ} (D : DFSM S (Fin 2)) (r : ℝ) (φ : Fin S → ℝ) {s₀ : Fin S}
    (h0 : D.trans s₀ 0 = s₀) (h1 : D.trans s₀ 1 = s₀) : ∀ m : ℕ, dpValue D r φ m s₀ = φ s₀
  | 0 => dpValue_zero D r φ s₀
  | m + 1 => by simp only [dpValue_succ, h0, h1, dpValue_fixed D r φ h0 h1 m]; ring
private lemma dpValue_ge_pow_iterate_one {S : ℕ} (D : DFSM S (Fin 2)) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) {φ : Fin S → ℝ} (hφ : ∀ s, 0 ≤ φ s) : ∀ k s,
    r ^ k * φ ((fun t ↦ D.trans t 1)^[k] s) ≤ dpValue D r φ k s
  | 0, s => by simp [dpValue_zero]
  | k + 1, s => by
      rw [Function.iterate_succ_apply, pow_succ', mul_assoc, dpValue_succ]
      exact (mul_le_mul_of_nonneg_left (dpValue_ge_pow_iterate_one D hr0 hr1 hφ k (D.trans s 1))
        hr0).trans (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hr1)
        (dpValue_nonneg D hr0 hr1 hφ k (D.trans s 0))))

/-- Applying input `1` for `2 * c + 2` steps from any non-zero state reaches `2 * c + 2`. -/
theorem shubertDFSM_iterate_one {c k : ℕ} (hk : k ≤ c) {s : Fin (2 * c + 3)} (hs : 0 < s.val) :
    (fun t ↦ (shubertDFSM c k hk).trans t 1)^[2 * c + 2] s = ⟨2 * c + 2, by omega⟩ := by
  let f := fun t ↦ (shubertDFSM c k hk).trans t 1
  have hstep : ∀ m, min (s.val + m) (2 * c + 2) ≤ (f^[m] s).val := fun m ↦ by
    induction m with | zero => simp | succ m ih =>
      have := (f^[m] s).isLt; rw [Function.iterate_succ_apply', shubertDFSM_trans_val]
      split_ifs <;> omega
  have h1 := hstep (2 * c + 2); have h2 := (f^[2 * c + 2] s).isLt
  exact Fin.ext (by change (f^[2 * c + 2] s).val = 2 * c + 2; omega)

private def shubertTransientProb {c k : ℕ} (hk : k ≤ c) {P : Set (Fin 2 → ℝ)}
    {r : ℝ} (hr : berDist r ∈ P) (n : ℕ) : ℝ :=
  ∑ s : Fin (2 * c + 3), stateProb (shubertDFSM c k hk).toDetector
    (constAdvStrategy _ (berDist r) hr) n s * (if 0 < s.val ∧ s.val < 2 * c + 2 then 1 else 0)
private lemma tendsto_shubertTransientProb_zero {c k : ℕ} (hk : k ≤ c) {P : Set (Fin 2 → ℝ)}
    (hP : P ⊆ probSimplex (Fin 2)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hr : berDist r ∈ P) :
    Tendsto (fun n : ℕ ↦ shubertTransientProb hk hr n) atTop (𝓝 0) := by
  let B := 2 * c + 2; let D := shubertDFSM c k hk; let M := D.toDetector
  let A := constAdvStrategy (2 * c + 3) (berDist r) hr
  let φT : Fin (2 * c + 3) → ℝ := fun s ↦ if 0 < s.val ∧ s.val < B then 1 else 0
  let φ1 : Fin (2 * c + 3) → ℝ := fun s ↦ if s.val = B then 1 else 0
  have hrb : 0 ≤ 1 - r ^ B := sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le)
  have hφ1 (t) : 0 ≤ φ1 t := (by dsimp [φ1]; split_ifs <;> norm_num)
  have hφT1 (t) : φT t + φ1 t ≤ 1 := (by dsimp [φT, φ1]; split_ifs <;> first | omega | norm_num)
  have hstep : ∀ m : ℕ, shubertTransientProb hk hr (m + B) ≤
      (1 - r ^ B) * shubertTransientProb hk hr m := fun m ↦ by
    change (∑ t, stateProb M A (m + B) t * φT t) ≤ (1 - r ^ B) * ∑ s, stateProb M A m s * φT s
    rw [sum_stateProb_mul_dpValue_add D hr φT m B, mul_sum]; refine sum_le_sum fun s _ ↦ ?_
    have hsp := stateProb_nonneg M hP A m s; have hs_lt := s.isLt
    by_cases hs_end : s.val = 0 ∨ s.val = B
    · have h01 (x) : D.trans s x = s := Fin.ext <| by
        dsimp [D]; rw [shubertDFSM_trans_val]; rcases hs_end with h | h <;> simp [B, h]
      rw [dpValue_fixed D r φT (h01 0) (h01 1) B]; dsimp [φT, B] at hs_end ⊢
      split_ifs <;> first | (exfalso; omega) | simp only [mul_zero, le_refl]
    · have hmid : 0 < s.val ∧ s.val < B := ⟨by omega, by omega⟩
      have h1' := dpValue_ge_pow_iterate_one D hr0.le hr1.le hφ1 B s
      have hφB : φ1 ⟨2 * c + 2, by omega⟩ = 1 := by dsimp [φ1, B]; simp
      rw [shubertDFSM_iterate_one hk hmid.1, hφB, mul_one] at h1'
      have hdp := dpValue_add_le_one D hr0.le hr1.le hφT1 B s
      dsimp [φT]; split_ifs; rw [mul_one]
      exact (mul_le_mul_of_nonneg_left (by linarith : _ ≤ 1 - r ^ B) hsp).trans_eq (by ring)
  have hdiv : ∀ q m : ℕ, shubertTransientProb hk hr (q * B + m) ≤ (1 - r ^ B) ^ q := fun q ↦ by
    induction q with
    | zero => intro m; rw [zero_mul, zero_add, pow_zero, ← sum_stateProb_eq_one M hP A m]
              exact sum_le_sum fun s _ ↦ (by
                have := stateProb_nonneg M hP A m s; split_ifs <;> linarith)
    | succ q ih => intro m; rw [add_mul, one_mul, add_right_comm, pow_succ']
                   exact (hstep (q * B + m)).trans (mul_le_mul_of_nonneg_left (ih m) hrb)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hrb (sub_lt_self 1 (pow_pos hr0 B))).comp
      (Nat.tendsto_div_const_atTop (n := B) (by dsimp [B]; omega))) (fun n ↦ sum_nonneg fun s _ ↦
        mul_nonneg (stateProb_nonneg _ hP _ n s) (by split_ifs <;> norm_num))
    fun n ↦ by simpa [mul_comm, Nat.div_add_mod] using hdiv (n / B) (n % B)
private lemma tendsto_cesaro_of_tendsto {u : ℕ → ℝ} {L : ℝ} (h : Tendsto u atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Icc 1 n, u i) atTop (𝓝 L) := by
  refine ((h.comp (tendsto_add_atTop_nat 1)).cesaro).congr fun n ↦ ?_
  rw [one_div, show Icc 1 n = Ico 1 (n + 1) by ext; simp only [mem_Icc, mem_Ico]; omega,
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact congr_arg _ (sum_congr rfl fun k _ ↦ by simp [Nat.add_comm 1 k])
private lemma tendsto_stepErrorProb_shubert_one {c k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ c)
    {P : Set (Fin 2 → ℝ)} (hP : P ⊆ probSimplex (Fin 2)) {p : ℝ} (hp0 : 0 < p)
    (hp_half : p < 1 / 2) (hq : berDist (1 - p) ∈ P) :
    Tendsto (fun n : ℕ ↦ stepErrorProb (shubertDFSM c k hk).toDetector
        (constAdvStrategy _ (berDist (1 - p)) hq) 1 n)
      atTop (𝓝 (shubertHarmonic c k p ⟨c + 1, by omega⟩)) := by
  let D := shubertDFSM c k hk; let M := D.toDetector
  let A := constAdvStrategy (2 * c + 3) (berDist (1 - p)) hq
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (tendsto_shubertTransientProb_zero hk hP (by linarith) (by linarith) hq)
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_)
  rw [Real.norm_eq_abs, show stepErrorProb M A 1 n - shubertHarmonic c k p ⟨c + 1, by omega⟩ =
      ∑ s, stateProb M A n s * ((if D.decide s ≠ 1 then (1 : ℝ) else 0) -
        shubertHarmonic c k p s) by
    rw [stepErrorProb_def, ← sum_stateProb_mul_shubertHarmonic hk1 hk hp0 hp_half hq n,
      ← sum_sub_distrib]
    exact sum_congr rfl fun s _ ↦ by rw [DFSM.toDetector_decide]; split_ifs <;> ring]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ ↦ ?_)
  have hsp := stateProb_nonneg M hP A n s; have hs_lt := s.isLt; rw [abs_mul, abs_of_nonneg hsp]
  by_cases hs0 : s.val = 0
  · rw [shubertHarmonic_lo (by omega)]; simp [D, hs0, add_sub_cancel]
  · by_cases htop : s.val = 2 * c + 2
    · rw [shubertHarmonic_ge_hi (by omega)]; simp [D, htop, show ¬ 2 * c + 1 < c by omega]
    · obtain ⟨h0, h1⟩ := shubertHarmonic_mem_Icc c k hk hp0 hp_half s
      simpa [show 0 < s.val ∧ s.val < 2 * c + 2 from ⟨by omega, by omega⟩] using
        mul_le_of_le_one_right hsp (abs_le.mpr (by split_ifs <;> constructor <;> linarith))

/-- Under `Ber(1 - p)` (`0 < p < 1 / 2`), the `H = 1` asymptotic error of `shubertDFSM`. -/
theorem branchAsymptoticError_shubertDFSM_one {c k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ c)
    {P : Set (Fin 2 → ℝ)} (hP : P ⊆ probSimplex (Fin 2)) {p : ℝ} (hp0 : 0 < p)
    (hp_half : p < 1 / 2) (hq : berDist (1 - p) ∈ P) :
    branchAsymptoticError (shubertDFSM c k hk).toDetector
        (constAdvStrategy _ (berDist (1 - p)) hq) 1 = shubertHarmonic c k p ⟨c + 1, by omega⟩ :=
  branchAsymptoticError_eq_of_tendsto _ _ 1 <| by
    simpa [cesaroErrorProb_def] using
      tendsto_cesaro_of_tendsto (tendsto_stepErrorProb_shubert_one hk1 hk hP hp0 hp_half hq)

/-- Under `Ber(p)` (`0 < p < 1 / 2`), the `H = 0` asymptotic error of `shubertDFSM`. -/
theorem branchAsymptoticError_shubertDFSM_zero {c k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ c)
    {P0 P1 : Set (Fin 2 → ℝ)} (hP1 : P1 ⊆ probSimplex (Fin 2)) {p : ℝ} (hp0 : 0 < p)
    (hp_half : p < 1 / 2) (hp : berDist p ∈ P0) (hq : berDist (1 - p) ∈ P1) :
    branchAsymptoticError (shubertDFSM c k hk).toDetector (constAdvStrategy _ (berDist p) hp) 0 =
      shubertHarmonic c k p ⟨c + 1, by omega⟩ := by
  let D := shubertDFSM c k hk; let A0 := constAdvStrategy (2 * c + 3) (berDist p) hp
  let A1 := constAdvStrategy (2 * c + 3) (berDist (1 - p)) hq
  let ctr : Fin (2 * c + 3) := ⟨c + 1, by omega⟩
  have hctr_lim : Tendsto (fun n : ℕ ↦ stateProb D.toDetector A1 n ctr) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_shubertTransientProb_zero hk hP1 (by linarith) (by linarith) hq)
      (fun n ↦ stateProb_nonneg _ hP1 _ n ctr) fun n ↦ by
      simpa [shubertTransientProb, show 0 < ctr.val ∧ ctr.val < 2 * c + 2 by dsimp [ctr]; omega]
        using single_le_sum (f := fun s : Fin (2 * c + 3) ↦ stateProb D.toDetector A1 n s *
          (if 0 < s.val ∧ s.val < 2 * c + 2 then 1 else 0)) (fun s _ ↦ mul_nonneg
          (stateProb_nonneg _ hP1 _ n s) (by split_ifs <;> norm_num)) (mem_univ ctr)
  have hdiff : ∀ n : ℕ, stepErrorProb D.toDetector A0 0 n =
      stepErrorProb D.toDetector A1 1 n + stateProb D.toDetector A1 n ctr := fun n ↦ by
    rw [stepErrorProb_def, ← Equiv.sum_comp (Fin.revPerm (n := 2 * c + 3)), stepErrorProb_def,
      show stateProb D.toDetector A1 n ctr = ∑ t, if t = ctr then stateProb D.toDetector A1 n t
        else 0 by simp, ← sum_add_distrib]
    refine sum_congr rfl fun t _ ↦ ?_; have ht := t.isLt; dsimp only [D, A0, A1]
    have hL : ((if c + 1 ≤ (Fin.rev t).val then (1 : Fin 2) else 0) ≠ 0) ↔ t.val ≤ c + 1 := by
      rw [Fin.val_rev]; split_ifs <;> simp <;> omega
    have hR : ((if c + 1 ≤ t.val then (1 : Fin 2) else 0) ≠ 1) ↔ t.val ≤ c := by
      split_ifs <;> simp <;> omega
    simp only [DFSM.toDetector_decide, Fin.revPerm_apply,
      stateProb_shubertDFSM_rev c k hk hp hq n t, shubertDFSM_decide, hL, hR,
      show t = ctr ↔ t.val = c + 1 from Fin.ext_iff]
    split_ifs <;> first | (exfalso; omega) | ring
  exact branchAsymptoticError_eq_of_tendsto D.toDetector A0 0 (by
    simpa [cesaroErrorProb_def, hdiff] using tendsto_cesaro_of_tendsto
      ((tendsto_stepErrorProb_shubert_one hk1 hk hP1 hp0 hp_half hq).add hctr_lim))

private lemma sum_Icc_pow_le {ρ : ℝ} (hρ : 1 < ρ) :
    ∀ n : ℕ, ∑ m ∈ Icc 1 n, ρ ^ m ≤ ρ ^ (n + 1) / (ρ - 1)
  | 0 => by have := zero_lt_one.trans hρ; rw [Icc_eq_empty (by decide), sum_empty]; positivity
  | n + 1 => by
      have hne := (sub_ne_zero.mpr hρ.ne'); rw [Finset.sum_Icc_succ_top (by omega)]
      exact (add_le_add (sum_Icc_pow_le hρ n) le_rfl).trans_eq (by rw [pow_succ]; field_simp; ring)

/-- Explicit upper bound on `shubertHarmonic c k p ⟨c + 1, _⟩` (`1 ≤ k ≤ c`, `0 < p < 1 / 2`). -/
theorem shubertHarmonic_init_le {c k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ c) {p : ℝ} (hp0 : 0 < p)
    (hp_half : p < 1 / 2) :
    shubertHarmonic c k p ⟨c + 1, by omega⟩ ≤
      (1 + (1 - p) / (1 - 2 * p)) * max ((p / (1 - p)) ^ (c + k)) (p ^ c / (1 - p) ^ k) := by
  set q := 1 - p; have hq0 : 0 < q := (by linarith); have hqp : 0 < q - p := (by linarith)
  have hqck := pow_pos hq0 (c - k); have hqp_ne := hqp.ne'
  have hA_le : shA c k p ≤ (p / q) ^ (c + k + 1) :=
    (div_le_div_of_nonneg_left (pow_nonneg hp0.le _) (mul_pos hqck (pow_pos (div_pos hq0 hp0) _))
      (by dsimp [shDenom]; exact le_add_of_nonneg_left (mul_nonneg (pow_nonneg hp0.le _)
        (by nlinarith [shS_nonneg hp0 hp_half (2 * k)])))).trans_eq (by
      rw [show c + k + 1 = (c - k) + (2 * k + 1) by omega, pow_add (p / q) (c - k) (2 * k + 1),
        div_pow, div_pow, div_pow]; field_simp)
  have hS_le : shS p k ≤ (q ^ (k + 1) / p ^ k) / (q - p) :=
    (sum_Icc_pow_le ((one_lt_div hp0).mpr (by linarith)) k).trans_eq (by
      rw [show q / p - 1 = (q - p) / p by field_simp, div_pow, pow_succ q k, pow_succ p k]
      field_simp)
  let M := max ((p / q) ^ (c + k)) (p ^ c / q ^ k)
  have hterm1 : shA c k p ≤ M := hA_le.trans ((pow_le_pow_of_le_one (div_nonneg hp0.le hq0.le)
    ((div_le_one hq0).mpr (by linarith)) (by omega)).trans (le_max_left _ _))
  have hid : (p / q) ^ (c + k + 1) * q ^ (c - k) * ((q ^ (k + 1) / p ^ k) / (q - p)) =
      (p / (q - p)) * (p ^ c / q ^ k) := by
    rw [show c + k + 1 = (c + 1) + k by omega, div_pow, pow_add p (c + 1) k, pow_add q (c + 1) k,
      pow_succ p c, show c + 1 = (c - k) + (k + 1) by omega, pow_add q (c - k) (k + 1)]; field_simp
  have hterm2 : shA c k p * q ^ (c - k) * shS p k ≤ (q / (q - p)) * M :=
    ((mul_le_mul (mul_le_mul_of_nonneg_right hA_le hqck.le) hS_le (shS_nonneg hp0 hp_half k)
      (by positivity)).trans_eq hid).trans (mul_le_mul (div_le_div_of_nonneg_right (by linarith)
      hqp.le) (le_max_right _ _) (by positivity) (div_nonneg hq0.le hqp.le))
  rw [shubertHarmonic_mid hk (by dsimp; omega) (by dsimp; omega),
    show c + 1 + k - (c + 1) = k by omega, mul_add, mul_one, ← mul_assoc, add_mul, one_mul,
    show (1 - p) / (1 - 2 * p) = q / (q - p) by dsimp [q]; ring]
  exact add_le_add hterm1 hterm2

/-- Singleton Bernoulli risk bound for `shubertDFSM c k hk` (`1 ≤ k ≤ c`, `p < 1 / 2`). -/
theorem shubertDFSM_singleton_risk_le {c k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ c) {p : ℝ} (hp0 : 0 < p)
    (hp_half : p < 1 / 2) :
    detectorRisk (shubertDFSM c k hk).toDetector {berDist p} {berDist (1 - p)} ≤
      (1 + (1 - p) / (1 - 2 * p)) * max ((p / (1 - p)) ^ (c + k)) (p ^ c / (1 - p) ^ k) := by
  have hP1 := (isHypothesisSet_singleton_berDist (by linarith : 0 ≤ 1 - p)
    (by linarith : 1 - p ≤ 1)).subset_probSimplex
  rw [detectorRisk_singleton_eq_ber, asymptoticErrorProb_def,
    branchAsymptoticError_shubertDFSM_zero hk1 hk hP1 hp0 hp_half rfl rfl,
    branchAsymptoticError_shubertDFSM_one hk1 hk hP1 hp0 hp_half rfl, max_self]
  exact shubertHarmonic_init_le hk1 hk hp0 hp_half

/-! ### Section 4: Shubert Exponent and Symmetric Binary Achievability -/

/-- The Shubert–Anderson (1973) deterministic symmetric binary error exponent. -/
noncomputable def shubertExponent (p : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((1 - p) / p) * (1 + Real.log (1 - p) / Real.log p)

theorem shubertExponent_def (p : ℝ) : shubertExponent p =
    (1 / 2 : ℝ) * Real.log ((1 - p) / p) * (1 + Real.log (1 - p) / Real.log p) := by rfl

/-- For `0 < p < 1 / 2`, `0 < shubertExponent p`. -/
theorem shubertExponent_pos {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2) :
    0 < shubertExponent p :=
  mul_pos (mul_pos (by norm_num) (Real.log_pos ((one_lt_div hp0).mpr (by linarith))))
    (add_pos zero_lt_one (div_pos_of_neg_of_neg (Real.log_neg (by linarith) (by linarith))
      (Real.log_neg hp0 (by linarith))))

private lemma tendsto_shubert_c_div :
    Tendsto (fun S : ℕ ↦ (((S - 3) / 2 : ℕ) : ℝ) / (S : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
        ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop))
    tendsto_const_nhds ?_ ?_ <;> filter_upwards [eventually_ge_atTop 4] with S hS <;>
    have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr (by omega)
  · have : (S : ℝ) - 4 ≤ 2 * (((S - 3) / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : S - 4 ≤ _)
    exact (le_div_iff₀ hS_pos).mpr (by rw [sub_mul, div_mul_cancel₀ _ hS_pos.ne']; linarith)
  · have : 2 * (((S - 3) / 2 : ℕ) : ℝ) ≤ (S : ℝ) := by exact_mod_cast (by omega : 2 * _ ≤ S)
    exact (div_le_iff₀ hS_pos).mpr (by linarith)
private lemma pow_div_pow_le_exp_aux {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {m n S : ℕ}
    (hS : (0 : ℝ) < S) {L : ℝ}
    (hL : L ≤ -(((m : ℝ) / (S : ℝ)) * Real.log x - ((n : ℝ) / (S : ℝ)) * Real.log y)) :
    x ^ m / y ^ n ≤ Real.exp (-L * (S : ℝ)) := by
  have hS_ne := hS.ne'
  rw [← Real.exp_log hx, ← Real.exp_log hy, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_sub]
  exact Real.exp_le_exp.mpr <| (show (m : ℝ) * Real.log x - (n : ℝ) * Real.log y = ((m : ℝ) /
    (S : ℝ) * Real.log x - (n : ℝ) / (S : ℝ) * Real.log y) * (S : ℝ) by field_simp) ▸
    mul_le_mul_of_nonneg_right (by linarith) hS.le
private lemma shubert_eventual_monotone_risk_bound {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2)
    {L : ℝ} (hL : L < shubertExponent p) :
    ∀ᶠ S : ℕ in atTop, ∃ D : DFSM S (Fin 2), IsMonotoneDFSM D ∧
      detectorRisk D.toDetector {berDist p} {berDist (1 - p)} ≤ Real.exp (-L * (S : ℝ)) := by
  let q := 1 - p; have hq0 : 0 < q := (by linarith); have hlp := Real.log_neg hp0 (by linarith)
  have hlq := Real.log_neg hq0 (by linarith); let α := Real.log q / Real.log p
  have hα0 := div_pos_of_neg_of_neg hlq hlp
  have hα1 : α < 1 := (div_lt_one_of_neg hlp).mpr (Real.log_lt_log hp0 (by linarith))
  let c : ℕ → ℕ := fun S ↦ (S - 3) / 2; let k : ℕ → ℕ := fun S ↦ Nat.floor (α * (c S : ℝ))
  have hk_lim : Tendsto (fun S ↦ (k S : ℝ) / (S : ℝ)) atTop (𝓝 (α / 2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by
        simpa [div_eq_mul_inv] using (tendsto_shubert_c_div.const_mul α).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop))
      (by simpa [div_eq_mul_inv] using tendsto_shubert_c_div.const_mul α) ?_ ?_ <;>
      filter_upwards [eventually_ge_atTop 1] with S hS1 <;>
      have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr (by omega)
    · have := Nat.lt_floor_add_one (α * (c S : ℝ))
      exact (le_div_iff₀ hS_pos).mpr (by rw [sub_mul, mul_assoc]; field_simp; linarith)
    · exact (div_le_iff₀ hS_pos).mpr (by
        rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hS_pos.ne', mul_one]
        exact Nat.floor_le (mul_nonneg hα0.le (Nat.cast_nonneg (c S))))
  let L' := (L + shubertExponent p) / 2
  have hL' : L < L' ∧ L' < shubertExponent p := by dsimp [L']; constructor <;> linarith
  have hr1_lim : Tendsto (fun S : ℕ ↦ -(((c S + k S : ℕ) : ℝ) / (S : ℝ) * Real.log p -
      ((c S + k S : ℕ) : ℝ) / (S : ℝ) * Real.log q)) atTop (𝓝 (shubertExponent p)) := by
    rw [show shubertExponent p = -((1 / 2 + α / 2) * Real.log p - (1 / 2 + α / 2) * Real.log q)
      by rw [shubertExponent_def, Real.log_div hq0.ne' hp0.ne']; dsimp [α, q]; ring]
    exact (((tendsto_shubert_c_div.add hk_lim).mul_const (Real.log p)).sub
      ((tendsto_shubert_c_div.add hk_lim).mul_const (Real.log q))).neg.congr fun S ↦ by
      simp [c, Nat.cast_add, add_div]
  have hr2_lim : Tendsto (fun S : ℕ ↦ -(((c S : ℝ) / (S : ℝ)) * Real.log p -
      ((k S : ℝ) / (S : ℝ)) * Real.log q)) atTop (𝓝 (shubertExponent p)) := by
    rw [show shubertExponent p = -((1 / 2 : ℝ) * Real.log p - (α / 2) * Real.log q) by
      have := hlp.ne; rw [shubertExponent_def, Real.log_div hq0.ne' hp0.ne']
      dsimp [α, q]; field_simp; ring]
    exact ((tendsto_shubert_c_div.mul_const (Real.log p)).sub (hk_lim.mul_const (Real.log q))).neg
  let C := 1 + (1 - p) / (1 - 2 * p)
  have hC_pos : 0 < C := add_pos zero_lt_one (div_pos (by linarith) (by linarith))
  filter_upwards [eventually_ge_atTop 3, hk_lim.eventually (Ioi_mem_nhds (by positivity)),
    hr1_lim.eventually (Ici_mem_nhds hL'.2), hr2_lim.eventually (Ici_mem_nhds hL'.2),
    (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hL'.1)).eventually_ge_atTop
      (Real.log C)] with S hS3 hk_pos hr1_ge hr2_ge hC_log
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr (by omega)
  have hk1 : 1 ≤ k S := Nat.cast_pos.mp
    ((mul_pos hk_pos hS_pos).trans_eq (div_mul_cancel₀ _ hS_pos.ne'))
  have hkc : k S ≤ c S := Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hα1.le)
  refine ⟨padMonotoneDFSM (by dsimp [c]; omega) (shubertDFSM (c S) (k S) hkc),
    isMonotoneDFSM_padMonotoneDFSM _ (isMonotoneDFSM_shubertDFSM (c S) (k S) hkc), ?_⟩
  rw [detectorRisk_padMonotoneDFSM_singleton]
  exact (shubertDFSM_singleton_risk_le hk1 hkc hp0 hp_half).trans <| (mul_le_mul (by
      simpa [Real.exp_log hC_pos] using Real.exp_le_exp.mpr hC_log) (max_le (by
      rw [div_pow]; exact pow_div_pow_le_exp_aux hp0 hq0 hS_pos hr1_ge)
      (pow_div_pow_le_exp_aux hp0 hq0 hS_pos hr2_ge)) (le_max_of_le_left (by positivity))
    (by positivity)).trans_eq (by rw [← Real.exp_add]; congr 1; ring)
private lemma shubert_exponents {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2)
    {P0 P1 : Set (Fin 2 → ℝ)} (h0 : berDist p ∈ P0) (h1 : berDist (1 - p) ∈ P1)
    (hP0 : P0 ⊆ probSimplex (Fin 2)) (hP1 : P1 ⊆ probSimplex (Fin 2))
    (hle : ∀ {S} (D : DFSM S (Fin 2)), IsMonotoneDFSM D →
      detectorRisk D.toDetector P0 P1 ≤ detectorRisk D.toDetector {berDist p} {berDist (1 - p)}) :
    shubertExponent p ≤ realDetErrorExponent P0 P1 ∧
      (shubertExponent p : EReal) ≤ detErrorExponent P0 P1 :=
  ber_exponents_of_eventually hp0 (by linarith) (by linarith) (by linarith) h0 h1 hP0 hP1
    fun _ hL ↦ (shubert_eventual_monotone_risk_bound hp0 hp_half hL).mono fun _ ⟨D, hD, h⟩ ↦
      (detMinimaxRisk_le ⟨_, h0⟩ ⟨_, h1⟩ hP0 hP1 D).trans ((hle D hD).trans h)
private lemma sym_singleton_exponents {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2) :
    shubertExponent p ≤ realDetErrorExponent {berDist p} {berDist (1 - p)} ∧
      (shubertExponent p : EReal) ≤ detErrorExponent {berDist p} {berDist (1 - p)} :=
  shubert_exponents hp0 hp_half rfl rfl
    (isHypothesisSet_singleton_berDist hp0.le (by linarith)).subset_probSimplex
    (isHypothesisSet_singleton_berDist (by linarith : 0 ≤ 1 - p) (by linarith)).subset_probSimplex
    fun _ _ ↦ le_rfl

/-- Real-valued symmetric binary deterministic achievability bound via `shubertDFSM`:
`shubertExponent p ≤ realDetErrorExponent {berDist p} {berDist (1 - p)}` for `0 < p < 1 / 2`. -/
theorem realDetErrorExponent_sym_ber_ge {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2) :
    shubertExponent p ≤ realDetErrorExponent {berDist p} {berDist (1 - p)} :=
  (sym_singleton_exponents hp0 hp_half).1

/-- Extended-real symmetric binary deterministic achievability bound (Shubert–Anderson): for
`0 < p < 1 / 2`, `(shubertExponent p : EReal) ≤ detErrorExponent {berDist p} {berDist (1 - p)}`. -/
theorem nonAdv_sym_bin_det_achievability {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2) :
    (shubertExponent p : EReal) ≤ detErrorExponent {berDist p} {berDist (1 - p)} :=
  (sym_singleton_exponents hp0 hp_half).2

private lemma adv_sym_interval_exponents {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2) :
    shubertExponent p ≤ realDetErrorExponent (berIntervalP0 p) (berIntervalP1 (1 - p)) ∧
      (shubertExponent p : EReal) ≤ detErrorExponent (berIntervalP0 p) (berIntervalP1 (1 - p)) :=
  shubert_exponents hp0 hp_half (berDist_mem_berIntervalP0 hp0.le)
    (berDist_mem_berIntervalP1 (by linarith))
    (isHypothesisSet_berIntervalP0 hp0.le (by linarith)).subset_probSimplex
    (isHypothesisSet_berIntervalP1 (by linarith : 0 ≤ 1 - p) (by linarith)).subset_probSimplex
    fun _ hD ↦ detectorRisk_berInterval_le_singleton_of_isMonotoneDFSM hD hp0.le (by linarith)
      (by linarith) (by linarith)

/-- Real-valued deterministic error-exponent lower bound `shubertExponent p` for symmetric
composite intervals `(berIntervalP0 p, berIntervalP1 (1 - p))` when `0 < p < 1 / 2`. -/
theorem adv_bin_det_sym_achievability_real {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2) :
    shubertExponent p ≤ realDetErrorExponent (berIntervalP0 p) (berIntervalP1 (1 - p)) :=
  (adv_sym_interval_exponents hp0 hp_half).1

/-- Extended-real deterministic error-exponent lower bound `(shubertExponent p : EReal)` for
symmetric composite intervals `(berIntervalP0 p, berIntervalP1 (1 - p))` when `0 < p < 1 / 2`. -/
theorem adv_bin_det_sym_achievability {p : ℝ} (hp0 : 0 < p) (hp_half : p < 1 / 2) :
    (shubertExponent p : EReal) ≤ detErrorExponent (berIntervalP0 p) (berIntervalP1 (1 - p)) :=
  (adv_sym_interval_exponents hp0 hp_half).2

end Papers.arxiv_2605_12063
end
