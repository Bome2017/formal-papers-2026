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

public import Papers.arxiv_2605_12063.DeterministicFSM
import Papers.arxiv_2605_12063.HellmanCoverConverse
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Berg–Ordentlich–Shayevitz Automaton and Non-Adversarial Binary Achievability

Formalizes the Berg–Ordentlich–Shayevitz deterministic run-length FSM (`fig:automata_Berg`) and
Theorem 4
of Managoli and Prabhakaran (`arXiv:2605.12063v2`) under standard Lean axioms.

## Main declarations
* `bergDFSM`, `isMonotoneDFSM_bergDFSM`: `(a + b + 1)`-state run-length DFSM and its joint
  monotonicity.
* `bergHarmonic`, `sum_stateProb_mul_bergHarmonic`, `branchAsymptoticError_bergDFSM_zero`,
  `branchAsymptoticError_bergDFSM_one`, `bergDFSM_singleton_risk_le`: harmonic absorption and
  transient decay yielding explicit `Ber(p)` vs `Ber(q)` error bounds.
* `bergExponent`, `bergDFSM_eventual_risk_bound`,
  `le_realDetErrorExponent_ber_of_eventually_le_exp`,
  `le_detErrorExponent_ber_of_eventually_le_exp`, `realDetErrorExponent_ber_ge`,
  `nonAdv_bin_det_achievability`: optimal state-budget split and deterministic error-exponent
  lower bound.

## Source correspondence
* `journal_version.tex` (`arXiv:2605.12063v2`), Section VII:
  - Theorem 4 (`\label{thm:non_adv_bin_det_achievability}`, lines 650–658) & `fig:automata_Berg`
    (lines 731–778): `bergDFSM`, `bergExponent`, `realDetErrorExponent_ber_ge`,
    `nonAdv_bin_det_achievability`.

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2605_12063

open Finset Filter ProbabilityTheory Topology
open scoped ENNReal NNReal

/-! ### Section 1: Berg–Ordentlich–Shayevitz Automaton and Monotonicity -/

/-- The Berg–Ordentlich–Shayevitz `(a + b + 1)`-state deterministic run-length FSM
(`fig:automata_Berg`) with states `0, …, a + b` corresponding to `{-a, …, b}` shifted by `a`. -/
def bergDFSM (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) : DFSM (a + b + 1) (Fin 2) where
  trans s x :=
    have hs_lt : s.val < a + b + 1 := s.isLt
    if s.val = 0 then ⟨0, by omega⟩
    else if htop : s.val = a + b then ⟨a + b, by omega⟩
    else if x = 1 then if s.val < a then ⟨a + 1, by omega⟩ else ⟨s.val + 1, by omega⟩
    else if a < s.val then ⟨a - 1, by omega⟩ else ⟨s.val - 1, by omega⟩
  decide s := if a ≤ s.val then 1 else 0
  init := ⟨a, by omega⟩

/-- Explicit transition-map characterization for `bergDFSM`. -/
theorem bergDFSM_trans (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (s : Fin (a + b + 1)) (x : Fin 2) :
    (bergDFSM a b ha hb).trans s x =
      have hs_lt : s.val < a + b + 1 := s.isLt
      if s.val = 0 then ⟨0, by omega⟩
      else if htop : s.val = a + b then ⟨a + b, by omega⟩
      else if x = 1 then if s.val < a then ⟨a + 1, by omega⟩ else ⟨s.val + 1, by omega⟩
      else if a < s.val then ⟨a - 1, by omega⟩ else ⟨s.val - 1, by omega⟩ := by rfl

private lemma bergDFSM_trans_val (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (s : Fin (a + b + 1)) (x : Fin 2) : ((bergDFSM a b ha hb).trans s x).val =
      if s.val = 0 then 0 else if s.val = a + b then a + b
      else if x = 1 then if s.val < a then a + 1 else s.val + 1
      else if a < s.val then a - 1 else s.val - 1 := by dsimp [bergDFSM]; split_ifs <;> rfl

@[simp] theorem bergDFSM_decide (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (s : Fin (a + b + 1)) :
    (bergDFSM a b ha hb).decide s = if a ≤ s.val then 1 else 0 := by rfl

@[simp] theorem bergDFSM_init (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (bergDFSM a b ha hb).init = ⟨a, by omega⟩ := by rfl

/-- The Berg–Ordentlich–Shayevitz automaton is jointly monotone. -/
theorem isMonotoneDFSM_bergDFSM (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IsMonotoneDFSM (bergDFSM a b ha hb) where
  trans_mono_state {s s'} hs x := by
    have := s.isLt; have := s'.isLt; rw [Fin.le_def] at hs ⊢
    fin_cases x <;> simp only [bergDFSM_trans_val] <;> split_ifs <;> omega
  trans_mono_input s := by
    have := s.isLt; rw [Fin.le_def]; simp only [bergDFSM_trans_val]; split_ifs <;> omega
  decide_mono {s s'} hs := by
    rw [Fin.le_def] at hs; simp only [bergDFSM_decide]; split_ifs <;> omega

/-! ### Section 2: Exact Harmonic Absorption Function and Conservation -/

/-- Exact probability of absorption at state `a + b` from `s` under i.i.d. `Ber(r)`. -/
noncomputable def bergHarmonic (a b : ℕ) (r : ℝ) (s : Fin (a + b + 1)) : ℝ :=
  let A := r ^ (b - 1); let B := (1 - r) ^ (a - 1); let D := A + B - A * B
  let hPlus := A / D; let hMinus := A * (1 - B) / D
  if s.val = 0 then 0 else if s.val = a + b then 1
  else if s.val < a then (1 - (1 - r) ^ s.val) * hPlus
  else if s.val = a then r * hPlus + (1 - r) * hMinus
  else r ^ (a + b - s.val) + (1 - r ^ (a + b - s.val)) * hMinus

theorem bergHarmonic_def (a b : ℕ) (r : ℝ) (s : Fin (a + b + 1)) :
    bergHarmonic a b r s =
      let A := r ^ (b - 1); let B := (1 - r) ^ (a - 1); let D := A + B - A * B
      let hPlus := A / D; let hMinus := A * (1 - B) / D
      if s.val = 0 then 0 else if s.val = a + b then 1
      else if s.val < a then (1 - (1 - r) ^ s.val) * hPlus
      else if s.val = a then r * hPlus + (1 - r) * hMinus
      else r ^ (a + b - s.val) + (1 - r ^ (a + b - s.val)) * hMinus := by rfl

private noncomputable def bD (a b : ℕ) (r : ℝ) : ℝ :=
  r ^ (b - 1) + (1 - r) ^ (a - 1) - r ^ (b - 1) * (1 - r) ^ (a - 1)
private noncomputable def bHp (a b : ℕ) (r : ℝ) : ℝ := r ^ (b - 1) / bD a b r
private noncomputable def bHm (a b : ℕ) (r : ℝ) : ℝ :=
  r ^ (b - 1) * (1 - (1 - r) ^ (a - 1)) / bD a b r

private lemma bergHarmonic_denom_pos {a b : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < r ^ (b - 1) ∧ r ^ (b - 1) ≤ 1 ∧ 0 < (1 - r) ^ (a - 1) ∧ (1 - r) ^ (a - 1) ≤ 1 ∧
      (1 - r) ^ (a - 1) ≤ bD a b r ∧ r ^ (b - 1) ≤ bD a b r ∧ 0 < bD a b r := by
  have hA0 := pow_pos hr0 (b - 1); have hA1 := pow_le_one₀ hr0.le hr1.le (n := b - 1)
  have hB0 := pow_pos (sub_pos.mpr hr1) (a - 1)
  have hB1 := pow_le_one₀ (sub_nonneg.mpr hr1.le) (sub_le_self 1 hr0.le) (n := a - 1)
  have h1 := mul_le_of_le_one_right hA0.le hB1; have h2 := mul_le_of_le_one_left hB0.le hA1
  dsimp [bD]; exact ⟨hA0, hA1, hB0, hB1, by linarith, by linarith, by linarith⟩

private lemma bergHarmonic_of_val_top {a b : ℕ} (ha : 2 ≤ a) {r : ℝ} {s : Fin (a + b + 1)}
    (hs : s.val = a + b) : bergHarmonic a b r s = 1 := by
  have ha0 : a ≠ 0 := by omega
  simp [bergHarmonic_def, hs, ha0]

private lemma bergHarmonic_of_lt_a {a b : ℕ} {r : ℝ} (s : Fin (a + b + 1)) (hs : s.val < a) :
    bergHarmonic a b r s = (1 - (1 - r) ^ s.val) * bHp a b r := by
  dsimp [bergHarmonic, bHp, bD]
  by_cases hs0 : s.val = 0 <;> simp [hs0, show s.val ≠ a + b by omega, hs]

private lemma bergHarmonic_of_gt_a {a b : ℕ} (ha : 2 ≤ a) {r : ℝ} (s : Fin (a + b + 1))
    (hs : a < s.val) : bergHarmonic a b r s =
      r ^ (a + b - s.val) + (1 - r ^ (a + b - s.val)) * bHm a b r := by
  dsimp [bergHarmonic, bHm, bD]; have ha0 : a ≠ 0 := by omega
  by_cases htop : s.val = a + b
  · simp [htop, ha0]
  · simp [show s.val ≠ 0 by omega, htop, show ¬ s.val < a by omega, show s.val ≠ a by omega]

private lemma bergHarmonic_of_val_a {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (r : ℝ) :
    bergHarmonic a b r ⟨a, by omega⟩ = r * bHp a b r + (1 - r) * bHm a b r := by
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  simp [bergHarmonic_def, bHp, bHm, bD, ha0, hb0]

private lemma bergHarmonic_mem_Icc {a b : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (s : Fin (a + b + 1)) : 0 ≤ bergHarmonic a b r s ∧ bergHarmonic a b r s ≤ 1 := by
  obtain ⟨hA0, _, hB0, hB1, _, hAA, hD0⟩ := bergHarmonic_denom_pos (a := a) (b := b) hr0 hr1
  have hp0 : 0 ≤ bHp a b r := div_nonneg hA0.le hD0.le
  have hm0 : 0 ≤ bHm a b r := div_nonneg (mul_nonneg hA0.le (sub_nonneg.mpr hB1)) hD0.le
  have hp1 : bHp a b r ≤ 1 := (div_le_one hD0).mpr hAA
  have hm1 : bHm a b r ≤ 1 :=
    (div_le_one hD0).mpr ((mul_le_of_le_one_right hA0.le (sub_le_self 1 hB0.le)).trans hAA)
  rw [bergHarmonic_def]
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · have h0 := pow_nonneg (sub_nonneg.mpr hr1.le) s.val
    have h1 := pow_le_one₀ (sub_nonneg.mpr hr1.le) (sub_le_self 1 hr0.le) (n := s.val)
    exact ⟨mul_nonneg (sub_nonneg.mpr h1) hp0,
      (mul_le_of_le_one_right (sub_nonneg.mpr h1) hp1).trans (sub_le_self 1 h0)⟩
  · exact ⟨add_nonneg (mul_nonneg hr0.le hp0) (mul_nonneg (by linarith) hm0),
      (add_le_add (mul_le_mul_of_nonneg_left hp1 hr0.le)
        (mul_le_mul_of_nonneg_left hm1 (by linarith))).trans_eq (by ring)⟩
  · have h1 := pow_le_one₀ hr0.le hr1.le (n := a + b - s.val)
    exact ⟨add_nonneg (pow_nonneg hr0.le _) (mul_nonneg (sub_nonneg.mpr h1) hm0),
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm1 (sub_nonneg.mpr h1))).trans_eq (by ring)⟩

/-- Every value of `bergHarmonic a b r s` is non-negative when `0 < r < 1`. -/
theorem bergHarmonic_nonneg {a b : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (s : Fin (a + b + 1)) : 0 ≤ bergHarmonic a b r s := (bergHarmonic_mem_Icc hr0 hr1 s).1

/-- Every value of `bergHarmonic a b r s` is at most `1` when `0 < r < 1`. -/
theorem bergHarmonic_le_one {a b : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (s : Fin (a + b + 1)) : bergHarmonic a b r s ≤ 1 := (bergHarmonic_mem_Icc hr0 hr1 s).2

/-- Harmonicity of `bergHarmonic` under `bergDFSM` transitions and `Ber(r)` inputs. -/
theorem bergHarmonic_eq_expected {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (s : Fin (a + b + 1)) :
    bergHarmonic a b r s =
      (1 - r) * bergHarmonic a b r ((bergDFSM a b ha hb).trans s 0) +
        r * bergHarmonic a b r ((bergDFSM a b ha hb).trans s 1) := by
  obtain ⟨_, _, _, _, _, _, hD0⟩ := bergHarmonic_denom_pos (a := a) (b := b) hr0 hr1
  have hD_ne : bD a b r ≠ 0 := hD0.ne'; have hs_lt := s.isLt
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  by_cases hs0 : s.val = 0
  · simp [bergHarmonic_def, bergDFSM_trans_val, hs0]
  · by_cases htop : s.val = a + b
    · rw [bergHarmonic_of_val_top ha htop,
        bergHarmonic_of_val_top ha (by simp [bergDFSM_trans_val, htop, ha0]),
        bergHarmonic_of_val_top ha (by simp [bergDFSM_trans_val, htop, ha0])]; ring
    · by_cases hlt : s.val < a
      · rw [bergHarmonic_of_lt_a s hlt,
          show (bergDFSM a b ha hb).trans s 0 = ⟨s.val - 1, by omega⟩ from
            Fin.ext (by simp [bergDFSM_trans_val, hs0, htop, show ¬ a < s.val by omega]),
          show (bergDFSM a b ha hb).trans s 1 = ⟨a + 1, by omega⟩ from
            Fin.ext (by simp [bergDFSM_trans_val, hs0, htop, hlt]),
          bergHarmonic_of_lt_a _ (by dsimp; omega), bergHarmonic_of_gt_a ha _ (by dsimp; omega)]
        simp only [show a + b - (a + 1) = b - 1 by omega]
        rw [show (1 - r) ^ s.val = (1 - r) * (1 - r) ^ (s.val - 1) from by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
        dsimp [bHp, bHm]; field_simp; dsimp [bD]; ring
      · by_cases hsa : s.val = a
        · rw [show s = ⟨a, by omega⟩ from Fin.ext hsa, bergHarmonic_of_val_a ha hb r,
            show (bergDFSM a b ha hb).trans ⟨a, by omega⟩ 0 = ⟨a - 1, by omega⟩ from
              Fin.ext (by simp [bergDFSM_trans_val, ha0, hb0]),
            show (bergDFSM a b ha hb).trans ⟨a, by omega⟩ 1 = ⟨a + 1, by omega⟩ from
              Fin.ext (by simp [bergDFSM_trans_val, ha0, hb0]),
            bergHarmonic_of_lt_a _ (by dsimp; omega), bergHarmonic_of_gt_a ha _ (by dsimp; omega)]
          simp only [show a + b - (a + 1) = b - 1 by omega]
          dsimp [bHp, bHm]; field_simp; dsimp [bD]; ring
        · have hgt : a < s.val := by omega
          rw [bergHarmonic_of_gt_a ha s hgt,
            show (bergDFSM a b ha hb).trans s 0 = ⟨a - 1, by omega⟩ from
              Fin.ext (by simp [bergDFSM_trans_val, hs0, htop, hgt]),
            show (bergDFSM a b ha hb).trans s 1 = ⟨s.val + 1, by omega⟩ from
              Fin.ext (by simp [bergDFSM_trans_val, hs0, htop, hlt]),
            bergHarmonic_of_lt_a _ (by dsimp; omega), bergHarmonic_of_gt_a ha _ (by dsimp; omega)]
          rw [show r ^ (a + b - s.val) = r * r ^ (a + b - (s.val + 1)) from by
            rw [← pow_succ', show a + b - (s.val + 1) + 1 = a + b - s.val by omega]]
          dsimp [bHp, bHm]; field_simp; dsimp [bD]; ring

private def dpEval {S : ℕ} (D : DFSM S (Fin 2)) (r : ℝ) (φ : Fin S → ℝ) : ℕ → Fin S → ℝ
  | 0, s => φ s
  | m + 1, s => (1 - r) * dpEval D r φ m (D.trans s 0) + r * dpEval D r φ m (D.trans s 1)

private lemma sum_stateProb_mul_step {S : ℕ} (D : DFSM S (Fin 2)) {P : Set (Fin 2 → ℝ)}
    {r : ℝ} (hr : berDist r ∈ P) (n : ℕ) (φ : Fin S → ℝ) :
    ∑ t : Fin S, stateProb D.toDetector (constAdvStrategy S (berDist r) hr) (n + 1) t * φ t =
      ∑ s : Fin S, stateProb D.toDetector (constAdvStrategy S (berDist r) hr) n s *
        ((1 - r) * φ (D.trans s 0) + r * φ (D.trans s 1)) := by
  simp_rw [stateProb_constAdvStrategy_succ, sum_mul]; rw [sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_; simp_rw [mul_sum, sum_mul]; rw [sum_comm]
  simp only [DFSM.toDetector_trans, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    sum_ite_eq, mem_univ, ↓reduceIte, Fin.sum_univ_two, berDist_apply_zero, berDist_apply_one]; ring

private lemma sum_stateProb_mul_dpEval {S : ℕ} (D : DFSM S (Fin 2)) {P : Set (Fin 2 → ℝ)}
    {r : ℝ} (hr : berDist r ∈ P) (φ : Fin S → ℝ) (n m : ℕ) :
    ∑ t : Fin S, stateProb D.toDetector (constAdvStrategy S (berDist r) hr) (n + m) t * φ t =
      ∑ s : Fin S, stateProb D.toDetector (constAdvStrategy S (berDist r) hr) n s *
        dpEval D r φ m s := by
  induction m generalizing n with
  | zero => simp [dpEval]
  | succ m ih =>
    rw [show n + (m + 1) = (n + 1) + m by omega, ih (n + 1)]
    exact sum_stateProb_mul_step D hr n (dpEval D r φ m)

/-- Conservation of `bergHarmonic` along the Markov chain induced by `bergDFSM` under `Ber(r)`.
-/
theorem sum_stateProb_mul_bergHarmonic {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {P : Set (Fin 2 → ℝ)} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hr : berDist r ∈ P) (n : ℕ) :
    ∑ s : Fin (a + b + 1), stateProb (bergDFSM a b ha hb).toDetector
        (constAdvStrategy _ (berDist r) hr) n s * bergHarmonic a b r s =
      bergHarmonic a b r ⟨a, by omega⟩ := by
  induction n with
  | zero => simp [stateProb_zero, bergDFSM_init]
  | succ n ih =>
    rw [sum_stateProb_mul_step (bergDFSM a b ha hb) hr n (bergHarmonic a b r)]
    simpa [← bergHarmonic_eq_expected ha hb hr0 hr1] using ih

/-! ### Section 3: Geometric Transient Decay and Singleton Risk Bound -/

/-- Applying input `1` for `b` steps from any non-zero state reaches `a + b`. -/
theorem bergDFSM_iterate_one {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) {s : Fin (a + b + 1)}
    (hs : 0 < s.val) : (fun t ↦ (bergDFSM a b ha hb).trans t 1)^[b] s = ⟨a + b, by omega⟩ := by
  have hstep : ∀ k, 1 ≤ k → ((fun t ↦ (bergDFSM a b ha hb).trans t 1)^[k] s).val = a + b ∨
      a + k ≤ ((fun t ↦ (bergDFSM a b ha hb).trans t 1)^[k] s).val := fun k hk ↦ by
    induction k with
    | zero => omega
    | succ k ih =>
      obtain rfl | hk' : k = 0 ∨ 1 ≤ k := by omega
      · have := s.isLt; rw [Function.iterate_one, bergDFSM_trans_val]; split_ifs <;> omega
      · have := ih hk'; have := ((fun t ↦ (bergDFSM a b ha hb).trans t 1)^[k] s).isLt
        rw [Function.iterate_succ_apply', bergDFSM_trans_val]; split_ifs <;> omega
  have := hstep b (by omega); have := ((fun t ↦ (bergDFSM a b ha hb).trans t 1)^[b] s).isLt
  exact Fin.ext (by dsimp; omega)

/-- Applying input `0` for `a` steps from any state `< a + b` reaches `0`. -/
theorem bergDFSM_iterate_zero {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) {s : Fin (a + b + 1)}
    (hs : s.val < a + b) : (fun t ↦ (bergDFSM a b ha hb).trans t 0)^[a] s = ⟨0, by omega⟩ := by
  have hstep : ∀ k, 1 ≤ k → ((fun t ↦ (bergDFSM a b ha hb).trans t 0)^[k] s).val ≤ a - k :=
    fun k hk ↦ by
    induction k with
    | zero => omega
    | succ k ih =>
      obtain rfl | hk' : k = 0 ∨ 1 ≤ k := by omega
      · have := s.isLt; rw [Function.iterate_one, bergDFSM_trans_val]; split_ifs <;> omega
      · have := ih hk'; have := ((fun t ↦ (bergDFSM a b ha hb).trans t 0)^[k] s).isLt
        rw [Function.iterate_succ_apply', bergDFSM_trans_val]; split_ifs <;> omega
  have hfin := hstep a (by omega); rw [Nat.sub_self] at hfin
  exact Fin.ext (Nat.eq_zero_of_le_zero hfin)

private lemma dpEval_nonneg {S : ℕ} (D : DFSM S (Fin 2)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {φ : Fin S → ℝ} (hφ : ∀ s, 0 ≤ φ s) : ∀ m s, 0 ≤ dpEval D r φ m s
  | 0, s => hφ s
  | m + 1, s => add_nonneg (mul_nonneg (by linarith) (dpEval_nonneg D hr0 hr1 hφ m _))
      (mul_nonneg hr0 (dpEval_nonneg D hr0 hr1 hφ m _))

private lemma dpEval_add_le_one {S : ℕ} (D : DFSM S (Fin 2)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {φ ψ : Fin S → ℝ} (hsum : ∀ s, φ s + ψ s ≤ 1) : ∀ m s, dpEval D r φ m s + dpEval D r ψ m s ≤ 1
  | 0, s => hsum s
  | m + 1, s => by
    dsimp [dpEval]
    linarith [mul_le_mul_of_nonneg_left (dpEval_add_le_one D hr0 hr1 hsum m (D.trans s 0))
      (sub_nonneg.mpr hr1), mul_le_mul_of_nonneg_left
      (dpEval_add_le_one D hr0 hr1 hsum m (D.trans s 1)) hr0]

private lemma dpEval_fixed {S : ℕ} (D : DFSM S (Fin 2)) (r : ℝ) (φ : Fin S → ℝ) {s₀ : Fin S}
    (h0 : D.trans s₀ 0 = s₀) (h1 : D.trans s₀ 1 = s₀) (m : ℕ) : dpEval D r φ m s₀ = φ s₀ := by
  induction m with | zero => rfl | succ m ih => dsimp [dpEval]; rw [h0, h1, ih]; ring

private lemma dpEval_ge_pow_iterate_one {S : ℕ} (D : DFSM S (Fin 2)) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {φ : Fin S → ℝ} (hφ : ∀ s, 0 ≤ φ s) (k m : ℕ) (s : Fin S) :
    r ^ k * dpEval D r φ m ((fun t ↦ D.trans t 1)^[k] s) ≤ dpEval D r φ (k + m) s := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, pow_succ', mul_assoc, show k + 1 + m = (k + m) + 1 by omega]
    exact (mul_le_mul_of_nonneg_left (ih (D.trans s 1)) hr0).trans (le_add_of_nonneg_left
      (mul_nonneg (sub_nonneg.mpr hr1) (dpEval_nonneg D hr0 hr1 hφ (k + m) (D.trans s 0))))

private def transientProb {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) {P : Set (Fin 2 → ℝ)}
    {r : ℝ} (hr : berDist r ∈ P) (n : ℕ) : ℝ :=
  ∑ s : Fin (a + b + 1), stateProb (bergDFSM a b ha hb).toDetector
    (constAdvStrategy _ (berDist r) hr) n s * (if 0 < s.val ∧ s.val < a + b then 1 else 0)

private lemma transientProb_le_pow_div {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {P : Set (Fin 2 → ℝ)} (hP : P ⊆ probSimplex (Fin 2)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hr : berDist r ∈ P) (n : ℕ) : transientProb ha hb hr n ≤ (1 - r ^ b) ^ (n / b) := by
  let D := bergDFSM a b ha hb; let M := D.toDetector
  let A := constAdvStrategy (a + b + 1) (berDist r) hr
  let φT : Fin (a + b + 1) → ℝ := fun s ↦ if 0 < s.val ∧ s.val < a + b then 1 else 0
  let φ1 : Fin (a + b + 1) → ℝ := fun s ↦ if s.val = a + b then 1 else 0
  have ha0 : a ≠ 0 := by omega
  have hφ1 : ∀ t, 0 ≤ φ1 t := fun t ↦ by dsimp [φ1]; split_ifs <;> norm_num
  have hsum : ∀ t, φT t + φ1 t ≤ 1 := fun t ↦ by
    dsimp [φT, φ1]; split_ifs <;> first | omega | norm_num
  have hstep : ∀ k, transientProb ha hb hr (k + b) ≤ (1 - r ^ b) * transientProb ha hb hr k :=
    fun k ↦ by
    change (∑ t, stateProb M A (k + b) t * φT t) ≤ (1 - r ^ b) * ∑ s, stateProb M A k s * φT s
    rw [sum_stateProb_mul_dpEval D hr φT k b, mul_sum]; refine sum_le_sum fun s _ ↦ ?_
    have hsp := stateProb_nonneg M hP A k s; have hs_lt := s.isLt
    by_cases hs0 : s.val = 0
    · rw [show s = ⟨0, by omega⟩ from Fin.ext hs0, dpEval_fixed D r φT
        (Fin.ext (by simp [D, bergDFSM_trans_val]))
        (Fin.ext (by simp [D, bergDFSM_trans_val])) b]; simp [φT]
    · by_cases hstop : s.val = a + b
      · rw [show s = ⟨a + b, by omega⟩ from Fin.ext hstop, dpEval_fixed D r φT
          (Fin.ext (by simp [D, bergDFSM_trans_val, ha0]))
          (Fin.ext (by simp [D, bergDFSM_trans_val, ha0])) b]; simp [φT]
      · have hmid : 0 < s.val ∧ s.val < a + b := ⟨by omega, by omega⟩
        have h1 := dpEval_ge_pow_iterate_one D hr0.le hr1.le hφ1 b 0 s
        rw [bergDFSM_iterate_one ha hb hmid.1, add_zero] at h1
        have h1' : r ^ b ≤ dpEval D r φ1 b s := by simpa [dpEval, φ1] using h1
        have hdp : dpEval D r φT b s ≤ 1 - r ^ b := by
          linarith [dpEval_add_le_one D hr0.le hr1.le hsum b s]
        simp only [φT, hmid, and_self, ↓reduceIte, mul_one]
        exact (mul_le_mul_of_nonneg_left hdp hsp).trans_eq (mul_comm _ _)
  have hdiv : ∀ q m : ℕ, transientProb ha hb hr (q * b + m) ≤ (1 - r ^ b) ^ q := fun q m ↦ by
    induction q with
    | zero =>
      rw [zero_mul, zero_add, pow_zero, ← sum_stateProb_eq_one M hP A m]
      exact sum_le_sum fun s _ ↦ by have := stateProb_nonneg M hP A m s; split_ifs <;> linarith
    | succ q ih =>
      rw [add_mul, one_mul, add_right_comm, pow_succ']
      exact (hstep (q * b + m)).trans
        (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le)))
  simpa [show (n / b) * b + n % b = n by rw [mul_comm, Nat.div_add_mod]] using hdiv (n / b) (n % b)

private lemma tendsto_transientProb_zero {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {P : Set (Fin 2 → ℝ)} (hP : P ⊆ probSimplex (Fin 2)) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hr : berDist r ∈ P) :
    Tendsto (fun n : ℕ ↦ transientProb ha hb hr n) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr (pow_le_one₀ hr0.le hr1.le))
      (sub_lt_self 1 (pow_pos hr0 b))).comp (tendsto_atTop_atTop.mpr fun m ↦
      ⟨m * b, fun _ hn ↦ (Nat.le_div_iff_mul_le (by omega)).mpr hn⟩))
    (fun n ↦ sum_nonneg fun s _ ↦ mul_nonneg (stateProb_nonneg _ hP _ n s)
      (by split_ifs <;> norm_num))
    (fun n ↦ transientProb_le_pow_div ha hb hP hr0 hr1 hr n)

private lemma tendsto_cesaro_of_tendsto {u : ℕ → ℝ} {L : ℝ} (h : Tendsto u atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Icc 1 n, u i) atTop (𝓝 L) := by
  refine ((h.comp (tendsto_add_atTop_nat 1)).cesaro).congr fun n ↦ ?_
  have hset : Icc 1 n = Ico 1 (n + 1) := by ext i; simp only [mem_Icc, mem_Ico]; omega
  rw [one_div, hset, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel]; simp only [Function.comp_apply]
  exact congr_arg _ (sum_congr rfl fun k _ ↦ by rw [Nat.add_comm 1 k])

private lemma branchAsymptoticError_bergDFSM_aux {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {P : Set (Fin 2 → ℝ)} (hP : P ⊆ probSimplex (Fin 2)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hr : berDist r ∈ P) (hyp : Fin 2) (w : Fin (a + b + 1) → ℝ)
    (hw_nn : ∀ s, 0 ≤ w s) (hw_le1 : ∀ s, w s ≤ 1)
    (hw0 : w ⟨0, by omega⟩ = if (bergDFSM a b ha hb).decide ⟨0, by omega⟩ ≠ hyp then 1 else 0)
    (hwtop : w ⟨a + b, by omega⟩ =
      if (bergDFSM a b ha hb).decide ⟨a + b, by omega⟩ ≠ hyp then 1 else 0)
    (hcons : ∀ n : ℕ, ∑ s : Fin (a + b + 1),
      stateProb (bergDFSM a b ha hb).toDetector (constAdvStrategy _ (berDist r) hr) n s * w s =
        w ⟨a, by omega⟩) :
    branchAsymptoticError (bergDFSM a b ha hb).toDetector (constAdvStrategy _ (berDist r) hr) hyp =
      w ⟨a, by omega⟩ := by
  let D := bergDFSM a b ha hb; let M := D.toDetector
  let A := constAdvStrategy (a + b + 1) (berDist r) hr
  have hstep_lim : Tendsto (fun n ↦ stepErrorProb M A hyp n) atTop (𝓝 (w ⟨a, by omega⟩)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (tendsto_transientProb_zero ha hb hP hr0 hr1 hr) (fun _ ↦ norm_nonneg _)
      fun n ↦ ?_)
    have hdiff : stepErrorProb M A hyp n - w ⟨a, by omega⟩ =
        ∑ s, stateProb M A n s * ((if D.decide s ≠ hyp then (1 : ℝ) else 0) - w s) := by
      rw [stepErrorProb_def, ← hcons n, ← sum_sub_distrib]
      refine sum_congr rfl fun s _ ↦ ?_; rw [DFSM.toDetector_decide]; split_ifs <;> ring
    rw [Real.norm_eq_abs, hdiff]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s _ ↦ ?_)
    have hsp := stateProb_nonneg M hP A n s; have hs_lt := s.isLt
    rw [abs_mul, abs_of_nonneg hsp]
    by_cases hs0 : s.val = 0
    · rw [show s = ⟨0, by omega⟩ from Fin.ext hs0, hw0]; simp [D]
    · by_cases htop : s.val = a + b
      · rw [show s = ⟨a + b, by omega⟩ from Fin.ext htop, hwtop]; simp [D]
      · have hmid : 0 < s.val ∧ s.val < a + b := ⟨by omega, by omega⟩
        simp only [hmid, and_self, ↓reduceIte, mul_one]
        refine mul_le_of_le_one_right hsp (abs_le.mpr ?_)
        have := hw_nn s; have := hw_le1 s; split_ifs <;> constructor <;> linarith
  exact branchAsymptoticError_eq_of_tendsto M A hyp
    (by simpa [cesaroErrorProb_def] using tendsto_cesaro_of_tendsto hstep_lim)

/-- Under `Ber(r)` (`0 < r < 1`), the `H = 0` asymptotic error of `bergDFSM` equals
`bergHarmonic a b r ⟨a, _⟩`. -/
theorem branchAsymptoticError_bergDFSM_zero {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {P : Set (Fin 2 → ℝ)} (hP : P ⊆ probSimplex (Fin 2)) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hr : berDist r ∈ P) :
    branchAsymptoticError (bergDFSM a b ha hb).toDetector (constAdvStrategy _ (berDist r) hr) 0 =
      bergHarmonic a b r ⟨a, by omega⟩ :=
  branchAsymptoticError_bergDFSM_aux ha hb hP hr0 hr1 hr 0 (bergHarmonic a b r)
    (bergHarmonic_nonneg hr0 hr1) (bergHarmonic_le_one hr0 hr1)
    (by simp [bergHarmonic_def, show ¬ a ≤ 0 by omega])
    (by rw [bergHarmonic_of_val_top ha rfl]; simp) (sum_stateProb_mul_bergHarmonic ha hb hr0 hr1 hr)

/-- Under `Ber(r)` (`0 < r < 1`), the `H = 1` asymptotic error of `bergDFSM` equals
`1 - bergHarmonic a b r ⟨a, _⟩`. -/
theorem branchAsymptoticError_bergDFSM_one {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {P : Set (Fin 2 → ℝ)} (hP : P ⊆ probSimplex (Fin 2)) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hr : berDist r ∈ P) :
    branchAsymptoticError (bergDFSM a b ha hb).toDetector (constAdvStrategy _ (berDist r) hr) 1 =
      1 - bergHarmonic a b r ⟨a, by omega⟩ := by
  refine branchAsymptoticError_bergDFSM_aux ha hb hP hr0 hr1 hr 1 (fun s ↦ 1 - bergHarmonic a b r s)
    (fun s ↦ sub_nonneg.mpr (bergHarmonic_le_one hr0 hr1 s))
    (fun s ↦ sub_le_self 1 (bergHarmonic_nonneg hr0 hr1 s))
    (by simp [bergHarmonic_def, show ¬ a ≤ 0 by omega])
    (by rw [bergHarmonic_of_val_top ha rfl]; simp) (fun n ↦ ?_)
  simp_rw [mul_sub, mul_one, sum_sub_distrib,
    sum_stateProb_eq_one (bergDFSM a b ha hb).toDetector hP _ n,
    sum_stateProb_mul_bergHarmonic ha hb hr0 hr1 hr n]

/-- Upper bound `bergHarmonic a b r ⟨a, _⟩ ≤ r ^ (b - 1) / (1 - r) ^ (a - 1)` for `0 < r < 1`. -/
theorem bergHarmonic_init_le {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    bergHarmonic a b r ⟨a, by omega⟩ ≤ r ^ (b - 1) / (1 - r) ^ (a - 1) := by
  obtain ⟨hA0, _, hB0, _, hBA, _, hD0⟩ := bergHarmonic_denom_pos (a := a) (b := b) hr0 hr1
  rw [bergHarmonic_of_val_a ha hb r]
  have hm_le : bHm a b r ≤ bHp a b r := div_le_div_of_nonneg_right
    (mul_le_of_le_one_right hA0.le (sub_le_self 1 hB0.le)) hD0.le
  calc r * bHp a b r + (1 - r) * bHm a b r ≤ r * bHp a b r + (1 - r) * bHp a b r :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hm_le (sub_nonneg.mpr hr1.le))
    _ = bHp a b r := by ring
    _ ≤ r ^ (b - 1) / (1 - r) ^ (a - 1) := div_le_div_of_nonneg_left hA0.le hB0 hBA

/-- Upper bound `1 - bergHarmonic a b r ⟨a, _⟩ ≤ (1 - r) ^ (a - 1) / r ^ (b - 1)`
for `0 < r < 1`. -/
theorem one_sub_bergHarmonic_init_le {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    1 - bergHarmonic a b r ⟨a, by omega⟩ ≤ (1 - r) ^ (a - 1) / r ^ (b - 1) := by
  obtain ⟨hA0, _, hB0, _, _, hAA, hD0⟩ := bergHarmonic_denom_pos (a := a) (b := b) hr0 hr1
  rw [bergHarmonic_of_val_a ha hb r]
  rw [show 1 - (r * bHp a b r + (1 - r) * bHm a b r) =
      (1 - r) ^ (a - 1) * (1 - r * r ^ (b - 1)) / bD a b r by
    have := hD0.ne'; dsimp [bHp, bHm]; field_simp; dsimp [bD]; ring]
  exact (div_le_div_of_nonneg_right
    (mul_le_of_le_one_right hB0.le (sub_le_self 1 (mul_nonneg hr0.le hA0.le))) hD0.le).trans
    (div_le_div_of_nonneg_left hB0.le hA0 hAA)

private lemma branchAsymptoticError_eq_const_of_singleton {S : ℕ} {X : Type*} [Fintype X]
    (D : Detector S X) {p : X → ℝ} (A : AdvStrategy S X {p}) (hyp : Fin 2) :
    branchAsymptoticError D A hyp =
      branchAsymptoticError D (constAdvStrategy S p (Set.mem_singleton p)) hyp := by
  have htr : ∀ n h, trajectoryProb D A n h =
      trajectoryProb D (constAdvStrategy S p (Set.mem_singleton p)) n h := by
    intro n; induction n with
    | zero => simp [trajectoryProb_zero]
    | succ n ih =>
      intro h; rw [trajectoryProb_succ, trajectoryProb_succ, ih _,
        Set.mem_singleton_iff.mp (A.chooseDist_mem n (historyInit h)), constAdvStrategy_chooseDist]
  rw [branchAsymptoticError_def, branchAsymptoticError_def]
  congr 1; ext n; simp [cesaroErrorProb_def, stepErrorProb_def, stateProb_def, htr]

/-- Explicit singleton Bernoulli risk upper bound for `bergDFSM a b ha hb` (`0 < p < q < 1`). -/
theorem bergDFSM_singleton_risk_le {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q < 1) :
    detectorRisk (bergDFSM a b ha hb).toDetector {berDist p} {berDist q} ≤
      max (p ^ (b - 1) / (1 - p) ^ (a - 1)) ((1 - q) ^ (a - 1) / q ^ (b - 1)) := by
  have hp1 : p < 1 := hpq.trans hq1; have hq0 : 0 < q := hp0.trans hpq
  refine detectorRisk_le _ ⟨berDist p, rfl⟩ ⟨berDist q, rfl⟩ fun A0 A1 ↦ ?_
  rw [asymptoticErrorProb_def, branchAsymptoticError_eq_const_of_singleton _ A0 0,
    branchAsymptoticError_eq_const_of_singleton _ A1 1,
    branchAsymptoticError_bergDFSM_zero ha hb
      (Set.singleton_subset_iff.mpr (isProbDist_berDist hp0.le hp1.le)) hp0 hp1 _,
    branchAsymptoticError_bergDFSM_one ha hb
      (Set.singleton_subset_iff.mpr (isProbDist_berDist hq0.le hq1.le)) hq0 hq1 _]
  exact max_le_max (bergHarmonic_init_le ha hb hp0 hp1) (one_sub_bergHarmonic_init_le ha hb hq0 hq1)

/-! ### Section 4: Berg Exponent, Parameter Choice, and Theorem 3 Achievability -/

/-- The Berg–Ordentlich–Shayevitz achievable deterministic binary error exponent. -/
noncomputable def bergExponent (p q : ℝ) : ℝ :=
  (Real.log q * Real.log (1 - p) - Real.log p * Real.log (1 - q)) /
    (Real.log (p * (1 - p)) + Real.log (q * (1 - q)))

theorem bergExponent_def (p q : ℝ) : bergExponent p q =
    (Real.log q * Real.log (1 - p) - Real.log p * Real.log (1 - q)) /
      (Real.log (p * (1 - p)) + Real.log (q * (1 - q))) := by rfl

/-- Optimal state-split ratio `α ∈ (0, 1)` balancing the two error exponents of `bergDFSM`. -/
noncomputable def bergAlpha (p q : ℝ) : ℝ :=
  (Real.log p + Real.log q) / (Real.log (p * (1 - p)) + Real.log (q * (1 - q)))

theorem bergAlpha_def (p q : ℝ) : bergAlpha p q =
    (Real.log p + Real.log q) / (Real.log (p * (1 - p)) + Real.log (q * (1 - q))) := by rfl

/-- Explicit `(a, b)` state-count parameters for `bergDFSM` at memory size `S`. -/
noncomputable def bergParams (p q : ℝ) (S : ℕ) : ℕ × ℕ :=
  (Nat.floor (bergAlpha p q * (S : ℝ)), S - 1 - Nat.floor (bergAlpha p q * (S : ℝ)))

theorem bergParams_def (p q : ℝ) (S : ℕ) : bergParams p q S =
    (Nat.floor (bergAlpha p q * (S : ℝ)), S - 1 - Nat.floor (bergAlpha p q * (S : ℝ))) := by rfl

private lemma berg_log_denom_eq_and_neg {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q < 1) :
    let den := Real.log (p * (1 - p)) + Real.log (q * (1 - q))
    den = Real.log p + Real.log (1 - p) + Real.log q + Real.log (1 - q) ∧
      den < 0 ∧ Real.log p < Real.log q ∧ Real.log q < 0 ∧
      Real.log (1 - q) < Real.log (1 - p) ∧ Real.log (1 - p) < 0 := by
  have hq0 : 0 < q := hp0.trans hpq
  have hlp := Real.log_lt_log hp0 hpq; have hlq := Real.log_neg hq0 hq1
  have hl1q := Real.log_lt_log (by linarith : 0 < 1 - q) (by linarith : 1 - q < 1 - p)
  have hl1p := Real.log_neg (by linarith : 0 < 1 - p) (by linarith : 1 - p < 1)
  have hden : Real.log (p * (1 - p)) + Real.log (q * (1 - q)) =
      Real.log p + Real.log (1 - p) + Real.log q + Real.log (1 - q) := by
    rw [Real.log_mul hp0.ne' (by linarith), Real.log_mul hq0.ne' (by linarith)]; ring
  exact ⟨hden, by linarith, hlp, hlq, hl1q, hl1p⟩

/-- For `0 < p < q < 1`, `0 < bergExponent p q`. -/
theorem bergExponent_pos {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q < 1) :
    0 < bergExponent p q := by
  obtain ⟨_, hden_neg, hlp, hlq, hl1q, hl1p⟩ := berg_log_denom_eq_and_neg hp0 hpq hq1
  have := mul_neg_of_neg_of_pos hlq (sub_pos.mpr hl1q)
  have := mul_neg_of_pos_of_neg (sub_pos.mpr hlp) (hl1q.trans hl1p)
  rw [bergExponent_def]; exact div_pos_of_neg_of_neg (by linarith) hden_neg

/-- For `0 < p < q < 1`, `0 < bergAlpha p q`. -/
theorem bergAlpha_pos {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q < 1) : 0 < bergAlpha p q := by
  obtain ⟨_, hden_neg, hlp, hlq, _, _⟩ := berg_log_denom_eq_and_neg hp0 hpq hq1
  rw [bergAlpha_def]; exact div_pos_of_neg_of_neg (by linarith) hden_neg

/-- For `0 < p < q < 1`, `bergAlpha p q < 1`. -/
theorem bergAlpha_lt_one {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q < 1) :
    bergAlpha p q < 1 := by
  obtain ⟨hden_eq, hden_neg, _, _, hl1q, hl1p⟩ := berg_log_denom_eq_and_neg hp0 hpq hq1
  rw [bergAlpha_def, div_lt_one_of_neg hden_neg, hden_eq]; linarith

/-- Eventually in `S`, `bergParams p q S` satisfies `2 ≤ a`, `2 ≤ b`, and `a + b + 1 = S`. -/
theorem bergParams_eventually {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q < 1) :
    ∀ᶠ S : ℕ in atTop, 2 ≤ (bergParams p q S).1 ∧ 2 ≤ (bergParams p q S).2 ∧
      (bergParams p q S).1 + (bergParams p q S).2 + 1 = S := by
  have hα0 := bergAlpha_pos hp0 hpq hq1; have hα1 := bergAlpha_lt_one hp0 hpq hq1
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop hα0).eventually_ge_atTop 2,
    (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hα1)).eventually_ge_atTop 3]
    with S hS1 hS2
  have ha_ge : 2 ≤ Nat.floor (bergAlpha p q * (S : ℝ)) :=
    (Nat.le_floor_iff (mul_nonneg hα0.le (Nat.cast_nonneg S))).mpr (by exact_mod_cast hS1)
  have ha_le := Nat.floor_le (mul_nonneg hα0.le (Nat.cast_nonneg S))
  have hsum_le : Nat.floor (bergAlpha p q * (S : ℝ)) + 3 ≤ S := by
    exact_mod_cast (by linarith : (Nat.floor (bergAlpha p q * (S : ℝ)) : ℝ) + 3 ≤ (S : ℝ))
  rw [bergParams_def]; dsimp; exact ⟨ha_ge, by omega, by omega⟩

private lemma tendsto_bergParams_ratios {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q < 1) :
    Tendsto (fun S : ℕ ↦ (((bergParams p q S).1 - 1 : ℕ) : ℝ) / (S : ℝ)) atTop (𝓝 (bergAlpha p q)) ∧
      Tendsto (fun S : ℕ ↦ (((bergParams p q S).2 - 1 : ℕ) : ℝ) / (S : ℝ))
        atTop (𝓝 (1 - bergAlpha p q)) := by
  have hα0 := bergAlpha_pos hp0 hpq hq1
  have ha1 : Tendsto (fun S : ℕ ↦ (((bergParams p q S).1 - 1 : ℕ) : ℝ) / (S : ℝ))
      atTop (𝓝 (bergAlpha p q)) := by
    have hlo : Tendsto (fun S : ℕ ↦ bergAlpha p q - 2 / (S : ℝ)) atTop (𝓝 (bergAlpha p q)) := by
      simpa using (tendsto_const_nhds (x := bergAlpha p q)).sub
        ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_ <;>
      filter_upwards [bergParams_eventually hp0 hpq hq1, eventually_ge_atTop 1] with S hS hS1 <;>
      have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr (by omega)
    · have h1 := (div_lt_div_iff_of_pos_right hS_pos).mpr (by
        rw [Nat.cast_sub (by omega : 1 ≤ (bergParams p q S).1), Nat.cast_one, bergParams_def]
        dsimp; linarith [Nat.lt_floor_add_one (bergAlpha p q * (S : ℝ))] :
        bergAlpha p q * (S : ℝ) - 2 < (((bergParams p q S).1 - 1 : ℕ) : ℝ))
      rw [sub_div, mul_div_cancel_right₀ _ hS_pos.ne'] at h1; exact h1.le
    · refine (div_le_iff₀ hS_pos).mpr ?_
      rw [Nat.cast_sub (by omega : 1 ≤ (bergParams p q S).1), Nat.cast_one, bergParams_def]
      dsimp; linarith [Nat.floor_le (mul_nonneg hα0.le (Nat.cast_nonneg S))]
  have hb1 : Tendsto (fun S : ℕ ↦ (((bergParams p q S).2 - 1 : ℕ) : ℝ) / (S : ℝ))
      atTop (𝓝 (1 - bergAlpha p q)) := by
    have hsub := ((tendsto_const_nhds (x := (1 : ℝ))).sub ha1).sub
      ((tendsto_const_nhds (x := (3 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at hsub; refine hsub.congr' ?_
    filter_upwards [bergParams_eventually hp0 hpq hq1, eventually_ge_atTop 1] with S hS hS1
    have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr (by omega)
    have hreal : (((bergParams p q S).2 - 1 : ℕ) : ℝ) +
        (((bergParams p q S).1 - 1 : ℕ) : ℝ) + 3 = (S : ℝ) := by
      exact_mod_cast (by omega : (bergParams p q S).2 - 1 + ((bergParams p q S).1 - 1) + 3 = S)
    rw [show (((bergParams p q S).2 - 1 : ℕ) : ℝ) =
      (S : ℝ) - (((bergParams p q S).1 - 1 : ℕ) : ℝ) - 3 by linarith]; field_simp
  exact ⟨ha1, hb1⟩

private lemma pow_div_pow_le_exp_of_rate {x y : ℝ} (hx : 0 < x) (hy : 0 < y) {m n S : ℕ}
    (hS : (0 : ℝ) < S) {L : ℝ}
    (hL : L ≤ -(((m : ℝ) / (S : ℝ)) * Real.log x - ((n : ℝ) / (S : ℝ)) * Real.log y)) :
    x ^ m / y ^ n ≤ Real.exp (-L * (S : ℝ)) := by
  have hS_ne : (S : ℝ) ≠ 0 := hS.ne'
  have harg : (m : ℝ) * Real.log x - (n : ℝ) * Real.log y ≤ -L * (S : ℝ) :=
    (show (m : ℝ) * Real.log x - (n : ℝ) * Real.log y =
      ((m : ℝ) / (S : ℝ) * Real.log x - (n : ℝ) / (S : ℝ) * Real.log y) * (S : ℝ) by field_simp) ▸
      mul_le_mul_of_nonneg_right (by linarith) hS.le
  calc x ^ m / y ^ n = Real.exp ((m : ℝ) * Real.log x - (n : ℝ) * Real.log y) := by
        rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hx, Real.exp_log hy]
    _ ≤ Real.exp (-L * (S : ℝ)) := Real.exp_le_exp.mpr harg

/-- Explicit eventual exponential risk bound for `bergDFSM` on `{berDist p}` vs `{berDist q}`
under `0 < p < q < 1` and `L < bergExponent p q`, parameterized for reuse via
`DeterministicCoupling`. -/
theorem bergDFSM_eventual_risk_bound {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q < 1)
    {L : ℝ} (hL : L < bergExponent p q) :
    ∀ᶠ S : ℕ in atTop,
      ∃ (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (_ : a + b + 1 = S),
        detectorRisk (bergDFSM a b ha hb).toDetector {berDist p} {berDist q} ≤
          Real.exp (-L * (S : ℝ)) := by
  have hq0 : 0 < q := hp0.trans hpq
  obtain ⟨hden_eq, hden_neg, _, _, _, _⟩ := berg_log_denom_eq_and_neg hp0 hpq hq1
  obtain ⟨ha1, hb1⟩ := tendsto_bergParams_ratios hp0 hpq hq1
  have hden_ne : Real.log p + Real.log (1 - p) + Real.log q + Real.log (1 - q) ≠ 0 :=
    hden_eq ▸ hden_neg.ne
  have hr0 : Tendsto (fun S : ℕ ↦ -((((bergParams p q S).2 - 1 : ℕ) : ℝ) / (S : ℝ) *
      Real.log p - (((bergParams p q S).1 - 1 : ℕ) : ℝ) / (S : ℝ) * Real.log (1 - p)))
      atTop (𝓝 (bergExponent p q)) :=
    (show -((1 - bergAlpha p q) * Real.log p - bergAlpha p q * Real.log (1 - p)) =
      bergExponent p q by rw [bergAlpha_def, bergExponent_def, hden_eq]; field_simp; ring) ▸
      ((hb1.mul_const (Real.log p)).sub (ha1.mul_const (Real.log (1 - p)))).neg
  have hr1 : Tendsto (fun S : ℕ ↦ -((((bergParams p q S).1 - 1 : ℕ) : ℝ) / (S : ℝ) *
      Real.log (1 - q) - (((bergParams p q S).2 - 1 : ℕ) : ℝ) / (S : ℝ) * Real.log q))
      atTop (𝓝 (bergExponent p q)) :=
    (show -(bergAlpha p q * Real.log (1 - q) - (1 - bergAlpha p q) * Real.log q) =
      bergExponent p q by rw [bergAlpha_def, bergExponent_def, hden_eq]; field_simp; ring) ▸
      ((ha1.mul_const (Real.log (1 - q))).sub (hb1.mul_const (Real.log q))).neg
  filter_upwards [bergParams_eventually hp0 hpq hq1, eventually_ge_atTop 1,
    (hr0.eventually (Ioi_mem_nhds hL)).mono (fun _ h ↦ h.le),
    (hr1.eventually (Ioi_mem_nhds hL)).mono (fun _ h ↦ h.le)]
    with S ⟨ha, hb, hS⟩ hS1 hr0_ge hr1_ge
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr (by omega)
  exact ⟨(bergParams p q S).1, (bergParams p q S).2, ha, hb, hS,
    (bergDFSM_singleton_risk_le ha hb hp0 hpq hq1).trans (max_le
      (pow_div_pow_le_exp_of_rate hp0 (by linarith) hS_pos hr0_ge)
      (pow_div_pow_le_exp_of_rate (by linarith) hq0 hS_pos hr1_ge))⟩

/-- Upper bound on normalized log-minimax risk via Hellman–Cover, giving coboundedness. -/
theorem isBoundedUnder_le_neg_log_detMinimaxRisk_ber {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) {P0 P1 : Set (Fin 2 → ℝ)} (hp_mem : berDist p ∈ P0)
    (hq_mem : berDist q ∈ P1) (hP0 : P0 ⊆ probSimplex (Fin 2)) (hP1 : P1 ⊆ probSimplex (Fin 2)) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun S : ℕ ↦ -(1 / (S : ℝ)) * Real.log (detMinimaxRisk P0 P1 S)) := by
  have hfin : gammaHC (berDist p) (berDist q) ≠ ⊤ := by
    rw [gammaHC_eq_ofReal_sSup (isProbDist_berDist hp0.le hp1.le) (isProbDist_berDist hq0.le hq1.le)
      (fun x ↦ by fin_cases x <;> simp <;> linarith) (fun x ↦ by fin_cases x <;> simp <;> linarith)]
    exact ENNReal.ofReal_ne_top
  let g : ℝ := (gammaHC (berDist p) (berDist q)).toReal
  have hg1 : 1 ≤ g := ENNReal.toReal_one ▸ ENNReal.toReal_mono hfin
    (one_le_gammaHC (isProbDist_berDist hp0.le hp1.le) (isProbDist_berDist hq0.le hq1.le))
  refine ⟨Real.log (2 * g), eventually_map.mpr ?_⟩
  filter_upwards [eventually_ge_atTop 1] with S hS
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr (by omega)
  have h_hc : 1 / (1 + Real.sqrt (g ^ (S - 1))) ≤ detMinimaxRisk P0 P1 S := by
    rw [← inv_one_add_rpow_toReal_eq_sqrt hfin S]
    exact le_detMinimaxRisk hS fun D ↦
      hellmanCover_converse_detectorRisk D.toDetector hP0 hP1 hp_mem hq_mem
  have h_sqrt : Real.sqrt (g ^ (S - 1)) ≤ g ^ S :=
    (Real.sqrt_le_sqrt (by rw [← pow_mul]; exact pow_le_pow_right₀ hg1 (by omega))).trans
      (Real.sqrt_sq (pow_nonneg (by linarith : 0 ≤ g) S)).le
  have h_den : 1 + Real.sqrt (g ^ (S - 1)) ≤ (2 * g) ^ S := by
    have h2 : 2 ≤ (2 : ℝ) ^ S := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hS
    calc 1 + Real.sqrt (g ^ (S - 1)) ≤ g ^ S + g ^ S := add_le_add (one_le_pow₀ hg1) h_sqrt
      _ ≤ (2 : ℝ) ^ S * g ^ S := by
        nlinarith [pow_nonneg (by linarith : 0 ≤ g) S, h2]
      _ = (2 * g) ^ S := (mul_pow _ _ _).symm
  have h_log : -(S : ℝ) * Real.log (2 * g) ≤ Real.log (detMinimaxRisk P0 P1 S) := by
    have h1 := Real.log_le_log (by positivity : 0 < 1 / (2 * g) ^ S)
      ((one_div_le_one_div_of_le (by positivity) h_den).trans h_hc)
    rw [one_div, Real.log_inv, Real.log_pow] at h1; linarith
  calc -(1 / (S : ℝ)) * Real.log (detMinimaxRisk P0 P1 S)
      ≤ -(1 / (S : ℝ)) * (-(S : ℝ) * Real.log (2 * g)) :=
        mul_le_mul_of_nonpos_left h_log (neg_nonpos.mpr (by positivity))
    _ = Real.log (2 * g) := by field_simp

private lemma eventually_neg_log_risk_ge_of_exp {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) {P0 P1 : Set (Fin 2 → ℝ)} (hp_mem : berDist p ∈ P0)
    (hq_mem : berDist q ∈ P1) (hP0 : P0 ⊆ probSimplex (Fin 2)) (hP1 : P1 ⊆ probSimplex (Fin 2))
    {L : ℝ} (hexp : ∀ᶠ S : ℕ in atTop, detMinimaxRisk P0 P1 S ≤ Real.exp (-L * (S : ℝ))) :
    ∀ᶠ S : ℕ in atTop, L ≤ -(1 / (S : ℝ)) * Real.log (detMinimaxRisk P0 P1 S) := by
  filter_upwards [hexp, eventually_ge_atTop 1] with S hS_le hS1
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr (by omega)
  have hlog : Real.log (detMinimaxRisk P0 P1 S) ≤ -L * (S : ℝ) := by
    simpa [Real.log_exp] using
      Real.log_le_log (detMinimaxRisk_pos_ber hp0 hp1 hq0 hq1 hp_mem hq_mem hP0 hP1 hS1) hS_le
  exact (show -(1 / (S : ℝ)) * (-L * (S : ℝ)) = L by field_simp) ▸
    mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (by positivity : (0 : ℝ) ≤ 1 / S))

/-- Reusable helper for `realDetErrorExponent` lower bounds from eventual `exp(-L * S)` bounds. -/
theorem le_realDetErrorExponent_ber_of_eventually_le_exp {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) {P0 P1 : Set (Fin 2 → ℝ)} (hp_mem : berDist p ∈ P0)
    (hq_mem : berDist q ∈ P1) (hP0 : P0 ⊆ probSimplex (Fin 2)) (hP1 : P1 ⊆ probSimplex (Fin 2))
    {E : ℝ} (hE : ∀ L < E, ∀ᶠ S : ℕ in atTop, detMinimaxRisk P0 P1 S ≤ Real.exp (-L * (S : ℝ))) :
    E ≤ realDetErrorExponent P0 P1 := by
  have hbdd := isBoundedUnder_le_neg_log_detMinimaxRisk_ber hp0 hp1 hq0 hq1 hp_mem hq_mem hP0 hP1
  have hL : ∀ L < E, L ≤ realDetErrorExponent P0 P1 := fun L hL ↦ by
    rw [realDetErrorExponent_def]
    exact Filter.le_liminf_of_le hbdd.isCoboundedUnder_ge
      (eventually_neg_log_risk_ge_of_exp hp0 hp1 hq0 hq1 hp_mem hq_mem hP0 hP1 (hE L hL))
  by_contra hlt; push Not at hlt
  linarith [hL ((realDetErrorExponent P0 P1 + E) / 2) (by linarith)]

/-- Reusable helper for `detErrorExponent` lower bounds in `EReal` from eventual `exp(-L * S)`
bounds. -/
theorem le_detErrorExponent_ber_of_eventually_le_exp {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) {P0 P1 : Set (Fin 2 → ℝ)} (hp_mem : berDist p ∈ P0)
    (hq_mem : berDist q ∈ P1) (hP0 : P0 ⊆ probSimplex (Fin 2)) (hP1 : P1 ⊆ probSimplex (Fin 2))
    {E : ℝ} (hE : ∀ L < E, ∀ᶠ S : ℕ in atTop, detMinimaxRisk P0 P1 S ≤ Real.exp (-L * (S : ℝ))) :
    (E : EReal) ≤ detErrorExponent P0 P1 := by
  have hL : ∀ L < E, (L : EReal) ≤ detErrorExponent P0 P1 := fun L hL ↦ by
    rw [detErrorExponent_def]; refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_neg_log_risk_ge_of_exp hp0 hp1 hq0 hq1 hp_mem hq_mem hP0 hP1
      (hE L hL), eventually_ge_atTop 1] with S hreal hS1
    have hpos := detMinimaxRisk_pos_ber hp0 hp1 hq0 hq1 hp_mem hq_mem hP0 hP1 hS1
    rw [ENNReal.log_ofReal_of_pos hpos, ← EReal.coe_neg, ← EReal.coe_mul, ← one_div]
    exact EReal.coe_le_coe_iff.mpr hreal
  by_contra hlt; push Not at hlt
  by_cases hbot : detErrorExponent P0 P1 = ⊥
  · have h0 := hL (E - 1) (by linarith)
    rw [hbot] at h0; exact (EReal.bot_lt_coe _).not_ge h0
  by_cases htop : detErrorExponent P0 P1 = ⊤
  · rw [htop] at hlt; exact not_top_lt hlt
  let r : ℝ := (detErrorExponent P0 P1).toReal
  have hcoe : (r : EReal) = detErrorExponent P0 P1 := EReal.coe_toReal htop hbot
  rw [← hcoe, EReal.coe_lt_coe_iff] at hlt
  have hmid := hL ((r + E) / 2) (by linarith)
  rw [← hcoe, EReal.coe_le_coe_iff] at hmid; linarith

private lemma berg_detMinimaxRisk_singleton_eventually_le_exp {p q : ℝ} (hp0 : 0 < p) (hpq : p < q)
    (hq1 : q < 1) {L : ℝ} (hL : L < bergExponent p q) :
    ∀ᶠ S : ℕ in atTop, detMinimaxRisk ({berDist p} : Set (Fin 2 → ℝ)) {berDist q} S ≤
      Real.exp (-L * (S : ℝ)) := by
  have hP0 : ({berDist p} : Set (Fin 2 → ℝ)) ⊆ probSimplex (Fin 2) :=
    Set.singleton_subset_iff.mpr (isProbDist_berDist hp0.le (hpq.trans hq1).le)
  have hP1 : ({berDist q} : Set (Fin 2 → ℝ)) ⊆ probSimplex (Fin 2) :=
    Set.singleton_subset_iff.mpr (isProbDist_berDist (hp0.trans hpq).le hq1.le)
  filter_upwards [bergDFSM_eventual_risk_bound hp0 hpq hq1 hL] with S ⟨a, b, ha, hb, hS, hrisk⟩
  subst hS
  exact (detMinimaxRisk_le ⟨berDist p, rfl⟩ ⟨berDist q, rfl⟩ hP0 hP1 (bergDFSM a b ha hb)).trans
    hrisk

/-- Real-valued deterministic binary singleton achievability bound via `bergDFSM`:
`bergExponent p q ≤ realDetErrorExponent {berDist p} {berDist q}` for `0 < p < q < 1`. -/
theorem realDetErrorExponent_ber_ge {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q < 1) :
    bergExponent p q ≤ realDetErrorExponent {berDist p} {berDist q} :=
  le_realDetErrorExponent_ber_of_eventually_le_exp hp0 (hpq.trans hq1) (hp0.trans hpq) hq1 rfl rfl
    (Set.singleton_subset_iff.mpr (isProbDist_berDist hp0.le (hpq.trans hq1).le))
    (Set.singleton_subset_iff.mpr (isProbDist_berDist (hp0.trans hpq).le hq1.le))
    fun _ hL ↦ berg_detMinimaxRisk_singleton_eventually_le_exp hp0 hpq hq1 hL

/-- Deterministic binary singleton achievability lower bound (Berg–Ordentlich–Shayevitz): for
`0 < p < q < 1`, `(bergExponent p q : EReal) ≤ detErrorExponent {berDist p} {berDist q}`. -/
theorem nonAdv_bin_det_achievability {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) (hq1 : q < 1) :
    (bergExponent p q : EReal) ≤ detErrorExponent {berDist p} {berDist q} :=
  le_detErrorExponent_ber_of_eventually_le_exp hp0 (hpq.trans hq1) (hp0.trans hpq) hq1 rfl rfl
    (Set.singleton_subset_iff.mpr (isProbDist_berDist hp0.le (hpq.trans hq1).le))
    (Set.singleton_subset_iff.mpr (isProbDist_berDist (hp0.trans hpq).le hq1.le))
    fun _ hL ↦ berg_detMinimaxRisk_singleton_eventually_le_exp hp0 hpq hq1 hL

end Papers.arxiv_2605_12063

end
