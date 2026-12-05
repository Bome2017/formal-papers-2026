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
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Sequences

/-!
# Binary Deterministic FSM Converse (Berg–Ordentlich–Shayevitz 2020)

Formalization of Berg–Ordentlich–Shayevitz (2020, Theorem 1), cited as Theorem 6 in Section VII
of Managoli and Prabhakaran (`arXiv:2605.12063v2`), together with
its adversarial interval extension, under standard Lean axioms.

## Main declarations
* `dfsmMat`, `matPow`, `cesaroMat`, `stateProb_dfsm_constAdv`: binary DFSM transition matrix,
  `n`-step matrix powers, and Cesàro state-transition averages under i.i.d. `Ber(r)`.
* `IsDFSMClosed`, `exists_minimal_isDFSMClosed`: invariant DFSM state subsets and minimal closed
  subcomponents.
* `det_converse_finite_bound`, `detMinimaxRisk_ber_log_le`: finite-state harmonic minimum
  principle lower bound on binary DFSM minimax risk.
* `nonAdv_bin_det_converse_real`, `nonAdv_bin_det_converse`,
  `detErrorExponent_nonAdv_bin_converse`, `adv_bin_det_converse_real`, `adv_bin_det_converse`,
  `detErrorExponent_adv_bin_converse`: singleton and adversarial composite Bernoulli interval
  deterministic converse inequalities.

## Source correspondence
* `journal_version.tex` (`arXiv:2605.12063v2`), Section VII:
  - Theorem 6 (`\label{thm:non_adv_bin_det_converse}`, lines 667–678):
    `nonAdv_bin_det_converse`, `adv_bin_det_converse`.

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2605_12063

open Finset Filter ProbabilityTheory Topology
open scoped ENNReal NNReal

/-! ### Section 1: Markov Matrix, Matrix Powers, and Cesàro Subsequence Limit -/

/-- State transition matrix `P_r(s, t)` of a binary DFSM `D` under `Ber(r)`. -/
def dfsmMat {S : ℕ} (D : DFSM S (Fin 2)) (r : ℝ) (s t : Fin S) : ℝ :=
  (if D.trans s 0 = t then 1 - r else 0) + (if D.trans s 1 = t then r else 0)
theorem dfsmMat_def {S : ℕ} (D : DFSM S (Fin 2)) (r : ℝ) (s t : Fin S) : dfsmMat D r s t =
    (if D.trans s 0 = t then 1 - r else 0) + (if D.trans s 1 = t then r else 0) := by rfl

/-- Entries of `dfsmMat D r` are non-negative for `r ∈ [0, 1]`. -/
theorem dfsmMat_nonneg {S : ℕ} (D : DFSM S (Fin 2)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (s t : Fin S) : 0 ≤ dfsmMat D r s t := by
  rw [dfsmMat_def]; exact add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith)

/-- Every row of `dfsmMat D r` sums to `1`. -/
theorem sum_dfsmMat_eq_one {S : ℕ} (D : DFSM S (Fin 2)) (r : ℝ) (s : Fin S) :
    ∑ t : Fin S, dfsmMat D r s t = 1 := by
  simp only [dfsmMat_def, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte]; ring
private lemma min_le_dfsmMat {S : ℕ} (D : DFSM S (Fin 2)) (r : ℝ) {s t : Fin S}
    (h : D.trans s 0 = t ∨ D.trans s 1 = t) : min r (1 - r) ≤ dfsmMat D r s t := by
  rw [dfsmMat_def]; rcases h with h0 | h1 <;> split_ifs <;>
    linarith [min_le_left r (1 - r), min_le_right r (1 - r)]

/-- `n`-step power of a transition matrix `P : Fin S → Fin S → ℝ`. -/
def matPow {S : ℕ} (P : Fin S → Fin S → ℝ) : ℕ → Fin S → Fin S → ℝ
  | 0, s, t => if s = t then 1 else 0
  | n + 1, s, t => ∑ u : Fin S, matPow P n s u * P u t
@[simp] theorem matPow_zero {S : ℕ} (P : Fin S → Fin S → ℝ) (s t : Fin S) :
    matPow P 0 s t = if s = t then 1 else 0 := by rfl

/-- Right multiplication recurrence for `(n + 1)`-step matrix powers. -/
theorem matPow_succ {S : ℕ} (P : Fin S → Fin S → ℝ) (n : ℕ) (s t : Fin S) :
    matPow P (n + 1) s t = ∑ u : Fin S, matPow P n s u * P u t := by rfl
@[simp] theorem matPow_one {S : ℕ} (P : Fin S → Fin S → ℝ) (s t : Fin S) :
    matPow P 1 s t = P s t := by simp [matPow_succ]

/-- Chapman–Kolmogorov identity `matPow P (m + n) = matPow P m * matPow P n`. -/
theorem matPow_add {S : ℕ} (P : Fin S → Fin S → ℝ) (m : ℕ) : ∀ (n : ℕ) (s t : Fin S),
    matPow P (m + n) s t = ∑ u : Fin S, matPow P m s u * matPow P n u t
  | 0, s, t => by simp
  | n + 1, s, t => by
      rw [← add_assoc, matPow_succ]; simp_rw [matPow_add P m n, sum_mul]; rw [sum_comm]
      exact sum_congr rfl fun u _ ↦ by rw [matPow_succ, mul_sum]; simp_rw [mul_assoc]

/-- Left multiplication recurrence for `(n + 1)`-step matrix powers. -/
theorem matPow_succ_left {S : ℕ} (P : Fin S → Fin S → ℝ) (n : ℕ) (s t : Fin S) :
    matPow P (n + 1) s t = ∑ u : Fin S, P s u * matPow P n u t := by
  have h := matPow_add P 1 n s t; rw [add_comm] at h; simpa using h

/-- Under `Ber(r)`, DFSM state probabilities equal `matPow (dfsmMat D r)`. -/
theorem stateProb_dfsm_constAdv {S : ℕ} (D : DFSM S (Fin 2)) {P : Set (Fin 2 → ℝ)} (r : ℝ)
    (hr : berDist r ∈ P) : ∀ (n : ℕ) (t : Fin S),
      stateProb D.toDetector (constAdvStrategy S (berDist r) hr) n t =
        matPow (dfsmMat D r) n D.init t
  | 0, t => by simp [eq_comm]
  | n + 1, t => by
      rw [stateProb_constAdvStrategy_succ, matPow_succ]; refine sum_congr rfl fun s _ ↦ ?_
      rw [stateProb_dfsm_constAdv D r hr n s, Fin.sum_univ_two, berDist_apply_zero,
        berDist_apply_one, dfsmMat_def]; simp only [DFSM.toDetector_trans]; split_ifs <;> ring

private lemma matPow_nonneg {S : ℕ} {P : Fin S → Fin S → ℝ} (hP : ∀ s t, 0 ≤ P s t) :
    ∀ (n : ℕ) (s t : Fin S), 0 ≤ matPow P n s t
  | 0, s, t => by rw [matPow_zero]; split_ifs <;> norm_num
  | n + 1, s, t => sum_nonneg fun u _ ↦ mul_nonneg (matPow_nonneg hP n s u) (hP u t)
private lemma sum_matPow_eq_one {S : ℕ} {P : Fin S → Fin S → ℝ} (hP1 : ∀ s, ∑ t, P s t = 1) :
    ∀ (n : ℕ) (s : Fin S), ∑ t : Fin S, matPow P n s t = 1
  | 0, s => by simp
  | n + 1, s => by
      simp_rw [matPow_succ]; rw [sum_comm]; simp_rw [← mul_sum, hP1, mul_one]
      exact sum_matPow_eq_one hP1 n s
private lemma matPow_ge_mul {S : ℕ} {P : Fin S → Fin S → ℝ} (hP : ∀ s t, 0 ≤ P s t)
    {a b : ℝ} (hb : 0 ≤ b) {m n : ℕ} {s u t : Fin S} (h1 : a ≤ matPow P m s u)
    (h2 : b ≤ matPow P n u t) : a * b ≤ matPow P (m + n) s t := by
  rw [matPow_add]; exact (mul_le_mul h1 h2 hb (matPow_nonneg hP m s u)).trans (single_le_sum
    (fun v _ ↦ mul_nonneg (matPow_nonneg hP m s v) (matPow_nonneg hP n v t)) (mem_univ u))
private lemma matPow_step_ge {S : ℕ} (D : DFSM S (Fin 2)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {d : ℕ} {s u t : Fin S} (hpow : (min r (1 - r)) ^ d ≤ matPow (dfsmMat D r) d s u)
    (htr : D.trans u 0 = t ∨ D.trans u 1 = t) :
    (min r (1 - r)) ^ (d + 1) ≤ matPow (dfsmMat D r) (d + 1) s t := by
  rw [pow_succ]; exact matPow_ge_mul (dfsmMat_nonneg D hr0 hr1) (le_min hr0 (by linarith)) hpow
    (by rw [matPow_one]; exact min_le_dfsmMat D r htr)

/-- Cesàro time-average matrix `(1 / N) ∑_{i=1}^N P^i`. -/
noncomputable def cesaroMat {S : ℕ} (P : Fin S → Fin S → ℝ) (N : ℕ) (s t : Fin S) : ℝ :=
  (1 / (N : ℝ)) * ∑ i ∈ Icc 1 N, matPow P i s t
theorem cesaroMat_def {S : ℕ} (P : Fin S → Fin S → ℝ) (N : ℕ) (s t : Fin S) :
    cesaroMat P N s t = (1 / (N : ℝ)) * ∑ i ∈ Icc 1 N, matPow P i s t := by rfl
private lemma sum_cesaroMat_eq_one {S : ℕ} {P : Fin S → Fin S → ℝ} (hP1 : ∀ s, ∑ t, P s t = 1)
    {N : ℕ} (hN : 1 ≤ N) (s : Fin S) : ∑ t : Fin S, cesaroMat P N s t = 1 := by
  simp only [cesaroMat_def, ← mul_sum]; rw [sum_comm]; simp_rw [sum_matPow_eq_one hP1]
  simp only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  exact one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega))
private lemma cesaroMat_telescoping_bound {S : ℕ} {P : Fin S → Fin S → ℝ}
    (hP0 : ∀ s t, 0 ≤ P s t) (hP1 : ∀ s, ∑ t, P s t = 1) (N : ℕ) (s t : Fin S) :
    |(1 / (N : ℝ)) * (∑ i ∈ Icc 1 N, matPow P (i + 1) s t) - cesaroMat P N s t| ≤
      1 / (N : ℝ) := by
  have hshift : (∑ i ∈ Icc 1 N, matPow P (i + 1) s t) + matPow P 1 s t =
      (∑ i ∈ Icc 1 N, matPow P i s t) + matPow P (N + 1) s t := by
    induction N with
    | zero => simp
    | succ M ih => rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega)]; linarith
  rw [matPow_one] at hshift
  rw [cesaroMat_def, ← mul_sub, show (∑ i ∈ Icc 1 N, matPow P (i + 1) s t) -
      ∑ i ∈ Icc 1 N, matPow P i s t = matPow P (N + 1) s t - P s t by linarith,
    abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))]
  have := (single_le_sum (fun u _ ↦ hP0 s u) (mem_univ t)).trans_eq (hP1 s)
  have := (single_le_sum (fun u _ ↦ matPow_nonneg hP0 (N + 1) s u) (mem_univ t)).trans_eq
    (sum_matPow_eq_one hP1 (N + 1) s)
  have habs : |matPow P (N + 1) s t - P s t| ≤ 1 :=
    abs_le.mpr ⟨by linarith [matPow_nonneg hP0 (N + 1) s t], by linarith [hP0 s t]⟩
  simpa using mul_le_mul_of_nonneg_left habs (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))

/-- Compactness extracts a subsequential Cesàro limit `M` satisfying `P * M = M` and `M * P = M`.
-/
theorem exists_cesaroLimit {S : ℕ} (P : Fin S → Fin S → ℝ) (hP0 : ∀ s t, 0 ≤ P s t)
    (hP1 : ∀ s, ∑ t, P s t = 1) :
    ∃ (M : Fin S → Fin S → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ s t, Tendsto (fun k ↦ cesaroMat P (φ k) s t) atTop (𝓝 (M s t))) ∧
      (∀ s t, 0 ≤ M s t) ∧ (∀ s, ∑ t, M s t = 1) ∧
      (∀ s t, ∑ u, P s u * M u t = M s t) ∧ (∀ s t, ∑ u, M s u * P u t = M s t) := by
  have hnn : ∀ N s t, 0 ≤ cesaroMat P N s t := fun N s t ↦
    mul_nonneg (by positivity) (sum_nonneg fun i _ ↦ matPow_nonneg hP0 i s t)
  have hle1 : ∀ N s t, cesaroMat P N s t ≤ 1 := fun N s t ↦ by
    by_cases hN : N = 0; · subst hN; simp [cesaroMat_def]
    · exact (single_le_sum (fun u _ ↦ hnn N s u) (mem_univ t)).trans_eq
        (sum_cesaroMat_eq_one hP1 (Nat.one_le_iff_ne_zero.mpr hN) s)
  rcases (isCompact_pi_infinite fun _ ↦ isCompact_Icc).tendsto_subseq
      (x := fun N (p : Fin S × Fin S) ↦ cesaroMat P N p.1 p.2)
      (fun N p ↦ ⟨hnn N p.1 p.2, hle1 N p.1 p.2⟩) with ⟨A, hA, φ, hφ, hlim⟩
  let M : Fin S → Fin S → ℝ := fun s t ↦ A (s, t)
  have hpt : ∀ s t, Tendsto (fun k ↦ cesaroMat P (φ k) s t) atTop (𝓝 (M s t)) :=
    fun s t ↦ (tendsto_pi_nhds.mp hlim) (s, t)
  have hinv0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (φ k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  have hM1 : ∀ s, ∑ t, M s t = 1 := fun s ↦ tendsto_nhds_unique
    (tendsto_finsetSum univ fun t _ ↦ hpt s t) (tendsto_const_nhds.congr'
      ((eventually_ge_atTop 1).mono fun k hk ↦
        (sum_cesaroMat_eq_one hP1 (hk.trans (hφ.id_le k)) s).symm))
  have htel : ∀ s t (f : ℕ → ℝ) (L : ℝ), Tendsto f atTop (𝓝 L) →
      (∀ k, f k = (1 / (φ k : ℝ)) * ∑ i ∈ Icc 1 (φ k), matPow P (i + 1) s t) → L = M s t :=
    fun s t f L hf heq ↦ sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_tendsto_of_tendsto
      (hf.sub (hpt s t)).abs hinv0 (Eventually.of_forall fun k ↦ by
        dsimp only; rw [heq k]; exact cesaroMat_telescoping_bound hP0 hP1 (φ k) s t)))
  refine ⟨M, φ, hφ, hpt, fun s t ↦ (hA (s, t)).1, hM1, fun s t ↦ htel s t _ _
      (tendsto_finsetSum univ fun u _ ↦ (hpt u t).const_mul (P s u)) (fun k ↦ ?_),
    fun s t ↦ htel s t _ _
      (tendsto_finsetSum univ fun u _ ↦ (hpt s u).mul_const (P u t)) (fun k ↦ ?_)⟩
  · simp_rw [cesaroMat_def, mul_left_comm (P s _) (1 / (φ k : ℝ)), ← mul_sum]; congr 1
    simp_rw [mul_sum]; rw [sum_comm]; exact sum_congr rfl fun i _ ↦ (matPow_succ_left P i s t).symm
  · simp_rw [cesaroMat_def, mul_assoc, ← mul_sum]; congr 1
    simp_rw [sum_mul]; rw [sum_comm]; exact sum_congr rfl fun i _ ↦ (matPow_succ P i s t).symm
private lemma sum_decide_cesaroLimit_le_branchAsymptoticError {S : ℕ} (D : DFSM S (Fin 2))
    {r : ℝ} {Pset : Set (Fin 2 → ℝ)} (hPset : Pset ⊆ probSimplex (Fin 2)) (hr : berDist r ∈ Pset)
    {M : Fin S → Fin S → ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : ∀ s t, Tendsto (fun k ↦ cesaroMat (dfsmMat D r) (φ k) s t) atTop (𝓝 (M s t)))
    (hyp : Fin 2) : (∑ t : Fin S, if D.decide t ≠ hyp then M D.init t else 0) ≤
      branchAsymptoticError D.toDetector (constAdvStrategy S (berDist r) hr) hyp := by
  have h_eq : ∀ k, cesaroErrorProb D.toDetector (constAdvStrategy S (berDist r) hr) hyp (φ k) =
      ∑ t : Fin S, if D.decide t ≠ hyp then cesaroMat (dfsmMat D r) (φ k) D.init t else 0 := by
    intro k; rw [cesaroErrorProb_eq_sum_cesaroStateProb]; refine sum_congr rfl fun t _ ↦ ?_
    simp only [DFSM.toDetector_decide]
    split_ifs <;> simp [cesaroStateProb_def, cesaroMat_def, stateProb_dfsm_constAdv]
  have h_lim : Tendsto (fun k ↦ cesaroErrorProb D.toDetector (constAdvStrategy S (berDist r) hr)
      hyp (φ k)) atTop (𝓝 (∑ t : Fin S, if D.decide t ≠ hyp then M D.init t else 0)) := by
    simp_rw [h_eq]; exact tendsto_finsetSum univ fun t _ ↦ by
      by_cases ht : D.decide t ≠ hyp <;> simp [ht, hlim D.init t]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h_lim ε hε
  have hev := (eventually_ge_atTop N).mono fun k hk ↦ (abs_lt.mp (Real.dist_eq _ _ ▸ hN k hk)).1
  have hle : (∑ t : Fin S, if D.decide t ≠ hyp then M D.init t else 0) - ε ≤
      branchAsymptoticError D.toDetector (constAdvStrategy S (berDist r) hr) hyp := by
    rw [branchAsymptoticError_def]
    exact le_limsup_of_frequently_le
      (hφ.tendsto_atTop.frequently (hev.mono fun k hk ↦ by linarith).frequently)
      (isBoundedUnder_le_cesaroErrorProb D.toDetector hPset _ hyp)
  linarith

/-! ### Section 2: Closed Subsets, Reachability, and Harmonic Minimum Principle -/

/-- A subset `Z` of DFSM states is closed if both binary transitions keep `Z` invariant. -/
def IsDFSMClosed {S : ℕ} (D : DFSM S (Fin 2)) (Z : Finset (Fin S)) : Prop :=
  ∀ s ∈ Z, D.trans s 0 ∈ Z ∧ D.trans s 1 ∈ Z
theorem isDFSMClosed_iff {S : ℕ} (D : DFSM S (Fin 2)) (Z : Finset (Fin S)) :
    IsDFSMClosed D Z ↔ ∀ s ∈ Z, D.trans s 0 ∈ Z ∧ D.trans s 1 ∈ Z := by rfl
/-- Every nonempty closed subset `Z` contains a cardinality-minimal nonempty closed subset `K`. -/
theorem exists_minimal_isDFSMClosed {S : ℕ} (D : DFSM S (Fin 2)) {Z : Finset (Fin S)}
    (hZne : Z.Nonempty) (hZc : IsDFSMClosed D Z) :
    ∃ K ⊆ Z, K.Nonempty ∧ IsDFSMClosed D K ∧
      ∀ M ⊆ K, M.Nonempty → IsDFSMClosed D M → M = K := by
  classical
  let T := Z.powerset.filter (fun M ↦ M.Nonempty ∧ IsDFSMClosed D M)
  rcases exists_min_image T Finset.card
    ⟨Z, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hZne, hZc⟩⟩ with ⟨K, hKT, hmin⟩
  rcases mem_filter.mp hKT with ⟨hKZ, hKne, hKc⟩
  exact ⟨K, mem_powerset.mp hKZ, hKne, hKc, fun M hMK hMne hMc ↦ eq_of_subset_of_card_le hMK
    (hmin M (mem_filter.mpr ⟨mem_powerset.mpr (hMK.trans (mem_powerset.mp hKZ)), hMne, hMc⟩))⟩

private noncomputable def layer {S : ℕ} (D : DFSM S (Fin 2)) (A : Finset (Fin S)) (s : Fin S) :
    ℕ → Finset (Fin S)
  | 0 => @ite _ (s ∈ A) (Classical.propDecidable _) {s} ∅
  | k + 1 => layer D A s k ∪
      @Finset.filter _ (fun t ↦ ∃ u ∈ layer D A s k, D.trans u 0 = t ∨ D.trans u 1 = t)
        (Classical.decPred _) A
private lemma mem_layer_zero {S : ℕ} (D : DFSM S (Fin 2)) (A : Finset (Fin S)) (s t : Fin S) :
    t ∈ layer D A s 0 ↔ s ∈ A ∧ t = s := by rw [layer]; split_ifs with hs <;> simp [hs]
private lemma mem_layer_succ {S : ℕ} (D : DFSM S (Fin 2)) (A : Finset (Fin S)) (s : Fin S)
    (k : ℕ) (t : Fin S) : t ∈ layer D A s (k + 1) ↔ t ∈ layer D A s k ∨
      (t ∈ A ∧ ∃ u ∈ layer D A s k, D.trans u 0 = t ∨ D.trans u 1 = t) := by
  conv_lhs => rw [layer]; simp only [mem_union, mem_filter]
private lemma layer_subset {S : ℕ} (D : DFSM S (Fin 2)) (A : Finset (Fin S)) (s : Fin S) :
    ∀ k, layer D A s k ⊆ A
  | 0 => fun t ht ↦ by rcases (mem_layer_zero D A s t).mp ht with ⟨h, rfl⟩; exact h
  | k + 1 => fun t ht ↦ by
      rcases (mem_layer_succ D A s k t).mp ht with h | ⟨h, _⟩; exacts [layer_subset D A s k h, h]
private lemma layer_mono_le {S : ℕ} (D : DFSM S (Fin 2)) (A : Finset (Fin S)) (s : Fin S)
    {i j : ℕ} (hij : i ≤ j) : layer D A s i ⊆ layer D A s j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij; induction k with
  | zero => exact Subset.rfl
  | succ k ih => exact (ih (by omega)).trans fun t ht ↦
      (by rw [← add_assoc]; exact (mem_layer_succ D A s _ t).mpr (Or.inl ht))
private lemma layer_stabilize {S : ℕ} (D : DFSM S (Fin 2)) (A : Finset (Fin S)) (s : Fin S)
    {k : ℕ} (hk : layer D A s (k + 1) = layer D A s k) {m : ℕ} (hm : k ≤ m) :
    layer D A s m = layer D A s k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm; induction j with
  | zero => rfl
  | succ j ih => rw [← add_assoc]; ext t; rw [mem_layer_succ, ih (by omega)]
                 conv_rhs => rw [← hk, mem_layer_succ]
private lemma layer_strict_card {S : ℕ} (D : DFSM S (Fin 2)) {A : Finset (Fin S)} {s : Fin S}
    (hs : s ∈ A) : ∀ k, (∀ j < k, layer D A s (j + 1) ≠ layer D A s j) →
      k + 1 ≤ (layer D A s k).card
  | 0, _ => card_pos.mpr ⟨s, (mem_layer_zero D A s s).mpr ⟨hs, rfl⟩⟩
  | k + 1, hno => by
      have := layer_strict_card D hs k fun j hj ↦ hno j (by omega)
      have := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨layer_mono_le D A s (by omega), (hno k (by omega)).symm⟩); omega
private lemma layer_matPow_le {S : ℕ} (D : DFSM S (Fin 2)) {A : Finset (Fin S)} {s : Fin S} :
    ∀ {k : ℕ} {t : Fin S}, t ∈ layer D A s k →
      ∃ d ≤ k, ∀ {r : ℝ}, 0 ≤ r → r ≤ 1 → (min r (1 - r)) ^ d ≤ matPow (dfsmMat D r) d s t
  | 0, t, ht => by
      rcases (mem_layer_zero D A s t).mp ht with ⟨_, rfl⟩; exact ⟨0, le_rfl, fun _ _ ↦ by simp⟩
  | k + 1, t, ht => by
      rcases (mem_layer_succ D A s k t).mp ht with h | ⟨_, u, hu, htr⟩
      · rcases layer_matPow_le D h with ⟨d, hd, hp⟩; exact ⟨d, by omega, hp⟩
      · rcases layer_matPow_le D hu with ⟨d, hd, hp⟩
        exact ⟨d + 1, by omega, fun hr0 hr1 ↦ matPow_step_ge D hr0 hr1 (hp hr0 hr1) htr⟩
private lemma layer_spec {S : ℕ} (D : DFSM S (Fin 2)) {A : Finset (Fin S)} {s : Fin S}
    (hs : s ∈ A) : let R := layer D A s A.card
    s ∈ R ∧ R ⊆ A ∧ (∀ u ∈ R, ∀ x : Fin 2, D.trans u x ∈ A → D.trans u x ∈ R) ∧
      ∃ k < A.card, R = layer D A s k ∧ ∀ m, layer D A s m ⊆ R := by
  intro R
  have hsR : s ∈ R := layer_mono_le D A s (Nat.zero_le _) ((mem_layer_zero D A s s).mpr ⟨hs, rfl⟩)
  have hex : ∃ k < A.card, layer D A s (k + 1) = layer D A s k := by
    by_contra hno; push Not at hno
    have h1 := layer_strict_card D hs A.card hno
    have h2 := card_le_card (layer_subset D A s A.card); omega
  rcases hex with ⟨k, hk_lt, hk_eq⟩
  have hsub : ∀ m, layer D A s m ⊆ layer D A s k := fun m ↦ by
    by_cases hm : m ≤ k; · exact layer_mono_le D A s hm
    · rw [layer_stabilize D A s hk_eq (by omega)]
  have hR_eq : R = layer D A s k := Subset.antisymm (hsub A.card) (layer_mono_le D A s hk_lt.le)
  refine ⟨hsR, layer_subset D A s A.card, fun u hu x hxA ↦ ?_, k, hk_lt, hR_eq, fun m ↦
    hR_eq ▸ hsub m⟩
  rw [hR_eq, ← hk_eq, mem_layer_succ]; refine Or.inr ⟨hxA, u, hR_eq ▸ hu, ?_⟩; fin_cases x <;> simp
private lemma layer_hit_subset {S : ℕ} (D : DFSM S (Fin 2)) {A K : Finset (Fin S)} {s : Fin S}
    (hsA : s ∈ A) (hK : K ⊆ layer D A s A.card) (hKne : K.Nonempty) :
    ∃ a ∈ K, ∃ d ≤ A.card - K.card, ∀ {r : ℝ}, 0 ≤ r → r ≤ 1 →
      (min r (1 - r)) ^ d ≤ matPow (dfsmMat D r) d s a := by
  classical
  have hex : ∃ k, (layer D A s k ∩ K).Nonempty :=
    ⟨A.card, hKne.imp fun t ht ↦ mem_inter.mpr ⟨hK ht, ht⟩⟩
  let k₀ := Nat.find hex
  rcases Nat.find_spec hex with ⟨a, ha_int⟩; rcases mem_inter.mp ha_int with ⟨haL, haK⟩
  rcases layer_matPow_le D haL with ⟨d, hd, hpow⟩
  refine ⟨a, haK, d, le_trans hd ?_, hpow⟩
  by_cases hk0 : k₀ = 0; · omega
  · obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hk₀_le : k₀ ≤ A.card := Nat.find_le (hKne.imp fun t ht ↦ mem_inter.mpr ⟨hK ht, ht⟩)
    have hsub : layer D A s k' ⊆ A \ K := fun t ht ↦ mem_sdiff.mpr ⟨layer_subset D A s k' ht,
      fun htK ↦ Nat.find_min hex (by omega) ⟨t, mem_inter.mpr ⟨ht, htK⟩⟩⟩
    have hno : ∀ j < k', layer D A s (j + 1) ≠ layer D A s j := fun j hj heq ↦
      Nat.find_min hex (by omega) (hKne.imp fun t ht ↦
        mem_inter.mpr ⟨(layer_stabilize D A s heq (by omega) : layer D A s A.card = _) ▸ hK ht, ht⟩)
    have hcard := layer_strict_card D hsA k' hno; have hle := card_le_card hsub
    rw [card_sdiff_of_subset (hK.trans (layer_subset D A s A.card))] at hle; omega
private def IsHarmonic {S : ℕ} (D : DFSM S (Fin 2)) (r : ℝ) (u : Fin S → ℝ) : Prop :=
  ∀ s : Fin S, u s = (1 - r) * u (D.trans s 0) + r * u (D.trans s 1)
private lemma sum_dfsmMat_mul {S : ℕ} (D : DFSM S (Fin 2)) (r : ℝ) (u : Fin S → ℝ) (s : Fin S) :
    ∑ t : Fin S, dfsmMat D r s t * u t = (1 - r) * u (D.trans s 0) + r * u (D.trans s 1) := by
  simp only [dfsmMat_def, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ,
    ↓reduceIte]
private lemma isHarmonic_neg {S : ℕ} {D : DFSM S (Fin 2)} {r : ℝ} {u : Fin S → ℝ}
    (hu : IsHarmonic D r u) : IsHarmonic D r (-u) :=
  fun s ↦ by simp only [Pi.neg_apply]; linarith [hu s]
private lemma isHarmonic_lower_of_matPow {S : ℕ} {D : DFSM S (Fin 2)} {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) {u : Fin S → ℝ} (hu : IsHarmonic D r u) (hu_nn : ∀ v, 0 ≤ u v) {d : ℕ}
    {s t : Fin S} (hmat : (min r (1 - r)) ^ d ≤ matPow (dfsmMat D r) d s t) :
    (min r (1 - r)) ^ d * u t ≤ u s := by
  have hpow : ∀ (n : ℕ) (v : Fin S), u v = ∑ w : Fin S, matPow (dfsmMat D r) n v w * u w := by
    intro n; induction n with | zero => intro v; simp | succ n ih =>
      intro v; simp_rw [matPow_succ_left, sum_mul, mul_assoc]; rw [sum_comm]
      simp_rw [← mul_sum, ← ih, sum_dfsmMat_mul]; exact hu v
  rw [hpow d s]; exact (mul_le_mul_of_nonneg_right hmat (hu_nn t)).trans (single_le_sum
    (fun v _ ↦ mul_nonneg (matPow_nonneg (dfsmMat_nonneg D hr0 hr1) d s v) (hu_nn v)) (mem_univ t))
private lemma isDFSMClosed_filter_eq_min {S : ℕ} {D : DFSM S (Fin 2)} {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) {u : Fin S → ℝ} (hu : IsHarmonic D r u) {Z : Finset (Fin S)}
    (hZc : IsDFSMClosed D Z) {m : ℝ} (hm : ∀ s ∈ Z, m ≤ u s) [DecidablePred (fun s ↦ u s = m)] :
    IsDFSMClosed D (Z.filter (fun s ↦ u s = m)) := fun s hs ↦ by
  rcases mem_filter.mp hs with ⟨hsZ, hsm⟩; rcases hZc s hsZ with ⟨h0Z, h1Z⟩
  have h0m := hm _ h0Z; have h1m := hm _ h1Z; have hhar := hu s; rw [hsm] at hhar
  exact ⟨mem_filter.mpr ⟨h0Z, by nlinarith⟩, mem_filter.mpr ⟨h1Z, by nlinarith⟩⟩
private lemma cesaroLimit_closed_support {S : ℕ} {D : DFSM S (Fin 2)} {r : ℝ}
    {M : Fin S → Fin S → ℝ} {φ : ℕ → ℕ}
    (hlim : ∀ s t, Tendsto (fun k ↦ cesaroMat (dfsmMat D r) (φ k) s t) atTop (𝓝 (M s t)))
    {K : Finset (Fin S)} (hKc : IsDFSMClosed D K) {a t : Fin S} (ha : a ∈ K) (ht : t ∉ K) :
    M a t = 0 := by
  have hmat : ∀ n s, s ∈ K → matPow (dfsmMat D r) n s t = 0 := fun n ↦ by
    induction n with
    | zero => intro s hs; rw [matPow_zero, ite_eq_right_iff]; intro h; exact absurd (h ▸ hs) ht
    | succ n ih =>
        intro s hs; rw [matPow_succ_left]; refine sum_eq_zero fun u _ ↦ ?_
        by_cases hu : u ∈ K; · rw [ih u hu, mul_zero]
        · have h0 : D.trans s 0 ≠ u := fun h ↦ hu (h ▸ (hKc s hs).1)
          have h1 : D.trans s 1 ≠ u := fun h ↦ hu (h ▸ (hKc s hs).2); simp [dfsmMat_def, h0, h1]
  have hces : ∀ N, cesaroMat (dfsmMat D r) N a t = 0 := fun N ↦ by
    rw [cesaroMat_def, sum_eq_zero fun i _ ↦ hmat i a ha, mul_zero]
  exact tendsto_nhds_unique (hlim a t)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ (hces (φ k)).symm))
private lemma stationary_ge_of_matPow {S : ℕ} {D : DFSM S (Fin 2)} {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) {μ : Fin S → ℝ} (hμ0 : ∀ t, 0 ≤ μ t)
    (hstat : ∀ t, ∑ v : Fin S, μ v * dfsmMat D r v t = μ t) {d : ℕ} {s t : Fin S}
    (hmat : (min r (1 - r)) ^ d ≤ matPow (dfsmMat D r) d s t) :
    μ s * (min r (1 - r)) ^ d ≤ μ t := by
  have hpow : ∀ (n : ℕ) (w : Fin S), ∑ v : Fin S, μ v * matPow (dfsmMat D r) n v w = μ w := by
    intro n; induction n with | zero => intro w; simp | succ n ih =>
      intro w; simp_rw [matPow_succ, mul_sum]; rw [sum_comm]
      simp_rw [← mul_assoc, ← sum_mul, ih]; exact hstat w
  rw [← hpow d t]; exact (mul_le_mul_of_nonneg_left hmat (hμ0 s)).trans (single_le_sum
    (fun v _ ↦ mul_nonneg (hμ0 v) (matPow_nonneg (dfsmMat_nonneg D hr0 hr1) d v t)) (mem_univ s))

/-! ### Section 3: Finite-State Lower Bound via Ordered Harmonic Minimum Principle -/

private structure CesaroLimit {S : ℕ} (D : DFSM S (Fin 2)) (r : ℝ) where
  mat : Fin S → Fin S → ℝ
  subseq : ℕ → ℕ
  strictMono : StrictMono subseq
  tendsto : ∀ s t, Tendsto (fun k ↦ cesaroMat (dfsmMat D r) (subseq k) s t) atTop (𝓝 (mat s t))
  nonneg : ∀ s t, 0 ≤ mat s t
  row_sum : ∀ s, ∑ t, mat s t = 1
  left_inv : ∀ s t, ∑ u, dfsmMat D r s u * mat u t = mat s t
  right_inv : ∀ s t, ∑ u, mat s u * dfsmMat D r u t = mat s t
private noncomputable def getCesaroLimit {S : ℕ} (D : DFSM S (Fin 2)) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) : CesaroLimit D r :=
  let h := exists_cesaroLimit (dfsmMat D r) (dfsmMat_nonneg D hr0 hr1) (sum_dfsmMat_eq_one D r)
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2.1,
    h.choose_spec.choose_spec.2.2.1, h.choose_spec.choose_spec.2.2.2.1,
    h.choose_spec.choose_spec.2.2.2.2.1, h.choose_spec.choose_spec.2.2.2.2.2⟩
private def errVal {S : ℕ} (D : DFSM S (Fin 2)) (M : Fin S → Fin S → ℝ) (hyp : Fin 2)
    (s : Fin S) : ℝ := ∑ t : Fin S, if D.decide t ≠ hyp then M s t else 0
private lemma errVal_nonneg {S : ℕ} (D : DFSM S (Fin 2)) {r : ℝ} (C : CesaroLimit D r)
    (hyp : Fin 2) (s : Fin S) : 0 ≤ errVal D C.mat hyp s :=
  sum_nonneg fun t _ ↦ by split_ifs <;> [exact C.nonneg s t; exact le_rfl]
private lemma errVal_le_one {S : ℕ} (D : DFSM S (Fin 2)) {r : ℝ} (C : CesaroLimit D r)
    (hyp : Fin 2) (s : Fin S) : errVal D C.mat hyp s ≤ 1 := by
  rw [← C.row_sum s]; exact sum_le_sum fun t _ ↦ by split_ifs <;> [exact le_rfl; exact C.nonneg s t]
private lemma errVal_isHarmonic {S : ℕ} (D : DFSM S (Fin 2)) {r : ℝ} (C : CesaroLimit D r)
    (hyp : Fin 2) : IsHarmonic D r (errVal D C.mat hyp) := fun s ↦ by
  rw [← sum_dfsmMat_mul]; simp only [errVal, mul_sum]; rw [sum_comm]
  exact sum_congr rfl fun t _ ↦ by split_ifs <;> simp [C.left_inv s t]
private lemma minimal_closed_errVal_bound {S : ℕ} (D : DFSM S (Fin 2)) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (C : CesaroLimit D r) {K : Finset (Fin S)} (hKc : IsDFSMClosed D K)
    (hKmin : ∀ M ⊆ K, M.Nonempty → IsDFSMClosed D M → M = K) (hyp : Fin 2) {a : Fin S}
    (ha : a ∈ K) (hpos : 0 < errVal D C.mat hyp a) (hlt : errVal D C.mat hyp a < 1 / 2) :
    (1 / (2 * (S : ℝ))) * (min r (1 - r)) ^ (K.filter (fun t ↦ D.decide t = hyp)).card ≤
      errVal D C.mat hyp a := by
  classical
  have hsupp : ∀ t ∉ K, C.mat a t = 0 := fun t ht ↦ cesaroLimit_closed_support C.tendsto hKc ha ht
  let Kg := K.filter (fun t ↦ D.decide t = hyp); let Ke := K.filter (fun t ↦ D.decide t ≠ hyp)
  have herr_eq : errVal D C.mat hyp a = ∑ t ∈ Ke, C.mat a t := by
    rw [errVal, ← sum_subset (subset_univ K) fun t _ ht ↦
      by split_ifs <;> [exact hsupp t ht; rfl], sum_filter]
  have herr_ne : Ke.Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at herr_eq; linarith
  have hsumK : ∑ t ∈ K, C.mat a t = 1 :=
    (sum_subset (subset_univ K) fun t _ ht ↦ hsupp t ht).symm ▸ C.row_sum a
  have hgood_gt : 1 / 2 < ∑ t ∈ Kg, C.mat a t := by
    have : (∑ t ∈ Kg, C.mat a t) + ∑ t ∈ Ke, C.mat a t = 1 := by
      rw [← sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1),
        show Kg ∪ Ke = K by ext t; simp only [Kg, Ke, mem_union, mem_filter]; tauto, hsumK]
    linarith
  have hgood_ne : Kg.Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hgood_gt; linarith
  rcases exists_max_image Kg (fun t ↦ C.mat a t) hgood_ne with ⟨s₀, hs₀, hmax⟩
  have hs₀_lb : 1 / (2 * (S : ℝ)) ≤ C.mat a s₀ := by
    have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr D.pos
    have hsum_le : ∑ t ∈ Kg, C.mat a t ≤ (S : ℝ) * C.mat a s₀ := (sum_le_sum hmax).trans (by
      rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (by simpa using card_le_univ Kg)) (C.nonneg a s₀))
    rw [div_le_iff₀ (by positivity)]; linarith
  rcases layer_spec D hs₀ with ⟨hs₀R, hR_sub, hR_cl, k₀, hk₀_lt, hR_eq, _⟩
  let R := layer D Kg s₀ Kg.card
  have hnot_cl : ¬ IsDFSMClosed D R := fun hRc ↦ by
    have hRK := hKmin R (hR_sub.trans (filter_subset _ K)) ⟨s₀, hs₀R⟩ hRc
    rcases herr_ne with ⟨t₀, ht₀⟩
    have ht₀K : t₀ ∈ K := (mem_filter.mp ht₀).1
    have ht₀R : t₀ ∈ R := hRK.symm ▸ ht₀K
    exact (mem_filter.mp ht₀).2 (mem_filter.mp (hR_sub ht₀R)).2
  simp only [isDFSMClosed_iff, not_forall, not_and] at hnot_cl
  rcases hnot_cl with ⟨u, huR, h_out⟩; have huK : u ∈ K := (mem_filter.mp (hR_sub huR)).1
  have h_edge : ∃ t₁ ∈ Ke, D.trans u 0 = t₁ ∨ D.trans u 1 = t₁ := by
    by_cases h0 : D.trans u 0 ∈ R
    · exact ⟨_, mem_filter.mpr ⟨(hKc u huK).2, fun hd ↦
        h_out h0 (hR_cl u huR 1 (mem_filter.mpr ⟨(hKc u huK).2, hd⟩))⟩, Or.inr rfl⟩
    · exact ⟨_, mem_filter.mpr ⟨(hKc u huK).1, fun hd ↦
        h0 (hR_cl u huR 0 (mem_filter.mpr ⟨(hKc u huK).1, hd⟩))⟩, Or.inl rfl⟩
  rcases h_edge with ⟨t₁, ht₁, htr⟩
  rcases layer_matPow_le D (by change u ∈ R at huR; rwa [← hR_eq]) with ⟨d, hd, hpow⟩
  have hm0 : 0 ≤ min r (1 - r) := le_min hr0.le (by linarith)
  have hpow_le := pow_le_pow_of_le_one hm0 ((min_le_left r (1 - r)).trans hr1.le)
    (show d + 1 ≤ Kg.card by omega)
  have hlb : (1 / (2 * (S : ℝ))) * (min r (1 - r)) ^ Kg.card ≤ C.mat a t₁ :=
    (mul_le_mul_of_nonneg_right hs₀_lb (pow_nonneg hm0 _)).trans
      ((mul_le_mul_of_nonneg_left hpow_le (C.nonneg a s₀)).trans
        (stationary_ge_of_matPow hr0.le hr1.le (C.nonneg a) (C.right_inv a)
          (matPow_step_ge D hr0.le hr1.le (hpow hr0.le hr1.le) htr)))
  rw [herr_eq]; exact hlb.trans (single_le_sum (fun t _ ↦ C.nonneg a t) ht₁)
private lemma bound_from_minimal_closed {S : ℕ} (D : DFSM S (Fin 2)) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (C : CesaroLimit D r) {K : Finset (Fin S)} (hKc : IsDFSMClosed D K)
    (hKmin : ∀ M ⊆ K, M.Nonempty → IsDFSMClosed D M → M = K) (hyp : Fin 2) {start a : Fin S}
    (ha : a ∈ K) (hpos : 0 < errVal D C.mat hyp a) {d : ℕ}
    (hmat : (min r (1 - r)) ^ d ≤ matPow (dfsmMat D r) d start a) :
    ∃ k ≤ d + (K.filter (fun t ↦ D.decide t = hyp)).card,
      (1 / (2 * (S : ℝ))) * (min r (1 - r)) ^ k ≤ errVal D C.mat hyp start := by
  classical
  have hm0 : 0 ≤ min r (1 - r) := le_min hr0.le (by linarith)
  have hS : (1 : ℝ) ≤ S := by exact_mod_cast D.pos
  have har := isHarmonic_lower_of_matPow hr0.le hr1.le (errVal_isHarmonic D C hyp)
    (errVal_nonneg D C hyp) hmat
  by_cases ha_h : 1 / 2 ≤ errVal D C.mat hyp a
  · have h12 : 1 / (2 * (S : ℝ)) * (min r (1 - r)) ^ d ≤ (1 / 2) * (min r (1 - r)) ^ d :=
      mul_le_mul_of_nonneg_right
        (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith) (pow_nonneg hm0 d)
    exact ⟨d, Nat.le_add_right _ _,
      (h12.trans (by linarith [mul_le_mul_of_nonneg_left ha_h (pow_nonneg hm0 d)])).trans har⟩
  · push Not at ha_h
    have ha_bd := minimal_closed_errVal_bound D hr0 hr1 C hKc hKmin hyp ha hpos ha_h
    refine ⟨d + (K.filter (fun t ↦ D.decide t = hyp)).card, le_rfl, ?_⟩
    exact (by rw [pow_add]; nlinarith [mul_le_mul_of_nonneg_left ha_bd (pow_nonneg hm0 d)] :
      (1 / (2 * (S : ℝ))) * (min r (1 - r)) ^ (d + (K.filter (fun t ↦ D.decide t = hyp)).card) ≤
        (min r (1 - r)) ^ d * errVal D C.mat hyp a).trans har
private lemma errVal_zero_implies_other_one {S : ℕ} (D : DFSM S (Fin 2)) {r₀ r₁ : ℝ}
    (hr₀0 : 0 < r₀) (hr₀1 : r₀ < 1) (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1)
    (C₀ : CesaroLimit D r₀) (C₁ : CesaroLimit D r₁) (hyp₀ hyp₁ : Fin 2) (hne : hyp₀ ≠ hyp₁)
    (s : Fin S) (hs : errVal D C₀.mat hyp₀ s = 0) : errVal D C₁.mat hyp₁ s = 1 := by
  classical
  rcases layer_spec D (mem_univ s) with ⟨hsR, _, hR_cl, kR, _, hR_eq, _⟩
  let R := layer D univ s (univ : Finset (Fin S)).card
  have hRc : IsDFSMClosed D R := fun u hu ↦ ⟨hR_cl u hu 0 (mem_univ _), hR_cl u hu 1 (mem_univ _)⟩
  have hu₀_zero : ∀ v ∈ R, errVal D C₀.mat hyp₀ v = 0 := fun v hv ↦ by
    rcases layer_matPow_le D (by change v ∈ R at hv; rwa [← hR_eq]) with ⟨d, _, hpow⟩
    have hlb := isHarmonic_lower_of_matPow hr₀0.le hr₀1.le (errVal_isHarmonic D C₀ hyp₀)
      (errVal_nonneg D C₀ hyp₀) (hpow hr₀0.le hr₀1.le)
    have hpm_pos : 0 < (min r₀ (1 - r₀)) ^ d := pow_pos (lt_min hr₀0 (by linarith)) d
    nlinarith [errVal_nonneg D C₀ hyp₀ v]
  rcases exists_max_image R (-errVal D C₁.mat hyp₁) ⟨s, hsR⟩ with ⟨sMin, hsMin, hmax_neg⟩
  have hmin : ∀ v ∈ R, errVal D C₁.mat hyp₁ sMin ≤ errVal D C₁.mat hyp₁ v := fun v hv ↦ by
    have := hmax_neg v hv; simp only [Pi.neg_apply] at this; linarith
  let M := R.filter (fun v ↦ errVal D C₁.mat hyp₁ v = errVal D C₁.mat hyp₁ sMin)
  have hMne : M.Nonempty := ⟨sMin, mem_filter.mpr ⟨hsMin, rfl⟩⟩
  have hMc := isDFSMClosed_filter_eq_min hr₁0 hr₁1 (errVal_isHarmonic D C₁ hyp₁) hRc hmin
  rcases exists_minimal_isDFSMClosed D hMne hMc with ⟨K, hKM, ⟨a, haK⟩, hKc, hKmin⟩
  have hsupp₀ : ∀ t ∉ K, C₀.mat a t = 0 :=
    fun t ht ↦ cesaroLimit_closed_support C₀.tendsto hKc haK ht
  have hsupp₁ : ∀ t ∉ K, C₁.mat a t = 0 :=
    fun t ht ↦ cesaroLimit_closed_support C₁.tendsto hKc haK ht
  have h_ex_pos : ∃ t₀ ∈ K, 0 < C₀.mat a t₀ := by
    by_contra hno; push Not at hno
    have : ∑ t ∈ K, C₀.mat a t = 1 :=
      (sum_subset (subset_univ K) fun t _ ht ↦ hsupp₀ t ht).symm ▸ C₀.row_sum a
    linarith [sum_nonpos fun t ht ↦ hno t ht]
  rcases h_ex_pos with ⟨t₀, ht₀K, ht₀_pos⟩
  have h_all_hyp : ∀ t ∈ K, D.decide t = hyp₀ := fun t htK ↦ by
    by_contra hne_t
    rcases layer_spec D ht₀K with ⟨ht₀R, hRK, hR_cl', k', _, hRK_eq, _⟩
    have hRK_all := hKmin _ hRK ⟨t₀, ht₀R⟩ fun u hu ↦
      ⟨hR_cl' u hu 0 (hKc u (hRK hu)).1, hR_cl' u hu 1 (hKc u (hRK hu)).2⟩
    rcases layer_matPow_le D (by rwa [← hRK_eq, hRK_all] : t ∈ layer D K t₀ k') with ⟨d, _, hpow⟩
    have hge := stationary_ge_of_matPow hr₀0.le hr₀1.le (C₀.nonneg a) (C₀.right_inv a)
      (hpow hr₀0.le hr₀1.le)
    have hpos_t : 0 < C₀.mat a t :=
      lt_of_lt_of_le (mul_pos ht₀_pos (pow_pos (lt_min hr₀0 (by linarith)) d)) hge
    have hle : C₀.mat a t ≤ errVal D C₀.mat hyp₀ a := (single_le_sum (fun v _ ↦ by
      split_ifs <;> [exact C₀.nonneg a v; exact le_rfl]) (mem_univ t)).trans_eq' (by simp [hne_t])
    linarith [hu₀_zero a (mem_filter.mp (hKM haK)).1]
  have hu₁a_one : errVal D C₁.mat hyp₁ a = 1 := by
    rw [errVal, ← sum_subset (subset_univ K) fun t _ ht ↦ by split_ifs <;> [exact hsupp₁ t ht; rfl]]
    exact (sum_congr rfl fun t ht ↦ by simp [h_all_hyp t ht, hne]).trans
      ((sum_subset (subset_univ K) fun t _ ht ↦ hsupp₁ t ht).trans (C₁.row_sum a))
  have hmin_eq : errVal D C₁.mat hyp₁ a = errVal D C₁.mat hyp₁ sMin := (mem_filter.mp (hKM haK)).2
  linarith [hmin s hsR, errVal_le_one D C₁ hyp₁ s]
private lemma harmonic_upper_component {S : ℕ} (D : DFSM S (Fin 2)) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) {v : Fin S → ℝ} (hv : IsHarmonic D r v) (c : ℝ) {y : Fin S} (hy : c < v y) :
    let A := (univ : Finset (Fin S)).filter (fun s ↦ c < v s)
    ∃ K ⊆ A, K.Nonempty ∧ IsDFSMClosed D K ∧
      (∀ M ⊆ K, M.Nonempty → IsDFSMClosed D M → M = K) ∧
      ∃ a ∈ K, ∃ d ≤ A.card - K.card,
        ∀ {r' : ℝ}, 0 ≤ r' → r' ≤ 1 → (min r' (1 - r')) ^ d ≤ matPow (dfsmMat D r') d y a := by
  classical
  intro A; have hyA : y ∈ A := mem_filter.mpr ⟨mem_univ _, hy⟩
  rcases layer_spec D hyA with ⟨hyR, hR_sub, hR_cl, _, _, _, _⟩
  let R := layer D A y A.card
  rcases exists_max_image R v ⟨y, hyR⟩ with ⟨zMax, hzMax, hmax_R⟩
  let M := R.filter (fun z ↦ v z = v zMax); have hMne : M.Nonempty := ⟨zMax, mem_filter.mpr ⟨hzMax,
    rfl⟩⟩
  have hMc : IsDFSMClosed D M := fun z hz ↦ by
    rcases mem_filter.mp hz with ⟨hzR, hz_eq⟩
    have hbd : ∀ x : Fin 2, v (D.trans z x) ≤ v zMax := fun x ↦ by
      by_cases hxR : D.trans z x ∈ R; · exact hmax_R _ hxR
      · have hxA : D.trans z x ∉ A := fun ha ↦ hxR (hR_cl z hzR x ha)
        have : v (D.trans z x) ≤ c := by
          by_contra hlt; push Not at hlt; exact hxA (mem_filter.mpr ⟨mem_univ _, hlt⟩)
        linarith [(mem_filter.mp (hR_sub hzR)).2]
    have hhar := hv z; rw [hz_eq] at hhar; have h0 := hbd 0; have h1 := hbd 1
    have h0eq : v (D.trans z 0) = v zMax := by nlinarith
    have h1eq : v (D.trans z 1) = v zMax := by nlinarith
    have hc_lt : c < v zMax := hz_eq ▸ (mem_filter.mp (hR_sub hzR)).2
    exact ⟨mem_filter.mpr ⟨hR_cl z hzR 0 (mem_filter.mpr ⟨mem_univ _, h0eq ▸ hc_lt⟩), h0eq⟩,
      mem_filter.mpr ⟨hR_cl z hzR 1 (mem_filter.mpr ⟨mem_univ _, h1eq ▸ hc_lt⟩), h1eq⟩⟩
  rcases exists_minimal_isDFSMClosed D hMne hMc with ⟨K, hKM, hKne, hKc, hKmin⟩
  have hKR : K ⊆ R := hKM.trans (filter_subset _ R)
  rcases layer_hit_subset D hyA hKR hKne with ⟨a, haK, d, hd, hmat⟩
  exact ⟨K, hKR.trans hR_sub, hKne, hKc, hKmin, a, haK, d, hd, hmat⟩
private lemma harmonic_escape {S : ℕ} {D : DFSM S (Fin 2)} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {u : Fin S → ℝ} (hu : IsHarmonic D r u) {t : Fin S} {c : ℝ} (ht : u t = c)
    (hne : u (D.trans t 0) ≠ c ∨ u (D.trans t 1) ≠ c) :
    (∃ y₀, (D.trans t 0 = y₀ ∨ D.trans t 1 = y₀) ∧ u y₀ < c) ∧
      (∃ y₁, (D.trans t 0 = y₁ ∨ D.trans t 1 = y₁) ∧ c < u y₁) := by
  have hhar := hu t; rw [ht] at hhar
  rcases hne with h0 | h1
  · rcases lt_or_gt_of_ne h0 with h | h
    exacts [⟨⟨_, Or.inl rfl, h⟩, ⟨_, Or.inr rfl, by nlinarith⟩⟩,
      ⟨⟨_, Or.inr rfl, by nlinarith⟩, ⟨_, Or.inl rfl, h⟩⟩]
  · rcases lt_or_gt_of_ne h1 with h | h
    exacts [⟨⟨_, Or.inr rfl, h⟩, ⟨_, Or.inl rfl, by nlinarith⟩⟩,
      ⟨⟨_, Or.inl rfl, by nlinarith⟩, ⟨_, Or.inr rfl, h⟩⟩]

/-- Finite-`S` lower bound (`k₀ + k₁ ≤ S + 1`) on `detectorRisk`. -/
theorem det_converse_finite_bound {S : ℕ} (D : DFSM S (Fin 2)) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ k₀ k₁ : ℕ, k₀ + k₁ ≤ S + 1 ∧
      (1 / (2 * (S : ℝ))) * (min p (1 - p)) ^ k₀ ≤
        detectorRisk D.toDetector {berDist p} {berDist q} ∧
      (1 / (2 * (S : ℝ))) * (min q (1 - q)) ^ k₁ ≤
        detectorRisk D.toDetector {berDist p} {berDist q} := by
  classical
  let pm := min p (1 - p); let qm := min q (1 - q)
  have hpm0 : 0 < pm := lt_min hp0 (by linarith); have hqm0 : 0 < qm := lt_min hq0 (by linarith)
  let C₀ := getCesaroLimit D hp0.le hp1.le; let C₁ := getCesaroLimit D hq0.le hq1.le
  let u₀ := errVal D C₀.mat 0; let u₁ := errVal D C₁.mat 1
  have hps : ({berDist p} : Set (Fin 2 → ℝ)) ⊆ probSimplex (Fin 2) :=
    Set.singleton_subset_iff.mpr (isProbDist_berDist hp0.le hp1.le)
  have hqs : ({berDist q} : Set (Fin 2 → ℝ)) ⊆ probSimplex (Fin 2) :=
    Set.singleton_subset_iff.mpr (isProbDist_berDist hq0.le hq1.le)
  have hrg := le_detectorRisk D.toDetector hps hqs
    (constAdvStrategy S (berDist p) rfl) (constAdvStrategy S (berDist q) rfl)
  have hu₀_risk : u₀ D.init ≤ detectorRisk D.toDetector {berDist p} {berDist q} :=
    (sum_decide_cesaroLimit_le_branchAsymptoticError D hps rfl C₀.strictMono C₀.tendsto 0).trans
      ((by rw [asymptoticErrorProb_def]; exact le_max_left _ _ :
        branchAsymptoticError D.toDetector _ 0 ≤ asymptoticErrorProb D.toDetector _ _).trans hrg)
  have hu₁_risk : u₁ D.init ≤ detectorRisk D.toDetector {berDist p} {berDist q} :=
    (sum_decide_cesaroLimit_le_branchAsymptoticError D hqs rfl C₁.strictMono C₁.tendsto 1).trans
      ((by rw [asymptoticErrorProb_def]; exact le_max_right _ _ :
        branchAsymptoticError D.toDetector _ 1 ≤ asymptoticErrorProb D.toDetector _ _).trans hrg)
  have h1S : 1 ≤ (S : ℝ) := by exact_mod_cast D.pos
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr D.pos
  by_cases h_ge : 1 / 2 ≤ max (u₀ D.init) (u₁ D.init)
  · have hhalf : 1 / (2 * (S : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    refine ⟨0, 0, by omega, ?_,
      ?_⟩ <;> simpa using hhalf.trans (h_ge.trans (max_le hu₀_risk hu₁_risk))
  · rcases max_lt_iff.mp (lt_of_not_ge h_ge) with ⟨hu₀_lt, hu₁_lt⟩
    let c : ℝ := u₀ D.init
    have hc_pos : 0 < c := lt_of_le_of_ne (errVal_nonneg D C₀ 0 D.init) fun h0 ↦ by
      linarith [errVal_zero_implies_other_one D hp0 hp1 hq0 hq1 C₀ C₁ 0 1 (by decide) D.init
        h0.symm]
    have hu₁_pos : ∀ a, u₀ a < 1 / 2 → 0 < u₁ a := fun a ha ↦
      lt_of_le_of_ne (errVal_nonneg D C₁ 1 a) fun h0 ↦ by
        linarith [errVal_zero_implies_other_one D hq0 hq1 hp0 hp1 C₁ C₀ 1 0 (by decide) a h0.symm]
    let P' := (univ : Finset (Fin S)).filter (fun s ↦ u₀ s = c)
    let L' := (univ : Finset (Fin S)).filter (fun s ↦ -c < (-u₀) s)
    let G' := (univ : Finset (Fin S)).filter (fun s ↦ c < u₀ s)
    have hPLG : P'.card + L'.card + G'.card = S := by
      have hd1 : Disjoint P' L' :=
        Finset.disjoint_filter.mpr fun s _ h1 h2 ↦ by simp only [Pi.neg_apply] at h2; linarith
      have hd2 : Disjoint (P' ∪ L') G' := Finset.disjoint_left.mpr fun s hs hg ↦ by
        rcases mem_union.mp hs with hs | hs
        · linarith [(mem_filter.mp hs).2, (mem_filter.mp hg).2]
        · have := (mem_filter.mp hs).2; simp only [Pi.neg_apply] at this
          linarith [(mem_filter.mp hg).2]
      have hu : P' ∪ L' ∪ G' = univ := by
        ext s; simp only [P', L', G', mem_union, mem_filter, mem_univ, Pi.neg_apply, true_and,
          iff_true]
        rcases lt_trichotomy (u₀ s) c with h | h | h
        exacts [Or.inl (Or.inr (by linarith)), Or.inl (Or.inl h), Or.inr h]
      rw [← card_union_of_disjoint hd1, ← card_union_of_disjoint hd2, hu, card_univ,
        Fintype.card_fin]
    have hinitP : D.init ∈ P' := mem_filter.mpr ⟨mem_univ _, rfl⟩
    have hP_pos : 1 ≤ P'.card := card_pos.mpr ⟨D.init, hinitP⟩
    rcases layer_spec D hinitP with ⟨hinitQ, hQ_sub, hQ_cl, kQ, hkQ_lt, hQ_eq, _⟩
    let Q' := layer D P' D.init P'.card
    by_cases hQ_cl_full : IsDFSMClosed D Q'
    · rcases exists_minimal_isDFSMClosed D ⟨D.init, hinitQ⟩ hQ_cl_full with
        ⟨K, hKQ, hKne, hKc, hKmin⟩
      rcases layer_hit_subset D hinitP hKQ hKne with ⟨a, haK, dQ, hdQ, hmatQ⟩
      have hKP : K ⊆ P' := hKQ.trans hQ_sub
      have hua : u₀ a = c := (mem_filter.mp (hKP haK)).2
      have hK0_bd := minimal_closed_errVal_bound D hp0 hp1 C₀ hKc hKmin 0 haK
        (show 0 < u₀ a by rw [hua]; exact hc_pos) (show u₀ a < 1 / 2 by rw [hua]; exact hu₀_lt)
      have hK_leP : K.card ≤ P'.card := card_le_card hKP
      let K₀ := K.filter (fun t ↦ D.decide t = 0); let K₁ := K.filter (fun t ↦ D.decide t = 1)
      have hK_split : K₀.card + K₁.card = K.card := by
        have hd : Disjoint K₀ K₁ :=
          Finset.disjoint_filter.mpr fun t _ h1 h2 ↦ absurd (h1.symm.trans h2) (by decide)
        have hu : K₀ ∪ K₁ = K := by
          ext t; simp only [K₀, K₁, mem_union, mem_filter]
          refine ⟨by rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht, fun ht ↦ ?_⟩
          have := (D.decide t).2; by_cases h0 : (D.decide t).1 = 0
          exacts [Or.inl ⟨ht, Fin.ext h0⟩, Or.inr ⟨ht, Fin.ext (by omega)⟩]
        rw [← card_union_of_disjoint hd, hu]
      rcases bound_from_minimal_closed D hq0 hq1 C₁ hKc hKmin 1 haK
        (hu₁_pos a (show u₀ a < 1 / 2 by rw [hua]; exact hu₀_lt)) (hmatQ hq0.le hq1.le) with
        ⟨k₁, hk₁, hbd₁⟩
      change k₁ ≤ dQ + K₁.card at hk₁
      exact ⟨K₀.card, k₁, by omega, (hK0_bd.trans hua.le).trans hu₀_risk, hbd₁.trans hu₁_risk⟩
    · simp only [isDFSMClosed_iff, not_forall, not_and] at hQ_cl_full
      rcases hQ_cl_full with ⟨tStar, htStarQ, h_out⟩
      have hu₀_tStar : u₀ tStar = c := (mem_filter.mp (hQ_sub htStarQ)).2
      have h_notP : u₀ (D.trans tStar 0) ≠ c ∨ u₀ (D.trans tStar 1) ≠ c := by
        by_cases h0 : D.trans tStar 0 ∈ Q'
        · exact Or.inr fun heq ↦ h_out h0 (hQ_cl tStar htStarQ 1 (mem_filter.mpr ⟨mem_univ _, heq⟩))
        · exact Or.inl fun heq ↦ h0 (hQ_cl tStar htStarQ 0 (mem_filter.mpr ⟨mem_univ _, heq⟩))
      rcases harmonic_escape hp0 hp1 (errVal_isHarmonic D C₀ 0) hu₀_tStar h_notP with
        ⟨⟨y₀, htr₀, hy₀_lt⟩, ⟨y₁, htr₁, hy₁_gt⟩⟩
      rcases layer_matPow_le D (by change tStar ∈ Q' at htStarQ; rwa [← hQ_eq]) with
        ⟨dQ, hdQ, hmatQ⟩
      rcases harmonic_upper_component D hp0 hp1 (errVal_isHarmonic D C₀ 0) c hy₁_gt with
        ⟨K₁', hK₁G, _, hK₁c, hK₁min, a₁, ha₁K, d₁, hd₁, hmat₁⟩
      rcases harmonic_upper_component D hp0 hp1 (isHarmonic_neg (errVal_isHarmonic D C₀ 0)) (-c)
          (y := y₀) (show -c < (-u₀) y₀ by simp only [Pi.neg_apply]; linarith) with
        ⟨K₀', hK₀L, _, hK₀c, hK₀min, a₀, ha₀K, d₀, hd₀, hmat₀⟩
      change K₁' ⊆ G' at hK₁G; change d₁ ≤ G'.card - K₁'.card at hd₁
      change K₀' ⊆ L' at hK₀L; change d₀ ≤ L'.card - K₀'.card at hd₀
      have hK₁G_le := card_le_card hK₁G; have hK₀L_le := card_le_card hK₀L
      have hmat_t_a1 : pm ^ (1 + d₁) ≤ matPow (dfsmMat D p) (1 + d₁) tStar a₁ := by
        rw [pow_add, pow_one]
        exact matPow_ge_mul (dfsmMat_nonneg D hp0.le hp1.le) (pow_nonneg hpm0.le _)
          (by rw [matPow_one]; exact min_le_dfsmMat D p htr₁) (hmat₁ hp0.le hp1.le)
      have hmat_init_a0 : qm ^ (dQ + 1 + d₀) ≤ matPow (dfsmMat D q) (dQ + 1 + d₀) D.init a₀ := by
        rw [pow_add]; refine matPow_ge_mul (dfsmMat_nonneg D hq0.le hq1.le) (pow_nonneg hqm0.le _)
          ?_ (hmat₀ hq0.le hq1.le)
        rw [pow_add, pow_one]; exact matPow_ge_mul (dfsmMat_nonneg D hq0.le hq1.le) hqm0.le
          (hmatQ hq0.le hq1.le) (by rw [matPow_one]; exact min_le_dfsmMat D q htr₀)
      rcases bound_from_minimal_closed D hp0 hp1 C₀ hK₁c hK₁min 0 ha₁K
        (hc_pos.trans (mem_filter.mp (hK₁G ha₁K)).2) hmat_t_a1 with ⟨k₀, hk₀, hbd₀⟩
      have hu₀a₀_lt : u₀ a₀ < 1 / 2 := by
        have := (mem_filter.mp (hK₀L ha₀K)).2; simp only [Pi.neg_apply] at this; linarith
      rcases bound_from_minimal_closed D hq0 hq1 C₁ hK₀c hK₀min 1 ha₀K
        (hu₁_pos a₀ hu₀a₀_lt) hmat_init_a0 with ⟨k₁, hk₁, hbd₁⟩
      have hkf0 := card_le_card (filter_subset (fun t ↦ D.decide t = (0 : Fin 2)) K₁')
      have hkf1 := card_le_card (filter_subset (fun t ↦ D.decide t = (1 : Fin 2)) K₀')
      exact ⟨k₀, k₁, by omega, (hbd₀.trans hu₀_tStar.le).trans hu₀_risk, hbd₁.trans hu₁_risk⟩

/-- Explicit finite-`S` normalized log-risk upper bound for `detMinimaxRisk`. -/
theorem detMinimaxRisk_ber_log_le {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    {S : ℕ} (hS : 0 < S) :
    -(1 / (S : ℝ)) * Real.log (detMinimaxRisk {berDist p} {berDist q} S) ≤
      ((S + 1 : ℝ) / (S : ℝ)) *
        (-(Real.log (min p (1 - p)) * Real.log (min q (1 - q))) /
          (Real.log (min p (1 - p)) + Real.log (min q (1 - q)))) +
        Real.log (2 * (S : ℝ)) / (S : ℝ) := by
  let pm := min p (1 - p); let qm := min q (1 - q)
  have hpm0 : 0 < pm := lt_min hp0 (by linarith); have hqm0 : 0 < qm := lt_min hq0 (by linarith)
  let lp := -Real.log pm; let lq := -Real.log qm
  have hlp : 0 < lp := neg_pos.mpr (Real.log_neg hpm0 (lt_of_le_of_lt (min_le_left _ _) hp1))
  have hlq : 0 < lq := neg_pos.mpr (Real.log_neg hqm0 (lt_of_le_of_lt (min_le_left _ _) hq1))
  let C₀ := -(Real.log pm * Real.log qm) / (Real.log pm + Real.log qm)
  have hC₀_eq : C₀ = (lp * lq) / (lp + lq) := by
    dsimp [C₀, lp, lq]; rw [div_eq_div_iff (by linarith) (by linarith)]; ring
  have hC₀_pos : 0 < C₀ := by rw [hC₀_eq]; positivity
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hexp_le : Real.exp (-((S + 1 : ℝ) * C₀ + Real.log (2 * (S : ℝ)))) ≤
      detMinimaxRisk {berDist p} {berDist q} S := by
    refine le_detMinimaxRisk hS fun D ↦ ?_
    rcases det_converse_finite_bound D hp0 hp1 hq0 hq1 with ⟨k₀, k₁, hk_sum, hb0, hb1⟩
    let rD := detectorRisk D.toDetector {berDist p} {berDist q}
    have hrD_pos : 0 < rD := lt_of_lt_of_le (mul_pos (by positivity) (pow_pos hpm0 k₀)) hb0
    have hlog_div : ∀ {x : ℝ} {k : ℕ}, 0 < x → x < 1 → 1 / (2 * (S : ℝ)) * x ^ k ≤ rD →
        -Real.log (2 * (S : ℝ) * rD) / (-Real.log x) ≤ k := fun {x k} hx0 hx1 hb ↦ by
      rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)] at hb
      have hlog : (k : ℝ) * Real.log x ≤ Real.log (2 * (S : ℝ) * rD) := by
        simpa [Real.log_pow] using Real.log_le_log (pow_pos hx0 k) (by linarith)
      rw [div_le_iff₀ (neg_pos.mpr (Real.log_neg hx0 hx1))]; linarith
    have hd0 : -Real.log (2 * (S : ℝ) * rD) / lp ≤ k₀ :=
      hlog_div hpm0 ((min_le_left _ _).trans_lt hp1) hb0
    have hd1 : -Real.log (2 * (S : ℝ) * rD) / lq ≤ k₁ :=
      hlog_div hqm0 ((min_le_left _ _).trans_lt hq1) hb1
    have hsum_le : (k₀ : ℝ) + (k₁ : ℝ) ≤ (S : ℝ) + 1 := by exact_mod_cast hk_sum
    have hcomb : -Real.log (2 * (S : ℝ) * rD) * (1 / lp + 1 / lq) ≤ (S : ℝ) + 1 := by
      have : -Real.log (2 * (S : ℝ) * rD) * (1 / lp + 1 / lq) =
          -Real.log (2 * (S : ℝ) * rD) / lp + -Real.log (2 * (S : ℝ) * rD) / lq := by ring
      linarith
    have hC_inv : (1 / lp + 1 / lq) * C₀ = 1 := by rw [hC₀_eq]; field_simp; ring
    have hlog_bd : -Real.log (2 * (S : ℝ) * rD) ≤ ((S : ℝ) + 1) * C₀ := by
      have h1 := mul_le_mul_of_nonneg_right hcomb hC₀_pos.le
      rw [mul_assoc, hC_inv, mul_one] at h1; exact h1
    rw [Real.log_mul (by positivity) hrD_pos.ne'] at hlog_bd
    simpa [Real.exp_log hrD_pos] using Real.exp_le_exp.mpr
      (show -((S + 1 : ℝ) * C₀ + Real.log (2 * (S : ℝ))) ≤ Real.log rD by linarith)
  have hlog_risk := Real.log_le_log (Real.exp_pos _) hexp_le; rw [Real.log_exp] at hlog_risk
  have h_scaled :=
    mul_le_mul_of_nonpos_left hlog_risk (neg_nonpos.mpr (by positivity : 0 ≤ 1 / (S : ℝ)))
  have hrhs : -(1 / (S : ℝ)) * -((S + 1 : ℝ) * C₀ + Real.log (2 * (S : ℝ))) =
      ((S + 1 : ℝ) / (S : ℝ)) * C₀ + Real.log (2 * (S : ℝ)) / (S : ℝ) := by field_simp
  exact h_scaled.trans_eq hrhs

/-! ### Section 4: Theorem 6 (Berg–Ordentlich–Shayevitz 2020) & Adversarial Converse -/

private lemma tendsto_converse_rhs_bound (C₀ : ℝ) :
    Tendsto (fun S : ℕ ↦ ((S + 1 : ℝ) / (S : ℝ)) * C₀ + Real.log (2 * (S : ℝ)) / (S : ℝ))
      atTop (𝓝 C₀) := by
  have hnat : Tendsto (fun S : ℕ ↦ (S : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun S : ℕ ↦ (S + 1 : ℝ) / (S : ℝ)) atTop (𝓝 1) := by
    have h1' : Tendsto (fun S : ℕ ↦ (1 : ℝ) + 1 / (S : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hnat)
    refine h1'.congr' ((eventually_ge_atTop 1).mono fun S hS ↦ ?_)
    have hSne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only; rw [add_div, div_self hSne]
  have h2 : Tendsto (fun S : ℕ ↦ Real.log (2 * (S : ℝ)) / (S : ℝ)) atTop (𝓝 0) := by
    have h2' : Tendsto (fun S : ℕ ↦ Real.log 2 / (S : ℝ) + Real.log (S : ℝ) / (S : ℝ))
        atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := Real.log 2)).div_atTop hnat).add
        (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hnat)
    refine h2'.congr' ((eventually_ge_atTop 1).mono fun S hS ↦ ?_)
    have hSne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only; rw [Real.log_mul (by norm_num) hSne, add_div]
  simpa using (h1.mul_const C₀).add h2
private lemma limsup_neg_inv_log_le {P0 P1 : Set (Fin 2 → ℝ)} {p q C₀ : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hp_mem : berDist p ∈ P0) (hq_mem : berDist q ∈ P1)
    (hP0 : P0 ⊆ probSimplex (Fin 2)) (hP1 : P1 ⊆ probSimplex (Fin 2))
    (hle : ∀ᶠ S : ℕ in atTop, -(1 / (S : ℝ)) * Real.log (detMinimaxRisk P0 P1 S) ≤
      ((S + 1 : ℝ) / (S : ℝ)) * C₀ + Real.log (2 * (S : ℝ)) / (S : ℝ)) :
    Filter.limsup (fun S : ℕ ↦ -(1 / (S : ℝ)) * Real.log (detMinimaxRisk P0 P1 S)) atTop ≤ C₀ := by
  have hu := tendsto_converse_rhs_bound C₀
  have hcob : IsCoboundedUnder (· ≤ ·) atTop
      (fun S : ℕ ↦ -(1 / (S : ℝ)) * Real.log (detMinimaxRisk P0 P1 S)) :=
    IsCoboundedUnder.of_frequently_ge ((eventually_ge_atTop 1).mono fun S hS ↦
      mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity)) (Real.log_nonpos
        (detMinimaxRisk_pos_ber hp0 hp1 hq0 hq1 hp_mem hq_mem hP0 hP1 hS).le
        (detMinimaxRisk_le_one ⟨berDist p, hp_mem⟩ ⟨berDist q, hq_mem⟩ hP0 hP1 hS))).frequently
  rw [← hu.limsup_eq]; exact limsup_le_limsup hle hcob hu.isBoundedUnder_le
private lemma detMinimaxRisk_ber_pos {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q)
    (hq1 : q < 1) {S : ℕ} (hS : 0 < S) : 0 < detMinimaxRisk {berDist p} {berDist q} S :=
  detMinimaxRisk_pos_ber hp0 hp1 hq0 hq1 rfl rfl
    (Set.singleton_subset_iff.mpr (isProbDist_berDist hp0.le hp1.le))
    (Set.singleton_subset_iff.mpr (isProbDist_berDist hq0.le hq1.le)) hS
private lemma detMinimaxRisk_ber_le_interval {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {S : ℕ} (hS : 0 < S) :
    detMinimaxRisk {berDist p} {berDist q} S ≤
      detMinimaxRisk (berIntervalP0 p) (berIntervalP1 q) S :=
  detMinimaxRisk_mono_sets ⟨berDist p, rfl⟩ ⟨berDist q, rfl⟩
    (Set.singleton_subset_iff.mpr (berDist_mem_berIntervalP0 hp0))
    (Set.singleton_subset_iff.mpr (berDist_mem_berIntervalP1 hq1))
    (isHypothesisSet_berIntervalP0 hp0 hp1).subset_probSimplex
    (isHypothesisSet_berIntervalP1 hq0 hq1).subset_probSimplex hS

/-- Real-valued deterministic binary singleton converse (`Filter.limsup`): for any
`0 < p < 1` and `0 < q < 1`, the `limsup` normalized log-risk is bounded above by the
Berg–Ordentlich–Shayevitz harmonic-mean log-minimum exponent. -/
theorem nonAdv_bin_det_converse_real {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q)
    (hq1 : q < 1) :
    Filter.limsup
      (fun S : ℕ ↦ -(1 / (S : ℝ)) * Real.log (detMinimaxRisk {berDist p} {berDist q} S)) atTop ≤
      -(Real.log (min p (1 - p)) * Real.log (min q (1 - q))) /
        (Real.log (min p (1 - p)) + Real.log (min q (1 - q))) :=
  limsup_neg_inv_log_le hp0 hp1 hq0 hq1 rfl rfl
    (Set.singleton_subset_iff.mpr (isProbDist_berDist hp0.le hp1.le))
    (Set.singleton_subset_iff.mpr (isProbDist_berDist hq0.le hq1.le))
    ((eventually_ge_atTop 1).mono fun _ hS ↦ detMinimaxRisk_ber_log_le hp0 hp1 hq0 hq1 hS)

/-- Extended-real deterministic binary singleton converse: for `0 < p < 1` and `0 < q < 1`,
the `EReal` `limsup` normalized log-risk is bounded above by the Berg–Ordentlich–Shayevitz
converse bound. -/
theorem nonAdv_bin_det_converse {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    Filter.limsup
      (fun S : ℕ ↦ -(((S : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal (detMinimaxRisk {berDist p} {berDist q} S))) atTop ≤
      ((-(Real.log (min p (1 - p)) * Real.log (min q (1 - q))) /
        (Real.log (min p (1 - p)) + Real.log (min q (1 - q))) : ℝ) : EReal) := by
  let C₀ := -(Real.log (min p (1 - p)) * Real.log (min q (1 - q))) /
    (Real.log (min p (1 - p)) + Real.log (min q (1 - q)))
  change Filter.limsup _ atTop ≤ (C₀ : EReal)
  have hu := EReal.tendsto_coe.mpr (tendsto_converse_rhs_bound C₀)
  have hev : ∀ᶠ S : ℕ in atTop,
      -(((S : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (ENNReal.ofReal (detMinimaxRisk {berDist p} {berDist q} S)) ≤
        (((((S + 1 : ℝ) / (S : ℝ)) * C₀ + Real.log (2 * (S : ℝ)) / (S : ℝ)) : ℝ) : EReal) := by
    filter_upwards [eventually_ge_atTop 1] with S hS
    rw [ENNReal.log_ofReal_of_pos (detMinimaxRisk_ber_pos hp0 hp1 hq0 hq1 hS),
      ← EReal.coe_neg, ← EReal.coe_mul, ← one_div]
    exact EReal.coe_le_coe_iff.mpr (detMinimaxRisk_ber_log_le hp0 hp1 hq0 hq1 hS)
  rw [← hu.limsup_eq]; exact limsup_le_limsup hev

/-- Error-exponent upper bound (`detErrorExponent {berDist p} {berDist q}`) for `0 < p < 1` and
`0 < q < 1`, deduced from `nonAdv_bin_det_converse` via `liminf ≤ limsup`. -/
theorem detErrorExponent_nonAdv_bin_converse {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    detErrorExponent {berDist p} {berDist q} ≤
      ((-(Real.log (min p (1 - p)) * Real.log (min q (1 - q))) /
        (Real.log (min p (1 - p)) + Real.log (min q (1 - q))) : ℝ) : EReal) := by
  rw [detErrorExponent_def]
  exact le_trans Filter.liminf_le_limsup (nonAdv_bin_det_converse hp0 hp1 hq0 hq1)

/-- Adversarial composite Bernoulli interval converse (real `Filter.limsup`): for `0 < p < 1`
and `0 < q < 1`, the real `limsup` normalized log-risk over `berIntervalP0 p` and
`berIntervalP1 q` is bounded above by the Berg–Ordentlich–Shayevitz converse bound. -/
theorem adv_bin_det_converse_real {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q)
    (hq1 : q < 1) :
    Filter.limsup (fun S : ℕ ↦ -(1 / (S : ℝ)) *
        Real.log (detMinimaxRisk (berIntervalP0 p) (berIntervalP1 q) S)) atTop ≤
      -(Real.log (min p (1 - p)) * Real.log (min q (1 - q))) /
        (Real.log (min p (1 - p)) + Real.log (min q (1 - q))) := by
  refine limsup_neg_inv_log_le hp0 hp1 hq0 hq1 (berDist_mem_berIntervalP0 hp0.le)
    (berDist_mem_berIntervalP1 hq1.le)
      (isHypothesisSet_berIntervalP0 hp0.le hp1.le).subset_probSimplex
    (isHypothesisSet_berIntervalP1 hq0.le hq1.le).subset_probSimplex
    ((eventually_ge_atTop 1).mono fun S hS ↦ ?_)
  exact (mul_le_mul_of_nonpos_left (Real.log_le_log (detMinimaxRisk_ber_pos hp0 hp1 hq0 hq1 hS)
    (detMinimaxRisk_ber_le_interval hp0.le hp1.le hq0.le hq1.le hS))
    (neg_nonpos.mpr (by positivity : 0 ≤ 1 / (S : ℝ)))).trans
    (detMinimaxRisk_ber_log_le hp0 hp1 hq0 hq1 hS)

/-- Adversarial composite Bernoulli interval converse (`EReal` `Filter.limsup`): for `0 < p < 1`
and `0 < q < 1`, the `EReal` `limsup` normalized log-risk over `berIntervalP0 p` and
`berIntervalP1 q` is bounded above by the Berg–Ordentlich–Shayevitz converse bound. -/
theorem adv_bin_det_converse {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    Filter.limsup
      (fun S : ℕ ↦ -(((S : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal (detMinimaxRisk (berIntervalP0 p) (berIntervalP1 q) S)))
      atTop ≤
      ((-(Real.log (min p (1 - p)) * Real.log (min q (1 - q))) /
        (Real.log (min p (1 - p)) + Real.log (min q (1 - q))) : ℝ) : EReal) := by
  have hev : ∀ᶠ S : ℕ in atTop,
      -(((S : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (ENNReal.ofReal (detMinimaxRisk (berIntervalP0 p) (berIntervalP1 q) S)) ≤
        -(((S : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (ENNReal.ofReal (detMinimaxRisk {berDist p} {berDist q} S)) := by
    filter_upwards [eventually_ge_atTop 1] with S hS
    rw [EReal.neg_mul, EReal.neg_mul, EReal.neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (ENNReal.log_le_log (ENNReal.ofReal_le_ofReal
      (detMinimaxRisk_ber_le_interval hp0.le hp1.le hq0.le hq1.le hS)))
      (EReal.coe_nonneg.mpr (by positivity))
  exact (Filter.limsup_le_limsup hev).trans (nonAdv_bin_det_converse hp0 hp1 hq0 hq1)

/-- Adversarial composite Bernoulli interval error-exponent converse: for `0 < p < 1` and
`0 < q < 1`, `detErrorExponent (berIntervalP0 p) (berIntervalP1 q)` is bounded above by the
Berg–Ordentlich–Shayevitz converse bound. -/
theorem detErrorExponent_adv_bin_converse {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    detErrorExponent (berIntervalP0 p) (berIntervalP1 q) ≤
      ((-(Real.log (min p (1 - p)) * Real.log (min q (1 - q))) /
        (Real.log (min p (1 - p)) + Real.log (min q (1 - q))) : ℝ) : EReal) :=
  (detErrorExponent_anti_sets ⟨berDist p, rfl⟩ ⟨berDist q, rfl⟩
    (Set.singleton_subset_iff.mpr (berDist_mem_berIntervalP0 hp0.le))
    (Set.singleton_subset_iff.mpr (berDist_mem_berIntervalP1 hq1.le))
    (isHypothesisSet_berIntervalP0 hp0.le hp1.le).subset_probSimplex
    (isHypothesisSet_berIntervalP1 hq0.le hq1.le).subset_probSimplex).trans
    (detErrorExponent_nonAdv_bin_converse hp0 hp1 hq0 hq1)

end Papers.arxiv_2605_12063

end
