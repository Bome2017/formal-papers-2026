module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Goldar, Zhen Qin, Zhihui Zhu,
   Zhe-Xuan Gong, Michael B. Wakin, "An Exponential Advantage for Adaptive Tomography of
   Structured States under Pauli Basis Measurements", arXiv:2604.26043,
   https://arxiv.org/abs/2604.26043. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_26043.Defs

import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Union
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2604_26043.PrefixFamily

/-!
# Adaptive Upper Bound for the Prefix/Tree Family (`arXiv:2604.26043`, Theorem 1 & Section 4)

This module constructs the stagewise adaptive prefix-recovery protocol under single-copy
product-Pauli basis measurements and proves Theorem 1 (`thm:adaptive_prefix`) and Corollary 2
(`cor:adaptive_prefix_tomography`) from Sections 2.4 and 4 (`sec:adaptive_upper`) of
`arXiv:2604.26043`.

## Main definitions

* `stageCoeff`: the depth-`k` signal coefficient $\mu_k$ ($\beta_k$ for $k < n$, $\alpha$ for
  $k = n$).
* `stageSampleCount`: the integer shot count per candidate
  $m_k = \lceil \frac{8}{\mu_k^2} \log(\frac{3n}{\eta}) \rceil$ at stage `k`.
* `stagewiseProtocol`: the constructive adaptive protocol performing $n$ sequential three-way
  prefix tests using known coefficient signs and one-sided Hoeffding concentration.
* `stagewiseTomographyProtocol`: the corresponding state estimator outputting
  $\widehat\rho = \rho_{\widehat b}$.

## Main results

* `thm_adaptive_prefix` (Theorem 1, `thm:adaptive_prefix`): exact hidden-string recovery with
  probability at least $1 - \eta$ using at most
  $24 \log(6n / \eta) (\sum_{k=1}^{n-1} \beta_k^{-2} + \alpha^{-2})$ single-copy Pauli
  measurements.
* `cor_adaptive_prefix_tomography` (Corollary 2, `cor:adaptive_prefix_tomography`): exact
  (`> 0`) and `(ε, η)`-accurate trace-distance tomography guarantees over
  $\mathcal{F}_n(\alpha, \beta)$.
-/

public section

namespace Papers.arxiv_2604_26043

open Finset Cslib.Quantum
open scoped BigOperators ENNReal

/-! ### Stagewise coefficients, budgets, and transcript indexing -/

/-- The signal coefficient $\mu_k$ at stage `k : Fin n`: $\beta_k$ for $k < n - 1$ and $\alpha$
for $k = n - 1$. -/
def stageCoeff {n : ℕ} (α : ℝ) (β : Fin (n - 1) → ℝ) (k : Fin n) : ℝ :=
  if h : k.1 < n - 1 then β ⟨k.1, h⟩ else α

/-- Per-candidate sample count $m_k = \lceil \frac{8}{\mu_k^2} \log(\frac{3n}{\eta}) \rceil$ at
stage `k`. Using the known sign of $\mu_k$ enables one-sided Hoeffding bounds with factor `3n/η`,
so the ceiling increment `+1` is strictly absorbed into `8 log 2 / μ_k^2` (since $|\mu_k| \le 1$).
-/
noncomputable def stageSampleCount {n : ℕ} (α : ℝ) (β : Fin (n - 1) → ℝ) (η : ℝ)
    (k : Fin n) : ℕ :=
  Nat.ceil (8 / (stageCoeff α β k) ^ 2 * Real.log (3 * (n : ℝ) / η))

/-- Cumulative round offset at the start of stage `j` (`0 ≤ j ≤ n`). -/
def stageStart {n : ℕ} (m : Fin n → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => stageStart m j + if hj : j < n then 3 * m ⟨j, hj⟩ else 0

/-- Total copy budget $M_{\mathrm{ad}} = 3 \sum_{k=0}^{n-1} m_k$ of a stagewise protocol. -/
abbrev totalCopies {n : ℕ} (m : Fin n → ℕ) : ℕ :=
  stageStart m n

private theorem stageStart_mono {n : ℕ} (m : Fin n → ℕ) {i j : ℕ} (hij : i ≤ j) :
    stageStart m i ≤ stageStart m j := by
  induction hij with
  | refl => exact le_rfl
  | @step k _ ih =>
    exact ih.trans (Nat.le_add_right _ _)

private theorem stageStart_succ_of_lt {n : ℕ} (m : Fin n → ℕ) {j : ℕ} (hj : j < n) :
    stageStart m (j + 1) = stageStart m j + 3 * m ⟨j, hj⟩ := by
  simp [stageStart, hj]

private theorem stageStart_le_totalCopies {n : ℕ} (m : Fin n → ℕ) {j : ℕ} (hj : j ≤ n) :
    stageStart m j ≤ totalCopies m :=
  stageStart_mono m hj

private theorem stageStart_eq_sum {n : ℕ} (m : Fin n → ℕ) :
    ∀ j : ℕ, j ≤ n →
      stageStart m j = ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 < j), 3 * m k
  | 0, _ => by simp [stageStart]
  | j + 1, hj => by
    rw [stageStart_succ_of_lt m hj, stageStart_eq_sum m j (Nat.le_of_succ_le hj)]
    have hfilt :
        Finset.univ.filter (fun k : Fin n => k.1 < j + 1) =
          insert ⟨j, hj⟩ (Finset.univ.filter (fun k : Fin n => k.1 < j)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨j, hj⟩ : Fin n) ∉ Finset.univ.filter (fun k : Fin n => k.1 < j) := by
      simp
    rw [hfilt, Finset.sum_insert hnotmem, add_comm]

/-- Total copies equals $3 \sum_{k=0}^{n-1} m_k$. -/
theorem totalCopies_eq_three_mul_sum {n : ℕ} (m : Fin n → ℕ) :
    totalCopies m = 3 * ∑ k : Fin n, m k := by
  change stageStart m n = 3 * ∑ k : Fin n, m k
  rw [stageStart_eq_sum m n le_rfl]
  have hall : Finset.univ.filter (fun k : Fin n => k.1 < n) = Finset.univ := by
    ext k
    simp
  rw [hall, Finset.mul_sum]

private theorem exists_stage_of_lt_totalCopies {n : ℕ} (m : Fin n → ℕ)
    {t : ℕ} (ht : t < totalCopies m) :
    ∃ j : Fin n, stageStart m j.1 ≤ t ∧ t < stageStart m (j.1 + 1) := by
  have haux : ∀ k : ℕ, k ≤ n → t < stageStart m k →
      ∃ j : Fin n, j.1 < k ∧ stageStart m j.1 ≤ t ∧ t < stageStart m (j.1 + 1) := by
    intro k
    induction k with
    | zero =>
      intro _ ht0
      simp [stageStart] at ht0
    | succ k ih =>
      intro hkn htk
      by_cases hlt : t < stageStart m k
      · obtain ⟨j, hjk, hlo, hhi⟩ := ih (Nat.le_of_succ_le hkn) hlt
        exact ⟨j, Nat.lt_succ_of_lt hjk, hlo, hhi⟩
      · exact ⟨⟨k, hkn⟩, Nat.lt_succ_self k, Nat.le_of_not_lt hlt, htk⟩
  obtain ⟨j, _, hlo, hhi⟩ := haux n le_rfl ht
  exact ⟨j, hlo, hhi⟩

private theorem stage_unique {n : ℕ} (m : Fin n → ℕ) {t : ℕ} {j₁ j₂ : Fin n}
    (h1 : stageStart m j₁.1 ≤ t ∧ t < stageStart m (j₁.1 + 1))
    (h2 : stageStart m j₂.1 ≤ t ∧ t < stageStart m (j₂.1 + 1)) :
    j₁ = j₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hle : stageStart m (j₁.1 + 1) ≤ stageStart m j₂.1 := stageStart_mono m hlt
    omega
  · have hle : stageStart m (j₂.1 + 1) ≤ stageStart m j₁.1 := stageStart_mono m hgt
    omega

/-! ### Stagewise basis extension, signed statistics, and 3-way selection -/

/-- Test basis at stage `j`: uses prefix `pref` on coordinates `< j`, candidate `a` at coordinate
`j`, and pads remaining coordinates `> j` with `X` (`main.tex:715`). -/
def testBasis {n : ℕ} (j : Fin n) (pref : Fin j.1 → PauliAxis) (a : PauliAxis) :
    BasisString n :=
  fun i => if hlt : i.1 < j.1 then pref ⟨i.1, hlt⟩ else if i = j then a else .X

/-- Signed prefix statistic $\mathrm{sgn}(c) \cdot S_{k}(o) \in \{+1, -1\}$ using the known sign of
the target coefficient `c`. -/
noncomputable def signedStat {n : ℕ} (c : ℝ) (k : ℕ) (o : Outcome n) : ℝ :=
  (if 0 ≤ c then (1 : ℝ) else -1) * prefixStat k o

private theorem abs_signedStat {n : ℕ} (c : ℝ) (k : ℕ) (o : Outcome n) :
    |signedStat c k o| = 1 := by
  unfold signedStat
  rw [abs_mul, abs_prefixStat, mul_one]
  split_ifs <;> norm_num

/-- Empirical mean of the signed prefix statistic over `r` measurement outcomes. -/
noncomputable def empiricalSignedMean {n r : ℕ} (c : ℝ) (k : ℕ) (outs : Fin r → Outcome n) : ℝ :=
  (∑ t : Fin r, signedStat c k (outs t)) / (r : ℝ)

/-- Deterministic three-way argmax rule selecting the unique maximizing Pauli axis. -/
noncomputable def selectAxis (scores : PauliAxis → ℝ) : PauliAxis :=
  if scores .Y < scores .X ∧ scores .Z < scores .X then .X
  else if scores .Z < scores .Y then .Y
  else .Z

private theorem selectAxis_eq_of_strict_max {scores : PauliAxis → ℝ} {a0 : PauliAxis}
    (hmax : ∀ a : PauliAxis, a ≠ a0 → scores a < scores a0) :
    selectAxis scores = a0 := by
  unfold selectAxis
  cases a0
  · have hY := hmax .Y (by decide)
    have hZ := hmax .Z (by decide)
    simp [hY, hZ]
  · have hX := hmax .X (by decide)
    have hZ := hmax .Z (by decide)
    have hnot : ¬ (scores .Y < scores .X ∧ scores .Z < scores .X) := fun h =>
      not_lt_of_gt hX h.1
    simp [hnot, hZ]
  · have hX := hmax .X (by decide)
    have hY := hmax .Y (by decide)
    have hnot1 : ¬ (scores .Y < scores .X ∧ scores .Z < scores .X) := fun h =>
      not_lt_of_gt hX h.2
    have hnot2 : ¬ (scores .Z < scores .Y) := not_lt_of_gt hY
    simp [hnot1, hnot2]

/-- Restrict a transcript of length `L` to its first `L' ≤ L` rounds. -/
def restrictTranscript {n L L' : ℕ} (h : L' ≤ L) (τ : Transcript n L) : Transcript n L' :=
  fun i => τ ⟨i.1, Nat.lt_of_lt_of_le i.2 h⟩

/-- Append `r` rounds to a prefix transcript of length `L`. -/
def appendTranscript {n L r : ℕ} (τ : Transcript n L) (ext : Transcript n r) :
    Transcript n (L + r) :=
  fun i =>
    if hi : i.1 < L then τ ⟨i.1, hi⟩
    else ext ⟨i.1 - L, by omega⟩

private theorem restrictTranscript_appendTranscript {n L r : ℕ}
    (τ : Transcript n L) (ext : Transcript n r) :
    restrictTranscript (Nat.le_add_right L r) (appendTranscript τ ext) = τ := by
  funext i
  simp [restrictTranscript, appendTranscript, i.2]

private theorem appendTranscript_apply_add {n L r : ℕ}
    (τ : Transcript n L) (ext : Transcript n r) (i : Fin r) :
    appendTranscript τ ext ⟨L + i.1, by omega⟩ = ext i := by
  have hnot : ¬ (L + i.1 < L) := by omega
  simp [appendTranscript, hnot]

/-- Equivalence between `PauliAxis × Fin r` and `Fin (3 * r)` enumerating the three candidate
blocks consecutively. -/
def stageBlockEquiv (r : ℕ) : (PauliAxis × Fin r) ≃ Fin (3 * r) where
  toFun p :=
    ⟨(PauliAxis.equivFin3 p.1).1 * r + p.2.1, by
      have h1 : (PauliAxis.equivFin3 p.1).1 ≤ 2 := Nat.le_of_lt_succ (PauliAxis.equivFin3 p.1).2
      have h2 := p.2.2
      nlinarith⟩
  invFun i :=
    if hr : r = 0 then
      absurd i.2 (by simp [hr])
    else
      (PauliAxis.equivFin3.symm ⟨i.1 / r, Nat.div_lt_of_lt_mul (by linarith [i.2])⟩,
       ⟨i.1 % r, Nat.mod_lt i.1 (Nat.pos_of_ne_zero hr)⟩)
  left_inv p := by
    have hr : r ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) p.2.2)
    have hrpos : 0 < r := Nat.pos_of_ne_zero hr
    simp only [hr, ↓reduceDIte]
    ext
    · have hdiv : ((PauliAxis.equivFin3 p.1).1 * r + p.2.1) / r =
          (PauliAxis.equivFin3 p.1).1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hrpos, Nat.div_eq_of_lt p.2.2, add_zero]
      have hfin :
          (⟨((PauliAxis.equivFin3 p.1).1 * r + p.2.1) / r,
            Nat.div_lt_of_lt_mul (by
              have h1 : (PauliAxis.equivFin3 p.1).1 ≤ 2 :=
                Nat.le_of_lt_succ (PauliAxis.equivFin3 p.1).2
              have h2 := p.2.2
              nlinarith)⟩ : Fin 3) = PauliAxis.equivFin3 p.1 := Fin.ext hdiv
      simp only [hfin, Equiv.symm_apply_apply]
    · simp only
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
  right_inv i := by
    have hr : r ≠ 0 := by
      intro h0
      have hi := i.2
      simp [h0] at hi
    simp only [hr, ↓reduceDIte]
    ext
    simp only [Equiv.apply_symm_apply]
    rw [Nat.mul_comm, Nat.div_add_mod]

/-- Decode the first `j` estimated Pauli coordinates from any transcript of length
`L ≥ stageStart m j`. -/
noncomputable def decodePrefix {n : ℕ} (m : Fin n → ℕ) (c : Fin n → ℝ) :
    (j : ℕ) → (hj : j ≤ n) → {L : ℕ} → (hL : stageStart m j ≤ L) →
      Transcript n L → (Fin j → PauliAxis)
  | 0, _, _, _, _ => Fin.elim0
  | j + 1, hj, _, hL, τ =>
    let prev := decodePrefix m c j (Nat.le_of_succ_le hj)
      ((stageStart_mono m (Nat.le_succ j)).trans hL) τ
    let r := m ⟨j, hj⟩
    let block : PauliAxis → Fin r → Outcome n := fun a t =>
      (τ ⟨stageStart m j + (stageBlockEquiv r (a, t)).1, by
        have h1 := (stageBlockEquiv r (a, t)).2
        have h2 := stageStart_succ_of_lt m hj
        omega⟩).2
    let nextAxis := selectAxis (fun a => empiricalSignedMean (c ⟨j, hj⟩) (j + 1) (block a))
    Fin.snoc prev nextAxis

private theorem decodePrefix_congr {n : ℕ} (m : Fin n → ℕ) (c : Fin n → ℝ) :
    ∀ (j : ℕ) (hj : j ≤ n) {L₁ L₂ : ℕ} (hL₁ : stageStart m j ≤ L₁) (hL₂ : stageStart m j ≤ L₂)
      (τ₁ : Transcript n L₁) (τ₂ : Transcript n L₂),
      (∀ i : ℕ, (hi : i < stageStart m j) →
        τ₁ ⟨i, Nat.lt_of_lt_of_le hi hL₁⟩ = τ₂ ⟨i, Nat.lt_of_lt_of_le hi hL₂⟩) →
      decodePrefix m c j hj hL₁ τ₁ = decodePrefix m c j hj hL₂ τ₂
  | 0, _, _, _, _, _, _, _, _ => by
    funext i
    exact Fin.elim0 i
  | j + 1, hj, L₁, L₂, hL₁, hL₂, τ₁, τ₂, hagree => by
    unfold decodePrefix
    dsimp only
    have hprev := decodePrefix_congr m c j (Nat.le_of_succ_le hj)
      ((stageStart_mono m (Nat.le_succ j)).trans hL₁)
      ((stageStart_mono m (Nat.le_succ j)).trans hL₂)
      τ₁ τ₂ (fun i hi =>
        hagree i (Nat.lt_of_lt_of_le hi (stageStart_mono m (Nat.le_succ j))))
    have hnext :
        selectAxis (fun a => empiricalSignedMean (c ⟨j, hj⟩) (j + 1)
          (fun t => (τ₁ ⟨stageStart m j + (stageBlockEquiv (m ⟨j, hj⟩) (a, t)).1, by
            have h1 := (stageBlockEquiv (m ⟨j, hj⟩) (a, t)).2
            have h2 := stageStart_succ_of_lt m hj
            omega⟩).2)) =
        selectAxis (fun a => empiricalSignedMean (c ⟨j, hj⟩) (j + 1)
          (fun t => (τ₂ ⟨stageStart m j + (stageBlockEquiv (m ⟨j, hj⟩) (a, t)).1, by
            have h1 := (stageBlockEquiv (m ⟨j, hj⟩) (a, t)).2
            have h2 := stageStart_succ_of_lt m hj
            omega⟩).2)) := by
      congr 1
      funext a
      congr 1
      funext t
      have hidx : stageStart m j + (stageBlockEquiv (m ⟨j, hj⟩) (a, t)).1 <
          stageStart m (j + 1) := by
        rw [stageStart_succ_of_lt m hj]
        exact Nat.add_lt_add_left (stageBlockEquiv (m ⟨j, hj⟩) (a, t)).2 _
      exact congrArg Prod.snd (hagree _ hidx)
    rw [hprev, hnext]

/-- Stagewise basis-selection rule at round `t` given the unique stage `j` containing `t`. -/
private noncomputable def stageChooseBasisAt {n : ℕ} (m : Fin n → ℕ) (c : Fin n → ℝ)
    (j : Fin n) {t : ℕ} (hlo : stageStart m j.1 ≤ t) (hhi : t < stageStart m (j.1 + 1))
    (τ : Transcript n t) : BasisString n :=
  have hoff : t - stageStart m j.1 < 3 * m j := by
    have hsucc : stageStart m (j.1 + 1) = stageStart m j.1 + 3 * m j := by
      simpa using stageStart_succ_of_lt m j.2
    omega
  testBasis j (decodePrefix m c j.1 (Nat.le_of_lt j.2) hlo τ)
    ((stageBlockEquiv (m j)).symm ⟨t - stageStart m j.1, hoff⟩).1

private theorem stageChooseBasisAt_congr {n : ℕ} (m : Fin n → ℕ) (c : Fin n → ℝ)
    {j₁ j₂ : Fin n} (hj : j₁ = j₂) {t : ℕ}
    (hlo₁ : stageStart m j₁.1 ≤ t) (hhi₁ : t < stageStart m (j₁.1 + 1))
    (hlo₂ : stageStart m j₂.1 ≤ t) (hhi₂ : t < stageStart m (j₂.1 + 1))
    (τ : Transcript n t) :
    stageChooseBasisAt m c j₁ hlo₁ hhi₁ τ = stageChooseBasisAt m c j₂ hlo₂ hhi₂ τ := by
  subst hj
  rfl

/-- The constructive stagewise adaptive protocol for arbitrary stage budgets `m` and signal
coefficients `c` (`main.tex:715-724`). -/
noncomputable def stagewiseProtocol {n : ℕ} (m : Fin n → ℕ) (c : Fin n → ℝ) :
    AdaptiveProtocol n (totalCopies m) (BasisString n) where
  chooseBasis t τ := by
    classical
    have hex := exists_stage_of_lt_totalCopies m t.2
    exact PMF.pure (stageChooseBasisAt m c hex.choose hex.choose_spec.1 hex.choose_spec.2 τ)
  estimate τ := PMF.pure (decodePrefix m c n le_rfl le_rfl τ)

private theorem stagewiseProtocol_chooseBasis_eq {n : ℕ} (m : Fin n → ℕ) (c : Fin n → ℝ)
    (j : Fin n) (i : Fin (3 * m j))
    (τ : Transcript n (stageStart m j.1 + i.1)) :
    (stagewiseProtocol m c).chooseBasis
        ⟨stageStart m j.1 + i.1, by
          have h1 : stageStart m (j.1 + 1) = stageStart m j.1 + 3 * m j := by
            simpa using stageStart_succ_of_lt m j.2
          have h2 : stageStart m (j.1 + 1) ≤ totalCopies m :=
            stageStart_le_totalCopies m (Nat.succ_le_of_lt j.2)
          omega⟩ τ =
      PMF.pure (testBasis j
        (decodePrefix m c j.1 (Nat.le_of_lt j.2) le_rfl
          (restrictTranscript (Nat.le_add_right (stageStart m j.1) i.1) τ))
        ((stageBlockEquiv (m j)).symm i).1) := by
  dsimp only [stagewiseProtocol]
  have hspec : stageStart m j.1 ≤ stageStart m j.1 + i.1 ∧
      stageStart m j.1 + i.1 < stageStart m (j.1 + 1) := by
    refine ⟨Nat.le_add_right _ _, ?_⟩
    have h1 : stageStart m (j.1 + 1) = stageStart m j.1 + 3 * m j := by
      simpa using stageStart_succ_of_lt m j.2
    omega
  have ht : stageStart m j.1 + i.1 < totalCopies m :=
    lt_of_lt_of_le hspec.2 (stageStart_le_totalCopies m (Nat.succ_le_of_lt j.2))
  have hjEq := stage_unique m (exists_stage_of_lt_totalCopies m ht).choose_spec hspec
  rw [stageChooseBasisAt_congr m c hjEq _ _ hspec.1 hspec.2 τ]
  congr 1
  unfold stageChooseBasisAt
  dsimp only
  have hsub : (⟨stageStart m j.1 + i.1 - stageStart m j.1, by omega⟩ : Fin (3 * m j)) = i :=
    Fin.ext (Nat.add_sub_cancel_left _ _)
  rw [hsub]
  congr 1
  exact decodePrefix_congr m c j.1 (Nat.le_of_lt j.2) hspec.1 le_rfl τ
    (restrictTranscript (Nat.le_add_right (stageStart m j.1) i.1) τ) (fun _ _ => rfl)

/-- The corresponding tomography protocol outputting $\widehat\rho = \rho_{\widehat b}$
(`cor:adaptive_prefix_tomography`). -/
noncomputable def stagewiseTomographyProtocol {n : ℕ} (α : ℝ) (β : Fin (n - 1) → ℝ)
    (m : Fin n → ℕ) : AdaptiveProtocol n (totalCopies m) (QubitMatrix n) where
  chooseBasis := (stagewiseProtocol m (stageCoeff α β)).chooseBasis
  estimate τ := ((stagewiseProtocol m (stageCoeff α β)).estimate τ).map (prefixState α β)

/-! ### Block-level distribution of an adaptive protocol -/

private theorem fin_snoc_appendTranscript {n L r : ℕ}
    (τ : Transcript n L) (ext : Transcript n r) (x : BasisString n × Outcome n) :
    Fin.snoc (α := fun _ => BasisString n × Outcome n) (appendTranscript τ ext) x =
      appendTranscript τ (Fin.snoc (α := fun _ => BasisString n × Outcome n) ext x) := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · rw [Fin.snoc_last]
    have hnot : ¬ ((Fin.last (L + r)).1 < L) := by
      simp only [Fin.val_last]
      omega
    have hsub : (⟨(Fin.last (L + r)).1 - L, by simp only [Fin.val_last]; omega⟩ : Fin (r + 1)) =
        Fin.last r := by
      ext
      simp only [Fin.val_last]
      omega
    simp only [appendTranscript, hnot, ↓reduceDIte, hsub, Fin.snoc_last]
  · intro k
    rw [Fin.snoc_castSucc]
    by_cases hkL : k.1 < L
    · simp [appendTranscript, hkL]
    · have hlt : k.1 - L < r := by omega
      have hcast : (⟨k.1 - L, by omega⟩ : Fin (r + 1)) = (⟨k.1 - L, hlt⟩ : Fin r).castSucc :=
        Fin.ext rfl
      simp only [appendTranscript, Fin.val_castSucc, hkL, ↓reduceDIte, hcast, Fin.snoc_castSucc]

/-- General block-product factorization for `AdaptiveProtocol.prefixTranscriptPMF`: if for all `r`
rounds starting at `L`, the protocol deterministically chooses a basis depending only on the
prefix transcript of length `L`, then the distribution at round `L + r` is the `PMF.bind` of the
prefix transcript with an independent `PMF.pi` of Born-rule draws. -/
private theorem prefixTranscriptPMF_add_det_block {n M : ℕ} {Result : Type*}
    (P : AdaptiveProtocol n M Result) (ρ : QubitMatrix n) (hρ : IsDensityMatrix ρ)
    (L : ℕ) :
    ∀ (r : ℕ) (hLr : L + r ≤ M) (f : Transcript n L → Fin r → BasisString n),
      (∀ (i : Fin r) (τ : Transcript n (L + i.1)),
        P.chooseBasis ⟨L + i.1, by omega⟩ τ =
          PMF.pure (f (restrictTranscript (Nat.le_add_right L i.1) τ) i)) →
      P.prefixTranscriptPMF ρ hρ (L + r) hLr =
        (P.prefixTranscriptPMF ρ hρ L (Nat.le_trans (Nat.le_add_right L r) hLr)).bind fun τL =>
          (Cslib.Probability.PMF.pi fun i : Fin r => bornPMF (f τL i) ρ hρ).map fun O =>
            appendTranscript τL (fun i => (f τL i, O i))
  | 0, hLr, f, _ => by
    have hbind :
        (P.prefixTranscriptPMF ρ hρ L hLr).bind
          (fun τL =>
            (Cslib.Probability.PMF.pi fun i : Fin 0 => bornPMF (f τL i) ρ hρ).map fun O =>
              appendTranscript τL (fun i => (f τL i, O i))) =
        (P.prefixTranscriptPMF ρ hρ L hLr).bind PMF.pure := by
      congr 1
      funext τL
      have huniq : (fun O : Fin 0 → Outcome n =>
          appendTranscript τL (fun i => (f τL i, O i))) = Function.const _ τL := by
        funext O i
        simp [appendTranscript]
      rw [huniq, PMF.map_const]
    rw [hbind, PMF.bind_pure]
    rfl
  | r + 1, hLr, f, hf => by
    have hLr' : L + r ≤ M := Nat.le_of_succ_le hLr
    have hih := prefixTranscriptPMF_add_det_block P ρ hρ L r hLr'
      (fun τL i => f τL i.castSucc) (fun i τ => hf i.castSucc τ)
    change P.prefixTranscriptPMF ρ hρ ((L + r) + 1) hLr = _
    rw [AdaptiveProtocol.prefixTranscriptPMF_succ P ρ hρ (L + r) hLr, hih, PMF.bind_bind]
    congr 1
    funext τL
    rw [PMF.bind_map]
    dsimp only [Function.comp_def]
    have hstep :
        ((Cslib.Probability.PMF.pi fun i : Fin r => bornPMF (f τL i.castSucc) ρ hρ).bind fun O =>
          (P.chooseBasis ⟨L + r, hLr⟩ (appendTranscript τL (fun i => (f τL i.castSucc, O i)))).bind
            fun b => (bornPMF b ρ hρ).map fun o =>
              Fin.snoc (α := fun _ => BasisString n × Outcome n)
                (appendTranscript τL (fun i => (f τL i.castSucc, O i))) (b, o)) =
        (Cslib.Probability.PMF.pi fun i : Fin r => bornPMF (f τL i.castSucc) ρ hρ).bind fun O =>
          (bornPMF (f τL (Fin.last r)) ρ hρ).map fun o =>
            appendTranscript τL (fun i => (f τL i, Fin.snoc O o i)) := by
      congr 1
      funext O
      have hch := hf (Fin.last r) (appendTranscript τL (fun i => (f τL i.castSucc, O i)))
      simp only [Fin.val_last] at hch
      rw [hch, restrictTranscript_appendTranscript, PMF.pure_bind]
      congr 1
      funext o
      rw [fin_snoc_appendTranscript]
      congr 1
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro k
        simp
    rw [hstep]
    have hpi :
        (Cslib.Probability.PMF.pi fun i : Fin (r + 1) => bornPMF (f τL i) ρ hρ) =
          (Cslib.Probability.PMF.pi fun i : Fin r => bornPMF (f τL i.castSucc) ρ hρ).bind fun O =>
            (bornPMF (f τL (Fin.last r)) ρ hρ).map fun o => Fin.snoc O o := by
      ext O'
      rw [Cslib.Probability.PMF.pi_apply, PMF.bind_apply, Fin.prod_univ_castSucc]
      have hterm : ∀ O : Fin r → Outcome n,
          (Cslib.Probability.PMF.pi fun i : Fin r => bornPMF (f τL i.castSucc) ρ hρ) O *
            ((bornPMF (f τL (Fin.last r)) ρ hρ).map fun o => Fin.snoc O o) O' =
          if O = Fin.init O' then
            (∏ i : Fin r, bornPMF (f τL i.castSucc) ρ hρ (O' i.castSucc)) *
              bornPMF (f τL (Fin.last r)) ρ hρ (O' (Fin.last r))
          else 0 := by
        intro O
        split_ifs with hO
        · subst hO
          rw [Cslib.Probability.PMF.pi_apply, PMF.map_apply]
          congr 1
          rw [tsum_eq_single (O' (Fin.last r))]
          · have hsnoc : Fin.snoc (Fin.init O') (O' (Fin.last r)) = O' :=
              Fin.snoc_init_self O'
            simp [hsnoc]
          · intro o ho
            have hne : O' ≠ Fin.snoc (Fin.init O') o := by
              intro heq
              have := congrFun heq (Fin.last r)
              simp at this
              exact ho this.symm
            simp [hne]
        · have hzero :
              ((bornPMF (f τL (Fin.last r)) ρ hρ).map fun o => Fin.snoc O o) O' = 0 := by
            rw [PMF.map_apply]
            refine tsum_eq_zero_iff.mpr fun o => ?_
            have hne : O' ≠ Fin.snoc O o := by
              intro heq
              apply hO
              funext i
              have := congrFun heq i.castSucc
              simpa [Fin.init] using this.symm
            simp [hne]
          rw [hzero, mul_zero]
      simp_rw [hterm]
      rw [tsum_ite_eq]
    rw [hpi, PMF.map_bind]
    congr 1
    funext O
    rw [PMF.map_comp]
    rfl

/-- Reindexing `PMF.pi` over `Fin (3 * r)` into `PauliAxis → Fin r → Outcome n`. -/
private theorem pi_map_stageBlockEquiv {n r : ℕ}
    (p : Fin (3 * r) → PMF (Outcome n)) :
    (Cslib.Probability.PMF.pi p).map
        (fun (O : Fin (3 * r) → Outcome n) (a : PauliAxis) (t : Fin r) =>
          O (stageBlockEquiv r (a, t))) =
      Cslib.Probability.PMF.pi (fun a : PauliAxis =>
        Cslib.Probability.PMF.pi (fun t : Fin r => p (stageBlockEquiv r (a, t)))) := by
  ext X
  rw [PMF.map_apply, Cslib.Probability.PMF.pi_apply]
  let O0 : Fin (3 * r) → Outcome n := fun i =>
    X ((stageBlockEquiv r).symm i).1 ((stageBlockEquiv r).symm i).2
  rw [tsum_eq_single O0]
  · have hEq : X = fun a t => O0 (stageBlockEquiv r (a, t)) := by
      funext a t
      simp [O0]
    simp only [hEq, ↓reduceIte, Cslib.Probability.PMF.pi_apply]
    calc
      (∏ i : Fin (3 * r), p i (O0 i))
          = ∏ q : PauliAxis × Fin r, p (stageBlockEquiv r q) (O0 (stageBlockEquiv r q)) :=
            (Equiv.prod_comp (stageBlockEquiv r) (fun i => p i (O0 i))).symm
      _ = ∏ a : PauliAxis, ∏ t : Fin r,
            p (stageBlockEquiv r (a, t)) (O0 (stageBlockEquiv r (a, t))) :=
            Fintype.prod_prod_type _
  · intro O hO
    have hne : X ≠ fun a t => O (stageBlockEquiv r (a, t)) := by
      intro heq
      apply hO
      funext i
      have h := congrFun (congrFun heq ((stageBlockEquiv r).symm i).1)
        ((stageBlockEquiv r).symm i).2
      simpa [O0] using h.symm
    simp [hne]

/-! ### One-sided Hoeffding bounds for a single candidate block -/

/-- One-sided lower-tail Hoeffding bound for a `[-1, 1]`-valued score on `r` i.i.d. draws from `p`:
$$\mathbb{P}\!\left(\frac{1}{r}\sum_{t=1}^r s(O_t) \le \mu - \gamma\right)
  \le \exp\!\left(-\frac{r \gamma^2}{2}\right).$$ -/
private theorem hoeffding_lower_tail {α : Type*} [Fintype α] {r : ℕ} (hr : 1 ≤ r)
    (p : PMF α) (s : α → ℝ) (hs : ∀ a, |s a| ≤ 1) {γ : ℝ} (hγ : 0 ≤ γ) :
    ((Cslib.Probability.PMF.pi fun _ : Fin r => p).toOuterMeasure
      {ω | (∑ t : Fin r, s (ω t)) / (r : ℝ) ≤
        (∑ a : α, (p a).toReal * s a) - γ}).toReal ≤
      Real.exp (-(r : ℝ) * γ ^ 2 / 2) := by
  have hrR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  set μ := ∑ a : α, (p a).toReal * s a
  have h := Cslib.Probability.PMF.pi_sum_le_mean_sub (fun _ : Fin r => p)
    (fun _ a => 1 + s a) (bound := 2) (ε := (r : ℝ) * γ) (by norm_num)
    (fun _ a _ => ⟨by linarith [(abs_le.mp (hs a)).1], by linarith [(abs_le.mp (hs a)).2]⟩)
    (by positivity)
  have hmean : ∑ a : α, (p a).toReal * (1 + s a) = 1 + μ := by
    simp only [mul_add, mul_one, Finset.sum_add_distrib, Cslib.Probability.PMF.sum_toReal, μ]
  simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hevent :
      {ω : Fin r → α | (∑ t : Fin r, s (ω t)) / (r : ℝ) ≤ μ - γ} =
        {ω : Fin r → α |
          ∑ t : Fin r, (1 + s (ω t)) ≤ (r : ℝ) * (1 + μ) - (r : ℝ) * γ} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    constructor <;> intro hle
    · have hmul := mul_le_mul_of_nonneg_left hle hrR.le
      rw [mul_div_cancel₀ _ hrR.ne'] at hmul
      linarith
    · rw [div_le_iff₀ hrR]
      linarith
  rw [hevent]
  refine h.trans_eq ?_
  congr 1
  field_simp [hrR.ne']

/-- One-sided upper-tail Hoeffding bound for a `[-1, 1]`-valued score on `r` i.i.d. draws from `p`:
$$\mathbb{P}\!\left(\frac{1}{r}\sum_{t=1}^r s(O_t) \ge \mu + \gamma\right)
  \le \exp\!\left(-\frac{r \gamma^2}{2}\right).$$ -/
private theorem hoeffding_upper_tail {α : Type*} [Fintype α] {r : ℕ} (hr : 1 ≤ r)
    (p : PMF α) (s : α → ℝ) (hs : ∀ a, |s a| ≤ 1) {γ : ℝ} (hγ : 0 ≤ γ) :
    ((Cslib.Probability.PMF.pi fun _ : Fin r => p).toOuterMeasure
      {ω | (∑ a : α, (p a).toReal * s a) + γ ≤
        (∑ t : Fin r, s (ω t)) / (r : ℝ)}).toReal ≤
      Real.exp (-(r : ℝ) * γ ^ 2 / 2) := by
  have hrR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  set μ := ∑ a : α, (p a).toReal * s a
  have h := Cslib.Probability.PMF.pi_sum_ge_mean_add (fun _ : Fin r => p)
    (fun _ a => 1 + s a) (bound := 2) (ε := (r : ℝ) * γ) (by norm_num)
    (fun _ a _ => ⟨by linarith [(abs_le.mp (hs a)).1], by linarith [(abs_le.mp (hs a)).2]⟩)
    (by positivity)
  have hmean : ∑ a : α, (p a).toReal * (1 + s a) = 1 + μ := by
    simp only [mul_add, mul_one, Finset.sum_add_distrib, Cslib.Probability.PMF.sum_toReal, μ]
  simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hevent :
      {ω : Fin r → α | μ + γ ≤ (∑ t : Fin r, s (ω t)) / (r : ℝ)} =
        {ω : Fin r → α |
          (r : ℝ) * (1 + μ) + (r : ℝ) * γ ≤ ∑ t : Fin r, (1 + s (ω t))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    constructor <;> intro hle
    · have hmul := mul_le_mul_of_nonneg_left hle hrR.le
      rw [mul_div_cancel₀ _ hrR.ne'] at hmul
      linarith
    · rw [le_div_iff₀ hrR]
      linarith
  rw [hevent]
  refine h.trans_eq ?_
  congr 1
  field_simp [hrR.ne']

/-! ### Stagewise error bound and copy budget calculation -/

/-- Expected value of the signed prefix statistic at stage `j` when the prefix `< j` matches
`bstar`: equals `|μ_j|` for the true candidate `a = bstar j` and `0` for wrong candidates. -/
private theorem expect_signedStat_testBasis {n : ℕ} (hn : 1 ≤ n)
    (α : ℝ) (β : Fin (n - 1) → ℝ) (hphys : IsPhysicalFamily α β)
    (bstar : BasisString n) (j : Fin n) (a : PauliAxis) :
    let pref : Fin j.1 → PauliAxis := fun i => bstar ⟨i.1, Nat.lt_trans i.2 j.2⟩
    let b := testBasis j pref a
    let c := stageCoeff α β j
    ∑ o : Outcome n, (bornPMF b (prefixState α β bstar) (hphys.isDensityMatrix bstar) o).toReal *
        signedStat c (j.1 + 1) o =
      if a = bstar j then |c| else 0 := by
  intro pref b c
  have hrew :
      (∑ o : Outcome n,
        (bornPMF b (prefixState α β bstar) (hphys.isDensityMatrix bstar) o).toReal *
          signedStat c (j.1 + 1) o) =
      (if 0 ≤ c then (1 : ℝ) else -1) *
        ∑ o : Outcome n,
          prefixStat (j.1 + 1) o * bornProb b (prefixState α β bstar) o := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [bornPMF_toReal]
    unfold signedStat
    ring
  rw [hrew]
  have hagree_iff : (∀ i : Fin n, i.1 < j.1 + 1 → b i = bstar i) ↔ a = bstar j := by
    constructor
    · intro h
      have hj := h j (Nat.lt_succ_self j.1)
      have hbj : b j = a := by simp [b, testBasis]
      rwa [hbj] at hj
    · intro ha i hi
      by_cases hilt : i.1 < j.1
      · simp [b, testBasis, pref, hilt]
      · have hij : i = j := Fin.ext (by omega)
        subst hij
        simp [b, testBasis, ha]
  have hexp :
      ∑ o : Outcome n, prefixStat (j.1 + 1) o * bornProb b (prefixState α β bstar) o =
        if a = bstar j then c else 0 := by
    by_cases hlt : j.1 < n - 1
    · have hc : c = β ⟨j.1, hlt⟩ := by simp [c, stageCoeff, hlt]
      rw [hc, expect_prefixStat_prefixState_lt hn α β bstar b ⟨j.1, hlt⟩]
      exact if_congr hagree_iff rfl rfl
    · have hjn : j.1 + 1 = n := by omega
      have hc : c = α := by simp [c, stageCoeff, hlt]
      rw [hc, hjn]
      have hfull_iff : b = bstar ↔ a = bstar j := by
        rw [← hagree_iff]
        constructor
        · intro h i _
          exact congrFun h i
        · intro h
          funext i
          exact h i (by omega)
      rw [expect_prefixStat_prefixState_full hn α β bstar b]
      exact if_congr hfull_iff rfl rfl
  rw [hexp]
  split_ifs with hc ha
  · rw [one_mul, abs_of_nonneg hc]
  · ring
  · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hc)]
  · ring

/-- Per-stage conditional failure bound: given a correct length-`j` prefix, stage `j` fails with
probability at most `η / n`. -/
private theorem stage_cond_failure_le {n : ℕ} (hn : 1 ≤ n)
    (α : ℝ) (β : Fin (n - 1) → ℝ) (hα : α ≠ 0) (hβ : ∀ k : Fin (n - 1), β k ≠ 0)
    (hphys : IsPhysicalFamily α β) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (bstar : BasisString n) (j : Fin n) :
    let c := stageCoeff α β j
    let r := stageSampleCount α β η j
    let pref : Fin j.1 → PauliAxis := fun i => bstar ⟨i.1, Nat.lt_trans i.2 j.2⟩
    let pBlock : PMF (PauliAxis → Fin r → Outcome n) :=
      Cslib.Probability.PMF.pi fun a : PauliAxis =>
        Cslib.Probability.PMF.pi fun _ : Fin r =>
          bornPMF (testBasis j pref a) (prefixState α β bstar) (hphys.isDensityMatrix bstar)
    (pBlock.toOuterMeasure
      {X | selectAxis (fun a => empiricalSignedMean c (j.1 + 1) (X a)) ≠ bstar j}).toReal ≤
      η / (n : ℝ) := by
  intro c r pref pBlock
  have hcne : c ≠ 0 := by
    unfold c stageCoeff
    split_ifs with hlt
    · exact hβ ⟨j.1, hlt⟩
    · exact hα
  have hcpos : 0 < |c| := abs_pos.mpr hcne
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog_pos : 0 < Real.log (3 * (n : ℝ) / η) := by
    apply Real.log_pos
    rw [one_lt_div hη0]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hr_ge : 8 / c ^ 2 * Real.log (3 * (n : ℝ) / η) ≤ (r : ℝ) :=
    Nat.le_ceil _
  have hr_pos : 1 ≤ r := by
    have hgt : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le (by positivity) hr_ge
    exact Nat.pos_of_ne_zero (by exact_mod_cast hgt.ne')
  have hexp_bd : Real.exp (-(r : ℝ) * (|c| / 2) ^ 2 / 2) ≤ η / (3 * (n : ℝ)) := by
    have h1 : Real.log (3 * (n : ℝ) / η) ≤ (r : ℝ) * (|c| / 2) ^ 2 / 2 := by
      have hsq : (|c| / 2) ^ 2 = c ^ 2 / 4 := by
        rw [div_pow, sq_abs]
        norm_num
      rw [hsq]
      have hmul := mul_le_mul_of_nonneg_right hr_ge (by positivity : 0 ≤ c ^ 2 / 8)
      have hc2ne : c ^ 2 ≠ 0 := pow_ne_zero 2 hcne
      have hsimp : 8 / c ^ 2 * Real.log (3 * (n : ℝ) / η) * (c ^ 2 / 8) =
          Real.log (3 * (n : ℝ) / η) := by
        field_simp [hc2ne]
      linarith
    calc
      Real.exp (-(r : ℝ) * (|c| / 2) ^ 2 / 2)
          = Real.exp (-((r : ℝ) * (|c| / 2) ^ 2 / 2)) := by ring_nf
      _ ≤ Real.exp (-Real.log (3 * (n : ℝ) / η)) := Real.exp_le_exp.mpr (neg_le_neg h1)
      _ = (Real.exp (Real.log (3 * (n : ℝ) / η)))⁻¹ := Real.exp_neg _
      _ = (3 * (n : ℝ) / η)⁻¹ := by rw [Real.exp_log (by positivity)]
      _ = η / (3 * (n : ℝ)) := by rw [inv_div]
  let bad : PauliAxis → Set (PauliAxis → Fin r → Outcome n) := fun a =>
    if a = bstar j then
      {X | empiricalSignedMean c (j.1 + 1) (X a) ≤ |c| / 2}
    else
      {X | |c| / 2 ≤ empiricalSignedMean c (j.1 + 1) (X a)}
  have hsub :
      {X : PauliAxis → Fin r → Outcome n |
        selectAxis (fun a => empiricalSignedMean c (j.1 + 1) (X a)) ≠ bstar j} ⊆
      ⋃ a ∈ (Finset.univ : Finset PauliAxis), bad a := by
    intro X hX
    by_contra hnot
    simp only [Set.mem_iUnion, Finset.mem_univ, not_exists, forall_true_left] at hnot
    apply hX
    apply selectAxis_eq_of_strict_max
    intro a hne
    have hgood_star : |c| / 2 < empiricalSignedMean c (j.1 + 1) (X (bstar j)) := by
      have h := hnot (bstar j)
      simp only [bad, ↓reduceIte, Set.mem_ofPred_eq, not_le] at h
      exact h
    have hgood_a : empiricalSignedMean c (j.1 + 1) (X a) < |c| / 2 := by
      have h := hnot a
      simp only [bad, hne, ↓reduceIte, Set.mem_ofPred_eq, not_le] at h
      exact h
    exact lt_trans hgood_a hgood_star
  have hmono :
      (pBlock.toOuterMeasure
        {X | selectAxis (fun a => empiricalSignedMean c (j.1 + 1) (X a)) ≠ bstar j}).toReal ≤
      (pBlock.toOuterMeasure (⋃ a ∈ (Finset.univ : Finset PauliAxis), bad a)).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (pBlock.toOuterMeasure.mono hsub)
  have hunion :=
    Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le pBlock Finset.univ bad
  have hcand : ∀ a : PauliAxis, (pBlock.toOuterMeasure (bad a)).toReal ≤ η / (3 * (n : ℝ)) := by
    intro a
    let pa : PMF (Outcome n) :=
      bornPMF (testBasis j pref a) (prefixState α β bstar) (hphys.isDensityMatrix bstar)
    let pPi : PMF (Fin r → Outcome n) := Cslib.Probability.PMF.pi fun _ : Fin r => pa
    have hmarg : pBlock.map (fun X => X a) = pPi := Cslib.Probability.PMF.pi_map_eval _ a
    have hexp_a := expect_signedStat_testBasis hn α β hphys bstar j a
    by_cases ha : a = bstar j
    · have hpre : bad a = (fun X : PauliAxis → Fin r → Outcome n => X a) ⁻¹'
          {ω | empiricalSignedMean c (j.1 + 1) ω ≤ |c| / 2} := by
        ext X
        simp [bad, ha]
      rw [hpre, ← PMF.toOuterMeasure_map_apply, hmarg]
      have hset : {ω : Fin r → Outcome n | empiricalSignedMean c (j.1 + 1) ω ≤ |c| / 2} =
          {ω | (∑ t : Fin r, signedStat c (j.1 + 1) (ω t)) / (r : ℝ) ≤
            (∑ o : Outcome n, (pa o).toReal * signedStat c (j.1 + 1) o) - |c| / 2} := by
        ext ω
        simp only [Set.mem_ofPred_eq, empiricalSignedMean]
        have hmean : ∑ o : Outcome n, (pa o).toReal * signedStat c (j.1 + 1) o = |c| := by
          simpa [pa, pref, c, ha] using hexp_a
        rw [hmean]
        have hhalf : |c| - |c| / 2 = |c| / 2 := by ring
        rw [hhalf]
      rw [hset]
      exact (hoeffding_lower_tail hr_pos pa (signedStat c (j.1 + 1))
        (fun o => (abs_signedStat c (j.1 + 1) o).le) (by positivity)).trans hexp_bd
    · have hpre : bad a = (fun X : PauliAxis → Fin r → Outcome n => X a) ⁻¹'
          {ω | |c| / 2 ≤ empiricalSignedMean c (j.1 + 1) ω} := by
        ext X
        simp [bad, ha]
      rw [hpre, ← PMF.toOuterMeasure_map_apply, hmarg]
      have hset : {ω : Fin r → Outcome n | |c| / 2 ≤ empiricalSignedMean c (j.1 + 1) ω} =
          {ω | (∑ o : Outcome n, (pa o).toReal * signedStat c (j.1 + 1) o) + |c| / 2 ≤
            (∑ t : Fin r, signedStat c (j.1 + 1) (ω t)) / (r : ℝ)} := by
        ext ω
        simp only [Set.mem_ofPred_eq, empiricalSignedMean]
        have hmean : ∑ o : Outcome n, (pa o).toReal * signedStat c (j.1 + 1) o = 0 := by
          simpa [pa, pref, c, ha] using hexp_a
        rw [hmean, zero_add]
      rw [hset]
      exact (hoeffding_upper_tail hr_pos pa (signedStat c (j.1 + 1))
        (fun o => (abs_signedStat c (j.1 + 1) o).le) (by positivity)).trans hexp_bd
  calc
    (pBlock.toOuterMeasure
      {X | selectAxis (fun a => empiricalSignedMean c (j.1 + 1) (X a)) ≠ bstar j}).toReal
        ≤ ∑ a : PauliAxis, (pBlock.toOuterMeasure (bad a)).toReal := hmono.trans hunion
    _ ≤ ∑ _a : PauliAxis, η / (3 * (n : ℝ)) := Finset.sum_le_sum fun a _ => hcand a
    _ = 3 * (η / (3 * (n : ℝ))) := by simp
    _ = η / (n : ℝ) := by field_simp

/-- Induction over stages `j = 0, ..., n` bounding the prefix-recovery failure probability by
`j * (η / n)`. -/
private theorem stagewise_prefix_error_le {n : ℕ} (hn : 1 ≤ n)
    (α : ℝ) (β : Fin (n - 1) → ℝ) (hα : α ≠ 0) (hβ : ∀ k : Fin (n - 1), β k ≠ 0)
    (hphys : IsPhysicalFamily α β) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (bstar : BasisString n) :
    let m := stageSampleCount α β η
    let P := stagewiseProtocol m (stageCoeff α β)
    ∀ (j : ℕ) (hj : j ≤ n),
      ((P.prefixTranscriptPMF (prefixState α β bstar) (hphys.isDensityMatrix bstar)
          (stageStart m j) (stageStart_le_totalCopies m hj)).toOuterMeasure
        {τ | decodePrefix m (stageCoeff α β) j hj le_rfl τ ≠
          fun i : Fin j => bstar ⟨i.1, Nat.lt_of_lt_of_le i.2 hj⟩}).toReal ≤
        (j : ℝ) * (η / (n : ℝ)) := by
  intro m P j
  induction j with
  | zero =>
    intro _
    have hempty :
        {τ : Transcript n (stageStart m 0) |
          decodePrefix m (stageCoeff α β) 0 (Nat.zero_le n) le_rfl τ ≠
            fun i : Fin 0 => bstar ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.zero_le n)⟩} = ∅ := by
      ext τ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      funext i
      exact Fin.elim0 i
    simp [hempty]
  | succ j ih =>
    intro hj
    have hj_lt : j < n := hj
    have hj_le : j ≤ n := Nat.le_of_succ_le hj
    have hsucc : stageStart m (j + 1) = stageStart m j + 3 * m ⟨j, hj_lt⟩ :=
      stageStart_succ_of_lt m hj_lt
    let L := stageStart m j
    let r := m ⟨j, hj_lt⟩
    let jFin : Fin n := ⟨j, hj_lt⟩
    let f : Transcript n L → Fin (3 * r) → BasisString n := fun τL idx =>
      testBasis jFin (decodePrefix m (stageCoeff α β) j hj_le le_rfl τL)
        ((stageBlockEquiv r).symm idx).1
    have hchoose : ∀ (i : Fin (3 * r)) (τ : Transcript n (L + i.1)),
        P.chooseBasis ⟨L + i.1, by
          have := stageStart_le_totalCopies m hj
          omega⟩ τ =
          PMF.pure (f (restrictTranscript (Nat.le_add_right L i.1) τ) i) :=
      fun i τ => stagewiseProtocol_chooseBasis_eq m (stageCoeff α β) jFin i τ
    have hdist := prefixTranscriptPMF_add_det_block P (prefixState α β bstar)
      (hphys.isDensityMatrix bstar) L (3 * r) (by
        have := stageStart_le_totalCopies m hj
        omega) f hchoose
    let kernel : Transcript n L → PMF (Transcript n (stageStart m (j + 1))) := fun τL =>
      (Cslib.Probability.PMF.pi fun i : Fin (3 * r) =>
          bornPMF (f τL i) (prefixState α β bstar) (hphys.isDensityMatrix bstar)).map fun O =>
        fun idx : Fin (stageStart m (j + 1)) =>
          appendTranscript τL (fun i => (f τL i, O i)) ⟨idx.1, by omega⟩
    have hcast :
        P.prefixTranscriptPMF (prefixState α β bstar) (hphys.isDensityMatrix bstar)
          (stageStart m (j + 1)) (stageStart_le_totalCopies m hj) =
        (P.prefixTranscriptPMF (prefixState α β bstar) (hphys.isDensityMatrix bstar) L
            (stageStart_le_totalCopies m hj_le)).bind kernel := by
      have h1 : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (h1 : k₁ ≤ totalCopies m) (h2 : k₂ ≤ totalCopies m),
          P.prefixTranscriptPMF (prefixState α β bstar) (hphys.isDensityMatrix bstar) k₁ h1 =
            (P.prefixTranscriptPMF (prefixState α β bstar) (hphys.isDensityMatrix bstar) k₂ h2).map
              (fun τ idx => τ ⟨idx.1, by omega⟩) := by
        rintro k₁ _ rfl h1 h2
        symm
        exact PMF.map_id _
      rw [h1 _ _ hsucc (stageStart_le_totalCopies m hj) (by
        have := stageStart_le_totalCopies m hj
        omega), hdist, PMF.map_bind]
      congr 1
      funext τL
      rw [PMF.map_comp]
      rfl
    rw [hcast]
    let pre : Set (Transcript n L) :=
      {τL | decodePrefix m (stageCoeff α β) j hj_le le_rfl τL =
        fun i : Fin j => bstar ⟨i.1, Nat.lt_of_lt_of_le i.2 hj_le⟩}
    let failSet : Set (Transcript n (stageStart m (j + 1))) :=
      {τ | decodePrefix m (stageCoeff α β) (j + 1) hj le_rfl τ ≠
        fun i : Fin (j + 1) => bstar ⟨i.1, Nat.lt_of_lt_of_le i.2 hj⟩}
    have hstep : ∀ τL,
        τL ∈ (P.prefixTranscriptPMF (prefixState α β bstar) (hphys.isDensityMatrix bstar) L
          (stageStart_le_totalCopies m hj_le)).support →
        τL ∈ pre →
        ((kernel τL).toOuterMeasure failSet).toReal ≤ η / (n : ℝ) := by
      intro τL _ hpre
      dsimp only [kernel]
      have hpre_eq : decodePrefix m (stageCoeff α β) j hj_le le_rfl τL =
          fun i : Fin j => bstar ⟨i.1, Nat.lt_of_lt_of_le i.2 hj_le⟩ := hpre
      let toBlocks : (Fin (3 * r) → Outcome n) → (PauliAxis → Fin r → Outcome n) :=
        fun O a t => O (stageBlockEquiv r (a, t))
      have hfail_eq :
          (fun O : Fin (3 * r) → Outcome n =>
            fun idx : Fin (stageStart m (j + 1)) =>
              appendTranscript τL (fun i => (f τL i, O i)) ⟨idx.1, by omega⟩) ⁻¹' failSet =
          toBlocks ⁻¹'
            {X | selectAxis (fun a => empiricalSignedMean (stageCoeff α β jFin) (j + 1) (X a)) ≠
              bstar jFin} := by
        ext O
        simp only [Set.mem_preimage, failSet, Set.mem_ofPred_eq, ne_eq, not_iff_not]
        let τExt : Transcript n (stageStart m (j + 1)) :=
          fun idx => appendTranscript τL (fun i => (f τL i, O i)) ⟨idx.1, by omega⟩
        have hprev_eq : decodePrefix m (stageCoeff α β) j hj_le
            (stageStart_mono m (Nat.le_succ j)) τExt =
            fun i : Fin j => bstar ⟨i.1, Nat.lt_of_lt_of_le i.2 hj_le⟩ := by
          rw [← hpre_eq]
          exact decodePrefix_congr m (stageCoeff α β) j hj_le _ le_rfl τExt τL fun k hk => by
            simp [τExt, appendTranscript, L, hk]
        have hblock_eq : ∀ (a : PauliAxis) (t : Fin r),
            (τExt ⟨stageStart m j + (stageBlockEquiv r (a, t)).1, by
              have h1 := (stageBlockEquiv r (a, t)).2
              omega⟩).2 = toBlocks O a t := by
          intro a t
          dsimp only [τExt, toBlocks]
          have h := appendTranscript_apply_add τL (fun i => (f τL i, O i))
            (stageBlockEquiv r (a, t))
          simpa [L] using congrArg Prod.snd h
        have hdec : decodePrefix m (stageCoeff α β) (j + 1) hj le_rfl τExt =
            Fin.snoc (fun i : Fin j => bstar ⟨i.1, Nat.lt_of_lt_of_le i.2 hj_le⟩)
              (selectAxis (fun a =>
                empiricalSignedMean (stageCoeff α β jFin) (j + 1) (toBlocks O a))) := by
          unfold decodePrefix
          dsimp only
          rw [hprev_eq]
          have hsel_eq :
              selectAxis (fun a => empiricalSignedMean (stageCoeff α β ⟨j, hj⟩) (j + 1)
                (fun t => (τExt ⟨stageStart m j +
                  (stageBlockEquiv (m ⟨j, hj⟩) (a, t)).1, by
                    have h1 := (stageBlockEquiv (m ⟨j, hj⟩) (a, t)).2
                    omega⟩).2)) =
              selectAxis (fun a =>
                empiricalSignedMean (stageCoeff α β jFin) (j + 1) (toBlocks O a)) := by
            congr 1
            funext a
            congr 1
            funext t
            exact hblock_eq a t
          rw [hsel_eq]
        rw [hdec]
        constructor
        · intro heq
          have hlast := congrFun heq (Fin.last j)
          simpa [jFin] using hlast
        · intro hsel
          rw [hsel]
          funext i
          refine Fin.lastCases ?_ ?_ i
          · simp [jFin]
          · intro k
            simp
      rw [PMF.toOuterMeasure_map_apply, hfail_eq, ← PMF.toOuterMeasure_map_apply]
      have hreidx := pi_map_stageBlockEquiv
        (fun i : Fin (3 * r) =>
          bornPMF (f τL i) (prefixState α β bstar) (hphys.isDensityMatrix bstar))
      have hf_eq : ∀ (a : PauliAxis) (t : Fin r),
          f τL (stageBlockEquiv r (a, t)) =
            testBasis jFin (fun i : Fin j => bstar ⟨i.1, Nat.lt_trans i.2 hj_lt⟩) a := by
        intro a t
        simp [f, hpre_eq]
      have hpmf_eq :
          (Cslib.Probability.PMF.pi fun i : Fin (3 * r) =>
            bornPMF (f τL i) (prefixState α β bstar) (hphys.isDensityMatrix bstar)).map toBlocks =
          Cslib.Probability.PMF.pi fun a : PauliAxis =>
            Cslib.Probability.PMF.pi fun _ : Fin r =>
              bornPMF (testBasis jFin (fun i : Fin j => bstar ⟨i.1, Nat.lt_trans i.2 hj_lt⟩) a)
                (prefixState α β bstar) (hphys.isDensityMatrix bstar) := by
        rw [hreidx]
        congr 1
        funext a
        congr 1
        funext t
        rw [hf_eq a t]
      rw [hpmf_eq]
      exact stage_cond_failure_le hn α β hα hβ hphys hη0 hη1 bstar jFin
    have hbind := Cslib.Probability.PMF.toOuterMeasure_bind_failure_toReal_le
      (P.prefixTranscriptPMF (prefixState α β bstar) (hphys.isDensityMatrix bstar) L
        (stageStart_le_totalCopies m hj_le))
      kernel pre failSet (by positivity : 0 ≤ η / (n : ℝ)) hstep
    have hcompl : preᶜ =
        {τ : Transcript n L | decodePrefix m (stageCoeff α β) j hj_le le_rfl τ ≠
          fun i : Fin j => bstar ⟨i.1, Nat.lt_of_lt_of_le i.2 hj_le⟩} := by
      ext τ
      simp [pre]
    rw [hcompl] at hbind
    have hih_j := ih hj_le
    push_cast
    linarith

/-- Copy-budget upper bound: because $|\mu_k| \le 1$ (from physicality) and $8 \log 2 > 1$,
each ceiling $m_k = \lceil \frac{8}{\mu_k^2} \log(\frac{3n}{\eta}) \rceil$ satisfies
$m_k \le \frac{8}{\mu_k^2} \log(\frac{6n}{\eta})$, yielding the exact Theorem 1 constant `24`. -/
theorem totalCopies_stageSampleCount_le {n : ℕ} (hn : 1 ≤ n)
    (α : ℝ) (β : Fin (n - 1) → ℝ) (hα : α ≠ 0) (hβ : ∀ k : Fin (n - 1), β k ≠ 0)
    (hphys : IsPhysicalFamily α β) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    (totalCopies (stageSampleCount α β η) : ℝ) ≤
      24 * Real.log (6 * (n : ℝ) / η) *
        ((∑ k : Fin (n - 1), (β k)⁻¹ ^ 2) + α⁻¹ ^ 2) := by
  have h8log2 : (1 : ℝ) ≤ 8 * Real.log 2 := by
    have h2 : Real.exp (1 / 8 : ℝ) < 2 := by
      have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have hpow : (Real.exp (1 / 8 : ℝ)) ^ 8 < 2 ^ 8 := by
        rw [← Real.exp_nat_mul]
        norm_num
        linarith
      by_contra hge
      push Not at hge
      have hpow' : (2 : ℝ) ^ 8 ≤ (Real.exp (1 / 8 : ℝ)) ^ 8 :=
        pow_le_pow_left₀ (by norm_num) hge 8
      linarith
    have hlog : (1 / 8 : ℝ) < Real.log 2 := by
      rw [← Real.log_exp (1 / 8 : ℝ)]
      exact Real.log_lt_log (Real.exp_pos _) h2
    linarith
  have hmk : ∀ k : Fin n,
      (stageSampleCount α β η k : ℝ) ≤
        8 * Real.log (6 * (n : ℝ) / η) * (stageCoeff α β k)⁻¹ ^ 2 := by
    intro k
    have hc_le_one : |stageCoeff α β k| ≤ 1 := by
      unfold stageCoeff
      split_ifs with hlt
      · exact abs_beta_le_one_of_physical hn hphys ⟨k.1, hlt⟩
      · exact abs_alpha_le_one_of_physical hn hphys
    have hc_ne : stageCoeff α β k ≠ 0 := by
      unfold stageCoeff
      split_ifs with hlt
      · exact hβ ⟨k.1, hlt⟩
      · exact hα
    have hcsq_pos : 0 < (stageCoeff α β k) ^ 2 := sq_pos_of_ne_zero hc_ne
    have hcsq_le : (stageCoeff α β k) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (stageCoeff α β k)]
    have hinv_ge : 1 ≤ (stageCoeff α β k)⁻¹ ^ 2 := by
      rw [inv_pow]
      exact (one_le_inv₀ hcsq_pos).mpr hcsq_le
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlog_pos : 0 < Real.log (3 * (n : ℝ) / η) := by
      apply Real.log_pos
      rw [one_lt_div hη0]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hceil : (stageSampleCount α β η k : ℝ) <
        8 / (stageCoeff α β k) ^ 2 * Real.log (3 * (n : ℝ) / η) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hlog_split : Real.log (6 * (n : ℝ) / η) =
        Real.log (3 * (n : ℝ) / η) + Real.log 2 := by
      have h6 : 6 * (n : ℝ) / η = (3 * (n : ℝ) / η) * 2 := by ring
      rw [h6, Real.log_mul (by positivity) (by norm_num)]
    have h1le : (1 : ℝ) ≤ 8 * Real.log 2 * (stageCoeff α β k)⁻¹ ^ 2 := by
      nlinarith
    have hrew : 8 / (stageCoeff α β k) ^ 2 * Real.log (3 * (n : ℝ) / η) =
        8 * Real.log (3 * (n : ℝ) / η) * (stageCoeff α β k)⁻¹ ^ 2 := by
      rw [inv_pow, div_eq_mul_inv]
      ring
    rw [hlog_split]
    linarith
  have hsum_coeff :
      (∑ k : Fin n, (stageCoeff α β k)⁻¹ ^ 2) =
        (∑ k : Fin (n - 1), (β k)⁻¹ ^ 2) + α⁻¹ ^ 2 := by
    have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr hn_eq.symm
    rw [← Equiv.sum_comp e (fun k => (stageCoeff α β k)⁻¹ ^ 2), Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hval : (e k.castSucc).1 = k.1 := rfl
      have hlt : (e k.castSucc).1 < n - 1 := by omega
      have hfin : (⟨(e k.castSucc).1, hlt⟩ : Fin (n - 1)) = k := Fin.ext hval
      simp [stageCoeff, hlt, hfin]
    · have hval : (e (Fin.last (n - 1))).1 = n - 1 := rfl
      have hnot : ¬ (e (Fin.last (n - 1))).1 < n - 1 := by omega
      simp [stageCoeff, hnot]
  rw [totalCopies_eq_three_mul_sum]
  push_cast
  calc
    3 * ∑ k : Fin n, (stageSampleCount α β η k : ℝ)
        ≤ 3 * ∑ k : Fin n, (8 * Real.log (6 * (n : ℝ) / η) * (stageCoeff α β k)⁻¹ ^ 2) := by
          gcongr with k _
          exact hmk k
    _ = 24 * Real.log (6 * (n : ℝ) / η) * ∑ k : Fin n, (stageCoeff α β k)⁻¹ ^ 2 := by
          rw [← Finset.mul_sum]
          ring
    _ = 24 * Real.log (6 * (n : ℝ) / η) *
          ((∑ k : Fin (n - 1), (β k)⁻¹ ^ 2) + α⁻¹ ^ 2) := by
          rw [hsum_coeff]

/-! ### Theorem 1 (`thm:adaptive_prefix`) & Corollary 2 (`cor:adaptive_prefix_tomography`) -/

/-- **Theorem 1** (`thm:adaptive_prefix`, `main.tex:202-221`):
for every $n \ge 1$, nonzero known coefficients $\alpha, \beta_1, \dots, \beta_{n-1}$ defining a
physical prefix/tree family $\mathcal{F}_n(\alpha, \beta)$, and every confidence level
$\eta \in (0, 1)$, there exists a single-copy adaptive product-Pauli protocol using at most
$$M_{\mathrm{ad}} \le 24 \log\!\left(\frac{6n}{\eta}\right)
  \left(\sum_{k=1}^{n-1} \beta_k^{-2} + \alpha^{-2}\right)$$
copies that identifies every hidden index $b^\star \in \{X, Y, Z\}^n$ with probability at least
$1 - \eta$. -/
theorem thm_adaptive_prefix {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} {β : Fin (n - 1) → ℝ} (hα : α ≠ 0) (hβ : ∀ k : Fin (n - 1), β k ≠ 0)
    (hphys : IsPhysicalFamily α β) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ (M : ℕ) (P : AdaptiveProtocol n M (BasisString n)),
      (M : ℝ) ≤ 24 * Real.log (6 * (n : ℝ) / η) *
        ((∑ k : Fin (n - 1), (β k)⁻¹ ^ 2) + α⁻¹ ^ 2) ∧
      ∀ bstar : BasisString n,
        1 - η ≤ ((P.outputPMF (prefixState α β bstar) (hphys.isDensityMatrix bstar)).toOuterMeasure
          {bstar}).toReal := by
  let m := stageSampleCount α β η
  let P := stagewiseProtocol m (stageCoeff α β)
  refine ⟨totalCopies m, P, totalCopies_stageSampleCount_le hn α β hα hβ hphys hη0 hη1, ?_⟩
  intro bstar
  have herr_n := stagewise_prefix_error_le hn α β hα hβ hphys hη0 hη1 bstar n le_rfl
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  have hcancel : (n : ℝ) * (η / (n : ℝ)) = η := mul_div_cancel₀ η hn_ne
  rw [hcancel] at herr_n
  have hcomp :
      ((P.outputPMF (prefixState α β bstar) (hphys.isDensityMatrix bstar)).toOuterMeasure
        {bstar}ᶜ).toReal ≤ η := by
    rw [AdaptiveProtocol.outputPMF_eq, AdaptiveProtocol.transcriptPMF_eq]
    have hbind_pure :
        (P.prefixTranscriptPMF (prefixState α β bstar) (hphys.isDensityMatrix bstar)
          (totalCopies m) le_rfl).bind P.estimate =
        (P.prefixTranscriptPMF (prefixState α β bstar) (hphys.isDensityMatrix bstar)
          (totalCopies m) le_rfl).map (decodePrefix m (stageCoeff α β) n le_rfl le_rfl) := rfl
    rw [hbind_pure, PMF.toOuterMeasure_map_apply]
    have hpre :
        (decodePrefix m (stageCoeff α β) n le_rfl le_rfl) ⁻¹' {bstar}ᶜ =
          {τ : Transcript n (stageStart m n) |
            decodePrefix m (stageCoeff α β) n le_rfl le_rfl τ ≠
              fun i : Fin n => bstar ⟨i.1, i.2⟩} := by
      ext τ
      simp
    simpa only [hpre] using herr_n
  have hsum := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (P.outputPMF (prefixState α β bstar) (hphys.isDensityMatrix bstar)) {bstar}
  linarith

/-- **Corollary 2** (`cor:adaptive_prefix_tomography`, `main.tex:798-822`):
setting $\widehat\rho := \rho_{\widehat b}$ from the adaptive prefix-recovery protocol yields
exact trace-distance accuracy (`> 0`) and `(ε, η)`-accuracy for every `ε > 0` over
$\mathcal{F}_n(\alpha, \beta)$ with the same copy budget as Theorem 1. -/
theorem cor_adaptive_prefix_tomography {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} {β : Fin (n - 1) → ℝ} (hα : α ≠ 0) (hβ : ∀ k : Fin (n - 1), β k ≠ 0)
    (hphys : IsPhysicalFamily α β) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ (M : ℕ) (P : AdaptiveProtocol n M (QubitMatrix n)),
      (M : ℝ) ≤ 24 * Real.log (6 * (n : ℝ) / η) *
        ((∑ k : Fin (n - 1), (β k)⁻¹ ^ 2) + α⁻¹ ^ 2) ∧
      P.IsAccurate α β hphys 0 η ∧
      ∀ ε : ℝ, 0 < ε → P.IsAccurate α β hphys ε η := by
  obtain ⟨M, Pstr, hM, hrec⟩ := thm_adaptive_prefix hn hα hβ hphys hη0 hη1
  let Ptomo : AdaptiveProtocol n M (QubitMatrix n) :=
    { chooseBasis := Pstr.chooseBasis
      estimate := fun τ => (Pstr.estimate τ).map (prefixState α β) }
  have hout : ∀ bstar : BasisString n,
      Ptomo.outputPMF (prefixState α β bstar) (hphys.isDensityMatrix bstar) =
        (Pstr.outputPMF (prefixState α β bstar) (hphys.isDensityMatrix bstar)).map
          (prefixState α β) := by
    intro bstar
    have htr : ∀ (k : ℕ) (hk : k ≤ M),
        Ptomo.prefixTranscriptPMF (prefixState α β bstar) (hphys.isDensityMatrix bstar) k hk =
          Pstr.prefixTranscriptPMF (prefixState α β bstar) (hphys.isDensityMatrix bstar) k hk := by
      intro k
      induction k with
      | zero =>
        intro hk
        rw [AdaptiveProtocol.prefixTranscriptPMF_zero, AdaptiveProtocol.prefixTranscriptPMF_zero]
      | succ k ih =>
        intro hk
        rw [AdaptiveProtocol.prefixTranscriptPMF_succ, AdaptiveProtocol.prefixTranscriptPMF_succ,
          ih (Nat.le_of_succ_le hk)]
    rw [AdaptiveProtocol.outputPMF_eq, AdaptiveProtocol.outputPMF_eq,
      AdaptiveProtocol.transcriptPMF_eq, AdaptiveProtocol.transcriptPMF_eq,
      htr M le_rfl, PMF.map_bind]
  have hacc0 : Ptomo.IsAccurate α β hphys 0 η := by
    rw [AdaptiveProtocol.isAccurate_iff]
    intro bstar
    rw [hout bstar, PMF.toOuterMeasure_map_apply]
    have hsub :
        prefixState α β ⁻¹' {ρhat | 0 < traceDistance ρhat (prefixState α β bstar)} ⊆
          {bstar}ᶜ := by
      intro b hb
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hb
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro heq
      subst heq
      simp at hb
    have hmono :
        ((Pstr.outputPMF (prefixState α β bstar) (hphys.isDensityMatrix bstar)).toOuterMeasure
          (prefixState α β ⁻¹' {ρhat | 0 < traceDistance ρhat (prefixState α β bstar)})).toReal ≤
        ((Pstr.outputPMF (prefixState α β bstar) (hphys.isDensityMatrix bstar)).toOuterMeasure
          {bstar}ᶜ).toReal :=
      ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        ((Pstr.outputPMF (prefixState α β bstar)
          (hphys.isDensityMatrix bstar)).toOuterMeasure.mono hsub)
    have hsum := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
      (Pstr.outputPMF (prefixState α β bstar) (hphys.isDensityMatrix bstar)) {bstar}
    linarith [hrec bstar]
  refine ⟨M, Ptomo, hM, hacc0, fun ε hε => ?_⟩
  rw [AdaptiveProtocol.isAccurate_iff]
  intro bstar
  have hsub :
      {ρhat : QubitMatrix n | ε < traceDistance ρhat (prefixState α β bstar)} ⊆
        {ρhat : QubitMatrix n | 0 < traceDistance ρhat (prefixState α β bstar)} :=
    fun _ h => lt_trans hε h
  have hmono := ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    ((Ptomo.outputPMF (prefixState α β bstar)
      (hphys.isDensityMatrix bstar)).toOuterMeasure.mono hsub)
  exact hmono.trans ((AdaptiveProtocol.isAccurate_iff _ _ _ _ _ _).mp hacc0 bstar)

end Papers.arxiv_2604_26043
