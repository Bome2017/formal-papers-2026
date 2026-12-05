/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On equivalent
   reformulations of condition derivation closedness", arXiv:2610.06868,
   https://arxiv.org/abs/2610.06868. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06868.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Counterexamples Separating Mandelbrojt Growth from Derivation Closedness

This module formalizes Section 4 of Gerhard Schindl, *On equivalent reformulations of condition
derivation closedness* (`arXiv:2610.06868`): the general block-power weight sequence construction
`blockPowerSeq`, Proposition 4.2 (`Mcounterexample`) producing both non-quasianalytic and
quasianalytic counterexamples whose entire `WeightEquiv`-equivalence classes fail derivation
closedness and log-convexity while satisfying Mandelbrojt's quadratic-exponential growth bound,
and Corollary 4.3 (`Mcounterexamplecor`) yielding uncountably many pairwise non-equivalent such
sequences via positive powers.

## Main declarations

* `Papers.arxiv_2610_06868.blockIndex`, `Papers.arxiv_2610_06868.blockPowerSeq`: the
  piecewise-constant-root sequence `M_0 = 1`, `M_p = b_j^p` for `a_j ≤ p ≤ a_{j+1} - 1`.
* `Papers.arxiv_2610_06868.IsCounterexampleParams`,
  `Papers.arxiv_2610_06868.blockPowerSeq_spec`: standing growth conditions `(i)–(iv)` and full
  verification of assertions `(a)–(c)` and `(e)` for `M_p = exp(d_j)^p`.
* `Papers.arxiv_2610_06868.nqaCounterexampleSeq`, `Papers.arxiv_2610_06868.qaCounterexampleSeq`,
  `Papers.arxiv_2610_06868.Mcounterexample`: Proposition 4.2 (`Mcounterexample`) with explicit
  non-quasianalytic (`c_j = j`, `d_j = j!`, `a_j = j · j!`) and quasianalytic witnesses.
* `Papers.arxiv_2610_06868.seqPower`, `Papers.arxiv_2610_06868.Mcounterexamplecor`:
  Corollary 4.3 (`Mcounterexamplecor`) via positive power sequences `M^α` (`α > 0`).

## Source correspondence

* Section 4 (`nqadef`, Proposition `Mcounterexample`, equations `(sequenceb)`–`(qasuffcond)`,
  and Corollary `Mcounterexamplecor`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2610_06868

open Filter Set Topology Ultradifferentiable
open scoped Nat Real

public section

/-! ### Block-index and block-power sequence definitions -/

/-- Unique block index `j ≥ 1` with `a j ≤ p < a (j + 1)` when `a 1 = 1` and `a` is strictly
increasing on `ℕ_{>0}` (returning `0` when no index in `Icc 1 p` satisfies `a j ≤ p`). -/
def blockIndex (a : ℕ → ℕ) (p : ℕ) : ℕ :=
  ((Finset.Icc 1 p).filter fun j ↦ a j ≤ p).sup id

/-- Block-power sequence `M_0 := 1` and `M_p := b_j^p` for `a_j ≤ p ≤ a_{j+1} - 1`
(`\eqref{Mdef}`). -/
def blockPowerSeq (a : ℕ → ℕ) (b : ℕ → ℝ) (p : ℕ) : ℝ :=
  if p = 0 then 1 else b (blockIndex a p) ^ p

@[simp, grind =]
theorem blockPowerSeq_zero (a : ℕ → ℕ) (b : ℕ → ℝ) : blockPowerSeq a b 0 = 1 := by
  simp [blockPowerSeq]

theorem blockPowerSeq_of_pos {a : ℕ → ℕ} {b : ℕ → ℝ} {p : ℕ} (hp : 1 ≤ p) :
    blockPowerSeq a b p = b (blockIndex a p) ^ p := by
  have hp0 : p ≠ 0 := by omega
  simp [blockPowerSeq, hp0]

/-- Standing parameter conditions `(i)–(iv)` and `\eqref{sequencea}` for the block-power
counterexample construction in Section 4. -/
def IsCounterexampleParams (c d a : ℕ → ℕ) : Prop :=
  c 1 = 1 ∧ d 1 = 1 ∧
    (∀ j : ℕ, 1 ≤ j → c j < c (j + 1)) ∧
    (∀ j : ℕ, 1 ≤ j → d j < d (j + 1)) ∧
    Tendsto c atTop atTop ∧
    (∀ B : ℝ, ∃ j : ℕ, 1 ≤ j ∧ B ≤ (d (j + 1) : ℝ) - (d j : ℝ)) ∧
    a 1 = 1 ∧
    (∀ j : ℕ, 1 ≤ j → a j + 1 < a (j + 1)) ∧
    (∀ j : ℕ, 1 ≤ j → d j * c j ≤ a j)

/-- Growth and non-log-convexity properties `(a)` of Proposition 4.2 (`Mcounterexample`). -/
def SatisfiesCounterexamplePropA (M : ℕ → ℝ) : Prop :=
  IsPosWeightSeq M ∧ IsNormalizedWeight M ∧
    MonotoneOn (fun p : ℕ ↦ (M p) ^ ((p : ℝ)⁻¹)) (Ici 1) ∧
    IsProperWeight M ∧ lowerRootLim M = ⊤ ∧ ¬ IsLogConvexWeight M ∧ ¬ InLCClass M

/-- Failure of derivation closedness and reformulations `(b)` of Proposition 4.2. -/
def SatisfiesCounterexamplePropB (M : ℕ → ℝ) : Prop :=
  ¬ IsDiffStable M ∧ ¬ IsQuotDiffClosed M ∧ ¬ IsQuotDiffBound M ∧ ¬ IsRootSeqDiffClosed M

/-- Validity of Mandelbrojt's quadratic-exponential growth bound `(c)` of Proposition 4.2. -/
def SatisfiesCounterexamplePropC (M : ℕ → ℝ) : Prop :=
  IsMandelbrojtDiffClosed M ∧
    Tendsto (fun p : ℕ ↦ Real.log (M p) / ((p : ℝ) ^ 2)) atTop (𝓝 0) ∧
    Tendsto (fun p : ℕ ↦ Real.log ((M p) ^ ((p : ℝ)⁻¹)) / (p : ℝ)) atTop (𝓝 0)

/-- Invariance of properties `(b)`, `(c)`, `(d)` and absence of log-convex representatives `(e)`
across the `WeightEquiv` equivalence class of `M`. -/
def SatisfiesCounterexamplePropE (M : ℕ → ℝ) : Prop :=
  ∀ N : ℕ → ℝ, IsPosWeightSeq N → WeightEquiv M N →
    IsProperWeight N ∧ lowerRootLim N = ⊤ ∧
      SatisfiesCounterexamplePropB N ∧ SatisfiesCounterexamplePropC N ∧
      (IsNonQuasianalyticRoot N ↔ IsNonQuasianalyticRoot M) ∧
      ¬ IsLogConvexWeight N ∧ ¬ InLCClass N

/-! ### Private lemmas on `blockIndex`, `blockPowerSeq`, and general implications -/

private lemma le_of_strictMono_Ici {f : ℕ → ℕ} (hf1 : f 1 = 1)
    (hf : ∀ j : ℕ, 1 ≤ j → f j < f (j + 1)) {j : ℕ} (hj : 1 ≤ j) : j ≤ f j := by
  induction j, hj using Nat.le_induction with
  | base => omega
  | succ m hm ih =>
    have hlt := hf m hm
    omega

private lemma strictMonoOn_of_succ_lt {f : ℕ → ℕ}
    (hf : ∀ j : ℕ, 1 ≤ j → f j < f (j + 1)) : StrictMonoOn f (Ici 1) := by
  intro i hi j hj hij
  induction j, hij using Nat.le_induction with
  | base => exact hf i hi
  | succ m hm ih =>
    exact lt_trans (ih (le_trans hi (Nat.le_of_lt hm))) (hf m (le_trans hi (Nat.le_of_lt hm)))

private lemma monotoneOn_of_succ_lt {f : ℕ → ℕ}
    (hf : ∀ j : ℕ, 1 ≤ j → f j < f (j + 1)) : MonotoneOn f (Ici 1) :=
  (strictMonoOn_of_succ_lt hf).monotoneOn

private lemma one_le_blockIndex {a : ℕ → ℕ} (ha1 : a 1 = 1) {p : ℕ} (hp : 1 ≤ p) :
    1 ≤ blockIndex a p :=
  Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hp⟩, by omega⟩)

private lemma a_blockIndex_le {a : ℕ → ℕ} (ha1 : a 1 = 1) {p : ℕ} (hp : 1 ≤ p) :
    a (blockIndex a p) ≤ p := by
  have hmem : ∀ s : Finset ℕ, (∀ j ∈ s, 1 ≤ j ∧ a j ≤ p) → 1 ≤ s.sup id → a (s.sup id) ≤ p := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s' hk ih =>
      intro hall hsup
      rw [Finset.sup_insert] at hsup ⊢
      dsimp only [id] at hsup ⊢
      rcases Nat.eq_zero_or_pos (s'.sup id) with hs0 | hspos
      · rw [hs0, Nat.max_eq_left (Nat.zero_le _)]
        exact (hall k (Finset.mem_insert_self k s')).2
      · have hmax : max k (s'.sup id) = k ∨ max k (s'.sup id) = s'.sup id := max_choice k _
        rcases hmax with h1 | h2
        · rw [h1]; exact (hall k (Finset.mem_insert_self k s')).2
        · rw [h2]; exact ih (fun j hj ↦ hall j (Finset.mem_insert_of_mem hj)) hspos
  refine hmem _ (fun j hj ↦ ?_) (one_le_blockIndex ha1 hp)
  simp only [Finset.mem_filter, Finset.mem_Icc] at hj
  exact ⟨hj.1.1, hj.2⟩

private lemma lt_a_blockIndex_succ {a : ℕ → ℕ} (ha1 : a 1 = 1)
    (ha : ∀ j : ℕ, 1 ≤ j → a j < a (j + 1)) {p : ℕ} (hp : 1 ≤ p) :
    p < a (blockIndex a p + 1) := by
  by_contra hnot
  push Not at hnot
  have hj1 : 1 ≤ blockIndex a p := one_le_blockIndex ha1 hp
  have hle_self : blockIndex a p + 1 ≤ a (blockIndex a p + 1) :=
    le_of_strictMono_Ici ha1 ha (by omega)
  have hmem : blockIndex a p + 1 ∈ (Finset.Icc 1 p).filter fun j ↦ a j ≤ p :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_trans hle_self hnot⟩, hnot⟩
  have hmax : blockIndex a p + 1 ≤ blockIndex a p := Finset.le_sup (f := id) hmem
  omega

private lemma blockIndex_eq_of_mem {a : ℕ → ℕ} (ha1 : a 1 = 1)
    (ha : ∀ j : ℕ, 1 ≤ j → a j < a (j + 1)) {j p : ℕ}
    (hj : 1 ≤ j) (hlo : a j ≤ p) (hhi : p < a (j + 1)) :
    blockIndex a p = j := by
  have hj_le_a : j ≤ a j := le_of_strictMono_Ici ha1 ha hj
  have hp : 1 ≤ p := le_trans hj (le_trans hj_le_a hlo)
  have hge : j ≤ blockIndex a p :=
    Finset.le_sup (f := id)
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj, le_trans hj_le_a hlo⟩, hlo⟩)
  have hlt : blockIndex a p < j + 1 := by
    by_contra hnot
    push Not at hnot
    have hmon := monotoneOn_of_succ_lt ha (mem_Ici.mpr (show 1 ≤ j + 1 by omega))
      (mem_Ici.mpr (one_le_blockIndex ha1 hp)) hnot
    have hale := a_blockIndex_le ha1 hp
    omega
  omega

private lemma blockIndex_mono {a : ℕ → ℕ} (ha1 : a 1 = 1)
    (ha : ∀ j : ℕ, 1 ≤ j → a j < a (j + 1)) {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    blockIndex a p ≤ blockIndex a q := by
  have hq : 1 ≤ q := le_trans hp hpq
  have hlt : blockIndex a p < blockIndex a q + 1 := by
    by_contra hnot
    push Not at hnot
    have hmon := monotoneOn_of_succ_lt ha (mem_Ici.mpr (show 1 ≤ blockIndex a q + 1 by omega))
      (mem_Ici.mpr (one_le_blockIndex ha1 hp)) hnot
    have hale := a_blockIndex_le ha1 hp
    have hqlt := lt_a_blockIndex_succ ha1 ha hq
    omega
  omega

private lemma tendsto_blockIndex_atTop {a : ℕ → ℕ} (ha1 : a 1 = 1)
    (ha : ∀ j : ℕ, 1 ≤ j → a j < a (j + 1)) :
    Tendsto (blockIndex a) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro K
  let J := max 1 K
  refine ⟨a J, fun p hp ↦ le_trans (le_max_right 1 K) ?_⟩
  have hJ1 : 1 ≤ J := le_max_left 1 K
  have hp1 : 1 ≤ p := le_trans hJ1 (le_trans (le_of_strictMono_Ici ha1 ha hJ1) hp)
  have hlt : J < blockIndex a p + 1 := by
    by_contra hnot
    push Not at hnot
    have hmon := monotoneOn_of_succ_lt ha
      (mem_Ici.mpr (show 1 ≤ blockIndex a p + 1 by omega)) (mem_Ici.mpr hJ1) hnot
    have hplt := lt_a_blockIndex_succ ha1 ha hp1
    omega
  omega

private lemma blockPowerSeq_rpow {a : ℕ → ℕ} {b : ℕ → ℝ} (ha1 : a 1 = 1)
    (hb : ∀ j : ℕ, 1 ≤ j → 0 ≤ b j) {p : ℕ} (hp : 1 ≤ p) :
    (blockPowerSeq a b p) ^ ((p : ℝ)⁻¹) = b (blockIndex a p) := by
  rw [blockPowerSeq_of_pos hp, ← Real.rpow_natCast,
    ← Real.rpow_mul (hb _ (one_le_blockIndex ha1 hp)),
    mul_inv_cancel₀ (Nat.cast_pos.mpr hp).ne', Real.rpow_one]

private lemma blockPowerSeq_sum_Icc_a {a : ℕ → ℕ} {b : ℕ → ℝ} (ha1 : a 1 = 1)
    (ha : ∀ j : ℕ, 1 ≤ j → a j < a (j + 1)) (hb : ∀ j : ℕ, 1 ≤ j → 0 ≤ b j) (K : ℕ) :
    (∑ p ∈ Finset.Icc 1 (a (K + 1) - 1), ((blockPowerSeq a b p) ^ ((p : ℝ)⁻¹))⁻¹) =
      ∑ j ∈ Finset.Icc 1 K, ((a (j + 1) - a j : ℕ) : ℝ) * (b j)⁻¹ := by
  induction K with
  | zero =>
    rw [zero_add, ha1, Nat.sub_self]
    simp
  | succ K ih =>
    have hK1 : 1 ≤ K + 1 := Nat.succ_pos K
    have ha_K12 : a (K + 1) < a (K + 2) := by
      have := ha (K + 1) hK1
      simpa only [Nat.add_assoc] using this
    have haK_le : a 1 ≤ a (K + 1) :=
      monotoneOn_of_succ_lt ha (mem_Ici.mpr le_rfl) (mem_Ici.mpr hK1) hK1
    have hsplit : Finset.Icc 1 (a (K + 2) - 1) =
        Finset.Icc 1 (a (K + 1) - 1) ∪ Finset.Ico (a (K + 1)) (a (K + 2)) := by
      ext p
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (a (K + 1) - 1))
        (Finset.Ico (a (K + 1)) (a (K + 2))) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Finset.mem_Icc] at h1
      simp only [Finset.mem_Ico] at h2
      omega
    have hIcc_succ : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [show K + 1 + 1 = K + 2 by omega, hsplit, Finset.sum_union hdisj, ih, hIcc_succ,
      Finset.sum_insert (by simp), add_comm]
    congr 1
    have hblock : ∑ p ∈ Finset.Ico (a (K + 1)) (a (K + 2)),
        ((blockPowerSeq a b p) ^ ((p : ℝ)⁻¹))⁻¹ =
        ∑ _p ∈ Finset.Ico (a (K + 1)) (a (K + 2)), (b (K + 1))⁻¹ := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      simp only [Finset.mem_Ico] at hp
      have hp1 : 1 ≤ p := le_trans (by omega : 1 ≤ a 1) (le_trans haK_le hp.1)
      have hhi : p < a (K + 1 + 1) := by simpa only [Nat.add_assoc] using hp.2
      rw [blockPowerSeq_rpow ha1 hb hp1, blockIndex_eq_of_mem ha1 ha hK1 hp.1 hhi]
    rw [hblock, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

/-- Direct implication `(dc) → (rootaincr)` for positive weight sequences with `M_ι > 0`
(Theorem 3.1 `(i) → (v)`). -/
private lemma isRootSeqDiffClosed_of_isDiffStable {M : ℕ → ℝ} (hpos : IsPosWeightSeq M)
    (hlo : (0 : EReal) < lowerRootLim M) (hdc : IsDiffStable M) :
    IsRootSeqDiffClosed M := by
  have hpos' : ∀ j : ℕ, 0 < M j := (isPosWeightSeq_iff M).mp hpos
  obtain ⟨D, hD1, hD⟩ := (isDiffStable_iff M).mp hdc
  have hD0 : 0 ≤ D := zero_le_one.trans hD1
  let C : ℝ := D * max 1 (M 0)
  have hC1 : 1 ≤ C := one_le_mul_of_one_le_of_one_le hD1 (le_max_left _ _)
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  obtain ⟨ε, hε, hε_le⟩ := (lowerRootLim_pos_iff hpos').mp hlo
  let B : ℝ := max 1 ε⁻¹
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  refine (isRootSeqDiffClosed_iff M).mpr
    ⟨C * B, one_le_mul_of_one_le_of_one_le hC1 hB1, fun j hj ↦ ?_⟩
  have hstep1 : (M (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹) ≤ C * (M j) ^ (((j + 1 : ℕ) : ℝ)⁻¹) := by
    have hmul : M (j + 1) ≤ C ^ (j + 1) * M j :=
      (hD j).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hD0 (le_mul_of_one_le_right hD0 (le_max_left _ _)) _) (hpos' j).le)
    calc (M (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹)
        ≤ (C ^ (j + 1) * M j) ^ (((j + 1 : ℕ) : ℝ)⁻¹) :=
          Real.rpow_le_rpow (hpos' (j + 1)).le hmul (by positivity)
      _ = (C ^ (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹) * (M j) ^ (((j + 1 : ℕ) : ℝ)⁻¹) :=
          Real.mul_rpow (pow_nonneg hC0 _) (hpos' j).le
      _ = C * (M j) ^ (((j + 1 : ℕ) : ℝ)⁻¹) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hC0,
            mul_inv_cancel₀ (Nat.cast_pos.mpr (Nat.succ_pos j)).ne', Real.rpow_one]
  have h1_le : 1 ≤ B * (M j) ^ ((j : ℝ)⁻¹) := by
    calc (1 : ℝ) = ε⁻¹ * ε := (inv_mul_cancel₀ hε.ne').symm
      _ ≤ B * (M j) ^ ((j : ℝ)⁻¹) :=
          mul_le_mul (le_max_right _ _) (hε_le j hj) hε.le hB0
  have hstep2 : (M j) ^ (((j + 1 : ℕ) : ℝ)⁻¹) ≤ B * (M j) ^ ((j : ℝ)⁻¹) := by
    by_cases hMj1 : 1 ≤ M j
    · have hexp_le : (((j + 1 : ℕ) : ℝ)⁻¹) ≤ (j : ℝ)⁻¹ :=
        inv_anti₀ (Nat.cast_pos.mpr hj) (by exact_mod_cast Nat.le_succ j)
      exact (Real.rpow_le_rpow_of_exponent_le hMj1 hexp_le).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg (hpos' j).le _) hB1)
    · push Not at hMj1
      exact (Real.rpow_le_one (hpos' j).le hMj1.le (by positivity)).trans h1_le
  calc (M (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹)
      ≤ C * (M j) ^ (((j + 1 : ℕ) : ℝ)⁻¹) := hstep1
    _ ≤ C * (B * (M j) ^ ((j : ℝ)⁻¹)) := mul_le_mul_of_nonneg_left hstep2 hC0
    _ = (C * B) * (M j) ^ ((j : ℝ)⁻¹) := by ring

private lemma satisfiesCounterexamplePropB_of_not_isRootSeqDiffClosed {M : ℕ → ℝ}
    (hpos : IsPosWeightSeq M) (hlo : (0 : EReal) < lowerRootLim M)
    (hnot_root : ¬ IsRootSeqDiffClosed M) :
    SatisfiesCounterexamplePropB M := by
  have hpos' : ∀ j : ℕ, 0 < M j := (isPosWeightSeq_iff M).mp hpos
  have hnot : ¬ IsDiffStable M := fun hdc ↦
    hnot_root (isRootSeqDiffClosed_of_isDiffStable hpos hlo hdc)
  have hnot_quot : ¬ IsQuotDiffClosed M := by
    intro hq
    obtain ⟨D, hD1, hD⟩ := (isQuotDiffClosed_iff M).mp hq
    refine hnot ((isDiffStable_iff M).mpr ⟨D, hD1, fun j ↦ ?_⟩)
    have h1 := hD j
    rw [weightQuot_succ, div_le_iff₀ (hpos' j)] at h1
    exact h1
  have hnot_diff : ¬ IsQuotDiffBound M := by
    intro hd
    obtain ⟨A, hA1, hA⟩ := (isQuotDiffBound_iff M).mp hd
    have hA0 : 0 ≤ A := zero_le_one.trans hA1
    let D : ℝ := max 1 (weightQuot M 1) + A
    have hD1 : 1 ≤ D := le_add_of_le_of_nonneg (le_max_left _ _) hA0
    refine hnot_quot ((isQuotDiffClosed_iff M).mpr ⟨D, hD1, fun k ↦ ?_⟩)
    induction k with
    | zero =>
      rw [zero_add, pow_one]
      exact (le_max_right 1 (weightQuot M 1)).trans (le_add_of_nonneg_right hA0)
    | succ k ih =>
      have hstep : weightQuot M (k + 2) ≤ weightQuot M (k + 1) + A ^ (k + 1) :=
        sub_le_iff_le_add'.mp (hA (k + 1) (Nat.succ_pos k))
      have hA_le : A ^ (k + 1) ≤ D ^ (k + 1) :=
        pow_le_pow_left₀ hA0 (le_add_of_nonneg_left (by positivity)) (k + 1)
      have hsum_le : D ^ (k + 1) + D ^ (k + 1) ≤ D ^ (k + 2) := by
        have hD2 : (2 : ℝ) ≤ D := by
          have : (1 : ℝ) ≤ max 1 (weightQuot M 1) := le_max_left _ _
          linarith
        calc D ^ (k + 1) + D ^ (k + 1) = 2 * D ^ (k + 1) := by ring
          _ ≤ D * D ^ (k + 1) := mul_le_mul_of_nonneg_right hD2 (pow_nonneg (by positivity) _)
          _ = D ^ (k + 2) := (pow_succ' D (k + 1)).symm
      linarith
  exact ⟨hnot, hnot_quot, hnot_diff, hnot_root⟩

/-- Implication `(vi) → (i)` of Theorem 3.1 for a log-convex weight sequence:
`IsLogConvexWeight N → IsMandelbrojtDiffClosed N → IsDiffStable N`. -/
private lemma isDiffStable_of_isLogConvexWeight_of_isMandelbrojt {N : ℕ → ℝ}
    (hN : IsLogConvexWeight N) (hmand : IsMandelbrojtDiffClosed N) :
    IsDiffStable N := by
  obtain ⟨C, hC1, hC⟩ := (isMandelbrojtDiffClosed_iff N).mp hmand
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  obtain ⟨ε, hε, hε_le⟩ := hN.exists_rpow_pos_lower
  let B : ℝ := max 1 (max ε⁻¹ (N 0)⁻¹)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  have hB_bound : ∀ k : ℕ, 1 ≤ B ^ (k + 1) * N k := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0
      rw [zero_add, pow_one, ← inv_le_iff_one_le_mul₀ (hN.pos 0)]
      exact (le_max_right _ _).trans (le_max_right _ _)
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hpow : ε ^ k ≤ N k := by
        calc ε ^ k = ε ^ (k : ℝ) := (Real.rpow_natCast ε k).symm
          _ ≤ ((N k) ^ ((k : ℝ)⁻¹)) ^ (k : ℝ) :=
              Real.rpow_le_rpow hε.le (hε_le k hk1) (Nat.cast_nonneg k)
          _ = N k := by
              rw [← Real.rpow_mul (hN.pos k).le, inv_mul_cancel₀ (Nat.cast_pos.mpr hk1).ne',
                Real.rpow_one]
      have h1 : 1 ≤ (ε⁻¹) ^ k * N k := by
        rw [inv_pow, inv_mul_eq_div, one_le_div (pow_pos hε k)]
        exact hpow
      calc (1 : ℝ) ≤ (ε⁻¹) ^ k * N k := h1
        _ ≤ B ^ k * N k := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (inv_pos.mpr hε).le ((le_max_left _ _).trans (le_max_right _ _)) k)
            (hN.pos k).le
        _ ≤ B ^ (k + 1) * N k := mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ hB1 (Nat.le_succ k)) (hN.pos k).le
  let D : ℝ := C ^ 5 * B
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC1) hB1
  refine (isDiffStable_iff N).mpr ⟨D, hD1, fun k ↦ ?_⟩
  have hq_le : weightQuot N (k + 1) ≤ D ^ (k + 1) := by
    have hpow_le : (weightQuot N (k + 1)) ^ (k + 1) ≤ (D ^ (k + 1)) ^ (k + 1) := by
      have hprod_ge : (weightQuot N (k + 1)) ^ (k + 1) ≤
          ∏ i ∈ Finset.Icc (k + 1) (2 * k + 1), weightQuot N i := by
        calc (weightQuot N (k + 1)) ^ (k + 1)
            = ∏ _i ∈ Finset.Icc (k + 1) (2 * k + 1), weightQuot N (k + 1) := by
              rw [Finset.prod_const, Nat.card_Icc, show 2 * k + 1 + 1 - (k + 1) = k + 1 by omega]
          _ ≤ ∏ i ∈ Finset.Icc (k + 1) (2 * k + 1), weightQuot N i :=
              Finset.prod_le_prod₀ (fun _ _ ↦ (hN.weightQuot_pos _).le) fun i hi ↦
                hN.weightQuot_mono (Nat.succ_pos k) (Finset.mem_Icc.mp hi).1
      rw [← hN.div_eq_prod_weightQuot (show k ≤ 2 * k + 1 by omega)] at hprod_ge
      have hdiv_le : N (2 * k + 1) / N k ≤ N (2 * k + 1) * B ^ (k + 1) := by
        rw [div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ (hN.pos (2 * k + 1)).le
        exact (inv_le_iff_one_le_mul₀ (hN.pos k)).mpr (hB_bound k)
      have hexp_le : (2 * k + 1) ^ 2 + 1 ≤ 5 * ((k + 1) * (k + 1)) := by nlinarith
      calc (weightQuot N (k + 1)) ^ (k + 1)
          ≤ N (2 * k + 1) * B ^ (k + 1) := hprod_ge.trans hdiv_le
        _ ≤ C ^ ((2 * k + 1) ^ 2 + 1) * B ^ (k + 1) :=
            mul_le_mul_of_nonneg_right (hC (2 * k + 1)) (pow_nonneg hB0 _)
        _ ≤ C ^ (5 * ((k + 1) * (k + 1))) * B ^ ((k + 1) * (k + 1)) :=
            mul_le_mul (pow_le_pow_right₀ hC1 hexp_le)
              (pow_le_pow_right₀ hB1 (by nlinarith)) (pow_nonneg hB0 _) (pow_nonneg hC0 _)
        _ = (D ^ (k + 1)) ^ (k + 1) := by
            simp only [D, mul_pow, ← pow_mul]
            ring
    exact (pow_le_pow_iff_left₀ (hN.weightQuot_pos (k + 1)).le
      (pow_nonneg (zero_le_one.trans hD1) _) (Nat.succ_ne_zero k)).mp hpow_le
  rwa [weightQuot_succ, div_le_iff₀ (hN.pos k)] at hq_le

private lemma isMandelbrojtDiffClosed_of_tendsto_log_div_sq {M : ℕ → ℝ}
    (hpos : IsPosWeightSeq M)
    (htend : Tendsto (fun p : ℕ ↦ Real.log (M p) / ((p : ℝ) ^ 2)) atTop (𝓝 0)) :
    IsMandelbrojtDiffClosed M := by
  have hpos' : ∀ j : ℕ, 0 < M j := (isPosWeightSeq_iff M).mp hpos
  obtain ⟨P, hP⟩ := eventually_atTop.mp
    (htend.eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)))
  let P' := max P 1
  let C₀ := (Finset.range P').sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ M
  let C := max (Real.exp 1) (max 1 C₀)
  have hC1 : 1 ≤ C := (le_max_left 1 C₀).trans (le_max_right _ _)
  refine (isMandelbrojtDiffClosed_iff M).mpr ⟨C, hC1, fun p ↦ ?_⟩
  by_cases hpP : P' ≤ p
  · have hp1 : 1 ≤ p := le_trans (le_max_right P 1) hpP
    have hp_pos : (0 : ℝ) < (p : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hp1)
    have hlog_le : Real.log (M p) ≤ (p : ℝ) ^ 2 := by
      have hlt := hP p (le_trans (le_max_left P 1) hpP)
      rw [div_lt_iff₀ hp_pos, one_mul] at hlt
      exact hlt.le
    calc M p = Real.exp (Real.log (M p)) := (Real.exp_log (hpos' p)).symm
      _ ≤ Real.exp ((p : ℝ) ^ 2) := Real.exp_le_exp.mpr hlog_le
      _ = Real.exp ((p ^ 2 : ℕ) : ℝ) := by norm_cast
      _ = (Real.exp 1) ^ (p ^ 2) := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ C ^ (p ^ 2) := pow_le_pow_left₀ (Real.exp_pos 1).le (le_max_left _ _) _
      _ ≤ C ^ (p ^ 2 + 1) := pow_le_pow_right₀ hC1 (Nat.le_succ _)
  · push Not at hpP
    have hle_C₀ : M p ≤ C₀ := Finset.le_sup' M (Finset.mem_range.mpr hpP)
    calc M p ≤ C := hle_C₀.trans ((le_max_right 1 C₀).trans (le_max_right _ _))
      _ = C ^ 1 := (pow_one C).symm
      _ ≤ C ^ (p ^ 2 + 1) := pow_le_pow_right₀ hC1 (by omega)

/-- Shared proof of `(e)` (`SatisfiesCounterexamplePropE M`) from `(a)`, `(b)`, `(c)`. -/
private lemma satisfiesCounterexamplePropE_of_props {M : ℕ → ℝ}
    (hM_pos : IsPosWeightSeq M) (hM_proper : IsProperWeight M)
    (hM_not_root : ¬ IsRootSeqDiffClosed M)
    (hlog_sq_tendsto : Tendsto (fun p : ℕ ↦ Real.log (M p) / ((p : ℝ) ^ 2)) atTop (𝓝 0)) :
    SatisfiesCounterexamplePropE M := by
  have hM_pos' : ∀ j : ℕ, 0 < M j := (isPosWeightSeq_iff M).mp hM_pos
  intro N hNpos heq
  have hNpos' : ∀ j : ℕ, 0 < N j := (isPosWeightSeq_iff N).mp hNpos
  obtain ⟨hdomMN, hdomNM⟩ := (weightEquiv_iff M N).mp heq
  obtain ⟨C₁, hC₁1, hC₁⟩ := (weightDom_iff M N).mp hdomMN
  obtain ⟨C₂, hC₂1, hC₂⟩ := (weightDom_iff N M).mp hdomNM
  let C : ℝ := max C₁ C₂
  have hC1 : 1 ≤ C := hC₁1.trans (le_max_left _ _)
  have hC0 : 0 < C := zero_lt_one.trans_le hC1
  have hMN_le : ∀ j : ℕ, M j ≤ C ^ (j + 1) * N j := fun j ↦
    (hC₁ j).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (zero_le_one.trans hC₁1) (le_max_left _ _) _) (hNpos' j).le)
  have hNM_le : ∀ j : ℕ, N j ≤ C ^ (j + 1) * M j := fun j ↦
    (hC₂ j).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (zero_le_one.trans hC₂1) (le_max_right _ _) _) (hM_pos' j).le)
  have hroot_bounds : ∀ j : ℕ, 1 ≤ j →
      (C ^ 2)⁻¹ * (M j) ^ ((j : ℝ)⁻¹) ≤ (N j) ^ ((j : ℝ)⁻¹) ∧
        (N j) ^ ((j : ℝ)⁻¹) ≤ C ^ 2 * (M j) ^ ((j : ℝ)⁻¹) := by
    intro j hj
    have hj0 : (j : ℝ) ≠ 0 := (Nat.cast_pos.mpr hj).ne'
    have hpow_step : C ^ (j + 1) ≤ (C ^ 2) ^ j := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hC1 (by omega)
    refine ⟨?_, ?_⟩
    · have h1 : M j ≤ (C ^ 2) ^ j * N j :=
        (hMN_le j).trans (mul_le_mul_of_nonneg_right hpow_step (hNpos' j).le)
      calc (C ^ 2)⁻¹ * (M j) ^ ((j : ℝ)⁻¹)
          ≤ (C ^ 2)⁻¹ * ((C ^ 2) ^ j * N j) ^ ((j : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (hM_pos' j).le h1 (by positivity)) (by positivity)
        _ = (C ^ 2)⁻¹ * (((C ^ 2) ^ j) ^ ((j : ℝ)⁻¹) * (N j) ^ ((j : ℝ)⁻¹)) := by
            rw [Real.mul_rpow (pow_nonneg (sq_nonneg C) _) (hNpos' j).le]
        _ = (N j) ^ ((j : ℝ)⁻¹) := by
            rw [← Real.rpow_natCast (C ^ 2) j, ← Real.rpow_mul (sq_nonneg C),
              mul_inv_cancel₀ hj0, Real.rpow_one, inv_mul_cancel_left₀ (pow_ne_zero 2 hC0.ne')]
    · have h2 : N j ≤ (C ^ 2) ^ j * M j :=
        (hNM_le j).trans (mul_le_mul_of_nonneg_right hpow_step (hM_pos' j).le)
      calc (N j) ^ ((j : ℝ)⁻¹)
          ≤ ((C ^ 2) ^ j * M j) ^ ((j : ℝ)⁻¹) :=
            Real.rpow_le_rpow (hNpos' j).le h2 (by positivity)
        _ = ((C ^ 2) ^ j) ^ ((j : ℝ)⁻¹) * (M j) ^ ((j : ℝ)⁻¹) :=
            Real.mul_rpow (pow_nonneg (sq_nonneg C) _) (hM_pos' j).le
        _ = C ^ 2 * (M j) ^ ((j : ℝ)⁻¹) := by
            rw [← Real.rpow_natCast (C ^ 2) j, ← Real.rpow_mul (sq_nonneg C),
              mul_inv_cancel₀ hj0, Real.rpow_one]
  have hN_proper : IsProperWeight N := by
    rw [isProperWeight_iff, tendsto_atTop_atTop]
    intro B
    obtain ⟨K, hK⟩ := tendsto_atTop_atTop.mp ((isProperWeight_iff M).mp hM_proper) (C ^ 2 * B)
    refine ⟨max K 1, fun j hj ↦ ?_⟩
    have hj1 : 1 ≤ j := le_trans (le_max_right K 1) hj
    calc B = (C ^ 2)⁻¹ * (C ^ 2 * B) := by
          rw [inv_mul_cancel_left₀ (pow_ne_zero 2 hC0.ne')]
      _ ≤ (C ^ 2)⁻¹ * (M j) ^ ((j : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left (hK j (le_trans (le_max_left K 1) hj)) (by positivity)
      _ ≤ (N j) ^ ((j : ℝ)⁻¹) := (hroot_bounds j hj1).1
  have hN_lim : lowerRootLim N = ⊤ := (lowerRootLim_eq_top_iff hNpos').mpr hN_proper
  have hN_not_root : ¬ IsRootSeqDiffClosed N := by
    intro hrootN
    obtain ⟨A, hA1, hA⟩ := (isRootSeqDiffClosed_iff N).mp hrootN
    refine hM_not_root ((isRootSeqDiffClosed_iff M).mpr ⟨C ^ 4 * A,
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC1) hA1, fun j hj ↦ ?_⟩)
    have hj1 : 1 ≤ j + 1 := Nat.succ_pos j
    have h1 : (M (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹) ≤
        C ^ 2 * (N (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹) := by
      have := (hroot_bounds (j + 1) hj1).1
      rwa [inv_mul_le_iff₀ (pow_pos hC0 2)] at this
    calc (M (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹)
        ≤ C ^ 2 * (N (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹) := h1
      _ ≤ C ^ 2 * (A * (N j) ^ ((j : ℝ)⁻¹)) :=
          mul_le_mul_of_nonneg_left (hA j hj) (sq_nonneg C)
      _ ≤ C ^ 2 * (A * (C ^ 2 * (M j) ^ ((j : ℝ)⁻¹))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hroot_bounds j hj).2 (zero_le_one.trans hA1)) (sq_nonneg C)
      _ = (C ^ 4 * A) * (M j) ^ ((j : ℝ)⁻¹) := by ring
  have hN_propB : SatisfiesCounterexamplePropB N :=
    satisfiesCounterexamplePropB_of_not_isRootSeqDiffClosed hNpos (by simp [hN_lim]) hN_not_root
  have hN_log_sq : Tendsto (fun p : ℕ ↦ Real.log (N p) / ((p : ℝ) ^ 2)) atTop (𝓝 0) := by
    have hshift : Tendsto (fun p : ℕ ↦ ((p + 1 : ℝ) * Real.log C) / ((p : ℝ) ^ 2)) atTop (𝓝 0) := by
      have heq_f : (fun p : ℕ ↦ ((p + 1 : ℝ) * Real.log C) / ((p : ℝ) ^ 2)) =ᶠ[atTop]
          (fun p : ℕ ↦ Real.log C * ((p : ℝ)⁻¹ + ((p : ℝ) ^ 2)⁻¹)) := by
        filter_upwards [eventually_ge_atTop 1] with p hp1
        have hp_ne : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp1).ne'
        field_simp [hp_ne]
      have h1 : Tendsto (fun p : ℕ ↦ (p : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun p : ℕ ↦ ((p : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega : 2 ≠ 0))).comp
          tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds.mul (h1.add h2)).congr' heq_f.symm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using hlog_sq_tendsto.sub hshift)
      (by simpa using hlog_sq_tendsto.add hshift) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with p hp1
      have hp_pos : (0 : ℝ) < (p : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hp1)
      have hlog1 : Real.log (M p) ≤ (p + 1 : ℝ) * Real.log C + Real.log (N p) := by
        calc Real.log (M p) ≤ Real.log (C ^ (p + 1) * N p) :=
              Real.log_le_log (hM_pos' p) (hMN_le p)
          _ = (p + 1 : ℝ) * Real.log C + Real.log (N p) := by
              rw [Real.log_mul (pow_ne_zero _ hC0.ne') (hNpos' p).ne', Real.log_pow]
              push_cast
              ring
      rw [← sub_div, div_le_div_iff_of_pos_right hp_pos]
      linarith
    · filter_upwards [eventually_ge_atTop 1] with p hp1
      have hp_pos : (0 : ℝ) < (p : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hp1)
      have hlog2 : Real.log (N p) ≤ Real.log (M p) + (p + 1 : ℝ) * Real.log C := by
        calc Real.log (N p) ≤ Real.log (C ^ (p + 1) * M p) :=
              Real.log_le_log (hNpos' p) (hNM_le p)
          _ = Real.log (M p) + (p + 1 : ℝ) * Real.log C := by
              rw [Real.log_mul (pow_ne_zero _ hC0.ne') (hM_pos' p).ne', Real.log_pow, add_comm]
              push_cast
              ring
      rw [← add_div, div_le_div_iff_of_pos_right hp_pos]
      linarith
  have hN_log_root :
      Tendsto (fun p : ℕ ↦ Real.log ((N p) ^ ((p : ℝ)⁻¹)) / (p : ℝ)) atTop (𝓝 0) :=
    hN_log_sq.congr' (by
      filter_upwards [eventually_ge_atTop 1] with p hp1
      have hp_ne : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp1).ne'
      rw [Real.log_rpow (hNpos' p), inv_mul_eq_div, div_div, sq])
  have hN_mand : IsMandelbrojtDiffClosed N :=
    isMandelbrojtDiffClosed_of_tendsto_log_div_sq hNpos hN_log_sq
  have hN_propC : SatisfiesCounterexamplePropC N := ⟨hN_mand, hN_log_sq, hN_log_root⟩
  have hN_nqa : IsNonQuasianalyticRoot N ↔ IsNonQuasianalyticRoot M := by
    have hterm : ∀ j : ℕ,
        (C ^ 2)⁻¹ * ((M (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹))⁻¹ ≤
          ((N (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹))⁻¹ ∧
        ((N (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹))⁻¹ ≤
          C ^ 2 * ((M (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹))⁻¹ := by
      intro j
      obtain ⟨hlo_j, hhi_j⟩ := hroot_bounds (j + 1) (Nat.succ_pos j)
      have hM_rpos : 0 < (M (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹) :=
        Real.rpow_pos_of_pos (hM_pos' (j + 1)) _
      have hN_rpos : 0 < (N (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹) :=
        Real.rpow_pos_of_pos (hNpos' (j + 1)) _
      refine ⟨?_, ?_⟩
      · have h1 := inv_anti₀ hN_rpos hhi_j
        rwa [mul_inv] at h1
      · have h2 := inv_anti₀ (mul_pos (inv_pos.mpr (pow_pos hC0 2)) hM_rpos) hlo_j
        rwa [mul_inv, inv_inv] at h2
    have hnn1 : ∀ j : ℕ, 0 ≤ (C ^ 2)⁻¹ * ((M (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹))⁻¹ := fun j ↦
      mul_nonneg (inv_nonneg.mpr (sq_nonneg C))
        (inv_nonneg.mpr (Real.rpow_nonneg (hM_pos' (j + 1)).le _))
    have hnn2 : ∀ j : ℕ, 0 ≤ ((N (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹))⁻¹ := fun j ↦
      inv_nonneg.mpr (Real.rpow_nonneg (hNpos' (j + 1)).le _)
    rw [isNonQuasianalyticRoot_iff, isNonQuasianalyticRoot_iff]
    refine ⟨fun hsum ↦ ?_, fun hsum ↦ ?_⟩
    · have h1 : Summable fun j : ℕ ↦ (C ^ 2)⁻¹ * ((M (j + 1)) ^ (((j + 1 : ℕ) : ℝ)⁻¹))⁻¹ :=
        Summable.of_nonneg_of_le hnn1 (fun j ↦ (hterm j).1) hsum
      have h2 := h1.mul_left (C ^ 2)
      refine h2.congr fun j ↦ ?_
      exact mul_inv_cancel_left₀ (pow_ne_zero 2 hC0.ne') _
    · exact Summable.of_nonneg_of_le hnn2 (fun j ↦ (hterm j).2) (hsum.mul_left (C ^ 2))
  have hN_not_lc : ¬ IsLogConvexWeight N := fun hlcN ↦
    hN_propB.1 (isDiffStable_of_isLogConvexWeight_of_isMandelbrojt hlcN hN_mand)
  have hN_not_inlc : ¬ InLCClass N := fun h ↦ hN_not_lc ((inLCClass_iff N).mp h).2.1
  exact ⟨hN_proper, hN_lim, hN_propB, hN_propC, hN_nqa, hN_not_lc, hN_not_inlc⟩

/-! ### Main block-power counterexample theorem (Proposition 4.2 `(a)–(c), (e)`) -/

/-- General properties `(a)`, `(b)`, `(c)`, and `(e)` of Proposition 4.2 (`Mcounterexample`)
for `M_p = exp(d_j)^p` (`a_j ≤ p ≤ a_{j+1} - 1`) under `IsCounterexampleParams`. -/
theorem blockPowerSeq_spec {c d a : ℕ → ℕ} (hp : IsCounterexampleParams c d a) :
    let b : ℕ → ℝ := fun j ↦ Real.exp (d j : ℝ)
    let M : ℕ → ℝ := blockPowerSeq a b
    SatisfiesCounterexamplePropA M ∧
      SatisfiesCounterexamplePropB M ∧
      SatisfiesCounterexamplePropC M ∧
      SatisfiesCounterexamplePropE M := by
  rcases hp with ⟨hc1, hd1, hc_incr, hd_incr, hc_tendsto, hd_gap, ha1, ha_gap, hdc_le⟩
  have ha_incr : ∀ j : ℕ, 1 ≤ j → a j < a (j + 1) := fun j hj ↦ by
    have := ha_gap j hj
    omega
  intro b M
  have hb_pos : ∀ j : ℕ, 0 < b j := fun j ↦ Real.exp_pos _
  have hb_nonneg : ∀ j : ℕ, 1 ≤ j → 0 ≤ b j := fun j _ ↦ (hb_pos j).le
  have hb_strictMono : StrictMonoOn b (Ici 1) := fun i hi j hj hij ↦
    Real.exp_lt_exp.mpr (Nat.cast_lt.mpr (strictMonoOn_of_succ_lt hd_incr hi hj hij))
  have hb_mono : MonotoneOn b (Ici 1) := hb_strictMono.monotoneOn
  -- Part (a)
  have hM_pos' : ∀ p : ℕ, 0 < M p := fun p ↦ by
    dsimp only [M]
    rcases Nat.eq_zero_or_pos p with rfl | hp1
    · rw [blockPowerSeq_zero]; exact zero_lt_one
    · rw [blockPowerSeq_of_pos hp1]; exact pow_pos (hb_pos _) p
  have hM_pos : IsPosWeightSeq M := (isPosWeightSeq_iff M).mpr hM_pos'
  have hM_norm : IsNormalizedWeight M := (isNormalizedWeight_iff M).mpr ⟨blockPowerSeq_zero a b, by
    dsimp only [M]
    rw [blockPowerSeq_zero, blockPowerSeq_of_pos le_rfl,
      blockIndex_eq_of_mem ha1 ha_incr le_rfl (by omega)
        (by simpa only [ha1] using ha_incr 1 le_rfl),
      pow_one]
    exact Real.one_le_exp (Nat.cast_nonneg _)⟩
  have hM_root_mono : MonotoneOn (fun p : ℕ ↦ (M p) ^ ((p : ℝ)⁻¹)) (Ici 1) := by
    intro p hp q hq hpq
    dsimp only [M]
    rw [blockPowerSeq_rpow ha1 hb_nonneg hp, blockPowerSeq_rpow ha1 hb_nonneg hq]
    exact hb_mono (mem_Ici.mpr (one_le_blockIndex ha1 hp)) (mem_Ici.mpr (one_le_blockIndex ha1 hq))
      (blockIndex_mono ha1 ha_incr hp hpq)
  have hd_tendsto : Tendsto (fun j : ℕ ↦ (d j : ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp ?_
    rw [tendsto_atTop_atTop]
    intro K
    refine ⟨max K 1, fun j hj ↦ le_trans (le_max_left K 1) ?_⟩
    exact hj.trans (le_of_strictMono_Ici hd1 hd_incr (le_trans (le_max_right K 1) hj))
  have hM_proper : IsProperWeight M := by
    rw [isProperWeight_iff]
    have hcomp : Tendsto (fun p : ℕ ↦ b (blockIndex a p)) atTop atTop :=
      (Real.tendsto_exp_atTop.comp hd_tendsto).comp (tendsto_blockIndex_atTop ha1 ha_incr)
    exact hcomp.congr' (by
      filter_upwards [eventually_ge_atTop 1] with p hp
      dsimp only [M]
      exact (blockPowerSeq_rpow ha1 hb_nonneg hp).symm)
  have hM_lim : lowerRootLim M = ⊤ := (lowerRootLim_eq_top_iff hM_pos').mpr hM_proper
  have hM_not_lc : ¬ IsLogConvexWeight M := by
    intro hlc
    have ha1_lt_a2 : a 1 < a 2 := by simpa using ha_incr 1 le_rfl
    have ha2_gt : 2 < a 2 := by
      have hgap1 := ha_gap 1 le_rfl
      change a 1 + 1 < a 2 at hgap1
      omega
    have ha2_1 : 1 ≤ a 2 := by omega
    have hprev_idx : blockIndex a (a 2 - 1) = 1 :=
      blockIndex_eq_of_mem ha1 ha_incr le_rfl (by omega) (by change a 2 - 1 < a 2; omega)
    have hcur_idx : blockIndex a (a 2) = 2 :=
      blockIndex_eq_of_mem ha1 ha_incr (by omega) le_rfl (ha_incr 2 (by omega))
    have hnext_idx : blockIndex a (a 2 + 1) = 2 :=
      blockIndex_eq_of_mem ha1 ha_incr (by omega) (by omega) (ha_gap 2 (by omega))
    have hprev_val : M (a 2 - 1) = b 1 ^ (a 2 - 1) := by
      dsimp only [M]; rw [blockPowerSeq_of_pos (by omega), hprev_idx]
    have hcur_val : M (a 2) = b 2 ^ (a 2) := by
      dsimp only [M]; rw [blockPowerSeq_of_pos ha2_1, hcur_idx]
    have hnext_val : M (a 2 + 1) = b 2 ^ (a 2 + 1) := by
      dsimp only [M]; rw [blockPowerSeq_of_pos (by omega), hnext_idx]
    have hconv := hlc.logConvex ha2_1
    rw [hprev_val, hcur_val, hnext_val] at hconv
    have hb1_lt_b2 : b 1 < b 2 :=
      hb_strictMono (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by omega)) (by omega)
    have hpow_lt : b 1 ^ (a 2 - 1) < b 2 ^ (a 2 - 1) :=
      pow_lt_pow_left₀ hb1_lt_b2 (hb_nonneg 1 le_rfl) (by omega)
    have hmul_lt : b 1 ^ (a 2 - 1) * b 2 ^ (a 2 + 1) < b 2 ^ (a 2 - 1) * b 2 ^ (a 2 + 1) :=
      mul_lt_mul_of_pos_right hpow_lt (pow_pos (hb_pos 2) _)
    have heq_pow : b 2 ^ (a 2 - 1) * b 2 ^ (a 2 + 1) = (b 2 ^ (a 2)) ^ 2 := by
      rw [← pow_add, ← pow_mul, show a 2 - 1 + (a 2 + 1) = a 2 * 2 by omega]
    linarith
  have hM_not_inlc : ¬ InLCClass M := fun h ↦ hM_not_lc ((inLCClass_iff M).mp h).2.1
  have hpropA : SatisfiesCounterexamplePropA M :=
    ⟨hM_pos, hM_norm, hM_root_mono, hM_proper, hM_lim, hM_not_lc, hM_not_inlc⟩
  -- Part (b)
  have hM_not_root : ¬ IsRootSeqDiffClosed M := by
    intro hroot
    obtain ⟨A, hA1, hA⟩ := (isRootSeqDiffClosed_iff M).mp hroot
    obtain ⟨j, hj1, hj_gap⟩ := hd_gap (Real.log A + 1)
    let p := a (j + 1) - 1
    have hp_gt : a j < a (j + 1) - 1 := by
      have := ha_gap j hj1
      omega
    have hp1 : 1 ≤ p := le_trans (by omega : 1 ≤ a 1)
      (le_trans (monotoneOn_of_succ_lt ha_incr (mem_Ici.mpr le_rfl) (mem_Ici.mpr hj1) hj1)
        (le_of_lt hp_gt))
    have hp_succ : p + 1 = a (j + 1) := by
      have := ha_incr j hj1
      omega
    have hidx_p : blockIndex a p = j :=
      blockIndex_eq_of_mem ha1 ha_incr hj1 (le_of_lt hp_gt) (by omega)
    have hidx_succ : blockIndex a (p + 1) = j + 1 :=
      blockIndex_eq_of_mem ha1 ha_incr (by omega) (by omega)
        (by rw [hp_succ]; exact ha_incr (j + 1) (by omega))
    have hineq := hA p hp1
    dsimp only [M] at hineq
    rw [blockPowerSeq_rpow ha1 hb_nonneg hp1, blockPowerSeq_rpow ha1 hb_nonneg (by omega),
      hidx_p, hidx_succ] at hineq
    have hA_pos : 0 < A := zero_lt_one.trans_le hA1
    have hexp_le : Real.exp ((d (j + 1) : ℝ) - (d j : ℝ)) ≤ A := by
      rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos _)]
      exact hineq
    have hexp_gt : A < Real.exp ((d (j + 1) : ℝ) - (d j : ℝ)) := by
      calc A = A * 1 := (mul_one A).symm
        _ < A * Real.exp 1 := mul_lt_mul_of_pos_left (Real.one_lt_exp_iff.mpr zero_lt_one) hA_pos
        _ = Real.exp (Real.log A + 1) := by
            rw [Real.exp_add, Real.exp_log hA_pos]
        _ ≤ Real.exp ((d (j + 1) : ℝ) - (d j : ℝ)) := Real.exp_le_exp.mpr hj_gap
    linarith
  have hpropB : SatisfiesCounterexamplePropB M :=
    satisfiesCounterexamplePropB_of_not_isRootSeqDiffClosed hM_pos (by simp [hM_lim]) hM_not_root
  -- Part (c)
  have hlog_root_eq : ∀ p : ℕ, 1 ≤ p →
      Real.log ((M p) ^ ((p : ℝ)⁻¹)) / (p : ℝ) = Real.log (M p) / ((p : ℝ) ^ 2) := by
    intro p hp1
    have hp_ne : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp1).ne'
    rw [Real.log_rpow (hM_pos' p), inv_mul_eq_div, div_div, sq]
  have hlog_sq_tendsto : Tendsto (fun p : ℕ ↦ Real.log (M p) / ((p : ℝ) ^ 2)) atTop (𝓝 0) := by
    have hinv_c : Tendsto (fun p : ℕ ↦ ((c (blockIndex a p) : ℝ))⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp
        (hc_tendsto.comp (tendsto_blockIndex_atTop ha1 ha_incr))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_c ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with p hp1
      refine div_nonneg (Real.log_nonneg ?_) (sq_nonneg _)
      dsimp only [M]
      rw [blockPowerSeq_of_pos hp1]
      exact one_le_pow₀ (Real.one_le_exp (Nat.cast_nonneg _))
    · filter_upwards [eventually_ge_atTop 1] with p hp1
      rw [← hlog_root_eq p hp1]
      dsimp only [M]
      rw [blockPowerSeq_rpow ha1 hb_nonneg hp1]
      dsimp only [b]
      rw [Real.log_exp]
      set j := blockIndex a p
      have hj1 : 1 ≤ j := one_le_blockIndex ha1 hp1
      have hprod_le : (d j : ℝ) * (c j : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (hdc_le j hj1).trans (a_blockIndex_le ha1 hp1)
      have hc_pos : (0 : ℝ) < (c j : ℝ) := by
        have hcj1 : 1 ≤ c j := by
          have := monotoneOn_of_succ_lt hc_incr (mem_Ici.mpr le_rfl) (mem_Ici.mpr hj1) hj1
          omega
        exact Nat.cast_pos.mpr hcj1
      rw [div_le_iff₀ (Nat.cast_pos.mpr hp1), inv_mul_eq_div, le_div_iff₀ hc_pos]
      exact hprod_le
  have hlog_root_tendsto :
      Tendsto (fun p : ℕ ↦ Real.log ((M p) ^ ((p : ℝ)⁻¹)) / (p : ℝ)) atTop (𝓝 0) :=
    hlog_sq_tendsto.congr' (by
      filter_upwards [eventually_ge_atTop 1] with p hp1
      exact (hlog_root_eq p hp1).symm)
  have hM_mand : IsMandelbrojtDiffClosed M :=
    isMandelbrojtDiffClosed_of_tendsto_log_div_sq hM_pos hlog_sq_tendsto
  have hpropC : SatisfiesCounterexamplePropC M :=
    ⟨hM_mand, hlog_sq_tendsto, hlog_root_tendsto⟩
  -- Part (e)
  have hpropE : SatisfiesCounterexamplePropE M :=
    satisfiesCounterexamplePropE_of_props hM_pos hM_proper hM_not_root hlog_sq_tendsto
  exact ⟨hpropA, hpropB, hpropC, hpropE⟩

/-! ### Explicit non-quasianalytic and quasianalytic witnesses (Proposition 4.2) -/

/-- Auxiliary sequence `d_j` for the quasianalytic counterexample (`d_1 = 1` and
`d_{j+1} = max (j + d_j) (⌈exp(d_j)⌉ + d_j + 1)` for `j ≥ 1`). -/
noncomputable def qaAuxSeq : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => max (n + 1 + qaAuxSeq (n + 1))
      (Nat.ceil (Real.exp (qaAuxSeq (n + 1) : ℝ)) + qaAuxSeq (n + 1) + 1)

/-- Explicit non-quasianalytic counterexample sequence with `c_j = j`, `d_j = j!`, and
`a_j = j · j!` (`j ≥ 1`). -/
noncomputable def nqaCounterexampleSeq : ℕ → ℝ :=
  blockPowerSeq (fun j ↦ j * j.factorial) (fun j ↦ Real.exp (j.factorial : ℝ))

/-- Explicit quasianalytic counterexample sequence with `c_j = j`, `d_j = qaAuxSeq j`, and
`a_j = j · d_j` (`j ≥ 1`). -/
noncomputable def qaCounterexampleSeq : ℕ → ℝ :=
  blockPowerSeq (fun j ↦ j * qaAuxSeq j) (fun j ↦ Real.exp (qaAuxSeq j : ℝ))

private lemma nqaParams_valid :
    IsCounterexampleParams (fun j ↦ j) (fun j ↦ j.factorial) (fun j ↦ j * j.factorial) := by
  refine ⟨rfl, rfl, fun j _ ↦ Nat.lt_succ_self j, fun j hj ↦ ?_, tendsto_id, fun B ↦ ?_, rfl,
    fun j hj ↦ ?_, fun j _ ↦ by rw [mul_comm]⟩
  · dsimp only
    rw [Nat.factorial_succ]
    have hfac_pos : 0 < j.factorial := Nat.factorial_pos j
    nlinarith
  · let j := max 1 (Nat.ceil B)
    refine ⟨j, le_max_left 1 (Nat.ceil B), ?_⟩
    have hj1 : 1 ≤ j := le_max_left 1 (Nat.ceil B)
    have hB_le : B ≤ (j : ℝ) := (Nat.le_ceil B).trans (Nat.cast_le.mpr (le_max_right _ _))
    have hdiff_nat : j ≤ (j + 1).factorial - j.factorial := by
      rw [Nat.factorial_succ]
      have hfac1 : 1 ≤ j.factorial := Nat.succ_le_of_lt (Nat.factorial_pos j)
      have : (j + 1) * j.factorial - j.factorial = j * j.factorial := by
        rw [add_mul, one_mul, Nat.add_sub_cancel]
      rw [this]
      nlinarith
    calc B ≤ (j : ℝ) := hB_le
      _ ≤ (((j + 1).factorial - j.factorial : ℕ) : ℝ) := Nat.cast_le.mpr hdiff_nat
      _ = ((j + 1).factorial : ℝ) - (j.factorial : ℝ) :=
          Nat.cast_sub (Nat.factorial_le (Nat.le_succ j))
  · dsimp only
    rw [Nat.factorial_succ]
    have hfac1 : 1 ≤ j.factorial := Nat.succ_le_of_lt (Nat.factorial_pos j)
    have hmul_eq : (j + 1) * ((j + 1) * j.factorial) = (j ^ 2 + 2 * j + 1) * j.factorial := by ring
    nlinarith

private lemma qaParams_valid :
    IsCounterexampleParams (fun j ↦ j) qaAuxSeq (fun j ↦ j * qaAuxSeq j) := by
  have hd_succ_ge : ∀ j : ℕ, 1 ≤ j →
      j + qaAuxSeq j ≤ qaAuxSeq (j + 1) ∧
        Nat.ceil (Real.exp (qaAuxSeq j : ℝ)) + qaAuxSeq j + 1 ≤ qaAuxSeq (j + 1) := by
    intro j hj
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, (Nat.succ_pred_eq_of_pos hj).symm⟩
    simp only [qaAuxSeq]
    exact ⟨le_max_left _ _, le_max_right _ _⟩
  refine ⟨rfl, rfl, fun j _ ↦ Nat.lt_succ_self j, fun j hj ↦ ?_, tendsto_id, fun B ↦ ?_, rfl,
    fun j hj ↦ ?_, fun j _ ↦ by rw [mul_comm]⟩
  · have h1 := (hd_succ_ge j hj).1
    omega
  · let j := max 1 (Nat.ceil B)
    have hj1 : 1 ≤ j := le_max_left 1 (Nat.ceil B)
    refine ⟨j, hj1, ?_⟩
    have hB_le : B ≤ (j : ℝ) := (Nat.le_ceil B).trans (Nat.cast_le.mpr (le_max_right _ _))
    have h1 := (hd_succ_ge j hj1).1
    have hsub : j ≤ qaAuxSeq (j + 1) - qaAuxSeq j := by omega
    calc B ≤ (j : ℝ) := hB_le
      _ ≤ ((qaAuxSeq (j + 1) - qaAuxSeq j : ℕ) : ℝ) := Nat.cast_le.mpr hsub
      _ = (qaAuxSeq (j + 1) : ℝ) - (qaAuxSeq j : ℝ) := Nat.cast_sub (by omega)
  · dsimp only
    have h1 := (hd_succ_ge j hj).1
    have hd_j1 : 1 ≤ qaAuxSeq j :=
      hj.trans (le_of_strictMono_Ici (f := qaAuxSeq) rfl
        (fun k hk ↦ by have := (hd_succ_ge k hk).1; omega) hj)
    nlinarith

private lemma fourth_pow_div_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 4 / 256 ≤ Real.exp x := by
  have h1 : x / 4 ≤ Real.exp (x / 4) := by linarith [Real.add_one_le_exp (x / 4)]
  have h2 : (x / 4) ^ 4 ≤ (Real.exp (x / 4)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) h1 4
  rw [← Real.exp_nat_mul] at h2
  have h4 : (4 : ℕ) * (x / 4) = x := by push_cast; ring
  rw [h4] at h2
  linarith [show (x / 4) ^ 4 = x ^ 4 / 256 by ring]

private lemma factorial_large_bounds {j : ℕ} (hj : 6 ≤ j) :
    256 ≤ j.factorial ∧ 2 ^ j ≤ j.factorial ∧ j ^ 2 + j + 1 ≤ j.factorial := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rcases ih with ⟨h1, h2, h3⟩
    rw [Nat.factorial_succ]
    have hm1 : 7 ≤ m + 1 := by omega
    refine ⟨by nlinarith, ?_, ?_⟩
    · calc 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        _ ≤ (m + 1) * m.factorial := Nat.mul_le_mul (by omega) h2
    · nlinarith

private lemma isNonQuasianalyticRoot_nqaCounterexampleSeq_rpow {α : ℝ} (hα : 0 < α) :
    IsNonQuasianalyticRoot (fun p : ℕ ↦ (nqaCounterexampleSeq p) ^ α) := by
  let a : ℕ → ℕ := fun j ↦ j * j.factorial
  let Mα : ℕ → ℝ := fun p ↦ (nqaCounterexampleSeq p) ^ α
  have ha1 : a 1 = 1 := rfl
  have ha_incr : ∀ j : ℕ, 1 ≤ j → a j < a (j + 1) := fun j hj ↦ by
    have hgap : (fun j ↦ j * j.factorial) j + 1 < (fun j ↦ j * j.factorial) (j + 1) :=
      nqaParams_valid.2.2.2.2.2.2.2.1 j hj
    dsimp only [a] at hgap ⊢
    omega
  have hM_pos : ∀ p : ℕ, 0 < nqaCounterexampleSeq p := fun p ↦ by
    rcases Nat.eq_zero_or_pos p with rfl | hp1
    · rw [nqaCounterexampleSeq, blockPowerSeq_zero]; exact zero_lt_one
    · rw [nqaCounterexampleSeq, blockPowerSeq_of_pos hp1]; exact pow_pos (Real.exp_pos _) p
  have hMα_rpow : ∀ p : ℕ, 1 ≤ p →
      ((Mα p) ^ ((p : ℝ)⁻¹))⁻¹ = (Real.exp (α * ((blockIndex a p).factorial : ℝ)))⁻¹ := by
    intro p hp1
    dsimp only [Mα]
    rw [← Real.rpow_mul (hM_pos p).le, mul_comm α, Real.rpow_mul (hM_pos p).le]
    dsimp only [nqaCounterexampleSeq]
    rw [blockPowerSeq_rpow ha1 (fun j _ ↦ (Real.exp_pos _).le) hp1,
      ← Real.exp_mul, mul_comm _ α]
  have hblock_tail : ∀ j : ℕ, 6 ≤ j →
      ((a (j + 1) - a j : ℕ) : ℝ) * (Real.exp (α * (j.factorial : ℝ)))⁻¹ ≤
        (α ^ 4)⁻¹ * (1 / 2 : ℝ) ^ j := by
    intro j hj
    obtain ⟨hf1, hf2, hf3⟩ := factorial_large_bounds hj
    have hdiff_nat : a (j + 1) - a j = (j ^ 2 + j + 1) * j.factorial := by
      dsimp only [a]
      rw [Nat.factorial_succ]
      have : (j + 1) * ((j + 1) * j.factorial) =
          (j ^ 2 + j + 1) * j.factorial + j * j.factorial := by
        ring
      rw [this, Nat.add_sub_cancel]
    have hnat_bound : 256 * 2 ^ j * ((a (j + 1) - a j : ℕ)) ≤ j.factorial ^ 4 := by
      rw [hdiff_nat]
      calc 256 * 2 ^ j * ((j ^ 2 + j + 1) * j.factorial)
          ≤ j.factorial * j.factorial * (j.factorial * j.factorial) := by
            refine Nat.mul_le_mul (Nat.mul_le_mul hf1 hf2) (Nat.mul_le_mul hf3 le_rfl)
        _ = j.factorial ^ 4 := by ring
    have hexp_ge : (α ^ 4 / 256) * (j.factorial : ℝ) ^ 4 ≤ Real.exp (α * (j.factorial : ℝ)) := by
      have h4 := fourth_pow_div_le_exp (mul_nonneg hα.le (Nat.cast_nonneg j.factorial))
      calc (α ^ 4 / 256) * (j.factorial : ℝ) ^ 4 = (α * (j.factorial : ℝ)) ^ 4 / 256 := by ring
        _ ≤ Real.exp (α * (j.factorial : ℝ)) := h4
    have hexp_pos : 0 < Real.exp (α * (j.factorial : ℝ)) := Real.exp_pos _
    have hα4_pos : 0 < α ^ 4 := pow_pos hα 4
    have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos (by norm_num) j
    have hreal_bound : (256 : ℝ) * (2 : ℝ) ^ j * ((a (j + 1) - a j : ℕ) : ℝ) ≤
        (j.factorial : ℝ) ^ 4 := by exact_mod_cast hnat_bound
    have hprod_le : ((a (j + 1) - a j : ℕ) : ℝ) * (α ^ 4 * (2 : ℝ) ^ j) ≤
        Real.exp (α * (j.factorial : ℝ)) := by
      calc ((a (j + 1) - a j : ℕ) : ℝ) * (α ^ 4 * (2 : ℝ) ^ j)
          = α ^ 4 * ((2 : ℝ) ^ j * ((a (j + 1) - a j : ℕ) : ℝ)) := by ring
        _ ≤ α ^ 4 * ((j.factorial : ℝ) ^ 4 / 256) :=
            mul_le_mul_of_nonneg_left (by linarith) hα4_pos.le
        _ = (α ^ 4 / 256) * (j.factorial : ℝ) ^ 4 := by ring
        _ ≤ Real.exp (α * (j.factorial : ℝ)) := hexp_ge
    have hmul := mul_le_mul_of_nonneg_right hprod_le
      (mul_nonneg (inv_nonneg.mpr hexp_pos.le) (inv_nonneg.mpr (mul_pos hα4_pos h2pow_pos).le))
    have hlhs : ((a (j + 1) - a j : ℕ) : ℝ) * (α ^ 4 * (2 : ℝ) ^ j) *
        ((Real.exp (α * (j.factorial : ℝ)))⁻¹ * (α ^ 4 * (2 : ℝ) ^ j)⁻¹) =
        ((a (j + 1) - a j : ℕ) : ℝ) * (Real.exp (α * (j.factorial : ℝ)))⁻¹ := by
      have hne : α ^ 4 * (2 : ℝ) ^ j ≠ 0 := (mul_pos hα4_pos h2pow_pos).ne'
      calc ((a (j + 1) - a j : ℕ) : ℝ) * (α ^ 4 * (2 : ℝ) ^ j) *
            ((Real.exp (α * (j.factorial : ℝ)))⁻¹ * (α ^ 4 * (2 : ℝ) ^ j)⁻¹)
          = ((a (j + 1) - a j : ℕ) : ℝ) * (Real.exp (α * (j.factorial : ℝ)))⁻¹ *
              ((α ^ 4 * (2 : ℝ) ^ j) * (α ^ 4 * (2 : ℝ) ^ j)⁻¹) := by ring
        _ = ((a (j + 1) - a j : ℕ) : ℝ) * (Real.exp (α * (j.factorial : ℝ)))⁻¹ := by
            rw [mul_inv_cancel₀ hne, mul_one]
    have hrhs : Real.exp (α * (j.factorial : ℝ)) *
        ((Real.exp (α * (j.factorial : ℝ)))⁻¹ * (α ^ 4 * (2 : ℝ) ^ j)⁻¹) =
        (α ^ 4)⁻¹ * (1 / 2 : ℝ) ^ j := by
      rw [← mul_assoc, mul_inv_cancel₀ hexp_pos.ne', one_mul, mul_inv, one_div, inv_pow]
    rwa [hlhs, hrhs] at hmul
  let C₀ : ℝ := ∑ j ∈ Finset.Icc 1 5,
    ((a (j + 1) - a j : ℕ) : ℝ) * (Real.exp (α * (j.factorial : ℝ)))⁻¹
  rw [isNonQuasianalyticRoot_iff]
  refine summable_of_sum_range_le (c := C₀ + (α ^ 4)⁻¹ * 2)
    (fun p ↦ inv_nonneg.mpr (Real.rpow_nonneg (Real.rpow_nonneg (hM_pos (p + 1)).le _) _))
    fun N ↦ ?_
  let K := max N 6
  have hN_le : N ≤ a (K + 1) - 1 := by
    have hK_le : K + 1 ≤ a (K + 1) := le_of_strictMono_Ici ha1 ha_incr (by omega)
    omega
  have hrange_eq : ∑ p ∈ Finset.range N, ((Mα (p + 1)) ^ (((p + 1 : ℕ) : ℝ)⁻¹))⁻¹ =
      ∑ q ∈ Finset.Icc 1 N, ((Mα q) ^ ((q : ℝ)⁻¹))⁻¹ := by
    rw [Finset.range_eq_Ico]
    have hshift : ∑ p ∈ Finset.Ico 0 N, ((Mα (p + 1)) ^ (((p + 1 : ℕ) : ℝ)⁻¹))⁻¹ =
        ∑ q ∈ Finset.Ico 1 (N + 1), ((Mα q) ^ ((q : ℝ)⁻¹))⁻¹ := by
      refine Finset.sum_nbij (fun p ↦ p + 1) ?_ ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_Ico] at hp ⊢; omega
      · intro p₁ _ p₂ _ h; exact Nat.succ.inj h
      · intro q hq
        obtain ⟨hq1, hq2⟩ := Finset.mem_Ico.mp hq
        exact ⟨q - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Nat.sub_add_cancel hq1⟩
      · intro p _; rfl
    rw [hshift]
    congr 1
  have hsum_le_Icc : ∑ q ∈ Finset.Icc 1 N, ((Mα q) ^ ((q : ℝ)⁻¹))⁻¹ ≤
      ∑ q ∈ Finset.Icc 1 (a (K + 1) - 1), ((Mα q) ^ ((q : ℝ)⁻¹))⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hN_le)
      (fun _ _ _ ↦ inv_nonneg.mpr (Real.rpow_nonneg (Real.rpow_nonneg (hM_pos _).le _) _))
  have hIcc_eq : ∑ q ∈ Finset.Icc 1 (a (K + 1) - 1), ((Mα q) ^ ((q : ℝ)⁻¹))⁻¹ =
      ∑ j ∈ Finset.Icc 1 K, ((a (j + 1) - a j : ℕ) : ℝ) * (Real.exp (α * (j.factorial : ℝ)))⁻¹ := by
    have hcongr : ∑ q ∈ Finset.Icc 1 (a (K + 1) - 1), ((Mα q) ^ ((q : ℝ)⁻¹))⁻¹ =
        ∑ q ∈ Finset.Icc 1 (a (K + 1) - 1),
          ((blockPowerSeq a (fun j ↦ Real.exp (α * (j.factorial : ℝ))) q) ^ ((q : ℝ)⁻¹))⁻¹ := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      rw [hMα_rpow q hq1, blockPowerSeq_rpow ha1 (fun j _ ↦ (Real.exp_pos _).le) hq1]
    rw [hcongr, blockPowerSeq_sum_Icc_a ha1 ha_incr (fun j _ ↦ (Real.exp_pos _).le) K]
  have hsplit_K : Finset.Icc 1 K = Finset.Icc 1 5 ∪ Finset.Icc 6 K := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_union]
    have : 6 ≤ K := le_max_right N 6
    omega
  have hdisj_K : Disjoint (Finset.Icc 1 5) (Finset.Icc 6 K) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_Icc] at h1 h2
    omega
  have htail_le : ∑ j ∈ Finset.Icc 6 K,
      ((a (j + 1) - a j : ℕ) : ℝ) * (Real.exp (α * (j.factorial : ℝ)))⁻¹ ≤ (α ^ 4)⁻¹ * 2 := by
    calc ∑ j ∈ Finset.Icc 6 K,
          ((a (j + 1) - a j : ℕ) : ℝ) * (Real.exp (α * (j.factorial : ℝ)))⁻¹
        ≤ ∑ j ∈ Finset.Icc 6 K, (α ^ 4)⁻¹ * (1 / 2 : ℝ) ^ j :=
          Finset.sum_le_sum fun j hj ↦ hblock_tail j (Finset.mem_Icc.mp hj).1
      _ = (α ^ 4)⁻¹ * ∑ j ∈ Finset.Icc 6 K, (1 / 2 : ℝ) ^ j := (Finset.mul_sum _ _ _).symm
      _ ≤ (α ^ 4)⁻¹ * ∑ j ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ j := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun _ _ _ ↦ by positivity)
          simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢
          omega
      _ ≤ (α ^ 4)⁻¹ * 2 :=
          mul_le_mul_of_nonneg_left (sum_geometric_two_le (K + 1)) (by positivity)
  rw [hrange_eq]
  calc ∑ q ∈ Finset.Icc 1 N, ((Mα q) ^ ((q : ℝ)⁻¹))⁻¹
      ≤ ∑ j ∈ Finset.Icc 1 K,
          ((a (j + 1) - a j : ℕ) : ℝ) * (Real.exp (α * (j.factorial : ℝ)))⁻¹ :=
        hsum_le_Icc.trans_eq hIcc_eq
    _ = C₀ + ∑ j ∈ Finset.Icc 6 K,
          ((a (j + 1) - a j : ℕ) : ℝ) * (Real.exp (α * (j.factorial : ℝ)))⁻¹ := by
        rw [hsplit_K, Finset.sum_union hdisj_K]
    _ ≤ C₀ + (α ^ 4)⁻¹ * 2 := add_le_add_right htail_le C₀

/-- Verification of `(a)–(e)` for the explicit non-quasianalytic counterexample
`nqaCounterexampleSeq` (`c_j = j`, `d_j = j!`, `a_j = j · j!`). -/
theorem nqaCounterexample_spec :
    SatisfiesCounterexamplePropA nqaCounterexampleSeq ∧
      SatisfiesCounterexamplePropB nqaCounterexampleSeq ∧
      SatisfiesCounterexamplePropC nqaCounterexampleSeq ∧
      IsNonQuasianalyticRoot nqaCounterexampleSeq ∧
      SatisfiesCounterexamplePropE nqaCounterexampleSeq := by
  obtain ⟨hA, hB, hC, hE⟩ := blockPowerSeq_spec nqaParams_valid
  refine ⟨hA, hB, hC, ?_, hE⟩
  have hsum := isNonQuasianalyticRoot_nqaCounterexampleSeq_rpow zero_lt_one
  simpa only [Real.rpow_one] using hsum

/-- Verification of `(a)–(e)` for the explicit quasianalytic counterexample
`qaCounterexampleSeq` (`c_j = j`, `d_j = qaAuxSeq j`, `a_j = j · d_j`). -/
theorem qaCounterexample_spec :
    SatisfiesCounterexamplePropA qaCounterexampleSeq ∧
      SatisfiesCounterexamplePropB qaCounterexampleSeq ∧
      SatisfiesCounterexamplePropC qaCounterexampleSeq ∧
      IsQuasianalyticRoot qaCounterexampleSeq ∧
      SatisfiesCounterexamplePropE qaCounterexampleSeq := by
  obtain ⟨hA, hB, hC, hE⟩ := blockPowerSeq_spec qaParams_valid
  refine ⟨hA, hB, hC, ?_, hE⟩
  rw [isQuasianalyticRoot_iff, isNonQuasianalyticRoot_iff]
  intro hsum
  let d := qaAuxSeq
  let a : ℕ → ℕ := fun j ↦ j * d j
  have ha1 : a 1 = 1 := rfl
  have ha_incr : ∀ j : ℕ, 1 ≤ j → a j < a (j + 1) := fun j hj ↦ by
    have hgap : (fun j ↦ j * qaAuxSeq j) j + 1 < (fun j ↦ j * qaAuxSeq j) (j + 1) :=
      qaParams_valid.2.2.2.2.2.2.2.1 j hj
    dsimp only [a, d] at hgap ⊢
    omega
  have hd_ceil : ∀ j : ℕ, 1 ≤ j →
      Nat.ceil (Real.exp (d j : ℝ)) + d j + 1 ≤ d (j + 1) := by
    intro j hj
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, (Nat.succ_pred_eq_of_pos hj).symm⟩
    simp only [d, qaAuxSeq]
    exact le_max_right _ _
  have hblock_ge_one : ∀ j : ℕ, 1 ≤ j →
      (1 : ℝ) ≤ ((a (j + 1) - a j : ℕ) : ℝ) * (Real.exp (d j : ℝ))⁻¹ := by
    intro j hj
    have h1 := hd_ceil j hj
    have hdiff : d (j + 1) ≤ a (j + 1) - a j := by
      dsimp only [a]
      have hmul_eq : (j + 1) * d (j + 1) = j * d (j + 1) + d (j + 1) := by ring
      have hmono_d : j * d j ≤ j * d (j + 1) := Nat.mul_le_mul_left j (by omega)
      omega
    have hexp_le : Real.exp (d j : ℝ) ≤ ((a (j + 1) - a j : ℕ) : ℝ) := by
      calc Real.exp (d j : ℝ) ≤ (Nat.ceil (Real.exp (d j : ℝ)) : ℝ) := Nat.le_ceil _
        _ ≤ (d (j + 1) : ℝ) := by
            exact_mod_cast (by omega : Nat.ceil (Real.exp (d j : ℝ)) ≤ d (j + 1))
        _ ≤ ((a (j + 1) - a j : ℕ) : ℝ) := Nat.cast_le.mpr hdiff
    rw [← div_eq_mul_inv, one_le_div (Real.exp_pos _)]
    exact hexp_le
  let K : ℕ := Nat.floor (∑' p : ℕ, ((qaCounterexampleSeq (p + 1)) ^ (((p + 1 : ℕ) : ℝ)⁻¹))⁻¹) + 1
  let N := a (K + 1) - 1
  have hqa_pos : ∀ p : ℕ, 0 < qaCounterexampleSeq p := (isPosWeightSeq_iff _).mp hA.1
  have hsum_le := sum_le_hasSum (Finset.range N)
    (fun p _ ↦ inv_nonneg.mpr (Real.rpow_nonneg (hqa_pos (p + 1)).le _)) hsum.hasSum
  have hrange_eq : ∑ p ∈ Finset.range N,
      ((qaCounterexampleSeq (p + 1)) ^ (((p + 1 : ℕ) : ℝ)⁻¹))⁻¹ =
      ∑ q ∈ Finset.Icc 1 N, ((qaCounterexampleSeq q) ^ ((q : ℝ)⁻¹))⁻¹ := by
    rw [Finset.range_eq_Ico]
    have hshift : ∑ p ∈ Finset.Ico 0 N,
        ((qaCounterexampleSeq (p + 1)) ^ (((p + 1 : ℕ) : ℝ)⁻¹))⁻¹ =
        ∑ q ∈ Finset.Ico 1 (N + 1), ((qaCounterexampleSeq q) ^ ((q : ℝ)⁻¹))⁻¹ := by
      refine Finset.sum_nbij (fun p ↦ p + 1) ?_ ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_Ico] at hp ⊢; omega
      · intro p₁ _ p₂ _ h; exact Nat.succ.inj h
      · intro q hq
        obtain ⟨hq1, hq2⟩ := Finset.mem_Ico.mp hq
        exact ⟨q - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Nat.sub_add_cancel hq1⟩
      · intro p _; rfl
    rw [hshift]
    congr 1
  have hK_le_sum : (K : ℝ) ≤ ∑ q ∈ Finset.Icc 1 N, ((qaCounterexampleSeq q) ^ ((q : ℝ)⁻¹))⁻¹ := by
    calc (K : ℝ) = ∑ _j ∈ Finset.Icc 1 K, (1 : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
      _ ≤ ∑ j ∈ Finset.Icc 1 K, ((a (j + 1) - a j : ℕ) : ℝ) * (Real.exp (d j : ℝ))⁻¹ :=
          Finset.sum_le_sum fun j hj ↦ hblock_ge_one j (Finset.mem_Icc.mp hj).1
      _ = ∑ q ∈ Finset.Icc 1 N, ((qaCounterexampleSeq q) ^ ((q : ℝ)⁻¹))⁻¹ :=
          (blockPowerSeq_sum_Icc_a ha1 ha_incr (fun j _ ↦ (Real.exp_pos _).le) K).symm
  have hlt_K : ∑' p : ℕ, ((qaCounterexampleSeq (p + 1)) ^ (((p + 1 : ℕ) : ℝ)⁻¹))⁻¹ < (K : ℝ) := by
    dsimp only [K]
    push_cast
    exact Nat.lt_floor_add_one _
  linarith

/-- Proposition 4.2 (`Mcounterexample`): there exist both non-quasianalytic and quasianalytic
weight sequences satisfying properties `(a)–(e)`. -/
theorem Mcounterexample :
    (∃ M : ℕ → ℝ,
      SatisfiesCounterexamplePropA M ∧ SatisfiesCounterexamplePropB M ∧
        SatisfiesCounterexamplePropC M ∧ IsNonQuasianalyticRoot M ∧
        SatisfiesCounterexamplePropE M) ∧
    (∃ M : ℕ → ℝ,
      SatisfiesCounterexamplePropA M ∧ SatisfiesCounterexamplePropB M ∧
        SatisfiesCounterexamplePropC M ∧ IsQuasianalyticRoot M ∧
        SatisfiesCounterexamplePropE M) :=
  ⟨⟨nqaCounterexampleSeq, nqaCounterexample_spec⟩, ⟨qaCounterexampleSeq, qaCounterexample_spec⟩⟩

/-! ### Positive power family and Corollary 4.3 (`Mcounterexamplecor`) -/

/-- Pointwise real power sequence `M^α := ((M_j)^α)_{j ∈ ℕ}` (Section 4, Corollary 4.3). -/
noncomputable def seqPower (M : ℕ → ℝ) (α : ℝ) (j : ℕ) : ℝ :=
  (M j) ^ α

@[simp, grind =]
theorem seqPower_def (M : ℕ → ℝ) (α : ℝ) (j : ℕ) : seqPower M α j = (M j) ^ α := by
  rw [seqPower]

/-- Every positive power `(nqaCounterexampleSeq)^α` (`α > 0`) satisfies `(a)–(e)`. -/
theorem nqaCounterexampleSeq_rpow_spec {α : ℝ} (hα : 0 < α) :
    SatisfiesCounterexamplePropA (seqPower nqaCounterexampleSeq α) ∧
      SatisfiesCounterexamplePropB (seqPower nqaCounterexampleSeq α) ∧
      SatisfiesCounterexamplePropC (seqPower nqaCounterexampleSeq α) ∧
      IsNonQuasianalyticRoot (seqPower nqaCounterexampleSeq α) ∧
      SatisfiesCounterexamplePropE (seqPower nqaCounterexampleSeq α) := by
  let a : ℕ → ℕ := fun j ↦ j * j.factorial
  let b : ℕ → ℝ := fun j ↦ Real.exp (α * (j.factorial : ℝ))
  have ha1 : a 1 = 1 := rfl
  have ha_gap : ∀ j : ℕ, 1 ≤ j → a j + 1 < a (j + 1) := fun j hj ↦ by
    have hgap : (fun j ↦ j * j.factorial) j + 1 < (fun j ↦ j * j.factorial) (j + 1) :=
      nqaParams_valid.2.2.2.2.2.2.2.1 j hj
    dsimp only [a] at hgap ⊢
    exact hgap
  have ha_incr : ∀ j : ℕ, 1 ≤ j → a j < a (j + 1) := fun j hj ↦ by
    have := ha_gap j hj
    omega
  let Mα := seqPower nqaCounterexampleSeq α
  have hMα_eq : Mα = blockPowerSeq a b := by
    ext p
    rcases Nat.eq_zero_or_pos p with rfl | hp1
    · simp [Mα, seqPower_def, nqaCounterexampleSeq, Real.one_rpow]
    · simp only [Mα, seqPower_def, nqaCounterexampleSeq, blockPowerSeq_of_pos hp1, b]
      rw [← Real.rpow_natCast (Real.exp _), ← Real.rpow_mul (Real.exp_pos _).le,
        ← Real.exp_nat_mul, ← Real.exp_mul]
      congr 1
      ring
  have hb_pos : ∀ j : ℕ, 0 < b j := fun j ↦ Real.exp_pos _
  have hb_nonneg : ∀ j : ℕ, 1 ≤ j → 0 ≤ b j := fun j _ ↦ (hb_pos j).le
  have hb_strictMono : StrictMonoOn b (Ici 1) := by
    intro i hi j hj hij
    dsimp only [b]
    rw [Real.exp_lt_exp]
    exact mul_lt_mul_of_pos_left
      (Nat.cast_lt.mpr (strictMonoOn_of_succ_lt nqaParams_valid.2.2.2.1 hi hj hij)) hα
  have hb_mono : MonotoneOn b (Ici 1) := hb_strictMono.monotoneOn
  have hMα_pos' : ∀ p : ℕ, 0 < Mα p := fun p ↦ by
    rw [hMα_eq]
    rcases Nat.eq_zero_or_pos p with rfl | hp1
    · rw [blockPowerSeq_zero]; exact zero_lt_one
    · rw [blockPowerSeq_of_pos hp1]; exact pow_pos (hb_pos _) p
  have hMα_pos : IsPosWeightSeq Mα := (isPosWeightSeq_iff Mα).mpr hMα_pos'
  have hMα_norm : IsNormalizedWeight Mα := (isNormalizedWeight_iff Mα).mpr ⟨by
    rw [hMα_eq, blockPowerSeq_zero], by
    rw [hMα_eq, blockPowerSeq_zero, blockPowerSeq_of_pos le_rfl,
      blockIndex_eq_of_mem ha1 ha_incr le_rfl (by omega)
        (by have := ha_incr 1 le_rfl; dsimp only [a] at this ⊢; omega),
      pow_one]
    exact Real.one_le_exp (mul_nonneg hα.le (Nat.cast_nonneg _))⟩
  have hMα_root_mono : MonotoneOn (fun p : ℕ ↦ (Mα p) ^ ((p : ℝ)⁻¹)) (Ici 1) := by
    intro p hp q hq hpq
    dsimp only
    rw [hMα_eq, blockPowerSeq_rpow ha1 hb_nonneg hp, blockPowerSeq_rpow ha1 hb_nonneg hq]
    exact hb_mono (mem_Ici.mpr (one_le_blockIndex ha1 hp))
      (mem_Ici.mpr (one_le_blockIndex ha1 hq)) (blockIndex_mono ha1 ha_incr hp hpq)
  have hfac_tendsto : Tendsto (fun j : ℕ ↦ (j.factorial : ℝ)) atTop atTop := by
    refine tendsto_natCast_atTop_atTop.comp ?_
    rw [tendsto_atTop_atTop]
    intro K
    refine ⟨max K 1, fun j hj ↦ le_trans (le_max_left K 1) ?_⟩
    exact hj.trans
      (le_of_strictMono_Ici rfl nqaParams_valid.2.2.2.1 (le_trans (le_max_right K 1) hj))
  have hd_tendsto : Tendsto (fun j : ℕ ↦ α * (j.factorial : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hα hfac_tendsto
  have hMα_proper : IsProperWeight Mα := by
    rw [isProperWeight_iff]
    have hcomp : Tendsto (fun p : ℕ ↦ b (blockIndex a p)) atTop atTop :=
      (Real.tendsto_exp_atTop.comp hd_tendsto).comp (tendsto_blockIndex_atTop ha1 ha_incr)
    exact hcomp.congr' (by
      filter_upwards [eventually_ge_atTop 1] with p hp
      rw [hMα_eq, blockPowerSeq_rpow ha1 hb_nonneg hp])
  have hMα_lim : lowerRootLim Mα = ⊤ := (lowerRootLim_eq_top_iff hMα_pos').mpr hMα_proper
  have hpos_M0 : ∀ j : ℕ, 0 < nqaCounterexampleSeq j :=
    (isPosWeightSeq_iff _).mp nqaCounterexample_spec.1.1
  have hMα_not_lc : ¬ IsLogConvexWeight Mα := by
    intro hlc
    have hlc0 : IsLogConvexWeight nqaCounterexampleSeq := by
      refine (isLogConvexWeight_iff nqaCounterexampleSeq).mpr ⟨hpos_M0, fun k hk ↦ ?_⟩
      have hconv := hlc.logConvex hk
      simp only [Mα, seqPower_def] at hconv
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos_M0 k).le, mul_comm α,
        Real.rpow_mul (hpos_M0 k).le, Real.rpow_natCast,
        ← Real.mul_rpow (hpos_M0 (k - 1)).le (hpos_M0 (k + 1)).le] at hconv
      exact (Real.rpow_le_rpow_iff (sq_nonneg _)
        (mul_nonneg (hpos_M0 (k - 1)).le (hpos_M0 (k + 1)).le) hα).mp hconv
    exact nqaCounterexample_spec.1.2.2.2.2.2.1 hlc0
  have hMα_not_inlc : ¬ InLCClass Mα := fun h ↦ hMα_not_lc ((inLCClass_iff Mα).mp h).2.1
  have hpropA : SatisfiesCounterexamplePropA Mα :=
    ⟨hMα_pos, hMα_norm, hMα_root_mono, hMα_proper, hMα_lim, hMα_not_lc, hMα_not_inlc⟩
  have hMα_not_root : ¬ IsRootSeqDiffClosed Mα := by
    intro hroot
    obtain ⟨A, hA1, hA⟩ := (isRootSeqDiffClosed_iff Mα).mp hroot
    obtain ⟨j, hj1, hj_gap⟩ := nqaParams_valid.2.2.2.2.2.1 ((Real.log A + 1) / α)
    let p := a (j + 1) - 1
    have hp_gt : a j < a (j + 1) - 1 := by
      have := ha_gap j hj1
      omega
    have hp1 : 1 ≤ p := le_trans (by omega : 1 ≤ a 1)
      (le_trans (monotoneOn_of_succ_lt ha_incr (mem_Ici.mpr le_rfl) (mem_Ici.mpr hj1) hj1)
        (le_of_lt hp_gt))
    have hp_succ : p + 1 = a (j + 1) := by
      have := ha_incr j hj1
      omega
    have hidx_p : blockIndex a p = j :=
      blockIndex_eq_of_mem ha1 ha_incr hj1 (le_of_lt hp_gt) (by omega)
    have hidx_succ : blockIndex a (p + 1) = j + 1 :=
      blockIndex_eq_of_mem ha1 ha_incr (by omega) (by omega)
        (by rw [hp_succ]; exact ha_incr (j + 1) (by omega))
    have hineq := hA p hp1
    rw [hMα_eq, blockPowerSeq_rpow ha1 hb_nonneg hp1,
      blockPowerSeq_rpow ha1 hb_nonneg (by omega), hidx_p, hidx_succ] at hineq
    dsimp only [b] at hineq
    have hA_pos : 0 < A := zero_lt_one.trans_le hA1
    have hexp_le : Real.exp (α * (((j + 1).factorial : ℝ) - (j.factorial : ℝ))) ≤ A := by
      rw [mul_sub, Real.exp_sub, div_le_iff₀ (Real.exp_pos _)]
      exact hineq
    have hgap_mul : Real.log A + 1 ≤ α * (((j + 1).factorial : ℝ) - (j.factorial : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hj_gap hα.le
      rwa [mul_div_cancel₀ _ hα.ne'] at this
    have hexp_gt : A < Real.exp (α * (((j + 1).factorial : ℝ) - (j.factorial : ℝ))) := by
      calc A = A * 1 := (mul_one A).symm
        _ < A * Real.exp 1 := mul_lt_mul_of_pos_left (Real.one_lt_exp_iff.mpr zero_lt_one) hA_pos
        _ = Real.exp (Real.log A + 1) := by rw [Real.exp_add, Real.exp_log hA_pos]
        _ ≤ Real.exp (α * (((j + 1).factorial : ℝ) - (j.factorial : ℝ))) :=
            Real.exp_le_exp.mpr hgap_mul
    linarith
  have hpropB : SatisfiesCounterexamplePropB Mα :=
    satisfiesCounterexamplePropB_of_not_isRootSeqDiffClosed hMα_pos (by simp [hMα_lim]) hMα_not_root
  have hlog_sq_tendsto : Tendsto (fun p : ℕ ↦ Real.log (Mα p) / ((p : ℝ) ^ 2)) atTop (𝓝 0) := by
    have hbase := nqaCounterexample_spec.2.2.1.2.1
    have hmul_tendsto :
        Tendsto (fun p : ℕ ↦ α * (Real.log (nqaCounterexampleSeq p) / ((p : ℝ) ^ 2)))
          atTop (𝓝 0) := by
      simpa using hbase.const_mul α
    refine hmul_tendsto.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with p _
    simp only [Mα, seqPower_def, Real.log_rpow (hpos_M0 p)]
    ring
  have hlog_root_tendsto :
      Tendsto (fun p : ℕ ↦ Real.log ((Mα p) ^ ((p : ℝ)⁻¹)) / (p : ℝ)) atTop (𝓝 0) :=
    hlog_sq_tendsto.congr' (by
      filter_upwards [eventually_ge_atTop 1] with p hp1
      have hp_ne : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp1).ne'
      rw [Real.log_rpow (hMα_pos' p), inv_mul_eq_div, div_div, sq])
  have hMα_mand : IsMandelbrojtDiffClosed Mα :=
    isMandelbrojtDiffClosed_of_tendsto_log_div_sq hMα_pos hlog_sq_tendsto
  have hpropC : SatisfiesCounterexamplePropC Mα :=
    ⟨hMα_mand, hlog_sq_tendsto, hlog_root_tendsto⟩
  have hMα_nqa : IsNonQuasianalyticRoot Mα :=
    isNonQuasianalyticRoot_nqaCounterexampleSeq_rpow hα
  have hpropE : SatisfiesCounterexamplePropE Mα :=
    satisfiesCounterexamplePropE_of_props hMα_pos hMα_proper hMα_not_root hlog_sq_tendsto
  exact ⟨hpropA, hpropB, hpropC, hMα_nqa, hpropE⟩

private lemma not_weightDom_rpow_of_gt {α β : ℝ} (hβα : β < α) :
    ¬ WeightDom (seqPower nqaCounterexampleSeq α) (seqPower nqaCounterexampleSeq β) := by
  intro hdom
  obtain ⟨C, hC1, hC⟩ := (weightDom_iff _ _).mp hdom
  have hpos_M : ∀ j : ℕ, 0 < nqaCounterexampleSeq j :=
    (isPosWeightSeq_iff _).mp nqaCounterexample_spec.1.1
  have hproper_M := nqaCounterexample_spec.1.2.2.2.1
  have hroot_rpow_tendsto :
      Tendsto (fun j : ℕ ↦ ((nqaCounterexampleSeq j) ^ ((j : ℝ)⁻¹)) ^ (α - β)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hβα)).comp ((isProperWeight_iff _).mp hproper_M)
  obtain ⟨K, hK⟩ := tendsto_atTop_atTop.mp hroot_rpow_tendsto (C ^ 2 + 1)
  let j := max K 1
  have hj1 : 1 ≤ j := le_max_right K 1
  have hj0 : (j : ℝ) ≠ 0 := (Nat.cast_pos.mpr hj1).ne'
  have hCj := hC j
  simp only [seqPower_def] at hCj
  have hsplit : (nqaCounterexampleSeq j) ^ α =
      (nqaCounterexampleSeq j) ^ (α - β) * (nqaCounterexampleSeq j) ^ β := by
    rw [← Real.rpow_add (hpos_M j), sub_add_cancel]
  rw [hsplit] at hCj
  have hdiff_le : (nqaCounterexampleSeq j) ^ (α - β) ≤ (C ^ 2) ^ j := by
    have h1 := le_of_mul_le_mul_right hCj (Real.rpow_pos_of_pos (hpos_M j) β)
    have hpow_step : C ^ (j + 1) ≤ (C ^ 2) ^ j := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hC1 (by omega)
    exact h1.trans hpow_step
  have hbound : ((nqaCounterexampleSeq j) ^ ((j : ℝ)⁻¹)) ^ (α - β) ≤ C ^ 2 := by
    rw [← Real.rpow_mul (hpos_M j).le, mul_comm, Real.rpow_mul (hpos_M j).le]
    calc ((nqaCounterexampleSeq j) ^ (α - β)) ^ ((j : ℝ)⁻¹)
        ≤ ((C ^ 2) ^ j) ^ ((j : ℝ)⁻¹) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (hpos_M j).le _) hdiff_le (by positivity)
      _ = C ^ 2 := by
          rw [← Real.rpow_natCast (C ^ 2) j, ← Real.rpow_mul (sq_nonneg C),
            mul_inv_cancel₀ hj0, Real.rpow_one]
  have hgt := hK j (le_max_left K 1)
  linarith

/-- Distinct positive powers `(nqaCounterexampleSeq)^α` and `(nqaCounterexampleSeq)^β` (`α ≠ β`)
are not `WeightEquiv`-equivalent. -/
theorem not_weightEquiv_rpow_of_ne {α β : ℝ} (_hα : 0 < α) (_hβ : 0 < β) (hne : α ≠ β) :
    ¬ WeightEquiv (seqPower nqaCounterexampleSeq α) (seqPower nqaCounterexampleSeq β) := by
  intro heq
  obtain ⟨hdom1, hdom2⟩ := (weightEquiv_iff _ _).mp heq
  rcases lt_trichotomy α β with hlt | rfl | hgt
  · exact not_weightDom_rpow_of_gt hlt hdom2
  · exact hne rfl
  · exact not_weightDom_rpow_of_gt hgt hdom1

/-- Corollary 4.3 (`Mcounterexamplecor`): there exist uncountably many pairwise non-equivalent
weight sequences satisfying properties `(a)–(e)` of Proposition 4.2. -/
theorem Mcounterexamplecor :
    ∃ f : Ioi (0 : ℝ) → (ℕ → ℝ),
      Function.Injective f ∧
      (∀ α β : Ioi (0 : ℝ), α ≠ β → ¬ WeightEquiv (f α) (f β)) ∧
      (∀ α : Ioi (0 : ℝ),
        SatisfiesCounterexamplePropA (f α) ∧ SatisfiesCounterexamplePropB (f α) ∧
          SatisfiesCounterexamplePropC (f α) ∧ IsNonQuasianalyticRoot (f α) ∧
          SatisfiesCounterexamplePropE (f α)) := by
  let f : Ioi (0 : ℝ) → (ℕ → ℝ) := fun α ↦ seqPower nqaCounterexampleSeq α.1
  have hne_equiv : ∀ α β : Ioi (0 : ℝ), α ≠ β → ¬ WeightEquiv (f α) (f β) := by
    intro α β hne
    exact not_weightEquiv_rpow_of_ne α.2 β.2 (Subtype.coe_ne_coe.mpr hne)
  have hinj : Function.Injective f := by
    intro α β hfeq
    by_contra hne
    refine hne_equiv α β hne ((weightEquiv_iff _ _).mpr ⟨?_, ?_⟩)
    · refine (weightDom_iff _ _).mpr ⟨1, le_rfl, fun j ↦ ?_⟩
      simp [hfeq]
    · refine (weightDom_iff _ _).mpr ⟨1, le_rfl, fun j ↦ ?_⟩
      simp [hfeq]
  exact ⟨f, hinj, hne_equiv, fun α ↦ nqaCounterexampleSeq_rpow_spec α.2⟩

end

end Papers.arxiv_2610_06868
