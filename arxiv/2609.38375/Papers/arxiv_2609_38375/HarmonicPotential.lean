module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Sinha, "Lower Bounds for
   Linear-Oracle Online Learning", arXiv:2609.38375 (v1), https://arxiv.org/abs/2609.38375.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38375.Model
public import Papers.arxiv_2609_38375.Canonicalization
public import Papers.arxiv_2609_38375.PepDuality

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Harmonic-Potential Dual Lower Bound for the Performance-Estimation SDP

This module formalizes Appendix `\ref{app-harmonic}` (`\ref{app-lem-harmonic-existence}`,
`\ref{prop-harmonic}`, `\eqref{app-eq-cut}`, `\eqref{app-eq-temporal-bound}`) from
`arXiv:2609.38375v1` (`appendix_proofs.tex`), under standard Lean
axioms.

Given a reduced scheme `R : ReducedScheme T` and nonnegative dual oracle multipliers `α`, Lemma
`\ref{app-lem-harmonic-existence}` constructs for each cutoff round `k : Fin T` a bounded
harmonic potential `z : Fin (R.m + 1) → ℝ` with `z_⋆ = 1`, `z_r = 0` for `τ_r < k`,
`0 ≤ z ≤ 1`, and `(Q z)_r = 0` for `τ_r ≥ k` via monotone value iteration. Cancelling the
signed query terms `(E, B̄)` in Proposition `\ref{prop-harmonic}` establishes strict positivity
`λ_t > 0`, the cut inequality `\eqref{app-eq-cut}`, and—via Cauchy--Schwarz and strong duality
from `PepDuality.lean`—the temporal lower bound `\eqref{app-eq-temporal-bound}`:
`temporalBound R ≤ pepPrimalValue R`.

## Main declarations

- `Papers.«arxiv-2609.38375».lemma_harmonic_potential_existence`
- `Papers.«arxiv-2609.38375».pepDualLambda_pos`
- `Papers.«arxiv-2609.38375».harmonic_cut_inequality`
- `Papers.«arxiv-2609.38375».temporalBound_le_pepDualObj`
- `Papers.«arxiv-2609.38375».temporalBound_le_pepPrimalValue`
- `Papers.«arxiv-2609.38375».proposition_harmonic`

## Source correspondence

- `appendix_proofs.tex`, Appendix `\ref{app-harmonic}`, Lemma `\ref{app-lem-harmonic-existence}`:
  `lemma_harmonic_potential_existence`.
- `appendix_proofs.tex`, Appendix `\ref{app-harmonic}`, Proposition `\ref{prop-harmonic}`,
  `\eqref{app-eq-cut}`, `\eqref{app-eq-temporal-bound}`: `pepDualLambda_pos`,
  `harmonic_cut_inequality`, `temporalBound_le_pepDualObj`, `temporalBound_le_pepPrimalValue`,
  `proposition_harmonic`.

-/

public section

noncomputable section

open scoped Matrix Topology

namespace Papers.arxiv_2609_38375

section HarmonicPotentialExistence

private lemma pepDualAlpha_nonneg {T : ℕ} {R : ReducedScheme T} {y : PepConstraintIdx R → ℝ}
    (hy : ∀ l, 0 ≤ y l) (r : Fin R.m) (j : Fin (R.m + 2)) : 0 ≤ pepDualAlpha y r j := by
  by_cases hj : j = pointIdxReply r
  · subst hj; simp
  · simp [hj, hy]

private lemma pepDualMu_nonneg {T : ℕ} {R : ReducedScheme T} {y : PepConstraintIdx R → ℝ}
    (hy : ∀ l, 0 ≤ y l) (i j : Fin (R.m + 2)) : 0 ≤ pepDualMu y i j := by
  by_cases hij : i < j
  · simp [hij, hy]
  · simp [hij]

private def pointEval {m : ℕ} (z : Fin (m + 1) → ℝ) : Fin (m + 2) → ℝ := Fin.cons (0 : ℝ) z

private lemma pointEval_zero {m : ℕ} (z : Fin (m + 1) → ℝ) : pointEval z 0 = 0 := by
  simp [pointEval]

private lemma pointEval_succ {m : ℕ} (z : Fin (m + 1) → ℝ) (a : Fin (m + 1)) :
    pointEval z a.succ = z a := by
  simp [pointEval]

private lemma pointEval_reply {m : ℕ} (z : Fin (m + 1) → ℝ) (r : Fin m) :
    pointEval z (pointIdxReply r) = z r.castSucc := by
  rw [show pointIdxReply r = r.castSucc.succ from Fin.ext (by simp [pointIdxReply_val])]
  exact pointEval_succ z r.castSucc

private lemma pointEval_star {m : ℕ} (z : Fin (m + 1) → ℝ) :
    pointEval z (pointIdxStar m) = z (Fin.last m) := by
  rw [show pointIdxStar m = (Fin.last m).succ from Fin.ext (by simp [pointIdxStar_val])]
  exact pointEval_succ z (Fin.last m)

private lemma pointBasisVec_dotProduct (m : ℕ) (j : Fin (m + 2)) (z : Fin (m + 1) → ℝ) :
    pointBasisVec m j ⬝ᵥ z = pointEval z j := by
  refine Fin.cases ?_ (fun a ↦ ?_) j
  · simp [dotProduct, pointEval_zero]
  · rw [pointEval_succ, dotProduct]
    have hsum : (∑ k : Fin (m + 1), pointBasisVec m a.succ k * z k) =
        ∑ k : Fin (m + 1), if a = k then z k else 0 :=
      Finset.sum_congr rfl fun k _ ↦ by
        by_cases h : a = k
        · subst h; simp [pointBasisVec_apply]
        · simp [pointBasisVec_apply, Fin.val_injective.ne h, h]
    rw [hsum]; simp

private lemma sum_pointIdx (m : ℕ) {M : Type*} [AddCommMonoid M] (f : Fin (m + 2) → M) :
    (∑ j : Fin (m + 2), f j) =
      f 0 + (∑ s : Fin m, f (pointIdxReply s)) + f (pointIdxStar m) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, ← add_assoc]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun s _ ↦
      congrArg f (Fin.ext (by simp [pointIdxReply_val]))
  · exact congrArg f (Fin.ext (by simp [pointIdxStar_val]))

private lemma pepDualQ_mulVec_apply {T : ℕ} (R : ReducedScheme T) (y : PepConstraintIdx R → ℝ)
    (z : Fin (R.m + 1) → ℝ) (r : Fin R.m) :
    (pepDualQ R y *ᵥ z) r =
      ∑ j : Fin (R.m + 2), pepDualAlpha y r j * (z r.castSucc - pointEval z j) := by
  rw [Matrix.mulVec, dotProduct]
  simp_rw [pepDualQ_apply, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  have hsub : (∑ a : Fin (R.m + 1),
      (pointBasisVec R.m (pointIdxReply r) a - pointBasisVec R.m j a) * z a) =
      pointBasisVec R.m (pointIdxReply r) ⬝ᵥ z - pointBasisVec R.m j ⬝ᵥ z := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]; rfl
  rw [hsub, pointBasisVec_dotProduct, pointBasisVec_dotProduct, pointEval_reply]

private def harmonicKappa {T : ℕ} (R : ReducedScheme T) (y : PepConstraintIdx R → ℝ)
    (r : Fin R.m) : ℝ :=
  ∑ j : Fin (R.m + 2), pepDualAlpha y r j

private def harmonicIterNum {T : ℕ} (R : ReducedScheme T) (y : PepConstraintIdx R → ℝ)
    (k : Fin T) (w : Fin (R.m + 1) → ℝ) (r : Fin R.m) : ℝ :=
  pepDualAlpha y r (pointIdxStar R.m) +
    ∑ s : Fin R.m, if k.1 ≤ (R.tau s).1 then pepDualAlpha y r (pointIdxReply s) * w s.castSucc
      else 0

private def harmonicIterStep {T : ℕ} (R : ReducedScheme T) (y : PepConstraintIdx R → ℝ)
    (k : Fin T) (w : Fin (R.m + 1) → ℝ) : Fin (R.m + 1) → ℝ :=
  Fin.snoc
    (fun r : Fin R.m ↦
      if (R.tau r).1 < k.1 ∨ harmonicKappa R y r = 0 then 0
      else harmonicIterNum R y k w r / harmonicKappa R y r)
    1

private def harmonicIter {T : ℕ} (R : ReducedScheme T) (y : PepConstraintIdx R → ℝ) (k : Fin T) :
    ℕ → (Fin (R.m + 1) → ℝ)
  | 0 => Fin.snoc (fun _ : Fin R.m ↦ 0) 1
  | n + 1 => harmonicIterStep R y k (harmonicIter R y k n)

private lemma harmonicIterStep_last {T : ℕ} (R : ReducedScheme T) (y : PepConstraintIdx R → ℝ)
    (k : Fin T) (w : Fin (R.m + 1) → ℝ) :
    harmonicIterStep R y k w (Fin.last R.m) = 1 := by
  simp [harmonicIterStep]

private lemma harmonicIterStep_castSucc {T : ℕ} (R : ReducedScheme T) (y : PepConstraintIdx R → ℝ)
    (k : Fin T) (w : Fin (R.m + 1) → ℝ) (r : Fin R.m) :
    harmonicIterStep R y k w r.castSucc =
      if (R.tau r).1 < k.1 ∨ harmonicKappa R y r = 0 then 0
      else harmonicIterNum R y k w r / harmonicKappa R y r := by
  simp [harmonicIterStep]

private lemma harmonicIterNum_nonneg {T : ℕ} {R : ReducedScheme T} {y : PepConstraintIdx R → ℝ}
    (hy : ∀ l, 0 ≤ y l) (k : Fin T) {w : Fin (R.m + 1) → ℝ} (hw : ∀ i, 0 ≤ w i)
    (r : Fin R.m) : 0 ≤ harmonicIterNum R y k w r := by
  refine add_nonneg (pepDualAlpha_nonneg hy r _) (Finset.sum_nonneg fun s _ ↦ ?_)
  split_ifs
  · exact mul_nonneg (pepDualAlpha_nonneg hy r _) (hw s.castSucc)
  · exact le_rfl

private lemma harmonicIterNum_le_kappa {T : ℕ} {R : ReducedScheme T} {y : PepConstraintIdx R → ℝ}
    (hy : ∀ l, 0 ≤ y l) (k : Fin T) {w : Fin (R.m + 1) → ℝ} (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (r : Fin R.m) : harmonicIterNum R y k w r ≤ harmonicKappa R y r := by
  rw [harmonicIterNum, harmonicKappa, sum_pointIdx]
  have hsum : (∑ s : Fin R.m, if k.1 ≤ (R.tau s).1 then
      pepDualAlpha y r (pointIdxReply s) * w s.castSucc else 0) ≤
      ∑ s : Fin R.m, pepDualAlpha y r (pointIdxReply s) := by
    refine Finset.sum_le_sum fun s _ ↦ ?_
    split_ifs
    · exact mul_le_of_le_one_right (pepDualAlpha_nonneg hy r _) (hw s.castSucc).2
    · exact pepDualAlpha_nonneg hy r _
  linarith [pepDualAlpha_nonneg hy r 0]

private lemma harmonicIterStep_bounds {T : ℕ} {R : ReducedScheme T} {y : PepConstraintIdx R → ℝ}
    (hy : ∀ l, 0 ≤ y l) (k : Fin T) {w : Fin (R.m + 1) → ℝ} (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (i : Fin (R.m + 1)) :
    0 ≤ harmonicIterStep R y k w i ∧ harmonicIterStep R y k w i ≤ 1 := by
  refine Fin.lastCases (by simp [harmonicIterStep]) (fun r ↦ ?_) i
  rw [harmonicIterStep_castSucc]
  split_ifs with h
  · norm_num
  · have hkappa : 0 < harmonicKappa R y r :=
      lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ pepDualAlpha_nonneg hy r j)
        (Ne.symm (not_or.mp h).2)
    refine ⟨div_nonneg (harmonicIterNum_nonneg hy k (fun j ↦ (hw j).1) r) hkappa.le, ?_⟩
    exact (div_le_one hkappa).mpr (harmonicIterNum_le_kappa hy k hw r)

private lemma harmonicIterStep_mono {T : ℕ} {R : ReducedScheme T} {y : PepConstraintIdx R → ℝ}
    (hy : ∀ l, 0 ≤ y l) (k : Fin T) {w₁ w₂ : Fin (R.m + 1) → ℝ} (hle : ∀ i, w₁ i ≤ w₂ i)
    (i : Fin (R.m + 1)) : harmonicIterStep R y k w₁ i ≤ harmonicIterStep R y k w₂ i := by
  refine Fin.lastCases (by simp [harmonicIterStep]) (fun r ↦ ?_) i
  simp only [harmonicIterStep_castSucc]
  split_ifs with h
  · exact le_rfl
  · have hkappa : 0 ≤ harmonicKappa R y r :=
      Finset.sum_nonneg fun j _ ↦ pepDualAlpha_nonneg hy r j
    refine div_le_div_of_nonneg_right ?_ hkappa
    dsimp only [harmonicIterNum]
    refine add_le_add le_rfl (Finset.sum_le_sum fun s _ ↦ ?_)
    split_ifs
    · exact mul_le_mul_of_nonneg_left (hle s.castSucc) (pepDualAlpha_nonneg hy r _)
    · exact le_rfl

private lemma harmonicIter_props {T : ℕ} {R : ReducedScheme T} {y : PepConstraintIdx R → ℝ}
    (hy : ∀ l, 0 ≤ y l) (k : Fin T) :
    (∀ n i, 0 ≤ harmonicIter R y k n i ∧ harmonicIter R y k n i ≤ 1) ∧
    (∀ n i, harmonicIter R y k n i ≤ harmonicIter R y k (n + 1) i) := by
  have hbounds : ∀ n i, 0 ≤ harmonicIter R y k n i ∧ harmonicIter R y k n i ≤ 1 := by
    intro n
    induction n with
    | zero =>
        intro i
        refine Fin.lastCases (by simp [harmonicIter]) (fun r ↦ by simp [harmonicIter]) i
    | succ n ih =>
        intro i
        exact harmonicIterStep_bounds hy k ih i
  refine ⟨hbounds, fun n ↦ ?_⟩
  induction n with
  | zero =>
      intro i
      refine Fin.lastCases (by simp [harmonicIter, harmonicIterStep]) (fun r ↦ ?_) i
      simp only [harmonicIter, Fin.snoc_castSucc]
      exact (hbounds 1 r.castSucc).1
  | succ n ih =>
      intro i
      exact harmonicIterStep_mono hy k ih i

/-- **Lemma `\ref{app-lem-harmonic-existence}` (Existence of a bounded harmonic potential)**:
For every cutoff round `k : Fin T` and nonnegative dual multipliers `y`, there exists a potential
`z : Fin (R.m + 1) → ℝ` satisfying `z (Fin.last R.m) = 1`, `z r.castSucc = 0` for
`(R.tau r).1 < k.1`, `0 ≤ z i ≤ 1` for all `i`, and `(pepDualQ R y *ᵥ z) r = 0` for
`k.1 ≤ (R.tau r).1`. -/
theorem lemma_harmonic_potential_existence {T : ℕ} (R : ReducedScheme T)
    (y : PepConstraintIdx R → ℝ) (hy : ∀ l, 0 ≤ y l) (k : Fin T) :
    ∃ z : Fin (R.m + 1) → ℝ,
      z (Fin.last R.m) = 1 ∧
      (∀ r : Fin R.m, (R.tau r).1 < k.1 → z r.castSucc = 0) ∧
      (∀ i : Fin (R.m + 1), 0 ≤ z i ∧ z i ≤ 1) ∧
      (∀ r : Fin R.m, k.1 ≤ (R.tau r).1 → (pepDualQ R y *ᵥ z) r = 0) := by
  obtain ⟨hbounds, hstep⟩ := harmonicIter_props hy k
  let z : Fin (R.m + 1) → ℝ := fun i ↦ ⨆ n : ℕ, harmonicIter R y k n i
  have hmono (i : Fin (R.m + 1)) : Monotone (fun n ↦ harmonicIter R y k n i) :=
    monotone_nat_of_le_succ fun n ↦ hstep n i
  have hbdd (i : Fin (R.m + 1)) : BddAbove (Set.range fun n ↦ harmonicIter R y k n i) :=
    ⟨1, fun _ ⟨n, hn⟩ ↦ hn ▸ (hbounds n i).2⟩
  have htend (i : Fin (R.m + 1)) :
      Filter.Tendsto (fun n ↦ harmonicIter R y k n i) Filter.atTop (𝓝 (z i)) :=
    tendsto_atTop_ciSup (hmono i) (hbdd i)
  have hfixed (i : Fin (R.m + 1)) : z i = harmonicIterStep R y k z i := by
    have ht1 : Filter.Tendsto (fun n ↦ harmonicIter R y k (n + 1) i) Filter.atTop (𝓝 (z i)) :=
      (Filter.tendsto_add_atTop_iff_nat 1).mpr (htend i)
    have ht2 : Filter.Tendsto (fun n ↦ harmonicIter R y k (n + 1) i) Filter.atTop
        (𝓝 (harmonicIterStep R y k z i)) := by
      refine Fin.lastCases ?_ (fun r ↦ ?_) i
      · simp only [harmonicIter, harmonicIterStep_last]
        exact tendsto_const_nhds
      · simp only [harmonicIter, harmonicIterStep_castSucc]
        split_ifs with h
        · exact tendsto_const_nhds
        · refine Filter.Tendsto.div_const
            (Filter.Tendsto.add tendsto_const_nhds (tendsto_finsetSum _ fun s _ ↦ ?_)) _
          split_ifs
          · exact Filter.Tendsto.mul tendsto_const_nhds (htend s.castSucc)
          · exact tendsto_const_nhds
    exact tendsto_nhds_unique ht1 ht2
  have hz_last : z (Fin.last R.m) = 1 := by rw [hfixed, harmonicIterStep_last]
  have hz_zero : ∀ r : Fin R.m, (R.tau r).1 < k.1 → z r.castSucc = 0 := by
    intro r hr
    rw [hfixed, harmonicIterStep_castSucc, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hr) h]
  have hz_bounds : ∀ i : Fin (R.m + 1), 0 ≤ z i ∧ z i ≤ 1 := fun i ↦
    ⟨(hbounds 0 i).1.trans (le_ciSup (hbdd i) 0), ciSup_le fun n ↦ (hbounds n i).2⟩
  refine ⟨z, hz_last, hz_zero, hz_bounds, fun r hr ↦ ?_⟩
  rw [pepDualQ_mulVec_apply]
  by_cases hkappa : harmonicKappa R y r = 0
  · have halpha (j : Fin (R.m + 2)) : pepDualAlpha y r j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ pepDualAlpha_nonneg hy r j).mp hkappa j
        (Finset.mem_univ j)
    exact Finset.sum_eq_zero fun j _ ↦ by rw [halpha j, zero_mul]
  · have hnot : ¬ ((R.tau r).1 < k.1 ∨ harmonicKappa R y r = 0) :=
      not_or.mpr ⟨not_lt.mpr hr, hkappa⟩
    have hz_eq : z r.castSucc = harmonicIterNum R y k z r / harmonicKappa R y r := by
      have hf := hfixed r.castSucc
      rwa [harmonicIterStep_castSucc, ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at hf
    have hmul : harmonicKappa R y r * z r.castSucc = harmonicIterNum R y k z r := by
      rw [hz_eq, mul_div_cancel₀ _ hkappa]
    have hsum_split : (∑ j : Fin (R.m + 2),
        pepDualAlpha y r j * (z r.castSucc - pointEval z j)) =
        harmonicKappa R y r * z r.castSucc -
          ∑ j : Fin (R.m + 2), pepDualAlpha y r j * pointEval z j := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rfl
    have hnum_eq : (∑ j : Fin (R.m + 2), pepDualAlpha y r j * pointEval z j) =
        harmonicIterNum R y k z r := by
      rw [sum_pointIdx]
      have h0 : pepDualAlpha y r 0 * pointEval z 0 = 0 := by rw [pointEval_zero, mul_zero]
      have hstar : pepDualAlpha y r (pointIdxStar R.m) * pointEval z (pointIdxStar R.m) =
          pepDualAlpha y r (pointIdxStar R.m) := by
        rw [pointEval_star, hz_last, mul_one]
      have hrep : (∑ s : Fin R.m,
          pepDualAlpha y r (pointIdxReply s) * pointEval z (pointIdxReply s)) =
          ∑ s : Fin R.m, if k.1 ≤ (R.tau s).1 then
            pepDualAlpha y r (pointIdxReply s) * z s.castSucc else 0 := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [pointEval_reply]
        split_ifs with hs
        · rfl
        · rw [hz_zero s (not_le.mp hs), mul_zero]
      rw [h0, zero_add, hstar, hrep, harmonicIterNum, add_comm]
    rw [hsum_split, hmul, hnum_eq, sub_self]

end HarmonicPotentialExistence

section HarmonicBound

private lemma pepBbar_mulVec_eq_zero_of_lt {T : ℕ} (R : ReducedScheme T) (k : Fin T)
    {z : Fin (R.m + 1) → ℝ} (hz : ∀ r : Fin R.m, (R.tau r).1 < k.1 → z r.castSucc = 0)
    {r : Fin R.m} (hr : (R.tau r).1 < k.1) : (pepBbar R *ᵥ z) r = 0 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, pepBbar_last, zero_mul, add_zero]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [pepBbar_castSucc]
  by_cases hjr : r.1 ≤ j.1
  · rw [R.B_causal r j hjr, zero_mul]
  · have hlt : j < r := Fin.mk_lt_mk.mpr (not_le.mp hjr)
    have htau : (R.tau j).1 < (R.tau r).1 := Fin.mk_lt_mk.mp (R.tau_strictMono hlt)
    rw [hz j (htau.trans hr), mul_zero]

private lemma harmonic_beta_cancellation {T : ℕ} (R : ReducedScheme T)
    (y : PepConstraintIdx R → ℝ) (k : Fin T) {z : Fin (R.m + 1) → ℝ}
    (hz_zero : ∀ r : Fin R.m, (R.tau r).1 < k.1 → z r.castSucc = 0)
    (hz_harm : ∀ r : Fin R.m, k.1 ≤ (R.tau r).1 → (pepDualQ R y *ᵥ z) r = 0) :
    (pepBbar R *ᵥ z) ⬝ᵥ (pepDualQ R y *ᵥ z) = 0 ∧
      z ⬝ᵥ ((pepDualP R y + (1 / 2 : ℝ) • ((pepBbar R)ᵀ * pepDualQ R y +
        (pepDualQ R y)ᵀ * pepBbar R)) *ᵥ z) = z ⬝ᵥ (pepDualP R y *ᵥ z) := by
  have hdot : (pepBbar R *ᵥ z) ⬝ᵥ (pepDualQ R y *ᵥ z) = 0 := by
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hr : (R.tau r).1 < k.1
    · rw [pepBbar_mulVec_eq_zero_of_lt R k hz_zero hr, zero_mul]
    · rw [hz_harm r (not_lt.mp hr), mul_zero]
  refine ⟨hdot, ?_⟩
  have h1 : z ⬝ᵥ (((pepBbar R)ᵀ * pepDualQ R y) *ᵥ z) = 0 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hdot]
  have h2 : z ⬝ᵥ (((pepDualQ R y)ᵀ * pepBbar R) *ᵥ z) = 0 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      dotProduct_comm, hdot]
  rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, Matrix.add_mulVec,
    dotProduct_add, h1, h2, add_zero, smul_zero, add_zero]

private lemma pepDualP_quad_eq {T : ℕ} (R : ReducedScheme T) (y : PepConstraintIdx R → ℝ)
    (z : Fin (R.m + 1) → ℝ) :
    z ⬝ᵥ (pepDualP R y *ᵥ z) =
      ∑ i : Fin (R.m + 2), ∑ j : Fin (R.m + 2),
        pepDualMu y i j * (pointEval z i - pointEval z j) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, pepDualP_apply]
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  conv_lhs => arg 2; ext k₁; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => arg 2; ext k₁; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdiff : pointEval z i - pointEval z j =
      ∑ k : Fin (R.m + 1), (pointBasisVec R.m i k - pointBasisVec R.m j k) * z k := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    change _ = pointBasisVec R.m i ⬝ᵥ z - pointBasisVec R.m j ⬝ᵥ z
    rw [pointBasisVec_dotProduct, pointBasisVec_dotProduct]
  rw [hdiff, sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ by ring

private lemma pepDualP_quad_le {T : ℕ} (R : ReducedScheme T) {y : PepConstraintIdx R → ℝ}
    (hy : ∀ l, 0 ≤ y l) {z : Fin (R.m + 1) → ℝ} (hz : ∀ i : Fin (R.m + 1), 0 ≤ z i ∧ z i ≤ 1) :
    z ⬝ᵥ (pepDualP R y *ᵥ z) ≤
      ∑ i : Fin (R.m + 2), ∑ j : Fin (R.m + 2), pepDualMu y i j := by
  rw [pepDualP_quad_eq]
  have hz' : ∀ i : Fin (R.m + 2), 0 ≤ pointEval z i ∧ pointEval z i ≤ 1 :=
    Fin.cases ⟨le_rfl, zero_le_one⟩ fun a ↦ by
      simpa [pointEval_succ] using hz a
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hsq : (pointEval z i - pointEval z j) ^ 2 ≤ 1 := by
    have hi := hz' i
    have hj := hz' j
    nlinarith
  exact mul_le_of_le_one_right (pepDualMu_nonneg hy i j) hsq

private lemma harmonic_eta_cancellation {T : ℕ} (R : ReducedScheme T)
    (y : PepConstraintIdx R → ℝ) (k : Fin T) {z : Fin (R.m + 1) → ℝ}
    (hz_last : z (Fin.last R.m) = 1)
    (hz_zero : ∀ r : Fin R.m, (R.tau r).1 < k.1 → z r.castSucc = 0)
    (hz_bounds : ∀ i : Fin (R.m + 1), 0 ≤ z i ∧ z i ≤ 1)
    (hz_harm : ∀ r : Fin R.m, k.1 ≤ (R.tau r).1 → (pepDualQ R y *ᵥ z) r = 0)
    {t : Fin T} (ht : k.1 ≤ t.1) :
    staleMass R t k ≤ (((R.E)ᵀ * pepDualQ R y - pepH R) *ᵥ z) t := by
  have hEQ : (((R.E)ᵀ * pepDualQ R y) *ᵥ z) t = 0 := by
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [Matrix.transpose_apply]
    by_cases hrt : (R.tau r).1 < t.1
    · rw [R.E_causal r t hrt, zero_mul]
    · rw [hz_harm r (ht.trans (not_lt.mp hrt)), mul_zero]
  have hH : (pepH R *ᵥ z) t = (∑ r : Fin R.m, R.Gamma t r * z r.castSucc) - 1 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, pepH_last, hz_last]
    congr 1
    · exact Finset.sum_congr rfl fun r _ ↦ by rw [pepH_castSucc]
    · ring
  rw [Matrix.sub_mulVec, Pi.sub_apply, hEQ, zero_sub, hH, neg_sub, staleMass_def]
  refine sub_le_sub_left (Finset.sum_le_sum fun r _ ↦ ?_) 1
  by_cases hrk : (R.tau r).1 < k.1
  · have hnot : ¬ (k.1 ≤ (R.tau r).1 ∧ (R.tau r).1 < t.1) := fun h ↦ absurd h.1 (not_le.mpr hrk)
    rw [hz_zero r hrk, mul_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
  · by_cases hrt : (R.tau r).1 < t.1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨not_lt.mp hrk, hrt⟩ h]
      exact mul_le_of_le_one_right (R.Gamma_nonneg t r) (hz_bounds r.castSucc).2
    · have hnot : ¬ (k.1 ≤ (R.tau r).1 ∧ (R.tau r).1 < t.1) := fun h ↦ absurd h.2 hrt
      rw [R.Gamma_causal t r (not_lt.mp hrt), zero_mul,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot]

private lemma pepDualMatrix_quad_expand {T : ℕ} (R : ReducedScheme T)
    (y : PepConstraintIdx R → ℝ) (u : Fin T → ℝ) (z : Fin (R.m + 1) → ℝ) :
    let v : Fin (T + (R.m + 1)) → ℝ := Fin.addCases (motive := fun _ ↦ ℝ) u z
    v ⬝ᵥ (pepDualMatrix R y *ᵥ v) =
      (∑ t : Fin T, pepDualLambda y t * (u t) ^ 2) +
      (∑ t : Fin T, u t * (((R.E)ᵀ * pepDualQ R y - pepH R) *ᵥ z) t) +
      z ⬝ᵥ ((pepDualP R y + (1 / 2 : ℝ) • ((pepBbar R)ᵀ * pepDualQ R y +
        (pepDualQ R y)ᵀ * pepBbar R)) *ᵥ z) := by
  intro v
  let Bgp : Matrix (Fin T) (Fin (R.m + 1)) ℝ := (R.E)ᵀ * pepDualQ R y - pepH R
  let Mpp : Matrix (Fin (R.m + 1)) (Fin (R.m + 1)) ℝ :=
    pepDualP R y + (1 / 2 : ℝ) • ((pepBbar R)ᵀ * pepDualQ R y + (pepDualQ R y)ᵀ * pepBbar R)
  have hBgpT : (pepDualQ R y)ᵀ * R.E - (pepH R)ᵀ = Bgpᵀ := by
    simp [Bgp, Matrix.transpose_sub, Matrix.transpose_mul]
  have htop (t : Fin T) :
      (pepDualMatrix R y *ᵥ v) (Fin.castAdd (R.m + 1) t) =
        pepDualLambda y t * u t + (1 / 2 : ℝ) * (Bgp *ᵥ z) t := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add (a := T)]
    congr 1
    · rw [Finset.sum_eq_single t]
      · simp [v, pepDualMatrix_castAdd_castAdd]
      · intro s _ hst
        simp [pepDualMatrix_castAdd_castAdd, Ne.symm hst]
      · simp
    · simp only [v, Fin.addCases_right, pepDualMatrix_castAdd_natAdd, Matrix.smul_apply,
        smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hbot (a : Fin (R.m + 1)) :
      (pepDualMatrix R y *ᵥ v) (Fin.natAdd T a) =
        (1 / 2 : ℝ) * (Bgpᵀ *ᵥ u) a + (Mpp *ᵥ z) a := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add (a := T)]
    congr 1
    · simp only [v, Fin.addCases_left, pepDualMatrix_natAdd_castAdd, hBgpT, Matrix.smul_apply,
        smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by ring
    · simp only [v, Fin.addCases_right, pepDualMatrix_natAdd_natAdd, Matrix.mulVec, dotProduct]
      rfl
  rw [dotProduct, Fin.sum_univ_add (a := T)]
  have hs1 : (∑ t : Fin T, v (Fin.castAdd (R.m + 1) t) *
      (pepDualMatrix R y *ᵥ v) (Fin.castAdd (R.m + 1) t)) =
      (∑ t : Fin T, pepDualLambda y t * (u t) ^ 2) +
      (1 / 2 : ℝ) * (∑ t : Fin T, u t * (Bgp *ᵥ z) t) := by
    have hv (t : Fin T) : v (Fin.castAdd (R.m + 1) t) = u t := by simp [v]
    simp_rw [hv, htop, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun t _ ↦ by ring
  have hs2 : (∑ a : Fin (R.m + 1), v (Fin.natAdd T a) *
      (pepDualMatrix R y *ᵥ v) (Fin.natAdd T a)) =
      (1 / 2 : ℝ) * (z ⬝ᵥ (Bgpᵀ *ᵥ u)) + z ⬝ᵥ (Mpp *ᵥ z) := by
    have hv (a : Fin (R.m + 1)) : v (Fin.natAdd T a) = z a := by simp [v]
    simp_rw [hv, hbot, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ by ring
  have hcross : z ⬝ᵥ (Bgpᵀ *ᵥ u) = ∑ t : Fin T, u t * (Bgp *ᵥ z) t := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]; rfl
  rw [hs1, hs2, hcross]
  ring

private lemma pepDualMatrix_quad_nonneg {T : ℕ} {R : ReducedScheme T}
    {y : PepConstraintIdx R → ℝ} (hy : IsPepDualFeasible R y) (u : Fin T → ℝ)
    (z : Fin (R.m + 1) → ℝ) :
    0 ≤ (∑ t : Fin T, pepDualLambda y t * (u t) ^ 2) +
      (∑ t : Fin T, u t * (((R.E)ᵀ * pepDualQ R y - pepH R) *ᵥ z) t) +
      z ⬝ᵥ ((pepDualP R y + (1 / 2 : ℝ) • ((pepBbar R)ᵀ * pepDualQ R y +
        (pepDualQ R y)ᵀ * pepBbar R)) *ᵥ z) := by
  let v : Fin (T + (R.m + 1)) → ℝ := Fin.addCases (motive := fun _ ↦ ℝ) u z
  have hpsd := (isPepDualFeasible_iff.mp hy).2.dotProduct_mulVec_nonneg v
  rw [star_trivial] at hpsd
  rwa [← pepDualMatrix_quad_expand R y u z]

/-- Every dual-feasible gradient multiplier `λ_t = pepDualLambda y t` is strictly positive
(Proposition `\ref{prop-harmonic}`). -/
theorem pepDualLambda_pos {T : ℕ} (R : ReducedScheme T) {y : PepConstraintIdx R → ℝ}
    (hy : IsPepDualFeasible R y) (t : Fin T) : 0 < pepDualLambda y t := by
  have hy_nonneg : ∀ l, 0 ≤ y l := (isPepDualFeasible_iff.mp hy).1
  have hlam_nonneg : 0 ≤ pepDualLambda y t := by
    rw [pepDualLambda_apply]
    exact hy_nonneg (.grad t)
  by_contra hnot
  have hlam_zero : pepDualLambda y t = 0 := le_antisymm (not_lt.mp hnot) hlam_nonneg
  obtain ⟨z, hz_last, hz_zero, hz_bounds, hz_harm⟩ :=
    lemma_harmonic_potential_existence R y hy_nonneg t
  let c : ℝ := (((R.E)ᵀ * pepDualQ R y - pepH R) *ᵥ z) t
  let d : ℝ := z ⬝ᵥ ((pepDualP R y + (1 / 2 : ℝ) • ((pepBbar R)ᵀ * pepDualQ R y +
    (pepDualQ R y)ᵀ * pepBbar R)) *ᵥ z)
  have hc : 1 ≤ c := by
    have h := harmonic_eta_cancellation R y t hz_last hz_zero hz_bounds hz_harm le_rfl
    rwa [staleMass_self] at h
  have hc_ne : c ≠ 0 := by linarith
  let r : ℝ := -(d + 1) / c
  let u : Fin T → ℝ := Pi.single t r
  have hquad := pepDualMatrix_quad_nonneg hy u z
  have hsum1 : (∑ s : Fin T, pepDualLambda y s * (u s) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hst : s = t
    · subst hst; rw [hlam_zero, zero_mul]
    · simp [u, hst]
  have hsum2 : (∑ s : Fin T, u s * (((R.E)ᵀ * pepDualQ R y - pepH R) *ᵥ z) s) = -(d + 1) := by
    rw [Finset.sum_eq_single t]
    · simp only [u, Pi.single_eq_same]
      change r * c = -(d + 1)
      simp only [r, div_mul_cancel₀ _ hc_ne]
    · intro s _ hst
      simp [u, hst]
    · simp
  have hquad' : 0 ≤ 0 + (-(d + 1)) + d := by
    simpa only [hsum1, hsum2] using hquad
  linarith

/-- **Cut inequality `\eqref{app-eq-cut}`** (Proposition `\ref{prop-harmonic}`): for every
dual-feasible `y` and every cutoff round `k : Fin T`,
`(1 / 4) * ∑ t ≥ k, h_{t,k}^2 / λ_t ≤ Υ`. -/
theorem harmonic_cut_inequality {T : ℕ} (R : ReducedScheme T) {y : PepConstraintIdx R → ℝ}
    (hy : IsPepDualFeasible R y) (k : Fin T) :
    (1 / 4 : ℝ) * ∑ t : Fin T,
      (if k.1 ≤ t.1 then (staleMass R t k) ^ 2 / pepDualLambda y t else 0) ≤
      ∑ i : Fin (R.m + 2), ∑ j : Fin (R.m + 2), pepDualMu y i j := by
  have hy_nonneg : ∀ l, 0 ≤ y l := (isPepDualFeasible_iff.mp hy).1
  obtain ⟨z, hz_last, hz_zero, hz_bounds, hz_harm⟩ :=
    lemma_harmonic_potential_existence R y hy_nonneg k
  let c : Fin T → ℝ := fun t ↦ (((R.E)ᵀ * pepDualQ R y - pepH R) *ᵥ z) t
  let u : Fin T → ℝ := fun t ↦ if k.1 ≤ t.1 then -(c t) / (2 * pepDualLambda y t) else 0
  have hquad := pepDualMatrix_quad_nonneg hy u z
  have hbeta := (harmonic_beta_cancellation R y k hz_zero hz_harm).2
  have hP := pepDualP_quad_le R hy_nonneg hz_bounds
  have hcomb : (∑ t : Fin T, (pepDualLambda y t * (u t) ^ 2 + u t * c t)) =
      -(1 / 4 : ℝ) * ∑ t : Fin T, if k.1 ≤ t.1 then (c t) ^ 2 / pepDualLambda y t else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases ht : k.1 ≤ t.1
    · have hlam_ne : pepDualLambda y t ≠ 0 := (pepDualLambda_pos R hy t).ne'
      simp only [u, ht, ↓reduceIte]
      field_simp
      ring
    · simp only [u, ht, ↓reduceIte, mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
  rw [Finset.sum_add_distrib] at hcomb
  have hcut_c : (1 / 4 : ℝ) * ∑ t : Fin T,
      (if k.1 ≤ t.1 then (c t) ^ 2 / pepDualLambda y t else 0) ≤
      ∑ i : Fin (R.m + 2), ∑ j : Fin (R.m + 2), pepDualMu y i j := by
    change 0 ≤ (∑ t : Fin T, pepDualLambda y t * (u t) ^ 2) + (∑ t : Fin T, u t * c t) + _
      at hquad
    linarith [hquad, hbeta, hP, hcomb]
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_) (by norm_num))
    hcut_c
  split_ifs with ht
  · have hst := harmonic_eta_cancellation R y k hz_last hz_zero hz_bounds hz_harm ht
    have hsq : (staleMass R t k) ^ 2 ≤ (c t) ^ 2 := by
      have h0 := staleMass_nonneg R t k
      nlinarith
    exact div_le_div_of_nonneg_right hsq (pepDualLambda_pos R hy t).le
  · exact le_rfl

/-- Every feasible dual objective bounds `temporalBound R` from above
(Proposition `\ref{prop-harmonic}`). -/
theorem temporalBound_le_pepDualObj {T : ℕ} (R : ReducedScheme T) {y : PepConstraintIdx R → ℝ}
    (hy : IsPepDualFeasible R y) : temporalBound R ≤ pepDualObj R y := by
  have hy_nonneg : ∀ l, 0 ≤ y l := (isPepDualFeasible_iff.mp hy).1
  let Λ : ℝ := ∑ t : Fin T, pepDualLambda y t
  let Υ : ℝ := ∑ i : Fin (R.m + 2), ∑ j : Fin (R.m + 2), pepDualMu y i j
  have hobj : pepDualObj R y = Λ + Υ := pepDualObj_eq_sum R y
  have hΛ_nonneg : 0 ≤ Λ := Finset.sum_nonneg fun t _ ↦ (pepDualLambda_pos R hy t).le
  have hΥ_nonneg : 0 ≤ Υ :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ pepDualMu_nonneg hy_nonneg i j
  by_cases hT : T = 0
  · subst hT
    have htb : temporalBound R = 0 := by simp [temporalBound_def]
    rw [htb, hobj]
    exact add_nonneg hΛ_nonneg hΥ_nonneg
  · have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
    have hsum_cut : (1 / 4 : ℝ) * ∑ t : Fin T, staleMassSqSum R t / pepDualLambda y t ≤
        (T : ℝ) * Υ := by
      have h1 : (∑ k : Fin T, (1 / 4 : ℝ) * ∑ t : Fin T,
          if k.1 ≤ t.1 then (staleMass R t k) ^ 2 / pepDualLambda y t else 0) ≤
          ∑ _k : Fin T, Υ :=
        Finset.sum_le_sum fun k _ ↦ harmonic_cut_inequality R hy k
      have hLHS : (∑ k : Fin T, (1 / 4 : ℝ) * ∑ t : Fin T,
          if k.1 ≤ t.1 then (staleMass R t k) ^ 2 / pepDualLambda y t else 0) =
          (1 / 4 : ℝ) * ∑ t : Fin T, staleMassSqSum R t / pepDualLambda y t := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [staleMassSqSum_def, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs <;> simp [zero_div]
      have hRHS : (∑ _k : Fin T, Υ) = (T : ℝ) * Υ := by simp
      rw [hLHS, hRHS] at h1
      exact h1
    have hdiv_bound : (∑ t : Fin T, staleMassSqSum R t / pepDualLambda y t) ≤
        4 * (T : ℝ) * Υ := by
      linarith
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin T))
      (fun t ↦ Real.sqrt (staleMassSqSum R t / pepDualLambda y t))
      (fun t ↦ Real.sqrt (pepDualLambda y t))
    have hprod_eq : (∑ t : Fin T, Real.sqrt (staleMassSqSum R t / pepDualLambda y t) *
        Real.sqrt (pepDualLambda y t)) = ∑ t : Fin T, Real.sqrt (staleMassSqSum R t) := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hlam_pos := pepDualLambda_pos R hy t
      rw [← Real.sqrt_mul (div_nonneg (staleMassSqSum_nonneg R t) hlam_pos.le),
        div_mul_cancel₀ _ hlam_pos.ne']
    have hsq1 : (∑ t : Fin T, (Real.sqrt (staleMassSqSum R t / pepDualLambda y t)) ^ 2) =
        ∑ t : Fin T, staleMassSqSum R t / pepDualLambda y t :=
      Finset.sum_congr rfl fun t _ ↦
        Real.sq_sqrt (div_nonneg (staleMassSqSum_nonneg R t) (pepDualLambda_pos R hy t).le)
    have hsq2 : (∑ t : Fin T, (Real.sqrt (pepDualLambda y t)) ^ 2) = Λ :=
      Finset.sum_congr rfl fun t _ ↦ Real.sq_sqrt (pepDualLambda_pos R hy t).le
    rw [hprod_eq, hsq1, hsq2] at hcs
    have hsq_bound : (∑ t : Fin T, Real.sqrt (staleMassSqSum R t)) ^ 2 ≤
        (Real.sqrt (T : ℝ) * (Λ + Υ)) ^ 2 := by
      have h1 : (∑ t : Fin T, staleMassSqSum R t / pepDualLambda y t) * Λ ≤
          (4 * (T : ℝ) * Υ) * Λ := mul_le_mul_of_nonneg_right hdiv_bound hΛ_nonneg
      have h2 : 4 * Υ * Λ ≤ (Λ + Υ) ^ 2 := by nlinarith [sq_nonneg (Λ - Υ)]
      have h3 : (4 * (T : ℝ) * Υ) * Λ ≤ (T : ℝ) * (Λ + Υ) ^ 2 := by
        calc (4 * (T : ℝ) * Υ) * Λ = (T : ℝ) * (4 * Υ * Λ) := by ring
          _ ≤ (T : ℝ) * (Λ + Υ) ^ 2 := mul_le_mul_of_nonneg_left h2 hT_pos.le
      have h4 : (T : ℝ) * (Λ + Υ) ^ 2 = (Real.sqrt (T : ℝ) * (Λ + Υ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hT_pos.le]
      exact (hcs.trans h1).trans (h3.trans_eq h4)
    have hsum_le : (∑ t : Fin T, Real.sqrt (staleMassSqSum R t)) ≤ Real.sqrt (T : ℝ) * (Λ + Υ) :=
      le_of_sq_le_sq hsq_bound (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg hΛ_nonneg hΥ_nonneg))
    have hmul := mul_le_mul_of_nonneg_left hsum_le
      (Real.rpow_nonneg hT_pos.le (-(1 / 2 : ℝ)))
    have hT_cancel : (T : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (T : ℝ) = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hT_pos]
      norm_num
    rw [← temporalBound_def, ← mul_assoc, hT_cancel, one_mul, ← hobj] at hmul
    exact hmul

/-- **Temporal lower bound `\eqref{app-eq-temporal-bound}`** (Proposition `\ref{prop-harmonic}`):
`temporalBound R ≤ pepPrimalValue R`. -/
theorem temporalBound_le_pepPrimalValue {T : ℕ} (R : ReducedScheme T) :
    temporalBound R ≤ pepPrimalValue R :=
  le_pepPrimalValue_of_forall_dual fun _ hy ↦ temporalBound_le_pepDualObj R hy

/-- **Proposition `\ref{prop-harmonic}` (Harmonic bound)**: every dual-feasible point satisfies
`0 < pepDualLambda y t` for all `t`, the cut inequality `\eqref{app-eq-cut}` for all `k`, and
`temporalBound R ≤ pepDualObj R y`; consequently `temporalBound R ≤ pepPrimalValue R`
(`\eqref{app-eq-temporal-bound}`). -/
theorem proposition_harmonic {T : ℕ} (R : ReducedScheme T) :
    (∀ y : PepConstraintIdx R → ℝ, IsPepDualFeasible R y →
      (∀ t : Fin T, 0 < pepDualLambda y t) ∧
      (∀ k : Fin T, (1 / 4 : ℝ) * ∑ t : Fin T,
        (if k.1 ≤ t.1 then (staleMass R t k) ^ 2 / pepDualLambda y t else 0) ≤
        ∑ i : Fin (R.m + 2), ∑ j : Fin (R.m + 2), pepDualMu y i j) ∧
      temporalBound R ≤ pepDualObj R y) ∧
    temporalBound R ≤ pepPrimalValue R :=
  ⟨fun _ hy ↦ ⟨pepDualLambda_pos R hy, harmonic_cut_inequality R hy,
      temporalBound_le_pepDualObj R hy⟩,
    temporalBound_le_pepPrimalValue R⟩

end HarmonicBound

end Papers.arxiv_2609_38375
