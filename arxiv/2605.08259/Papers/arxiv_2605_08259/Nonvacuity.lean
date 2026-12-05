module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pete Rigas, "Multiplayer parallel
   repetition without dependency-breaking and anchoring variables: monotonic, concave
   amplification", arXiv:2605.08259 (v1), https://arxiv.org/abs/2605.08259. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_08259.QuantumGames

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite Game Witnesses, Entangled GHZ Strategy, and Joint Non-Vacuity

Constructs canonical finite multiplayer nonlocal games and strategies used both for non-vacuity
verification and for the formal refutations in `Refutations.lean`:
1. `coinPMF`, `singlePointGame`, `constProbGame`, `constProbStrategy`: reusable `Fin 2`-alphabet
   3-player games with closed-form `quantumOptimalValue` and `parallelRepetition` optimal value.
2. `exists_nontrivial_quantumStrategy`: a genuine 3-qubit GHZ entangled strategy (`dim _ = 2`)
   achieving winning probability `1` on a 3-player Mermin–GHZ game on which every classical
   deterministic strategy achieves at most `7 / 8`.
3. `singlePointGame_amplification_systems` and `standingHypotheses_inhabited`: joint non-vacuity
   witness showing that `ParamConditions`, concavity/monotonicity/nonnegativity/`0 < ψ_i 1` of
   `ψ_i`, `SingleCoordAmplification`, and `AmplificationSystemOne` are simultaneously inhabited on a
   non-degenerate game (`0 < quantumOptimalValue G < 1`).

## Main declarations

- `Papers.arxiv_2605_08259.coinPMF`, `Papers.arxiv_2605_08259.singlePointGame`,
  `Papers.arxiv_2605_08259.constProbGame`, `Papers.arxiv_2605_08259.constProbStrategy`:
  finite 3-player game and strategy constructors.
- `Papers.arxiv_2605_08259.exists_nontrivial_quantumStrategy`: genuine `dim = 2` entangled GHZ
  quantum strategy witness with strict quantum advantage (`1 > 7 / 8`).
- `Papers.arxiv_2605_08259.standingHypotheses_inhabited`: joint non-vacuity witness for the
  standing hypotheses of Section 2.

## Source correspondence

Supports the game-theoretic framework in `sn-article.tex`,
Sections 1.1 and 2.1 (`L181–392`, `L1127–1170`).

## Formalization Notes

None for the non-vacuity witnesses in this file; Section 2 refutations are proved in
`Refutations.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_08259

open scoped BigOperators ComplexOrder ENNReal MatrixOrder
open ProbabilityTheory

/-! ### 1. Finite probability and 3-player nonlocal game constructors -/

section GameConstructors

private lemma coinPMF_sum {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∑ i : Fin 2, (if i = 0 then ENNReal.ofReal r else ENNReal.ofReal (1 - r)) = 1 := by
  rw [Fin.sum_univ_two]
  simp only [↓reduceIte, Fin.isValue, one_ne_zero]
  rw [← ENNReal.ofReal_add hr0 (sub_nonneg.mpr hr1), add_sub_cancel, ENNReal.ofReal_one]

/-- Two-outcome probability mass function placing mass `r` on `0` and `1 - r` on `1`. -/
def coinPMF (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : PMF (Fin 2) :=
  PMF.ofFintype (fun i ↦ if i = 0 then ENNReal.ofReal r else ENNReal.ofReal (1 - r))
    (coinPMF_sum hr0 hr1)

/-- Evaluation of `coinPMF` at `0`. -/
@[simp]
lemma toReal_coinPMF_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (coinPMF r hr0 hr1 0).toReal = r := by
  rw [coinPMF, PMF.ofFintype_apply]
  simp [ENNReal.toReal_ofReal hr0]

/-- Evaluation of `coinPMF` at `1`. -/
@[simp]
lemma toReal_coinPMF_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (coinPMF r hr0 hr1 1).toReal = 1 - r := by
  rw [coinPMF, PMF.ofFintype_apply]
  simp [ENNReal.toReal_ofReal (sub_nonneg.mpr hr1)]

/-- Product PMF evaluation helper for `Fin 3`. -/
lemma toReal_prodPMF_fin3 {Q : Fin 3 → Type*} [∀ i, Fintype (Q i)]
    (p : ∀ i, PMF (Q i)) (q : ∀ i, Q i) :
    (prodPMF p q).toReal = (p 0 (q 0)).toReal * (p 1 (q 1)).toReal * (p 2 (q 2)).toReal := by
  rw [toReal_prodPMF_apply, Fin.prod_univ_three]

/-- Concavity of `t ↦ min (t / c) 1` on `[0, 1]` for any `c : ℝ`. -/
lemma concaveOn_min_linear {c : ℝ} :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun t ↦ min (t / c) 1) := by
  refine ⟨convex_Icc 0 1, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [le_min_iff]
  refine ⟨?_, ?_⟩
  · have hlin : (a • x + b • y) / c = a * (x / c) + b * (y / c) := by
      simp only [smul_eq_mul]; ring
    rw [hlin]
    simp only [smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)
  · simp only [smul_eq_mul]
    calc a * min (x / c) 1 + b * min (y / c) 1
        ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
      _ = 1 := by linarith

/-- Monotonicity of `t ↦ min (t / c) 1` on `[0, 1]` for `c > 0`. -/
lemma monotoneOn_min_linear {c : ℝ} (hc : 0 < c) :
    MonotoneOn (fun t : ℝ ↦ min (t / c) 1) (Set.Icc (0 : ℝ) 1) :=
  fun _ _ _ _ hxy ↦ min_le_min (div_le_div_of_nonneg_right hxy hc.le) le_rfl

/-- Three-player binary game accepting only the all-zero question and answer profile `(0, 0)`. -/
abbrev singlePointGame (r : Fin 3 → ℝ) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1) :
    MultiplayerGame 3 where
  Q _ := Fin 2
  A _ := Fin 2
  dist i := coinPMF (r i) (hr0 i) (hr1 i)
  pred q a := decide (q = 0 ∧ a = 0)

/-- Product question probability of `0` in `singlePointGame`. -/
lemma singlePointGame_dist_zero {r : Fin 3 → ℝ} (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1) :
    (prodPMF (singlePointGame r hr0 hr1).dist 0).toReal = r 0 * r 1 * r 2 := by
  rw [toReal_prodPMF_fin3]
  simp [singlePointGame]

private lemma quantumWinProb_singlePointGame_le {r : Fin 3 → ℝ} (hr0 : ∀ i, 0 ≤ r i)
    (hr1 : ∀ i, r i ≤ 1) (S : QuantumStrategy (singlePointGame r hr0 hr1)) :
    quantumWinProb (singlePointGame r hr0 hr1) S ≤ r 0 * r 1 * r 2 := by
  classical
  let G := singlePointGame r hr0 hr1
  have hcond_zero : ∀ q : Fin 3 → Fin 2, q ≠ 0 → quantumCondWinProb G S q = 0 := by
    intro q hq
    rw [quantumCondWinProb_def]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hfalse : G.pred q a = false := by
      simp [G, hq]
    simp [hfalse]
  rw [quantumWinProb_def, multJointExp_def]
  have hsum : (∑ q : Fin 3 → Fin 2, (prodPMF G.dist q).toReal * quantumCondWinProb G S q) =
      (prodPMF G.dist 0).toReal * quantumCondWinProb G S 0 := by
    refine Finset.sum_eq_single 0 (fun q _ hq ↦ ?_) (fun h ↦ (h (Finset.mem_univ 0)).elim)
    rw [hcond_zero q hq, mul_zero]
  rw [hsum]
  calc (prodPMF G.dist 0).toReal * quantumCondWinProb G S 0
      ≤ (prodPMF G.dist 0).toReal * 1 :=
        mul_le_mul_of_nonneg_left (quantumCondWinProb_le_one G S 0) ENNReal.toReal_nonneg
    _ = r 0 * r 1 * r 2 := by
        rw [mul_one]
        exact singlePointGame_dist_zero hr0 hr1

/-- Exact quantum optimal value of `singlePointGame`: `r 0 * r 1 * r 2`. -/
lemma quantumOptimalValue_singlePointGame {r : Fin 3 → ℝ} (hr0 : ∀ i, 0 ≤ r i)
    (hr1 : ∀ i, r i ≤ 1) :
    quantumOptimalValue (singlePointGame r hr0 hr1) = r 0 * r 1 * r 2 := by
  let G := singlePointGame r hr0 hr1
  apply le_antisymm
  · exact quantumOptimalValue_le_of_forall G (quantumWinProb_singlePointGame_le hr0 hr1)
  · let f : Fin 3 → Fin 2 → Fin 2 := fun _ _ ↦ 0
    have hwin : quantumWinProb G (deterministicStrategy G f) = r 0 * r 1 * r 2 := by
      classical
      rw [quantumWinProb_def, multJointExp_def]
      have hterm : ∀ q : Fin 3 → Fin 2,
          (prodPMF G.dist q).toReal * quantumCondWinProb G (deterministicStrategy G f) q =
            if q = 0 then r 0 * r 1 * r 2 else 0 := by
        intro q
        rw [quantumCondWinProb_deterministicStrategy]
        by_cases hq : q = 0
        · subst hq
          have hpred : G.pred 0 (fun i ↦ f i ((0 : Fin 3 → Fin 2) i)) = true := by
            simp [G, f]; rfl
          rw [ite_eq_left rfl, ite_eq_left hpred, mul_one, singlePointGame_dist_zero]
        · have hpred : G.pred q (fun i ↦ f i (q i)) = false := by
            simp [G, hq]
          rw [ite_eq_right hq, hpred]
          simp
      simp_rw [hterm]
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    calc r 0 * r 1 * r 2 = quantumWinProb G (deterministicStrategy G f) := hwin.symm
      _ ≤ quantumOptimalValue G := quantumWinProb_le_quantumOptimalValue G _

private lemma prodPMF_parallelRepetition_singlePointGame_zero {r : Fin 3 → ℝ}
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1) (n : ℕ)
    (q0 : ∀ j, (parallelRepetition (singlePointGame r hr0 hr1) n).Q j)
    (hq0 : ∀ j k, q0 j k = (0 : Fin 2)) :
    (prodPMF (parallelRepetition (singlePointGame r hr0 hr1) n).dist q0).toReal =
      (r 0 * r 1 * r 2) ^ n := by
  rw [toReal_prodPMF_apply, Fin.prod_univ_three]
  have hfac (i : Fin 3) :
      ((parallelRepetition (singlePointGame r hr0 hr1) n).dist i (q0 i)).toReal = r i ^ n := by
    let qi : Fin n → Fin 2 := q0 i
    change (prodPMF (fun _ : Fin n ↦ (singlePointGame r hr0 hr1).dist i) qi).toReal = r i ^ n
    rw [toReal_prodPMF_apply]
    have hterm (k : Fin n) : ((singlePointGame r hr0 hr1).dist i (qi k)).toReal = r i := by
      change (coinPMF (r i) (hr0 i) (hr1 i) (q0 i k)).toReal = r i
      rw [hq0 i k, toReal_coinPMF_zero]
    simp [hterm]
  rw [hfac 0, hfac 1, hfac 2]
  ring

private lemma pred_parallelRepetition_singlePointGame_iff {r : Fin 3 → ℝ} (hr0 : ∀ i, 0 ≤ r i)
    (hr1 : ∀ i, r i ≤ 1) (n : ℕ)
    (q : ∀ i, Fin n → (singlePointGame r hr0 hr1).Q i)
    (a : ∀ i, Fin n → (singlePointGame r hr0 hr1).A i) :
    (parallelRepetition (singlePointGame r hr0 hr1) n).pred q a = true ↔
      q = (fun _ _ ↦ (0 : Fin 2)) ∧ a = (fun _ _ ↦ (0 : Fin 2)) := by
  rw [parallelRepetition_pred, decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨funext fun i ↦ funext fun k ↦ ?_, funext fun i ↦ funext fun k ↦ ?_⟩
    · have hk := h k
      simp only [decide_eq_true_eq] at hk
      exact congr_fun hk.1 i
    · have hk := h k
      simp only [decide_eq_true_eq] at hk
      exact congr_fun hk.2 i
  · rintro ⟨rfl, rfl⟩ _
    simp only [decide_eq_true_eq]
    exact ⟨rfl, rfl⟩

/-- Exact quantum optimal value of `parallelRepetition (singlePointGame r hr0 hr1) n`:
`(r 0 * r 1 * r 2) ^ n`. -/
lemma quantumOptimalValue_parallelRepetition_singlePointGame {r : Fin 3 → ℝ}
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1) {n : ℕ} :
    quantumOptimalValue (parallelRepetition (singlePointGame r hr0 hr1) n) =
      (r 0 * r 1 * r 2) ^ n := by
  classical
  let G := singlePointGame r hr0 hr1
  let Gn := parallelRepetition G n
  let q0 : ∀ i, Gn.Q i := fun _ _ ↦ (0 : Fin 2)
  let a0 : ∀ i, Gn.A i := fun _ _ ↦ (0 : Fin 2)
  have hpred_zero_iff (q : ∀ i, Gn.Q i) (a : ∀ i, Gn.A i) :
      Gn.pred q a = true ↔ q = q0 ∧ a = a0 :=
    pred_parallelRepetition_singlePointGame_iff hr0 hr1 n q a
  apply le_antisymm
  · refine quantumOptimalValue_le_of_forall Gn fun S ↦ ?_
    have hcond_zero : ∀ q : ∀ i, Gn.Q i, q ≠ q0 → quantumCondWinProb Gn S q = 0 := by
      intro q hq
      rw [quantumCondWinProb_def]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hfalse : Gn.pred q a = false := Bool.eq_false_iff.mpr fun ht ↦
        hq ((hpred_zero_iff q a).mp ht).1
      simp [hfalse]
    rw [quantumWinProb_def, multJointExp_def]
    have hsum : (∑ q : ∀ i, Gn.Q i, (prodPMF Gn.dist q).toReal * quantumCondWinProb Gn S q) =
        (prodPMF Gn.dist q0).toReal * quantumCondWinProb Gn S q0 := by
      refine Finset.sum_eq_single q0 (fun q _ hq ↦ ?_) (fun h ↦ (h (Finset.mem_univ q0)).elim)
      rw [hcond_zero q hq, mul_zero]
    rw [hsum]
    calc (prodPMF Gn.dist q0).toReal * quantumCondWinProb Gn S q0
        ≤ (prodPMF Gn.dist q0).toReal * 1 :=
          mul_le_mul_of_nonneg_left (quantumCondWinProb_le_one Gn S q0) ENNReal.toReal_nonneg
      _ = (r 0 * r 1 * r 2) ^ n := by
          rw [mul_one]
          exact prodPMF_parallelRepetition_singlePointGame_zero hr0 hr1 n q0 (fun _ _ ↦ rfl)
  · let f : ∀ i, Gn.Q i → Gn.A i := fun _ _ _ ↦ 0
    have hwin : quantumWinProb Gn (deterministicStrategy Gn f) = (r 0 * r 1 * r 2) ^ n := by
      rw [quantumWinProb_def, multJointExp_def]
      have hterm : ∀ q : ∀ i, Gn.Q i,
          (prodPMF Gn.dist q).toReal * quantumCondWinProb Gn (deterministicStrategy Gn f) q =
            if q = q0 then (r 0 * r 1 * r 2) ^ n else 0 := by
        intro q
        rw [quantumCondWinProb_deterministicStrategy]
        by_cases hq : q = q0
        · subst hq
          have hpred : Gn.pred q0 (fun i ↦ f i (q0 i)) = true :=
            (hpred_zero_iff q0 _).mpr ⟨rfl, funext fun _ ↦ funext fun _ ↦ rfl⟩
          rw [ite_eq_left rfl, ite_eq_left hpred, mul_one]
          exact prodPMF_parallelRepetition_singlePointGame_zero hr0 hr1 n q0 (fun _ _ ↦ rfl)
        · have hpred : Gn.pred q (fun i ↦ f i (q i)) = false :=
            Bool.eq_false_iff.mpr fun ht ↦ hq ((hpred_zero_iff q _).mp ht).1
          rw [ite_eq_right hq, hpred]
          simp
      simp_rw [hterm]
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    calc (r 0 * r 1 * r 2) ^ n = quantumWinProb Gn (deterministicStrategy Gn f) := hwin.symm
      _ ≤ quantumOptimalValue Gn := quantumWinProb_le_quantumOptimalValue Gn _

private lemma singlePointGame_coordInnerExp_zero_of_ne {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (S : QuantumStrategy (singlePointGame (fun _ ↦ s) (fun _ ↦ hs0) (fun _ ↦ hs1)))
    {i j : Fin 3} (hji : j ≠ i) {q : Fin 3 → Fin 2} (hqj : q j ≠ 0) :
    coordInnerExp (singlePointGame (fun _ ↦ s) _ _).dist i
      (quantumCondWinProb _ S) (restrictOther i q) = 0 := by
  let G := singlePointGame (fun _ ↦ s) (fun _ ↦ hs0) (fun _ ↦ hs1)
  rw [coordInnerExp_def]
  refine Finset.sum_eq_zero fun qi _ ↦ ?_
  have hne : extendProfile i qi (restrictOther i q) ≠ 0 := by
    intro h0
    have hcomp := congr_fun h0 j
    rw [extendProfile_ne hji, restrictOther_apply] at hcomp
    exact hqj hcomp
  have hcond : quantumCondWinProb G S (extendProfile i qi (restrictOther i q)) = 0 := by
    rw [quantumCondWinProb_def]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hfalse : G.pred (extendProfile i qi (restrictOther i q)) a = false := by
      simp [G, hne]
    simp [hfalse]
  dsimp only [G] at hcond
  rw [hcond, mul_zero]

/-- Verification of both `SingleCoordAmplification` and `AmplificationSystemOne` on
`singlePointGame (fun _ ↦ s)` for every quantum strategy `S`. -/
lemma singlePointGame_amplification_systems {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ε δ : Fin 3 → ℝ) (hδ0 : ∀ j, 0 < δ j) (hδ1 : ∀ j, δ j ≤ 1)
    (ψ : Fin 3 → ℝ → ℝ) (hψ0 : ∀ i, ψ i 0 = 0)
    (hψ_mono : ∀ i, MonotoneOn (ψ i) (Set.Icc 0 1))
    (hψ_nn : ∀ i, ∀ t ∈ Set.Icc 0 1, 0 ≤ ψ i t)
    (hψ1 : ∀ i, ∀ t ∈ Set.Icc 0 1, ψ i t ≤ 1)
    (hψ_prod : ∀ i, ψ i (∏ j : Fin 3, if j.1 ≠ i.1 then δ j else 1) = 1)
    (hε_single : ∀ i, s ^ 2 ≤ ε i)
    (S : QuantumStrategy (singlePointGame (fun _ ↦ s) (fun _ ↦ hs0) (fun _ ↦ hs1))) :
    SingleCoordAmplification (singlePointGame (fun _ ↦ s) (fun _ ↦ hs0) (fun _ ↦ hs1)).dist
        (quantumCondWinProb _ S) ψ ε δ (le_refl 3) ∧
      AmplificationSystemOne (singlePointGame (fun _ ↦ s) (fun _ ↦ hs0) (fun _ ↦ hs1)).dist
        (quantumCondWinProb _ S) ψ ε δ (le_refl 3) := by
  classical
  let G := singlePointGame (fun _ ↦ s) (fun _ ↦ hs0) (fun _ ↦ hs1)
  have hcoord_mem (i : Fin 3) (q : Fin 3 → Fin 2) :
      coordInnerExp G.dist i (quantumCondWinProb G S) (restrictOther i q) ∈ Set.Icc 0 1 :=
    coordInnerExp_mem_Icc G.dist i (quantumCondWinProb_nonneg G S)
      (quantumCondWinProb_le_one G S) (restrictOther i q)
  have hprob_slice (i : Fin 3) :
      (∑ q : Fin 3 → Fin 2,
        if ∀ j : Fin 3, j ≠ i → q j = 0 then (prodPMF G.dist q).toReal else 0) = s ^ 2 := by
    have heq (q : Fin 3 → Fin 2) :
        (if ∀ j : Fin 3, j ≠ i → q j = 0 then (prodPMF G.dist q).toReal else 0) =
          ∏ j : Fin 3, if j ≠ i then (if q j = 0 then s else 0) else (G.dist j (q j)).toReal := by
      by_cases hq : ∀ j : Fin 3, j ≠ i → q j = 0
      · rw [ite_eq_left hq, toReal_prodPMF_apply]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        by_cases hji : j = i
        · subst hji; simp
        · rw [ite_eq_left hji, ite_eq_left (hq j hji), hq j hji]
          exact toReal_coinPMF_zero hs0 hs1
      · rw [ite_eq_right hq]
        push Not at hq
        obtain ⟨j₀, hj₀, hqj⟩ := hq
        refine (Finset.prod_eq_zero (Finset.mem_univ j₀) ?_).symm
        simp [hj₀, hqj]
    simp_rw [heq]
    rw [← Fintype.prod_sum fun j (qj : Fin 2) ↦
      if j ≠ i then (if qj = 0 then s else 0) else (G.dist j qj).toReal]
    have hfac (j : Fin 3) :
        (∑ qj : Fin 2, if j ≠ i then (if qj = 0 then s else 0) else (G.dist j qj).toReal) =
          if j ≠ i then s else 1 := by
      by_cases hji : j = i
      · subst hji
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        exact PMF.sum_toReal_eq_one (G.dist j)
      · simp only [ne_eq, hji, not_false_eq_true, ↓reduceIte]
        rw [Fin.sum_univ_two]
        simp
    simp_rw [hfac, Fin.prod_univ_three]
    fin_cases i <;> simp <;> ring
  rw [singleCoordAmplification_iff, amplificationSystemOne_iff]
  refine ⟨fun i ↦ ?_, fun {k} hk2 hk3 idx hidx ↦ ?_⟩
  · rw [multJointExp_def]
    have hterm_le (q : Fin 3 → Fin 2) :
        (prodPMF G.dist q).toReal *
            ψ i (coordInnerExp G.dist i (quantumCondWinProb G S) (restrictOther i q)) ≤
          if ∀ j : Fin 3, j ≠ i → q j = 0 then (prodPMF G.dist q).toReal else 0 := by
      by_cases hq : ∀ j : Fin 3, j ≠ i → q j = 0
      · rw [ite_eq_left hq]
        exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hψ1 i _ (hcoord_mem i q))
      · rw [ite_eq_right hq]
        push Not at hq
        obtain ⟨j₀, hj₀, hqj⟩ := hq
        rw [singlePointGame_coordInnerExp_zero_of_ne hs0 hs1 S hj₀ hqj, hψ0 i, mul_zero]
    calc ∑ q : Fin 3 → Fin 2, (prodPMF G.dist q).toReal *
            ψ i (coordInnerExp G.dist i (quantumCondWinProb G S) (restrictOther i q))
        ≤ ∑ q : Fin 3 → Fin 2,
            if ∀ j : Fin 3, j ≠ i → q j = 0 then (prodPMF G.dist q).toReal else 0 :=
          Finset.sum_le_sum fun q _ ↦ hterm_le q
      _ = s ^ 2 := hprob_slice i
      _ ≤ ε i := hε_single i
      _ = ε ⟨i.1, lt_of_lt_of_le i.2 (le_refl 3)⟩ *
            ψ i (∏ j : Fin 3, if j.1 ≠ i.1 then δ j else 1) := by
          rw [hψ_prod i, mul_one]
  · have hq0 : ∀ q : Fin 3 → Fin 2, q ≠ 0 →
        (∏ r : Fin k, ψ (idx r)
          (coordInnerExp G.dist (idx r) (quantumCondWinProb G S)
            (restrictOther (idx r) q))) = 0 := by
      intro q hq
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hq
      let r0 : Fin k := ⟨0, by omega⟩
      let r1 : Fin k := ⟨1, by omega⟩
      have hrne : r0 ≠ r1 := by simp [r0, r1, Fin.ext_iff]
      have hidx_ne : idx r0 ≠ idx r1 := fun h ↦ hrne (hidx h)
      have hex : ∃ r : Fin k, idx r ≠ j₀ := by
        by_cases h0 : idx r0 = j₀
        · exact ⟨r1, fun h1 ↦ hidx_ne (h0.trans h1.symm)⟩
        · exact ⟨r0, h0⟩
      obtain ⟨r, hr⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
      rw [singlePointGame_coordInnerExp_zero_of_ne hs0 hs1 S hr.symm hj₀, hψ0]
    have hprod_le0 :
        (∏ r : Fin k, ψ (idx r)
          (coordInnerExp G.dist (idx r) (quantumCondWinProb G S) (restrictOther (idx r) 0))) ≤ 1 :=
      Finset.prod_le_one₀ (fun r _ ↦ hψ_nn (idx r) _ (hcoord_mem (idx r) 0))
        (fun r _ ↦ hψ1 (idx r) _ (hcoord_mem (idx r) 0))
    have hterm_le (q : Fin 3 → Fin 2) :
        (prodPMF G.dist q).toReal *
            (∏ r : Fin k, ψ (idx r)
              (coordInnerExp G.dist (idx r) (quantumCondWinProb G S) (restrictOther (idx r) q))) ≤
          if q = 0 then s ^ 3 else 0 := by
      by_cases hq : q = 0
      · subst hq
        rw [ite_eq_left rfl, singlePointGame_dist_zero]
        have hs3 : s * s * s = s ^ 3 := by ring
        rw [hs3]
        exact mul_le_of_le_one_right (pow_nonneg hs0 3) hprod_le0
      · rw [ite_eq_right hq, hq0 q hq, mul_zero]
    have hLHS :
        multJointExp G.dist (fun q ↦ ∏ r : Fin k, ψ (idx r)
          (coordInnerExp G.dist (idx r) (quantumCondWinProb G S) (restrictOther (idx r) q))) ≤
          s ^ 3 := by
      rw [multJointExp_def]
      calc ∑ q : Fin 3 → Fin 2, (prodPMF G.dist q).toReal *
              (∏ r : Fin k, ψ (idx r) (coordInnerExp G.dist (idx r)
                (quantumCondWinProb G S) (restrictOther (idx r) q)))
          ≤ ∑ q : Fin 3 → Fin 2, if q = 0 then s ^ 3 else 0 :=
            Finset.sum_le_sum fun q _ ↦ hterm_le q
        _ = s ^ 3 := by
            rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    have hψ_sys (r : Fin k) :
        ψ (idx r) (∏ l : Fin 3, if ∀ s : Fin k, s ≤ r → l.1 ≠ (idx s).1 then δ l else 1) = 1 := by
      let P1 : ℝ := ∏ l : Fin 3, if l.1 ≠ (idx r).1 then δ l else 1
      let P2 : ℝ := ∏ l : Fin 3, if ∀ s : Fin k, s ≤ r → l.1 ≠ (idx s).1 then δ l else 1
      have hP1_mem : P1 ∈ Set.Icc 0 1 := by
        refine ⟨Finset.prod_nonneg fun l _ ↦ by split_ifs <;> linarith [hδ0 l], ?_⟩
        exact Finset.prod_le_one₀ (fun l _ ↦ by split_ifs <;> linarith [hδ0 l])
          (fun l _ ↦ by split_ifs <;> linarith [hδ1 l])
      have hP2_mem : P2 ∈ Set.Icc 0 1 := by
        refine ⟨Finset.prod_nonneg fun l _ ↦ by split_ifs <;> linarith [hδ0 l], ?_⟩
        exact Finset.prod_le_one₀ (fun l _ ↦ by split_ifs <;> linarith [hδ0 l])
          (fun l _ ↦ by split_ifs <;> linarith [hδ1 l])
      have hP1_le_P2 : P1 ≤ P2 := by
        refine Finset.prod_le_prod₀ (fun l _ ↦ by split_ifs <;> linarith [hδ0 l]) fun l _ ↦ ?_
        by_cases hl : l.1 = (idx r).1
        · have hnot : ¬ ∀ s : Fin k, s ≤ r → l.1 ≠ (idx s).1 := fun h ↦ h r le_rfl hl
          rw [ite_eq_right (not_not.mpr hl), ite_eq_right hnot]
        · rw [ite_eq_left hl]
          by_cases hall : ∀ s : Fin k, s ≤ r → l.1 ≠ (idx s).1
          · rw [ite_eq_left hall]
          · rw [ite_eq_right hall]
            exact hδ1 l
      have hmono := hψ_mono (idx r) hP1_mem hP2_mem hP1_le_P2
      dsimp only [P1, P2] at hmono
      rw [hψ_prod (idx r)] at hmono
      exact le_antisymm (hψ1 (idx r) P2 hP2_mem) hmono
    have hr0_lt : 0 < k := by omega
    let r0 : Fin k := ⟨0, hr0_lt⟩
    let r1 : Fin k := ⟨1, by omega⟩
    have hr01 : r0 ≠ r1 := by simp [r0, r1, Fin.ext_iff]
    have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt3_lt : Real.sqrt 3 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    have hsqrt_le : (Real.sqrt 3)⁻¹ ≤ (Real.sqrt (k : ℝ))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by exact_mod_cast hk3))
    have hsum_eps :
        2 * s ^ 2 ≤ ∑ r : Fin k, ε ⟨(idx r).1, lt_of_lt_of_le (idx r).2 (le_refl 3)⟩ := by
      have hge (r : Fin k) : s ^ 2 ≤ ε ⟨(idx r).1, lt_of_lt_of_le (idx r).2 (le_refl 3)⟩ :=
        hε_single _
      have hpair : 2 * s ^ 2 ≤
          (ε ⟨(idx r0).1, lt_of_lt_of_le (idx r0).2 (le_refl 3)⟩ +
            ε ⟨(idx r1).1, lt_of_lt_of_le (idx r1).2 (le_refl 3)⟩) := by
        linarith [hge r0, hge r1]
      have hsub : (Finset.sum ({r0, r1} : Finset (Fin k)) fun r ↦
            ε ⟨(idx r).1, lt_of_lt_of_le (idx r).2 (le_refl 3)⟩) ≤
          ∑ r : Fin k, ε ⟨(idx r).1, lt_of_lt_of_le (idx r).2 (le_refl 3)⟩ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun r _ _ ↦
          le_trans (sq_nonneg s) (hge r)
      rw [Finset.sum_pair hr01] at hsub
      exact le_trans hpair hsub
    have hs3_le_rhs : s ^ 3 ≤ (Real.sqrt 3)⁻¹ * (2 * s ^ 2) := by
      rw [← div_eq_inv_mul, le_div_iff₀ hsqrt3_pos]
      have hs3_le_s2 : s ^ 3 ≤ s ^ 2 := by nlinarith [sq_nonneg s]
      calc s ^ 3 * Real.sqrt 3
          ≤ s ^ 3 * 2 := mul_le_mul_of_nonneg_left hsqrt3_lt.le (pow_nonneg hs0 3)
        _ ≤ 2 * s ^ 2 := by linarith
    refine le_trans hLHS (le_trans hs3_le_rhs ?_)
    have hRHS_eq :
        (Real.sqrt (k : ℝ))⁻¹ * ∑ r : Fin k,
            ε ⟨(idx r).1, lt_of_lt_of_le (idx r).2 (le_refl 3)⟩ *
              ψ (idx r)
                (∏ l : Fin 3, if ∀ s : Fin k, s ≤ r → l.1 ≠ (idx s).1 then δ l else 1) =
          (Real.sqrt (k : ℝ))⁻¹ *
            ∑ r : Fin k, ε ⟨(idx r).1, lt_of_lt_of_le (idx r).2 (le_refl 3)⟩ := by
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hψ_sys r, mul_one]
    rw [hRHS_eq]
    calc (Real.sqrt 3)⁻¹ * (2 * s ^ 2)
        ≤ (Real.sqrt (k : ℝ))⁻¹ * (2 * s ^ 2) :=
          mul_le_mul_of_nonneg_right hsqrt_le (by positivity)
      _ ≤ (Real.sqrt (k : ℝ))⁻¹ *
            ∑ r : Fin k, ε ⟨(idx r).1, lt_of_lt_of_le (idx r).2 (le_refl 3)⟩ :=
          mul_le_mul_of_nonneg_left hsum_eps (inv_nonneg.mpr (Real.sqrt_nonneg _))

/-- Three-player game with answer predicate `a = 0`, used to realize constant conditional winning
probability `c ∈ [0, 1]`. -/
abbrev constProbGame (p : Fin 3 → PMF (Fin 2)) : MultiplayerGame 3 where
  Q _ := Fin 2
  A _ := Fin 2
  dist := p
  pred _ a := decide (a = 0)

/-- Product-state strategy achieving constant conditional winning probability `c ∈ [0, 1]` on
`constProbGame p`. -/
def constProbStrategy (p : Fin 3 → PMF (Fin 2)) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    QuantumStrategy (constProbGame p) where
  dim _ := 1
  rho := 1
  povm i _ a :=
    if i = 0 then
      if a = 0 then c • (1 : Matrix (Fin 1) (Fin 1) ℂ)
      else (1 - c) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
    else
      if a = 0 then 1 else 0
  isDensity := Matrix.isDensityMatrix_iff.mpr ⟨Matrix.PosSemidef.one, by simp⟩
  isPOVM i _ := by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl
    · refine ⟨fun a ↦ ?_, ?_⟩
      · have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
        rcases ha with rfl | rfl
        · dsimp only
          rw [ite_eq_left rfl, ite_eq_left rfl]
          exact (Matrix.PosSemidef.one (n := Fin 1) (R := ℂ)).smul hc0
        · dsimp only
          rw [ite_eq_left rfl, ite_eq_right (one_ne_zero : (1 : Fin 2) ≠ 0)]
          exact (Matrix.PosSemidef.one (n := Fin 1) (R := ℂ)).smul (sub_nonneg.mpr hc1)
      · rw [Fin.sum_univ_two]
        ext σ τ
        fin_cases σ; fin_cases τ
        simp [Complex.real_smul]
    · refine ⟨fun a ↦ ?_, ?_⟩
      · fin_cases a
        · exact Matrix.PosSemidef.one
        · exact Matrix.PosSemidef.zero
      · rw [Fin.sum_univ_two]; simp
    · refine ⟨fun a ↦ ?_, ?_⟩
      · fin_cases a
        · exact Matrix.PosSemidef.one
        · exact Matrix.PosSemidef.zero
      · rw [Fin.sum_univ_two]; simp

/-- Constant conditional winning probability of `constProbStrategy`. -/
lemma quantumCondWinProb_constProbStrategy (p : Fin 3 → PMF (Fin 2)) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (q : Fin 3 → Fin 2) :
    quantumCondWinProb (constProbGame p) (constProbStrategy p hc0 hc1) q = c := by
  classical
  let S := constProbStrategy p hc0 hc1
  have hdim : ∀ i, S.dim i = 1 := fun _ ↦ rfl
  have hrho : S.rho = 1 := rfl
  have hzero :
      RCLike.re ((Matrix.piKronecker (fun i ↦ S.povm i (q i) 0) * S.rho).trace) = c := by
    rw [hrho, mul_one]
    let σ₀ : ∀ i : Fin 3, Fin (S.dim i) := fun i ↦ ⟨0, by rw [hdim i]; omega⟩
    have huniq : ∀ σ : ∀ i : Fin 3, Fin (S.dim i), σ = σ₀ := by
      intro σ
      ext i
      have hi : S.dim i = 1 := hdim i
      omega
    have hsub : Subsingleton (∀ i : Fin 3, Fin (S.dim i)) :=
      ⟨fun x y ↦ (huniq x).trans (huniq y).symm⟩
    simp only [Matrix.trace, Matrix.diag_apply]
    have hdiag : (∑ σ : ∀ i : Fin 3, Fin (S.dim i),
        (Matrix.piKronecker (fun i ↦ S.povm i (q i) 0)) σ σ) =
        (Matrix.piKronecker (fun i ↦ S.povm i (q i) 0)) σ₀ σ₀ :=
      Fintype.sum_subsingleton _ σ₀
    rw [hdiag, Matrix.piKronecker_apply, Fin.prod_univ_three]
    have h0 : S.povm 0 (q 0) 0 (σ₀ 0) (σ₀ 0) = (c : ℂ) := by
      change (c • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0 = (c : ℂ)
      simp [Complex.real_smul]
    have h1 : S.povm 1 (q 1) 0 (σ₀ 1) (σ₀ 1) = 1 := by
      change (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = 1
      simp
    have h2 : S.povm 2 (q 2) 0 (σ₀ 2) (σ₀ 2) = 1 := by
      change (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = 1
      simp
    rw [h0, h1, h2, mul_one, mul_one]
    simp
  rw [quantumCondWinProb_def]
  have hsum : (∑ a : Fin 3 → Fin 2,
      if (constProbGame p).pred q a then
        RCLike.re ((Matrix.piKronecker (fun i ↦ S.povm i (q i) (a i)) * S.rho).trace)
      else 0) = ∑ a : Fin 3 → Fin 2, if a = 0 then c else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    change (if decide (a = 0) = true then
        RCLike.re ((Matrix.piKronecker (fun i ↦ S.povm i (q i) (a i)) * S.rho).trace)
      else 0) = if a = 0 then c else 0
    by_cases ha : a = 0
    · subst ha
      simp only [decide_true, ↓reduceIte, Pi.zero_apply]
      exact hzero
    · simp [ha]
  rw [hsum, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]

end GameConstructors

/-! ### 2. Genuine 3-qubit GHZ entangled strategy and joint non-vacuity -/

section NonVacuityWitnesses

private abbrev ghzGame : MultiplayerGame 3 where
  Q _ := Fin 2
  A _ := Fin 2
  dist _ := coinPMF (1 / 2) (by norm_num) (by norm_num)
  pred q a :=
    if (q 0).1 + (q 1).1 + (q 2).1 = 0 then
      decide (((a 0).1 + (a 1).1 + (a 2).1) % 2 = 0)
    else if (q 0).1 + (q 1).1 + (q 2).1 = 2 then
      decide (((a 0).1 + (a 1).1 + (a 2).1) % 2 = 1)
    else true

private def ghzStateVec : (Fin 3 → Fin 2) → ℂ :=
  fun q ↦ if q = 0 ∨ q = (fun _ ↦ 1) then 1 else 0

private def ghzVecX (a : Fin 2) : Fin 2 → ℂ :=
  fun x ↦ if a = 0 then 1 else if x = 0 then 1 else -1

private def ghzVecY (a : Fin 2) : Fin 2 → ℂ :=
  fun x ↦ if x = 0 then 1 else if a = 0 then Complex.I else -Complex.I

private def ghzPOVM (q a : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  (2⁻¹ : ℝ) •
    if q = 0 then Matrix.vecMulVec (ghzVecX a) (star (ghzVecX a))
    else Matrix.vecMulVec (ghzVecY a) (star (ghzVecY a))

private def ghzStrategy : QuantumStrategy ghzGame where
  dim _ := 2
  rho := (2⁻¹ : ℝ) • Matrix.vecMulVec ghzStateVec (star ghzStateVec)
  povm _ := ghzPOVM
  isDensity := Matrix.isDensityMatrix_iff.mpr <| by
    refine ⟨(Matrix.posSemidef_vecMulVec_self_star ghzStateVec).smul (by norm_num), ?_⟩
    rw [Matrix.trace_smul, Complex.real_smul]
    have htr : (Matrix.vecMulVec ghzStateVec (star ghzStateVec)).trace = 2 := by
      let q0 : Fin 3 → Fin 2 := 0
      let q1 : Fin 3 → Fin 2 := fun _ ↦ 1
      have hsplit : (∑ q : Fin 3 → Fin 2, ghzStateVec q * star (ghzStateVec q)) =
          ghzStateVec q0 * star (ghzStateVec q0) + ghzStateVec q1 * star (ghzStateVec q1) := by
        have hne : q0 ≠ q1 := fun h ↦ by
          have h0 := congr_fun h 0
          simp [q0, q1] at h0
        have hrest : ∀ q ∈ Finset.univ, q ∉ ({q0, q1} : Finset (Fin 3 → Fin 2)) →
            ghzStateVec q * star (ghzStateVec q) = 0 := by
          intro q _ hq
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
          simp [ghzStateVec, q0, q1, hq.1, hq.2]
        rw [← Finset.sum_subset (Finset.subset_univ ({q0, q1} : Finset (Fin 3 → Fin 2))) hrest,
          Finset.sum_pair hne]
      change (∑ q : Fin 3 → Fin 2, ghzStateVec q * star (ghzStateVec q)) = 2
      rw [hsplit]
      norm_num [ghzStateVec, q0, q1]
    rw [htr]
    norm_num
  isPOVM _ q := by
    refine ⟨fun a ↦ ?_, ?_⟩
    · dsimp only [ghzPOVM]
      split_ifs
      · exact (Matrix.posSemidef_vecMulVec_self_star _).smul (by norm_num)
      · exact (Matrix.posSemidef_vecMulVec_self_star _).smul (by norm_num)
    · rw [Fin.sum_univ_two]
      ext i j
      fin_cases q <;> fin_cases i <;> fin_cases j <;>
        simp [ghzPOVM, ghzVecX, ghzVecY, Matrix.vecMulVec_apply] <;> norm_num

private def ghzPhase (q a : Fin 2) : ℂ :=
  if q = 0 then (if a = 0 then 1 else -1) else (if a = 0 then -Complex.I else Complex.I)

private lemma ghzPhase_prod_neg_one {q0 q1 q2 a0 a1 a2 : Fin 2}
    (h0 : q0.1 + q1.1 + q2.1 = 0 → (a0.1 + a1.1 + a2.1) % 2 ≠ 0)
    (h2 : q0.1 + q1.1 + q2.1 = 2 → (a0.1 + a1.1 + a2.1) % 2 ≠ 1)
    (hsum : q0.1 + q1.1 + q2.1 = 0 ∨ q0.1 + q1.1 + q2.1 = 2) :
    ghzPhase q0 a0 * ghzPhase q1 a1 * ghzPhase q2 a2 = -1 ∧
      star (ghzPhase q0 a0) * star (ghzPhase q1 a1) * star (ghzPhase q2 a2) = -1 := by
  fin_cases q0 <;> fin_cases q1 <;> fin_cases q2 <;>
    fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;>
    simp_all [ghzPhase]

private lemma ghzStrategy_trace_zero_of_pred_false {q a : Fin 3 → Fin 2}
    (hfalse : ghzGame.pred q a = false) :
    RCLike.re ((Matrix.piKronecker (fun i ↦ ghzStrategy.povm i (q i) (a i)) *
      ghzStrategy.rho).trace) = 0 := by
  let q0 : Fin 3 → Fin 2 := 0
  let q1 : Fin 3 → Fin 2 := fun _ ↦ 1
  let rho0 : Matrix (Fin 3 → Fin 2) (Fin 3 → Fin 2) ℂ :=
    (2⁻¹ : ℝ) • Matrix.vecMulVec ghzStateVec (star ghzStateVec)
  have hbridge :
      (Matrix.piKronecker (fun i ↦ ghzStrategy.povm i (q i) (a i)) * ghzStrategy.rho).trace =
        (Matrix.piKronecker (fun i ↦ ghzPOVM (q i) (a i)) * rho0).trace := rfl
  rw [hbridge]
  have hrho_entry (x y : Fin 3 → Fin 2) :
      rho0 x y = if (x = q0 ∨ x = q1) ∧ (y = q0 ∨ y = q1) then (2⁻¹ : ℂ) else 0 := by
    by_cases hx : x = q0 ∨ x = q1 <;> by_cases hy : y = q0 ∨ y = q1 <;>
      simp [rho0, Matrix.vecMulVec_apply, ghzStateVec, q0, q1, hx, hy]
  have hsum_y (x : Fin 3 → Fin 2) :
      (∑ y : Fin 3 → Fin 2, Matrix.piKronecker (fun i ↦ ghzPOVM (q i) (a i)) x y * rho0 y x) =
        if x = q0 ∨ x = q1 then
          (2⁻¹ : ℂ) * (Matrix.piKronecker (fun i ↦ ghzPOVM (q i) (a i)) x q0 +
            Matrix.piKronecker (fun i ↦ ghzPOVM (q i) (a i)) x q1)
        else 0 := by
    split_ifs with hx
    · have hne : q0 ≠ q1 := fun h ↦ by
        have h0 := congr_fun h 0; simp [q0, q1] at h0
      have hsub : ∀ y ∈ Finset.univ, y ∉ ({q0, q1} : Finset (Fin 3 → Fin 2)) →
          Matrix.piKronecker (fun i ↦ ghzPOVM (q i) (a i)) x y * rho0 y x = 0 := by
        intro y _ hy
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        rw [hrho_entry y x]
        simp [hy.1, hy.2]
      rw [← Finset.sum_subset (Finset.subset_univ ({q0, q1} : Finset (Fin 3 → Fin 2))) hsub,
        Finset.sum_pair hne, hrho_entry q0 x, hrho_entry q1 x]
      simp [hx, mul_comm, mul_add]
    · refine Finset.sum_eq_zero fun y _ ↦ ?_
      rw [hrho_entry y x]
      simp [hx]
  have htr :
      (Matrix.piKronecker (fun i ↦ ghzPOVM (q i) (a i)) * rho0).trace =
        (2⁻¹ : ℂ) * (Matrix.piKronecker (fun i ↦ ghzPOVM (q i) (a i)) q0 q0 +
          Matrix.piKronecker (fun i ↦ ghzPOVM (q i) (a i)) q0 q1 +
          Matrix.piKronecker (fun i ↦ ghzPOVM (q i) (a i)) q1 q0 +
          Matrix.piKronecker (fun i ↦ ghzPOVM (q i) (a i)) q1 q1) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hsum_y]
    have hne : q0 ≠ q1 := fun h ↦ by
      have h0 := congr_fun h 0; simp [q0, q1] at h0
    have hsub : ∀ x ∈ Finset.univ, x ∉ ({q0, q1} : Finset (Fin 3 → Fin 2)) →
        (if x = q0 ∨ x = q1 then
          (2⁻¹ : ℂ) * (Matrix.piKronecker (fun i ↦ ghzPOVM (q i) (a i)) x q0 +
            Matrix.piKronecker (fun i ↦ ghzPOVM (q i) (a i)) x q1)
        else 0) = 0 := by
      intro x _ hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [hx.1, hx.2]
    rw [← Finset.sum_subset (Finset.subset_univ ({q0, q1} : Finset (Fin 3 → Fin 2))) hsub,
      Finset.sum_pair hne]
    simp only [true_or, or_true, ↓reduceIte]
    ring
  have hpovm_00 (i : Fin 3) : ghzPOVM (q i) (a i) (q0 i) (q0 i) = (2⁻¹ : ℂ) := by
    change ghzPOVM (q i) (a i) 0 0 = (2⁻¹ : ℂ)
    generalize q i = qi
    generalize a i = ai
    fin_cases qi <;> fin_cases ai <;>
      simp [ghzPOVM, ghzVecX, ghzVecY, Matrix.vecMulVec_apply]
  have hpovm_11 (i : Fin 3) : ghzPOVM (q i) (a i) (q1 i) (q1 i) = (2⁻¹ : ℂ) := by
    change ghzPOVM (q i) (a i) 1 1 = (2⁻¹ : ℂ)
    generalize q i = qi
    generalize a i = ai
    fin_cases qi <;> fin_cases ai <;>
      simp [ghzPOVM, ghzVecX, ghzVecY, Matrix.vecMulVec_apply]
  have hpovm_01 (i : Fin 3) :
      ghzPOVM (q i) (a i) (q0 i) (q1 i) = (2⁻¹ : ℂ) * ghzPhase (q i) (a i) := by
    change ghzPOVM (q i) (a i) 0 1 = (2⁻¹ : ℂ) * ghzPhase (q i) (a i)
    generalize q i = qi
    generalize a i = ai
    fin_cases qi <;> fin_cases ai <;>
      simp [ghzPOVM, ghzVecX, ghzVecY, ghzPhase, Matrix.vecMulVec_apply]
  have hpovm_10 (i : Fin 3) :
      ghzPOVM (q i) (a i) (q1 i) (q0 i) = (2⁻¹ : ℂ) * star (ghzPhase (q i) (a i)) := by
    change ghzPOVM (q i) (a i) 1 0 = (2⁻¹ : ℂ) * star (ghzPhase (q i) (a i))
    generalize q i = qi
    generalize a i = ai
    fin_cases qi <;> fin_cases ai <;>
      simp [ghzPOVM, ghzVecX, ghzVecY, ghzPhase, Matrix.vecMulVec_apply]
  have hcond :
      ((q 0).1 + (q 1).1 + (q 2).1 = 0 → ((a 0).1 + (a 1).1 + (a 2).1) % 2 ≠ 0) ∧
      ((q 0).1 + (q 1).1 + (q 2).1 = 2 → ((a 0).1 + (a 1).1 + (a 2).1) % 2 ≠ 1) ∧
      ((q 0).1 + (q 1).1 + (q 2).1 = 0 ∨ (q 0).1 + (q 1).1 + (q 2).1 = 2) := by
    change (if (q 0).1 + (q 1).1 + (q 2).1 = 0 then
        decide (((a 0).1 + (a 1).1 + (a 2).1) % 2 = 0)
      else if (q 0).1 + (q 1).1 + (q 2).1 = 2 then
        decide (((a 0).1 + (a 1).1 + (a 2).1) % 2 = 1)
      else true) = false at hfalse
    by_cases h0 : (q 0).1 + (q 1).1 + (q 2).1 = 0
    · rw [ite_eq_left h0, decide_eq_false_iff_not] at hfalse
      exact ⟨fun _ ↦ hfalse, fun h2 ↦ by omega, Or.inl h0⟩
    · by_cases h2 : (q 0).1 + (q 1).1 + (q 2).1 = 2
      · rw [ite_eq_right h0, ite_eq_left h2, decide_eq_false_iff_not] at hfalse
        exact ⟨fun h0' ↦ (h0 h0').elim, fun _ ↦ hfalse, Or.inr h2⟩
      · rw [ite_eq_right h0, ite_eq_right h2] at hfalse
        cases hfalse
  obtain ⟨h01, h10⟩ := ghzPhase_prod_neg_one hcond.1 hcond.2.1 hcond.2.2
  have htr0 : (Matrix.piKronecker (fun i ↦ ghzPOVM (q i) (a i)) * rho0).trace = 0 := by
    rw [htr]
    simp only [Matrix.piKronecker_apply, hpovm_00, hpovm_11, hpovm_01, hpovm_10,
      Fin.prod_univ_three]
    have heq01 :
        ((2⁻¹ : ℂ) * ghzPhase (q 0) (a 0)) * ((2⁻¹ : ℂ) * ghzPhase (q 1) (a 1)) *
          ((2⁻¹ : ℂ) * ghzPhase (q 2) (a 2)) = -(2⁻¹ : ℂ) ^ 3 := by
      calc ((2⁻¹ : ℂ) * ghzPhase (q 0) (a 0)) * ((2⁻¹ : ℂ) * ghzPhase (q 1) (a 1)) *
            ((2⁻¹ : ℂ) * ghzPhase (q 2) (a 2))
          = (2⁻¹ : ℂ) ^ 3 * (ghzPhase (q 0) (a 0) * ghzPhase (q 1) (a 1) *
              ghzPhase (q 2) (a 2)) := by ring
        _ = -(2⁻¹ : ℂ) ^ 3 := by rw [h01]; ring
    have heq10 :
        ((2⁻¹ : ℂ) * star (ghzPhase (q 0) (a 0))) *
          ((2⁻¹ : ℂ) * star (ghzPhase (q 1) (a 1))) *
          ((2⁻¹ : ℂ) * star (ghzPhase (q 2) (a 2))) = -(2⁻¹ : ℂ) ^ 3 := by
      calc ((2⁻¹ : ℂ) * star (ghzPhase (q 0) (a 0))) *
            ((2⁻¹ : ℂ) * star (ghzPhase (q 1) (a 1))) *
            ((2⁻¹ : ℂ) * star (ghzPhase (q 2) (a 2)))
          = (2⁻¹ : ℂ) ^ 3 * (star (ghzPhase (q 0) (a 0)) * star (ghzPhase (q 1) (a 1)) *
              star (ghzPhase (q 2) (a 2))) := by ring
        _ = -(2⁻¹ : ℂ) ^ 3 := by rw [h10]; ring
    rw [heq01, heq10]
    ring
  rw [htr0, map_zero]

/-- **Genuine 3-qubit GHZ entangled witness**: there exists a 3-player game and a quantum
strategy with local dimension `2` on every player that wins with certainty (`quantumWinProb = 1`),
strictly exceeding every deterministic classical strategy (`≤ 7 / 8`). -/
theorem exists_nontrivial_quantumStrategy :
    ∃ (G : MultiplayerGame.{0, 0} 3) (S : QuantumStrategy G),
      (∀ i, S.dim i = 2) ∧
      quantumWinProb G S = 1 ∧
      (∀ f : ∀ i, G.Q i → G.A i,
        quantumWinProb G (deterministicStrategy G f) ≤ 7 / 8) := by
  refine ⟨ghzGame, ghzStrategy, fun _ ↦ rfl, ?_, fun f ↦ ?_⟩
  · have hcond : ∀ q : Fin 3 → Fin 2, quantumCondWinProb ghzGame ghzStrategy q = 1 := by
      intro q
      rw [quantumCondWinProb_def]
      have hterm (a : Fin 3 → Fin 2) :
          (if ghzGame.pred q a then
              RCLike.re ((Matrix.piKronecker
                (fun i ↦ ghzStrategy.povm i (q i) (a i)) * ghzStrategy.rho).trace)
            else 0) =
            RCLike.re ((Matrix.piKronecker
              (fun i ↦ ghzStrategy.povm i (q i) (a i)) * ghzStrategy.rho).trace) := by
        split_ifs with hp
        · rfl
        · have hfalse : ghzGame.pred q a = false := Bool.eq_false_iff.mpr hp
          exact (ghzStrategy_trace_zero_of_pred_false hfalse).symm
      simp_rw [hterm]
      have hsum_povm : (∑ a : Fin 3 → Fin 2,
          Matrix.piKronecker (fun i ↦ ghzStrategy.povm i (q i) (a i))) = 1 := by
        ext σ τ
        rw [Matrix.sum_apply]
        simp only [Matrix.piKronecker_apply]
        rw [← Fintype.prod_sum fun i ai ↦ ghzStrategy.povm i (q i) ai (σ i) (τ i)]
        have h1 : (fun i ↦ ∑ ai : Fin 2, ghzStrategy.povm i (q i) ai (σ i) (τ i)) =
            fun i ↦ (1 : Matrix (Fin (ghzStrategy.dim i)) (Fin (ghzStrategy.dim i)) ℂ)
              (σ i) (τ i) := by
          funext i
          rw [← Matrix.sum_apply, (ghzStrategy.isPOVM i (q i)).2]
        rw [h1]
        simpa [Matrix.piKronecker_apply] using
          congr_fun₂ (Matrix.piKronecker_one (ι := Fin 3) (R := ℂ)
            (α := fun i ↦ Fin (ghzStrategy.dim i))) σ τ
      rw [← map_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hsum_povm, one_mul,
        ghzStrategy.isDensity.re_trace]
    have hcond_fun : quantumCondWinProb ghzGame ghzStrategy = fun _ ↦ 1 := funext hcond
    rw [quantumWinProb_def, hcond_fun, multJointExp_const]
  · have hexBad : ∃ qBad : Fin 3 → Fin 2, ghzGame.pred qBad (fun i ↦ f i (qBad i)) = false := by
      by_contra hnone
      push Not at hnone
      have hall : ∀ q : Fin 3 → Fin 2, ghzGame.pred q (fun i ↦ f i (q i)) = true :=
        fun q ↦ Bool.eq_true_of_not_eq_false (hnone q)
      have h1 := hall (fun _ ↦ 0)
      have h2 := hall (fun i ↦ if i = 0 then 0 else 1)
      have h3 := hall (fun i ↦ if i = 1 then 0 else 1)
      have h4 := hall (fun i ↦ if i = 2 then 0 else 1)
      simp at h1 h2 h3 h4
      omega
    obtain ⟨qBad, hqBad⟩ := hexBad
    have hprob (q : Fin 3 → Fin 2) : (prodPMF ghzGame.dist q).toReal = 1 / 8 := by
      rw [toReal_prodPMF_fin3]
      have hp (x : Fin 2) : (coinPMF (1 / 2 : ℝ) (by norm_num) (by norm_num) x).toReal = 1 / 2 := by
        have hx : x = 0 ∨ x = 1 := by fin_cases x <;> simp
        rcases hx with rfl | rfl
        · exact toReal_coinPMF_zero _ _
        · rw [toReal_coinPMF_one]; norm_num
      dsimp only [ghzGame]
      rw [hp (q 0), hp (q 1), hp (q 2)]
      norm_num
    rw [quantumWinProb_def, multJointExp_def]
    have hterm (q : Fin 3 → Fin 2) :
        (prodPMF ghzGame.dist q).toReal *
            quantumCondWinProb ghzGame (deterministicStrategy ghzGame f) q ≤
          (1 / 8 : ℝ) - (if q = qBad then (1 / 8 : ℝ) else 0) := by
      rw [hprob q]
      by_cases hq : q = qBad
      · subst hq
        rw [ite_eq_left rfl, sub_self, quantumCondWinProb_deterministicStrategy, hqBad]
        simp
      · rw [ite_eq_right hq, sub_zero]
        exact mul_le_of_le_one_right (by norm_num) (quantumCondWinProb_le_one _ _ _)
    calc ∑ q : Fin 3 → Fin 2, (prodPMF ghzGame.dist q).toReal *
            quantumCondWinProb ghzGame (deterministicStrategy ghzGame f) q
        ≤ ∑ q : Fin 3 → Fin 2, ((1 / 8 : ℝ) - (if q = qBad then (1 / 8 : ℝ) else 0)) :=
          Finset.sum_le_sum fun q _ ↦ hterm q
      _ = (∑ q : Fin 3 → Fin 2, (1 / 8 : ℝ)) -
            ∑ q : Fin 3 → Fin 2, (if q = qBad then (1 / 8 : ℝ) else 0) :=
          Finset.sum_sub_distrib _ _
      _ = 7 / 8 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
          norm_num

/-- **Joint non-vacuity witness**: for `N = 3, n = 3`, there exist a non-degenerate 3-player game
`G` with `0 < quantumOptimalValue G < 1`, a strategy `S`, pairwise distinct parameters
`ε, δ ∈ (0, 1]`, positive `q` satisfying `ParamConditions`, concave monotone nonnegative `ψ` with
`0 < ψ_i 1`, `SingleCoordAmplification`, and `AmplificationSystemOne` jointly. -/
theorem standingHypotheses_inhabited :
    ∃ (G : MultiplayerGame.{0, 0} 3) (S : QuantumStrategy G) (ε δ : Fin 3 → ℝ) (q : Fin 3 → ℝ)
      (ψ : Fin 3 → ℝ → ℝ),
      0 < quantumOptimalValue G ∧
      quantumOptimalValue G < 1 ∧
      ParamConditions 3 3 ε δ q ∧
      (∀ i, ConcaveOn ℝ (Set.Icc 0 1) (ψ i)) ∧
      (∀ i, MonotoneOn (ψ i) (Set.Icc 0 1)) ∧
      (∀ i, ∀ t ∈ Set.Icc 0 1, 0 ≤ ψ i t) ∧
      (∀ i, 0 < ψ i 1) ∧
      SingleCoordAmplification G.dist (quantumCondWinProb G S) ψ ε δ (le_refl 3) ∧
      AmplificationSystemOne G.dist (quantumCondWinProb G S) ψ ε δ (le_refl 3) := by
  let r : Fin 3 → ℝ := fun _ ↦ 1 / 10
  have hr0 : ∀ i, 0 ≤ r i := fun _ ↦ by norm_num [r]
  have hr1 : ∀ i, r i ≤ 1 := fun _ ↦ by norm_num [r]
  let G := singlePointGame r hr0 hr1
  let S : QuantumStrategy G := deterministicStrategy G (fun _ _ ↦ 0)
  let ε : Fin 3 → ℝ := ![1 / 2, 11 / 20, 3 / 5]
  let δ : Fin 3 → ℝ := ![7 / 10, 3 / 4, 4 / 5]
  let q : Fin 3 → ℝ := fun _ ↦ 1 / 100
  let ψ : Fin 3 → ℝ → ℝ := fun _ t ↦ min (t / (1 / 10)) 1
  have hparam : ParamConditions 3 3 ε δ q :=
    { N_pos := by norm_num
      n_pos := by norm_num
      N_le_n := by norm_num
      eps_pos := fun k ↦ by fin_cases k <;> norm_num [ε]
      eps_le_one := fun k ↦ by fin_cases k <;> norm_num [ε]
      delta_pos := fun k ↦ by fin_cases k <;> norm_num [δ]
      delta_le_one := fun k ↦ by fin_cases k <;> norm_num [δ]
      eps_inj := fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> first | exact rfl | norm_num [ε] at hab
      delta_inj := fun a b hab ↦ by
        fin_cases a <;> fin_cases b <;> first | exact rfl | norm_num [δ] at hab
      eps_ne_delta := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> norm_num [ε, δ] at hab
      q_pos := fun _ ↦ by norm_num [q]
      q_lt := fun i ↦ by
        rw [qUpperBound_def]
        have hlog : (2 / 5 : ℝ) ≤ Real.log (ε ⟨i.1, i.2⟩)⁻¹ := by
          have heps_pos : 0 < (ε ⟨i.1, i.2⟩)⁻¹ := inv_pos.mpr (by fin_cases i <;> norm_num [ε])
          have h1 := Real.one_sub_inv_le_log_of_pos heps_pos
          rw [inv_inv] at h1
          have heps_le : ε ⟨i.1, i.2⟩ ≤ 3 / 5 := by fin_cases i <;> norm_num [ε]
          linarith
        have hprod : (21 / 40 : ℝ) ≤ ∏ j : Fin 3, if j.1 ≠ i.1 then δ j else 1 := by
          rw [Fin.prod_univ_three]
          fin_cases i <;> norm_num [δ]
        have hcub : (21 / 40 : ℝ) ^ 3 ≤ (∏ j : Fin 3, if j.1 ≠ i.1 then δ j else 1) ^ 3 :=
          pow_le_pow_left₀ (by norm_num) hprod 3
        have hfact : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
        have hq : (q i) < 6 * (2 / 5 : ℝ) * (21 / 40 : ℝ) ^ 3 := by
          norm_num [q]
        have hmul : 6 * (2 / 5 : ℝ) * (21 / 40 : ℝ) ^ 3 ≤
            6 * Real.log (ε ⟨i.1, i.2⟩)⁻¹ *
              (∏ j : Fin 3, if j.1 ≠ i.1 then δ j else 1) ^ 3 := by
          nlinarith [show (0 : ℝ) ≤ (21 / 40 : ℝ) ^ 3 by norm_num,
            show (0 : ℝ) ≤ Real.log (ε ⟨i.1, i.2⟩)⁻¹ by linarith]
        rw [hfact]
        exact lt_of_lt_of_le hq hmul }
  have hsys := singlePointGame_amplification_systems (by norm_num : (0 : ℝ) ≤ 1 / 10)
    (by norm_num : (1 / 10 : ℝ) ≤ 1) ε δ hparam.delta_pos hparam.delta_le_one ψ
    (fun _ ↦ by norm_num [ψ]) (fun _ ↦ monotoneOn_min_linear (by norm_num))
    (fun _ t ht ↦ le_min (div_nonneg ht.1 (by norm_num)) zero_le_one)
    (fun _ _ _ ↦ min_le_right _ 1)
    (fun i ↦ by
      have hge : (1 / 10 : ℝ) ≤ ∏ j : Fin 3, if j.1 ≠ i.1 then δ j else 1 := by
        rw [Fin.prod_univ_three]; fin_cases i <;> norm_num [δ]
      dsimp only [ψ]
      rw [min_eq_right]
      linarith)
    (fun i ↦ by fin_cases i <;> norm_num [ε]) S
  have hω : quantumOptimalValue G = 1 / 1000 := by
    rw [quantumOptimalValue_singlePointGame]
    norm_num [r]
  refine ⟨G, S, ε, δ, q, ψ, ?_, ?_, hparam,
    fun _ ↦ concaveOn_min_linear,
    fun _ ↦ monotoneOn_min_linear (by norm_num),
    fun _ t ht ↦ le_min (div_nonneg ht.1 (by norm_num)) zero_le_one,
    fun _ ↦ by norm_num [ψ], hsys.1, hsys.2⟩
  · rw [hω]; norm_num
  · rw [hω]; norm_num

end NonVacuityWitnesses

end Papers.arxiv_2605_08259

end
