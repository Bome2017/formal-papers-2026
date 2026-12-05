module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Wu, "Approximate Counting for Mixed
   $p$-Spin Glasses in Weak External Fields via Cluster Expansion", arXiv:2610.37630,
   https://arxiv.org/abs/2610.37630v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37630.SKColorfulAlg
public import Papers.arxiv_2610_37630.SKColorProb

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Step-Counted SK Randomized Estimator (`alg:sk-sum`) and Proposition 4.5

Formalization under standard Lean axioms of Algorithm 3, the
color-inclusion probability tabulation, the polymorphic cached-table pair-weight builder, and
Proposition 4.5 in Section 4.4 of Qiang Wu, *"Approximate Counting
for Mixed $p$-Spin Glasses in Weak External Fields via Cluster Expansion"* (`arXiv:2610.37630v1`).

## Main declarations

- `Papers.arxiv_2610_37630.colorInclusionTableAlg`,
  `Papers.arxiv_2610_37630.get_colorInclusionTableAlg_eval`,
  `Papers.arxiv_2610_37630.colorInclusionTableAlg_ops_le`.
- `Papers.arxiv_2610_37630.buildAugPairTableFromEdgeTableAlg`,
  `Papers.arxiv_2610_37630.get_buildAugPairTableFromEdgeTableAlg_eval`,
  `Papers.arxiv_2610_37630.buildAugPairTableFromEdgeTableAlg_ops_le`.
- `Papers.arxiv_2610_37630.skSingleTrialFromPairAlg`,
  `Papers.arxiv_2610_37630.skCandidateSumFromPairAlg`,
  `Papers.arxiv_2610_37630.skSumFromPairCostConst`,
  `Papers.arxiv_2610_37630.skSumFromPairAlg`,
  `Papers.arxiv_2610_37630.skSumFromPairAlg_eval`,
  `Papers.arxiv_2610_37630.skSumFromPairAlg_ops_le`,
  `Papers.arxiv_2610_37630.skEvalCostConst`, `Papers.arxiv_2610_37630.skSumAlg`,
  `Papers.arxiv_2610_37630.skSumAlg_eval`, `Papers.arxiv_2610_37630.skSumAlg_ops_le`,
  `Papers.arxiv_2610_37630.prop_sk_estimator`,
  `Papers.arxiv_2610_37630.prop_sk_estimator_witness`.

## Source correspondence

- `main.tex` (`arXiv:2610.37630v1`), Section 4.4
  (`\label{subsec:sk-estimator}`,
  `\eqref{eq:sk-unbiased}`–`\eqref{eq:sk-evaluation-cost}`, L1226–1307).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_37630

open Finset MeasureTheory
open scoped BigOperators

section ColorInclusionTabulation

private noncomputable def colorInclusionStepAlg {ι : Type*} (L m : ℕ)
    (T : MemoTable (Fin (2 * L + 1))) : RealAlg ι (MemoTable (Fin (2 * L + 1))) :=
  if hm : m < 2 * L then
    writeTable T ⟨m + 1, by omega⟩
      (mulAlg (divAlg (subAlg (RealAlg.ofNat (2 * L)) (RealAlg.ofNat m))
        (RealAlg.ofNat (2 * L))) (readTable T ⟨m, by omega⟩))
  else RealAlg.ret T

/-- Step-counted tabulation of $\pi_{m, 2L}$ for $0 \le m \le 2L$ via
$\pi_{m+1, 2L} = \frac{2L - m}{2L} \pi_{m, 2L}$ (Algorithm 3, line 1). -/
noncomputable def colorInclusionTableAlg {ι : Type*} (L : ℕ) :
    RealAlg ι (MemoTable (Fin (2 * L + 1))) :=
  constZeroTable.seqBind fun T₀ ↦
    (writeTable T₀ ⟨0, Nat.succ_pos _⟩ RealAlg.one).seqBind fun T₁ ↦
      foldRangeAlg (2 * L) T₁ (colorInclusionStepAlg L)

/-- Exactness of `colorInclusionTableAlg`: entry `i` equals `colorInclusionProb L i.1`. -/
@[simp] theorem get_colorInclusionTableAlg_eval {ι : Type*} (L : ℕ) (env : ι → ℝ)
    (i : Fin (2 * L + 1)) :
    ((colorInclusionTableAlg L : RealAlg ι _).eval env).get i = colorInclusionProb L i.1 := by
  unfold colorInclusionTableAlg; rw [RealAlg.seqBind_eval, RealAlg.seqBind_eval]
  let P : ℕ → MemoTable (Fin (2 * L + 1)) → Prop := fun m T ↦
    ∀ j : Fin (2 * L + 1), j.1 ≤ m → T.get j = colorInclusionProb L j.1
  have hinit : P 0 ((writeTable ((constZeroTable : RealAlg ι _).eval env)
      ⟨0, Nat.succ_pos _⟩ RealAlg.one).eval env) := fun j hj ↦ by
    have hj0 : j = ⟨0, Nat.succ_pos _⟩ := Fin.ext (Nat.eq_zero_of_le_zero hj)
    simp [hj0]
  have hinv := foldRangeAlg_invariant P (2 * L) _ (colorInclusionStepAlg L) env hinit
    fun m hm T hT j hj ↦ by
      unfold colorInclusionStepAlg
      simp only [hm, ↓reduceDIte, get_writeTable_eval, mulAlg_eval, divAlg_eval, subAlg_eval,
        RealAlg.ofNat_eval, readTable_eval]
      by_cases hjm : j.1 = m + 1
      · have hjEq : j = ⟨m + 1, by omega⟩ := Fin.ext hjm
        simp only [hjEq, ↓reduceIte, hT ⟨m, by omega⟩ (le_refl m)]
        push_cast; rw [← colorInclusionProb_succ_of_le (show m ≤ 2 * L by omega)]
      · have hjNe : j ≠ ⟨m + 1, by omega⟩ := fun h ↦ hjm (congrArg Fin.val h)
        simp only [hjNe, ↓reduceIte]; exact hT j (by omega)
  exact hinv i (Nat.lt_succ_iff.mp i.2)

/-- Linear operation-count bound `25 * L + 25` for `colorInclusionTableAlg`. -/
theorem colorInclusionTableAlg_ops_le {ι : Type*} (L : ℕ) (env : ι → ℝ) :
    (colorInclusionTableAlg L : RealAlg ι _).ops env ≤ 25 * L + 25 := by
  unfold colorInclusionTableAlg
  rw [RealAlg.seqBind_ops, RealAlg.seqBind_ops, constZeroTable_ops, Fintype.card_fin,
    writeTable_ops, RealAlg.one_ops]
  have hfold := foldRangeAlg_ops_le (2 * L) 8
    ((writeTable ((constZeroTable : RealAlg ι _).eval env)
      ⟨0, Nat.succ_pos _⟩ RealAlg.one).eval env)
    (colorInclusionStepAlg L) env fun m hm _ ↦ by unfold colorInclusionStepAlg; simp [hm]
  omega

end ColorInclusionTabulation

section AugPairTableFromEdgeTable

private noncomputable def augPairCellFromEdgeTableAlg {ι : Type*} {M : MixedSpinOrders}
    (hM : M.IsSK) (N : ℕ) (hhReg : MemoVal) (ωTable : MemoTable (Interaction M N))
    (p : Fin (N + 1) × Fin (N + 1)) : RealAlg ι ℝ :=
  if huv : p.1 = p.2 then RealAlg.zero
  else if h0 : (0 : Fin (N + 1)) ∈ (mkAugEdge huv).1 then readVal hhReg
  else readTable ωTable (unembedOrigEdge hM (mkAugEdge huv) h0)

/-- Polymorphic step-counted tabulation of all $(N + 1) \times (N + 1)$ augmented pair weights
$\omega_{uv}$ from an arbitrary external-field computation `hAlg` and cached edge-weight table
`ωTable`. -/
noncomputable def buildAugPairTableFromEdgeTableAlg {ι : Type*} {M : MixedSpinOrders}
    (hM : M.IsSK) (N : ℕ) (hAlg : RealAlg ι ℝ) (ωTable : MemoTable (Interaction M N)) :
    RealAlg ι (MemoTable (Fin (N + 1) × Fin (N + 1))) :=
  (memoVal (tanhAlg hAlg)).seqBind fun hhReg ↦
    buildTable (augPairCellFromEdgeTableAlg hM N hhReg ωTable)

/-- Exactness of `buildAugPairTableFromEdgeTableAlg`: entry `(u, v)` equals
`augPairWeight hM (hAlg.eval env) ωTable.get u v`. -/
@[simp] theorem get_buildAugPairTableFromEdgeTableAlg_eval {ι : Type*} {M : MixedSpinOrders}
    (hM : M.IsSK) (N : ℕ) (hAlg : RealAlg ι ℝ) (ωTable : MemoTable (Interaction M N))
    (env : ι → ℝ) (u v : Fin (N + 1)) :
    (((buildAugPairTableFromEdgeTableAlg hM N hAlg ωTable).eval env).get (u, v)) =
      augPairWeight hM (hAlg.eval env) ωTable.get u v := by
  unfold buildAugPairTableFromEdgeTableAlg augPairCellFromEdgeTableAlg
  rw [RealAlg.seqBind_eval, get_buildTable_eval, augPairWeight_def]
  split_ifs with huv h0
  · simp
  · rw [augEdgeWeight_def]; simp [h0]
  · rw [augEdgeWeight_def]; simp [h0]

/-- Operation-count bound `hAlg.ops env + 6 * (N + 1) ^ 2` for
`buildAugPairTableFromEdgeTableAlg`. -/
theorem buildAugPairTableFromEdgeTableAlg_ops_le {ι : Type*} {M : MixedSpinOrders}
    (hM : M.IsSK) (N : ℕ) (hAlg : RealAlg ι ℝ) (ωTable : MemoTable (Interaction M N))
    (env : ι → ℝ) :
    (buildAugPairTableFromEdgeTableAlg hM N hAlg ωTable).ops env ≤
      hAlg.ops env + 6 * (N + 1) ^ 2 := by
  unfold buildAugPairTableFromEdgeTableAlg
  rw [RealAlg.seqBind_ops, memoVal_ops, tanhAlg_ops]
  have hbt := ops_buildTable_le (augPairCellFromEdgeTableAlg (ι := ι) hM N
    ((memoVal (tanhAlg hAlg)).eval env) ωTable) env
  have hsum : ∑ p : Fin (N + 1) × Fin (N + 1), (augPairCellFromEdgeTableAlg (ι := ι) hM N
      ((memoVal (tanhAlg hAlg)).eval env) ωTable p).ops env ≤ (N + 1) ^ 2 := by
    have hle := Finset.sum_le_card_nsmul Finset.univ
      (fun p : Fin (N + 1) × Fin (N + 1) ↦ (augPairCellFromEdgeTableAlg (ι := ι) hM N
        ((memoVal (tanhAlg hAlg)).eval env) ωTable p).ops env) 1
      fun p _ ↦ by unfold augPairCellFromEdgeTableAlg; split_ifs <;> simp
    simpa [sq] using hle
  have hcard : Fintype.card (Fin (N + 1) × Fin (N + 1)) = (N + 1) ^ 2 := by simp [sq]
  have h1 : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow 2 (N + 1) (Nat.succ_pos N)
  rw [hcard] at hbt; omega

end AugPairTableFromEdgeTable

section SKSumAlgorithm

private lemma list_map_sum_le {α : Type*} (l : List α) (f : α → ℕ) (B : ℕ)
    (hB : ∀ x ∈ l, f x ≤ B) : (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    exact (Nat.add_le_add (hB a List.mem_cons_self)
      (ih fun x hx ↦ hB x (List.mem_cons_of_mem a hx))).trans_eq (add_comm _ _)

/-- Polymorphic step-counted computation of the bias-corrected single-trial colorful cluster sum
$\sum_{k=0}^L \sum_{S \subseteq [2L]} f_A^\chi(k, S) / \pi_{|S|, 2L}$ from cached tables
`W` and `piTable` (Algorithm 3, lines 6–14). -/
noncomputable def skSingleTrialFromPairAlg {ι : Type*} (N : ℕ) (A : Finset (Fin N)) (L : ℕ)
    (χ : SKColoring N A L) (W : MemoTable (Fin (N + 1) × Fin (N + 1)))
    (piTable : MemoTable (Fin (2 * L + 1))) : RealAlg ι ℝ :=
  (skClosedTablesFromPairAlg N A L χ W).seqBind fun tables ↦
    (skColorfulFromTablesAlg N A L tables).seqBind fun colTable ↦
      sumFinsetAlg (Finset.univ : Finset (Fin (L + 1))) fun k ↦
        sumFinsetAlg (Finset.univ : Finset (Finset (Fin (2 * L)))) fun S ↦
          divAlg (readTable colTable (k, S))
            (readTable piTable ⟨S.card, Nat.lt_succ_of_le (by simpa using S.card_le_univ)⟩)

/-- Exactness of `skSingleTrialFromPairAlg`: evaluates to `skSingleTrialSum h ω A L χ` whenever
`W` stores `augPairWeight hM h ω` and `piTable` stores `colorInclusionProb L`. -/
theorem skSingleTrialFromPairAlg_eval {ι : Type*} {M : MixedSpinOrders} (hM : M.IsSK) (N : ℕ)
    (A : Finset (Fin N)) (L : ℕ) (χ : SKColoring N A L) (h : ℝ) (ω : Interaction M N → ℝ)
    (W : MemoTable (Fin (N + 1) × Fin (N + 1))) (piTable : MemoTable (Fin (2 * L + 1)))
    (env : ι → ℝ) (hW : ∀ u v : Fin (N + 1), W.get (u, v) = augPairWeight hM h ω u v)
    (hPi : ∀ i : Fin (2 * L + 1), piTable.get i = colorInclusionProb L i.1) :
    (skSingleTrialFromPairAlg N A L χ W piTable : RealAlg ι ℝ).eval env =
      skSingleTrialSum h ω A L χ := by
  unfold skSingleTrialFromPairAlg
  rw [RealAlg.seqBind_eval, RealAlg.seqBind_eval]
  obtain ⟨hPair, hPath, hRet, hCyc⟩ := skClosedTablesFromPairAlg_eval hM N A L χ h ω W env hW
  simp only [sumFinsetAlg_eval, divAlg_eval, readTable_eval,
    get_skColorfulFromTablesAlg_eval hM N A L χ h ω _ env hPair hPath hRet hCyc, hPi]
  rw [skSingleTrialSum_def, ← Fin.sum_univ_eq_sum_range]

private lemma skSingleTrialFromPairAlg_ops_nat_le {ι : Type*} (N : ℕ) (A : Finset (Fin N))
    (L : ℕ) (χ : SKColoring N A L) (W : MemoTable (Fin (N + 1) × Fin (N + 1)))
    (piTable : MemoTable (Fin (2 * L + 1))) (env : ι → ℝ) :
    (skSingleTrialFromPairAlg N A L χ W piTable : RealAlg ι ℝ).ops env ≤
      1615 * (N + 2 * L + 1) ^ 6 * 16 ^ L * 36 ^ A.card := by
  set Ntil : ℕ := N + 2 * L + 1
  have hN1 : 1 ≤ Ntil := by omega
  have h36pos : 1 ≤ 36 ^ A.card := Nat.one_le_pow A.card 36 (by norm_num)
  have hNpow : Ntil ≤ Ntil ^ 6 := Nat.le_self_pow (by norm_num) Ntil
  have h4_le_16 : 4 ^ L ≤ 16 ^ L := Nat.pow_le_pow_left (by norm_num) L
  have h1 : (skClosedTablesFromPairAlg (ι := ι) N A L χ W).ops env ≤
      89 * Ntil ^ 6 * 16 ^ L * 36 ^ A.card := by
    have hn : (skClosedTablesFromPairAlg (ι := ι) N A L χ W).ops env ≤ 89 * Ntil ^ 6 * 4 ^ L := by
      exact_mod_cast skClosedTablesFromPairAlg_ops_le (ι := ι) N A L χ W env
    exact hn.trans ((Nat.mul_le_mul_left (89 * Ntil ^ 6) h4_le_16).trans
      (Nat.le_mul_of_pos_right _ h36pos))
  let tables := (skClosedTablesFromPairAlg (ι := ι) N A L χ W).eval env
  have h2 : (skColorfulFromTablesAlg (ι := ι) N A L tables).ops env ≤
      1517 * Ntil ^ 6 * 16 ^ L * 36 ^ A.card := by
    have hr := skColorfulFromTablesAlg_ops_le (ι := ι) N A L tables env
    rw [skColorfulFromTablesCostConst_def] at hr; exact_mod_cast hr
  let colTable := (skColorfulFromTablesAlg (ι := ι) N A L tables).eval env
  have hcardS : (Finset.univ : Finset (Finset (Fin (2 * L)))).card = 4 ^ L := by
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin, pow_mul]; norm_num
  have hinner : ∀ k : Fin (L + 1),
      (sumFinsetAlg (Finset.univ : Finset (Finset (Fin (2 * L)))) fun S ↦
        divAlg (readTable (ι := ι) colTable (k, S))
          (readTable piTable
            ⟨S.card, Nat.lt_succ_of_le (by simpa using S.card_le_univ)⟩)).ops env ≤
        6 * 4 ^ L := fun k ↦ by
    have hs := sumFinsetAlg_ops_le (Finset.univ : Finset (Finset (Fin (2 * L))))
      (fun S ↦ divAlg (readTable (ι := ι) colTable (k, S))
        (readTable piTable ⟨S.card, Nat.lt_succ_of_le (by simpa using S.card_le_univ)⟩)) env
    have h4pos : 1 ≤ 4 ^ L := Nat.one_le_pow L 4 (by norm_num)
    simp only [divAlg_ops, readTable_ops, Finset.sum_const, smul_eq_mul, hcardS] at hs; omega
  have hsum : (sumFinsetAlg (Finset.univ : Finset (Fin (L + 1))) fun k ↦
      sumFinsetAlg (Finset.univ : Finset (Finset (Fin (2 * L)))) fun S ↦
        divAlg (readTable (ι := ι) colTable (k, S))
          (readTable piTable ⟨S.card, Nat.lt_succ_of_le (by simpa using S.card_le_univ)⟩)).ops
        env ≤ 9 * Ntil ^ 6 * 16 ^ L * 36 ^ A.card := by
    have houter := sumFinsetAlg_ops_le (Finset.univ : Finset (Fin (L + 1)))
      (fun k ↦ sumFinsetAlg (Finset.univ : Finset (Finset (Fin (2 * L)))) fun S ↦
        divAlg (readTable (ι := ι) colTable (k, S))
          (readTable piTable ⟨S.card, Nat.lt_succ_of_le (by simpa using S.card_le_univ)⟩)) env
    have hcardL : (Finset.univ : Finset (Fin (L + 1))).card = L + 1 := by simp
    have hsum_le : ∑ k : Fin (L + 1),
        (sumFinsetAlg (Finset.univ : Finset (Finset (Fin (2 * L)))) fun S ↦
          divAlg (readTable (ι := ι) colTable (k, S))
            (readTable piTable
              ⟨S.card, Nat.lt_succ_of_le (by simpa using S.card_le_univ)⟩)).ops env ≤
        (L + 1) * (6 * 4 ^ L) :=
      (Finset.sum_le_sum fun k _ ↦ hinner k).trans (by simp)
    rw [hcardL] at houter
    have h4pos : 1 ≤ 4 ^ L := Nat.one_le_pow L 4 (by norm_num)
    have h9 : 1 + 2 * (L + 1) + (L + 1) * (6 * 4 ^ L) ≤ 9 * (L + 1) * 4 ^ L := by nlinarith
    have hbd : 9 * (L + 1) * 4 ^ L ≤ 9 * Ntil ^ 6 * 16 ^ L * 36 ^ A.card :=
      (Nat.mul_le_mul (Nat.mul_le_mul_left 9 ((by dsimp [Ntil]; omega : L + 1 ≤ Ntil).trans
        hNpow)) h4_le_16).trans (Nat.le_mul_of_pos_right _ h36pos)
    omega
  unfold skSingleTrialFromPairAlg
  rw [RealAlg.seqBind_ops, RealAlg.seqBind_ops]
  exact (Nat.add_le_add h1 (Nat.add_le_add h2 hsum)).trans_eq (by dsimp [Ntil]; ring)

/-- Polymorphic step-counted average of `R` independent trials for candidate branching set `A`
(Algorithm 3, lines 3–15), explicitly charging `|A^c|` steps per trial for drawing uniform colors
`χ : A^c → [2L]`. -/
noncomputable def skCandidateSumFromPairAlg {ι : Type*} (N L R : ℕ) (hL : 1 ≤ L)
    (ξ : SKRandomSeed N) (W : MemoTable (Fin (N + 1) × Fin (N + 1)))
    (piTable : MemoTable (Fin (2 * L + 1))) (A : Finset (Fin N)) : RealAlg ι ℝ :=
  divAlg
    (sumFinsetAlg (Finset.range R) fun n ↦
      (RealAlg.tick (Fintype.card (OutsideVertex N A))).andThen
        (skSingleTrialFromPairAlg N A L (skSeedColoring ξ A hL n) W piTable))
    (RealAlg.ofNat R)

private lemma skCandidateSumFromPairAlg_eval {ι : Type*} {M : MixedSpinOrders} (hM : M.IsSK)
    (N L R : ℕ) (hL : 1 ≤ L) (ξ : SKRandomSeed N) (h : ℝ) (ω : Interaction M N → ℝ)
    (W : MemoTable (Fin (N + 1) × Fin (N + 1))) (piTable : MemoTable (Fin (2 * L + 1)))
    (A : Finset (Fin N)) (env : ι → ℝ)
    (hW : ∀ u v : Fin (N + 1), W.get (u, v) = augPairWeight hM h ω u v)
    (hPi : ∀ i : Fin (2 * L + 1), piTable.get i = colorInclusionProb L i.1) :
    (skCandidateSumFromPairAlg N L R hL ξ W piTable A : RealAlg ι ℝ).eval env =
      (R : ℝ)⁻¹ * ∑ n ∈ Finset.range R, skSingleTrialSum h ω A L (skSeedColoring ξ A hL n) := by
  unfold skCandidateSumFromPairAlg
  simp only [divAlg_eval, sumFinsetAlg_eval, RealAlg.andThen_eval, RealAlg.ofNat_eval,
    div_eq_inv_mul]
  congr 1
  exact Finset.sum_congr rfl fun n _ ↦
    skSingleTrialFromPairAlg_eval hM N A L (skSeedColoring ξ A hL n) h ω W piTable env hW hPi

private lemma skCandidateSumFromPairAlg_ops_nat_le {ι : Type*} (N L R : ℕ) (hL : 1 ≤ L)
    (hR : 1 ≤ R) (ξ : SKRandomSeed N) (W : MemoTable (Fin (N + 1) × Fin (N + 1)))
    (piTable : MemoTable (Fin (2 * L + 1))) (A : Finset (Fin N)) (env : ι → ℝ) :
    (skCandidateSumFromPairAlg N L R hL ξ W piTable A : RealAlg ι ℝ).ops env ≤
      1621 * R * (N + 2 * L + 1) ^ 6 * 16 ^ L * 36 ^ A.card := by
  set Ntil : ℕ := N + 2 * L + 1
  set M₀ : ℕ := Ntil ^ 6 * 16 ^ L * 36 ^ A.card
  have hN1 : 1 ≤ Ntil := by omega
  have hM₀ : 1 ≤ M₀ := Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hN1)
    (Nat.pow_pos (by norm_num))) (Nat.pow_pos (by norm_num))
  have hOut : Fintype.card (OutsideVertex N A) ≤ M₀ := by
    have hcard : Fintype.card (OutsideVertex N A) ≤ Ntil := by rw [card_outsideVertex]; omega
    have h16_36 : 1 ≤ 16 ^ L * 36 ^ A.card :=
      Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pow_pos (by norm_num))
    exact ((hcard.trans (Nat.le_self_pow (by norm_num : 6 ≠ 0) Ntil)).trans
      (Nat.le_mul_of_pos_right _ h16_36)).trans_eq (by dsimp [M₀]; ring)
  have hs := sumFinsetAlg_ops_le (Finset.range R)
    (fun n ↦ (RealAlg.tick (Fintype.card (OutsideVertex N A))).andThen
      (skSingleTrialFromPairAlg (ι := ι) N A L (skSeedColoring ξ A hL n) W piTable)) env
  have hsum : ∑ n ∈ Finset.range R,
      ((RealAlg.tick (Fintype.card (OutsideVertex N A))).andThen
        (skSingleTrialFromPairAlg (ι := ι) N A L (skSeedColoring ξ A hL n) W piTable)).ops env ≤
      R * (1616 * M₀) := by
    have hle : ∀ n ∈ Finset.range R,
        ((RealAlg.tick (Fintype.card (OutsideVertex N A))).andThen
          (skSingleTrialFromPairAlg (ι := ι) N A L (skSeedColoring ξ A hL n) W piTable)).ops
            env ≤
          1616 * M₀ := fun n _ ↦ by
      rw [RealAlg.andThen_ops, RealAlg.tick_ops]
      have hsingle : (skSingleTrialFromPairAlg (ι := ι) N A L
          (skSeedColoring ξ A hL n) W piTable).ops env ≤ 1615 * M₀ := by
        simpa [M₀, Ntil, Nat.mul_assoc] using skSingleTrialFromPairAlg_ops_nat_le (ι := ι) N A L
          (skSeedColoring ξ A hL n) W piTable env
      exact (Nat.add_le_add hOut hsingle).trans_eq (by ring)
    simpa [Finset.sum_const, Finset.card_range, smul_eq_mul] using Finset.sum_le_sum hle
  rw [Finset.card_range] at hs
  unfold skCandidateSumFromPairAlg; simp only [divAlg_ops, RealAlg.ofNat_ops]
  have h5 : 3 + 2 * R ≤ 5 * R * M₀ := by nlinarith
  exact (by omega : _ ≤ 5 * R * M₀ + R * (1616 * M₀)).trans_eq (by dsimp [M₀, Ntil]; ring)

/-- Polymorphic operation-count constant for `skSumFromPairAlg`. -/
def skSumFromPairCostConst : ℝ := 1668
/-- Definitional unfolding of `skSumFromPairCostConst`. -/
lemma skSumFromPairCostConst_def : skSumFromPairCostConst = 1668 := by
  unfold skSumFromPairCostConst; rfl
/-- Positivity of `skSumFromPairCostConst`. -/
lemma skSumFromPairCostConst_pos : 0 < skSumFromPairCostConst := by
  rw [skSumFromPairCostConst_def]; positivity

/-- Polymorphic Algorithm 3 from a cached augmented pair-weight table `W`:
tabulates $\pi_{m, 2L}$ and sums $R$-trial estimates over all $A \subseteq [N]$ with $|A| \le D$
generated by cardinality. -/
noncomputable def skSumFromPairAlg {ι : Type*} (N D L R : ℕ) (hL : 1 ≤ L) (ξ : SKRandomSeed N)
    (W : MemoTable (Fin (N + 1) × Fin (N + 1))) : RealAlg ι ℝ :=
  (colorInclusionTableAlg L).seqBind fun piTable ↦
    sumFinsetAlg (Finset.range (min D N + 1)) fun b ↦
      (subsetsCardAlg N b).seqBind fun sets ↦
        sumListAlg sets (skCandidateSumFromPairAlg N L R hL ξ W piTable)

/-- Exactness of `skSumFromPairAlg`: evaluates to `skEstimator h ω D L R hL ξ` whenever `W`
stores `augPairWeight hM h ω`. -/
theorem skSumFromPairAlg_eval {ι : Type*} {M : MixedSpinOrders} (hM : M.IsSK) (N D L R : ℕ)
    (hL : 1 ≤ L) (ξ : SKRandomSeed N) (h : ℝ) (ω : Interaction M N → ℝ)
    (W : MemoTable (Fin (N + 1) × Fin (N + 1))) (env : ι → ℝ)
    (hW : ∀ u v : Fin (N + 1), W.get (u, v) = augPairWeight hM h ω u v) :
    (skSumFromPairAlg N D L R hL ξ W : RealAlg ι ℝ).eval env = skEstimator h ω D L R hL ξ := by
  unfold skSumFromPairAlg; rw [RealAlg.seqBind_eval, sumFinsetAlg_eval, skEstimator_def]
  let candA : Finset (Finset (Fin N)) := Finset.univ.filter fun A ↦ A.card ≤ D
  have hmaps : Set.MapsTo Finset.card (candA : Set (Finset (Fin N)))
      (Finset.range (min D N + 1) : Set ℕ) := fun A hA ↦ by
    have hAD : A.card ≤ D := (Finset.mem_filter.mp hA).2
    have hAN : A.card ≤ N := by simpa using A.card_le_univ
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_min hAD hAN))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hb_le : b ≤ min D N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  have hfilt : candA.filter (fun A ↦ A.card = b) =
      (Finset.univ : Finset (Fin N)).powersetCard b := by
    ext A; simp only [candA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    exact ⟨fun h1 ↦ h1.2, fun h1 ↦ ⟨h1 ▸ hb_le.trans (min_le_left D N), h1⟩⟩
  rw [RealAlg.seqBind_eval, sumListAlg_eval,
    ← List.sum_toFinset _ (subsetsCardAlg_nodup (ι := ι) N b env), subsetsCardAlg_toFinset, hfilt]
  exact Finset.sum_congr rfl fun A _ ↦ skCandidateSumFromPairAlg_eval hM N L R hL ξ h ω W _ A env hW
    (get_colorInclusionTableAlg_eval L env)

/-- Operation-count bound for `skSumFromPairAlg`. -/
theorem skSumFromPairAlg_ops_le {ι : Type*} (N D L R : ℕ) (hL : 1 ≤ L) (hR : 1 ≤ R)
    (ξ : SKRandomSeed N) (W : MemoTable (Fin (N + 1) × Fin (N + 1))) (env : ι → ℝ) :
    ((skSumFromPairAlg N D L R hL ξ W : RealAlg ι ℝ).ops env : ℝ) ≤
      skSumFromPairCostConst * (R : ℝ) * ((N : ℝ) + 2 * (L : ℝ) + 1) ^ 6 * (16 : ℝ) ^ L *
        ∑ b ∈ Finset.range (D + 1), (Nat.choose N b : ℝ) * (36 : ℝ) ^ b := by
  set Ntil : ℕ := N + 2 * L + 1
  set S_min : ℕ := ∑ b ∈ Finset.range (min D N + 1), Nat.choose N b * 36 ^ b
  have hN1 : 1 ≤ Ntil := by omega
  have hNpow2 : (N + 1) ^ 2 ≤ Ntil ^ 6 :=
    (Nat.pow_le_pow_left (by dsimp [Ntil]; omega) 2).trans (Nat.pow_le_pow_right hN1 (by omega))
  have h16pos : 1 ≤ 16 ^ L := Nat.one_le_pow L 16 (by norm_num)
  have hS1 : 1 ≤ S_min := by
    simpa using Finset.single_le_sum (f := fun b ↦ Nat.choose N b * 36 ^ b)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos (min D N)))
  have hN6 : Ntil ≤ R * Ntil ^ 6 * 16 ^ L * S_min := by
    have hmul := Nat.mul_pos (Nat.mul_pos hR h16pos) hS1
    exact (Nat.le_self_pow (by norm_num : 6 ≠ 0) Ntil).trans
      ((Nat.le_mul_of_pos_right (Ntil ^ 6) hmul).trans_eq (by ring))
  let piTable := (colorInclusionTableAlg (ι := ι) L).eval env
  have hpi : (colorInclusionTableAlg (ι := ι) L).ops env ≤
      25 * R * Ntil ^ 6 * 16 ^ L * S_min := by
    have hle := colorInclusionTableAlg_ops_le (ι := ι) L env
    have hLtil : 25 * L + 25 ≤ 25 * Ntil := by dsimp [Ntil]; omega
    nlinarith
  have hlayer : ∀ b ∈ Finset.range (min D N + 1),
      (((subsetsCardAlg (ι := ι) N b).seqBind fun sets ↦
          sumListAlg sets (skCandidateSumFromPairAlg N L R hL ξ W piTable)).ops env) ≤
        1640 * R * Ntil ^ 6 * 16 ^ L * (Nat.choose N b * 36 ^ b) := fun b hb ↦ by
    have hbN : b ≤ N := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)).trans (min_le_right D N)
    have hch1 : 1 ≤ Nat.choose N b := Nat.choose_pos hbN
    have h36pos : 1 ≤ 36 ^ b := Nat.one_le_pow b 36 (by norm_num)
    have hR16_36 : 1 ≤ R * 16 ^ L * 36 ^ b := Nat.mul_pos (Nat.mul_pos hR h16pos) h36pos
    have hW1 : 1 ≤ R * Ntil ^ 6 * 16 ^ L * 36 ^ b :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hR (Nat.pow_pos hN1)) h16pos) h36pos
    rw [RealAlg.seqBind_ops]
    have hsub : (subsetsCardAlg (ι := ι) N b).ops env ≤
        16 * R * Ntil ^ 6 * 16 ^ L * (Nat.choose N b * 36 ^ b) := by
      have h0 := (subsetsCardAlg_ops_le (ι := ι) hbN env).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hNpow2))
      exact (h0.trans (Nat.le_mul_of_pos_right _ hR16_36)).trans_eq (by ring)
    let sets := (subsetsCardAlg (ι := ι) N b).eval env
    have hlen : sets.length = Nat.choose N b := subsetsCardAlg_length N b env
    have hlist := sumListAlg_ops_le sets (skCandidateSumFromPairAlg N L R hL ξ W piTable) env
    have hmap : (sets.map fun A ↦
          (skCandidateSumFromPairAlg (ι := ι) N L R hL ξ W piTable A).ops env).sum ≤
        sets.length * (1621 * R * Ntil ^ 6 * 16 ^ L * 36 ^ b) :=
      list_map_sum_le sets _ _ fun A hA ↦ by
        have hAc : A.card = b := (mem_subsetsCardAlg_iff N b env A).mp hA
        simpa [hAc] using
          skCandidateSumFromPairAlg_ops_nat_le (ι := ι) N L R hL hR ξ W piTable A env
    rw [hlen] at hlist hmap
    have h12 : 1 + 2 * Nat.choose N b ≤
        3 * R * Ntil ^ 6 * 16 ^ L * (Nat.choose N b * 36 ^ b) := by
      have h3c : 1 + 2 * Nat.choose N b ≤ 3 * Nat.choose N b := by omega
      exact h3c.trans ((Nat.le_mul_of_pos_right _ hW1).trans_eq (by ring))
    have hmul : Nat.choose N b * (1621 * R * Ntil ^ 6 * 16 ^ L * 36 ^ b) =
        1621 * R * Ntil ^ 6 * 16 ^ L * (Nat.choose N b * 36 ^ b) := by ring
    nlinarith
  have houter := sumFinsetAlg_ops_le (Finset.range (min D N + 1))
    (fun b ↦ (subsetsCardAlg (ι := ι) N b).seqBind fun sets ↦
      sumListAlg sets (skCandidateSumFromPairAlg N L R hL ξ W piTable)) env
  rw [Finset.card_range] at houter
  have hsum_layers : ∑ b ∈ Finset.range (min D N + 1),
      (((subsetsCardAlg (ι := ι) N b).seqBind fun sets ↦
        sumListAlg sets (skCandidateSumFromPairAlg N L R hL ξ W piTable)).ops env) ≤
      1640 * R * Ntil ^ 6 * 16 ^ L * S_min :=
    (Finset.sum_le_sum hlayer).trans_eq (by rw [← Finset.mul_sum])
  have hoh : 1 + 2 * (min D N + 1) ≤ 3 * R * Ntil ^ 6 * 16 ^ L * S_min := by
    have hmin_le : min D N + 1 ≤ Ntil := by dsimp [Ntil]; omega
    nlinarith
  have hS_sub : S_min ≤ ∑ b ∈ Finset.range (D + 1), Nat.choose N b * 36 ^ b :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left D N)))
  have hnat : (skSumFromPairAlg N D L R hL ξ W : RealAlg ι ℝ).ops env ≤
      1668 * R * Ntil ^ 6 * 16 ^ L *
        ∑ b ∈ Finset.range (D + 1), Nat.choose N b * 36 ^ b := by
    unfold skSumFromPairAlg; rw [RealAlg.seqBind_ops]
    exact ((Nat.add_le_add hpi (houter.trans (Nat.add_le_add hoh hsum_layers))).trans_eq
      (by ring)).trans (Nat.mul_le_mul_left _ hS_sub)
  rw [skSumFromPairCostConst_def]; exact_mod_cast hnat

/-- Operation-count constant $C_{\mathrm{alg}}$ in `\eqref{eq:sk-evaluation-cost}` for
`skSumAlg`. -/
def skEvalCostConst : ℝ := augPairTableCostConst + skSumFromPairCostConst
/-- Definitional unfolding of `skEvalCostConst`. -/
lemma skEvalCostConst_def :
    skEvalCostConst = augPairTableCostConst + skSumFromPairCostConst := by
  unfold skEvalCostConst; rfl
/-- Positivity of `skEvalCostConst`. -/
lemma skEvalCostConst_pos : 0 < skEvalCostConst := by
  rw [skEvalCostConst_def]; exact add_pos augPairTableCostConst_pos skSumFromPairCostConst_pos

/-- End-to-end step-counted Algorithm 3 computing the randomized SK
estimator $\widetilde T^{\mathrm{SK}}_{N, D, L, R}$ from input `(h, ω)` and random seed `ξ`. -/
noncomputable def skSumAlg {M : MixedSpinOrders} (hM : M.IsSK) (N D L R : ℕ) (hL : 1 ≤ L)
    (ξ : SKRandomSeed N) : RealAlg (Unit ⊕ Interaction M N) ℝ :=
  (buildAugPairTableAlg hM N).seqBind (skSumFromPairAlg N D L R hL ξ)

/-- Exactness of `skSumAlg`: evaluates to `skEstimator h ω D L R hL ξ` for all inputs `h, ω` and
seed `ξ`. -/
@[simp] theorem skSumAlg_eval {M : MixedSpinOrders} (hM : M.IsSK) (N D L R : ℕ) (hL : 1 ≤ L)
    (ξ : SKRandomSeed N) (h : ℝ) (ω : Interaction M N → ℝ) :
    (skSumAlg hM N D L R hL ξ).eval (Sum.elim (fun _ ↦ h) ω) =
      skEstimator h ω D L R hL ξ := by
  unfold skSumAlg; rw [RealAlg.seqBind_eval]
  exact skSumFromPairAlg_eval hM N D L R hL ξ h ω _ _ (get_buildAugPairTableAlg_eval hM N h ω)

/-- Operation-count bound `\eqref{eq:sk-evaluation-cost}` for `skSumAlg`: for all `1 ≤ L`,
`1 ≤ R`, `D`, `ξ`, `h`, and `ω`, the total operation count is at most
$C_{\mathrm{alg}} R (N + 2L + 1)^6 16^L \sum_{b=0}^D \binom{N}{b} 36^b$. -/
theorem skSumAlg_ops_le {M : MixedSpinOrders} (hM : M.IsSK) (N D L R : ℕ) (hL : 1 ≤ L)
    (hR : 1 ≤ R) (ξ : SKRandomSeed N) (h : ℝ) (ω : Interaction M N → ℝ) :
    ((skSumAlg hM N D L R hL ξ).ops (Sum.elim (fun _ ↦ h) ω) : ℝ) ≤
      skEvalCostConst * (R : ℝ) * ((N : ℝ) + 2 * (L : ℝ) + 1) ^ 6 * (16 : ℝ) ^ L *
        ∑ b ∈ Finset.range (D + 1), (Nat.choose N b : ℝ) * (36 : ℝ) ^ b := by
  set env : Unit ⊕ Interaction M N → ℝ := Sum.elim (fun _ ↦ h) ω
  set Ntil : ℝ := (N : ℝ) + 2 * (L : ℝ) + 1
  set S_sum : ℝ := ∑ b ∈ Finset.range (D + 1), (Nat.choose N b : ℝ) * (36 : ℝ) ^ b
  have hNtil1 : 1 ≤ Ntil := by
    dsimp [Ntil]; linarith [show (0 : ℝ) ≤ N by positivity, show (0 : ℝ) ≤ L by positivity]
  have hN1_le : (N : ℝ) + 1 ≤ Ntil := by dsimp [Ntil]; linarith [show (0 : ℝ) ≤ L by positivity]
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h16 : (1 : ℝ) ≤ (16 : ℝ) ^ L := one_le_pow₀ (by norm_num)
  have hS1 : 1 ≤ S_sum := by
    simpa using Finset.single_le_sum (f := fun b ↦ (Nat.choose N b : ℝ) * (36 : ℝ) ^ b)
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.succ_pos D))
  have h1 : ((buildAugPairTableAlg hM N).ops env : ℝ) ≤
      augPairTableCostConst * (R : ℝ) * Ntil ^ 6 * (16 : ℝ) ^ L * S_sum := by
    have haug := buildAugPairTableAlg_ops_le hM N h ω
    have hpow26 : ((N : ℝ) + 1) ^ 2 ≤ Ntil ^ 6 :=
      (pow_le_pow_left₀ (by positivity) hN1_le 2).trans (pow_le_pow_right₀ hNtil1 (by omega))
    have hM1 : 1 ≤ (R : ℝ) * (16 : ℝ) ^ L * S_sum :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hR1 h16) hS1
    have hmul : ((N : ℝ) + 1) ^ 2 ≤ (R : ℝ) * Ntil ^ 6 * (16 : ℝ) ^ L * S_sum :=
      hpow26.trans ((le_mul_of_one_le_right (by positivity) hM1).trans_eq (by ring))
    exact haug.trans ((mul_le_mul_of_nonneg_left hmul augPairTableCostConst_pos.le).trans_eq
      (by ring))
  have h2 := skSumFromPairAlg_ops_le N D L R hL hR ξ ((buildAugPairTableAlg hM N).eval env) env
  dsimp only [Ntil, S_sum] at h1
  unfold skSumAlg; rw [RealAlg.seqBind_ops, Nat.cast_add, skEvalCostConst_def]; linarith

end SKSumAlgorithm

section PropositionSKEstimator

/-- **Proposition 4.5**: unified theorem combining exact evaluation
by `skSumAlg`, conditional unbiasedness (`\eqref{eq:sk-unbiased}`), evaluation mean-square error
(`\eqref{eq:sk-evaluation-error}`), complete mean-square error (`\eqref{eq:sk-complete-error}`)
under the additional assumption $D < \lfloor \gamma N \rfloor$, and operation-count bound
(`\eqref{eq:sk-evaluation-cost}`). -/
theorem prop_sk_estimator {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ} {J : Ω → Interaction M N → ℝ}
    (hJ : IsIIDDisorder M N P μ J) {β₀ ρ₀ β h : ℝ}
    (hr : InWeakFieldRegime M β₀ ρ₀ N β h) (hN : 2 ≤ N)
    (D : ℕ) {L R : ℕ} (hL : 1 ≤ L) (hR : 1 ≤ R) :
    (∀ (ξ : SKRandomSeed N) (ω : Interaction M N → ℝ),
      (skSumAlg hM N D L R hL ξ).eval (Sum.elim (fun _ ↦ h) ω) =
        skEstimator h ω D L R hL ξ) ∧
    (∀ ω : Interaction M N → ℝ,
      ∫ ξ, skEstimator h ω D L R hL ξ ∂(skRandomMeasure N) = skRetainedSum N h ω D L) ∧
    (∫ z : Ω × SKRandomSeed N,
        (skEstimator h (edgeWeight M N β (J z.1)) D L R hL z.2 -
          skRetainedSum N h (edgeWeight M N β (J z.1)) D L) ^ 2 ∂(P.prod (skRandomMeasure N)) ≤
      massBoundConst M β₀ ρ₀ * Real.exp (2 * (L : ℝ)) / (R : ℝ)) ∧
    (∀ {γ : ℝ}, 0 < γ → γ < 1 / 4 →
      2 ≤ Real.log (1 / (skScaleConst β₀ ρ₀ * γ)) - 1 → D < ⌊γ * (N : ℝ)⌋₊ →
      ∫ z : Ω × SKRandomSeed N,
          (skEstimator h (edgeWeight M N β (J z.1)) D L R hL z.2 -
            normPartitionFn M N β h (J z.1)) ^ 2 ∂(P.prod (skRandomMeasure N)) ≤
        massBoundConst M β₀ ρ₀ * (tempRatio M β₀) ^ (2 * (L + 1)) +
          2 * skMassConst β₀ ρ₀ * Real.exp (-skSupportScale β₀ ρ₀ N (D + 1)) +
          massBoundConst M β₀ ρ₀ * (tempRatio M β₀) ^ (3 * γ * (N : ℝ)) +
          massBoundConst M β₀ ρ₀ * Real.exp (2 * (L : ℝ)) / (R : ℝ)) ∧
    (∀ (ξ : SKRandomSeed N) (ω : Interaction M N → ℝ),
      ((skSumAlg hM N D L R hL ξ).ops (Sum.elim (fun _ ↦ h) ω) : ℝ) ≤
        skEvalCostConst * (R : ℝ) * ((N : ℝ) + 2 * (L : ℝ) + 1) ^ 6 * (16 : ℝ) ^ L *
          ∑ b ∈ Finset.range (D + 1), (Nat.choose N b : ℝ) * (36 : ℝ) ^ b) :=
  ⟨fun ξ ω ↦ skSumAlg_eval hM N D L R hL ξ h ω,
   fun ω ↦ skEstimator_unbiased hM h ω D hL hR,
   skEstimator_eval_error hM hJ hr hN D hL hR,
   fun hγ0 hγ1 hγ_deriv hD ↦ skEstimator_complete_error hM hJ hr hN hγ0 hγ1 hγ_deriv hD hL hR,
   fun ξ ω ↦ skSumAlg_ops_le hM N D L R hL hR ξ h ω⟩

/-- Concrete non-vacuity witness for Proposition 4.5: the canonical
SK model `skOrders` with standard Gaussian i.i.d. disorder satisfies every conclusion of
`prop_sk_estimator` for non-degenerate parameters ($N \ge 2$, $\beta > 0$, $h > 0$,
$D, L, R \ge 1$). -/
theorem prop_sk_estimator_witness :
    ∃ (β₀ ρ₀ γ : ℝ) (N : ℕ) (β h : ℝ) (D L R : ℕ) (hL : 1 ≤ L),
      let P := Measure.pi
        (fun _ : Interaction skOrders N ↦ ProbabilityTheory.gaussianReal 0 1)
      2 ≤ N ∧ 0 < β ∧ 0 < h ∧ 1 ≤ D ∧ 1 ≤ R ∧
      (∀ (ξ : SKRandomSeed N) (ω : Interaction skOrders N → ℝ),
        (skSumAlg skOrders_isSK N D L R hL ξ).eval (Sum.elim (fun _ ↦ h) ω) =
          skEstimator h ω D L R hL ξ) ∧
      (∀ ω : Interaction skOrders N → ℝ,
        ∫ ξ, skEstimator h ω D L R hL ξ ∂(skRandomMeasure N) = skRetainedSum N h ω D L) ∧
      (∫ z : (Interaction skOrders N → ℝ) × SKRandomSeed N,
          (skEstimator h (edgeWeight skOrders N β z.1) D L R hL z.2 -
            skRetainedSum N h (edgeWeight skOrders N β z.1) D L) ^ 2
          ∂(P.prod (skRandomMeasure N)) ≤
        massBoundConst skOrders β₀ ρ₀ * Real.exp (2 * (L : ℝ)) / (R : ℝ)) ∧
      (∫ z : (Interaction skOrders N → ℝ) × SKRandomSeed N,
          (skEstimator h (edgeWeight skOrders N β z.1) D L R hL z.2 -
            normPartitionFn skOrders N β h z.1) ^ 2
          ∂(P.prod (skRandomMeasure N)) ≤
        massBoundConst skOrders β₀ ρ₀ * (tempRatio skOrders β₀) ^ (2 * (L + 1)) +
          2 * skMassConst β₀ ρ₀ * Real.exp (-skSupportScale β₀ ρ₀ N (D + 1)) +
          massBoundConst skOrders β₀ ρ₀ * (tempRatio skOrders β₀) ^ (3 * γ * (N : ℝ)) +
          massBoundConst skOrders β₀ ρ₀ * Real.exp (2 * (L : ℝ)) / (R : ℝ)) ∧
      (∀ (ξ : SKRandomSeed N) (ω : Interaction skOrders N → ℝ),
        ((skSumAlg skOrders_isSK N D L R hL ξ).ops (Sum.elim (fun _ ↦ h) ω) : ℝ) ≤
          skEvalCostConst * (R : ℝ) * ((N : ℝ) + 2 * (L : ℝ) + 1) ^ 6 * (16 : ℝ) ^ L *
            ∑ b ∈ Finset.range (D + 1), (Nat.choose N b : ℝ) * (36 : ℝ) ^ b) := by
  obtain ⟨β₀, ρ₀, γ, N, β, h, D, L, R, hSK, hJ, hr, hN2, hβ, hh,
      hγ0, hγ1, hγd, hD1, hDlt, hL1, hR1⟩ := exists_skEstimator_complete_regime
  have hprop := prop_sk_estimator hSK hJ hr hN2 D hL1 hR1
  exact ⟨β₀, ρ₀, γ, N, β, h, D, L, R, hL1, hN2, hβ, hh, hD1, hR1,
    hprop.1, hprop.2.1, hprop.2.2.1, hprop.2.2.2.1 hγ0 hγ1 hγd hDlt, hprop.2.2.2.2⟩

end PropositionSKEstimator

end Papers.arxiv_2610_37630
