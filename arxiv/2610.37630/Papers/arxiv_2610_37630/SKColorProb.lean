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

public import Papers.arxiv_2610_37630.SKPathTables
public import Papers.arxiv_2610_37630.SKTruncation
public import Mathlib.Probability.ProductMeasure

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Color-Inclusion Probabilities, Unbiased SK Estimation, and Mean-Square Error Bounds

Formalization under standard Lean axioms of Section 4.4 (`\label{subsec:sk-estimator}`,
L1200–1305) of Qiang Wu, *"Approximate Counting for Mixed $p$-Spin Glasses in Weak External Fields
via Cluster Expansion"* (`arXiv:2610.37630v1`), covering color-inclusion probabilities
`\eqref{eq:color-inclusion}`, the canonical internal randomness space and product uniform coloring
measure, the randomized estimator `\eqref{eq:sk-estimator-definition}`, and the unbiasedness and
mean-square error bounds of Proposition 4.5 (`\label{prop:sk-estimator}`,
`\eqref{eq:sk-unbiased}`–`\eqref{eq:sk-complete-error}`).

## Main declarations

- `Papers.arxiv_2610_37630.colorInclusionProb`,
  `Papers.arxiv_2610_37630.colorInclusionProb_succ`,
  `Papers.arxiv_2610_37630.exp_neg_two_mul_le_colorInclusionProb`,
  `Papers.arxiv_2610_37630.card_outsideUsedVertices_le_two_mul`,
  `Papers.arxiv_2610_37630.card_filter_injOn_skColoring`.
- `Papers.arxiv_2610_37630.SKTrialIdx`, `Papers.arxiv_2610_37630.SKRandomSeed`,
  `Papers.arxiv_2610_37630.skSingleColorMeasure`, `Papers.arxiv_2610_37630.skRandomMeasure`,
  `Papers.arxiv_2610_37630.skSeedColoring`, `Papers.arxiv_2610_37630.map_skSeedColoring`,
  `Papers.arxiv_2610_37630.iIndepFun_skSeedColoring`.
- `Papers.arxiv_2610_37630.skSingleTrialSum`, `Papers.arxiv_2610_37630.skEstimator`,
  `Papers.arxiv_2610_37630.skClusterCoeff`,
  `Papers.arxiv_2610_37630.skEstimator_eq_sum_trialCoeff`,
  `Papers.arxiv_2610_37630.integral_skClusterCoeff`,
  `Papers.arxiv_2610_37630.integral_skClusterCoeff_sub_one_sq`,
  `Papers.arxiv_2610_37630.integral_skClusterCoeff_sub_one_sq_le`,
  `Papers.arxiv_2610_37630.skEstimator_unbiased`,
  `Papers.arxiv_2610_37630.skEstimator_eval_error`,
  `Papers.arxiv_2610_37630.skEstimator_complete_error`.

## Source correspondence

- `main.tex` (`arXiv:2610.37630v1`), Section 4.4
  (`\label{subsec:sk-estimator}`, L1200–1305, `\eqref{eq:color-inclusion}` to
  `\eqref{eq:sk-complete-error}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_37630

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

section ColorInclusionProb

/-- Probability $\pi_{m, 2L} = \frac{(2L)_m}{(2L)^m}$ that $m$ fixed outside vertices receive
pairwise distinct colors under a uniform coloring in $[2L]$ (`\eqref{eq:color-inclusion}`). -/
noncomputable def colorInclusionProb (L m : ℕ) : ℝ :=
  (Nat.descFactorial (2 * L) m : ℝ) / ((2 * (L : ℝ)) ^ m)

/-- Definitional expansion of `colorInclusionProb`. -/
lemma colorInclusionProb_def (L m : ℕ) :
    colorInclusionProb L m = (Nat.descFactorial (2 * L) m : ℝ) / ((2 * (L : ℝ)) ^ m) := by
  unfold colorInclusionProb; rfl

/-- Initial value $\pi_{0, 2L} = 1$ (`\eqref{eq:color-inclusion}`). -/
@[simp] lemma colorInclusionProb_zero (L : ℕ) : colorInclusionProb L 0 = 1 := by
  simp [colorInclusionProb_def]

/-- Multiplicative step recurrence $\pi_{m + 1, 2L} = \frac{2L - m}{2L} \pi_{m, 2L}$ with natural
subtraction, valid for all $L, m \in \mathbb N$. -/
lemma colorInclusionProb_succ (L m : ℕ) :
    colorInclusionProb L (m + 1) =
      (((2 * L - m : ℕ) : ℝ) / (2 * (L : ℝ))) * colorInclusionProb L m := by
  rw [colorInclusionProb_def, colorInclusionProb_def, Nat.descFactorial_succ, Nat.cast_mul,
    pow_succ', mul_div_mul_comm]

/-- Multiplicative step recurrence $\pi_{m + 1, 2L} = \frac{2L - m}{2L} \pi_{m, 2L}$ in real
arithmetic when $m \le 2L$. -/
lemma colorInclusionProb_succ_of_le {L m : ℕ} (hm : m ≤ 2 * L) :
    colorInclusionProb L (m + 1) =
      ((2 * (L : ℝ) - (m : ℝ)) / (2 * (L : ℝ))) * colorInclusionProb L m := by
  rw [colorInclusionProb_succ, Nat.cast_sub hm, Nat.cast_mul, Nat.cast_ofNat]

/-- Nonnegativity $\pi_{m, 2L} \ge 0$ for all $L, m \in \mathbb N$. -/
lemma colorInclusionProb_nonneg (L m : ℕ) : 0 ≤ colorInclusionProb L m := by
  rw [colorInclusionProb_def]; positivity

/-- Strict positivity $\pi_{m, 2L} > 0$ for $L \ge 1$ and $m \le 2L$ (Section 4.4, L1209). -/
lemma colorInclusionProb_pos {L m : ℕ} (hL : 1 ≤ L) (hm : m ≤ 2 * L) :
    0 < colorInclusionProb L m := by
  rw [colorInclusionProb_def]
  have hLpos : 0 < (L : ℝ) := by exact_mod_cast hL
  exact div_pos (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hm)) (by positivity)

/-- Stepwise monotonicity $\pi_{m + 1, 2L} \le \pi_{m, 2L}$. -/
lemma colorInclusionProb_succ_le (L m : ℕ) :
    colorInclusionProb L (m + 1) ≤ colorInclusionProb L m := by
  rw [colorInclusionProb_succ]
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [colorInclusionProb_nonneg 0 m]
  · have h2L : 0 < 2 * (L : ℝ) := by positivity
    have hle : ((2 * L - m : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast Nat.sub_le (2 * L) m
    exact mul_le_of_le_one_left (colorInclusionProb_nonneg L m) ((div_le_one h2L).mpr hle)

/-- Antitonicity of $m \mapsto \pi_{m, 2L}$. -/
lemma colorInclusionProb_anti (L : ℕ) : Antitone (colorInclusionProb L) :=
  antitone_nat_of_succ_le (colorInclusionProb_succ_le L)

/-- Upper bound $\pi_{m, 2L} \le 1$ for all $L, m \in \mathbb N$. -/
lemma colorInclusionProb_le_one {L m : ℕ} : colorInclusionProb L m ≤ 1 :=
  (colorInclusionProb_anti L (Nat.zero_le m)).trans_eq (colorInclusionProb_zero L)

/-- Exponential lower bound $e^{-2L} \le \pi_{m, 2L}$ for $L \ge 1$ and $m \le 2L$ (L1277). -/
theorem exp_neg_two_mul_le_colorInclusionProb {L m : ℕ} (hL : 1 ≤ L) (hm : m ≤ 2 * L) :
    Real.exp (-(2 * (L : ℝ))) ≤ colorInclusionProb L m := by
  have h2L_pos : 0 < 2 * (L : ℝ) := by have := Nat.cast_pos (α := ℝ).mpr hL; positivity
  have hpow_pos : 0 < (2 * (L : ℝ)) ^ (2 * L) := pow_pos h2L_pos (2 * L)
  have hfac_pos : 0 < ((2 * L).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hmem : 2 * L ∈ Finset.range (2 * L + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
  have hterm_le : (2 * (L : ℝ)) ^ (2 * L) / ((2 * L).factorial : ℝ) ≤ Real.exp (2 * (L : ℝ)) :=
    (Finset.single_le_sum (fun i _ ↦ by positivity) hmem).trans
      (Real.sum_le_exp_of_nonneg h2L_pos.le (2 * L + 1))
  have hmul_le : (2 * (L : ℝ)) ^ (2 * L) ≤ Real.exp (2 * (L : ℝ)) * ((2 * L).factorial : ℝ) :=
    (div_le_iff₀ hfac_pos).mp hterm_le
  have hbase : Real.exp (-(2 * (L : ℝ))) ≤ colorInclusionProb L (2 * L) := by
    rw [Real.exp_neg, colorInclusionProb_def, Nat.descFactorial_self, inv_eq_one_div,
      div_le_div_iff₀ (Real.exp_pos _) hpow_pos, one_mul]
    linarith [hmul_le]
  exact hbase.trans (colorInclusionProb_anti L hm)

/-- Every SK cluster $\Gamma$ uses at most $2|\Gamma|$ outside vertices. -/
lemma card_outsideUsedVertices_le_two_mul_card {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (A : Finset (Fin N)) (Γ : Finset (Interaction M N)) :
    (outsideUsedVertices A Γ).card ≤ 2 * Γ.card := by
  rw [card_outsideUsedVertices]
  calc (usedVertices Γ \ A).card
      ≤ (usedVertices Γ).card := Finset.card_le_card Finset.sdiff_subset
    _ ≤ ∑ e ∈ Γ, e.1.card := by rw [usedVertices_def]; exact Finset.card_biUnion_le
    _ = ∑ _e ∈ Γ, 2 := Finset.sum_congr rfl fun e _ ↦ Interaction.card_eq_two_of_isSK hM e
    _ = 2 * Γ.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Every SK cluster $\Gamma$ with $|\Gamma| \le L$ uses at most $2L$ outside vertices (L1209). -/
lemma card_outsideUsedVertices_le_two_mul {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (A : Finset (Fin N)) {Γ : Finset (Interaction M N)} {L : ℕ} (hΓ : Γ.card ≤ L) :
    (outsideUsedVertices A Γ).card ≤ 2 * L :=
  (card_outsideUsedVertices_le_two_mul_card hM A Γ).trans (Nat.mul_le_mul_left 2 hΓ)

/-- Computable decidability of `IsColorfulGraph A χ Γ` via image cardinality. -/
instance instDecidableIsColorfulGraph {M : MixedSpinOrders} {N : ℕ} (A : Finset (Fin N)) {L : ℕ}
    (χ : SKColoring N A L) (Γ : Finset (Interaction M N)) : Decidable (IsColorfulGraph A χ Γ) :=
  decidable_of_iff (((outsideUsedVertices A Γ).image χ).card = (outsideUsedVertices A Γ).card)
    (by rw [Finset.card_image_iff, isColorfulGraph_iff])

private lemma nat_card_filter_injOn_skColoring {N : ℕ} (A : Finset (Fin N)) (L : ℕ)
    (U : Finset (OutsideVertex N A)) :
    (Finset.univ.filter fun χ : SKColoring N A L ↦
        (U : Set (OutsideVertex N A)).InjOn χ).card =
      Nat.descFactorial (2 * L) U.card * (2 * L) ^ (Fintype.card (OutsideVertex N A) - U.card) := by
  classical
  let InjU : Finset (U → Fin (2 * L)) := Finset.univ.filter Function.Injective
  let ComplU : Type := { v : OutsideVertex N A // v ∉ U }
  have hcard_inj : InjU.card = Nat.descFactorial (2 * L) U.card := by
    have hbij : InjU.card = (Finset.univ : Finset (U ↪ Fin (2 * L))).card :=
      Finset.card_bij (fun f hf ↦ ⟨f, (Finset.mem_filter.mp hf).2⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ funext fun x ↦ congrArg (fun e : U ↪ Fin (2 * L) ↦ e x) h)
        (fun e _ ↦ ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.injective⟩, rfl⟩)
    rw [hbij, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]
  have hcard_compl : Fintype.card ComplU = Fintype.card (OutsideVertex N A) - U.card := by
    have heq : Fintype.card ComplU = (Finset.univ \ U).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun v ↦ ⟨v.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, v.2⟩⟩
          invFun := fun v ↦ ⟨v.1, (Finset.mem_sdiff.mp v.2).2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ]
  have hprod : (Finset.univ.filter fun χ : SKColoring N A L ↦
        (U : Set (OutsideVertex N A)).InjOn χ).card =
      (InjU ×ˢ (Finset.univ : Finset (ComplU → Fin (2 * L)))).card := by
    refine Finset.card_bij (fun χ _ ↦ (fun u : U ↦ χ u.1, fun w : ComplU ↦ χ w.1))
      (fun χ hχ ↦ Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun u₁ u₂ hu ↦ Subtype.ext ((Finset.mem_filter.mp hχ).2 u₁.2 u₂.2 hu)⟩,
        Finset.mem_univ _⟩) (fun χ₁ _ χ₂ _ heq ↦ ?_) (fun p hp ↦ ?_)
    · ext v; by_cases hv : v ∈ U
      · simpa using congr_arg (fun f : U → Fin (2 * L) ↦ (f ⟨v, hv⟩).1) (congrArg Prod.fst heq)
      · simpa using congr_arg (fun g : ComplU → Fin (2 * L) ↦ (g ⟨v, hv⟩).1)
          (congrArg Prod.snd heq)
    · refine ⟨fun v ↦ if hv : v ∈ U then p.1 ⟨v, hv⟩ else p.2 ⟨v, hv⟩, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v₁ hv₁ v₂ hv₂ h ↦ ?_⟩
        have hv₁' : v₁ ∈ U := hv₁; have hv₂' : v₂ ∈ U := hv₂
        simp only [hv₁', hv₂', ↓reduceDIte] at h
        exact congrArg Subtype.val ((Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2 h)
      · exact Prod.ext (funext fun u ↦ by simp [u.2]) (funext fun w ↦ by simp [w.2])
  rw [hprod, Finset.card_product, hcard_inj, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, hcard_compl]

/-- Exact combinatorial identity counting outside colorings injective on $U \subseteq A^c$
(`\eqref{eq:color-inclusion}`): for every $L \ge 1$ and $U \subseteq A^c$, the number of colorings
$\chi : A^c \to [2L]$ injective on $U$ equals $\pi_{|U|, 2L} \cdot |\mathrm{SKColoring}\,N\,A\,L|$.
-/
theorem card_filter_injOn_skColoring {N : ℕ} (A : Finset (Fin N)) {L : ℕ} (hL : 1 ≤ L)
    (U : Finset (OutsideVertex N A)) :
    ((Finset.univ.filter fun χ : SKColoring N A L ↦
        (U : Set (OutsideVertex N A)).InjOn χ).card : ℝ) =
      colorInclusionProb L U.card * (Fintype.card (SKColoring N A L) : ℝ) := by
  have h2L_ne : (2 * (L : ℝ)) ^ U.card ≠ 0 := by have := Nat.cast_pos (α := ℝ).mpr hL; positivity
  have hcard_all : (Fintype.card (SKColoring N A L) : ℝ) =
      (2 * (L : ℝ)) ^ (Fintype.card (OutsideVertex N A) - U.card) * (2 * (L : ℝ)) ^ U.card := by
    rw [Fintype.card_fun, Fintype.card_fin, ← pow_add, Nat.sub_add_cancel (Finset.card_le_univ U)]
    push_cast; rfl
  rw [nat_card_filter_injOn_skColoring A L U, colorInclusionProb_def, hcard_all]
  push_cast; field_simp [h2L_ne]

end ColorInclusionProb

section RandomSeedMeasure

/-- Trial index $(\ell, A, n)$ indexing edge cutoff $L = \ell + 1$, candidate branching set
$A \subseteq [N]$, and trial number $n \in \mathbb N$. -/
abbrev SKTrialIdx (N : ℕ) : Type := ℕ × Finset (Fin N) × ℕ

/-- Canonical internal randomness space $\prod_{(\ell, A, n)} (A^c \to [2(\ell + 1)])$ of outside
colorings across all cutoffs, candidate sets, and trials. -/
abbrev SKRandomSeed (N : ℕ) : Type := ∀ p : SKTrialIdx N, SKColoring N p.2.1 (p.1 + 1)

/-- Normalized counting (uniform) measure on outside colorings `SKColoring N A L`. -/
noncomputable def skSingleColorMeasure (N : ℕ) (A : Finset (Fin N)) (L : ℕ) :
    Measure (SKColoring N A L) := (Fintype.card (SKColoring N A L) : ℝ≥0∞)⁻¹ • Measure.count

/-- Definitional expansion of `skSingleColorMeasure`. -/
lemma skSingleColorMeasure_def (N : ℕ) (A : Finset (Fin N)) (L : ℕ) :
    skSingleColorMeasure N A L = (Fintype.card (SKColoring N A L) : ℝ≥0∞)⁻¹ • Measure.count := by
  unfold skSingleColorMeasure; rfl

/-- For $L \ge 1$, `SKColoring N A L` is nonempty. -/
lemma nonempty_skColoring_of_one_le (N : ℕ) (A : Finset (Fin N)) {L : ℕ} (hL : 1 ≤ L) :
    Nonempty (SKColoring N A L) := ⟨fun _ ↦ ⟨0, by omega⟩⟩

/-- For $L \ge 1$, `skSingleColorMeasure N A L` is a probability measure. -/
lemma isProbabilityMeasure_skSingleColorMeasure_of_one_le {N : ℕ} (A : Finset (Fin N)) {L : ℕ}
    (hL : 1 ≤ L) : IsProbabilityMeasure (skSingleColorMeasure N A L) := by
  have _ : Nonempty (SKColoring N A L) := nonempty_skColoring_of_one_le N A hL
  refine ⟨?_⟩
  rw [skSingleColorMeasure_def, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card]
  exact ENNReal.inv_mul_cancel
    (Nat.cast_ne_zero.mpr (Fintype.card_pos (α := SKColoring N A L)).ne')
    (ENNReal.natCast_ne_top _)

/-- `skSingleColorMeasure N A (ℓ + 1)` is a probability measure for every $N$, $A$, and $\ell$. -/
instance instIsProbabilityMeasureSKSingleColorMeasureSucc (N : ℕ) (A : Finset (Fin N)) (ℓ : ℕ) :
    IsProbabilityMeasure (skSingleColorMeasure N A (ℓ + 1)) :=
  isProbabilityMeasure_skSingleColorMeasure_of_one_le A (Nat.succ_pos ℓ)

/-- Expectation under `skSingleColorMeasure N A L` equals the uniform finite average over all
outside colorings $\chi \in \mathrm{SKColoring}\,N\,A\,L$. -/
theorem integral_skSingleColorMeasure (N : ℕ) (A : Finset (Fin N)) (L : ℕ)
    (g : SKColoring N A L → ℝ) :
    ∫ χ, g χ ∂(skSingleColorMeasure N A L) =
      (Fintype.card (SKColoring N A L) : ℝ)⁻¹ * ∑ χ : SKColoring N A L, g χ := by
  rw [skSingleColorMeasure_def, integral_smul_measure, integral_fintype Integrable.of_finite,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  congr 1; exact Finset.sum_congr rfl fun χ _ ↦ by rw [count_real_singleton, one_smul]

/-- Infinite product probability measure on `SKRandomSeed N` drawing independent uniform outside
colorings at every trial index $(\ell, A, n)$. -/
noncomputable def skRandomMeasure (N : ℕ) : Measure (SKRandomSeed N) :=
  Measure.infinitePi (fun p : SKTrialIdx N ↦ skSingleColorMeasure N p.2.1 (p.1 + 1))

/-- Definitional expansion of `skRandomMeasure`. -/
lemma skRandomMeasure_def (N : ℕ) :
    skRandomMeasure N =
      Measure.infinitePi (fun p : SKTrialIdx N ↦ skSingleColorMeasure N p.2.1 (p.1 + 1)) := by
  unfold skRandomMeasure; rfl

/-- `skRandomMeasure N` is a probability measure for every $N$. -/
instance instIsProbabilityMeasureSKRandomMeasure (N : ℕ) :
    IsProbabilityMeasure (skRandomMeasure N) := by rw [skRandomMeasure_def]; infer_instance

/-- Outside coloring $\chi_{A, n} : A^c \to [2L]$ extracted from `ξ : SKRandomSeed N` for candidate
set $A$, edge cutoff $L \ge 1$, and trial $n$. -/
def skSeedColoring {N : ℕ} (ξ : SKRandomSeed N) (A : Finset (Fin N)) {L : ℕ} (hL : 1 ≤ L)
    (n : ℕ) : SKColoring N A L := fun v ↦ Fin.cast (by omega) (ξ (L - 1, A, n) v)

/-- Definitional expansion of `skSeedColoring`. -/
lemma skSeedColoring_def {N : ℕ} (ξ : SKRandomSeed N) (A : Finset (Fin N)) {L : ℕ} (hL : 1 ≤ L)
    (n : ℕ) : skSeedColoring ξ A hL n = fun v ↦ Fin.cast (by omega) (ξ (L - 1, A, n) v) := by
  unfold skSeedColoring; rfl

/-- Pointwise evaluation of `skSeedColoring`. -/
@[simp] lemma skSeedColoring_apply {N : ℕ} (ξ : SKRandomSeed N) (A : Finset (Fin N)) {L : ℕ}
    (hL : 1 ≤ L) (n : ℕ) (v : OutsideVertex N A) :
    skSeedColoring ξ A hL n v = Fin.cast (by omega) (ξ (L - 1, A, n) v) := by
  unfold skSeedColoring; rfl

/-- Measurability of `ξ ↦ skSeedColoring ξ A hL n` for fixed $A$, $L \ge 1$, and $n$. -/
lemma measurable_skSeedColoring {N : ℕ} (A : Finset (Fin N)) {L : ℕ} (hL : 1 ≤ L) (n : ℕ) :
    Measurable (fun ξ : SKRandomSeed N ↦ skSeedColoring ξ A hL n) := by
  obtain ⟨ℓ, rfl⟩ : ∃ ℓ, L = ℓ + 1 := ⟨L - 1, by omega⟩
  have heq : (fun ξ : SKRandomSeed N ↦ skSeedColoring ξ A hL n) = fun ξ ↦ ξ (ℓ, A, n) := by
    ext ξ v; simp
  rw [heq]; exact measurable_pi_apply (ℓ, A, n)

/-- Marginal distribution of `skSeedColoring ξ A hL n` under `skRandomMeasure N` equals
`skSingleColorMeasure N A L`. -/
theorem map_skSeedColoring {N : ℕ} (A : Finset (Fin N)) {L : ℕ} (hL : 1 ≤ L) (n : ℕ) :
    (skRandomMeasure N).map (fun ξ ↦ skSeedColoring ξ A hL n) = skSingleColorMeasure N A L := by
  obtain ⟨ℓ, rfl⟩ : ∃ ℓ, L = ℓ + 1 := ⟨L - 1, by omega⟩
  have heq : (fun ξ : SKRandomSeed N ↦ skSeedColoring ξ A hL n) = fun ξ ↦ ξ (ℓ, A, n) := by
    ext ξ v; simp
  rw [heq, skRandomMeasure_def]; exact Measure.infinitePi_map_eval _ (ℓ, A, n)

/-- Mutual independence of the trial colorings `n ↦ skSeedColoring ξ A hL n` under
`skRandomMeasure N` for any fixed candidate set $A$ and cutoff $L \ge 1$. -/
theorem iIndepFun_skSeedColoring {N : ℕ} (A : Finset (Fin N)) {L : ℕ} (hL : 1 ≤ L) :
    iIndepFun (fun (n : ℕ) (ξ : SKRandomSeed N) ↦ skSeedColoring ξ A hL n)
      (skRandomMeasure N) := by
  obtain ⟨ℓ, rfl⟩ : ∃ ℓ, L = ℓ + 1 := ⟨L - 1, by omega⟩
  have heq : (fun (n : ℕ) (ξ : SKRandomSeed N) ↦ skSeedColoring ξ A hL n) =
      fun n ξ ↦ ξ (ℓ, A, n) := by ext n ξ v; simp
  have hmarg : ∀ n : ℕ,
      (skRandomMeasure N).map (fun ξ ↦ ξ (ℓ, A, n)) = skSingleColorMeasure N A (ℓ + 1) := fun n ↦ by
    rw [skRandomMeasure_def]; exact Measure.infinitePi_map_eval _ (ℓ, A, n)
  rw [heq, iIndepFun_iff_map_fun_eq_infinitePi_map (fun n ↦ measurable_pi_apply (ℓ, A, n))]
  simp_rw [hmarg]
  have hinj : Function.Injective (fun n : ℕ ↦ ((ℓ, A, n) : SKTrialIdx N)) := fun _ _ h ↦ by
    simpa using h
  rw [skRandomMeasure_def, Measure.map_infinitePi_infinitePi_of_inj hinj]

/-- Expectation of a function of `skSeedColoring ξ A hL n` under `skRandomMeasure N` reduces to
`skSingleColorMeasure N A L`. -/
lemma integral_comp_skSeedColoring {N : ℕ} (A : Finset (Fin N)) {L : ℕ} (hL : 1 ≤ L) (n : ℕ)
    (g : SKColoring N A L → ℝ) :
    ∫ ξ, g (skSeedColoring ξ A hL n) ∂(skRandomMeasure N) =
      ∫ χ, g χ ∂(skSingleColorMeasure N A L) := by
  rw [← map_skSeedColoring A hL n, integral_map (measurable_skSeedColoring A hL n).aemeasurable
    (Measurable.of_discrete (f := g)).aestronglyMeasurable]

end RandomSeedMeasure

section EstimatorAndErrorBounds

/-- Single-trial bias-corrected colorful cluster sum for candidate branching set $A$ and outside
coloring $\chi$ (Section 4.4, L1213–1215):
$\sum_{k=0}^L \sum_{S \subseteq [2L]} f_A^\chi(k, S) / \pi_{|S|, 2L}$. -/
noncomputable def skSingleTrialSum {M : MixedSpinOrders} {N : ℕ} (h : ℝ)
    (ω : Interaction M N → ℝ) (A : Finset (Fin N)) (L : ℕ) (χ : SKColoring N A L) : ℝ :=
  ∑ k ∈ Finset.range (L + 1),
    ∑ S : Finset (Fin (2 * L)), colorfulGraphSum h ω A χ k S / colorInclusionProb L S.card

/-- Definitional expansion of `skSingleTrialSum`. -/
lemma skSingleTrialSum_def {M : MixedSpinOrders} {N : ℕ} (h : ℝ)
    (ω : Interaction M N → ℝ) (A : Finset (Fin N)) (L : ℕ) (χ : SKColoring N A L) :
    skSingleTrialSum h ω A L χ = ∑ k ∈ Finset.range (L + 1),
      ∑ S : Finset (Fin (2 * L)), colorfulGraphSum h ω A χ k S / colorInclusionProb L S.card := by
  unfold skSingleTrialSum; rfl

/-- Cluster-wise expansion of `skSingleTrialSum` over retained clusters $\Gamma$ with
$\mathrm{Br}(\Gamma) = A$ and $|\Gamma| \le L$. -/
lemma skSingleTrialSum_eq_sum_filter {M : MixedSpinOrders} {N : ℕ} (h : ℝ)
    (ω : Interaction M N → ℝ) (A : Finset (Fin N)) (L : ℕ) (χ : SKColoring N A L) :
    skSingleTrialSum h ω A L χ =
      ∑ Γ ∈ (Finset.univ : Finset (Finset (Interaction M N))).filter
          (fun Γ ↦ branchingVertices Γ = A ∧ Γ.card ≤ L),
        (if IsColorfulGraph A χ Γ then
          (colorInclusionProb L (outsideUsedVertices A Γ).card)⁻¹ else 0) *
          clusterWeight h ω Γ := by
  classical
  rw [skSingleTrialSum_def]
  let idxSet : Finset (ℕ × Finset (Fin (2 * L))) :=
    Finset.range (L + 1) ×ˢ (Finset.univ : Finset (Finset (Fin (2 * L))))
  let colRet : Finset (Finset (Interaction M N)) :=
    Finset.univ.filter fun Γ ↦ IsColorfulGraph A χ Γ ∧ branchingVertices Γ = A ∧ Γ.card ≤ L
  have hprod_sum : (∑ k ∈ Finset.range (L + 1), ∑ S : Finset (Fin (2 * L)),
        colorfulGraphSum h ω A χ k S / colorInclusionProb L S.card) =
      ∑ p ∈ idxSet, ∑ Γ ∈ colorfulGraphs A χ p.1 p.2,
        clusterWeight h ω Γ / colorInclusionProb L (outsideUsedVertices A Γ).card := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun S _ ↦ ?_
    rw [colorfulGraphSum_def, Finset.sum_div]
    exact Finset.sum_congr rfl fun Γ hΓ ↦ by rw [card_outsideUsedVertices_of_mem_colorfulGraphs hΓ]
  have hmaps : Set.MapsTo
      (fun Γ : Finset (Interaction M N) ↦ (Γ.card, (outsideUsedVertices A Γ).image χ))
      (colRet : Set _) (idxSet : Set _) := fun Γ hΓ ↦
    Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hΓ).2.2.2), Finset.mem_univ _⟩
  have hfib : (∑ p ∈ idxSet, ∑ Γ ∈ colorfulGraphs A χ p.1 p.2,
        clusterWeight h ω Γ / colorInclusionProb L (outsideUsedVertices A Γ).card) =
      ∑ Γ ∈ colRet,
        clusterWeight h ω Γ / colorInclusionProb L (outsideUsedVertices A Γ).card := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun ⟨k, S⟩ hp ↦ ?_
    have hk : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hp).1)
    congr 1; ext Γ
    simp only [colRet, Finset.mem_filter, Finset.mem_univ, true_and, mem_colorfulGraphs_iff,
      Prod.mk.injEq]
    exact ⟨fun ⟨hcol, hbr, hcard, himg⟩ ↦ ⟨⟨hcol, hbr, hcard ▸ hk⟩, hcard, himg⟩,
      fun ⟨⟨hcol, hbr, _⟩, hcard, himg⟩ ↦ ⟨hcol, hbr, hcard, himg⟩⟩
  rw [hprod_sum, hfib]
  have hrew : ∀ Γ : Finset (Interaction M N),
      (if IsColorfulGraph A χ Γ then
          (colorInclusionProb L (outsideUsedVertices A Γ).card)⁻¹ else 0) * clusterWeight h ω Γ =
      if IsColorfulGraph A χ Γ then
        clusterWeight h ω Γ / colorInclusionProb L (outsideUsedVertices A Γ).card else 0 :=
    fun Γ ↦ by split_ifs <;> ring
  simp_rw [hrew, ← Finset.sum_filter]
  congr 1; ext Γ; simp only [colRet, Finset.mem_filter, Finset.mem_univ, true_and]; tauto

private lemma integral_singleTrialIndicator {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ}
    (A : Finset (Fin N)) {L : ℕ} (hL : 1 ≤ L) {Γ : Finset (Interaction M N)} (hΓ : Γ.card ≤ L) :
    ∫ χ, (if IsColorfulGraph A χ Γ then
        (colorInclusionProb L (outsideUsedVertices A Γ).card)⁻¹ else (0 : ℝ))
      ∂(skSingleColorMeasure N A L) = 1 := by
  have hp_pos : 0 < colorInclusionProb L (outsideUsedVertices A Γ).card :=
    colorInclusionProb_pos hL (card_outsideUsedVertices_le_two_mul hM A hΓ)
  have _ : Nonempty (SKColoring N A L) := nonempty_skColoring_of_one_le N A hL
  have hcard_ne : (Fintype.card (SKColoring N A L) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos (α := SKColoring N A L)).ne'
  rw [integral_skSingleColorMeasure, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  simp only [isColorfulGraph_iff]
  rw [card_filter_injOn_skColoring A hL (outsideUsedVertices A Γ)]
  field_simp [hp_pos.ne', hcard_ne]

/-- Single-trial unbiasedness identity (Section 4.4, L1212–1216): for every SK model, $L \ge 1$,
and candidate set $A \subseteq [N]$, the color expectation of `skSingleTrialSum` equals the exact
retained cluster sum at branching set $A$. -/
theorem integral_skSingleTrialSum {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ} (h : ℝ)
    (ω : Interaction M N → ℝ) (A : Finset (Fin N)) {L : ℕ} (hL : 1 ≤ L) :
    ∫ χ, skSingleTrialSum h ω A L χ ∂(skSingleColorMeasure N A L) =
      ∑ Γ ∈ (Finset.univ : Finset (Finset (Interaction M N))).filter
          (fun Γ ↦ branchingVertices Γ = A ∧ Γ.card ≤ L),
        clusterWeight h ω Γ := by
  have _ := isProbabilityMeasure_skSingleColorMeasure_of_one_le A hL
  simp_rw [skSingleTrialSum_eq_sum_filter]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_congr rfl fun Γ hΓ ↦ ?_
  rw [integral_mul_const, integral_singleTrialIndicator hM A hL (Finset.mem_filter.mp hΓ).2.2,
    one_mul]

/-- Full randomized SK estimator $\widetilde T^{\mathrm{SK}}_{N, D, L, R}$ averaging $R$
independent color trials over every candidate branching set $A \subseteq [N]$ with $|A| \le D$
(`\eqref{eq:sk-estimator-definition}`). -/
noncomputable def skEstimator {M : MixedSpinOrders} {N : ℕ} (h : ℝ)
    (ω : Interaction M N → ℝ) (D L R : ℕ) (hL : 1 ≤ L) (ξ : SKRandomSeed N) : ℝ :=
  ∑ A ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun A ↦ A.card ≤ D),
    ((R : ℝ)⁻¹ * ∑ n ∈ Finset.range R, skSingleTrialSum h ω A L (skSeedColoring ξ A hL n))

/-- Definitional expansion of `skEstimator`. -/
lemma skEstimator_def {M : MixedSpinOrders} {N : ℕ} (h : ℝ)
    (ω : Interaction M N → ℝ) (D L R : ℕ) (hL : 1 ≤ L) (ξ : SKRandomSeed N) :
    skEstimator h ω D L R hL ξ =
      ∑ A ∈ (Finset.univ : Finset (Finset (Fin N))).filter (fun A ↦ A.card ≤ D),
        ((R : ℝ)⁻¹ * ∑ n ∈ Finset.range R, skSingleTrialSum h ω A L (skSeedColoring ξ A hL n)) := by
  unfold skEstimator; rfl

/-- Empirical inclusion-corrected coefficient $c_\Gamma = \frac{1}{R} \sum_{n=1}^R
\frac{\mathbf 1_n(\Gamma)}{\pi_{m, 2L}}$ assigned to cluster $\Gamma$ at $A = \mathrm{Br}(\Gamma)$
across $R$ independent trials (Section 4.4, L1274–1276). -/
noncomputable def skClusterCoeff {M : MixedSpinOrders} {N L : ℕ} (hL : 1 ≤ L) (R : ℕ)
    (ξ : SKRandomSeed N) (Γ : Finset (Interaction M N)) : ℝ :=
  (R : ℝ)⁻¹ * ∑ n ∈ Finset.range R,
    if (IsColorfulGraph (branchingVertices Γ)
        (skSeedColoring ξ (branchingVertices Γ) hL n) Γ) then
      (colorInclusionProb L (outsideUsedVertices (branchingVertices Γ) Γ).card)⁻¹ else 0

/-- Definitional expansion of `skClusterCoeff`. -/
lemma skClusterCoeff_def {M : MixedSpinOrders} {N L : ℕ} (hL : 1 ≤ L) (R : ℕ)
    (ξ : SKRandomSeed N) (Γ : Finset (Interaction M N)) :
    skClusterCoeff hL R ξ Γ = (R : ℝ)⁻¹ * ∑ n ∈ Finset.range R,
      if (IsColorfulGraph (branchingVertices Γ)
          (skSeedColoring ξ (branchingVertices Γ) hL n) Γ) then
        (colorInclusionProb L (outsideUsedVertices (branchingVertices Γ) Γ).card)⁻¹ else 0 := by
  unfold skClusterCoeff; rfl

/-- Exact expansion of `skEstimator` as a weighted cluster sum $\sum_{|\mathrm{Br}(\Gamma)| \le D,\,
|\Gamma| \le L} c_\Gamma W_h(\Gamma)$ (Section 4.4, L1273–1276). -/
theorem skEstimator_eq_sum_trialCoeff {M : MixedSpinOrders} {N : ℕ} (h : ℝ)
    (ω : Interaction M N → ℝ) (D L R : ℕ) (hL : 1 ≤ L) (ξ : SKRandomSeed N) :
    skEstimator h ω D L R hL ξ =
      ∑ Γ ∈ (Finset.univ : Finset (Finset (Interaction M N))).filter
          (fun Γ ↦ (branchingVertices Γ).card ≤ D ∧ Γ.card ≤ L),
        skClusterCoeff hL R ξ Γ * clusterWeight h ω Γ := by
  classical
  rw [skEstimator_def]
  let candA : Finset (Finset (Fin N)) := Finset.univ.filter fun A ↦ A.card ≤ D
  let retΓ : Finset (Finset (Interaction M N)) :=
    Finset.univ.filter fun Γ ↦ (branchingVertices Γ).card ≤ D ∧ Γ.card ≤ L
  have hmaps : Set.MapsTo (branchingVertices (M := M) (N := N)) (retΓ : Set _) (candA : Set _) :=
    fun Γ hΓ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hΓ).2.1⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hAD : A.card ≤ D := (Finset.mem_filter.mp hA).2
  have hfib_eq : retΓ.filter (fun Γ ↦ branchingVertices Γ = A) =
      (Finset.univ : Finset (Finset (Interaction M N))).filter
        (fun Γ ↦ branchingVertices Γ = A ∧ Γ.card ≤ L) := by
    ext Γ; simp only [retΓ, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨_, hcard⟩, hbr⟩ ↦ ⟨hbr, hcard⟩, fun ⟨hbr, hcard⟩ ↦ ⟨⟨hbr ▸ hAD, hcard⟩, hbr⟩⟩
  rw [hfib_eq]; simp_rw [skSingleTrialSum_eq_sum_filter]; rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Γ hΓ ↦ ?_
  rw [skClusterCoeff_def, (Finset.mem_filter.mp hΓ).2.1, ← Finset.sum_mul, ← mul_assoc]

private lemma measurable_skClusterCoeff {M : MixedSpinOrders} {N L : ℕ} (hL : 1 ≤ L) (R : ℕ)
    (Γ : Finset (Interaction M N)) :
    Measurable (fun ξ : SKRandomSeed N ↦ skClusterCoeff hL R ξ Γ) := by
  simp_rw [skClusterCoeff_def]
  refine measurable_const.mul (Finset.measurable_sum (Finset.range R) fun n _ ↦ ?_)
  let g : SKColoring N (branchingVertices Γ) L → ℝ := fun χ ↦
    if IsColorfulGraph (branchingVertices Γ) χ Γ then
      (colorInclusionProb L (outsideUsedVertices (branchingVertices Γ) Γ).card)⁻¹ else 0
  exact (Measurable.of_discrete (f := g)).comp
    (measurable_skSeedColoring (branchingVertices Γ) hL n)

private lemma abs_skClusterCoeff_le {M : MixedSpinOrders} {N L : ℕ} (hL : 1 ≤ L) (R : ℕ)
    (ξ : SKRandomSeed N) (Γ : Finset (Interaction M N)) :
    |skClusterCoeff hL R ξ Γ| ≤
      (colorInclusionProb L (outsideUsedVertices (branchingVertices Γ) Γ).card)⁻¹ * (R : ℝ) := by
  set c := (colorInclusionProb L (outsideUsedVertices (branchingVertices Γ) Γ).card)⁻¹
  have hc_nn : 0 ≤ c := inv_nonneg.mpr (colorInclusionProb_nonneg _ _)
  rw [skClusterCoeff_def, abs_mul, abs_inv, abs_of_nonneg (Nat.cast_nonneg R)]
  have hsum_le : |∑ n ∈ Finset.range R,
      if IsColorfulGraph (branchingVertices Γ)
          (skSeedColoring ξ (branchingVertices Γ) hL n) Γ then c else 0| ≤ (R : ℝ) * c := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun n _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
    split_ifs; exacts [(abs_of_nonneg hc_nn).le, by simpa using hc_nn]
  rcases Nat.eq_zero_or_pos R with rfl | hR_pos
  · simp
  · have hR_ne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR_pos.ne'
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans
      ((by field_simp [hR_ne] : (R : ℝ)⁻¹ * ((R : ℝ) * c) = c).trans_le
        (le_mul_of_one_le_right hc_nn (by exact_mod_cast hR_pos)))

/-- Every empirical cluster coefficient `skClusterCoeff hL R · Γ` is bounded and hence in $L^p$
with respect to `skRandomMeasure N`. -/
lemma memLp_skClusterCoeff {M : MixedSpinOrders} {N L : ℕ} (hL : 1 ≤ L) (R : ℕ)
    (Γ : Finset (Interaction M N)) (p : ℝ≥0∞) :
    MemLp (fun ξ : SKRandomSeed N ↦ skClusterCoeff hL R ξ Γ) p (skRandomMeasure N) :=
  MemLp.of_bound (measurable_skClusterCoeff hL R Γ).aestronglyMeasurable
    ((colorInclusionProb L (outsideUsedVertices (branchingVertices Γ) Γ).card)⁻¹ * (R : ℝ))
    (Filter.Eventually.of_forall fun ξ ↦
      (Real.norm_eq_abs _).trans_le (abs_skClusterCoeff_le hL R ξ Γ))

/-- Unit color expectation $\mathbb E_\chi[c_\Gamma] = 1$ for every SK cluster $\Gamma$ with
$|\Gamma| \le L$ when $L, R \ge 1$ (`\eqref{eq:sk-coefficient-variance}`, first part). -/
theorem integral_skClusterCoeff {M : MixedSpinOrders} (hM : M.IsSK) {N L R : ℕ}
    (hL : 1 ≤ L) (hR : 1 ≤ R) {Γ : Finset (Interaction M N)} (hΓ : Γ.card ≤ L) :
    ∫ ξ, skClusterCoeff hL R ξ Γ ∂(skRandomMeasure N) = 1 := by
  set A := branchingVertices Γ
  set c := (colorInclusionProb L (outsideUsedVertices A Γ).card)⁻¹
  have hc_nn : 0 ≤ c := inv_nonneg.mpr (colorInclusionProb_nonneg _ _)
  let g : SKColoring N A L → ℝ := fun χ ↦ if IsColorfulGraph A χ Γ then c else 0
  have hg_int : ∀ n : ℕ,
      Integrable (fun ξ : SKRandomSeed N ↦ g (skSeedColoring ξ A hL n)) (skRandomMeasure N) :=
    fun n ↦ MemLp.integrable le_rfl (MemLp.of_bound
      ((Measurable.of_discrete (f := g)).comp
        (measurable_skSeedColoring A hL n)).aestronglyMeasurable c
      (Filter.Eventually.of_forall fun ξ ↦ by
        simp only [g, Real.norm_eq_abs]; split_ifs
        · exact (abs_of_nonneg hc_nn).le
        · rw [abs_zero]; exact hc_nn))
  simp_rw [skClusterCoeff_def]
  rw [integral_const_mul, integral_finsetSum (Finset.range R) (fun n _ ↦ hg_int n)]
  have hterm : ∀ n ∈ Finset.range R,
      ∫ ξ, g (skSeedColoring ξ A hL n) ∂(skRandomMeasure N) = 1 := fun n _ ↦ by
    rw [integral_comp_skSeedColoring A hL n g]; exact integral_singleTrialIndicator hM A hL hΓ
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega : R ≠ 0))]

/-- Exact variance identity $\mathbb E_\chi[(c_\Gamma - 1)^2] =
\frac{1 - \pi_{m, 2L}}{R \pi_{m, 2L}}$ for every SK cluster $\Gamma$ with $|\Gamma| \le L$ when
$L, R \ge 1$ (`\eqref{eq:sk-coefficient-variance}`, second part). -/
theorem integral_skClusterCoeff_sub_one_sq {M : MixedSpinOrders} (hM : M.IsSK) {N L R : ℕ}
    (hL : 1 ≤ L) (hR : 1 ≤ R) {Γ : Finset (Interaction M N)} (hΓ : Γ.card ≤ L) :
    ∫ ξ, (skClusterCoeff hL R ξ Γ - 1) ^ 2 ∂(skRandomMeasure N) =
      (1 - colorInclusionProb L (outsideUsedVertices (branchingVertices Γ) Γ).card) /
        ((R : ℝ) * colorInclusionProb L (outsideUsedVertices (branchingVertices Γ) Γ).card) := by
  set A : Finset (Fin N) := branchingVertices Γ
  set m : ℕ := (outsideUsedVertices A Γ).card
  set p : ℝ := colorInclusionProb L m
  have hp_pos : 0 < p := colorInclusionProb_pos hL (card_outsideUsedVertices_le_two_mul hM A hΓ)
  have hR_ne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega : R ≠ 0)
  have _ := isProbabilityMeasure_skSingleColorMeasure_of_one_le A hL
  let g : SKColoring N A L → ℝ := fun χ ↦ (if IsColorfulGraph A χ Γ then p⁻¹ else 0) - 1
  let Y : ℕ → SKRandomSeed N → ℝ := fun n ξ ↦ g (skSeedColoring ξ A hL n)
  have hg_meas : Measurable g := Measurable.of_discrete
  have hY_meas : ∀ n, Measurable (Y n) := fun n ↦ hg_meas.comp (measurable_skSeedColoring A hL n)
  have hY_bound : ∀ n ξ, |Y n ξ| ≤ p⁻¹ + 1 := fun n ξ ↦ by
    dsimp [Y, g]; split_ifs
    · exact (abs_sub _ _).trans (by rw [abs_of_pos (inv_pos.mpr hp_pos), abs_one])
    · norm_num; positivity
  have hY_prod_int : ∀ n₁ n₂ : ℕ,
      Integrable (fun ξ : SKRandomSeed N ↦ Y n₁ ξ * Y n₂ ξ) (skRandomMeasure N) := fun n₁ n₂ ↦
    MemLp.integrable le_rfl (MemLp.of_bound ((hY_meas n₁).mul (hY_meas n₂)).aestronglyMeasurable
      ((p⁻¹ + 1) ^ 2) (Filter.Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_mul, sq]
        exact mul_le_mul (hY_bound n₁ ξ) (hY_bound n₂ ξ) (abs_nonneg _) (by positivity)))
  have hg_mean : ∫ χ, g χ ∂(skSingleColorMeasure N A L) = 0 := by
    dsimp [g]
    rw [integral_sub Integrable.of_finite (integrable_const 1),
      integral_singleTrialIndicator hM A hL hΓ, integral_const, probReal_univ, one_smul, sub_self]
  have hg_sq : ∫ χ, (g χ) ^ 2 ∂(skSingleColorMeasure N A L) = (1 - p) / p := by
    have hpt : ∀ χ : SKColoring N A L,
        (g χ) ^ 2 = (p⁻¹ - 2) * (if IsColorfulGraph A χ Γ then p⁻¹ else 0) + 1 := fun χ ↦ by
      dsimp [g]; split_ifs <;> ring
    simp_rw [hpt]
    rw [integral_add Integrable.of_finite (integrable_const 1), integral_const_mul,
      integral_singleTrialIndicator hM A hL hΓ, integral_const, probReal_univ, one_smul]
    field_simp [hp_pos.ne']; ring
  have hindep_Y : iIndepFun Y (skRandomMeasure N) :=
    (iIndepFun_skSeedColoring A hL).comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  have hexpand : ∀ ξ : SKRandomSeed N, (skClusterCoeff hL R ξ Γ - 1) ^ 2 =
      ((R : ℝ)⁻¹) ^ 2 * ∑ n₁ ∈ Finset.range R, ∑ n₂ ∈ Finset.range R, Y n₁ ξ * Y n₂ ξ := by
    intro ξ
    have hdiff : skClusterCoeff hL R ξ Γ - 1 = (R : ℝ)⁻¹ * ∑ n ∈ Finset.range R, Y n ξ := by
      rw [skClusterCoeff_def]
      simp only [Y, g, A, m, p, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one]
      field_simp [hR_ne]
    rw [hdiff, mul_pow, sq (∑ n ∈ Finset.range R, Y n ξ), Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexpand]
  rw [integral_const_mul, integral_finsetSum (Finset.range R) (fun n₁ _ ↦
    integrable_finsetSum (Finset.range R) fun n₂ _ ↦ hY_prod_int n₁ n₂)]
  have hinner : ∀ n₁ ∈ Finset.range R,
      ∫ ξ, (∑ n₂ ∈ Finset.range R, Y n₁ ξ * Y n₂ ξ) ∂(skRandomMeasure N) = (1 - p) / p := by
    intro n₁ hn₁; rw [integral_finsetSum (Finset.range R) (fun n₂ _ ↦ hY_prod_int n₁ n₂)]
    have hpair : ∀ n₂ ∈ Finset.range R,
        ∫ ξ, Y n₁ ξ * Y n₂ ξ ∂(skRandomMeasure N) = if n₁ = n₂ then (1 - p) / p else 0 := by
      intro n₂ _; by_cases h12 : n₁ = n₂
      · subst h12; simp only [↓reduceIte, ← sq, Y]
        rw [integral_comp_skSeedColoring A hL n₁ (fun χ ↦ (g χ) ^ 2), hg_sq]
      · simp only [h12, ↓reduceIte]
        have hmul := (hindep_Y.indepFun h12).integral_mul_eq_mul_integral
          (hY_meas n₁).aestronglyMeasurable (hY_meas n₂).aestronglyMeasurable
        simpa [Pi.mul_apply, Y, integral_comp_skSeedColoring A hL n₁ g, hg_mean] using hmul
    rw [Finset.sum_congr rfl hpair, Finset.sum_ite_eq]; simp [hn₁]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hR_ne, hp_pos.ne']

/-- Exponential variance upper bound $\mathbb E_\chi[(c_\Gamma - 1)^2] \le e^{2L} / R$ for every
SK cluster $\Gamma$ with $|\Gamma| \le L$ when $L, R \ge 1$ (`\eqref{eq:sk-coefficient-variance}`).
-/
theorem integral_skClusterCoeff_sub_one_sq_le {M : MixedSpinOrders} (hM : M.IsSK) {N L R : ℕ}
    (hL : 1 ≤ L) (hR : 1 ≤ R) {Γ : Finset (Interaction M N)} (hΓ : Γ.card ≤ L) :
    ∫ ξ, (skClusterCoeff hL R ξ Γ - 1) ^ 2 ∂(skRandomMeasure N) ≤
      Real.exp (2 * (L : ℝ)) / (R : ℝ) := by
  rw [integral_skClusterCoeff_sub_one_sq hM hL hR hΓ]
  set m : ℕ := (outsideUsedVertices (branchingVertices Γ) Γ).card
  set p : ℝ := colorInclusionProb L m
  have hm : m ≤ 2 * L := card_outsideUsedVertices_le_two_mul hM (branchingVertices Γ) hΓ
  have hp_pos : 0 < p := colorInclusionProb_pos hL hm
  have hp_ge : Real.exp (-(2 * (L : ℝ))) ≤ p := exp_neg_two_mul_le_colorInclusionProb hL hm
  have hR_pos : 0 < (R : ℝ) := by exact_mod_cast hR
  calc (1 - p) / ((R : ℝ) * p)
      ≤ 1 / ((R : ℝ) * p) := div_le_div_of_nonneg_right (by linarith) (mul_pos hR_pos hp_pos).le
    _ ≤ 1 / ((R : ℝ) * Real.exp (-(2 * (L : ℝ)))) :=
        one_div_le_one_div_of_le (mul_pos hR_pos (Real.exp_pos _))
          (mul_le_mul_of_nonneg_left hp_ge hR_pos.le)
    _ = Real.exp (2 * (L : ℝ)) / (R : ℝ) := by
        rw [Real.exp_neg]; field_simp [hR_pos.ne', (Real.exp_pos (2 * (L : ℝ))).ne']

/-- **Proposition 4.5, conditional unbiasedness (`\label{prop:sk-estimator}`,
`\eqref{eq:sk-unbiased}`)**: for every SK model, external field $h$, edge-weight array $\omega$,
branching cutoff $D$, edge cutoff $L \ge 1$, and trial count $R \ge 1$,
$\mathbb E_\chi[\widetilde T^{\mathrm{SK}}_{N, D, L, R} \mid J] = T^{\mathrm{SK}}_{N, D, L}$. -/
theorem skEstimator_unbiased {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ} (h : ℝ)
    (ω : Interaction M N → ℝ) (D : ℕ) {L R : ℕ} (hL : 1 ≤ L) (hR : 1 ≤ R) :
    ∫ ξ, skEstimator h ω D L R hL ξ ∂(skRandomMeasure N) = skRetainedSum N h ω D L := by
  simp_rw [skEstimator_eq_sum_trialCoeff, skRetainedSum_def]
  rw [integral_finsetSum _ fun Γ _ ↦
    ((memLp_skClusterCoeff hL R Γ 1).integrable le_rfl).mul_const (clusterWeight h ω Γ)]
  refine Finset.sum_congr rfl fun Γ hΓ ↦ ?_
  rw [integral_mul_const, integral_skClusterCoeff hM hL hR (Finset.mem_filter.mp hΓ).2.2, one_mul]

/-- **Proposition 4.5, evaluation mean-square error (`\label{prop:sk-estimator}`,
`\eqref{eq:sk-evaluation-error}`)**: under symmetric unit-variance i.i.d. disorder in the weak-field
subcritical SK regime ($N \ge 2$, $L, R \ge 1$),
$\mathbb E_{J, \chi}|\widetilde T^{\mathrm{SK}}_{N, D, L, R} - T^{\mathrm{SK}}_{N, D, L}|^2 \le
C_+ e^{2L} / R$. -/
theorem skEstimator_eval_error {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ} {J : Ω → Interaction M N → ℝ}
    (hJ : IsIIDDisorder M N P μ J) {β₀ ρ₀ β h : ℝ}
    (hr : InWeakFieldRegime M β₀ ρ₀ N β h) (hN : 2 ≤ N)
    (D : ℕ) {L R : ℕ} (hL : 1 ≤ L) (hR : 1 ≤ R) :
    ∫ z : Ω × SKRandomSeed N,
        (skEstimator h (edgeWeight M N β (J z.1)) D L R hL z.2 -
          skRetainedSum N h (edgeWeight M N β (J z.1)) D L) ^ 2 ∂(P.prod (skRandomMeasure N)) ≤
      massBoundConst M β₀ ρ₀ * Real.exp (2 * (L : ℝ)) / (R : ℝ) := by
  classical
  let retΓ : Finset (Finset (Interaction M N)) :=
    Finset.univ.filter fun Γ ↦ (branchingVertices Γ).card ≤ D ∧ Γ.card ≤ L
  let c : SKRandomSeed N → Finset (Interaction M N) → ℝ :=
    fun ξ Γ ↦ if Γ ∈ retΓ then skClusterCoeff hL R ξ Γ - 1 else 0
  have hc_lp : ∀ Γ : Finset (Interaction M N), MemLp (fun ξ ↦ c ξ Γ) 2 (skRandomMeasure N) := by
    intro Γ; by_cases hΓ : Γ ∈ retΓ
    · simp only [c, hΓ, ↓reduceIte]; exact (memLp_skClusterCoeff hL R Γ 2).sub (memLp_const 1)
    · simp only [c, hΓ, ↓reduceIte]; exact memLp_const 0
  have hdiff : ∀ z : Ω × SKRandomSeed N,
      skEstimator h (edgeWeight M N β (J z.1)) D L R hL z.2 -
          skRetainedSum N h (edgeWeight M N β (J z.1)) D L =
        ∑ Γ : Finset (Interaction M N),
          c z.2 Γ * clusterWeight h (edgeWeight M N β (J z.1)) Γ := fun z ↦ by
    rw [skEstimator_eq_sum_trialCoeff, skRetainedSum_def, ← Finset.sum_sub_distrib]
    simp only [c, ite_mul, zero_mul, ← Finset.sum_filter]
    have hfilt : (Finset.univ : Finset (Finset (Interaction M N))).filter (· ∈ retΓ) = retΓ := by
      ext Γ; simp
    rw [hfilt]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hdiff]; rw [integral_prod_sum_random_clusterWeight_sq M N hJ β h hc_lp]
  have hvar_le : ∀ Γ : Finset (Interaction M N),
      ∫ ξ, (c ξ Γ) ^ 2 ∂(skRandomMeasure N) ≤ Real.exp (2 * (L : ℝ)) / (R : ℝ) := fun Γ ↦ by
    by_cases hΓ : Γ ∈ retΓ
    · simp only [c, hΓ, ↓reduceIte]
      exact integral_skClusterCoeff_sub_one_sq_le hM hL hR (Finset.mem_filter.mp hΓ).2.2
    · simp only [c, hΓ, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        integral_zero]
      positivity
  have hmax : M.maxOrder ≤ N := (MixedSpinOrders.maxOrder_eq_two_of_isSK hM).symm ▸ hN
  have hmass_le : (∑ Γ : Finset (Interaction M N),
        Real.tanh h ^ (2 * (oddVertices Γ).card) * ∏ e ∈ Γ, edgeSecondMoment M μ N β e.1.card) ≤
      massBoundConst M β₀ ρ₀ :=
    (integral_normPartitionFn_sq_eq M N hJ β h).symm.trans_le
      (integral_normPartitionFn_sq_le M hmax hJ hr)
  calc ∑ Γ : Finset (Interaction M N),
          (∫ ξ, (c ξ Γ) ^ 2 ∂(skRandomMeasure N)) * Real.tanh h ^ (2 * (oddVertices Γ).card) *
            ∏ e ∈ Γ, edgeSecondMoment M μ N β e.1.card
      ≤ ∑ Γ : Finset (Interaction M N),
          (Real.exp (2 * (L : ℝ)) / (R : ℝ)) *
            (Real.tanh h ^ (2 * (oddVertices Γ).card) *
              ∏ e ∈ Γ, edgeSecondMoment M μ N β e.1.card) :=
        Finset.sum_le_sum fun Γ _ ↦ by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (hvar_le Γ)
            (mul_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
              (Finset.prod_nonneg fun e _ ↦ edgeSecondMoment_nonneg M μ N β e.1.card))
    _ = (Real.exp (2 * (L : ℝ)) / (R : ℝ)) *
          ∑ Γ : Finset (Interaction M N),
            Real.tanh h ^ (2 * (oddVertices Γ).card) *
              ∏ e ∈ Γ, edgeSecondMoment M μ N β e.1.card := (Finset.mul_sum _ _ _).symm
    _ ≤ (Real.exp (2 * (L : ℝ)) / (R : ℝ)) * massBoundConst M β₀ ρ₀ :=
        mul_le_mul_of_nonneg_left hmass_le (by positivity)
    _ = massBoundConst M β₀ ρ₀ * Real.exp (2 * (L : ℝ)) / (R : ℝ) := by ring

private lemma measurable_clusterWeight_edgeWeight {M : MixedSpinOrders} {N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ} {J : Ω → Interaction M N → ℝ}
    (hJ : IsIIDDisorder M N P μ J) (β h : ℝ) (Γ : Finset (Interaction M N)) :
    Measurable (fun ω : Ω ↦ clusterWeight h (edgeWeight M N β (J ω)) Γ) := by
  have htanh : Continuous Real.tanh := by
    rw [funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'
  simp only [clusterWeight_def, clusterEdgeProd_def, edgeWeight_apply, scaledCoupling_apply]
  refine measurable_const.mul (Finset.measurable_prod Γ fun e _ ↦ ?_)
  exact (htanh.comp ((continuous_const.mul continuous_id).div_const _)).measurable.comp
    (hJ.measurable_entry e)

private lemma abs_clusterWeight_edgeWeight_le_one_local {M : MixedSpinOrders} {N : ℕ}
    (β h : ℝ) (y : Interaction M N → ℝ) (Γ : Finset (Interaction M N)) :
    |clusterWeight h (edgeWeight M N β y) Γ| ≤ 1 := by
  rw [clusterWeight_def, clusterEdgeProd_def, abs_mul, abs_pow, Finset.abs_prod]
  exact (mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _)
    (Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun e _ ↦ by
      rw [edgeWeight_apply]; exact (abs_tanh_le_abs_and_lt_one _).2.le)).trans
    (pow_le_one₀ (abs_nonneg _) (abs_tanh_le_abs_and_lt_one h).2.le)

private lemma memLp_clusterWeight_edgeWeight {M : MixedSpinOrders} {N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ} {J : Ω → Interaction M N → ℝ}
    (hJ : IsIIDDisorder M N P μ J) (β h : ℝ) (Γ : Finset (Interaction M N)) (p : ℝ≥0∞) :
    MemLp (fun ω : Ω ↦ clusterWeight h (edgeWeight M N β (J ω)) Γ) p P := by
  have _ := hJ.isProb
  exact MemLp.of_bound (measurable_clusterWeight_edgeWeight hJ β h Γ).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦
      (Real.norm_eq_abs _).trans_le (abs_clusterWeight_edgeWeight_le_one_local β h (J ω) Γ))

/-- Orthogonal MSE decomposition separating random-coloring evaluation error from deterministic
cluster-truncation error (Section 4.4, L1298–1303):
$\mathbb E_{J, \chi}|\widetilde T^{\mathrm{SK}}_{N, D, L, R} - \widehat Z_N|^2 =
\mathbb E_{J, \chi}|\widetilde T^{\mathrm{SK}}_{N, D, L, R} - T^{\mathrm{SK}}_{N, D, L}|^2 +
\mathbb E_J|\widehat Z_N - T^{\mathrm{SK}}_{N, D, L}|^2$. -/
theorem skEstimator_complete_mse_eq {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ} {J : Ω → Interaction M N → ℝ}
    (hJ : IsIIDDisorder M N P μ J) (β h : ℝ) (D : ℕ) {L R : ℕ} (hL : 1 ≤ L) (hR : 1 ≤ R) :
    ∫ z : Ω × SKRandomSeed N,
        (skEstimator h (edgeWeight M N β (J z.1)) D L R hL z.2 -
          normPartitionFn M N β h (J z.1)) ^ 2 ∂(P.prod (skRandomMeasure N)) =
      (∫ z : Ω × SKRandomSeed N,
          (skEstimator h (edgeWeight M N β (J z.1)) D L R hL z.2 -
            skRetainedSum N h (edgeWeight M N β (J z.1)) D L) ^ 2 ∂(P.prod (skRandomMeasure N))) +
        ∫ ω : Ω,
          (normPartitionFn M N β h (J ω) -
            skRetainedSum N h (edgeWeight M N β (J ω)) D L) ^ 2 ∂P := by
  have _ : IsProbabilityMeasure P := hJ.isProb
  let A : Ω × SKRandomSeed N → ℝ := fun z ↦
    skEstimator h (edgeWeight M N β (J z.1)) D L R hL z.2 -
      skRetainedSum N h (edgeWeight M N β (J z.1)) D L
  let B : Ω → ℝ := fun ω ↦
    skRetainedSum N h (edgeWeight M N β (J ω)) D L - normPartitionFn M N β h (J ω)
  have hEst_lp : MemLp (fun z : Ω × SKRandomSeed N ↦
      skEstimator h (edgeWeight M N β (J z.1)) D L R hL z.2) 2 (P.prod (skRandomMeasure N)) := by
    simp_rw [skEstimator_eq_sum_trialCoeff]; refine memLp_finsetSum _ fun Γ _ ↦ ?_
    exact MemLp.of_bound (((measurable_skClusterCoeff hL R Γ).comp measurable_snd).mul
      ((measurable_clusterWeight_edgeWeight hJ β h Γ).comp measurable_fst)).aestronglyMeasurable
      ((colorInclusionProb L (outsideUsedVertices (branchingVertices Γ) Γ).card)⁻¹ * (R : ℝ))
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _)
          (abs_clusterWeight_edgeWeight_le_one_local β h (J z.1) Γ)).trans
          (abs_skClusterCoeff_le hL R z.2 Γ))
  have hRet_lp : MemLp (fun ω : Ω ↦ skRetainedSum N h (edgeWeight M N β (J ω)) D L) 2 P := by
    simp_rw [skRetainedSum_def]
    exact memLp_finsetSum _ fun Γ _ ↦ memLp_clusterWeight_edgeWeight hJ β h Γ 2
  have hPart_lp : MemLp (fun ω : Ω ↦ normPartitionFn M N β h (J ω)) 2 P := by
    simp_rw [normPartitionFn_eq_sum_clusterWeight]
    exact memLp_finsetSum _ fun Γ _ ↦ memLp_clusterWeight_edgeWeight hJ β h Γ 2
  have hA_lp : MemLp A 2 (P.prod (skRandomMeasure N)) :=
    hEst_lp.sub (hRet_lp.comp_fst (skRandomMeasure N))
  have hB_lp : MemLp (fun z : Ω × SKRandomSeed N ↦ B z.1) 2 (P.prod (skRandomMeasure N)) :=
    (hRet_lp.sub hPart_lp).comp_fst (skRandomMeasure N)
  have hA2_int : Integrable (fun z ↦ (A z) ^ 2) (P.prod (skRandomMeasure N)) := hA_lp.integrable_sq
  have hB2_int : Integrable (fun z : Ω × SKRandomSeed N ↦ (B z.1) ^ 2)
      (P.prod (skRandomMeasure N)) := hB_lp.integrable_sq
  have hCross_int : Integrable (fun z : Ω × SKRandomSeed N ↦ 2 * B z.1 * A z)
      (P.prod (skRandomMeasure N)) :=
    ((hB_lp.const_mul (2 : ℝ)).integrable_mul hA_lp).congr
      (Filter.Eventually.of_forall fun z ↦ by simp [Pi.mul_apply, mul_assoc])
  have hAC_int : Integrable (fun z : Ω × SKRandomSeed N ↦ (A z) ^ 2 + 2 * B z.1 * A z)
      (P.prod (skRandomMeasure N)) := hA2_int.add hCross_int
  have hexp_sq : ∀ z : Ω × SKRandomSeed N,
      (skEstimator h (edgeWeight M N β (J z.1)) D L R hL z.2 -
          normPartitionFn M N β h (J z.1)) ^ 2 =
        ((A z) ^ 2 + 2 * B z.1 * A z) + (B z.1) ^ 2 := fun z ↦ by dsimp [A, B]; ring
  simp_rw [hexp_sq]; rw [integral_add hAC_int hB2_int, integral_add hA2_int hCross_int]
  have hCross_zero :
      ∫ z : Ω × SKRandomSeed N, 2 * B z.1 * A z ∂(P.prod (skRandomMeasure N)) = 0 := by
    rw [MeasureTheory.integral_prod _ hCross_int]
    have hfib_zero : ∀ ω : Ω,
        ∫ ξ : SKRandomSeed N, 2 * B ω * A (ω, ξ) ∂(skRandomMeasure N) = 0 := by
      intro ω; rw [integral_const_mul]
      have hEst_ω_int : Integrable
          (fun ξ : SKRandomSeed N ↦ skEstimator h (edgeWeight M N β (J ω)) D L R hL ξ)
          (skRandomMeasure N) := by
        simp_rw [skEstimator_eq_sum_trialCoeff]
        exact integrable_finsetSum _ fun Γ _ ↦
          ((memLp_skClusterCoeff hL R Γ 1).integrable le_rfl).mul_const _
      have hA_mean : ∫ ξ : SKRandomSeed N, A (ω, ξ) ∂(skRandomMeasure N) = 0 := by
        dsimp [A]
        rw [integral_sub hEst_ω_int (integrable_const _),
          skEstimator_unbiased hM h (edgeWeight M N β (J ω)) D hL hR,
          integral_const, probReal_univ, one_smul, sub_self]
      rw [hA_mean, mul_zero]
    simp_rw [hfib_zero, integral_zero]
  have hB_fst : ∫ z : Ω × SKRandomSeed N, (B z.1) ^ 2 ∂(P.prod (skRandomMeasure N)) =
      ∫ ω : Ω, (normPartitionFn M N β h (J ω) -
        skRetainedSum N h (edgeWeight M N β (J ω)) D L) ^ 2 ∂P := by
    have h1 := MeasureTheory.integral_fun_fst (μ := P) (ν := skRandomMeasure N)
      (fun ω : Ω ↦ (B ω) ^ 2)
    simp only [probReal_univ, one_smul] at h1
    rw [h1]; exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by dsimp [B]; ring)
  rw [hCross_zero, add_zero, hB_fst]

/-- **Proposition 4.5, complete mean-square error (`\label{prop:sk-estimator}`,
`\eqref{eq:sk-complete-error}`)**: under symmetric unit-variance i.i.d. disorder in the weak-field
subcritical SK regime with $N \ge 2$, $0 \le D < \lfloor \gamma N \rfloor$, and $L, R \ge 1$,
$$\mathbb E\bigl|\widetilde T^{\mathrm{SK}}_{N, D, L, R} - \widehat Z_N\bigr|^2
  \le C_+ \theta^{2(L + 1)} + 2 C_{\mathrm{SK}} e^{-\Phi_N(D + 1)}
    + C_+ \theta^{3 \gamma N} + \frac{C_+ e^{2L}}{R}.$$ -/
theorem skEstimator_complete_error {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ} {J : Ω → Interaction M N → ℝ}
    (hJ : IsIIDDisorder M N P μ J) {β₀ ρ₀ β h : ℝ}
    (hr : InWeakFieldRegime M β₀ ρ₀ N β h) (hN : 2 ≤ N)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 4)
    (hγ_deriv : 2 ≤ Real.log (1 / (skScaleConst β₀ ρ₀ * γ)) - 1)
    {D L R : ℕ} (hD : D < ⌊γ * (N : ℝ)⌋₊) (hL : 1 ≤ L) (hR : 1 ≤ R) :
    ∫ z : Ω × SKRandomSeed N,
        (skEstimator h (edgeWeight M N β (J z.1)) D L R hL z.2 -
          normPartitionFn M N β h (J z.1)) ^ 2 ∂(P.prod (skRandomMeasure N)) ≤
      massBoundConst M β₀ ρ₀ * (tempRatio M β₀) ^ (2 * (L + 1)) +
        2 * skMassConst β₀ ρ₀ * Real.exp (-skSupportScale β₀ ρ₀ N (D + 1)) +
        massBoundConst M β₀ ρ₀ * (tempRatio M β₀) ^ (3 * γ * (N : ℝ)) +
        massBoundConst M β₀ ρ₀ * Real.exp (2 * (L : ℝ)) / (R : ℝ) := by
  rw [skEstimator_complete_mse_eq hM hJ β h D hL hR]
  linarith [skEstimator_eval_error hM hJ hr hN D hL hR,
    sk_truncation_error hM hJ hr hN hγ0 hγ1 hγ_deriv hD hL]

/-- Concrete intended-domain non-vacuity witness: the canonical SK model `skOrders` equipped with
standard Gaussian i.i.d. disorder jointly satisfies all hypotheses of `skEstimator_eval_error` and
`skEstimator_complete_error` with non-degenerate parameters ($\beta > 0$, $h > 0$, $D, L, R \ge 1$).
-/
theorem exists_skEstimator_complete_regime :
    ∃ (β₀ ρ₀ γ : ℝ) (N : ℕ) (β h : ℝ) (D L R : ℕ),
      skOrders.IsSK ∧
      IsIIDDisorder skOrders N
        (Measure.pi (fun _ : Interaction skOrders N ↦ ProbabilityTheory.gaussianReal 0 1))
        (ProbabilityTheory.gaussianReal 0 1) (fun ω e ↦ ω e) ∧
      InWeakFieldRegime skOrders β₀ ρ₀ N β h ∧
      2 ≤ N ∧ 0 < β ∧ 0 < h ∧ 0 < γ ∧ γ < 1 / 4 ∧
      2 ≤ Real.log (1 / (skScaleConst β₀ ρ₀ * γ)) - 1 ∧
      1 ≤ D ∧ D < ⌊γ * (N : ℝ)⌋₊ ∧ 1 ≤ L ∧ 1 ≤ R := by
  obtain ⟨β₀, ρ₀, γ, N, _, _, D, L, hSK, hr0, hN2, hγ0, hγ1, hγ_deriv, hD1, hDlt, hL1⟩ :=
    exists_sk_truncation_regime
  obtain ⟨hβ0_pos, hβ0_sq, hρ0_pos, -, -, -⟩ := (inWeakFieldRegime_iff _ _ _ _ _ _).mp hr0
  let β : ℝ := β₀ / 2
  let h : ℝ := ρ₀ * (N : ℝ) ^ (-(1 / 4 : ℝ)) / 2
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h_pos : 0 < h := by dsimp [h]; positivity
  have hr : InWeakFieldRegime skOrders β₀ ρ₀ N β h := by
    rw [inWeakFieldRegime_iff]
    refine ⟨hβ0_pos, hβ0_sq, hρ0_pos, by dsimp [β]; linarith, by dsimp [β]; linarith, ?_⟩
    rw [abs_of_pos h_pos]
    have h2 : ρ₀ * (N : ℝ) ^ (-(1 / 4 : ℝ)) = 2 * h := by dsimp [h]; ring
    linarith [h_pos, h2]
  exact ⟨β₀, ρ₀, γ, N, β, h, D, L, 1, hSK,
    isIIDDisorder_pi skOrders N isSymmetricUnitVariance_gaussianReal,
    hr, hN2, by dsimp [β]; linarith, h_pos, hγ0, hγ1, hγ_deriv, hD1, hDlt, hL1, le_rfl⟩

end EstimatorAndErrorBounds

end Papers.arxiv_2610_37630
