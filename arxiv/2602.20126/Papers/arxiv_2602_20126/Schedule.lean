module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunxiao Zhao, Changxiao Cai, "Adaptation to
   Intrinsic Dependence in Diffusion Language Models", arXiv:2602.20126 (v1),
   https://arxiv.org/abs/2602.20126v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Papers.arxiv_2602_20126.Process

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic

/-!
# Recursive Randomized Unmasking Schedules and TC-Adaptive Scheme

This module formalizes the distribution-agnostic recursive randomized unmasking procedure
$\pi(K, \mathcal{I})$ from Section 3.1 of Zhao and Cai (`arXiv:2602.20126v1`), together with the
shared generic weight/telescoping framework and the total-correlation (TC) instantiation
$\pi_{\mathrm{tc}}$, exact telescoping identities for subset-entropy sums, and harmonic-number
and logarithmic upper bounds on the leading error coefficient $f_{\mathrm{tc}}(K, L')$.

## Main declarations

- General recursive schedule: `isPartitionOf_singleton`, `uniformSubsetPMF`, `batchSizePMF`,
  `firstBatchPMF`, `mem_support_firstBatchPMF`, `recursiveScheduleBounded`, `recursiveSchedule`,
  `recursiveSchedule_eq_firstBatchPMF_bind`, `indexedSchedule`,
  `mem_support_recursiveSchedule`, `recursiveSchedule_expectation_one`,
  `recursiveSchedule_expectation_succ`, `recursiveSchedule_sum_batch_eq_sum_masked`.
- Generic product/telescoping helpers: `wGen`, `psiGen`, `wGen_one`, `psiGen_diag`,
  `wGen_nonneg`, `one_le_psiGen`, `wGen_succ_index`, `wGen_eq_ratio_of_step`,
  `psiGen_recurrence`, `sum_wGen_mul_g_Icc_top`, `sum_wGen_mul_a`.
- TC-adaptive schedule & bounds: `fTC`, `wTC`, `psiTC`, `tcSchedule`, `wTC_telescope_step`,
  `sum_wTC_mul_fTC`, `sum_wTC_mul_div_sub_alpha`, `psiTC_recurrence`, `fTC_le_harmonic_bound`,
  `fTC_le_log_div`.

## Source correspondence

In `arXiv:2602.20126`:
- `results.tex`:
  `uniformSubsetPMF`, `batchSizePMF`, `firstBatchPMF`, `recursiveSchedule`,
  `recursiveSchedule_eq_firstBatchPMF_bind`, `indexedSchedule`, `fTC`, `wTC`, `psiTC`,
  `tcSchedule`.
- `analysis.tex`,
  `proof-TC.tex`, and `proof-TC-f.tex`:
  `wTC_telescope_step`, `sum_wTC_mul_fTC`, `sum_wTC_mul_div_sub_alpha`, `psiTC_recurrence`,
  `fTC_le_harmonic_bound`, `fTC_le_log_div`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset

namespace Papers.arxiv_2602_20126

/-! ### Section 1: General Recursive Unmasking Scheme -/

section RecursiveScheme

/-- A nonempty subset `I` forms a singleton partition `[I]`. -/
lemma isPartitionOf_singleton {L : ℕ} {I : Finset (Fin L)} (hI : I.Nonempty) :
    IsPartitionOf I [I] :=
  ⟨fun A hA ↦ by simp only [List.mem_singleton] at hA; rwa [hA], by simp, by simp⟩

/-- Uniform probability mass function on subsets of `I` of cardinality `ℓ`. -/
def uniformSubsetPMF {L : ℕ} (I : Finset (Fin L)) (ℓ : ℕ) (hℓ : ℓ ≤ I.card) :
    PMF (Finset (Fin L)) :=
  (@PMF.uniformFintype (Finset.powersetCard ℓ I) _
    (Finset.powersetCard_nonempty.2 hℓ).to_subtype).map Subtype.val
lemma uniformSubsetPMF_def {L : ℕ} (I : Finset (Fin L)) (ℓ : ℕ) (hℓ : ℓ ≤ I.card) :
    uniformSubsetPMF I ℓ hℓ = (@PMF.uniformFintype (Finset.powersetCard ℓ I) _
      (Finset.powersetCard_nonempty.2 hℓ).to_subtype).map Subtype.val := rfl
@[simp, grind =] lemma uniformSubsetPMF_apply {L : ℕ} (I : Finset (Fin L)) (ℓ : ℕ)
    (hℓ : ℓ ≤ I.card) (A : Finset (Fin L)) :
    uniformSubsetPMF I ℓ hℓ A =
      if A ⊆ I ∧ A.card = ℓ then (Nat.choose I.card ℓ : ℝ≥0∞)⁻¹ else 0 := by
  classical
  rw [uniformSubsetPMF_def, PMF.map_apply, tsum_fintype]
  have hcard : Fintype.card (Finset.powersetCard ℓ I) = Nat.choose I.card ℓ := by
    rw [Fintype.card_coe, Finset.card_powersetCard]
  split_ifs with hA
  · rw [Finset.sum_eq_single ⟨A, Finset.mem_powersetCard.2 hA⟩
      (fun b _ hb ↦ by simp [show A ≠ b.1 from fun h ↦ hb (Subtype.ext h.symm)])
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
    simp only [PMF.uniformFintype_apply, ↓reduceIte, hcard]
  · exact Finset.sum_eq_zero fun b _ ↦ by
      simp [show A ≠ b.1 from fun h ↦ hA (Finset.mem_powersetCard.1 (h ▸ b.2))]
lemma mem_support_uniformSubsetPMF_iff {L : ℕ} (I : Finset (Fin L)) (ℓ : ℕ)
    (hℓ : ℓ ≤ I.card) (A : Finset (Fin L)) :
    A ∈ (uniformSubsetPMF I ℓ hℓ).support ↔ A ⊆ I ∧ A.card = ℓ := by
  rw [PMF.mem_support_iff, uniformSubsetPMF_apply]; split_ifs with hA <;> simp [hA]
@[simp] lemma support_uniformSubsetPMF {L : ℕ} (I : Finset (Fin L)) (ℓ : ℕ)
    (hℓ : ℓ ≤ I.card) : (uniformSubsetPMF I ℓ hℓ).support = ↑(Finset.powersetCard ℓ I) := by
  ext A; simp

/-- Batch-size probability mass function on `{1, ..., L' - K + 1}` proportional to `w K L' ℓ`. -/
def batchSizePMF (K L' : ℕ) (w : ℕ → ℕ → ℕ → ℝ)
    (hw : ∀ ℓ ∈ Finset.Icc 1 (L' - K + 1), 0 ≤ w K L' ℓ)
    (hpsi : 0 < ∑ ℓ ∈ Finset.Icc 1 (L' - K + 1), w K L' ℓ) : PMF ℕ :=
  PMF.ofFinset
    (fun ℓ ↦ if ℓ ∈ Finset.Icc 1 (L' - K + 1) then
      ENNReal.ofReal (w K L' ℓ / ∑ m ∈ Finset.Icc 1 (L' - K + 1), w K L' m) else 0)
    (Finset.Icc 1 (L' - K + 1)) (by
      rw [← ENNReal.ofReal_one, Finset.sum_congr rfl fun ℓ hℓ ↦ ite_eq_left hℓ,
        ← ENNReal.ofReal_sum_of_nonneg (fun ℓ hℓ ↦ div_nonneg (hw ℓ hℓ) hpsi.le),
        ← Finset.sum_div, div_self hpsi.ne']) (fun _ hℓ ↦ ite_eq_right hℓ)
@[simp, grind =] lemma batchSizePMF_apply (K L' : ℕ) (w : ℕ → ℕ → ℕ → ℝ)
    (hw : ∀ ℓ ∈ Finset.Icc 1 (L' - K + 1), 0 ≤ w K L' ℓ)
    (hpsi : 0 < ∑ ℓ ∈ Finset.Icc 1 (L' - K + 1), w K L' ℓ) (ℓ : ℕ) :
    batchSizePMF K L' w hw hpsi ℓ = if ℓ ∈ Finset.Icc 1 (L' - K + 1) then
      ENNReal.ofReal (w K L' ℓ / ∑ m ∈ Finset.Icc 1 (L' - K + 1), w K L' m) else 0 := rfl
lemma support_batchSizePMF_subset (K L' : ℕ) (w : ℕ → ℕ → ℕ → ℝ)
    (hw : ∀ ℓ ∈ Finset.Icc 1 (L' - K + 1), 0 ≤ w K L' ℓ)
    (hpsi : 0 < ∑ ℓ ∈ Finset.Icc 1 (L' - K + 1), w K L' ℓ) :
    (batchSizePMF K L' w hw hpsi).support ⊆ ↑(Finset.Icc 1 (L' - K + 1)) := fun ℓ hℓ ↦ by
  rw [PMF.mem_support_iff, batchSizePMF_apply] at hℓ
  by_contra hnot; exact hℓ (ite_eq_right hnot)
lemma mem_Icc_of_mem_support_batchSizePMF {K L' : ℕ} {w : ℕ → ℕ → ℕ → ℝ}
    {hw : ∀ ℓ ∈ Finset.Icc 1 (L' - K + 1), 0 ≤ w K L' ℓ}
    {hpsi : 0 < ∑ ℓ ∈ Finset.Icc 1 (L' - K + 1), w K L' ℓ} {ℓ : ℕ}
    (hℓ : ℓ ∈ (batchSizePMF K L' w hw hpsi).support) : ℓ ∈ Finset.Icc 1 (L' - K + 1) :=
  support_batchSizePMF_subset K L' w hw hpsi hℓ
noncomputable instance instFintypeSupportBatchSizePMF (K L' : ℕ) (w : ℕ → ℕ → ℕ → ℝ)
    (hw : ∀ ℓ ∈ Finset.Icc 1 (L' - K + 1), 0 ≤ w K L' ℓ)
    (hpsi : 0 < ∑ ℓ ∈ Finset.Icc 1 (L' - K + 1), w K L' ℓ) :
    Fintype ↑(batchSizePMF K L' w hw hpsi).support :=
  Fintype.ofInjective (fun x ↦ (⟨x.1, support_batchSizePMF_subset K L' w hw hpsi x.2⟩ :
    ↑(Finset.Icc 1 (L' - K + 1)))) (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
lemma card_sdiff_ge_of_mem_powersetCard {L K' ℓ : ℕ} {I A : Finset (Fin L)}
    (hKI : K' + 2 ≤ I.card) (hℓ : ℓ ∈ Finset.Icc 1 (I.card - (K' + 2) + 1))
    (hA : A ∈ Finset.powersetCard ℓ I) : K' + 1 ≤ (I \ A).card := by
  rw [Finset.mem_Icc] at hℓ; rw [Finset.mem_powersetCard] at hA
  rw [Finset.card_sdiff_of_subset hA.1, hA.2]; omega

section WithWeights

variable (L : ℕ) (w : ℕ → ℕ → ℕ → ℝ)
  (hw : ∀ K L' ℓ, 2 ≤ K → K ≤ L' → L' ≤ L → 1 ≤ ℓ → ℓ ≤ L' - K + 1 → 0 ≤ w K L' ℓ)
  (hpsi : ∀ K L', 2 ≤ K → K ≤ L' → L' ≤ L → 0 < ∑ ℓ ∈ Finset.Icc 1 (L' - K + 1), w K L' ℓ)

/-- Bounded-ambient helper for the general recursive randomized unmasking scheme `π(K, I)`. -/
def recursiveScheduleBounded :
    (K : ℕ) → (I : Finset (Fin L)) → 1 ≤ K → K ≤ I.card → I.card ≤ L →
      PMF (List (Finset (Fin L)))
  | 0, _, hK, _, _ => False.elim (by omega)
  | 1, I, _, _, _ => PMF.pure [I]
  | K' + 2, I, _, hKI, hIL =>
    (batchSizePMF (K' + 2) I.card w
      (fun ℓ hℓ ↦ hw (K' + 2) I.card ℓ (by omega) hKI hIL
        (Finset.mem_Icc.1 hℓ).1 (Finset.mem_Icc.1 hℓ).2)
      (hpsi (K' + 2) I.card (by omega) hKI hIL)).bindOnSupport fun ℓ hℓ ↦
      have hℓIcc := mem_Icc_of_mem_support_batchSizePMF hℓ
      have hℓI : ℓ ≤ I.card := (by have := (Finset.mem_Icc.1 hℓIcc).2; omega)
      (uniformSubsetPMF I ℓ hℓI).bindOnSupport fun A hA ↦
        (recursiveScheduleBounded (K' + 1) (I \ A) (by omega)
          (card_sdiff_ge_of_mem_powersetCard hKI hℓIcc
            (Finset.mem_powersetCard.2 ((mem_support_uniformSubsetPMF_iff I ℓ hℓI A).1 hA)))
          ((Finset.card_le_card Finset.sdiff_subset).trans hIL)).map (A :: ·)

/-- General recursive randomized unmasking scheme `π(K, I)`. -/
def recursiveSchedule (K : ℕ) (I : Finset (Fin L)) (hK : 1 ≤ K) (hKI : K ≤ I.card) :
    PMF (List (Finset (Fin L))) :=
  recursiveScheduleBounded L w hw hpsi K I hK hKI
    ((Finset.card_le_univ I).trans_eq (Fintype.card_fin L))
@[simp] lemma recursiveSchedule_one (I : Finset (Fin L)) (hKI : 1 ≤ I.card) :
    recursiveSchedule L w hw hpsi 1 I le_rfl hKI = PMF.pure [I] := rfl

/-- Marginal distribution $\pi^{(1)}(K, I)$ of the first unmasking batch $S^{(1)}$ under
`recursiveSchedule` for $2 \le K \le |I|$. -/
def firstBatchPMF (K : ℕ) (I : Finset (Fin L)) (hK : 2 ≤ K) (hKI : K ≤ I.card) :
    PMF (Finset (Fin L)) :=
  have hIL : I.card ≤ L := (Finset.card_le_univ I).trans_eq (Fintype.card_fin L)
  (batchSizePMF K I.card w
    (fun ℓ hℓ ↦ hw K I.card ℓ hK hKI hIL
      (Finset.mem_Icc.1 hℓ).1 (Finset.mem_Icc.1 hℓ).2)
    (hpsi K I.card hK hKI hIL)).bindOnSupport fun ℓ hℓ ↦
    have hℓIcc := mem_Icc_of_mem_support_batchSizePMF hℓ
    uniformSubsetPMF I ℓ (by have := (Finset.mem_Icc.1 hℓIcc).2; omega)

/-- Every first batch $A$ in the support of `firstBatchPMF` is a nonempty subset of $I$ leaving at
least $K - 1$ remaining positions in $I \setminus A$. -/
lemma mem_support_firstBatchPMF {K : ℕ} {I : Finset (Fin L)} {hK : 2 ≤ K} {hKI : K ≤ I.card}
    {A : Finset (Fin L)} (hA : A ∈ (firstBatchPMF L w hw hpsi K I hK hKI).support) :
    A.Nonempty ∧ A ⊆ I ∧ K - 1 ≤ (I \ A).card := by
  rw [firstBatchPMF, PMF.mem_support_bindOnSupport_iff] at hA
  obtain ⟨ℓ, hℓ, hA_unif⟩ := hA
  obtain ⟨hℓ1, hℓ2⟩ := Finset.mem_Icc.1 (mem_Icc_of_mem_support_batchSizePMF hℓ)
  obtain ⟨hAI, hAcard⟩ := (mem_support_uniformSubsetPMF_iff I ℓ _ A).1 hA_unif
  refine ⟨Finset.card_pos.1 (by omega), hAI, ?_⟩
  rw [Finset.card_sdiff_of_subset hAI, hAcard]; omega

/-- One-step Markov factorization of `recursiveSchedule`: for $2 \le K \le |I|$, drawing
$S \sim \pi(K, I)$ equals drawing $A \sim \pi^{(1)}(K, I)$ and prepending $A$ to an independent
continuation $S_{\mathrm{rest}} \sim \pi(K - 1, I \setminus A)$. -/
theorem recursiveSchedule_eq_firstBatchPMF_bind (K : ℕ) (I : Finset (Fin L))
    (hK : 2 ≤ K) (hKI : K ≤ I.card) :
    recursiveSchedule L w hw hpsi K I (by omega) hKI =
      (firstBatchPMF L w hw hpsi K I hK hKI).bind fun A ↦
        if h : K - 1 ≤ (I \ A).card then
          (recursiveSchedule L w hw hpsi (K - 1) (I \ A) (by omega) h).map (A :: ·)
        else PMF.pure [] := by
  match K, hK, hKI with
  | K' + 2, hK, hKI =>
    let R : Finset (Fin L) → PMF (List (Finset (Fin L))) := fun A ↦
      if h : K' + 1 ≤ (I \ A).card then
        (recursiveSchedule L w hw hpsi (K' + 1) (I \ A) (by omega) h).map (A :: ·)
      else PMF.pure []
    change recursiveScheduleBounded L w hw hpsi (K' + 2) I (by omega) hKI _ =
      (firstBatchPMF L w hw hpsi (K' + 2) I hK hKI).bind R
    rw [recursiveScheduleBounded, firstBatchPMF]
    ext S; simp only [PMF.bind_apply, PMF.bindOnSupport_apply]
    simp_rw [← ENNReal.tsum_mul_right]
    rw [tsum_comm]; refine tsum_congr fun ℓ ↦ ?_
    split_ifs with hℓ0
    · simp
    · rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun A ↦ ?_
      split_ifs with hA0
      · simp [hA0]
      · rw [mul_assoc]; congr 1
        have hℓIcc := mem_Icc_of_mem_support_batchSizePMF ((PMF.mem_support_iff _ ℓ).mpr hℓ0)
        have hA_mem := (mem_support_uniformSubsetPMF_iff I ℓ _ A).1
          ((PMF.mem_support_iff _ A).mpr hA0)
        have hcard : K' + 1 ≤ (I \ A).card :=
          card_sdiff_ge_of_mem_powersetCard hKI hℓIcc (Finset.mem_powersetCard.2 hA_mem)
        dsimp only [R]; rw [dite_eq_left hcard]; rfl

/-- Indexed version of `recursiveSchedule` returning a tuple of `K` unmasking batches. -/
def indexedSchedule (K : ℕ) (I : Finset (Fin L)) (hK : 1 ≤ K) (hKI : K ≤ I.card) :
    PMF (Fin K → Finset (Fin L)) :=
  (recursiveSchedule L w hw hpsi K I hK hKI).map fun S k ↦ S.getD k.1 ∅
lemma indexedSchedule_def (K : ℕ) (I : Finset (Fin L)) (hK : 1 ≤ K) (hKI : K ≤ I.card) :
    indexedSchedule L w hw hpsi K I hK hKI =
      (recursiveSchedule L w hw hpsi K I hK hKI).map fun S k ↦ S.getD k.1 ∅ := rfl

/-- Every schedule in the support of `recursiveSchedule` has length `K` and forms an ordered
partition of `I`. -/
theorem mem_support_recursiveSchedule (K : ℕ) (I : Finset (Fin L)) (hK : 1 ≤ K)
    (hKI : K ≤ I.card) {S : List (Finset (Fin L))}
    (hS : S ∈ (recursiveSchedule L w hw hpsi K I hK hKI).support) :
    S.length = K ∧ IsPartitionOf I S := by
  induction K generalizing I S with
  | zero => omega
  | succ K' ih =>
    cases K' with
    | zero =>
      rw [recursiveSchedule_one, PMF.mem_support_pure_iff] at hS; subst hS
      exact ⟨rfl, isPartitionOf_singleton (Finset.card_pos.1 hKI)⟩
    | succ K'' =>
      rw [recursiveSchedule, recursiveScheduleBounded] at hS
      simp only [PMF.mem_support_bindOnSupport_iff, PMF.mem_support_map_iff] at hS
      obtain ⟨ℓ, hℓ, A, hA, rest, hrest, rfl⟩ := hS
      have hℓIcc := mem_Icc_of_mem_support_batchSizePMF hℓ
      obtain ⟨hAI, hAcard⟩ := (mem_support_uniformSubsetPMF_iff I ℓ _ A).1 hA
      obtain ⟨hlen, hpart⟩ := ih (I \ A) (by omega) (card_sdiff_ge_of_mem_powersetCard hKI hℓIcc
        (Finset.mem_powersetCard.2 ⟨hAI, hAcard⟩)) hrest
      exact ⟨by simp [hlen], isPartitionOf_cons_iff.2
        ⟨Finset.card_pos.1 (by have := (Finset.mem_Icc.1 hℓIcc).1; omega), hAI, hpart⟩⟩
noncomputable instance instFintypeSupportRecursiveSchedule (K : ℕ) (I : Finset (Fin L))
    (hK : 1 ≤ K) (hKI : K ≤ I.card) :
    Fintype ↑(recursiveSchedule L w hw hpsi K I hK hKI).support :=
  (finite_support_of_isPartitionOf fun _ hS ↦
    (mem_support_recursiveSchedule L w hw hpsi K I hK hKI hS).2).fintype

end WithWeights

lemma sum_support_toReal_eq_one {α : Type*} (p : PMF α) [Fintype ↑p.support] :
    ∑ a ∈ p.support.toFinset, (p a).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ ↦ p.apply_ne_top a), show ∑ a ∈ p.support.toFinset, p a = 1 by
    rw [← p.tsum_coe]; symm; exact tsum_eq_sum fun a ha ↦ by simpa [PMF.mem_support_iff] using ha,
    ENNReal.toReal_one]
private lemma sum_bindOnSupport_toReal_mul {α β : Type*}
    (p : PMF α) (q : ∀ a ∈ p.support, PMF β) (s : Finset α) (hs : p.support ⊆ ↑s)
    (t : Finset β) (g : β → ℝ) (rhs : α → ℝ)
    (hrhs : ∀ (a : α) (hpa : a ∈ p.support), rhs a = ∑ b ∈ t, (q a hpa b).toReal * g b) :
    ∑ b ∈ t, ((p.bindOnSupport q) b).toReal * g b = ∑ a ∈ s, (p a).toReal * rhs a := by
  classical
  let qVal (a : α) (b : β) : ℝ := if hpa : a ∈ p.support then (q a hpa b).toReal else 0
  have hpoint : ∀ b : β, ((p.bindOnSupport q) b).toReal = ∑ a ∈ s, (p a).toReal * qVal a b := by
    intro b; rw [PMF.bindOnSupport_apply, tsum_eq_sum fun a ha ↦ by
      simp [show p a = 0 from by by_contra hne; exact ha (hs ((PMF.mem_support_iff p a).2 hne))],
      ENNReal.toReal_sum (fun a _ ↦ by
        by_cases h : p a = 0
        · simp [h]
        · rw [dite_eq_right h]; exact ENNReal.mul_ne_top (p.apply_ne_top a)
            ((q a ((PMF.mem_support_iff p a).2 h)).apply_ne_top b))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [ENNReal.toReal_mul]; congr 1
    by_cases hpa : a ∈ p.support
    · rw [dite_eq_right ((PMF.mem_support_iff p a).1 hpa)]; dsimp [qVal]; rw [dite_eq_left hpa]
    · simp [qVal, show p a = 0 from by by_contra hne; exact hpa ((PMF.mem_support_iff p a).2 hne)]
  calc ∑ b ∈ t, ((p.bindOnSupport q) b).toReal * g b
      = ∑ b ∈ t, ∑ a ∈ s, (p a).toReal * (qVal a b * g b) := Finset.sum_congr rfl fun b _ ↦ by
          rw [hpoint b, Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by ring
    _ = ∑ a ∈ s, (p a).toReal * ∑ b ∈ t, qVal a b * g b := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ a ∈ s, (p a).toReal * rhs a := Finset.sum_congr rfl fun a _ ↦ by
        by_cases hpa : a ∈ p.support
        · rw [hrhs a hpa]; congr 1
          exact Finset.sum_congr rfl fun b _ ↦ by dsimp [qVal]; rw [dite_eq_left hpa]
        · simp [show p a = 0 from by by_contra hne; exact hpa ((PMF.mem_support_iff p a).2 hne)]
private lemma sum_map_toReal_mul {α β : Type*}
    (p : PMF α) (f : α → β) (s : Finset α) (hs : p.support ⊆ ↑s)
    (t : Finset β) (ht : (p.map f).support ⊆ ↑t) (g : β → ℝ) :
    ∑ b ∈ t, ((p.map f) b).toReal * g b = ∑ a ∈ s, (p a).toReal * g (f a) := by
  rw [show p.map f = p.bindOnSupport (fun a _ ↦ PMF.pure (f a)) by
    rw [PMF.bindOnSupport_eq_bind]; rfl]
  refine sum_bindOnSupport_toReal_mul p (fun a _ ↦ PMF.pure (f a)) s hs t g (fun a ↦ g (f a))
    fun a hpa ↦ by rw [Finset.sum_eq_single (f a) (fun b _ hb ↦ by simp [PMF.pure_apply, hb])
      (fun hnot ↦ absurd (ht (by rw [PMF.mem_support_map_iff]; exact ⟨a,
        (PMF.mem_support_iff p a).1 hpa, rfl⟩)) hnot), PMF.pure_apply_self, ENNReal.toReal_one,
      one_mul]

section WithWeightsExp

variable (L : ℕ) (w : ℕ → ℕ → ℕ → ℝ)
  (hw : ∀ K L' ℓ, 2 ≤ K → K ≤ L' → L' ≤ L → 1 ≤ ℓ → ℓ ≤ L' - K + 1 → 0 ≤ w K L' ℓ)
  (hpsi : ∀ K L', 2 ≤ K → K ≤ L' → L' ≤ L → 0 < ∑ ℓ ∈ Finset.Icc 1 (L' - K + 1), w K L' ℓ)

/-- Base-case (`K = 1`) expectation formula for `recursiveSchedule`. -/
theorem recursiveSchedule_expectation_one (I : Finset (Fin L)) (hKI : 1 ≤ I.card)
    (g : List (Finset (Fin L)) → ℝ) :
    ∑ S ∈ (recursiveSchedule L w hw hpsi 1 I le_rfl hKI).support.toFinset,
      (recursiveSchedule L w hw hpsi 1 I le_rfl hKI S).toReal * g S = g [I] := by
  rw [show (recursiveSchedule L w hw hpsi 1 I le_rfl hKI).support.toFinset = {[I]} by
    ext S; rw [Set.mem_toFinset, recursiveSchedule_one, PMF.mem_support_pure_iff,
      Finset.mem_singleton], Finset.sum_singleton, recursiveSchedule_one,
    PMF.pure_apply_self, ENNReal.toReal_one, one_mul]

/-- Inductive (`K' + 2`) expectation decomposition for `recursiveSchedule`. -/
theorem recursiveSchedule_expectation_succ (K' : ℕ) (I : Finset (Fin L)) (hKI : K' + 2 ≤ I.card)
    (g : List (Finset (Fin L)) → ℝ) :
    ∑ S ∈ (recursiveSchedule L w hw hpsi (K' + 2) I (by omega) hKI).support.toFinset,
      (recursiveSchedule L w hw hpsi (K' + 2) I (by omega) hKI S).toReal * g S =
    (∑ ℓ ∈ Finset.Icc 1 (I.card - (K' + 2) + 1), w (K' + 2) I.card ℓ)⁻¹ *
      ∑ ℓ ∈ Finset.Icc 1 (I.card - (K' + 2) + 1), w (K' + 2) I.card ℓ *
        ((Nat.choose I.card ℓ : ℝ)⁻¹ * ∑ A ∈ Finset.powersetCard ℓ I,
          if h : K' + 1 ≤ (I \ A).card then
            ∑ rest ∈
              (recursiveSchedule L w hw hpsi (K' + 1) (I \ A) (by omega) h).support.toFinset,
              (recursiveSchedule L w hw hpsi (K' + 1) (I \ A) (by omega) h rest).toReal *
                g (A :: rest)
          else 0) := by
  classical
  let term (A : Finset (Fin L)) : ℝ := if h : K' + 1 ≤ (I \ A).card then
    ∑ rest ∈ (recursiveSchedule L w hw hpsi (K' + 1) (I \ A) (by omega) h).support.toFinset,
      (recursiveSchedule L w hw hpsi (K' + 1) (I \ A) (by omega) h rest).toReal * g (A :: rest)
    else 0
  have hKI_sub : ∀ {ℓ} (hℓIcc : ℓ ∈ Finset.Icc 1 (I.card - (K' + 2) + 1)) {A}
      (hA : A ∈ (uniformSubsetPMF I ℓ (by have := (Finset.mem_Icc.1 hℓIcc).2; omega)).support),
      K' + 1 ≤ (I \ A).card := fun {ℓ} hℓIcc {A} hA ↦ card_sdiff_ge_of_mem_powersetCard hKI hℓIcc
    (Finset.mem_powersetCard.2 ((mem_support_uniformSubsetPMF_iff _ _ _ _).1 hA))
  let allLists := (recursiveSchedule L w hw hpsi (K' + 2) I (by omega) hKI).support.toFinset
  change ∑ S ∈ allLists, (recursiveScheduleBounded L w hw hpsi (K' + 2) I (by omega) hKI
    ((Finset.card_le_univ I).trans_eq (Fintype.card_fin L)) S).toReal * g S = _
  rw [recursiveScheduleBounded, sum_bindOnSupport_toReal_mul _ _
      (Finset.Icc 1 (I.card - (K' + 2) + 1)) (support_batchSizePMF_subset _ _ _ _ _) allLists g
    (fun ℓ ↦ (Nat.choose I.card ℓ : ℝ)⁻¹ * ∑ A ∈ Finset.powersetCard ℓ I, term A) fun ℓ hℓ ↦ by
      have hℓIcc := mem_Icc_of_mem_support_batchSizePMF hℓ
      rw [sum_bindOnSupport_toReal_mul _ _ (Finset.powersetCard ℓ I) (by simp) allLists g term
        fun A hA ↦ by
          let rPMF := recursiveSchedule L w hw hpsi (K' + 1) (I \ A) (by omega) (hKI_sub hℓIcc hA)
          change term A = ∑ b ∈ allLists, ((rPMF.map (A :: ·)) b).toReal * g b
          rw [sum_map_toReal_mul rPMF (A :: ·) rPMF.support.toFinset (by simp) allLists
            (fun S hS ↦ Set.mem_toFinset.2 ((PMF.mem_support_bindOnSupport_iff _ S).2 ⟨ℓ, hℓ,
              (PMF.mem_support_bindOnSupport_iff _ S).2 ⟨A, hA, hS⟩⟩)) g]
          dsimp only [term]; rw [dite_eq_left (hKI_sub hℓIcc hA)], Finset.mul_sum]
      refine Finset.sum_congr rfl fun A hA ↦ ?_; congr 1
      simp only [uniformSubsetPMF_apply, ite_eq_left (Finset.mem_powersetCard.1 hA),
        ENNReal.toReal_inv, ENNReal.toReal_natCast], Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hIL : I.card ≤ L := (Finset.card_le_univ I).trans_eq (Fintype.card_fin L)
  rw [batchSizePMF_apply, ite_eq_left hℓ, ENNReal.toReal_ofReal (div_nonneg
    (hw (K' + 2) I.card ℓ (by omega) hKI hIL (Finset.mem_Icc.1 hℓ).1 (Finset.mem_Icc.1 hℓ).2)
    (hpsi (K' + 2) I.card (by omega) hKI hIL).le), div_eq_inv_mul, mul_assoc]

end WithWeightsExp

private lemma sum_sigma_const {α β : Type*} (s : Finset α)
    (t : α → Finset β) (c : ℕ) (f : α → ℝ) (hc : ∀ a ∈ s, (t a).card = c) :
    (c : ℝ) * ∑ a ∈ s, f a = ∑ q ∈ s.sigma t, f q.1 := by
  rw [Finset.mul_sum, ← Finset.sum_sigma' s t (fun a _ ↦ f a)]
  refine Finset.sum_congr rfl fun a ha ↦ ?_; rw [Finset.sum_const, hc a ha, nsmul_eq_mul]

/-- Double-counting identity for summing over elements of `ℓ`-subsets of `I`. -/
lemma sum_powersetCard_sum_mem {L : ℕ} (I : Finset (Fin L)) {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ)
    (h : Fin L → ℝ) :
    ∑ A ∈ Finset.powersetCard ℓ I, ∑ i ∈ A, h i =
      (Nat.choose (I.card - 1) (ℓ - 1) : ℝ) * ∑ i ∈ I, h i := by
  classical
  rw [Finset.sum_sigma' (Finset.powersetCard ℓ I) (fun A ↦ A) (fun _ i ↦ h i),
    sum_sigma_const I (fun i ↦ Finset.powersetCard (ℓ - 1) (I.erase i)) _ h fun i hi ↦ by
      rw [Finset.card_powersetCard, Finset.card_erase_of_mem hi]]
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1.erase p.2⟩) (fun p hp ↦ by
      simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hp ⊢
      exact ⟨hp.1.1 hp.2, Finset.erase_subset_erase _ hp.1.1,
        by rw [Finset.card_erase_of_mem hp.2, hp.1.2]⟩)
    (fun ⟨A₁, i₁⟩ hp₁ ⟨A₂, i₂⟩ hp₂ heq ↦ by
      simp only [Finset.mem_sigma] at hp₁ hp₂
      simp only [Sigma.mk.inj_iff, heq_iff_eq] at heq ⊢
      exact ⟨by rw [← Finset.insert_erase hp₁.2, heq.2, heq.1, Finset.insert_erase hp₂.2], heq.1⟩)
    (fun ⟨i, B⟩ hq ↦ by
      simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hq
      have hi : i ∉ B := fun hmem ↦ Finset.notMem_erase _ _ (hq.2.1 hmem)
      exact ⟨⟨insert i B, i⟩, Finset.mem_sigma.2 ⟨Finset.mem_powersetCard.2
        ⟨Finset.insert_subset hq.1 (hq.2.1.trans (Finset.erase_subset _ _)),
          by rw [Finset.card_insert_of_notMem hi, hq.2.2]; omega⟩, Finset.mem_insert_self _ _⟩,
        by simp only [Sigma.mk.inj_iff, heq_iff_eq, true_and]; exact Finset.erase_insert hi⟩)
    (fun _ _ ↦ rfl)

/-- Uniform-subset average of subset sums equals `(ℓ / |I|)` times the full sum over `I`. -/
lemma inv_choose_mul_sum_powersetCard {L : ℕ} (I : Finset (Fin L)) {ℓ : ℕ} (hℓ1 : 1 ≤ ℓ)
    (hℓI : ℓ ≤ I.card) (h : Fin L → ℝ) :
    (Nat.choose I.card ℓ : ℝ)⁻¹ * ∑ A ∈ Finset.powersetCard ℓ I, ∑ i ∈ A, h i =
      ((ℓ : ℝ) / (I.card : ℝ)) * ∑ i ∈ I, h i := by
  rw [sum_powersetCard_sum_mem I hℓ1 h, ← mul_assoc]; congr 1
  have hbinomR : (I.card : ℝ) * (Nat.choose (I.card - 1) (ℓ - 1) : ℝ) =
      (Nat.choose I.card ℓ : ℝ) * (ℓ : ℝ) := by
    exact_mod_cast (by have h := Nat.add_one_mul_choose_eq (I.card - 1) (ℓ - 1)
                       rwa [show (I.card - 1) + 1 = I.card by omega,
                         show (ℓ - 1) + 1 = ℓ by omega] at h :
      I.card * Nat.choose (I.card - 1) (ℓ - 1) = Nat.choose I.card ℓ * ℓ)
  field_simp [Nat.cast_ne_zero.2 (Nat.choose_pos hℓI).ne',
    Nat.cast_ne_zero.2 (by omega : I.card ≠ 0)]; linarith

/-- Double-counting identity for summing over elements of `I \ A` across `ℓ`-subsets `A`. -/
lemma sum_powersetCard_sum_sdiff {L : ℕ} (I : Finset (Fin L)) (ℓ : ℕ) (h : Fin L → ℝ) :
    ∑ A ∈ Finset.powersetCard ℓ I, ∑ j ∈ I \ A, h j =
      (Nat.choose (I.card - 1) ℓ : ℝ) * ∑ j ∈ I, h j := by
  classical
  rw [Finset.sum_sigma' (Finset.powersetCard ℓ I) (fun A ↦ I \ A) (fun _ j ↦ h j),
    sum_sigma_const I (fun j ↦ Finset.powersetCard ℓ (I.erase j)) _ h fun j hj ↦ by
      rw [Finset.card_powersetCard, Finset.card_erase_of_mem hj]]
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun p hp ↦ by
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hp ⊢
      exact ⟨hp.2.1, Finset.subset_erase.2 ⟨hp.1.1, hp.2.2⟩, hp.1.2⟩)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ heq ↦ by
      simp only [Sigma.mk.inj_iff, heq_iff_eq] at heq ⊢; exact ⟨heq.2, heq.1⟩)
    (fun q hq ↦ by
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_erase] at hq
      exact ⟨⟨q.2, q.1⟩, Finset.mem_sigma.2 ⟨Finset.mem_powersetCard.2 ⟨hq.2.1.1, hq.2.2⟩,
        Finset.mem_sdiff.2 ⟨hq.1, hq.2.1.2⟩⟩, rfl⟩) (fun _ _ ↦ rfl)

/-- Double-counting identity for adjoining one element `j ∈ I \ A` to `ℓ`-subsets `A ⊆ I`. -/
lemma sum_powersetCard_sum_insert {L : ℕ} (I : Finset (Fin L)) (ℓ : ℕ)
    (Φ : Finset (Fin L) → ℝ) :
    ∑ A ∈ Finset.powersetCard ℓ I, ∑ j ∈ I \ A, Φ (insert j A) =
      ((ℓ + 1 : ℕ) : ℝ) * ∑ B ∈ Finset.powersetCard (ℓ + 1) I, Φ B := by
  classical
  rw [Finset.sum_sigma' (Finset.powersetCard ℓ I) (fun A ↦ I \ A) (fun A j ↦ Φ (insert j A)),
    sum_sigma_const (Finset.powersetCard (ℓ + 1) I) (fun B ↦ B) _ Φ fun B hB ↦
      (Finset.mem_powersetCard.1 hB).2]
  refine Finset.sum_bij (fun p _ ↦ ⟨insert p.2 p.1, p.2⟩) (fun p hp ↦ by
      simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hp ⊢
      exact ⟨⟨Finset.insert_subset hp.2.1 hp.1.1,
        by rw [Finset.card_insert_of_notMem hp.2.2, hp.1.2]⟩, Finset.mem_insert_self _ _⟩)
    (fun ⟨A₁, j₁⟩ hp₁ ⟨A₂, j₂⟩ hp₂ heq ↦ by
      simp only [Finset.mem_sigma, Finset.mem_sdiff] at hp₁ hp₂
      simp only [Sigma.mk.inj_iff, heq_iff_eq] at heq ⊢
      exact ⟨by rw [← Finset.erase_insert hp₁.2.2, heq.1, heq.2, Finset.erase_insert hp₂.2.2],
        heq.2⟩)
    (fun ⟨B, j⟩ hq ↦ by
      simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hq
      exact ⟨⟨B.erase j, j⟩, Finset.mem_sigma.2 ⟨Finset.mem_powersetCard.2
        ⟨(Finset.erase_subset _ _).trans hq.1.1,
          by rw [Finset.card_erase_of_mem hq.2, hq.1.2]; omega⟩,
        Finset.mem_sdiff.2 ⟨hq.1.1 hq.2, Finset.notMem_erase _ _⟩⟩,
        by simp only [Sigma.mk.inj_iff, heq_iff_eq, and_true]; exact Finset.insert_erase hq.2⟩)
    (fun _ _ ↦ rfl)
private lemma sdiff_union_left_eq_sdiff_sdiff {L : ℕ} (I A B : Finset (Fin L)) :
    I \ (A ∪ B) = (I \ A) \ B := by ext x; simp; tauto
private lemma sum_support_cons_split {L : ℕ} (rPMF : PMF (List (Finset (Fin L))))
    [Fintype ↑rPMF.support] (c : ℝ) (h : List (Finset (Fin L)) → ℝ) :
    ∑ rest ∈ rPMF.support.toFinset, (rPMF rest).toReal * (c + h rest) =
      c + ∑ rest ∈ rPMF.support.toFinset, (rPMF rest).toReal * h rest := by
  simp_rw [mul_add]; rw [Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_support_toReal_eq_one rPMF, one_mul]

/-- Uniform-subset exchangeability identity for any recursive schedule. -/
theorem recursiveSchedule_sum_batch_eq_sum_masked (L : ℕ) (w : ℕ → ℕ → ℕ → ℝ)
    (hw : ∀ K L' ℓ, 2 ≤ K → K ≤ L' → L' ≤ L → 1 ≤ ℓ → ℓ ≤ L' - K + 1 → 0 ≤ w K L' ℓ)
    (hpsi : ∀ K L', 2 ≤ K → K ≤ L' → L' ≤ L → 0 < ∑ ℓ ∈ Finset.Icc 1 (L' - K + 1), w K L' ℓ)
    (K : ℕ) (I : Finset (Fin L)) (hK : 1 ≤ K) (hKI : K ≤ I.card)
    (U₀ : Finset (Fin L)) (hdisj : Disjoint U₀ I) (f : Fin L → Finset (Fin L) → ℝ) :
    ∑ S ∈ (recursiveSchedule L w hw hpsi K I hK hKI).support.toFinset,
      (recursiveSchedule L w hw hpsi K I hK hKI S).toReal *
        (∑ k ∈ Finset.range S.length, ∑ i ∈ S.getD k ∅, f i (U₀ ∪ cumulUnmasked S k)) =
    ∑ S ∈ (recursiveSchedule L w hw hpsi K I hK hKI).support.toFinset,
      (recursiveSchedule L w hw hpsi K I hK hKI S).toReal *
        (∑ k ∈ Finset.range S.length,
          ((S.getD k ∅).card : ℝ) / ((I \ cumulUnmasked S k).card : ℝ) *
            ∑ i ∈ I \ cumulUnmasked S k, f i (U₀ ∪ cumulUnmasked S k)) := by
  let sumL (U : Finset (Fin L)) (S : List (Finset (Fin L))) : ℝ :=
    ∑ k ∈ Finset.range S.length, ∑ i ∈ S.getD k ∅, f i (U ∪ cumulUnmasked S k)
  let sumR (J U : Finset (Fin L)) (S : List (Finset (Fin L))) : ℝ :=
    ∑ k ∈ Finset.range S.length, ((S.getD k ∅).card : ℝ) / ((J \ cumulUnmasked S k).card : ℝ) *
      ∑ i ∈ J \ cumulUnmasked S k, f i (U ∪ cumulUnmasked S k)
  change ∑ S ∈ (recursiveSchedule L w hw hpsi K I hK hKI).support.toFinset,
      (recursiveSchedule L w hw hpsi K I hK hKI S).toReal * sumL U₀ S =
    ∑ S ∈ (recursiveSchedule L w hw hpsi K I hK hKI).support.toFinset,
      (recursiveSchedule L w hw hpsi K I hK hKI S).toReal * sumR I U₀ S
  induction K generalizing I U₀ with
  | zero => omega
  | succ K' ih =>
    cases K' with
    | zero =>
      rw [recursiveSchedule_expectation_one, recursiveSchedule_expectation_one]
      dsimp only [sumL, sumR]; simp only [List.length_singleton, Finset.range_one,
        Finset.sum_singleton, List.getD_cons_zero, cumulUnmasked_zero, Finset.sdiff_empty]
      rw [div_self (Nat.cast_ne_zero.2 (by omega)), one_mul]
    | succ K'' =>
      rw [recursiveSchedule_expectation_succ, recursiveSchedule_expectation_succ]
      congr 1; refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_; congr 1
      have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.1 hℓ).1
      have hℓI : ℓ ≤ I.card := (by have := (Finset.mem_Icc.1 hℓ).2; omega)
      let expSub (A : Finset (Fin L)) (g : List (Finset (Fin L)) → ℝ) : ℝ :=
        if h : K'' + 1 ≤ (I \ A).card then
          ∑ rest ∈ (recursiveSchedule L w hw hpsi (K'' + 1) (I \ A) (by omega) h).support.toFinset,
            (recursiveSchedule L w hw hpsi (K'' + 1) (I \ A) (by omega) h rest).toReal * g rest
        else 0
      have hexp_add : ∀ A ∈ Finset.powersetCard ℓ I, ∀ (c : ℝ) (g : List (Finset (Fin L)) → ℝ),
          expSub A (fun rest ↦ c + g rest) = c + expSub A g := fun A hA c g ↦ by
        have hKI' := card_sdiff_ge_of_mem_powersetCard hKI hℓ hA
        dsimp only [expSub]; rw [dite_eq_left hKI', dite_eq_left hKI']
        exact sum_support_cons_split _ _ _
      change (Nat.choose I.card ℓ : ℝ)⁻¹ *
          ∑ A ∈ Finset.powersetCard ℓ I, expSub A (fun rest ↦ sumL U₀ (A :: rest)) =
        (Nat.choose I.card ℓ : ℝ)⁻¹ *
          ∑ A ∈ Finset.powersetCard ℓ I, expSub A (fun rest ↦ sumR I U₀ (A :: rest))
      have hL : (∑ A ∈ Finset.powersetCard ℓ I, expSub A (fun rest ↦ sumL U₀ (A :: rest))) =
          ∑ A ∈ Finset.powersetCard ℓ I,
            ((∑ i ∈ A, f i (U₀ ∪ ∅)) + expSub A (sumL (U₀ ∪ A))) :=
        Finset.sum_congr rfl fun A hA ↦ by
          rw [show (fun rest ↦ sumL U₀ (A :: rest)) =
            (fun rest ↦ (∑ i ∈ A, f i (U₀ ∪ ∅)) + sumL (U₀ ∪ A) rest) from funext fun rest ↦ by
              dsimp only [sumL]; simp only [List.length_cons]
              rw [Finset.sum_range_succ']; simp only [List.getD_cons_zero, cumulUnmasked_zero,
                List.getD_cons_succ, cumulUnmasked_cons_succ, Finset.union_assoc]; ring]
          exact hexp_add A hA _ _
      have hR : (∑ A ∈ Finset.powersetCard ℓ I, expSub A (fun rest ↦ sumR I U₀ (A :: rest))) =
          ∑ A ∈ Finset.powersetCard ℓ I,
            (((ℓ : ℝ) / (I.card : ℝ) * ∑ i ∈ I, f i (U₀ ∪ ∅)) +
              expSub A (sumR (I \ A) (U₀ ∪ A))) :=
        Finset.sum_congr rfl fun A hA ↦ by
          have hAcard := (Finset.mem_powersetCard.1 hA).2
          rw [show (fun rest ↦ sumR I U₀ (A :: rest)) = (fun rest ↦
            ((ℓ : ℝ) / (I.card : ℝ) * ∑ i ∈ I, f i (U₀ ∪ ∅)) +
              sumR (I \ A) (U₀ ∪ A) rest) from funext fun rest ↦ by
              dsimp only [sumR]; simp only [List.length_cons]
              rw [Finset.sum_range_succ']; simp only [List.getD_cons_zero, cumulUnmasked_zero,
                Finset.sdiff_empty, hAcard, List.getD_cons_succ, cumulUnmasked_cons_succ,
                Finset.union_assoc, sdiff_union_left_eq_sdiff_sdiff]; ring]
          exact hexp_add A hA _ _
      rw [hL, hR, Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add, mul_add]
      congr 1
      · rw [inv_choose_mul_sum_powersetCard I hℓ1 hℓI (fun i ↦ f i (U₀ ∪ ∅)),
          Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.choose_pos hℓI).ne'), one_mul]
      · congr 1; refine Finset.sum_congr rfl fun A hA ↦ ?_
        have hKI' := card_sdiff_ge_of_mem_powersetCard hKI hℓ hA
        dsimp only [expSub]; rw [dite_eq_left hKI', dite_eq_left hKI']
        exact ih (I \ A) (by omega) hKI' (U₀ ∪ A) (Finset.disjoint_union_left.2
          ⟨hdisj.mono_right Finset.sdiff_subset, Finset.disjoint_sdiff⟩)

end RecursiveScheme

/-! ### Shared Generic Product & Telescoping Helpers -/

section GenericWeights

private lemma Icc_one_succ (n : ℕ) : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
  ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
private lemma prod_Icc_succ (g : ℕ → ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (∏ i ∈ Finset.Icc 1 ((ℓ + 1) - 1), g i) = (∏ i ∈ Finset.Icc 1 (ℓ - 1), g i) * g ℓ := by
  rw [show (ℓ + 1) - 1 = (ℓ - 1) + 1 by omega, Icc_one_succ,
    Finset.prod_insert (by simp), show (ℓ - 1) + 1 = ℓ by omega, mul_comm]
private lemma sum_Icc_sub_succ (g : ℕ → ℝ) (n : ℕ) :
    ∑ ℓ ∈ Finset.Icc 1 n, (g (ℓ + 1) - g ℓ) = g (n + 1) - g 1 := by
  induction n with | zero => simp | succ m ih =>
    rw [Icc_one_succ, Finset.sum_insert (by simp), ih]; ring
private lemma sum_Icc_succ_top (g : ℕ → ℝ) (n : ℕ) :
    ∑ ℓ ∈ Finset.Icc 1 (n + 1), g ℓ = (∑ ℓ ∈ Finset.Icc 1 n, g ℓ) + g (n + 1) := by
  rw [Icc_one_succ, Finset.sum_insert (by simp), add_comm]
private lemma sum_Icc_succ_bot (g : ℕ → ℝ) (n : ℕ) :
    ∑ ℓ ∈ Finset.Icc 1 (n + 1), g ℓ = g 1 + ∑ ℓ ∈ Finset.Icc 1 n, g (ℓ + 1) := by
  rw [show Finset.Icc 1 (n + 1) = insert 1 (Finset.Icc 2 (n + 1)) by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
  congr 1; symm; refine Finset.sum_bij (fun m _ ↦ m + 1)
    (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega) (fun _ _ _ _ h ↦ by omega)
    (fun y hy ↦ ⟨y - 1, Finset.mem_Icc.2 ⟨by have := (Finset.mem_Icc.1 hy).1; omega,
      by have := (Finset.mem_Icc.1 hy).2; omega⟩, by have := (Finset.mem_Icc.1 hy).1; omega⟩)
    (fun _ _ ↦ rfl)

/-- Generic weight product `w_ℓ(K, L')` parameterized by affine factors `a, b` and level-`K-1`
coefficients `g`. -/
def wGen (a b : ℕ → ℕ → ℝ) (g : ℕ → ℝ) (L' ℓ : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc 1 (ℓ - 1), (a L' i * g (L' - i)) / (1 + b L' i * g (L' - i - 1))

/-- Generic normalizing constant `Ψ(K, L')` associated with `wGen`. -/
def psiGen (a b : ℕ → ℕ → ℝ) (g : ℕ → ℝ) (K L' : ℕ) : ℝ :=
  ∑ ℓ ∈ Finset.Icc 1 (L' - K + 1), wGen a b g L' ℓ
lemma wGen_one (a b : ℕ → ℕ → ℝ) (g : ℕ → ℝ) (L' : ℕ) :
    wGen a b g L' 1 = 1 := by simp [wGen]
lemma psiGen_diag (a b : ℕ → ℕ → ℝ) (g : ℕ → ℝ) (K : ℕ) :
    psiGen a b g K K = 1 := by simp [psiGen, wGen_one]
lemma wGen_nonneg {a b : ℕ → ℕ → ℝ} {g : ℕ → ℝ} {K L' ℓ : ℕ}
    (hℓ : ℓ ≤ L' - K + 1) (ha : ∀ i, 1 ≤ i → i ≤ L' - K → 0 ≤ a L' i)
    (hg : ∀ i, 1 ≤ i → i ≤ L' - K → 0 ≤ g (L' - i))
    (hden : ∀ i, 1 ≤ i → i ≤ L' - K → 0 < 1 + b L' i * g (L' - i - 1)) :
    0 ≤ wGen a b g L' ℓ := by
  rw [wGen]; refine Finset.prod_nonneg fun i hi ↦ ?_; obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.1 hi
  exact div_nonneg (mul_nonneg (ha i hi1 (by omega)) (hg i hi1 (by omega)))
    (hden i hi1 (by omega)).le
lemma one_le_psiGen {a b : ℕ → ℕ → ℝ} {g : ℕ → ℝ} {K L' : ℕ}
    (hw : ∀ ℓ ∈ Finset.Icc 1 (L' - K + 1), 0 ≤ wGen a b g L' ℓ) : 1 ≤ psiGen a b g K L' :=
  (wGen_one a b g L').symm.trans_le
    (Finset.single_le_sum hw (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩))
lemma wGen_succ_index (a b : ℕ → ℕ → ℝ) (g : ℕ → ℝ) (L' ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    wGen a b g L' (ℓ + 1) =
      wGen a b g L' ℓ * ((a L' ℓ * g (L' - ℓ)) / (1 + b L' ℓ * g (L' - ℓ - 1))) :=
  prod_Icc_succ _ hℓ
lemma wGen_eq_ratio_of_step {a b : ℕ → ℕ → ℝ} {g : ℕ → ℝ} {L' ℓ : ℕ}
    (hℓ1 : 1 ≤ ℓ) (ha_ne : ∀ m, 1 ≤ m → m ≤ ℓ → a L' m ≠ 0)
    (hstep : ∀ m, 1 ≤ m → m < ℓ →
      (a L' m * g (L' - m)) / (1 + b L' m * g (L' - m - 1)) = a L' m / a L' (m + 1)) :
    wGen a b g L' ℓ = a L' 1 / a L' ℓ := by
  induction ℓ with | zero => omega | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; rw [wGen_one, div_self (ha_ne 1 le_rfl le_rfl)]
    · rw [wGen_succ_index a b g L' m (by omega), hstep m (by omega) (by omega),
        ih (by omega) (fun k hk1 hk2 ↦ ha_ne k hk1 (by omega))
          (fun k hk1 hk2 ↦ hstep k hk1 (by omega))]
      field_simp [ha_ne m (by omega) (by omega), ha_ne (m + 1) (by omega) le_rfl]
lemma psiGen_recurrence {a b : ℕ → ℕ → ℝ} {g : ℕ → ℝ} {K L' : ℕ}
    (hK : 3 ≤ K) (hKL : K < L')
    (ha : ∀ j, a L' (j + 1) = a (L' - 1) j) (hb : ∀ j, b L' (j + 1) = b (L' - 1) j) :
    psiGen a b g K L' - 1 =
      ((a L' 1 * g (L' - 1)) / (1 + b L' 1 * g (L' - 2))) * psiGen a b g K (L' - 1) := by
  rw [psiGen, show L' - K + 1 = (L' - 1 - K + 1) + 1 by omega, sum_Icc_succ_bot, wGen_one,
    add_sub_cancel_left, psiGen, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_; rw [Finset.mem_Icc] at hm; rw [wGen, wGen]
  rw [show Finset.Icc 1 ((m + 1) - 1) = insert 1 (Finset.Icc 2 m) by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.prod_insert (by simp), show L' - 1 - 1 = L' - 2 by omega]; congr 1; symm
  refine Finset.prod_bij (fun j _ ↦ j + 1) (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun i hi ↦ ⟨i - 1, Finset.mem_Icc.2 ⟨by have := (Finset.mem_Icc.1 hi).1; omega,
      by have := (Finset.mem_Icc.1 hi).2; omega⟩, by have := (Finset.mem_Icc.1 hi).1; omega⟩)
    (fun j _ ↦ by rw [ha j, hb j, show L' - (j + 1) = (L' - 1) - j by omega])
lemma sum_wGen_mul_g_Icc_top {a b : ℕ → ℕ → ℝ} {g : ℕ → ℝ} {K L' : ℕ}
    (hKL : K ≤ L') (c : ℕ → ℝ) (s : ℝ)
    (hcb : ∀ ℓ ∈ Finset.Icc 1 (L' - K), c (ℓ + 1) = b L' ℓ)
    (hac : ∀ ℓ ∈ Finset.Icc 1 (L' - K), a L' ℓ - c ℓ = s)
    (hden : ∀ ℓ ∈ Finset.Icc 1 (L' - K), 1 + b L' ℓ * g (L' - ℓ - 1) ≠ 0)
    (hg_diag : g (K - 1) = 0) :
    s * ∑ ℓ ∈ Finset.Icc 1 (L' - K + 1), wGen a b g L' ℓ * g (L' - ℓ) =
      psiGen a b g K L' - 1 - c 1 * g (L' - 1) := by
  rw [sum_Icc_succ_top _ (L' - K), show L' - (L' - K + 1) = K - 1 by omega, hg_diag,
    mul_zero, add_zero, Finset.mul_sum, Finset.sum_congr rfl (fun ℓ hℓ ↦
      show s * (wGen a b g L' ℓ * g (L' - ℓ)) =
        wGen a b g L' (ℓ + 1) + (wGen a b g L' (ℓ + 1) * (c (ℓ + 1) * g (L' - (ℓ + 1))) -
          wGen a b g L' ℓ * (c ℓ * g (L' - ℓ))) by
      have hmul : wGen a b g L' ℓ * (a L' ℓ * g (L' - ℓ)) =
          wGen a b g L' (ℓ + 1) * (1 + b L' ℓ * g (L' - ℓ - 1)) := by
        rw [wGen_succ_index a b g L' ℓ (Finset.mem_Icc.1 hℓ).1, mul_assoc,
          div_mul_cancel₀ _ (hden ℓ hℓ)]
      rw [show L' - (ℓ + 1) = L' - ℓ - 1 by omega, hcb ℓ hℓ]
      linear_combination (wGen a b g L' ℓ * g (L' - ℓ)) * (hac ℓ hℓ).symm + hmul),
    Finset.sum_add_distrib, sum_Icc_sub_succ (fun x ↦ wGen a b g L' x * (c x * g (L' - x)))]
  have h := sum_Icc_succ_bot (wGen a b g L') (L' - K); rw [← psiGen, wGen_one] at h
  rw [show L' - (L' - K + 1) = K - 1 by omega, hg_diag, mul_zero, mul_zero, wGen_one]; linarith
lemma sum_wGen_mul_a {a b : ℕ → ℕ → ℝ} {g : ℕ → ℝ} {K L' : ℕ}
    (hKL : K ≤ L') (c : ℕ → ℝ)
    (hcb : ∀ ℓ ∈ Finset.Icc 1 (L' - K), c (ℓ + 1) = b L' ℓ)
    (hac : ∀ ℓ ∈ Finset.Icc 1 (L' - K), a L' (ℓ + 1) = c ℓ)
    (hden : ∀ ℓ ∈ Finset.Icc 1 (L' - K), 1 + b L' ℓ * g (L' - ℓ - 1) ≠ 0)
    (hg_diag : g (K - 1) = 0) :
    ∑ ℓ ∈ Finset.Icc 1 (L' - K + 1), wGen a b g L' ℓ * a L' ℓ =
      a L' 1 * (1 + c 1 * g (L' - 1)) := by
  rw [sum_Icc_succ_top _ (L' - K), Finset.sum_congr rfl (fun ℓ hℓ ↦
    show wGen a b g L' ℓ * a L' ℓ =
        -(wGen a b g L' (ℓ + 1) * a L' (ℓ + 1) * (1 + c (ℓ + 1) * g (L' - (ℓ + 1))) -
          wGen a b g L' ℓ * a L' ℓ * (1 + c ℓ * g (L' - ℓ))) by
      have hmul : wGen a b g L' ℓ * (a L' ℓ * g (L' - ℓ)) =
          wGen a b g L' (ℓ + 1) * (1 + b L' ℓ * g (L' - ℓ - 1)) := by
        rw [wGen_succ_index a b g L' ℓ (Finset.mem_Icc.1 hℓ).1, mul_assoc,
          div_mul_cancel₀ _ (hden ℓ hℓ)]
      rw [show L' - (ℓ + 1) = L' - ℓ - 1 by omega, hcb ℓ hℓ, hac ℓ hℓ]
      linear_combination -c ℓ * hmul), Finset.sum_neg_distrib,
    sum_Icc_sub_succ (fun x ↦ wGen a b g L' x * a L' x * (1 + c x * g (L' - x))),
    show L' - (L' - K + 1) = K - 1 by omega, hg_diag, mul_zero, add_zero, wGen_one]; ring
lemma one_le_harmonic_of_pos {n : ℕ} (hn : 1 ≤ n) : (1 : ℝ) ≤ (harmonic n : ℝ) := by
  exact_mod_cast (by
    induction n with | zero => omega | succ m ih =>
      rw [harmonic_succ]; by_cases hm : m = 0
      · subst hm; norm_num
      · linarith [ih (by omega), (by positivity : (0 : ℚ) ≤ (↑(m + 1))⁻¹)] : 1 ≤ harmonic n)
lemma one_sub_div_le_of_le_div {den psi a b : ℝ} (hden : 0 < den) (hpsi : 0 < psi)
    (hb : 0 < b) (hratio : psi / den ≤ b / a) : 1 - den / psi ≤ (b - a) / b := by
  have hinv : a / b ≤ den / psi := by simpa [inv_div] using inv_anti₀ (div_pos hpsi hden) hratio
  calc 1 - den / psi ≤ 1 - a / b := by linarith
    _ = (b - a) / b := by field_simp [hb.ne']
lemma neg_one_add_div_le_of_ge_div {den psi p L : ℝ}
    (hL : 0 < L) (hp : p < L) (hratio : 1 - p / L ≤ psi / den) :
    -1 + den / psi ≤ p / (L - p) := by
  have h1mp : 0 < 1 - p / L := by rw [sub_pos, div_lt_one hL]; exact hp
  have hinv : den / psi ≤ (1 - p / L)⁻¹ := by simpa [inv_div] using inv_anti₀ h1mp hratio
  calc -1 + den / psi ≤ -1 + (1 - p / L)⁻¹ := by linarith
    _ = p / (L - p) := by field_simp [hL.ne', show L - p ≠ 0 by linarith]; ring

end GenericWeights

/-! ### Section 2: TC-Adaptive Coefficients, Weights & Schedule -/

section TCScheme

/-- Affine numerator factor `(L' - i)` for TC weights. -/
def aTC (L' i : ℕ) : ℝ := (L' : ℝ) - i

/-- Affine denominator factor `(L' - i - 2)` for TC weights. -/
def bTC (L' i : ℕ) : ℝ := (L' : ℝ) - i - 2

/-- Leading error coefficient `f_tc(K, L')` for the TC-adaptive schedule. -/
def fTC : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, L' => if L' ≤ 1 then 0 else 1
  | K + 2, L' =>
    1 - (1 + ((L' : ℝ) - 2) * fTC (K + 1) (L' - 1)) / psiGen aTC bTC (fTC (K + 1)) (K + 2) L'

/-- Batch-size weight `w_ℓ^tc(K, L')` for the TC-adaptive schedule. -/
def wTC (K L' ℓ : ℕ) : ℝ := wGen aTC bTC (fTC (K - 1)) L' ℓ

/-- Normalizing constant `Ψ_tc(K, L')` for the TC-adaptive schedule. -/
def psiTC (K L' : ℕ) : ℝ := psiGen aTC bTC (fTC (K - 1)) K L'
lemma fTC_zero (L' : ℕ) : fTC 0 L' = 0 := rfl
lemma fTC_one (L' : ℕ) : fTC 1 L' = if L' ≤ 1 then 0 else 1 := rfl
lemma fTC_one_one : fTC 1 1 = 0 := by simp [fTC_one]
lemma fTC_one_of_two_le {L' : ℕ} (h : 2 ≤ L') : fTC 1 L' = 1 := ite_eq_right (by omega)
lemma fTC_succ_succ (K L' : ℕ) :
    fTC (K + 2) L' = 1 - (1 + ((L' : ℝ) - 2) * fTC (K + 1) (L' - 1)) / psiTC (K + 2) L' := rfl
lemma wTC_def (K L' ℓ : ℕ) :
    wTC K L' ℓ = ∏ i ∈ Finset.Icc 1 (ℓ - 1),
      (((L' : ℝ) - i) * fTC (K - 1) (L' - i)) /
        (1 + ((L' : ℝ) - i - 2) * fTC (K - 1) (L' - i - 1)) := rfl
lemma psiTC_def (K L' : ℕ) :
    psiTC K L' = ∑ ℓ ∈ Finset.Icc 1 (L' - K + 1), wTC K L' ℓ := rfl
@[simp] lemma wTC_one (K L' : ℕ) : wTC K L' 1 = 1 := wGen_one _ _ _ _
@[simp] lemma psiTC_diag (K : ℕ) : psiTC K K = 1 := psiGen_diag _ _ _ _
lemma wTC_succ_index (K L' ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    wTC K L' (ℓ + 1) = wTC K L' ℓ *
      ((((L' : ℝ) - ℓ) * fTC (K - 1) (L' - ℓ)) /
        (1 + ((L' : ℝ) - ℓ - 2) * fTC (K - 1) (L' - ℓ - 1))) := wGen_succ_index _ _ _ _ _ hℓ
private lemma denom_tc_pos {K L' i : ℕ} (hK : 2 ≤ K) (hKL : K ≤ L') (hi2 : i ≤ L' - K)
    (hf : ∀ L'', K - 1 ≤ L'' → 0 ≤ fTC (K - 1) L'') :
    0 < 1 + ((L' : ℝ) - i - 2) * fTC (K - 1) (L' - i - 1) := by
  by_cases hcase : L' - i - 1 = 1
  · have hEq : L' = i + 2 := (by omega); subst hEq; push_cast; norm_num
  · have hcast : ((i + 2 : ℕ) : ℝ) ≤ (L' : ℝ) := by exact_mod_cast (by omega : i + 2 ≤ L')
    push_cast at hcast; nlinarith [hf (L' - i - 1) (by omega)]
private lemma wTC_nonneg_of {K L' ℓ : ℕ} (hK : 2 ≤ K) (hKL : K ≤ L') (hℓ2 : ℓ ≤ L' - K + 1)
    (hf : ∀ L'', K - 1 ≤ L'' → 0 ≤ fTC (K - 1) L'') : 0 ≤ wTC K L' ℓ :=
  wGen_nonneg hℓ2 (fun i _ hi ↦ by
    have : (i : ℝ) ≤ L' := (by exact_mod_cast (show i ≤ L' by omega)); dsimp [aTC]; linarith)
    (fun i _ hi ↦ hf _ (by omega)) (fun i _ hi ↦ denom_tc_pos hK hKL hi hf)
private lemma psiTC_pos_of {K L' : ℕ} (hK : 2 ≤ K) (hKL : K ≤ L')
    (hf : ∀ L'', K - 1 ≤ L'' → 0 ≤ fTC (K - 1) L'') : 0 < psiTC K L' :=
  lt_of_lt_of_le zero_lt_one (one_le_psiGen fun _ hℓ ↦
    wTC_nonneg_of hK hKL (Finset.mem_Icc.1 hℓ).2 hf)
private lemma one_add_mul_fTC_pos_of {K L' : ℕ} (hK : 2 ≤ K) (hKL : K ≤ L')
    (hf : ∀ L'', K - 1 ≤ L'' → 0 ≤ fTC (K - 1) L'') :
    0 < 1 + ((L' : ℝ) - 2) * fTC (K - 1) (L' - 1) := by
  by_cases hL2 : L' = 2
  · subst hL2; norm_num
  · have hcast : (3 : ℝ) ≤ (L' : ℝ) := (by exact_mod_cast (show 3 ≤ L' by omega))
    nlinarith [hf (L' - 1) (by omega)]
private lemma sum_wTC_mul_fTC_of {K L' : ℕ} (hK : 2 ≤ K) (hKL : K ≤ L')
    (hf_nn : ∀ L'', K - 1 ≤ L'' → 0 ≤ fTC (K - 1) L'') (hf_diag : fTC (K - 1) (K - 1) = 0) :
    ∑ ℓ ∈ Finset.Icc 1 (L' - K + 1), wTC K L' ℓ * fTC (K - 1) (L' - ℓ) =
      psiTC K L' - 1 - ((L' : ℝ) - 2) * fTC (K - 1) (L' - 1) := by
  have h := sum_wGen_mul_g_Icc_top (a := aTC) (b := bTC) (g := fTC (K - 1)) hKL
    (fun x ↦ (L' : ℝ) - x - 1) 1 (fun ℓ _ ↦ by dsimp [bTC]; push_cast; ring)
    (fun ℓ _ ↦ by dsimp [aTC]; ring)
    (fun ℓ hℓ ↦ (denom_tc_pos hK hKL (Finset.mem_Icc.1 hℓ).2 hf_nn).ne') hf_diag
  rw [one_mul, Nat.cast_one] at h
  simpa [wTC, psiTC, show (L' : ℝ) - 1 - 1 = (L' : ℝ) - 2 by ring] using h
private lemma fTC_props :
    ∀ K, 1 ≤ K →
      (∀ L', K ≤ L' → 0 ≤ fTC K L') ∧ (∀ L', K ≤ L' → fTC K L' ≤ 1) ∧ fTC K K = 0
  | 0, hK => False.elim (by omega)
  | 1, _ => ⟨fun L' _ ↦ by rw [fTC_one]; split_ifs <;> norm_num,
      fun L' _ ↦ by rw [fTC_one]; split_ifs <;> norm_num, fTC_one_one⟩
  | K' + 2, _ => by
    obtain ⟨ih_nn, _, ih_diag⟩ := fTC_props (K' + 1) (by omega)
    have ih' : ∀ L'', (K' + 2) - 1 ≤ L'' → 0 ≤ fTC ((K' + 2) - 1) L'' := by simpa using ih_nn
    refine ⟨fun L' hKL ↦ ?_, fun L' hKL ↦ ?_, ?_⟩
    · have htele := sum_wTC_mul_fTC_of (by omega : 2 ≤ K' + 2) hKL ih' (by simpa using ih_diag)
      have hpos : 0 ≤ ∑ ℓ ∈ Finset.Icc 1 (L' - (K' + 2) + 1),
          wTC (K' + 2) L' ℓ * fTC ((K' + 2) - 1) (L' - ℓ) := Finset.sum_nonneg fun ℓ hℓ ↦ by
        have hℓ2 := (Finset.mem_Icc.1 hℓ).2
        exact mul_nonneg (wTC_nonneg_of (by omega) hKL hℓ2 ih') (ih' _ (by omega))
      rw [show (K' + 2) - 1 = K' + 1 by omega] at htele hpos
      have hle : 1 + ((L' : ℝ) - 2) * fTC (K' + 1) (L' - 1) ≤ psiTC (K' + 2) L' := by linarith
      rw [fTC_succ_succ]; linarith [(div_le_one (psiTC_pos_of (by omega) hKL ih')).2 hle]
    · have hnum := one_add_mul_fTC_pos_of (by omega : 2 ≤ K' + 2) hKL ih'
      rw [show (K' + 2) - 1 = K' + 1 by omega] at hnum
      rw [fTC_succ_succ]; linarith [div_pos hnum (psiTC_pos_of (by omega) hKL ih')]
    · rw [fTC_succ_succ, psiTC_diag, show (K' + 2) - 1 = K' + 1 by omega, ih_diag]; norm_num
lemma fTC_nonneg {K L' : ℕ} (hK : 1 ≤ K) (hKL : K ≤ L') :
    0 ≤ fTC K L' := (fTC_props K hK).1 L' hKL
lemma fTC_le_one {K L' : ℕ} (hK : 1 ≤ K) (hKL : K ≤ L') :
    fTC K L' ≤ 1 := (fTC_props K hK).2.1 L' hKL
lemma fTC_diag {K : ℕ} (hK : 1 ≤ K) : fTC K K = 0 := (fTC_props K hK).2.2
lemma wTC_nonneg {K L' ℓ : ℕ} (hK : 2 ≤ K) (hKL : K ≤ L') (hℓ2 : ℓ ≤ L' - K + 1) :
    0 ≤ wTC K L' ℓ :=
  wTC_nonneg_of hK hKL hℓ2 (fun _ h ↦ fTC_nonneg (by omega) h)
lemma one_le_psiTC {K L' : ℕ} (hK : 2 ≤ K) (hKL : K ≤ L') : 1 ≤ psiTC K L' :=
  one_le_psiGen fun _ hℓ ↦ wTC_nonneg hK hKL (Finset.mem_Icc.1 hℓ).2
lemma psiTC_pos {K L' : ℕ} (hK : 2 ≤ K) (hKL : K ≤ L') : 0 < psiTC K L' :=
  psiTC_pos_of hK hKL (fun _ h ↦ fTC_nonneg (by omega) h)
lemma one_add_mul_fTC_pos {K L' : ℕ} (hK : 2 ≤ K) (hKL : K ≤ L') :
    0 < 1 + ((L' : ℝ) - 2) * fTC (K - 1) (L' - 1) :=
  one_add_mul_fTC_pos_of hK hKL (fun _ h ↦ fTC_nonneg (by omega) h)
lemma fTC_lt_one {K L' : ℕ} (hK : 2 ≤ K) (hKL : K ≤ L') : fTC K L' < 1 := by
  rw [show fTC K L' = 1 - (1 + ((L' : ℝ) - 2) * fTC (K - 1) (L' - 1)) / psiTC K L' by
    conv_lhs => rw [show K = (K - 2) + 2 by omega, fTC_succ_succ]
    simp only [show (K - 2) + 1 = K - 1 by omega, show (K - 2) + 2 = K by omega]]
  linarith [div_pos (one_add_mul_fTC_pos hK hKL) (psiTC_pos hK hKL)]

/-- Telescoping step identity for TC weights and binomial coefficients. -/
theorem wTC_telescope_step {K L' ℓ : ℕ} (hK : 2 ≤ K) (hKL : K ≤ L') (hℓ1 : 1 ≤ ℓ)
    (hℓ2 : ℓ ≤ L' - K) :
    wTC K L' ℓ * (((ℓ + 1 : ℕ) : ℝ) * fTC (K - 1) (L' - ℓ) / (Nat.choose L' ℓ : ℝ)) =
      wTC K L' (ℓ + 1) *
        ((1 + ((L' : ℝ) - (ℓ + 1) - 1) * fTC (K - 1) (L' - (ℓ + 1))) /
          (Nat.choose L' (ℓ + 1) : ℝ)) := by
  have hden := (denom_tc_pos hK hKL hℓ2 (fun L'' hL'' ↦ fTC_nonneg (by omega) hL'')).ne'
  have hc1 : (Nat.choose L' ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  have hc2 : (Nat.choose L' (ℓ + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  have hbinomR : (Nat.choose L' (ℓ + 1) : ℝ) * ((ℓ + 1 : ℕ) : ℝ) =
      (Nat.choose L' ℓ : ℝ) * ((L' : ℝ) - ℓ) := by
    have hcast : ((Nat.choose L' (ℓ + 1) * (ℓ + 1) : ℕ) : ℝ) =
        ((Nat.choose L' ℓ * (L' - ℓ) : ℕ) : ℝ) := congrArg Nat.cast (Nat.choose_succ_right_eq L' ℓ)
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at hcast
  rw [wTC_succ_index K L' ℓ hℓ1, show L' - (ℓ + 1) = L' - ℓ - 1 by omega,
    show (L' : ℝ) - (ℓ + 1) - 1 = (L' : ℝ) - ℓ - 2 by ring]
  field_simp [hden, hc1, hc2]; linear_combination wTC K L' ℓ * fTC (K - 1) (L' - ℓ) * hbinomR

/-- Telescoping evaluation of `∑ ℓ, w_ℓ^tc(K, L') f_tc(K - 1, L' - ℓ)`. -/
theorem sum_wTC_mul_fTC {K L' : ℕ} (hK : 2 ≤ K) (hKL : K ≤ L') :
    ∑ ℓ ∈ Finset.Icc 1 (L' - K + 1), wTC K L' ℓ * fTC (K - 1) (L' - ℓ) =
      psiTC K L' - 1 - ((L' : ℝ) - 2) * fTC (K - 1) (L' - 1) :=
  sum_wTC_mul_fTC_of hK hKL (fun _ h ↦ fTC_nonneg (by omega) h) (fTC_diag (by omega))
lemma one_add_mul_fTC_le_psiTC {K L' : ℕ} (hK : 2 ≤ K) (hKL : K ≤ L') :
    1 + ((L' : ℝ) - 2) * fTC (K - 1) (L' - 1) ≤ psiTC K L' := by
  have htele := sum_wTC_mul_fTC hK hKL
  have hnn : 0 ≤ ∑ ℓ ∈ Finset.Icc 1 (L' - K + 1), wTC K L' ℓ * fTC (K - 1) (L' - ℓ) :=
    Finset.sum_nonneg fun ℓ hℓ ↦
      mul_nonneg (wTC_nonneg hK hKL (Finset.mem_Icc.1 hℓ).2)
        (fTC_nonneg (by omega) (by have := (Finset.mem_Icc.1 hℓ).2; omega))
  linarith

/-- Telescoping evaluation of the single-variable entropy coefficient for TC. -/
theorem sum_wTC_mul_div_sub_alpha {K L' : ℕ} (hK : 2 ≤ K) (hKL : K ≤ L') :
    ∑ ℓ ∈ Finset.Icc 1 (L' - K + 1), wTC K L' ℓ * ((ℓ : ℝ) / L') -
        wTC K L' 1 * ((1 + ((L' : ℝ) - 2) * fTC (K - 1) (L' - 1)) / L') =
      psiTC K L' - (1 + ((L' : ℝ) - 2) * fTC (K - 1) (L' - 1)) := by
  have hL'_ne : (L' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hsum := sum_wGen_mul_a (a := aTC) (b := bTC) (g := fTC (K - 1)) hKL
    (fun x ↦ (L' : ℝ) - x - 1) (fun ℓ _ ↦ by dsimp [bTC]; push_cast; ring)
    (fun ℓ _ ↦ by dsimp [aTC]; push_cast; ring)
    (fun ℓ hℓ ↦ (denom_tc_pos hK hKL (Finset.mem_Icc.1 hℓ).2
      (fun L'' hL'' ↦ fTC_nonneg (by omega) hL'')).ne') (fTC_diag (by omega))
  change ∑ ℓ ∈ Finset.Icc 1 (L' - K + 1), wTC K L' ℓ * aTC L' ℓ =
    ((L' : ℝ) - (1 : ℕ)) * (1 + ((L' : ℝ) - (1 : ℕ) - 1) * fTC (K - 1) (L' - 1)) at hsum
  rw [Nat.cast_one] at hsum; rw [show ∑ ℓ ∈ Finset.Icc 1 (L' - K + 1), wTC K L' ℓ * ((ℓ : ℝ) / L') =
    psiTC K L' - (L' : ℝ)⁻¹ * ∑ ℓ ∈ Finset.Icc 1 (L' - K + 1), wTC K L' ℓ * aTC L' ℓ by
      rw [psiTC_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; dsimp [aTC]; field_simp [hL'_ne]; ring,
    hsum, wTC_one]; field_simp [hL'_ne]; ring

/-- Recurrence relating `Ψ_tc(K, L')` to `Ψ_tc(K, L' - 1)`. -/
theorem psiTC_recurrence {K L' : ℕ} (hK : 3 ≤ K) (hKL : K < L') :
    psiTC K L' - 1 =
      (((L' : ℝ) - 1) * fTC (K - 1) (L' - 1)) /
        (1 + ((L' : ℝ) - 3) * fTC (K - 1) (L' - 2)) * psiTC K (L' - 1) := by
  have h := psiGen_recurrence (a := aTC) (b := bTC) (g := fTC (K - 1)) hK hKL
    (fun j ↦ by dsimp [aTC]; rw [Nat.cast_sub (by omega)]; push_cast; ring)
    (fun j ↦ by dsimp [bTC]; rw [Nat.cast_sub (by omega)]; push_cast; ring)
  change psiTC K L' - 1 = (((L' : ℝ) - (1 : ℕ)) * fTC (K - 1) (L' - 1)) /
    (1 + ((L' : ℝ) - (1 : ℕ) - 2) * fTC (K - 1) (L' - 2)) * psiTC K (L' - 1) at h
  rw [Nat.cast_one] at h; convert h using 4; ring

/-- TC-adaptive randomized unmasking schedule `π_tc(K, I)`. -/
def tcSchedule (L K : ℕ) (I : Finset (Fin L)) (hK : 1 ≤ K) (hKI : K ≤ I.card) :
    PMF (List (Finset (Fin L))) :=
  recursiveSchedule L wTC
    (fun _ _ _ hK' hKL' _ _ hℓ2 ↦ wTC_nonneg hK' hKL' hℓ2)
    (fun _ _ hK' hKL' _ ↦ psiTC_pos hK' hKL') K I hK hKI
lemma tcSchedule_def (L K : ℕ) (I : Finset (Fin L)) (hK : 1 ≤ K) (hKI : K ≤ I.card) :
    tcSchedule L K I hK hKI =
      recursiveSchedule L wTC
        (fun _ _ _ hK' hKL' _ _ hℓ2 ↦ wTC_nonneg hK' hKL' hℓ2)
        (fun _ _ hK' hKL' _ ↦ psiTC_pos hK' hKL') K I hK hKI := rfl
private lemma psiTC_ratio_le_harmonic_bound_two {L' : ℕ} (hKL : 2 ≤ L') :
    psiTC 2 L' / (1 + ((L' : ℝ) - 2) * fTC (2 - 1) (L' - 1)) ≤
      ((2 : ℝ) + (harmonic (L' - 2 + 1) : ℝ) - 2) / ((2 : ℝ) - 1) := by
  have hL2 : (2 : ℝ) ≤ L' := (by exact_mod_cast hKL)
  have hw2 : ∀ ℓ ∈ Finset.Icc 1 (L' - 1), wTC 2 L' ℓ = ((L' : ℝ) - 1) / ((L' : ℝ) - ℓ) :=
    fun ℓ hℓ ↦ by
      have hℓ_le := (Finset.mem_Icc.1 hℓ).2
      simpa [wTC, aTC] using wGen_eq_ratio_of_step (a := aTC) (b := bTC) (g := fTC 1) (L' := L')
        (Finset.mem_Icc.1 hℓ).1
        (fun m _ hm2 ↦ by
          dsimp [aTC]; have : (m : ℝ) < (L' : ℝ) := by exact_mod_cast (by omega : m < L')
          linarith)
        (fun m _ hm2 ↦ by
          dsimp [aTC, bTC]; rw [fTC_one_of_two_le (by omega : 2 ≤ L' - m)]
          have hden : 1 + ((L' : ℝ) - m - 2) * fTC 1 (L' - m - 1) = (L' : ℝ) - m - 1 := by
            by_cases hlast : L' - m - 1 = 1
            · rw [hlast, fTC_one_one]; have hEq : L' = m + 2 := (by omega)
              subst hEq; push_cast; ring
            · rw [fTC_one_of_two_le (by omega), mul_one]; ring
          rw [hden]; push_cast; ring)
  have hpsi2 : psiTC 2 L' = ((L' : ℝ) - 1) * (harmonic (L' - 1) : ℝ) := by
    rw [psiTC_def, show L' - 2 + 1 = L' - 1 by omega, Finset.sum_congr rfl hw2]
    simp_rw [div_eq_mul_inv]; rw [← Finset.mul_sum]; congr 1
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]; simp only [Rat.cast_inv, Rat.cast_natCast]; symm
    refine Finset.sum_bij (fun j _ ↦ L' - j) (fun j hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun ℓ hℓ ↦ ⟨L' - ℓ, Finset.mem_Icc.2 ⟨by have := (Finset.mem_Icc.1 hℓ).2; omega,
        by have := (Finset.mem_Icc.1 hℓ).1; omega⟩, by have := (Finset.mem_Icc.1 hℓ).2; omega⟩)
      (fun j hj ↦ by
        rw [Nat.cast_sub (by have := (Finset.mem_Icc.1 hj).2; omega : j ≤ L'), sub_sub_cancel])
  have hden2 : 1 + ((L' : ℝ) - 2) * fTC (2 - 1) (L' - 1) = (L' : ℝ) - 1 := by
    simp only [Nat.reduceSubDiff]; by_cases hL_eq : L' = 2
    · subst hL_eq; norm_num
    · rw [fTC_one_of_two_le (by omega), mul_one]; ring
  rw [hpsi2, hden2, show L' - 2 + 1 = L' - 1 by omega,
    mul_div_cancel_left₀ _ (show (L' : ℝ) - 1 ≠ 0 by linarith)]; norm_num
private lemma tc_step_alg {K L' H₀ H₁ f : ℝ} (hK : 3 ≤ K) (hLK : 1 ≤ L' - K) (hH₁ : 1 ≤ H₁)
    (hf_nn : 0 ≤ f) (hf_le : f ≤ (H₁ - 1) / (K + H₁ - 3)) (hH : H₁ = H₀ + (L' - K + 1)⁻¹) :
    (1 + ((L' - 1) * f) * ((K + H₀ - 2) / (K - 1))) / (1 + (L' - 2) * f) ≤
      (K + H₁ - 2) / (K - 1) := by
  have h1 : (K - 3 + H₁) * f ≤ H₁ - 1 := by
    have h := (le_div_iff₀' (by linarith : 0 < K + H₁ - 3)).1 hf_le; linarith
  have h2 : 0 ≤ (K - 2) / (L' - K + 1) * f :=
    mul_nonneg (div_nonneg (by linarith) (by linarith)) hf_nn
  have hid : (1 + (L' - 2) * f) * (K + H₁ - 2) -
      (1 + ((L' - 1) * f) * ((K + H₀ - 2) / (K - 1))) * (K - 1) =
      (H₁ - 1) - (K - 3 + H₁) * f + (K - 2) / (L' - K + 1) * f := by
    rw [hH]; field_simp [show L' - K + 1 ≠ 0 by linarith, show K - 1 ≠ 0 by linarith]; ring
  rw [div_le_div_iff₀ (by nlinarith) (by linarith)]; linarith
private lemma psiTC_ratio_le_harmonic_bound_step {K L' : ℕ} (hK3 : 3 ≤ K) (hKL : K < L')
    (ih1 : psiTC K (L' - 1) / (1 + (((L' - 1 : ℕ) : ℝ) - 2) * fTC (K - 1) ((L' - 1) - 1)) ≤
      ((K : ℝ) + (harmonic ((L' - 1) - K + 1) : ℝ) - 2) / ((K : ℝ) - 1))
    (ih2 : psiTC (K - 1) (L' - 1) /
      (1 + (((L' - 1 : ℕ) : ℝ) - 2) * fTC ((K - 1) - 1) ((L' - 1) - 1)) ≤
      (((K - 1 : ℕ) : ℝ) + (harmonic ((L' - 1) - (K - 1) + 1) : ℝ) - 2) /
        (((K - 1 : ℕ) : ℝ) - 1)) :
    psiTC K L' / (1 + ((L' : ℝ) - 2) * fTC (K - 1) (L' - 1)) ≤
      ((K : ℝ) + (harmonic (L' - K + 1) : ℝ) - 2) / ((K : ℝ) - 1) := by
  have hden_eq : 1 + (((L' - 1 : ℕ) : ℝ) - 2) * fTC (K - 1) ((L' - 1) - 1) =
      1 + ((L' : ℝ) - 3) * fTC (K - 1) (L' - 2) := by
    rw [Nat.cast_sub (by omega : 1 ≤ L'), Nat.cast_one, show (L' - 1) - 1 = L' - 2 by omega]; ring
  have hden_prev : 0 < 1 + ((L' : ℝ) - 3) * fTC (K - 1) (L' - 2) :=
    hden_eq ▸ one_add_mul_fTC_pos (by omega) (by omega : K ≤ L' - 1)
  have hpsi_prev_le : psiTC K (L' - 1) ≤ (1 + ((L' : ℝ) - 3) * fTC (K - 1) (L' - 2)) *
      (((K : ℝ) + (harmonic (L' - K) : ℝ) - 2) / ((K : ℝ) - 1)) := by
    rw [hden_eq, show (L' - 1) - K + 1 = L' - K by omega] at ih1
    rw [mul_comm]; exact (div_le_iff₀ hden_prev).1 ih1
  have hrec := psiTC_recurrence hK3 hKL
  have hpsi_le : psiTC K L' ≤ 1 + (((L' : ℝ) - 1) * fTC (K - 1) (L' - 1)) *
      (((K : ℝ) + (harmonic (L' - K) : ℝ) - 2) / ((K : ℝ) - 1)) := by
    have h3 : (3 : ℝ) ≤ L' := (by exact_mod_cast (show 3 ≤ L' by omega))
    have hmul := mul_le_mul_of_nonneg_left hpsi_prev_le
      (div_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ (L' : ℝ) - 1)
        (fTC_nonneg (K := K - 1) (L' := L' - 1) (by omega) (by omega))) hden_prev.le)
    rw [← mul_assoc, div_mul_cancel₀ _ hden_prev.ne'] at hmul; linarith
  have hf_prev_le : fTC (K - 1) (L' - 1) ≤
      ((harmonic (L' - K + 1) : ℝ) - 1) / ((K : ℝ) + (harmonic (L' - K + 1) : ℝ) - 3) := by
    have hK3R : (3 : ℝ) ≤ K := by exact_mod_cast hK3
    rw [show (L' - 1) - (K - 1) + 1 = L' - K + 1 by omega,
      Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one] at ih2
    rw [show fTC (K - 1) (L' - 1) =
        1 - (1 + (((L' - 1 : ℕ) : ℝ) - 2) * fTC ((K - 1) - 1) ((L' - 1) - 1)) /
          psiTC (K - 1) (L' - 1) by
      conv_lhs => rw [show K - 1 = (K - 3) + 2 by omega, fTC_succ_succ]
      simp only [show (K - 3) + 1 = (K - 1) - 1 by omega, show (K - 3) + 2 = K - 1 by omega]]
    have hstep := one_sub_div_le_of_le_div
      (one_add_mul_fTC_pos (K := K - 1) (L' := L' - 1) (by omega) (by omega))
      (psiTC_pos (K := K - 1) (L' := L' - 1) (by omega) (by omega))
      (by linarith [one_le_harmonic_of_pos (n := L' - K + 1) (by omega)] :
        0 < ((K : ℝ) - 1) + (harmonic (L' - K + 1) : ℝ) - 2) ih2
    exact hstep.trans_eq (by congr 1 <;> ring)
  have hLK_ge1 : (1 : ℝ) ≤ (L' : ℝ) - K := by
    have hcast : ((K + 1 : ℕ) : ℝ) ≤ L' := (by exact_mod_cast (show K + 1 ≤ L' by omega))
    push_cast at hcast; linarith
  exact ((div_le_div_iff_of_pos_right (one_add_mul_fTC_pos (by omega) hKL.le)).2 hpsi_le).trans
    (tc_step_alg (by exact_mod_cast hK3) hLK_ge1 (one_le_harmonic_of_pos (by omega))
      (fTC_nonneg (by omega) (by omega)) hf_prev_le (by
        rw [show L' - K + 1 = (L' - K) + 1 by omega, harmonic_succ, Rat.cast_add, Rat.cast_inv,
          Rat.cast_natCast, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]))
private lemma psiTC_ratio_le_harmonic_bound :
    ∀ N K L', K + L' = N → 2 ≤ K → K ≤ L' →
      psiTC K L' / (1 + ((L' : ℝ) - 2) * fTC (K - 1) (L' - 1)) ≤
        ((K : ℝ) + (harmonic (L' - K + 1) : ℝ) - 2) / ((K : ℝ) - 1) := by
  intro N; induction N using Nat.strong_induction_on with | ind N ih =>
    intro K L' hN hK hKL; by_cases hK2 : K = 2
    · subst hK2; exact psiTC_ratio_le_harmonic_bound_two hKL
    · by_cases hKL_eq : K = L'
      · subst hKL_eq; have hK2' : (2 : ℝ) ≤ K := by exact_mod_cast hK
        rw [psiTC_diag, fTC_diag (by omega), mul_zero, add_zero, div_one, Nat.sub_self, zero_add,
          show harmonic 1 = 1 by rw [harmonic_succ, harmonic_zero]; norm_num, Rat.cast_one,
          show (K : ℝ) + 1 - 2 = (K : ℝ) - 1 by ring, div_self (show (K : ℝ) - 1 ≠ 0 by linarith)]
      · exact psiTC_ratio_le_harmonic_bound_step (by omega) (by omega)
          (ih (K + (L' - 1)) (by omega) K (L' - 1) (by omega) hK (by omega))
          (ih ((K - 1) + (L' - 1)) (by omega) (K - 1) (L' - 1) (by omega) (by omega) (by omega))

/-- Harmonic-number upper bound on `f_tc(K, L')`. -/
theorem fTC_le_harmonic_bound {K L' : ℕ} (hK : 2 ≤ K) (hKL : K ≤ L') :
    fTC K L' ≤ ((harmonic (L' - K + 1) : ℝ) - 1) / ((K : ℝ) + (harmonic (L' - K + 1) : ℝ) - 2) := by
  have hK_ge2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hf_eq : fTC K L' = 1 - (1 + ((L' : ℝ) - 2) * fTC (K - 1) (L' - 1)) / psiTC K L' := by
    conv_lhs => rw [show K = (K - 2) + 2 by omega, fTC_succ_succ]
    simp only [show (K - 2) + 1 = K - 1 by omega, show (K - 2) + 2 = K by omega]
  rw [hf_eq]; have hstep := one_sub_div_le_of_le_div
    (one_add_mul_fTC_pos hK hKL) (psiTC_pos hK hKL)
    (by linarith [one_le_harmonic_of_pos (n := L' - K + 1) (by omega)])
    (psiTC_ratio_le_harmonic_bound (K + L') K L' rfl hK hKL)
  convert hstep using 2; ring

/-- Logarithmic upper bound `f_tc(K, L) ≤ log L / K` for `2 ≤ K` and `K + 7 ≤ L`. -/
theorem fTC_le_log_div {K L : ℕ} (hK : 2 ≤ K) (hKL : K + 7 ≤ L) : fTC K L ≤ Real.log L / K := by
  have hbase := fTC_le_harmonic_bound hK (by omega : K ≤ L); set n := L - K + 1
  have hmono : ∀ m : ℕ, 2 ≤ m → (3 / 2 : ℚ) ≤ harmonic m := fun m hm ↦ by
    induction m with | zero => omega | succ p ih =>
      by_cases hp : p = 1
      · subst hp; rw [harmonic_succ, harmonic_succ, harmonic_zero]; norm_num
      · rw [harmonic_succ]; linarith [ih (by omega), (by positivity : (0 : ℚ) ≤ (↑(p + 1))⁻¹)]
  have hH_ge : (3 / 2 : ℝ) ≤ (harmonic n : ℝ) := by
    simpa using (Rat.cast_le (K := ℝ)).2 (hmono n (by omega))
  have hH_le : (harmonic n : ℝ) - 1 ≤ Real.log n := by linarith [harmonic_le_one_add_log n]
  have hlog8 : 2 ≤ Real.log 8 := by
    rw [Real.le_log_iff_exp_le (by norm_num), show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hlog_ge2 : 2 ≤ Real.log n :=
    hlog8.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 8 ≤ n)))
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
  refine hbase.trans (le_trans (b := Real.log n / ((K : ℝ) + Real.log n - 2))
    (by rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith)
    (le_trans (div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith))
      (div_le_div_of_nonneg_right
        (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : n ≤ L))) (by positivity))))

end TCScheme

end Papers.arxiv_2602_20126
