module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuo Ye, Yuling Li, Zhaojun Lan, Gennian Ge,
   "Bounds and Constructions of Codes for Ordered Composite DNA Sequences", arXiv:2602.16406
   (v1), https://arxiv.org/abs/2602.16406. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_16406.SubTuplePacking

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Upper Bounds on Substitution-Correcting Codes

Formalization of the second half of Section 4.1 of *Bounds and Constructions of Codes for Ordered
Composite DNA Sequences* (`arXiv:2602.16406v1`): general asymptotic upper bounds on
$A_{q,k}^S(n; (e_1, \dots, e_k))$ and $A_{q,k}^S(n; e)$ for $1 \le m \le q$ (`Theorem 4.2`,
`Theorem 4.3`, `Corollary 4.1`) and for $m > q$ (`Subsection 4.1.1`).

## Main declarations

* `maxSubCodeCard_asymptotic_general`: general asymptotic upper bound for $1 \le m \le q$
  (`Theorem 4.2`).
* `maxSubCodeCard_asymptotic_adjLast`, `maxSubCodeCard_asymptotic_singleChannel`,
  `maxSubCodeCard_asymptotic_twoAdj`: sharpened asymptotic bounds for $l_m - l_{m-1} = 1$, $m = 1$,
  and $m = 2$ with $l_2 - l_1 = 1$ (`Theorem 4.3`).
* `maxTotalSubCodeCard_asymptotic_even`: asymptotic bound on $A_{q,k}^S(n; e)$ for even $e > 0$
  (`Corollary 4.1`).
* `sum_card_singleCoordPerturbs`, `maxSubCodeCard_asymptotic_gt_q`: exact single-coordinate
  perturbation sum identity and asymptotic upper bound for $m > q$ (`Subsection 4.1.1`).

## Source correspondence

* `main.tex`, Section 4.1 (`\label{thm_boundCECC2}`,
  `\label{thm_boundCECC3}`, `\label{cor_evene}`, `\label{subsec_mdyq}`, lines 486–669).

## Formalization notes

None for theorem statements in lines 486–669.
-/

@[expose] public section

namespace Papers.arxiv_2602_16406

open Finset

/-! ### 1. Canonical block symbol families for $m \le q$ -/

section BlockFamilies

private noncomputable def blockSymbol {q k m : ℕ} (hq : 1 ≤ q) (B : Finset (Fin q))
    (hB : B.card = m) (l : Fin m ↪o Fin k) : OrderedLetter q k :=
  let b : Fin m ↪o Fin q := B.orderEmbOfFin hB
  let S (t : Fin k) : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ t ≤ l j
  ⟨fun t ↦ if h : (S t).Nonempty then b ((S t).min' h) else ⟨q - 1, by omega⟩,
   fun t₁ t₂ ht ↦ by
    dsimp only
    split_ifs with h₁ h₂ h₂'
    · refine b.monotone (Finset.min'_le _ _ ?_)
      have hm := Finset.min'_mem (S t₂) h₂
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.trans (Finset.mem_filter.mp hm).2⟩
    · exact Fin.le_def.mpr (by dsimp; have := (b ((S t₁).min' h₁)).isLt; omega)
    · exact absurd (let ⟨j, hj⟩ := h₂'; ⟨j, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ht.trans (Finset.mem_filter.mp hj).2⟩⟩) h₁
    · exact le_rfl⟩

private lemma blockSymbol_apply_emb {q k m : ℕ} (hq : 1 ≤ q) (B : Finset (Fin q))
    (hB : B.card = m) (l : Fin m ↪o Fin k) (j : Fin m) :
    (blockSymbol hq B hB l).vec (l j) = B.orderEmbOfFin hB j := by
  dsimp only [blockSymbol]
  split_ifs with h
  · refine congrArg (B.orderEmbOfFin hB) (le_antisymm
      (Finset.min'_le (Finset.univ.filter fun j' : Fin m ↦ l j ≤ l j') j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩))
      (Finset.le_min' _ _ _ fun j' hj' ↦ l.le_iff_le.mp (Finset.mem_filter.mp hj').2))
  · exact absurd ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩ h

private lemma blockSymbol_injective {q k m : ℕ} (hq : 1 ≤ q) {B₁ B₂ : Finset (Fin q)}
    (h₁ : B₁.card = m) (h₂ : B₂.card = m) (l : Fin m ↪o Fin k)
    (heq : blockSymbol hq B₁ h₁ l = blockSymbol hq B₂ h₂ l) : B₁ = B₂ := by
  have himg : ∀ (B : Finset (Fin q)) (hB : B.card = m),
      Finset.univ.image (B.orderEmbOfFin hB) = B := fun B hB ↦
    Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr fun j _ ↦ Finset.orderEmbOfFin_mem B hB j)
      (by rw [Finset.card_image_of_injective _ (B.orderEmbOfFin hB).injective,
        Finset.card_univ, Fintype.card_fin, hB])
  rw [← himg B₁ h₁, ← himg B₂ h₂]
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨j, rfl⟩
  · refine ⟨j, ?_⟩
    have hvec := congrFun (congrArg OrderedLetter.vec heq) (l j)
    simpa [blockSymbol_apply_emb] using hvec.symm
  · refine ⟨j, ?_⟩
    have hvec := congrFun (congrArg OrderedLetter.vec heq) (l j)
    simpa [blockSymbol_apply_emb] using hvec

private noncomputable def blockFamily {q k m : ℕ} (hq : 1 ≤ q) (l : Fin m ↪o Fin k) :
    Finset (OrderedLetter q k) := by
  classical
  exact ((Finset.univ : Finset (Fin q)).powersetCard m).attach.image fun B ↦
    blockSymbol hq B.1 (Finset.mem_powersetCard.mp B.2).2 l

private lemma mem_blockFamily_iff {q k m : ℕ} (hq : 1 ≤ q) (l : Fin m ↪o Fin k)
    {σ : OrderedLetter q k} :
    σ ∈ blockFamily hq l ↔ ∃ (B : Finset (Fin q)) (hB : B.card = m), σ = blockSymbol hq B hB l := by
  classical
  simp only [blockFamily, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · rintro ⟨B, hB, rfl⟩; exact ⟨B, hB, rfl⟩
  · rintro ⟨B, hB, rfl⟩; exact ⟨B, hB, rfl⟩

private lemma card_blockFamily {q k m : ℕ} (hq : 1 ≤ q) (l : Fin m ↪o Fin k) :
    (blockFamily hq l).card = q.choose m := by
  classical
  rw [blockFamily, Finset.card_image_of_injective _ (fun B₁ B₂ h ↦ Subtype.ext
    (blockSymbol_injective hq _ _ l h)), Finset.card_attach, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

private lemma blockSymbol_succ_val {q k m : ℕ} (hq : 1 ≤ q) (B : Finset (Fin q))
    (hB : B.card = m) (l : Fin m ↪o Fin k) {u : Fin m} (hu : u.val + 1 < m) :
    letterSuccVal q k (blockSymbol hq B hB l) (l u) =
      ((B.orderEmbOfFin hB) ⟨u.val + 1, hu⟩).val := by
  have hlt_l : l u < l ⟨u.val + 1, hu⟩ := l.strictMono (Fin.lt_def.mpr (by dsimp; omega))
  have hi : (l u).val + 1 < k := lt_of_le_of_lt hlt_l (l ⟨u.val + 1, hu⟩).isLt
  simp only [letterSuccVal_def, hi, ↓reduceDIte]
  have hle_l : (⟨(l u).val + 1, hi⟩ : Fin k) ≤ l ⟨u.val + 1, hu⟩ :=
    Fin.le_def.mpr (Nat.succ_le_of_lt hlt_l)
  dsimp only [blockSymbol]
  split_ifs with h
  · refine congrArg Fin.val (congrArg (B.orderEmbOfFin hB) ?_)
    refine le_antisymm
      (Finset.min'_le _ (⟨u.val + 1, hu⟩ : Fin m)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle_l⟩))
      (Finset.le_min' _ _ _ fun j hj ↦ ?_)
    have hj_le : (l u).val + 1 ≤ (l j).val := (Finset.mem_filter.mp hj).2
    have hlt_u : u < j := l.lt_iff_lt.mp (Fin.lt_def.mpr (by omega))
    exact Fin.le_def.mpr (by dsimp; exact hlt_u)
  · exact absurd ⟨⟨u.val + 1, hu⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle_l⟩⟩ h

private lemma blockSymbol_succ_val_last {q k m : ℕ} (hq : 1 ≤ q) (B : Finset (Fin q))
    (hB : B.card = m) (l : Fin m ↪o Fin k) (hm1 : 1 ≤ m) :
    letterSuccVal q k (blockSymbol hq B hB l) (l ⟨m - 1, by omega⟩) = q - 1 := by
  rw [letterSuccVal_def]
  split_ifs with hi
  · dsimp [blockSymbol]
    have hnot : ¬ (Finset.univ.filter fun j : Fin m ↦
        (⟨(l ⟨m - 1, by omega⟩).val + 1, hi⟩ : Fin k) ≤ l j).Nonempty := by
      rintro ⟨j, hj⟩
      have hle : (l ⟨m - 1, by omega⟩).val + 1 ≤ (l j).val := (Finset.mem_filter.mp hj).2
      have hlt : (⟨m - 1, by omega⟩ : Fin m) < j := l.lt_iff_lt.mp (Fin.lt_def.mpr (by omega))
      have := j.isLt
      change m - 1 < j.val at hlt
      omega
    simp [hnot]
  · rfl

private lemma blockSymbol_pred_val_adj {q k m : ℕ} (hq : 1 ≤ q) (B : Finset (Fin q))
    (hB : B.card = m) (l : Fin m ↪o Fin k) {u : Fin m} (hu0 : 0 < u.val)
    (hadj : (l u).val = (l ⟨u.val - 1, by omega⟩).val + 1) :
    letterPredVal (blockSymbol hq B hB l) (l u) =
      ((B.orderEmbOfFin hB) ⟨u.val - 1, by omega⟩).val := by
  have hne0 : (l u).val ≠ 0 := by omega
  simp only [letterPredVal_def, hne0, ↓reduceDIte]
  have hidx : (⟨(l u).val - 1, by omega⟩ : Fin k) = l ⟨u.val - 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hidx, blockSymbol_apply_emb]

private lemma card_singleCoordPerturbs_blockSymbol_ge_one {q k m : ℕ} (hq : 1 ≤ q)
    (B : Finset (Fin q)) (hB : B.card = m) (l : Fin m ↪o Fin k) {u : Fin m} (hu : u.val + 1 < m) :
    1 ≤ (singleCoordPerturbs q k (blockSymbol hq B hB l) (l u)).card := by
  rw [card_singleCoordPerturbs hq]
  have h1 := letterPredVal_le_val (blockSymbol hq B hB l) (l u)
  rw [blockSymbol_apply_emb] at h1
  have h2 := blockSymbol_succ_val hq B hB l hu
  have h3 : (B.orderEmbOfFin hB u).val < (B.orderEmbOfFin hB ⟨u.val + 1, hu⟩).val :=
    (B.orderEmbOfFin hB).strictMono (Fin.lt_def.mpr (by dsimp; omega))
  omega

private lemma card_singleCoordPerturbs_blockSymbol_ge_two {q k m : ℕ} (hq : 1 ≤ q)
    (B : Finset (Fin q)) (hB : B.card = m) (l : Fin m ↪o Fin k) {u : Fin m} (hu0 : 0 < u.val)
    (hu : u.val + 1 < m) (hadj : (l u).val = (l ⟨u.val - 1, by omega⟩).val + 1) :
    2 ≤ (singleCoordPerturbs q k (blockSymbol hq B hB l) (l u)).card := by
  rw [card_singleCoordPerturbs hq]
  have hp := blockSymbol_pred_val_adj hq B hB l hu0 hadj
  have hs := blockSymbol_succ_val hq B hB l hu
  have h1 : (B.orderEmbOfFin hB ⟨u.val - 1, by omega⟩).val < (B.orderEmbOfFin hB u).val :=
    (B.orderEmbOfFin hB).strictMono (Fin.lt_def.mpr (by dsimp; omega))
  have h2 : (B.orderEmbOfFin hB u).val < (B.orderEmbOfFin hB ⟨u.val + 1, hu⟩).val :=
    (B.orderEmbOfFin hB).strictMono (Fin.lt_def.mpr (by dsimp; omega))
  omega

private lemma card_singleCoordPerturbs_blockSymbol_last_adj {q k m : ℕ} (hq : 1 ≤ q)
    (B : Finset (Fin q)) (hB : B.card = m) (l : Fin m ↪o Fin k) (hm2 : 2 ≤ m)
    (hadj : (l ⟨m - 1, by omega⟩).val = (l ⟨m - 2, by omega⟩).val + 1) :
    1 ≤ (singleCoordPerturbs q k (blockSymbol hq B hB l) (l ⟨m - 1, by omega⟩)).card := by
  rw [card_singleCoordPerturbs hq]
  have heq_idx : (⟨(⟨m - 1, by omega⟩ : Fin m).val - 1, by omega⟩ : Fin m) =
      ⟨m - 2, by omega⟩ := Fin.ext (by dsimp; omega)
  have hadj' : (l ⟨m - 1, by omega⟩).val =
      (l ⟨(⟨m - 1, by omega⟩ : Fin m).val - 1, by omega⟩).val + 1 := by
    rw [heq_idx]; exact hadj
  have hp := blockSymbol_pred_val_adj hq B hB l (by dsimp; omega) hadj'
  rw [heq_idx] at hp
  have hs := blockSymbol_succ_val_last hq B hB l (by omega : 1 ≤ m)
  have h1 : (B.orderEmbOfFin hB ⟨m - 2, by omega⟩).val <
      (B.orderEmbOfFin hB ⟨m - 1, by omega⟩).val :=
    (B.orderEmbOfFin hB).strictMono (Fin.lt_def.mpr (by dsimp; omega))
  have hlt := (B.orderEmbOfFin hB ⟨m - 1, by omega⟩).isLt
  omega

private def auxZeroLastSymbol {q k m : ℕ} (hq : 1 ≤ q) (hm1 : 1 ≤ m)
    (l : Fin m ↪o Fin k) : OrderedLetter q k :=
  ⟨fun t ↦ if t ≤ l ⟨m - 1, by omega⟩ then ⟨0, hq⟩ else ⟨q - 1, by omega⟩,
   fun t₁ t₂ ht ↦ by
    dsimp only
    split_ifs with h₁ h₂ h₂'
    · exact le_rfl
    · exact Fin.le_def.mpr (Nat.zero_le _)
    · exact absurd (ht.trans h₂') h₁
    · exact le_rfl⟩

private lemma card_singleCoordPerturbs_auxZeroLast {q k m : ℕ} (hq : 1 ≤ q) (hm1 : 1 ≤ m)
    (l : Fin m ↪o Fin k) :
    (singleCoordPerturbs q k (auxZeroLastSymbol hq hm1 l) (l ⟨m - 1, by omega⟩)).card = q - 1 := by
  rw [card_singleCoordPerturbs hq]
  have hpred : letterPredVal (auxZeroLastSymbol hq hm1 l) (l ⟨m - 1, by omega⟩) = 0 := by
    rw [letterPredVal_def]
    split_ifs with h0
    · rfl
    · have hle : (⟨(l ⟨m - 1, by omega⟩).val - 1, by omega⟩ : Fin k) ≤ l ⟨m - 1, by omega⟩ :=
        Fin.le_def.mpr (Nat.sub_le _ _)
      simp [auxZeroLastSymbol, hle]
  have hsucc : letterSuccVal q k (auxZeroLastSymbol hq hm1 l) (l ⟨m - 1, by omega⟩) = q - 1 := by
    rw [letterSuccVal_def]
    split_ifs with hi
    · have hnle : ¬ (⟨(l ⟨m - 1, by omega⟩).val + 1, hi⟩ : Fin k) ≤ l ⟨m - 1, by omega⟩ := by
        intro hle
        have h1 : (l ⟨m - 1, by omega⟩).val + 1 ≤ (l ⟨m - 1, by omega⟩).val := hle
        omega
      simp [auxZeroLastSymbol, hnle]
    · rfl
  rw [hpred, hsucc, Nat.sub_zero]

private lemma auxZeroLastSymbol_notMem_blockFamily {q k m : ℕ} (hq : 2 ≤ q) (hm2 : 2 ≤ m)
    (l : Fin m ↪o Fin k) :
    auxZeroLastSymbol (by omega : 1 ≤ q) (by omega : 1 ≤ m) l ∉
      blockFamily (by omega : 1 ≤ q) l := by
  rw [mem_blockFamily_iff]
  rintro ⟨B, hB, heq⟩
  have h0 : (auxZeroLastSymbol (by omega : 1 ≤ q) (by omega : 1 ≤ m) l).vec (l ⟨0, by omega⟩) =
      B.orderEmbOfFin hB ⟨0, by omega⟩ := by
    rw [heq, blockSymbol_apply_emb]
  have hl : (auxZeroLastSymbol (by omega : 1 ≤ q) (by omega : 1 ≤ m) l).vec
      (l ⟨m - 1, by omega⟩) = B.orderEmbOfFin hB ⟨m - 1, by omega⟩ := by
    rw [heq, blockSymbol_apply_emb]
  have hle0 : l ⟨0, by omega⟩ ≤ l ⟨m - 1, by omega⟩ :=
    l.monotone (Fin.le_def.mpr (Nat.zero_le _))
  simp only [auxZeroLastSymbol, hle0, le_rfl, ↓reduceIte] at h0 hl
  have hlt : B.orderEmbOfFin hB ⟨0, by omega⟩ < B.orderEmbOfFin hB ⟨m - 1, by omega⟩ :=
    (B.orderEmbOfFin hB).strictMono (Fin.lt_def.mpr (by dsimp; omega))
  rw [← h0, ← hl] at hlt
  exact lt_irrefl _ hlt

private def singleChannelSymbol {q k : ℕ} (hq : 1 ≤ q) (l₀ : Fin k) (v : Fin q) :
    OrderedLetter q k :=
  ⟨fun t ↦ if t < l₀ then ⟨0, hq⟩ else if t = l₀ then v else ⟨q - 1, by omega⟩,
   fun t₁ t₂ ht ↦ by
    dsimp only
    have hv := v.isLt
    rcases lt_trichotomy t₁ l₀ with h1 | h1 | h1 <;>
      rcases lt_trichotomy t₂ l₀ with h2 | h2 | h2
    · simp only [h1, h2, ↓reduceIte]; exact le_rfl
    · simp only [h1, h2, lt_irrefl, ↓reduceIte]; exact Fin.le_def.mpr (Nat.zero_le _)
    · simp only [h1, h2.not_gt, h2.ne', ↓reduceIte]; exact Fin.le_def.mpr (Nat.zero_le _)
    · exact absurd (lt_of_le_of_lt ht h2) (by rw [h1]; exact lt_irrefl _)
    · simp only [h1, h2, lt_irrefl, ↓reduceIte]; exact le_rfl
    · simp only [h1, lt_irrefl, h2.not_gt, h2.ne', ↓reduceIte]
      exact Fin.le_def.mpr (by dsimp; omega)
    · exact absurd (lt_of_le_of_lt ht h2) h1.not_gt
    · exact absurd (h2 ▸ ht) h1.not_ge
    · simp only [h1.not_gt, h1.ne', h2.not_gt, h2.ne', ↓reduceIte]; exact le_rfl⟩

private lemma singleChannelSymbol_injective {q k : ℕ} (hq : 1 ≤ q) (l₀ : Fin k) :
    Function.Injective (singleChannelSymbol hq l₀) := by
  intro v₁ v₂ heq
  have h := congrFun (congrArg OrderedLetter.vec heq) l₀
  simpa [singleChannelSymbol] using h

private lemma card_singleCoordPerturbs_singleChannel {q k : ℕ} (hq : 1 ≤ q) (l₀ : Fin k)
    (v : Fin q) :
    (singleCoordPerturbs q k (singleChannelSymbol hq l₀ v) l₀).card = q - 1 := by
  rw [card_singleCoordPerturbs hq]
  have hpred : letterPredVal (singleChannelSymbol hq l₀ v) l₀ = 0 := by
    rw [letterPredVal_def]
    split_ifs with h0
    · rfl
    · have hlt : (⟨l₀.val - 1, by omega⟩ : Fin k) < l₀ := Fin.lt_def.mpr (by dsimp; omega)
      simp [singleChannelSymbol, hlt]
  have hsucc : letterSuccVal q k (singleChannelSymbol hq l₀ v) l₀ = q - 1 := by
    rw [letterSuccVal_def]
    split_ifs with hi
    · have hnlt : ¬ (⟨l₀.val + 1, hi⟩ : Fin k) < l₀ := by
        intro hlt; have : l₀.val + 1 < l₀.val := hlt; omega
      have hne : (⟨l₀.val + 1, hi⟩ : Fin k) ≠ l₀ := Fin.ne_of_val_ne (by dsimp; omega)
      simp [singleChannelSymbol, hnlt, hne]
    · rfl
  rw [hpred, hsucc, Nat.sub_zero]

private def twoAdjAuxSymbol₁ {q k : ℕ} (hq : 1 ≤ q) (l : Fin 2 ↪o Fin k) : OrderedLetter q k :=
  ⟨fun t ↦ if t < l 0 then ⟨0, hq⟩ else ⟨q - 1, by omega⟩,
   fun t₁ t₂ ht ↦ by
    dsimp only
    split_ifs with h₁ h₂ h₂'
    · exact le_rfl
    · exact Fin.le_def.mpr (Nat.zero_le _)
    · exact absurd (lt_of_le_of_lt ht h₂') h₁
    · exact le_rfl⟩

private lemma twoAdjAuxSymbol₁_notMem_blockFamily {q k : ℕ} (hq : 2 ≤ q) (l : Fin 2 ↪o Fin k) :
    twoAdjAuxSymbol₁ (by omega : 1 ≤ q) l ∉ blockFamily (by omega : 1 ≤ q) l := by
  rw [mem_blockFamily_iff]
  rintro ⟨B, hB, heq⟩
  have h0 : (twoAdjAuxSymbol₁ (by omega : 1 ≤ q) l).vec (l 0) = B.orderEmbOfFin hB 0 := by
    rw [heq, blockSymbol_apply_emb]
  have h1 : (twoAdjAuxSymbol₁ (by omega : 1 ≤ q) l).vec (l 1) = B.orderEmbOfFin hB 1 := by
    rw [heq, blockSymbol_apply_emb]
  have hnlt : ¬ l 1 < l 0 := not_lt_of_ge (l.monotone (Fin.le_def.mpr (by decide)))
  simp only [twoAdjAuxSymbol₁, lt_irrefl, hnlt, ↓reduceIte] at h0 h1
  have hlt : B.orderEmbOfFin hB 0 < B.orderEmbOfFin hB 1 :=
    (B.orderEmbOfFin hB).strictMono (Fin.lt_def.mpr (by decide))
  rw [← h0, ← h1] at hlt
  exact lt_irrefl _ hlt

private lemma card_singleCoordPerturbs_twoAdjAux₁ {q k : ℕ} (hq : 2 ≤ q) (l : Fin 2 ↪o Fin k)
    (hadj : (l 1).val = (l 0).val + 1) :
    1 ≤ (singleCoordPerturbs q k (twoAdjAuxSymbol₁ (by omega : 1 ≤ q) l) (l 0)).card := by
  rw [card_singleCoordPerturbs (by omega : 1 ≤ q)]
  have hpred : letterPredVal (twoAdjAuxSymbol₁ (by omega : 1 ≤ q) l) (l 0) = 0 := by
    rw [letterPredVal_def]
    split_ifs with h0
    · rfl
    · have hlt : (⟨(l 0).val - 1, by omega⟩ : Fin k) < l 0 := Fin.lt_def.mpr (by dsimp; omega)
      simp [twoAdjAuxSymbol₁, hlt]
  have hi : (l 0).val + 1 < k := hadj ▸ (l 1).isLt
  have hsucc : letterSuccVal q k (twoAdjAuxSymbol₁ (by omega : 1 ≤ q) l) (l 0) = q - 1 := by
    simp only [letterSuccVal_def, hi, ↓reduceDIte]
    have hidx : (⟨(l 0).val + 1, hi⟩ : Fin k) = l 1 := Fin.ext hadj.symm
    have hnlt : ¬ l 1 < l 0 := not_lt_of_ge (l.monotone (Fin.le_def.mpr (by decide)))
    simp [hidx, twoAdjAuxSymbol₁, hnlt]
  rw [hpred, hsucc]
  omega

end BlockFamilies

/-! ### 2. General and sharpened asymptotic bounds for $m \le q$ (Theorems 4.2, 4.3, Cor 4.1) -/

section Theorems42And43AndCor41

/-- Theorem 4.2 (`eq_subuppergeneral`): general asymptotic upper bound on
$A_{q,k}^S(n; (e_1, \dots, e_k))$ when $1 \le m \le q$. -/
theorem maxSubCodeCard_asymptotic_general {q k m : ℕ} (hq : 2 ≤ q) (hm1 : 1 ≤ m) (hmq : m ≤ q)
    {e : Fin k → ℕ} (l : Fin m ↪o Fin k) (he_pos : ∀ u : Fin m, 1 ≤ e (l u)) :
    let eTot : ℕ := ∑ u : Fin m, e (l u)
    let R : Finset (Fin m) := Finset.univ.filter fun u : Fin m ↦
      0 < u.val ∧ u.val + 1 < m ∧
        (l u).val = (l ⟨u.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le u.val 1) u.isLt⟩).val + 1
    let uLast : Fin m := ⟨m - 1, by omega⟩
    ∃ δ : ℕ → ℝ, Filter.Tendsto δ Filter.atTop (nhds 0) ∧
      ∀ᶠ n in Filter.atTop,
        (maxSubCodeCard q k n e : ℝ) ≤
          ((alphabetSize q k : ℝ) ^ (n + eTot) * ∏ u : Fin m, (e (l u) : ℝ) ^ (e (l u))) /
            ((2 : ℝ) ^ R.card * ((q : ℝ) - 1) ^ (e (l uLast)) *
              ((q.choose m : ℝ)) ^ (eTot - e (l uLast)) * (n : ℝ) ^ eTot) * (1 + δ n) := by
  classical
  dsimp only
  let R : Finset (Fin m) := Finset.univ.filter fun u : Fin m ↦
    0 < u.val ∧ u.val + 1 < m ∧
      (l u).val = (l ⟨u.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le u.val 1) u.isLt⟩).val + 1
  let uLast : Fin m := ⟨m - 1, by omega⟩
  let τ := auxZeroLastSymbol (by omega : 1 ≤ q) hm1 l
  let A : Fin m → Finset (OrderedLetter q k) := fun u ↦
    if u.val + 1 < m then blockFamily (by omega : 1 ≤ q) l else {τ}
  let w : Fin m → ℕ := fun u ↦
    if u.val + 1 < m then (if u ∈ R then 2 else 1) else q - 1
  have hA_ne : ∀ u : Fin m, (A u).Nonempty := fun u ↦ by
    dsimp only [A]
    split_ifs with hu
    · exact Finset.card_pos.mp (by rw [card_blockFamily]; exact Nat.choose_pos hmq)
    · exact Finset.singleton_nonempty τ
  have hw_pos : ∀ u : Fin m, 1 ≤ w u := fun u ↦ by
    dsimp only [w]
    split_ifs <;> omega
  have hpert : ∀ u : Fin m, ∀ σ ∈ A u, w u ≤ (singleCoordPerturbs q k σ (l u)).card := by
    intro u σ hσ
    dsimp only [A, w] at hσ ⊢
    split_ifs at hσ ⊢ with hu huR
    · rw [mem_blockFamily_iff] at hσ
      rcases hσ with ⟨B, hB, rfl⟩
      have huR' := (Finset.mem_filter.mp huR).2
      exact card_singleCoordPerturbs_blockSymbol_ge_two (by omega) B hB l huR'.1 hu huR'.2.2
    · rw [mem_blockFamily_iff] at hσ
      rcases hσ with ⟨B, hB, rfl⟩
      exact card_singleCoordPerturbs_blockSymbol_ge_one (by omega) B hB l hu
    · rw [Finset.mem_singleton] at hσ
      subst hσ
      have hu_eq : u = uLast := Fin.ext (by dsimp [uLast]; have := u.isLt; omega)
      rw [hu_eq, card_singleCoordPerturbs_auxZeroLast]
  have hmain := maxSubCodeCard_asymptotic_of_letterFamily hq hm1 l he_pos A hA_ne w hw_pos hpert
  let K_num : ℝ := ∏ u : Fin m, (e (l u) : ℝ) ^ (e (l u))
  let D₂ : ℝ := ∏ u : Fin m, ((A u).card * w u : ℝ) ^ (e (l u))
  let D₁ : ℝ := (2 : ℝ) ^ R.card * ((q : ℝ) - 1) ^ (e (l uLast)) *
    ((q.choose m : ℝ)) ^ ((∑ u : Fin m, e (l u)) - e (l uLast))
  have hQ_nn : (0 : ℝ) ≤ (alphabetSize q k : ℝ) := Nat.cast_nonneg _
  have hK_nn : (0 : ℝ) ≤ K_num :=
    Finset.prod_nonneg fun u _ ↦ pow_nonneg (Nat.cast_nonneg _) _
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hch_pos : (0 : ℝ) < (q.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hmq)
  have hD₁_pos : 0 < D₁ := by dsimp [D₁]; positivity
  have hD_le : D₁ ≤ D₂ := by
    have hsplit_prod := Finset.prod_erase_mul (Finset.univ : Finset (Fin m))
      (fun u ↦ ((A u).card * w u : ℝ) ^ (e (l u))) (Finset.mem_univ uLast)
    have hlast_eq : ((A uLast).card * w uLast : ℝ) ^ (e (l uLast)) =
        ((q : ℝ) - 1) ^ (e (l uLast)) := by
      have hnot : ¬ uLast.val + 1 < m := by dsimp [uLast]; omega
      simp only [A, w, hnot, ↓reduceIte, Finset.card_singleton, Nat.cast_one, one_mul]
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    have hfac_erase : ∀ u ∈ (Finset.univ : Finset (Fin m)).erase uLast,
        ((A u).card * w u : ℝ) ^ (e (l u)) =
          (q.choose m : ℝ) ^ (e (l u)) *
            (if u ∈ R then (2 : ℝ) ^ (e (l u)) else 1) := by
      intro u hu
      have hne : u ≠ uLast := (Finset.mem_erase.mp hu).1
      have hult : u.val + 1 < m := by
        have := u.isLt
        have hne' : u.val ≠ m - 1 := fun hv ↦ hne (Fin.ext hv)
        omega
      simp only [A, w, hult, ↓reduceIte, card_blockFamily]
      by_cases huR : u ∈ R
      · simp [huR, mul_pow]
      · simp [huR]
    have hR_sub : R ⊆ (Finset.univ : Finset (Fin m)).erase uLast := fun u hu ↦ by
      refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_univ u⟩
      have hult := (Finset.mem_filter.mp hu).2.2.1
      rw [heq] at hult
      dsimp [uLast] at hult
      omega
    have hsum_erase : ∑ u ∈ (Finset.univ : Finset (Fin m)).erase uLast, e (l u) =
        (∑ u : Fin m, e (l u)) - e (l uLast) := by
      have hs := Finset.sum_erase_add (Finset.univ : Finset (Fin m))
        (fun u ↦ e (l u)) (Finset.mem_univ uLast)
      omega
    have h2_ge : (2 : ℝ) ^ R.card ≤
        ∏ u ∈ (Finset.univ : Finset (Fin m)).erase uLast,
          if u ∈ R then (2 : ℝ) ^ (e (l u)) else 1 := by
      rw [← Finset.prod_filter (fun u ↦ u ∈ R) (fun u ↦ (2 : ℝ) ^ (e (l u)))]
      have hfilt_eq : (Finset.univ.erase uLast).filter (fun u ↦ u ∈ R) = R := by
        ext u; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hR_sub h, h⟩⟩
      rw [hfilt_eq]
      calc (2 : ℝ) ^ R.card = ∏ _u ∈ R, (2 : ℝ) := by simp
        _ ≤ ∏ u ∈ R, (2 : ℝ) ^ (e (l u)) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun u _ ↦ ?_
            exact le_self_pow₀ (by norm_num) (Nat.ne_of_gt (he_pos u))
    have hD₂_eq : D₂ = (q.choose m : ℝ) ^ ((∑ u : Fin m, e (l u)) - e (l uLast)) *
        (∏ u ∈ (Finset.univ : Finset (Fin m)).erase uLast,
          if u ∈ R then (2 : ℝ) ^ (e (l u)) else 1) *
        ((q : ℝ) - 1) ^ (e (l uLast)) := by
      dsimp only [D₂]
      rw [← hsplit_prod, Finset.prod_congr rfl hfac_erase, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, hsum_erase, hlast_eq]
    rw [hD₂_eq]
    dsimp only [D₁]
    calc (2 : ℝ) ^ R.card * ((q : ℝ) - 1) ^ (e (l uLast)) *
          (q.choose m : ℝ) ^ ((∑ u : Fin m, e (l u)) - e (l uLast))
        = (q.choose m : ℝ) ^ ((∑ u : Fin m, e (l u)) - e (l uLast)) *
            (2 : ℝ) ^ R.card * ((q : ℝ) - 1) ^ (e (l uLast)) := by ring
      _ ≤ (q.choose m : ℝ) ^ ((∑ u : Fin m, e (l u)) - e (l uLast)) *
            (∏ u ∈ (Finset.univ : Finset (Fin m)).erase uLast,
              if u ∈ R then (2 : ℝ) ^ (e (l u)) else 1) *
            ((q : ℝ) - 1) ^ (e (l uLast)) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq1_pos.le _)
          exact mul_le_mul_of_nonneg_left h2_ge (pow_nonneg hch_pos.le _)
  exact asymptotic_le_of_denom_le hQ_nn hK_nn hD₁_pos hD_le hmain

/-- Theorem 4.3(i) (`eq_subupperbound4`): sharpened asymptotic upper bound when $m \ge 2$ and
$l_m - l_{m-1} = 1$. -/
theorem maxSubCodeCard_asymptotic_adjLast {q k m : ℕ} (hq : 2 ≤ q) (hm2 : 2 ≤ m) (hmq : m ≤ q)
    {e : Fin k → ℕ} (l : Fin m ↪o Fin k) (he_pos : ∀ u : Fin m, 1 ≤ e (l u))
    (hadj : (l ⟨m - 1, by omega⟩).val = (l ⟨m - 2, by omega⟩).val + 1) :
    let eTot : ℕ := ∑ u : Fin m, e (l u)
    let R : Finset (Fin m) := Finset.univ.filter fun u : Fin m ↦
      0 < u.val ∧ u.val + 1 < m ∧
        (l u).val = (l ⟨u.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le u.val 1) u.isLt⟩).val + 1
    ∃ δ : ℕ → ℝ, Filter.Tendsto δ Filter.atTop (nhds 0) ∧
      ∀ᶠ n in Filter.atTop,
        (maxSubCodeCard q k n e : ℝ) ≤
          ((alphabetSize q k : ℝ) ^ (n + eTot) * ∏ u : Fin m, (e (l u) : ℝ) ^ (e (l u))) /
            ((2 : ℝ) ^ R.card * ((q.choose m : ℝ) * (n : ℝ)) ^ eTot) * (1 + δ n) := by
  classical
  dsimp only
  let R : Finset (Fin m) := Finset.univ.filter fun u : Fin m ↦
    0 < u.val ∧ u.val + 1 < m ∧
      (l u).val = (l ⟨u.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le u.val 1) u.isLt⟩).val + 1
  let A : Fin m → Finset (OrderedLetter q k) := fun _ ↦ blockFamily (by omega : 1 ≤ q) l
  let w : Fin m → ℕ := fun u ↦ if u ∈ R then 2 else 1
  have hA_ne : ∀ u : Fin m, (A u).Nonempty := fun _ ↦
    Finset.card_pos.mp (by rw [card_blockFamily]; exact Nat.choose_pos hmq)
  have hw_pos : ∀ u : Fin m, 1 ≤ w u := fun u ↦ by dsimp [w]; split_ifs <;> omega
  have hpert : ∀ u : Fin m, ∀ σ ∈ A u, w u ≤ (singleCoordPerturbs q k σ (l u)).card := by
    intro u σ hσ
    rw [mem_blockFamily_iff] at hσ
    rcases hσ with ⟨B, hB, rfl⟩
    dsimp only [w]
    by_cases huR : u ∈ R
    · simp only [huR, ↓reduceIte]
      have huR' := (Finset.mem_filter.mp huR).2
      exact card_singleCoordPerturbs_blockSymbol_ge_two (by omega) B hB l huR'.1 huR'.2.1 huR'.2.2
    · simp only [huR, ↓reduceIte]
      by_cases hult : u.val + 1 < m
      · exact card_singleCoordPerturbs_blockSymbol_ge_one (by omega) B hB l hult
      · have hu_eq : u = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; have := u.isLt; omega)
        rw [hu_eq]
        exact card_singleCoordPerturbs_blockSymbol_last_adj (by omega) B hB l hm2 hadj
  have hmain := maxSubCodeCard_asymptotic_of_letterFamily hq (by omega : 1 ≤ m) l he_pos
    A hA_ne w hw_pos hpert
  let K_num : ℝ := ∏ u : Fin m, (e (l u) : ℝ) ^ (e (l u))
  let D₂ : ℝ := ∏ u : Fin m, ((A u).card * w u : ℝ) ^ (e (l u))
  let D₁ : ℝ := (2 : ℝ) ^ R.card * (q.choose m : ℝ) ^ (∑ u : Fin m, e (l u))
  have hQ_nn : (0 : ℝ) ≤ (alphabetSize q k : ℝ) := Nat.cast_nonneg _
  have hK_nn : (0 : ℝ) ≤ K_num :=
    Finset.prod_nonneg fun u _ ↦ pow_nonneg (Nat.cast_nonneg _) _
  have hch_pos : (0 : ℝ) < (q.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hmq)
  have hD₁_pos : 0 < D₁ := by dsimp [D₁]; positivity
  have hD_le : D₁ ≤ D₂ := by
    have hfac : ∀ u ∈ (Finset.univ : Finset (Fin m)), ((A u).card * w u : ℝ) ^ (e (l u)) =
        (q.choose m : ℝ) ^ (e (l u)) * (if u ∈ R then (2 : ℝ) ^ (e (l u)) else 1) := by
      intro u _
      simp only [A, w, card_blockFamily]
      by_cases huR : u ∈ R
      · simp [huR, mul_pow]
      · simp [huR]
    have h2_ge : (2 : ℝ) ^ R.card ≤
        ∏ u : Fin m, if u ∈ R then (2 : ℝ) ^ (e (l u)) else 1 := by
      rw [← Finset.prod_filter (fun u ↦ u ∈ R) (fun u ↦ (2 : ℝ) ^ (e (l u)))]
      simp only [Finset.filter_univ_mem]
      calc (2 : ℝ) ^ R.card = ∏ _u ∈ R, (2 : ℝ) := by simp
        _ ≤ ∏ u ∈ R, (2 : ℝ) ^ (e (l u)) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun u _ ↦ ?_
            exact le_self_pow₀ (by norm_num) (Nat.ne_of_gt (he_pos u))
    have hD₂_eq : D₂ = (q.choose m : ℝ) ^ (∑ u : Fin m, e (l u)) *
        ∏ u : Fin m, (if u ∈ R then (2 : ℝ) ^ (e (l u)) else 1) := by
      dsimp only [D₂]
      rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [hD₂_eq]
    dsimp only [D₁]
    rw [mul_comm ((2 : ℝ) ^ R.card) _]
    exact mul_le_mul_of_nonneg_left h2_ge (pow_nonneg hch_pos.le _)
  obtain ⟨δ, hδ_lim, hδ_ev⟩ := asymptotic_le_of_denom_le hQ_nn hK_nn hD₁_pos hD_le hmain
  refine ⟨δ, hδ_lim, ?_⟩
  filter_upwards [hδ_ev] with n hn
  simpa [D₁, mul_pow, mul_assoc] using hn

/-- Theorem 4.3(ii) (`eq_subupperbound5`): sharpened asymptotic upper bound when $m = 1$. -/
theorem maxSubCodeCard_asymptotic_singleChannel {q k : ℕ} (hq : 2 ≤ q) (l₀ : Fin k)
    {e : Fin k → ℕ} (he_pos : 1 ≤ e l₀) :
    ∃ δ : ℕ → ℝ, Filter.Tendsto δ Filter.atTop (nhds 0) ∧
      ∀ᶠ n in Filter.atTop,
        (maxSubCodeCard q k n e : ℝ) ≤
          ((alphabetSize q k : ℝ) ^ (n + e l₀) * (e l₀ : ℝ) ^ (e l₀)) /
            (((n : ℝ) * (q : ℝ) * ((q : ℝ) - 1)) ^ (e l₀)) * (1 + δ n) := by
  classical
  let l : Fin 1 ↪o Fin k :=
    { toFun := fun _ ↦ l₀
      inj' := fun a b _ ↦ (Fin.eq_zero a).trans (Fin.eq_zero b).symm
      map_rel_iff' := fun {a b} ↦ by
        rw [Fin.eq_zero a, Fin.eq_zero b]; exact iff_of_true le_rfl le_rfl }
  let A : Fin 1 → Finset (OrderedLetter q k) := fun _ ↦
    (Finset.univ : Finset (Fin q)).image (singleChannelSymbol (by omega : 1 ≤ q) l₀)
  have hA_card : ∀ u : Fin 1, (A u).card = q := fun _ ↦ by
    rw [Finset.card_image_of_injective _ (singleChannelSymbol_injective (by omega) l₀),
      Finset.card_univ, Fintype.card_fin]
  have hA_ne : ∀ u : Fin 1, (A u).Nonempty := fun u ↦
    Finset.card_pos.mp (by rw [hA_card u]; omega)
  let w : Fin 1 → ℕ := fun _ ↦ q - 1
  have hw_pos : ∀ u : Fin 1, 1 ≤ w u := fun _ ↦ by dsimp [w]; omega
  have hpert : ∀ u : Fin 1, ∀ σ ∈ A u, w u ≤ (singleCoordPerturbs q k σ (l u)).card := by
    intro u σ hσ
    rcases Finset.mem_image.mp hσ with ⟨v, _, rfl⟩
    rw [Fin.eq_zero u, show l 0 = l₀ from rfl]
    dsimp [w]
    rw [card_singleCoordPerturbs_singleChannel]
  have hmain := maxSubCodeCard_asymptotic_of_letterFamily hq (le_refl 1) l
    (fun u ↦ by rw [Fin.eq_zero u]; exact he_pos) A hA_ne w hw_pos hpert
  obtain ⟨δ, hδ_lim, hδ_ev⟩ := hmain
  refine ⟨δ, hδ_lim, ?_⟩
  filter_upwards [hδ_ev] with n hn
  have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  have hl0 : l 0 = l₀ := rfl
  simp only [Fin.sum_univ_one, Fin.prod_univ_one, hl0, hA_card, w, hq1] at hn
  simpa [mul_pow, mul_assoc, mul_comm, mul_left_comm] using hn

/-- Theorem 4.3(iii) (`eq_subupperbound6`): sharpened asymptotic upper bound when $m = 2$ and
$l_2 - l_1 = 1$. -/
theorem maxSubCodeCard_asymptotic_twoAdj {q k : ℕ} (hq : 2 ≤ q)
    {e : Fin k → ℕ} (l : Fin 2 ↪o Fin k) (he_pos : ∀ u : Fin 2, 1 ≤ e (l u))
    (hadj : (l 1).val = (l 0).val + 1) :
    let eTot : ℕ := e (l 0) + e (l 1)
    ∃ δ : ℕ → ℝ, Filter.Tendsto δ Filter.atTop (nhds 0) ∧
      ∀ᶠ n in Filter.atTop,
        (maxSubCodeCard q k n e : ℝ) ≤
          ((alphabetSize q k : ℝ) ^ (n + eTot) *
            ((e (l 0) : ℝ) ^ (e (l 0)) * (e (l 1) : ℝ) ^ (e (l 1)))) /
            (((q.choose 2 : ℝ) + 1) ^ eTot * (n : ℝ) ^ eTot) * (1 + δ n) := by
  classical
  dsimp only
  let τ₁ := twoAdjAuxSymbol₁ (by omega : 1 ≤ q) l
  let τ₂ := auxZeroLastSymbol (by omega : 1 ≤ q) (by decide : 1 ≤ 2) l
  let A : Fin 2 → Finset (OrderedLetter q k) := fun u ↦
    if u = 0 then insert τ₁ (blockFamily (by omega : 1 ≤ q) l)
    else insert τ₂ (blockFamily (by omega : 1 ≤ q) l)
  have hA_card : ∀ u : Fin 2, (A u).card = q.choose 2 + 1 := fun u ↦ by
    by_cases hu : u = 0
    · simp only [A, hu, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (twoAdjAuxSymbol₁_notMem_blockFamily hq l), card_blockFamily]
    · simp only [A, hu, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (auxZeroLastSymbol_notMem_blockFamily hq (le_refl 2) l),
        card_blockFamily]
  have hA_ne : ∀ u : Fin 2, (A u).Nonempty := fun u ↦ by
    by_cases hu : u = 0 <;> simp [A, hu]
  let w : Fin 2 → ℕ := fun _ ↦ 1
  have hpert : ∀ u : Fin 2, ∀ σ ∈ A u, w u ≤ (singleCoordPerturbs q k σ (l u)).card := by
    intro u σ hσ
    by_cases hu : u = 0
    · subst hu
      simp only [A, ↓reduceIte, Finset.mem_insert] at hσ
      rcases hσ with rfl | hσ
      · exact card_singleCoordPerturbs_twoAdjAux₁ hq l hadj
      · rw [mem_blockFamily_iff] at hσ
        rcases hσ with ⟨B, hB, rfl⟩
        exact card_singleCoordPerturbs_blockSymbol_ge_one (by omega) B hB l (by decide)
    · have hu1 : u = 1 :=
        Fin.ext (by have := u.isLt; have : u.val ≠ 0 := fun hv ↦ hu (Fin.ext hv); omega)
      subst hu1
      simp only [A, hu, ↓reduceIte, Finset.mem_insert] at hσ
      rcases hσ with rfl | hσ
      · have hl1 : l 1 = l ⟨2 - 1, by decide⟩ := rfl
        dsimp only [τ₂, w]
        rw [hl1, card_singleCoordPerturbs_auxZeroLast]
        omega
      · rw [mem_blockFamily_iff] at hσ
        rcases hσ with ⟨B, hB, rfl⟩
        exact card_singleCoordPerturbs_blockSymbol_last_adj (by omega) B hB l (le_refl 2)
          (by simpa using hadj)
  have hmain := maxSubCodeCard_asymptotic_of_letterFamily hq (by decide : 1 ≤ 2) l he_pos
    A hA_ne w (fun _ ↦ le_refl 1) hpert
  obtain ⟨δ, hδ_lim, hδ_ev⟩ := hmain
  refine ⟨δ, hδ_lim, ?_⟩
  filter_upwards [hδ_ev] with n hn
  have hsum2 : ∑ u : Fin 2, e (l u) = e (l 0) + e (l 1) := Fin.sum_univ_two _
  have hprod2 : ∏ u : Fin 2, (e (l u) : ℝ) ^ (e (l u)) =
      (e (l 0) : ℝ) ^ (e (l 0)) * (e (l 1) : ℝ) ^ (e (l 1)) := Fin.prod_univ_two _
  have hden2 : ∏ u : Fin 2, ((A u).card * w u : ℝ) ^ (e (l u)) =
      ((q.choose 2 : ℝ) + 1) ^ (e (l 0) + e (l 1)) := by
    simp [hA_card, w, Fin.prod_univ_two, pow_add]
  simpa [hsum2, hprod2, hden2] using hn

/-- Corollary 4.1 (`eq_evene`): asymptotic upper bound on $A_{q,k}^S(n; e)$ when $e > 0$ is
even. -/
theorem maxTotalSubCodeCard_asymptotic_even {q k e : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k)
    (he_pos : 0 < e) (he_even : Even e) :
    ∃ δ : ℕ → ℝ, Filter.Tendsto δ Filter.atTop (nhds 0) ∧
      ∀ᶠ n in Filter.atTop,
        (maxTotalSubCodeCard q k n e : ℝ) ≤
          ((alphabetSize q k : ℝ) ^ (n + e) * (e : ℝ) ^ e) /
            (((q : ℝ) ^ 2 - (q : ℝ) + 2) ^ e * (n : ℝ) ^ e) * (1 + δ n) := by
  obtain ⟨m, rfl⟩ := he_even
  have hm_pos : 1 ≤ m := by omega
  let e_vec : Fin k → ℕ := fun i ↦ if i.val = 0 ∨ i.val = 1 then m else 0
  have hsum_e : ∑ i : Fin k, e_vec i = m + m := by
    have hsplit : ∑ i : Fin k, e_vec i =
        e_vec ⟨0, by omega⟩ + e_vec ⟨1, by omega⟩ +
          ∑ i ∈ (Finset.univ : Finset (Fin k)) \ {⟨0, by omega⟩, ⟨1, by omega⟩}, e_vec i := by
      have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin k)) ⊆ Finset.univ :=
        Finset.subset_univ _
      rw [← Finset.sum_sdiff hsub]
      have hne : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ :=
        Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1)
      rw [Finset.sum_pair hne]
      ring
    have hzero : ∑ i ∈ (Finset.univ : Finset (Fin k)) \ {⟨0, by omega⟩, ⟨1, by omega⟩},
        e_vec i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hnot := (Finset.mem_sdiff.mp hi).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have h0 : i.val ≠ 0 := fun hv ↦ hnot.1 (Fin.ext hv)
      have h1 : i.val ≠ 1 := fun hv ↦ hnot.2 (Fin.ext hv)
      simp [e_vec, h0, h1]
    rw [hsplit, hzero, add_zero]
    simp [e_vec]
  let l : Fin 2 ↪o Fin k :=
    { toFun := fun u ↦ ⟨u.val, by omega⟩
      inj' := fun a b h ↦ Fin.ext (by dsimp at h; exact congrArg (Fin.val : Fin k → ℕ) h)
      map_rel_iff' := Iff.rfl }
  have hl0 : (l 0).val = 0 := rfl
  have hl1 : (l 1).val = 1 := rfl
  have hmain := maxSubCodeCard_asymptotic_twoAdj hq (e := e_vec) l
    (fun u ↦ by
      fin_cases u
      · simp [e_vec, hl0, hm_pos]
      · simp [e_vec, hl1, hm_pos]) rfl
  obtain ⟨δ, hδ_lim, hδ_ev⟩ := hmain
  refine ⟨δ, hδ_lim, ?_⟩
  filter_upwards [hδ_ev] with n hn
  have hcast_le : (maxTotalSubCodeCard q k n (m + m) : ℝ) ≤
      (maxSubCodeCard q k n e_vec : ℝ) := Nat.cast_le.mpr ?_
  · have hq_id : 2 * ((q.choose 2 : ℝ) + 1) = (q : ℝ) ^ 2 - (q : ℝ) + 2 := by
      have hnat : 2 * q.choose 2 = q * (q - 1) := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self q).two_dvd]
      have hreal : 2 * (q.choose 2 : ℝ) = (q : ℝ) * ((q : ℝ) - 1) := by
        have : ((2 * q.choose 2 : ℕ) : ℝ) = ((q * (q - 1) : ℕ) : ℝ) := congrArg Nat.cast hnat
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at this
        simpa using this
      linarith
    have hnum_eq :
        ((m : ℝ) ^ m * (m : ℝ) ^ m) = ((m + m : ℕ) : ℝ) ^ (m + m) / (2 : ℝ) ^ (m + m) := by
      rw [Nat.cast_add, show (m : ℝ) + (m : ℝ) = 2 * (m : ℝ) by ring, mul_pow]
      field_simp
      rw [← pow_mul, mul_two]
    have he0 : e_vec (l 0) = m := by simp [e_vec, hl0]
    have he1 : e_vec (l 1) = m := by simp [e_vec, hl1]
    rw [he0, he1] at hn
    refine hcast_le.trans (le_trans hn (le_of_eq ?_))
    rw [hnum_eq, ← hq_id, mul_pow]
    ring
  · refine maxTotalSubCodeCard_le_of_forall fun C hC ↦ card_le_maxSubCodeCard ?_
    intro c₁ hc₁ c₂ hc₂ y hy₁ hy₂
    exact hC c₁ hc₁ c₂ hc₂ y
      ((Finset.sum_le_sum fun i _ ↦ hy₁ i).trans hsum_e.le)
      ((Finset.sum_le_sum fun i _ ↦ hy₂ i).trans hsum_e.le)

end Theorems42And43AndCor41

/-! ### 3. The regime $m > q$ (Subsection 4.1.1) -/

section Subsection411

/-- Exact sum of single-coordinate perturbation counts across all letters $\sigma \in \Phi_{q,k}$:
$$\sum_{\sigma \in \Phi_{q,k}} |\mathcal{B}_1^{(q,k)}(\sigma) \setminus \{\sigma\}| =
  2 \binom{k + q - 1}{q - 2}.$$ -/
theorem sum_card_singleCoordPerturbs {q k : ℕ} (hq : 2 ≤ q) (i : Fin k) :
    ∑ σ : OrderedLetter q k, (singleCoordPerturbs q k σ i).card =
      2 * (k + q - 1).choose (q - 2) := by
  classical
  let S := (Finset.univ : Finset (OrderedLetter q k)).sigma (fun σ ↦ singleCoordPerturbs q k σ i)
  have hsum : ∑ σ : OrderedLetter q k, (singleCoordPerturbs q k σ i).card = S.card :=
    (Finset.card_sigma _ _).symm
  have hcard_rhs : Fintype.card (Bool × OrderedLetter (q - 1) (k + 1)) =
      2 * (k + q - 1).choose (q - 2) := by
    rw [Fintype.card_prod, Fintype.card_bool, card_orderedLetter (q - 1) (k + 1) (by omega),
      alphabetSize_def, show k + 1 + (q - 1) - 1 = k + q - 1 by omega,
      show q - 1 - 1 = q - 2 by omega]
  rw [hsum, ← hcard_rhs, ← Finset.card_univ]
  let liftVec (w : OrderedLetter (q - 1) (k + 1)) : Fin (k + 1) → Fin q := fun t ↦
    ⟨if t.val ≤ i.val then (w.vec t).val else (w.vec t).val + 1, by
      split_ifs <;> have := (w.vec t).isLt <;> omega⟩
  have hlift_mono : ∀ w : OrderedLetter (q - 1) (k + 1), Monotone (liftVec w) := fun w a b hab ↦ by
    have hw : (w.vec a).val ≤ (w.vec b).val := w.mono hab
    have ha' : a.val ≤ b.val := hab
    dsimp only [liftVec]
    exact Fin.le_def.mpr (by dsimp; split_ifs <;> omega)
  let pairOf (w : OrderedLetter (q - 1) (k + 1)) : OrderedLetter q k × OrderedLetter q k :=
    (⟨fun j ↦ liftVec w ((⟨i.val + 1, by omega⟩ : Fin (k + 1)).succAboveOrderEmb j),
        (hlift_mono w).comp (Fin.succAboveOrderEmb _).monotone⟩,
     ⟨fun j ↦ liftVec w ((⟨i.val, by omega⟩ : Fin (k + 1)).succAboveOrderEmb j),
        (hlift_mono w).comp (Fin.succAboveOrderEmb _).monotone⟩)
  have hpair_lt : ∀ w, ((pairOf w).1.vec i).val < ((pairOf w).2.vec i).val := by
    intro w
    have h1 : ((⟨i.val + 1, by omega⟩ : Fin (k + 1)).succAboveOrderEmb i) =
        ⟨i.val, by omega⟩ := by
      rw [Fin.succAboveOrderEmb_apply, Fin.succAbove_of_castSucc_lt _ _
        (Fin.lt_def.mpr (by dsimp; omega))]
      rfl
    have h2 : ((⟨i.val, by omega⟩ : Fin (k + 1)).succAboveOrderEmb i) =
        ⟨i.val + 1, by omega⟩ := by
      rw [Fin.succAboveOrderEmb_apply, Fin.succAbove_of_le_castSucc _ _
        (Fin.le_def.mpr (by dsimp; omega))]
      rfl
    have hmono := w.mono (Fin.le_def.mpr (by dsimp; omega) :
      (⟨i.val, by omega⟩ : Fin (k + 1)) ≤ ⟨i.val + 1, by omega⟩)
    dsimp only [pairOf, liftVec]
    rw [h1, h2]
    dsimp only
    simp only [le_rfl, ↓reduceIte, show ¬ i.val + 1 ≤ i.val by omega]
    exact Nat.lt_succ_of_le hmono
  have hpair_eq_ne : ∀ w (j : Fin k), j ≠ i → (pairOf w).1.vec j = (pairOf w).2.vec j := by
    intro w j hne
    dsimp only [pairOf]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : ((⟨i.val + 1, by omega⟩ : Fin (k + 1)).succAboveOrderEmb j) =
          ⟨j.val, by omega⟩ := by
        rw [Fin.succAboveOrderEmb_apply, Fin.succAbove_of_castSucc_lt _ _
          (Fin.lt_def.mpr (by dsimp; have : j.val < i.val := hlt; omega))]
        rfl
      have h2 : ((⟨i.val, by omega⟩ : Fin (k + 1)).succAboveOrderEmb j) =
          ⟨j.val, by omega⟩ := by
        rw [Fin.succAboveOrderEmb_apply, Fin.succAbove_of_castSucc_lt _ _
          (Fin.lt_def.mpr (by dsimp; exact hlt))]
        rfl
      rw [h1, h2]
    · have h1 : ((⟨i.val + 1, by omega⟩ : Fin (k + 1)).succAboveOrderEmb j) =
          ⟨j.val + 1, by omega⟩ := by
        rw [Fin.succAboveOrderEmb_apply, Fin.succAbove_of_le_castSucc _ _
          (Fin.le_def.mpr (by dsimp; have : i.val < j.val := hlt; omega))]
        rfl
      have h2 : ((⟨i.val, by omega⟩ : Fin (k + 1)).succAboveOrderEmb j) =
          ⟨j.val + 1, by omega⟩ := by
        rw [Fin.succAboveOrderEmb_apply, Fin.succAbove_of_le_castSucc _ _
          (Fin.le_def.mpr (by dsimp; exact Nat.le_of_lt hlt))]
        rfl
      rw [h1, h2]
  let fwd (x : Bool × OrderedLetter (q - 1) (k + 1)) :
      Sigma (fun _ : OrderedLetter q k ↦ OrderedLetter q k) :=
    if x.1 then ⟨(pairOf x.2).1, (pairOf x.2).2⟩ else ⟨(pairOf x.2).2, (pairOf x.2).1⟩
  rw [eq_comm]
  refine Finset.card_bij (fun x _ ↦ fwd x) ?_ ?_ ?_
  · rintro ⟨b, w⟩ _
    simp only [S, Finset.mem_sigma, Finset.mem_univ, true_and, mem_singleCoordPerturbs_iff]
    cases b
    · simp only [fwd, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun h ↦ (hpair_lt w).ne (congrArg Fin.val h), fun j hj ↦ hpair_eq_ne w j hj⟩
    · simp only [fwd, ↓reduceIte]
      exact ⟨fun h ↦ (hpair_lt w).ne' (congrArg Fin.val h), fun j hj ↦ (hpair_eq_ne w j hj).symm⟩
  · rintro ⟨b₁, w₁⟩ _ ⟨b₂, w₂⟩ _ heq
    have hb : b₁ = b₂ := by
      cases b₁ <;> cases b₂
      · rfl
      · exfalso
        have h1 := eq_iff_iff.mp (congrArg (fun p : Sigma (fun _ : OrderedLetter q k ↦
          OrderedLetter q k) ↦ (p.1.vec i).val < (p.2.vec i).val) heq)
        simp only [fwd, Bool.false_eq_true, ↓reduceIte] at h1
        have hlt1 := hpair_lt w₁
        have hlt2 := hpair_lt w₂
        omega
      · exfalso
        have h1 := eq_iff_iff.mp (congrArg (fun p : Sigma (fun _ : OrderedLetter q k ↦
          OrderedLetter q k) ↦ (p.1.vec i).val < (p.2.vec i).val) heq)
        simp only [fwd, Bool.false_eq_true, ↓reduceIte] at h1
        have hlt1 := hpair_lt w₁
        have hlt2 := hpair_lt w₂
        omega
      · rfl
    subst hb
    have hp1 : (pairOf w₁).1 = (pairOf w₂).1 := by
      cases b₁
      · simp only [fwd, Bool.false_eq_true, ↓reduceIte] at heq
        exact eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      · simp only [fwd, ↓reduceIte] at heq
        exact (Sigma.mk.inj_iff.mp heq).1
    have hp2 : (pairOf w₁).2 = (pairOf w₂).2 := by
      cases b₁
      · simp only [fwd, Bool.false_eq_true, ↓reduceIte] at heq
        exact (Sigma.mk.inj_iff.mp heq).1
      · simp only [fwd, ↓reduceIte] at heq
        exact eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    refine Prod.ext rfl (OrderedLetter.ext (funext fun t ↦ Fin.ext ?_))
    dsimp only
    by_cases ht : t.val ≤ i.val
    · have ht_k : t.val < k := by have := i.isLt; omega
      have hsucc1 : ∀ w, ((pairOf w).1.vec ⟨t.val, ht_k⟩).val = (w.vec t).val := fun w ↦ by
        have hs : ((⟨i.val + 1, by omega⟩ : Fin (k + 1)).succAboveOrderEmb ⟨t.val, ht_k⟩) = t := by
          rw [Fin.succAboveOrderEmb_apply, Fin.succAbove_of_castSucc_lt _ _
            (Fin.lt_def.mpr (by dsimp; omega))]
          ext; rfl
        dsimp only [pairOf]
        rw [hs]
        simp [liftVec, ht]
      have h := congrArg Fin.val (congrFun (congrArg OrderedLetter.vec hp1) ⟨t.val, ht_k⟩)
      rwa [hsucc1 w₁, hsucc1 w₂] at h
    · have ht1 : 1 ≤ t.val := by omega
      have htk : t.val - 1 < k := by have := t.isLt; omega
      have hsucc2 : ∀ w, ((pairOf w).2.vec ⟨t.val - 1, htk⟩).val = (w.vec t).val + 1 := fun w ↦ by
        have hs : ((⟨i.val, by omega⟩ : Fin (k + 1)).succAboveOrderEmb ⟨t.val - 1, htk⟩) = t := by
          rw [Fin.succAboveOrderEmb_apply, Fin.succAbove_of_le_castSucc _ _
            (Fin.le_def.mpr (by dsimp; omega))]
          ext; dsimp; omega
        dsimp only [pairOf]
        rw [hs]
        simp [liftVec, ht]
      have h := congrArg Fin.val (congrFun (congrArg OrderedLetter.vec hp2) ⟨t.val - 1, htk⟩)
      rw [hsucc2 w₁, hsucc2 w₂] at h
      omega
  · rintro ⟨σ, σ'⟩ hmem
    simp only [S, Finset.mem_sigma, Finset.mem_univ, true_and, mem_singleCoordPerturbs_iff] at hmem
    let b : Bool := decide ((σ.vec i).val < (σ'.vec i).val)
    let lo : ℕ := min (σ.vec i).val (σ'.vec i).val
    let hi : ℕ := max (σ.vec i).val (σ'.vec i).val
    have hne_val : (σ.vec i).val ≠ (σ'.vec i).val := fun h ↦ hmem.1 (Fin.ext h).symm
    have h_lohi : lo < hi := by dsimp [lo, hi]; omega
    have hhi_lt : hi < q := max_lt (σ.vec i).isLt (σ'.vec i).isLt
    let σ_min : Fin k → Fin q := Function.update σ.vec i ⟨lo, by omega⟩
    let σ_max : Fin k → Fin q := Function.update σ.vec i ⟨hi, hhi_lt⟩
    have hmin_mono : Monotone σ_min := fun a b hab ↦ by
      by_cases hb_lt : (σ.vec i).val < (σ'.vec i).val
      · have hlo : lo = (σ.vec i).val := min_eq_left hb_lt.le
        have hmin_eq : σ_min = σ.vec := by
          ext j; by_cases hj : j = i <;> simp [σ_min, hj, hlo]
        rw [hmin_eq]; exact σ.mono hab
      · have hlo : lo = (σ'.vec i).val := min_eq_right (not_lt.mp hb_lt)
        have hmin_eq : σ_min = σ'.vec := by
          ext j; by_cases hj : j = i
          · subst hj; simp [σ_min, hlo]
          · simp [σ_min, hj, (hmem.2 j hj).symm]
        rw [hmin_eq]; exact σ'.mono hab
    have hmax_mono : Monotone σ_max := fun a b hab ↦ by
      by_cases hb_lt : (σ.vec i).val < (σ'.vec i).val
      · have hhi : hi = (σ'.vec i).val := max_eq_right hb_lt.le
        have hmax_eq : σ_max = σ'.vec := by
          ext j; by_cases hj : j = i
          · subst hj; simp [σ_max, hhi]
          · simp [σ_max, hj, (hmem.2 j hj).symm]
        rw [hmax_eq]; exact σ'.mono hab
      · have hhi : hi = (σ.vec i).val := max_eq_left (not_lt.mp hb_lt)
        have hmax_eq : σ_max = σ.vec := by
          ext j; by_cases hj : j = i <;> simp [σ_max, hj, hhi]
        rw [hmax_eq]; exact σ.mono hab
    let w : OrderedLetter (q - 1) (k + 1) :=
      ⟨fun t ↦ if ht : t.val ≤ i.val then
          ⟨(σ_min ⟨t.val, by omega⟩).val, by
            have hle := hmin_mono (Fin.le_def.mpr (by dsimp; omega) : ⟨t.val, by omega⟩ ≤ i)
            have hmin_i : (σ_min i).val = lo := by simp [σ_min]
            omega⟩
        else
          ⟨(σ_max ⟨t.val - 1, by have := t.isLt; omega⟩).val - 1, by
            have hlt := (σ_max ⟨t.val - 1, by have := t.isLt; omega⟩).isLt
            omega⟩,
       fun t₁ t₂ ht ↦ by
        dsimp only
        split_ifs with h₁ h₂
        · exact Fin.le_def.mpr (hmin_mono (Fin.le_def.mpr (by dsimp; exact ht)))
        · have hle1 := hmin_mono (Fin.le_def.mpr (by dsimp; omega) : ⟨t₁.val, by omega⟩ ≤ i)
          have hle2 := hmax_mono
            (Fin.le_def.mpr (by dsimp; omega) : i ≤ ⟨t₂.val - 1, by have := t₂.isLt; omega⟩)
          have hmin_i : (σ_min i).val = lo := by simp [σ_min]
          have hmax_i : (σ_max i).val = hi := by simp [σ_max]
          exact Fin.le_def.mpr (by dsimp; omega)
        · exfalso; have : t₁.val ≤ t₂.val := ht; omega
        · have hle := hmax_mono (Fin.le_def.mpr
            (by dsimp; exact Nat.sub_le_sub_right ht 1) :
            ⟨t₁.val - 1, by have := t₁.isLt; omega⟩ ≤ ⟨t₂.val - 1, by have := t₂.isLt; omega⟩)
          exact Fin.le_def.mpr (by dsimp; exact Nat.sub_le_sub_right hle 1)⟩
    have hp1_eq : (pairOf w).1.vec = σ_min := by
      ext j
      dsimp only [pairOf, liftVec]
      by_cases hj : j.val ≤ i.val
      · have hs : ((⟨i.val + 1, by omega⟩ : Fin (k + 1)).succAboveOrderEmb j) =
            ⟨j.val, by omega⟩ := by
          rw [Fin.succAboveOrderEmb_apply, Fin.succAbove_of_castSucc_lt _ _
            (Fin.lt_def.mpr (by dsimp; omega))]
          rfl
        rw [hs]
        dsimp only [w]
        simp [hj]
      · have hs : ((⟨i.val + 1, by omega⟩ : Fin (k + 1)).succAboveOrderEmb j) =
            ⟨j.val + 1, by omega⟩ := by
          rw [Fin.succAboveOrderEmb_apply, Fin.succAbove_of_le_castSucc _ _
            (Fin.le_def.mpr (by dsimp; omega))]
          rfl
        rw [hs]
        have hnot : ¬ j.val + 1 ≤ i.val := by omega
        have hj_ne : j ≠ i := Fin.ne_of_val_ne (by omega)
        have hle_max : hi ≤ (σ_max j).val := by
          have h1 : (σ_max i).val ≤ (σ_max j).val :=
            hmax_mono (Fin.le_def.mpr (by omega) : i ≤ j)
          simpa [σ_max] using h1
        have hmin_max : (σ_min j).val = (σ_max j).val := by simp [σ_min, σ_max, hj_ne]
        dsimp only [w]
        simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel]
        change (σ_max j).val - 1 + 1 = (σ_min j).val
        omega
    have hp2_eq : (pairOf w).2.vec = σ_max := by
      ext j
      dsimp only [pairOf, liftVec]
      by_cases hj : j.val < i.val
      · have hs : ((⟨i.val, by omega⟩ : Fin (k + 1)).succAboveOrderEmb j) =
            ⟨j.val, by omega⟩ := by
          rw [Fin.succAboveOrderEmb_apply, Fin.succAbove_of_castSucc_lt _ _
            (Fin.lt_def.mpr (by dsimp; exact hj))]
          rfl
        rw [hs]
        have hjle : j.val ≤ i.val := Nat.le_of_lt hj
        have hj_ne : j ≠ i := Fin.ne_of_val_ne (by omega)
        dsimp only [w]
        simp only [hjle, ↓reduceDIte]
        have heq_mm : σ_min j = σ_max j := by simp [σ_min, σ_max, hj_ne]
        exact congrArg Fin.val heq_mm
      · have hs : ((⟨i.val, by omega⟩ : Fin (k + 1)).succAboveOrderEmb j) =
            ⟨j.val + 1, by omega⟩ := by
          rw [Fin.succAboveOrderEmb_apply, Fin.succAbove_of_le_castSucc _ _
            (Fin.le_def.mpr (by dsimp; omega))]
          rfl
        rw [hs]
        have hnot : ¬ j.val + 1 ≤ i.val := by omega
        have hle_max : hi ≤ (σ_max j).val := by
          have h1 : (σ_max i).val ≤ (σ_max j).val :=
            hmax_mono (Fin.le_def.mpr (by omega) : i ≤ j)
          simpa [σ_max] using h1
        dsimp only [w]
        simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel]
        change (σ_max j).val - 1 + 1 = (σ_max j).val
        omega
    refine ⟨(b, w), Finset.mem_univ _, ?_⟩
    by_cases hlt : (σ.vec i).val < (σ'.vec i).val
    · have hb : b = true := decide_eq_true hlt
      have hlo : lo = (σ.vec i).val := min_eq_left hlt.le
      have hhi : hi = (σ'.vec i).val := max_eq_right hlt.le
      have h1 : (pairOf w).1 = σ := OrderedLetter.ext (hp1_eq.trans (by
        ext j; by_cases hj : j = i <;> simp [σ_min, hj, hlo]))
      have h2 : (pairOf w).2 = σ' := OrderedLetter.ext (hp2_eq.trans (by
        ext j; by_cases hj : j = i
        · subst hj; simp [σ_max, hhi]
        · simp [σ_max, hj, (hmem.2 j hj).symm]))
      simp [fwd, hb, h1, h2]
    · have hb : b = false := decide_eq_false hlt
      have hlo : lo = (σ'.vec i).val := min_eq_right (not_lt.mp hlt)
      have hhi : hi = (σ.vec i).val := max_eq_left (not_lt.mp hlt)
      have h1 : (pairOf w).1 = σ' := OrderedLetter.ext (hp1_eq.trans (by
        ext j; by_cases hj : j = i
        · subst hj; simp [σ_min, hlo]
        · simp [σ_min, hj, (hmem.2 j hj).symm]))
      have h2 : (pairOf w).2 = σ := OrderedLetter.ext (hp2_eq.trans (by
        ext j; by_cases hj : j = i <;> simp [σ_max, hj, hhi]))
      simp [fwd, hb, h1, h2]

private lemma choose_le_choose_k_q {q k a : ℕ} (hq : 3 ≤ q) (hkq : q < k) (ha : a ≤ q) :
    q.choose a ≤ (k + q - 1).choose (q - 2) := by
  have h1 : q.choose a ≤ (q + q).choose (q - 2) := by
    by_cases ha_le : a ≤ q - 2
    · rw [Nat.add_choose_eq]
      have hmem : (a, q - 2 - a) ∈ Finset.antidiagonal (q - 2) :=
        Finset.mem_antidiagonal.mpr (by omega)
      have hterm := Finset.single_le_sum (f := fun p : ℕ × ℕ ↦ q.choose p.1 * q.choose p.2)
        (fun _ _ ↦ Nat.zero_le _) hmem
      have hpos : 1 ≤ q.choose (q - 2 - a) := Nat.choose_pos (by omega)
      calc q.choose a = q.choose a * 1 := (mul_one _).symm
        _ ≤ q.choose a * q.choose (q - 2 - a) := Nat.mul_le_mul_left _ hpos
        _ ≤ _ := hterm
    · by_cases ha_eq : a = q - 1
      · subst ha_eq
        rw [Nat.choose_symm (by omega : 1 ≤ q), Nat.choose_one_right, Nat.add_choose_eq]
        have hmem : (1, q - 3) ∈ Finset.antidiagonal (q - 2) :=
          Finset.mem_antidiagonal.mpr (by omega)
        have hterm := Finset.single_le_sum (f := fun p : ℕ × ℕ ↦ q.choose p.1 * q.choose p.2)
          (fun _ _ ↦ Nat.zero_le _) hmem
        have hpos : 1 ≤ q.choose (q - 3) := Nat.choose_pos (by omega)
        calc q = q.choose 1 * 1 := by simp
          _ ≤ q.choose 1 * q.choose (q - 3) := Nat.mul_le_mul_left _ hpos
          _ ≤ _ := hterm
      · have haq : a = q := by omega
        subst haq
        rw [Nat.choose_self]
        exact Nat.choose_pos (by omega)
  exact h1.trans (Nat.choose_le_choose (q - 2) (by omega))

private lemma two_mul_choose_ge_target {q k m₀ r : ℕ} (hq : 2 ≤ q) (hkq : q < k)
    (hm0_ge : 2 ≤ m₀) (hm0_le : m₀ ≤ q) (hr : r ≤ q) :
    max (2 * q.choose m₀) (max (q.choose r) (q - 1)) ≤ 2 * (k + q - 1).choose (q - 2) := by
  by_cases hq2 : q = 2
  · subst hq2
    have hm0_eq : m₀ = 2 := by omega
    subst hm0_eq
    have hch : ∀ a : ℕ, (2 : ℕ).choose a ≤ 2 := fun a ↦ by
      rcases le_or_gt a 2 with ha | ha
      · interval_cases a <;> decide
      · rw [Nat.choose_eq_zero_of_lt ha]; omega
    have hr' := hch r
    simp only [Nat.sub_self, Nat.choose_zero_right, Nat.choose_self, mul_one]
    omega
  · have hq3 : 3 ≤ q := by omega
    have h1 := choose_le_choose_k_q hq3 hkq hm0_le
    have h2 := choose_le_choose_k_q hq3 hkq hr
    have h3 : q - 1 ≤ (k + q - 1).choose (q - 2) := by
      have h := choose_le_choose_k_q hq3 hkq (by omega : 1 ≤ q)
      rw [Nat.choose_one_right] at h
      omega
    omega

/-- Subsection 4.1.1 (`subsec_mdyq`, `(13)`): asymptotic upper bound on
$A_{q,k}^S(n; (e_1, \dots, e_k))$ when $m > q$ and $m = s m_0 + r$ with $2 \le m_0 \le q$ and
$0 \le r < m_0$. -/
theorem maxSubCodeCard_asymptotic_gt_q {q k m m₀ s r : ℕ} (hq : 2 ≤ q) (hm_gt : q < m)
    (hm0_ge : 2 ≤ m₀) (hm0_le : m₀ ≤ q) (hmsr : m = s * m₀ + r) (hr : r < m₀)
    {e : Fin k → ℕ} (l : Fin m ↪o Fin k) (he_pos : ∀ u : Fin m, 1 ≤ e (l u)) :
    let eTot : ℕ := ∑ u : Fin m, e (l u)
    let R_p : Fin s → Finset (Fin m₀) := fun p ↦ Finset.univ.filter fun j : Fin m₀ ↦
      0 < j.val ∧ j.val + 1 < m₀ ∧
        (l ⟨p.val * m₀ + j.val, by
            have := Nat.mul_le_mul_right m₀ p.isLt; rw [Nat.succ_mul] at this; omega⟩).val =
          (l ⟨p.val * m₀ + (j.val - 1), by
              have := Nat.mul_le_mul_right m₀ p.isLt
              rw [Nat.succ_mul] at this; omega⟩).val + 1
    let R : ℕ := ∑ p : Fin s, (R_p p).card
    let e' : ℕ := ∑ p : Fin s, e (l ⟨p.val * m₀ + (m₀ - 1), by
      have := Nat.mul_le_mul_right m₀ p.isLt; rw [Nat.succ_mul] at this; omega⟩)
    let e'' : ℕ := ∑ p : Fin s, ∑ j : Fin (m₀ - 1),
      e (l ⟨p.val * m₀ + j.val, by
        have := Nat.mul_le_mul_right m₀ p.isLt; rw [Nat.succ_mul] at this; omega⟩)
    let e''' : ℕ := ∑ t : Fin r, e (l ⟨s * m₀ + t.val, by omega⟩)
    ∃ δ : ℕ → ℝ, Filter.Tendsto δ Filter.atTop (nhds 0) ∧
      ∀ᶠ n in Filter.atTop,
        (maxSubCodeCard q k n e : ℝ) ≤
          ((alphabetSize q k : ℝ) ^ (n + eTot) * ∏ u : Fin m, (e (l u) : ℝ) ^ (e (l u))) /
            ((2 : ℝ) ^ R * ((q : ℝ) - 1) ^ e' * ((q.choose m₀ : ℝ)) ^ e'' *
              ((q.choose r : ℝ)) ^ e''' * (n : ℝ) ^ eTot) * (1 + δ n) := by
  classical
  dsimp only
  let R_p : Fin s → Finset (Fin m₀) := fun p ↦ Finset.univ.filter fun j : Fin m₀ ↦
    0 < j.val ∧ j.val + 1 < m₀ ∧
      (l ⟨p.val * m₀ + j.val, by
          have := Nat.mul_le_mul_right m₀ p.isLt; rw [Nat.succ_mul] at this; omega⟩).val =
        (l ⟨p.val * m₀ + (j.val - 1), by
            have := Nat.mul_le_mul_right m₀ p.isLt
            rw [Nat.succ_mul] at this; omega⟩).val + 1
  let R : ℕ := ∑ p : Fin s, (R_p p).card
  let e' : ℕ := ∑ p : Fin s, e (l ⟨p.val * m₀ + (m₀ - 1), by
    have := Nat.mul_le_mul_right m₀ p.isLt; rw [Nat.succ_mul] at this; omega⟩)
  let e'' : ℕ := ∑ p : Fin s, ∑ j : Fin (m₀ - 1),
    e (l ⟨p.val * m₀ + j.val, by
      have := Nat.mul_le_mul_right m₀ p.isLt; rw [Nat.succ_mul] at this; omega⟩)
  let e''' : ℕ := ∑ t : Fin r, e (l ⟨s * m₀ + t.val, by omega⟩)
  have hm1 : 1 ≤ m := by omega
  have hmk : m ≤ k := by simpa using Fintype.card_le_of_injective l l.injective
  have hkq : q < k := lt_of_lt_of_le hm_gt hmk
  let W_val : ℕ := 2 * (k + q - 1).choose (q - 2)
  have hW_pos : 1 ≤ W_val := by
    have hch : 1 ≤ (k + q - 1).choose (q - 2) := Nat.choose_pos (by omega)
    dsimp [W_val]; omega
  have hmain := maxSubCodeCard_asymptotic_of_sumWeight hq hm1 l he_pos (fun _ ↦ W_val)
    (fun _ ↦ hW_pos) fun u ↦ by rw [sum_card_singleCoordPerturbs hq (l u)]
  let φ : (Fin s × Fin (m₀ - 1)) ⊕ Fin s ⊕ Fin r ≃ Fin m :=
    { toFun := fun
        | Sum.inl (p, j) =>
          ⟨p.val * m₀ + j.val, by
            have := Nat.mul_le_mul_right m₀ p.isLt; rw [Nat.succ_mul] at this; omega⟩
        | Sum.inr (Sum.inl p) =>
          ⟨p.val * m₀ + (m₀ - 1), by
            have := Nat.mul_le_mul_right m₀ p.isLt; rw [Nat.succ_mul] at this; omega⟩
        | Sum.inr (Sum.inr t) => ⟨s * m₀ + t.val, by omega⟩
      invFun := fun u ↦
        if h : u.val < s * m₀ then
          if hm : u.val % m₀ < m₀ - 1 then
            Sum.inl (⟨u.val / m₀, Nat.div_lt_of_lt_mul (mul_comm s m₀ ▸ h)⟩,
              ⟨u.val % m₀, hm⟩)
          else Sum.inr (Sum.inl ⟨u.val / m₀, Nat.div_lt_of_lt_mul (mul_comm s m₀ ▸ h)⟩)
        else Sum.inr (Sum.inr ⟨u.val - s * m₀, by omega⟩)
      left_inv := fun
        | Sum.inl (p, j) => by
          have hlt : p.val * m₀ + j.val < s * m₀ := by
            have := Nat.mul_le_mul_right m₀ p.isLt; rw [Nat.succ_mul] at this; omega
          have hdiv : (p.val * m₀ + j.val) / m₀ = p.val := by
            rw [Nat.mul_comm p.val m₀, Nat.mul_add_div (by omega),
              Nat.div_eq_of_lt (by have := j.isLt; omega), add_zero]
          have hmod : (p.val * m₀ + j.val) % m₀ = j.val := by
            rw [Nat.mul_comm p.val m₀, Nat.mul_add_mod,
              Nat.mod_eq_of_lt (by have := j.isLt; omega)]
          simp only [hlt, ↓reduceDIte, hmod, j.isLt]
          exact congrArg Sum.inl (Prod.ext (Fin.ext hdiv) (Fin.ext rfl))
        | Sum.inr (Sum.inl p) => by
          have hlt : p.val * m₀ + (m₀ - 1) < s * m₀ := by
            have := Nat.mul_le_mul_right m₀ p.isLt; rw [Nat.succ_mul] at this; omega
          have hdiv : (p.val * m₀ + (m₀ - 1)) / m₀ = p.val := by
            rw [Nat.mul_comm p.val m₀, Nat.mul_add_div (by omega),
              Nat.div_eq_of_lt (by omega), add_zero]
          have hmod : (p.val * m₀ + (m₀ - 1)) % m₀ = m₀ - 1 := by
            rw [Nat.mul_comm p.val m₀, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          have hnot : ¬ (p.val * m₀ + (m₀ - 1)) % m₀ < m₀ - 1 := by omega
          simp only [hlt, ↓reduceDIte, hnot]
          exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext hdiv)
        | Sum.inr (Sum.inr t) => by
          have hnot : ¬ s * m₀ + t.val < s * m₀ := by omega
          simp only [hnot, ↓reduceDIte]
          exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by dsimp; omega))
      right_inv := fun u ↦ by
        by_cases h : u.val < s * m₀
        · by_cases hm : u.val % m₀ < m₀ - 1
          · simp only [h, hm, ↓reduceDIte]
            ext; dsimp; exact Nat.div_add_mod' u.val m₀
          · have hmod : u.val % m₀ = m₀ - 1 := by
              have := Nat.mod_lt u.val (by omega : 0 < m₀)
              omega
            simp only [h, hm, ↓reduceDIte]
            ext; dsimp
            have := Nat.div_add_mod' u.val m₀
            omega
        · simp only [h, ↓reduceDIte]
          ext; dsimp; omega }
  have he_split : e'' + (e' + e''') = ∑ u : Fin m, e (l u) := by
    rw [← Equiv.sum_comp φ (fun u ↦ e (l u)), Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_prod_type]
    rfl
  have hR_le_e'' : R ≤ e'' := by
    dsimp only [R, e'']
    refine Finset.sum_le_sum fun p _ ↦ ?_
    let f : Fin (m₀ - 1) → Fin m₀ := fun j ↦ ⟨j.val, by omega⟩
    have hcard_le : (R_p p).card ≤ (Finset.univ : Finset (Fin (m₀ - 1))).card := by
      have hsub : R_p p ⊆ (Finset.univ : Finset (Fin (m₀ - 1))).image f := by
        intro j hj
        have hlt := (Finset.mem_filter.mp hj).2.2.1
        exact Finset.mem_image.mpr ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    calc (R_p p).card ≤ (Finset.univ : Finset (Fin (m₀ - 1))).card := hcard_le
      _ = ∑ _j : Fin (m₀ - 1), 1 := by simp
      _ ≤ ∑ j : Fin (m₀ - 1), e (l ⟨p.val * m₀ + j.val, by
            have := Nat.mul_le_mul_right m₀ p.isLt; rw [Nat.succ_mul] at this; omega⟩) :=
          Finset.sum_le_sum fun j _ ↦ he_pos _
  have htarget := two_mul_choose_ge_target hq hkq hm0_ge hm0_le (by omega : r ≤ q)
  let K_num : ℝ := ∏ u : Fin m, (e (l u) : ℝ) ^ (e (l u))
  let D₂ : ℝ := ∏ u : Fin m, (W_val : ℝ) ^ (e (l u))
  let D₁ : ℝ := (2 : ℝ) ^ R * ((q : ℝ) - 1) ^ e' * ((q.choose m₀ : ℝ)) ^ e'' *
    ((q.choose r : ℝ)) ^ e'''
  have hQ_nn : (0 : ℝ) ≤ (alphabetSize q k : ℝ) := Nat.cast_nonneg _
  have hK_nn : (0 : ℝ) ≤ K_num :=
    Finset.prod_nonneg fun u _ ↦ pow_nonneg (Nat.cast_nonneg _) _
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hch_m0 : (0 : ℝ) < (q.choose m₀ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm0_le)
  have hch_r : (0 : ℝ) < (q.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hD₁_pos : 0 < D₁ := by dsimp [D₁]; positivity
  have hD_le : D₁ ≤ D₂ := by
    have hD₂_eq : D₂ = (W_val : ℝ) ^ (∑ u : Fin m, e (l u)) := by
      dsimp only [D₂]
      rw [Finset.prod_pow_eq_pow_sum]
    have h1 : (2 : ℝ) ^ R * (q.choose m₀ : ℝ) ^ e'' ≤ (W_val : ℝ) ^ e'' := by
      have h2_le : (2 : ℝ) ^ R ≤ (2 : ℝ) ^ e'' :=
        pow_le_pow_right₀ (by norm_num) hR_le_e''
      have hm0_le_W : (2 : ℝ) * (q.choose m₀ : ℝ) ≤ (W_val : ℝ) := by
        exact_mod_cast (le_max_left _ _).trans htarget
      calc (2 : ℝ) ^ R * (q.choose m₀ : ℝ) ^ e''
          ≤ (2 : ℝ) ^ e'' * (q.choose m₀ : ℝ) ^ e'' :=
            mul_le_mul_of_nonneg_right h2_le (pow_nonneg hch_m0.le _)
        _ = (2 * (q.choose m₀ : ℝ)) ^ e'' := (mul_pow _ _ _).symm
        _ ≤ (W_val : ℝ) ^ e'' := pow_le_pow_left₀ (by positivity) hm0_le_W _
    have h2 : ((q : ℝ) - 1) ^ e' ≤ (W_val : ℝ) ^ e' := by
      have hq1_le_W : (q : ℝ) - 1 ≤ (W_val : ℝ) := by
        have hnat : q - 1 ≤ W_val := ((le_max_right _ _).trans (le_max_right _ _)).trans htarget
        have := (Nat.cast_le (α := ℝ)).mpr hnat
        rwa [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at this
      exact pow_le_pow_left₀ hq1_pos.le hq1_le_W _
    have h3 : (q.choose r : ℝ) ^ e''' ≤ (W_val : ℝ) ^ e''' := by
      have hr_le_W : (q.choose r : ℝ) ≤ (W_val : ℝ) := by
        exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans htarget
      exact pow_le_pow_left₀ hch_r.le hr_le_W _
    rw [hD₂_eq, ← he_split]
    dsimp only [D₁]
    calc (2 : ℝ) ^ R * ((q : ℝ) - 1) ^ e' * (q.choose m₀ : ℝ) ^ e'' * (q.choose r : ℝ) ^ e'''
        = ((2 : ℝ) ^ R * (q.choose m₀ : ℝ) ^ e'') *
            (((q : ℝ) - 1) ^ e' * (q.choose r : ℝ) ^ e''') := by ring
      _ ≤ (W_val : ℝ) ^ e'' * ((W_val : ℝ) ^ e' * (W_val : ℝ) ^ e''') :=
          mul_le_mul h1
            (mul_le_mul h2 h3 (pow_nonneg hch_r.le _) (pow_nonneg (Nat.cast_nonneg _) _))
            (by positivity) (pow_nonneg (Nat.cast_nonneg _) _)
      _ = (W_val : ℝ) ^ (e'' + (e' + e''')) := by rw [pow_add, pow_add]
  exact asymptotic_le_of_denom_le hQ_nn hK_nn hD₁_pos hD_le hmain

end Subsection411

end Papers.arxiv_2602_16406
