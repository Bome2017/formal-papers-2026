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

public import Papers.arxiv_2602_16406.Defs
public import Papers.arxiv_2602_16406.SchalkwijkCoding

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $(1,0,\ldots,0)$-Composite-Error Correcting Codes

Formalization of Section 6.1 of *Bounds and Constructions of Codes for Ordered Composite DNA
Sequences* (`arXiv:2602.16406v1`): Dollma et al.'s $(1,0,\ldots,0)$-CECC construction via inner
codes $\mathcal{C}(l)$, exact cardinality `(20)`, explicit lower bound `(21)`, linear-time encoder
`encDoll` (Algorithm 3) and decoder `decDoll` (Algorithm 4), extension to arbitrary alphabets
$q \ge 2$, and a counterexample showing why naive `- k_0` fails under Section 2's fixed ordering.

## Main declarations

* `dollInnerCode`, `card_dollInnerCode`, `two_pow_le_two_mul_add_one_mul_card_dollInnerCode`,
  `dollInnerErrorCorrect`, `dollInnerErrorCorrect_eq`, `dollInnerCode_singleError`: inner binary
  codes $\mathcal{C}(0) = \{\epsilon\}$, $\mathcal{C}(1) = \{1\}$, $\mathcal{C}(2) = \{11\}$,
  and shortened Hamming codes `hammingShortenedCode l hl` for $l \ge 3$.
* `dollHighPos`, `dollProj`, `dollCode`, `dollRecover`, `isSubCECC_dollCode`,
  `isSubCECC_dollCode'`, `card_dollCode`, `card_dollCode_lower_nat`, `card_dollCode_lower_real`:
  binary Doll-style code, $(1,0,\ldots,0)$-CECC proof, `(20)`, and `(21)`.
* `dollMessageLen`, `pow_dollMessageLen_le_card_dollCode`, `encDoll`, `encDoll_mem_dollCode`,
  `decDoll`, `decDoll_encDoll_eq_of_subError`, `decDoll_encDoll`: message length $m$, Algorithm 3
  (`encDoll`), and Algorithm 4 (`decDoll`) recovering `msg` under any $(1,0,\ldots,0)$ error.
* `qaryA1`, `qaryA2`, `qaryA2EquivFin`, `dollCodeQ`, `dollRecoverQ`, `isSubCECC_dollCodeQ`,
  `card_dollCodeQ`, `qarySingleSubCode`, `dollCodeQ_concrete_isSubCECC`: nonbinary $q \ge 2$
  extension and concrete $Q$-ary single-substitution code family.
* `radixImage_three_three`, `qaryA1Fin_three_three`, `qaryA2Fin_three_three`,
  `qaryA2_sub_min_not_lt_card_33`: concrete counterexample at $q = 3, k = 3$ ($9 - 2 = 7 \ge 7$)
  refuting `- k_0` under Section 2's fixed order.

## Source correspondence

* `main.tex`, Section 6.1 (`\label{sec_10CECC}`, lines 1286–1474):
  * Construction of $\mathcal{C}_{\mathrm{Doll}}$, `(20)` (`eq_sizeDoll`), and `(21)`
    (`eq_lowerboundDoll`, lines 1294–1315).
  * Algorithms 3 (`\label{alg_encoder10CECC}`) and 4 (`\label{alg_decoder10CECC}`, lines
    1317–1459).
  * Extension to larger alphabets $q \ge 2$ (lines 1461–1473).

## Formalization notes

In `arXiv:2602.16406v1` (Section 6.1, line 1471), subtracting $k_0 = \min(\mathcal{A}_2)$ from
symbols in $\mathcal{A}_2 \subseteq \Sigma_{Q_{q,k}}$ does not map into $\Sigma_Q$
($Q = |\mathcal{A}_2|$) under Section 2's fixed radix ordering when $q \ge 3$ and $k \ge 3$;
e.g., at $q = 3, k = 3$, $\mathcal{A}_1$ maps to $\{0, 1, 4\} \subseteq \Sigma_{10}$, $k_0 = 2$,
$Q = 7$, and $9 \in \mathcal{A}_2$ satisfies $9 - k_0 = 7 \notin \Sigma_7$. Replacing subtraction by
canonical order-preserving bijection `qaryA2EquivFin` repairs the construction for all $q \ge 2$.
-/

@[expose] public section

namespace Papers.arxiv_2602_16406

open Finset

private lemma finTwo_eq_zero_or_one (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp

private lemma orderEmbOfFin_eq_of_eq {α : Type*} [LinearOrder α] {s₁ s₂ : Finset α}
    {m₁ m₂ : ℕ} (hs : s₁ = s₂) (hm : m₁ = m₂) (h₁ : s₁.card = m₁) (h₂ : s₂.card = m₂)
    (i : Fin m₁) : s₁.orderEmbOfFin h₁ i = s₂.orderEmbOfFin h₂ (i.cast hm) := by
  subst hs; subst hm; rfl

private lemma orderEmbOfFin_symm_apply {α : Type*} [LinearOrder α] {s : Finset α} {m : ℕ}
    (hs : s.card = m) {x : α} (hx : x ∈ s) :
    s.orderEmbOfFin hs ((s.orderIsoOfFin hs).symm ⟨x, hx⟩) = x := by
  let iso := s.orderIsoOfFin hs; change (iso (iso.symm ⟨x, hx⟩)).1 = x; simp

private lemma orderIsoOfFin_symm_orderEmbOfFin {α : Type*} [LinearOrder α] {s : Finset α} {m : ℕ}
    (hs : s.card = m) (t : Fin m) :
    (s.orderIsoOfFin hs).symm ⟨s.orderEmbOfFin hs t, Finset.orderEmbOfFin_mem s hs t⟩ = t :=
  (s.orderIsoOfFin hs).symm_apply_apply t

private lemma card_eq_sum_card_filter_le {α : Type*} (S : Finset α)
    (f : α → ℕ) (n : ℕ) (hf : ∀ x ∈ S, f x ≤ n) :
    S.card = ∑ l ∈ Finset.range (n + 1), (S.filter fun x ↦ f x = l).card := by
  classical
  rw [← Finset.card_biUnion]
  · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    exact ⟨fun hx ↦ ⟨f x, Nat.lt_succ_of_le (hf x hx), hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
  · intro l₁ _ l₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro x h₁ h₂; exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)

private lemma card_sdiff_univ {n : ℕ} (S : Finset (Fin n)) :
    (Finset.univ \ S).card = n - S.card := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]

/-- Binary indicator vector `Fin n → Fin 2` of a finset `S : Finset (Fin n)`. -/
def posMask {n : ℕ} (S : Finset (Fin n)) : Fin n → Fin 2 := fun j ↦ if j ∈ S then 1 else 0

@[simp]
lemma onePositions_posMask {n : ℕ} (S : Finset (Fin n)) : onePositions (posMask S) = S := by
  ext j; simp [posMask]

lemma mem_constWeightVecs_posMask {n : ℕ} (S : Finset (Fin n)) :
    posMask S ∈ constWeightVecs n S.card := by
  rw [mem_constWeightVecs, ← card_onePositions, onePositions_posMask]

private lemma orderEmb_posMask_idx {n l : ℕ} (S : Finset (Fin n)) (hl : S.card = l)
    {h1 : (onePositions (posMask S)).card = l} {j : Fin n} (hj : j ∈ S) :
    S.orderEmbOfFin rfl ((((onePositions (posMask S)).orderIsoOfFin h1).symm
      ⟨j, by simpa [posMask] using hj⟩).cast hl.symm) = j := by
  let t := ((onePositions (posMask S)).orderIsoOfFin h1).symm ⟨j, by simpa [posMask] using hj⟩
  have hcast : (t.cast hl.symm).cast hl = t := Fin.ext rfl
  rw [orderEmbOfFin_eq_of_eq (onePositions_posMask _).symm hl rfl h1, hcast]
  exact orderEmbOfFin_symm_apply h1 (by simpa [posMask] using hj)

private lemma orderEmb_sdiff_posMask {n l : ℕ} (mask : constWeightVecs n l)
    {S : Finset (Fin n)} (hS : S = onePositions mask.1) (t : Fin (n - l))
    (h0a : (Finset.univ \ onePositions (posMask S)).card = n - l)
    (h0b : (Finset.univ \ onePositions mask.1).card = n - l) :
    (Finset.univ \ onePositions (posMask S)).orderEmbOfFin h0a t =
      (Finset.univ \ onePositions mask.1).orderEmbOfFin h0b t := by
  have hsdiff : Finset.univ \ onePositions (posMask S) = Finset.univ \ onePositions mask.1 := by
    rw [onePositions_posMask, hS]
  exact orderEmbOfFin_eq_of_eq hsdiff rfl h0a h0b t

/-! ### 1. Binary inner code family $\mathcal{C}(l)$ -/

section DollInnerCode

/-- The family of binary single-error-correcting inner codes $\mathcal{C}(l)$ (`l. 1303`, `1312`):
$\mathcal{C}(0) = \{\epsilon\}$, $\mathcal{C}(1) = \{1\}$, $\mathcal{C}(2) = \{11\}$, and
for $l \ge 3$, the shortened binary Hamming code `hammingShortenedCode l hl`. -/
def dollInnerCode (l : ℕ) : Finset (Fin l → Fin 2) :=
  if hl : 3 ≤ l then
    Finset.univ.filter fun v ↦
      Matrix.mulVec (hammingShortenedParityMatrix l hl) (finTwoVecEquivZModTwo l v) = 0
  else if hl0 : l = 0 then {fun j ↦ Fin.elim0 (hl0 ▸ j)} else {fun _ ↦ 1}

lemma mem_dollInnerCode_of_ge {l : ℕ} (hl : 3 ≤ l) {v : Fin l → Fin 2} :
    v ∈ dollInnerCode l ↔ finTwoVecEquivZModTwo l v ∈ hammingShortenedCode l hl := by
  simp only [dollInnerCode, hl, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hammingShortenedCode_def, Matrix.mem_checkedBy_iff]

lemma card_dollInnerCode (l : ℕ) :
    (dollInnerCode l).card = if 3 ≤ l then 2 ^ (l - hammingRedundancy l) else 1 := by
  classical
  by_cases hl : 3 ≤ l
  · simp only [hl, ↓reduceIte]
    have hfilt : dollInnerCode l = Finset.univ.filter fun v : Fin l → Fin 2 ↦
        finTwoVecEquivZModTwo l v ∈ hammingShortenedCode l hl := by
      ext v; simp [mem_dollInnerCode_of_ge hl]
    have hbij : (Finset.univ.filter fun v : Fin l → Fin 2 ↦
        finTwoVecEquivZModTwo l v ∈ hammingShortenedCode l hl).card =
        Fintype.card (hammingShortenedCode l hl) := by
      symm; rw [← Fintype.card_coe]
      exact Fintype.card_congr
        ⟨fun x ↦ ⟨(finTwoVecEquivZModTwo l).symm x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [(finTwoVecEquivZModTwo l).apply_symm_apply]; exact x.2⟩⟩,
         fun v ↦ ⟨finTwoVecEquivZModTwo l v.1, (Finset.mem_filter.mp v.2).2⟩,
         fun x ↦ Subtype.ext ((finTwoVecEquivZModTwo l).apply_symm_apply x.1),
         fun v ↦ Subtype.ext ((finTwoVecEquivZModTwo l).symm_apply_apply v.1)⟩
    rw [hfilt, hbij, ← Nat.card_eq_fintype_card, natCard_hammingShortenedCode l hl]
  · simp only [dollInnerCode, hl, ↓reduceDIte, ↓reduceIte]; split_ifs <;> simp

/-- Key cardinality lower bound $2^l \le 2(l + 1)|\mathcal{C}(l)|$ valid for all `l : ℕ`. -/
theorem two_pow_le_two_mul_add_one_mul_card_dollInnerCode (l : ℕ) :
    2 ^ l ≤ 2 * (l + 1) * (dollInnerCode l).card := by
  rw [card_dollInnerCode]
  by_cases hl : 3 ≤ l
  · simp only [hl, ↓reduceIte]
    rw [show 2 ^ l = 2 ^ hammingRedundancy l * 2 ^ (l - hammingRedundancy l) by
      rw [← pow_add, Nat.add_sub_cancel' (hammingRedundancy_lt_self hl).le]]
    exact Nat.mul_le_mul_right _ (two_pow_hammingRedundancy_lt (by omega)).le
  · simp only [hl, ↓reduceIte, mul_one]; interval_cases l <;> decide

/-- Single-error-correcting decoder for `dollInnerCode l`. -/
def dollInnerErrorCorrect (l : ℕ) (d : Fin l → Fin 2) : Fin l → Fin 2 :=
  if hl : 3 ≤ l then
    (finTwoVecEquivZModTwo l).symm (hammingErrorCorrect l hl (finTwoVecEquivZModTwo l d))
  else if hl0 : l = 0 then fun j ↦ Fin.elim0 (hl0 ▸ j) else fun _ ↦ 1

theorem dollInnerErrorCorrect_eq {l : ℕ} {c d : Fin l → Fin 2}
    (hc : c ∈ dollInnerCode l) (hd : hammingDist c d ≤ 1) :
    dollInnerErrorCorrect l d = c := by
  by_cases hl : 3 ≤ l
  · rw [mem_dollInnerCode_of_ge hl] at hc; rw [← finTwoVecEquivZModTwo_hammingDist c d] at hd
    simp only [dollInnerErrorCorrect, hl, ↓reduceDIte, hammingErrorCorrect_eq hl hc hd]
    exact (finTwoVecEquivZModTwo l).symm_apply_apply c
  · simp only [dollInnerCode, hl, ↓reduceDIte] at hc
    simp only [dollInnerErrorCorrect, hl, ↓reduceDIte]
    split_ifs at hc with hl0 <;> simp only [hl0, ↓reduceDIte] <;>
      exact (Finset.mem_singleton.mp hc).symm

theorem dollInnerCode_singleError {l : ℕ} {c₁ c₂ d : Fin l → Fin 2}
    (hc₁ : c₁ ∈ dollInnerCode l) (hc₂ : c₂ ∈ dollInnerCode l)
    (hd₁ : hammingDist c₁ d ≤ 1) (hd₂ : hammingDist c₂ d ≤ 1) : c₁ = c₂ :=
  (dollInnerErrorCorrect_eq hc₁ hd₁).symm.trans (dollInnerErrorCorrect_eq hc₂ hd₂)

end DollInnerCode

/-! ### 2. Binary Doll-style code $\mathcal{C}_{\mathrm{Doll}}$, `(20)`, and `(21)` -/

section DollCode

/-- Canonical binary ordered letter $\sigma \in \Phi_{2,k}$ of `1`-weight `w : Fin (k + 1)`. -/
def binaryOrderedLetter (k : ℕ) (w : Fin (k + 1)) : OrderedLetter 2 k where
  vec i := if i.val < k - w.val then 0 else 1
  mono i j hij := by
    dsimp only; split_ifs <;> first
      | exact le_rfl | exact Fin.zero_le _ | (have := Fin.le_def.mp hij; omega)

lemma letterWeight_one_binaryOrderedLetter (k : ℕ) (w : Fin (k + 1)) :
    letterWeight 1 (binaryOrderedLetter k w).vec = w.val := by
  have hi_ge : ∀ i : Fin k, (binaryOrderedLetter k w).vec i = 1 → k - w.val ≤ i.val := by
    intro i hi; by_contra hlt
    have h0 : (binaryOrderedLetter k w).vec i = 0 := by
      dsimp only [binaryOrderedLetter]; split_ifs with h <;> [rfl; omega]
    rw [h0] at hi; simp at hi
  rw [letterWeight_def, ← Fintype.card_fin w.val, ← Finset.card_univ]
  refine Finset.card_bij
    (fun i hi ↦ (⟨i.val - (k - w.val), by
      have := hi_ge i (Finset.mem_filter.mp hi).2; have := i.isLt; have := w.isLt; omega⟩ :
      Fin w.val))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i₁ hi₁ i₂ hi₂ h ↦ Fin.ext (by
      have h1 := hi_ge i₁ (Finset.mem_filter.mp hi₁).2
      have h2 := hi_ge i₂ (Finset.mem_filter.mp hi₂).2; have := Fin.mk.inj h; omega))
    (fun t _ ↦ ⟨⟨k - w.val + t.val, by have := w.isLt; have := t.isLt; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp only [binaryOrderedLetter]; split_ifs with h <;> [omega; rfl]⟩,
      Fin.ext (by dsimp; omega)⟩)

lemma binaryOrderedLetter_letterWeight_one (k : ℕ) (σ : OrderedLetter 2 k) :
    binaryOrderedLetter k
      ⟨letterWeight 1 σ.vec, Nat.lt_succ_of_le (letterWeight_le_length _ _)⟩ = σ := by
  apply (orderedLetterEquivFin 2 k (by decide)).injective; ext
  rw [orderedLetterEquivFin_two, orderedLetterEquivFin_two, letterWeight_one_binaryOrderedLetter]

/-- Positions in `s : OrderedSeq 2 k n` carrying symbol `k - 1` or `k` (`l. 1303`). -/
def dollHighPos (k : ℕ) {n : ℕ} (s : OrderedSeq 2 k n) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ k - 1 ≤ letterWeight 1 (s j).vec

/-- Projection $\mathcal{F}(\mathbf{s})$ replacing `k - 1 ↦ 0` and `k ↦ 1` (`l. 1303`). -/
def dollProj (k : ℕ) {n : ℕ} (s : OrderedSeq 2 k n) : Fin (dollHighPos k s).card → Fin 2 :=
  fun t ↦ if letterWeight 1 (s ((dollHighPos k s).orderEmbOfFin rfl t)).vec = k then 1 else 0

/-- Doll-style $(1,0,\ldots,0)$-CECC $\mathcal{C}_{\mathrm{Doll}}$ (`l. 1305`). -/
def dollCode (k n : ℕ) : Finset (OrderedSeq 2 k n) :=
  Finset.univ.filter fun s ↦ dollProj k s ∈ dollInnerCode (dollHighPos k s).card

private lemma mem_dollHighPos_iff {k n : ℕ} (hk : 1 ≤ k) (s : OrderedSeq 2 k n) (j : Fin n) :
    j ∈ dollHighPos k s ↔ ∀ i : Fin k, 0 < i.val → (s j).vec i = 1 := by
  constructor
  · intro hj i hi
    have hwt : k - 1 ≤ letterWeight 1 (s j).vec := (Finset.mem_filter.mp hj).2
    by_contra hne
    have hi0 : (s j).vec i = 0 := (finTwo_eq_zero_or_one _).resolve_right hne
    have h00 : (s j).vec ⟨0, hk⟩ = 0 :=
      le_antisymm (((s j).mono (Fin.le_def.mpr (Nat.zero_le _))).trans_eq hi0) (Fin.zero_le _)
    have hsub : (Finset.univ.filter fun t : Fin k ↦ (s j).vec t = 1) ⊆
        Finset.univ \ {⟨0, hk⟩, i} := fun t ht ↦ by
      rw [Finset.mem_filter] at ht; refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl) <;> simp_all
    have hne0 : (⟨0, hk⟩ : Fin k) ≠ i := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    have hcard : (Finset.univ \ ({⟨0, hk⟩, i} : Finset (Fin k))).card = k - 2 := by
      rw [card_sdiff_univ, Finset.card_pair hne0]
    have hle := (Finset.card_le_card hsub).trans_eq hcard
    rw [← letterWeight_def] at hle; have := i.isLt; omega
  · intro h; rw [dollHighPos, Finset.mem_filter]; refine ⟨Finset.mem_univ j, ?_⟩
    by_cases hk1 : k = 1
    · subst hk1; omega
    · have hsub : Finset.univ \ ({⟨0, hk⟩} : Finset (Fin k)) ⊆
          Finset.univ.filter fun i : Fin k ↦ (s j).vec i = 1 := fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, h i (Nat.pos_of_ne_zero fun hz ↦
          (Finset.mem_sdiff.mp hi).2 (Finset.mem_singleton.mpr (Fin.ext hz)))⟩
      have hcard : (Finset.univ \ ({⟨0, hk⟩} : Finset (Fin k))).card = k - 1 := by
        rw [card_sdiff_univ, Finset.card_singleton]
      simpa [letterWeight_def, hcard] using Finset.card_le_card hsub

private lemma vec_zero_eq_one_iff_letterWeight_eq {k : ℕ} (hk : 1 ≤ k) (σ : OrderedLetter 2 k) :
    σ.vec ⟨0, hk⟩ = 1 ↔ letterWeight 1 σ.vec = k := by
  constructor
  · intro h0
    have hfilt : (Finset.univ.filter fun i : Fin k ↦ σ.vec i = 1) = Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact le_antisymm (Fin.le_last _) (h0 ▸ σ.mono (Fin.le_def.mpr (Nat.zero_le _)))
    rw [letterWeight_def, hfilt, Finset.card_univ, Fintype.card_fin]
  · intro hwt
    have hfilt : (Finset.univ.filter fun i : Fin k ↦ σ.vec i = 1) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa [letterWeight_def] using hwt)
    have hmem : (⟨0, hk⟩ : Fin k) ∈ Finset.univ.filter fun i : Fin k ↦ σ.vec i = 1 := by
      rw [hfilt]; exact Finset.mem_univ _
    exact (Finset.mem_filter.mp hmem).2

private lemma letterWeight_of_mem_dollHighPos {k : ℕ} (hk : 1 ≤ k) {σ : OrderedLetter 2 k}
    (hge : k - 1 ≤ letterWeight 1 σ.vec) :
    k - 1 + (σ.vec ⟨0, hk⟩).val = letterWeight 1 σ.vec := by
  have hle := letterWeight_le_length 1 σ.vec
  rcases finTwo_eq_zero_or_one (σ.vec ⟨0, hk⟩) with h0 | h1
  · have hne : letterWeight 1 σ.vec ≠ k := fun heq ↦ by
      have := (vec_zero_eq_one_iff_letterWeight_eq hk σ).mpr heq; rw [h0] at this; simp at this
    simp [h0]; omega
  · have heq := (vec_zero_eq_one_iff_letterWeight_eq hk σ).mp h1; simp [h1]; omega

private lemma dollProj_eq_rowZero {k n : ℕ} (hk : 1 ≤ k) (s : OrderedSeq 2 k n)
    (t : Fin (dollHighPos k s).card) :
    dollProj k s t = (s ((dollHighPos k s).orderEmbOfFin rfl t)).vec ⟨0, hk⟩ := by
  simp only [dollProj, ← vec_zero_eq_one_iff_letterWeight_eq hk]
  rcases finTwo_eq_zero_or_one ((s ((dollHighPos k s).orderEmbOfFin rfl t)).vec ⟨0, hk⟩) with
    h | h <;> simp [h]

private lemma rowZero_eq_zero_of_notMem_dollHighPos {k n : ℕ} (hk : 1 ≤ k)
    {s : OrderedSeq 2 k n} {j : Fin n} (hj : j ∉ dollHighPos k s) :
    (s j).vec ⟨0, hk⟩ = 0 := by
  rw [mem_dollHighPos_iff hk] at hj; push Not at hj; rcases hj with ⟨i, _, hi⟩
  have hi0 := (finTwo_eq_zero_or_one ((s j).vec i)).resolve_right hi
  exact le_antisymm (((s j).mono (Fin.le_def.mpr (Nat.zero_le _))).trans_eq hi0) (Fin.zero_le _)

lemma dollProj_cast_mem {k n m : ℕ} {s : OrderedSeq 2 k n}
    (hs : s ∈ dollCode k n) (hm : (dollHighPos k s).card = m) :
    (fun t : Fin m ↦ dollProj k s (t.cast hm.symm)) ∈ dollInnerCode m := by
  subst hm; exact (Finset.mem_filter.mp hs).2

/-- Direct decoder recovering `c ∈ dollCode k n` from any `(1,0,...,0)`-corrupted channel output
`y : Fin k → Fin n → Fin 2` (`ll. 1300`, `1387`, `1436–1445`). -/
def dollRecover (k n : ℕ) (hk : 1 ≤ k) (y : Fin k → Fin n → Fin 2) : OrderedSeq 2 k n :=
  let I := Finset.univ.filter fun j : Fin n ↦ ∀ i : Fin k, 0 < i.val → y i j = 1
  let u := dollInnerErrorCorrect I.card fun t ↦ y ⟨0, hk⟩ (I.orderEmbOfFin rfl t)
  fun j ↦
    if hj : j ∈ I then
      let t := (I.orderIsoOfFin rfl).symm ⟨j, hj⟩
      binaryOrderedLetter k ⟨k - 1 + (u t).val, by have := (u t).isLt; omega⟩
    else if hm : Monotone (fun i : Fin k ↦ if i.val = 0 then 0 else y i j) then
      ⟨fun i ↦ if i.val = 0 then 0 else y i j, hm⟩
    else binaryOrderedLetter k ⟨0, by omega⟩

theorem dollRecover_eq {k n : ℕ} (hk : 1 ≤ k) {c : OrderedSeq 2 k n} (hc : c ∈ dollCode k n)
    {y : Fin k → Fin n → Fin 2}
    (hy : ∀ i : Fin k, hammingDist (seqRow c i) (y i) ≤ (if i.val = 0 then 1 else 0)) :
    dollRecover k n hk y = c := by
  have hy_pos : ∀ i : Fin k, 0 < i.val → y i = seqRow c i := fun i hi ↦
    (hammingDist_eq_zero.mp (by simpa [Nat.ne_of_gt hi] using hy i)).symm
  let I := Finset.univ.filter fun j : Fin n ↦ ∀ i : Fin k, 0 < i.val → y i j = 1
  have hI : I = dollHighPos k c := by
    ext j; simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, mem_dollHighPos_iff hk]
    exact forall₂_congr fun i hi ↦ by rw [hy_pos i hi, seqRow_apply]
  let u₀ : Fin I.card → Fin 2 := fun t ↦ dollProj k c (t.cast (congrArg Finset.card hI))
  have hu₀_mem : u₀ ∈ dollInnerCode I.card := dollProj_cast_mem hc (congrArg Finset.card hI).symm
  let d : Fin I.card → Fin 2 := fun t ↦ y ⟨0, hk⟩ (I.orderEmbOfFin rfl t)
  have hy0 : hammingDist (seqRow c ⟨0, hk⟩) (y ⟨0, hk⟩) ≤ 1 := by simpa using hy ⟨0, hk⟩
  have hdist : hammingDist u₀ d ≤ 1 := by
    refine le_trans ?_ hy0; simp only [hammingDist]
    refine Finset.card_le_card_of_injOn (fun t ↦ I.orderEmbOfFin rfl t) (fun t ht ↦ ?_)
      ((I.orderEmbOfFin rfl).injective.injOn)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    have hu_eq : u₀ t = seqRow c ⟨0, hk⟩ (I.orderEmbOfFin rfl t) := by
      simp only [u₀, dollProj_eq_rowZero hk, seqRow_apply]
      rw [orderEmbOfFin_eq_of_eq hI.symm (congrArg Finset.card hI).symm rfl rfl]; rfl
    rwa [← hu_eq]
  have hu_eq : dollInnerErrorCorrect I.card d = u₀ := dollInnerErrorCorrect_eq hu₀_mem hdist
  funext j; dsimp only [dollRecover]; change (if hj : j ∈ I then _ else _) = c j
  by_cases hj : j ∈ I
  · simp only [hj, ↓reduceDIte]
    have hidx : (dollHighPos k c).orderEmbOfFin rfl
        (((I.orderIsoOfFin rfl).symm ⟨j, hj⟩).cast (congrArg Finset.card hI)) = j := by
      rw [← orderEmbOfFin_eq_of_eq hI (congrArg Finset.card hI) rfl rfl,
        orderEmbOfFin_symm_apply rfl hj]
    have hu_j : u₀ ((I.orderIsoOfFin rfl).symm ⟨j, hj⟩) = (c j).vec ⟨0, hk⟩ := by
      simp only [u₀, dollProj_eq_rowZero hk, hidx]
    have hfin : (⟨k - 1 + (dollInnerErrorCorrect I.card d
          ((I.orderIsoOfFin rfl).symm ⟨j, hj⟩)).val,
          by have := (dollInnerErrorCorrect I.card d
            ((I.orderIsoOfFin rfl).symm ⟨j, hj⟩)).isLt; omega⟩ : Fin (k + 1)) =
        ⟨letterWeight 1 (c j).vec, Nat.lt_succ_of_le (letterWeight_le_length _ _)⟩ := by
      apply Fin.ext; dsimp only; rw [hu_eq, hu_j]
      exact letterWeight_of_mem_dollHighPos hk
        (Finset.mem_filter.mp (hI ▸ hj : j ∈ dollHighPos k c)).2
    rw [hfin, binaryOrderedLetter_letterWeight_one]
  · simp only [hj, ↓reduceDIte]
    have hvec : (fun i : Fin k ↦ if i.val = 0 then (0 : Fin 2) else y i j) = (c j).vec := by
      ext i; by_cases hi : i.val = 0
      · rw [show i = ⟨0, hk⟩ from Fin.ext hi]
        simp [rowZero_eq_zero_of_notMem_dollHighPos hk (hI ▸ hj)]
      · simp [hi, hy_pos i (Nat.pos_of_ne_zero hi), seqRow_apply]
    have hmono : Monotone (fun i : Fin k ↦ if i.val = 0 then (0 : Fin 2) else y i j) := by
      rw [hvec]; exact (c j).mono
    simp only [hmono, ↓reduceDIte]; exact OrderedLetter.ext hvec

/-- `dollCode k n` is a $(1,0,\ldots,0)$-CECC for all `k, n` (`l. 1306`). -/
theorem isSubCECC_dollCode (k n : ℕ) :
    IsSubCECC (fun t : Fin k ↦ if t.val = 0 then 1 else 0) (dollCode k n) := by
  intro c₁ hc₁ c₂ hc₂ y hy₁ hy₂
  by_cases hk : 1 ≤ k
  · exact (dollRecover_eq hk hc₁ hy₁).symm.trans (dollRecover_eq hk hc₂ hy₂)
  · have hk0 : k = 0 := by omega
    subst hk0; exact OrderedSeq.ext_rows fun i ↦ Fin.elim0 i

/-- `[NeZero k]` variant of `isSubCECC_dollCode` matching `if t = 0 then 1 else 0`. -/
theorem isSubCECC_dollCode' (k n : ℕ) [NeZero k] :
    IsSubCECC (fun t : Fin k ↦ if t = 0 then 1 else 0) (dollCode k n) := by
  have h : (fun t : Fin k ↦ if t = 0 then 1 else 0) =
      (fun t : Fin k ↦ if t.val = 0 then 1 else 0) :=
    funext fun t ↦ by simp only [Fin.ext_iff, Fin.val_zero]
  rw [h]; exact isSubCECC_dollCode k n

/-- Assemble a sequence in `OrderedSeq 2 k n` from high-position mask, inner vector, and low
symbols (`ll. 1319–1326`). -/
def dollAssemble (k n l : ℕ) (hk : 1 ≤ k) (mask : constWeightVecs n l)
    (u : Fin l → Fin 2) (z : Fin (n - l) → Fin (k - 1)) : OrderedSeq 2 k n :=
  let h1 : (onePositions mask.1).card = l := by
    rw [card_onePositions, mem_constWeightVecs.mp mask.2]
  let h0 : (Finset.univ \ onePositions mask.1).card = n - l := by rw [card_sdiff_univ, h1]
  fun j ↦
    if hj : j ∈ onePositions mask.1 then
      let t := ((onePositions mask.1).orderIsoOfFin h1).symm ⟨j, hj⟩
      binaryOrderedLetter k ⟨k - 1 + (u t).val, by have := (u t).isLt; omega⟩
    else
      let t := ((Finset.univ \ onePositions mask.1).orderIsoOfFin h0).symm
        ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩
      binaryOrderedLetter k ⟨(z t).val, by have := (z t).isLt; omega⟩

lemma dollHighPos_dollAssemble {k n l : ℕ} (hk : 1 ≤ k) (mask : constWeightVecs n l)
    (u : Fin l → Fin 2) (z : Fin (n - l) → Fin (k - 1)) :
    dollHighPos k (dollAssemble k n l hk mask u z) = onePositions mask.1 := by
  ext j; simp only [dollHighPos, Finset.mem_filter, Finset.mem_univ, true_and, dollAssemble]
  split_ifs with hj
  · simp only [letterWeight_one_binaryOrderedLetter, hj, iff_true]; omega
  · simp only [letterWeight_one_binaryOrderedLetter, hj, iff_false, not_le]; exact Fin.is_lt _

lemma dollProj_dollAssemble {k n l : ℕ} (hk : 1 ≤ k) (mask : constWeightVecs n l)
    (u : Fin l → Fin 2) (z : Fin (n - l) → Fin (k - 1)) (t : Fin l) :
    dollProj k (dollAssemble k n l hk mask u z)
      (t.cast (by rw [dollHighPos_dollAssemble, card_onePositions,
        mem_constWeightVecs.mp mask.2])) = u t := by
  let s := dollAssemble k n l hk mask u z
  have h1 : (onePositions mask.1).card = l := by
    rw [card_onePositions, mem_constWeightVecs.mp mask.2]
  have hpos := dollHighPos_dollAssemble hk mask u z
  have hm : (dollHighPos k s).card = l := by rw [hpos, h1]
  have hemb := orderEmbOfFin_eq_of_eq hpos hm rfl h1 (t.cast hm.symm)
  have hcast : (t.cast hm.symm).cast hm = t := Fin.ext rfl
  simp only [dollProj]
  change (if letterWeight 1 (s ((dollHighPos k s).orderEmbOfFin rfl
      (t.cast hm.symm))).vec = k then 1 else 0) = u t
  rw [hemb, hcast]
  have hjmem := Finset.orderEmbOfFin_mem (onePositions mask.1) h1 t
  simp only [s, dollAssemble, hjmem, ↓reduceDIte, orderIsoOfFin_symm_orderEmbOfFin,
    letterWeight_one_binaryOrderedLetter]
  rcases finTwo_eq_zero_or_one (u t) with h | h <;> simp [h] <;> omega

lemma dollAssemble_mem_dollCode {k n l : ℕ} (hk : 1 ≤ k) (mask : constWeightVecs n l)
    {u : Fin l → Fin 2} (hu : u ∈ dollInnerCode l) (z : Fin (n - l) → Fin (k - 1)) :
    dollAssemble k n l hk mask u z ∈ dollCode k n := by
  rw [dollCode, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
  have hc : (dollHighPos k (dollAssemble k n l hk mask u z)).card = l := by
    rw [dollHighPos_dollAssemble, card_onePositions, mem_constWeightVecs.mp mask.2]
  have hcast : ∀ (m : ℕ) (hm : m = l) (f : Fin m → Fin 2),
      (∀ t : Fin m, f t = u (t.cast hm)) → f ∈ dollInnerCode m := by
    intro m hm f hf; subst hm; convert hu using 1; exact funext hf
  exact hcast _ hc _ fun t ↦ dollProj_dollAssemble hk mask u z (t.cast hc)

/-- Fiber bijection between weight-`l` codewords of `dollCode k n` and
`constWeightVecs n l × dollInnerCode l × (Fin (n - l) → Fin (k - 1))` (`l. 1319`). -/
def dollFiberEquiv (k n l : ℕ) (hk : 1 ≤ k) :
    {s : OrderedSeq 2 k n // s ∈ dollCode k n ∧ (dollHighPos k s).card = l} ≃
      constWeightVecs n l × dollInnerCode l × (Fin (n - l) → Fin (k - 1)) where
  toFun s :=
    let maskVec := posMask (dollHighPos k s.1)
    have h0 : (Finset.univ \ onePositions maskVec).card = n - l := by
      rw [card_sdiff_univ, onePositions_posMask, s.2.2]
    let u : Fin l → Fin 2 := fun t ↦ dollProj k s.1 (t.cast s.2.2.symm)
    let z : Fin (n - l) → Fin (k - 1) := fun t ↦
      ⟨letterWeight 1 (s.1 ((Finset.univ \ onePositions maskVec).orderEmbOfFin h0 t)).vec, by
        have hnot := (Finset.mem_sdiff.mp
          (Finset.orderEmbOfFin_mem (Finset.univ \ onePositions maskVec) h0 t)).2
        have hnot' : (Finset.univ \ onePositions maskVec).orderEmbOfFin h0 t ∉
            dollHighPos k s.1 := fun hm ↦ hnot (by simpa [maskVec] using hm)
        simp only [dollHighPos, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot'
        exact hnot'⟩
    (⟨maskVec, s.2.2 ▸ mem_constWeightVecs_posMask _⟩, ⟨u, dollProj_cast_mem s.2.1 s.2.2⟩, z)
  invFun p :=
    ⟨dollAssemble k n l hk p.1 p.2.1.1 p.2.2,
      dollAssemble_mem_dollCode hk p.1 p.2.1.2 p.2.2,
      by rw [dollHighPos_dollAssemble, card_onePositions, mem_constWeightVecs.mp p.1.2]⟩
  left_inv s := by
    apply Subtype.ext; funext j; dsimp only [dollAssemble]
    have h0' : (Finset.univ \ onePositions (posMask (dollHighPos k s.1))).card = n - l := by
      rw [card_sdiff_univ, onePositions_posMask, s.2.2]
    by_cases hj' : j ∈ onePositions (posMask (dollHighPos k s.1))
    · rw [dite_eq_left hj']
      have hj : j ∈ dollHighPos k s.1 := by simpa using hj'
      have h1' : (onePositions (posMask (dollHighPos k s.1))).card = l := by
        rw [onePositions_posMask, s.2.2]
      have hu_eq : dollProj k s.1 ((((onePositions (posMask (dollHighPos k s.1))).orderIsoOfFin
          h1').symm ⟨j, hj'⟩).cast s.2.2.symm) = (s.1 j).vec ⟨0, hk⟩ := by
        rw [dollProj_eq_rowZero hk, orderEmb_posMask_idx _ s.2.2 hj]
      refine Eq.trans ?_ (binaryOrderedLetter_letterWeight_one k (s.1 j))
      congr 1; apply Fin.ext; dsimp only; rw [hu_eq]
      exact letterWeight_of_mem_dollHighPos hk (Finset.mem_filter.mp hj).2
    · rw [dite_eq_right hj']
      refine Eq.trans ?_ (binaryOrderedLetter_letterWeight_one k (s.1 j))
      congr 1; apply Fin.ext; dsimp only
      rw [orderEmbOfFin_symm_apply h0' (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj'⟩)]
  right_inv p := by
    rcases p with ⟨mask, u, z⟩; have hpos := dollHighPos_dollAssemble hk mask u.1 z
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · apply Subtype.ext; funext j; dsimp only [posMask]; rw [hpos]
      rcases finTwo_eq_zero_or_one (mask.1 j) with h | h <;> simp [h]
    · apply Subtype.ext; funext t; exact dollProj_dollAssemble hk mask u.1 z t
    · funext t; apply Fin.ext; dsimp only
      have h0b : (Finset.univ \ onePositions mask.1).card = n - l := by
        rw [card_sdiff_univ, card_onePositions, mem_constWeightVecs.mp mask.2]
      rw [orderEmb_sdiff_posMask mask hpos t _ h0b]
      have hjnot := (Finset.mem_sdiff.mp
        (Finset.orderEmbOfFin_mem (Finset.univ \ onePositions mask.1) h0b t)).2
      simp only [dollAssemble, hjnot, ↓reduceDIte, orderIsoOfFin_symm_orderEmbOfFin,
        letterWeight_one_binaryOrderedLetter]

/-- **Equation (20) (`eq_sizeDoll`, l. 1309)**: exact cardinality of `dollCode k n`. -/
theorem card_dollCode {k n : ℕ} (hk : 1 ≤ k) :
    (dollCode k n).card =
      ∑ l ∈ Finset.range (n + 1), n.choose l * (k - 1) ^ (n - l) * (dollInnerCode l).card := by
  classical
  rw [card_eq_sum_card_filter_le (dollCode k n) (fun s ↦ (dollHighPos k s).card) n
    (fun s _ ↦ by simpa using Finset.card_le_univ (dollHighPos k s))]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hcard_eq : ((dollCode k n).filter fun s ↦ (dollHighPos k s).card = l).card =
      Fintype.card {s : OrderedSeq 2 k n // s ∈ dollCode k n ∧ (dollHighPos k s).card = l} := by
    rw [← Fintype.card_coe]; exact Fintype.card_congr ⟨fun s ↦ ⟨s.1, Finset.mem_filter.mp s.2⟩,
      fun s ↦ ⟨s.1, Finset.mem_filter.mpr s.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [hcard_eq, Fintype.card_congr (dollFiberEquiv k n l hk), Fintype.card_prod,
    Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, card_constWeightVecs]; ring

/-- Cleared-denominator **Equation (21) (`eq_lowerboundDoll`, l. 1314)**. -/
theorem card_dollCode_lower_nat {k n : ℕ} (hk : 1 ≤ k) :
    (k + 1) ^ (n + 1) - (k - 1) ^ (n + 1) ≤ 4 * (n + 1) * (dollCode k n).card := by
  rw [card_dollCode hk, Finset.mul_sum]
  have hterm : ∀ l ∈ Finset.range (n + 1),
      (n + 1).choose (l + 1) * 2 ^ (l + 1) * (k - 1) ^ (n - l) ≤
        4 * (n + 1) * (n.choose l * (k - 1) ^ (n - l) * (dollInnerCode l).card) := fun l _ ↦ by
    have h1 := Nat.add_one_mul_choose_eq n l
    have h2 := two_pow_le_two_mul_add_one_mul_card_dollInnerCode l
    calc (n + 1).choose (l + 1) * 2 ^ (l + 1) * (k - 1) ^ (n - l)
        = (n + 1).choose (l + 1) * 2 * (2 ^ l * (k - 1) ^ (n - l)) := by rw [pow_succ']; ring
      _ ≤ (n + 1).choose (l + 1) * 2 * (2 * (l + 1) * (dollInnerCode l).card *
            (k - 1) ^ (n - l)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)
      _ = 4 * ((n + 1).choose (l + 1) * (l + 1)) * (k - 1) ^ (n - l) * (dollInnerCode l).card := by
            ring
      _ = 4 * (n + 1) * (n.choose l * (k - 1) ^ (n - l) * (dollInnerCode l).card) := by
            rw [← h1]; ring
  have hsum := Finset.sum_le_sum hterm
  have hbin : (k + 1) ^ (n + 1) = (k - 1) ^ (n + 1) + ∑ l ∈ Finset.range (n + 1),
      (n + 1).choose (l + 1) * 2 ^ (l + 1) * (k - 1) ^ (n - l) := by
    have hpow := add_pow (2 : ℕ) (k - 1) (n + 1)
    rw [show k + 1 = 2 + (k - 1) by omega, hpow, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, pow_zero, Nat.cast_one, mul_one, one_mul, Nat.sub_zero]
    rw [add_comm _ ((k - 1) ^ (n + 1))]; congr 1
    exact Finset.sum_congr rfl fun l _ ↦ by rw [Nat.succ_sub_succ]; simp; ring
  omega

/-- Real-valued **Equation (21) (`eq_lowerboundDoll`, l. 1314)**. -/
theorem card_dollCode_lower_real {k n : ℕ} (hk : 1 ≤ k) :
    (((k + 1 : ℝ) ^ (n + 1) - (k - 1 : ℝ) ^ (n + 1)) / (4 * ((n : ℝ) + 1))) ≤
      ((dollCode k n).card : ℝ) := by
  have hle : (k - 1) ^ (n + 1) ≤ (k + 1) ^ (n + 1) := Nat.pow_le_pow_left (by omega) _
  have hcast : (((k + 1) ^ (n + 1) - (k - 1) ^ (n + 1) : ℕ) : ℝ) =
      (k + 1 : ℝ) ^ (n + 1) - (k - 1 : ℝ) ^ (n + 1) := by
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_sub hk]
    simp
  have hreal : (k + 1 : ℝ) ^ (n + 1) - (k - 1 : ℝ) ^ (n + 1) ≤
      (4 * ((n : ℝ) + 1)) * ((dollCode k n).card : ℝ) := by
    rw [← hcast]; exact_mod_cast card_dollCode_lower_nat hk (n := n)
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

end DollCode

/-! ### 3. Linear-time encoder `encDoll` (Algorithm 3) and decoder `decDoll` (Algorithm 4) -/

section DollEncoderDecoder

/-- Message length $m = \lfloor \log_{k+1}\bigl(\frac{(k+1)^{n+1}-(k-1)^{n+1}}{4(n+1)}\bigr)
\rfloor$ (`l. 1317`). -/
noncomputable def dollMessageLen (k n : ℕ) : ℕ :=
  Nat.floor (Real.logb (k + 1 : ℝ)
    (((k + 1 : ℝ) ^ (n + 1) - (k - 1 : ℝ) ^ (n + 1)) / (4 * ((n : ℝ) + 1))))

lemma one_le_card_dollInnerCode (l : ℕ) : 1 ≤ (dollInnerCode l).card := by
  rw [card_dollInnerCode]; split_ifs <;> [exact Nat.one_le_pow _ _ (by decide); exact le_rfl]

lemma one_le_card_dollCode {k n : ℕ} (hk : 1 ≤ k) : 1 ≤ (dollCode k n).card := by
  rw [card_dollCode hk]
  have hle := Finset.single_le_sum
    (f := fun l ↦ n.choose l * (k - 1) ^ (n - l) * (dollInnerCode l).card)
    (fun _ _ ↦ Nat.zero_le _) (Finset.self_mem_range_succ n)
  exact (by simpa using one_le_card_dollInnerCode n :
    1 ≤ n.choose n * (k - 1) ^ (n - n) * (dollInnerCode n).card).trans hle

/-- Bound $(k + 1)^m \le |\mathcal{C}_{\mathrm{Doll}}|$ justifying encoding $\Sigma_{k+1}^m$
(`l. 1317`). -/
theorem pow_dollMessageLen_le_card_dollCode {k n : ℕ} (hk : 1 ≤ k) :
    (k + 1) ^ dollMessageLen k n ≤ (dollCode k n).card := by
  let B : ℝ := ((k + 1 : ℝ) ^ (n + 1) - (k - 1 : ℝ) ^ (n + 1)) / (4 * ((n : ℝ) + 1))
  have hB_pos : 0 < B := div_pos (sub_pos.mpr (pow_lt_pow_left₀ (by linarith)
    (by exact_mod_cast Nat.zero_le (k - 1)) (Nat.succ_ne_zero n))) (by positivity)
  have hbase : (1 : ℝ) < (k + 1 : ℝ) := by exact_mod_cast (by omega : 1 < k + 1)
  by_cases h1 : B ≤ 1
  · have hlog : Real.logb (k + 1 : ℝ) B ≤ 0 := (Real.logb_nonpos_iff hbase hB_pos).mpr h1
    have hfl : dollMessageLen k n = 0 := Nat.floor_eq_zero.mpr (by dsimp [B] at hlog; linarith)
    rw [hfl, pow_zero]; exact one_le_card_dollCode hk
  · have hrpow : (k + 1 : ℝ) ^ (dollMessageLen k n : ℝ) ≤ B :=
      (Real.le_logb_iff_rpow_le hbase hB_pos).mp
        (Nat.floor_le (Real.logb_nonneg hbase (le_of_not_ge h1)))
    rw [Real.rpow_natCast] at hrpow; exact_mod_cast hrpow.trans (card_dollCode_lower_real hk)

/-- Single-level term $\binom{n}{l}(k - 1)^{n - l}|\mathcal{C}(l)|$ (`l. 1309`). -/
def dollTerm (k n l : ℕ) : ℕ := n.choose l * (k - 1) ^ (n - l) * (dollInnerCode l).card

/-- Prefix sum $\sum_{i=0}^{L-1} \binom{n}{i}(k - 1)^{n - i}|\mathcal{C}(i)|$. -/
def dollPrefSum (k n L : ℕ) : ℕ := ∑ i ∈ Finset.range L, dollTerm k n i

/-- Step 2 loop (`ll. 1399–1421`) locating the unique level `l` with `S < N₀ ≤ S + term l`. -/
def dollFindLevelAux (k n N₀ : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, l => l
  | fuel + 1, S, l => if N₀ ≤ S + dollTerm k n l then l
      else dollFindLevelAux k n N₀ fuel (S + dollTerm k n l) (l + 1)

private lemma dollFindLevelAux_spec (k n N₀ : ℕ) :
    ∀ (fuel S l : ℕ), S = dollPrefSum k n l → S < N₀ → N₀ ≤ dollPrefSum k n (l + fuel) →
      let l' := dollFindLevelAux k n N₀ fuel S l
      l ≤ l' ∧ l' < l + fuel ∧ dollPrefSum k n l' < N₀ ∧ N₀ ≤ dollPrefSum k n (l' + 1)
  | 0, S, l, hS, hlt, hle => by simp only [add_zero] at hle; omega
  | fuel + 1, S, l, hS, hlt, hle => by
    have hnext : S + dollTerm k n l = dollPrefSum k n (l + 1) := by
      rw [hS, dollPrefSum, dollPrefSum, Finset.sum_range_succ]
    simp only [dollFindLevelAux]; split_ifs with hstop
    · exact ⟨le_rfl, by omega, hS ▸ hlt, hnext ▸ hstop⟩
    · have hih := dollFindLevelAux_spec k n N₀ fuel (S + dollTerm k n l) (l + 1)
        hnext (lt_of_not_ge hstop) (by rwa [add_right_comm])
      exact ⟨by omega, by omega, hih.2.2.1, hih.2.2.2⟩

/-- Systematic encoder for `dollInnerCode l` (`l. 1323`, `1405–1406`). -/
def encodeInner (l idx : ℕ) : Fin l → Fin 2 :=
  if hl : 3 ≤ l then (finTwoVecEquivZModTwo l).symm (Matrix.vecMul (fun i ↦ finTwoToZModTwo
    (finRadixDecode 2 (l - hammingRedundancy l) (by decide) idx i)) (hammingGeneratorMatrix l hl))
  else if hl0 : l = 0 then fun j ↦ Fin.elim0 (hl0 ▸ j) else fun _ ↦ 1

/-- Systematic decoder for `dollInnerCode l` (`l. 1450`). -/
def decodeInner (l : ℕ) (u : Fin l → Fin 2) : ℕ :=
  if hl : 3 ≤ l then
    finRadixEncode 2 fun i ↦ zmodTwoToFinTwo (finTwoVecEquivZModTwo l u (hammingInfoPos l hl i))
  else 0

lemma encodeInner_mem (l idx : ℕ) : encodeInner l idx ∈ dollInnerCode l := by
  by_cases hl : 3 ≤ l
  · rw [mem_dollInnerCode_of_ge hl]
    simp only [encodeInner, hl, ↓reduceDIte, Equiv.apply_symm_apply, vecMul_hammingGeneratorMatrix]
    exact hammingSysEncode_mem hl _
  · simp only [dollInnerCode, encodeInner, hl, ↓reduceDIte]; split_ifs <;> simp

lemma decodeInner_encodeInner {l idx : ℕ} (hidx : idx < (dollInnerCode l).card) :
    decodeInner l (encodeInner l idx) = idx := by
  by_cases hl : 3 ≤ l
  · rw [card_dollInnerCode] at hidx; simp only [hl, ↓reduceIte] at hidx
    simp only [decodeInner, encodeInner, hl, ↓reduceDIte, Equiv.apply_symm_apply]
    rw [vecMul_hammingGeneratorMatrix]
    simp_rw [hammingSysEncode_infoPos, zmodTwoToFinTwo_finTwoToZModTwo]
    exact finRadixEncode_finRadixDecode 2 (by decide) (l - hammingRedundancy l) idx hidx
  · rw [card_dollInnerCode] at hidx; simp only [hl, ↓reduceIte] at hidx
    simp only [decodeInner, hl, ↓reduceDIte]; omega

/-- Base-`b` radix encoder defaulting to `0` when `b = 0` (`d = 0`). -/
def lowRadixEncode (b d : ℕ) (z : Fin d → Fin b) : ℕ := if 1 ≤ b then finRadixEncode b z else 0

lemma zero_eq_of_pow_ge_one {b d : ℕ} (hb : ¬ 1 ≤ b) (hbd : 1 ≤ b ^ d) : d = 0 := by
  by_contra hne
  rw [show b = 0 by omega, Nat.zero_pow (Nat.pos_of_ne_zero hne)] at hbd; omega

/-- Base-`b` radix decoder handling `b = 0` (`d = 0`) when `1 ≤ b ^ d`. -/
def lowRadixDecode (b d : ℕ) (hbd : 1 ≤ b ^ d) (m : ℕ) : Fin d → Fin b :=
  if hb : 1 ≤ b then finRadixDecode b d hb m
  else fun i ↦ Fin.elim0 (zero_eq_of_pow_ge_one hb hbd ▸ i)

private lemma lowRadixEncode_lowRadixDecode {b d m : ℕ} (hbd : 1 ≤ b ^ d) (hm : m < b ^ d) :
    lowRadixEncode b d (lowRadixDecode b d hbd m) = m := by
  by_cases hb : 1 ≤ b
  · simp only [lowRadixEncode, lowRadixDecode, hb, ↓reduceDIte, ↓reduceIte]
    exact finRadixEncode_finRadixDecode b hb d m hm
  · have hd := zero_eq_of_pow_ge_one hb hbd
    subst hd; simp only [pow_zero] at hm; simp only [lowRadixEncode, hb, ↓reduceIte]; omega

lemma dollEnc_bounds {k n N₀ : ℕ} (_hk : 1 ≤ k) (h1 : 1 ≤ N₀)
    (hN0 : N₀ ≤ dollPrefSum k n (n + 1)) :
    let l := dollFindLevelAux k n N₀ (n + 1) 0 0; let S := dollPrefSum k n l
    let N₁ := N₀ - S; let D₁ := n.choose l * (k - 1) ^ (n - l); let D₂ := (k - 1) ^ (n - l)
    let temp₁ := (N₁ - 1) / D₁ + 1; let N₂ := N₁ - (temp₁ - 1) * D₁
    let temp₂ := (N₂ - 1) / D₂ + 1; let N₃ := N₂ - (temp₂ - 1) * D₂
    S < N₀ ∧ N₀ ≤ dollPrefSum k n (l + 1) ∧ 0 < D₁ ∧ 0 < D₂ ∧
      (N₁ - 1) / D₁ < (dollInnerCode l).card ∧ 1 ≤ N₂ ∧ N₂ ≤ n.choose l * D₂ ∧
      1 ≤ temp₂ ∧ temp₂ ≤ n.choose l ∧ N₃ - 1 < D₂ := by
  obtain ⟨_, _, hS_lt, hS_le⟩ :=
    dollFindLevelAux_spec k n N₀ (n + 1) 0 0 rfl (by omega) (by simpa using hN0)
  set l := dollFindLevelAux k n N₀ (n + 1) 0 0; set S := dollPrefSum k n l
  set N₁ := N₀ - S; set D₁ := n.choose l * (k - 1) ^ (n - l); set D₂ := (k - 1) ^ (n - l)
  have hS_lt' : S < N₀ := hS_lt
  have hsucc : dollPrefSum k n (l + 1) = S + D₁ * (dollInnerCode l).card := by
    rw [dollPrefSum, Finset.sum_range_succ]; rfl
  have hS_le' : N₀ ≤ S + D₁ * (dollInnerCode l).card := hsucc ▸ hS_le
  have hN1_ge : 1 ≤ N₁ := by change 1 ≤ N₀ - S; omega
  have hN1_le : N₁ ≤ D₁ * (dollInnerCode l).card := by
    change N₀ - S ≤ D₁ * (dollInnerCode l).card; omega
  have hD1 : 0 < D₁ := Nat.pos_of_mul_pos_right (by omega : 0 < D₁ * (dollInnerCode l).card)
  have hD2 : 0 < D₂ := Nat.pos_of_mul_pos_left hD1
  have hdiv1 : (N₁ - 1) / D₁ < (dollInnerCode l).card :=
    Nat.div_lt_of_lt_mul (by rw [mul_comm] at hN1_le; omega)
  set temp₁ := (N₁ - 1) / D₁ + 1; set N₂ := N₁ - (temp₁ - 1) * D₁
  have hN2_eq : N₂ = (N₁ - 1) % D₁ + 1 := by
    have hdm := Nat.div_add_mod (N₁ - 1) D₁; rw [mul_comm] at hdm
    dsimp only [N₂, temp₁]; simp only [Nat.add_sub_cancel]; omega
  have hN2_ge : 1 ≤ N₂ := by rw [hN2_eq]; exact Nat.succ_pos _
  have hN2_lt : N₂ - 1 < D₁ := by rw [hN2_eq, Nat.add_sub_cancel]; exact Nat.mod_lt _ hD1
  have hN2_le : N₂ ≤ n.choose l * D₂ := by change _ ≤ D₁; omega
  set temp₂ := (N₂ - 1) / D₂ + 1
  have htemp2 : temp₂ ≤ n.choose l := by
    have := Nat.div_lt_of_lt_mul
      (by rw [mul_comm]; change N₂ - 1 < D₁; exact hN2_lt : N₂ - 1 < D₂ * n.choose l)
    dsimp only [temp₂]; omega
  set N₃ := N₂ - (temp₂ - 1) * D₂
  have hN3_eq : N₃ = (N₂ - 1) % D₂ + 1 := by
    have hdm := Nat.div_add_mod (N₂ - 1) D₂; rw [mul_comm] at hdm
    dsimp only [N₃, temp₂]; simp only [Nat.add_sub_cancel]; omega
  have hN3 : N₃ - 1 < D₂ := by rw [hN3_eq, Nat.add_sub_cancel]; exact Nat.mod_lt _ hD2
  exact ⟨hS_lt', hS_le, hD1, hD2, hdiv1, hN2_ge, hN2_le, Nat.succ_pos _, htemp2, hN3⟩

lemma encDoll_N0_le {k n : ℕ} (hk : 1 ≤ k)
    (msg : Fin (dollMessageLen k n) → Fin (k + 1)) :
    finRadixEncode (k + 1) msg + 1 ≤ dollPrefSum k n (n + 1) := by
  have hlt := finRadixEncode_lt (k + 1) (by omega) msg
  have hpow := pow_dollMessageLen_le_card_dollCode (k := k) (n := n) hk
  have hcard := card_dollCode (k := k) (n := n) hk
  change _ ≤ ∑ l ∈ Finset.range (n + 1), n.choose l * (k - 1) ^ (n - l) * (dollInnerCode l).card
  rw [← hcard]; omega

/-- **Algorithm 3 (`\label{alg_encoder10CECC}`, ll. 1389–1425)**: encoder
$\mathrm{Enc}_{\mathrm{Doll}}$ mapping `msg : Fin (dollMessageLen k n) → Fin (k + 1)` to a
codeword in `dollCode k n`. -/
noncomputable def encDoll (k n : ℕ) (hk : 1 ≤ k)
    (msg : Fin (dollMessageLen k n) → Fin (k + 1)) : OrderedSeq 2 k n :=
  let N₀ := finRadixEncode (k + 1) msg + 1
  have hb := dollEnc_bounds hk (by omega) (encDoll_N0_le hk msg)
  let l := dollFindLevelAux k n N₀ (n + 1) 0 0
  let N₁ := N₀ - dollPrefSum k n l; let D₁ := n.choose l * (k - 1) ^ (n - l)
  let D₂ := (k - 1) ^ (n - l); let temp₁ := (N₁ - 1) / D₁ + 1
  let N₂ := N₁ - (temp₁ - 1) * D₁; let temp₂ := (N₂ - 1) / D₂ + 1
  let N₃ := N₂ - (temp₂ - 1) * D₂
  let mask : constWeightVecs n l :=
    ⟨schalkwijkDecode n l temp₂, schalkwijkDecode_mem hb.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.1⟩
  dollAssemble k n l hk mask (encodeInner l (temp₁ - 1))
    (lowRadixDecode (k - 1) (n - l) hb.2.2.2.1 (N₃ - 1))

theorem encDoll_mem_dollCode (k n : ℕ) (hk : 1 ≤ k)
    (msg : Fin (dollMessageLen k n) → Fin (k + 1)) : encDoll k n hk msg ∈ dollCode k n :=
  dollAssemble_mem_dollCode hk _ (encodeInner_mem _ _) _

/-- Decoder body operating on the already-recovered codeword `c : OrderedSeq 2 k n`. -/
noncomputable def decDollFromCode (k n : ℕ) (hk : 1 ≤ k) (c : OrderedSeq 2 k n) :
    Fin (dollMessageLen k n) → Fin (k + 1) :=
  let I := dollHighPos k c; let l := I.card
  let mask := posMask I; let bms : Fin l → Fin 2 := fun t ↦ dollProj k c (t.cast rfl)
  let h0 : (Finset.univ \ I).card = n - l := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  let z : Fin (n - l) → Fin (k - 1) := fun t ↦
    ⟨letterWeight 1 (c ((Finset.univ \ I).orderEmbOfFin h0 t)).vec, by
      have hnot' : (Finset.univ \ I).orderEmbOfFin h0 t ∉ dollHighPos k c :=
        (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem (Finset.univ \ I) h0 t)).2
      simp only [dollHighPos, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot'
      exact hnot'⟩
  let r₃ := lowRadixEncode (k - 1) (n - l) z
  let r₂ := r₃ + schalkwijkIndex mask * (k - 1) ^ (n - l)
  let r₁ := r₂ + decodeInner l bms * (n.choose l * (k - 1) ^ (n - l))
  finRadixDecode (k + 1) (dollMessageLen k n) (by omega) (r₁ + dollPrefSum k n l)

/-- **Algorithm 4 (`\label{alg_decoder10CECC}`, ll. 1427–1459)**: decoder
$\mathrm{Dec}_{\mathrm{Doll}}$ inverting `encDoll` under any $(1,0,\ldots,0)$-composite-error. -/
noncomputable def decDoll (k n : ℕ) (hk : 1 ≤ k) (y : Fin k → Fin n → Fin 2) :
    Fin (dollMessageLen k n) → Fin (k + 1) :=
  decDollFromCode k n hk (dollRecover k n hk y)

/-- End-to-end correctness of `encDoll` + `decDoll` under any $(1,0,\ldots,0)$-composite-error. -/
theorem decDoll_encDoll_eq_of_subError (k n : ℕ) (hk : 1 ≤ k)
    (msg : Fin (dollMessageLen k n) → Fin (k + 1)) {y : Fin k → Fin n → Fin 2}
    (hy : ∀ i : Fin k, hammingDist (seqRow (encDoll k n hk msg) i) (y i) ≤
      (if i.val = 0 then 1 else 0)) :
    decDoll k n hk y = msg := by
  have hc_rec := dollRecover_eq hk (encDoll_mem_dollCode k n hk msg) hy
  dsimp only [decDoll]; rw [hc_rec]; dsimp only [decDollFromCode]
  set N₀ := finRadixEncode (k + 1) msg + 1
  have hb := dollEnc_bounds hk (by omega) (encDoll_N0_le hk msg)
  set l₀ := dollFindLevelAux k n N₀ (n + 1) 0 0; set S := dollPrefSum k n l₀; set N₁ := N₀ - S
  set D₁ := n.choose l₀ * (k - 1) ^ (n - l₀); set D₂ := (k - 1) ^ (n - l₀)
  set temp₁ := (N₁ - 1) / D₁ + 1; set bms₀ := encodeInner l₀ (temp₁ - 1)
  set N₂ := N₁ - (temp₁ - 1) * D₁; set temp₂ := (N₂ - 1) / D₂ + 1
  let mask₀ : constWeightVecs n l₀ :=
    ⟨schalkwijkDecode n l₀ temp₂, schalkwijkDecode_mem hb.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.1⟩
  set N₃ := N₂ - (temp₂ - 1) * D₂; set z₀ := lowRadixDecode (k - 1) (n - l₀) hb.2.2.2.1 (N₃ - 1)
  have henc_eq : encDoll k n hk msg = dollAssemble k n l₀ hk mask₀ bms₀ z₀ := rfl
  set c := encDoll k n hk msg
  have hpos : dollHighPos k c = onePositions mask₀.1 :=
    henc_eq ▸ dollHighPos_dollAssemble hk mask₀ bms₀ z₀
  have hl_eq : (dollHighPos k c).card = l₀ := by
    rw [hpos, card_onePositions, mem_constWeightVecs.mp mask₀.2]
  have hmask_eq : posMask (dollHighPos k c) = mask₀.1 := by
    ext j; simp only [posMask, hpos, mem_onePositions]
    rcases finTwo_eq_zero_or_one (mask₀.1 j) with h | h <;> simp [h]
  have hschalk : schalkwijkIndex (posMask (dollHighPos k c)) = temp₂ - 1 := by
    rw [hmask_eq]; dsimp only [mask₀]; rw [schalkwijkDecode_def]
    have ht2_1 : 1 ≤ temp₂ := hb.2.2.2.2.2.2.2.1
    have ht2_le : temp₂ ≤ n.choose l₀ := hb.2.2.2.2.2.2.2.2.1
    exact schalkwijkIndex_schalkwijkDecodeZero (by omega)
  have hinner : decodeInner (dollHighPos k c).card (fun t ↦ dollProj k c (t.cast rfl)) =
      temp₁ - 1 := by
    have hc_gen : ∀ (c' : OrderedSeq 2 k n) (hm : l₀ = (dollHighPos k c').card),
        c' = dollAssemble k n l₀ hk mask₀ bms₀ z₀ →
        decodeInner l₀ (fun t : Fin l₀ ↦ dollProj k c' (t.cast hm)) = decodeInner l₀ bms₀ := by
      intro c' hm hc'; subst hc'; congr 1; funext t
      exact dollProj_dollAssemble hk mask₀ bms₀ z₀ t
    have hcast : ∀ (m : ℕ) (hm : m = (dollHighPos k c).card) (hm0 : m = l₀),
        decodeInner m (fun t : Fin m ↦ dollProj k c (t.cast hm)) = decodeInner l₀ bms₀ := by
      intro m hm hm0; subst hm0; exact hc_gen c hm henc_eq
    rw [hcast _ rfl hl_eq, decodeInner_encodeInner]; simpa [temp₁] using hb.2.2.2.2.1
  have h0c : (Finset.univ \ dollHighPos k c).card = n - (dollHighPos k c).card :=
    card_sdiff_univ _
  have hnot_lt : ∀ (m : ℕ) (h0 : (Finset.univ \ dollHighPos k c).card = n - m) (t : Fin (n - m)),
      letterWeight 1 (c ((Finset.univ \ dollHighPos k c).orderEmbOfFin h0 t)).vec < k - 1 := by
    intro m h0 t
    exact lt_of_not_ge fun hm ↦ (Finset.mem_sdiff.mp
      (Finset.orderEmbOfFin_mem (Finset.univ \ dollHighPos k c) h0 t)).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
  have hr3 : lowRadixEncode (k - 1) (n - (dollHighPos k c).card)
      (fun t ↦ ⟨letterWeight 1 (c ((Finset.univ \ dollHighPos k c).orderEmbOfFin h0c t)).vec,
        hnot_lt _ h0c t⟩) = N₃ - 1 := by
    have heq_low : ∀ (m : ℕ) (hm : m = l₀) (h0 : (Finset.univ \ dollHighPos k c).card = n - m),
        lowRadixEncode (k - 1) (n - m) (fun t ↦ ⟨letterWeight 1
          (c ((Finset.univ \ dollHighPos k c).orderEmbOfFin h0 t)).vec, hnot_lt m h0 t⟩) =
          lowRadixEncode (k - 1) (n - l₀) z₀ := by
      intro m hm h0; subst hm; congr 1; funext t
      have h00 : (Finset.univ \ onePositions mask₀.1).card = n - l₀ := by rw [← hpos]; exact h0
      apply Fin.ext; dsimp only
      rw [orderEmbOfFin_eq_of_eq (congrArg (Finset.univ \ ·) hpos) rfl h0 h00 t,
        show t.cast rfl = t from Fin.ext rfl, henc_eq]
      have hjnot := (Finset.mem_sdiff.mp
        (Finset.orderEmbOfFin_mem (Finset.univ \ onePositions mask₀.1) h00 t)).2
      simp only [dollAssemble, hjnot, ↓reduceDIte, orderIsoOfFin_symm_orderEmbOfFin,
        letterWeight_one_binaryOrderedLetter]
    rw [heq_low _ hl_eq h0c, lowRadixEncode_lowRadixDecode hb.2.2.2.1 hb.2.2.2.2.2.2.2.2.2]
  rw [hr3, hschalk, hinner, hl_eq]
  have h1 : N₃ - 1 + (temp₂ - 1) * D₂ = N₂ - 1 := by
    have := Nat.div_mul_le_self (N₂ - 1) D₂
    change N₂ - (N₂ - 1) / D₂ * D₂ - 1 + (N₂ - 1) / D₂ * D₂ = N₂ - 1; omega
  have h2 : N₂ - 1 + (temp₁ - 1) * D₁ = N₁ - 1 := by
    have := Nat.div_mul_le_self (N₁ - 1) D₁
    change N₁ - (N₁ - 1) / D₁ * D₁ - 1 + (N₁ - 1) / D₁ * D₁ = N₁ - 1; omega
  have h3 : N₁ - 1 + S = finRadixEncode (k + 1) msg := by
    have := hb.1; change (N₀ - S) - 1 + S = finRadixEncode (k + 1) msg; omega
  change finRadixDecode (k + 1) (dollMessageLen k n) (by omega)
    (N₃ - 1 + (temp₂ - 1) * D₂ + (temp₁ - 1) * D₁ + S) = msg
  rw [h1, h2, h3]; exact finRadixDecode_finRadixEncode (k + 1) (by omega) msg

/-- Noiseless round-trip corollary `decDoll (encDoll msg) = msg`. -/
theorem decDoll_encDoll (k n : ℕ) (hk : 1 ≤ k) (msg : Fin (dollMessageLen k n) → Fin (k + 1)) :
    decDoll k n hk (seqRow (encDoll k n hk msg)) = msg :=
  decDoll_encDoll_eq_of_subError k n hk msg fun i ↦ by simp [hammingDist_self]

end DollEncoderDecoder

/-! ### 4. Extension to larger alphabets $q \ge 2$ (`ll. 1461–1473`) and `- k_0` counterexample -/

section QaryExtension

/-- Subset $\mathcal{A}_1 = \{[0, 0, a_3, \dots, a_k]^\top \in \Phi_{q,k}\}$ (`l. 1462`). -/
def qaryA1 (q k : ℕ) (hk : 2 ≤ k) : Finset (OrderedLetter q k) :=
  Finset.univ.filter fun σ ↦ (σ.vec ⟨0, by omega⟩).val = 0 ∧ (σ.vec ⟨1, by omega⟩).val = 0

/-- Subset $\mathcal{A}_2 = \Phi_{q,k} \setminus \mathcal{A}_1$ (`l. 1462`). -/
def qaryA2 (q k : ℕ) (hk : 2 ≤ k) : Finset (OrderedLetter q k) := Finset.univ \ qaryA1 q k hk

lemma mem_qaryA1_iff {q k : ℕ} (hk : 2 ≤ k) {σ : OrderedLetter q k} :
    σ ∈ qaryA1 q k hk ↔ (σ.vec ⟨1, by omega⟩).val = 0 := by
  simp only [qaryA1, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h ↦ h.2, fun h1 ↦ ⟨?_, h1⟩⟩
  have hle : (σ.vec ⟨0, by omega⟩).val ≤ (σ.vec ⟨1, by omega⟩).val :=
    σ.mono (Fin.le_def.mpr (by simp))
  omega

lemma mem_qaryA2_iff {q k : ℕ} (hk : 2 ≤ k) {σ : OrderedLetter q k} :
    σ ∈ qaryA2 q k hk ↔ (σ.vec ⟨1, by omega⟩).val ≠ 0 := by
  rw [qaryA2, Finset.mem_sdiff, mem_qaryA1_iff hk]; simp

private def qaryA1Equiv (q k : ℕ) (hq : 1 ≤ q) (hk : 2 ≤ k) :
    qaryA1 q k hk ≃ OrderedLetter q (k - 2) where
  toFun σ := ⟨fun i ↦ σ.1.vec ⟨i.val + 2, by omega⟩,
    fun _ _ h ↦ σ.1.mono (Fin.le_def.mpr (Nat.add_le_add_right h 2))⟩
  invFun τ :=
    ⟨⟨fun i ↦ if hi : i.val < 2 then ⟨0, hq⟩ else τ.vec ⟨i.val - 2, by omega⟩, fun i₁ i₂ h ↦ by
      dsimp only; split_ifs with h1 h2
      · exact le_rfl
      · exact Fin.le_def.mpr (Nat.zero_le _)
      · have : i₁.val ≤ i₂.val := h; omega
      · exact τ.mono (Fin.le_def.mpr (by simp; have : i₁.val ≤ i₂.val := h; omega))⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, by simp⟩⟩
  left_inv σ := by
    apply Subtype.ext; apply OrderedLetter.ext; funext i; dsimp only
    by_cases hi : i.val < 2
    · have h01 : (σ.1.vec ⟨0, by omega⟩).val = 0 ∧ (σ.1.vec ⟨1, by omega⟩).val = 0 :=
        (Finset.mem_filter.mp σ.2).2
      simp only [hi, ↓reduceDIte]
      rcases (by omega : i.val = 0 ∨ i.val = 1) with hi0 | hi1
      · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]; exact Fin.ext h01.1.symm
      · rw [show i = ⟨1, by omega⟩ from Fin.ext hi1]; exact Fin.ext h01.2.symm
    · simp only [hi, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
  right_inv τ := by ext i; simp [show ¬ i.val + 2 < 2 by omega]

theorem card_qaryA1 (q k : ℕ) (hq : 1 ≤ q) (hk : 2 ≤ k) :
    (qaryA1 q k hk).card = alphabetSize q (k - 2) := by
  rw [← Fintype.card_coe, Fintype.card_congr (qaryA1Equiv q k hq hk), card_orderedLetter q _ hq]

theorem card_qaryA2 (q k : ℕ) (hq : 1 ≤ q) (hk : 2 ≤ k) :
    (qaryA2 q k hk).card = alphabetSize q k - alphabetSize q (k - 2) := by
  rw [qaryA2, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    card_orderedLetter q k hq, card_qaryA1 q k hq hk]

/-- Radix-indexed subset $\mathcal{A}_1 \subseteq \Sigma_{Q_{q,k}}$. -/
noncomputable def qaryA1Fin (q k : ℕ) (hq : 1 ≤ q) (hk : 2 ≤ k) :
    Finset (Fin (alphabetSize q k)) := (qaryA1 q k hk).image (orderedLetterEquivFin q k hq)

/-- Radix-indexed subset $\mathcal{A}_2 \subseteq \Sigma_{Q_{q,k}}$. -/
noncomputable def qaryA2Fin (q k : ℕ) (hq : 1 ≤ q) (hk : 2 ≤ k) :
    Finset (Fin (alphabetSize q k)) := (qaryA2 q k hk).image (orderedLetterEquivFin q k hq)

lemma card_qaryA2Fin (q k : ℕ) (hq : 1 ≤ q) (hk : 2 ≤ k) :
    (qaryA2Fin q k hq hk).card = (qaryA2 q k hk).card :=
  Finset.card_image_of_injective _ (orderedLetterEquivFin q k hq).injective

/-- Canonical order-preserving bijection $\mathcal{A}_2 \simeq \Sigma_Q$ ($Q = |\mathcal{A}_2|$),
replacing the flawed subtraction `- k_0` of line 1471. -/
noncomputable def qaryA2EquivFin (q k : ℕ) (hq : 1 ≤ q) (hk : 2 ≤ k) :
    qaryA2 q k hk ≃ Fin (qaryA2 q k hk).card where
  toFun σ := ((qaryA2Fin q k hq hk).orderIsoOfFin (card_qaryA2Fin q k hq hk)).symm
    ⟨orderedLetterEquivFin q k hq σ.1, Finset.mem_image_of_mem _ σ.2⟩
  invFun a :=
    let x := ((qaryA2Fin q k hq hk).orderIsoOfFin (card_qaryA2Fin q k hq hk)) a
    ⟨(orderedLetterEquivFin q k hq).symm x.1, by
      rcases Finset.mem_image.mp x.2 with ⟨σ, hσ, hσx⟩; simpa [← hσx] using hσ⟩
  left_inv σ := by
    apply Subtype.ext; dsimp only
    let iso := (qaryA2Fin q k hq hk).orderIsoOfFin (card_qaryA2Fin q k hq hk)
    change (orderedLetterEquivFin q k hq).symm (iso (iso.symm
      ⟨orderedLetterEquivFin q k hq σ.1, Finset.mem_image_of_mem _ σ.2⟩)).1 = σ.1
    rw [iso.apply_symm_apply]; exact (orderedLetterEquivFin q k hq).symm_apply_apply σ.1
  right_inv a := by
    let iso := (qaryA2Fin q k hq hk).orderIsoOfFin (card_qaryA2Fin q k hq hk)
    apply iso.injective; apply Subtype.ext; dsimp only [iso]; simp

/-- Positions in `s : OrderedSeq q k n` carrying letters from $\mathcal{A}_2$. -/
def dollHighPosQ (q k : ℕ) (hk : 2 ≤ k) {n : ℕ} (s : OrderedSeq q k n) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ s j ∈ qaryA2 q k hk

/-- Projected $Q$-ary sequence $\mathcal{F}(\mathbf{s}) \in \Sigma_Q^l$ (`l. 1471`, repaired via
`qaryA2EquivFin`). -/
noncomputable def dollProjQ (q k : ℕ) (hq : 1 ≤ q) (hk : 2 ≤ k) {n : ℕ}
    (s : OrderedSeq q k n) : Fin (dollHighPosQ q k hk s).card → Fin (qaryA2 q k hk).card :=
  fun t ↦ qaryA2EquivFin q k hq hk ⟨s ((dollHighPosQ q k hk s).orderEmbOfFin rfl t),
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ rfl t)).2⟩

/-- Parametric $q$-ary $k$-resolution $(1,0,\ldots,0)$-CECC built from any family `C` of
$Q$-ary single-substitution correcting codes (`l. 1472`). -/
noncomputable def dollCodeQ (q k n : ℕ) (hq : 1 ≤ q) (hk : 2 ≤ k)
    (C : (l : ℕ) → Finset (Fin l → Fin (qaryA2 q k hk).card)) : Finset (OrderedSeq q k n) := by
  classical
  exact Finset.univ.filter fun s ↦ dollProjQ q k hq hk s ∈ C (dollHighPosQ q k hk s).card

private lemma dollProjQ_cast_mem {q k n m : ℕ} {hq : 1 ≤ q} {hk : 2 ≤ k}
    {C : (l : ℕ) → Finset (Fin l → Fin (qaryA2 q k hk).card)} {s : OrderedSeq q k n}
    (hs : s ∈ dollCodeQ q k n hq hk C) (hm : (dollHighPosQ q k hk s).card = m) :
    (fun t : Fin m ↦ dollProjQ q k hq hk s (t.cast hm.symm)) ∈ C m := by
  subst hm; exact (Finset.mem_filter.mp hs).2

/-- Repair a received `k`-column under a row-`0` substitution into a valid `OrderedLetter q k`. -/
def qaryRepairCol {q k : ℕ} (hq : 1 ≤ q) (hk : 2 ≤ k) (col : Fin k → Fin q) : OrderedLetter q k :=
  if (col ⟨1, by omega⟩).val ≠ 0 then
    let col' : Fin k → Fin q := fun i ↦
      if i.val = 0 then if Monotone col then col ⟨0, by omega⟩ else col ⟨1, by omega⟩ else col i
    if hm : Monotone col' then ⟨col', hm⟩ else ⟨fun _ ↦ col ⟨1, by omega⟩, fun _ _ _ ↦ le_rfl⟩
  else
    let col' : Fin k → Fin q := fun i ↦ if i.val = 0 then ⟨0, hq⟩ else col i
    if hm : Monotone col' then ⟨col', hm⟩ else ⟨fun _ ↦ ⟨0, hq⟩, fun _ _ _ ↦ le_rfl⟩

private lemma qaryRepairCol_mem_qaryA2 {q k : ℕ} (hq : 1 ≤ q) (hk : 2 ≤ k)
    {col : Fin k → Fin q} (hpos : (col ⟨1, by omega⟩).val ≠ 0)
    (hmono_tail : ∀ i₁ i₂ : Fin k, 0 < i₁.val → i₁ ≤ i₂ → col i₁ ≤ col i₂) :
    qaryRepairCol hq hk col ∈ qaryA2 q k hk := by
  have hm : Monotone (fun i : Fin k ↦ if i.val = 0 then
      if Monotone col then col ⟨0, by omega⟩ else col ⟨1, by omega⟩ else col i) :=
    fun i₁ i₂ h12 ↦ by
      by_cases hmono : Monotone col <;> simp only [hmono, ↓reduceIte] <;>
        by_cases hi1 : i₁.val = 0 <;> by_cases hi2 : i₂.val = 0
      · simp [hi1, hi2]
      · simp only [hi1, ↓reduceIte, hi2]; exact hmono (Fin.le_def.mpr (Nat.zero_le _))
      · exfalso; have : i₁.val ≤ i₂.val := h12; omega
      · simp only [hi1, hi2, ↓reduceIte]; exact hmono h12
      · simp [hi1, hi2]
      · simp only [hi1, ↓reduceIte, hi2]; exact hmono_tail ⟨1, by omega⟩ i₂ (by simp)
          (Fin.le_def.mpr (by have := Nat.pos_of_ne_zero hi2; simp; omega))
      · exfalso; have : i₁.val ≤ i₂.val := h12; omega
      · simp only [hi1, hi2, ↓reduceIte]; exact hmono_tail i₁ i₂ (Nat.pos_of_ne_zero hi1) h12
  simp [qaryRepairCol, hpos, hm, mem_qaryA2_iff hk]

private lemma qaryRepairCol_eq_of_not_A2 {q k : ℕ} (hq : 1 ≤ q) (hk : 2 ≤ k)
    {σ : OrderedLetter q k} (hσ : σ ∉ qaryA2 q k hk) {col : Fin k → Fin q}
    (htail : ∀ i : Fin k, 0 < i.val → col i = σ.vec i) :
    qaryRepairCol hq hk col = σ := by
  rw [mem_qaryA2_iff hk, not_not] at hσ
  have hc0 : (σ.vec ⟨0, by omega⟩).val = 0 := by
    have := σ.mono (Fin.le_def.mpr (by simp : (⟨0, by omega⟩ : Fin k).val ≤
      (⟨1, by omega⟩ : Fin k).val)); omega
  have h1 : (col ⟨1, by omega⟩).val = 0 := by rw [htail ⟨1, by omega⟩ (by simp), hσ]
  have hvec : (fun i : Fin k ↦ if i.val = 0 then ⟨0, hq⟩ else col i) = σ.vec := by
    ext i; by_cases hi : i.val = 0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hi]; simp [hc0]
    · simp [hi, htail i (Nat.pos_of_ne_zero hi)]
  have hm : Monotone (fun i : Fin k ↦ if i.val = 0 then ⟨0, hq⟩ else col i) := by
    rw [hvec]; exact σ.mono
  simp only [qaryRepairCol, h1, ne_eq, not_true_eq_false, ↓reduceIte, hm, ↓reduceDIte]
  exact OrderedLetter.ext hvec

private lemma qaryRepairCol_eq_of_eq {q k : ℕ} (hq : 1 ≤ q) (hk : 2 ≤ k)
    {σ : OrderedLetter q k} {col : Fin k → Fin q} (hcol : col = σ.vec) :
    qaryRepairCol hq hk col = σ := by
  subst hcol; by_cases h1 : (σ.vec ⟨1, by omega⟩).val = 0
  · exact qaryRepairCol_eq_of_not_A2 hq hk (fun h ↦ ((mem_qaryA2_iff hk).mp h) h1) fun _ _ ↦ rfl
  · have hvec : (fun i : Fin k ↦ if i.val = 0 then
        if Monotone σ.vec then σ.vec ⟨0, by omega⟩ else σ.vec ⟨1, by omega⟩ else σ.vec i) =
        σ.vec := by
      ext i; by_cases hi : i.val = 0
      · rw [show i = ⟨0, by omega⟩ from Fin.ext hi]; simp [σ.mono]
      · simp [hi]
    have hm : Monotone (fun i : Fin k ↦ if i.val = 0 then
        if Monotone σ.vec then σ.vec ⟨0, by omega⟩ else σ.vec ⟨1, by omega⟩ else σ.vec i) := by
      rw [hvec]; exact σ.mono
    simp only [qaryRepairCol, h1, ne_eq, not_false_eq_true, ↓reduceIte, hm, ↓reduceDIte]
    exact OrderedLetter.ext hvec

/-- Received `Q`-ary word extracted from columns with `y 1 j ≠ 0`. -/
noncomputable def dollQRecvWord {q k n : ℕ} (hq : 1 ≤ q) (hk : 2 ≤ k)
    (y : Fin k → Fin n → Fin q) :
    let I := Finset.univ.filter fun j : Fin n ↦ (y ⟨1, by omega⟩ j).val ≠ 0
    Fin I.card → Fin (qaryA2 q k hk).card := fun t ↦
  let I := Finset.univ.filter fun j : Fin n ↦ (y ⟨1, by omega⟩ j).val ≠ 0
  let j := I.orderEmbOfFin rfl t; let rep := qaryRepairCol hq hk fun i ↦ y i j
  if hmem : rep ∈ qaryA2 q k hk then qaryA2EquivFin q k hq hk ⟨rep, hmem⟩
  else ⟨0, Finset.card_pos.mpr ⟨⟨fun _ ↦ y ⟨1, by omega⟩ j, fun _ _ _ ↦ le_rfl⟩,
    (mem_qaryA2_iff hk).mpr (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem I rfl t)).2⟩⟩

/-- Decoder for `dollCodeQ` handling all three substitution cases of lines 1463–1469. -/
noncomputable def dollRecoverQ (q k n : ℕ) (hq : 1 ≤ q) (hk : 2 ≤ k)
    (C : (l : ℕ) → Finset (Fin l → Fin (qaryA2 q k hk).card))
    (y : Fin k → Fin n → Fin q) : OrderedSeq q k n := by
  classical
  let I := Finset.univ.filter fun j : Fin n ↦ (y ⟨1, by omega⟩ j).val ≠ 0
  let d := dollQRecvWord hq hk y
  let u : Fin I.card → Fin (qaryA2 q k hk).card :=
    if h : ∃ c ∈ C I.card, hammingDist c d ≤ 1 then Classical.choose h else d
  exact fun j ↦ if hj : j ∈ I then
      ((qaryA2EquivFin q k hq hk).symm (u ((I.orderIsoOfFin rfl).symm ⟨j, hj⟩))).1
    else qaryRepairCol hq hk fun i ↦ y i j

theorem isSubCECC_dollCodeQ (q k n : ℕ) (hq : 1 ≤ q) (hk : 2 ≤ k)
    (C : (l : ℕ) → Finset (Fin l → Fin (qaryA2 q k hk).card))
    (hsingle : ∀ l, ∀ c₁ ∈ C l, ∀ c₂ ∈ C l, ∀ d,
      hammingDist c₁ d ≤ 1 → hammingDist c₂ d ≤ 1 → c₁ = c₂) :
    IsSubCECC (fun t : Fin k ↦ if t.val = 0 then 1 else 0) (dollCodeQ q k n hq hk C) := by
  classical
  have hrec : ∀ c ∈ dollCodeQ q k n hq hk C, ∀ y : Fin k → Fin n → Fin q,
      (∀ i : Fin k, hammingDist (seqRow c i) (y i) ≤ (if i.val = 0 then 1 else 0)) →
      dollRecoverQ q k n hq hk C y = c := by
    intro c hc y hy
    have hy_pos : ∀ i : Fin k, 0 < i.val → y i = seqRow c i := fun i hi ↦
      (hammingDist_eq_zero.mp (by simpa [Nat.ne_of_gt hi] using hy i)).symm
    let I := Finset.univ.filter fun j : Fin n ↦ (y ⟨1, by omega⟩ j).val ≠ 0
    have hI : I = dollHighPosQ q k hk c := by
      ext j; simp only [I, dollHighPosQ, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_qaryA2_iff hk, hy_pos ⟨1, by omega⟩ (by simp), seqRow_apply]
    let u₀ : Fin I.card → Fin (qaryA2 q k hk).card :=
      fun t ↦ dollProjQ q k hq hk c (t.cast (congrArg Finset.card hI))
    have hu₀_mem : u₀ ∈ C I.card := dollProjQ_cast_mem hc (congrArg Finset.card hI).symm
    let d := dollQRecvWord hq hk y
    have hy0 : hammingDist (seqRow c ⟨0, by omega⟩) (y ⟨0, by omega⟩) ≤ 1 := by
      simpa using hy ⟨0, by omega⟩
    have hdist : hammingDist u₀ d ≤ 1 := by
      refine le_trans ?_ hy0; simp only [hammingDist]
      refine Finset.card_le_card_of_injOn (fun t ↦ I.orderEmbOfFin rfl t) (fun t ht ↦ ?_)
        ((I.orderEmbOfFin rfl).injective.injOn)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      intro heq0; apply ht
      let j := I.orderEmbOfFin rfl t; have hj := Finset.orderEmbOfFin_mem I rfl t
      have hjc : j ∈ dollHighPosQ q k hk c := hI ▸ hj
      have hj_eq : (dollHighPosQ q k hk c).orderEmbOfFin rfl
          (t.cast (congrArg Finset.card hI)) = j :=
        (orderEmbOfFin_eq_of_eq hI (congrArg Finset.card hI) rfl rfl t).symm
      have hu_t : u₀ t = qaryA2EquivFin q k hq hk ⟨c j, (Finset.mem_filter.mp hjc).2⟩ := by
        simp only [u₀, dollProjQ]; congr 1; exact Subtype.ext (congrArg c hj_eq)
      have hrep_A2 : qaryRepairCol hq hk (fun i ↦ y i j) ∈ qaryA2 q k hk :=
        qaryRepairCol_mem_qaryA2 hq hk (Finset.mem_filter.mp hj).2 fun i₁ i₂ hi₁ h12 ↦ by
          rw [hy_pos i₁ hi₁, hy_pos i₂ (lt_of_lt_of_le hi₁ h12)]; exact (c j).mono h12
      have hcol_eq : (fun i ↦ y i j) = (c j).vec := by
        funext i; by_cases hi : i.val = 0
        · rw [show i = ⟨0, by omega⟩ from Fin.ext hi]; exact heq0.symm
        · exact congrFun (hy_pos i (Nat.pos_of_ne_zero hi)) j
      have hd_t : d t = qaryA2EquivFin q k hq hk ⟨c j, (Finset.mem_filter.mp hjc).2⟩ := by
        dsimp only [d, dollQRecvWord]; split_ifs with hmem
        · congr 1; exact Subtype.ext (qaryRepairCol_eq_of_eq hq hk hcol_eq)
        · exact absurd hrep_A2 hmem
      rw [hu_t, hd_t]
    have hex : ∃ c' ∈ C I.card, hammingDist c' d ≤ 1 := ⟨u₀, hu₀_mem, hdist⟩
    funext j; by_cases hj : j ∈ I
    · have hrec_j : dollRecoverQ q k n hq hk C y j =
          ((qaryA2EquivFin q k hq hk).symm (u₀ ((I.orderIsoOfFin rfl).symm ⟨j, hj⟩))).1 := by
        dsimp only [dollRecoverQ]; split_ifs with h1
        · rw [hsingle I.card _ (Classical.choose_spec hex).1 u₀ hu₀_mem d
            (Classical.choose_spec hex).2 hdist]
        · exact absurd hj h1
      rw [hrec_j]
      have hj_eq : (dollHighPosQ q k hk c).orderEmbOfFin rfl
          (((I.orderIsoOfFin rfl).symm ⟨j, hj⟩).cast (congrArg Finset.card hI)) = j := by
        rw [← orderEmbOfFin_eq_of_eq hI (congrArg Finset.card hI) rfl rfl,
          orderEmbOfFin_symm_apply rfl hj]
      have hu_eq : u₀ ((I.orderIsoOfFin rfl).symm ⟨j, hj⟩) =
          qaryA2EquivFin q k hq hk ⟨c j, (Finset.mem_filter.mp
            (hI ▸ hj : j ∈ dollHighPosQ q k hk c)).2⟩ := by
        simp only [u₀, dollProjQ]; congr 1; exact Subtype.ext (congrArg c hj_eq)
      rw [hu_eq, (qaryA2EquivFin q k hq hk).symm_apply_apply]
    · have hrec_j : dollRecoverQ q k n hq hk C y j = qaryRepairCol hq hk fun i ↦ y i j := by
        dsimp only [dollRecoverQ]; split_ifs with h1 <;> [exact absurd h1 hj; rfl]
      rw [hrec_j]; have hc_not : c j ∉ qaryA2 q k hk := fun h ↦
        hj (hI ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
      exact qaryRepairCol_eq_of_not_A2 hq hk hc_not fun i hi ↦ by rw [hy_pos i hi, seqRow_apply]
  intro c₁ hc₁ c₂ hc₂ y hy₁ hy₂; exact (hrec c₁ hc₁ y hy₁).symm.trans (hrec c₂ hc₂ y hy₂)

private noncomputable def dollAssembleQ (q k n l : ℕ) (hq : 1 ≤ q) (hk : 2 ≤ k)
    (mask : constWeightVecs n l) (u : Fin l → Fin (qaryA2 q k hk).card)
    (z : Fin (n - l) → qaryA1 q k hk) : OrderedSeq q k n :=
  let h1 : (onePositions mask.1).card = l := by
    rw [card_onePositions, mem_constWeightVecs.mp mask.2]
  let h0 : (Finset.univ \ onePositions mask.1).card = n - l := by rw [card_sdiff_univ, h1]
  fun j ↦ if hj : j ∈ onePositions mask.1 then
      ((qaryA2EquivFin q k hq hk).symm
        (u (((onePositions mask.1).orderIsoOfFin h1).symm ⟨j, hj⟩))).1
    else (z (((Finset.univ \ onePositions mask.1).orderIsoOfFin h0).symm
        ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩)).1

private lemma dollHighPosQ_dollAssembleQ {q k n l : ℕ} (hq : 1 ≤ q) (hk : 2 ≤ k)
    (mask : constWeightVecs n l) (u : Fin l → Fin (qaryA2 q k hk).card)
    (z : Fin (n - l) → qaryA1 q k hk) :
    dollHighPosQ q k hk (dollAssembleQ q k n l hq hk mask u z) = onePositions mask.1 := by
  ext j; rw [dollHighPosQ, Finset.mem_filter]; simp only [Finset.mem_univ, true_and, dollAssembleQ]
  by_cases hj : j ∈ onePositions mask.1
  · simp only [hj, ↓reduceDIte, iff_true]; exact ((qaryA2EquivFin q k hq hk).symm _).2
  · simp only [hj, ↓reduceDIte, iff_false]
    intro hmem; rw [mem_qaryA2_iff hk] at hmem; exact hmem ((mem_qaryA1_iff hk).mp (z _).2)

private lemma dollProjQ_dollAssembleQ {q k n l : ℕ} (hq : 1 ≤ q) (hk : 2 ≤ k)
    (mask : constWeightVecs n l) (u : Fin l → Fin (qaryA2 q k hk).card)
    (z : Fin (n - l) → qaryA1 q k hk) (t : Fin l) :
    dollProjQ q k hq hk (dollAssembleQ q k n l hq hk mask u z)
      (t.cast (by rw [dollHighPosQ_dollAssembleQ, card_onePositions,
        mem_constWeightVecs.mp mask.2])) = u t := by
  let s := dollAssembleQ q k n l hq hk mask u z
  have h1 : (onePositions mask.1).card = l := by
    rw [card_onePositions, mem_constWeightVecs.mp mask.2]
  have hpos := dollHighPosQ_dollAssembleQ hq hk mask u z
  have hm : (dollHighPosQ q k hk s).card = l := by rw [hpos, h1]
  have hemb := orderEmbOfFin_eq_of_eq hpos hm rfl h1 (t.cast hm.symm)
  have hcast : (t.cast hm.symm).cast hm = t := Fin.ext rfl
  have hjmem := Finset.orderEmbOfFin_mem (onePositions mask.1) h1 t
  have hsymm := orderIsoOfFin_symm_orderEmbOfFin h1 t
  simp only [dollProjQ]
  rw [show (⟨s ((dollHighPosQ q k hk s).orderEmbOfFin rfl (t.cast hm.symm)),
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem _ rfl (t.cast hm.symm))).2⟩ :
      qaryA2 q k hk) = (qaryA2EquivFin q k hq hk).symm (u t) from by
    apply Subtype.ext; dsimp only; rw [hemb, hcast]
    simp only [s, dollAssembleQ, hjmem, ↓reduceDIte, hsymm]]
  exact (qaryA2EquivFin q k hq hk).apply_symm_apply (u t)

private noncomputable def dollQFiberEquiv (q k n l : ℕ) (hq : 1 ≤ q) (hk : 2 ≤ k)
    (C : (m : ℕ) → Finset (Fin m → Fin (qaryA2 q k hk).card)) :
    {s : OrderedSeq q k n // s ∈ dollCodeQ q k n hq hk C ∧ (dollHighPosQ q k hk s).card = l} ≃
      constWeightVecs n l × C l × (Fin (n - l) → qaryA1 q k hk) where
  toFun s :=
    let maskVec := posMask (dollHighPosQ q k hk s.1)
    have h0 : (Finset.univ \ onePositions maskVec).card = n - l := by
      rw [card_sdiff_univ, onePositions_posMask, s.2.2]
    let u : Fin l → Fin (qaryA2 q k hk).card := fun t ↦ dollProjQ q k hq hk s.1 (t.cast s.2.2.symm)
    let z : Fin (n - l) → qaryA1 q k hk := fun t ↦
      ⟨s.1 ((Finset.univ \ onePositions maskVec).orderEmbOfFin h0 t), by
        have hnot := (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem _ h0 t)).2
        have hnot' : (Finset.univ \ onePositions maskVec).orderEmbOfFin h0 t ∉
            dollHighPosQ q k hk s.1 := fun hm ↦ hnot (by simpa [maskVec] using hm)
        simp only [dollHighPosQ, Finset.mem_filter, Finset.mem_univ, true_and, qaryA2,
          Finset.mem_sdiff, not_not] at hnot'; exact hnot'⟩
    (⟨maskVec, s.2.2 ▸ mem_constWeightVecs_posMask _⟩, ⟨u, dollProjQ_cast_mem s.2.1 s.2.2⟩, z)
  invFun p :=
    let s := dollAssembleQ q k n l hq hk p.1 p.2.1.1 p.2.2
    have hcard : (dollHighPosQ q k hk s).card = l := by
      rw [dollHighPosQ_dollAssembleQ, card_onePositions, mem_constWeightVecs.mp p.1.2]
    have hs_mem : s ∈ dollCodeQ q k n hq hk C := by
      classical
      rw [dollCodeQ, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      have hcast : ∀ (m : ℕ) (hm : m = l) (f : Fin m → Fin (qaryA2 q k hk).card),
          (∀ t : Fin m, f t = p.2.1.1 (t.cast hm)) → f ∈ C m := by
        intro m hm f hf; subst hm; convert p.2.1.2 using 1; exact funext hf
      exact hcast _ hcard _ fun t ↦ dollProjQ_dollAssembleQ hq hk p.1 p.2.1.1 p.2.2 (t.cast hcard)
    ⟨s, hs_mem, hcard⟩
  left_inv s := by
    apply Subtype.ext; funext j; dsimp only [dollAssembleQ]
    have h0 : (Finset.univ \ onePositions (posMask (dollHighPosQ q k hk s.1))).card = n - l := by
      rw [card_sdiff_univ, onePositions_posMask, s.2.2]
    by_cases hj' : j ∈ onePositions (posMask (dollHighPosQ q k hk s.1))
    · rw [dite_eq_left hj']; have hj : j ∈ dollHighPosQ q k hk s.1 := by simpa using hj'
      simp only [dollProjQ]
      have hidx := orderEmb_posMask_idx (dollHighPosQ q k hk s.1) s.2.2
        (h1 := by rw [onePositions_posMask, s.2.2]) hj
      rw [(qaryA2EquivFin q k hq hk).symm_apply_apply]; exact congrArg s.1 hidx
    · rw [dite_eq_right hj']
      rw [orderEmbOfFin_symm_apply h0 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj'⟩)]
  right_inv p := by
    rcases p with ⟨mask, u, z⟩; have hpos := dollHighPosQ_dollAssembleQ hq hk mask u.1 z
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · apply Subtype.ext; funext j; dsimp only [posMask]; rw [hpos]
      rcases finTwo_eq_zero_or_one (mask.1 j) with h | h <;> simp [h]
    · apply Subtype.ext; funext t; exact dollProjQ_dollAssembleQ hq hk mask u.1 z t
    · funext t; apply Subtype.ext; dsimp only
      have h0b : (Finset.univ \ onePositions mask.1).card = n - l := by
        rw [card_sdiff_univ, card_onePositions, mem_constWeightVecs.mp mask.2]
      rw [orderEmb_sdiff_posMask mask hpos t _ h0b]
      have hjnot := (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem _ h0b t)).2
      simp only [dollAssembleQ, hjnot, ↓reduceDIte, orderIsoOfFin_symm_orderEmbOfFin]

theorem card_dollCodeQ (q k n : ℕ) (hq : 1 ≤ q) (hk : 2 ≤ k)
    (C : (l : ℕ) → Finset (Fin l → Fin (qaryA2 q k hk).card)) :
    (dollCodeQ q k n hq hk C).card =
      ∑ l ∈ Finset.range (n + 1), n.choose l * (alphabetSize q (k - 2)) ^ (n - l) * (C l).card := by
  classical
  rw [card_eq_sum_card_filter_le (dollCodeQ q k n hq hk C) (fun s ↦ (dollHighPosQ q k hk s).card) n
    (fun s _ ↦ by simpa using Finset.card_le_univ (dollHighPosQ q k hk s))]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hcard_eq : ((dollCodeQ q k n hq hk C).filter fun s ↦ (dollHighPosQ q k hk s).card = l).card =
      Fintype.card {s : OrderedSeq q k n // s ∈ dollCodeQ q k n hq hk C ∧
        (dollHighPosQ q k hk s).card = l} := by
    rw [← Fintype.card_coe]; exact Fintype.card_congr ⟨fun s ↦ ⟨s.1, Finset.mem_filter.mp s.2⟩,
      fun s ↦ ⟨s.1, Finset.mem_filter.mpr s.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [hcard_eq, Fintype.card_congr (dollQFiberEquiv q k n l hq hk C), Fintype.card_prod,
    Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, card_constWeightVecs, card_qaryA1 q k hq hk]; ring

/-- Explicit $Q$-ary single-substitution correcting code family for arbitrary $Q \ge 1$ and $l$
(Varshamov–Tenengolts-style modular parity checks $\sum x_i \equiv 0 \pmod{2Q - 1}$,
$\sum (i + 1) x_i \equiv 0 \pmod{lQ}$ for $l \ge 3$; singleton for $l \le 2$). -/
def qarySingleSubCode (l Q : ℕ) : Finset (Fin l → Fin Q) :=
  if 3 ≤ l then
    Finset.univ.filter fun x : Fin l → Fin Q ↦
      (∑ i : Fin l, (x i).val) % (2 * Q - 1) = 0 ∧
      (∑ i : Fin l, (i.val + 1) * (x i).val) % (l * Q) = 0
  else if hl0 : l = 0 then {fun j ↦ Fin.elim0 (hl0 ▸ j)}
  else if hQ : 1 ≤ Q then {fun _ ↦ ⟨0, hQ⟩} else ∅

lemma zero_mem_qarySingleSubCode {l Q : ℕ} (hQ : 1 ≤ Q) :
    (fun _ : Fin l ↦ (⟨0, hQ⟩ : Fin Q)) ∈ qarySingleSubCode l Q := by
  by_cases hl : 3 ≤ l
  · simp [qarySingleSubCode, hl]
  · simp only [qarySingleSubCode, hl, ↓reduceIte]; split_ifs with hl0
    · simp only [Finset.mem_singleton]; exact funext fun j ↦ Fin.elim0 (hl0 ▸ j)
    · simp

private lemma int_eq_zero_of_abs_lt_dvd {d x : ℤ} (hdvd : d ∣ x) (hlt : |x| < d) : x = 0 := by
  rcases hdvd with ⟨k, rfl⟩; rw [abs_mul] at hlt
  have hd_pos : 0 < d := lt_of_le_of_lt (mul_nonneg (abs_nonneg d) (abs_nonneg k)) hlt
  rw [abs_of_pos hd_pos] at hlt; have hk_lt : |k| < 1 := by nlinarith
  have hk0 : k = 0 := by have := abs_lt.mp hk_lt; omega
  simp [hk0]

private lemma sum_sub_eq_sum_filter {l : ℕ} (f g w : Fin l → ℤ) (S : Finset (Fin l))
    (hS : ∀ i, i ∉ S → f i = g i) :
    (∑ i : Fin l, w i * f i) - ∑ i : Fin l, w i * g i = ∑ i ∈ S, w i * (f i - g i) := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
  have h1 : Finset.univ.filter (· ∈ S) = S := by ext i; simp
  have h2 : ∑ i ∈ Finset.univ.filter (· ∉ S), (w i * f i - w i * g i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [hS i (Finset.mem_filter.mp hi).2, sub_self]
  rw [h1, h2, add_zero]; exact Finset.sum_congr rfl fun i _ ↦ (mul_sub _ _ _).symm

theorem qarySingleSubCode_singleError (l Q : ℕ) {c₁ c₂ d : Fin l → Fin Q}
    (hc₁ : c₁ ∈ qarySingleSubCode l Q) (hc₂ : c₂ ∈ qarySingleSubCode l Q)
    (hd₁ : hammingDist c₁ d ≤ 1) (hd₂ : hammingDist c₂ d ≤ 1) : c₁ = c₂ := by
  by_cases hl : 3 ≤ l
  · by_cases hQ : Q ≤ 1
    · funext i; exact Fin.ext (by have := (c₁ i).isLt; have := (c₂ i).isLt; omega)
    · have hQ2 : 2 ≤ Q := by omega
      simp only [qarySingleSubCode, hl, ↓reduceIte, Finset.mem_filter, Finset.mem_univ,
        true_and] at hc₁ hc₂
      have htri : hammingDist c₁ c₂ ≤ 2 := by
        have h := hammingDist_triangle c₁ d c₂; rw [hammingDist_comm d c₂] at h; omega
      let S := Finset.univ.filter fun i : Fin l ↦ c₁ i ≠ c₂ i
      have hSnot : ∀ i, i ∉ S → ((c₁ i).val : ℤ) = ((c₂ i).val : ℤ) := fun i hi ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi; rw [hi]
      have hdvd1 : ((2 * Q - 1 : ℕ) : ℤ) ∣
          (∑ i : Fin l, ((c₁ i).val : ℤ)) - ∑ i : Fin l, ((c₂ i).val : ℤ) :=
        Int.dvd_sub (by norm_cast; exact Nat.dvd_of_mod_eq_zero hc₁.1)
          (by norm_cast; exact Nat.dvd_of_mod_eq_zero hc₂.1)
      have hdiff_sum : (2 * Q - 1 : ℤ) ∣ ∑ i ∈ S, (((c₁ i).val : ℤ) - ((c₂ i).val : ℤ)) := by
        have heq := sum_sub_eq_sum_filter (fun i ↦ ((c₁ i).val : ℤ)) (fun i ↦ ((c₂ i).val : ℤ))
          (fun _ ↦ 1) S hSnot
        simp only [one_mul] at heq; rw [← heq]
        simpa [Nat.cast_sub (by omega : 1 ≤ 2 * Q)] using hdvd1
      have hdvd2 : ((l * Q : ℕ) : ℤ) ∣ (∑ i : Fin l, (i.val + 1 : ℤ) * ((c₁ i).val : ℤ)) -
          ∑ i : Fin l, (i.val + 1 : ℤ) * ((c₂ i).val : ℤ) :=
        Int.dvd_sub (by norm_cast; exact Nat.dvd_of_mod_eq_zero hc₁.2)
          (by norm_cast; exact Nat.dvd_of_mod_eq_zero hc₂.2)
      have hdiff_wsum : (l * Q : ℤ) ∣
          ∑ i ∈ S, ((i.val + 1 : ℤ) * (((c₁ i).val : ℤ) - ((c₂ i).val : ℤ))) := by
        rw [← sum_sub_eq_sum_filter _ _ (fun i ↦ (i.val + 1 : ℤ)) S hSnot]; simpa using hdvd2
      rcases Nat.lt_or_eq_of_le (htri : S.card ≤ 2) with hlt2 | h2
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hlt2) with h0 | h1
        · funext i; by_contra hne; exact Finset.notMem_empty i
            (Finset.card_eq_zero.mp h0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        · obtain ⟨i, hiS⟩ := Finset.card_eq_one.mp h1; change S = {i} at hiS
          rw [hiS, Finset.sum_singleton] at hdiff_sum
          have hne : ((c₁ i).val : ℤ) - ((c₂ i).val : ℤ) ≠ 0 := fun h0 ↦
            (Finset.mem_filter.mp (by rw [hiS]; simp : i ∈ S)).2 (Fin.ext (by omega))
          have hbd : |((c₁ i).val : ℤ) - ((c₂ i).val : ℤ)| < 2 * Q - 1 := by
            have := (c₁ i).isLt; have := (c₂ i).isLt; exact abs_lt.mpr ⟨by omega, by omega⟩
          exact absurd (int_eq_zero_of_abs_lt_dvd hdiff_sum hbd) hne
      · obtain ⟨i₁, i₂, hne12, hiS⟩ := Finset.card_eq_two.mp h2; change S = {i₁, i₂} at hiS
        rw [hiS, Finset.sum_pair hne12] at hdiff_sum hdiff_wsum
        set Δ₁ : ℤ := ((c₁ i₁).val : ℤ) - ((c₂ i₁).val : ℤ)
        set Δ₂ : ℤ := ((c₁ i₂).val : ℤ) - ((c₂ i₂).val : ℤ)
        have hbd_sum : |Δ₁ + Δ₂| < 2 * Q - 1 := by
          have := (c₁ i₁).isLt; have := (c₂ i₁).isLt; have := (c₁ i₂).isLt; have := (c₂ i₂).isLt
          exact abs_lt.mpr ⟨by omega, by omega⟩
        have hΔ2 : Δ₂ = -Δ₁ := by have := int_eq_zero_of_abs_lt_dvd hdiff_sum hbd_sum; omega
        rw [hΔ2] at hdiff_wsum
        have hfac : (i₁.val + 1 : ℤ) * Δ₁ + (i₂.val + 1 : ℤ) * (-Δ₁) =
            ((i₁.val : ℤ) - (i₂.val : ℤ)) * Δ₁ := by ring
        rw [hfac] at hdiff_wsum
        have hne1 : Δ₁ ≠ 0 := fun h0 ↦
          (Finset.mem_filter.mp (by rw [hiS]; simp : i₁ ∈ S)).2 (Fin.ext (by omega))
        have hbd_w : |((i₁.val : ℤ) - (i₂.val : ℤ)) * Δ₁| < l * Q := by
          rw [abs_mul]; have := i₁.isLt; have := i₂.isLt
          have := (c₁ i₁).isLt; have := (c₂ i₁).isLt
          have h1 : |(i₁.val : ℤ) - (i₂.val : ℤ)| ≤ (l : ℤ) - 1 := abs_le.mpr ⟨by omega, by omega⟩
          have h2 : |Δ₁| ≤ (Q : ℤ) - 1 := abs_le.mpr ⟨by omega, by omega⟩
          refine (mul_le_mul h1 h2 (abs_nonneg _) (by omega)).trans_lt ?_
          calc ((l : ℤ) - 1) * ((Q : ℤ) - 1) = (l : ℤ) * Q - l - Q + 1 := by ring
            _ < l * Q := by omega
        rcases mul_eq_zero.mp (int_eq_zero_of_abs_lt_dvd hdiff_wsum hbd_w) with _ | hΔ0
        · exact absurd (Fin.ext (by omega) : i₁ = i₂) hne12
        · exact absurd hΔ0 hne1
  · simp only [qarySingleSubCode, hl, ↓reduceIte] at hc₁ hc₂
    split_ifs at hc₁ hc₂ with hl0 hQ <;> [exact (Finset.mem_singleton.mp hc₁).trans
      (Finset.mem_singleton.mp hc₂).symm; exact (Finset.mem_singleton.mp hc₁).trans
      (Finset.mem_singleton.mp hc₂).symm; simp at hc₁]

/-- Concrete $q$-ary $k$-resolution $(1,0,\ldots,0)$-CECC using `qarySingleSubCode`. -/
theorem dollCodeQ_concrete_isSubCECC (q k n : ℕ) (hq : 1 ≤ q) (hk : 2 ≤ k) :
    IsSubCECC (fun t : Fin k ↦ if t.val = 0 then 1 else 0)
      (dollCodeQ q k n hq hk (fun l ↦ qarySingleSubCode l (qaryA2 q k hk).card)) :=
  isSubCECC_dollCodeQ q k n hq hk _ fun l _ hc₁ _ hc₂ d hd₁ hd₂ ↦
    qarySingleSubCode_singleError l _ (d := d) hc₁ hc₂ hd₁ hd₂

/-- Exact radix image $\mathcal{A}_{3,3} = \{0,1,2,3,4,5,6,8,9,12\}$ at $q = 3, k = 3$. -/
theorem radixImage_three_three : radixImage 3 3 = {0, 1, 2, 3, 4, 5, 6, 8, 9, 12} := by
  ext m; rw [mem_radixImage_iff (by decide : 1 ≤ 3)]
  simp only [Finset.mem_insert, Finset.mem_singleton]; constructor
  · rintro ⟨n, hsum, rfl⟩
    have h01 : n 0 + n 1 ≤ 3 := by simpa [Fin.sum_univ_two] using hsum
    have hrad : ∑ i : Fin (3 - 1), n i * (3 + 1) ^ i.val = n 0 + 4 * n 1 := by
      simp [Fin.sum_univ_two]; ring
    rw [hrad]; have ⟨ha, hb⟩ : n 0 ≤ 3 ∧ n 1 ≤ 3 := ⟨by omega, by omega⟩
    interval_cases n 0 <;> interval_cases n 1 <;> omega
  · have hit (a b : ℕ) (h : a + b ≤ 3 := by decide) : ∃ n : Fin (3 - 1) → ℕ,
        (∑ i, n i ≤ 3) ∧ a + 4 * b = ∑ i, n i * (3 + 1) ^ i.val :=
      ⟨![a, b], by simpa [Fin.sum_univ_two] using h, by simp [Fin.sum_univ_two]; ring⟩
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      [exact hit 0 0; exact hit 1 0; exact hit 2 0; exact hit 3 0; exact hit 0 1;
       exact hit 1 1; exact hit 2 1; exact hit 0 2; exact hit 1 2; exact hit 0 3]

private lemma orderEmb_radixImage_33 (i : Fin 10) :
    ((radixImage 3 3).orderEmbOfFin (card_radixImage 3 3 (by decide))) (i.cast (by decide)) =
      ![0, 1, 2, 3, 4, 5, 6, 8, 9, 12] i := by
  let f : Fin 10 → ℕ := fun j ↦
    ((radixImage 3 3).orderEmbOfFin (card_radixImage 3 3 (by decide))) (j.cast (by decide))
  have hm (j : Fin 10) : f j ∈ ({0, 1, 2, 3, 4, 5, 6, 8, 9, 12} : Finset ℕ) :=
    radixImage_three_three ▸
      Finset.orderEmbOfFin_mem (radixImage 3 3) (card_radixImage 3 3 (by decide))
        (j.cast (by decide))
  have hlt (a b : Fin 10) (h : a < b := by decide) : f a < f b :=
    ((radixImage 3 3).orderEmbOfFin _).strictMono (Fin.lt_def.mpr h)
  have hall : f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 2 ∧ f 3 = 3 ∧ f 4 = 4 ∧
      f 5 = 5 ∧ f 6 = 6 ∧ f 7 = 8 ∧ f 8 = 9 ∧ f 9 = 12 := by
    have h0 := hm 0; have h1 := hm 1; have h2 := hm 2; have h3 := hm 3; have h4 := hm 4
    have h5 := hm 5; have h6 := hm 6; have h7 := hm 7; have h8 := hm 8; have h9 := hm 9
    have l0 := hlt 0 1; have l1 := hlt 1 2; have l2 := hlt 2 3; have l3 := hlt 3 4
    have l4 := hlt 4 5; have l5 := hlt 5 6; have l6 := hlt 6 7; have l7 := hlt 7 8
    have l8 := hlt 8 9
    simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9; omega
  fin_cases i <;> simp [f, hall]

private lemma orderedLetterEquivFin_33_of_radix {σ : OrderedLetter 3 3} {m : Fin 10}
    (h : radixCode 3 3 σ = ![0, 1, 2, 3, 4, 5, 6, 8, 9, 12] m) :
    orderedLetterEquivFin 3 3 (by decide) σ = m.cast (by decide) := by
  apply ((radixImage 3 3).orderEmbOfFin (card_radixImage 3 3 (by decide))).injective
  rw [orderedLetterEquivFin_apply, orderEmb_radixImage_33 m, h]

/-- At $q = 3, k = 3$, $\mathcal{A}_1$ maps to $\{0, 1, 4\} \subseteq \Sigma_{10}$. -/
theorem qaryA1Fin_three_three :
    (qaryA1Fin 3 3 (by decide) (by decide)).image Fin.val = {0, 1, 4} := by
  classical
  have hA1 : qaryA1 3 3 (by decide) =
      {⟨![0, 0, 0], by decide⟩, ⟨![0, 0, 1], by decide⟩, ⟨![0, 0, 2], by decide⟩} := by
    ext σ; rw [mem_qaryA1_iff (by decide)]
    simp only [Finset.mem_insert, Finset.mem_singleton, OrderedLetter.ext_iff]
    refine ⟨fun h1 ↦ ?_, fun h ↦ by rcases h with h | h | h <;> simp [h]⟩
    have h1' : σ.vec 1 = 0 := Fin.ext h1
    have h0 : σ.vec 0 = 0 := le_antisymm ((σ.mono (by decide)).trans_eq h1') (Fin.zero_le _)
    rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) (σ.vec 2) with h2 | h2 | h2 <;>
      [left; (right; left); (right; right)] <;> funext i <;> fin_cases i <;> simp [h0, h1', h2]
  have hr : ∀ (a : Fin 3) (hm : Monotone ![0, 0, a]),
      radixCode 3 3 ⟨![0, 0, a], hm⟩ = ![0, 1, 4] a := fun a hm ↦ by
    fin_cases a <;> · simp only [radixCode_def, letterWeight_def]; decide
  simp [qaryA1Fin, hA1, Finset.image_insert, Finset.image_singleton,
    orderedLetterEquivFin_33_of_radix (m := 0) (hr 0 _),
    orderedLetterEquivFin_33_of_radix (m := 1) (hr 1 _),
    orderedLetterEquivFin_33_of_radix (m := 4) (hr 2 _)]

/-- At $q = 3, k = 3$, $\mathcal{A}_2$ maps to $\{2, 3, 5, 6, 7, 8, 9\} \subseteq \Sigma_{10}$. -/
theorem qaryA2Fin_three_three :
    (qaryA2Fin 3 3 (by decide) (by decide)).image Fin.val = {2, 3, 5, 6, 7, 8, 9} := by
  have himg : (qaryA2Fin 3 3 (by decide) (by decide)).image Fin.val =
      (Finset.univ : Finset (Fin (alphabetSize 3 3))).image Fin.val \
        (qaryA1Fin 3 3 (by decide) (by decide)).image Fin.val := by
    rw [qaryA2Fin, qaryA2, Finset.image_sdiff Finset.univ (qaryA1 3 3 (by decide))
        (orderedLetterEquivFin 3 3 (by decide)).injective, Finset.image_sdiff _ _ Fin.val_injective]
    have huniv : Finset.univ.image (orderedLetterEquivFin 3 3 (by decide)) = Finset.univ :=
      Finset.eq_univ_of_forall fun x ↦ Finset.mem_image.mpr ⟨_, Finset.mem_univ _,
        (orderedLetterEquivFin 3 3 (by decide)).apply_symm_apply x⟩
    rw [huniv, ← qaryA1Fin]
  have huniv_val : (Finset.univ : Finset (Fin (alphabetSize 3 3))).image Fin.val =
      Finset.range 10 := by
    ext m; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    have hcard : alphabetSize 3 3 = 10 := by decide
    exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ hcard ▸ a.isLt, fun hm ↦ ⟨⟨m, hcard ▸ hm⟩, rfl⟩⟩
  rw [himg, huniv_val, qaryA1Fin_three_three]; decide

/-- Counterexample (`l. 1471`): at $q = 3, k = 3$, $k_0 = \min(\mathcal{A}_2) = 2$ and
$Q = |\mathcal{A}_2| = 7$, while $9 \in \mathcal{A}_2$ satisfies $\neg (9 - k_0 < Q)$. -/
theorem qaryA2_sub_min_not_lt_card_33 :
    let A2 := qaryA2Fin 3 3 (by decide) (by decide)
    ∃ (hne : A2.Nonempty) (a : Fin (alphabetSize 3 3)),
      a ∈ A2 ∧ ¬ a.val - (A2.min' hne).val < A2.card := by
  set A2 := qaryA2Fin 3 3 (by decide) (by decide); have hA2 := qaryA2Fin_three_three
  obtain ⟨a9, ha9, ha9v⟩ := Finset.mem_image.mp (by rw [hA2]; decide : 9 ∈ A2.image Fin.val)
  have hcard : A2.card = 7 := by
    rw [← Finset.card_image_of_injective A2 Fin.val_injective, hA2]; decide
  obtain ⟨a2, ha2, ha2v⟩ := Finset.mem_image.mp (by rw [hA2]; decide : 2 ∈ A2.image Fin.val)
  have hmin : A2.min' ⟨a9, ha9⟩ = a2 := (Finset.min'_eq_iff _ _ _).mpr ⟨ha2, fun b hb ↦ by
    have hm : b.val ∈ ({2, 3, 5, 6, 7, 8, 9} : Finset ℕ) := hA2 ▸ Finset.mem_image_of_mem _ hb
    change a2.val ≤ b.val; rw [ha2v]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm; omega⟩
  refine ⟨⟨a9, ha9⟩, a9, ha9, ?_⟩; rw [hmin, hcard, ha2v, ha9v]; decide
end QaryExtension
end Papers.arxiv_2602_16406
