module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanuš Kameník, "On certain fine
   properties of sequence spaces" (metadata: "On Certian Fine Properties of Sequence Spaces"),
   arXiv:2609.17143 (2026-09-15; no version suffix supplied), https://arxiv.org/abs/2609.17143.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17143.SequenceSpaces

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Data.Nat.ModEq

/-!
# Associate Duality and Lorentz–Luxemburg Bidual Theorem

Formalizes the fundamental sequence identity `φ_X(n) φ_{X'}(n) = n` for rearrangement-invariant
Banach sequence spaces and the Lorentz–Luxemburg biduality theorem `X'' = X` (`‖a‖_{X''} = ‖a‖_X`)
for Banach sequence spaces from Hanuš Kameník, *On certain fine properties of sequence spaces*
(`arXiv:2609.17143`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_17143.fundamentalSeq_mul_associate_fundamentalSeq`:
  `φ_X(n) φ_{X'}(n) = n` for every r.i. Banach sequence norm `normX` and `n : ℕ`.
* `Papers.arxiv_2609_17143.associateNorm_associateNorm_eq`:
  Lorentz–Luxemburg bidual theorem `‖a‖_{X''} = ‖a‖_X` for any Banach sequence norm `normX`.
* `Papers.arxiv_2609_17143.associateNorm_associateNorm_eq_fun`:
  functional identity `associateNorm (associateNorm normX) = normX`.

## Source correspondence

* Section 3 and Section 5 (`body.tex:237, 868-874, 1125`, citing `[Ben:88, Ch. 2.5]`):
  `fundamentalSeq_mul_associate_fundamentalSeq`.
* Section 5 (`body.tex:890-893`, citing `[Ben:88, Ch. 1, Thm. 2.7]`):
  `associateNorm_associateNorm_eq`, `associateNorm_associateNorm_eq_fun`.

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2609_17143

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### Auxiliary finite-dimensional and truncation lemmas -/

private lemma ereal_coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, EReal.coe_add, ih]

private def cyclicShiftEquiv (n j : ℕ) (hn : 0 < n) : ℕ ≃ ℕ where
  toFun k := if k < n then (k + j) % n else k
  invFun m := if m < n then (m + (n - j % n)) % n else m
  left_inv k := by
    by_cases hk : k < n
    · have hlt : (k + j) % n < n := Nat.mod_lt _ hn
      simp only [hk, hlt, ↓reduceIte]
      have hjm : j % n < n := Nat.mod_lt j hn
      have hdiv : n * (j / n) + j % n = j := Nat.div_add_mod j n
      have hsum : k + j + (n - j % n) = k + n * (j / n + 1) := by
        rw [Nat.mul_add, mul_one]; omega
      rw [Nat.mod_add_mod, hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
    · simp [hk]
  right_inv m := by
    by_cases hm : m < n
    · have hlt : (m + (n - j % n)) % n < n := Nat.mod_lt _ hn
      simp only [hm, hlt, ↓reduceIte]
      have hjm : j % n < n := Nat.mod_lt j hn
      have hdiv : n * (j / n) + j % n = j := Nat.div_add_mod j n
      have hsum : m + (n - j % n) + j = m + n * (j / n + 1) := by
        rw [Nat.mul_add, mul_one]; omega
      rw [Nat.mod_add_mod, hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm]
    · simp [hm]

private lemma cyclicShiftEquiv_apply (n j : ℕ) (hn : 0 < n) (k : ℕ) :
    cyclicShiftEquiv n j hn k = if k < n then (k + j) % n else k := rfl

/-! ### Fundamental sequence identity for associate Banach sequence spaces -/

/-- Fundamental sequence identity `φ_X(n) φ_{X'}(n) = n` for any rearrangement-invariant Banach
sequence space `X`. -/
theorem fundamentalSeq_mul_associate_fundamentalSeq
    {normX : MeasurableSeq → ℝ≥0∞} (hX : IsBanachSeqNorm normX)
    (hri : IsRearrangementInvariant normX) (n : ℕ) :
    fundamentalSeq normX n * fundamentalSeq (associateNorm normX) n = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [fundamentalSeq_zero hX.norm_zero, zero_mul, Nat.cast_zero]
  have hphi_pos : 0 < fundamentalSeq normX n :=
    fundamentalSeq_pos hX.isQuasiBanachSeqNorm hn
  have hphi_lt : fundamentalSeq normX n < ∞ :=
    fundamentalSeq_lt_top hX.isQuasiBanachSeqNorm n
  apply le_antisymm
  · have hsum_range : ∀ b : MeasurableSeq,
        (∑' k : ℕ, enormSeq (charSeq (Finset.range n : Set ℕ)) k * enormSeq b k) =
          ∑ k ∈ Finset.range n, enormSeq b k := by
      intro b
      rw [tsum_eq_sum (s := Finset.range n)]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [enormSeq_charSeq, Set.indicator_of_mem (Finset.mem_coe.2 hk), Pi.one_apply, one_mul]
      · intro k hk
        rw [enormSeq_charSeq, Set.indicator_of_notMem (Finset.mem_coe.not.2 hk), zero_mul]
    have hle_div : fundamentalSeq (associateNorm normX) n ≤
        (n : ℝ≥0∞) / fundamentalSeq normX n := by
      rw [fundamentalSeq_apply, associateNorm_apply]
      refine iSup₂_le fun b hb ↦ ?_
      rw [hsum_range b,
        ENNReal.le_div_iff_mul_le (Or.inl hphi_pos.ne') (Or.inl hphi_lt.ne)]
      have hb_lt : ∀ m : ℕ, enormSeq b m < ∞ := fun m ↦
        hX.isQuasiBanachSeqNorm.enormSeq_lt_top_of_norm_lt_top (hb.trans_lt (by norm_num)) m
      let bTrunc : MeasurableSeq := fun k ↦
        if k < n then ((enormSeq b k : ℝ≥0∞) : EReal) else 0
      have hbTrunc_norm : normX bTrunc ≤ 1 := by
        have h0 : ∀ k, 0 ≤ bTrunc k := fun k ↦ by
          dsimp only [bTrunc]
          split_ifs
          · exact EReal.coe_ennreal_nonneg _
          · exact le_rfl
        have hle : bTrunc ≤ absSeq b := fun k ↦ by
          dsimp only [bTrunc]
          rw [absSeq_apply, ← enormSeq_apply]
          split_ifs
          · exact le_rfl
          · exact EReal.coe_ennreal_nonneg _
        calc normX bTrunc ≤ normX (absSeq b) := hX.mono_nonneg h0 hle
          _ = normX b := (hX.map_absSeq b).symm
          _ ≤ 1 := hb
      let bShift : ℕ → MeasurableSeq := fun j ↦ bTrunc ∘ cyclicShiftEquiv n j hn
      have hbShift_norm : ∀ j : ℕ, normX (bShift j) ≤ 1 := fun j ↦ by
        have hdist : distFn (bShift j) = distFn bTrunc :=
          distFn_comp_equiv bTrunc (cyclicShiftEquiv n j hn)
        rw [(isRearrangementInvariant_iff.1 hri) hdist]
        exact hbTrunc_norm
      have hsum_eq : (∑ j ∈ Finset.range n, bShift j) =
          seqSMul (∑ m ∈ Finset.range n, (enormSeq b m).toReal)
            (charSeq (Finset.range n : Set ℕ)) := by
        ext k
        rw [Finset.sum_apply, seqSMul_apply]
        by_cases hk : k < n
        · rw [charSeq_of_mem (Finset.mem_coe.2 (Finset.mem_range.2 hk)), mul_one,
            ereal_coe_finset_sum]
          have hterm : ∀ j ∈ Finset.range n,
              bShift j k = ((enormSeq b (cyclicShiftEquiv n k hn j) : ℝ≥0∞) : EReal) := by
            intro j hj
            have hj' : j < n := Finset.mem_range.1 hj
            have hmodlt : (k + j) % n < n := Nat.mod_lt _ hn
            dsimp only [bShift, Function.comp_apply, bTrunc]
            rw [cyclicShiftEquiv_apply, cyclicShiftEquiv_apply]
            simp only [hk, hj', hmodlt, ↓reduceIte, add_comm j k]
          rw [Finset.sum_congr rfl hterm]
          refine Finset.sum_equiv (cyclicShiftEquiv n k hn) (fun j ↦ ?_) (fun m _ ↦ ?_)
          · rw [Finset.mem_range, Finset.mem_range, cyclicShiftEquiv_apply]
            split_ifs with hj
            · exact iff_of_true hj (Nat.mod_lt _ hn)
            · exact iff_of_false hj hj
          · rw [EReal.coe_ennreal_toReal (hb_lt _).ne]
        · rw [charSeq_of_notMem (by simpa [Finset.mem_coe, Finset.mem_range] using hk), mul_zero]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          dsimp only [bShift, Function.comp_apply, bTrunc]
          rw [cyclicShiftEquiv_apply]
          simp [hk]
      have hcoef : ENNReal.ofReal |∑ m ∈ Finset.range n, (enormSeq b m).toReal| =
          ∑ m ∈ Finset.range n, enormSeq b m := by
        have hnn : 0 ≤ ∑ m ∈ Finset.range n, (enormSeq b m).toReal :=
          Finset.sum_nonneg fun m _ ↦ ENNReal.toReal_nonneg
        rw [abs_of_nonneg hnn, ENNReal.ofReal_sum_of_nonneg fun m _ ↦ ENNReal.toReal_nonneg]
        refine Finset.sum_congr rfl fun m _ ↦ ENNReal.ofReal_toReal (hb_lt m).ne
      calc (∑ m ∈ Finset.range n, enormSeq b m) * fundamentalSeq normX n
          = ENNReal.ofReal |∑ m ∈ Finset.range n, (enormSeq b m).toReal| *
              normX (charSeq (Finset.range n : Set ℕ)) := by
            rw [hcoef, fundamentalSeq_apply]
        _ = normX (seqSMul (∑ m ∈ Finset.range n, (enormSeq b m).toReal)
              (charSeq (Finset.range n : Set ℕ))) := (hX.map_seqSMul _ _).symm
        _ = normX (∑ j ∈ Finset.range n, bShift j) := by rw [hsum_eq]
        _ ≤ ∑ j ∈ Finset.range n, normX (bShift j) := hX.map_finsetSum_le _ _
        _ ≤ ∑ _j ∈ Finset.range n, (1 : ℝ≥0∞) := Finset.sum_le_sum fun j _ ↦ hbShift_norm j
        _ = (n : ℝ≥0∞) := by simp
    rw [mul_comm]
    exact (ENNReal.le_div_iff_mul_le (Or.inl hphi_pos.ne') (Or.inl hphi_lt.ne)).1 hle_div
  · have hholder := tsum_enorm_mul_le_norm_mul_associateNorm hX.eq_zero_iff
      (fun c hc a ↦ by rw [hX.map_seqSMul, abs_of_nonneg hc])
      (fun k ↦ hX.charSeq_lt_top {k} (by simp))
      (charSeq (Finset.range n : Set ℕ)) (charSeq (Finset.range n : Set ℕ))
    rw [← fundamentalSeq_apply normX n, ← fundamentalSeq_apply (associateNorm normX) n] at hholder
    have hsum : (∑' k : ℕ, enormSeq (charSeq (Finset.range n : Set ℕ)) k *
        enormSeq (charSeq (Finset.range n : Set ℕ)) k) = (n : ℝ≥0∞) := by
      rw [tsum_eq_sum (s := Finset.range n)]
      · calc ∑ k ∈ Finset.range n, enormSeq (charSeq (Finset.range n : Set ℕ)) k *
              enormSeq (charSeq (Finset.range n : Set ℕ)) k
            = ∑ _k ∈ Finset.range n, (1 : ℝ≥0∞) := Finset.sum_congr rfl fun k hk ↦ by
                rw [enormSeq_charSeq, Set.indicator_of_mem (Finset.mem_coe.2 hk),
                  Pi.one_apply, one_mul]
          _ = (n : ℝ≥0∞) := by simp
      · intro k hk
        rw [enormSeq_charSeq, Set.indicator_of_notMem (Finset.mem_coe.not.2 hk), zero_mul]
    exact hsum ▸ hholder

/-! ### Lorentz–Luxemburg Bidual Theorem -/

private def aTrunc (a : MeasurableSeq) (N : ℕ) : MeasurableSeq :=
  fun k ↦ if k < N then min (a k) (N : EReal) else 0

private lemma aTrunc_zero_nonneg (a : MeasurableSeq) (k : ℕ) : 0 ≤ aTrunc a 0 k := by
  simp [aTrunc]

private lemma aTrunc_mono {a : MeasurableSeq} (ha : ∀ k, 0 ≤ a k) : Monotone (aTrunc a) := by
  intro N M hNM k
  dsimp only [aTrunc]
  by_cases hkN : k < N
  · have hkM : k < M := hkN.trans_le hNM
    simp only [hkN, hkM, ↓reduceIte]
    exact min_le_min_left (a k) (Nat.cast_le.2 hNM)
  · by_cases hkM : k < M
    · simp only [hkN, hkM, ↓reduceIte]
      exact le_min (ha k) (EReal.coe_nonneg.2 (Nat.cast_nonneg M))
    · simp [hkN, hkM]

private lemma aTrunc_le {a : MeasurableSeq} (ha : ∀ k, 0 ≤ a k) (N : ℕ) : aTrunc a N ≤ a := by
  intro k
  dsimp only [aTrunc]
  split_ifs
  · exact min_le_left _ _
  · exact ha k

private lemma aTrunc_tendsto {a : MeasurableSeq} (ha : ∀ k, 0 ≤ a k) (k : ℕ) :
    Tendsto (fun N ↦ aTrunc a N k) atTop (𝓝 (a k)) := by
  have hsup : (⨆ N : ℕ, aTrunc a N k) = a k := by
    apply le_antisymm
    · exact iSup_le fun N ↦ aTrunc_le ha N k
    · cases h : a k with
      | bot =>
          have h0 := ha k
          rw [h] at h0
          exact absurd h0 (by simp)
      | top =>
          by_contra! hlt
          have h0 : 0 ≤ ⨆ N : ℕ, aTrunc a N k :=
            (aTrunc_zero_nonneg a k).trans (le_iSup (fun N ↦ aTrunc a N k) 0)
          have hne_bot : (⨆ N : ℕ, aTrunc a N k) ≠ ⊥ := fun hbot ↦ by
            rw [hbot] at h0
            exact absurd h0 (by simp)
          set r : ℝ := (⨆ N : ℕ, aTrunc a N k).toReal
          have hcoe : (r : EReal) = ⨆ N : ℕ, aTrunc a N k :=
            EReal.coe_toReal hlt.ne hne_bot
          let N : ℕ := max (k + 1) (⌈r⌉₊ + 1)
          have hkN : k < N := by omega
          have hrN : r < (N : ℝ) := by
            have hceil : r ≤ (⌈r⌉₊ : ℝ) := Nat.le_ceil r
            have hle : (⌈r⌉₊ + 1 : ℕ) ≤ N := le_max_right _ _
            have hlt' : (⌈r⌉₊ : ℝ) < (N : ℝ) := by
              exact_mod_cast (by omega : ⌈r⌉₊ < N)
            exact hceil.trans_lt hlt'
          have hval : aTrunc a N k = (N : EReal) := by
            simp only [aTrunc, hkN, ↓reduceIte, h, min_eq_right le_top]
          have hle_sup : (N : EReal) ≤ (r : EReal) := by
            rw [← hval, hcoe]
            exact le_iSup (fun M ↦ aTrunc a M k) N
          exact absurd (EReal.coe_le_coe_iff.1 hle_sup) (not_le_of_gt hrN)
      | coe r =>
          let N : ℕ := max (k + 1) ⌈r⌉₊
          have hkN : k < N := by omega
          have hrN : (r : EReal) ≤ (N : EReal) := by
            exact_mod_cast (Nat.le_ceil r).trans (Nat.cast_le.2 (le_max_right (k + 1) ⌈r⌉₊))
          have hval : aTrunc a N k = (r : EReal) := by
            simp only [aTrunc, hkN, ↓reduceIte, h, min_eq_left hrN]
          exact hval ▸ le_iSup (fun M ↦ aTrunc a M k) N
  rw [← hsup]
  exact tendsto_atTop_iSup fun i j hij ↦ aTrunc_mono ha hij k

private def embedN {N : ℕ} (w : Fin N → ℝ) : MeasurableSeq :=
  fun k ↦ if hk : k < N then (w ⟨k, hk⟩ : EReal) else 0

private lemma embedN_zero (N : ℕ) : embedN (0 : Fin N → ℝ) = 0 := by
  ext k
  dsimp only [embedN]
  split_ifs <;> simp

private lemma embedN_add {N : ℕ} (w₁ w₂ : Fin N → ℝ) :
    embedN (w₁ + w₂) = embedN w₁ + embedN w₂ := by
  ext k
  simp only [embedN, Pi.add_apply]
  split_ifs
  · exact EReal.coe_add _ _
  · simp

private lemma embedN_smul {N : ℕ} (c : ℝ) (w : Fin N → ℝ) :
    embedN (c • w) = seqSMul c (embedN w) := by
  ext k
  simp only [embedN, seqSMul_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · exact EReal.coe_mul _ _
  · simp

private lemma embedN_eq_sum {N : ℕ} (w : Fin N → ℝ) :
    embedN w = ∑ i : Fin N, seqSMul (w i) (charSeq ({i.1} : Set ℕ)) := by
  ext k
  rw [Finset.sum_apply]
  dsimp only [embedN]
  split_ifs with hk
  · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin N)]
    · rw [seqSMul_apply, charSeq_of_mem (mem_singleton k), mul_one]
    · intro i _ hne
      have hne' : k ≠ i.1 := fun heq ↦ hne (Fin.ext heq.symm)
      rw [seqSMul_apply, charSeq_of_notMem (mem_singleton_iff.not.2 hne'), mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ (⟨k, hk⟩ : Fin N)) hmem
  · refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
    have hne : k ≠ i.1 := by omega
    rw [seqSMul_apply, charSeq_of_notMem (mem_singleton_iff.not.2 hne), mul_zero]

private lemma enormSeq_embedN {N : ℕ} (w : Fin N → ℝ) (k : ℕ) :
    enormSeq (embedN w) k = if hk : k < N then ENNReal.ofReal |w ⟨k, hk⟩| else 0 := by
  rw [enormSeq_apply]
  dsimp only [embedN]
  split_ifs with hk
  · exact EReal.abs_def _
  · simp

private lemma normX_embedN_le_sum {normX : MeasurableSeq → ℝ≥0∞} (hX : IsBanachSeqNorm normX)
    {N : ℕ} (w : Fin N → ℝ) :
    normX (embedN w) ≤ ∑ i : Fin N, ENNReal.ofReal |w i| * normX (charSeq ({i.1} : Set ℕ)) := by
  rw [embedN_eq_sum w]
  refine (hX.map_finsetSum_le _ _).trans ?_
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [hX.map_seqSMul]

private lemma normX_embedN_lt_top {normX : MeasurableSeq → ℝ≥0∞} (hX : IsBanachSeqNorm normX)
    {N : ℕ} (w : Fin N → ℝ) : normX (embedN w) < ∞ := by
  refine lt_of_le_of_lt (normX_embedN_le_sum hX w) ?_
  rw [ENNReal.sum_lt_top]
  intro i _
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hX.charSeq_lt_top {i.1} (by simp))

private lemma continuous_toReal_normX_embedN {normX : MeasurableSeq → ℝ≥0∞}
    (hX : IsBanachSeqNorm normX) (N : ℕ) :
    Continuous (fun w : Fin N → ℝ ↦ (normX (embedN w)).toReal) := by
  let f : (Fin N → ℝ) → ℝ := fun w ↦ (normX (embedN w)).toReal
  let C : ℝ := ∑ i : Fin N, (normX (charSeq ({i.1} : Set ℕ))).toReal
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have htri : ∀ w₁ w₂ : Fin N → ℝ, |f w₁ - f w₂| ≤ f (w₁ - w₂) := fun w₁ w₂ ↦ by
    have h12 : f w₁ ≤ f (w₁ - w₂) + f w₂ := by
      have hnorm : normX (embedN w₁) ≤ normX (embedN (w₁ - w₂)) + normX (embedN w₂) := by
        have hsum : embedN w₁ = embedN (w₁ - w₂) + embedN w₂ := by
          rw [← embedN_add, sub_add_cancel]
        rw [hsum]
        exact hX.map_add_le _ _
      have hto := ENNReal.toReal_mono
        (ENNReal.add_ne_top.2 ⟨(normX_embedN_lt_top hX _).ne, (normX_embedN_lt_top hX _).ne⟩)
        hnorm
      rwa [ENNReal.toReal_add (normX_embedN_lt_top hX _).ne (normX_embedN_lt_top hX _).ne] at hto
    have h21 : f w₂ ≤ f (w₁ - w₂) + f w₁ := by
      have hneg : normX (embedN (w₂ - w₁)) = normX (embedN (w₁ - w₂)) := by
        have heq : embedN (w₂ - w₁) = seqSMul (-1) (embedN (w₁ - w₂)) := by
          rw [← embedN_smul, neg_one_smul, neg_sub]
        rw [heq, hX.map_seqSMul, abs_neg, abs_one, ENNReal.ofReal_one, one_mul]
      have hnorm : normX (embedN w₂) ≤ normX (embedN (w₁ - w₂)) + normX (embedN w₁) := by
        have hsum : embedN w₂ = embedN (w₂ - w₁) + embedN w₁ := by
          rw [← embedN_add, sub_add_cancel]
        rw [hsum, ← hneg]
        exact hX.map_add_le _ _
      have hto := ENNReal.toReal_mono
        (ENNReal.add_ne_top.2 ⟨(normX_embedN_lt_top hX _).ne, (normX_embedN_lt_top hX _).ne⟩)
        hnorm
      rwa [ENNReal.toReal_add (normX_embedN_lt_top hX _).ne (normX_embedN_lt_top hX _).ne] at hto
    rw [abs_le]
    constructor <;> linarith
  have hbound : ∀ w : Fin N → ℝ, f w ≤ C * ‖w‖ := fun w ↦ by
    have hsum : normX (embedN w) ≤
        ∑ i : Fin N, ENNReal.ofReal |w i| * normX (charSeq ({i.1} : Set ℕ)) :=
      normX_embedN_le_sum hX w
    have hfin : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        ENNReal.ofReal |w i| * normX (charSeq ({i.1} : Set ℕ)) ≠ ∞ := fun i _ ↦
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hX.charSeq_lt_top {i.1} (by simp))).ne
    have hto := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hfin) hsum
    rw [ENNReal.toReal_sum hfin] at hto
    have hterm : ∀ i : Fin N, (ENNReal.ofReal |w i| * normX (charSeq ({i.1} : Set ℕ))).toReal ≤
        (normX (charSeq ({i.1} : Set ℕ))).toReal * ‖w‖ := fun i ↦ by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm w i) ENNReal.toReal_nonneg
    calc f w ≤ ∑ i : Fin N, (ENNReal.ofReal |w i| * normX (charSeq ({i.1} : Set ℕ))).toReal := hto
      _ ≤ ∑ i : Fin N, (normX (charSeq ({i.1} : Set ℕ))).toReal * ‖w‖ :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = C * ‖w‖ := (Finset.sum_mul Finset.univ _ ‖w‖).symm
  rw [Metric.continuous_iff]
  intro w₁ ε hε
  refine ⟨ε / (C + 1), div_pos hε (by linarith), fun w₂ hw₂ ↦ ?_⟩
  have hw₂' : ‖w₂ - w₁‖ < ε / (C + 1) := by rwa [dist_eq_norm] at hw₂
  rw [Real.dist_eq]
  calc |f w₂ - f w₁| ≤ f (w₂ - w₁) := htri w₂ w₁
    _ ≤ C * ‖w₂ - w₁‖ := hbound (w₂ - w₁)
    _ ≤ (C + 1) * ‖w₂ - w₁‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hw₂' (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

private lemma normX_embedN_le_associate_bidual {normX : MeasurableSeq → ℝ≥0∞}
    (hX : IsBanachSeqNorm normX) {N : ℕ} (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i) :
    normX (embedN v) ≤ associateNorm (associateNorm normX) (embedN v) := by
  by_cases hv0 : v = 0
  · subst hv0
    rw [embedN_zero, hX.norm_zero]
    exact zero_le
  have hembed_ne : embedN v ≠ 0 := fun h0 ↦ hv0 <| funext fun i ↦ by
    have hi := congr_fun h0 i.1
    simp only [embedN, i.2, ↓reduceDIte, Pi.zero_apply] at hi
    exact EReal.coe_eq_zero.1 hi
  have hpos : 0 < normX (embedN v) :=
    pos_iff_ne_zero.2 fun h0 ↦ hembed_ne ((hX.eq_zero_iff _).1 h0)
  have hlt : normX (embedN v) < ∞ := normX_embedN_lt_top hX v
  let r : ℝ := (normX (embedN v)).toReal
  have hr_pos : 0 < r := ENNReal.toReal_pos hpos.ne' hlt.ne
  have hr_eq : ENNReal.ofReal r = normX (embedN v) := ENNReal.ofReal_toReal hlt.ne
  by_contra! hlt_dual
  set y : ℝ≥0∞ := associateNorm (associateNorm normX) (embedN v)
  have hy_lt : y < ∞ := hlt_dual.trans hlt
  have hy_eq : ENNReal.ofReal y.toReal = y := ENNReal.ofReal_toReal hy_lt.ne
  have hy_real_lt : y.toReal < r := by
    rw [← ENNReal.ofReal_lt_ofReal_iff hr_pos, hy_eq, hr_eq]
    exact hlt_dual
  let θ : ℝ := (y.toReal / r + 1) / 2
  have hθ_pos : 0 < θ := by
    have : 0 ≤ y.toReal / r := div_nonneg ENNReal.toReal_nonneg hr_pos.le
    dsimp only [θ]
    linarith
  have hθ_lt : θ < 1 := by
    have : y.toReal / r < 1 := (div_lt_one hr_pos).2 hy_real_lt
    dsimp only [θ]
    linarith
  have hy_lt_θr : y.toReal < θ * r := by
    have hmul : θ * r = (y.toReal + r) / 2 := by
      dsimp only [θ]
      field_simp [hr_pos.ne']
    linarith
  let K : Set (Fin N → ℝ) := {w | normX (embedN w) ≤ 1}
  have hK_conv : Convex ℝ K := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    change normX (embedN (a • w₁ + b • w₂)) ≤ 1
    rw [embedN_add, embedN_smul, embedN_smul]
    calc normX (seqSMul a (embedN w₁) + seqSMul b (embedN w₂))
        ≤ normX (seqSMul a (embedN w₁)) + normX (seqSMul b (embedN w₂)) := hX.map_add_le _ _
      _ = ENNReal.ofReal |a| * normX (embedN w₁) + ENNReal.ofReal |b| * normX (embedN w₂) := by
          rw [hX.map_seqSMul, hX.map_seqSMul]
      _ ≤ ENNReal.ofReal a * 1 + ENNReal.ofReal b * 1 := by
          rw [abs_of_nonneg ha, abs_of_nonneg hb]
          exact add_le_add (mul_le_mul_of_nonneg_left hw₁ zero_le)
            (mul_le_mul_of_nonneg_left hw₂ zero_le)
      _ = 1 := by
          rw [mul_one, mul_one, ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  have hK_closed : IsClosed K := by
    have hK_eq : K = (fun w : Fin N → ℝ ↦ (normX (embedN w)).toReal) ⁻¹' Set.Iic 1 := by
      ext w
      change normX (embedN w) ≤ 1 ↔ (normX (embedN w)).toReal ≤ 1
      have hne : normX (embedN w) ≠ ∞ := (normX_embedN_lt_top hX w).ne
      constructor
      · intro h
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top h
      · intro h
        simpa [ENNReal.ofReal_toReal hne] using ENNReal.ofReal_le_ofReal h
    rw [hK_eq]
    exact isClosed_Iic.preimage (continuous_toReal_normX_embedN hX N)
  have h0K : (0 : Fin N → ℝ) ∈ K := by
    change normX (embedN 0) ≤ 1
    rw [embedN_zero, hX.norm_zero]
    exact zero_le
  let x₀ : Fin N → ℝ := (θ * r)⁻¹ • v
  have hx₀_norm : normX (embedN x₀) = ENNReal.ofReal θ⁻¹ := by
    dsimp only [x₀]
    have hpos_tr : 0 < θ * r := mul_pos hθ_pos hr_pos
    rw [embedN_smul, hX.map_seqSMul, abs_of_nonneg (inv_nonneg.2 hpos_tr.le), ← hr_eq,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hpos_tr.le)]
    congr 1
    field_simp [hθ_pos.ne', hr_pos.ne']
  have hx₀_not_K : x₀ ∉ K := fun hxK ↦ by
    change normX (embedN x₀) ≤ 1 at hxK
    rw [hx₀_norm, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hxK
    have h1_lt : 1 < θ⁻¹ := (one_lt_inv₀ hθ_pos).2 hθ_lt
    exact (not_lt_of_ge hxK) h1_lt
  obtain ⟨L, u, hLK, hu_lt⟩ := geometric_hahn_banach_closed_point hK_conv hK_closed hx₀_not_K
  have hu_pos : 0 < u := by
    have h0 := hLK 0 h0K
    rwa [map_zero] at h0
  let c : Fin N → ℝ := fun i ↦ L (Pi.single i 1)
  have hL_eq : ∀ w : Fin N → ℝ, L w = ∑ i : Fin N, w i * c i := fun w ↦ by
    have hw : w = ∑ i : Fin N, w i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    nth_rw 1 [hw]
    simp [map_sum, map_smul, smul_eq_mul, c]
  let g : MeasurableSeq := fun k ↦ if hk : k < N then ((|c ⟨k, hk⟩| / u : ℝ) : EReal) else 0
  have hg_enorm : ∀ k : ℕ,
      enormSeq g k = if hk : k < N then ENNReal.ofReal (|c ⟨k, hk⟩| / u) else 0 := fun k ↦ by
    rw [enormSeq_apply]
    dsimp only [g]
    split_ifs with hk
    · rw [EReal.abs_def, abs_of_nonneg (div_nonneg (abs_nonneg _) hu_pos.le)]
    · simp
  have hg_assoc : associateNorm normX g ≤ 1 := by
    rw [associateNorm_apply]
    refine iSup₂_le fun b hb ↦ ?_
    have hb_lt : ∀ k : ℕ, enormSeq b k < ∞ := fun k ↦
      hX.isQuasiBanachSeqNorm.enormSeq_lt_top_of_norm_lt_top (hb.trans_lt (by norm_num)) k
    let w : Fin N → ℝ := fun i ↦
      if 0 ≤ c i then (enormSeq b i.1).toReal else -(enormSeq b i.1).toReal
    have hw_abs : ∀ i : Fin N, |w i| = (enormSeq b i.1).toReal := fun i ↦ by
      dsimp only [w]
      split_ifs
      · exact abs_of_nonneg ENNReal.toReal_nonneg
      · rw [abs_neg, abs_of_nonneg ENNReal.toReal_nonneg]
    have hw_mul : ∀ i : Fin N, w i * c i = (enormSeq b i.1).toReal * |c i| := fun i ↦ by
      dsimp only [w]
      split_ifs with hc
      · rw [abs_of_nonneg hc]
      · rw [abs_of_neg (not_le.1 hc), neg_mul, mul_neg]
    have hwK : w ∈ K := by
      change normX (embedN w) ≤ 1
      have h0 : ∀ k, 0 ≤ absSeq (embedN w) k := absSeq_nonneg _
      have hle : absSeq (embedN w) ≤ absSeq b := fun k ↦ by
        rw [absSeq_apply, absSeq_apply, ← enormSeq_apply, ← enormSeq_apply, enormSeq_embedN]
        split_ifs with hk
        · rw [hw_abs ⟨k, hk⟩, ENNReal.ofReal_toReal (hb_lt k).ne]
        · exact EReal.coe_ennreal_nonneg _
      calc normX (embedN w) = normX (absSeq (embedN w)) := hX.map_absSeq _
        _ ≤ normX (absSeq b) := hX.mono_nonneg h0 hle
        _ = normX b := (hX.map_absSeq b).symm
        _ ≤ 1 := hb
    have hLw : ∑ i : Fin N, (enormSeq b i.1).toReal * |c i| < u := by
      simpa only [← hw_mul, ← hL_eq w] using hLK w hwK
    have hreal_le : ∑ i : Fin N, (|c i| / u) * (enormSeq b i.1).toReal ≤ 1 := by
      calc ∑ i : Fin N, (|c i| / u) * (enormSeq b i.1).toReal
          = (∑ i : Fin N, (enormSeq b i.1).toReal * |c i|) / u := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              ring
        _ ≤ u / u := div_le_div_of_nonneg_right hLw.le hu_pos.le
        _ = 1 := div_self hu_pos.ne'
    have hsum_eq : (∑' k : ℕ, enormSeq g k * enormSeq b k) =
        ∑ i : Fin N, ENNReal.ofReal ((|c i| / u) * (enormSeq b i.1).toReal) := by
      rw [tsum_eq_sum (s := Finset.range N)]
      · rw [← Fin.sum_univ_eq_sum_range (fun i ↦ enormSeq g i * enormSeq b i) N]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [hg_enorm, i.2, ↓reduceDIte, Fin.eta]
        rw [ENNReal.ofReal_mul (div_nonneg (abs_nonneg _) hu_pos.le),
          ENNReal.ofReal_toReal (hb_lt i.1).ne]
      · intro k hk
        have hnk : ¬ k < N := Finset.mem_range.not.1 hk
        simp only [hg_enorm, hnk, ↓reduceDIte, zero_mul]
    rw [hsum_eq, ← ENNReal.ofReal_sum_of_nonneg
      fun i _ ↦ mul_nonneg (div_nonneg (abs_nonneg _) hu_pos.le) ENNReal.toReal_nonneg]
    exact (ENNReal.ofReal_le_ofReal hreal_le).trans_eq ENNReal.ofReal_one
  have hx₀_gt : θ * r < ∑ i : Fin N, v i * (|c i| / u) := by
    have hLx₀ : L x₀ ≤ ∑ i : Fin N, x₀ i * |c i| := by
      rw [hL_eq x₀]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hx₀_nn : 0 ≤ x₀ i := mul_nonneg (inv_nonneg.2 (mul_pos hθ_pos hr_pos).le) (hv i)
      exact mul_le_mul_of_nonneg_left (le_abs_self (c i)) hx₀_nn
    have hu_lt' : u < (θ * r)⁻¹ * ∑ i : Fin N, v i * |c i| := by
      calc u < L x₀ := hu_lt
        _ ≤ ∑ i : Fin N, x₀ i * |c i| := hLx₀
        _ = (θ * r)⁻¹ * ∑ i : Fin N, v i * |c i| := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            dsimp only [x₀, Pi.smul_apply, smul_eq_mul]
            ring
    have hmul : θ * r * u < ∑ i : Fin N, v i * |c i| := by
      have h := mul_lt_mul_of_pos_left hu_lt' (mul_pos hθ_pos hr_pos)
      rwa [← mul_assoc, mul_inv_cancel₀ (mul_pos hθ_pos hr_pos).ne', one_mul] at h
    calc θ * r = (θ * r * u) / u := (mul_div_cancel_right₀ _ hu_pos.ne').symm
      _ < (∑ i : Fin N, v i * |c i|) / u := div_lt_div_of_pos_right hmul hu_pos
      _ = ∑ i : Fin N, v i * (|c i| / u) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ ↦ mul_div_assoc _ _ _
  have hθr_le : ENNReal.ofReal (θ * r) ≤ y := by
    have hsum_eq : (∑' k : ℕ, enormSeq (embedN v) k * enormSeq g k) =
        ∑ i : Fin N, ENNReal.ofReal (v i * (|c i| / u)) := by
      rw [tsum_eq_sum (s := Finset.range N)]
      · rw [← Fin.sum_univ_eq_sum_range (fun i ↦ enormSeq (embedN v) i * enormSeq g i) N]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [enormSeq_embedN, hg_enorm, i.2, ↓reduceDIte, Fin.eta, abs_of_nonneg (hv i)]
        rw [ENNReal.ofReal_mul (hv i)]
      · intro k hk
        have hnk : ¬ k < N := Finset.mem_range.not.1 hk
        simp only [enormSeq_embedN, hnk, ↓reduceDIte, zero_mul]
    have hle_dual : (∑' k : ℕ, enormSeq (embedN v) k * enormSeq g k) ≤ y := by
      dsimp only [y]
      rw [associateNorm_apply]
      exact le_iSup₂_of_le g hg_assoc le_rfl
    calc ENNReal.ofReal (θ * r)
        ≤ ENNReal.ofReal (∑ i : Fin N, v i * (|c i| / u)) := ENNReal.ofReal_le_ofReal hx₀_gt.le
      _ = ∑ i : Fin N, ENNReal.ofReal (v i * (|c i| / u)) :=
          ENNReal.ofReal_sum_of_nonneg fun i _ ↦
            mul_nonneg (hv i) (div_nonneg (abs_nonneg _) hu_pos.le)
      _ = ∑' k : ℕ, enormSeq (embedN v) k * enormSeq g k := hsum_eq.symm
      _ ≤ y := hle_dual
  have hy_lt' : y < ENNReal.ofReal (θ * r) := by
    rw [← hy_eq, ENNReal.ofReal_lt_ofReal_iff (mul_pos hθ_pos hr_pos)]
    exact hy_lt_θr
  exact (not_lt_of_ge hθr_le) hy_lt'

/-- **Lorentz–Luxemburg Bidual Theorem** (`[Ben:88, Ch. 1]`): for any Banach sequence
norm `normX`, the second associate norm coincides with `normX`, i.e., `‖a‖_{X''} = ‖a‖_X`. -/
theorem associateNorm_associateNorm_eq {normX : MeasurableSeq → ℝ≥0∞}
    (hX : IsBanachSeqNorm normX) (a : MeasurableSeq) :
    associateNorm (associateNorm normX) a = normX a := by
  apply le_antisymm
  · rw [associateNorm_apply]
    refine iSup₂_le fun u hu ↦ ?_
    have h := tsum_enorm_mul_le_norm_mul_associateNorm hX.eq_zero_iff
      (fun c hc b ↦ by rw [hX.map_seqSMul, abs_of_nonneg hc])
      (fun k ↦ hX.charSeq_lt_top {k} (by simp)) a u
    exact h.trans (by simpa using mul_le_mul_of_nonneg_left hu zero_le)
  · rw [hX.map_absSeq a, ← associateNorm_absSeq (associateNorm normX) a]
    set a' : MeasurableSeq := absSeq a
    have ha' : ∀ k, 0 ≤ a' k := absSeq_nonneg a
    rw [← hX.iSup_of_monotone (aTrunc_zero_nonneg a') (aTrunc_mono ha') (aTrunc_tendsto ha')]
    refine iSup_le fun N ↦ ?_
    let v : Fin N → ℝ := fun i ↦ (aTrunc a' N i.1).toReal
    have hv_nn : ∀ i : Fin N, 0 ≤ v i := fun i ↦ by
      dsimp only [v]
      refine EReal.toReal_nonneg ?_
      exact (aTrunc_zero_nonneg a' i.1).trans (aTrunc_mono ha' (Nat.zero_le N) i.1)
    have hv_eq : embedN v = aTrunc a' N := by
      ext k
      dsimp only [embedN, v]
      split_ifs with hk
      · have h0 : 0 ≤ aTrunc a' N k :=
          (aTrunc_zero_nonneg a' k).trans (aTrunc_mono ha' (Nat.zero_le N) k)
        have htop : aTrunc a' N k ≠ ⊤ := by
          simp only [aTrunc, hk, ↓reduceIte]
          exact ((min_le_right _ _).trans_lt (EReal.coe_lt_top _)).ne
        have hbot : aTrunc a' N k ≠ ⊥ := fun hbot ↦ by
          rw [hbot] at h0
          exact absurd h0 (by simp)
        exact EReal.coe_toReal htop hbot
      · simp only [aTrunc, hk, ↓reduceIte]
    have hle_trunc : normX (aTrunc a' N) ≤ associateNorm (associateNorm normX) (aTrunc a' N) := by
      rw [← hv_eq]
      exact normX_embedN_le_associate_bidual hX v hv_nn
    have hnn_trunc : ∀ k, 0 ≤ aTrunc a' N k := fun k ↦
      (aTrunc_zero_nonneg a' k).trans (aTrunc_mono ha' (Nat.zero_le N) k)
    exact hle_trunc.trans
      (associateNorm_mono_nonneg (associateNorm normX) hnn_trunc (aTrunc_le ha' N))

/-- Functional form of the Lorentz–Luxemburg bidual theorem:
`associateNorm (associateNorm normX) = normX`. -/
theorem associateNorm_associateNorm_eq_fun {normX : MeasurableSeq → ℝ≥0∞}
    (hX : IsBanachSeqNorm normX) :
    associateNorm (associateNorm normX) = normX :=
  funext (associateNorm_associateNorm_eq hX)

end Papers.arxiv_2609_17143
