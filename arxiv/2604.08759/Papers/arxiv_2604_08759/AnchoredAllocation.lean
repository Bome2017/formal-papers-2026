module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Shin Huang, Chao Tian, Krishna
   Narayanan, "Optimal Multi-bit Generative Watermarking Schemes Under Worst-Case False-Alarm
   Constraints", arXiv:2604.08759 (v1), https://arxiv.org/abs/2604.08759. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_08759.Decomposition

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Ring

/-!
# Anchored Keys and Layered Step-Vector Allocation $P_m^{(2)}$

Formalization of Section 5.3.1, Appendix C.2, and part of Appendix D of Yu-Shin Huang, Chao Tian,
and Krishna Narayanan, "Optimal Multi-bit Generative Watermarking Schemes Under Worst-Case
False-Alarm Constraints" (`arXiv:2604.08759v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Anchored keys & slice cardinality**: `anchoredKeys`, `anchoredSliceCard`,
  `anchoredSliceCard_pos`, `card_anchoredKeys`, `card_anchoredKeys_inter_preimageX_tail`,
  `card_anchoredKeys_diff_biUnion_preimageX`, `sum_card_anchoredKeys_inter_preimageX_le`.
- **Layered step-vector $P_m^{(2)}$**: `stepCoeff`, `stepCoeff_nonneg`,
  `sum_stepCoeff_eq_decompPX2`, `pm2Layer`, `pm2`, `pm2_nonneg`, `pm2_eq_zero_of_decoder_ne`,
  `pm2_zeroReducedKey`, `xMarginal_pm2`, `sum_pm1_add_pm2_preimageX`, `cappedColSum_pm1_add_pm2`.

## Source correspondence (`opt_multibit_WM.tex`, `v1`)

- Section 5.3.1 & Appendices C.2, D (Def. 9, Alg. 3, Prop. 5): `anchoredKeys`,
  `anchoredSliceCard`, `card_anchoredKeys`, `card_anchoredKeys_inter_preimageX_tail`,
  `card_anchoredKeys_diff_biUnion_preimageX`, `stepCoeff`, `pm2Layer`, `pm2`, `xMarginal_pm2`,
  `sum_pm1_add_pm2_preimageX`, `cappedColSum_pm1_add_pm2`.
- Appendix E (sum inequality): `sum_card_anchoredKeys_inter_preimageX_le` (see `Comparison.lean`
  and `README.md#formalization-notes` for the $N = 4, T = 3, K = 2$ non-tail slice count).
-/

@[expose] public section

open scoped BigOperators
open ProbabilityTheory

namespace Papers.arxiv_2604_08759

/-! ### Anchored Key Set and Slice Cardinality -/

section AnchoredKeys

/-- The anchored key set $S(K) = \{\zeta \in \mathcal{Z}_T^N \mid \forall i \ge N - K,\,
\zeta_i \ne 0\}$. -/
def anchoredKeys (N T K : ℕ) : Finset (ReducedKey N T) :=
  Finset.univ.filter fun ζ ↦ ∀ i : Fin N, N - K ≤ i.val → ζ.1 i ≠ 0

/-- Unfolding formula for `anchoredKeys`. -/
lemma anchoredKeys_def (N T K : ℕ) :
    anchoredKeys N T K =
      Finset.univ.filter fun ζ ↦ ∀ i : Fin N, N - K ≤ i.val → ζ.1 i ≠ 0 := rfl

/-- Membership characterization for `anchoredKeys`. -/
@[simp, grind =]
lemma mem_anchoredKeys {N T K : ℕ} {ζ : ReducedKey N T} :
    ζ ∈ anchoredKeys N T K ↔ ∀ i : Fin N, N - K ≤ i.val → ζ.1 i ≠ 0 := by
  simp [anchoredKeys_def]

/-- The anchored preimage slice cardinality
$C_{N,T,K} = \binom{T - 1}{K - 1} \cdot \frac{(N - K)!}{(N - T)!} \cdot (K - 1)!$. -/
def anchoredSliceCard (N T K : ℕ) : ℕ :=
  Nat.choose (T - 1) (K - 1) * ((N - K).factorial / (N - T).factorial) * (K - 1).factorial

/-- Unfolding formula for `anchoredSliceCard`. -/
lemma anchoredSliceCard_def (N T K : ℕ) :
    anchoredSliceCard N T K =
      Nat.choose (T - 1) (K - 1) * ((N - K).factorial / (N - T).factorial) *
        (K - 1).factorial := rfl

/-- Positivity of `anchoredSliceCard N T K` when $1 \le K \le T \le N$. -/
theorem anchoredSliceCard_pos {N T K : ℕ} (hK1 : 1 ≤ K) (hKT : K ≤ T) (hTN : T ≤ N) :
    0 < anchoredSliceCard N T K :=
  Nat.mul_pos (Nat.mul_pos (Nat.choose_pos (by omega))
    (Nat.div_pos (Nat.factorial_le (by omega)) (Nat.factorial_pos _))) (Nat.factorial_pos _)

private lemma card_filter_ge_fin (N k : ℕ) (hk : k ≤ N) :
    (Finset.univ.filter fun i : Fin N ↦ N - k ≤ i.val).card = k := by
  have himg : Finset.univ.filter (fun i : Fin N ↦ N - k ≤ i.val) =
      Finset.univ.image (fun j : Fin k ↦ ⟨N - k + j.val, by omega⟩) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hi ↦ ⟨⟨i.val - (N - k), by omega⟩, Fin.ext (by simp; omega)⟩,
      fun ⟨j, hj⟩ ↦ hj ▸ Nat.le_add_right _ _⟩
  rw [himg, Finset.card_image_of_injective _ (fun _ _ h ↦
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))), Finset.card_fin]

private lemma card_tail_sub (N K : ℕ) (hKN : K ≤ N) :
    Fintype.card {i : Fin N // N - K ≤ i.val} = K := by
  have h : {i : Fin N // N - K ≤ i.val} ≃ Fin K := ⟨fun i ↦ ⟨i.1.val - (N - K), by omega⟩,
    fun j ↦ ⟨⟨N - K + j.val, by omega⟩, Nat.le_add_right _ _⟩,
    fun _ ↦ Subtype.ext (Fin.ext (by dsimp; omega)), fun _ ↦ Fin.ext (by dsimp; omega)⟩
  rw [Fintype.card_congr h, Fintype.card_fin]

private lemma card_pref_sub (N K : ℕ) : Fintype.card {i : Fin N // i.val < N - K} = N - K := by
  have h : {i : Fin N // i.val < N - K} ≃ Fin (N - K) := ⟨fun i ↦ ⟨i.1.val, i.2⟩,
    fun j ↦ ⟨⟨j.val, by omega⟩, j.isLt⟩, fun _ ↦ Subtype.ext (Fin.ext rfl), fun _ ↦ Fin.ext rfl⟩
  rw [Fintype.card_congr h, Fintype.card_fin]

private def remMsgs {N K T : ℕ} (f : {i : Fin N // N - K ≤ i.val} ↪ Fin T) : Finset (Fin T) :=
  Finset.univ \ Finset.univ.image f

private lemma card_remMsgs {N K T : ℕ} (hKN : K ≤ N)
    (f : {i : Fin N // N - K ≤ i.val} ↪ Fin T) : (remMsgs f).card = T - K := by
  rw [remMsgs, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    Finset.card_image_of_injective _ f.injective, Finset.card_univ, card_tail_sub N K hKN]

private lemma mem_remMsgs {N K T : ℕ} {f : {i : Fin N // N - K ≤ i.val} ↪ Fin T} {m : Fin T}
    (hm : ¬ ∃ i, f i = m) : m ∈ remMsgs f :=
  Finset.mem_sdiff.mpr ⟨Finset.mem_univ m, fun him ↦ by
    rcases Finset.mem_image.mp him with ⟨i, _, hi⟩; exact hm ⟨i, hi⟩⟩

private noncomputable def anchoredEmb {N T K : ℕ}
    (f : {i : Fin N // N - K ≤ i.val} ↪ Fin T)
    (g : ↥(remMsgs f) ↪ {i : Fin N // i.val < N - K}) : Fin T ↪ Fin N := by
  classical
  refine ⟨fun m ↦ if hm : ∃ i, f i = m then hm.choose.1 else (g ⟨m, mem_remMsgs hm⟩).1,
    fun m₁ m₂ heq ↦ ?_⟩
  dsimp only at heq
  by_cases h1 : ∃ i, f i = m₁ <;> by_cases h2 : ∃ i, f i = m₂ <;>
    simp only [h1, h2, dite_true, dite_false] at heq
  · rw [← h1.choose_spec, ← h2.choose_spec, Subtype.ext heq]
  · have := h1.choose.2; have := (g ⟨m₂, mem_remMsgs h2⟩).2; omega
  · have := (g ⟨m₁, mem_remMsgs h1⟩).2; have := h2.choose.2; omega
  · exact congrArg Subtype.val (g.injective (Subtype.ext heq))

private lemma anchoredEmb_apply_tail {N T K : ℕ} (f : {i : Fin N // N - K ≤ i.val} ↪ Fin T)
    (g : ↥(remMsgs f) ↪ {i : Fin N // i.val < N - K}) (i : {i : Fin N // N - K ≤ i.val}) :
    anchoredEmb f g (f i) = i.1 := by
  classical
  have hex : ∃ i', f i' = f i := ⟨i, rfl⟩
  change (if hm : ∃ i', f i' = f i then hm.choose.1 else _) = i.1
  simp only [hex, dite_true]; exact congrArg Subtype.val (f.injective hex.choose_spec)

private lemma anchoredEmb_apply_rem {N T K : ℕ} (f : {i : Fin N // N - K ≤ i.val} ↪ Fin T)
    (g : ↥(remMsgs f) ↪ {i : Fin N // i.val < N - K}) (m : ↥(remMsgs f)) :
    anchoredEmb f g m.1 = (g m).1 := by
  classical
  have hnot : ¬ ∃ i, f i = m.1 := fun ⟨i, hi⟩ ↦
    (Finset.mem_sdiff.mp m.2).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
  change (if hm : ∃ i, f i = m.1 then hm.choose.1 else _) = (g m).1; simp only [hnot, dite_false]

private noncomputable def anchoredKeysEquiv {N T K : ℕ} (hK1 : 1 ≤ K) (hKT : K ≤ T)
    (hTN : T ≤ N) :
    ↥(anchoredKeys N T K) ≃
      (Σ f : {i : Fin N // N - K ≤ i.val} ↪ Fin T,
        ↥(remMsgs f) ↪ {i : Fin N // i.val < N - K}) :=
  let huniq : ∀ ζ : ↥(anchoredKeys N T K), ∀ m : Fin T, ∃! x : Fin N, ζ.1.1 x = m.succ :=
    fun ζ m ↦ ((isReducedKey_iff_unique_pos hTN ζ.1.1).mp ζ.1.2).resolve_left (fun h0 ↦ by
      have hi₀ := mem_anchoredKeys.mp ζ.2 ⟨N - K, by omega⟩ le_rfl
      rw [h0, Pi.zero_apply] at hi₀; exact hi₀ rfl) m
  let extractF : ↥(anchoredKeys N T K) → ({i : Fin N // N - K ≤ i.val} ↪ Fin T) := fun ζ ↦
    ⟨fun i ↦ Fin.pred (ζ.1.1 i.1) (mem_anchoredKeys.mp ζ.2 i.1 i.2), fun i₁ i₂ heq ↦ by
      dsimp only at heq
      have hsucc := congrArg Fin.succ heq
      rw [Fin.succ_pred, Fin.succ_pred] at hsucc
      let m := Fin.pred (ζ.1.1 i₁.1) (mem_anchoredKeys.mp ζ.2 i₁.1 i₁.2)
      have hm1 : ζ.1.1 i₁.1 = m.succ := (Fin.succ_pred _ _).symm
      exact Subtype.ext ((huniq ζ m).unique hm1 (hsucc.symm.trans hm1))⟩
  let extractG : ∀ ζ : ↥(anchoredKeys N T K),
      ↥(remMsgs (extractF ζ)) ↪ {i : Fin N // i.val < N - K} := fun ζ ↦
    ⟨fun m ↦ ⟨(huniq ζ m.1).exists.choose, by
      by_contra hnot
      have hge := Nat.le_of_not_lt hnot
      have hf : extractF ζ ⟨_, hge⟩ = m.1 := Fin.succ_inj.mp (by
        dsimp only [extractF]
        change (Fin.pred (ζ.1.1 (huniq ζ m.1).exists.choose)
          (mem_anchoredKeys.mp ζ.2 _ hge)).succ = m.1.succ
        rw [Fin.succ_pred]; exact (huniq ζ m.1).exists.choose_spec)
      exact (Finset.mem_sdiff.mp m.2).2
        (Finset.mem_image.mpr ⟨⟨_, hge⟩, Finset.mem_univ _, hf⟩)⟩,
    fun m₁ m₂ heq ↦ Subtype.ext (Fin.succ_inj.mp <| by
      have hx : (huniq ζ m₁.1).exists.choose = (huniq ζ m₂.1).exists.choose :=
        congrArg Subtype.val heq
      have h1 := (huniq ζ m₁.1).exists.choose_spec
      have h2 := (huniq ζ m₂.1).exists.choose_spec
      rw [hx] at h1; exact h1.symm.trans h2)⟩
  let invF : (Σ f : {i : Fin N // N - K ≤ i.val} ↪ Fin T,
      ↥(remMsgs f) ↪ {i : Fin N // i.val < N - K}) → ↥(anchoredKeys N T K) := fun ⟨f, g⟩ ↦
    let e := anchoredEmb f g
    ⟨⟨keyOfEmbedding e, (isReducedKey_iff_unique_pos hTN _).mpr (Or.inr (keyOfEmbedding_unique e))⟩,
      mem_anchoredKeys.mpr fun i hi ↦ by
        have heq := anchoredEmb_apply_tail f g ⟨i, hi⟩
        dsimp only at heq
        change keyOfEmbedding e i ≠ 0
        rw [← heq, keyOfEmbedding_apply_self]
        exact Fin.succ_ne_zero _⟩
  { toFun := fun ζ ↦ ⟨extractF ζ, extractG ζ⟩
    invFun := invF
    left_inv := fun ζ ↦ by
      apply Subtype.ext; apply Subtype.ext; funext i
      let e := anchoredEmb (extractF ζ) (extractG ζ)
      change keyOfEmbedding e i = ζ.1.1 i
      by_cases him : i ∈ Set.range e
      · rcases him with ⟨m, rfl⟩; rw [keyOfEmbedding_apply_self]
        by_cases hm : ∃ idx, extractF ζ idx = m
        · rcases hm with ⟨idx, rfl⟩; rw [anchoredEmb_apply_tail]; symm
          change ζ.1.1 idx.1 = (Fin.pred (ζ.1.1 idx.1)
            (mem_anchoredKeys.mp ζ.2 idx.1 idx.2)).succ
          rw [Fin.succ_pred]
        · have heq := anchoredEmb_apply_rem _ (extractG ζ) ⟨m, mem_remMsgs hm⟩
          change m.succ = ζ.1.1 (e m); rw [heq]; exact (huniq ζ m).exists.choose_spec.symm
      · rw [keyOfEmbedding_apply_of_notMem e him]; symm; by_contra hne
        rcases Fin.eq_zero_or_eq_succ (ζ.1.1 i) with h0 | ⟨m, hm⟩
        · exact hne h0
        · refine him ⟨m, ?_⟩
          by_cases hmf : ∃ idx, extractF ζ idx = m
          · rcases hmf with ⟨idx, hidx⟩
            rw [← hidx, anchoredEmb_apply_tail]
            have hidx_val : ζ.1.1 idx.1 = m.succ := by
              rw [← hidx]
              exact (Fin.succ_pred (ζ.1.1 idx.1) (mem_anchoredKeys.mp ζ.2 idx.1 idx.2)).symm
            exact (huniq ζ m).unique hidx_val hm
          · have heq := anchoredEmb_apply_rem _ (extractG ζ) ⟨m, mem_remMsgs hmf⟩
            change e m = i; rw [heq]
            exact (huniq ζ m).unique (huniq ζ m).exists.choose_spec hm
    right_inv := fun ⟨f, g⟩ ↦ by
      have hf' : extractF (invF ⟨f, g⟩) = f := by
        refine DFunLike.ext _ _ fun i ↦ Fin.succ_inj.mp ?_
        have hne : keyOfEmbedding (anchoredEmb f g) i.1 ≠ 0 :=
          mem_anchoredKeys.mp (invF ⟨f, g⟩).2 i.1 i.2
        change (Fin.pred (keyOfEmbedding (anchoredEmb f g) i.1) hne).succ = (f i).succ
        rw [Fin.succ_pred, ← anchoredEmb_apply_tail f g i, keyOfEmbedding_apply_self]
      refine Sigma.ext hf' ?_
      have hrem : ∀ (m : Fin T) (hm1 : m ∈ remMsgs (extractF (invF ⟨f, g⟩)))
          (hm2 : m ∈ remMsgs f), (extractG (invF ⟨f, g⟩) ⟨m, hm1⟩).1 = (g ⟨m, hm2⟩).1 := by
        intro m hm1 hm2
        exact (keyOfEmbedding_unique (anchoredEmb f g) m).unique
          (huniq (invF ⟨f, g⟩) m).exists.choose_spec
          (by rw [← anchoredEmb_apply_rem f g ⟨m, hm2⟩, keyOfEmbedding_apply_self])
      have heq_f : ∀ (f₁ f₂ : {i : Fin N // N - K ≤ i.val} ↪ Fin T) (hf : f₁ = f₂)
          (g₁ : ↥(remMsgs f₁) ↪ {i : Fin N // i.val < N - K})
          (g₂ : ↥(remMsgs f₂) ↪ {i : Fin N // i.val < N - K}),
          (∀ m h1 h2, (g₁ ⟨m, h1⟩).1 = (g₂ ⟨m, h2⟩).1) → HEq g₁ g₂ := fun f₁ f₂ hf g₁ g₂ hg ↦ by
        subst hf; exact heq_of_eq (DFunLike.ext _ _ fun ⟨m, hm⟩ ↦ Subtype.ext (hg m hm hm))
      exact heq_f _ f hf' (extractG (invF ⟨f, g⟩)) g hrem }

private lemma card_rem_emb {N T K : ℕ} (hKT : K ≤ T) (hTN : T ≤ N)
    (f : {i : Fin N // N - K ≤ i.val} ↪ Fin T) :
    Fintype.card (↥(remMsgs f) ↪ {i : Fin N // i.val < N - K}) =
      (N - K).factorial / (N - T).factorial := by
  rw [Fintype.card_embedding_eq, Fintype.card_coe, card_remMsgs (hKT.trans hTN) f,
    card_pref_sub N K, Nat.descFactorial_eq_div (by omega : T - K ≤ N - K)]
  congr 2; omega

private lemma card_anchoredKeys_of_eq {N T K : ℕ} (hK1 : 1 ≤ K) (hKT : K ≤ T) (hTN : T ≤ N) :
    (anchoredKeys N T K).card =
      T.descFactorial K * ((N - K).factorial / (N - T).factorial) := by
  classical
  rw [← Fintype.card_coe (anchoredKeys N T K), Fintype.card_congr (anchoredKeysEquiv hK1 hKT hTN),
    Fintype.card_sigma]
  simp_rw [card_rem_emb hKT hTN, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Fintype.card_embedding_eq, Fintype.card_fin, card_tail_sub N K (hKT.trans hTN)]

/-- Total cardinality of the anchored key set: $|S(K)| = T \cdot C_{N,T,K}$ when
$1 \le K \le T \le N$. -/
theorem card_anchoredKeys {N T K : ℕ} (hK1 : 1 ≤ K) (hKT : K ≤ T) (hTN : T ≤ N) :
    (anchoredKeys N T K).card = T * anchoredSliceCard N T K := by
  rw [card_anchoredKeys_of_eq hK1 hKT hTN, anchoredSliceCard_def]
  have hT_eq : T = (T - 1) + 1 := by omega
  have hK_eq : K = (K - 1) + 1 := by omega
  have hdesc : T.descFactorial K = T * ((T - 1).choose (K - 1) * (K - 1).factorial) := by
    conv_lhs => rw [hT_eq, hK_eq]
    rw [Nat.succ_descFactorial_succ, Nat.descFactorial_eq_factorial_mul_choose,
      ← hT_eq, Nat.mul_comm (K - 1).factorial]
  rw [hdesc]; ring

private lemma anchoredKeysEquiv_mem_preimageX_iff {N T K : ℕ} (hK1 : 1 ≤ K) (hKT : K ≤ T)
    (hTN : T ≤ N) {x : Fin N} (hx : N - K ≤ x.val) (m : Fin T)
    (ζ : ↥(anchoredKeys N T K)) :
    ζ.1 ∈ decoderPreimageX (reducedKeyDecoder N T) x m.succ ↔
      (anchoredKeysEquiv hK1 hKT hTN ζ).1 ⟨x, hx⟩ = m := by
  simp only [mem_decoderPreimageX, reducedKeyDecoder_apply]
  have hne : ζ.1.1 x ≠ 0 := mem_anchoredKeys.mp ζ.2 x hx
  constructor
  · intro hdec; apply Fin.succ_inj.mp; change (Fin.pred (ζ.1.1 x) hne).succ = m.succ
    rw [Fin.succ_pred, hdec]
  · intro hfeq; have hsucc : (Fin.pred (ζ.1.1 x) hne).succ = m.succ := congrArg Fin.succ hfeq
    rwa [Fin.succ_pred] at hsucc

/-- Slice cardinality $|S(K) \cap \gamma_x^{-1}(m)| = C_{N,T,K}$ for any tail token
$N - K \le x$ and message $m \in \mathrm{Fin}\,T$ when $1 \le K \le T \le N$. -/
theorem card_anchoredKeys_inter_preimageX_tail {N T K : ℕ} (hK1 : 1 ≤ K) (hKT : K ≤ T)
    (hTN : T ≤ N) {x : Fin N} (hx : N - K ≤ x.val) (m : Fin T) :
    (anchoredKeys N T K ∩ decoderPreimageX (reducedKeyDecoder N T) x m.succ).card =
      anchoredSliceCard N T K := by
  classical
  let Tail := {i : Fin N // N - K ≤ i.val}; let Pref := {i : Fin N // i.val < N - K}
  let x₀ : Tail := ⟨x, hx⟩; let A := {i : Tail // i ≠ x₀}; let B := {k : Fin T // k ≠ m}
  have hA_card : Fintype.card A = K - 1 := by
    rw [Fintype.card_subtype_compl, card_tail_sub N K (hKT.trans hTN), Fintype.card_subtype_eq]
  have hB_card : Fintype.card B = T - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  let sliceSet := anchoredKeys N T K ∩ decoderPreimageX (reducedKeyDecoder N T) x m.succ
  let eqv := anchoredKeysEquiv hK1 hKT hTN
  let e1 : ↥sliceSet ≃ (Σ f : {f : Tail ↪ Fin T // f x₀ = m}, ↥(remMsgs f.1) ↪ Pref) :=
    { toFun := fun ζ ↦
        let hm := Finset.mem_inter.mp ζ.2
        ⟨⟨(eqv ⟨ζ.1, hm.1⟩).1, (anchoredKeysEquiv_mem_preimageX_iff hK1 hKT hTN hx m
          ⟨ζ.1, hm.1⟩).mp hm.2⟩, (eqv ⟨ζ.1, hm.1⟩).2⟩
      invFun := fun ⟨f, g⟩ ↦
        let ζ := eqv.symm ⟨f.1, g⟩
        ⟨ζ.1, Finset.mem_inter.mpr
          ⟨ζ.2, (anchoredKeysEquiv_mem_preimageX_iff hK1 hKT hTN hx m ζ).mpr
          (by have := congrArg Sigma.fst (eqv.apply_symm_apply ⟨f.1, g⟩); dsimp only [ζ]
              rw [this]; exact f.2)⟩⟩
      left_inv := fun ζ ↦ by
        apply Subtype.ext; dsimp only; rw [Sigma.eta]
        exact congrArg Subtype.val (eqv.symm_apply_apply ⟨ζ.1, (Finset.mem_inter.mp ζ.2).1⟩)
      right_inv := fun ⟨f, g⟩ ↦ by
        have heq := eqv.apply_symm_apply ⟨f.1, g⟩
        exact Sigma.ext (Subtype.ext (Sigma.ext_iff.mp heq).1) (Sigma.ext_iff.mp heq).2 }
  let e2 : {f : Tail ↪ Fin T // f x₀ = m} ≃ (A ↪ B) :=
    { toFun := fun f ↦
        ⟨fun i ↦ ⟨f.1 i.1, fun h ↦ i.2 (f.1.injective (h.trans f.2.symm))⟩,
          fun _ _ heq ↦ Subtype.ext (f.1.injective (congrArg Subtype.val heq))⟩
      invFun := fun g ↦
        let fn : Tail → Fin T := fun i ↦ if hi : i = x₀ then m else (g ⟨i, hi⟩).1
        ⟨⟨fn, fun i₁ i₂ heq ↦ by
          dsimp only [fn] at heq
          by_cases h1 : i₁ = x₀ <;> by_cases h2 : i₂ = x₀ <;>
            simp only [h1, h2, dite_true, dite_false] at heq
          · exact h1.trans h2.symm
          · exact False.elim ((g ⟨i₂, h2⟩).2 heq.symm)
          · exact False.elim ((g ⟨i₁, h1⟩).2 heq)
          · exact congrArg Subtype.val (g.injective (Subtype.ext heq))⟩, by
            change fn x₀ = m; simp [fn]⟩
      left_inv := fun f ↦ Subtype.ext (DFunLike.ext _ _ fun i ↦ by
        dsimp only; by_cases hi : i = x₀
        · subst hi; simp [f.2]
        · simp [hi]; rfl)
      right_inv := fun g ↦ DFunLike.ext _ _ fun i ↦ by
        dsimp only [Function.Embedding.coeFn_mk]; simp [i.2] }
  rw [← Fintype.card_coe sliceSet, Fintype.card_congr e1, Fintype.card_sigma]
  dsimp only [Pref]
  simp_rw [card_rem_emb hKT hTN, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Fintype.card_congr e2, Fintype.card_embedding_eq, hA_card, hB_card,
    Nat.descFactorial_eq_factorial_mul_choose, anchoredSliceCard_def]
  ring

/-- Complement slice cardinality
$|S(K) \setminus \bigcup_{l = N - j}^{N - 1} \gamma_l^{-1}(m)| = C_{N,T,K} \cdot (T - j)$
for $j \le K \le T \le N$, $1 \le K$, and $m \in \mathrm{Fin}\,T$. -/
theorem card_anchoredKeys_diff_biUnion_preimageX {N T K j : ℕ} (hK1 : 1 ≤ K) (hKT : K ≤ T)
    (hTN : T ≤ N) (hjK : j ≤ K) (m : Fin T) :
    (anchoredKeys N T K \ (Finset.univ.filter fun l : Fin N ↦ N - j ≤ l.val).biUnion
        fun l ↦ decoderPreimageX (reducedKeyDecoder N T) l m.succ).card =
      anchoredSliceCard N T K * (T - j) := by
  classical
  let Lset := Finset.univ.filter fun l : Fin N ↦ N - j ≤ l.val
  let B := Lset.biUnion fun l ↦ decoderPreimageX (reducedKeyDecoder N T) l m.succ
  have hinter : anchoredKeys N T K ∩ B =
      Lset.biUnion fun l ↦
        anchoredKeys N T K ∩ decoderPreimageX (reducedKeyDecoder N T) l m.succ := by
    ext ζ; simp only [Finset.mem_inter, Finset.mem_biUnion, Lset, B]
    exact ⟨fun ⟨h1, l, hl, h2⟩ ↦ ⟨l, hl, h1, h2⟩, fun ⟨l, hl, h1, h2⟩ ↦ ⟨h1, l, hl, h2⟩⟩
  have hdisj : Set.PairwiseDisjoint (Lset : Set (Fin N)) fun l ↦
      anchoredKeys N T K ∩ decoderPreimageX (reducedKeyDecoder N T) l m.succ := fun _ _ _ _ hl ↦
    Finset.disjoint_of_subset_right Finset.inter_subset_right
      (Finset.disjoint_of_subset_left Finset.inter_subset_right
        (disjoint_decoderPreimageX_reducedKey hl m))
  have hinter_card : (anchoredKeys N T K ∩ B).card = j * anchoredSliceCard N T K := by
    rw [hinter, Finset.card_biUnion hdisj]
    have hterm : ∀ l ∈ Lset,
        (anchoredKeys N T K ∩ decoderPreimageX (reducedKeyDecoder N T) l m.succ).card =
          anchoredSliceCard N T K := fun l hl ↦
      card_anchoredKeys_inter_preimageX_tail hK1 hKT hTN
        (by have := (Finset.mem_filter.mp hl).2; omega) m
    rw [Finset.sum_congr rfl hterm, Finset.sum_const,
      card_filter_ge_fin N j (by omega), smul_eq_mul]
  rw [show (anchoredKeys N T K \ B).card = (anchoredKeys N T K).card - (anchoredKeys N T K ∩ B).card
    from by have := Finset.card_sdiff_add_card_inter (anchoredKeys N T K) B; omega,
    card_anchoredKeys hK1 hKT hTN, hinter_card, ← Nat.mul_sub_right_distrib, mul_comm]

/-- Sum bound across messages for any token $x \in \mathrm{Fin}\,N$:
$\sum_{m \in \mathrm{Fin}\,T} |S(K) \cap \gamma_x^{-1}(m)| \le |S(K)|$. -/
theorem sum_card_anchoredKeys_inter_preimageX_le (N T K : ℕ) (x : Fin N) :
    ∑ m : Fin T, (anchoredKeys N T K ∩ decoderPreimageX (reducedKeyDecoder N T) x m.succ).card ≤
      (anchoredKeys N T K).card := by
  classical
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin T)) : Set (Fin T)) fun m ↦
      anchoredKeys N T K ∩ decoderPreimageX (reducedKeyDecoder N T) x m.succ := by
    intro m₁ _ m₂ _ hm; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro ζ h1 h2
    have hm1 := mem_decoderPreimageX.mp (Finset.mem_inter.mp h1).2
    have hm2 := mem_decoderPreimageX.mp (Finset.mem_inter.mp h2).2
    rw [reducedKeyDecoder_apply] at hm1 hm2
    exact hm (Fin.succ_inj.mp (hm1.symm.trans hm2))
  rw [← Finset.card_biUnion hdisj]
  exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_left)

end AnchoredKeys

/-! ### Layered Step-Vector Construction $P_m^{(2)}$ -/

section StepVectorPM2

/-- Step-vector increment $\Delta\eta_{N - j + 1} = P_X^{(2)}(N - j) - P_X^{(2)}(N - j - 1)$
(in zero-based indexing, for $1 \le j \le N - 1$). -/
noncomputable def stepCoeff (N T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) (j : ℕ) : ℝ :=
  if h : 1 ≤ N - j ∧ N - j < N then
    decompPX2 N T α P_X ⟨N - j, h.2⟩ - decompPX2 N T α P_X ⟨N - j - 1, by omega⟩
  else 0

/-- Unfolding formula for `stepCoeff`. -/
lemma stepCoeff_def (N T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) (j : ℕ) :
    stepCoeff N T α P_X j =
      if h : 1 ≤ N - j ∧ N - j < N then
        decompPX2 N T α P_X ⟨N - j, h.2⟩ - decompPX2 N T α P_X ⟨N - j - 1, by omega⟩
      else 0 := rfl

/-- Nonnegativity of `stepCoeff` under `Monotone P_X`. -/
theorem stepCoeff_nonneg {N T : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) (hMono : Monotone P_X)
    (j : ℕ) : 0 ≤ stepCoeff N T α P_X j := by
  rw [stepCoeff_def]; split_ifs with h
  · exact sub_nonneg.mpr (monotone_decompPX2 hT hTN hα0 hα1 hPX hMono
      (Fin.mk_le_mk.mpr (Nat.sub_le (N - j) 1)))
  · exact le_rfl

/-- Layered step-vector decomposition of $P_X^{(2)}$:
$\sum_{j=1}^K \Delta\eta_{N - j + 1}\,\mathbf{1}\{N - j \le x\} = P_X^{(2)}(x)$. -/
theorem sum_stepCoeff_eq_decompPX2 {N T : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) (x : Fin N) :
    (∑ j : Fin (decompK N T α P_X),
      if N - (j.val + 1) ≤ x.val then stepCoeff N T α P_X (j.val + 1) else 0) =
      decompPX2 N T α P_X x := by
  by_cases ha : IsTHotRepresentable N T (capVec T α P_X)
  · rw [decompPX2_eq_zero_of_isTHotRepresentable ha, Pi.zero_apply]
    simp [decompK_eq_zero_of_isTHotRepresentable ha]
  · let K := decompK N T α P_X
    have hK1 : 1 ≤ K := one_le_decompK hT hα0 hα1 hPX ha
    have hKT : K ≤ T - 1 := decompK_le_sub_one hT hα0 hα1 hPX ha
    have hKN_lt : K < N := by omega
    by_cases hx : x.val < N - K
    · rw [decompPX2_of_lt hx]
      exact Finset.sum_eq_zero fun j _ ↦ by
        simp [show ¬ N - (j.val + 1) ≤ x.val from by have := j.isLt; omega]
    · have hx_ge : N - K ≤ x.val := Nat.le_of_not_lt hx
      let h : ℕ → ℝ := fun r ↦
        if hr : N - K - 1 + r < N then decompPX2 N T α P_X ⟨N - K - 1 + r, hr⟩ else 0
      let M := x.val - (N - K) + 1
      have hbij : ∑ j ∈ (Finset.univ.filter fun j : Fin K ↦ N - (j.val + 1) ≤ x.val),
          stepCoeff N T α P_X (j.val + 1) = ∑ r ∈ Finset.range M, (h (r + 1) - h r) := by
        refine Finset.sum_bij (fun j _ ↦ K - 1 - j.val) ?_ ?_ ?_ ?_
        · intro j hj; have := (Finset.mem_filter.mp hj).2; have := j.isLt
          exact Finset.mem_range.mpr (by omega)
        · intro j₁ _ j₂ _ heq; have := j₁.isLt; have := j₂.isLt; exact Fin.ext (by omega)
        · intro r hr; have := Finset.mem_range.mp hr
          exact ⟨⟨K - 1 - r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            by dsimp; omega⟩
        · intro j _; have hj_lt : j.val < K := j.isLt
          have hbound : 1 ≤ N - (j.val + 1) ∧ N - (j.val + 1) < N := by omega
          have hr1 : N - K - 1 + (K - 1 - j.val + 1) < N := by omega
          have hr2 : N - K - 1 + (K - 1 - j.val) < N := by omega
          rw [stepCoeff_def]; split_ifs; simp only [h, hr1, hr2, dite_true]
          rw [show (⟨N - (j.val + 1), hbound.2⟩ : Fin N) = ⟨N - K - 1 + (K - 1 - j.val + 1), hr1⟩
            from Fin.ext (by dsimp; omega),
            show (⟨N - (j.val + 1) - 1, by omega⟩ : Fin N) = ⟨N - K - 1 + (K - 1 - j.val), hr2⟩
            from Fin.ext (by dsimp; omega)]
      rw [← Finset.sum_filter, hbij, Finset.sum_range_sub]
      have h0_val : h 0 = 0 := by
        have hlt0 : N - K - 1 + 0 < N := by omega
        simp only [h, hlt0, dite_true]; exact decompPX2_of_lt (by simp; omega)
      have hM_val : h M = decompPX2 N T α P_X x := by
        have hltM : N - K - 1 + M < N := by dsimp [M]; omega
        simp only [h, hltM, dite_true]; congr 1; exact Fin.ext (by dsimp [M]; omega)
      rw [hM_val, h0_val, sub_zero]

/-- Single-layer contribution at layer $j$ to $P_m^{(2)}(x, \zeta)$. -/
noncomputable def pm2Layer (N T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) (j : ℕ) (m : Fin T)
    (p : Fin N × ReducedKey N T) : ℝ :=
  if N - j ≤ p.1.val ∧ p.2 ∈ anchoredKeys N T (decompK N T α P_X) ∧
      reducedKeyDecoder N T p.1 p.2 = m.succ then
    stepCoeff N T α P_X j / (anchoredSliceCard N T (decompK N T α P_X) : ℝ)
  else 0

/-- Unfolding formula for `pm2Layer`. -/
lemma pm2Layer_def (N T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) (j : ℕ) (m : Fin T)
    (p : Fin N × ReducedKey N T) :
    pm2Layer N T α P_X j m p =
      if N - j ≤ p.1.val ∧ p.2 ∈ anchoredKeys N T (decompK N T α P_X) ∧
          reducedKeyDecoder N T p.1 p.2 = m.succ then
        stepCoeff N T α P_X j / (anchoredSliceCard N T (decompK N T α P_X) : ℝ)
      else 0 := rfl

/-- Layered step-vector table $P_m^{(2)}(x, \zeta)$ produced by Algorithm 3. -/
noncomputable def pm2 (N T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) (m : Fin T)
    (p : Fin N × ReducedKey N T) : ℝ :=
  ∑ j : Fin (decompK N T α P_X), pm2Layer N T α P_X (j.val + 1) m p

/-- Unfolding formula for `pm2`. -/
lemma pm2_def (N T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) (m : Fin T)
    (p : Fin N × ReducedKey N T) :
    pm2 N T α P_X m p =
      ∑ j : Fin (decompK N T α P_X), pm2Layer N T α P_X (j.val + 1) m p := rfl

/-- Nonnegativity of `pm2` under `Monotone P_X`. -/
theorem pm2_nonneg {N T : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) (hMono : Monotone P_X)
    (m : Fin T) (p : Fin N × ReducedKey N T) : 0 ≤ pm2 N T α P_X m p := by
  rw [pm2_def]; refine Finset.sum_nonneg fun j _ ↦ ?_; rw [pm2Layer_def]; split_ifs
  · exact div_nonneg (stepCoeff_nonneg hT hTN hα0 hα1 hPX hMono (j.val + 1)) (Nat.cast_nonneg _)
  · exact le_rfl

/-- `pm2` vanishes outside the decoder preimage $\gamma^{-1}(m)$. -/
theorem pm2_eq_zero_of_decoder_ne {N T : ℕ} {α : ℝ} {P_X : Fin N → ℝ} {m : Fin T}
    {p : Fin N × ReducedKey N T} (h : reducedKeyDecoder N T p.1 p.2 ≠ m.succ) :
    pm2 N T α P_X m p = 0 := by
  rw [pm2_def]; refine Finset.sum_eq_zero fun j _ ↦ ?_; rw [pm2Layer_def]
  split_ifs with hc <;> [exact False.elim (h hc.2.2); rfl]

/-- `pm2` assigns zero mass to the all-zero key `zeroReducedKey N T`. -/
theorem pm2_zeroReducedKey {N T : ℕ} (α : ℝ) (P_X : Fin N → ℝ) (m : Fin T) (x : Fin N) :
    pm2 N T α P_X m (x, zeroReducedKey N T) = 0 :=
  pm2_eq_zero_of_decoder_ne (by simp [Ne.symm (Fin.succ_ne_zero m)])

private lemma sum_pm2Layer_x {N T : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X)
    (hnot : ¬ IsTHotRepresentable N T (capVec T α P_X)) (j : Fin (decompK N T α P_X))
    (m : Fin T) (x : Fin N) :
    (∑ ζ : ReducedKey N T, pm2Layer N T α P_X (j.val + 1) m (x, ζ)) =
      if N - (j.val + 1) ≤ x.val then stepCoeff N T α P_X (j.val + 1) else 0 := by
  let K := decompK N T α P_X
  have hK1 : 1 ≤ K := one_le_decompK hT hα0 hα1 hPX hnot
  have hKT : K ≤ T := (decompK_le_sub_one hT hα0 hα1 hPX hnot).trans (Nat.sub_le T 1)
  have hC_ne : (anchoredSliceCard N T K : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (anchoredSliceCard_pos hK1 hKT hTN).ne'
  by_cases hxj : N - (j.val + 1) ≤ x.val
  · have hxK : N - K ≤ x.val := by have := j.isLt; omega
    have hterm : ∀ ζ : ReducedKey N T, pm2Layer N T α P_X (j.val + 1) m (x, ζ) =
        if ζ ∈ anchoredKeys N T K ∩ decoderPreimageX (reducedKeyDecoder N T) x m.succ then
          stepCoeff N T α P_X (j.val + 1) / (anchoredSliceCard N T K : ℝ) else 0 := fun ζ ↦ by
      rw [pm2Layer_def]; simp only [Finset.mem_inter, mem_decoderPreimageX, hxj, true_and, K]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      card_anchoredKeys_inter_preimageX_tail hK1 hKT hTN hxK m, mul_div_cancel₀ _ hC_ne,
      hxj, ite_true]
  · simp only [hxj, ite_false]
    exact Finset.sum_eq_zero fun ζ _ ↦ by
      rw [pm2Layer_def]; split_ifs with hc <;> [exact False.elim (hxj hc.1); rfl]

/-- $P_X^{(2)}$-column-sum invariance for `pm2`:
`xMarginal (pm2 N T α P_X m) = decompPX2 N T α P_X`. -/
theorem xMarginal_pm2 {N T : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) (m : Fin T) :
    xMarginal (pm2 N T α P_X m) = decompPX2 N T α P_X := by
  ext x; rw [xMarginal_apply]
  by_cases ha : IsTHotRepresentable N T (capVec T α P_X)
  · rw [decompPX2_eq_zero_of_isTHotRepresentable ha, Pi.zero_apply]
    simp [pm2_def, decompK_eq_zero_of_isTHotRepresentable ha]
  · simp_rw [pm2_def]; rw [Finset.sum_comm]
    simp_rw [sum_pm2Layer_x hT hTN hα0 hα1 hPX ha _ m x]
    exact sum_stepCoeff_eq_decompPX2 hT hTN hα0 hα1 hPX x

/-- Exact preimage column sum for $P_m^{(1)} + P_m^{(2)}$:
$\sum_{\zeta : \gamma(x, \zeta) = m} (P_m^{(1)}(x, \zeta) + P_m^{(2)}(x, \zeta)) =
\min(\alpha / T, P_X(x))$. -/
theorem sum_pm1_add_pm2_preimageX {N T : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) (x : Fin N) (m : Fin T) :
    (∑ ζ : ReducedKey N T,
      if reducedKeyDecoder N T x ζ = m.succ then
        pm1 N T (isTHotRepresentable_decompPX1 hT hTN hα0 hα1 hPX) m (x, ζ) +
          pm2 N T α P_X m (x, ζ)
      else 0) = min (α / T) (P_X x) := by
  have hsplit : (∑ ζ : ReducedKey N T,
      if reducedKeyDecoder N T x ζ = m.succ then
        pm1 N T (isTHotRepresentable_decompPX1 hT hTN hα0 hα1 hPX) m (x, ζ) +
          pm2 N T α P_X m (x, ζ)
      else 0) =
      (∑ ζ : ReducedKey N T, if reducedKeyDecoder N T x ζ = m.succ then
        pm1 N T (isTHotRepresentable_decompPX1 hT hTN hα0 hα1 hPX) m (x, ζ) else 0) +
      ∑ ζ : ReducedKey N T, if reducedKeyDecoder N T x ζ = m.succ then
        pm2 N T α P_X m (x, ζ) else 0 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun ζ _ ↦ by split_ifs <;> ring
  have hpm2_pre : (∑ ζ : ReducedKey N T, if reducedKeyDecoder N T x ζ = m.succ then
      pm2 N T α P_X m (x, ζ) else 0) = decompPX2 N T α P_X x := by
    have hcongr : (∑ ζ : ReducedKey N T, if reducedKeyDecoder N T x ζ = m.succ then
        pm2 N T α P_X m (x, ζ) else 0) = xMarginal (pm2 N T α P_X m) x := by
      rw [xMarginal_apply]
      exact Finset.sum_congr rfl fun ζ _ ↦ by
        split_ifs with h <;> [rfl; exact (pm2_eq_zero_of_decoder_ne h).symm]
    rw [hcongr, xMarginal_pm2 hT hTN hα0 hα1 hPX m]
  rw [hsplit, sum_pm1_preimageX, hpm2_pre, decompPX1_add_decompPX2_eq_capVec_apply, capVec_apply]

/-- Proposition 5: `pm1 + pm2` satisfies `CappedColSum` with respect to `reducedKeyDecoder N T`. -/
theorem cappedColSum_pm1_add_pm2 {N T : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) :
    CappedColSum P_X (fun m p ↦
      pm1 N T (isTHotRepresentable_decompPX1 hT hTN hα0 hα1 hPX) m p +
        pm2 N T α P_X m p) (reducedKeyDecoder N T) α :=
  fun m x ↦ (sum_pm1_add_pm2_preimageX hT hTN hα0 hα1 hPX x m).ge

end StepVectorPM2

end Papers.arxiv_2604_08759
