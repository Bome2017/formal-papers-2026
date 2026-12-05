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

public import Papers.arxiv_2604_08759.AnchoredAllocation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Construction A: Imbalance Correction, Residual Allocation $P_m^{(3)}$, and Main Theorem

Formalization of Sections 3, 5.3.2–5.4, and Appendices D–E of Yu-Shin Huang, Chao Tian, and
Krishna Narayanan, "Optimal Multi-bit Generative Watermarking Schemes Under Worst-Case False-Alarm
Constraints" (`arXiv:2604.08759v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Row-sum imbalance & residual budget**: `rowImbalance`, `totalImbalance`, `totalImbalance_eq`,
  `totalImbalance_independent`, `residualSum`, `totalImbalance_le_residualSum`,
  `totalImbalance_lt_residualSum_of_not_tHot`, `residualSum_eq_totalImbalance_zero_fin3`.
- **Construction of $P_m^{(3)}$, combined scheme, and Main Theorems**: `pm3`, `pm3_nonneg`,
  `pm3_eq_zero_of_preimage`, `xMarginal_pm3`, `zMarginal_pm2_add_pm3_eq`, `schemeAPm`, `schemeAPZ`,
  `isValidScheme_schemeA`, `cappedColSum_schemeA`, `alphaBoundedTotalSum_schemeA`,
  `worstCaseFalseAlarm_schemeA_le`, `worstCaseMissDetection_schemeA_le`,
  `achievability_constructionA`, `optimalMissDetection_eq_main_thm`, `constructionA_example_4_3`.

## Source correspondence (`opt_multibit_WM.tex`, `v1`)

- Section 5.3.2 & Appendix D (Def. 10, Props. 6–7): `rowImbalance`, `totalImbalance`,
  `totalImbalance_eq`, `residualSum`, `totalImbalance_le_residualSum`,
  `totalImbalance_lt_residualSum_of_not_tHot`.
- Section 5.4 & Appendix E (Alg. 4, Prop. 8): `pm3`, `schemeAPm`, `schemeAPZ`,
  `isValidScheme_schemeA`, `cappedColSum_schemeA`, `alphaBoundedTotalSum_schemeA`.
- Section 3 (Thms. 1 & 3): `achievability_constructionA`, `optimalMissDetection_eq_main_thm`,
  `constructionA_example_4_3`, and boundary witness `residualSum_eq_totalImbalance_zero_fin3`
  (see `README.md#formalization-notes`).
-/

@[expose] public section

open scoped BigOperators
open ProbabilityTheory

namespace Papers.arxiv_2604_08759

/-! ### Row-Sum Imbalance $U_m$ and Residual Budget $R \ge U$ -/

section ImbalanceAndResidual

/-- Row-sum imbalance at key $\zeta$ for message $m$:
$U_m(\zeta) = \max_{\mu \in [1:T]} \sum_{x} P_\mu^{(2)}(x, \zeta) - \sum_{x} P_m^{(2)}(x, \zeta)$.
-/
noncomputable def rowImbalance (N T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) (m : Fin T)
    (ζ : ReducedKey N T) : ℝ :=
  (⨆ μ : Fin T, zMarginal (pm2 N T α P_X μ) ζ) - zMarginal (pm2 N T α P_X m) ζ

/-- Unfolding formula for `rowImbalance`. -/
lemma rowImbalance_def (N T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) (m : Fin T)
    (ζ : ReducedKey N T) :
    rowImbalance N T α P_X m ζ =
      (⨆ μ : Fin T, zMarginal (pm2 N T α P_X μ) ζ) - zMarginal (pm2 N T α P_X m) ζ := rfl

/-- Total row-sum imbalance $U_m = \sum_{\zeta \in \mathcal{Z}_T^N} U_m(\zeta)$. -/
noncomputable def totalImbalance (N T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) (m : Fin T) : ℝ :=
  ∑ ζ : ReducedKey N T, rowImbalance N T α P_X m ζ

/-- Unfolding formula for `totalImbalance`. -/
lemma totalImbalance_def (N T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) (m : Fin T) :
    totalImbalance N T α P_X m = ∑ ζ : ReducedKey N T, rowImbalance N T α P_X m ζ := rfl

private lemma zMarginal_pm2Layer_eq {N T : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X)
    (hnot : ¬ IsTHotRepresentable N T (capVec T α P_X)) (j : Fin (decompK N T α P_X))
    (μ : Fin T) (ζ : ReducedKey N T) :
    zMarginal (pm2Layer N T α P_X (j.val + 1) μ) ζ =
      if ζ ∈ anchoredKeys N T (decompK N T α P_X) ∩
          (Finset.univ.filter fun l : Fin N ↦ N - (j.val + 1) ≤ l.val).biUnion
            fun l ↦ decoderPreimageX (reducedKeyDecoder N T) l μ.succ
      then stepCoeff N T α P_X (j.val + 1) / (anchoredSliceCard N T (decompK N T α P_X) : ℝ)
      else 0 := by
  let K := decompK N T α P_X
  have hK1 := one_le_decompK hT hα0 hα1 hPX hnot
  have hKT : K ≤ T := (decompK_le_sub_one hT hα0 hα1 hPX hnot).trans (Nat.sub_le T 1)
  rw [zMarginal_apply]
  by_cases hζS : ζ ∈ anchoredKeys N T K
  · have hne : ζ ≠ zeroReducedKey N T := fun h0 ↦ by
      have hi₀ := mem_anchoredKeys.mp hζS ⟨N - K, by omega⟩ (le_refl _)
      rw [h0, zeroReducedKey_coe, Pi.zero_apply] at hi₀; exact hi₀ rfl
    obtain ⟨x₀, hx₀, hx₀_uniq⟩ := ((isReducedKey_iff_unique_pos hTN ζ.1).mp ζ.2).resolve_left
      (fun h0 ↦ hne (Subtype.ext h0)) μ
    have hsum : (∑ x : Fin N, pm2Layer N T α P_X (j.val + 1) μ (x, ζ)) =
        if N - (j.val + 1) ≤ x₀.val then
          stepCoeff N T α P_X (j.val + 1) / (anchoredSliceCard N T K : ℝ) else 0 := by
      rw [Finset.sum_eq_single x₀]
      · rw [pm2Layer_def]; simp [hζS, hx₀, K]
      · intro x _ hxne; rw [pm2Layer_def]
        split_ifs with hc <;> [exact False.elim (hxne (hx₀_uniq x hc.2.2)); rfl]
      · intro hx0_mem; exact False.elim (hx0_mem (Finset.mem_univ x₀))
    rw [hsum]
    by_cases hxj : N - (j.val + 1) ≤ x₀.val
    · have hmem : ζ ∈ anchoredKeys N T K ∩
          (Finset.univ.filter fun l : Fin N ↦ N - (j.val + 1) ≤ l.val).biUnion
            fun l ↦ decoderPreimageX (reducedKeyDecoder N T) l μ.succ :=
        Finset.mem_inter.mpr ⟨hζS, Finset.mem_biUnion.mpr ⟨x₀,
          Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hxj⟩, mem_decoderPreimageX.mpr hx₀⟩⟩
      simp only [hxj, ite_true]; split_ifs with hc <;> [rfl; exact False.elim (hc hmem)]
    · have hnmem : ζ ∉ anchoredKeys N T K ∩
          (Finset.univ.filter fun l : Fin N ↦ N - (j.val + 1) ≤ l.val).biUnion
            fun l ↦ decoderPreimageX (reducedKeyDecoder N T) l μ.succ := fun hmem ↦ by
        rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp hmem).2 with ⟨l, hl, hlζ⟩
        exact hxj (hx₀_uniq l ((mem_decoderPreimageX (γ := reducedKeyDecoder N T)).mp hlζ) ▸
          (Finset.mem_filter.mp hl).2)
      simp only [hxj, ite_false]; split_ifs with hc <;> [exact False.elim (hnmem hc); rfl]
  · split_ifs with hc
    · exact False.elim (hζS (Finset.mem_inter.mp hc).1)
    · exact Finset.sum_eq_zero fun x _ ↦ by
        rw [pm2Layer_def]; split_ifs with hc' <;> [exact False.elim (hζS hc'.2.1); rfl]

private lemma zMarginal_pm2_eq {N T : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X)
    (hnot : ¬ IsTHotRepresentable N T (capVec T α P_X)) (μ : Fin T) (ζ : ReducedKey N T) :
    zMarginal (pm2 N T α P_X μ) ζ =
      ∑ j : Fin (decompK N T α P_X),
        if ζ ∈ anchoredKeys N T (decompK N T α P_X) ∩
            (Finset.univ.filter fun l : Fin N ↦ N - (j.val + 1) ≤ l.val).biUnion
              fun l ↦ decoderPreimageX (reducedKeyDecoder N T) l μ.succ
        then stepCoeff N T α P_X (j.val + 1) / (anchoredSliceCard N T (decompK N T α P_X) : ℝ)
        else 0 := by
  rw [zMarginal_apply]; simp_rw [pm2_def]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [← zMarginal_apply]; exact zMarginal_pm2Layer_eq hT hTN hα0 hα1 hPX hnot j μ ζ

private lemma iSup_zMarginal_pm2_eq {N T : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) (hMono : Monotone P_X)
    (hnot : ¬ IsTHotRepresentable N T (capVec T α P_X)) (ζ : ReducedKey N T) :
    (⨆ μ : Fin T, zMarginal (pm2 N T α P_X μ) ζ) =
      if ζ ∈ anchoredKeys N T (decompK N T α P_X) then
        ∑ j : Fin (decompK N T α P_X),
          stepCoeff N T α P_X (j.val + 1) / (anchoredSliceCard N T (decompK N T α P_X) : ℝ)
      else 0 := by
  have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  let K := decompK N T α P_X
  have hK1 : 1 ≤ K := one_le_decompK hT hα0 hα1 hPX hnot
  have hKT : K ≤ T - 1 := decompK_le_sub_one hT hα0 hα1 hPX hnot
  by_cases hζS : ζ ∈ anchoredKeys N T K
  · have hζS' : ζ ∈ anchoredKeys N T (decompK N T α P_X) := hζS
    simp only [hζS', ite_true]
    let iN : Fin N := ⟨N - 1, by omega⟩
    have hiN_ne : ζ.1 iN ≠ 0 := mem_anchoredKeys.mp hζS iN (by dsimp [iN]; omega)
    let μstar : Fin T := Fin.pred (ζ.1 iN) hiN_ne
    have hμstar_eq : zMarginal (pm2 N T α P_X μstar) ζ =
        ∑ j : Fin (decompK N T α P_X),
          stepCoeff N T α P_X (j.val + 1) / (anchoredSliceCard N T (decompK N T α P_X) : ℝ) := by
      rw [zMarginal_pm2_eq hT hTN hα0 hα1 hPX hnot μstar ζ]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hmem : ζ ∈ anchoredKeys N T K ∩
          (Finset.univ.filter fun l : Fin N ↦ N - (j.val + 1) ≤ l.val).biUnion
            fun l ↦ decoderPreimageX (reducedKeyDecoder N T) l μstar.succ :=
        Finset.mem_inter.mpr ⟨hζS, Finset.mem_biUnion.mpr ⟨iN,
          Finset.mem_filter.mpr ⟨Finset.mem_univ iN, by dsimp [iN]; omega⟩,
          mem_decoderPreimageX.mpr (by
            rw [reducedKeyDecoder_apply]; exact (Fin.succ_pred (ζ.1 iN) hiN_ne).symm)⟩⟩
      split_ifs with hc' <;> [rfl; exact False.elim (hc' hmem)]
    refine le_antisymm (ciSup_le fun μ ↦ ?_) (by
      rw [← hμstar_eq]; exact le_ciSup (Set.Finite.bddAbove
        (Set.finite_range fun μ ↦ zMarginal (pm2 N T α P_X μ) ζ)) μstar)
    rw [zMarginal_pm2_eq hT hTN hα0 hα1 hPX hnot μ ζ]
    exact Finset.sum_le_sum fun j _ ↦ by
      split_ifs <;> [exact le_rfl; exact div_nonneg
        (stepCoeff_nonneg hT hTN hα0 hα1 hPX hMono (j.val + 1)) (Nat.cast_nonneg _)]
  · have hζS' : ζ ∉ anchoredKeys N T (decompK N T α P_X) := hζS
    simp only [hζS', ite_false]
    have h0 : ∀ μ : Fin T, zMarginal (pm2 N T α P_X μ) ζ = 0 := fun μ ↦ by
      rw [zMarginal_pm2_eq hT hTN hα0 hα1 hPX hnot μ ζ]
      exact Finset.sum_eq_zero fun j _ ↦ by
        split_ifs with hc' <;> [exact False.elim (hζS (Finset.mem_inter.mp hc').1); rfl]
    simp_rw [h0, ciSup_const]

lemma rowImbalance_eq_of_not_tHot {N T : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) (hMono : Monotone P_X)
    (hnot : ¬ IsTHotRepresentable N T (capVec T α P_X)) (m : Fin T) (ζ : ReducedKey N T) :
    rowImbalance N T α P_X m ζ =
      ∑ j : Fin (decompK N T α P_X),
        if ζ ∈ anchoredKeys N T (decompK N T α P_X) \
            (Finset.univ.filter fun l : Fin N ↦ N - (j.val + 1) ≤ l.val).biUnion
              fun l ↦ decoderPreimageX (reducedKeyDecoder N T) l m.succ
        then stepCoeff N T α P_X (j.val + 1) / (anchoredSliceCard N T (decompK N T α P_X) : ℝ)
        else 0 := by
  rw [rowImbalance_def, iSup_zMarginal_pm2_eq hT hTN hα0 hα1 hPX hMono hnot ζ,
    zMarginal_pm2_eq hT hTN hα0 hα1 hPX hnot m ζ]
  by_cases hζS : ζ ∈ anchoredKeys N T (decompK N T α P_X)
  · simp only [hζS, ite_true, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Finset.mem_sdiff, Finset.mem_inter, hζS, true_and]; split_ifs <;> ring
  · simp only [hζS, ite_false]
    have h1 : ∀ j : Fin (decompK N T α P_X), (if ζ ∈ anchoredKeys N T (decompK N T α P_X) ∩
        (Finset.univ.filter fun l : Fin N ↦ N - (j.val + 1) ≤ l.val).biUnion
          fun l ↦ decoderPreimageX (reducedKeyDecoder N T) l m.succ
        then stepCoeff N T α P_X (j.val + 1) / (anchoredSliceCard N T (decompK N T α P_X) : ℝ)
        else 0) = 0 := fun j ↦ by
      split_ifs with hc <;> [exact False.elim (hζS (Finset.mem_inter.mp hc).1); rfl]
    have h2 : ∀ j : Fin (decompK N T α P_X), (if ζ ∈ anchoredKeys N T (decompK N T α P_X) \
        (Finset.univ.filter fun l : Fin N ↦ N - (j.val + 1) ≤ l.val).biUnion
          fun l ↦ decoderPreimageX (reducedKeyDecoder N T) l m.succ
        then stepCoeff N T α P_X (j.val + 1) / (anchoredSliceCard N T (decompK N T α P_X) : ℝ)
        else 0) = 0 := fun j ↦ by
      split_ifs with hc <;> [exact False.elim (hζS (Finset.mem_sdiff.mp hc).1); rfl]
    simp_rw [h1, h2]; simp

/-- Proposition 6 (`prop:U_value`): Total row-sum imbalance formula
$U_m = \sum_{j=1}^K \Delta\eta_{N - j + 1} (T - j)$. -/
theorem totalImbalance_eq {N T : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) (hMono : Monotone P_X)
    (m : Fin T) :
    totalImbalance N T α P_X m =
      ∑ j : Fin (decompK N T α P_X), stepCoeff N T α P_X (j.val + 1) * ((T : ℝ) - (j.val + 1)) := by
  by_cases ha : IsTHotRepresentable N T (capVec T α P_X)
  · have hK0 := decompK_eq_zero_of_isTHotRepresentable ha
    have hpm2_0 : ∀ μ ζ, zMarginal (pm2 N T α P_X μ) ζ = 0 := fun μ ζ ↦ by
      rw [zMarginal_apply]; simp [pm2_def, hK0]
    simp_rw [totalImbalance_def, rowImbalance_def, hpm2_0]; simp [hK0]
  · let K := decompK N T α P_X
    have hK1 : 1 ≤ K := one_le_decompK hT hα0 hα1 hPX ha
    have hKT : K ≤ T := (decompK_le_sub_one hT hα0 hα1 hPX ha).trans (Nat.sub_le T 1)
    have hC_ne : (anchoredSliceCard N T K : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (anchoredSliceCard_pos hK1 hKT hTN).ne'
    rw [totalImbalance_def]
    simp_rw [rowImbalance_eq_of_not_tHot hT hTN hα0 hα1 hPX hMono ha m]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let Sdiff := anchoredKeys N T K \
      (Finset.univ.filter fun l : Fin N ↦ N - (j.val + 1) ≤ l.val).biUnion
        fun l ↦ decoderPreimageX (reducedKeyDecoder N T) l m.succ
    have hrew : (∑ ζ : ReducedKey N T,
        if ζ ∈ Sdiff then stepCoeff N T α P_X (j.val + 1) / (anchoredSliceCard N T K : ℝ)
        else 0) = (Sdiff.card : ℝ) * (stepCoeff N T α P_X (j.val + 1) /
          (anchoredSliceCard N T K : ℝ)) := by
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hjKT : j.val + 1 ≤ T := by have := j.isLt; omega
    rw [hrew, card_anchoredKeys_diff_biUnion_preimageX hK1 hKT hTN j.isLt m, Nat.cast_mul,
      Nat.cast_sub hjKT, Nat.cast_add, Nat.cast_one]
    dsimp only [K]; field_simp [show (anchoredSliceCard N T (decompK N T α P_X) : ℝ) ≠ 0 from hC_ne]

/-- Independence of total row-sum imbalance $U_m$ from the watermark message $m$. -/
theorem totalImbalance_independent {N T : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) (hMono : Monotone P_X)
    (m₁ m₂ : Fin T) : totalImbalance N T α P_X m₁ = totalImbalance N T α P_X m₂ := by
  rw [totalImbalance_eq hT hTN hα0 hα1 hPX hMono m₁,
    totalImbalance_eq hT hTN hα0 hα1 hPX hMono m₂]

/-- Nonnegativity of `totalImbalance`. -/
theorem totalImbalance_nonneg {N T : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) (hMono : Monotone P_X)
    (m : Fin T) : 0 ≤ totalImbalance N T α P_X m := by
  rw [totalImbalance_eq hT hTN hα0 hα1 hPX hMono m]
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg
    (stepCoeff_nonneg hT hTN hα0 hα1 hPX hMono (j.val + 1)) (sub_nonneg.mpr ?_)
  have hj_lt : j.val + 1 ≤ decompK N T α P_X := j.isLt
  by_cases ha : IsTHotRepresentable N T (capVec T α P_X)
  · have := decompK_eq_zero_of_isTHotRepresentable ha; omega
  · have := decompK_le_sub_one hT hα0 hα1 hPX ha; exact_mod_cast (by omega : j.val + 1 ≤ T)

/-- Strict positivity of `totalImbalance` whenever $\min(\alpha / T, P_X)$ is not $T$-hot
representable. -/
theorem totalImbalance_pos_of_not_tHot {N T : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) (hMono : Monotone P_X)
    (hnot : ¬ IsTHotRepresentable N T (capVec T α P_X)) (m : Fin T) :
    0 < totalImbalance N T α P_X m := by
  let K := decompK N T α P_X
  have hK1 : 1 ≤ K := one_le_decompK hT hα0 hα1 hPX hnot
  have hKT : K ≤ T - 1 := decompK_le_sub_one hT hα0 hα1 hPX hnot
  let j₀ : Fin (decompK N T α P_X) := ⟨K - 1, by omega⟩
  rw [totalImbalance_eq hT hTN hα0 hα1 hPX hMono m]
  have hterm_pos : 0 < stepCoeff N T α P_X (j₀.val + 1) * ((T : ℝ) - (j₀.val + 1)) := by
    have hj_eq : j₀.val + 1 = K := by dsimp [j₀]; omega
    rw [hj_eq, show ((j₀.val : ℝ) + 1) = (K : ℝ) from by exact_mod_cast hj_eq]
    have hbound : 1 ≤ N - K ∧ N - K < N := by omega
    rw [stepCoeff_def]; split_ifs
    have hcur : 0 < decompPX2 N T α P_X ⟨N - K, hbound.2⟩ := by
      rw [decompPX2_of_le (show N - decompK N T α P_X ≤ (⟨N - K, hbound.2⟩ : Fin N).val by
        simp [K])]
      exact sub_pos.mpr (decompLevelY_lt_capVec_of_le hT hTN hα0 hα1 hPX hMono hnot
        (show N - decompK N T α P_X ≤ (⟨N - K, hbound.2⟩ : Fin N).val by simp [K]))
    have hprev : decompPX2 N T α P_X ⟨N - K - 1, by omega⟩ = 0 :=
      decompPX2_of_lt (show (⟨N - K - 1, by omega⟩ : Fin N).val < N - decompK N T α P_X by
        simp [K]; omega)
    have hTsub : (0 : ℝ) < (T : ℝ) - (K : ℝ) := by
      have : (K : ℝ) < T := by exact_mod_cast (by omega : K < T)
      linarith
    rw [hprev, sub_zero]; exact mul_pos hcur hTsub
  refine Finset.sum_pos' (fun (j : Fin (decompK N T α P_X)) _ ↦ ?_)
    ⟨j₀, Finset.mem_univ j₀, hterm_pos⟩
  exact mul_nonneg (stepCoeff_nonneg hT hTN hα0 hα1 hPX hMono (j.val + 1))
    (sub_nonneg.mpr (by have := j.isLt; exact_mod_cast (by omega : j.val + 1 ≤ T)))

/-- Residual probability mass $R = \sum_{x \in \mathcal{X}} P_X^{(3)}(x)$. -/
noncomputable def residualSum {N : ℕ} (T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, decompPX3 T α P_X i

/-- Unfolding formula for `residualSum`. -/
lemma residualSum_def {N : ℕ} (T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) :
    residualSum T α P_X = ∑ i : Fin N, decompPX3 T α P_X i := rfl

/-- Nonnegativity of `residualSum`. -/
theorem residualSum_nonneg {N : ℕ} (T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) :
    0 ≤ residualSum T α P_X := Finset.sum_nonneg fun i _ ↦ decompPX3_nonneg T α P_X i

private lemma sum_step_weighted_identity (e : ℕ → ℝ) (T : ℕ) : ∀ K : ℕ,
    (∑ r ∈ Finset.range K, (e r - e (r + 1)) * ((T : ℝ) - (r + 1))) =
      (T : ℝ) * e 0 - ((T : ℝ) - K) * e K - ∑ r ∈ Finset.range K, e r
  | 0 => by simp
  | K + 1 => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, sum_step_weighted_identity e T K]
    push_cast; ring

/-- Exact budget gap $R - U_m = 1 - \alpha$ whenever $\min(\alpha / T, P_X)$ is not $T$-hot
representable. -/
theorem residualSum_sub_totalImbalance_of_not_tHot {N T : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X)
    (hMono : Monotone P_X) (hnot : ¬ IsTHotRepresentable N T (capVec T α P_X)) (m : Fin T) :
    residualSum T α P_X - totalImbalance N T α P_X m = 1 - α := by
  let K := decompK N T α P_X
  have hK1 : 1 ≤ K := one_le_decompK hT hα0 hα1 hPX hnot
  have hKT : K ≤ T - 1 := decompK_le_sub_one hT hα0 hα1 hPX hnot
  have htilde1 := one_le_tildeK_of_not_isTHotRepresentable_capVec hT hα0 hα1 hPX hnot
  have htildeK := tildeK_le_decompK hT hα0 hα1 hPX hnot
  let e : ℕ → ℝ := fun r ↦
    if hr : r < N then decompPX2 N T α P_X ⟨N - 1 - r, by omega⟩ else 0
  have hU_eq : totalImbalance N T α P_X m =
      ∑ r ∈ Finset.range K, (e r - e (r + 1)) * ((T : ℝ) - (r + 1)) := by
    rw [totalImbalance_eq hT hTN hα0 hα1 hPX hMono m,
      Fin.sum_univ_eq_sum_range (fun r ↦ stepCoeff N T α P_X (r + 1) * ((T : ℝ) - (r + 1))) K]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrK : r < K := Finset.mem_range.mp hr
    have hbound : 1 ≤ N - (r + 1) ∧ N - (r + 1) < N := by omega
    have hr0 : r < N := by omega
    have hr1 : r + 1 < N := by omega
    rw [stepCoeff_def]; split_ifs; simp only [e, hr0, hr1, dite_true]
    rw [show (⟨N - (r + 1), hbound.2⟩ : Fin N) = ⟨N - 1 - r, by omega⟩ from
        Fin.ext (by dsimp; omega),
      show (⟨N - (r + 1) - 1, by omega⟩ : Fin N) = ⟨N - 1 - (r + 1), by omega⟩
        from Fin.ext (by dsimp; omega)]
  rw [hU_eq, sum_step_weighted_identity e T K]
  have heK : e K = 0 := by
    have hKN : K < N := by omega
    simp only [e, hKN, dite_true]; exact decompPX2_of_lt (by simp; omega)
  have he_sum : ∑ r ∈ Finset.range K, e r = ∑ i : Fin N, decompPX2 N T α P_X i := by
    have hsplit : ∑ i : Fin N, decompPX2 N T α P_X i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ N - K ≤ i.val), decompPX2 N T α P_X i := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N ↦ N - K ≤ i.val),
        Finset.sum_eq_zero fun i hi ↦
          decompPX2_of_lt (Nat.lt_of_not_le (Finset.mem_filter.mp hi).2), add_zero]
    rw [hsplit]; symm
    refine Finset.sum_bij (fun i _ ↦ N - 1 - i.val) ?_ ?_ ?_ ?_
    · intro i hi; have := (Finset.mem_filter.mp hi).2; exact Finset.mem_range.mpr (by omega)
    · intro i₁ hi₁ i₂ hi₂ heq
      have := (Finset.mem_filter.mp hi₁).2; have := (Finset.mem_filter.mp hi₂).2
      exact Fin.ext (by omega)
    · intro r hr; have := Finset.mem_range.mp hr
      exact ⟨⟨N - 1 - r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        by dsimp; omega⟩
    · intro i hi; have := (Finset.mem_filter.mp hi).2; have hlt : N - 1 - i.val < N := by omega
      simp only [e, hlt, dite_true]; congr 1; exact Fin.ext (by dsimp; omega)
  have he0 : e 0 = α / (T : ℝ) - decompLevelY N T α P_X := by
    have hN0 : 0 < N := by omega
    simp only [e, hN0, dite_true]
    rw [decompPX2_of_le (by simp; omega), capVec_of_le T α hMono (by simp; omega)]
  have hsum_all : (∑ i : Fin N, decompPX1 N T α P_X i) + (∑ i : Fin N, decompPX2 N T α P_X i) +
      residualSum T α P_X = 1 := by
    rw [residualSum_def, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    simp_rw [decompPX1_add_decompPX2_add_decompPX3_apply]; exact hPX.sum_eq_one
  have hPX1_sum := sum_decompPX1_eq_mul_decompLevelY_of_not hT hTN hα0 hα1 hPX hnot
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [heK, mul_zero, sub_zero, he_sum, he0,
    show (T : ℝ) * (α / (T : ℝ) - decompLevelY N T α P_X) =
      α - (T : ℝ) * decompLevelY N T α P_X from by field_simp [hT_ne]]
  linarith

/-- Proposition 7 (`prop:R_larger_than_U`): $U_m \le R$ unconditionally under standing hypotheses.
-/
theorem totalImbalance_le_residualSum {N T : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) (hMono : Monotone P_X)
    (m : Fin T) :
    totalImbalance N T α P_X m ≤ residualSum T α P_X := by
  by_cases ha : IsTHotRepresentable N T (capVec T α P_X)
  · rw [totalImbalance_eq hT hTN hα0 hα1 hPX hMono m]
    simp [decompK_eq_zero_of_isTHotRepresentable ha, residualSum_nonneg T α P_X]
  · have := residualSum_sub_totalImbalance_of_not_tHot hT hTN hα0 hα1 hPX hMono ha m; linarith

/-- Strict inequality $U_m < R$ when $\alpha < 1$ and $\min(\alpha / T, P_X)$ is not $T$-hot
representable. -/
theorem totalImbalance_lt_residualSum_of_not_tHot {N T : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) (hMono : Monotone P_X)
    (hnot : ¬ IsTHotRepresentable N T (capVec T α P_X)) (m : Fin T) :
    totalImbalance N T α P_X m < residualSum T α P_X := by
  have := residualSum_sub_totalImbalance_of_not_tHot hT hTN hα0 hα1.le hPX hMono hnot m; linarith

/-- Positive residual sum $R > 0$ whenever $\min(\alpha / T, P_X)$ is not $T$-hot representable.
-/
theorem residualSum_pos_of_not_tHot {N T : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) (hMono : Monotone P_X)
    (hnot : ¬ IsTHotRepresentable N T (capVec T α P_X)) :
    0 < residualSum T α P_X :=
  lt_of_lt_of_le (totalImbalance_pos_of_not_tHot hT hTN hα0 hα1 hPX hMono hnot ⟨0, hT⟩)
    (totalImbalance_le_residualSum hT hTN hα0 hα1 hPX hMono ⟨0, hT⟩)

/-- Boundary witness on $N = 3, T = 2, \alpha = 4/5, P_X = (1/3, 1/3, 1/3)$:
all standing assumptions hold and $R = U_m = 0$, showing Proposition 7 uses $\le$ rather than
strict $<$ in general. -/
theorem residualSum_eq_totalImbalance_zero_fin3 :
    let P_X : Fin 3 → ℝ := ![(1 : ℝ) / 3, 1 / 3, 1 / 3]
    IsProbDist P_X ∧ Monotone P_X ∧ (0 : ℝ) ≤ 4 / 5 ∧ (4 / 5 : ℝ) < 1 ∧
      residualSum 2 (4 / 5) P_X = 0 ∧ ∀ m : Fin 2, totalImbalance 3 2 (4 / 5) P_X m = 0 := by
  intro P_X
  have hPX : IsProbDist P_X := isProbDist_iff.mpr ⟨fun x ↦ by fin_cases x <;> norm_num [P_X],
    by rw [Fin.sum_univ_three]; norm_num [P_X]⟩
  have hMono : Monotone P_X := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [P_X]
  have hR0 : residualSum 2 (4 / 5) P_X = 0 := by
    rw [residualSum_def, Fin.sum_univ_three]; simp [decompPX3_apply, P_X]; norm_num
  have hTHot : IsTHotRepresentable 3 2 (capVec 2 (4 / 5) P_X) := by
    rw [tHotRepresentable_iff_mul_le_sum (by decide : 1 ≤ 2)]
    refine ⟨fun i ↦ by fin_cases i <;> simp [capVec_apply, P_X] <;> norm_num,
      fun i ↦ by fin_cases i <;> simp [capVec_apply, Fin.sum_univ_three, P_X] <;> norm_num⟩
  have hU0 : ∀ m : Fin 2, totalImbalance 3 2 (4 / 5) P_X m = 0 := fun m ↦ by
    rw [totalImbalance_eq (by decide : 1 ≤ 2) (by decide : 2 ≤ 3) (by norm_num) (by norm_num)
      hPX hMono m]; simp [decompK_eq_zero_of_isTHotRepresentable hTHot]
  exact ⟨hPX, hMono, by norm_num, by norm_num, hR0, hU0⟩

end ImbalanceAndResidual

/-! ### Residual Allocation $P_m^{(3)}$, Combined Scheme, and Main Theorems -/

section ResidualAllocationPM3

/-- Residual allocation $P_m^{(3)}(x, \zeta)$ produced by Algorithm 4. -/
noncomputable def pm3 (N T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) (m : Fin T)
    (p : Fin N × ReducedKey N T) : ℝ :=
  let K := decompK N T α P_X
  let R := residualSum T α P_X
  let U := totalImbalance N T α P_X m
  if K = 0 then
    if p.2 = zeroReducedKey N T then decompPX3 T α P_X p.1 else 0
  else if p.2 = zeroReducedKey N T then
    decompPX3 T α P_X p.1 * (1 - U / R)
  else
    ∑ j : Fin K,
      let Sdiff := anchoredKeys N T K \
        (Finset.univ.filter fun l : Fin N ↦ N - (j.val + 1) ≤ l.val).biUnion
          fun l ↦ decoderPreimageX (reducedKeyDecoder N T) l m.succ
      if p.2 ∈ Sdiff then
        stepCoeff N T α P_X (j.val + 1) * ((T : ℝ) - (j.val + 1)) /
          (Sdiff.card : ℝ) * (decompPX3 T α P_X p.1 / R)
      else 0

/-- Unfolding formula for `pm3`. -/
lemma pm3_def (N T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) (m : Fin T)
    (p : Fin N × ReducedKey N T) :
    pm3 N T α P_X m p =
      let K := decompK N T α P_X
      let R := residualSum T α P_X
      let U := totalImbalance N T α P_X m
      if K = 0 then
        if p.2 = zeroReducedKey N T then decompPX3 T α P_X p.1 else 0
      else if p.2 = zeroReducedKey N T then
        decompPX3 T α P_X p.1 * (1 - U / R)
      else
        ∑ j : Fin K,
          let Sdiff := anchoredKeys N T K \
            (Finset.univ.filter fun l : Fin N ↦ N - (j.val + 1) ≤ l.val).biUnion
              fun l ↦ decoderPreimageX (reducedKeyDecoder N T) l m.succ
          if p.2 ∈ Sdiff then
            stepCoeff N T α P_X (j.val + 1) * ((T : ℝ) - (j.val + 1)) /
              (Sdiff.card : ℝ) * (decompPX3 T α P_X p.1 / R)
          else 0 := rfl

private lemma pm3_eq_rowImbalance_of_ne_zero {N T : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) (hMono : Monotone P_X)
    (hnot : ¬ IsTHotRepresentable N T (capVec T α P_X)) (m : Fin T)
    {p : Fin N × ReducedKey N T} (hp2 : p.2 ≠ zeroReducedKey N T) :
    pm3 N T α P_X m p =
      rowImbalance N T α P_X m p.2 * (decompPX3 T α P_X p.1 / residualSum T α P_X) := by
  let K := decompK N T α P_X
  have hK1 := one_le_decompK hT hα0 hα1 hPX hnot
  have hKT : K ≤ T := (decompK_le_sub_one hT hα0 hα1 hPX hnot).trans (Nat.sub_le T 1)
  have hC_ne : (anchoredSliceCard N T K : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (anchoredSliceCard_pos hK1 hKT hTN).ne'
  rw [pm3_def]; simp only [show decompK N T α P_X ≠ 0 from Nat.ne_of_gt hK1, hp2, ite_false]
  rw [rowImbalance_eq_of_not_tHot hT hTN hα0 hα1 hPX hMono hnot m p.2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let Sdiff := anchoredKeys N T K \
    (Finset.univ.filter fun l : Fin N ↦ N - (j.val + 1) ≤ l.val).biUnion
      fun l ↦ decoderPreimageX (reducedKeyDecoder N T) l m.succ
  have hjKT : j.val + 1 ≤ T := by have := j.isLt; omega
  have hTj_ne : (T : ℝ) - (j.val + 1) ≠ 0 := by
    have := decompK_le_sub_one hT hα0 hα1 hPX hnot
    have : (j.val + 1 : ℝ) < T := by exact_mod_cast (by have := j.isLt; omega : j.val + 1 < T)
    linarith
  have hcard : Sdiff.card = anchoredSliceCard N T K * (T - (j.val + 1)) :=
    card_anchoredKeys_diff_biUnion_preimageX hK1 hKT hTN j.isLt m
  split_ifs with hpS
  · change stepCoeff N T α P_X (j.val + 1) * ((T : ℝ) - (j.val + 1)) / (Sdiff.card : ℝ) *
        (decompPX3 T α P_X p.1 / residualSum T α P_X) = _
    rw [hcard, Nat.cast_mul, Nat.cast_sub hjKT, Nat.cast_add, Nat.cast_one]; dsimp only [K]
    field_simp [show (anchoredSliceCard N T (decompK N T α P_X) : ℝ) ≠ 0 from hC_ne, hTj_ne]
  · simp only [zero_mul]

/-- Nonnegativity of `pm3`. -/
theorem pm3_nonneg {N T : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) (hMono : Monotone P_X) (m : Fin T)
    (p : Fin N × ReducedKey N T) : 0 ≤ pm3 N T α P_X m p := by
  by_cases ha : IsTHotRepresentable N T (capVec T α P_X)
  · rw [pm3_def]; dsimp only; simp only [decompK_eq_zero_of_isTHotRepresentable ha, ite_true]
    split_ifs <;> [exact decompPX3_nonneg T α P_X p.1; exact le_rfl]
  · have hK0 : decompK N T α P_X ≠ 0 := Nat.ne_of_gt (one_le_decompK hT hα0 hα1 hPX ha)
    have hR := residualSum_pos_of_not_tHot hT hTN hα0 hα1 hPX hMono ha
    by_cases hp2 : p.2 = zeroReducedKey N T
    · rw [pm3_def]; dsimp only; simp only [hK0, hp2, ite_false, ite_true]
      exact mul_nonneg (decompPX3_nonneg T α P_X p.1) (sub_nonneg.mpr
        ((div_le_one hR).mpr (totalImbalance_le_residualSum hT hTN hα0 hα1 hPX hMono m)))
    · rw [pm3_eq_rowImbalance_of_ne_zero hT hTN hα0 hα1 hPX hMono ha m hp2,
        rowImbalance_eq_of_not_tHot hT hTN hα0 hα1 hPX hMono ha m p.2]
      refine mul_nonneg (Finset.sum_nonneg fun j _ ↦ ?_)
        (div_nonneg (decompPX3_nonneg T α P_X p.1) hR.le)
      split_ifs <;> [exact div_nonneg (stepCoeff_nonneg hT hTN hα0 hα1 hPX hMono (j.val + 1))
        (Nat.cast_nonneg _); exact le_rfl]

/-- `pm3` vanishes on decoder preimages $\gamma^{-1}(m)$ (`p.2 ∈ \gamma_x^{-1}(m)`). -/
theorem pm3_eq_zero_of_preimage {N T : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) (hMono : Monotone P_X) {m : Fin T}
    {p : Fin N × ReducedKey N T} (hdec : reducedKeyDecoder N T p.1 p.2 = m.succ) :
    pm3 N T α P_X m p = 0 := by
  have hp2 : p.2 ≠ zeroReducedKey N T := fun h0 ↦ by
    rw [reducedKeyDecoder_apply, h0, zeroReducedKey_coe, Pi.zero_apply] at hdec
    exact Fin.succ_ne_zero m hdec.symm
  by_cases ha : IsTHotRepresentable N T (capVec T α P_X)
  · rw [pm3_def]; dsimp only
    simp only [decompK_eq_zero_of_isTHotRepresentable ha, hp2, ite_true, ite_false]
  · rw [pm3_eq_rowImbalance_of_ne_zero hT hTN hα0 hα1 hPX hMono ha m hp2]
    by_cases hpx : decompPX3 T α P_X p.1 = 0
    · simp only [hpx, zero_div, mul_zero]
    · rw [rowImbalance_eq_of_not_tHot hT hTN hα0 hα1 hPX hMono ha m p.2]
      have hxt : N - tildeK T α P_X ≤ p.1.val := by
        by_contra hlt; exact hpx (decompPX3_eq_zero_of_lt T α hMono (Nat.lt_of_not_le hlt))
      have htildeK := tildeK_le_decompK hT hα0 hα1 hPX ha
      have hsum0 : (∑ j : Fin (decompK N T α P_X),
          if p.2 ∈ anchoredKeys N T (decompK N T α P_X) \
              (Finset.univ.filter fun l : Fin N ↦ N - (j.val + 1) ≤ l.val).biUnion
                fun l ↦ decoderPreimageX (reducedKeyDecoder N T) l m.succ
          then stepCoeff N T α P_X (j.val + 1) / (anchoredSliceCard N T (decompK N T α P_X) : ℝ)
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hxj : N - (j.val + 1) ≤ p.1.val
        · have hnmem : p.2 ∉ anchoredKeys N T (decompK N T α P_X) \
              (Finset.univ.filter fun l : Fin N ↦ N - (j.val + 1) ≤ l.val).biUnion
                fun l ↦ decoderPreimageX (reducedKeyDecoder N T) l m.succ := fun hm ↦
            (Finset.mem_sdiff.mp hm).2 (Finset.mem_biUnion.mpr ⟨p.1,
              Finset.mem_filter.mpr ⟨Finset.mem_univ p.1, hxj⟩, mem_decoderPreimageX.mpr hdec⟩)
          simp only [hnmem, ite_false]
        · have hK_lt : decompK N T α P_X < N :=
            (decompK_le_sub_one hT hα0 hα1 hPX ha).trans_lt (Nat.lt_of_lt_of_le (by omega) hTN)
          have hbound : 1 ≤ N - (j.val + 1) ∧ N - (j.val + 1) < N := by have := j.isLt; omega
          have hsc0 : stepCoeff N T α P_X (j.val + 1) = 0 := by
            rw [stepCoeff_def]; split_ifs
            rw [decompPX2_of_le (show N - decompK N T α P_X ≤ (⟨N - (j.val + 1), hbound.2⟩ :
                Fin N).val from by have := j.isLt; dsimp; omega),
              decompPX2_of_le (show N - decompK N T α P_X ≤ (⟨N - (j.val + 1) - 1, by omega⟩ :
                Fin N).val from by dsimp; omega),
              capVec_of_le T α hMono (show N - tildeK T α P_X ≤ (⟨N - (j.val + 1), hbound.2⟩ :
                Fin N).val from by dsimp; omega),
              capVec_of_le T α hMono (show N - tildeK T α P_X ≤ (⟨N - (j.val + 1) - 1, by omega⟩ :
                Fin N).val from by dsimp; omega), sub_self]
          simp [hsc0]
      rw [hsum0, zero_mul]

/-- $P_X^{(3)}$-column-sum invariance for `pm3`: `xMarginal (pm3 N T α P_X m) = decompPX3 T α P_X`.
-/
theorem xMarginal_pm3 {N T : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) (hMono : Monotone P_X) (m : Fin T) :
    xMarginal (pm3 N T α P_X m) = decompPX3 T α P_X := by
  ext x; rw [xMarginal_apply]
  by_cases ha : IsTHotRepresentable N T (capVec T α P_X)
  · simp_rw [pm3_def, decompK_eq_zero_of_isTHotRepresentable ha, ite_true]
    rw [Finset.sum_ite_eq' Finset.univ (zeroReducedKey N T)]; simp
  · have hK0 : decompK N T α P_X ≠ 0 := Nat.ne_of_gt (one_le_decompK hT hα0 hα1 hPX ha)
    have hR := residualSum_pos_of_not_tHot hT hTN hα0 hα1 hPX hMono ha
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (zeroReducedKey N T))]
    have hz : pm3 N T α P_X m (x, zeroReducedKey N T) =
        decompPX3 T α P_X x * (1 - totalImbalance N T α P_X m / residualSum T α P_X) := by
      rw [pm3_def]; dsimp only; simp only [hK0, ite_false, ite_true]
    have hrow0 : rowImbalance N T α P_X m (zeroReducedKey N T) = 0 := by
      rw [rowImbalance_eq_of_not_tHot hT hTN hα0 hα1 hPX hMono ha m]
      exact Finset.sum_eq_zero fun j _ ↦ by
        have hn : zeroReducedKey N T ∉ anchoredKeys N T (decompK N T α P_X) := fun hm ↦
          mem_anchoredKeys.mp hm ⟨N - 1, by omega⟩
            (by have := decompK_le_sub_one hT hα0 hα1 hPX ha; dsimp; omega) rfl
        split_ifs with hc <;> [exact False.elim (hn (Finset.mem_sdiff.mp hc).1); rfl]
    have hcongr : (∑ ζ ∈ Finset.univ.erase (zeroReducedKey N T), pm3 N T α P_X m (x, ζ)) =
        (∑ ζ ∈ Finset.univ.erase (zeroReducedKey N T), rowImbalance N T α P_X m ζ) *
          (decompPX3 T α P_X x / residualSum T α P_X) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun ζ hζ ↦
        pm3_eq_rowImbalance_of_ne_zero hT hTN hα0 hα1 hPX hMono ha m (Finset.mem_erase.mp hζ).1
    have hU : (∑ ζ ∈ Finset.univ.erase (zeroReducedKey N T), rowImbalance N T α P_X m ζ) =
        totalImbalance N T α P_X m := by
      rw [totalImbalance_def,
        ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ (zeroReducedKey N T)),
        hrow0, add_zero]
    rw [hz, hcongr, hU]; ring

private lemma zMarginal_pm3_eq {N T : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) (hMono : Monotone P_X)
    (m : Fin T) (ζ : ReducedKey N T) :
    zMarginal (pm3 N T α P_X m) ζ =
      if decompK N T α P_X = 0 then
        if ζ = zeroReducedKey N T then residualSum T α P_X else 0
      else if ζ = zeroReducedKey N T then
        residualSum T α P_X - totalImbalance N T α P_X m
      else rowImbalance N T α P_X m ζ := by
  rw [zMarginal_apply]
  by_cases ha : IsTHotRepresentable N T (capVec T α P_X)
  · have hK0 := decompK_eq_zero_of_isTHotRepresentable ha
    simp_rw [pm3_def]; simp only [hK0, ite_true]
    split_ifs with hζ <;> [rw [residualSum_def]; exact Finset.sum_const_zero]
  · have hK0 : decompK N T α P_X ≠ 0 := Nat.ne_of_gt (one_le_decompK hT hα0 hα1 hPX ha)
    have hR := residualSum_pos_of_not_tHot hT hTN hα0 hα1 hPX hMono ha
    simp only [hK0, ite_false]
    by_cases hζ : ζ = zeroReducedKey N T
    · simp only [hζ, ite_true]; simp_rw [pm3_def]; simp only [hK0, ite_false, ite_true]
      rw [← Finset.sum_mul, ← residualSum_def]; field_simp [hR.ne']
    · simp only [hζ, ite_false]
      have hcongr : (∑ x : Fin N, pm3 N T α P_X m (x, ζ)) =
          ∑ x : Fin N, rowImbalance N T α P_X m ζ * (decompPX3 T α P_X x / residualSum T α P_X) :=
        Finset.sum_congr rfl fun x _ ↦
          pm3_eq_rowImbalance_of_ne_zero hT hTN hα0 hα1 hPX hMono ha m (p := (x, ζ)) hζ
      rw [hcongr, ← Finset.mul_sum, ← Finset.sum_div, ← residualSum_def]; field_simp [hR.ne']

/-- Row-sum invariance of $P_m^{(2)} + P_m^{(3)}$ across all $m \in \mathrm{Fin}\,T$. -/
theorem zMarginal_pm2_add_pm3_eq {N T : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) (hMono : Monotone P_X)
    (m₁ m₂ : Fin T) (ζ : ReducedKey N T) :
    zMarginal (pm2 N T α P_X m₁) ζ + zMarginal (pm3 N T α P_X m₁) ζ =
      zMarginal (pm2 N T α P_X m₂) ζ + zMarginal (pm3 N T α P_X m₂) ζ := by
  rw [zMarginal_pm3_eq hT hTN hα0 hα1 hPX hMono m₁ ζ,
    zMarginal_pm3_eq hT hTN hα0 hα1 hPX hMono m₂ ζ]
  by_cases ha : IsTHotRepresentable N T (capVec T α P_X)
  · have hK0 := decompK_eq_zero_of_isTHotRepresentable ha
    have hpm2_0 : ∀ m, zMarginal (pm2 N T α P_X m) ζ = 0 := fun m ↦ by
      rw [zMarginal_apply]; simp [pm2_def, hK0]
    rw [hpm2_0 m₁, hpm2_0 m₂]; simp [hK0]
  · simp only [Nat.ne_of_gt (one_le_decompK hT hα0 hα1 hPX ha), ite_false]
    split_ifs with hζ
    · subst hζ; simp only [zMarginal_apply, pm2_zeroReducedKey, Finset.sum_const_zero, zero_add,
        totalImbalance_independent hT hTN hα0 hα1 hPX hMono m₁ m₂]
    · simp only [rowImbalance_def, add_sub_cancel]

/-- Combined Construction A message-conditional joint distribution $P_m = P_m^{(1)} + P_m^{(2)} +
P_m^{(3)}$. -/
noncomputable def schemeAPm (N T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) (hT : 1 ≤ T) (hTN : T ≤ N)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hPX : IsProbDist P_X) (m : Fin T)
    (p : Fin N × ReducedKey N T) : ℝ :=
  pm1 N T (isTHotRepresentable_decompPX1 hT hTN hα0 hα1 hPX) m p +
    pm2 N T α P_X m p + pm3 N T α P_X m p

/-- Combined Construction A key distribution $P_Z(\zeta) = \sum_x P_0(x, \zeta)$. -/
noncomputable def schemeAPZ (N T : ℕ) (α : ℝ) (P_X : Fin N → ℝ) (hT : 1 ≤ T) (hTN : T ≤ N)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hPX : IsProbDist P_X) (ζ : ReducedKey N T) : ℝ :=
  zMarginal (schemeAPm N T α P_X hT hTN hα0 hα1 hPX ⟨0, hT⟩) ζ

/-- Proposition 8: `schemeAPm` and `schemeAPZ` form a valid scheme (`IsValidScheme`) under
`Monotone P_X`. -/
theorem isValidScheme_schemeA {N T : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) (hMono : Monotone P_X) :
    IsValidScheme P_X (schemeAPZ N T α P_X hT hTN hα0 hα1 hPX)
      (schemeAPm N T α P_X hT hTN hα0 hα1 hPX) := by
  have hnn : ∀ m p, 0 ≤ schemeAPm N T α P_X hT hTN hα0 hα1 hPX m p := fun m p ↦
    add_nonneg (add_nonneg (pm1_nonneg _ m p) (pm2_nonneg hT hTN hα0 hα1 hPX hMono m p))
      (pm3_nonneg hT hTN hα0 hα1 hPX hMono m p)
  have hz_eq : ∀ m : Fin T, zMarginal (schemeAPm N T α P_X hT hTN hα0 hα1 hPX m) =
      schemeAPZ N T α P_X hT hTN hα0 hα1 hPX := fun m ↦ by
    ext ζ; simp only [schemeAPZ, schemeAPm, zMarginal_apply, Finset.sum_add_distrib]
    have h1 := congr_fun
      (zMarginal_pm1_eq (isTHotRepresentable_decompPX1 hT hTN hα0 hα1 hPX) m ⟨0, hT⟩) ζ
    have h23 := zMarginal_pm2_add_pm3_eq hT hTN hα0 hα1 hPX hMono m ⟨0, hT⟩ ζ
    simp only [zMarginal_apply] at h1 h23; linarith
  have hx_eq : ∀ m : Fin T, xMarginal (schemeAPm N T α P_X hT hTN hα0 hα1 hPX m) = P_X := fun m ↦ by
    ext x; simp only [schemeAPm, xMarginal_apply, Finset.sum_add_distrib]
    have h1 := congr_fun (xMarginal_pm1 (isTHotRepresentable_decompPX1 hT hTN hα0 hα1 hPX) m) x
    have h2 := congr_fun (xMarginal_pm2 hT hTN hα0 hα1 hPX m) x
    have h3 := congr_fun (xMarginal_pm3 hT hTN hα0 hα1 hPX hMono m) x
    simp only [xMarginal_apply] at h1 h2 h3
    rw [h1, h2, h3, decompPX1_add_decompPX2_add_decompPX3_apply]
  have hsum : ∀ m, ∑ p : Fin N × ReducedKey N T,
      schemeAPm N T α P_X hT hTN hα0 hα1 hPX m p = 1 := fun m ↦ by
    rw [Fintype.sum_prod_type]
    have hcongr : (∑ x : Fin N, ∑ ζ : ReducedKey N T,
        schemeAPm N T α P_X hT hTN hα0 hα1 hPX m (x, ζ)) = ∑ x : Fin N, P_X x :=
      Finset.sum_congr rfl fun x _ ↦ by
        have := congr_fun (hx_eq m) x; rwa [xMarginal_apply] at this
    rw [hcongr, hPX.sum_eq_one]
  refine ⟨isProbDist_iff.mpr ⟨fun ζ ↦ by
      simp only [schemeAPZ, zMarginal_apply]; exact Finset.sum_nonneg fun x _ ↦ hnn _ (x, ζ),
      by simp only [schemeAPZ, zMarginal_apply]; rw [Finset.sum_comm, ← Fintype.sum_prod_type]
         exact hsum ⟨0, hT⟩⟩,
    fun m ↦ ⟨isProbDist_iff.mpr ⟨hnn m, hsum m⟩, hx_eq m, hz_eq m⟩⟩

/-- Proposition 8: Construction A satisfies `CappedColSum` with respect to `reducedKeyDecoder N T`.
-/
theorem cappedColSum_schemeA {N T : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) (hMono : Monotone P_X) :
    CappedColSum P_X (schemeAPm N T α P_X hT hTN hα0 hα1 hPX) (reducedKeyDecoder N T) α := fun m x ↦
  (cappedColSum_pm1_add_pm2 hT hTN hα0 hα1 hPX m x).trans (Finset.sum_le_sum fun ζ _ ↦ by
    split_ifs <;> [exact le_add_of_nonneg_right (pm3_nonneg hT hTN hα0 hα1 hPX hMono m (x, ζ));
      exact le_rfl])

/-- Proposition 8: Construction A satisfies `AlphaBoundedTotalSum` with respect to
`reducedKeyDecoder N T`. -/
theorem alphaBoundedTotalSum_schemeA {N T : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) (hMono : Monotone P_X) :
    AlphaBoundedTotalSum (schemeAPZ N T α P_X hT hTN hα0 hα1 hPX) (reducedKeyDecoder N T) α := by
  intro x; let iN : Fin N := ⟨N - 1, by omega⟩; have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hterm1 : (∑ m : Fin T, ∑ ζ : ReducedKey N T,
      if reducedKeyDecoder N T x ζ = m.succ then
        zMarginal (pm1 N T (isTHotRepresentable_decompPX1 hT hTN hα0 hα1 hPX) ⟨0, hT⟩) ζ
      else 0) ≤ (T : ℝ) * decompPX1 N T α P_X iN := by
    simp_rw [sum_zMarginal_pm1_preimageX, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (monotone_decompPX1 hT hα0 hα1 hPX hMono (Fin.mk_le_mk.mpr (by omega))) hTpos.le
  have hterm23 : (∑ m : Fin T, ∑ ζ : ReducedKey N T,
      if reducedKeyDecoder N T x ζ = m.succ then
        zMarginal (pm2 N T α P_X ⟨0, hT⟩) ζ + zMarginal (pm3 N T α P_X ⟨0, hT⟩) ζ
      else 0) ≤ (T : ℝ) * decompPX2 N T α P_X iN := by
    by_cases ha : IsTHotRepresentable N T (capVec T α P_X)
    · have hK0 := decompK_eq_zero_of_isTHotRepresentable ha
      have h0 : ∀ m : Fin T, ∀ ζ : ReducedKey N T,
          (if reducedKeyDecoder N T x ζ = m.succ then
            zMarginal (pm2 N T α P_X ⟨0, hT⟩) ζ + zMarginal (pm3 N T α P_X ⟨0, hT⟩) ζ
          else 0) = 0 := fun m ζ ↦ by
        split_ifs with hdec
        · have hp2 : ζ ≠ zeroReducedKey N T := fun h0 ↦ by
            rw [reducedKeyDecoder_apply, h0, zeroReducedKey_coe, Pi.zero_apply] at hdec
            exact Fin.succ_ne_zero m hdec.symm
          rw [zMarginal_pm3_eq hT hTN hα0 hα1 hPX hMono ⟨0, hT⟩ ζ]
          simp only [hK0, hp2, ite_true, ite_false, zMarginal_apply]; simp [pm2_def, hK0]
        · rfl
      simp_rw [h0, Finset.sum_const_zero, decompPX2_eq_zero_of_isTHotRepresentable ha,
        Pi.zero_apply, mul_zero, le_rfl]
    · let K := decompK N T α P_X; have hK1 := one_le_decompK hT hα0 hα1 hPX ha
      have hK0 : decompK N T α P_X ≠ 0 := Nat.ne_of_gt hK1
      have hKT : K ≤ T := (decompK_le_sub_one hT hα0 hα1 hPX ha).trans (Nat.sub_le T 1)
      have hC_ne : (anchoredSliceCard N T K : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (anchoredSliceCard_pos hK1 hKT hTN).ne'
      have hsum_step : (∑ j : Fin K, stepCoeff N T α P_X (j.val + 1)) =
          decompPX2 N T α P_X iN := by
        refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
          (sum_stepCoeff_eq_decompPX2 hT hTN hα0 hα1 hPX iN)
        simp [show N - (j.val + 1) ≤ iN.val from by have := j.isLt; dsimp [iN]; omega]
      have h23_val : ∀ ζ : ReducedKey N T, ζ ≠ zeroReducedKey N T →
          zMarginal (pm2 N T α P_X ⟨0, hT⟩) ζ + zMarginal (pm3 N T α P_X ⟨0, hT⟩) ζ =
            if ζ ∈ anchoredKeys N T K then decompPX2 N T α P_X iN / (anchoredSliceCard N T K : ℝ)
            else 0 := fun ζ hζ ↦ by
        rw [zMarginal_pm3_eq hT hTN hα0 hα1 hPX hMono ⟨0, hT⟩ ζ]
        simp only [hK0, hζ, ite_false, rowImbalance_def]
        rw [add_sub_cancel, iSup_zMarginal_pm2_eq hT hTN hα0 hα1 hPX hMono ha ζ]
        split_ifs <;> [rw [← Finset.sum_div, hsum_step]; rfl]
      have hcongr : (∑ m : Fin T, ∑ ζ : ReducedKey N T,
          if reducedKeyDecoder N T x ζ = m.succ then
            zMarginal (pm2 N T α P_X ⟨0, hT⟩) ζ + zMarginal (pm3 N T α P_X ⟨0, hT⟩) ζ
          else 0) =
          (∑ m : Fin T,
            ((anchoredKeys N T K ∩ decoderPreimageX (reducedKeyDecoder N T) x m.succ).card : ℝ)) *
              (decompPX2 N T α P_X iN / (anchoredSliceCard N T K : ℝ)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hinner : (∑ ζ : ReducedKey N T,
            if reducedKeyDecoder N T x ζ = m.succ then
              zMarginal (pm2 N T α P_X ⟨0, hT⟩) ζ + zMarginal (pm3 N T α P_X ⟨0, hT⟩) ζ
            else 0) =
            ∑ ζ : ReducedKey N T,
              if ζ ∈ anchoredKeys N T K ∩ decoderPreimageX (reducedKeyDecoder N T) x m.succ then
                decompPX2 N T α P_X iN / (anchoredSliceCard N T K : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun ζ _ ↦ ?_
          by_cases hdec : reducedKeyDecoder N T x ζ = m.succ
          · have hζ : ζ ≠ zeroReducedKey N T := fun h0 ↦ by
              rw [reducedKeyDecoder_apply, h0, zeroReducedKey_coe, Pi.zero_apply] at hdec
              exact Fin.succ_ne_zero m hdec.symm
            by_cases hS : ζ ∈ anchoredKeys N T K
            · have hm : ζ ∈ anchoredKeys N T K ∩
                  decoderPreimageX (reducedKeyDecoder N T) x m.succ :=
                Finset.mem_inter.mpr ⟨hS, mem_decoderPreimageX.mpr hdec⟩
              simp only [hdec, hm, ite_true, h23_val ζ hζ, hS]
            · have hnm : ζ ∉ anchoredKeys N T K ∩
                  decoderPreimageX (reducedKeyDecoder N T) x m.succ :=
                fun hm ↦ hS (Finset.mem_inter.mp hm).1
              simp only [hdec, hnm, ite_true, ite_false, h23_val ζ hζ, hS]
          · have hnm : ζ ∉ anchoredKeys N T K ∩
                decoderPreimageX (reducedKeyDecoder N T) x m.succ :=
              fun hm ↦ hdec (mem_decoderPreimageX.mp (Finset.mem_inter.mp hm).2)
            simp only [hdec, hnm, ite_false]
        rw [hinner, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      rw [hcongr]
      have hle_sum : (∑ m : Fin T,
          ((anchoredKeys N T K ∩ decoderPreimageX (reducedKeyDecoder N T) x m.succ).card : ℝ)) ≤
          ((T * anchoredSliceCard N T K : ℕ) : ℝ) := by
        rw [← card_anchoredKeys hK1 hKT hTN]
        exact_mod_cast sum_card_anchoredKeys_inter_preimageX_le N T K x
      calc _ ≤ ((T * anchoredSliceCard N T K : ℕ) : ℝ) *
            (decompPX2 N T α P_X iN / (anchoredSliceCard N T K : ℝ)) :=
          mul_le_mul_of_nonneg_right hle_sum
            (div_nonneg (decompPX2_nonneg hT hTN hα0 hα1 hPX hMono iN) (Nat.cast_nonneg _))
        _ = (T : ℝ) * decompPX2 N T α P_X iN := by rw [Nat.cast_mul]; field_simp [hC_ne]
  have hsplit : (∑ m : Fin T, ∑ ζ : ReducedKey N T,
      if reducedKeyDecoder N T x ζ = m.succ then schemeAPZ N T α P_X hT hTN hα0 hα1 hPX ζ
      else 0) =
      (∑ m : Fin T, ∑ ζ : ReducedKey N T,
        if reducedKeyDecoder N T x ζ = m.succ then
          zMarginal (pm1 N T (isTHotRepresentable_decompPX1 hT hTN hα0 hα1 hPX) ⟨0, hT⟩) ζ
        else 0) +
      ∑ m : Fin T, ∑ ζ : ReducedKey N T,
        if reducedKeyDecoder N T x ζ = m.succ then
          zMarginal (pm2 N T α P_X ⟨0, hT⟩) ζ + zMarginal (pm3 N T α P_X ⟨0, hT⟩) ζ
        else 0 := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun ζ _ ↦ ?_
    simp only [schemeAPZ, schemeAPm, zMarginal_apply, Finset.sum_add_distrib]; split_ifs <;> ring
  rw [hsplit]
  calc _ ≤ (T : ℝ) * decompPX1 N T α P_X iN + (T : ℝ) * decompPX2 N T α P_X iN :=
      add_le_add hterm1 hterm23
    _ = (T : ℝ) * capVec T α P_X iN := by rw [← mul_add, decompPX1_add_decompPX2_eq_capVec_apply]
    _ ≤ (T : ℝ) * (α / T) := mul_le_mul_of_nonneg_left (min_le_left _ _) hTpos.le
    _ = α := mul_div_cancel₀ α hTpos.ne'

/-- Worst-case false-alarm bound $\beta_0^* \le \alpha$ for Construction A. -/
theorem worstCaseFalseAlarm_schemeA_le {N T : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) (hMono : Monotone P_X) :
    worstCaseFalseAlarm (schemeAPZ N T α P_X hT hTN hα0 hα1 hPX) (reducedKeyDecoder N T) ≤ α :=
  have : Nonempty (Fin N) := hPX.nonempty
  worstCaseFalseAlarm_le_of_alphaBoundedTotalSum
    (alphaBoundedTotalSum_schemeA hT hTN hα0 hα1 hPX hMono)

/-- Worst-case miss-detection bound $\max_m \beta_m \le 1 - \sum_x \min(\alpha / T, P_X(x))$ for
Construction A. -/
theorem worstCaseMissDetection_schemeA_le {N T : ℕ} (hT : 1 ≤ T) (hTN : T ≤ N) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {P_X : Fin N → ℝ} (hPX : IsProbDist P_X) (hMono : Monotone P_X) :
    worstCaseMissDetection (schemeAPm N T α P_X hT hTN hα0 hα1 hPX) (reducedKeyDecoder N T) ≤
      1 - ∑ x : Fin N, min (α / T) (P_X x) :=
  worstCaseMissDetection_le_of_cappedColSum hT
    (fun m ↦ (isValidScheme_schemeA hT hTN hα0 hα1 hPX hMono).2 m |>.1)
    (cappedColSum_schemeA hT hTN hα0 hα1 hPX hMono)

/-- Theorem 3 (`thm:forward`) via Construction A on the reduced key space $\mathcal{Z}_T^N$
(when `T ≤ Fintype.card 𝒳`; for `Fintype.card 𝒳 < T`, see `achievability_constructionB`). -/
theorem achievability_constructionA {𝒳 : Type*} [Fintype 𝒳] {T : ℕ} (hT : 1 ≤ T)
    (hTX : T ≤ Fintype.card 𝒳) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {P_X : 𝒳 → ℝ}
    (hPX : IsProbDist P_X) :
    ∃ (𝒵 : Type) (_ : Fintype 𝒵) (P_Z : 𝒵 → ℝ) (P_m : Fin T → 𝒳 × 𝒵 → ℝ)
      (γ : WatermarkingDecoder 𝒳 𝒵 T) (f : WatermarkingEncoder 𝒳 𝒵 T),
      IsDistortionlessEncoder f ∧ IsValidScheme P_X P_Z P_m ∧
      (fun m : Fin T ↦ f m.succ P_X) = P_m ∧ f 0 P_X = prodDist P_X P_Z ∧
      worstCaseFalseAlarm P_Z γ ≤ α ∧
      worstCaseMissDetection P_m γ ≤ 1 - ∑ x : 𝒳, min (α / T) (P_X x) := by
  let N := Fintype.card 𝒳; let e : Fin N ≃ 𝒳 := sortedFinEquiv P_X; let P_X' := P_X ∘ e
  have hPX' := isProbDist_comp_sortedFinEquiv hPX; have hMono' := monotone_comp_sortedFinEquiv P_X
  let P_Z := schemeAPZ N T α P_X' hT hTX hα0 hα1 hPX'
  let P_m := transportScheme e (schemeAPm N T α P_X' hT hTX hα0 hα1 hPX')
  let γ := transportDecoder e (reducedKeyDecoder N T)
  have hScheme := isValidScheme_transport e (isValidScheme_schemeA hT hTX hα0 hα1 hPX' hMono')
  have hFA : worstCaseFalseAlarm P_Z γ ≤ α := by
    rw [worstCaseFalseAlarm_transport]
    exact worstCaseFalseAlarm_schemeA_le hT hTX hα0 hα1 hPX' hMono'
  have hMD : worstCaseMissDetection P_m γ ≤ 1 - ∑ x : 𝒳, min (α / T) (P_X x) := by
    rw [worstCaseMissDetection_transport, ← sum_min_comp_equiv e (α / T) P_X]
    exact worstCaseMissDetection_schemeA_le hT hTX hα0 hα1 hPX' hMono'
  obtain ⟨f, hf_dist, hf_zero, _, hf_m⟩ :=
    exists_isDistortionlessEncoder_of_isValidScheme P_X hScheme
  exact ⟨ReducedKey N T, inferInstance, P_Z, P_m, γ, f, hf_dist, hScheme, hf_m, hf_zero, hFA, hMD⟩

/-- Theorem 1 (`thm:main_thm`): Exact minimax characterization of the optimal worst-case
miss-detection probability $\beta^*(\alpha) = 1 - \sum_{x \in \mathcal{X}} \min(\alpha / T, P_X(x))$
when $T \le |\mathcal{X}|$, proved via Construction A and the converse bound. -/
theorem optimalMissDetection_eq_main_thm (𝒳 : Type*) [Fintype 𝒳] {T : ℕ} (hT : 1 ≤ T)
    (hTX : T ≤ Fintype.card 𝒳) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {P_X : 𝒳 → ℝ}
    (hPX : IsProbDist P_X) :
    optimalMissDetection 𝒳 T α P_X = 1 - ∑ x : 𝒳, min (α / T) (P_X x) := by
  obtain ⟨𝒵, _, P_Z, P_m, γ, _, _, hScheme, _, _, hFA, hMD⟩ :=
    achievability_constructionA hT hTX hα0 hα1 hPX
  exact le_antisymm
    ((optimalMissDetection_le_of_mem
      (mem_achievableMissDetection_of_scheme hScheme γ hFA)).trans hMD)
    (converse_bound_optimalMissDetection 𝒳 hT hα0 hPX)

private noncomputable def ex43PX : Fin 4 → ℝ := ![1 / 20, 1 / 10, 1 / 4, 3 / 5]

private lemma isProbDist_ex43PX : IsProbDist ex43PX :=
  isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> norm_num [ex43PX],
    by rw [Fin.sum_univ_four]; norm_num [ex43PX]⟩

private lemma monotone_ex43PX : Monotone ex43PX := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num [ex43PX]

/-- Non-vacuity worked example from Sections 5.2–5.4 ($N = 4, T = 3, \alpha = 0.9$,
$P_X = (0.05, 0.1, 0.25, 0.6)$): verifies `decompK = 2`, `decompLevelY = 0.15`, `residualSum = 0.3`,
`totalImbalance = 0.2`, scheme validity, false-alarm bound $\le 0.9$, and miss-detection bound
$\le 0.3$. -/
theorem constructionA_example_4_3 :
    IsProbDist ![1 / 20, 1 / 10, 1 / 4, 3 / 5] ∧
      Monotone (![1 / 20, 1 / 10, 1 / 4, 3 / 5] : Fin 4 → ℝ) ∧
      decompK 4 3 (9 / 10) ![1 / 20, 1 / 10, 1 / 4, 3 / 5] = 2 ∧
      decompLevelY 4 3 (9 / 10) ![1 / 20, 1 / 10, 1 / 4, 3 / 5] = 3 / 20 ∧
      residualSum 3 (9 / 10) ![1 / 20, 1 / 10, 1 / 4, 3 / 5] = 3 / 10 ∧
      (∀ m : Fin 3, totalImbalance 4 3 (9 / 10) ![1 / 20, 1 / 10, 1 / 4, 3 / 5] m = 1 / 5) ∧
      ∀ (hPX : IsProbDist ![1 / 20, 1 / 10, 1 / 4, 3 / 5]),
        IsValidScheme ![1 / 20, 1 / 10, 1 / 4, 3 / 5]
          (schemeAPZ 4 3 (9 / 10) ![1 / 20, 1 / 10, 1 / 4, 3 / 5]
            (by decide) (by decide) (by norm_num) (by norm_num) hPX)
          (schemeAPm 4 3 (9 / 10) ![1 / 20, 1 / 10, 1 / 4, 3 / 5]
            (by decide) (by decide) (by norm_num) (by norm_num) hPX) ∧
        worstCaseFalseAlarm
          (schemeAPZ 4 3 (9 / 10) ![1 / 20, 1 / 10, 1 / 4, 3 / 5]
            (by decide) (by decide) (by norm_num) (by norm_num) hPX)
          (reducedKeyDecoder 4 3) ≤ 9 / 10 ∧
        worstCaseMissDetection
          (schemeAPm 4 3 (9 / 10) ![1 / 20, 1 / 10, 1 / 4, 3 / 5]
            (by decide) (by decide) (by norm_num) (by norm_num) hPX)
          (reducedKeyDecoder 4 3) ≤ 3 / 10 := by
  have hnot : ¬ IsTHotRepresentable 4 3 (capVec 3 (9 / 10) ex43PX) := fun hrep ↦ by
    have hmul := ((tHotRepresentable_iff_mul_le_sum (by decide) _).mp hrep).2 ⟨3, by decide⟩
    rw [Fin.sum_univ_four] at hmul; norm_num [capVec_apply, ex43PX] at hmul
  have hK_le := decompK_le_sub_one (by decide : 1 ≤ 3) (by norm_num) (by norm_num)
    isProbDist_ex43PX hnot
  have hK_ge : 2 ≤ decompK 4 3 (9 / 10) ex43PX := by
    by_contra hlt
    have hK1 := one_le_decompK (by decide : 1 ≤ 3) (by norm_num) (by norm_num)
      isProbDist_ex43PX hnot
    have hKeq1 : decompK 4 3 (9 / 10) ex43PX = 1 := by omega
    have hle := capVec_le_decompLevelY_of_lt (by decide : 1 ≤ 3) (by norm_num : (0 : ℝ) ≤ 9 / 10)
      (by norm_num : (9 / 10 : ℝ) ≤ 1) isProbDist_ex43PX hnot
      (show (⟨2, by decide⟩ : Fin 4).val < 4 - decompK 4 3 (9 / 10) ex43PX by rw [hKeq1]; decide)
    have hsum1 : (∑ i : Fin 4,
        if i.val < 4 - decompK 4 3 (9 / 10) ex43PX then capVec 3 (9 / 10) ex43PX i else 0) =
        2 / 5 := by rw [hKeq1, Fin.sum_univ_four]; norm_num [capVec_apply, ex43PX]
    rw [decompLevelY_def, hsum1, hKeq1] at hle; norm_num [capVec_apply, ex43PX] at hle
  have hK : decompK 4 3 (9 / 10) ex43PX = 2 := le_antisymm hK_le hK_ge
  have hy : decompLevelY 4 3 (9 / 10) ex43PX = 3 / 20 := by
    rw [decompLevelY_def, hK, Fin.sum_univ_four]; norm_num [capVec_apply, ex43PX]
  have hR : residualSum 3 (9 / 10) ex43PX = 3 / 10 := by
    rw [residualSum_def, Fin.sum_univ_four]; norm_num [decompPX3_apply, ex43PX]
  have hU : ∀ m : Fin 3, totalImbalance 4 3 (9 / 10) ex43PX m = 1 / 5 := fun m ↦ by
    have hgap := residualSum_sub_totalImbalance_of_not_tHot (by decide : 1 ≤ 3) (by decide : 3 ≤ 4)
      (by norm_num) (by norm_num) isProbDist_ex43PX monotone_ex43PX hnot m
    rw [hR] at hgap; linarith
  have hbound : 1 - ∑ x : Fin 4, min ((9 / 10 : ℝ) / 3) (ex43PX x) = 3 / 10 := by
    rw [Fin.sum_univ_four]; norm_num [ex43PX]
  refine ⟨isProbDist_ex43PX, monotone_ex43PX, hK, hy, hR, hU, fun hPX ↦ ?_⟩
  exact ⟨isValidScheme_schemeA (by decide) (by decide) (by norm_num) (by norm_num) hPX
      monotone_ex43PX,
    worstCaseFalseAlarm_schemeA_le (by decide) (by decide) (by norm_num) (by norm_num) hPX
      monotone_ex43PX,
    (worstCaseMissDetection_schemeA_le (by decide) (by decide) (by norm_num) (by norm_num)
      hPX monotone_ex43PX).trans_eq hbound⟩

end ResidualAllocationPM3

end Papers.arxiv_2604_08759
