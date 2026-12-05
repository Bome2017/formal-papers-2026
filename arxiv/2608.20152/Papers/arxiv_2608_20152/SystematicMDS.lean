module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Antonio Petrillo, Ferdinando
   Zullo, "The Generalized Random Access Problem for Linear Codes", arXiv:2608.20152 (v1),
   https://arxiv.org/abs/2608.20152v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SingletonBound
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2608_20152.ExpectationFormula
public import Papers.arxiv_2608_20152.GeneralBounds
public import Papers.arxiv_2608_20152.Model

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# The Generalized Random Access Problem for Linear Codes: Systematic MDS Encoders

Formalizes under standard Lean axioms the exact analysis of systematic Maximum Distance Separable
(MDS) encoders from Section 5 (together with the MDS extremal improvement from Section 4) of Gruica,
Petrillo, and Zullo, "The Generalized Random Access Problem for Linear Codes"
(`arXiv:2608.20152v1`).

## Main declarations

- **Systematic MDS encoders** (Section 5 and Corollary `\label{cor:extremal-general-bounds}`):
  `mdsExpectedValue`, `alphaCount_of_isSystematic_of_isMDS_lt`,
  `alphaCount_of_isSystematic_of_isMDS_between`, `alphaCount_of_isSystematic_of_isMDS_ge`,
  `expectedRecoveryTime_of_isSystematic_of_isMDS`,
  `maxExpectedRecoveryTime_of_isSystematic_of_isMDS`,
  `avgExpectedRecoveryTime_of_isSystematic_of_isMDS`,
  `extremalMaxRecoveryTime_le_mdsExpectedValue`, `mdsExpectedValue_succ_sub`,
  `mdsExpectedValue_strictMono`, `mdsExpectedValue_one`, `mdsExpectedValue_self`,
  `expectedRecoveryTime_of_isSystematic_of_isMDS_strict_between`,
  `tendsto_mdsExpectedValue_atTop`, `mdsExpectedValue_three_two`, `mdsExpectedValue_three_three`,
  `expectedRecoveryTime_of_isSystematic_of_isMDS_three_two`,
  `expectedRecoveryTime_of_isSystematic_of_isMDS_three_three`, and the concrete `[5, 3, 3]_5`
  systematic MDS witness `systematicMDSWitnessMatrix`.

## Source correspondence

- `generalized_random_access.tex`:
  - Section 4:
    `extremalMaxRecoveryTime_le_mdsExpectedValue`.
  - Section 5: `\label{eq:def-mds-value}` (`mdsExpectedValue`),
    `\label{thm:mds-general}` (`alphaCount_of_isSystematic_of_isMDS_lt`,
    `alphaCount_of_isSystematic_of_isMDS_between`, `alphaCount_of_isSystematic_of_isMDS_ge`,
    `expectedRecoveryTime_of_isSystematic_of_isMDS`,
    `maxExpectedRecoveryTime_of_isSystematic_of_isMDS`,
    `avgExpectedRecoveryTime_of_isSystematic_of_isMDS`), `\label{prop:mds-monotone}`
    (`mdsExpectedValue_succ_sub`, `mdsExpectedValue_strictMono`), `\label{cor:mds-extremes}`
    (`mdsExpectedValue_one`, `mdsExpectedValue_self`,
    `expectedRecoveryTime_of_isSystematic_of_isMDS_strict_between`,
    `tendsto_mdsExpectedValue_atTop`), and Remark `\label{eq:mds-k3-m2}` / `\label{eq:mds-k3-m3}`
    (`mdsExpectedValue_three_two`, `mdsExpectedValue_three_three`,
    `expectedRecoveryTime_of_isSystematic_of_isMDS_three_two`,
    `expectedRecoveryTime_of_isSystematic_of_isMDS_three_three`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_20152

open Finset Function Matrix
open scoped Topology

private lemma harmonic_sub_harmonic_eq_sum_range (j n : ℕ) (hjn : j ≤ n) :
    (harmonic n : ℝ) - (harmonic (n - j) : ℝ) = ∑ a ∈ Finset.range j, ((n - a : ℕ) : ℝ)⁻¹ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hsucc : (harmonic (n - j) : ℝ) = (harmonic (n - (j + 1)) : ℝ) + ((n - j : ℕ) : ℝ)⁻¹ := by
      rw [show n - j = (n - (j + 1)) + 1 by omega, harmonic_succ,
        Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    rw [Finset.sum_range_succ, ← ih (by omega), hsucc]; ring

private lemma harmonic_mono_real {a b : ℕ} (hab : a ≤ b) : (harmonic a : ℝ) ≤ (harmonic b : ℝ) :=
  Rat.cast_le.mpr (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
    fun _ _ _ ↦ by positivity)

private lemma choose_div_choose_pred_eq {n s : ℕ} (hs : s < n) :
    (n.choose s : ℝ) / ((n - 1).choose s : ℝ) = (n : ℝ) / ((n - s : ℕ) : ℝ) := by
  have hid := Nat.choose_mul_succ_eq (n - 1) s; rw [show n - 1 + 1 = n by omega] at hid
  have hidR : ((n - 1).choose s : ℝ) * (n : ℝ) = (n.choose s : ℝ) * ((n - s : ℕ) : ℝ) := by
    exact_mod_cast hid
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
    (Nat.cast_ne_zero.mpr (by omega)), ← hidR, mul_comm]

private lemma sum_Ico_choose_div_choose_pred_eq {k n : ℕ} (hk : k ≤ n) :
    ∑ s ∈ Finset.Ico k n, (n.choose s : ℝ) / ((n - 1).choose s : ℝ) =
      (n : ℝ) * (harmonic (n - k) : ℝ) := by
  rw [Finset.sum_congr rfl fun s hs ↦ choose_div_choose_pred_eq (Finset.mem_Ico.mp hs).2]
  have hbij : ∑ s ∈ Finset.Ico k n, (n : ℝ) / ((n - s : ℕ) : ℝ) =
      ∑ t ∈ Finset.range (n - k), (n : ℝ) * ((t + 1 : ℕ) : ℝ)⁻¹ :=
    Finset.sum_bij (fun s _ ↦ n - 1 - s)
      (fun s hs ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hs; omega))
      (fun _ hs₁ _ hs₂ h ↦ by have := Finset.mem_Ico.mp hs₁; have := Finset.mem_Ico.mp hs₂; omega)
      (fun t ht ↦ ⟨n - 1 - t, Finset.mem_Ico.mpr
        ⟨by have := Finset.mem_range.mp ht; omega, by have := Finset.mem_range.mp ht; omega⟩,
        by have := Finset.mem_range.mp ht; omega⟩)
      (fun s hs ↦ by
        have := Finset.mem_Ico.mp hs; rw [show n - s = n - 1 - s + 1 by omega, div_eq_mul_inv])
  rw [hbij, ← Finset.mul_sum, harmonic, Rat.cast_sum]
  exact congrArg ((n : ℝ) * ·) (Finset.sum_congr rfl fun t _ ↦ by simp)

private lemma card_powersetCard_filter_subset {n : ℕ} (U : Finset (Fin n)) (s : ℕ)
    [DecidablePred fun S : Finset (Fin n) ↦ U ⊆ S] :
    (((Finset.univ : Finset (Fin n)).powersetCard s).filter (fun S ↦ U ⊆ S)).card =
      if U.card ≤ s then (n - U.card).choose (s - U.card) else 0 := by
  split_ifs with hUs
  · rw [← show ((Finset.univ \ U).powersetCard (s - U.card)).card =
        (n - U.card).choose (s - U.card) by
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ U),
        Finset.card_univ, Fintype.card_fin]]
    refine Finset.card_bij (fun S _ ↦ S \ U)
      (fun S hS ↦ Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ S)
        Subset.rfl, by rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp hS).2,
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2]⟩)
      (fun _ hS₁ _ hS₂ h ↦ by rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hS₁).2,
        h, Finset.sdiff_union_of_subset (Finset.mem_filter.mp hS₂).2])
      (fun T hT ↦ ⟨T ∪ U, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [Finset.card_union_of_disjoint (Disjoint.mono_left
          (Finset.mem_powersetCard.mp hT).1 disjoint_sdiff_self_left),
          (Finset.mem_powersetCard.mp hT).2, Nat.sub_add_cancel hUs]⟩, Finset.subset_union_right⟩,
        Finset.union_sdiff_cancel_right
          (Disjoint.mono_left (Finset.mem_powersetCard.mp hT).1 disjoint_sdiff_self_left)⟩)
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun S hS hUS ↦ hUs ((Finset.card_le_card hUS).trans_eq (Finset.mem_powersetCard.mp hS).2)


/-! ### Section 5: Systematic MDS Encoders -/

section SystematicMDSEncoders

/-- The expected recovery time formula `M_{n, k}(m)` for a systematic `[n, k]` MDS encoder:
`M_{n, k}(m) = k + ∑ s ∈ Ico 1 k, (s / (n - s)) *
(1 - choose (s - 1) (m - 1) / choose (n - 1) (m - 1))`. -/
noncomputable def mdsExpectedValue (n k m : ℕ) : ℝ :=
  (k : ℝ) + ∑ s ∈ Finset.Ico 1 k, ((s : ℝ) / ((n - s : ℕ) : ℝ)) *
    (1 - ((s - 1).choose (m - 1) : ℝ) / ((n - 1).choose (m - 1) : ℝ))

/-- Definitional unfolding of `mdsExpectedValue`. -/
theorem mdsExpectedValue_def (n k m : ℕ) :
    mdsExpectedValue n k m = (k : ℝ) + ∑ s ∈ Finset.Ico 1 k, ((s : ℝ) / ((n - s : ℕ) : ℝ)) *
      (1 - ((s - 1).choose (m - 1) : ℝ) / ((n - 1).choose (m - 1) : ℝ)) := rfl

/-- For any generator matrix `G` and `s < |I|`, `α_I(s) = 0`. -/
theorem alphaCount_of_isSystematic_of_isMDS_lt {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) {I : Finset (Fin k)} {m s : ℕ}
    (hI : I.card = m) (hsm : s < m) : alphaCount G I s = 0 :=
  alphaCount_eq_zero_of_lt G (hI ▸ hsm)

section SystematicMDSMatrix
variable {F : Type*} [Field F] [DecidableEq F] {k n : ℕ}

private lemma linearIndepOn_col_of_isSystematic_of_isMDS
    (G : Matrix (Fin k) (Fin n) F) (hsys : IsSystematic G) (hmds : TauCeti.IsMDS G.generatedBy) :
    ∀ U : Finset (Fin n), U.card = k → LinearIndepOn F G.col (U : Set (Fin n)) := by
  have hdim : Module.finrank F G.generatedBy = k := by rw [Matrix.finrank_generatedBy, hsys.rank_eq]
  have hrow : LinearIndependent F G.row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin,
      ← Matrix.rank_eq_finrank_span_row, hsys.rank_eq]
  exact fun U hU ↦ (TauCeti.LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix
    hmds.ne_bot (Matrix.isGeneratorMatrix_generatedBy G) hrow).mp hmds (U : Set (Fin n))
    (by rw [Set.ncard_coe_finset, hU, hdim])

private lemma isRecoveringSet_iff_of_isSystematic_of_isMDS_of_card_lt
    (G : Matrix (Fin k) (Fin n) F) (hsys : IsSystematic G) (hmds : TauCeti.IsMDS G.generatedBy)
    (I : Finset (Fin k)) {S : Finset (Fin n)} (hSk : S.card < k) :
    IsRecoveringSet G I S ↔ I.image (Fin.castLE hsys.le) ⊆ S := by
  refine ⟨fun hS x hx ↦ ?_, hsys.isRecoveringSet_of_subset⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx; by_contra hnot
  let T : Finset (Fin n) := insert (Fin.castLE hsys.le i) S
  have hTcard : T.card = S.card + 1 := Finset.card_insert_of_notMem hnot
  obtain ⟨U, hTU, hUk⟩ := Finset.exists_superset_card_eq
    (by omega : T.card ≤ k) (by simpa using hsys.le : k ≤ Fintype.card (Fin n))
  have hli := linearIndepOn_col_of_isSystematic_of_isMDS G hsys hmds U hUk
  rw [linearIndepOn_iff_notMem_span] at hli
  have hsub : S ⊆ U.erase (Fin.castLE hsys.le i) := fun y hy ↦
    Finset.mem_erase.mpr ⟨fun heq ↦ hnot (heq ▸ hy), hTU (Finset.mem_insert_of_mem hy)⟩
  have hmem : G.col (Fin.castLE hsys.le i) ∈
      Submodule.span F (G.col '' ((U : Set (Fin n)) \ {Fin.castLE hsys.le i})) := by
    rw [← Finset.coe_erase, hsys.col_castLE i]
    exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hsub))
      ((isRecoveringSet_iff G I S).mp hS i hi)
  exact hli (Fin.castLE hsys.le i) (hTU (Finset.mem_insert_self _ _)) hmem

private lemma isRecoveringSet_of_isSystematic_of_isMDS_of_le_card
    (G : Matrix (Fin k) (Fin n) F) (hsys : IsSystematic G) (hmds : TauCeti.IsMDS G.generatedBy)
    (I : Finset (Fin k)) {S : Finset (Fin n)} (hkS : k ≤ S.card) :
    IsRecoveringSet G I S := by
  obtain ⟨U, hUS, hUk⟩ := Finset.exists_subset_card_eq hkS
  have hli := linearIndepOn_col_of_isSystematic_of_isMDS G hsys hmds U hUk
  have hrng : Set.range (fun x : U ↦ G.col x.1) = G.col '' (U : Set (Fin n)) := by ext v; simp
  have hcard_eq : Fintype.card U =
      Module.finrank F (Submodule.span F (Set.range fun x : U ↦ G.col x.1)) :=
    linearIndependent_iff_card_eq_finrank_span.mp hli
  have hfin : Module.finrank F (Submodule.span F (G.col '' (U : Set (Fin n)))) =
      Module.finrank F (Fin k → F) := by
    rw [← hrng, ← hcard_eq, Fintype.card_coe, hUk, Module.finrank_fin_fun]
  have htop : Submodule.span F (G.col '' (S : Set (Fin n))) = ⊤ := top_unique
    ((Submodule.eq_top_of_finrank_eq hfin) ▸
      Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hUS)))
  rw [isRecoveringSet_iff]; intro i _; rw [htop]; exact Submodule.mem_top

/-- For a systematic MDS matrix `G` and `|I| = m ≤ s < k`, `α_I(s) = choose (n - m) (s - m)`. -/
theorem alphaCount_of_isSystematic_of_isMDS_between
    (G : Matrix (Fin k) (Fin n) F) (hsys : IsSystematic G) (hmds : TauCeti.IsMDS G.generatedBy)
    {I : Finset (Fin k)} {m s : ℕ} (hI : I.card = m) (hms : m ≤ s) (hsk : s < k) :
    alphaCount G I s = (n - m).choose (s - m) := by
  classical
  let I' : Finset (Fin n) := I.image (Fin.castLE hsys.le)
  have hI'card : I'.card = m :=
    (Finset.card_image_of_injective I (Fin.castLE_injective hsys.le)).trans hI
  rw [alphaCount_def, Finset.filter_congr fun S hS ↦
    isRecoveringSet_iff_of_isSystematic_of_isMDS_of_card_lt G hsys hmds I
      ((Finset.mem_powersetCard.mp hS).2.symm ▸ hsk),
    card_powersetCard_filter_subset I' s, hI'card, ite_eq_left hms]

/-- For a systematic MDS matrix `G` and `k ≤ s ≤ n`, `α_I(s) = choose n s`. -/
theorem alphaCount_of_isSystematic_of_isMDS_ge
    (G : Matrix (Fin k) (Fin n) F) (hsys : IsSystematic G) (hmds : TauCeti.IsMDS G.generatedBy)
    (I : Finset (Fin k)) {s : ℕ} (hks : k ≤ s) :
    alphaCount G I s = n.choose s := by
  classical
  rw [alphaCount_def, Finset.filter_true_of_mem fun S hS ↦
    isRecoveringSet_of_isSystematic_of_isMDS_of_le_card G hsys hmds I
      ((Finset.mem_powersetCard.mp hS).2 ▸ hks),
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma harmonic_sub_harmonic_eq_add_Ico {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - k) : ℝ)) =
      (k : ℝ) + ∑ s ∈ Finset.Ico 1 k, (s : ℝ) / ((n - s : ℕ) : ℝ) := by
  rw [harmonic_sub_harmonic_eq_sum_range k n hkn, Finset.mul_sum, Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hk1]
  have h0 : ∑ s ∈ Finset.Ico 0 1, (n : ℝ) * ((n - s : ℕ) : ℝ)⁻¹ = 1 := by
    rw [show Finset.Ico 0 1 = {0} from by ext x; simp, Finset.sum_singleton, Nat.sub_zero,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
  have hrest : ∑ s ∈ Finset.Ico 1 k, (n : ℝ) * ((n - s : ℕ) : ℝ)⁻¹ =
      ((k - 1 : ℕ) : ℝ) + ∑ s ∈ Finset.Ico 1 k, (s : ℝ) / ((n - s : ℕ) : ℝ) := by
    have hterm : ∀ s ∈ Finset.Ico 1 k,
        (n : ℝ) * ((n - s : ℕ) : ℝ)⁻¹ = 1 + (s : ℝ) / ((n - s : ℕ) : ℝ) := fun s hs ↦ by
      have hs' := Finset.mem_Ico.mp hs
      have hns : ((n - s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn_eq : (n : ℝ) = ((n - s : ℕ) : ℝ) + (s : ℝ) := by
        exact_mod_cast (Nat.sub_add_cancel (by omega : s ≤ n)).symm
      rw [hn_eq]; field_simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
      nsmul_eq_mul, mul_one]
  have hk_eq : (1 : ℝ) + ((k - 1 : ℕ) : ℝ) = (k : ℝ) := by
    exact_mod_cast (by omega : 1 + (k - 1) = k)
  rw [h0, hrest]; linarith

/-- Expected generalized random access time for a systematic MDS generator matrix:
`𝔼[τ_I(G)] = M_{n, k}(m)` whenever `|I| = m` and `1 ≤ m ≤ k`. -/
theorem expectedRecoveryTime_of_isSystematic_of_isMDS
    (G : Matrix (Fin k) (Fin n) F) (hsys : IsSystematic G) (hmds : TauCeti.IsMDS G.generatedBy)
    {I : Finset (Fin k)} {m : ℕ} (hI : I.card = m) (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    expectedRecoveryTime G I = mdsExpectedValue n k m := by
  have hIne : I.Nonempty := Finset.card_pos.mp (hI ▸ hm1)
  have hk1 : 1 ≤ k := hm1.trans hmk; have hkn : k ≤ n := hsys.le
  rw [expectedRecoveryTime_eq G hsys.rank_eq I hIne, ← Finset.sum_Ico_consecutive _ hk1 hkn]
  have htail : ∑ s ∈ Finset.Ico k n, (alphaCount G I s : ℝ) / ((n - 1).choose s : ℝ) =
      (n : ℝ) * (harmonic (n - k) : ℝ) := by
    rw [Finset.sum_congr rfl (fun s hs ↦ by
      rw [alphaCount_of_isSystematic_of_isMDS_ge G hsys hmds I (Finset.mem_Ico.mp hs).1]),
      sum_Ico_choose_div_choose_pred_eq hkn]
  have hhead : ∑ s ∈ Finset.Ico 1 k, (alphaCount G I s : ℝ) / ((n - 1).choose s : ℝ) =
      ∑ s ∈ Finset.Ico 1 k, ((s : ℝ) / ((n - s : ℕ) : ℝ)) *
        (((s - 1).choose (m - 1) : ℝ) / ((n - 1).choose (m - 1) : ℝ)) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_; have hs' := Finset.mem_Ico.mp hs
    rcases lt_or_ge s m with hsm | hms
    · rw [alphaCount_of_isSystematic_of_isMDS_lt G hI hsm,
        Nat.choose_eq_zero_of_lt (by omega : s - 1 < m - 1), Nat.cast_zero, zero_div, zero_div,
        mul_zero]
    · rw [alphaCount_of_isSystematic_of_isMDS_between G hsys hmds hI hms hs'.2]
      have hid_nat : (n - m).choose (s - m) * (n - s) * (n - 1).choose (m - 1) =
          s * (s - 1).choose (m - 1) * (n - 1).choose s := by
        have h1 := Nat.add_one_mul_choose_eq (s - 1) (m - 1)
        rw [show (s - 1) + 1 = s by omega, show (m - 1) + 1 = m by omega, mul_comm] at h1
        have h2 := Nat.choose_mul_succ_eq (n - 1) s; rw [show (n - 1) + 1 = n by omega] at h2
        have h3 : n.choose s * s.choose m = n.choose m * (n - m).choose (s - m) :=
          Nat.choose_mul (by omega)
        have h4 := Nat.add_one_mul_choose_eq (n - 1) (m - 1)
        rw [show (n - 1) + 1 = n by omega, show (m - 1) + 1 = m by omega, mul_comm] at h4
        refine Nat.mul_left_cancel (by omega : 0 < n) ?_
        calc n * ((n - m).choose (s - m) * (n - s) * (n - 1).choose (m - 1))
            = (n - m).choose (s - m) * (n - s) * ((n - 1).choose (m - 1) * n) := by ring
          _ = (n - m).choose (s - m) * (n - s) * (n.choose m * m) := by rw [h4]
          _ = m * ((n - s) * (n.choose m * (n - m).choose (s - m))) := by ring
          _ = m * ((n.choose s * (n - s)) * s.choose m) := by rw [← h3]; ring
          _ = n * ((s.choose m * m) * (n - 1).choose s) := by rw [← h2]; ring
          _ = n * (s * (s - 1).choose (m - 1) * (n - 1).choose s) := by rw [← h1]; ring
      have hidR : ((n - m).choose (s - m) : ℝ) * ((n - s : ℕ) : ℝ) *
          ((n - 1).choose (m - 1) : ℝ) =
          (s : ℝ) * ((s - 1).choose (m - 1) : ℝ) * ((n - 1).choose s : ℝ) := by
        exact_mod_cast hid_nat
      rw [div_mul_div_comm, div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
        (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
          (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'))]
      linear_combination hidR
  have hdiff : (n : ℝ) * (harmonic n : ℝ) - (n : ℝ) * (harmonic (n - k) : ℝ) =
      (k : ℝ) + ∑ s ∈ Finset.Ico 1 k, (s : ℝ) / ((n - s : ℕ) : ℝ) := by
    rw [← mul_sub, harmonic_sub_harmonic_eq_add_Ico hk1 hkn]
  rw [htail, hhead, sub_add_eq_sub_sub, sub_right_comm, hdiff, mdsExpectedValue_def,
    add_sub_assoc, ← Finset.sum_sub_distrib]
  exact congrArg ((k : ℝ) + ·) (Finset.sum_congr rfl fun s _ ↦ by ring)

/-- Worst-case expected recovery time for a systematic MDS generator matrix:
`T_max^{(m)}(G) = M_{n, k}(m)` for `1 ≤ m ≤ k`. -/
theorem maxExpectedRecoveryTime_of_isSystematic_of_isMDS
    (G : Matrix (Fin k) (Fin n) F) (hsys : IsSystematic G) (hmds : TauCeti.IsMDS G.generatedBy)
    {m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    maxExpectedRecoveryTime G m = mdsExpectedValue n k m := by
  obtain ⟨I₀, hI₀⟩ := Finset.card_pos.mp (by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; exact Nat.choose_pos hmk :
    0 < ((Finset.univ : Finset (Fin k)).powersetCard m).card)
  have hI₀_card : I₀.card = m := (Finset.mem_powersetCard.mp hI₀).2
  refine le_antisymm (maxExpectedRecoveryTime_le G hmk fun I hI ↦
    (expectedRecoveryTime_of_isSystematic_of_isMDS G hsys hmds hI hm1 hmk).le) ?_
  rw [← expectedRecoveryTime_of_isSystematic_of_isMDS G hsys hmds hI₀_card hm1 hmk]
  exact expectedRecoveryTime_le_maxExpectedRecoveryTime G hI₀_card

/-- Average expected recovery time for a systematic MDS generator matrix:
`T_avg^{(m)}(G) = M_{n, k}(m)` for `1 ≤ m ≤ k`. -/
theorem avgExpectedRecoveryTime_of_isSystematic_of_isMDS
    (G : Matrix (Fin k) (Fin n) F) (hsys : IsSystematic G) (hmds : TauCeti.IsMDS G.generatedBy)
    {m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    avgExpectedRecoveryTime G m = mdsExpectedValue n k m := by
  rw [avgExpectedRecoveryTime_def, Finset.sum_congr rfl (fun I hI ↦
      expectedRecoveryTime_of_isSystematic_of_isMDS G hsys hmds
        (Finset.mem_powersetCard.mp hI).2 hm1 hmk),
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos hmk).ne')]

end SystematicMDSMatrix

/-- If a systematic `[n, k]` MDS matrix over `F` exists, then
`T_F^{max}(n, k, m) ≤ M_{n, k}(m)`. -/
theorem extremalMaxRecoveryTime_le_mdsExpectedValue
    (F : Type*) [Field F] [DecidableEq F] {n k m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (hex : ∃ G : Matrix (Fin k) (Fin n) F, IsSystematic G ∧ TauCeti.IsMDS G.generatedBy) :
    extremalMaxRecoveryTime F n k m ≤ mdsExpectedValue n k m := by
  obtain ⟨G, hsys, hmds⟩ := hex
  exact (extremalMaxRecoveryTime_le G hsys.rank_eq m).trans_eq
    (maxExpectedRecoveryTime_of_isSystematic_of_isMDS G hsys hmds hm1 hmk)

/-- Difference formula for `mdsExpectedValue` in `m` (`1 ≤ m < k ≤ n`):
`M_{n, k}(m + 1) - M_{n, k}(m) =
(n - m)⁻¹ * ∑ s ∈ Ico 1 k, s * choose (s - 1) (m - 1) / choose (n - 1) (m - 1)`. -/
theorem mdsExpectedValue_succ_sub {n k m : ℕ} (hm1 : 1 ≤ m) (hmk : m < k) (hkn : k ≤ n) :
    mdsExpectedValue n k (m + 1) - mdsExpectedValue n k m =
      ((n - m : ℕ) : ℝ)⁻¹ * ∑ s ∈ Finset.Ico 1 k,
        (s : ℝ) * (((s - 1).choose (m - 1) : ℝ) / ((n - 1).choose (m - 1) : ℝ)) := by
  rw [mdsExpectedValue_def, mdsExpectedValue_def, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs' := Finset.mem_Ico.mp hs; rw [show (m + 1) - 1 = m by omega]
  rcases lt_or_ge s m with hsm | hms
  · rw [Nat.choose_eq_zero_of_lt (by omega : s - 1 < m - 1),
      Nat.choose_eq_zero_of_lt (by omega : s - 1 < m)]; simp
  · have hn_cho : (n - 1).choose m * m = (n - 1).choose (m - 1) * (n - m) := by
      have h1 := Nat.choose_succ_right_eq (n - 1) (m - 1)
      rwa [show (m - 1) + 1 = m by omega, show (n - 1) - (m - 1) = n - m by omega] at h1
    have hs_cho : (s - 1).choose m * m = (s - 1).choose (m - 1) * (s - m) := by
      have h1 := Nat.choose_succ_right_eq (s - 1) (m - 1)
      rwa [show (m - 1) + 1 = m by omega, show (s - 1) - (m - 1) = s - m by omega] at h1
    have hn_choR : ((n - 1).choose m : ℝ) * (m : ℝ) =
        ((n - 1).choose (m - 1) : ℝ) * ((n - m : ℕ) : ℝ) := by exact_mod_cast hn_cho
    have hs_choR : ((s - 1).choose m : ℝ) * (m : ℝ) =
        ((s - 1).choose (m - 1) : ℝ) * ((s - m : ℕ) : ℝ) := by exact_mod_cast hs_cho
    have hnm0 : ((n - m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hns0 : ((n - s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnc1 : ((n - 1).choose (m - 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hquot : ((s - 1).choose m : ℝ) / ((n - 1).choose m : ℝ) =
        (((s - m : ℕ) : ℝ) / ((n - m : ℕ) : ℝ)) *
          (((s - 1).choose (m - 1) : ℝ) / ((n - 1).choose (m - 1) : ℝ)) := by
      rw [div_mul_div_comm, div_eq_div_iff
        (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne') (mul_ne_zero hnm0 hnc1)]
      calc ((s - 1).choose m : ℝ) * (((n - m : ℕ) : ℝ) * ((n - 1).choose (m - 1) : ℝ))
          = ((s - 1).choose m : ℝ) * (((n - 1).choose m : ℝ) * (m : ℝ)) := by
              rw [mul_comm ((n - m : ℕ) : ℝ), ← hn_choR]
        _ = (((s - 1).choose m : ℝ) * (m : ℝ)) * ((n - 1).choose m : ℝ) := by ring
        _ = ((s - m : ℕ) : ℝ) * ((s - 1).choose (m - 1) : ℝ) *
              ((n - 1).choose m : ℝ) := by rw [hs_choR]; ring
    have hsub_eq : ((n - m : ℕ) : ℝ) - ((s - m : ℕ) : ℝ) = ((n - s : ℕ) : ℝ) := by
      have hR : ((n - s : ℕ) : ℝ) + ((s - m : ℕ) : ℝ) = ((n - m : ℕ) : ℝ) := by
        exact_mod_cast (by omega : (n - s) + (s - m) = n - m)
      linarith
    have h1 : (1 : ℝ) - ((s - m : ℕ) : ℝ) / ((n - m : ℕ) : ℝ) =
        ((n - s : ℕ) : ℝ) / ((n - m : ℕ) : ℝ) := by rw [← hsub_eq]; field_simp
    rw [hquot, show ((s : ℝ) / ((n - s : ℕ) : ℝ)) * (1 - (((s - m : ℕ) : ℝ) / ((n - m : ℕ) : ℝ)) *
          (((s - 1).choose (m - 1) : ℝ) / ((n - 1).choose (m - 1) : ℝ))) -
        ((s : ℝ) / ((n - s : ℕ) : ℝ)) *
          (1 - ((s - 1).choose (m - 1) : ℝ) / ((n - 1).choose (m - 1) : ℝ)) =
        ((s : ℝ) / ((n - s : ℕ) : ℝ)) * (1 - ((s - m : ℕ) : ℝ) / ((n - m : ℕ) : ℝ)) *
          (((s - 1).choose (m - 1) : ℝ) / ((n - 1).choose (m - 1) : ℝ)) from by ring, h1]
    field_simp

/-- Strict monotonicity of `mdsExpectedValue` in `m` for `1 ≤ m < k ≤ n`. -/
theorem mdsExpectedValue_strictMono {n k m : ℕ} (hm1 : 1 ≤ m) (hmk : m < k) (hkn : k ≤ n) :
    mdsExpectedValue n k m < mdsExpectedValue n k (m + 1) := by
  rw [← sub_pos, mdsExpectedValue_succ_sub hm1 hmk hkn]
  refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))
    (Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨m, Finset.mem_Ico.mpr ⟨hm1, hmk⟩, by
      rw [Nat.choose_self, Nat.cast_one]; exact mul_pos (Nat.cast_pos.mpr hm1)
        (div_pos one_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))))⟩)

private lemma mdsExpectedValue_lt_of_lt {n k m₁ m₂ : ℕ}
    (hm1 : 1 ≤ m₁) (hm12 : m₁ < m₂) (hm2k : m₂ ≤ k) (hkn : k ≤ n) :
    mdsExpectedValue n k m₁ < mdsExpectedValue n k m₂ := by
  induction m₂, hm12 using Nat.le_induction with
  | base => exact mdsExpectedValue_strictMono hm1 hm2k hkn
  | succ m₂ hm12 ih => exact (ih (by omega)).trans (mdsExpectedValue_strictMono (by omega) hm2k hkn)

/-- Singleton endpoint of `mdsExpectedValue`: `M_{n, k}(1) = k`. -/
theorem mdsExpectedValue_one (n k : ℕ) :
    mdsExpectedValue n k 1 = (k : ℝ) := by
  rw [mdsExpectedValue_def, Finset.sum_eq_zero (fun _ _ ↦ by simp), add_zero]

/-- Full-recovery endpoint of `mdsExpectedValue`: for `1 ≤ k ≤ n`,
`M_{n, k}(k) = n * (H_n - H_{n - k})`. -/
theorem mdsExpectedValue_self {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    mdsExpectedValue n k k = (n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - k) : ℝ)) := by
  rw [mdsExpectedValue_def, harmonic_sub_harmonic_eq_add_Ico hk1 hkn]
  exact congrArg ((k : ℝ) + ·) (Finset.sum_congr rfl fun s hs ↦ by
    rw [Nat.choose_eq_zero_of_lt (by have := Finset.mem_Ico.mp hs; omega : s - 1 < k - 1),
      Nat.cast_zero, zero_div, sub_zero, mul_one])

/-- Strict interpolation bounds for intermediate `1 < m < k` on systematic MDS encoders:
`k < 𝔼[τ_I(G)] < n * (H_n - H_{n - k})`. -/
theorem expectedRecoveryTime_of_isSystematic_of_isMDS_strict_between
    {F : Type*} [Field F] [DecidableEq F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (hsys : IsSystematic G) (hmds : TauCeti.IsMDS G.generatedBy)
    {I : Finset (Fin k)} {m : ℕ} (hI : I.card = m) (hm1 : 1 < m) (hmk : m < k) :
    (k : ℝ) < expectedRecoveryTime G I ∧
      expectedRecoveryTime G I < (n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - k) : ℝ)) := by
  have hk1 : 1 ≤ k := by omega
  rw [expectedRecoveryTime_of_isSystematic_of_isMDS G hsys hmds hI (by omega) (by omega),
    ← mdsExpectedValue_one n k, ← mdsExpectedValue_self hk1 hsys.le]
  exact ⟨mdsExpectedValue_lt_of_lt le_rfl hm1 hmk.le hsys.le,
    mdsExpectedValue_lt_of_lt (by omega) hmk le_rfl hsys.le⟩

private lemma tendsto_finset_sum_aux {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (s : Finset ι) (f : ι → ℕ → α) (a : ι → α)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Asymptotic limit of `mdsExpectedValue n k m` as `n → ∞` for fixed `1 ≤ m ≤ k`:
`lim_{n → ∞} M_{n, k}(m) = k`. -/
theorem tendsto_mdsExpectedValue_atTop {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    Filter.Tendsto (fun n ↦ mdsExpectedValue n k m) Filter.atTop (nhds (k : ℝ)) := by
  have hle_ev : ∀ᶠ n : ℕ in Filter.atTop, (k : ℝ) ≤ mdsExpectedValue n k m ∧
      mdsExpectedValue n k m ≤ (k : ℝ) + ∑ s ∈ Finset.Ico 1 k, (s : ℝ) / ((n - s : ℕ) : ℝ) := by
    rw [Filter.eventually_atTop]; refine ⟨k, fun n hkn ↦ ?_⟩; rw [mdsExpectedValue_def]
    refine ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun s hs ↦ ?_),
      add_le_add_right (Finset.sum_le_sum fun s _ ↦
        mul_le_of_le_one_right (by positivity) (sub_le_self 1 (by positivity))) (k : ℝ)⟩
    have hs' := Finset.mem_Ico.mp hs; exact mul_nonneg (by positivity) (sub_nonneg.mpr
      ((div_le_one (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))).mpr
        (by exact_mod_cast Nat.choose_le_choose (m - 1) (by omega : s - 1 ≤ n - 1))))
  have hupper : Filter.Tendsto
      (fun n : ℕ ↦ (k : ℝ) + ∑ s ∈ Finset.Ico 1 k, (s : ℝ) / ((n - s : ℕ) : ℝ))
      Filter.atTop (nhds (k : ℝ)) := by
    have hsum_tend : Filter.Tendsto
        (fun n : ℕ ↦ ∑ s ∈ Finset.Ico 1 k, (s : ℝ) / ((n - s : ℕ) : ℝ))
        Filter.atTop (nhds (∑ _s ∈ Finset.Ico 1 k, (0 : ℝ))) :=
      tendsto_finset_sum_aux _ _ _ fun s _ ↦ tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_atTop.mpr fun b ↦
          let ⟨N, hN⟩ := exists_nat_ge b
          ⟨N + s, fun n hn ↦ hN.trans (by exact_mod_cast (by omega : N ≤ n - s))⟩)
    simpa using tendsto_const_nhds.add hsum_tend
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (hle_ev.mono fun _ h ↦ h.1) (hle_ev.mono fun _ h ↦ h.2)

/-- Closed form for `mdsExpectedValue n 3 2` (`3 ≤ n`): `3 + 3 / (n - 1)`. -/
theorem mdsExpectedValue_three_two {n : ℕ} (hn : 3 ≤ n) :
    mdsExpectedValue n 3 2 = 3 + 3 / ((n : ℝ) - 1) := by
  rw [mdsExpectedValue_def, show Finset.Ico 1 3 = {1, 2} from by ext x; simp; omega,
    Finset.sum_pair (by decide)]
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have h0 : ((0 : ℕ).choose 1 : ℝ) = 0 := by simp
  have hcho1 : ((n - 1).choose 1 : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.choose_one_right, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  simp only [Nat.cast_ofNat, Nat.sub_self, Nat.cast_one, Nat.choose_self]
  rw [h0, hcho1, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)]
  push_cast
  field_simp
  ring

/-- Closed form for `mdsExpectedValue n 3 3` (`3 ≤ n`): `3 + 1 / (n - 1) + 2 / (n - 2)`. -/
theorem mdsExpectedValue_three_three {n : ℕ} (hn : 3 ≤ n) :
    mdsExpectedValue n 3 3 = 3 + 1 / ((n : ℝ) - 1) + 2 / ((n : ℝ) - 2) := by
  rw [mdsExpectedValue_def, show Finset.Ico 1 3 = {1, 2} from by ext x; simp; omega,
    Finset.sum_pair (by decide)]
  simp only [Nat.cast_ofNat, Nat.sub_self, Nat.choose_eq_zero_of_lt (by omega : 0 < 2),
    Nat.choose_eq_zero_of_lt (by omega : 1 < 2), Nat.cast_zero, zero_div, sub_zero, mul_one]
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)]
  push_cast
  ring

/-- Dimension-three formula (`|I| = 2`) for systematic MDS encoders:
`𝔼[τ_I(G)] = 3 + 3 / (n - 1)`. -/
theorem expectedRecoveryTime_of_isSystematic_of_isMDS_three_two
    {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (G : Matrix (Fin 3) (Fin n) F) (hsys : IsSystematic G) (hmds : TauCeti.IsMDS G.generatedBy)
    {I : Finset (Fin 3)} (hI : I.card = 2) :
    expectedRecoveryTime G I = 3 + 3 / ((n : ℝ) - 1) := by
  rw [expectedRecoveryTime_of_isSystematic_of_isMDS G hsys hmds hI (by omega) (by omega),
    mdsExpectedValue_three_two hsys.le]

/-- Dimension-three formula (`|I| = 3`) for systematic MDS encoders:
`𝔼[τ_I(G)] = 3 + 1 / (n - 1) + 2 / (n - 2)`. -/
theorem expectedRecoveryTime_of_isSystematic_of_isMDS_three_three
    {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (G : Matrix (Fin 3) (Fin n) F) (hsys : IsSystematic G) (hmds : TauCeti.IsMDS G.generatedBy)
    {I : Finset (Fin 3)} (hI : I.card = 3) :
    expectedRecoveryTime G I = 3 + 1 / ((n : ℝ) - 1) + 2 / ((n : ℝ) - 2) := by
  rw [expectedRecoveryTime_of_isSystematic_of_isMDS G hsys hmds hI (by omega) (by omega),
    mdsExpectedValue_three_three hsys.le]

/-! ### Nontrivial Systematic MDS Witness over `𝔽_5` -/

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Concrete `[5, 3, 3]_5` systematic MDS generator matrix `(I_3 | A)` over `ZMod 5`. -/
def systematicMDSWitnessMatrix : Matrix (Fin 3) (Fin 5) (ZMod 5) :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 1 | 0, 4 => 1
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0 | 1, 3 => 1 | 1, 4 => 2
    | _, 0 => 0 | _, 1 => 0 | _, 2 => 1 | _, 3 => 1 | _, _ => 3

private def systematicMDSWitnessParityCheck : Matrix (Fin 2) (Fin 5) (ZMod 5) :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 4 | 0, 1 => 4 | 0, 2 => 4 | 0, 3 => 1 | 0, _ => 0
    | _, 0 => 4 | _, 1 => 3 | _, 2 => 2 | _, 3 => 0 | _, _ => 1

/-- `systematicMDSWitnessMatrix` is systematic (`k = 3 ≤ 5`). -/
theorem isSystematic_systematicMDSWitnessMatrix : IsSystematic systematicMDSWitnessMatrix :=
  ⟨by omega, by decide⟩

/-- The code generated by `systematicMDSWitnessMatrix` is Maximum Distance Separable
(`[5, 3, 3]_5`). -/
theorem isMDS_systematicMDSWitnessMatrix :
    TauCeti.IsMDS systematicMDSWitnessMatrix.generatedBy := by
  have hdim : Module.finrank (ZMod 5) systematicMDSWitnessMatrix.generatedBy = 3 := by
    rw [Matrix.finrank_generatedBy, isSystematic_systematicMDSWitnessMatrix.rank_eq]
  have hne : systematicMDSWitnessMatrix.generatedBy ≠ ⊥ := fun h ↦ by
    rw [h, finrank_bot] at hdim; omega
  have hPCM : systematicMDSWitnessMatrix.generatedBy.IsParityCheckMatrix
      systematicMDSWitnessParityCheck := by
    rw [TauCeti.LinearCode.isParityCheckMatrix_def]
    refine le_antisymm (fun x hx ↦ ?_) (Matrix.generatedBy_le_checkedBy_iff.mpr (by decide))
    rw [Matrix.mem_checkedBy_iff] at hx; rw [Matrix.mem_generatedBy_iff]
    refine ⟨fun i ↦ x (Fin.castLE (by omega) i), ?_⟩
    have h5 : (5 : ZMod 5) = 0 := rfl
    have hx3 : x 3 = x 0 + x 1 + x 2 := by
      have h0 : 4 * x 0 + 4 * x 1 + 4 * x 2 + x 3 = 0 := by
        simpa [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_five,
          systematicMDSWitnessParityCheck] using congrFun hx 0
      linear_combination h0 - h5 * (x 0 + x 1 + x 2)
    have hx4 : x 4 = x 0 + 2 * x 1 + 3 * x 2 := by
      have h1 : 4 * x 0 + 3 * x 1 + 2 * x 2 + x 4 = 0 := by
        simpa [Matrix.mulVec_apply, dotProduct, Fin.sum_univ_five,
          systematicMDSWitnessParityCheck] using congrFun hx 1
      linear_combination h1 - h5 * (x 0 + x 1 + x 2)
    ext j; fin_cases j <;>
      simp [Matrix.vecMul_apply, dotProduct, Fin.sum_univ_three, systematicMDSWitnessMatrix,
        hx3, hx4]
    ring
  have hd_le := TauCeti.finrank_add_hammingMinDist_le_card_add_one hne
  have hd3 : 3 ≤ (systematicMDSWitnessMatrix.generatedBy : Set (Fin 5 → ZMod 5)).hammingMinDist :=
    (TauCeti.LinearCode.three_le_hammingMinDist_iff_col_ne_zero_and_not_smul hne hPCM).mpr
      ⟨by decide, by decide⟩
  rw [TauCeti.isMDS_iff_of_ne_bot hne]; rw [hdim, Fintype.card_fin] at hd_le ⊢; omega

/-- Non-vacuity witness: there exists a systematic `[5, 3, 3]_5` MDS generator matrix over `ZMod 5`
with `T_max^{(2)}(G) = 15 / 4` and `T_max^{(3)}(G) = 47 / 12`. -/
theorem exists_isSystematic_and_isMDS_three_five :
    ∃ G : Matrix (Fin 3) (Fin 5) (ZMod 5), IsSystematic G ∧ TauCeti.IsMDS G.generatedBy ∧
        maxExpectedRecoveryTime G 2 = 15 / 4 ∧ maxExpectedRecoveryTime G 3 = 47 / 12 := by
  refine ⟨systematicMDSWitnessMatrix, isSystematic_systematicMDSWitnessMatrix,
    isMDS_systematicMDSWitnessMatrix, ?_, ?_⟩
  · rw [maxExpectedRecoveryTime_of_isSystematic_of_isMDS systematicMDSWitnessMatrix
      isSystematic_systematicMDSWitnessMatrix isMDS_systematicMDSWitnessMatrix
      (by omega) (by omega), mdsExpectedValue_three_two (by omega)]; norm_num
  · rw [maxExpectedRecoveryTime_of_isSystematic_of_isMDS systematicMDSWitnessMatrix
      isSystematic_systematicMDSWitnessMatrix isMDS_systematicMDSWitnessMatrix
      (by omega) (by omega), mdsExpectedValue_three_three (by omega)]; norm_num

end SystematicMDSEncoders

end Papers.arxiv_2608_20152
