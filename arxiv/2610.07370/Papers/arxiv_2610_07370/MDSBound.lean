module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roee Gross, Yitzchak Grunbaum, Matteo
   Bertuzzo, Eitan Yaakobi, Alberto Ravagnani, "Optimal Codes for the Coverage Depth Problem and
   the Performance of Random Codes", arXiv:2610.07370 (v1), https://arxiv.org/abs/2610.07370.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ExtendedReedSolomon
public import PaperLib.InformationTheory.Coding.MDSConjecture
public import PaperLib.InformationTheory.Coding.SingletonBound
public import Papers.arxiv_2610_07370.CodeDefs
public import Papers.arxiv_2610_07370.SubsetCoverage

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.Reindex

/-!
# MDS Lower Bound on Coverage Depth and Optimal Parameter Regimes

Formalizes the MDS lower bound on code and matrix coverage depth, the equality characterization
showing that the lower bound is attained if and only if the code is Maximum Distance Separable
(`TauCeti.IsMDS`), the unconditional MDS optimality in the `q ≥ n - 1` regime via extended
Reed–Solomon codes, and strict suboptimality beyond the MDS conjecture threshold under
`InformationTheory.MDSConjecture`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_07370

open scoped BigOperators
open Finset Matrix TauCeti

section HarmonicHelpers

/-- Expresses `n * (H_n - H_{n - k})` as the prefix sum `∑_{s=0}^{k-1} n / (n - s)`
for `k ≤ n`. -/
theorem mul_harmonic_sub_eq_sum_range {n k : ℕ} (hk : k ≤ n) :
    (n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - k) : ℝ)) =
      ∑ s ∈ Finset.range k, (n : ℝ) / ((n - s : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkn : k ≤ n := Nat.le_of_succ_le hk
    rw [Finset.sum_range_succ, ← ih hkn]
    have hsub : n - k = (n - (k + 1)) + 1 := by omega
    have hharm : (harmonic (n - k) : ℝ) =
        (harmonic (n - (k + 1)) : ℝ) + ((n - k : ℕ) : ℝ)⁻¹ := by
      rw [hsub, harmonic_succ]
      push_cast
      have hpos : ((n - (k + 1) : ℕ) : ℝ) + 1 = ((n - k : ℕ) : ℝ) := by
        exact_mod_cast hsub.symm
      rw [hpos]
    rw [hharm, div_eq_mul_inv]
    ring

/-- Binomial ratio identity `n / (n - s) = C(n, s) / C(n - 1, s)` for `s < n`. -/
theorem nat_div_sub_eq_choose_div {n s : ℕ} (hs : s < n) :
    (n : ℝ) / ((n - s : ℕ) : ℝ) = ((n.choose s : ℕ) : ℝ) / (((n - 1).choose s : ℕ) : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ n)
  have hnat : (m + 1) * m.choose s = (m + 1 - s) * (m + 1).choose s := by
    have h := Nat.add_one_mul_choose_eq m (m - s)
    rw [show m - s + 1 = m + 1 - s by omega, Nat.choose_symm (by omega : s ≤ m),
      Nat.choose_symm (by omega : s ≤ m + 1)] at h
    linarith
  have hreal : ((m + 1 : ℕ) : ℝ) * ((m.choose s : ℕ) : ℝ) =
      ((m + 1 - s : ℕ) : ℝ) * (((m + 1).choose s : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hd1 : ((m + 1 - s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd2 : ((m.choose s : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : s ≤ m)).ne'
  rw [Nat.add_sub_cancel, div_eq_div_iff hd1 hd2]
  linarith

/-- Binomial-sum identity `n * (H_n - H_{n - k}) = ∑_{s=0}^{k-1} C(n, s) / C(n - 1, s)`
for `k ≤ n`. -/
theorem mul_harmonic_sub_eq_sum_choose {n k : ℕ} (hk : k ≤ n) :
    (n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - k) : ℝ)) =
      ∑ s ∈ Finset.range k, ((n.choose s : ℕ) : ℝ) / (((n - 1).choose s : ℕ) : ℝ) := by
  rw [mul_harmonic_sub_eq_sum_range hk]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  exact nat_div_sub_eq_choose_div (lt_of_lt_of_le (Finset.mem_range.mp hs) hk)

end HarmonicHelpers

section MDSBound

private lemma colProbDist_eq_uniform_map {F ρ ι : Type*} [Fintype ι] [Nonempty ι]
    (G : Matrix ρ ι F) :
    colProbDist G = (PMF.uniformFintype ι).map G.col := by
  rw [colProbDist_def, PMF.uniformFintype_def]

private lemma matrixCoverageDepth_eq_subsetExpectedTime_aux {F ρ ι : Type*} [Field F]
    [Fintype ι] [Nonempty ι] [Nontrivial (ρ → F)] (G : Matrix ρ ι F) :
    matrixCoverageDepth G =
      subsetExpectedTime (fun S : Finset ι ↦ Submodule.span F (G.col '' (S : Set ι)) = ⊤) ∅ := by
  rw [matrixCoverageDepth_def, colProbDist_eq_uniform_map]
  exact coverageDepth_map_col_eq_subsetExpectedTime G

private lemma rank_le_cols {F : Type*} [Field F] {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) :
    G.rank ≤ n := by
  rw [← Matrix.finrank_generatedBy]
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
    Submodule.finrank_le G.generatedBy

private lemma span_col_image_ne_top_of_card_lt {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) {S : Finset (Fin n)} (hS : S.card < k) :
    Submodule.span F (G.col '' (S : Set (Fin n))) ≠ ⊤ := by
  intro htop
  have himg : G.col '' (S : Set (Fin n)) = Set.range fun i : S ↦ G.col i := by
    ext x
    simp
  have hle : Module.finrank F (Submodule.span F (G.col '' (S : Set (Fin n)))) ≤ S.card := by
    rw [himg]
    simpa only [Set.finrank, Fintype.card_coe] using
      finrank_range_le_card (R := F) (fun i : S ↦ G.col i)
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle
  omega

/-- Splits `matrixCoverageDepth G` for a full-row-rank `k × n` matrix `G` (`1 ≤ k`) into the
harmonic lower bound `n * (H_n - H_{n - k})` plus a nonnegative sum over subset sizes
`s ∈ [k, n)` that fail to span `F^k`. -/
theorem matrixCoverageDepth_eq_harmonic_add_sum_Ico {F : Type*} [Field F] {k n : ℕ}
    [Nonempty (Fin n)] (hk1 : 1 ≤ k) {G : Matrix (Fin k) (Fin n) F} (hrank : G.rank = k)
    [DecidablePred fun S : Finset (Fin n) ↦ Submodule.span F (G.col '' (S : Set (Fin n))) = ⊤] :
    matrixCoverageDepth G =
      (n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - k) : ℝ)) +
        ∑ s ∈ Finset.Ico k n,
          ((Finset.univ.filter fun S : Finset (Fin n) ↦
            S.card = s ∧ Submodule.span F (G.col '' (S : Set (Fin n))) ≠ ⊤).card : ℝ) /
            (((n - 1).choose s : ℕ) : ℝ) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk1⟩⟩
  have hkn : k ≤ n := hrank ▸ rank_le_cols G
  let P : Finset (Fin n) → Prop := fun S ↦ Submodule.span F (G.col '' (S : Set (Fin n))) = ⊤
  have huniv : P Finset.univ := by
    dsimp only [P]
    rw [Finset.coe_univ, Set.image_univ]
    apply Submodule.eq_top_of_finrank_eq
    rw [← G.rank_eq_finrank_span_cols, hrank, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  have hmono : ∀ ⦃A B : Finset (Fin n)⦄, A ⊆ B → P A → P B := fun A B hAB hA ↦
    top_unique (hA ▸ Submodule.span_mono (Set.image_mono hAB))
  rw [matrixCoverageDepth_eq_subsetExpectedTime_aux G,
    subsetExpectedTime_empty_eq_sum_range huniv hmono]
  simp only [Fintype.card_fin]
  rw [← Finset.sum_range_add_sum_Ico _ hkn]
  congr 1
  rw [mul_harmonic_sub_eq_sum_choose hkn]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsk : s < k := Finset.mem_range.mp hs
  have hflt : (Finset.univ.filter fun T : Finset (Fin n) ↦ T.card = s ∧ ¬ P T) =
      Finset.univ.filter fun T : Finset (Fin n) ↦ T.card = s := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
    intro hT
    exact span_col_image_ne_top_of_card_lt G (hT ▸ hsk)
  rw [hflt]
  simp

/-- Lower bound on `matrixCoverageDepth G` for any full-row-rank `k × n` matrix `G`. -/
theorem mds_bound_le_matrix {F : Type*} [Field F] {k n : ℕ} [Nonempty (Fin n)]
    {G : Matrix (Fin k) (Fin n) F} (hrank : G.rank = k) :
    (n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - k) : ℝ)) ≤ matrixCoverageDepth G := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp only [Nat.sub_zero, sub_self, mul_zero]
    rw [matrixCoverageDepth_def, coverageDepth_def]
    exact ENNReal.toReal_nonneg
  · classical
    rw [matrixCoverageDepth_eq_harmonic_add_sum_Ico hk1 hrank]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun s _ ↦
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- MDS lower bound on code coverage depth: for every linear code `C ≤ Fin n → F` of dimension
`k = Module.finrank F C`, `n * (H_n - H_{n - k}) ≤ codeCoverageDepth C`. -/
theorem mds_bound_le {F : Type*} [Field F] [Finite F] {n : ℕ} [Nonempty (Fin n)]
    (C : LinearCode F (Fin n)) :
    (n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - Module.finrank F C) : ℝ)) ≤
      codeCoverageDepth C := by
  obtain ⟨G, hG, hli⟩ := C.exists_isGeneratorMatrix
  have hrank : G.rank = Module.finrank F C := by
    simpa only [Fintype.card_fin] using hli.rank_matrix
  rw [codeCoverageDepth_eq_matrixCoverageDepth hG hli]
  exact mds_bound_le_matrix hrank

/-- Sum-range form of the MDS lower bound:
`∑_{i=0}^{k-1} n / (n - i) ≤ codeCoverageDepth C`. -/
theorem sum_range_div_sub_le_codeCoverageDepth {F : Type*} [Field F] [Finite F] {n : ℕ}
    [Nonempty (Fin n)] (C : LinearCode F (Fin n)) :
    ∑ i ∈ Finset.range (Module.finrank F C), (n : ℝ) / ((n - i : ℕ) : ℝ) ≤
      codeCoverageDepth C := by
  have hkn : Module.finrank F C ≤ n := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using Submodule.finrank_le C
  rw [← mul_harmonic_sub_eq_sum_range hkn]
  exact mds_bound_le C

/-- **MDS Bound Equality Characterization**: for a nonzero linear code
`C : LinearCode F (Fin n)` over a finite field `F`, `codeCoverageDepth C = n * (H_n - H_{n - k})`
holds if and only if `C` is Maximum Distance Separable (`TauCeti.IsMDS C`). -/
theorem codeCoverageDepth_eq_harmonic_iff_isMDS {F : Type*} [Field F] [DecidableEq F]
    [Finite F] {n : ℕ} [Nonempty (Fin n)] {C : LinearCode F (Fin n)} (hC : C ≠ ⊥) :
    codeCoverageDepth C =
      (n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - Module.finrank F C) : ℝ)) ↔
      TauCeti.IsMDS C := by
  let k := Module.finrank F C
  have hnt : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC
  have hk1 : 1 ≤ k := Module.finrank_pos
  have hkn : k ≤ n := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using Submodule.finrank_le C
  obtain ⟨G, hG, hli⟩ := C.exists_isGeneratorMatrix
  have hrank : G.rank = k := by
    simpa only [Fintype.card_fin] using hli.rank_matrix
  rw [codeCoverageDepth_eq_matrixCoverageDepth hG hli]
  classical
  rw [matrixCoverageDepth_eq_harmonic_add_sum_Ico hk1 hrank, add_eq_left]
  rcases eq_or_lt_of_le hkn with hkn_eq | hkn_lt
  · have htop : C = ⊤ := Submodule.eq_top_of_finrank_eq
      (by simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using hkn_eq)
    rw [Finset.Ico_eq_empty_of_le hkn_eq.ge, Finset.sum_empty, htop]
    exact iff_of_true rfl TauCeti.isMDS_top
  · have hsum_iff :
        (∑ s ∈ Finset.Ico k n,
          ((Finset.univ.filter fun S : Finset (Fin n) ↦
            S.card = s ∧ Submodule.span F (G.col '' (S : Set (Fin n))) ≠ ⊤).card : ℝ) /
            (((n - 1).choose s : ℕ) : ℝ)) = 0 ↔
          ∀ s ∈ Finset.Ico k n, ∀ S : Finset (Fin n),
            S.card = s → Submodule.span F (G.col '' (S : Set (Fin n))) = ⊤ := by
      rw [Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      refine forall₂_congr fun s hs ↦ ?_
      have hsn : s ≤ n - 1 := by
        have := (Finset.mem_Ico.mp hs).2
        omega
      have hpos : (((n - 1).choose s : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos hsn).ne'
      rw [div_eq_zero_iff, or_iff_left hpos, Nat.cast_eq_zero, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      simp only [Finset.mem_univ, not_and, not_not]
      exact ⟨fun h S hS ↦ h trivial hS, fun h S _ hS ↦ h S hS⟩
    rw [hsum_iff, TauCeti.LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix hC hG hli]
    constructor
    · intro hall t ht
      have hkmem : k ∈ Finset.Ico k n := Finset.mem_Ico.mpr ⟨le_rfl, hkn_lt⟩
      have hS : Submodule.span F (G.col '' ((t.toFinset : Finset (Fin n)) : Set (Fin n))) = ⊤ :=
        hall k hkmem t.toFinset (by rw [← Set.ncard_eq_toFinset_card' t, ht])
      rw [Set.coe_toFinset] at hS
      have himg : G.col '' t = Set.range fun i : t ↦ G.col i := by
        ext x
        simp
      rw [himg] at hS
      have hcard : Fintype.card t = Module.finrank F (Fin k → F) := by
        rw [Set.fintypeCard_eq_ncard, ht, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      exact linearIndependent_of_top_le_span_of_card_eq_finrank hS.ge hcard
    · intro hmds s hs S hS
      have hkS : k ≤ S.card := hS ▸ (Finset.mem_Ico.mp hs).1
      obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hkS
      have hTncard : (T : Set (Fin n)).ncard = k := by
        rw [Set.ncard_coe_finset, hTcard]
      have hliT : LinearIndependent F (fun i : T ↦ G.col i) :=
        (hmds _ hTncard).linearIndependent
      have hcardT : Fintype.card T = Module.finrank F (Fin k → F) := by
        rw [Fintype.card_coe, hTcard, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      have hspT : Submodule.span F (Set.range fun i : T ↦ G.col i) = ⊤ :=
        hliT.span_eq_top_of_card_eq_finrank' hcardT
      have hsub : Set.range (fun i : T ↦ G.col i) ⊆ G.col '' (S : Set (Fin n)) := by
        rintro _ ⟨i, rfl⟩
        exact ⟨i.1, hTS i.2, rfl⟩
      exact top_unique (hspT ▸ Submodule.span_mono hsub)

/-- MDS lower bound on `optCoverageDepth F n k` for all `k ≤ n`. -/
theorem mds_lower_bound_optCoverageDepth {F : Type*} [Field F] [Finite F] {n k : ℕ}
    (hkn : k ≤ n) :
    (n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - k) : ℝ)) ≤ optCoverageDepth F n k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : k = 0 := Nat.le_zero.mp hkn
    subst this
    simp
  · let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine (le_optCoverageDepth_iff hn hkn _).mpr fun C hCk ↦ ?_
    rw [← hCk]
    exact mds_bound_le C

end MDSBound

section OptimalRegimes

/-- When an `[n, k]_q` MDS code exists over a finite field `F`, `optCoverageDepth F n k` attains
the MDS lower bound `n * (H_n - H_{n - k})`. -/
theorem optCoverageDepth_eq_of_exists_isMDS {F : Type*} [Field F] [DecidableEq F] [Finite F]
    {n k : ℕ} (h : ∃ C : LinearCode F (Fin n), Module.finrank F C = k ∧ TauCeti.IsMDS C) :
    optCoverageDepth F n k = (n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - k) : ℝ)) := by
  obtain ⟨C, hCk, hCmds⟩ := h
  have hnt : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hCmds.ne_bot
  have hk1 : 1 ≤ k := hCk ▸ Module.finrank_pos
  have hkn : k ≤ n := hCk ▸ by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using Submodule.finrank_le C
  have hn : 0 < n := lt_of_lt_of_le hk1 hkn
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine le_antisymm ?_ (mds_lower_bound_optCoverageDepth hkn)
  have hCeq : codeCoverageDepth C =
      (n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - k) : ℝ)) := by
    rw [← hCk]
    exact (codeCoverageDepth_eq_harmonic_iff_isMDS hCmds.ne_bot).mpr hCmds
  exact hCeq ▸ optCoverageDepth_le hCk

/-- Whenever `1 ≤ k ≤ n` and `n ≤ Fintype.card F + 1`, reindexing an extended Reed–Solomon code
yields an `[n, k]_q` MDS code over `F`. -/
theorem exists_isMDS_of_le_card_add_one {F : Type*} [Field F] [DecidableEq F] [Fintype F]
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hnq : n ≤ Fintype.card F + 1) :
    ∃ C : LinearCode F (Fin n), Module.finrank F C = k ∧ TauCeti.IsMDS C := by
  have hn1 : 1 ≤ n := hk1.trans hkn
  have hle : n - 1 ≤ Fintype.card F := by omega
  let eF : F ≃ Fin (Fintype.card F) := Fintype.equivFin F
  let α : Fin (n - 1) → F := fun i ↦ eF.symm (Fin.castLE hle i)
  have hα : Function.Injective α := eF.symm.injective.comp (Fin.castLE_injective hle)
  have hk_opt : k ≤ Fintype.card (Fin (n - 1)) + 1 := by
    rw [Fintype.card_fin]
    omega
  let C₀ := TauCeti.extendedReedSolomonCode α k
  have hcard : Fintype.card (Option (Fin (n - 1))) = n := by
    rw [Fintype.card_option, Fintype.card_fin]
    omega
  let e : Fin n ≃ Option (Fin (n - 1)) := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨TauCeti.reindex C₀ e, ?_, ?_⟩
  · rw [TauCeti.finrank_reindex, TauCeti.finrank_extendedReedSolomonCode hα hk_opt]
  · rw [TauCeti.isMDS_reindex_iff]
    exact TauCeti.isMDS_extendedReedSolomonCode hα hk1 hk_opt

/-- Unconditional optimality in the `q ≥ n - 1` regime: whenever `1 ≤ k ≤ n` and
`n - 1 ≤ Fintype.card F`, `optCoverageDepth F n k = n * (H_n - H_{n - k})`. -/
theorem optCoverageDepth_eq_of_card_ge_sub_one {F : Type*} [Field F] [Fintype F] {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hnq : n - 1 ≤ Fintype.card F) :
    optCoverageDepth F n k = (n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - k) : ℝ)) := by
  classical
  have hn1 : 1 ≤ n := hk1.trans hkn
  exact optCoverageDepth_eq_of_exists_isMDS
    (exists_isMDS_of_le_card_add_one hk1 hkn (by omega))

/-- For `1 ≤ k ≤ n`, `optCoverageDepth F n k` attains `n * (H_n - H_{n - k})` if and only if
there exists an `[n, k]_q` MDS code over `F`. -/
theorem optCoverageDepth_eq_iff_exists_isMDS {F : Type*} [Field F] [DecidableEq F] [Finite F]
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    optCoverageDepth F n k = (n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - k) : ℝ)) ↔
      ∃ C : LinearCode F (Fin n), Module.finrank F C = k ∧ TauCeti.IsMDS C := by
  refine ⟨fun heq ↦ ?_, optCoverageDepth_eq_of_exists_isMDS⟩
  have hn : 0 < n := lt_of_lt_of_le hk1 hkn
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨C, hCk, hCopt⟩ := exists_code_eq_optCoverageDepth (F := F) hn hkn
  have hCne : C ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hCk
    omega
  refine ⟨C, hCk, (codeCoverageDepth_eq_harmonic_iff_isMDS hCne).mp ?_⟩
  rw [hCopt, heq, hCk]

/-- Whenever `1 ≤ k ≤ n` and no `[n, k]_q` MDS code exists over `F`, `optCoverageDepth F n k` is
strictly greater than the MDS bound `n * (H_n - H_{n - k})`. -/
theorem lt_optCoverageDepth_of_not_exists_isMDS {F : Type*} [Field F] [DecidableEq F] [Finite F]
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hno : ¬ ∃ C : LinearCode F (Fin n), Module.finrank F C = k ∧ TauCeti.IsMDS C) :
    (n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - k) : ℝ)) < optCoverageDepth F n k :=
  lt_of_le_of_ne (mds_lower_bound_optCoverageDepth hkn)
    (Ne.symm (mt (optCoverageDepth_eq_iff_exists_isMDS hk1 hkn).mp hno))

/-- Conditional on `InformationTheory.MDSConjecture`, for `2 ≤ k ≤ q`, `k ≤ n`, and `q + 2 < n`,
no `[n, k]_q` MDS code exists and `n * (H_n - H_{n - k}) < optCoverageDepth F n k`. -/
theorem lt_optCoverageDepth_of_mdsConjecture {F : Type} [Field F] [Fintype F] {n k : ℕ}
    (hconj : InformationTheory.MDSConjecture) (hk2 : 2 ≤ k) (hkq : k ≤ Fintype.card F)
    (hkn : k ≤ n) (hnq : Fintype.card F + 2 < n) :
    (n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - k) : ℝ)) < optCoverageDepth F n k := by
  classical
  refine lt_optCoverageDepth_of_not_exists_isMDS (by omega) hkn ?_
  rintro ⟨C, hCk, hCmds⟩
  have hle := (hconj.mdsConjectureFor C).card_le_add_two hCmds (hCk ▸ hk2) (hCk ▸ hkq)
  rw [Fintype.card_fin] at hle
  omega

/-- Conditional on `InformationTheory.MDSConjecture`, when `ringChar F ≠ 2`, `2 ≤ k ≤ q`,
`k ≤ n`, and `q + 1 < n`, we have `n * (H_n - H_{n - k}) < optCoverageDepth F n k`. -/
theorem lt_optCoverageDepth_of_mdsConjecture_of_ringChar_ne_two {F : Type} [Field F] [Fintype F]
    {n k : ℕ} (hconj : InformationTheory.MDSConjecture) (hchar : ringChar F ≠ 2)
    (hk2 : 2 ≤ k) (hkq : k ≤ Fintype.card F) (hkn : k ≤ n) (hnq : Fintype.card F + 1 < n) :
    (n : ℝ) * ((harmonic n : ℝ) - (harmonic (n - k) : ℝ)) < optCoverageDepth F n k := by
  classical
  refine lt_optCoverageDepth_of_not_exists_isMDS (by omega) hkn ?_
  rintro ⟨C, hCk, hCmds⟩
  have hle := (hconj.mdsConjectureFor C).card_le_add_one_of_ringChar_ne_two hCmds hchar
    (hCk ▸ hk2) (hCk ▸ hkq)
  rw [Fintype.card_fin] at hle
  omega

end OptimalRegimes

end Papers.arxiv_2610_07370
