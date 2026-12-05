module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Gharahi, Diego Ponterio, "Symmetric
   Grassmann Formulas: Monotone Dimension-Defect Hierarchies", arXiv:2610.06739,
   https://arxiv.org/abs/2610.06739v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06739.DefectHierarchy
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Average-Rank Representation and Dual Dimension-Defect Hierarchy

This module formalizes the second half of Section 4.1 of Gharahi
and Ponterio (`arXiv:2610.06739v1`), proving:

- **Average-rank representation**: the identities $A_k = R_1 + R_{k-1} - R_k = R_1 - \Delta_k$
  for $2 \le k \le n$, the discrete curvature formula $B_k = 2 R_k - R_{k-1} - R_{k+1} =
  \Delta_k - \Delta_{k+1}$ for $2 \le k \le n - 1$, discrete concavity of the average-rank
  profile $(R_k)_{k=0}^n$, the total-defect identity $\mathrm{def}(V_1,\ldots,V_n) = n R_1 - R_n$,
  and the affine formula $R_k = k R_1 - (k - 1)\dim(D)$ under common-core rigidity.
- **Same-defect benchmark arrangements**: explicit evaluation of $(R_k)$, $(A_k)$, and $(B_k)$
  for the two four-subspace arrangements $U$ and $W$ in $\mathbb{F}^3$ having total dimension
  defect $1$ (`profileArrangementU` and `profileArrangementW`).
- **Dual dimension-defect hierarchy**: annihilator bridges identifying $\mathrm{def}^\vee$,
  $A_k^\vee$, and $B_k^\vee$ with the primal invariants of the dual annihilator arrangement
  $(V_1^\circ,\ldots,V_n^\circ)$, yielding the exact graded decomposition
  $\mathrm{def}^\vee = \sum_{k=2}^n A_k^\vee$, monotonicity $A_2^\vee \le \cdots \le A_n^\vee$,
  two-sided bounds $(n - 1) p^\vee \le \mathrm{def}^\vee \le (n - 1) q^\vee$, exact dual gap
  remainder formulas, and the dual common-sum equality characterization.

All results hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_06739.gradedDefect_eq_avgRankProfile`,
  `Papers.arxiv_2610_06739.gradedDefect_eq_sub_avgRankIncrement`,
  `Papers.arxiv_2610_06739.defectGap_eq_avgRankProfile`,
  `Papers.arxiv_2610_06739.defectGap_eq_avgRankIncrement_sub`,
  `Papers.arxiv_2610_06739.avgRankIncrement_anti`,
  `Papers.arxiv_2610_06739.avgRankProfile_concave`: average-rank representation and discrete
  concavity.
- `Papers.arxiv_2610_06739.dimDefect_eq_mul_avgRankProfile_one_sub_last`,
  `Papers.arxiv_2610_06739.avgRankProfile_eq_of_commonCore`: total defect and common-core
  average-rank identities.
- `Papers.arxiv_2610_06739.profileArrangementU`,
  `Papers.arxiv_2610_06739.profileArrangementW`: four-subspace arrangements in $\mathbb{F}^3$
  with identical total defect $1$ and distinct defect profiles.
- `Papers.arxiv_2610_06739.dualDimDefect_eq_sum_dualGradedDefect`,
  `Papers.arxiv_2610_06739.dualGradedDefect_le_succ`,
  `Papers.arxiv_2610_06739.dualGradedDefect_mono`,
  `Papers.arxiv_2610_06739.mul_dualAvgPairwiseCodim_le_dualDimDefect`,
  `Papers.arxiv_2610_06739.dualDimDefect_le_mul_dualAvgAllOthersCodim`,
  `Papers.arxiv_2610_06739.dualDimDefect_eq_lower_dualGap_sum`,
  `Papers.arxiv_2610_06739.dualDimDefect_eq_upper_dualGap_sum`,
  `Papers.arxiv_2610_06739.dualDimDefect_eq_lower_bound_iff`,
  `Papers.arxiv_2610_06739.dualDimDefect_eq_upper_bound_iff`: dual dimension-defect hierarchy,
  endpoint bounds, exact dual gap formulas, and equality characterization.

## Source correspondence

- Source: Masoud Gharahi, Diego Ponterio, *Symmetric Grassmann Formulas: Monotone
  Dimension-Defect Hierarchies*, `arXiv:2610.06739v1`
  (`Sym-Grassmann.tex`, Subsection 4.1 `\label{subsec:refinements}`):
  `\label{def:average-rank}`,
  `\label{dual-equality}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_06739

universe u v

open scoped BigOperators

section AverageRank

variable {𝔽 : Type u} {V : Type v} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]

/-- Evaluation of the first average rank $R_1 = n^{-1} \sum_i \dim(V_i)$. -/
theorem avgRankProfile_one {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    avgRankProfile Vfam 1 =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (Module.finrank 𝔽 ↥(Vfam i) : ℝ) := by
  rw [avgRankProfile_eq, Nat.choose_one_right, Finset.powersetCard_one, Finset.sum_map]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by
    change (Module.finrank 𝔽 ↥(subspaceSum Vfam {i}) : ℝ) = _
    rw [subspaceSum_singleton]

/-- Evaluation of the top average rank $R_n = \dim(\sum_i V_i)$. -/
theorem avgRankProfile_univ {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    avgRankProfile Vfam n = (Module.finrank 𝔽 ↥(⨆ i, Vfam i) : ℝ) := by
  rw [avgRankProfile_eq, Nat.choose_self, Nat.cast_one, inv_one, one_mul,
    show (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} by
      ext S
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ Finset.eq_univ_of_card S (h.trans (Fintype.card_fin n).symm),
        fun h ↦ by simp [h]⟩,
    Finset.sum_singleton, subspaceSum_univ]

/-- The total dimension defect equals $n R_1 - R_n$ whenever $n \ge 1$. -/
theorem dimDefect_eq_mul_avgRankProfile_one_sub_last {n : ℕ} (hn : 1 ≤ n)
    (Vfam : Fin n → Submodule 𝔽 V) :
    dimDefect Vfam = (n : ℝ) * avgRankProfile Vfam 1 - avgRankProfile Vfam n := by
  rw [dimDefect_eq, avgRankProfile_one Vfam, avgRankProfile_univ Vfam,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))]

private theorem sum_powersetCard_mem_single {n k : ℕ} (hk1 : 1 ≤ k) (g : Fin n → ℝ) :
    (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∑ i ∈ T, g i) =
      (((n - 1).choose (k - 1) : ℕ) : ℝ) * ∑ i : Fin n, g i := by
  rw [Finset.sum_sigma', Finset.mul_sum]
  have hswap :
      (∑ p ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).sigma (fun T ↦ T), g p.2) =
        ∑ i : Fin n, ∑ _S ∈ (Finset.univ.erase i).powersetCard (k - 1), g i := by
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1.erase p.2⟩) (fun q ↦ ⟨insert q.1 q.2, q.1⟩)
      (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
    · rcases Finset.mem_sigma.mp hp with ⟨hT, hi⟩
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_powersetCard.mpr
        ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩,
         by rw [Finset.card_erase_of_mem hi, (Finset.mem_powersetCard.mp hT).2]⟩⟩
    · rcases Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hq).2 with ⟨hSub, hcard⟩
      have hnot : q.1 ∉ q.2 := fun h ↦ (Finset.mem_erase.mp (hSub h)).1 rfl
      exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [Finset.card_insert_of_notMem hnot, hcard]; omega⟩, Finset.mem_insert_self _ _⟩
    · exact Sigma.ext (Finset.insert_erase (Finset.mem_sigma.mp hp).2) (heq_of_eq rfl)
    · have hnot : q.1 ∉ q.2 := fun h ↦
        (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hq).2).1 h)).1 rfl
      exact Sigma.ext rfl (heq_of_eq (Finset.erase_insert hnot))
  rw [hswap]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_const, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

private theorem sum_powersetCard_mem_erase {n k : ℕ} (hk1 : 1 ≤ k) (f : Finset (Fin n) → ℝ) :
    (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∑ i ∈ T, f (T.erase i)) =
      ((n - (k - 1) : ℕ) : ℝ) *
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (k - 1), f S := by
  rw [Finset.sum_sigma', Finset.mul_sum]
  have hswap :
      (∑ p ∈ ((Finset.univ : Finset (Fin n)).powersetCard k).sigma (fun T ↦ T),
          f (p.1.erase p.2)) =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (k - 1),
          ∑ _i ∈ Finset.univ \ S, f S := by
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij' (fun p ↦ ⟨p.1.erase p.2, p.2⟩) (fun q ↦ ⟨insert q.2 q.1, q.2⟩)
      (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p _ ↦ rfl)
    · rcases Finset.mem_sigma.mp hp with ⟨hT, hi⟩
      exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [Finset.card_erase_of_mem hi, (Finset.mem_powersetCard.mp hT).2]⟩,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.notMem_erase _ _⟩⟩
    · rcases Finset.mem_sigma.mp hq with ⟨hS, hi⟩
      rcases Finset.mem_powersetCard.mp hS with ⟨_, hSc⟩
      have hnot : q.2 ∉ q.1 := (Finset.mem_sdiff.mp hi).2
      exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [Finset.card_insert_of_notMem hnot, hSc]; omega⟩, Finset.mem_insert_self _ _⟩
    · exact Sigma.ext (Finset.insert_erase (Finset.mem_sigma.mp hp).2) (heq_of_eq rfl)
    · have hnot : q.2 ∉ q.1 := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp hq).2).2
      exact Sigma.ext (Finset.erase_insert hnot) (heq_of_eq rfl)
  rw [hswap]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
    Fintype.card_fin, (Finset.mem_powersetCard.mp hS).2, nsmul_eq_mul]

variable [FiniteDimensional 𝔽 V]

/-- **Average-rank representation**: for $2 \le k \le n$, the $k$-th graded defect equals
$A_k = R_1 + R_{k-1} - R_k$. -/
theorem gradedDefect_eq_avgRankProfile {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (Vfam : Fin n → Submodule 𝔽 V) :
    gradedDefect Vfam k =
      avgRankProfile Vfam 1 + avgRankProfile Vfam (k - 1) - avgRankProfile Vfam k := by
  have hk1 : 1 ≤ k := by omega
  have hpoint : ∀ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∀ i ∈ T,
      (Module.finrank 𝔽 ↥(Vfam i ⊓ subspaceSum Vfam (T.erase i)) : ℝ) =
        (Module.finrank 𝔽 ↥(Vfam i) : ℝ) +
          (Module.finrank 𝔽 ↥(subspaceSum Vfam (T.erase i)) : ℝ) -
          (Module.finrank 𝔽 ↥(subspaceSum Vfam T) : ℝ) := by
    intro T _ i hi
    have hgr : (Module.finrank 𝔽 ↥(Vfam i ⊔ subspaceSum Vfam (T.erase i)) : ℝ) +
        (Module.finrank 𝔽 ↥(Vfam i ⊓ subspaceSum Vfam (T.erase i)) : ℝ) =
        (Module.finrank 𝔽 ↥(Vfam i) : ℝ) +
          (Module.finrank 𝔽 ↥(subspaceSum Vfam (T.erase i)) : ℝ) := by
      exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq (Vfam i)
        (subspaceSum Vfam (T.erase i))
    rw [← subspaceSum_insert, Finset.insert_erase hi] at hgr
    linarith
  have hself :
      (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ∑ _i ∈ T, (Module.finrank 𝔽 ↥(subspaceSum Vfam T) : ℝ)) =
        (k : ℝ) * ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          (Module.finrank 𝔽 ↥(subspaceSum Vfam T) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [Finset.sum_const, (Finset.mem_powersetCard.mp hT).2, nsmul_eq_mul]
  have hsum :
      (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          ∑ i ∈ T, (Module.finrank 𝔽 ↥(Vfam i ⊓ subspaceSum Vfam (T.erase i)) : ℝ)) =
        (((n - 1).choose (k - 1) : ℕ) : ℝ) * (∑ i : Fin n, (Module.finrank 𝔽 ↥(Vfam i) : ℝ)) +
          ((n - (k - 1) : ℕ) : ℝ) *
            (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (k - 1),
              (Module.finrank 𝔽 ↥(subspaceSum Vfam S) : ℝ)) -
          (k : ℝ) * ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            (Module.finrank 𝔽 ↥(subspaceSum Vfam T) : ℝ) := by
    have hcongr :
        (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            ∑ i ∈ T, (Module.finrank 𝔽 ↥(Vfam i ⊓ subspaceSum Vfam (T.erase i)) : ℝ)) =
          ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            ∑ i ∈ T, ((Module.finrank 𝔽 ↥(Vfam i) : ℝ) +
              (Module.finrank 𝔽 ↥(subspaceSum Vfam (T.erase i)) : ℝ) -
              (Module.finrank 𝔽 ↥(subspaceSum Vfam T) : ℝ)) :=
      Finset.sum_congr rfl fun T hT ↦ Finset.sum_congr rfl fun i hi ↦ hpoint T hT i hi
    rw [hcongr]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [sum_powersetCard_mem_single hk1,
      sum_powersetCard_mem_erase hk1 (fun S ↦ (Module.finrank 𝔽 ↥(subspaceSum Vfam S) : ℝ)), hself]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnk_ne : ((n - (k - 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch_pred_ne : (((n - 1).choose (k - 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hch_k1_ne : (n.choose (k - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hch_k_ne : (n.choose k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  have hbinom : (n.choose k : ℝ) * (k : ℝ) =
      (n.choose (k - 1) : ℝ) * ((n - (k - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by
      simpa [Nat.sub_add_cancel hk1] using Nat.choose_succ_right_eq n (k - 1))
  have hc1 : grassmannCoeff n k * (((n - 1).choose (k - 1) : ℕ) : ℝ) = (n : ℝ)⁻¹ := by
    rw [grassmannCoeff_eq_inv_mul_choose_pred hk1]; field_simp
  have hc2 : grassmannCoeff n k * ((n - (k - 1) : ℕ) : ℝ) = (n.choose (k - 1) : ℝ)⁻¹ := by
    rw [grassmannCoeff_eq, show (k : ℝ) * (n.choose k : ℝ) =
      (n.choose (k - 1) : ℝ) * ((n - (k - 1) : ℕ) : ℝ) by linarith]; field_simp
  have hc3 : grassmannCoeff n k * (k : ℝ) = (n.choose k : ℝ)⁻¹ := by
    rw [grassmannCoeff_eq]; field_simp
  rw [gradedDefect_eq, hsum, avgRankProfile_one Vfam, avgRankProfile_eq,
    avgRankProfile_eq]
  linear_combination (∑ i : Fin n, (Module.finrank 𝔽 ↥(Vfam i) : ℝ)) * hc1 +
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (k - 1),
      (Module.finrank 𝔽 ↥(subspaceSum Vfam S) : ℝ)) * hc2 -
    (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      (Module.finrank 𝔽 ↥(subspaceSum Vfam T) : ℝ)) * hc3

/-- Average-rank increment form $A_k = R_1 - \Delta_k$ for $2 \le k \le n$. -/
theorem gradedDefect_eq_sub_avgRankIncrement {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    (Vfam : Fin n → Submodule 𝔽 V) :
    gradedDefect Vfam k = avgRankProfile Vfam 1 - avgRankIncrement Vfam k := by
  rw [gradedDefect_eq_avgRankProfile hk2 hkn Vfam, avgRankIncrement_eq]; ring

/-- Discrete curvature formula $B_k = 2 R_k - R_{k-1} - R_{k+1}$ for $2 \le k \le n - 1$. -/
theorem defectGap_eq_avgRankProfile {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n)
    (Vfam : Fin n → Submodule 𝔽 V) :
    defectGap Vfam k =
      2 * avgRankProfile Vfam k - avgRankProfile Vfam (k - 1) - avgRankProfile Vfam (k + 1) := by
  rw [defectGap_eq, gradedDefect_eq_avgRankProfile (by omega) hkn Vfam,
    gradedDefect_eq_avgRankProfile hk2 (by omega) Vfam, Nat.add_sub_cancel]; ring

/-- Increment difference formula $B_k = \Delta_k - \Delta_{k+1}$ for $2 \le k \le n - 1$. -/
theorem defectGap_eq_avgRankIncrement_sub {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n)
    (Vfam : Fin n → Submodule 𝔽 V) :
    defectGap Vfam k = avgRankIncrement Vfam k - avgRankIncrement Vfam (k + 1) := by
  rw [defectGap_eq_avgRankProfile hk2 hkn Vfam, avgRankIncrement_eq, avgRankIncrement_eq,
    Nat.add_sub_cancel]; ring

/-- Monotonicity $\Delta_{k+1} \le \Delta_k$ of the average marginal rank increments for
$1 \le k \le n - 1$. -/
theorem avgRankIncrement_anti {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n)
    (Vfam : Fin n → Submodule 𝔽 V) :
    avgRankIncrement Vfam (k + 1) ≤ avgRankIncrement Vfam k := by
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · have hA2 := gradedDefect_nonneg Vfam 2
    rw [gradedDefect_eq_avgRankProfile le_rfl hkn Vfam] at hA2
    rw [avgRankIncrement_eq, avgRankIncrement_eq, avgRankProfile_zero]; linarith
  · have hBk := defectGap_nonneg Vfam hk2 hkn
    rw [defectGap_eq_avgRankIncrement_sub hk2 hkn Vfam] at hBk; linarith

/-- **Discrete concavity of the average-rank profile**:
$R_{k+1} - R_k \le R_k - R_{k-1}$ for $1 \le k \le n - 1$. -/
theorem avgRankProfile_concave {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n)
    (Vfam : Fin n → Submodule 𝔽 V) :
    avgRankProfile Vfam (k + 1) - avgRankProfile Vfam k ≤
      avgRankProfile Vfam k - avgRankProfile Vfam (k - 1) := by
  simpa only [avgRankIncrement_eq, Nat.add_sub_cancel] using avgRankIncrement_anti hk1 hkn Vfam

/-- Under common-core rigidity ($V_i \cap \sum_{j \neq i} V_j = D$ for all $i$), the average
rank profile satisfies $R_k = k R_1 - (k - 1)\dim(D)$ for every $1 \le k \le n$. -/
theorem avgRankProfile_eq_of_commonCore {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {Vfam : Fin n → Submodule 𝔽 V} (h : ∀ i, Vfam i ⊓ properSum Vfam i = commonCore Vfam) :
    avgRankProfile Vfam k =
      (k : ℝ) * avgRankProfile Vfam 1 -
        ((k - 1 : ℕ) : ℝ) * (Module.finrank 𝔽 ↥(commonCore Vfam) : ℝ) := by
  induction k, hk1 using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hAk := gradedDefect_eq_finrank_commonCore hn (by omega : 2 ≤ m + 1) hkn h
    rw [gradedDefect_eq_avgRankProfile (by omega) hkn Vfam, Nat.add_sub_cancel] at hAk
    have ihm := ih (by omega)
    have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
      exact_mod_cast (by omega : (m - 1) + 1 = m)
    have hmul : ((m - 1 : ℕ) : ℝ) * (Module.finrank 𝔽 ↥(commonCore Vfam) : ℝ) +
        (Module.finrank 𝔽 ↥(commonCore Vfam) : ℝ) =
        (m : ℝ) * (Module.finrank 𝔽 ↥(commonCore Vfam) : ℝ) := by
      rw [← hcast]; ring
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    linarith

end AverageRank

section SameDefectExamples

/-- First four-subspace benchmark arrangement in $\mathbb{F}^3$:
$U = (\mathrm{span}\{e_0\}, \mathrm{span}\{e_0 + e_1\}, \mathrm{span}\{e_1\},
\mathrm{span}\{e_2\})$. -/
def profileArrangementU (𝔽 : Type u) [Field 𝔽] (i : Fin 4) : Submodule 𝔽 (Fin 3 → 𝔽) :=
  match i with
  | ⟨0, _⟩ => Submodule.span 𝔽 {Pi.single 0 1}
  | ⟨1, _⟩ => Submodule.span 𝔽 {Pi.single 0 1 + Pi.single 1 1}
  | ⟨2, _⟩ => Submodule.span 𝔽 {Pi.single 1 1}
  | ⟨3, _⟩ => Submodule.span 𝔽 {Pi.single 2 1}

theorem profileArrangementU_def (𝔽 : Type u) [Field 𝔽] :
    profileArrangementU 𝔽 = fun i : Fin 4 ↦
      match i with
      | ⟨0, _⟩ => Submodule.span 𝔽 {Pi.single 0 1}
      | ⟨1, _⟩ => Submodule.span 𝔽 {Pi.single 0 1 + Pi.single 1 1}
      | ⟨2, _⟩ => Submodule.span 𝔽 {Pi.single 1 1}
      | ⟨3, _⟩ => Submodule.span 𝔽 {Pi.single 2 1} := by rfl

@[simp, grind =] theorem profileArrangementU_zero (𝔽 : Type u) [Field 𝔽] :
    profileArrangementU 𝔽 0 = Submodule.span 𝔽 {Pi.single 0 1} := by rfl
@[simp, grind =] theorem profileArrangementU_one (𝔽 : Type u) [Field 𝔽] :
    profileArrangementU 𝔽 1 = Submodule.span 𝔽 {Pi.single 0 1 + Pi.single 1 1} := by rfl
@[simp, grind =] theorem profileArrangementU_two (𝔽 : Type u) [Field 𝔽] :
    profileArrangementU 𝔽 2 = Submodule.span 𝔽 {Pi.single 1 1} := by rfl
@[simp, grind =] theorem profileArrangementU_three (𝔽 : Type u) [Field 𝔽] :
    profileArrangementU 𝔽 3 = Submodule.span 𝔽 {Pi.single 2 1} := by rfl

/-- Second four-subspace benchmark arrangement in $\mathbb{F}^3$:
$W = (\mathrm{span}\{e_0\}, \mathrm{span}\{e_1\}, \mathrm{span}\{e_2\},
\mathrm{span}\{e_0 + e_1 + e_2\})$. -/
def profileArrangementW (𝔽 : Type u) [Field 𝔽] (i : Fin 4) : Submodule 𝔽 (Fin 3 → 𝔽) :=
  match i with
  | ⟨0, _⟩ => Submodule.span 𝔽 {Pi.single 0 1}
  | ⟨1, _⟩ => Submodule.span 𝔽 {Pi.single 1 1}
  | ⟨2, _⟩ => Submodule.span 𝔽 {Pi.single 2 1}
  | ⟨3, _⟩ => Submodule.span 𝔽 {Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1}

theorem profileArrangementW_def (𝔽 : Type u) [Field 𝔽] :
    profileArrangementW 𝔽 = fun i : Fin 4 ↦
      match i with
      | ⟨0, _⟩ => Submodule.span 𝔽 {Pi.single 0 1}
      | ⟨1, _⟩ => Submodule.span 𝔽 {Pi.single 1 1}
      | ⟨2, _⟩ => Submodule.span 𝔽 {Pi.single 2 1}
      | ⟨3, _⟩ => Submodule.span 𝔽 {Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1} := by rfl

@[simp, grind =] theorem profileArrangementW_zero (𝔽 : Type u) [Field 𝔽] :
    profileArrangementW 𝔽 0 = Submodule.span 𝔽 {Pi.single 0 1} := by rfl
@[simp, grind =] theorem profileArrangementW_one (𝔽 : Type u) [Field 𝔽] :
    profileArrangementW 𝔽 1 = Submodule.span 𝔽 {Pi.single 1 1} := by rfl
@[simp, grind =] theorem profileArrangementW_two (𝔽 : Type u) [Field 𝔽] :
    profileArrangementW 𝔽 2 = Submodule.span 𝔽 {Pi.single 2 1} := by rfl
@[simp, grind =] theorem profileArrangementW_three (𝔽 : Type u) [Field 𝔽] :
    profileArrangementW 𝔽 3 =
      Submodule.span 𝔽 {Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1} := by rfl

private theorem finrank_profileArrangementU {𝔽 : Type u} [Field 𝔽] (i : Fin 4) :
    Module.finrank 𝔽 ↥(profileArrangementU 𝔽 i) = 1 := by
  fin_cases i
  · change Module.finrank 𝔽 ↥(profileArrangementU 𝔽 0) = 1; rw [profileArrangementU_zero]
    exact finrank_span_singleton fun h ↦ (one_ne_zero (α := 𝔽)) (by simpa using congr_fun h 0)
  · change Module.finrank 𝔽 ↥(profileArrangementU 𝔽 1) = 1; rw [profileArrangementU_one]
    exact finrank_span_singleton fun h ↦ (one_ne_zero (α := 𝔽)) (by simpa using congr_fun h 0)
  · change Module.finrank 𝔽 ↥(profileArrangementU 𝔽 2) = 1; rw [profileArrangementU_two]
    exact finrank_span_singleton fun h ↦ (one_ne_zero (α := 𝔽)) (by simpa using congr_fun h 1)
  · change Module.finrank 𝔽 ↥(profileArrangementU 𝔽 3) = 1; rw [profileArrangementU_three]
    exact finrank_span_singleton fun h ↦ (one_ne_zero (α := 𝔽)) (by simpa using congr_fun h 2)

private def xyPlane (𝔽 : Type u) [Field 𝔽] : Submodule 𝔽 (Fin 3 → 𝔽) :=
  Submodule.span 𝔽 {Pi.single 0 1, Pi.single 1 1}

private theorem mem_xyPlane_iff {𝔽 : Type u} [Field 𝔽] (v : Fin 3 → 𝔽) :
    v ∈ xyPlane 𝔽 ↔ v 2 = 0 := by
  rw [xyPlane, Submodule.mem_span_pair]
  exact ⟨by rintro ⟨a, b, rfl⟩; simp,
    fun hv ↦ ⟨v 0, v 1, by ext k; fin_cases k <;> simp [hv]⟩⟩

private theorem finrank_xyPlane {𝔽 : Type u} [Field 𝔽] :
    Module.finrank 𝔽 ↥(xyPlane 𝔽) = 2 := by
  have hrange :
      Set.range ![(Pi.single (0 : Fin 3) (1 : 𝔽) : Fin 3 → 𝔽), Pi.single 1 1] =
        ({Pi.single 0 1, Pi.single 1 1} : Set (Fin 3 → 𝔽)) := by ext; simp [or_comm]
  have hli :
      LinearIndependent 𝔽 ![(Pi.single (0 : Fin 3) (1 : 𝔽) : Fin 3 → 𝔽), Pi.single 1 1] :=
    Fintype.linearIndependent_iff.mpr fun g hg k ↦ by
      rw [Fin.sum_univ_two] at hg
      have h0 : g 0 = 0 := by simpa using congr_fun hg 0
      have h1 : g 1 = 0 := by simpa using congr_fun hg 1
      fin_cases k <;> assumption
  rw [xyPlane, ← hrange, finrank_span_eq_card hli, Fintype.card_fin]

private theorem profileArrangementU_le_xyPlane {𝔽 : Type u} [Field 𝔽] {i : Fin 4} (hi : i ≠ 3) :
    profileArrangementU 𝔽 i ≤ xyPlane 𝔽 := by
  fin_cases i
  · change profileArrangementU 𝔽 0 ≤ xyPlane 𝔽
    rw [profileArrangementU_zero, Submodule.span_singleton_le_iff_mem, mem_xyPlane_iff]; simp
  · change profileArrangementU 𝔽 1 ≤ xyPlane 𝔽
    rw [profileArrangementU_one, Submodule.span_singleton_le_iff_mem, mem_xyPlane_iff]; simp
  · change profileArrangementU 𝔽 2 ≤ xyPlane 𝔽
    rw [profileArrangementU_two, Submodule.span_singleton_le_iff_mem, mem_xyPlane_iff]; simp
  · exact absurd rfl hi

private theorem subspaceRank_profileArrangementU_of_notMem {𝔽 : Type u} [Field 𝔽]
    {S : Finset (Fin 4)} (h3 : (3 : Fin 4) ∉ S) :
    subspaceRank (profileArrangementU 𝔽) S = min S.card 2 := by
  have hle : subspaceSum (profileArrangementU 𝔽) S ≤ xyPlane 𝔽 := by
    rw [subspaceSum_eq_biSup]
    exact iSup₂_le fun i hi ↦ profileArrangementU_le_xyPlane (fun h ↦ h3 (h ▸ hi))
  rcases hcard : S.card with _ | _ | m
  · rw [Finset.card_eq_zero.mp hcard, subspaceRank_empty]; rfl
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
    rw [subspaceRank_singleton, finrank_profileArrangementU]; rfl
  · have htwo : ∃ a ∈ S, ∃ b ∈ S, a ≠ b := Finset.one_lt_card.mp (by omega)
    rcases htwo with ⟨a, ha, b, hb, hab⟩
    have he0 : Pi.single 0 (1 : 𝔽) ∈ subspaceSum (profileArrangementU 𝔽) S ∧
        Pi.single 1 (1 : 𝔽) ∈ subspaceSum (profileArrangementU 𝔽) S := by
      have ha3 : a ≠ 3 := fun h ↦ h3 (h ▸ ha)
      have hb3 : b ≠ 3 := fun h ↦ h3 (h ▸ hb)
      have hpair : ∀ x ∈ S, ∀ y ∈ S, x < y → y ≠ 3 →
          Pi.single 0 (1 : 𝔽) ∈ subspaceSum (profileArrangementU 𝔽) S ∧
            Pi.single 1 (1 : 𝔽) ∈ subspaceSum (profileArrangementU 𝔽) S := by
        intro x hx y hy hxy hy3
        fin_cases x <;> fin_cases y
        all_goals try first | exact absurd hxy (by decide) | exact absurd rfl hy3
        · exact ⟨le_subspaceSum_of_mem _ hx (Submodule.subset_span (Set.mem_singleton _)),
            by have h1 := le_subspaceSum_of_mem (profileArrangementU 𝔽) hy
                 (Submodule.subset_span (Set.mem_singleton _))
               have h0 := le_subspaceSum_of_mem (profileArrangementU 𝔽) hx
                 (Submodule.subset_span (Set.mem_singleton _))
               simpa using (subspaceSum (profileArrangementU 𝔽) S).sub_mem h1 h0⟩
        · exact ⟨le_subspaceSum_of_mem _ hx (Submodule.subset_span (Set.mem_singleton _)),
            le_subspaceSum_of_mem _ hy (Submodule.subset_span (Set.mem_singleton _))⟩
        · have h1 := le_subspaceSum_of_mem (profileArrangementU 𝔽) hx
            (Submodule.subset_span (Set.mem_singleton _))
          have h2 := le_subspaceSum_of_mem (profileArrangementU 𝔽) hy
            (Submodule.subset_span (Set.mem_singleton _))
          exact ⟨by simpa using (subspaceSum (profileArrangementU 𝔽) S).sub_mem h1 h2, h2⟩
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact hpair a ha b hb hlt hb3
      · exact absurd rfl hab
      · exact hpair b hb a ha hgt ha3
    have heq : subspaceSum (profileArrangementU 𝔽) S = xyPlane 𝔽 := by
      refine le_antisymm hle ?_
      rw [xyPlane, Submodule.span_le]
      rintro v (rfl | rfl)
      · exact he0.1
      · exact he0.2
    rw [subspaceRank_eq, heq, finrank_xyPlane]
    omega

private theorem subspaceRank_profileArrangementU {𝔽 : Type u} [Field 𝔽] (S : Finset (Fin 4)) :
    subspaceRank (profileArrangementU 𝔽) S =
      if (3 : Fin 4) ∈ S then 1 + min (S.card - 1) 2 else min S.card 2 := by
  split_ifs with h3
  · have hins : insert (3 : Fin 4) (S.erase 3) = S := Finset.insert_erase h3
    have hnot : (3 : Fin 4) ∉ S.erase 3 := Finset.notMem_erase 3 S
    have hle : subspaceSum (profileArrangementU 𝔽) (S.erase 3) ≤ xyPlane 𝔽 := by
      rw [subspaceSum_eq_biSup]
      exact iSup₂_le fun i hi ↦ profileArrangementU_le_xyPlane (Finset.mem_erase.mp hi).1
    have hdisj : Disjoint (profileArrangementU 𝔽 3)
        (subspaceSum (profileArrangementU 𝔽) (S.erase 3)) := by
      rw [Submodule.disjoint_def]
      intro v hv3 hvS
      rw [profileArrangementU_three, Submodule.mem_span_singleton] at hv3
      rcases hv3 with ⟨c, rfl⟩
      have hv2 := (mem_xyPlane_iff _).mp (hle hvS)
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hv2
      simp [hv2]
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq (profileArrangementU 𝔽 3)
      (subspaceSum (profileArrangementU 𝔽) (S.erase 3))
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, ← subspaceSum_insert, hins,
      finrank_profileArrangementU 3] at hgr
    rw [subspaceRank_eq, hgr, ← subspaceRank_eq,
      subspaceRank_profileArrangementU_of_notMem hnot, Finset.card_erase_of_mem h3]
  · exact subspaceRank_profileArrangementU_of_notMem h3

private theorem avgRankProfile_profileArrangementU_eq_sum {𝔽 : Type u} [Field 𝔽] (k : ℕ) :
    avgRankProfile (profileArrangementU 𝔽) k =
      ((Nat.choose 4 k : ℝ))⁻¹ *
        ∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard k,
          ((if (3 : Fin 4) ∈ S then 1 + min (S.card - 1) 2 else min S.card 2 : ℕ) : ℝ) := by
  rw [avgRankProfile_eq]
  congr 1
  exact Finset.sum_congr rfl fun S _ ↦ by
    rw [← subspaceRank_eq, subspaceRank_profileArrangementU]

/-- Average-rank profile $(R_0, R_1, R_2, R_3, R_4)(U) = (0, 1, 2, 11/4, 3)$ for
`profileArrangementU`. -/
theorem avgRankProfile_profileArrangementU {𝔽 : Type u} [Field 𝔽] :
    avgRankProfile (profileArrangementU 𝔽) 0 = 0 ∧
      avgRankProfile (profileArrangementU 𝔽) 1 = 1 ∧
      avgRankProfile (profileArrangementU 𝔽) 2 = 2 ∧
      avgRankProfile (profileArrangementU 𝔽) 3 = 11 / 4 ∧
      avgRankProfile (profileArrangementU 𝔽) 4 = 3 := by
  have h1 : (∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 1,
      (if (3 : Fin 4) ∈ S then 1 + min (S.card - 1) 2 else min S.card 2)) = 4 := by decide
  have h2 : (∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
      (if (3 : Fin 4) ∈ S then 1 + min (S.card - 1) 2 else min S.card 2)) = 12 := by decide
  have h3 : (∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 3,
      (if (3 : Fin 4) ∈ S then 1 + min (S.card - 1) 2 else min S.card 2)) = 11 := by decide
  have h4 : (∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 4,
      (if (3 : Fin 4) ∈ S then 1 + min (S.card - 1) 2 else min S.card 2)) = 3 := by decide
  have h1R : (∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 1,
      ((if (3 : Fin 4) ∈ S then 1 + min (S.card - 1) 2 else min S.card 2 : ℕ) : ℝ)) = 4 := by
    exact_mod_cast h1
  have h2R : (∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 2,
      ((if (3 : Fin 4) ∈ S then 1 + min (S.card - 1) 2 else min S.card 2 : ℕ) : ℝ)) = 12 := by
    exact_mod_cast h2
  have h3R : (∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 3,
      ((if (3 : Fin 4) ∈ S then 1 + min (S.card - 1) 2 else min S.card 2 : ℕ) : ℝ)) = 11 := by
    exact_mod_cast h3
  have h4R : (∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 4,
      ((if (3 : Fin 4) ∈ S then 1 + min (S.card - 1) 2 else min S.card 2 : ℕ) : ℝ)) = 3 := by
    exact_mod_cast h4
  have hc1 : Nat.choose 4 1 = 4 := by decide
  have hc2 : Nat.choose 4 2 = 6 := by decide
  have hc3 : Nat.choose 4 3 = 4 := by decide
  have hc4 : Nat.choose 4 4 = 1 := by decide
  refine ⟨avgRankProfile_zero _, ?_, ?_, ?_, ?_⟩
  · rw [avgRankProfile_profileArrangementU_eq_sum 1, h1R, hc1]; norm_num
  · rw [avgRankProfile_profileArrangementU_eq_sum 2, h2R, hc2]; norm_num
  · rw [avgRankProfile_profileArrangementU_eq_sum 3, h3R, hc3]; norm_num
  · rw [avgRankProfile_profileArrangementU_eq_sum 4, h4R, hc4]; norm_num

/-- Total dimension defect $\mathrm{def}(U) = 1$ for `profileArrangementU`. -/
theorem dimDefect_profileArrangementU {𝔽 : Type u} [Field 𝔽] :
    dimDefect (profileArrangementU 𝔽) = 1 := by
  obtain ⟨_, h1, _, _, h4⟩ := avgRankProfile_profileArrangementU (𝔽 := 𝔽)
  rw [dimDefect_eq_mul_avgRankProfile_one_sub_last (by decide), h1, h4]
  norm_num

/-- Graded defects $(A_2, A_3, A_4)(U) = (0, 1/4, 3/4)$ and successive gaps
$(B_2, B_3)(U) = (1/4, 1/2)$ for `profileArrangementU`. -/
theorem gradedDefect_and_defectGap_profileArrangementU {𝔽 : Type u} [Field 𝔽] :
    gradedDefect (profileArrangementU 𝔽) 2 = 0 ∧
      gradedDefect (profileArrangementU 𝔽) 3 = 1 / 4 ∧
      gradedDefect (profileArrangementU 𝔽) 4 = 3 / 4 ∧
      defectGap (profileArrangementU 𝔽) 2 = 1 / 4 ∧
      defectGap (profileArrangementU 𝔽) 3 = 1 / 2 := by
  obtain ⟨_, hR1, hR2, hR3, hR4⟩ := avgRankProfile_profileArrangementU (𝔽 := 𝔽)
  have hA2 : gradedDefect (profileArrangementU 𝔽) 2 = 0 := by
    rw [gradedDefect_eq_avgRankProfile (by decide) (by decide), hR1, hR2]; norm_num
  have hA3 : gradedDefect (profileArrangementU 𝔽) 3 = 1 / 4 := by
    rw [gradedDefect_eq_avgRankProfile (by decide) (by decide), hR1, hR2, hR3]; norm_num
  have hA4 : gradedDefect (profileArrangementU 𝔽) 4 = 3 / 4 := by
    rw [gradedDefect_eq_avgRankProfile (by decide) (by decide), hR1, hR3, hR4]; norm_num
  refine ⟨hA2, hA3, hA4, ?_, ?_⟩
  · rw [defectGap_eq, hA3, hA2]; norm_num
  · rw [defectGap_eq, hA4, hA3]; norm_num

private theorem finrank_profileArrangementW {𝔽 : Type u} [Field 𝔽] (i : Fin 4) :
    Module.finrank 𝔽 ↥(profileArrangementW 𝔽 i) = 1 := by
  fin_cases i
  · change Module.finrank 𝔽 ↥(profileArrangementW 𝔽 0) = 1; rw [profileArrangementW_zero]
    exact finrank_span_singleton fun h ↦ (one_ne_zero (α := 𝔽)) (by simpa using congr_fun h 0)
  · change Module.finrank 𝔽 ↥(profileArrangementW 𝔽 1) = 1; rw [profileArrangementW_one]
    exact finrank_span_singleton fun h ↦ (one_ne_zero (α := 𝔽)) (by simpa using congr_fun h 1)
  · change Module.finrank 𝔽 ↥(profileArrangementW 𝔽 2) = 1; rw [profileArrangementW_two]
    exact finrank_span_singleton fun h ↦ (one_ne_zero (α := 𝔽)) (by simpa using congr_fun h 2)
  · change Module.finrank 𝔽 ↥(profileArrangementW 𝔽 3) = 1; rw [profileArrangementW_three]
    exact finrank_span_singleton fun h ↦ (one_ne_zero (α := 𝔽)) (by simpa using congr_fun h 0)

private theorem disjoint_span_singleton {𝔽 : Type u} [Field 𝔽] {v w : Fin 3 → 𝔽}
    (h : ∀ c d : 𝔽, c • v = d • w → c = 0) :
    Disjoint (Submodule.span 𝔽 {v}) (Submodule.span 𝔽 {w}) := by
  rw [Submodule.disjoint_def]
  intro x hv hw
  rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
  rcases Submodule.mem_span_singleton.mp hw with ⟨d, hd⟩
  rw [h c d hd.symm, zero_smul]

private theorem disjoint_profileArrangementW {𝔽 : Type u} [Field 𝔽] {a b : Fin 4} (hab : a ≠ b) :
    Disjoint (profileArrangementW 𝔽 a) (profileArrangementW 𝔽 b) := by
  fin_cases a <;> fin_cases b
  all_goals try exact absurd rfl hab
  all_goals
    refine disjoint_span_singleton fun c d hcd ↦ ?_
    have h0 := congr_fun hcd 0
    have h1 := congr_fun hcd 1
    have h2 := congr_fun hcd 2
    simp only [Pi.smul_apply, Pi.add_apply, Pi.single_apply, smul_eq_mul, mul_one, mul_zero,
      add_zero, zero_add, Fin.isValue, Fin.reduceEq, ↓reduceIte] at h0 h1 h2
    first
      | exact h0
      | exact h1
      | exact h2
      | exact h0.trans h1.symm
      | exact h1.trans h2.symm
      | exact h2.trans h1.symm

private theorem subspaceSum_profileArrangementW_eq_top {𝔽 : Type u} [Field 𝔽]
    {S : Finset (Fin 4)} (hcard : 3 ≤ S.card) :
    subspaceSum (profileArrangementW 𝔽) S = ⊤ := by
  have hmem : ∀ r : Fin 3, Pi.single r (1 : 𝔽) ∈ subspaceSum (profileArrangementW 𝔽) S := by
    have hgen : ∀ i ∈ S,
        (match i with
          | ⟨0, _⟩ => Pi.single (0 : Fin 3) (1 : 𝔽)
          | ⟨1, _⟩ => Pi.single 1 1
          | ⟨2, _⟩ => Pi.single 2 1
          | ⟨3, _⟩ => Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1) ∈
          subspaceSum (profileArrangementW 𝔽) S := fun i hi ↦
      le_subspaceSum_of_mem (profileArrangementW 𝔽) hi (by
        fin_cases i <;> exact Submodule.subset_span (Set.mem_singleton _))
    by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
      by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S
    all_goals
      try (exfalso
           have : S ⊆ (Finset.univ.filter fun i : Fin 4 ↦
               (if i = 0 then (0 : Fin 4) ∈ S else if i = 1 then (1 : Fin 4) ∈ S else
                if i = 2 then (2 : Fin 4) ∈ S else (3 : Fin 4) ∈ S)) := fun i hi ↦ by
             fin_cases i <;> simp_all
           have hle := Finset.card_le_card this
           have hlt : (Finset.univ.filter fun i : Fin 4 ↦
               (if i = 0 then (0 : Fin 4) ∈ S else if i = 1 then (1 : Fin 4) ∈ S else
                if i = 2 then (2 : Fin 4) ∈ S else (3 : Fin 4) ∈ S)).card < 3 := by
             simp only [h0, h1, h2, h3]; decide
           omega)
    · intro r; fin_cases r
      · exact hgen 0 h0
      · exact hgen 1 h1
      · exact hgen 2 h2
    · intro r; fin_cases r
      · exact hgen 0 h0
      · exact hgen 1 h1
      · exact hgen 2 h2
    · have e0 := hgen 0 h0; have e1 := hgen 1 h1; have e3 := hgen 3 h3
      have hsub := (subspaceSum (profileArrangementW 𝔽) S).sub_mem
        ((subspaceSum (profileArrangementW 𝔽) S).sub_mem e3 e0) e1
      have heq : ((Pi.single (0 : Fin 3) (1 : 𝔽) : Fin 3 → 𝔽) + Pi.single 1 1 + Pi.single 2 1) -
          Pi.single 0 1 - Pi.single 1 1 = Pi.single 2 1 := by abel
      rw [heq] at hsub
      intro r; fin_cases r <;> assumption
    · have e0 := hgen 0 h0; have e2 := hgen 2 h2; have e3 := hgen 3 h3
      have hsub := (subspaceSum (profileArrangementW 𝔽) S).sub_mem
        ((subspaceSum (profileArrangementW 𝔽) S).sub_mem e3 e0) e2
      have heq : ((Pi.single (0 : Fin 3) (1 : 𝔽) : Fin 3 → 𝔽) + Pi.single 1 1 + Pi.single 2 1) -
          Pi.single 0 1 - Pi.single 2 1 = Pi.single 1 1 := by abel
      rw [heq] at hsub
      intro r; fin_cases r <;> assumption
    · have e1 := hgen 1 h1; have e2 := hgen 2 h2; have e3 := hgen 3 h3
      have hsub := (subspaceSum (profileArrangementW 𝔽) S).sub_mem
        ((subspaceSum (profileArrangementW 𝔽) S).sub_mem e3 e1) e2
      have heq : ((Pi.single (0 : Fin 3) (1 : 𝔽) : Fin 3 → 𝔽) + Pi.single 1 1 + Pi.single 2 1) -
          Pi.single 1 1 - Pi.single 2 1 = Pi.single 0 1 := by abel
      rw [heq] at hsub
      intro r; fin_cases r <;> assumption
  rw [eq_top_iff]
  intro v _
  have hv : v = v 0 • Pi.single (0 : Fin 3) (1 : 𝔽) +
      v 1 • Pi.single (1 : Fin 3) 1 + v 2 • Pi.single (2 : Fin 3) 1 := by
    ext k; fin_cases k <;> simp
  rw [hv]
  exact (subspaceSum (profileArrangementW 𝔽) S).add_mem
    ((subspaceSum (profileArrangementW 𝔽) S).add_mem
      ((subspaceSum (profileArrangementW 𝔽) S).smul_mem (v 0) (hmem 0))
      ((subspaceSum (profileArrangementW 𝔽) S).smul_mem (v 1) (hmem 1)))
    ((subspaceSum (profileArrangementW 𝔽) S).smul_mem (v 2) (hmem 2))

private theorem subspaceRank_profileArrangementW {𝔽 : Type u} [Field 𝔽] (S : Finset (Fin 4)) :
    subspaceRank (profileArrangementW 𝔽) S = min S.card 3 := by
  rcases hcard : S.card with _ | _ | _ | m
  · rw [Finset.card_eq_zero.mp hcard, subspaceRank_empty]; rfl
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
    rw [subspaceRank_singleton, finrank_profileArrangementW]; rfl
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq
      (profileArrangementW 𝔽 a) (profileArrangementW 𝔽 b)
    rw [disjoint_iff.mp (disjoint_profileArrangementW hab), finrank_bot, add_zero,
      finrank_profileArrangementW a, finrank_profileArrangementW b] at hgr
    rw [subspaceRank_eq, subspaceSum_insert, subspaceSum_singleton, hgr]
    rfl
  · rw [subspaceRank_eq, subspaceSum_profileArrangementW_eq_top (by omega), finrank_top,
      Module.finrank_fin_fun]
    omega

/-- Average-rank profile $(R_0, R_1, R_2, R_3, R_4)(W) = (0, 1, 2, 3, 3)$ for
`profileArrangementW`. -/
theorem avgRankProfile_profileArrangementW {𝔽 : Type u} [Field 𝔽] :
    avgRankProfile (profileArrangementW 𝔽) 0 = 0 ∧
      avgRankProfile (profileArrangementW 𝔽) 1 = 1 ∧
      avgRankProfile (profileArrangementW 𝔽) 2 = 2 ∧
      avgRankProfile (profileArrangementW 𝔽) 3 = 3 ∧
      avgRankProfile (profileArrangementW 𝔽) 4 = 3 := by
  have heval : ∀ k ≤ 4, avgRankProfile (profileArrangementW 𝔽) k = (min k 3 : ℕ) := by
    intro k hk
    rw [avgRankProfile_eq]
    have hsum :
        (∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard k,
            (Module.finrank 𝔽 ↥(subspaceSum (profileArrangementW 𝔽) S) : ℝ)) =
          (Nat.choose 4 k : ℝ) * (min k 3 : ℕ) := by
      have hcongr :
          (∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard k,
              (Module.finrank 𝔽 ↥(subspaceSum (profileArrangementW 𝔽) S) : ℝ)) =
            ∑ _S ∈ (Finset.univ : Finset (Fin 4)).powersetCard k, ((min k 3 : ℕ) : ℝ) :=
        Finset.sum_congr rfl fun S hS ↦ by
          rw [← subspaceRank_eq, subspaceRank_profileArrangementW,
            (Finset.mem_powersetCard.mp hS).2]
      rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hsum, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne')]
  refine ⟨avgRankProfile_zero _, ?_, ?_, ?_, ?_⟩
  · rw [heval 1 (by decide)]; norm_num
  · rw [heval 2 (by decide)]; norm_num
  · rw [heval 3 (by decide)]; norm_num
  · rw [heval 4 (by decide)]; norm_num

/-- Total dimension defect $\mathrm{def}(W) = 1$ for `profileArrangementW`. -/
theorem dimDefect_profileArrangementW {𝔽 : Type u} [Field 𝔽] :
    dimDefect (profileArrangementW 𝔽) = 1 := by
  obtain ⟨_, h1, _, _, h4⟩ := avgRankProfile_profileArrangementW (𝔽 := 𝔽)
  rw [dimDefect_eq_mul_avgRankProfile_one_sub_last (by decide), h1, h4]
  norm_num

/-- Graded defects $(A_2, A_3, A_4)(W) = (0, 0, 1)$ and successive gaps
$(B_2, B_3)(W) = (0, 1)$ for `profileArrangementW`. -/
theorem gradedDefect_and_defectGap_profileArrangementW {𝔽 : Type u} [Field 𝔽] :
    gradedDefect (profileArrangementW 𝔽) 2 = 0 ∧
      gradedDefect (profileArrangementW 𝔽) 3 = 0 ∧
      gradedDefect (profileArrangementW 𝔽) 4 = 1 ∧
      defectGap (profileArrangementW 𝔽) 2 = 0 ∧
      defectGap (profileArrangementW 𝔽) 3 = 1 := by
  obtain ⟨_, hR1, hR2, hR3, hR4⟩ := avgRankProfile_profileArrangementW (𝔽 := 𝔽)
  have hA2 : gradedDefect (profileArrangementW 𝔽) 2 = 0 := by
    rw [gradedDefect_eq_avgRankProfile (by decide) (by decide), hR1, hR2]; norm_num
  have hA3 : gradedDefect (profileArrangementW 𝔽) 3 = 0 := by
    rw [gradedDefect_eq_avgRankProfile (by decide) (by decide), hR1, hR2, hR3]; norm_num
  have hA4 : gradedDefect (profileArrangementW 𝔽) 4 = 1 := by
    rw [gradedDefect_eq_avgRankProfile (by decide) (by decide), hR1, hR3, hR4]; norm_num
  refine ⟨hA2, hA3, hA4, ?_, ?_⟩
  · rw [defectGap_eq, hA3, hA2]; norm_num
  · rw [defectGap_eq, hA4, hA3]; norm_num

end SameDefectExamples

section DualHierarchy

variable {𝔽 : Type u} {V : Type v} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
  [FiniteDimensional 𝔽 V]

private theorem finrank_dualAnnihilator_eq_subspaceCodim (U : Submodule 𝔽 V) :
    (Module.finrank 𝔽 ↥U.dualAnnihilator : ℝ) = subspaceCodim U := by
  rw [subspaceCodim_eq]
  exact eq_sub_of_add_eq' (by exact_mod_cast Subspace.finrank_add_finrank_dualAnnihilator_eq U)

omit [FiniteDimensional 𝔽 V] in
private theorem subspaceSum_dualAnnihilator_eq {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V)
    (S : Finset (Fin n)) :
    subspaceSum (fun i ↦ (Vfam i).dualAnnihilator) S = (subspaceInter Vfam S).dualAnnihilator := by
  rw [subspaceSum_eq_biSup, dualAnnihilator_subspaceInter]

private theorem dimDefect_dualAnnihilator {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    dimDefect (fun i ↦ (Vfam i).dualAnnihilator) = dualDimDefect Vfam := by
  rw [dimDefect_eq, dualDimDefect_eq, ← Subspace.dualAnnihilator_iInf_eq Vfam,
    finrank_dualAnnihilator_eq_subspaceCodim]
  simp_rw [finrank_dualAnnihilator_eq_subspaceCodim]

private theorem gradedDefect_dualAnnihilator {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (k : ℕ) :
    gradedDefect (fun i ↦ (Vfam i).dualAnnihilator) k = dualGradedDefect Vfam k := by
  rw [gradedDefect_eq, dualGradedDefect_eq]
  congr 1
  refine Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [subspaceSum_dualAnnihilator_eq, ← Submodule.dualAnnihilator_sup_eq,
    finrank_dualAnnihilator_eq_subspaceCodim]

private theorem defectGap_dualAnnihilator {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) (k : ℕ) :
    defectGap (fun i ↦ (Vfam i).dualAnnihilator) k = dualDefectGap Vfam k := by
  rw [defectGap_eq, dualDefectGap_eq, gradedDefect_dualAnnihilator, gradedDefect_dualAnnihilator]

private theorem avgPairwiseInter_dualAnnihilator {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    avgPairwiseInter (fun i ↦ (Vfam i).dualAnnihilator) = dualAvgPairwiseCodim Vfam := by
  rw [avgPairwiseInter_eq, dualAvgPairwiseCodim_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Submodule.dualAnnihilator_sup_eq, finrank_dualAnnihilator_eq_subspaceCodim]

private theorem avgAllOthersInter_dualAnnihilator {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    avgAllOthersInter (fun i ↦ (Vfam i).dualAnnihilator) = dualAvgAllOthersCodim Vfam := by
  rw [avgAllOthersInter_eq, dualAvgAllOthersCodim_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [properSum_eq, subspaceSum_dualAnnihilator_eq, ← Submodule.dualAnnihilator_sup_eq,
    finrank_dualAnnihilator_eq_subspaceCodim]

omit [FiniteDimensional 𝔽 V] in
private theorem commonCore_dualAnnihilator {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    commonCore (fun i ↦ (Vfam i).dualAnnihilator) = (⨆ i, Vfam i).dualAnnihilator := by
  rw [commonCore_eq, Submodule.dualAnnihilator_iSup_eq]

omit [FiniteDimensional 𝔽 V] in
private theorem dualAnnihilator_commonCore_iff {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    (∀ i, (Vfam i).dualAnnihilator ⊓ properSum (fun j ↦ (Vfam j).dualAnnihilator) i =
        commonCore (fun j ↦ (Vfam j).dualAnnihilator)) ↔
      ∀ i, Vfam i ⊔ subspaceInter Vfam (Finset.univ.erase i) = ⨆ j, Vfam j := by
  refine forall_congr' fun i ↦ ?_
  rw [properSum_eq, subspaceSum_dualAnnihilator_eq, ← Submodule.dualAnnihilator_sup_eq,
    commonCore_dualAnnihilator, Subspace.dualAnnihilator_inj]

/-- **Dual defect hierarchy (exact decomposition)**: for every finite family of subspaces
$V_1, \ldots, V_n \subseteq V$,
$\mathrm{def}^\vee(V_1, \ldots, V_n) = \sum_{k=2}^n A_k^\vee$. -/
theorem dualDimDefect_eq_sum_dualGradedDefect {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) :
    dualDimDefect Vfam = ∑ k ∈ Finset.Icc 2 n, dualGradedDefect Vfam k := by
  rw [← dimDefect_dualAnnihilator, dimDefect_eq_sum_gradedDefect]
  exact Finset.sum_congr rfl fun k _ ↦ gradedDefect_dualAnnihilator Vfam k

/-- One-step monotonicity $A_k^\vee \le A_{k+1}^\vee$ of the dual graded defects for
$2 \le k \le n - 1$. -/
theorem dualGradedDefect_le_succ {n k : ℕ} (Vfam : Fin n → Submodule 𝔽 V)
    (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n) :
    dualGradedDefect Vfam k ≤ dualGradedDefect Vfam (k + 1) := by
  rw [← gradedDefect_dualAnnihilator, ← gradedDefect_dualAnnihilator]
  exact gradedDefect_le_succ (fun i ↦ (Vfam i).dualAnnihilator) hk2 hkn

/-- **Dual defect hierarchy (monotonicity)**: $A_j^\vee \le A_k^\vee$ for all
$2 \le j \le k \le n$. -/
theorem dualGradedDefect_mono {n : ℕ} (Vfam : Fin n → Submodule 𝔽 V) {j k : ℕ}
    (hj2 : 2 ≤ j) (hjk : j ≤ k) (hkn : k ≤ n) :
    dualGradedDefect Vfam j ≤ dualGradedDefect Vfam k := by
  rw [← gradedDefect_dualAnnihilator, ← gradedDefect_dualAnnihilator]
  exact gradedDefect_mono (fun i ↦ (Vfam i).dualAnnihilator) hj2 hjk hkn

/-- Nonnegativity $0 \le B_k^\vee$ of the successive dual defect gaps for $2 \le k \le n - 1$. -/
theorem dualDefectGap_nonneg {n k : ℕ} (Vfam : Fin n → Submodule 𝔽 V)
    (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n) :
    0 ≤ dualDefectGap Vfam k := by
  rw [dualDefectGap_eq, sub_nonneg]
  exact dualGradedDefect_le_succ Vfam hk2 hkn

/-- Identification $A_2^\vee = p^\vee$ for $n \ge 2$. -/
theorem dualGradedDefect_two_eq_dualAvgPairwiseCodim {n : ℕ} (hn : 2 ≤ n)
    (Vfam : Fin n → Submodule 𝔽 V) :
    dualGradedDefect Vfam 2 = dualAvgPairwiseCodim Vfam := by
  rw [← gradedDefect_dualAnnihilator, ← avgPairwiseInter_dualAnnihilator]
  exact gradedDefect_two_eq_avgPairwiseInter hn (fun i ↦ (Vfam i).dualAnnihilator)

/-- Identification $A_n^\vee = q^\vee$ for $n \ge 2$. -/
theorem dualGradedDefect_last_eq_dualAvgAllOthersCodim {n : ℕ} (hn : 2 ≤ n)
    (Vfam : Fin n → Submodule 𝔽 V) :
    dualGradedDefect Vfam n = dualAvgAllOthersCodim Vfam := by
  rw [← gradedDefect_dualAnnihilator, ← avgAllOthersInter_dualAnnihilator]
  exact gradedDefect_last_eq_avgAllOthersInter hn (fun i ↦ (Vfam i).dualAnnihilator)

/-- **Dual defect lower bound**: $(n - 1) p^\vee \le \mathrm{def}^\vee(V_1, \ldots, V_n)$ for
$n \ge 2$. -/
theorem mul_dualAvgPairwiseCodim_le_dualDimDefect {n : ℕ} (hn : 2 ≤ n)
    (Vfam : Fin n → Submodule 𝔽 V) :
    ((n : ℝ) - 1) * dualAvgPairwiseCodim Vfam ≤ dualDimDefect Vfam := by
  rw [← avgPairwiseInter_dualAnnihilator, ← dimDefect_dualAnnihilator]
  exact mul_avgPairwiseInter_le_dimDefect hn (fun i ↦ (Vfam i).dualAnnihilator)

/-- **Dual defect upper bound**: $\mathrm{def}^\vee(V_1, \ldots, V_n) \le (n - 1) q^\vee$ for
$n \ge 2$. -/
theorem dualDimDefect_le_mul_dualAvgAllOthersCodim {n : ℕ} (hn : 2 ≤ n)
    (Vfam : Fin n → Submodule 𝔽 V) :
    dualDimDefect Vfam ≤ ((n : ℝ) - 1) * dualAvgAllOthersCodim Vfam := by
  rw [← avgAllOthersInter_dualAnnihilator, ← dimDefect_dualAnnihilator]
  exact dimDefect_le_mul_avgAllOthersInter hn (fun i ↦ (Vfam i).dualAnnihilator)

/-- **Exact dual lower-gap formula**:
$\mathrm{def}^\vee = (n - 1) A_2^\vee + \sum_{k=2}^{n-1} (n - k) B_k^\vee$. -/
theorem dualDimDefect_eq_lower_dualGap_sum {n : ℕ} (hn : 2 ≤ n)
    (Vfam : Fin n → Submodule 𝔽 V) :
    dualDimDefect Vfam =
      ((n : ℝ) - 1) * dualGradedDefect Vfam 2 +
        ∑ k ∈ Finset.Icc 2 (n - 1), ((n - k : ℕ) : ℝ) * dualDefectGap Vfam k := by
  rw [← dimDefect_dualAnnihilator, ← gradedDefect_dualAnnihilator,
    dimDefect_eq_lower_gap_sum hn (fun i ↦ (Vfam i).dualAnnihilator)]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [defectGap_dualAnnihilator]

/-- **Exact dual upper-gap formula**:
$\mathrm{def}^\vee = (n - 1) A_n^\vee - \sum_{k=2}^{n-1} (k - 1) B_k^\vee$. -/
theorem dualDimDefect_eq_upper_dualGap_sum {n : ℕ} (hn : 2 ≤ n)
    (Vfam : Fin n → Submodule 𝔽 V) :
    dualDimDefect Vfam =
      ((n : ℝ) - 1) * dualGradedDefect Vfam n -
        ∑ k ∈ Finset.Icc 2 (n - 1), ((k - 1 : ℕ) : ℝ) * dualDefectGap Vfam k := by
  rw [← dimDefect_dualAnnihilator, ← gradedDefect_dualAnnihilator,
    dimDefect_eq_upper_gap_sum hn (fun i ↦ (Vfam i).dualAnnihilator)]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [defectGap_dualAnnihilator]

/-- **Equality in the dual lower bound**: $\mathrm{def}^\vee = (n - 1) p^\vee$ holds if and only
if $V_i + \bigcap_{j \neq i} V_j = \sum_{j} V_j$ for every $i$. -/
theorem dualDimDefect_eq_lower_bound_iff {n : ℕ} (hn : 2 ≤ n)
    (Vfam : Fin n → Submodule 𝔽 V) :
    dualDimDefect Vfam = ((n : ℝ) - 1) * dualAvgPairwiseCodim Vfam ↔
      ∀ i, Vfam i ⊔ subspaceInter Vfam (Finset.univ.erase i) = ⨆ j, Vfam j := by
  rw [← dimDefect_dualAnnihilator, ← avgPairwiseInter_dualAnnihilator,
    ← gradedDefect_two_eq_avgPairwiseInter hn,
    dimDefect_eq_lower_bound_iff_commonCore hn (fun i ↦ (Vfam i).dualAnnihilator),
    dualAnnihilator_commonCore_iff]

/-- **Equality in the dual upper bound**: $\mathrm{def}^\vee = (n - 1) q^\vee$ holds if and only
if $V_i + \bigcap_{j \neq i} V_j = \sum_{j} V_j$ for every $i$. -/
theorem dualDimDefect_eq_upper_bound_iff {n : ℕ} (hn : 2 ≤ n)
    (Vfam : Fin n → Submodule 𝔽 V) :
    dualDimDefect Vfam = ((n : ℝ) - 1) * dualAvgAllOthersCodim Vfam ↔
      ∀ i, Vfam i ⊔ subspaceInter Vfam (Finset.univ.erase i) = ⨆ j, Vfam j := by
  rw [← dimDefect_dualAnnihilator, ← avgAllOthersInter_dualAnnihilator,
    ← gradedDefect_last_eq_avgAllOthersInter hn,
    dimDefect_eq_upper_bound_iff_commonCore hn (fun i ↦ (Vfam i).dualAnnihilator),
    dualAnnihilator_commonCore_iff]

/-- Under dual equality ($V_i + \bigcap_{j \neq i} V_j = T$ for all $i$), every dual graded
defect equals $A_k^\vee = \mathrm{codim}(T)$ for $2 \le k \le n$. -/
theorem dualGradedDefect_eq_subspaceCodim_of_dualEquality {n k : ℕ} (hn : 2 ≤ n)
    (hk2 : 2 ≤ k) (hkn : k ≤ n) {Vfam : Fin n → Submodule 𝔽 V}
    (h : ∀ i, Vfam i ⊔ subspaceInter Vfam (Finset.univ.erase i) = ⨆ j, Vfam j) :
    dualGradedDefect Vfam k = subspaceCodim (⨆ j, Vfam j) := by
  rw [← gradedDefect_dualAnnihilator,
    gradedDefect_eq_finrank_commonCore hn hk2 hkn ((dualAnnihilator_commonCore_iff Vfam).mpr h),
    commonCore_dualAnnihilator, finrank_dualAnnihilator_eq_subspaceCodim]

/-- Under dual equality ($V_i + \bigcap_{j \neq i} V_j = T$ for all $i$), the dual total defect
equals $\mathrm{def}^\vee = (n - 1)\mathrm{codim}(T)$. -/
theorem dualDimDefect_eq_mul_subspaceCodim_of_dualEquality {n : ℕ} (hn : 2 ≤ n)
    {Vfam : Fin n → Submodule 𝔽 V}
    (h : ∀ i, Vfam i ⊔ subspaceInter Vfam (Finset.univ.erase i) = ⨆ j, Vfam j) :
    dualDimDefect Vfam = ((n : ℝ) - 1) * subspaceCodim (⨆ j, Vfam j) := by
  rw [← dimDefect_dualAnnihilator,
    dimDefect_eq_mul_finrank_commonCore hn ((dualAnnihilator_commonCore_iff Vfam).mpr h),
    commonCore_dualAnnihilator, finrank_dualAnnihilator_eq_subspaceCodim]

end DualHierarchy

end Papers.arxiv_2610_06739
