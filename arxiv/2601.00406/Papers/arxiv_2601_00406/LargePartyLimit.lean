module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simran Sain, Siddharth Dwivedi,
   "Large-party limit of topological entanglement entropy in Chern-Simons theory",
   arXiv:2601.00406 (v1), https://arxiv.org/abs/2601.00406, DOI:
   https://doi.org/10.1007/JHEP05(2026)295. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00406.TorusLinkState

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card

/-!
# Large-Party Limit of Topological Entanglement Entropy

Formalization under standard Lean axioms of Section 2.1 (Eqs. (2.12)–(2.15), Result-1, and
Result-2) together with the $SU(N)_k$ integrable-representation count and Abelian corner sectors
(Eqs. (1.6) and (2.16)) from Sain and Dwivedi (`arXiv:2601.00406v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2601_00406

open CategoryTheory Filter
open scoped BigOperators Topology

/-! ### 1. Quantum Dimension Lower Bound and Abelian Anyons -/

section AbelianAnyons

variable {I : Type*} [Fintype I] [DecidableEq I] (M : ModularFusionRing I)

/-- Every simple object in a modular fusion ring has quantum dimension at least $1$. -/
theorem one_le_qdim (P : I) : 1 ≤ M.qdim P := by
  have hle : (M.fusion P (M.dual P) M.unit : ℝ) * M.qdim M.unit ≤
      ∑ m : I, (M.fusion P (M.dual P) m : ℝ) * M.qdim m :=
    Finset.single_le_sum (fun m _ ↦ mul_nonneg (Nat.cast_nonneg _) (M.qdim_pos m).le)
      (Finset.mem_univ M.unit)
  rw [M.fusion_dual, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), Nat.cast_one, M.qdim_unit,
    mul_one, ← M.qdim_mul P (M.dual P), M.qdim_dual] at hle
  nlinarith [M.qdim_pos P]

/-- The finite set of Abelian anyons in `M`, i.e., simple objects with $\dim_q P = 1$. -/
def abelianAnyons : Finset I :=
  @Finset.filter I (fun P ↦ M.qdim P = 1) (Classical.decPred _) Finset.univ
/-- Definitional unfolding of `abelianAnyons`. -/
theorem abelianAnyons_def : abelianAnyons M =
    @Finset.filter I (fun P ↦ M.qdim P = 1) (Classical.decPred _) Finset.univ := by rfl
/-- Membership characterization for `abelianAnyons`. -/
@[simp] theorem mem_abelianAnyons_iff (P : I) : P ∈ abelianAnyons M ↔ M.qdim P = 1 := by
  rw [abelianAnyons_def, @Finset.mem_filter I _ (Classical.decPred _)]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ P, h⟩⟩

/-- The vacuum unit object is always an Abelian anyon. -/
theorem unit_mem_abelianAnyons : M.unit ∈ abelianAnyons M :=
  (mem_abelianAnyons_iff M M.unit).mpr M.qdim_unit
/-- The set of Abelian anyons is always nonempty. -/
theorem abelianAnyons_nonempty : (abelianAnyons M).Nonempty := ⟨M.unit, unit_mem_abelianAnyons M⟩
/-- There is at least one Abelian anyon. -/
theorem card_abelianAnyons_pos : 0 < (abelianAnyons M).card :=
  Finset.card_pos.mpr (abelianAnyons_nonempty M)
/-- Every non-Abelian anyon has quantum dimension strictly greater than $1$. -/
theorem one_lt_qdim_of_not_mem_abelianAnyons {P : I} (hP : P ∉ abelianAnyons M) : 1 < M.qdim P :=
  lt_of_le_of_ne (one_le_qdim M P) (Ne.symm (mt (mem_abelianAnyons_iff M P).mpr hP))
/-- Duality preserves the Abelian anyon locus. -/
theorem dual_mem_abelianAnyons_iff (P : I) :
    M.dual P ∈ abelianAnyons M ↔ P ∈ abelianAnyons M := by
  rw [mem_abelianAnyons_iff, mem_abelianAnyons_iff, M.qdim_dual]

end AbelianAnyons

/-! ### 2. Rescaled Denominator and Large-Party Limits (Eqs. (2.12)–(2.15), Result-1) -/

section LargePartyLimits

variable {I : Type*} [Fintype I] [DecidableEq I]
variable (M : ModularFusionRing I) (X : Matrix I I ℂ) (Tpow : I → ℂ)

/-- Total sector weight $\sum_{P \in \mathrm{Abelian}} M_P$ summed over all Abelian anyons. -/
def abelianTotalWeight : ℝ := ∑ P ∈ abelianAnyons M, sectorWeight M X Tpow P
/-- Definitional unfolding of `abelianTotalWeight`. -/
theorem abelianTotalWeight_def :
    abelianTotalWeight M X Tpow = ∑ P ∈ abelianAnyons M, sectorWeight M X Tpow P := by rfl
/-- Nonnegativity of `abelianTotalWeight`. -/
theorem abelianTotalWeight_nonneg : 0 ≤ abelianTotalWeight M X Tpow :=
  Finset.sum_nonneg fun P _ ↦ sectorWeight_nonneg M X Tpow P

/-- For every party number $d$, `abelianTotalWeight` is bounded above by `normFactor`. -/
theorem abelianTotalWeight_le_normFactor (d : ℕ) :
    abelianTotalWeight M X Tpow ≤ normFactor M X Tpow d := by
  have heq : ∑ P ∈ abelianAnyons M, sectorWeight M X Tpow P =
      ∑ P ∈ abelianAnyons M, sectorWeight M X Tpow P / (M.qdim P) ^ (2 * (d - 1)) :=
    Finset.sum_congr rfl fun P hP ↦ by rw [(mem_abelianAnyons_iff M P).mp hP, one_pow, div_one]
  rw [abelianTotalWeight_def, normFactor_def, heq]
  exact Finset.sum_le_univ_sum_of_nonneg fun P ↦
    div_nonneg (sectorWeight_nonneg M X Tpow P) (pow_nonneg (M.qdim_pos P).le _)

/-- Positivity of `abelianTotalWeight` implies positivity of `normFactor` for every $d$. -/
theorem normFactor_pos_of_abelianTotalWeight_pos (htot : 0 < abelianTotalWeight M X Tpow)
    (d : ℕ) : 0 < normFactor M X Tpow d :=
  lt_of_lt_of_le htot (abelianTotalWeight_le_normFactor M X Tpow d)

/-- Rescaled denominator $\sum_P M_P (\dim_q R / \dim_q P)^{2(d - 1)}$ from Eq. (2.12). -/
def rescaledDenom (d : ℕ) (R : I) : ℝ :=
  ∑ P : I, sectorWeight M X Tpow P * (M.qdim R / M.qdim P) ^ (2 * (d - 1))
/-- Definitional unfolding of `rescaledDenom`. -/
theorem rescaledDenom_def (d : ℕ) : rescaledDenom M X Tpow d = fun R ↦
    ∑ P : I, sectorWeight M X Tpow P * (M.qdim R / M.qdim P) ^ (2 * (d - 1)) := by rfl
/-- Evaluation of `rescaledDenom`. -/
@[simp] theorem rescaledDenom_apply (d : ℕ) (R : I) : rescaledDenom M X Tpow d R =
    ∑ P : I, sectorWeight M X Tpow P * (M.qdim R / M.qdim P) ^ (2 * (d - 1)) := by rfl
/-- Nonnegativity of `rescaledDenom`. -/
theorem rescaledDenom_nonneg (d : ℕ) (R : I) : 0 ≤ rescaledDenom M X Tpow d R :=
  Finset.sum_nonneg fun P _ ↦ mul_nonneg (sectorWeight_nonneg M X Tpow P)
    (pow_nonneg (div_nonneg (M.qdim_pos R).le (M.qdim_pos P).le) _)

/-- Algebraic relation between `rescaledDenom` and `normFactor`. -/
theorem rescaledDenom_eq_mul_normFactor (d : ℕ) (R : I) :
    rescaledDenom M X Tpow d R = (M.qdim R) ^ (2 * (d - 1)) * normFactor M X Tpow d := by
  rw [rescaledDenom_apply, normFactor_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun P _ ↦ by rw [div_pow]; ring

/-- For an Abelian sector $R$, `rescaledDenom d R` coincides with `normFactor d`. -/
theorem rescaledDenom_eq_normFactor_of_mem_abelian (d : ℕ) {R : I} (hR : R ∈ abelianAnyons M) :
    rescaledDenom M X Tpow d R = normFactor M X Tpow d := by
  rw [rescaledDenom_eq_mul_normFactor, (mem_abelianAnyons_iff M R).mp hR, one_pow, one_mul]

/-- Decomposition of `normFactor` into Abelian and non-Abelian sectors. -/
theorem normFactor_eq_abelian_add_nonAbelian (d : ℕ) :
    normFactor M X Tpow d = abelianTotalWeight M X Tpow + ∑ P ∈ Finset.univ \ abelianAnyons M,
      sectorWeight M X Tpow P / (M.qdim P) ^ (2 * (d - 1)) := by
  rw [normFactor_def, abelianTotalWeight_def,
    ← Finset.sum_sdiff (Finset.subset_univ (abelianAnyons M)), add_comm]
  congr 1; exact Finset.sum_congr rfl fun P hP ↦ by
    rw [(mem_abelianAnyons_iff M P).mp hP, one_pow, div_one]

/-- Decomposition of `rescaledDenom` into Abelian and non-Abelian sums as in Section 2.1. -/
theorem rescaledDenom_eq_abelian_add_nonAbelian (d : ℕ) (R : I) :
    rescaledDenom M X Tpow d R =
      (∑ P ∈ abelianAnyons M, sectorWeight M X Tpow P * (M.qdim R) ^ (2 * (d - 1))) +
        ∑ P ∈ Finset.univ \ abelianAnyons M,
          sectorWeight M X Tpow P * (M.qdim R / M.qdim P) ^ (2 * (d - 1)) := by
  rw [rescaledDenom_apply, ← Finset.sum_sdiff (Finset.subset_univ (abelianAnyons M)), add_comm]
  congr 1; exact Finset.sum_congr rfl fun P hP ↦ by rw [(mem_abelianAnyons_iff M P).mp hP, div_one]

/-- Eq. (2.12): $\lambda_R = M_R / \sum_P M_P (\dim_q R / \dim_q P)^{2(d - 1)}$. -/
theorem eigenvalueDist_eq_div_rescaledDenom (d : ℕ) (R : I) :
    eigenvalueDist M X Tpow d R = sectorWeight M X Tpow R / rescaledDenom M X Tpow d R := by
  rw [eigenvalueDist_apply, rescaledDenom_eq_mul_normFactor, div_div]

private lemma tendsto_two_mul_sub_one_atTop : Tendsto (fun d : ℕ ↦ 2 * (d - 1)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun d hd ↦ by omega⟩

/-- Asymptotic limit of the normalization factor:
$\lim_{d \to \infty} \mathrm{NF} = \sum_{P \in \mathrm{Abelian}} M_P$. -/
theorem tendsto_normFactor_atTop :
    Tendsto (fun d : ℕ ↦ normFactor M X Tpow d) atTop (𝓝 (abelianTotalWeight M X Tpow)) := by
  have hsum : Tendsto (fun d : ℕ ↦ ∑ P ∈ Finset.univ \ abelianAnyons M,
      sectorWeight M X Tpow P / (M.qdim P) ^ (2 * (d - 1)))
      atTop (𝓝 (∑ _P ∈ Finset.univ \ abelianAnyons M, (0 : ℝ))) := by
    refine tendsto_finsetSum _ fun P hP ↦ ?_
    have hq := one_lt_qdim_of_not_mem_abelianAnyons M (Finset.mem_sdiff.mp hP).2
    have hterm : Tendsto (fun d : ℕ ↦ sectorWeight M X Tpow P *
        ((M.qdim P)⁻¹) ^ (2 * (d - 1))) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using ((tendsto_pow_atTop_nhds_zero_of_lt_one
        (inv_nonneg.mpr (M.qdim_pos P).le) (inv_lt_one_of_one_lt₀ hq)).comp
        tendsto_two_mul_sub_one_atTop).const_mul (sectorWeight M X Tpow P)
    exact hterm.congr fun d ↦ by rw [div_eq_mul_inv, inv_pow]
  simp only [Finset.sum_const_zero] at hsum
  simp_rw [normFactor_eq_abelian_add_nonAbelian]
  simpa only [add_zero] using (tendsto_const_nhds (x := abelianTotalWeight M X Tpow)).add hsum

/-- Eq. (2.14), Abelian branch: for $R \in \mathrm{Abelian}$,
`rescaledDenom d R → abelianTotalWeight` as $d \to \infty$. -/
theorem tendsto_rescaledDenom_abelian {R : I} (hR : R ∈ abelianAnyons M) :
    Tendsto (fun d : ℕ ↦ rescaledDenom M X Tpow d R) atTop (𝓝 (abelianTotalWeight M X Tpow)) :=
  (tendsto_normFactor_atTop M X Tpow).congr fun d ↦
    (rescaledDenom_eq_normFactor_of_mem_abelian M X Tpow d hR).symm

/-- Eq. (2.14), non-Abelian branch: when $0 < \sum_{P \in \mathrm{Abelian}} M_P$ and
$R \notin \mathrm{Abelian}$, `rescaledDenom d R → ∞` as $d \to \infty$. -/
theorem tendsto_rescaledDenom_nonAbelian (htot : 0 < abelianTotalWeight M X Tpow) {R : I}
    (hR : R ∉ abelianAnyons M) : Tendsto (fun d : ℕ ↦ rescaledDenom M X Tpow d R) atTop atTop := by
  have hpow : Tendsto (fun d : ℕ ↦ (M.qdim R) ^ (2 * (d - 1)) * abelianTotalWeight M X Tpow)
      atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_qdim_of_not_mem_abelianAnyons M hR)).comp
      tendsto_two_mul_sub_one_atTop).atTop_mul_const htot
  refine tendsto_atTop_mono (fun d ↦ ?_) hpow
  rw [rescaledDenom_eq_mul_normFactor]
  exact mul_le_mul_of_nonneg_left (abelianTotalWeight_le_normFactor M X Tpow d)
    (pow_nonneg (M.qdim_pos R).le _)

/-- Large-party limiting eigenvalue $\lambda_P^{\mathrm{LP}}$ from Eq. (2.15). -/
def lpEigenvalue (P : I) : ℝ :=
  @ite ℝ (M.qdim P = 1) (Classical.propDecidable _)
    (sectorWeight M X Tpow P / abelianTotalWeight M X Tpow) 0
/-- Definitional unfolding of `lpEigenvalue`. -/
theorem lpEigenvalue_def : lpEigenvalue M X Tpow = fun P ↦
    @ite ℝ (M.qdim P = 1) (Classical.propDecidable _)
      (sectorWeight M X Tpow P / abelianTotalWeight M X Tpow) 0 := by rfl
/-- Evaluation of `lpEigenvalue`. -/
@[simp] theorem lpEigenvalue_apply (P : I) : lpEigenvalue M X Tpow P =
    @ite ℝ (M.qdim P = 1) (Classical.propDecidable _)
      (sectorWeight M X Tpow P / abelianTotalWeight M X Tpow) 0 := by rfl

/-- Evaluation of `lpEigenvalue` on an Abelian sector $P \in \mathrm{Abelian}$. -/
theorem lpEigenvalue_of_mem_abelian {P : I} (hP : P ∈ abelianAnyons M) :
    lpEigenvalue M X Tpow P = sectorWeight M X Tpow P / abelianTotalWeight M X Tpow := by
  rw [lpEigenvalue_apply, ite_eq_left_iff.mpr fun h ↦ (h ((mem_abelianAnyons_iff M P).mp
    hP)).elim]

/-- Vanishing of `lpEigenvalue` on non-Abelian sectors $P \notin \mathrm{Abelian}$. -/
theorem lpEigenvalue_of_not_mem_abelian {P : I} (hP : P ∉ abelianAnyons M) :
    lpEigenvalue M X Tpow P = 0 := by
  rw [lpEigenvalue_apply, ite_eq_right_iff.mpr fun h ↦ (hP ((mem_abelianAnyons_iff M P).mpr
    h)).elim]

/-- Nonnegativity of `lpEigenvalue`. -/
theorem lpEigenvalue_nonneg (P : I) : 0 ≤ lpEigenvalue M X Tpow P := by
  rw [lpEigenvalue_apply]; split_ifs
  · exact div_nonneg (sectorWeight_nonneg M X Tpow P) (abelianTotalWeight_nonneg M X Tpow)
  · exact le_rfl

/-- Total mass of `lpEigenvalue` equals $1$ whenever $0 < \sum_{P \in \mathrm{Abelian}} M_P$. -/
theorem sum_lpEigenvalue (htot : 0 < abelianTotalWeight M X Tpow) :
    ∑ P : I, lpEigenvalue M X Tpow P = 1 := by
  rw [← Finset.sum_sdiff (Finset.subset_univ (abelianAnyons M))]
  have h0 : ∑ P ∈ Finset.univ \ abelianAnyons M, lpEigenvalue M X Tpow P = 0 :=
    Finset.sum_eq_zero fun P hP ↦ lpEigenvalue_of_not_mem_abelian M X Tpow
      (Finset.mem_sdiff.mp hP).2
  have hcongr : ∑ P ∈ abelianAnyons M, lpEigenvalue M X Tpow P =
      ∑ P ∈ abelianAnyons M, sectorWeight M X Tpow P / abelianTotalWeight M X Tpow :=
    Finset.sum_congr rfl fun P hP ↦ lpEigenvalue_of_mem_abelian M X Tpow hP
  rw [h0, zero_add, hcongr, ← Finset.sum_div, ← abelianTotalWeight_def, div_self htot.ne']

/-- When $0 < \sum_{P \in \mathrm{Abelian}} M_P$, `lpEigenvalue` is a probability distribution. -/
theorem isProbDist_lpEigenvalue (htot : 0 < abelianTotalWeight M X Tpow) :
    ProbabilityTheory.IsProbDist (lpEigenvalue M X Tpow) :=
  ProbabilityTheory.isProbDist_iff.mpr
    ⟨lpEigenvalue_nonneg M X Tpow, sum_lpEigenvalue M X Tpow htot⟩

/-- **Result-1 (Eigenvalue Limit)**: when $0 < \sum_{P \in \mathrm{Abelian}} M_P$, each
eigenvalue $\lambda_R(d)$ converges to $\lambda_R^{\mathrm{LP}}$ as $d \to \infty$. -/
theorem tendsto_eigenvalueDist_atTop (htot : 0 < abelianTotalWeight M X Tpow) (R : I) :
    Tendsto (fun d : ℕ ↦ eigenvalueDist M X Tpow d R) atTop (𝓝 (lpEigenvalue M X Tpow R)) := by
  simp_rw [eigenvalueDist_eq_div_rescaledDenom]
  by_cases hR : R ∈ abelianAnyons M
  · rw [lpEigenvalue_of_mem_abelian M X Tpow hR]
    exact tendsto_const_nhds.div (tendsto_rescaledDenom_abelian M X Tpow hR) htot.ne'
  · rw [lpEigenvalue_of_not_mem_abelian M X Tpow hR]
    exact tendsto_const_nhds.div_atTop (tendsto_rescaledDenom_nonAbelian M X Tpow htot hR)

/-- Large-party limiting topological entanglement entropy $\mathrm{EE}_{\mathrm{LP}}$. -/
def largePartyEntropy : ℝ := InformationTheory.finiteShannonEntropy (lpEigenvalue M X Tpow)
/-- Definitional unfolding of `largePartyEntropy`. -/
theorem largePartyEntropy_def :
    largePartyEntropy M X Tpow = InformationTheory.finiteShannonEntropy (lpEigenvalue M X Tpow) :=
  by rfl

/-- Only Abelian anyons contribute to `largePartyEntropy`. -/
theorem largePartyEntropy_eq_sum_abelian :
    largePartyEntropy M X Tpow =
      -∑ P ∈ abelianAnyons M, lpEigenvalue M X Tpow P * Real.log (lpEigenvalue M X Tpow P) := by
  rw [largePartyEntropy_def, InformationTheory.finiteShannonEntropy_def]
  congr 1; rw [← Finset.sum_sdiff (Finset.subset_univ (abelianAnyons M))]
  have h0 : ∑ P ∈ Finset.univ \ abelianAnyons M,
      lpEigenvalue M X Tpow P * Real.log (lpEigenvalue M X Tpow P) = 0 :=
    Finset.sum_eq_zero fun P hP ↦ by
      rw [lpEigenvalue_of_not_mem_abelian M X Tpow (Finset.mem_sdiff.mp hP).2, zero_mul]
  rw [h0, zero_add]

/-- **Result-1 (Shannon Entropy Limit)**: as $d \to \infty$, the Shannon entropy of
`eigenvalueDist M X Tpow d` converges to `largePartyEntropy M X Tpow`. -/
theorem tendsto_finiteShannonEntropy_eigenvalueDist (htot : 0 < abelianTotalWeight M X Tpow) :
    Tendsto (fun d : ℕ ↦ InformationTheory.finiteShannonEntropy (eigenvalueDist M X Tpow d))
      atTop (𝓝 (largePartyEntropy M X Tpow)) := by
  simp_rw [largePartyEntropy_def, InformationTheory.finiteShannonEntropy_eq_sum_negMulLog]
  exact tendsto_finsetSum _ fun P _ ↦
    (Real.continuous_negMulLog.tendsto _).comp (tendsto_eigenvalueDist_atTop M X Tpow htot P)

/-- **Result-1 (Reduced Density Matrix Entropy Limit)**: for any sequence of nontrivial
bipartitions $\Lambda_d \subset \mathrm{Fin}\,d$ ($d \ge 2$), the von Neumann entropy of
`reducedDensityMatrixE` converges to `largePartyEntropy M X Tpow` as $d \to \infty$. -/
theorem tendsto_vonNeumannEntropy_reducedDensityMatrixE
    (htot : 0 < abelianTotalWeight M X Tpow) (Λ : (d : ℕ) → Finset (Fin d))
    (hΛ : ∀ d ≥ 2, (Λ d).Nonempty ∧ (Finset.univ \ Λ d).Nonempty) :
    Tendsto (fun d : ℕ ↦ if hd : 2 ≤ d then
        (reducedDensityMatrixE M X Tpow d (by omega) (Λ d)).vonNeumannEntropy else 0)
      atTop (𝓝 (largePartyEntropy M X Tpow)) := by
  refine (tendsto_finiteShannonEntropy_eigenvalueDist M X Tpow htot).congr'
    (Filter.eventually_atTop.mpr ⟨2, fun d hd ↦ ?_⟩)
  dsimp only; split_ifs with h'
  · exact (vonNeumannEntropy_reducedDensityMatrixE M X Tpow d (by omega)
      (hΛ d hd).1 (hΛ d hd).2).symm
  · exact (h' hd).elim

end LargePartyLimits

/-! ### 3. Result-2: Upper Bound by Number of Abelian Anyons -/

section EntropyBound

variable {I : Type*} [Fintype I] [DecidableEq I]
variable (M : ModularFusionRing I) (X : Matrix I I ℂ) (Tpow : I → ℂ)

private lemma isProbDist_lpEigenvalue_restrict (htot : 0 < abelianTotalWeight M X Tpow) :
    ProbabilityTheory.IsProbDist (fun P : ↥(abelianAnyons M) ↦ lpEigenvalue M X Tpow P.1) := by
  refine ProbabilityTheory.isProbDist_iff.mpr ⟨fun P ↦ lpEigenvalue_nonneg M X Tpow P.1, ?_⟩
  rw [Finset.sum_coe_sort (abelianAnyons M) (lpEigenvalue M X Tpow),
    ← add_zero (∑ P ∈ abelianAnyons M, lpEigenvalue M X Tpow P)]
  have h0 : ∑ P ∈ Finset.univ \ abelianAnyons M, lpEigenvalue M X Tpow P = 0 :=
    Finset.sum_eq_zero fun P hP ↦ lpEigenvalue_of_not_mem_abelian M X Tpow
      (Finset.mem_sdiff.mp hP).2
  rw [← h0, add_comm, Finset.sum_sdiff (Finset.subset_univ (abelianAnyons M)),
    sum_lpEigenvalue M X Tpow htot]

private lemma largePartyEntropy_eq_finiteShannonEntropy_restrict :
    largePartyEntropy M X Tpow = InformationTheory.finiteShannonEntropy
      (fun P : ↥(abelianAnyons M) ↦ lpEigenvalue M X Tpow P.1) := by
  rw [largePartyEntropy_eq_sum_abelian, InformationTheory.finiteShannonEntropy_def,
    Finset.sum_coe_sort (abelianAnyons M) (fun P ↦
      lpEigenvalue M X Tpow P * Real.log (lpEigenvalue M X Tpow P))]

/-- **Result-2 (Nonnegativity)**: $0 \le \mathrm{EE}_{\mathrm{LP}}$. -/
theorem largePartyEntropy_nonneg (htot : 0 < abelianTotalWeight M X Tpow) :
    0 ≤ largePartyEntropy M X Tpow := by
  rw [largePartyEntropy_def]
  exact InformationTheory.finiteShannonEntropy_nonneg (isProbDist_lpEigenvalue M X Tpow htot)

/-- **Result-2 (Upper Bound)**: $\mathrm{EE}_{\mathrm{LP}} \le \ln |\mathrm{Abelian}|$. -/
theorem largePartyEntropy_le_log_card_abelian (htot : 0 < abelianTotalWeight M X Tpow) :
    largePartyEntropy M X Tpow ≤ Real.log ((abelianAnyons M).card) := by
  rw [largePartyEntropy_eq_finiteShannonEntropy_restrict, ← Fintype.card_coe (abelianAnyons M)]
  exact InformationTheory.finiteShannonEntropy_le_log_card
    (isProbDist_lpEigenvalue_restrict M X Tpow htot)

/-- Equality characterization for Result-2: $\mathrm{EE}_{\mathrm{LP}} = \ln |\mathrm{Abelian}|$
if and only if $\lambda^{\mathrm{LP}}$ is uniform on `abelianAnyons M`. -/
theorem largePartyEntropy_eq_log_card_abelian_iff (htot : 0 < abelianTotalWeight M X Tpow) :
    largePartyEntropy M X Tpow = Real.log ((abelianAnyons M).card) ↔
      ∀ P ∈ abelianAnyons M, lpEigenvalue M X Tpow P = ((abelianAnyons M).card : ℝ)⁻¹ := by
  rw [largePartyEntropy_eq_finiteShannonEntropy_restrict, ← Fintype.card_coe (abelianAnyons M),
    InformationTheory.finiteShannonEntropy_eq_log_card_iff
      (isProbDist_lpEigenvalue_restrict M X Tpow htot), Fintype.card_coe, Subtype.forall]

/-- If all Abelian sector weights $M_P$ are equal (with positive total weight), then
$\mathrm{EE}_{\mathrm{LP}} = \ln |\mathrm{Abelian}|$. -/
theorem largePartyEntropy_eq_log_card_of_const_abelianWeight
    (htot : 0 < abelianTotalWeight M X Tpow)
    (hconst : ∀ P ∈ abelianAnyons M, ∀ Q ∈ abelianAnyons M,
      sectorWeight M X Tpow P = sectorWeight M X Tpow Q) :
    largePartyEntropy M X Tpow = Real.log ((abelianAnyons M).card) := by
  rw [largePartyEntropy_eq_log_card_abelian_iff M X Tpow htot]
  intro P hP
  have hsum : abelianTotalWeight M X Tpow = (abelianAnyons M).card * sectorWeight M X Tpow P := by
    rw [abelianTotalWeight_def, Finset.sum_congr rfl fun Q hQ ↦ hconst Q hQ P hP,
      Finset.sum_const, nsmul_eq_mul]
  have hwpos : sectorWeight M X Tpow P ≠ 0 := fun h0 ↦
    htot.ne' (by rw [h0, mul_zero] at hsum; exact hsum)
  rw [lpEigenvalue_of_mem_abelian M X Tpow hP, hsum, div_mul_cancel_right₀ hwpos]

/-- If every Abelian sector weight equals a positive constant $c$, then
$\mathrm{EE}_{\mathrm{LP}} = \ln |\mathrm{Abelian}|$. -/
theorem largePartyEntropy_eq_log_card_of_abelianWeight_eq {c : ℝ} (hc : 0 < c)
    (hconst : ∀ P ∈ abelianAnyons M, sectorWeight M X Tpow P = c) :
    largePartyEntropy M X Tpow = Real.log ((abelianAnyons M).card) := by
  have htot : 0 < abelianTotalWeight M X Tpow := by
    rw [abelianTotalWeight_def]
    exact Finset.sum_pos (fun P hP ↦ by rw [hconst P hP]; exact hc) (abelianAnyons_nonempty M)
  exact largePartyEntropy_eq_log_card_of_const_abelianWeight M X Tpow htot
    fun P hP Q hQ ↦ (hconst P hP).trans (hconst Q hQ).symm

end EntropyBound

/-! ### 4. $SU(N)_k$ Integrable Representations and Abelian Corners (Eqs. (1.6) & (2.16)) -/

section SUNIntegrableAlcove

/-- Integrable representations $[a_1, \dots, a_{N-1}]$ of $SU(N)$ at level $k$ satisfying
$a_1 + \dots + a_{N-1} \le k$ and $a_i \ge 0$ (Eq. (1.6)). -/
def suNIntegrableAlcove (N k : ℕ) : Type :=
  {a : Fin (N - 1) → ℕ // ∑ i : Fin (N - 1), a i ≤ k}
/-- Definitional unfolding of `suNIntegrableAlcove`. -/
theorem suNIntegrableAlcove_def (N k : ℕ) :
    suNIntegrableAlcove N k = {a : Fin (N - 1) → ℕ // ∑ i : Fin (N - 1), a i ≤ k} := by rfl
/-- Constructor for `suNIntegrableAlcove`. -/
def suNIntegrableAlcove.mk {N k : ℕ} (a : Fin (N - 1) → ℕ)
    (ha : ∑ i : Fin (N - 1), a i ≤ k) : suNIntegrableAlcove N k := ⟨a, ha⟩
/-- Dynkin label tuple $[a_1, \dots, a_{N-1}]$ of an $SU(N)_k$ integrable representation. -/
def suNIntegrableAlcove.dynkin {N k : ℕ} (R : suNIntegrableAlcove N k) : Fin (N - 1) → ℕ := R.1
/-- Evaluation of `dynkin` on `suNIntegrableAlcove.mk`. -/
@[simp] theorem suNIntegrableAlcove.dynkin_mk {N k : ℕ} (a : Fin (N - 1) → ℕ)
    (ha : ∑ i : Fin (N - 1), a i ≤ k) : (suNIntegrableAlcove.mk a ha).dynkin = a := by rfl
/-- Level bound $\sum_i a_i \le k$ for an element of `suNIntegrableAlcove N k`. -/
theorem suNIntegrableAlcove.sum_le {N k : ℕ} (R : suNIntegrableAlcove N k) :
    ∑ i : Fin (N - 1), R.dynkin i ≤ k := R.2
/-- Extensionality for `suNIntegrableAlcove`. -/
theorem suNIntegrableAlcove.ext {N k : ℕ} {R₁ R₂ : suNIntegrableAlcove N k}
    (h : R₁.dynkin = R₂.dynkin) : R₁ = R₂ := Subtype.ext h

/-- Decidable equality on `suNIntegrableAlcove N k`. -/
instance instDecidableEqSuNIntegrableAlcove (N k : ℕ) : DecidableEq (suNIntegrableAlcove N k) :=
  fun x y ↦ decidable_of_iff (x.dynkin = y.dynkin)
    ⟨suNIntegrableAlcove.ext, congrArg suNIntegrableAlcove.dynkin⟩

/-- Finite-type instance on `suNIntegrableAlcove N k`. -/
instance instFintypeSuNIntegrableAlcove (N k : ℕ) : Fintype (suNIntegrableAlcove N k) :=
  let e : {b : Fin (N - 1) → Fin (k + 1) // ∑ i, (b i : ℕ) ≤ k} ≃ suNIntegrableAlcove N k :=
    { toFun := fun b ↦ suNIntegrableAlcove.mk (fun i ↦ (b.1 i).1) b.2
      invFun := fun R ↦ ⟨fun i ↦ ⟨R.dynkin i, Nat.lt_succ_of_le
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
          R.sum_le)⟩, by simpa using R.sum_le⟩
      left_inv := fun b ↦ Subtype.ext (funext fun i ↦
        Fin.ext (by dsimp only; rw [suNIntegrableAlcove.dynkin_mk]))
      right_inv := fun R ↦ suNIntegrableAlcove.ext (by
        dsimp only; rw [suNIntegrableAlcove.dynkin_mk]) }
  Fintype.ofEquiv _ e

private def suNAlcoveEquivSym (N k : ℕ) :
    suNIntegrableAlcove N k ≃ Sym (Fin ((N - 1) + 1)) k :=
  let eSum : suNIntegrableAlcove N k ≃
      {b : Fin ((N - 1) + 1) → ℕ // ∑ i : Fin ((N - 1) + 1), b i = k} :=
    { toFun := fun R ↦ ⟨Fin.snoc R.dynkin (k - ∑ i, R.dynkin i), by
        rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact Nat.add_sub_of_le R.sum_le⟩
      invFun := fun b ↦ suNIntegrableAlcove.mk (Fin.init b.1) (by
        have hb := b.2; rw [Fin.sum_univ_castSucc] at hb
        change (∑ i : Fin (N - 1), Fin.init b.1 i) + b.1 (Fin.last (N - 1)) = k at hb; omega)
      left_inv := fun R ↦ suNIntegrableAlcove.ext (by
        dsimp only; rw [suNIntegrableAlcove.dynkin_mk]
        exact Fin.init_snoc (α := fun _ ↦ ℕ) _ R.dynkin)
      right_inv := fun b ↦ Subtype.ext (by
        have hb := b.2; rw [Fin.sum_univ_castSucc] at hb
        have hlast : k - ∑ i : Fin (N - 1), Fin.init b.1 i = b.1 (Fin.last (N - 1)) := by
          change (∑ i : Fin (N - 1), b.1 (Fin.castSucc i)) + b.1 (Fin.last (N - 1)) = k at hb
          change k - ∑ i : Fin (N - 1), b.1 (Fin.castSucc i) = b.1 (Fin.last (N - 1)); omega
        have hsnoc : Fin.snoc (Fin.init b.1) (k - ∑ i : Fin (N - 1), Fin.init b.1 i) = b.1 := by
          rw [hlast]; exact Fin.snoc_init_self b.1
        dsimp only; simpa [suNIntegrableAlcove.dynkin_mk] using hsnoc) }
  eSum.trans (Sym.equivNatSumOfFintype (Fin ((N - 1) + 1)) k).symm

/-- Number of integrable representations of $SU(N)$ at level $k$ equals
$\binom{k + N - 1}{N - 1}$. -/
theorem suNIntegrableAlcove_card (N k : ℕ) (_hN : 1 ≤ N) :
    Fintype.card (suNIntegrableAlcove N k) = Nat.choose (k + N - 1) (N - 1) := by
  rw [Fintype.card_congr (suNAlcoveEquivSym N k), Sym.card_sym_eq_choose, Fintype.card_fin,
    show N - 1 + 1 + k - 1 = k + (N - 1) by omega,
    ← Nat.choose_symm (Nat.le_add_right k (N - 1)), Nat.add_sub_cancel_left,
    show k + (N - 1) = k + N - 1 by omega]

/-- Sum of the Dynkin labels of the $j$-th Abelian corner is at most $k$. -/
theorem suNAbelianCorner_sum_le (N k : ℕ) (j : Fin N) :
    ∑ i : Fin (N - 1), (if i.1 + 1 = j.1 then k else 0) ≤ k := by
  by_cases hj : j.1 = 0
  · rw [Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega]; exact Nat.zero_le k
  · let i₀ : Fin (N - 1) := ⟨j.1 - 1, by have := j.isLt; omega⟩
    rw [Finset.sum_eq_single i₀]
    · have h1 : i₀.1 + 1 = j.1 := by dsimp [i₀]; omega
      simp [h1]
    · intro i _ hi; simp [show i.1 + 1 ≠ j.1 from fun h ↦ hi (Fin.ext (by dsimp [i₀]; omega))]
    · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim

/-- The $N$ Abelian corner representations $\{[0,\dots,0], [k,0,\dots,0], \dots, [0,\dots,0,k]\}$
of $SU(N)$ at level $k$ (Eq. (2.16)). -/
def suNAbelianCorner (N k : ℕ) (j : Fin N) : suNIntegrableAlcove N k :=
  suNIntegrableAlcove.mk (fun i ↦ if i.1 + 1 = j.1 then k else 0) (suNAbelianCorner_sum_le N k j)
/-- Definitional unfolding of `suNAbelianCorner`. -/
theorem suNAbelianCorner_def (N k : ℕ) : suNAbelianCorner N k = fun j ↦
    suNIntegrableAlcove.mk (fun i ↦ if i.1 + 1 = j.1 then k else 0)
      (suNAbelianCorner_sum_le N k j) := by rfl
/-- Dynkin labels of the $j$-th Abelian corner representation. -/
@[simp] theorem suNAbelianCorner_dynkin (N k : ℕ) (j : Fin N) (i : Fin (N - 1)) :
    (suNAbelianCorner N k j).dynkin i = if i.1 + 1 = j.1 then k else 0 := by rfl
/-- The $j = 0$ Abelian corner is the trivial representation $[0, \dots, 0]$. -/
theorem suNAbelianCorner_zero (N k : ℕ) (hN : 1 ≤ N) (i : Fin (N - 1)) :
    (suNAbelianCorner N k ⟨0, hN⟩).dynkin i = 0 := by simp
/-- The $j = r + 1$ Abelian corner is $[0, \dots, k, \dots, 0]$ with $k$ in slot $r$. -/
theorem suNAbelianCorner_succ (N k : ℕ) (r i : Fin (N - 1)) :
    (suNAbelianCorner N k ⟨r.1 + 1, by omega⟩).dynkin i = if i = r then k else 0 := by
  rw [suNAbelianCorner_dynkin]; simp [Fin.ext_iff]

/-- For every level $k \ge 1$, the $N$ Abelian corners of $SU(N)_k$ are pairwise distinct. -/
theorem suNAbelianCorner_injective (N k : ℕ) (hk : 1 ≤ k) :
    Function.Injective (suNAbelianCorner N k) := by
  intro j₁ j₂ h
  have hd (i : Fin (N - 1)) : (if i.1 + 1 = j₁.1 then k else 0) =
      (if i.1 + 1 = j₂.1 then k else 0) := congrArg (fun R ↦ R.dynkin i) h
  have hnz {a b : Fin N} (ha : a.1 ≠ 0) (hab : ∀ i : Fin (N - 1),
      (if i.1 + 1 = a.1 then k else 0) = (if i.1 + 1 = b.1 then k else 0)) : a.1 = b.1 := by
    have hia : a.1 - 1 < N - 1 := by have := a.isLt; omega
    have hs := hab ⟨a.1 - 1, hia⟩
    rw [ite_eq_left_iff.mpr fun hc ↦ (hc (by dsimp only; omega)).elim] at hs
    by_contra hne
    rw [ite_eq_right_iff.mpr fun hc ↦ (hne (by dsimp only at hc; omega)).elim] at hs; omega
  by_cases h₁ : j₁.1 = 0
  · by_cases h₂ : j₂.1 = 0
    · exact Fin.ext (by omega)
    · exact Fin.ext (hnz h₂ (fun i ↦ (hd i).symm)).symm
  · exact Fin.ext (hnz h₁ hd)

/-- At level $k \ge 1$, the set of Abelian corners has cardinality $N = |Z_{SU(N)}|$. -/
theorem card_image_suNAbelianCorner (N k : ℕ) (hk : 1 ≤ k) :
    (Finset.univ.image (suNAbelianCorner N k)).card = N := by
  rw [Finset.card_image_of_injective _ (suNAbelianCorner_injective N k hk), Finset.card_fin]

/-- Any probability distribution on `suNIntegrableAlcove N k` supported on the Abelian corners
satisfies $0 \le H(p) \le \ln N$. -/
theorem finiteShannonEntropy_suN_le_log (N k : ℕ) (_hN : 1 ≤ N)
    {p : suNIntegrableAlcove N k → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (hsupp : ∀ R, R ∉ Set.range (suNAbelianCorner N k) → p R = 0) :
    0 ≤ InformationTheory.finiteShannonEntropy p ∧
      InformationTheory.finiteShannonEntropy p ≤ Real.log N := by
  refine ⟨InformationTheory.finiteShannonEntropy_nonneg hp, ?_⟩
  let S : Finset (suNIntegrableAlcove N k) := Finset.univ.image (suNAbelianCorner N k)
  have hsuppS : ∀ R ∉ S, p R = 0 := fun R hR ↦
    hsupp R fun ⟨j, hj⟩ ↦ hR (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)
  let q : ↥S → ℝ := fun R ↦ p R.1
  have hq : ProbabilityTheory.IsProbDist q := by
    refine ProbabilityTheory.isProbDist_iff.mpr ⟨fun R ↦ hp.nonneg R.1, ?_⟩
    rw [Finset.sum_coe_sort S p, ← add_zero (∑ R ∈ S, p R),
      ← Finset.sum_eq_zero (fun R hR ↦ hsuppS R (Finset.mem_sdiff.mp hR).2),
      add_comm, Finset.sum_sdiff (Finset.subset_univ S), hp.sum_eq_one]
  have hent :
      InformationTheory.finiteShannonEntropy p = InformationTheory.finiteShannonEntropy q := by
    rw [InformationTheory.finiteShannonEntropy_def, InformationTheory.finiteShannonEntropy_def,
      Finset.sum_coe_sort S (fun R ↦ p R * Real.log (p R)),
      ← add_zero (∑ R ∈ S, p R * Real.log (p R))]
    congr 1
    have h0 : ∑ R ∈ Finset.univ \ S, p R * Real.log (p R) = 0 :=
      Finset.sum_eq_zero fun R hR ↦ by rw [hsuppS R (Finset.mem_sdiff.mp hR).2, zero_mul]
    rw [← h0, add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
  have hS_pos : 0 < S.card := by
    rw [← Fintype.card_coe S]; have _ : Nonempty ↥S := hq.nonempty; exact Fintype.card_pos
  rw [hent]
  refine (InformationTheory.finiteShannonEntropy_le_log_card hq).trans ?_
  rw [Fintype.card_coe]
  exact Real.log_le_log (Nat.cast_pos.mpr hS_pos)
    (Nat.cast_le.mpr ((Finset.card_image_le).trans_eq (Finset.card_fin N)))

end SUNIntegrableAlcove

end Papers.arxiv_2601_00406
