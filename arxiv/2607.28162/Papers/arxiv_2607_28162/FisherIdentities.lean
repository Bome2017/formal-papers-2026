module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Chen, Shun Watanabe, Lei Yu, "On The
   Most Discriminative Boolean Functions for Correlated Sources", arXiv:2607.28162 (v1),
   https://arxiv.org/abs/2607.28162v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BooleanFunction.CorrelatedSources.Basic
public import PaperLib.Analysis.BooleanFunction.CorrelatedSources.Divergence

import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Fisher Information Identities and Conjecture Equivalence for Correlated Sources

Formalization of the definitions, exact corner/Fourier/level-$k$ Fisher information formulas, and
conjecture formulations from Section 4 of Jun Chen, Shun Watanabe, and Lei Yu, *On The Most
Discriminative Boolean Functions for Correlated Sources* (`arXiv:2607.28162v1`).

## Main declarations

- `Papers.arxiv_2607_28162.correlatedFisherInfo`
- `Papers.arxiv_2607_28162.correlatedFisherInfo_eq_scoreSqSum`
- `Papers.arxiv_2607_28162.correlatedFisherInfo_eq_fourierSum`
- `Papers.arxiv_2607_28162.correlatedFisherInfo_parity`
- `Papers.arxiv_2607_28162.correlatedFisherInfo_of_isLevelK`
- `Papers.arxiv_2607_28162.sSup_parity_correlatedFisherInfo_eq`
- `Papers.arxiv_2607_28162.amariKobayashiConjecture_eq`
- `Papers.arxiv_2607_28162.amariKobayashiConjecture_iff_sSup_Icc`
- `Papers.arxiv_2607_28162.correlatedBooleanDivergenceConjecture_eq`

## Source correspondence

- `Most-Discriminative-Function.tex`, Section 4, equations `\eqref{eq:AK-conjecture}` and
  `\eqref{eq:divergence-conjecture}`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2607_28162

open Filter MeasureTheory
open scoped BigOperators BooleanFunction ENNReal Topology

open BooleanFunction
open CommunicationComplexity (boolSign_false boolSign_true)

local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" n "]" => (Fin n → Bool)

/-! ### Parametric Fisher Information and Exact Fourier / Parity Formulas -/

/-- Parametric Fisher information $G(n, f, g, \rho)$ of the joint output distribution
$P_{f(X^n) g(Y^n), \rho}$ for a $\rho$-correlated uniform Boolean pair $(X^n, Y^n)$. -/
def correlatedFisherInfo (n : ℕ) (f g : Ω[n] → ℝ) (ρ : ℝ) : ℝ :=
  (InformationTheory.fisherInfo (realOutputJointFamily f g) ρ).toReal

/-- Definitional unfolding of `correlatedFisherInfo`. -/
lemma correlatedFisherInfo_def (n : ℕ) (f g : Ω[n] → ℝ) (ρ : ℝ) :
    correlatedFisherInfo n f g ρ =
      (InformationTheory.fisherInfo (realOutputJointFamily f g) ρ).toReal := rfl

/-- Pointwise evaluation of `correlatedFisherInfo`. -/
@[simp, grind =] lemma correlatedFisherInfo_apply (n : ℕ) (f g : Ω[n] → ℝ) (ρ : ℝ) :
    correlatedFisherInfo n f g ρ =
      (InformationTheory.fisherInfo (realOutputJointFamily f g) ρ).toReal := rfl

/-- Score-squared corner decomposition of `correlatedFisherInfo` for Boolean-valued functions on
$(-1, 1)$. -/
theorem correlatedFisherInfo_eq_scoreSqSum {n : ℕ} {f g : Ω[n] → ℝ}
    (hf : IsBoolValued f) (hg : IsBoolValued g) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    correlatedFisherInfo n f g ρ = ∑ a : Bool, ∑ b : Bool,
      if 0 < (realOutputJointFamily f g ρ).real {(σ a, σ b)} then
        (σ a * σ b * (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.Nonempty),
          (S.card : ℝ) * ρ ^ (S.card - 1) * fourierCoeff f S * fourierCoeff g S) / 4) ^ 2 /
          (realOutputJointFamily f g ρ).real {(σ a, σ b)}
      else 0 := by
  obtain ⟨_, _, hfi⟩ :=
    InformationTheory.hasScoreAt_and_toReal_fisherInfo_realOutputJointFamily hf hg hρ
  rw [correlatedFisherInfo_apply, hfi]

/-- Walsh–Fourier four-corner expansion of `correlatedFisherInfo` for Boolean-valued functions on
$(-1, 1)$. -/
theorem correlatedFisherInfo_eq_fourierSum {n : ℕ} {f g : Ω[n] → ℝ}
    (hf : IsBoolValued f) (hg : IsBoolValued g) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    correlatedFisherInfo n f g ρ = ∑ a : Bool, ∑ b : Bool, (1 / 4 : ℝ) *
      (σ a * σ b * (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.Nonempty),
        (S.card : ℝ) * ρ ^ (S.card - 1) * fourierCoeff f S * fourierCoeff g S)) ^ 2 /
        (4 * (if a then marginalNeg f else marginalPos f) *
          (if b then marginalNeg g else marginalPos g) +
          σ a * σ b * (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.Nonempty),
            ρ ^ S.card * fourierCoeff f S * fourierCoeff g S)) := by
  rw [correlatedFisherInfo_eq_scoreSqSum hf hg hρ]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hp_eq : (realOutputJointFamily f g ρ).real {(σ a, σ b)} =
      (4 * (if a then marginalNeg f else marginalPos f) *
        (if b then marginalNeg g else marginalPos g) +
        σ a * σ b * (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.Nonempty),
          ρ ^ S.card * fourierCoeff f S * fourierCoeff g S)) / 4 := by
    rw [realOutputJointFamily_eq_of_mem_Icc f g (Set.Ioo_subset_Icc_self hρ),
      realOutputJointMeasure_real_singleton_boolSign hf hg ρ (Set.Ioo_subset_Icc_self hρ) a b,
      crossCorrCoeff_eq_sum]
    ring
  generalize (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.Nonempty),
    ρ ^ S.card * fourierCoeff f S * fourierCoeff g S) = c at hp_eq ⊢
  generalize (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) ↦ S.Nonempty),
    (S.card : ℝ) * ρ ^ (S.card - 1) * fourierCoeff f S * fourierCoeff g S) = d
  set p := (realOutputJointFamily f g ρ).real {(σ a, σ b)}
  set den := 4 * (if a then marginalNeg f else marginalPos f) *
    (if b then marginalNeg g else marginalPos g) + σ a * σ b * c
  by_cases hp : 0 < p
  · rw [ite_eq_left hp, hp_eq]
    have hden : den ≠ 0 := by linarith
    field_simp [hden]
  · have hp0 : p = 0 := le_antisymm (not_lt.mp hp) measureReal_nonneg
    have hden0 : den = 0 := by linarith
    rw [ite_eq_right hp, hden0, div_zero]

/-- Exact Fisher information evaluation on nonempty parity characters $\chi_S$:
$G(n, \chi_S, \chi_S, \rho) = \frac{|S|^2 \rho^{2(|S| - 1)}}{1 - \rho^{2|S|}}$. -/
theorem correlatedFisherInfo_parity {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    correlatedFisherInfo n (walshChar S) (walshChar S) ρ =
      (S.card : ℝ) ^ 2 * ρ ^ (2 * (S.card - 1)) / (1 - ρ ^ (2 * S.card)) := by
  rw [correlatedFisherInfo_apply]
  exact (walshChar_benchmark hS ρ ρ hρ hρ).2

/-- Exact Fisher information evaluation on any level-$k$ Boolean function ($k \ge 1$):
$G(n, f, f, \rho) = \frac{k^2 \rho^{2(k - 1)}}{1 - \rho^{2k}}$. -/
theorem correlatedFisherInfo_of_isLevelK {n k : ℕ} (hk : 0 < k) {f : Ω[n] → ℝ}
    (hf : IsBoolValued f) (hfk : IsLevelK k f) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    correlatedFisherInfo n f f ρ =
      (k : ℝ) ^ 2 * ρ ^ (2 * (k - 1)) / (1 - ρ ^ (2 * k)) := by
  rw [correlatedFisherInfo_apply,
    InformationTheory.toReal_fisherInfo_realOutputJointFamily_of_isLevelK hk hf hf hfk hfk hρ,
    cubeInner_self_of_isBoolValued hf, one_pow, mul_one, mul_one]

/-- Equality between the parity supremum $\sup_{S \neq \emptyset} G(n, \chi_S, \chi_S, \rho)$ and
$\sup_{1 \le k \le n} \frac{k^2 \rho^{2(k-1)}}{1 - \rho^{2k}}$ for $\rho \in (-1, 1)$. -/
theorem sSup_parity_correlatedFisherInfo_eq (n : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) :
    sSup ((fun S : Finset (Fin n) ↦ correlatedFisherInfo n (walshChar S) (walshChar S) ρ) ''
      {S : Finset (Fin n) | S.Nonempty}) =
      sSup ((fun k : ℕ ↦ (k : ℝ) ^ 2 * ρ ^ (2 * (k - 1)) / (1 - ρ ^ (2 * k))) ''
        Set.Icc 1 n) := by
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_Icc]
  refine ⟨fun ⟨S, hS, hy⟩ ↦ ?_, fun ⟨k, hk, hy⟩ ↦ ?_⟩
  · refine ⟨S.card, ⟨hS.card_pos, (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)⟩, ?_⟩
    rw [← hy, correlatedFisherInfo_parity hS hρ]
  · obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq
      (show k ≤ (Finset.univ : Finset (Fin n)).card by rw [Finset.card_fin]; exact hk.2)
    have hS : S.Nonempty := Finset.card_pos.mp (hScard ▸ hk.1)
    exact ⟨S, hS, by rw [correlatedFisherInfo_parity hS hρ, hScard, hy]⟩

/-- Equivalence of `InformationTheory.AmariKobayashiConjecture` with the Section 4 parity supremum
formulation. -/
theorem amariKobayashiConjecture_eq :
    InformationTheory.AmariKobayashiConjecture ↔
      ∀ (n : ℕ) (ρ : ℝ), ρ ∈ Set.Ioo (-1 : ℝ) 1 → ∀ (f g : Ω[n] → ℝ),
        IsBoolValued f → IsBoolValued g → correlatedFisherInfo n f g ρ ≤
          sSup ((fun S : Finset (Fin n) ↦
            correlatedFisherInfo n (walshChar S) (walshChar S) ρ) ''
            {S : Finset (Fin n) | S.Nonempty}) := by
  rw [InformationTheory.amariKobayashiConjecture_iff]
  refine forall_congr' fun n ↦ forall_congr' fun ρ ↦ forall_congr' fun hρ ↦
    forall_congr' fun f ↦ forall_congr' fun g ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  rw [correlatedFisherInfo_apply, sSup_parity_correlatedFisherInfo_eq n hρ]

/-- Equivalence of `InformationTheory.AmariKobayashiConjecture` with the level-$k$ supremum
formulation in terms of `correlatedFisherInfo`. -/
theorem amariKobayashiConjecture_iff_sSup_Icc :
    InformationTheory.AmariKobayashiConjecture ↔
      ∀ (n : ℕ) (ρ : ℝ), ρ ∈ Set.Ioo (-1 : ℝ) 1 → ∀ (f g : Ω[n] → ℝ),
        IsBoolValued f → IsBoolValued g → correlatedFisherInfo n f g ρ ≤
          sSup ((fun k : ℕ ↦ (k : ℝ) ^ 2 * ρ ^ (2 * (k - 1)) / (1 - ρ ^ (2 * k))) ''
            Set.Icc 1 n) := by
  rw [InformationTheory.amariKobayashiConjecture_iff]
  simp_rw [correlatedFisherInfo_apply]

/-- When either $f$ or $g$ is constant, the joint output distribution family
`realOutputJointFamily f g r` is independent of $r$. -/
theorem realOutputJointFamily_eq_const_of_isConst {n : ℕ} {f g : Ω[n] → ℝ}
    (hf : IsBoolValued f) (hg : IsBoolValued g)
    (hconst : (∃ c : ℝ, f = fun _ ↦ c) ∨ (∃ d : ℝ, g = fun _ ↦ d)) (r ρ : ℝ) :
    realOutputJointFamily f g r = realOutputJointFamily f g ρ := by
  have hcc : ∀ t : ℝ, crossCorrCoeff f g t = 0 := fun t ↦ by
    rw [crossCorrCoeff_eq_sum]
    refine div_eq_zero_iff.mpr (Or.inl (Finset.sum_eq_zero fun S hS ↦ ?_))
    have hSne : S.Nonempty := (Finset.mem_filter.mp hS).2
    rcases hconst with ⟨c, rfl⟩ | ⟨d, rfl⟩
    · rw [fourierCoeff_const c S, ite_eq_left hSne, mul_zero, zero_mul]
    · rw [fourierCoeff_const d S, ite_eq_left hSne, mul_zero]
  have hsing : ∀ a b : Bool,
      realOutputJointMeasure f g (clampCorr r) (clampCorr_mem_Icc r) {(σ a, σ b)} =
      realOutputJointMeasure f g (clampCorr ρ) (clampCorr_mem_Icc ρ) {(σ a, σ b)} := fun a b ↦
    (measureReal_eq_measureReal_iff).mp (by
      rw [realOutputJointMeasure_real_singleton_boolSign hf hg (clampCorr r)
          (clampCorr_mem_Icc r) a b,
        realOutputJointMeasure_real_singleton_boolSign hf hg (clampCorr ρ)
          (clampCorr_mem_Icc ρ) a b, hcc, hcc])
  rw [realOutputJointFamily_def, realOutputJointFamily_def,
    realOutputJointMeasure_eq_four_dirac hf hg (clampCorr r) (clampCorr_mem_Icc r),
    realOutputJointMeasure_eq_four_dirac hf hg (clampCorr ρ) (clampCorr_mem_Icc ρ)]
  have h11 := hsing false false
  have h1m1 := hsing false true
  have hm11 := hsing true false
  have hm1m1 := hsing true true
  simp only [boolSign_false, boolSign_true] at h11 h1m1 hm11 hm1m1
  rw [h11, h1m1, hm11, hm1m1]

private lemma exists_pair_boolSign_of_not_const {n : ℕ} {f g : Ω[n] → ℝ}
    (hf : IsBoolValued f) (hg : IsBoolValued g)
    (hf_nc : ¬ ∃ c : ℝ, f = fun _ ↦ c) (hg_nc : ¬ ∃ d : ℝ, g = fun _ ↦ d) (u v : Bool) :
    ∃ p : Ω[n] × Ω[n], f p.1 = σ u ∧ g p.2 = σ v := by
  have hex : ∀ h : Ω[n] → ℝ, IsBoolValued h → (¬ ∃ c : ℝ, h = fun _ ↦ c) →
      ∀ b : Bool, ∃ x : Ω[n], h x = σ b := fun h hh hnc b ↦ by
    cases b
    · rw [boolSign_false]
      by_contra hall; push Not at hall
      exact hnc ⟨-1, funext fun x ↦ (hh x).resolve_left (hall x)⟩
    · rw [boolSign_true]
      by_contra hall; push Not at hall
      exact hnc ⟨1, funext fun x ↦ (hh x).resolve_right (hall x)⟩
  obtain ⟨x, hx⟩ := hex f hf hf_nc u
  obtain ⟨y, hy⟩ := hex g hg hg_nc v
  exact ⟨(x, y), hx, hy⟩

/-- When neither $f$ nor $g$ is constant and $\rho \in (-1, 1)$, all four corner probabilities of
$P_{f(X^n)g(Y^n), \rho}$ are strictly positive. -/
theorem realOutputJointMeasure_singleton_pos_of_not_const {n : ℕ} {f g : Ω[n] → ℝ}
    (hf : IsBoolValued f) (hg : IsBoolValued g)
    (hf_nc : ¬ ∃ c : ℝ, f = fun _ ↦ c) (hg_nc : ¬ ∃ d : ℝ, g = fun _ ↦ d)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-1 : ℝ) 1) (u v : Bool) :
    0 < (realOutputJointMeasure f g ρ (Set.Ioo_subset_Icc_self hρ)).real {(σ u, σ v)} := by
  obtain ⟨p₀, hp₀1, hp₀2⟩ := exists_pair_boolSign_of_not_const hf hg hf_nc hg_nc u v
  rw [realOutputJointMeasure_real_singleton]
  refine Finset.sum_pos' (fun p _ ↦ by
    split_ifs
    · exact mul_nonneg (by positivity)
        (noiseKernel_nonneg (abs_le.mpr (Set.Ioo_subset_Icc_self hρ)) p.1 p.2)
    · exact le_rfl) ⟨p₀, @Finset.mem_univ (Ω[n] × Ω[n])
      (@instFintypeProd (Fin n → Bool) (Fin n → Bool) instFintypeBoolCube instFintypeBoolCube) p₀,
      ?_⟩
  rw [ite_eq_left ⟨hp₀1, hp₀2⟩,
    ← correlatedSourceMeasure_real_singleton (Fin n) ρ (Set.Ioo_subset_Icc_self hρ) p₀,
    correlatedSourceMeasure_def, Measure.real,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), ENNReal.toReal_pos_iff]
  exact ⟨correlatedSourcePMF_pos_of_mem_Ioo (Fin n) hρ p₀,
    lt_top_iff_ne_top.mpr (PMF.apply_ne_top _ p₀)⟩

/-- Absolute continuity between $P_{f(X^n)g(Y^n), \rho_0}$ and $P_{f(X^n)g(Y^n), \rho_1}$ when
neither $f$ nor $g$ is constant and $\rho_0, \rho_1 \in (-1, 1)$. -/
theorem realOutputJointMeasure_ac_of_not_const {n : ℕ} {f g : Ω[n] → ℝ}
    (hf : IsBoolValued f) (hg : IsBoolValued g)
    (hf_nc : ¬ ∃ c : ℝ, f = fun _ ↦ c) (hg_nc : ¬ ∃ d : ℝ, g = fun _ ↦ d)
    {ρ₀ ρ₁ : ℝ} (hρ₀ : ρ₀ ∈ Set.Ioo (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Ioo (-1 : ℝ) 1) :
    realOutputJointMeasure f g ρ₀ (Set.Ioo_subset_Icc_self hρ₀) ≪
      realOutputJointMeasure f g ρ₁ (Set.Ioo_subset_Icc_self hρ₁) := by
  set P₁ := realOutputJointMeasure f g ρ₁ (Set.Ioo_subset_Icc_self hρ₁)
  have hν_ne : ∀ u v : Bool, P₁ {(σ u, σ v)} ≠ 0 := fun u v h0 ↦ by
    have hp := realOutputJointMeasure_singleton_pos_of_not_const hf hg hf_nc hg_nc hρ₁ u v
    simp [P₁, Measure.real, h0] at hp
  rw [realOutputJointMeasure_eq_four_dirac hf hg ρ₀ (Set.Ioo_subset_Icc_self hρ₀)]
  have hda : ∀ u v : Bool, Measure.dirac (σ u, σ v) ≪ P₁ := fun u v ↦
    Measure.AbsolutelyContinuous.mk fun s _ hνs ↦ by
      by_cases hm : (σ u, σ v) ∈ s
      · exact absurd (measure_mono_null (Set.singleton_subset_iff.mpr hm) hνs) (hν_ne u v)
      · rw [Measure.dirac_apply, Set.indicator_of_notMem hm]
  have h00 := hda false false; have h01 := hda false true
  have h10 := hda true false; have h11 := hda true true
  simp only [boolSign_false, boolSign_true] at h00 h01 h10 h11
  exact (((h00.smul_left _).add_left (h01.smul_left _)).add_left
    (h10.smul_left _)).add_left (h11.smul_left _)

/-- Finiteness of $D_{\mathrm{KL}}(P_{f(X^n)g(Y^n), \rho_0} \,\|\, P_{f(X^n)g(Y^n), \rho_1})$ for
$\rho_0, \rho_1 \in (-1, 1)$. -/
theorem klDiv_realOutputJointMeasure_ne_top {n : ℕ} {f g : Ω[n] → ℝ}
    (hf : IsBoolValued f) (hg : IsBoolValued g)
    {ρ₀ ρ₁ : ℝ} (hρ₀ : ρ₀ ∈ Set.Ioo (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Ioo (-1 : ℝ) 1) :
    InformationTheory.klDiv (realOutputJointMeasure f g ρ₀ (Set.Ioo_subset_Icc_self hρ₀))
      (realOutputJointMeasure f g ρ₁ (Set.Ioo_subset_Icc_self hρ₁)) ≠ ⊤ := by
  by_cases hconst : (∃ c : ℝ, f = fun _ ↦ c) ∨ (∃ d : ℝ, g = fun _ ↦ d)
  · have heq := realOutputJointFamily_eq_const_of_isConst hf hg hconst ρ₀ ρ₁
    rw [realOutputJointFamily_eq_of_mem_Icc f g (Set.Ioo_subset_Icc_self hρ₀),
      realOutputJointFamily_eq_of_mem_Icc f g (Set.Ioo_subset_Icc_self hρ₁)] at heq
    rw [heq, InformationTheory.klDiv_self]
    exact ENNReal.zero_ne_top
  · obtain ⟨hf_nc, hg_nc⟩ := not_or.mp hconst
    have hac := realOutputJointMeasure_ac_of_not_const hf hg hf_nc hg_nc hρ₀ hρ₁
    have hint : Integrable
        (llr (realOutputJointMeasure f g ρ₀ (Set.Ioo_subset_Icc_self hρ₀))
          (realOutputJointMeasure f g ρ₁ (Set.Ioo_subset_Icc_self hρ₁)))
        (realOutputJointMeasure f g ρ₀ (Set.Ioo_subset_Icc_self hρ₀)) := by
      rw [realOutputJointMeasure_def, integrable_map_measure
        (measurable_llr _ _).aestronglyMeasurable (measurable_of_finite _).aemeasurable]
      exact Integrable.of_finite
    rw [InformationTheory.klDiv_of_ac_of_integrable hac hint]
    exact ENNReal.ofReal_ne_top

private lemma ennreal_le_sSup_iff_toReal_le {x : ℝ≥0∞} {s : Set ℕ} (hs : s.Finite)
    {B : ℕ → ℝ≥0∞} (hx : x ≠ ⊤) (hB : ∀ k ∈ s, B k ≠ ⊤) :
    x ≤ sSup (B '' s) ↔ x.toReal ≤ sSup ((fun k ↦ (B k).toReal) '' s) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · have h1 : B '' ∅ = ∅ := Set.image_empty B
    have h2 : (fun k ↦ (B k).toReal) '' ∅ = ∅ := Set.image_empty _
    rw [h1, sSup_empty, bot_eq_zero, h2, Real.sSup_empty, le_zero_iff]
    exact ⟨fun hx0 ↦ by simp [hx0], fun hxt ↦ by
      have h0 : x.toReal = 0 := le_antisymm hxt ENNReal.toReal_nonneg
      rw [ENNReal.toReal_eq_zero_iff] at h0
      exact h0.resolve_right hx⟩
  · have hne_fs : hs.toFinset.Nonempty := ⟨hne.some, hs.mem_toFinset.mpr hne.some_mem⟩
    obtain ⟨k₀, hk₀_fs, hmax⟩ := hs.toFinset.exists_max_image B hne_fs
    have hk₀ : k₀ ∈ s := hs.mem_toFinset.mp hk₀_fs
    have hsup1 : sSup (B '' s) = B k₀ := le_antisymm
      (sSup_le fun _ ⟨k, hk, heq⟩ ↦ heq ▸ hmax k (hs.mem_toFinset.mpr hk))
      (le_sSup ⟨k₀, hk₀, rfl⟩)
    have hsup2 : sSup ((fun k ↦ (B k).toReal) '' s) = (B k₀).toReal := le_antisymm
      (csSup_le (Set.Nonempty.image _ hne) fun _ ⟨k, hk, heq⟩ ↦
        heq ▸ ENNReal.toReal_mono (hB k₀ hk₀) (hmax k (hs.mem_toFinset.mpr hk)))
      (le_csSup (hs.image _).bddAbove ⟨k₀, hk₀, rfl⟩)
    rw [hsup1, hsup2]
    exact (ENNReal.toReal_le_toReal hx (hB k₀ hk₀)).symm

/-- Equivalence of `InformationTheory.CorrelatedBooleanDivergenceConjecture` with its real-valued
Section 4 output relative entropy inequality. -/
theorem correlatedBooleanDivergenceConjecture_eq :
    InformationTheory.CorrelatedBooleanDivergenceConjecture ↔
      ∀ (n : ℕ) (ρ₀ ρ₁ : ℝ) (hρ₀ : ρ₀ ∈ Set.Ioo (-1 : ℝ) 1) (hρ₁ : ρ₁ ∈ Set.Ioo (-1 : ℝ) 1)
        (f g : Ω[n] → ℝ), IsBoolValued f → IsBoolValued g →
          (InformationTheory.klDiv (realOutputJointFamily f g ρ₀)
            (realOutputJointFamily f g ρ₁)).toReal ≤
          sSup ((fun k : ℕ ↦ (InformationTheory.binaryKL
            ⟨(1 + ρ₀ ^ k) / 2, InformationTheory.half_one_add_pow_mem_unitInterval
              (Set.Ioo_subset_Icc_self hρ₀) k⟩
            ⟨(1 + ρ₁ ^ k) / 2, InformationTheory.half_one_add_pow_mem_unitInterval
              (Set.Ioo_subset_Icc_self hρ₁) k⟩).toReal) ''
            Set.Icc 1 n) := by
  rw [InformationTheory.correlatedBooleanDivergenceConjecture_iff]
  refine forall_congr' fun n ↦ forall_congr' fun ρ₀ ↦ forall_congr' fun ρ₁ ↦
    forall_congr' fun hρ₀ ↦ forall_congr' fun hρ₁ ↦ forall_congr' fun f ↦
    forall_congr' fun g ↦ forall_congr' fun hf ↦ forall_congr' fun hg ↦ ?_
  rw [realOutputJointFamily_eq_of_mem_Icc f g (Set.Ioo_subset_Icc_self hρ₀),
    realOutputJointFamily_eq_of_mem_Icc f g (Set.Ioo_subset_Icc_self hρ₁)]
  refine ennreal_le_sSup_iff_toReal_le (Set.finite_Icc 1 n)
    (klDiv_realOutputJointMeasure_ne_top hf hg hρ₀ hρ₁) fun k hk ↦ ?_
  have hk_pos : k ≠ 0 := by have := hk.1; omega
  have hpow : |(1 + ρ₁ ^ k) / 2 - 1 / 2| < 1 / 2 := by
    rw [show (1 + ρ₁ ^ k) / 2 - 1 / 2 = ρ₁ ^ k / 2 by ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
    have hlt := pow_lt_one₀ (abs_nonneg ρ₁) (abs_lt.mpr hρ₁) hk_pos
    linarith
  obtain ⟨hp1, hp2⟩ := abs_lt.mp hpow
  exact InformationTheory.binaryKL_ne_top_of_pos_of_lt_one _ (by linarith) (by linarith)

end Papers.arxiv_2607_28162
