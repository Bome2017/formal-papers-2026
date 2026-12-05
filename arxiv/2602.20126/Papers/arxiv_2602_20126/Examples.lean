module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunxiao Zhao, Changxiao Cai, "Adaptation to
   Intrinsic Dependence in Diffusion Language Models", arXiv:2602.20126 (v1),
   https://arxiv.org/abs/2602.20126v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.TotalCorrelation
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Instances

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Representative Low-TC and Low-DTC Distributions

This module formalizes the representative low-TC and low-DTC distribution families from Section 3.2
of Zhao and Cai (*Adaptation to Intrinsic Dependence in Diffusion Language Models*,
`arXiv:2602.20126v1`):

1. **Low-DTC linear subspace distributions**: for a generator matrix
   $G \in \mathbb{F}_2^{L \times d}$ with injective action $u \mapsto G u$ and uniform latent vector
   $U \sim \mathrm{Unif}(\mathbb{F}_2^d)$, the pushforward $X = G U$ satisfies
   $H(X) = d \log 2$ and $\mathrm{DTC}(X) \le d \log 2$; whenever every row of $G$ is nonzero, each
   coordinate marginal $X_i$ is uniform on $\mathbb{F}_2$ with $H(X_i) = \log 2$, giving
   $\mathrm{TC}(X) = (L - d)\log 2$.
2. **Low-TC parity (checksum) distribution**: for $L \ge 2$, taking $X_1, \dots, X_{L-1}$ i.i.d.
   uniform on $\mathbb{F}_2$ and $X_L = X_1 \oplus \cdots \oplus X_{L-1}$ gives $H(X_i) = \log 2$,
   $H(X) = (L - 1)\log 2$, $\mathrm{TC}(X) = \log 2$, $\mathrm{DTC}(X) = (L - 1)\log 2$, and
   $\sum_{i=1}^L I(X_i; X_{-i}) = L \log 2$.
3. **Repetition code witness ($d = 1$)**: taking the all-ones generator matrix
   $G \in \mathbb{F}_2^{L \times 1}$ for $L \ge 2$ realizes the exact mirror-image separation
   $\mathrm{TC}(X) = (L - 1)\log 2$ and $\mathrm{DTC}(X) = \log 2$.

## Logarithm convention

`Mathlib`, `TauCeti`, and `PaperLib` define discrete Shannon entropy, conditional entropy,
total correlation, and dual total correlation using the natural logarithm `Real.log` (nats), whereas
the source paper expresses these quantities in base-2 bits. Accordingly, every entropy, total
correlation, dual total correlation, and mutual-information formula in this module carries the
exact conversion factor `Real.log 2`.

## Main declarations

- Linear subspace distributions: `linearSubspacePMF`, `linearSubspacePMF_def`,
  `mem_support_linearSubspacePMF_iff`, `linearSubspacePMF_subsetEntropy_of_restrict_injective`,
  `linearSubspacePMF_entropy`, `linearSubspacePMF_dtc_le`, `linearSubspacePMF_dtc_eq`,
  `linearSubspacePMF_condEntropy_erase_eq_zero`, `linearSubspacePMF_marginal_uniform`,
  `linearSubspacePMF_marginal_entropy`, `linearSubspacePMF_tc`.
- Parity (checksum) distribution: `parityGenMatrix`, `parityGenMatrix_def`,
  `parityGenMatrix_apply`, `parityPMF`, `parityPMF_def`, `parityGenMatrix_mulVec_of_lt`,
  `parityGenMatrix_mulVec_last`, `parityGenMatrix_mulVec_injective`,
  `parityGenMatrix_row_ne_zero`, `parityPMF_last_coord_eq_sum`,
  `parityGenMatrix_erase_injective`, `parityPMF_marginal_entropy`, `parityPMF_entropy`,
  `parityPMF_tc`, `parityPMF_dtc`, `parityPMF_condEntropy_erase_eq_zero`,
  `parityPMF_sum_mutualInfo`.
- Repetition code separation witness: `allOnesMatrix`, `allOnesMatrix_def`, `allOnesMatrix_apply`,
  `allOnesPMF`, `allOnesPMF_def`, `allOnesMatrix_mulVec_apply`,
  `allOnesMatrix_mulVec_injective`, `allOnesMatrix_row_ne_zero`, `allOnesMatrix_erase_injective`,
  `allOnesPMF_support_const`, `allOnesPMF_marginal_entropy`, `allOnesPMF_entropy`,
  `allOnesPMF_tc`, `allOnesPMF_dtc`, `parity_and_allOnes_tc_dtc_separation`.

## Source correspondence

In `arXiv:2602.20126`:
- `results.tex` (Section 3.2, *Low-TC distributions*): `parityGenMatrix`, `parityPMF`,
  `parityPMF_last_coord_eq_sum`, `parityPMF_marginal_entropy`, `parityPMF_entropy`,
  `parityPMF_tc`, `parityPMF_dtc`, `parityPMF_condEntropy_erase_eq_zero`,
  `parityPMF_sum_mutualInfo`.
- `results.tex` (Section 3.2, *Low-DTC distributions*): `linearSubspacePMF`,
  `linearSubspacePMF_entropy`, `linearSubspacePMF_dtc_le`, `linearSubspacePMF_marginal_uniform`,
  `linearSubspacePMF_marginal_entropy`, `linearSubspacePMF_tc`, together with the concrete rank-1
  instantiation `allOnesMatrix`, `allOnesPMF`, `allOnesPMF_tc`, `allOnesPMF_dtc`, and
  `parity_and_allOnes_tc_dtc_separation`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2602_20126

/-! ### 1. Linear Subspace Distributions over `ZMod 2` -/

section LinearSubspace

private lemma log_card_fin_zmod_two (d : ℕ) :
    Real.log (Fintype.card (Fin d → ZMod 2)) = (d : ℝ) * Real.log 2 := by
  rw [Fintype.card_fun, ZMod.card 2, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

private lemma zmod_two_eq_one_of_ne_zero {z : ZMod 2} (hz : z ≠ 0) : z = 1 := by
  fin_cases z
  · exact absurd rfl hz
  · rfl

private lemma zmod_two_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

private lemma measurable_finset_restrict_zmod {L : ℕ} (S : Finset (Fin L)) :
    Measurable (S.restrict : (Fin L → ZMod 2) → (↥S → ZMod 2)) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1

/-- Pushforward of the uniform distribution on `Fin d → ZMod 2` under the linear map
`G.mulVec : (Fin d → ZMod 2) → (Fin L → ZMod 2)`. -/
def linearSubspacePMF {L d : ℕ} (G : Matrix (Fin L) (Fin d) (ZMod 2)) :
    PMF (Fin L → ZMod 2) :=
  (PMF.uniformFintype (Fin d → ZMod 2)).map G.mulVec

/-- Definitional unfolding of `linearSubspacePMF`. -/
lemma linearSubspacePMF_def {L d : ℕ} (G : Matrix (Fin L) (Fin d) (ZMod 2)) :
    linearSubspacePMF G = (PMF.uniformFintype (Fin d → ZMod 2)).map G.mulVec := rfl

/-- The support of `linearSubspacePMF G` is the image of `G.mulVec`. -/
lemma mem_support_linearSubspacePMF_iff {L d : ℕ} (G : Matrix (Fin L) (Fin d) (ZMod 2))
    (x : Fin L → ZMod 2) :
    x ∈ (linearSubspacePMF G).support ↔ ∃ u : Fin d → ZMod 2, G.mulVec u = x := by
  rw [linearSubspacePMF_def, PMF.mem_support_map_iff]
  simp

/-- If the composition `S.restrict ∘ G.mulVec` is injective on `Fin d → ZMod 2`, then the
`S`-marginal joint Shannon entropy of `linearSubspacePMF G` equals `d * Real.log 2`. -/
theorem linearSubspacePMF_subsetEntropy_of_restrict_injective {L d : ℕ}
    (G : Matrix (Fin L) (Fin d) (ZMod 2)) (S : Finset (Fin L))
    (hS : Function.Injective (S.restrict ∘ G.mulVec)) :
    subsetEntropyReal (linearSubspacePMF G).toMeasure S = (d : ℝ) * Real.log 2 := by
  have hcomp :
      (linearSubspacePMF G).map S.restrict =
        (PMF.uniformFintype (Fin d → ZMod 2)).map (S.restrict ∘ G.mulVec) := by
    rw [linearSubspacePMF_def, PMF.map_comp]
  rw [subsetEntropyReal_eq_shannonEntropyReal,
    PMF.toMeasure_map S.restrict (linearSubspacePMF G) (measurable_finset_restrict_zmod S),
    shannonEntropyReal_toMeasure,
    pmfShannonEntropyReal_uniform_of_inj (S.restrict ∘ G.mulVec) hS _ hcomp,
    log_card_fin_zmod_two]

/-- Joint Shannon entropy of a full-column-rank linear subspace distribution: if `G.mulVec` is
injective, then `H(G U) = d * Real.log 2`. -/
theorem linearSubspacePMF_entropy {L d : ℕ} (G : Matrix (Fin L) (Fin d) (ZMod 2))
    (hG : Function.Injective G.mulVec) :
    subsetEntropyReal (linearSubspacePMF G).toMeasure Finset.univ = (d : ℝ) * Real.log 2 := by
  rw [subsetEntropyReal_univ, shannonEntropyReal_toMeasure,
    pmfShannonEntropyReal_uniform_of_inj G.mulVec hG (linearSubspacePMF G) rfl,
    log_card_fin_zmod_two]

/-- Upper bound on dual total correlation for a full-column-rank linear subspace distribution:
`DTC(G U) ≤ H(G U) = d * Real.log 2`. -/
theorem linearSubspacePMF_dtc_le {L d : ℕ} (G : Matrix (Fin L) (Fin d) (ZMod 2))
    (hG : Function.Injective G.mulVec) :
    pmfDualTotalCorrelationReal (linearSubspacePMF G) Finset.univ ≤ (d : ℝ) * Real.log 2 := by
  rw [pmfDualTotalCorrelationReal_def, dualTotalCorrelationReal_def,
    linearSubspacePMF_entropy G hG]
  have hnonneg :
      0 ≤ ∑ i : Fin L,
        condEntropyRVReal (fun x ↦ x i) (Finset.univ.erase i).restrict
          (linearSubspacePMF G).toMeasure :=
    Finset.sum_nonneg fun i _ ↦ condEntropyRVReal_nonneg _ _ _
  linarith

/-- Exact dual total correlation of a linear subspace distribution whose generator stays injective
after deleting any single row: `DTC(G U) = d * Real.log 2`. -/
theorem linearSubspacePMF_dtc_eq {L d : ℕ} (G : Matrix (Fin L) (Fin d) (ZMod 2))
    (hG : Function.Injective G.mulVec)
    (herase : ∀ i : Fin L, Function.Injective ((Finset.univ.erase i).restrict ∘ G.mulVec)) :
    pmfDualTotalCorrelationReal (linearSubspacePMF G) Finset.univ = (d : ℝ) * Real.log 2 := by
  rw [pmfDualTotalCorrelationReal_def, dualTotalCorrelationReal_eq_polymatroidDTC,
    polymatroidDTC_def, linearSubspacePMF_entropy G hG]
  have hzero :
      ∀ i : Fin L,
        (d : ℝ) * Real.log 2 -
          subsetEntropyReal (linearSubspacePMF G).toMeasure (Finset.univ.erase i) = 0 := fun i ↦ by
    rw [linearSubspacePMF_subsetEntropy_of_restrict_injective G (Finset.univ.erase i) (herase i),
      sub_self]
  simp [hzero]

/-- If deleting any single row of `G` preserves injectivity of `G.mulVec`, then every coordinate
conditional entropy `H(X_i | X_{-i})` vanishes. -/
theorem linearSubspacePMF_condEntropy_erase_eq_zero {L d : ℕ}
    (G : Matrix (Fin L) (Fin d) (ZMod 2)) (hG : Function.Injective G.mulVec)
    (herase : ∀ i : Fin L, Function.Injective ((Finset.univ.erase i).restrict ∘ G.mulVec))
    (i : Fin L) :
    condEntropyRVReal (fun x ↦ x i) (Finset.univ.erase i).restrict
      (linearSubspacePMF G).toMeasure = 0 := by
  have hdtc := linearSubspacePMF_dtc_eq G hG herase
  rw [pmfDualTotalCorrelationReal_def, dualTotalCorrelationReal_def,
    linearSubspacePMF_entropy G hG] at hdtc
  have hsum :
      ∑ j : Fin L,
        condEntropyRVReal (fun x ↦ x j) (Finset.univ.erase j).restrict
          (linearSubspacePMF G).toMeasure = 0 := by
    linarith
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    condEntropyRVReal_nonneg _ _ _).mp hsum i (Finset.mem_univ i)

/-- Every coordinate corresponding to a nonzero row of `G` has the uniform marginal distribution
on `ZMod 2`. -/
theorem linearSubspacePMF_marginal_uniform {L d : ℕ} (G : Matrix (Fin L) (Fin d) (ZMod 2))
    (i : Fin L) (hrow : G i ≠ 0) :
    (linearSubspacePMF G).map (fun x ↦ x i) = PMF.uniformFintype (ZMod 2) := by
  have hex : ∃ j₀ : Fin d, G i j₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hrow (funext hall)
  obtain ⟨j₀, hj₀⟩ := hex
  have hj₀_one : G i j₀ = 1 := zmod_two_eq_one_of_ne_zero hj₀
  let τ : (Fin d → ZMod 2) ≃ (Fin d → ZMod 2) :=
    { toFun := fun u ↦ Function.update u j₀ (u j₀ + 1)
      invFun := fun u ↦ Function.update u j₀ (u j₀ + 1)
      left_inv := fun u ↦ by
        ext j
        by_cases hj : j = j₀
        · subst hj
          simp [add_assoc, zmod_two_one_add_one]
        · simp [hj]
      right_inv := fun u ↦ by
        ext j
        by_cases hj : j = j₀
        · subst hj
          simp [add_assoc, zmod_two_one_add_one]
        · simp [hj] }
  have hflip : ∀ u : Fin d → ZMod 2, G.mulVec (τ u) i = G.mulVec u i + 1 := fun u ↦ by
    rw [Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have herase_eq :
        ∑ j ∈ Finset.univ.erase j₀, G i j * τ u j = ∑ j ∈ Finset.univ.erase j₀, G i j * u j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      simp [τ, hne]
    rw [herase_eq]
    have hhead : G i j₀ * τ u j₀ = G i j₀ * u j₀ + 1 := by
      simp [τ, hj₀_one]
    rw [hhead]
    ring
  let q : PMF (ZMod 2) := (linearSubspacePMF G).map (fun x ↦ x i)
  have hsymm : ∀ a : ZMod 2, q (a + 1) = q a := fun a ↦ by
    dsimp only [q, linearSubspacePMF]
    rw [PMF.map_comp, PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype, ← τ.sum_comp]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases h : a = G.mulVec u i
    · simp [h, hflip u]
    · simp [h, hflip u]
  have hq01 : q 1 = q 0 := by simpa using hsymm 0
  have hsum_q : q 0 + q 1 = 1 := by
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    have htsum := q.tsum_coe
    rw [tsum_fintype, huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)] at htsum
    exact htsum
  have htwo_q0 : (2 : ℝ≥0∞) * q 0 = 1 := by
    calc
      (2 : ℝ≥0∞) * q 0 = q 0 + q 0 := two_mul (q 0)
      _ = q 0 + q 1 := by rw [hq01]
      _ = 1 := hsum_q
  have hq0 : q 0 = (2 : ℝ≥0∞)⁻¹ := by
    calc
      q 0 = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * q 0) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      _ = (2 : ℝ≥0∞)⁻¹ := by rw [htwo_q0, mul_one]
  ext a
  change q a = (Fintype.card (ZMod 2) : ℝ≥0∞)⁻¹
  rw [ZMod.card 2, Nat.cast_ofNat]
  by_cases ha : a = 0
  · rw [ha, hq0]
  · rw [zmod_two_eq_one_of_ne_zero ha, hq01, hq0]

/-- Every coordinate corresponding to a nonzero row of `G` has marginal Shannon entropy
`Real.log 2`. -/
theorem linearSubspacePMF_marginal_entropy {L d : ℕ} (G : Matrix (Fin L) (Fin d) (ZMod 2))
    (i : Fin L) (hrow : G i ≠ 0) :
    shannonEntropyReal ((linearSubspacePMF G).toMeasure.map (fun x ↦ x i)) = Real.log 2 := by
  rw [PMF.toMeasure_map (fun x ↦ x i) (linearSubspacePMF G) (measurable_pi_apply i),
    linearSubspacePMF_marginal_uniform G i hrow, shannonEntropyReal_toMeasure,
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype (ZMod 2))).mpr rfl,
    ZMod.card 2, Nat.cast_ofNat]

/-- Total correlation of a full-column-rank linear subspace distribution whose generator has no
zero rows: `TC(G U) = (L - d) * Real.log 2`. -/
theorem linearSubspacePMF_tc {L d : ℕ} (G : Matrix (Fin L) (Fin d) (ZMod 2))
    (hG : Function.Injective G.mulVec) (hrows : ∀ i : Fin L, G i ≠ 0) :
    pmfTotalCorrelationReal (linearSubspacePMF G) Finset.univ = ((L : ℝ) - d) * Real.log 2 := by
  rw [pmfTotalCorrelationReal_def, totalCorrelationReal_def, linearSubspacePMF_entropy G hG]
  have hmarg :
      ∀ i : Fin L,
        shannonEntropyReal ((linearSubspacePMF G).toMeasure.map (fun x ↦ x i)) = Real.log 2 :=
    fun i ↦ linearSubspacePMF_marginal_entropy G i (hrows i)
  simp_rw [hmarg]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end LinearSubspace

/-! ### 2. Low-TC Parity (Checksum) Distribution -/

section ParityDistribution

/-- Generator matrix `G ∈ (ZMod 2)^{L × (L - 1)}` for the parity (checksum) distribution: the
first `L - 1` rows form the identity matrix and the last row is the all-ones vector. -/
def parityGenMatrix (L : ℕ) : Matrix (Fin L) (Fin (L - 1)) (ZMod 2) :=
  Matrix.of fun i j ↦ if i.1 < L - 1 then (if i.1 = j.1 then 1 else 0) else 1

/-- Definitional unfolding of `parityGenMatrix`. -/
lemma parityGenMatrix_def (L : ℕ) :
    parityGenMatrix L =
      Matrix.of fun i j ↦ if i.1 < L - 1 then (if i.1 = j.1 then 1 else 0) else 1 := rfl

/-- Entrywise evaluation of `parityGenMatrix L`. -/
@[simp, grind =] lemma parityGenMatrix_apply (L : ℕ) (i : Fin L) (j : Fin (L - 1)) :
    parityGenMatrix L i j = if i.1 < L - 1 then (if i.1 = j.1 then 1 else 0) else 1 := rfl

/-- Uniform parity (checksum) distribution on `Fin L → ZMod 2` generated by `parityGenMatrix L`. -/
def parityPMF (L : ℕ) : PMF (Fin L → ZMod 2) :=
  linearSubspacePMF (parityGenMatrix L)

/-- Definitional unfolding of `parityPMF`. -/
lemma parityPMF_def (L : ℕ) : parityPMF L = linearSubspacePMF (parityGenMatrix L) := rfl

/-- Evaluating `(parityGenMatrix L).mulVec u` on any systematic coordinate `i.1 < L - 1` recovers
`u ⟨i.1, hi⟩`. -/
lemma parityGenMatrix_mulVec_of_lt {L : ℕ} (u : Fin (L - 1) → ZMod 2) (i : Fin L)
    (hi : i.1 < L - 1) :
    (parityGenMatrix L).mulVec u i = u ⟨i.1, hi⟩ := by
  rw [Matrix.mulVec_apply_eq_sum]
  rw [Finset.sum_eq_single (⟨i.1, hi⟩ : Fin (L - 1))]
  · simp [parityGenMatrix_apply, hi]
  · intro j _ hj
    have hne : i.1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
    simp [parityGenMatrix_apply, hi, hne]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

/-- Evaluating `(parityGenMatrix L).mulVec u` on the last coordinate gives the XOR sum of `u`. -/
lemma parityGenMatrix_mulVec_last {L : ℕ} (hL : 1 ≤ L) (u : Fin (L - 1) → ZMod 2) :
    (parityGenMatrix L).mulVec u ⟨L - 1, by omega⟩ = ∑ j : Fin (L - 1), u j := by
  rw [Matrix.mulVec_apply_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [parityGenMatrix_apply]

/-- For `L ≥ 2`, the parity generator matrix acts injectively on `Fin (L - 1) → ZMod 2`. -/
theorem parityGenMatrix_mulVec_injective {L : ℕ} (hL : 2 ≤ L) :
    Function.Injective (parityGenMatrix L).mulVec := by
  intro u v huv
  ext j
  have hj_lt : j.1 < L := by omega
  have hcoord := congrFun huv ⟨j.1, hj_lt⟩
  rw [parityGenMatrix_mulVec_of_lt u ⟨j.1, hj_lt⟩ j.2,
    parityGenMatrix_mulVec_of_lt v ⟨j.1, hj_lt⟩ j.2] at hcoord
  exact hcoord

/-- For `L ≥ 2`, every row of `parityGenMatrix L` is nonzero. -/
theorem parityGenMatrix_row_ne_zero {L : ℕ} (hL : 2 ≤ L) (i : Fin L) :
    parityGenMatrix L i ≠ 0 := by
  intro hzero
  by_cases hi : i.1 < L - 1
  · have h1 := congrFun hzero ⟨i.1, hi⟩
    simp [parityGenMatrix_apply, hi] at h1
  · have h1 := congrFun hzero ⟨0, by omega⟩
    simp [parityGenMatrix_apply, hi] at h1

/-- Every vector `x` in the support of `parityPMF L` satisfies the checksum constraint
`x_{L-1} = ∑_{j < L - 1} x_j` over `ZMod 2`. -/
theorem parityPMF_last_coord_eq_sum {L : ℕ} (hL : 2 ≤ L) {x : Fin L → ZMod 2}
    (hx : x ∈ (parityPMF L).support) :
    x ⟨L - 1, by omega⟩ = ∑ j : Fin (L - 1), x ⟨j.1, by omega⟩ := by
  rw [parityPMF_def, mem_support_linearSubspacePMF_iff] at hx
  obtain ⟨u, rfl⟩ := hx
  rw [parityGenMatrix_mulVec_last (by omega : 1 ≤ L) u]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact (parityGenMatrix_mulVec_of_lt u ⟨j.1, by omega⟩ j.2).symm

/-- Deleting any single coordinate from the parity code still leaves an injective linear map
from `Fin (L - 1) → ZMod 2`. -/
theorem parityGenMatrix_erase_injective {L : ℕ} (hL : 2 ≤ L) (i : Fin L) :
    Function.Injective ((Finset.univ.erase i).restrict ∘ (parityGenMatrix L).mulVec) := by
  intro u v huv
  have hcoord : ∀ k : Fin L, k ≠ i →
      (parityGenMatrix L).mulVec u k = (parityGenMatrix L).mulVec v k := fun k hk ↦
    congrFun huv ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩
  by_cases hi : i.1 < L - 1
  · let j₀ : Fin (L - 1) := ⟨i.1, hi⟩
    have hne_eq : ∀ j : Fin (L - 1), j ≠ j₀ → u j = v j := fun j hj ↦ by
      let k : Fin L := ⟨j.1, by omega⟩
      have hk : k ≠ i := fun hki ↦ by
        have hval : k.1 = i.1 := congrArg Fin.val hki
        exact hj (Fin.ext hval)
      have h := hcoord k hk
      rwa [parityGenMatrix_mulVec_of_lt u k j.2, parityGenMatrix_mulVec_of_lt v k j.2] at h
    have hlast_ne : (⟨L - 1, by omega⟩ : Fin L) ≠ i := fun h ↦ by
      have hval := congrArg Fin.val h
      dsimp at hval
      omega
    have hsum := hcoord ⟨L - 1, by omega⟩ hlast_ne
    rw [parityGenMatrix_mulVec_last (by omega : 1 ≤ L) u,
      parityGenMatrix_mulVec_last (by omega : 1 ≤ L) v,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at hsum
    have herase_sum :
        ∑ j ∈ Finset.univ.erase j₀, u j = ∑ j ∈ Finset.univ.erase j₀, v j :=
      Finset.sum_congr rfl fun j hj ↦ hne_eq j (Finset.mem_erase.mp hj).1
    rw [herase_sum] at hsum
    have hj₀_eq : u j₀ = v j₀ := add_right_cancel hsum
    ext j
    by_cases hj : j = j₀
    · subst hj; exact hj₀_eq
    · exact hne_eq j hj
  · ext j
    let k : Fin L := ⟨j.1, by omega⟩
    have hk : k ≠ i := fun hki ↦ by
      have hval := congrArg Fin.val hki
      dsimp [k] at hval
      omega
    have h := hcoord k hk
    rwa [parityGenMatrix_mulVec_of_lt u k j.2, parityGenMatrix_mulVec_of_lt v k j.2] at h

/-- Each coordinate marginal of the parity distribution has Shannon entropy `Real.log 2`. -/
theorem parityPMF_marginal_entropy {L : ℕ} (hL : 2 ≤ L) (i : Fin L) :
    shannonEntropyReal ((parityPMF L).toMeasure.map (fun x ↦ x i)) = Real.log 2 :=
  linearSubspacePMF_marginal_entropy (parityGenMatrix L) i (parityGenMatrix_row_ne_zero hL i)

/-- Joint Shannon entropy of the parity distribution: `H(X) = (L - 1) * Real.log 2`. -/
theorem parityPMF_entropy {L : ℕ} (hL : 2 ≤ L) :
    subsetEntropyReal (parityPMF L).toMeasure Finset.univ = ((L : ℝ) - 1) * Real.log 2 := by
  rw [parityPMF_def, linearSubspacePMF_entropy (parityGenMatrix L)
    (parityGenMatrix_mulVec_injective hL), Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]

/-- Total correlation of the parity distribution: `TC(X) = Real.log 2`. -/
theorem parityPMF_tc {L : ℕ} (hL : 2 ≤ L) :
    pmfTotalCorrelationReal (parityPMF L) Finset.univ = Real.log 2 := by
  rw [parityPMF_def, linearSubspacePMF_tc (parityGenMatrix L)
    (parityGenMatrix_mulVec_injective hL) (parityGenMatrix_row_ne_zero hL),
    Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
  ring

/-- Dual total correlation of the parity distribution: `DTC(X) = (L - 1) * Real.log 2`. -/
theorem parityPMF_dtc {L : ℕ} (hL : 2 ≤ L) :
    pmfDualTotalCorrelationReal (parityPMF L) Finset.univ = ((L : ℝ) - 1) * Real.log 2 := by
  rw [parityPMF_def, linearSubspacePMF_dtc_eq (parityGenMatrix L)
    (parityGenMatrix_mulVec_injective hL) (parityGenMatrix_erase_injective hL),
    Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]

/-- Under the parity distribution, each coordinate is determined by the remaining coordinates, so
`H(X_i | X_{-i}) = 0`. -/
theorem parityPMF_condEntropy_erase_eq_zero {L : ℕ} (hL : 2 ≤ L) (i : Fin L) :
    condEntropyRVReal (fun x ↦ x i) (Finset.univ.erase i).restrict (parityPMF L).toMeasure = 0 :=
  linearSubspacePMF_condEntropy_erase_eq_zero (parityGenMatrix L)
    (parityGenMatrix_mulVec_injective hL) (parityGenMatrix_erase_injective hL) i

/-- Sum of leave-one-out coordinate mutual informations for the parity distribution:
`∑_i (H(X_i) - H(X_i | X_{-i})) = L * Real.log 2`. -/
theorem parityPMF_sum_mutualInfo {L : ℕ} (hL : 2 ≤ L) :
    ∑ i : Fin L,
      (shannonEntropyReal ((parityPMF L).toMeasure.map (fun x ↦ x i)) -
        condEntropyRVReal (fun x ↦ x i) (Finset.univ.erase i).restrict (parityPMF L).toMeasure) =
      (L : ℝ) * Real.log 2 := by
  rw [← totalCorrelationReal_add_dualTotalCorrelationReal (parityPMF L).toMeasure Finset.univ,
    ← pmfTotalCorrelationReal_def, ← pmfDualTotalCorrelationReal_def,
    parityPMF_tc hL, parityPMF_dtc hL]
  ring

end ParityDistribution

/-! ### 3. Repetition Code Witness (`d = 1`) -/

section RepetitionDistribution

/-- Rank-1 all-ones generator matrix `G ∈ (ZMod 2)^{L × 1}` for the repetition distribution. -/
def allOnesMatrix (L : ℕ) : Matrix (Fin L) (Fin 1) (ZMod 2) :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `allOnesMatrix`. -/
lemma allOnesMatrix_def (L : ℕ) :
    allOnesMatrix L = Matrix.of (fun (_ : Fin L) (_ : Fin 1) ↦ (1 : ZMod 2)) := rfl

/-- Entrywise evaluation of `allOnesMatrix L`. -/
@[simp, grind =] lemma allOnesMatrix_apply (L : ℕ) (i : Fin L) (j : Fin 1) :
    allOnesMatrix L i j = 1 := rfl

/-- Repetition distribution on `Fin L → ZMod 2` generated by `allOnesMatrix L`. -/
def allOnesPMF (L : ℕ) : PMF (Fin L → ZMod 2) :=
  linearSubspacePMF (allOnesMatrix L)

/-- Definitional unfolding of `allOnesPMF`. -/
lemma allOnesPMF_def (L : ℕ) : allOnesPMF L = linearSubspacePMF (allOnesMatrix L) := rfl

/-- Evaluating `(allOnesMatrix L).mulVec u` repeats the single latent bit `u 0` at every index. -/
@[simp] lemma allOnesMatrix_mulVec_apply (L : ℕ) (u : Fin 1 → ZMod 2) (i : Fin L) :
    (allOnesMatrix L).mulVec u i = u 0 := by
  rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_one]
  simp [allOnesMatrix_apply]

/-- For `L ≥ 1`, the all-ones generator matrix acts injectively on `Fin 1 → ZMod 2`. -/
theorem allOnesMatrix_mulVec_injective {L : ℕ} (hL : 1 ≤ L) :
    Function.Injective (allOnesMatrix L).mulVec := by
  intro u v huv
  have h0 := congrFun huv ⟨0, by omega⟩
  rw [allOnesMatrix_mulVec_apply, allOnesMatrix_mulVec_apply] at h0
  ext j
  rw [Fin.eq_zero j]
  exact h0

/-- Every row of `allOnesMatrix L` is nonzero. -/
theorem allOnesMatrix_row_ne_zero (L : ℕ) (i : Fin L) : allOnesMatrix L i ≠ 0 := by
  intro hzero
  have h1 := congrFun hzero 0
  simp [allOnesMatrix_apply] at h1

/-- For `L ≥ 2`, deleting any single row from `allOnesMatrix L` preserves injectivity. -/
theorem allOnesMatrix_erase_injective {L : ℕ} (hL : 2 ≤ L) (i : Fin L) :
    Function.Injective ((Finset.univ.erase i).restrict ∘ (allOnesMatrix L).mulVec) := by
  intro u v huv
  let k : Fin L := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hk : k ≠ i := by
    intro hki
    have hval := congrArg Fin.val hki
    by_cases hi0 : i.1 = 0
    · simp [k, hi0] at hval
    · simp [k, hi0] at hval
      exact hi0 hval.symm
  have hcoord : (allOnesMatrix L).mulVec u k = (allOnesMatrix L).mulVec v k :=
    congrFun huv ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩
  rw [allOnesMatrix_mulVec_apply, allOnesMatrix_mulVec_apply] at hcoord
  ext j
  rw [Fin.eq_zero j]
  exact hcoord

/-- Every vector in the support of `allOnesPMF L` has identical coordinates. -/
theorem allOnesPMF_support_const {L : ℕ} {x : Fin L → ZMod 2} (hx : x ∈ (allOnesPMF L).support)
    (i j : Fin L) : x i = x j := by
  rw [allOnesPMF_def, mem_support_linearSubspacePMF_iff] at hx
  obtain ⟨u, rfl⟩ := hx
  rw [allOnesMatrix_mulVec_apply, allOnesMatrix_mulVec_apply]

/-- Every coordinate marginal of `allOnesPMF L` has Shannon entropy `Real.log 2`. -/
theorem allOnesPMF_marginal_entropy (L : ℕ) (i : Fin L) :
    shannonEntropyReal ((allOnesPMF L).toMeasure.map (fun x ↦ x i)) = Real.log 2 :=
  linearSubspacePMF_marginal_entropy (allOnesMatrix L) i (allOnesMatrix_row_ne_zero L i)

/-- Joint Shannon entropy of `allOnesPMF L` for `L ≥ 1`: `H(X) = Real.log 2`. -/
theorem allOnesPMF_entropy {L : ℕ} (hL : 1 ≤ L) :
    subsetEntropyReal (allOnesPMF L).toMeasure Finset.univ = Real.log 2 := by
  rw [allOnesPMF_def, linearSubspacePMF_entropy (allOnesMatrix L)
    (allOnesMatrix_mulVec_injective hL)]
  simp

/-- Total correlation of `allOnesPMF L` for `L ≥ 1`: `TC(X) = (L - 1) * Real.log 2`. -/
theorem allOnesPMF_tc {L : ℕ} (hL : 1 ≤ L) :
    pmfTotalCorrelationReal (allOnesPMF L) Finset.univ = ((L : ℝ) - 1) * Real.log 2 := by
  rw [allOnesPMF_def, linearSubspacePMF_tc (allOnesMatrix L)
    (allOnesMatrix_mulVec_injective hL) (allOnesMatrix_row_ne_zero L)]
  simp

/-- Exact dual total correlation of `allOnesPMF L` for `L ≥ 2`: `DTC(X) = Real.log 2`. -/
theorem allOnesPMF_dtc {L : ℕ} (hL : 2 ≤ L) :
    pmfDualTotalCorrelationReal (allOnesPMF L) Finset.univ = Real.log 2 := by
  rw [allOnesPMF_def, linearSubspacePMF_dtc_eq (allOnesMatrix L)
    (allOnesMatrix_mulVec_injective (by omega : 1 ≤ L)) (allOnesMatrix_erase_injective hL)]
  simp

/-- Exact mirror-image TC/DTC separation for `L ≥ 2`: `parityPMF L` satisfies
`(TC, DTC) = (log 2, (L - 1) log 2)`, while `allOnesPMF L` satisfies
`(TC, DTC) = ((L - 1) log 2, log 2)`. -/
theorem parity_and_allOnes_tc_dtc_separation {L : ℕ} (hL : 2 ≤ L) :
    pmfTotalCorrelationReal (parityPMF L) Finset.univ = Real.log 2 ∧
    pmfDualTotalCorrelationReal (parityPMF L) Finset.univ = ((L : ℝ) - 1) * Real.log 2 ∧
    pmfTotalCorrelationReal (allOnesPMF L) Finset.univ = ((L : ℝ) - 1) * Real.log 2 ∧
    pmfDualTotalCorrelationReal (allOnesPMF L) Finset.univ = Real.log 2 :=
  ⟨parityPMF_tc hL, parityPMF_dtc hL, allOnesPMF_tc (by omega : 1 ≤ L), allOnesPMF_dtc hL⟩

end RepetitionDistribution

/-! ### 4. Reed–Solomon Code Distribution over Finite Fields -/

section ReedSolomonDistribution

private lemma log_card_fin_fun {F : Type*} [Fintype F] (d : ℕ) :
    Real.log (Fintype.card (Fin d → F)) = (d : ℝ) * Real.log (Fintype.card F) := by
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]

private lemma measurable_finset_restrict_field {L : ℕ} {F : Type*} [MeasurableSpace F]
    (S : Finset (Fin L)) : Measurable (S.restrict : (Fin L → F) → (↥S → F)) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1

/-- Polynomial evaluation map `(c_0, ..., c_{d-1}) ↦ (∑_{j < d} c_j α_i^j)_{i < L}` encoding a
$d$-dimensional Reed–Solomon code at evaluation points `α : Fin L → F`. -/
def reedSolomonEval {L : ℕ} {F : Type*} [Semiring F] (α : Fin L → F) (d : ℕ)
    (c : Fin d → F) : Fin L → F :=
  fun i ↦ ∑ j : Fin d, c j * α i ^ (j : ℕ)

/-- Definitional unfolding of `reedSolomonEval`. -/
lemma reedSolomonEval_def {L : ℕ} {F : Type*} [Semiring F] (α : Fin L → F) (d : ℕ)
    (c : Fin d → F) :
    reedSolomonEval α d c = fun i ↦ ∑ j : Fin d, c j * α i ^ (j : ℕ) := rfl

/-- Coordinatewise evaluation of `reedSolomonEval`. -/
@[simp, grind =] lemma reedSolomonEval_apply {L : ℕ} {F : Type*} [Semiring F]
    (α : Fin L → F) (d : ℕ) (c : Fin d → F) (i : Fin L) :
    reedSolomonEval α d c i = ∑ j : Fin d, c j * α i ^ (j : ℕ) := rfl

/-- Uniform distribution $p_{\mathrm{data}}^{\mathrm{RS}}$ over the $d$-dimensional Reed–Solomon
code in $F^L$ evaluated at `α : Fin L → F`. -/
def reedSolomonPMF {L : ℕ} {F : Type*} [Semiring F] [Fintype F]
    (α : Fin L → F) (d : ℕ) : PMF (Fin L → F) :=
  (PMF.uniformFintype (Fin d → F)).map (reedSolomonEval α d)

/-- Definitional unfolding of `reedSolomonPMF`. -/
lemma reedSolomonPMF_def {L : ℕ} {F : Type*} [Semiring F] [Fintype F]
    (α : Fin L → F) (d : ℕ) :
    reedSolomonPMF α d = (PMF.uniformFintype (Fin d → F)).map (reedSolomonEval α d) := rfl

private lemma poly_finset_sum_coeff {ι F : Type*} [Semiring F]
    (s : Finset ι) (f : ι → Polynomial F) (n : ℕ) :
    (∑ j ∈ s, f j).coeff n = ∑ j ∈ s, (f j).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma poly_eval_finset_sum {ι F : Type*} [Semiring F]
    (s : Finset ι) (f : ι → Polynomial F) (x : F) :
    (∑ j ∈ s, f j).eval x = ∑ j ∈ s, (f j).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

/-- On any subset $S \subseteq \mathrm{Fin}\,L$ of size $|S| \ge d$ with distinct evaluation points
`Function.Injective α`, restricting `reedSolomonEval α d` to $S$ is injective because a nonzero
polynomial of degree $< d$ over a field has fewer than $d$ roots. -/
theorem reedSolomonEval_restrict_injective {L d : ℕ} {F : Type*} [Field F]
    {α : Fin L → F} (hα : Function.Injective α) {S : Finset (Fin L)} (hdS : d ≤ S.card) :
    Function.Injective (S.restrict ∘ reedSolomonEval α d) := by
  classical
  intro c₁ c₂ heq
  by_cases hd0 : d = 0
  · subst hd0; exact Subsingleton.elim c₁ c₂
  · by_contra hne
    have hex : ∃ j₀ : Fin d, c₁ j₀ - c₂ j₀ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (funext fun j ↦ sub_eq_zero.mp (hall j))
    obtain ⟨j₀, hj₀⟩ := hex
    let P : Polynomial F := ∑ j : Fin d, Polynomial.C (c₁ j - c₂ j) * Polynomial.X ^ (j : ℕ)
    have hcoeff : P.coeff j₀.1 = c₁ j₀ - c₂ j₀ := by
      rw [poly_finset_sum_coeff]
      simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj
        have hne_val : j₀.1 ≠ (j : ℕ) := fun h ↦ hj (Fin.ext h.symm)
        rw [ite_eq_right hne_val, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
    have hP_ne : P ≠ 0 := by
      intro h0
      rw [h0, Polynomial.coeff_zero] at hcoeff
      exact hj₀ hcoeff.symm
    have hdeg : P.natDegree < d := by
      by_contra! hd_le
      have h0 : P.coeff P.natDegree = 0 := by
        rw [poly_finset_sum_coeff]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          ite_eq_right (by omega : P.natDegree ≠ (j : ℕ)), mul_zero]
      exact (Polynomial.leadingCoeff_ne_zero.mpr hP_ne) (Polynomial.coeff_natDegree.symm.trans h0)
    have hroot : ∀ x ∈ S.image α, x ∈ P.roots := by
      intro x hx
      obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hx
      rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def, poly_eval_finset_sum]
      simp_rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        sub_mul]
      rw [Finset.sum_sub_distrib]
      have hi : ∑ j, c₁ j * α i ^ (j : ℕ) = ∑ j, c₂ j * α i ^ (j : ℕ) := congrFun heq ⟨i, hiS⟩
      exact sub_eq_zero.mpr hi
    have hcard_le : (S.image α).card ≤ P.roots.card := by
      have hsub : S.image α ⊆ P.roots.toFinset :=
        fun x hx ↦ Multiset.mem_toFinset.mpr (hroot x hx)
      exact (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le P.roots)
    have hroots_le : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
    rw [Finset.card_image_of_injective S hα] at hcard_le
    omega

/-- Full-sequence injectivity of `reedSolomonEval α d` when $d \le L$ and `α` is injective. -/
theorem reedSolomonEval_injective {L d : ℕ} {F : Type*} [Field F]
    {α : Fin L → F} (hα : Function.Injective α) (hdL : d ≤ L) :
    Function.Injective (reedSolomonEval α d) := by
  intro c₁ c₂ heq
  exact reedSolomonEval_restrict_injective hα
    (S := Finset.univ) (by simpa using hdL) (congrArg Finset.univ.restrict heq)

/-- Pointwise mass formula for `reedSolomonPMF`: for $d \le L$ and injective evaluation points `α`,
`reedSolomonPMF α d x` equals `(|F|^d)⁻¹` iff `x` is the evaluation of a polynomial of degree
$< d$, and `0` otherwise. -/
theorem reedSolomonPMF_apply {L d : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : Fin L → F} (hα : Function.Injective α) (hdL : d ≤ L) (x : Fin L → F) :
    reedSolomonPMF α d x =
      if ∃ c : Fin d → F, reedSolomonEval α d c = x then
        ((Fintype.card F : ℝ≥0∞) ^ d)⁻¹
      else 0 := by
  rw [reedSolomonPMF_def, PMF.map_apply, tsum_fintype]
  have hinj := reedSolomonEval_injective hα hdL
  split_ifs with hex
  · obtain ⟨c₀, rfl⟩ := hex
    rw [Finset.sum_eq_single c₀]
    · simp [PMF.uniformFintype_apply, Fintype.card_fin]
    · intro c _ hc
      exact ite_eq_right fun h ↦ hc (hinj h.symm)
    · intro hnot
      exact absurd (Finset.mem_univ c₀) hnot
  · push Not at hex
    exact Finset.sum_eq_zero fun c _ ↦ ite_eq_right fun h ↦ hex c h.symm

/-- Subset entropy of `reedSolomonPMF α d` on any subset $S$ of cardinality $|S| \ge d$:
$H(X_S) = d \log |F|$. -/
theorem reedSolomonPMF_subsetEntropy {L d : ℕ} {F : Type*} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    {α : Fin L → F} (hα : Function.Injective α) {S : Finset (Fin L)} (hdS : d ≤ S.card) :
    subsetEntropyReal (reedSolomonPMF α d).toMeasure S = (d : ℝ) * Real.log (Fintype.card F) := by
  have hcomp :
      (reedSolomonPMF α d).map S.restrict =
        (PMF.uniformFintype (Fin d → F)).map (S.restrict ∘ reedSolomonEval α d) := by
    rw [reedSolomonPMF_def, PMF.map_comp]
  rw [subsetEntropyReal_eq_shannonEntropyReal,
    PMF.toMeasure_map S.restrict (reedSolomonPMF α d) (measurable_finset_restrict_field S),
    shannonEntropyReal_toMeasure,
    pmfShannonEntropyReal_uniform_of_inj (S.restrict ∘ reedSolomonEval α d)
      (reedSolomonEval_restrict_injective hα hdS) _ hcomp,
    log_card_fin_fun]

/-- Joint Shannon entropy of `reedSolomonPMF α d` for $d \le L$: $H(X) = d \log |F|$. -/
theorem reedSolomonPMF_entropy {L d : ℕ} {F : Type*} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    {α : Fin L → F} (hα : Function.Injective α) (hdL : d ≤ L) :
    subsetEntropyReal (reedSolomonPMF α d).toMeasure Finset.univ =
      (d : ℝ) * Real.log (Fintype.card F) :=
  reedSolomonPMF_subsetEntropy hα (by simpa using hdL)

/-- For $1 \le d$, every single coordinate marginal of `reedSolomonPMF α d` is uniform on $F$. -/
theorem reedSolomonPMF_marginal_uniform {L d : ℕ} {F : Type*} [Field F] [Fintype F]
    (α : Fin L → F) (hd : 1 ≤ d) (i : Fin L) :
    (reedSolomonPMF α d).map (fun x ↦ x i) = PMF.uniformFintype F := by
  classical
  let j₀ : Fin d := ⟨0, hd⟩
  let τ (δ : F) : (Fin d → F) ≃ (Fin d → F) :=
    { toFun := fun c ↦ Function.update c j₀ (c j₀ + δ)
      invFun := fun c ↦ Function.update c j₀ (c j₀ - δ)
      left_inv := fun c ↦ by
        ext j; by_cases hj : j = j₀
        · subst hj; simp
        · simp [hj]
      right_inv := fun c ↦ by
        ext j; by_cases hj : j = j₀
        · subst hj; simp
        · simp [hj] }
  have hshift : ∀ (δ : F) (c : Fin d → F),
      reedSolomonEval α d (τ δ c) i = reedSolomonEval α d c i + δ := fun δ c ↦ by
    simp only [reedSolomonEval_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have herase : ∑ j ∈ Finset.univ.erase j₀, τ δ c j * α i ^ (j : ℕ) =
        ∑ j ∈ Finset.univ.erase j₀, c j * α i ^ (j : ℕ) :=
      Finset.sum_congr rfl fun j hj ↦ by simp [τ, (Finset.mem_erase.mp hj).1]
    have hj0_pow : α i ^ (j₀ : ℕ) = 1 := pow_zero (α i)
    rw [herase, hj0_pow]; simp [τ]; ring
  let q : PMF F := (reedSolomonPMF α d).map (fun x ↦ x i)
  have hconst : ∀ a : F, q a = q 0 := fun a ↦ by
    dsimp only [q, reedSolomonPMF]
    rw [PMF.map_comp, PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype, ← (τ a).sum_comp]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have h1 : ∑ j, τ a c j * α i ^ (j : ℕ) = (∑ j, c j * α i ^ (j : ℕ)) + a := hshift a c
    have hiff : (a = ∑ j, τ a c j * α i ^ (j : ℕ)) ↔ (0 = ∑ j, c j * α i ^ (j : ℕ)) := by
      rw [h1]
      constructor
      · intro h
        have h' : a - a = (∑ j, c j * α i ^ (j : ℕ)) + a - a := congrArg (· - a) h
        simpa using h'
      · intro h
        rw [← h, zero_add]
    simp [hiff]
  have hsum : (Fintype.card F : ℝ≥0∞) * q 0 = 1 := by
    have htsum := q.tsum_coe
    rw [tsum_fintype] at htsum
    simp_rw [hconst] at htsum
    simpa [Finset.sum_const, nsmul_eq_mul] using htsum
  have hcard_ne : (Fintype.card F : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hq0 : q 0 = (Fintype.card F : ℝ≥0∞)⁻¹ := by
    calc
      q 0 = (Fintype.card F : ℝ≥0∞)⁻¹ * ((Fintype.card F : ℝ≥0∞) * q 0) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hcard_ne (ENNReal.natCast_ne_top _), one_mul]
      _ = (Fintype.card F : ℝ≥0∞)⁻¹ := by rw [hsum, mul_one]
  ext a
  change q a = (Fintype.card F : ℝ≥0∞)⁻¹
  rw [hconst a, hq0]

/-- Coordinate marginal entropy of `reedSolomonPMF α d` for $1 \le d$: $H(X_i) = \log |F|$. -/
theorem reedSolomonPMF_marginal_entropy {L d : ℕ} {F : Type*} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    (α : Fin L → F) (hd : 1 ≤ d) (i : Fin L) :
    shannonEntropyReal ((reedSolomonPMF α d).toMeasure.map (fun x ↦ x i)) =
      Real.log (Fintype.card F) := by
  rw [PMF.toMeasure_map (fun x ↦ x i) (reedSolomonPMF α d) (measurable_pi_apply i),
    reedSolomonPMF_marginal_uniform α hd i, shannonEntropyReal_toMeasure,
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype F)).mpr rfl]

/-- **Total correlation of the Reed–Solomon code distribution**: for $1 \le d \le L$ and injective
evaluation points `α`, $\mathrm{TC}(p_{\mathrm{data}}^{\mathrm{RS}}) = (L - d)\log |F|$. -/
theorem reedSolomonPMF_tc {L d : ℕ} {F : Type*} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    {α : Fin L → F} (hα : Function.Injective α) (hd : 1 ≤ d) (hdL : d ≤ L) :
    pmfTotalCorrelationReal (reedSolomonPMF α d) Finset.univ =
      ((L : ℝ) - d) * Real.log (Fintype.card F) := by
  rw [pmfTotalCorrelationReal_def, totalCorrelationReal_def, reedSolomonPMF_entropy hα hdL]
  have hmarg : ∀ i : Fin L,
      shannonEntropyReal ((reedSolomonPMF α d).toMeasure.map (fun x ↦ x i)) =
        Real.log (Fintype.card F) :=
    fun i ↦ reedSolomonPMF_marginal_entropy α hd i
  simp_rw [hmarg]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Dual total correlation of the Reed–Solomon code distribution**: for $d + 1 \le L$ and
injective evaluation points `α`, $\mathrm{DTC}(p_{\mathrm{data}}^{\mathrm{RS}}) = d\log |F|$. -/
theorem reedSolomonPMF_dtc {L d : ℕ} {F : Type*} [Field F] [Fintype F]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    {α : Fin L → F} (hα : Function.Injective α) (hdL : d + 1 ≤ L) :
    pmfDualTotalCorrelationReal (reedSolomonPMF α d) Finset.univ =
      (d : ℝ) * Real.log (Fintype.card F) := by
  rw [pmfDualTotalCorrelationReal_def, dualTotalCorrelationReal_eq_polymatroidDTC,
    polymatroidDTC_def, reedSolomonPMF_entropy hα (by omega : d ≤ L)]
  have hzero : ∀ i : Fin L,
      (d : ℝ) * Real.log (Fintype.card F) -
        subsetEntropyReal (reedSolomonPMF α d).toMeasure (Finset.univ.erase i) = 0 := fun i ↦ by
    have hcard : d ≤ (Finset.univ.erase i).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    rw [reedSolomonPMF_subsetEntropy hα hcard, sub_self]
  simp [hzero]

end ReedSolomonDistribution

end Papers.arxiv_2602_20126

end
