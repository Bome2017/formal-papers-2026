module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksa Milojevic, Benny Sudakov, "On the
   Probability a Weighted Bernoulli Sum Exceeds Its Mean", arXiv:2606.30287,
   https://arxiv.org/abs/2606.30287. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.ManickamMiklosSinghi
public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2606_30287.Counterexamples

/-!
# Random `0/1`-Matrix Coupling and Reduction to Nonnegative `k`-Sums

This module formalizes the restricted Manickam–Miklós–Singhi variant, the random one-hot-column
`0/1`-matrix and uniform `k`-subset coupling, Claims 1 and 2, the unconditional `p = 1 / n`
bound of Alon–Emek–Feldman–Tennenholtz, Theorem 4, the Manickam–Miklós–Singhi `p ≤ 1 / 4`
corollary, and the `c = 3` threshold sharpness in Aleksa Milojević and Benny Sudakov,
*On the Probability a Weighted Bernoulli Sum Exceeds Its Mean* (`arXiv:2606.30287v1`), proved in
standard Lean axioms.

## Main declarations

* **Restricted Manickam–Miklós–Singhi variant (`namespace Finset`)**:
  - `Finset.RestrictedMMSAt`, `Finset.restrictedMMSAt_def`, `Finset.restrictedMMSAt_iff`,
    `Finset.RestrictedMMSAt.mono`, `Finset.ManickamMiklosSinghiAt.restrictedMMSAt`,
    `Finset.restrictedMMSAt_one_right`.
  - `Finset.RestrictedMMSVariantAt`, `Finset.restrictedMMSVariantAt_def`,
    `Finset.restrictedMMSVariantAt_iff`, `Finset.RestrictedMMSVariantAt.mono_slope`,
    `Finset.restrictedMMSVariantAt_of_forall`,
    `Finset.ManickamMiklosSinghiConjecture.restrictedMMSVariantAt_four`.
  - `Finset.RestrictedMMSVariantConjecture`, `Finset.restrictedMMSVariantConjecture_def`,
    `Finset.restrictedMMSVariantConjecture_iff`.
* **Random one-hot-column `0/1`-matrix and sample measures (`namespace ProbabilityTheory`)**:
  - `ProbabilityTheory.oneHotColMatrix`, `ProbabilityTheory.oneHotColMatrix_def`,
    `ProbabilityTheory.oneHotColMatrix_apply`, `ProbabilityTheory.oneHotColMatrix_eq_zero_or_one`,
    `ProbabilityTheory.oneHotColMatrix_nonneg`, `ProbabilityTheory.sum_col_oneHotColMatrix`,
    `ProbabilityTheory.mulVec_oneHotColMatrix_apply`,
    `ProbabilityTheory.sum_mulVec_oneHotColMatrix`.
  - `ProbabilityTheory.subsetRowSum`, `ProbabilityTheory.subsetRowSum_def`,
    `ProbabilityTheory.subsetRowSum_apply`,
    `ProbabilityTheory.subsetRowSum_eq_weighted_indicator`.
  - `ProbabilityTheory.colChoiceMeasure`, `ProbabilityTheory.colChoiceMeasure_def`,
    `ProbabilityTheory.instIsProbabilityMeasureColChoiceMeasure`,
    `ProbabilityTheory.uniformPowersetCardMeasure`,
    `ProbabilityTheory.uniformPowersetCardMeasure_def`,
    `ProbabilityTheory.isProbabilityMeasure_uniformPowersetCardMeasure`,
    `ProbabilityTheory.matrixSubsetMeasure`, `ProbabilityTheory.matrixSubsetMeasure_def`,
    `ProbabilityTheory.isProbabilityMeasure_matrixSubsetMeasure`.
* **Distributional equivalence and nonnegative `k`-sum reduction (`namespace ProbabilityTheory`)**:
  - Claim 1: `ProbabilityTheory.hasLaw_colIndicator_bernoulliVecMeasure`,
    `ProbabilityTheory.hasLaw_jointColIndicator_bernoulliVecMeasure`,
    `ProbabilityTheory.identDistrib_subsetRowSum_weightedSum`,
    `ProbabilityTheory.measureReal_subsetRowSum_ge_eq`,
    `ProbabilityTheory.measureReal_subsetRowSum_ge_eq_of_hasLaw`.
  - Claim 2: `ProbabilityTheory.shiftedRowSum`, `ProbabilityTheory.shiftedRowSum_def`,
    `ProbabilityTheory.shiftedRowSum_apply`, `ProbabilityTheory.sum_shiftedRowSum_eq_zero`,
    `ProbabilityTheory.card_nonneg_shiftedRowSum_le`,
    `ProbabilityTheory.shiftedRowSum_eq_neg_inv_of_lt_zero`,
    `ProbabilityTheory.div_le_measureReal_subsetRowSum_of_restrictedMMSAt`,
    `ProbabilityTheory.inv_natCast_le_measureReal_subsetRowSum_one`.
* **Main implications, unconditional `p = 1 / n` bound, and threshold sharpness**:
  - `ProbabilityTheory.weightedBernoulliMeanBoundAt_of_eq_inv_natCast`,
    `ProbabilityTheory.weightedBernoulliMeanBoundAt_inv_natCast`,
    `ProbabilityTheory.weightedBernoulliMeanBoundAt_third`,
    `ProbabilityTheory.inv_natCast_le_measureReal_weightedSum`.
  - `ProbabilityTheory.weightedBernoulliMeanBoundAt_rat_of_restrictedMMSVariantAt`,
    `ProbabilityTheory.weightedBernoulliMeanBoundAt_of_restrictedMMSVariantAt_le`,
    `ProbabilityTheory.weightedBernoulliMeanBoundAt_of_restrictedMMSVariantAt`,
    `ProbabilityTheory.le_measureReal_weightedSum_of_restrictedMMSVariantAt`.
  - `ProbabilityTheory.weightedBernoulliMeanConjecture_of_restrictedMMSVariantConjecture`,
    `ProbabilityTheory.le_measureReal_weightedSum_of_restrictedMMSVariantConjecture`.
  - `ProbabilityTheory.weightedBernoulliMeanBoundAt_of_manickamMiklosSinghiConjecture`,
    `ProbabilityTheory.not_restrictedMMSVariantAt_of_lt_three`.

## Source correspondence

* `main.tex`:
  - Section 1, line 138 (`AEFT13` coupling bound at `p = 1 / n`):
    `ProbabilityTheory.weightedBernoulliMeanBoundAt_of_eq_inv_natCast`,
    `ProbabilityTheory.weightedBernoulliMeanBoundAt_inv_natCast`,
    `ProbabilityTheory.weightedBernoulliMeanBoundAt_third`,
    `ProbabilityTheory.inv_natCast_le_measureReal_weightedSum`.
  - Conjecture  (Section 1, lines 163–166):
    `Finset.RestrictedMMSAt`, `Finset.RestrictedMMSVariantAt`,
    `Finset.RestrictedMMSVariantConjecture`.
  - Section 1, line 168 (implication from the Manickam–Miklós–Singhi conjecture for `p ≤ 1 / 4`):
    `ProbabilityTheory.weightedBernoulliMeanBoundAt_of_manickamMiklosSinghiConjecture`.
  - Theorem  (Section 1, lines 170–172) and proof (Section 2, lines 176–207):
    `ProbabilityTheory.oneHotColMatrix`, `ProbabilityTheory.subsetRowSum`,
    `ProbabilityTheory.matrixSubsetMeasure`,
    `ProbabilityTheory.identDistrib_subsetRowSum_weightedSum` (Claim 1, lines 184–189),
    `ProbabilityTheory.div_le_measureReal_subsetRowSum_of_restrictedMMSAt` (Claim 2,
    lines 191–203), `ProbabilityTheory.weightedBernoulliMeanBoundAt_of_restrictedMMSVariantAt`,
    `ProbabilityTheory.weightedBernoulliMeanBoundAt_of_restrictedMMSVariantAt_le`,
    `ProbabilityTheory.le_measureReal_weightedSum_of_restrictedMMSVariantAt`,
    `ProbabilityTheory.weightedBernoulliMeanConjecture_of_restrictedMMSVariantConjecture`,
    `ProbabilityTheory.le_measureReal_weightedSum_of_restrictedMMSVariantConjecture`,
    `ProbabilityTheory.not_restrictedMMSVariantAt_of_lt_three`.

## Formalization Notes

None.
-/

public section

open scoped Nat

namespace Finset

/-! ### Restricted Manickam–Miklós–Singhi variant -/

/-- Pointwise restricted Manickam–Miklós–Singhi property at `(n, k, C)`: for every zero-sum vector
`x : Fin n → ℝ` having at most `C` nonnegative entries and all negative entries mutually equal, at
least `(n - 1).choose (k - 1)` subsets of `Fin n` of size `k` have nonnegative partial sum. -/
def RestrictedMMSAt (n k : ℕ) (C : ℝ) : Prop :=
  ∀ x : Fin n → ℝ, ∑ i, x i = 0 →
    (#(Finset.univ.filter (fun i ↦ 0 ≤ x i)) : ℝ) ≤ C →
    (∀ i j : Fin n, x i < 0 → x j < 0 → x i = x j) →
    (n - 1).choose (k - 1) ≤ #(nonnegSumPowersetCard k x)

/-- Definitional unfolding of `Finset.RestrictedMMSAt`. -/
theorem restrictedMMSAt_def (n k : ℕ) (C : ℝ) :
    RestrictedMMSAt n k C =
      (∀ x : Fin n → ℝ, ∑ i, x i = 0 →
        (#(Finset.univ.filter (fun i ↦ 0 ≤ x i)) : ℝ) ≤ C →
        (∀ i j : Fin n, x i < 0 → x j < 0 → x i = x j) →
        (n - 1).choose (k - 1) ≤ #(nonnegSumPowersetCard k x)) := by
  rfl

/-- Characterization of `Finset.RestrictedMMSAt`. -/
@[simp, grind =]
theorem restrictedMMSAt_iff {n k : ℕ} {C : ℝ} :
    RestrictedMMSAt n k C ↔
      ∀ x : Fin n → ℝ, ∑ i, x i = 0 →
        (#(Finset.univ.filter (fun i ↦ 0 ≤ x i)) : ℝ) ≤ C →
        (∀ i j : Fin n, x i < 0 → x j < 0 → x i = x j) →
        (n - 1).choose (k - 1) ≤ #(nonnegSumPowersetCard k x) := by
  exact Iff.rfl

/-- Lowering the upper bound `C` on the number of nonnegative coordinates preserves
`RestrictedMMSAt`. -/
theorem RestrictedMMSAt.mono {n k : ℕ} {C₁ C₂ : ℝ} (h : RestrictedMMSAt n k C₂) (hC : C₁ ≤ C₂) :
    RestrictedMMSAt n k C₁ :=
  fun x hx hcnt hneg ↦ h x hx (hcnt.trans hC) hneg

/-- The full `ManickamMiklosSinghiAt n k` bound implies `RestrictedMMSAt n k C` for every `C`. -/
theorem ManickamMiklosSinghiAt.restrictedMMSAt {n k : ℕ} (h : ManickamMiklosSinghiAt n k)
    (C : ℝ) : RestrictedMMSAt n k C := by
  rw [manickamMiklosSinghiAt_iff] at h
  exact fun x hx _ _ ↦ h x hx

/-- Unconditional validity of `RestrictedMMSAt n 1 C` for `1 ≤ n`. -/
theorem restrictedMMSAt_one_right {n : ℕ} (hn : 1 ≤ n) (C : ℝ) : RestrictedMMSAt n 1 C :=
  (manickamMiklosSinghiAt_one_right hn).restrictedMMSAt C

/-- Asymptotic restricted Manickam–Miklós–Singhi property at linear slope `c`: for every `C > 0`,
there exists a threshold `N₀` such that `RestrictedMMSAt n k C` holds for all `n, k ≥ N₀`
satisfying `c * k ≤ n`. -/
def RestrictedMMSVariantAt (c : ℝ) : Prop :=
  ∀ C : ℝ, 0 < C → ∃ N₀ : ℕ, ∀ ⦃n k : ℕ⦄,
    N₀ ≤ n → N₀ ≤ k → c * (k : ℝ) ≤ (n : ℝ) → RestrictedMMSAt n k C

/-- Definitional unfolding of `Finset.RestrictedMMSVariantAt`. -/
theorem restrictedMMSVariantAt_def (c : ℝ) :
    RestrictedMMSVariantAt c =
      (∀ C : ℝ, 0 < C → ∃ N₀ : ℕ, ∀ ⦃n k : ℕ⦄,
        N₀ ≤ n → N₀ ≤ k → c * (k : ℝ) ≤ (n : ℝ) → RestrictedMMSAt n k C) := by
  rfl

/-- Characterization of `Finset.RestrictedMMSVariantAt`. -/
@[simp, grind =]
theorem restrictedMMSVariantAt_iff {c : ℝ} :
    RestrictedMMSVariantAt c ↔
      ∀ C : ℝ, 0 < C → ∃ N₀ : ℕ, ∀ ⦃n k : ℕ⦄,
        N₀ ≤ n → N₀ ≤ k → c * (k : ℝ) ≤ (n : ℝ) → RestrictedMMSAt n k C := by
  exact Iff.rfl

/-- Increasing the slope threshold `c₁ ≤ c₂` preserves `RestrictedMMSVariantAt`. -/
theorem RestrictedMMSVariantAt.mono_slope {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂)
    (h : RestrictedMMSVariantAt c₁) : RestrictedMMSVariantAt c₂ := by
  intro C hC
  obtain ⟨N₀, hN₀⟩ := h C hC
  refine ⟨N₀, fun n k hn hk hc₂k ↦ hN₀ hn hk ?_⟩
  exact (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg k)).trans hc₂k

/-- If `RestrictedMMSAt n k C` holds for all positive `n, k ≥ 1` with `c * k ≤ n`, then
`RestrictedMMSVariantAt c` holds with threshold `N₀ = 1`. -/
theorem restrictedMMSVariantAt_of_forall {c : ℝ}
    (h : ∀ C : ℝ, 0 < C → ∀ ⦃n k : ℕ⦄,
      1 ≤ n → 1 ≤ k → c * (k : ℝ) ≤ (n : ℝ) → RestrictedMMSAt n k C) :
    RestrictedMMSVariantAt c :=
  fun C hC ↦ ⟨1, fun _ _ hn hk hck ↦ h C hC hn hk hck⟩

/-- The classical `ManickamMiklosSinghiConjecture` (`4 * k ≤ n`) implies
`RestrictedMMSVariantAt 4`. -/
theorem ManickamMiklosSinghiConjecture.restrictedMMSVariantAt_four
    (h : ManickamMiklosSinghiConjecture) : RestrictedMMSVariantAt 4 := by
  rw [manickamMiklosSinghiConjecture_iff] at h
  refine restrictedMMSVariantAt_of_forall fun C _ n k hn hk h4k ↦ ?_
  have h4k_nat : 4 * k ≤ n := by exact_mod_cast h4k
  exact (h hn hk h4k_nat).restrictedMMSAt C

/-- Restricted Manickam–Miklós–Singhi variant of Milojević and Sudakov: for every `ε > 0`,
`RestrictedMMSVariantAt (3 + ε)` holds. -/
def RestrictedMMSVariantConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → RestrictedMMSVariantAt (3 + ε)

/-- Definitional unfolding of `Finset.RestrictedMMSVariantConjecture`. -/
theorem restrictedMMSVariantConjecture_def :
    RestrictedMMSVariantConjecture = (∀ ε : ℝ, 0 < ε → RestrictedMMSVariantAt (3 + ε)) := by
  rfl

/-- Characterization of `Finset.RestrictedMMSVariantConjecture`. -/
@[simp, grind =]
theorem restrictedMMSVariantConjecture_iff :
    RestrictedMMSVariantConjecture ↔ ∀ ε : ℝ, 0 < ε → RestrictedMMSVariantAt (3 + ε) := by
  exact Iff.rfl

end Finset

noncomputable section

open MeasureTheory Set
open scoped ENNReal Finset Matrix NNReal unitInterval

namespace ProbabilityTheory

/-! ### Random one-hot-column `0/1`-matrix and sample measures -/

/-- The `n × m` real `0/1`-matrix whose `j`-th column has `1` in row `ρ j` and `0` in all other
rows. -/
def oneHotColMatrix {m n : ℕ} (ρ : Fin m → Fin n) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if ρ j = i then 1 else 0

/-- Definitional unfolding of `ProbabilityTheory.oneHotColMatrix`. -/
theorem oneHotColMatrix_def {m n : ℕ} (ρ : Fin m → Fin n) :
    oneHotColMatrix ρ = Matrix.of fun i j ↦ if ρ j = i then 1 else 0 := by
  rfl

/-- Entry evaluation of `ProbabilityTheory.oneHotColMatrix`. -/
@[simp, grind =]
theorem oneHotColMatrix_apply {m n : ℕ} (ρ : Fin m → Fin n) (i : Fin n) (j : Fin m) :
    oneHotColMatrix ρ i j = if ρ j = i then 1 else 0 := by
  rfl

/-- Every entry of `oneHotColMatrix ρ` is `0` or `1`. -/
theorem oneHotColMatrix_eq_zero_or_one {m n : ℕ} (ρ : Fin m → Fin n) (i : Fin n) (j : Fin m) :
    oneHotColMatrix ρ i j = 0 ∨ oneHotColMatrix ρ i j = 1 := by
  by_cases h : ρ j = i <;> simp [h]

/-- Every entry of `oneHotColMatrix ρ` is nonnegative. -/
theorem oneHotColMatrix_nonneg {m n : ℕ} (ρ : Fin m → Fin n) (i : Fin n) (j : Fin m) :
    0 ≤ oneHotColMatrix ρ i j := by
  by_cases h : ρ j = i <;> simp [h]

/-- Each column of `oneHotColMatrix ρ` sums to `1`. -/
theorem sum_col_oneHotColMatrix {m n : ℕ} (ρ : Fin m → Fin n) (j : Fin m) :
    ∑ i : Fin n, oneHotColMatrix ρ i j = 1 := by
  simp

/-- Row `i` of `oneHotColMatrix ρ *ᵥ w` sums the weights `w j` of columns assigned to row `i`. -/
theorem mulVec_oneHotColMatrix_apply {m n : ℕ} (ρ : Fin m → Fin n) (w : Fin m → ℝ) (i : Fin n) :
    (oneHotColMatrix ρ *ᵥ w) i = ∑ j : Fin m, if ρ j = i then w j else 0 := by
  simp [Matrix.mulVec, dotProduct]

/-- Summing all row inner products `(oneHotColMatrix ρ *ᵥ w) i` recovers `∑ j, w j`. -/
@[simp]
theorem sum_mulVec_oneHotColMatrix {m n : ℕ} (ρ : Fin m → Fin n) (w : Fin m → ℝ) :
    ∑ i : Fin n, (oneHotColMatrix ρ *ᵥ w) i = ∑ j : Fin m, w j := by
  simp_rw [mulVec_oneHotColMatrix_apply]
  rw [Finset.sum_comm]
  simp

/-- Sum of the row inner products `y_i = (oneHotColMatrix ρ *ᵥ w) i` over a subset `S` of rows. -/
def subsetRowSum {m n : ℕ} (w : Fin m → ℝ) (ρ : Fin m → Fin n) (S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, (oneHotColMatrix ρ *ᵥ w) i

/-- Definitional unfolding of `ProbabilityTheory.subsetRowSum`. -/
theorem subsetRowSum_def {m n : ℕ} (w : Fin m → ℝ) (ρ : Fin m → Fin n) (S : Finset (Fin n)) :
    subsetRowSum w ρ S = ∑ i ∈ S, (oneHotColMatrix ρ *ᵥ w) i := by
  rfl

/-- Evaluation of `ProbabilityTheory.subsetRowSum`. -/
@[simp, grind =]
theorem subsetRowSum_apply {m n : ℕ} (w : Fin m → ℝ) (ρ : Fin m → Fin n) (S : Finset (Fin n)) :
    subsetRowSum w ρ S = ∑ i ∈ S, (oneHotColMatrix ρ *ᵥ w) i := by
  rfl

/-- Columnwise indicator expansion `subsetRowSum w ρ S = ∑ j, w j * 1_{ρ j ∈ S}`. -/
theorem subsetRowSum_eq_weighted_indicator {m n : ℕ} (w : Fin m → ℝ) (ρ : Fin m → Fin n)
    (S : Finset (Fin n)) :
    subsetRowSum w ρ S = ∑ j : Fin m, w j * (if ρ j ∈ S then (1 : ℝ) else 0) := by
  rw [subsetRowSum_def]
  simp_rw [mulVec_oneHotColMatrix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : ρ j ∈ S <;> simp [hj]

/-- Product uniform measure on `Fin m → Fin n` picking one row in `Fin n` uniformly and
independently for each of the `m` columns. -/
def colChoiceMeasure (m n : ℕ) : Measure (Fin m → Fin n) :=
  Measure.pi (fun _ : Fin m ↦ uniformOn (Set.univ : Set (Fin n)))

/-- Definitional unfolding of `ProbabilityTheory.colChoiceMeasure`. -/
theorem colChoiceMeasure_def (m n : ℕ) :
    colChoiceMeasure m n = Measure.pi (fun _ : Fin m ↦ uniformOn (Set.univ : Set (Fin n))) := by
  rfl

/-- When `Fin n` is nonempty (`[NeZero n]`), `colChoiceMeasure m n` is a probability measure. -/
instance instIsProbabilityMeasureColChoiceMeasure (m n : ℕ) [NeZero n] :
    IsProbabilityMeasure (colChoiceMeasure m n) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (NeZero.pos n)
  rw [colChoiceMeasure_def]
  infer_instance

/-- Uniform measure on the `k`-element subsets `(Finset.univ : Finset (Fin n)).powersetCard k`. -/
def uniformPowersetCardMeasure (n k : ℕ) : Measure (Finset (Fin n)) :=
  uniformOn (↑((Finset.univ : Finset (Fin n)).powersetCard k) : Set (Finset (Fin n)))

/-- Definitional unfolding of `ProbabilityTheory.uniformPowersetCardMeasure`. -/
theorem uniformPowersetCardMeasure_def (n k : ℕ) :
    uniformPowersetCardMeasure n k =
      uniformOn (↑((Finset.univ : Finset (Fin n)).powersetCard k) : Set (Finset (Fin n))) := by
  rfl

/-- For `k ≤ n`, `uniformPowersetCardMeasure n k` is a probability measure. -/
theorem isProbabilityMeasure_uniformPowersetCardMeasure {n k : ℕ} (hk : k ≤ n) :
    IsProbabilityMeasure (uniformPowersetCardMeasure n k) := by
  rw [uniformPowersetCardMeasure_def]
  refine isProbabilityMeasure_uniformOn (Finset.finite_toSet _) ?_
  rw [Finset.coe_nonempty, ← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]
  exact Nat.choose_pos hk

/-- Joint product sample measure on `(Fin m → Fin n) × Finset (Fin n)` pairing independent uniform
column placements with an independent uniform `k`-element subset of rows. -/
def matrixSubsetMeasure (m n k : ℕ) : Measure ((Fin m → Fin n) × Finset (Fin n)) :=
  (colChoiceMeasure m n).prod (uniformPowersetCardMeasure n k)

/-- Definitional unfolding of `ProbabilityTheory.matrixSubsetMeasure`. -/
theorem matrixSubsetMeasure_def (m n k : ℕ) :
    matrixSubsetMeasure m n k = (colChoiceMeasure m n).prod (uniformPowersetCardMeasure n k) := by
  rfl

/-- For `[NeZero n]` and `k ≤ n`, `matrixSubsetMeasure m n k` is a probability measure. -/
theorem isProbabilityMeasure_matrixSubsetMeasure (m : ℕ) {n k : ℕ} [NeZero n] (hk : k ≤ n) :
    IsProbabilityMeasure (matrixSubsetMeasure m n k) := by
  have hprob : IsProbabilityMeasure (uniformPowersetCardMeasure n k) :=
    isProbabilityMeasure_uniformPowersetCardMeasure hk
  rw [matrixSubsetMeasure_def]
  exact Measure.prod.instIsProbabilityMeasure _ _

/-! ### Claim 1: Law of `subsetRowSum` and equivalence with weighted Bernoulli sums -/

private lemma hasLaw_singleColIndicator_bernoulliMeasure {n k : ℕ} (hn : 1 ≤ n)
    {S : Finset (Fin n)} (hS : #S = k) {p : unitInterval} (hp : (p : ℝ) = (k : ℝ) / (n : ℝ)) :
    HasLaw (fun i : Fin n ↦ if i ∈ S then (1 : ℝ) else 0) Ber((1 : ℝ), 0, p)
      (uniformOn (Set.univ : Set (Fin n))) := by
  have hne : NeZero n := ⟨by omega⟩
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hmeas : NullMeasurableSet (S : Set (Fin n)) (uniformOn (Set.univ : Set (Fin n))) :=
    MeasurableSet.of_discrete.nullMeasurableSet
  have hlaw := hasLaw_indicator_one_bernoulliMeasure (M := ℝ)
    (P := uniformOn (Set.univ : Set (Fin n))) hmeas
  have hfn : ((S : Set (Fin n)).indicator (1 : Fin n → ℝ)) =
      fun i : Fin n ↦ if i ∈ S then (1 : ℝ) else 0 := by
    ext i
    by_cases hi : i ∈ S <;> simp [hi]
  have hreal : (uniformOn (Set.univ : Set (Fin n))).real (S : Set (Fin n)) = (p : ℝ) := by
    rw [measureReal_def, ← Finset.coe_univ, uniformOn_apply_finset, Finset.univ_inter, hS,
      Finset.card_univ, Fintype.card_fin, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, hp]
  have hp_eq : (⟨(uniformOn (Set.univ : Set (Fin n))).real (S : Set (Fin n)), by simp⟩ :
      unitInterval) = p := Subtype.ext hreal
  rwa [hfn, hp_eq] at hlaw

/-- For any fixed `k`-subset `S` of `Fin n` (`1 ≤ n`) with `p = k / n`, the indicator vector
`j ↦ 1_{ρ j ∈ S}` under `colChoiceMeasure m n` has law `bernoulliVecMeasure m p`. -/
theorem hasLaw_colIndicator_bernoulliVecMeasure (m : ℕ) {n k : ℕ} (hn : 1 ≤ n)
    {S : Finset (Fin n)} (hS : #S = k) {p : unitInterval} (hp : (p : ℝ) = (k : ℝ) / (n : ℝ)) :
    HasLaw (fun (ρ : Fin m → Fin n) (j : Fin m) ↦ if ρ j ∈ S then (1 : ℝ) else 0)
      (bernoulliVecMeasure m p) (colChoiceMeasure m n) := by
  let g : Fin n → ℝ := fun i ↦ if i ∈ S then (1 : ℝ) else 0
  have hg_law : HasLaw g Ber((1 : ℝ), 0, p) (uniformOn (Set.univ : Set (Fin n))) :=
    hasLaw_singleColIndicator_bernoulliMeasure hn hS hp
  refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
  rw [colChoiceMeasure_def, bernoulliVecMeasure_def]
  have hmap := hg_law.map_eq
  have hsigma : ∀ _ : Fin m, SigmaFinite ((uniformOn (Set.univ : Set (Fin n))).map g) :=
    fun _ ↦ by
      rw [hmap]
      infer_instance
  rw [Measure.pi_map_pi (f := fun _ ↦ g) (fun _ ↦ Measurable.of_discrete.aemeasurable)]
  simp_rw [hmap]

/-- Joint law over `(ρ, S)` under `matrixSubsetMeasure m n k`: for `1 ≤ n`, `k ≤ n`, and
`p = k / n`, the indicator vector `j ↦ 1_{ρ j ∈ S}` has law `bernoulliVecMeasure m p`. -/
theorem hasLaw_jointColIndicator_bernoulliVecMeasure (m : ℕ) {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    {p : unitInterval} (hp : (p : ℝ) = (k : ℝ) / (n : ℝ)) :
    HasLaw (fun (ω : (Fin m → Fin n) × Finset (Fin n)) (j : Fin m) ↦
        if ω.1 j ∈ ω.2 then (1 : ℝ) else 0)
      (bernoulliVecMeasure m p) (matrixSubsetMeasure m n k) := by
  have hne : NeZero n := ⟨by omega⟩
  have hprobS : IsProbabilityMeasure (uniformPowersetCardMeasure n k) :=
    isProbabilityMeasure_uniformPowersetCardMeasure hk
  let Φ : (Fin m → Fin n) × Finset (Fin n) → (Fin m → ℝ) :=
    fun ω j ↦ if ω.1 j ∈ ω.2 then (1 : ℝ) else 0
  have hΦ_meas : Measurable Φ := Measurable.of_discrete
  refine ⟨hΦ_meas.aemeasurable, Measure.ext fun E hE ↦ ?_⟩
  rw [Measure.map_apply hΦ_meas hE, matrixSubsetMeasure_def,
    Measure.prod_apply_symm (hΦ_meas hE)]
  let 𝒫k : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  have hae : ∀ᵐ S ∂uniformPowersetCardMeasure n k, S ∈ (𝒫k : Set (Finset (Fin n))) := by
    rw [Filter.eventually_iff, mem_ae_iff, uniformPowersetCardMeasure_def,
      uniformOn_eq_zero_iff (Finset.finite_toSet 𝒫k)]
    exact Set.inter_compl_self _
  have hcongr :
      (fun S : Finset (Fin n) ↦
        colChoiceMeasure m n ((fun ρ : Fin m → Fin n ↦ (ρ, S)) ⁻¹' (Φ ⁻¹' E))) =ᵐ[
          uniformPowersetCardMeasure n k]
      fun _ ↦ bernoulliVecMeasure m p E := by
    refine hae.mono fun S hS ↦ ?_
    have hScard : #S = k := Finset.mem_powersetCard_univ.mp hS
    have hlaw := hasLaw_colIndicator_bernoulliVecMeasure m hn hScard hp
    exact hlaw.measure_eq hE
  rw [lintegral_congr_ae hcongr, lintegral_const, measure_univ, mul_one]

/-- For `1 ≤ n`, `k ≤ n`, and `p = k / n`, `subsetRowSum w ρ S` under `matrixSubsetMeasure m n k`
has the same distribution as any weighted sum `∑ j, w j * v j` of mutually independent
`Ber((1 : ℝ), 0, p)` random variables. -/
theorem identDistrib_subsetRowSum_weightedSum {m n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    (w : Fin m → ℝ) {p : unitInterval} (hp : (p : ℝ) = (k : ℝ) / (n : ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Fin m → Ω → ℝ} (hv_indep : iIndepFun v P)
    (hv_law : ∀ j, HasLaw (v j) Ber((1 : ℝ), 0, p) P) :
    IdentDistrib (fun ω ↦ subsetRowSum w ω.1 ω.2) (fun ω ↦ ∑ j, w j * v j ω)
      (matrixSubsetMeasure m n k) P := by
  let L : (Fin m → ℝ) → ℝ := fun u ↦ ∑ j : Fin m, w j * u j
  have hL_meas : Measurable L :=
    Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
  have h1 : HasLaw (fun ω : (Fin m → Fin n) × Finset (Fin n) ↦ L (fun j ↦
        if ω.1 j ∈ ω.2 then (1 : ℝ) else 0))
      ((bernoulliVecMeasure m p).map L) (matrixSubsetMeasure m n k) :=
    (hasLaw_map hL_meas.aemeasurable).fun_comp
      (hasLaw_jointColIndicator_bernoulliVecMeasure m hn hk hp)
  have h1_eq : (fun ω : (Fin m → Fin n) × Finset (Fin n) ↦ subsetRowSum w ω.1 ω.2) =
      fun ω ↦ L (fun j ↦ if ω.1 j ∈ ω.2 then (1 : ℝ) else 0) := by
    ext ω
    exact subsetRowSum_eq_weighted_indicator w ω.1 ω.2
  rw [← h1_eq] at h1
  have h2 : HasLaw (fun ω : Ω ↦ ∑ j, w j * v j ω) ((bernoulliVecMeasure m p).map L) P :=
    (hasLaw_map hL_meas.aemeasurable).fun_comp (hasLaw_pi_bernoulliVecMeasure hv_indep hv_law)
  exact ⟨h1.aemeasurable, h2.aemeasurable, h1.map_eq.trans h2.map_eq.symm⟩

/-- For `1 ≤ n`, `k ≤ n`, and `p = k / n`, the upper-tail probability of `subsetRowSum` under
`matrixSubsetMeasure m n k` equals that of `∑ j, w j * u j` under `bernoulliVecMeasure m p`. -/
theorem measureReal_subsetRowSum_ge_eq {m n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) (w : Fin m → ℝ)
    {p : unitInterval} (hp : (p : ℝ) = (k : ℝ) / (n : ℝ)) (t : ℝ) :
    (matrixSubsetMeasure m n k).real {ω | t ≤ subsetRowSum w ω.1 ω.2} =
      (bernoulliVecMeasure m p).real {u | t ≤ ∑ j, w j * u j} := by
  have hmeas : MeasurableSet {u : Fin m → ℝ | t ≤ ∑ j, w j * u j} :=
    measurableSet_le measurable_const
      (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j))
  have hset : {ω : (Fin m → Fin n) × Finset (Fin n) | t ≤ subsetRowSum w ω.1 ω.2} =
      {ω | t ≤ ∑ j, w j * (if ω.1 j ∈ ω.2 then (1 : ℝ) else 0)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, subsetRowSum_eq_weighted_indicator]
  rw [hset]
  exact (hasLaw_jointColIndicator_bernoulliVecMeasure m hn hk hp).measureReal_eq hmeas

/-- For `1 ≤ n`, `k ≤ n`, and `p = k / n`, the upper-tail probability of `subsetRowSum` under
`matrixSubsetMeasure m n k` equals `P.real {ω | t ≤ ∑ j, w j * v j ω}` for any mutually independent
`Ber((1 : ℝ), 0, p)` family `v`. -/
theorem measureReal_subsetRowSum_ge_eq_of_hasLaw {m n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    (w : Fin m → ℝ) {p : unitInterval} (hp : (p : ℝ) = (k : ℝ) / (n : ℝ)) (t : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Fin m → Ω → ℝ} (hv_indep : iIndepFun v P)
    (hv_law : ∀ j, HasLaw (v j) Ber((1 : ℝ), 0, p) P) :
    (matrixSubsetMeasure m n k).real {ω | t ≤ subsetRowSum w ω.1 ω.2} =
      P.real {ω | t ≤ ∑ j, w j * v j ω} := by
  rw [measureReal_subsetRowSum_ge_eq hn hk w hp t,
    measureReal_weightedSum_ge_eq hv_indep hv_law w t]

/-! ### Claim 2: Shifted row sums and nonnegative `k`-sum lower bound -/

/-- Centered row inner product `z_i = (oneHotColMatrix ρ *ᵥ w) i - 1 / n`. -/
def shiftedRowSum {m n : ℕ} (w : Fin m → ℝ) (ρ : Fin m → Fin n) : Fin n → ℝ :=
  fun i ↦ (oneHotColMatrix ρ *ᵥ w) i - 1 / (n : ℝ)

/-- Definitional unfolding of `ProbabilityTheory.shiftedRowSum`. -/
theorem shiftedRowSum_def {m n : ℕ} (w : Fin m → ℝ) (ρ : Fin m → Fin n) :
    shiftedRowSum w ρ = fun i ↦ (oneHotColMatrix ρ *ᵥ w) i - 1 / (n : ℝ) := by
  rfl

/-- Coordinate evaluation of `ProbabilityTheory.shiftedRowSum`. -/
@[simp, grind =]
theorem shiftedRowSum_apply {m n : ℕ} (w : Fin m → ℝ) (ρ : Fin m → Fin n) (i : Fin n) :
    shiftedRowSum w ρ i = (oneHotColMatrix ρ *ᵥ w) i - 1 / (n : ℝ) := by
  rfl

/-- When `1 ≤ n` and `∑ j, w j = 1`, the centered row vector `shiftedRowSum w ρ` sums to `0`. -/
theorem sum_shiftedRowSum_eq_zero {m n : ℕ} (hn : 1 ≤ n) {w : Fin m → ℝ} (hw_sum : ∑ j, w j = 1)
    (ρ : Fin m → Fin n) :
    ∑ i : Fin n, shiftedRowSum w ρ i = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [shiftedRowSum_apply, Finset.sum_sub_distrib, sum_mulVec_oneHotColMatrix, hw_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_one_div_cancel hn_ne, sub_self]

/-- For `1 ≤ n`, at most `m` coordinates of `shiftedRowSum w ρ` are nonnegative. -/
theorem card_nonneg_shiftedRowSum_le {m n : ℕ} (hn : 1 ≤ n) (w : Fin m → ℝ)
    (ρ : Fin m → Fin n) :
    #(Finset.univ.filter (fun i : Fin n ↦ 0 ≤ shiftedRowSum w ρ i)) ≤ m := by
  have hsub : Finset.univ.filter (fun i : Fin n ↦ 0 ≤ shiftedRowSum w ρ i) ⊆
      Finset.univ.image ρ := by
    intro i hi
    have hnonneg : 0 ≤ (oneHotColMatrix ρ *ᵥ w) i - 1 / (n : ℝ) := (Finset.mem_filter.mp hi).2
    have hinv_pos : (0 : ℝ) < 1 / (n : ℝ) := by
      have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      positivity
    have hpos : 0 < (oneHotColMatrix ρ *ᵥ w) i := by linarith
    by_contra hni
    have hall : ∀ j : Fin m, ρ j ≠ i := fun j hEq ↦
      hni (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hEq⟩)
    have hzero : (oneHotColMatrix ρ *ᵥ w) i = 0 := by
      rw [mulVec_oneHotColMatrix_apply]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hall j]
    linarith
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (by simp))

/-- If all weights are nonnegative and strictly exceed `1 / n`, every negative entry of
`shiftedRowSum w ρ` equals `-(1 / n)`. -/
theorem shiftedRowSum_eq_neg_inv_of_lt_zero {m n : ℕ} {w : Fin m → ℝ} (hw_nonneg : ∀ j, 0 ≤ w j)
    (hw_gt : ∀ j, 1 / (n : ℝ) < w j) {ρ : Fin m → Fin n} {i : Fin n}
    (hlt : shiftedRowSum w ρ i < 0) :
    shiftedRowSum w ρ i = -(1 / (n : ℝ)) := by
  rw [shiftedRowSum_apply] at hlt ⊢
  have hall : ∀ j : Fin m, ρ j ≠ i := by
    intro j₀ hEq
    have hle : w j₀ ≤ (oneHotColMatrix ρ *ᵥ w) i := by
      rw [mulVec_oneHotColMatrix_apply]
      calc w j₀ = if ρ j₀ = i then w j₀ else 0 := by simp [hEq]
        _ ≤ ∑ j : Fin m, if ρ j = i then w j else 0 :=
            Finset.single_le_sum (f := fun j : Fin m ↦ if ρ j = i then w j else 0)
              (fun j _ ↦ by split_ifs <;> [exact hw_nonneg j; exact le_rfl]) (Finset.mem_univ j₀)
    linarith [hw_gt j₀]
  have hzero : (oneHotColMatrix ρ *ᵥ w) i = 0 := by
    rw [mulVec_oneHotColMatrix_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hall j]
  linarith

private lemma nonneg_sum_shiftedRowSum_iff {m n k : ℕ} (w : Fin m → ℝ) (ρ : Fin m → Fin n)
    {S : Finset (Fin n)} (hS : #S = k) :
    0 ≤ ∑ i ∈ S, shiftedRowSum w ρ i ↔ (k : ℝ) / (n : ℝ) ≤ subsetRowSum w ρ S := by
  simp only [shiftedRowSum_apply, Finset.sum_sub_distrib, subsetRowSum_apply, Finset.sum_const,
    hS, nsmul_eq_mul, mul_one_div]
  exact sub_nonneg

private lemma div_le_measureReal_subsetRowSum_of_forall_choose_le {m n k : ℕ} (hn : 1 ≤ n)
    (hk : 1 ≤ k) (hkn : k ≤ n) (w : Fin m → ℝ)
    (hcard : ∀ ρ : Fin m → Fin n,
      (n - 1).choose (k - 1) ≤ #(Finset.nonnegSumPowersetCard k (shiftedRowSum w ρ))) :
    (k : ℝ) / (n : ℝ) ≤
      (matrixSubsetMeasure m n k).real {ω | (k : ℝ) / (n : ℝ) ≤ subsetRowSum w ω.1 ω.2} := by
  have hne : NeZero n := ⟨by omega⟩
  have hprob : IsProbabilityMeasure (matrixSubsetMeasure m n k) :=
    isProbabilityMeasure_matrixSubsetMeasure m hkn
  let E : Set ((Fin m → Fin n) × Finset (Fin n)) :=
    {ω | (k : ℝ) / (n : ℝ) ≤ subsetRowSum w ω.1 ω.2}
  have hE_meas : MeasurableSet E := MeasurableSet.of_discrete
  have habsorb_real :
      ((n - 1).choose (k - 1) : ℝ) / (n.choose k : ℝ) = (k : ℝ) / (n : ℝ) := by
    have habsorb : n * (n - 1).choose (k - 1) = k * n.choose k := by
      obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
      simpa [mul_comm] using Nat.add_one_mul_choose_eq n' k'
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hchoose_ne : (n.choose k : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
    rw [div_eq_div_iff hchoose_ne hn_ne]
    exact_mod_cast (mul_comm ((n - 1).choose (k - 1)) n).trans habsorb
  have hslice : ∀ ρ : Fin m → Fin n,
      ENNReal.ofReal ((k : ℝ) / (n : ℝ)) ≤
        uniformPowersetCardMeasure n k (Prod.mk ρ ⁻¹' E) := by
    intro ρ
    let 𝒫k : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
    let 𝒩 : Finset (Finset (Fin n)) := Finset.nonnegSumPowersetCard k (shiftedRowSum w ρ)
    have hsub : 𝒩 ⊆ 𝒫k := Finset.nonnegSumPowersetCard_subset_powersetCard k (shiftedRowSum w ρ)
    have hinter : (𝒫k : Set (Finset (Fin n))) ∩ Prod.mk ρ ⁻¹' E = (𝒩 : Set (Finset (Fin n))) := by
      ext S
      simp only [𝒫k, 𝒩, E, Set.mem_inter_iff, Finset.mem_coe, Finset.mem_powersetCard_univ,
        Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_nonnegSumPowersetCard]
      refine ⟨fun ⟨hSk, hsum⟩ ↦ ⟨hSk, (nonneg_sum_shiftedRowSum_iff w ρ hSk).mpr hsum⟩,
        fun ⟨hSk, hsum⟩ ↦ ⟨hSk, (nonneg_sum_shiftedRowSum_iff w ρ hSk).mp hsum⟩⟩
    have hval : uniformPowersetCardMeasure n k (Prod.mk ρ ⁻¹' E) =
        (#𝒩 : ℝ≥0∞) / (n.choose k : ℝ≥0∞) := by
      rw [uniformPowersetCardMeasure_def, ← uniformOn_inter_self (Finset.finite_toSet 𝒫k),
        hinter, uniformOn_apply_finset, Finset.inter_eq_right.mpr hsub,
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hval, ← habsorb_real]
    have hchoose_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
    rw [ENNReal.ofReal_div_of_pos hchoose_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    exact ENNReal.div_le_div_right (Nat.cast_le.mpr (hcard ρ)) _
  have hprod_le : ENNReal.ofReal ((k : ℝ) / (n : ℝ)) ≤ matrixSubsetMeasure m n k E := by
    have hprobS : IsProbabilityMeasure (uniformPowersetCardMeasure n k) :=
      isProbabilityMeasure_uniformPowersetCardMeasure hkn
    rw [matrixSubsetMeasure_def, Measure.prod_apply hE_meas]
    calc ENNReal.ofReal ((k : ℝ) / (n : ℝ))
        = ∫⁻ _ρ, ENNReal.ofReal ((k : ℝ) / (n : ℝ)) ∂colChoiceMeasure m n := by simp
      _ ≤ ∫⁻ ρ, uniformPowersetCardMeasure n k (Prod.mk ρ ⁻¹' E) ∂colChoiceMeasure m n :=
          lintegral_mono hslice
  have hratio_nonneg : 0 ≤ (k : ℝ) / (n : ℝ) := by positivity
  calc (k : ℝ) / (n : ℝ)
      = (ENNReal.ofReal ((k : ℝ) / (n : ℝ))).toReal := (ENNReal.toReal_ofReal hratio_nonneg).symm
    _ ≤ (matrixSubsetMeasure m n k).real E := by
        rw [measureReal_def]
        exact ENNReal.toReal_mono (measure_ne_top _ _) hprod_le

/-- If `1 ≤ n`, `1 ≤ k`, `k ≤ n`, `w` has positive entries summing to `1` with `1 / n < w j` for
all `j`, and `Finset.RestrictedMMSAt n k m` holds, then `k / n ≤ ℙ[subsetRowSum w ρ S ≥ k / n]`. -/
theorem div_le_measureReal_subsetRowSum_of_restrictedMMSAt {m n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hkn : k ≤ n) {w : Fin m → ℝ} (hw_pos : ∀ j, 0 < w j) (hw_sum : ∑ j, w j = 1)
    (hw_gt : ∀ j, 1 / (n : ℝ) < w j) (hmms : Finset.RestrictedMMSAt n k m) :
    (k : ℝ) / (n : ℝ) ≤
      (matrixSubsetMeasure m n k).real {ω | (k : ℝ) / (n : ℝ) ≤ subsetRowSum w ω.1 ω.2} := by
  refine div_le_measureReal_subsetRowSum_of_forall_choose_le hn hk hkn w fun ρ ↦ ?_
  refine Finset.restrictedMMSAt_iff.mp hmms (shiftedRowSum w ρ)
    (sum_shiftedRowSum_eq_zero hn hw_sum ρ)
    (Nat.cast_le.mpr (card_nonneg_shiftedRowSum_le hn w ρ)) fun i j hi hj ↦ ?_
  have hw_nonneg : ∀ j, 0 ≤ w j := fun j ↦ (hw_pos j).le
  rw [shiftedRowSum_eq_neg_inv_of_lt_zero hw_nonneg hw_gt hi,
    shiftedRowSum_eq_neg_inv_of_lt_zero hw_nonneg hw_gt hj]

/-- Unconditional `k = 1` random-matrix coupling bound: for `1 ≤ n` and weights summing to `1`,
`1 / n ≤ ℙ[subsetRowSum w ρ S ≥ 1 / n]` under `matrixSubsetMeasure m n 1`. -/
theorem inv_natCast_le_measureReal_subsetRowSum_one {m n : ℕ} (hn : 1 ≤ n) {w : Fin m → ℝ}
    (hw_sum : ∑ j, w j = 1) :
    1 / (n : ℝ) ≤
      (matrixSubsetMeasure m n 1).real {ω | 1 / (n : ℝ) ≤ subsetRowSum w ω.1 ω.2} := by
  simpa using div_le_measureReal_subsetRowSum_of_forall_choose_le hn le_rfl hn w fun ρ ↦
    Finset.manickamMiklosSinghiAt_iff.mp (Finset.manickamMiklosSinghiAt_one_right hn)
      (shiftedRowSum w ρ) (sum_shiftedRowSum_eq_zero hn hw_sum ρ)

/-! ### Unconditional `p = 1 / n` bound, main implications, and `c = 3` sharpness -/

/-- Alon–Emek–Feldman–Tennenholtz `p = 1 / n` bound: for every `1 ≤ n` and `p : unitInterval`
satisfying `(p : ℝ) = 1 / n`, `WeightedBernoulliMeanBoundAt p` holds unconditionally. -/
theorem weightedBernoulliMeanBoundAt_of_eq_inv_natCast {n : ℕ} (hn : 1 ≤ n) {p : unitInterval}
    (hp : (p : ℝ) = 1 / (n : ℝ)) : WeightedBernoulliMeanBoundAt p := by
  rw [weightedBernoulliMeanBoundAt_iff]
  intro m w _ hw_sum
  have hp1 : (p : ℝ) = ((1 : ℕ) : ℝ) / (n : ℝ) := by simpa using hp
  rw [← measureReal_subsetRowSum_ge_eq hn hn w hp1 (p : ℝ), hp]
  exact inv_natCast_le_measureReal_subsetRowSum_one hn hw_sum

/-- Unconditional validity of `WeightedBernoulliMeanBoundAt` at `1 / n` for every positive integer
`1 ≤ n`. -/
theorem weightedBernoulliMeanBoundAt_inv_natCast {n : ℕ} (hn : 1 ≤ n) :
    WeightedBernoulliMeanBoundAt
      ⟨1 / (n : ℝ), by positivity, div_le_one_of_le₀ (by exact_mod_cast hn) (by positivity)⟩ :=
  weightedBernoulliMeanBoundAt_of_eq_inv_natCast hn rfl

/-- Unconditional validity of `WeightedBernoulliMeanBoundAt` at the critical endpoint
`p = 1 / 3`. -/
theorem weightedBernoulliMeanBoundAt_third :
    WeightedBernoulliMeanBoundAt ⟨1 / 3, by norm_num⟩ :=
  weightedBernoulliMeanBoundAt_of_eq_inv_natCast (n := 3) (by omega) (by norm_num)

/-- General probability-space form of the `p = 1 / n` bound (`1 ≤ n`) for mutually independent
`Ber((1 : ℝ), 0, p)` random variables. -/
theorem inv_natCast_le_measureReal_weightedSum {n : ℕ} (hn : 1 ≤ n) {p : unitInterval}
    (hp : (p : ℝ) = 1 / (n : ℝ)) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {w : Fin m → ℝ} (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    {v : Fin m → Ω → ℝ} (hv_indep : iIndepFun v P)
    (hv_law : ∀ i, HasLaw (v i) Ber((1 : ℝ), 0, p) P) :
    (p : ℝ) ≤ P.real {ω | (p : ℝ) ≤ ∑ i, w i * v i ω} :=
  (weightedBernoulliMeanBoundAt_of_eq_inv_natCast hn hp).le_measureReal_of_hasLaw
    hw_pos hw_sum hv_indep hv_law

/-- If `0 < c` and `Finset.RestrictedMMSVariantAt c` holds, then `WeightedBernoulliMeanBoundAt`
holds at every rational `q ∈ (0, 1]` satisfying `q < 1 / c`. -/
theorem weightedBernoulliMeanBoundAt_rat_of_restrictedMMSVariantAt {c : ℝ} (hc : 0 < c)
    (hMMS : Finset.RestrictedMMSVariantAt c) {q : ℚ} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) ≤ 1)
    (hqc : (q : ℝ) < 1 / c) :
    WeightedBernoulliMeanBoundAt ⟨(q : ℝ), hq0.le, hq1⟩ := by
  rw [weightedBernoulliMeanBoundAt_iff]
  intro m w hw_pos hw_sum
  have hm_pos : 0 < m := pos_of_sum_eq_one hw_sum
  have hm_ne : (Finset.univ : Finset (Fin m)).Nonempty :=
    let ⟨i₀⟩ := nonempty_fin_of_sum_eq_one hw_sum
    ⟨i₀, Finset.mem_univ i₀⟩
  let w_min : ℝ := (Finset.univ : Finset (Fin m)).inf' hm_ne w
  have hw_min_pos : 0 < w_min := (Finset.lt_inf'_iff hm_ne).mpr fun j _ ↦ hw_pos j
  have hw_min_le : ∀ j : Fin m, w_min ≤ w j := fun j ↦ Finset.inf'_le w (Finset.mem_univ j)
  obtain ⟨N₀, hN₀⟩ := Finset.restrictedMMSVariantAt_iff.mp hMMS (m : ℝ) (Nat.cast_pos.mpr hm_pos)
  have hq_pos : 0 < q := Rat.cast_pos.mp hq0
  let k₀ : ℕ := q.num.natAbs
  let n₀ : ℕ := q.den
  have hk₀_pos : 1 ≤ k₀ := by
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
    omega
  have hn₀_pos : 1 ≤ n₀ := Nat.one_le_iff_ne_zero.mpr q.den_nz
  have hq_num : (q.num : ℝ) = (k₀ : ℝ) := by
    have hnum_eq : q.num = (k₀ : ℤ) := (Int.natAbs_of_nonneg (Rat.num_pos.mpr hq_pos).le).symm
    rw [hnum_eq, Int.cast_natCast]
  have hq_eq : (q : ℝ) = (k₀ : ℝ) / (n₀ : ℝ) := by
    rw [Rat.cast_def, hq_num]
  have hn₀_real_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀_pos
  have hk₀_le_n₀ : k₀ ≤ n₀ := by
    have hle_real : (k₀ : ℝ) ≤ (n₀ : ℝ) := by
      have := (div_le_one hn₀_real_pos).mp (hq_eq ▸ hq1)
      linarith
    exact_mod_cast hle_real
  have hck₀ : c * (k₀ : ℝ) ≤ (n₀ : ℝ) := by
    have hlt_inv : (k₀ : ℝ) / (n₀ : ℝ) < 1 / c := hq_eq ▸ hqc
    have := (div_lt_div_iff₀ hn₀_real_pos hc).mp hlt_inv
    linarith
  obtain ⟨t, ht_gt⟩ := exists_nat_gt (max (N₀ : ℝ) (1 / w_min + 1))
  have ht_pos_real : (1 : ℝ) < (t : ℝ) := by
    have h1 : (1 : ℝ) < 1 / w_min + 1 := by
      have : (0 : ℝ) < 1 / w_min := by positivity
      linarith
    exact h1.trans ((le_max_right _ _).trans_lt ht_gt)
  have ht_pos : 1 ≤ t := by
    have : (1 : ℝ) ≤ (t : ℝ) := ht_pos_real.le
    exact_mod_cast this
  have ht_N₀ : N₀ ≤ t := by
    have : (N₀ : ℝ) ≤ (t : ℝ) := ((le_max_left _ _).trans_lt ht_gt).le
    exact_mod_cast this
  let k : ℕ := k₀ * t
  let n : ℕ := n₀ * t
  have hk_pos : 1 ≤ k := Nat.mul_pos hk₀_pos ht_pos
  have hn_pos : 1 ≤ n := Nat.mul_pos hn₀_pos ht_pos
  have hkn : k ≤ n := Nat.mul_le_mul_right t hk₀_le_n₀
  have hk_N₀ : N₀ ≤ k := ht_N₀.trans (Nat.le_mul_of_pos_left t hk₀_pos)
  have hn_N₀ : N₀ ≤ n := ht_N₀.trans (Nat.le_mul_of_pos_left t hn₀_pos)
  have hck_le_n : c * (k : ℝ) ≤ (n : ℝ) := by
    have ht_nonneg : (0 : ℝ) ≤ (t : ℝ) := by positivity
    calc c * (k : ℝ) = (c * (k₀ : ℝ)) * (t : ℝ) := by simp [k]; ring
      _ ≤ (n₀ : ℝ) * (t : ℝ) := mul_le_mul_of_nonneg_right hck₀ ht_nonneg
      _ = (n : ℝ) := by simp [n]
  have hq_ratio : (q : ℝ) = (k : ℝ) / (n : ℝ) := by
    have ht_ne : (t : ℝ) ≠ 0 := by linarith
    simp only [k, n, Nat.cast_mul]
    rw [mul_div_mul_right (k₀ : ℝ) (n₀ : ℝ) ht_ne, ← hq_eq]
  have hw_gt : ∀ j : Fin m, 1 / (n : ℝ) < w j := by
    intro j
    have htn : (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left t hn₀_pos
    have hinv_t : 1 / w_min < (n : ℝ) := by
      have : 1 / w_min + 1 < (t : ℝ) := (le_max_right _ _).trans_lt ht_gt
      linarith
    have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hinv_lt : 1 / (n : ℝ) < w_min := by
      rw [div_lt_iff₀ hn_real_pos]
      have := (div_lt_iff₀ hw_min_pos).mp hinv_t
      linarith
    exact hinv_lt.trans_le (hw_min_le j)
  have hmms_at : Finset.RestrictedMMSAt n k m := hN₀ hn_N₀ hk_N₀ hck_le_n
  let pq : unitInterval := ⟨(q : ℝ), hq0.le, hq1⟩
  have hclaim2 := div_le_measureReal_subsetRowSum_of_restrictedMMSAt hn_pos hk_pos hkn
    hw_pos hw_sum hw_gt hmms_at
  rw [← measureReal_subsetRowSum_ge_eq hn_pos hkn w hq_ratio (pq : ℝ)]
  change (q : ℝ) ≤ (matrixSubsetMeasure m n k).real {ω | (q : ℝ) ≤ subsetRowSum w ω.1 ω.2}
  rw [hq_ratio]
  exact hclaim2

/-- If `0 < c` and `Finset.RestrictedMMSVariantAt c` holds, then `WeightedBernoulliMeanBoundAt p`
holds for every `p : unitInterval` with `(p : ℝ) ≤ 1 / c`. -/
theorem weightedBernoulliMeanBoundAt_of_restrictedMMSVariantAt_le {c : ℝ} (hc : 0 < c)
    (hMMS : Finset.RestrictedMMSVariantAt c) {p : unitInterval} (hp : (p : ℝ) ≤ 1 / c) :
    WeightedBernoulliMeanBoundAt p :=
  weightedBernoulliMeanBoundAt_of_forall_rat_lt fun _ hq0 hqp ↦
    weightedBernoulliMeanBoundAt_rat_of_restrictedMMSVariantAt hc hMMS hq0 (hqp.le.trans p.2.2)
      (hqp.trans_le hp)

/-- If `0 < c` and `Finset.RestrictedMMSVariantAt c` holds, then `WeightedBernoulliMeanBoundAt p`
holds for every `p : unitInterval` with `(p : ℝ) < 1 / c`. -/
theorem weightedBernoulliMeanBoundAt_of_restrictedMMSVariantAt {c : ℝ} (hc : 0 < c)
    (hMMS : Finset.RestrictedMMSVariantAt c) {p : unitInterval} (hp : (p : ℝ) < 1 / c) :
    WeightedBernoulliMeanBoundAt p :=
  weightedBernoulliMeanBoundAt_of_restrictedMMSVariantAt_le hc hMMS hp.le

/-- Under `Finset.RestrictedMMSVariantAt c` (`0 < c`), for any `p : unitInterval` with
`(p : ℝ) < 1 / c`, positive weights `w : Fin m → ℝ` summing to `1`, and mutually independent
`Ber((1 : ℝ), 0, p)` random variables `v i` on `(Ω, P)`, `ℙ[∑ i, w i * v i ≥ p] ≥ p`. -/
theorem le_measureReal_weightedSum_of_restrictedMMSVariantAt {c : ℝ} (hc : 0 < c)
    (hMMS : Finset.RestrictedMMSVariantAt c) {p : unitInterval} (hp : (p : ℝ) < 1 / c)
    {m : ℕ} {w : Fin m → ℝ} (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Fin m → Ω → ℝ} (hv_indep : iIndepFun v P)
    (hv_law : ∀ i, HasLaw (v i) Ber((1 : ℝ), 0, p) P) :
    (p : ℝ) ≤ P.real {ω | (p : ℝ) ≤ ∑ i, w i * v i ω} :=
  (weightedBernoulliMeanBoundAt_of_restrictedMMSVariantAt hc hMMS hp).le_measureReal_of_hasLaw
    hw_pos hw_sum hv_indep hv_law

/-- The `(3 + o(1))` restricted Manickam–Miklós–Singhi conjecture
`Finset.RestrictedMMSVariantConjecture` implies `WeightedBernoulliMeanConjecture` (`p ≤ 1 / 3`). -/
theorem weightedBernoulliMeanConjecture_of_restrictedMMSVariantConjecture
    (hconj : Finset.RestrictedMMSVariantConjecture) : WeightedBernoulliMeanConjecture := by
  rw [weightedBernoulliMeanConjecture_iff]
  intro p hp
  refine weightedBernoulliMeanBoundAt_of_forall_rat_lt fun q hq0 hqp ↦ ?_
  have hq3 : (q : ℝ) < 1 / 3 := hqp.trans_le hp
  have hinv_gt : 3 < 1 / (q : ℝ) := by
    rw [lt_div_iff₀ hq0]
    linarith
  let ε : ℝ := (1 / (q : ℝ) - 3) / 2
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    linarith
  have h3ε_pos : 0 < 3 + ε := by linarith
  have hq_lt_c : (q : ℝ) < 1 / (3 + ε) := by
    rw [lt_div_iff₀ h3ε_pos]
    have hmul : (3 + ε) * (q : ℝ) < (1 / (q : ℝ)) * (q : ℝ) :=
      mul_lt_mul_of_pos_right (by dsimp only [ε]; linarith) hq0
    rw [one_div_mul_cancel hq0.ne'] at hmul
    linarith
  exact weightedBernoulliMeanBoundAt_of_restrictedMMSVariantAt h3ε_pos
    (Finset.restrictedMMSVariantConjecture_iff.mp hconj ε hε_pos) hq_lt_c

/-- Assuming `Finset.RestrictedMMSVariantConjecture`, every `p : unitInterval` with
`(p : ℝ) ≤ 1 / 3`, positive weight vector `w : Fin m → ℝ` summing to `1`, and mutually independent
`Ber((1 : ℝ), 0, p)` family `v` on `(Ω, P)` satisfies `ℙ[∑ i, w i * v i ≥ p] ≥ p`. -/
theorem le_measureReal_weightedSum_of_restrictedMMSVariantConjecture
    (hconj : Finset.RestrictedMMSVariantConjecture) {p : unitInterval} (hp : (p : ℝ) ≤ 1 / 3)
    {m : ℕ} {w : Fin m → ℝ} (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : Fin m → Ω → ℝ} (hv_indep : iIndepFun v P)
    (hv_law : ∀ i, HasLaw (v i) Ber((1 : ℝ), 0, p) P) :
    (p : ℝ) ≤ P.real {ω | (p : ℝ) ≤ ∑ i, w i * v i ω} :=
  (weightedBernoulliMeanConjecture_of_restrictedMMSVariantConjecture hconj).le_measureReal_of_hasLaw
    hp hw_pos hw_sum hv_indep hv_law

/-- The classical `Finset.ManickamMiklosSinghiConjecture` implies `WeightedBernoulliMeanBoundAt p`
for every `p : unitInterval` with `(p : ℝ) ≤ 1 / 4`. -/
theorem weightedBernoulliMeanBoundAt_of_manickamMiklosSinghiConjecture
    (hMMS : Finset.ManickamMiklosSinghiConjecture) :
    ∀ p : unitInterval, (p : ℝ) ≤ 1 / 4 → WeightedBernoulliMeanBoundAt p :=
  fun _ hp ↦ weightedBernoulliMeanBoundAt_of_restrictedMMSVariantAt_le (by norm_num)
    hMMS.restrictedMMSVariantAt_four hp

/-- Sharpness of the `c = 3` slope threshold: for every `0 < c < 3`,
`Finset.RestrictedMMSVariantAt c` is false (refuted via the `(1 / 3, 1 / 3, 1 / 3)` Bernoulli
counterexample on `(1 / 3, 1 / 2)`). -/
theorem not_restrictedMMSVariantAt_of_lt_three {c : ℝ} (hc_pos : 0 < c) (hc_lt : c < 3) :
    ¬ Finset.RestrictedMMSVariantAt c := by
  intro hMMS
  have hinv_gt : 1 / 3 < 1 / c := one_div_lt_one_div_of_lt hc_pos hc_lt
  let x : ℝ := (1 / 3 + min (1 / c) (1 / 2)) / 2
  have hmin_gt : (1 / 3 : ℝ) < min (1 / c) (1 / 2) := lt_min hinv_gt (by norm_num)
  have hx_gt : (1 / 3 : ℝ) < x := by
    dsimp only [x]
    linarith
  have hx_lt_min : x < min (1 / c) (1 / 2) := by
    dsimp only [x]
    linarith
  have hx_lt_c : x < 1 / c := hx_lt_min.trans_le (min_le_left _ _)
  have hx_lt_half : x < 1 / 2 := hx_lt_min.trans_le (min_le_right _ _)
  let p : unitInterval := ⟨x, by linarith, by linarith⟩
  have hbound : WeightedBernoulliMeanBoundAt p :=
    weightedBernoulliMeanBoundAt_of_restrictedMMSVariantAt hc_pos hMMS hx_lt_c
  exact not_weightedBernoulliMeanBoundAt_of_mem_Ioo_third_half hx_gt hx_lt_half hbound

end ProbabilityTheory

end
