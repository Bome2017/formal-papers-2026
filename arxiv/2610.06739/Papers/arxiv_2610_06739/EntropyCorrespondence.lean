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

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Polymatroid
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2610_06739.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Information-Theoretic Correspondence for Symmetric Grassmann Formulas

Appendix B of Gharahi and Ponterio (`arXiv:2610.06739v1`): base-2 entropic Grassmann defect
hierarchies (`entropyBase2`, `mutualInfoBase2`, `condMutualInfoBase2`, `subsetEntropyBase2`,
`avgEntropyProfile`, `entropyGradedDefect`, `entropyDefectGap`), the entropy-correspondence
identities (`entropyGradedDefect_eq_avg_mutualInfo`, `entropyDefectGap_eq_avg_condMutualInfo`,
`sum_entropyBase2_sub_joint_eq_sum_entropyGradedDefect`, `avgEntropyProfile_concave`), and uniform
finite-field linear sources (`rowSpaceSubspace`, `linearSourceMeasure`, `linearSourceRV`,
`subsetEntropyBase2_linearSource`, `condMutualInfoBase2_linearSource`,
`entropyGradedDefect_linearSource`, `entropyDefectGap_linearSource`), under standard Lean axioms.

## Source correspondence
Masoud Gharahi, Diego Ponterio, *Symmetric Grassmann Formulas: Monotone Dimension-Defect
Hierarchies*, `arXiv:2610.06739v1`, Appendix B.
-/

public section
namespace Papers.arxiv_2610_06739

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal
universe u

private lemma inv_log_two_nonneg : 0 ≤ (Real.log 2)⁻¹ :=
  (inv_pos.mpr (Real.log_pos one_lt_two)).le
private lemma measurable_of_finite_dom {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] (f : X → Y) : Measurable f := fun s _ ↦ by
  rw [← (Set.toFinite (f ⁻¹' s)).coe_toFinset]; exact Finset.measurableSet _

section SingleAndJoint
variable {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace γ]

/-- Base-2 discrete Shannon entropy $H(X) = -\sum_x p_X(x) \log_2 p_X(x)$ of `X` under `P`. -/
noncomputable def entropyBase2 [Fintype α] (X : Ω → α) (P : Measure Ω) : ℝ :=
  (Real.log 2)⁻¹ * shannonEntropyRVReal X P
theorem entropyBase2_def [Fintype α] : entropyBase2 (Ω := Ω) (α := α) =
    fun X P ↦ (Real.log 2)⁻¹ * shannonEntropyRVReal X P := by rfl
theorem entropyBase2_eq [Fintype α] (X : Ω → α) (P : Measure Ω) :
    entropyBase2 X P = (Real.log 2)⁻¹ * shannonEntropyRVReal X P := by rfl
/-- Explicit probability-mass-function formula $H(X) = -\sum_x p_X(x) \log_2 p_X(x)$. -/
theorem entropyBase2_eq_neg_sum_logb [Fintype α] (X : Ω → α) (P : Measure Ω) :
    entropyBase2 X P = -∑ x : α, (P.map X).real {x} * Real.logb 2 ((P.map X).real {x}) := by
  rw [entropyBase2_eq, shannonEntropyRVReal_def, shannonEntropyReal_def, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [Real.logb, Real.negMulLog]; ring
/-- Nonnegativity $H(X) \ge 0$ of base-2 Shannon entropy on a probability space. -/
theorem entropyBase2_nonneg [Fintype α] {X : Ω → α} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) : 0 ≤ entropyBase2 X P := by
  have hprob : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  rw [entropyBase2_eq, shannonEntropyRVReal_def]
  exact mul_nonneg inv_log_two_nonneg (shannonEntropyReal_nonneg (P.map X))

/-- Base-2 mutual information $I(X; Y)$ of two random variables under `P`. -/
noncomputable def mutualInfoBase2 (X : Ω → α) (Y : Ω → β) (P : Measure Ω) : ℝ :=
  (Real.log 2)⁻¹ * (mutualInfoRV X Y P).toReal
theorem mutualInfoBase2_def : mutualInfoBase2 (Ω := Ω) (α := α) (β := β) =
    fun X Y P ↦ (Real.log 2)⁻¹ * (mutualInfoRV X Y P).toReal := by rfl
theorem mutualInfoBase2_eq (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    mutualInfoBase2 X Y P = (Real.log 2)⁻¹ * (mutualInfoRV X Y P).toReal := by rfl
/-- Nonnegativity $I(X; Y) \ge 0$ of base-2 mutual information. -/
theorem mutualInfoBase2_nonneg (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    0 ≤ mutualInfoBase2 X Y P := mul_nonneg inv_log_two_nonneg ENNReal.toReal_nonneg
/-- Joint-entropy decomposition $I(X; Y) = H(X) + H(Y) - H(X, Y)$ in base 2. -/
theorem mutualInfoBase2_eq_add_sub_joint [Fintype α] [MeasurableSingletonClass α] [Fintype β]
    [MeasurableSingletonClass β] {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) : mutualInfoBase2 X Y P =
      entropyBase2 X P + entropyBase2 Y P - entropyBase2 (fun ω ↦ (X ω, Y ω)) P := by
  rw [mutualInfoBase2_eq, toReal_mutualInfoRV_eq_add_sub_joint hX hY, entropyBase2_eq,
    entropyBase2_eq, entropyBase2_eq]; ring

/-- Base-2 conditional mutual information $I(X; Y \mid Z)$ under `P`. -/
noncomputable def condMutualInfoBase2 [Fintype α] [Fintype β] [Fintype γ]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) : ℝ :=
  (Real.log 2)⁻¹ * condMutualInfoRVReal X Y Z P
theorem condMutualInfoBase2_def [Fintype α] [Fintype β] [Fintype γ] :
    condMutualInfoBase2 (Ω := Ω) (α := α) (β := β) (γ := γ) =
      fun X Y Z P ↦ (Real.log 2)⁻¹ * condMutualInfoRVReal X Y Z P := by rfl
theorem condMutualInfoBase2_eq [Fintype α] [Fintype β] [Fintype γ]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) :
    condMutualInfoBase2 X Y Z P = (Real.log 2)⁻¹ * condMutualInfoRVReal X Y Z P := by rfl
/-- Nonnegativity $I(X; Y \mid Z) \ge 0$ of base-2 conditional mutual information. -/
theorem condMutualInfoBase2_nonneg [Fintype α] [MeasurableSingletonClass α] [Fintype β]
    [MeasurableSingletonClass β] [Fintype γ] [MeasurableSingletonClass γ] {X : Ω → α}
    {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) : 0 ≤ condMutualInfoBase2 X Y Z P :=
  mul_nonneg inv_log_two_nonneg (condMutualInfoRVReal_nonneg hX hY hZ)
/-- Four-entropy identity $I(X; Y \mid Z) = H(X, Z) + H(Y, Z) - H(Z) - H(X, Y, Z)$ in base 2. -/
theorem condMutualInfoBase2_eq_joint [Fintype α] [MeasurableSingletonClass α] [Fintype β]
    [MeasurableSingletonClass β] [Fintype γ] [MeasurableSingletonClass γ] {X : Ω → α}
    {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P] (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) : condMutualInfoBase2 X Y Z P =
      entropyBase2 (fun ω ↦ (X ω, Z ω)) P + entropyBase2 (fun ω ↦ (Y ω, Z ω)) P -
        entropyBase2 Z P - entropyBase2 (fun ω ↦ (X ω, Y ω, Z ω)) P := by
  have hassoc : shannonEntropyRVReal (fun ω ↦ (X ω, Y ω, Z ω)) P =
      shannonEntropyRVReal (fun ω ↦ ((X ω, Y ω), Z ω)) P :=
    shannonEntropyRVReal_comp_equiv
      (MeasurableEquiv.prodAssoc (α := α) (β := β) (γ := γ)) ((hX.prodMk hY).prodMk hZ)
  rw [condMutualInfoBase2_eq, condMutualInfoRVReal_eq_joint hX hY hZ, entropyBase2_eq,
    entropyBase2_eq, entropyBase2_eq, entropyBase2_eq, hassoc]; ring
end SingleAndJoint

section FamilyProfiles
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {α : Fin n → Type*}
  [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]

/-- Base-2 joint Shannon entropy $H(X_S)$ of the coordinate tuple $X_S = (X_i)_{i \in S}$. -/
noncomputable def subsetEntropyBase2 (X : ∀ i : Fin n, Ω → α i) (P : Measure Ω)
    (S : Finset (Fin n)) : ℝ := (Real.log 2)⁻¹ * subsetEntropyRVReal X P S
theorem subsetEntropyBase2_def (X : ∀ i : Fin n, Ω → α i) (P : Measure Ω) :
    subsetEntropyBase2 X P = fun S ↦ (Real.log 2)⁻¹ * subsetEntropyRVReal X P S := by rfl
theorem subsetEntropyBase2_eq (X : ∀ i : Fin n, Ω → α i) (P : Measure Ω) (S : Finset (Fin n)) :
    subsetEntropyBase2 X P S = (Real.log 2)⁻¹ * subsetEntropyRVReal X P S := by rfl
@[simp, grind =] theorem subsetEntropyBase2_empty (X : ∀ i : Fin n, Ω → α i) (P : Measure Ω)
    [IsProbabilityMeasure P] : subsetEntropyBase2 X P ∅ = 0 := by
  rw [subsetEntropyBase2_eq, subsetEntropyRVReal_empty, mul_zero]

/-- Average entropy profile $\overline{H}_k = \binom{n}{k}^{-1} \sum_{|S|=k} H(X_S)$. -/
noncomputable def avgEntropyProfile (X : ∀ i : Fin n, Ω → α i) (P : Measure Ω) (k : ℕ) : ℝ :=
  ((n.choose k : ℝ))⁻¹ * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
    subsetEntropyBase2 X P S
theorem avgEntropyProfile_def (X : ∀ i : Fin n, Ω → α i) (P : Measure Ω) : avgEntropyProfile X P =
    fun k ↦ ((n.choose k : ℝ))⁻¹ * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      subsetEntropyBase2 X P S := by rfl
theorem avgEntropyProfile_eq (X : ∀ i : Fin n, Ω → α i) (P : Measure Ω) (k : ℕ) :
    avgEntropyProfile X P k = ((n.choose k : ℝ))⁻¹ *
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, subsetEntropyBase2 X P S := by rfl
@[simp, grind =] theorem avgEntropyProfile_zero (X : ∀ i : Fin n, Ω → α i) (P : Measure Ω)
    [IsProbabilityMeasure P] : avgEntropyProfile X P 0 = 0 := by
  rw [avgEntropyProfile_eq, Finset.powersetCard_zero, Finset.sum_singleton,
    subsetEntropyBase2_empty, mul_zero]

/-- Entropic graded defect $A_k^H = \overline{H}_1 + \overline{H}_{k-1} - \overline{H}_k$. -/
noncomputable def entropyGradedDefect (X : ∀ i : Fin n, Ω → α i) (P : Measure Ω) (k : ℕ) : ℝ :=
  avgEntropyProfile X P 1 + avgEntropyProfile X P (k - 1) - avgEntropyProfile X P k
theorem entropyGradedDefect_def (X : ∀ i : Fin n, Ω → α i) (P : Measure Ω) :
    entropyGradedDefect X P = fun k ↦
      avgEntropyProfile X P 1 + avgEntropyProfile X P (k - 1) - avgEntropyProfile X P k := by rfl
theorem entropyGradedDefect_eq (X : ∀ i : Fin n, Ω → α i) (P : Measure Ω) (k : ℕ) :
    entropyGradedDefect X P k =
      avgEntropyProfile X P 1 + avgEntropyProfile X P (k - 1) - avgEntropyProfile X P k := by rfl

/-- Successive entropic defect gap $B_k^H = A_{k+1}^H - A_k^H$. -/
noncomputable def entropyDefectGap (X : ∀ i : Fin n, Ω → α i) (P : Measure Ω) (k : ℕ) : ℝ :=
  entropyGradedDefect X P (k + 1) - entropyGradedDefect X P k
theorem entropyDefectGap_def (X : ∀ i : Fin n, Ω → α i) (P : Measure Ω) : entropyDefectGap X P =
    fun k ↦ entropyGradedDefect X P (k + 1) - entropyGradedDefect X P k := by rfl
theorem entropyDefectGap_eq (X : ∀ i : Fin n, Ω → α i) (P : Measure Ω) (k : ℕ) :
    entropyDefectGap X P k = entropyGradedDefect X P (k + 1) - entropyGradedDefect X P k := by rfl
/-- Second-difference formula $B_k^H = 2\overline{H}_k - \overline{H}_{k-1} - \overline{H}_{k+1}$
for $k \ge 1$. -/
theorem entropyDefectGap_eq_two_mul_sub (X : ∀ i : Fin n, Ω → α i) (P : Measure Ω) {k : ℕ}
    (hk1 : 1 ≤ k) : entropyDefectGap X P k = 2 * avgEntropyProfile X P k -
      avgEntropyProfile X P (k - 1) - avgEntropyProfile X P (k + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  rw [entropyDefectGap_eq, entropyGradedDefect_eq, entropyGradedDefect_eq, Nat.add_sub_cancel,
    Nat.add_sub_cancel]; ring
end FamilyProfiles

private noncomputable def subsetAvg {n : ℕ} (f : Finset (Fin n) → ℝ) (k : ℕ) : ℝ :=
  ((n.choose k : ℝ))⁻¹ * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, f S
private lemma sum_powersetCard_sdiff {ι : Type*} [DecidableEq ι] (U : Finset ι) (m : ℕ)
    (h : Finset ι → ι → ℝ) : ∑ S ∈ U.powersetCard m, ∑ x ∈ U \ S, h S x =
      ∑ T ∈ U.powersetCard (m + 1), ∑ x ∈ T, h (T.erase x) x := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ ↦ ⟨insert p.2 p.1, p.2⟩) (fun q _ ↦ ⟨q.1.erase q.2, q.2⟩)
    (fun ⟨S, x⟩ hp ↦ ?_) (fun ⟨T, x⟩ hq ↦ ?_) (fun ⟨S, x⟩ hp ↦ ?_) (fun ⟨T, x⟩ hq ↦ ?_)
    (fun ⟨S, x⟩ hp ↦ ?_)
  · simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hp ⊢
    exact ⟨⟨Finset.insert_subset hp.2.1 hp.1.1,
      by rw [Finset.card_insert_of_notMem hp.2.2, hp.1.2]⟩, Finset.mem_insert_self x S⟩
  · simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at hq ⊢
    have hc := Finset.card_erase_of_mem hq.2
    exact ⟨⟨(Finset.erase_subset x T).trans hq.1.1, by omega⟩,
      hq.1.1 hq.2, Finset.notMem_erase x T⟩
  · simp only [Finset.mem_sigma, Finset.mem_sdiff] at hp; rw [Finset.erase_insert hp.2.2]
  · simp only [Finset.mem_sigma] at hq; rw [Finset.insert_erase hq.2]
  · simp only [Finset.mem_sigma, Finset.mem_sdiff] at hp; rw [Finset.erase_insert hp.2.2]
private lemma sum_erase_powersetCard {n : ℕ} (m : ℕ) (h : Finset (Fin n) → Fin n → ℝ) :
    ∑ i : Fin n, ∑ S ∈ (Finset.univ.erase i).powersetCard m, h S i =
      ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (m + 1), ∑ i ∈ T, h (T.erase i) i :=
  (Finset.sum_comm' fun _ _ ↦ by
    simp only [Finset.mem_univ, Finset.mem_powersetCard, Finset.subset_erase, Finset.mem_sdiff,
      true_and]; tauto).trans (sum_powersetCard_sdiff Finset.univ m h)
private lemma sum_powersetCard_one_eq {n : ℕ} (f : Finset (Fin n) → ℝ) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 1, f S = ∑ i : Fin n, f {i} := by
  rw [Finset.powersetCard_one, Finset.sum_map]; rfl
private lemma powersetCard_univ_self (n : ℕ) :
    (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
  ext S; simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
  exact ⟨fun h ↦ Finset.eq_univ_of_card S (h.trans (Fintype.card_fin n).symm),
    fun h ↦ by simp [h]⟩

private lemma grassmann_avg_identity_one {n k : ℕ} (f : Finset (Fin n) → ℝ)
    (hk2 : 2 ≤ k) (hkn : k ≤ n) : grassmannCoeff n k *
      ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∑ i ∈ T, (f {i} + f (T.erase i) - f T) =
      subsetAvg f 1 + subsetAvg f (k - 1) - subsetAvg f k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
  have hn0 : (n : ℝ) ≠ 0 := mod_cast (by omega : n ≠ 0)
  have hk0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := mod_cast (by omega : m + 1 ≠ 0)
  have hsub0 : ((n - m : ℕ) : ℝ) ≠ 0 := mod_cast (by omega : n - m ≠ 0)
  have hch_m1 : ((n - 1).choose m : ℝ) ≠ 0 := mod_cast (Nat.choose_pos (by omega)).ne'
  have hsum_single : ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (m + 1), ∑ i ∈ T, f {i} =
      ((n - 1).choose m : ℝ) * ∑ i : Fin n, f {i} := by
    rw [← sum_erase_powersetCard m (fun _ i ↦ f {i})]; simp_rw [Finset.sum_const,
      Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have hsum_erase : ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (m + 1),
      ∑ i ∈ T, f (T.erase i) = ((n - m : ℕ) : ℝ) *
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m, f S := by
    rw [← sum_powersetCard_sdiff Finset.univ m (fun S _ ↦ f S), Finset.mul_sum]
    exact Finset.sum_congr rfl fun S hS ↦ by
      rw [Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
        Fintype.card_fin, (Finset.mem_powersetCard.mp hS).2, nsmul_eq_mul]
  have hsum_self : ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (m + 1), ∑ _i ∈ T, f T =
      ((m + 1 : ℕ) : ℝ) * ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (m + 1), f T := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun T hT ↦ by
      rw [Finset.sum_const, (Finset.mem_powersetCard.mp hT).2, nsmul_eq_mul]
  have hbinom : (n.choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) =
      (n.choose m : ℝ) * ((n - m : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq n m
  have hc1 : grassmannCoeff n (m + 1) * ((n - 1).choose m : ℝ) = ((n.choose 1 : ℝ))⁻¹ := by
    rw [grassmannCoeff_eq_inv_mul_choose_pred (by omega), Nat.add_sub_cancel,
      Nat.choose_one_right]; field_simp
  have hc2 : grassmannCoeff n (m + 1) * ((n - m : ℕ) : ℝ) = ((n.choose m : ℝ))⁻¹ := by
    rw [grassmannCoeff_eq, show ((m + 1 : ℕ) : ℝ) * (n.choose (m + 1) : ℝ) =
      (n.choose m : ℝ) * ((n - m : ℕ) : ℝ) by linarith]; field_simp
  have hc3 : grassmannCoeff n (m + 1) * ((m + 1 : ℕ) : ℝ) = ((n.choose (m + 1) : ℝ))⁻¹ := by
    rw [grassmannCoeff_eq]; field_simp
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hsum_single, hsum_erase, hsum_self, Nat.add_sub_cancel, subsetAvg, subsetAvg, subsetAvg,
    sum_powersetCard_one_eq]
  linear_combination (∑ i : Fin n, f {i}) * hc1 +
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m, f S) * hc2 -
    (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (m + 1), f T) * hc3
private lemma grassmann_avg_identity_two {n k : ℕ} (f : Finset (Fin n) → ℝ)
    (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n) : (grassmannCoeff n k / ((n - k : ℕ) : ℝ)) *
      ∑ i : Fin n, ∑ S ∈ (Finset.univ.erase i).powersetCard (k - 1),
        ∑ j ∈ Finset.univ \ insert i S,
          (f (insert i S) + f (insert j S) - f S - f (insert i (insert j S))) =
      2 * subsetAvg f k - subsetAvg f (k - 1) - subsetAvg f (k + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
  let triSum (F : Fin n → Finset (Fin n) → Fin n → ℝ) : ℝ := ∑ i : Fin n,
    ∑ S ∈ (Finset.univ.erase i).powersetCard m, ∑ j ∈ Finset.univ \ insert i S, F i S j
  let g1 (i : Fin n) (S : Finset (Fin n)) (j : Fin n) : ℝ :=
    f {i} + f (insert j S) - f (insert i (insert j S))
  let g2 (i : Fin n) (S : Finset (Fin n)) : ℝ := f {i} + f S - f (insert i S)
  have hsub : triSum (fun i S j ↦
      f (insert i S) + f (insert j S) - f S - f (insert i (insert j S))) =
        triSum g1 - triSum (fun i S _ ↦ g2 i S) := by
    dsimp only [triSum]; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp [g1, g2]; ring
  have hpart1 : triSum g1 = ((m + 1 : ℕ) : ℝ) *
      ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard (m + 2),
        ∑ i ∈ W, (f {i} + f (W.erase i) - f W) := by
    have hinner (i : Fin n) : ∑ S ∈ (Finset.univ.erase i).powersetCard m,
        ∑ j ∈ Finset.univ \ insert i S, g1 i S j =
          ((m + 1 : ℕ) : ℝ) * ∑ U ∈ (Finset.univ.erase i).powersetCard (m + 1), g2 i U := by
      have hs (S : Finset (Fin n)) : Finset.univ \ insert i S = Finset.univ.erase i \ S := by
        ext x; simp [Finset.mem_erase]
      simp_rw [hs]; rw [sum_powersetCard_sdiff (Finset.univ.erase i) m (g1 i), Finset.mul_sum]
      exact Finset.sum_congr rfl fun U hU ↦ by
        rw [show ∑ j ∈ U, g1 i (U.erase j) j = ∑ _j ∈ U, g2 i U from
          Finset.sum_congr rfl fun j hj ↦ by dsimp only [g1, g2]; rw [Finset.insert_erase hj],
          Finset.sum_const, (Finset.mem_powersetCard.mp hU).2, nsmul_eq_mul]
    dsimp only [triSum]; simp_rw [hinner]
    rw [← Finset.mul_sum, sum_erase_powersetCard (m + 1) (fun U i ↦ g2 i U)]; congr 1
    exact Finset.sum_congr rfl fun W _ ↦
      Finset.sum_congr rfl fun i hi ↦ by dsimp only [g2]; rw [Finset.insert_erase hi]
  have hpart2 : triSum (fun i S _ ↦ g2 i S) = ((n - (m + 1) : ℕ) : ℝ) *
      ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (m + 1),
        ∑ i ∈ T, (f {i} + f (T.erase i) - f T) := by
    have hpull : triSum (fun i S _ ↦ g2 i S) = ((n - (m + 1) : ℕ) : ℝ) *
        ∑ i : Fin n, ∑ S ∈ (Finset.univ.erase i).powersetCard m, g2 i S := by
      dsimp only [triSum]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hiS : i ∉ S := fun hi ↦
        (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hS).1 hi)).1 rfl
      rw [Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, Finset.card_insert_of_notMem hiS, (Finset.mem_powersetCard.mp hS).2,
        nsmul_eq_mul]
    rw [hpull, sum_erase_powersetCard m fun S i ↦ g2 i S]; congr 1
    exact Finset.sum_congr rfl fun T _ ↦
      Finset.sum_congr rfl fun i hi ↦ by dsimp only [g2]; rw [Finset.insert_erase hi]
  have hnk0 : ((n - (m + 1) : ℕ) : ℝ) ≠ 0 := mod_cast (by omega : n - (m + 1) ≠ 0)
  have hk0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := mod_cast (by omega : m + 1 ≠ 0)
  have hk10 : ((m + 2 : ℕ) : ℝ) ≠ 0 := mod_cast (by omega : m + 2 ≠ 0)
  have hch_k : (n.choose (m + 1) : ℝ) ≠ 0 := mod_cast (Nat.choose_pos (by omega)).ne'
  have hch_k1 : (n.choose (m + 2) : ℝ) ≠ 0 := mod_cast (Nat.choose_pos hkn).ne'
  have hbinom : (n.choose (m + 2) : ℝ) * ((m + 2 : ℕ) : ℝ) =
      (n.choose (m + 1) : ℝ) * ((n - (m + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n (m + 1)
  have hc1 : (grassmannCoeff n (m + 1) / ((n - (m + 1) : ℕ) : ℝ)) * ((m + 1 : ℕ) : ℝ) =
      grassmannCoeff n (m + 2) := by
    rw [grassmannCoeff_eq, grassmannCoeff_eq]; field_simp; linarith
  have hc2 : (grassmannCoeff n (m + 1) / ((n - (m + 1) : ℕ) : ℝ)) * ((n - (m + 1) : ℕ) : ℝ) =
      grassmannCoeff n (m + 1) := div_mul_cancel₀ _ hnk0
  rw [Nat.add_sub_cancel]; change (_ / _) * triSum _ = _
  rw [hsub, hpart1, hpart2, mul_sub, ← mul_assoc, hc1, ← mul_assoc, hc2,
    grassmann_avg_identity_one f (by omega) hkn, grassmann_avg_identity_one f hk2 (by omega),
    Nat.add_sub_cancel, Nat.add_sub_cancel]; ring
private lemma sum_Icc_two_telescope (a : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 2 n, (a 1 + a (k - 1) - a k) = (n : ℝ) * a 1 - a n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; induction m with
  | zero => simp
  | succ m ih =>
    rw [show Finset.Icc 2 (m + 2) = insert (m + 2) (Finset.Icc 2 (m + 1)) by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), ih (by omega), show m + 2 - 1 = m + 1 by omega]
    push_cast; ring

section EntropyCorrespondence
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {α : Fin n → Type*}
  [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]

private def insertPiMeasurableEquiv {i : Fin n} {S : Finset (Fin n)} (hi : i ∉ S) :
    (∀ r : ↥(insert i S), α r.1) ≃ᵐ α i × (∀ l : ↥S, α l.1) where
  toFun f := (f ⟨i, Finset.mem_insert_self i S⟩, fun l ↦ f ⟨l.1, Finset.mem_insert_of_mem l.2⟩)
  invFun p r := if hr : r.1 = i then Eq.recOn hr.symm p.1
    else p.2 ⟨r.1, (Finset.mem_insert.mp r.2).resolve_left hr⟩
  left_inv f := by ext ⟨r, hr⟩; dsimp only; split_ifs with h <;> [subst r; skip] <;> rfl
  right_inv := fun ⟨x, g⟩ ↦
    Prod.ext (by dsimp only; exact dite_eq_left_iff.mpr fun h ↦ False.elim (h rfl))
      (funext fun l ↦ by dsimp only; split_ifs with h; exacts [False.elim (hi (h ▸ l.2)), rfl])
  measurable_toFun := measurable_of_finite_dom _; measurable_invFun := measurable_of_finite_dom _
private lemma subsetEntropyBase2_singleton {X : ∀ i : Fin n, Ω → α i} {P : Measure Ω}
    (hX : ∀ i, AEMeasurable (X i) P) (i : Fin n) :
    subsetEntropyBase2 X P {i} = entropyBase2 (X i) P := by
  rw [subsetEntropyBase2_eq, subsetEntropyRVReal_eq_shannonEntropyRVReal, entropyBase2_eq,
    ← shannonEntropyRVReal_comp_equiv (MeasurableEquiv.piUnique fun j : ↥({i} : Finset (Fin n)) ↦
      α j.1) (aemeasurable_pi_iff.mpr fun j ↦ hX j.1)]; congr 2
private lemma entropyBase2_pair_eq_subsetEntropyBase2_insert {X : ∀ i : Fin n, Ω → α i}
    {P : Measure Ω} (hX : ∀ i, AEMeasurable (X i) P) {i : Fin n} {S : Finset (Fin n)}
    (hi : i ∉ S) : entropyBase2 (fun ω ↦ (X i ω, fun (l : ↥S) ↦ X l.1 ω)) P =
      subsetEntropyBase2 X P (insert i S) := by
  rw [entropyBase2_eq, subsetEntropyBase2_eq, subsetEntropyRVReal_eq_shannonEntropyRVReal,
    ← shannonEntropyRVReal_comp_equiv (insertPiMeasurableEquiv (α := α) hi)
      (aemeasurable_pi_iff.mpr fun r ↦ hX r.1)]; congr 2
private lemma condMutualInfoBase2_eq_subsetEntropyBase2 {X : ∀ i : Fin n, Ω → α i} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) {i j : Fin n} {S : Finset (Fin n)}
    (hij : i ≠ j) (hiS : i ∉ S) (hjS : j ∉ S) :
    condMutualInfoBase2 (X i) (X j) (fun ω (l : ↥S) ↦ X l.1 ω) P =
      subsetEntropyBase2 X P (insert i S) + subsetEntropyBase2 X P (insert j S) -
        subsetEntropyBase2 X P S - subsetEntropyBase2 X P (insert i (insert j S)) := by
  have hi_ins : i ∉ insert j S := by simp [hij, hiS]
  let e := (insertPiMeasurableEquiv (α := α) hi_ins).trans
    ((MeasurableEquiv.refl (α i)).prodCongr (insertPiMeasurableEquiv (α := α) hjS))
  have htriple : entropyBase2 (fun ω ↦ (X i ω, X j ω, fun (l : ↥S) ↦ X l.1 ω)) P =
      subsetEntropyBase2 X P (insert i (insert j S)) := by
    rw [entropyBase2_eq, subsetEntropyBase2_eq, subsetEntropyRVReal_eq_shannonEntropyRVReal,
      ← shannonEntropyRVReal_comp_equiv e (aemeasurable_pi_iff.mpr fun r ↦ hX r.1)]; congr 2
  rw [condMutualInfoBase2_eq_joint (hX i) (hX j) (aemeasurable_pi_iff.mpr fun l ↦ hX l.1),
    entropyBase2_pair_eq_subsetEntropyBase2_insert hX hiS,
    entropyBase2_pair_eq_subsetEntropyBase2_insert hX hjS, htriple, entropyBase2_eq,
    subsetEntropyBase2_eq X P S, subsetEntropyRVReal_eq_shannonEntropyRVReal]

/-- **Average mutual information identity**: for $2 \le k \le n$, the entropic graded defect
$A_k^H$ equals the symmetric Grassmann average of $I(X_i; X_{T \setminus \{i\}})$. -/
theorem entropyGradedDefect_eq_avg_mutualInfo {X : ∀ i : Fin n, Ω → α i} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ n) : entropyGradedDefect X P k =
      grassmannCoeff n k * ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∑ i ∈ T, mutualInfoBase2 (X i) (fun ω (j : ↥(T.erase i)) ↦ X j.1 ω) P := by
  rw [entropyGradedDefect_eq, avgEntropyProfile_eq, avgEntropyProfile_eq, avgEntropyProfile_eq,
    ← subsetAvg, ← subsetAvg, ← subsetAvg, ← grassmann_avg_identity_one (subsetEntropyBase2 X P)
      hk2 hkn]; congr 1
  refine Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
  rw [mutualInfoBase2_eq_add_sub_joint (hX i) (aemeasurable_pi_iff.mpr fun j ↦ hX j.1),
    ← subsetEntropyBase2_singleton hX i,
    entropyBase2_pair_eq_subsetEntropyBase2_insert hX (Finset.notMem_erase i T),
    Finset.insert_erase hi, entropyBase2_eq, subsetEntropyBase2_eq X P (T.erase i),
    subsetEntropyRVReal_eq_shannonEntropyRVReal]

/-- **Average conditional mutual information identity**: for $2 \le k$ and $k + 1 \le n$, the
entropic defect gap $B_k^H$ equals the normalized average of $I(X_i; X_j \mid X_S)$. -/
theorem entropyDefectGap_eq_avg_condMutualInfo {X : ∀ i : Fin n, Ω → α i} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) {k : ℕ} (hk2 : 2 ≤ k)
    (hkn : k + 1 ≤ n) : entropyDefectGap X P k = (grassmannCoeff n k / ((n - k : ℕ) : ℝ)) *
      ∑ i : Fin n, ∑ S ∈ (Finset.univ.erase i).powersetCard (k - 1),
        ∑ j ∈ Finset.univ \ insert i S,
          condMutualInfoBase2 (X i) (X j) (fun ω (l : ↥S) ↦ X l.1 ω) P := by
  rw [entropyDefectGap_eq_two_mul_sub X P (by omega), avgEntropyProfile_eq, avgEntropyProfile_eq,
    avgEntropyProfile_eq, ← subsetAvg, ← subsetAvg, ← subsetAvg,
    ← grassmann_avg_identity_two (subsetEntropyBase2 X P) hk2 hkn]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun S hS ↦
    Finset.sum_congr rfl fun j hj ↦ (condMutualInfoBase2_eq_subsetEntropyBase2 hX
      (fun h : i = j ↦ (Finset.mem_sdiff.mp hj).2 (h ▸ Finset.mem_insert_self i S))
      (fun hi ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hS).1 hi)).1 rfl)
      (fun h ↦ (Finset.mem_sdiff.mp hj).2 (Finset.mem_insert_of_mem h))).symm

/-- **Total correlation telescoping identity**: for $n \ge 1$,
$\sum_i H(X_i) - H(X_1,\ldots,X_n) = \sum_{k=2}^n A_k^H$. -/
theorem sum_entropyBase2_sub_joint_eq_sum_entropyGradedDefect {X : ∀ i : Fin n, Ω → α i}
    {P : Measure Ω} (hX : ∀ i, AEMeasurable (X i) P) (hn : 1 ≤ n) :
    (∑ i : Fin n, entropyBase2 (X i) P) - entropyBase2 (fun ω i ↦ X i ω) P =
      ∑ k ∈ Finset.Icc 2 n, entropyGradedDefect X P k := by
  have h1 : (n : ℝ) * avgEntropyProfile X P 1 = ∑ i : Fin n, entropyBase2 (X i) P := by
    rw [avgEntropyProfile_eq, Nat.choose_one_right, sum_powersetCard_one_eq,
      mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))]
    exact Finset.sum_congr rfl fun i _ ↦ subsetEntropyBase2_singleton hX i
  have hn_avg : avgEntropyProfile X P n = entropyBase2 (fun ω i ↦ X i ω) P := by
    rw [avgEntropyProfile_eq, Nat.choose_self, Nat.cast_one, inv_one, one_mul,
      powersetCard_univ_self n, Finset.sum_singleton, subsetEntropyBase2_eq,
      subsetEntropyRVReal_univ hX, entropyBase2_eq]
  simp_rw [entropyGradedDefect_eq]; rw [sum_Icc_two_telescope (avgEntropyProfile X P) hn, h1,
    hn_avg]

private lemma klDiv_uniformFintype_eq_ofReal {Y : Type*} [Fintype Y] [Nonempty Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (ρ : Measure Y) [IsProbabilityMeasure ρ] :
    klDiv ρ (PMF.uniformFintype Y).toMeasure =
      ENNReal.ofReal (Real.log (Fintype.card Y) - shannonEntropyReal ρ) := by
  let p := ρ.toPMF; have hp1 : ∑ y : Y, (p y).toReal = 1 := by
    rw [← ENNReal.toReal_sum fun y _ ↦ p.apply_ne_top y]
    simpa [tsum_fintype] using congrArg ENNReal.toReal p.tsum_coe
  have hdecomp := pmfCrossEntropy_eq_pmfShannonEntropy_add_klDiv p (PMF.uniformFintype Y)
  have hsplit : ENNReal.ofReal (Real.log (Fintype.card Y)) =
      ENNReal.ofReal (shannonEntropyReal ρ) +
        ENNReal.ofReal (Real.log (Fintype.card Y) - shannonEntropyReal ρ) := by
    rw [← ENNReal.ofReal_add (shannonEntropyReal_nonneg ρ)
      (sub_nonneg.mpr (shannonEntropyReal_le_log_card ρ)), add_sub_cancel]
  rw [pmfCrossEntropy_fintype (by rw [PMF.support_uniformFintype]; exact Set.subset_univ _),
    show (∑ y : Y, -(p y).toReal * Real.log (PMF.uniformFintype Y y).toReal) =
      Real.log (Fintype.card Y) by
      simp_rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Real.log_inv,
        mul_neg, neg_mul, neg_neg, ← Finset.sum_mul, hp1, one_mul],
    ρ.toPMF_toMeasure, pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal,
    ← shannonEntropyReal_toMeasure, ρ.toPMF_toMeasure, hsplit] at hdecomp
  exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp hdecomp.symm
/-- Bridge between the base-2 total correlation $\sum_i H(X_i) - H(X_1,\ldots,X_n)$ and the
Kullback–Leibler multi-information `InformationTheory.multiInfo` of the joint law. -/
theorem sum_entropyBase2_sub_joint_eq_multiInfo {X : ∀ i : Fin n, Ω → α i} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) :
    (∑ i : Fin n, entropyBase2 (X i) P) - entropyBase2 (fun ω i ↦ X i ω) P =
      (Real.log 2)⁻¹ * (multiInfo (P.map fun ω i ↦ X i ω)).toReal := by
  let μ : Measure (∀ i : Fin n, α i) := P.map fun ω i ↦ X i ω
  have hXpi : AEMeasurable (fun ω i ↦ X i ω) P := aemeasurable_pi_iff.mpr hX
  have hprob_μ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hXpi).mpr inferInstance
  have hne_pi : Nonempty (∀ i : Fin n, α i) := nonempty_of_isProbabilityMeasure μ
  have hne : ∀ i : Fin n, Nonempty (α i) := fun i ↦ ⟨(Classical.arbitrary (∀ j, α j)) i⟩
  let ν : ∀ i : Fin n, Measure (α i) := fun i ↦ (PMF.uniformFintype (α i)).toMeasure
  have hpi_eq : Measure.pi ν = (PMF.uniformFintype (∀ i : Fin n, α i)).toMeasure := by
    rw [← (Measure.pi ν).toPMF_toMeasure, PMF.toMeasure_inj, PMF.ext_iff]; intro f
    rw [Measure.toPMF_apply, Measure.pi_singleton, PMF.uniformFintype_apply, Fintype.card_pi,
      Nat.cast_prod, ENNReal.prod_inv_distrib fun _ _ _ _ _ ↦ Or.inr (ENNReal.natCast_ne_top _)]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [(PMF.uniformFintype (α i)).toMeasure_apply_singleton (f i) (measurableSet_singleton _),
        PMF.uniformFintype_apply]
  have hprob_i : ∀ i : Fin n, IsProbabilityMeasure (P.map (X i)) :=
    fun i ↦ (Measure.isProbabilityMeasure_map_iff (hX i)).mpr inferInstance
  have hkl_pi := klDiv_pi_eq_multiInfo_add_sum μ ν
  have hsum_kl : ∑ i : Fin n, klDiv (μ.map (Function.eval i)) (ν i) = ENNReal.ofReal (∑ i : Fin n,
      (Real.log (Fintype.card (α i)) - shannonEntropyReal (P.map (X i)))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      sub_nonneg.mpr (shannonEntropyReal_le_log_card (P.map (X i)))]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable hXpi]
      exact klDiv_uniformFintype_eq_ofReal (P.map (X i))
  rw [hpi_eq, klDiv_uniformFintype_eq_ofReal μ, hsum_kl] at hkl_pi
  have hmi_fin : multiInfo μ ≠ ∞ := fun htop ↦
    ENNReal.ofReal_ne_top (by rwa [htop, top_add] at hkl_pi)
  have htoReal := congrArg ENNReal.toReal hkl_pi
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (shannonEntropyReal_le_log_card μ)),
    ENNReal.toReal_add hmi_fin ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦
      sub_nonneg.mpr (shannonEntropyReal_le_log_card (P.map (X i)))), Fintype.card_pi,
    Nat.cast_prod, Real.log_prod fun i _ ↦ Nat.cast_ne_zero.mpr Fintype.card_ne_zero,
    Finset.sum_sub_distrib] at htoReal
  rw [show (multiInfo μ).toReal = (∑ i : Fin n, shannonEntropyRVReal (X i) P) -
    shannonEntropyRVReal (fun ω i ↦ X i ω) P by simp only [shannonEntropyRVReal_def]; linarith]
  simp_rw [entropyBase2_eq]; rw [← Finset.mul_sum]; ring

/-- Nonnegativity $A_k^H \ge 0$ of the entropic graded defects for $2 \le k \le n$. -/
theorem entropyGradedDefect_nonneg {X : ∀ i : Fin n, Ω → α i} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ n) : 0 ≤ entropyGradedDefect X P k := by
  rw [entropyGradedDefect_eq_avg_mutualInfo hX hk2 hkn]
  exact mul_nonneg (grassmannCoeff_nonneg n k)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mutualInfoBase2_nonneg _ _ _)
/-- Nonnegativity $B_k^H \ge 0$ of entropic defect gaps for $2 \le k$ and $k + 1 \le n$. -/
theorem entropyDefectGap_nonneg {X : ∀ i : Fin n, Ω → α i} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n) : 0 ≤ entropyDefectGap X P k := by
  rw [entropyDefectGap_eq_avg_condMutualInfo hX hk2 hkn]
  exact mul_nonneg (div_nonneg (grassmannCoeff_nonneg n k) (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun j _ ↦
      condMutualInfoBase2_nonneg (hX i) (hX j) (aemeasurable_pi_iff.mpr fun l ↦ hX l.1))
/-- **Discrete concavity of average entropy**: $\overline{H}_{k+1} - \overline{H}_k \le
\overline{H}_k - \overline{H}_{k-1}$ for $1 \le k$ and $k + 1 \le n$. -/
theorem avgEntropyProfile_concave {X : ∀ i : Fin n, Ω → α i} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i, AEMeasurable (X i) P) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n) : avgEntropyProfile X P (k + 1) - avgEntropyProfile X P k ≤
      avgEntropyProfile X P k - avgEntropyProfile X P (k - 1) := by
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · have hA2 := entropyGradedDefect_nonneg hX le_rfl hkn
    rw [entropyGradedDefect_eq] at hA2; linarith [avgEntropyProfile_zero X P]
  · have hBk := entropyDefectGap_nonneg hX hk2 hkn
    rw [entropyDefectGap_eq_two_mul_sub X P hk1] at hBk; linarith
end EntropyCorrespondence

section LinearSource
/-- The row space $\mathrm{row}(M) \subseteq \mathbb{F}^d$ spanned by the rows of `M`. -/
def rowSpaceSubspace {𝔽 : Type u} [Field 𝔽] {r d : ℕ} (M : Matrix (Fin r) (Fin d) 𝔽) :
    Submodule 𝔽 (Fin d → 𝔽) := Submodule.span 𝔽 (Set.range M)
theorem rowSpaceSubspace_def {𝔽 : Type u} [Field 𝔽] {r d : ℕ} :
    rowSpaceSubspace (𝔽 := 𝔽) (r := r) (d := d) = fun M ↦ Submodule.span 𝔽 (Set.range M) := by rfl
theorem rowSpaceSubspace_eq {𝔽 : Type u} [Field 𝔽] {r d : ℕ} (M : Matrix (Fin r) (Fin d) 𝔽) :
    rowSpaceSubspace M = Submodule.span 𝔽 (Set.range M) := by rfl
/-- Realization of any subspace family $V_i \subseteq \mathbb{F}^d$ as matrix row spaces. -/
theorem exists_matrix_rowSpaceSubspace_eq {𝔽 : Type u} [Field 𝔽] {d n : ℕ}
    (Vfam : Fin n → Submodule 𝔽 (Fin d → 𝔽)) :
    ∃ (m : Fin n → ℕ) (G : ∀ i : Fin n, Matrix (Fin (m i)) (Fin d) 𝔽),
      ∀ i : Fin n, rowSpaceSubspace (G i) = Vfam i := by
  refine ⟨fun i ↦ Module.finrank 𝔽 ↥(Vfam i), fun i ↦ Matrix.of fun k j ↦
    ((Module.finBasis 𝔽 ↥(Vfam i) k : ↥(Vfam i)) : Fin d → 𝔽) j, fun i ↦ ?_⟩
  have hrange : Set.range (Matrix.of fun k j ↦
      ((Module.finBasis 𝔽 ↥(Vfam i) k : ↥(Vfam i)) : Fin d → 𝔽) j) =
      (Vfam i).subtype '' Set.range (Module.finBasis 𝔽 ↥(Vfam i)) :=
    Set.range_comp (Vfam i).subtype (Module.finBasis 𝔽 ↥(Vfam i))
  rw [rowSpaceSubspace_eq, hrange, ← Submodule.map_span, (Module.finBasis 𝔽 ↥(Vfam i)).span_eq,
    Submodule.map_top, Submodule.range_subtype]

/-- Uniform probability measure on $\mathbb{F}_q^d$ assigning mass $q^{-d}$ to every vector. -/
noncomputable def linearSourceMeasure (𝔽 : Type u) [Field 𝔽] [Fintype 𝔽] [MeasurableSpace 𝔽]
    (d : ℕ) : Measure (Fin d → 𝔽) := (PMF.uniformFintype (Fin d → 𝔽)).toMeasure
theorem linearSourceMeasure_def (𝔽 : Type u) [Field 𝔽] [Fintype 𝔽] [MeasurableSpace 𝔽] :
    linearSourceMeasure 𝔽 = fun d ↦ (PMF.uniformFintype (Fin d → 𝔽)).toMeasure := by rfl
theorem linearSourceMeasure_eq (𝔽 : Type u) [Field 𝔽] [Fintype 𝔽] [MeasurableSpace 𝔽] (d : ℕ) :
    linearSourceMeasure 𝔽 d = (PMF.uniformFintype (Fin d → 𝔽)).toMeasure := by rfl
scoped instance instIsProbabilityMeasureLinearSourceMeasure (𝔽 : Type u) [Field 𝔽] [Fintype 𝔽]
    [MeasurableSpace 𝔽] (d : ℕ) : IsProbabilityMeasure (linearSourceMeasure 𝔽 d) := by
  rw [linearSourceMeasure_eq]; infer_instance

/-- The $i$-th linear-source observation $X_i(z) = G_i z \in \mathbb{F}^{m_i}$. -/
def linearSourceRV {𝔽 : Type u} [Field 𝔽] {d n : ℕ} {m : Fin n → ℕ}
    (G : ∀ i : Fin n, Matrix (Fin (m i)) (Fin d) 𝔽) (i : Fin n) (z : Fin d → 𝔽) :
    Fin (m i) → 𝔽 := (G i).mulVec z
theorem linearSourceRV_def {𝔽 : Type u} [Field 𝔽] {d n : ℕ} {m : Fin n → ℕ}
    (G : ∀ i : Fin n, Matrix (Fin (m i)) (Fin d) 𝔽) :
    linearSourceRV G = fun i z ↦ (G i).mulVec z := by rfl
@[simp, grind =] theorem linearSourceRV_apply {𝔽 : Type u} [Field 𝔽] {d n : ℕ} {m : Fin n → ℕ}
    (G : ∀ i : Fin n, Matrix (Fin (m i)) (Fin d) 𝔽) (i : Fin n) (z : Fin d → 𝔽) :
    linearSourceRV G i z = (G i).mulVec z := by rfl

private def linearSourceMap {𝔽 : Type u} [Field 𝔽] {d n : ℕ} {m : Fin n → ℕ}
    (G : ∀ i : Fin n, Matrix (Fin (m i)) (Fin d) 𝔽) (S : Finset (Fin n)) :
    (Fin d → 𝔽) →ₗ[𝔽] (∀ i : ↥S, Fin (m i.1) → 𝔽) :=
  LinearMap.pi fun i : ↥S ↦ Matrix.mulVecLin (G i.1)
private lemma finrank_range_linearSourceMap {𝔽 : Type u} [Field 𝔽] {d n : ℕ} {m : Fin n → ℕ}
    (G : ∀ i : Fin n, Matrix (Fin (m i)) (Fin d) 𝔽) (S : Finset (Fin n)) :
    Module.finrank 𝔽 ↥(LinearMap.range (linearSourceMap G S)) =
      subspaceRank (fun i ↦ rowSpaceSubspace (G i)) S := by
  let A : Matrix (Σ i : ↥S, Fin (m i.1)) (Fin d) 𝔽 := Matrix.of fun p j ↦ G p.1.1 p.2 j
  let e : ((Σ i : ↥S, Fin (m i.1)) → 𝔽) ≃ₗ[𝔽] (∀ i : ↥S, Fin (m i.1) → 𝔽) :=
    { toFun := fun f i r ↦ f ⟨i, r⟩, invFun := fun g p ↦ g p.1 p.2, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hspan : Submodule.span 𝔽 (Set.range A.row) =
      subspaceSum (fun i ↦ rowSpaceSubspace (G i)) S := by
    rw [subspaceSum_eq_biSup]; refine le_antisymm (Submodule.span_le.mpr ?_)
      (iSup₂_le fun i hi ↦ ?_)
    · rintro _ ⟨⟨⟨i, hi⟩, r⟩, rfl⟩
      exact SetLike.mem_coe.mpr (le_iSup₂ (f := fun i _ ↦ rowSpaceSubspace (G i)) i hi
        (by rw [rowSpaceSubspace_eq]; exact Submodule.subset_span ⟨r, rfl⟩))
    · rw [rowSpaceSubspace_eq, Submodule.span_le]
      rintro _ ⟨r, rfl⟩; exact Submodule.subset_span ⟨⟨⟨i, hi⟩, r⟩, rfl⟩
  rw [show linearSourceMap G S = e.toLinearMap.comp A.mulVecLin from rfl, LinearMap.range_comp,
    LinearEquiv.finrank_map_eq, show Module.finrank 𝔽 ↥(LinearMap.range A.mulVecLin) = A.rank
      from rfl, Matrix.rank_eq_finrank_span_row, hspan, subspaceRank_eq]
private lemma pmfShannonEntropyReal_map_linearMap {𝔽 : Type u} [Field 𝔽] [Fintype 𝔽]
    {E F : Type*} [AddCommGroup E] [Module 𝔽 E] [Fintype E]
    [AddCommGroup F] [Module 𝔽 F] [Fintype F] (L : E →ₗ[𝔽] F) :
    pmfShannonEntropyReal ((PMF.uniformFintype E).map L) =
      (Module.finrank 𝔽 ↥(LinearMap.range L) : ℝ) * Real.log (Fintype.card 𝔽) := by
  classical
  let R := LinearMap.range L; let L' : E →ₗ[𝔽] ↥R := L.rangeRestrict
  have hunif : (PMF.uniformFintype E).map L' = PMF.uniformFintype ↥R := by
    let p : PMF ↥R := (PMF.uniformFintype E).map L'
    have hconst : ∀ y : ↥R, p y = p 0 := fun y ↦ by
      obtain ⟨x₀, hx₀⟩ := L.surjective_rangeRestrict y
      change (PMF.uniformFintype E).map L' y = (PMF.uniformFintype E).map L' 0
      rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
      refine Finset.sum_bij (fun z _ ↦ z - x₀) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ sub_left_injective h)
        (fun z _ ↦ ⟨z + x₀, Finset.mem_univ _, add_sub_cancel_right z x₀⟩) fun x _ ↦ ?_
      have hiff : y = L' x ↔ (0 : ↥R) = L' (x - x₀) := by
        rw [← hx₀, map_sub]; exact ⟨fun h ↦ (sub_eq_zero.mpr h.symm).symm,
          fun h ↦ (sub_eq_zero.mp h.symm).symm⟩
      by_cases h : (0 : ↥R) = L' (x - x₀) <;>
        simp only [PMF.uniformFintype_apply, hiff, h, ↓reduceIte]
    have hsum1 : ∑ y : ↥R, p y = 1 := by simpa [tsum_fintype] using p.tsum_coe
    simp_rw [hconst] at hsum1; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum1
    have hp0 : p 0 = (Fintype.card ↥R : ℝ≥0∞)⁻¹ :=
      ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm])
    ext y; rw [hconst y, hp0, PMF.uniformFintype_apply]
  have hcard_R : Fintype.card ↥R = Fintype.card 𝔽 ^ Module.finrank 𝔽 ↥R := by
    rw [Fintype.card_congr (Module.finBasis 𝔽 ↥R).equivFun.toEquiv, Fintype.card_fun,
      Fintype.card_fin]
  rw [show (L : E → F) = R.subtype ∘ L' from rfl, ← PMF.map_comp,
    pmfShannonEntropyReal_map_of_injective _ R.injective_subtype, hunif,
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype ↥R)).mpr rfl, hcard_R,
    Nat.cast_pow, Real.log_pow]
private lemma gradedDefect_eq_avgRankProfile {𝔽 : Type u} {V : Type*} [Field 𝔽]
    [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V] {n : ℕ}
    (Vfam : Fin n → Submodule 𝔽 V) {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) : gradedDefect Vfam k =
      avgRankProfile Vfam 1 + avgRankProfile Vfam (k - 1) - avgRankProfile Vfam k := by
  let f : Finset (Fin n) → ℝ := fun S ↦ (Module.finrank 𝔽 ↥(subspaceSum Vfam S) : ℝ)
  rw [avgRankProfile_eq, avgRankProfile_eq, avgRankProfile_eq, ← subsetAvg, ← subsetAvg,
    ← subsetAvg, ← grassmann_avg_identity_one f hk2 hkn, gradedDefect_eq]; congr 1
  refine Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
  have hgr : (Module.finrank 𝔽 ↥(Vfam i ⊔ subspaceSum Vfam (T.erase i)) : ℝ) +
      (Module.finrank 𝔽 ↥(Vfam i ⊓ subspaceSum Vfam (T.erase i)) : ℝ) =
      (Module.finrank 𝔽 ↥(Vfam i) : ℝ) +
        (Module.finrank 𝔽 ↥(subspaceSum Vfam (T.erase i)) : ℝ) := by
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq (Vfam i)
      (subspaceSum Vfam (T.erase i))
  rw [← subspaceSum_insert, Finset.insert_erase hi] at hgr
  have hfi : f {i} = (Module.finrank 𝔽 ↥(Vfam i) : ℝ) := by
    dsimp only [f]; rw [subspaceSum_singleton]
  linarith

section FiniteFieldSource
variable {𝔽 : Type u} [Field 𝔽] [Fintype 𝔽] [MeasurableSpace 𝔽] [MeasurableSingletonClass 𝔽]
  {d n : ℕ} {m : Fin n → ℕ} (G : ∀ i : Fin n, Matrix (Fin (m i)) (Fin d) 𝔽)

/-- **Linear-source subset entropy**: $H(X_S) = \mathfrak{r}(S) \log_2 q$. -/
theorem subsetEntropyBase2_linearSource (S : Finset (Fin n)) :
    subsetEntropyBase2 (linearSourceRV G) (linearSourceMeasure 𝔽 d) S =
      (subspaceRank (fun i ↦ rowSpaceSubspace (G i)) S : ℝ) * Real.logb 2 (Fintype.card 𝔽) := by
  rw [subsetEntropyBase2_eq, subsetEntropyRVReal_eq_shannonEntropyRVReal,
    shannonEntropyRVReal_def, linearSourceMeasure_eq,
    show (fun z (i : ↥S) ↦ linearSourceRV G i.1 z) = ⇑(linearSourceMap G S) by rfl,
    PMF.toMeasure_map _ _ (measurable_of_finite_dom _), shannonEntropyReal_toMeasure,
    pmfShannonEntropyReal_map_linearMap (linearSourceMap G S), finrank_range_linearSourceMap,
    Real.logb]; ring
/-- **Linear-source conditional mutual information**: for distinct $i, j \notin S$,
$I(X_i; X_j \mid X_S) = [\dim(V_i \cap (V_j + \sum_{l \in S} V_l)) -
\dim(V_i \cap \sum_{l \in S} V_l)] \log_2 q$. -/
theorem condMutualInfoBase2_linearSource {i j : Fin n} {S : Finset (Fin n)}
    (hij : i ≠ j) (hiS : i ∉ S) (hjS : j ∉ S) :
    condMutualInfoBase2 (linearSourceRV G i) (linearSourceRV G j)
        (fun z (l : ↥S) ↦ linearSourceRV G l.1 z) (linearSourceMeasure 𝔽 d) =
      ((Module.finrank 𝔽 ↥(rowSpaceSubspace (G i) ⊓
          (rowSpaceSubspace (G j) ⊔ subspaceSum (fun r ↦ rowSpaceSubspace (G r)) S)) : ℝ) -
        (Module.finrank 𝔽 ↥(rowSpaceSubspace (G i) ⊓
          subspaceSum (fun r ↦ rowSpaceSubspace (G r)) S) : ℝ)) *
        Real.logb 2 (Fintype.card 𝔽) := by
  have hX : ∀ r : Fin n, AEMeasurable (linearSourceRV G r) (linearSourceMeasure 𝔽 d) :=
    fun r ↦ (measurable_of_finite_dom (linearSourceRV G r)).aemeasurable
  set Vfam : Fin n → Submodule 𝔽 (Fin d → 𝔽) := fun r ↦ rowSpaceSubspace (G r)
  set U : Submodule 𝔽 (Fin d → 𝔽) := subspaceSum Vfam S
  rw [condMutualInfoBase2_eq_subsetEntropyBase2 hX hij hiS hjS, subsetEntropyBase2_linearSource,
    subsetEntropyBase2_linearSource, subsetEntropyBase2_linearSource,
    subsetEntropyBase2_linearSource]; simp only [subspaceRank_eq]
  rw [subspaceSum_insert Vfam i (insert j S), subspaceSum_insert Vfam j S,
    subspaceSum_insert Vfam i S]
  have hgr1 : (Module.finrank 𝔽 ↥(Vfam i ⊔ U) : ℝ) + (Module.finrank 𝔽 ↥(Vfam i ⊓ U) : ℝ) =
      (Module.finrank 𝔽 ↥(Vfam i) : ℝ) + (Module.finrank 𝔽 ↥U : ℝ) := by
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq (Vfam i) U
  have hgr2 : (Module.finrank 𝔽 ↥(Vfam i ⊔ (Vfam j ⊔ U)) : ℝ) +
      (Module.finrank 𝔽 ↥(Vfam i ⊓ (Vfam j ⊔ U)) : ℝ) =
      (Module.finrank 𝔽 ↥(Vfam i) : ℝ) + (Module.finrank 𝔽 ↥(Vfam j ⊔ U) : ℝ) := by
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq (Vfam i) (Vfam j ⊔ U)
  linear_combination (hgr1 - hgr2) * Real.logb 2 (Fintype.card 𝔽)
/-- **Linear-source average entropy profile**: $\overline{H}_k = R_k \log_2 q$. -/
theorem avgEntropyProfile_linearSource (k : ℕ) :
    avgEntropyProfile (linearSourceRV G) (linearSourceMeasure 𝔽 d) k =
      avgRankProfile (fun i ↦ rowSpaceSubspace (G i)) k * Real.logb 2 (Fintype.card 𝔽) := by
  rw [avgEntropyProfile_eq, avgRankProfile_eq]
  simp_rw [subsetEntropyBase2_linearSource, subspaceRank_eq, ← Finset.sum_mul, mul_assoc]
/-- **Linear-source graded entropy defect**: $A_k^H = A_k \log_2 q$ for $2 \le k \le n$. -/
theorem entropyGradedDefect_linearSource {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    entropyGradedDefect (linearSourceRV G) (linearSourceMeasure 𝔽 d) k =
      gradedDefect (fun i ↦ rowSpaceSubspace (G i)) k * Real.logb 2 (Fintype.card 𝔽) := by
  rw [entropyGradedDefect_eq, gradedDefect_eq_avgRankProfile _ hk2 hkn,
    avgEntropyProfile_linearSource, avgEntropyProfile_linearSource,
    avgEntropyProfile_linearSource]; ring
/-- **Linear-source entropy defect gap**: $B_k^H = B_k \log_2 q$ ($2 \le k$, $k + 1 \le n$). -/
theorem entropyDefectGap_linearSource {k : ℕ} (hk2 : 2 ≤ k) (hkn : k + 1 ≤ n) :
    entropyDefectGap (linearSourceRV G) (linearSourceMeasure 𝔽 d) k =
      defectGap (fun i ↦ rowSpaceSubspace (G i)) k * Real.logb 2 (Fintype.card 𝔽) := by
  rw [entropyDefectGap_eq, defectGap_eq, entropyGradedDefect_linearSource G (by omega) hkn,
    entropyGradedDefect_linearSource G hk2 (by omega)]; ring
end FiniteFieldSource

/-- Concrete $1 \times 2$ generator matrices over $\mathbb{F}_2$ for `threeLines (ZMod 2)`. -/
def threeLinesGenerator (i : Fin 3) : Matrix (Fin 1) (Fin 2) (ZMod 2) :=
  if i = 0 then Matrix.of fun _ ↦ Pi.single 0 1
  else if i = 1 then Matrix.of fun _ ↦ Pi.single 1 1
  else Matrix.of fun _ ↦ Pi.single 0 1 + Pi.single 1 1
theorem threeLinesGenerator_def : threeLinesGenerator = fun i : Fin 3 ↦
    if i = 0 then Matrix.of fun _ ↦ Pi.single 0 1 else if i = 1 then Matrix.of fun _ ↦
      Pi.single 1 1 else Matrix.of fun _ ↦ Pi.single 0 1 + Pi.single 1 1 := by rfl
@[simp, grind =] theorem rowSpaceSubspace_threeLinesGenerator (i : Fin 3) :
    rowSpaceSubspace (threeLinesGenerator i) = threeLines (ZMod 2) i := by
  rcases i with ⟨_ | _ | _ | k, hk⟩
  · change rowSpaceSubspace (threeLinesGenerator 0) = threeLines (ZMod 2) 0
    rw [rowSpaceSubspace_eq, threeLines_zero]; exact congrArg _ Set.range_const
  · change rowSpaceSubspace (threeLinesGenerator 1) = threeLines (ZMod 2) 1
    rw [rowSpaceSubspace_eq, threeLines_one]; exact congrArg _ Set.range_const
  · change rowSpaceSubspace (threeLinesGenerator 2) = threeLines (ZMod 2) 2
    rw [rowSpaceSubspace_eq, threeLines_two]; exact congrArg _ Set.range_const
  · omega
/-- Non-vacuity and concrete binary linear-source evaluation on `threeLinesGenerator` over
`ZMod 2`: $A_2^H = 0$, $A_3^H = 1$, and $B_2^H = 1$. -/
theorem entropyDefect_threeLinesGenerator_zmod2 :
    entropyGradedDefect (linearSourceRV threeLinesGenerator)
        (linearSourceMeasure (ZMod 2) 2) 2 = 0 ∧
      entropyGradedDefect (linearSourceRV threeLinesGenerator)
        (linearSourceMeasure (ZMod 2) 2) 3 = 1 ∧
      entropyDefectGap (linearSourceRV threeLinesGenerator)
        (linearSourceMeasure (ZMod 2) 2) 2 = 1 := by
  have hlog : Real.logb 2 (Fintype.card (ZMod 2)) = 1 := by
    rw [show (Fintype.card (ZMod 2) : ℝ) = 2 by norm_num [ZMod.card 2],
      Real.logb_self_eq_one one_lt_two]
  have himg : ∀ S : Finset (Fin 3), ((Finset.univ : Finset (Fin 2 → ZMod 2)).image
      (linearSourceMap threeLinesGenerator S)).card = 2 ^ min S.card 2 := by decide
  let V := fun j : Fin 3 ↦ rowSpaceSubspace (threeLinesGenerator j)
  have hS (S : Finset (Fin 3)) : Module.finrank (ZMod 2) ↥(subspaceSum V S) = min S.card 2 :=
    Nat.pow_right_injective (by decide : 2 ≤ 2) <| by
      classical
      let R := LinearMap.range (linearSourceMap threeLinesGenerator S)
      have hcard : Fintype.card ↥R = 2 ^ Module.finrank (ZMod 2) ↥R := by
        rw [Fintype.card_congr (Module.finBasis (ZMod 2) ↥R).equivFun.toEquiv, Fintype.card_fun,
          Fintype.card_fin, ZMod.card 2]
      change 2 ^ Module.finrank (ZMod 2) ↥(subspaceSum V S) = 2 ^ min S.card 2
      rw [← subspaceRank_eq, ← finrank_range_linearSourceMap, ← hcard, ← himg S,
        ← Set.toFinset_range, Set.toFinset_card]; rfl
  have hR {k : ℕ} (hkn : k ≤ 3) : avgRankProfile V k = ((min k 2 : ℕ) : ℝ) := by
    rw [avgRankProfile_eq, show (∑ S ∈ (Finset.univ : Finset (Fin 3)).powersetCard k,
        (Module.finrank (ZMod 2) ↥(subspaceSum V S) : ℝ)) =
        ∑ _S ∈ (Finset.univ : Finset (Fin 3)).powersetCard k, ((min k 2 : ℕ) : ℝ) from
      Finset.sum_congr rfl fun S hmem ↦ by rw [hS S, (Finset.mem_powersetCard.mp hmem).2],
      Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne')]
  have hAk {k : ℕ} (hk2 : 2 ≤ k) (hk3 : k ≤ 3) : entropyGradedDefect
      (linearSourceRV threeLinesGenerator) (linearSourceMeasure (ZMod 2) 2) k =
      1 + ((min (k - 1) 2 : ℕ) : ℝ) - ((min k 2 : ℕ) : ℝ) := by
    rw [entropyGradedDefect_linearSource threeLinesGenerator hk2 hk3, hlog, mul_one,
      gradedDefect_eq_avgRankProfile V hk2 hk3, hR (by omega), hR (by omega), hR hk3]; norm_num
  have hA2 := hAk le_rfl (by omega); have hA3 := hAk (by omega) le_rfl; norm_num at hA2 hA3
  exact ⟨hA2, hA3, by rw [entropyDefectGap_eq, hA3, hA2]; norm_num⟩
end LinearSource
end Papers.arxiv_2610_06739
