module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ohad Sheelo, Tal Golan, Ari Pakman,
   "Gaussian BROJA Partial Information Decomposition in Closed Form", arXiv:2610.13464 (v1),
   https://arxiv.org/abs/2610.13464. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.InformationTheory.KullbackLeibler.ChainRule
public import TauCeti.Probability.Independence.Conditional

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import TauCeti.Probability.Independence.CondExp

/-!
# BROJA Partial Information Decomposition Definitions and Markov Data Processing

This module formalizes the bivariate partial information decomposition (PID) framework of
Bertschinger, Rauh, Olbrich, Jost, and Ay (BROJA), compatible couplings, union/unique/redundant/
synergistic information quantities, and the Markov-chain conditional data-processing inequality:

1. **Base-$b$ mutual and conditional mutual information**: `EReal`-valued mutual information
   `mutualInfoBase` and conditional mutual information `condMutualInfoBase`, avoiding `ℝ≥0∞`
   subtraction truncation and `sInf ∅ = 0` defaults, together with nonnegativity, symmetry,
   data processing, and pushforward invariance.
2. **BROJA compatible couplings and PID components**: the feasible coupling sets
   `compatibleCouplings` and `compatibleGaussianCouplings`, the BROJA union, unique, redundant,
   and synergistic information quantities (`brojaUnionInfo`, `brojaUniqueInfoX`,
   `brojaUniqueInfoY`, `brojaRedundancy`, `brojaSynergy`), the infimum-translation identity
   relating unique and union information, symmetry of redundancy, and the additive PID identities.
3. **Markov chains and data processing**: conditional independence for deterministic functions and
   independent noise perturbations (`condIndepFun_of_comp`, `condIndepFun_of_indepFun_prod`),
   and the conditional data-processing inequality `mutualInfoBase_le_of_condIndepFun`.

## Main declarations

* `mutualInfoBase`, `mutualInfoBase_def`, `mutualInfoBase_nonneg`, `mutualInfoBase_comm`,
  `mutualInfoBase_comp_le`, `mutualInfoBase_map_fst_snd_eq`, `condMutualInfoBase`,
  `condMutualInfoBase_def`.
* `compatibleCouplings`, `compatibleCouplings_mem_iff`,
  `isProbabilityMeasure_of_mem_compatibleCouplings`,
  `condMutualInfoBase_eq_sub_of_mem_compatibleCouplings`, `compatibleGaussianCouplings`,
  `compatibleGaussianCouplings_mem_iff`, `compatibleGaussianCouplings_subset`.
* `brojaUnionInfo`, `brojaUnionInfo_def`, `brojaUniqueInfoX`, `brojaUniqueInfoX_def`,
  `brojaUniqueInfoY`, `brojaUniqueInfoY_def`, `brojaRedundancy`, `brojaRedundancy_def`,
  `brojaSynergy`, `brojaSynergy_def`, `brojaUniqueInfoX_eq_brojaUnionInfo_sub`,
  `brojaUniqueInfoY_eq_brojaUnionInfo_sub`, `brojaUnionInfo_le_of_mem`,
  `brojaUnionInfo_le_inf_gaussianCouplings`, `brojaUnionInfo_comm`, `brojaRedundancy_symm`,
  `brojaRedundancy_add_brojaUniqueInfoX`, `brojaRedundancy_add_brojaUniqueInfoY`,
  `brojaUnionInfo_eq_sum`, `brojaUnionInfo_add_brojaSynergy`, `mutualInfo_eq_brojaPid_sum`.
* `condIndepFun_of_comp`, `condIndepFun_of_indepFun_prod`, `mutualInfoBase_le_of_condIndepFun`.

## Source correspondence

Formalizes Section 2 (`sec:background`, Equations (1)–(10), Definitions `def:compatible-couplings`
and `def:broja-info`, and `eq:ui-union-relation`) and Appendix A (`eq:data-processing`,
Equation (85)) of Ohad Sheelo, Tal Golan, and Ari Pakman, "Gaussian BROJA Partial Information
Decomposition in Closed Form" (`arXiv:2610.13464v1`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2610_13464

/-! ### 1. Base-b Mutual and Conditional Mutual Information -/

section BaseMutualInfo

/-- Base-`b` mutual information `I_b(X; Y)` of two random variables under a measure `P`, valued in
`EReal` so that differences in conditional mutual information avoid truncated subtraction. -/
noncomputable def mutualInfoBase (b : ℝ) {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] (X : Ω → α) (Y : Ω → β) (P : Measure Ω) : EReal :=
  (((Real.log b)⁻¹ : ℝ) : EReal) * (InformationTheory.mutualInfoRV X Y P : EReal)

/-- Definitional unfolding of `mutualInfoBase`. -/
theorem mutualInfoBase_def (b : ℝ) {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    mutualInfoBase b X Y P =
      (((Real.log b)⁻¹ : ℝ) : EReal) * (InformationTheory.mutualInfoRV X Y P : EReal) := by
  rfl

/-- Base-`b` mutual information is nonnegative for every base `b > 1`. -/
theorem mutualInfoBase_nonneg {b : ℝ} (hb : 1 < b) {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    0 ≤ mutualInfoBase b X Y P :=
  mul_nonneg (EReal.coe_nonneg.mpr (inv_nonneg.mpr (Real.log_pos hb).le))
    (EReal.coe_ennreal_nonneg _)

/-- Base-`b` mutual information is symmetric in the two random variables. -/
@[grind =]
theorem mutualInfoBase_comm (b : ℝ) {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    mutualInfoBase b X Y P = mutualInfoBase b Y X P := by
  rw [mutualInfoBase_def, mutualInfoBase_def, InformationTheory.mutualInfoRV_comm hX hY]

/-- Two-sided data processing inequality for base-`b` mutual information when `b > 1`. -/
theorem mutualInfoBase_comp_le {b : ℝ} (hb : 1 < b) {Ω α β γ δ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    {f : α → γ} {g : β → δ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hf : Measurable f) (hg : Measurable g) :
    mutualInfoBase b (f ∘ X) (g ∘ Y) P ≤ mutualInfoBase b X Y P := by
  rw [mutualInfoBase_def, mutualInfoBase_def]
  exact mul_le_mul_of_nonneg_left
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (InformationTheory.mutualInfoRV_comp_le hX hY hf hg))
    (EReal.coe_nonneg.mpr (inv_nonneg.mpr (Real.log_pos hb).le))

/-- Pushing forward to the joint law of `(X, Y)` preserves base-`b` mutual information. -/
theorem mutualInfoBase_map_fst_snd_eq (b : ℝ) {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    mutualInfoBase b Prod.fst Prod.snd (P.map fun ω ↦ (X ω, Y ω)) =
      mutualInfoBase b X Y P := by
  rw [mutualInfoBase_def, mutualInfoBase_def, InformationTheory.mutualInfoRV_def,
    InformationTheory.mutualInfoRV_def]
  have hid : (fun q : α × β ↦ (q.1, q.2)) = id := rfl
  rw [hid, Measure.map_id]

/-- Base-`b` conditional mutual information `I_b(X; Y | Z) = I_b(X; (Y, Z)) - I_b(X; Z)` in
`EReal`. -/
noncomputable def condMutualInfoBase (b : ℝ) {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) : EReal :=
  mutualInfoBase b X (fun ω ↦ (Y ω, Z ω)) P - mutualInfoBase b X Z P

/-- Definitional unfolding of `condMutualInfoBase`. -/
theorem condMutualInfoBase_def (b : ℝ) {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω) :
    condMutualInfoBase b X Y Z P =
      mutualInfoBase b X (fun ω ↦ (Y ω, Z ω)) P - mutualInfoBase b X Z P := by
  rfl

end BaseMutualInfo

/-! ### 2. BROJA Compatible Couplings and PID Components -/

section BrojaDefinitions

/-- The set `Δ(P)` of joint distributions `Q` on `(M, X, Y)` compatible with the prescribed
target–source marginals `P_MX` and `P_MY`. -/
def compatibleCouplings {αM αX αY : Type*}
    [MeasurableSpace αM] [MeasurableSpace αX] [MeasurableSpace αY]
    (P_MX : Measure (αM × αX)) (P_MY : Measure (αM × αY)) :
    Set (Measure (αM × αX × αY)) :=
  { Q | Q.map (fun q ↦ (q.1, q.2.1)) = P_MX ∧ Q.map (fun q ↦ (q.1, q.2.2)) = P_MY }

/-- Membership characterization for `compatibleCouplings`. -/
@[simp, grind =]
theorem compatibleCouplings_mem_iff {αM αX αY : Type*}
    [MeasurableSpace αM] [MeasurableSpace αX] [MeasurableSpace αY]
    (P_MX : Measure (αM × αX)) (P_MY : Measure (αM × αY))
    (Q : Measure (αM × αX × αY)) :
    Q ∈ compatibleCouplings P_MX P_MY ↔
      Q.map (fun q ↦ (q.1, q.2.1)) = P_MX ∧ Q.map (fun q ↦ (q.1, q.2.2)) = P_MY :=
  Iff.rfl

/-- Every compatible coupling of probability marginals is itself a probability measure. -/
theorem isProbabilityMeasure_of_mem_compatibleCouplings {αM αX αY : Type*}
    [MeasurableSpace αM] [MeasurableSpace αX] [MeasurableSpace αY]
    {P_MX : Measure (αM × αX)} {P_MY : Measure (αM × αY)} [IsProbabilityMeasure P_MX]
    {Q : Measure (αM × αX × αY)} (hQ : Q ∈ compatibleCouplings P_MX P_MY) :
    IsProbabilityMeasure Q := by
  refine ⟨?_⟩
  have hmeas : Measurable (fun q : αM × αX × αY ↦ (q.1, q.2.1)) := by fun_prop
  rw [← Set.preimage_univ (f := fun q : αM × αX × αY ↦ (q.1, q.2.1)),
    ← Measure.map_apply hmeas MeasurableSet.univ, hQ.1, measure_univ]

/-- For every compatible coupling `Q ∈ Δ(P)`, `I_Q(M; X | Y) = I_Q(M; X, Y) - I(M; Y)`
(`eq:conditional-mutual-info`). -/
theorem condMutualInfoBase_eq_sub_of_mem_compatibleCouplings {αM αX αY : Type*}
    [MeasurableSpace αM] [MeasurableSpace αX] [MeasurableSpace αY]
    {P_MX : Measure (αM × αX)} {P_MY : Measure (αM × αY)}
    {Q : Measure (αM × αX × αY)} (hQ : Q ∈ compatibleCouplings P_MX P_MY) :
    condMutualInfoBase 2 Prod.fst (fun q ↦ q.2.1) (fun q ↦ q.2.2) Q =
      mutualInfoBase 2 Prod.fst Prod.snd Q - mutualInfoBase 2 Prod.fst Prod.snd P_MY := by
  rw [condMutualInfoBase_def]
  have h2 : mutualInfoBase 2 Prod.fst (fun q : αM × αX × αY ↦ q.2.2) Q =
      mutualInfoBase 2 Prod.fst Prod.snd P_MY := by
    rw [← hQ.2, ← mutualInfoBase_map_fst_snd_eq 2 Prod.fst (fun q : αM × αX × αY ↦ q.2.2) Q]
  change mutualInfoBase 2 Prod.fst Prod.snd Q -
      mutualInfoBase 2 Prod.fst (fun q : αM × αX × αY ↦ q.2.2) Q = _
  rw [h2]

/-- The set `Δ_G(P)` of compatible couplings `(M, X, Y)` whose joint law is Gaussian. -/
def compatibleGaussianCouplings {ιM ιX ιY : Type*}
    [Fintype ιM] [Fintype ιX] [Fintype ιY]
    (P_MX : Measure (EuclideanSpace ℝ ιM × EuclideanSpace ℝ ιX))
    (P_MY : Measure (EuclideanSpace ℝ ιM × EuclideanSpace ℝ ιY)) :
    Set (Measure (EuclideanSpace ℝ ιM × EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY)) :=
  { Q ∈ compatibleCouplings P_MX P_MY |
    IsGaussian (Q.map (EuclideanSpace.sumEquivProd.symm ∘
      fun q ↦ (q.1, EuclideanSpace.sumEquivProd.symm q.2))) }

/-- Membership characterization for `compatibleGaussianCouplings`. -/
@[simp, grind =]
theorem compatibleGaussianCouplings_mem_iff {ιM ιX ιY : Type*}
    [Fintype ιM] [Fintype ιX] [Fintype ιY]
    (P_MX : Measure (EuclideanSpace ℝ ιM × EuclideanSpace ℝ ιX))
    (P_MY : Measure (EuclideanSpace ℝ ιM × EuclideanSpace ℝ ιY))
    (Q : Measure (EuclideanSpace ℝ ιM × EuclideanSpace ℝ ιX × EuclideanSpace ℝ ιY)) :
    Q ∈ compatibleGaussianCouplings P_MX P_MY ↔
      Q ∈ compatibleCouplings P_MX P_MY ∧
        IsGaussian (Q.map (EuclideanSpace.sumEquivProd.symm ∘
          fun q ↦ (q.1, EuclideanSpace.sumEquivProd.symm q.2))) :=
  Iff.rfl

/-- Every compatible Gaussian coupling is a compatible coupling (`Δ_G(P) ⊆ Δ(P)`). -/
theorem compatibleGaussianCouplings_subset {ιM ιX ιY : Type*}
    [Fintype ιM] [Fintype ιX] [Fintype ιY]
    (P_MX : Measure (EuclideanSpace ℝ ιM × EuclideanSpace ℝ ιX))
    (P_MY : Measure (EuclideanSpace ℝ ιM × EuclideanSpace ℝ ιY)) :
    compatibleGaussianCouplings P_MX P_MY ⊆ compatibleCouplings P_MX P_MY :=
  fun _ hQ ↦ hQ.1

/-- BROJA union information `I_∪^{BROJA}(M; X, Y) = inf_{Q ∈ Δ(P)} I_Q(M; X, Y)` in bits. -/
noncomputable def brojaUnionInfo {αM αX αY : Type*}
    [MeasurableSpace αM] [MeasurableSpace αX] [MeasurableSpace αY]
    (P_MX : Measure (αM × αX)) (P_MY : Measure (αM × αY)) : EReal :=
  ⨅ Q ∈ compatibleCouplings P_MX P_MY, mutualInfoBase 2 Prod.fst Prod.snd Q

/-- Definitional unfolding of `brojaUnionInfo`. -/
theorem brojaUnionInfo_def {αM αX αY : Type*}
    [MeasurableSpace αM] [MeasurableSpace αX] [MeasurableSpace αY]
    (P_MX : Measure (αM × αX)) (P_MY : Measure (αM × αY)) :
    brojaUnionInfo P_MX P_MY =
      ⨅ Q ∈ compatibleCouplings P_MX P_MY, mutualInfoBase 2 Prod.fst Prod.snd Q := by
  rfl

/-- BROJA unique information carried by `X` relative to `Y` in bits. -/
noncomputable def brojaUniqueInfoX {αM αX αY : Type*}
    [MeasurableSpace αM] [MeasurableSpace αX] [MeasurableSpace αY]
    (P_MX : Measure (αM × αX)) (P_MY : Measure (αM × αY)) : EReal :=
  ⨅ Q ∈ compatibleCouplings P_MX P_MY,
    condMutualInfoBase 2 Prod.fst (fun q ↦ q.2.1) (fun q ↦ q.2.2) Q

/-- Definitional unfolding of `brojaUniqueInfoX`. -/
theorem brojaUniqueInfoX_def {αM αX αY : Type*}
    [MeasurableSpace αM] [MeasurableSpace αX] [MeasurableSpace αY]
    (P_MX : Measure (αM × αX)) (P_MY : Measure (αM × αY)) :
    brojaUniqueInfoX P_MX P_MY =
      ⨅ Q ∈ compatibleCouplings P_MX P_MY,
        condMutualInfoBase 2 Prod.fst (fun q ↦ q.2.1) (fun q ↦ q.2.2) Q := by
  rfl

/-- BROJA unique information carried by `Y` relative to `X` in bits. -/
noncomputable def brojaUniqueInfoY {αM αX αY : Type*}
    [MeasurableSpace αM] [MeasurableSpace αX] [MeasurableSpace αY]
    (P_MX : Measure (αM × αX)) (P_MY : Measure (αM × αY)) : EReal :=
  ⨅ Q ∈ compatibleCouplings P_MX P_MY,
    condMutualInfoBase 2 Prod.fst (fun q ↦ q.2.2) (fun q ↦ q.2.1) Q

/-- Definitional unfolding of `brojaUniqueInfoY`. -/
theorem brojaUniqueInfoY_def {αM αX αY : Type*}
    [MeasurableSpace αM] [MeasurableSpace αX] [MeasurableSpace αY]
    (P_MX : Measure (αM × αX)) (P_MY : Measure (αM × αY)) :
    brojaUniqueInfoY P_MX P_MY =
      ⨅ Q ∈ compatibleCouplings P_MX P_MY,
        condMutualInfoBase 2 Prod.fst (fun q ↦ q.2.2) (fun q ↦ q.2.1) Q := by
  rfl

/-- BROJA redundant information `RI^{BROJA} = I(M; X) - UI_X^{BROJA}` in bits. -/
noncomputable def brojaRedundancy {αM αX αY : Type*}
    [MeasurableSpace αM] [MeasurableSpace αX] [MeasurableSpace αY]
    (P_MX : Measure (αM × αX)) (P_MY : Measure (αM × αY)) : EReal :=
  mutualInfoBase 2 Prod.fst Prod.snd P_MX - brojaUniqueInfoX P_MX P_MY

/-- Definitional unfolding of `brojaRedundancy`. -/
theorem brojaRedundancy_def {αM αX αY : Type*}
    [MeasurableSpace αM] [MeasurableSpace αX] [MeasurableSpace αY]
    (P_MX : Measure (αM × αX)) (P_MY : Measure (αM × αY)) :
    brojaRedundancy P_MX P_MY =
      mutualInfoBase 2 Prod.fst Prod.snd P_MX - brojaUniqueInfoX P_MX P_MY := by
  rfl

/-- BROJA synergistic information `SI^{BROJA} = I(M; X, Y) - I_∪^{BROJA}(M; X, Y)` in bits. -/
noncomputable def brojaSynergy {αM αX αY : Type*}
    [MeasurableSpace αM] [MeasurableSpace αX] [MeasurableSpace αY]
    (P_MXY : Measure (αM × αX × αY)) : EReal :=
  mutualInfoBase 2 Prod.fst Prod.snd P_MXY -
    brojaUnionInfo (P_MXY.map fun q ↦ (q.1, q.2.1)) (P_MXY.map fun q ↦ (q.1, q.2.2))

/-- Definitional unfolding of `brojaSynergy`. -/
theorem brojaSynergy_def {αM αX αY : Type*}
    [MeasurableSpace αM] [MeasurableSpace αX] [MeasurableSpace αY]
    (P_MXY : Measure (αM × αX × αY)) :
    brojaSynergy P_MXY =
      mutualInfoBase 2 Prod.fst Prod.snd P_MXY -
        brojaUnionInfo (P_MXY.map fun q ↦ (q.1, q.2.1)) (P_MXY.map fun q ↦ (q.1, q.2.2)) := by
  rfl

private def erealSubRealOrderIso (r : ℝ) : EReal ≃o EReal where
  toFun x := x - (r : EReal)
  invFun x := x + (r : EReal)
  left_inv x := by cases x <;> simp [← EReal.coe_sub, ← EReal.coe_add]
  right_inv x := by cases x <;> simp [← EReal.coe_add, ← EReal.coe_sub]
  map_rel_iff' {x y} := by cases x <;> cases y <;> simp [← EReal.coe_sub]

private lemma ereal_coe_toReal_of_nonneg {x : EReal} (hx0 : 0 ≤ x) (hxtop : x ≠ ⊤) :
    ((x.toReal : ℝ) : EReal) = x :=
  EReal.coe_toReal hxtop (fun h ↦ absurd (h ▸ hx0) (by decide))

private lemma iInf_compatibleCouplings_sub {αM αX αY : Type*}
    [MeasurableSpace αM] [MeasurableSpace αX] [MeasurableSpace αY]
    (P_MX : Measure (αM × αX)) (P_MY : Measure (αM × αY)) (r : ℝ) :
    brojaUnionInfo P_MX P_MY - ((r : ℝ) : EReal) =
      ⨅ Q ∈ compatibleCouplings P_MX P_MY,
        (mutualInfoBase 2 Prod.fst Prod.snd Q - ((r : ℝ) : EReal)) := by
  rw [brojaUnionInfo_def]
  change (erealSubRealOrderIso r) (⨅ Q, ⨅ (_ : Q ∈ compatibleCouplings P_MX P_MY), _) = _
  simp_rw [OrderIso.map_iInf]
  rfl

private lemma mutualInfoRV_fst_swap_snd_eq {αM αX αY : Type*}
    [MeasurableSpace αM] [MeasurableSpace αX] [MeasurableSpace αY]
    (Q : Measure (αM × αX × αY)) [IsProbabilityMeasure Q] :
    InformationTheory.mutualInfoRV Prod.fst (fun q : αM × αX × αY ↦ (q.2.2, q.2.1)) Q =
      InformationTheory.mutualInfoRV Prod.fst Prod.snd Q := by
  have hswap1 : (fun q : αM × αX × αY ↦ (q.2.2, q.2.1)) = Prod.swap ∘ Prod.snd := rfl
  have hswap2 : Prod.snd = Prod.swap ∘ (fun q : αM × αX × αY ↦ (q.2.2, q.2.1)) := by
    ext q <;> rfl
  refine le_antisymm ?_ ?_
  · rw [hswap1]
    exact InformationTheory.mutualInfoRV_comp_le measurable_fst.aemeasurable
      measurable_snd.aemeasurable measurable_id measurable_swap
  · conv_lhs => rw [hswap2]
    exact InformationTheory.mutualInfoRV_comp_le measurable_fst.aemeasurable
      ((measurable_snd.comp measurable_snd).prodMk
        (measurable_fst.comp measurable_snd)).aemeasurable
      measurable_id measurable_swap

/-- Relating `brojaUniqueInfoX` and `brojaUnionInfo`: when `I(M; Y) < ∞`,
`UI_X^{BROJA} = I_∪^{BROJA}(M; X, Y) - I(M; Y)` (`eq:ui-union-relation`). -/
theorem brojaUniqueInfoX_eq_brojaUnionInfo_sub {αM αX αY : Type*}
    [MeasurableSpace αM] [MeasurableSpace αX] [MeasurableSpace αY]
    (P_MX : Measure (αM × αX)) (P_MY : Measure (αM × αY))
    (hfin : mutualInfoBase 2 Prod.fst Prod.snd P_MY ≠ ⊤) :
    brojaUniqueInfoX P_MX P_MY =
      brojaUnionInfo P_MX P_MY - mutualInfoBase 2 Prod.fst Prod.snd P_MY := by
  set r : ℝ := (mutualInfoBase 2 Prod.fst Prod.snd P_MY).toReal
  have hr : ((r : ℝ) : EReal) = mutualInfoBase 2 Prod.fst Prod.snd P_MY :=
    ereal_coe_toReal_of_nonneg (mutualInfoBase_nonneg one_lt_two _ _ _) hfin
  rw [← hr, iInf_compatibleCouplings_sub, brojaUniqueInfoX_def]
  refine iInf_congr fun Q ↦ iInf_congr fun hQ ↦ ?_
  rw [condMutualInfoBase_eq_sub_of_mem_compatibleCouplings hQ, hr]

/-- Relating `brojaUniqueInfoY` and `brojaUnionInfo`: when `I(M; X) < ∞`,
`UI_Y^{BROJA} = I_∪^{BROJA}(M; X, Y) - I(M; X)`. -/
theorem brojaUniqueInfoY_eq_brojaUnionInfo_sub {αM αX αY : Type*}
    [MeasurableSpace αM] [MeasurableSpace αX] [MeasurableSpace αY]
    (P_MX : Measure (αM × αX)) (P_MY : Measure (αM × αY))
    [IsProbabilityMeasure P_MX]
    (hfin : mutualInfoBase 2 Prod.fst Prod.snd P_MX ≠ ⊤) :
    brojaUniqueInfoY P_MX P_MY =
      brojaUnionInfo P_MX P_MY - mutualInfoBase 2 Prod.fst Prod.snd P_MX := by
  set r : ℝ := (mutualInfoBase 2 Prod.fst Prod.snd P_MX).toReal
  have hr : ((r : ℝ) : EReal) = mutualInfoBase 2 Prod.fst Prod.snd P_MX :=
    ereal_coe_toReal_of_nonneg (mutualInfoBase_nonneg one_lt_two _ _ _) hfin
  rw [← hr, iInf_compatibleCouplings_sub, brojaUniqueInfoY_def]
  refine iInf_congr fun Q ↦ iInf_congr fun hQ ↦ ?_
  have hprobQ : IsProbabilityMeasure Q := isProbabilityMeasure_of_mem_compatibleCouplings hQ
  rw [condMutualInfoBase_def, hr, mutualInfoBase_def, mutualInfoBase_def,
    mutualInfoRV_fst_swap_snd_eq Q]
  have h1 : mutualInfoBase 2 Prod.fst (fun q : αM × αX × αY ↦ q.2.1) Q =
      mutualInfoBase 2 Prod.fst Prod.snd P_MX := by
    rw [← hQ.1, ← mutualInfoBase_map_fst_snd_eq 2 Prod.fst (fun q : αM × αX × αY ↦ q.2.1) Q]
  change mutualInfoBase 2 Prod.fst Prod.snd Q -
      mutualInfoBase 2 Prod.fst (fun q : αM × αX × αY ↦ q.2.1) Q = _
  rw [h1]

/-- Every compatible coupling provides an upper bound on `brojaUnionInfo`. -/
theorem brojaUnionInfo_le_of_mem {αM αX αY : Type*}
    [MeasurableSpace αM] [MeasurableSpace αX] [MeasurableSpace αY]
    {P_MX : Measure (αM × αX)} {P_MY : Measure (αM × αY)}
    {Q : Measure (αM × αX × αY)} (hQ : Q ∈ compatibleCouplings P_MX P_MY) :
    brojaUnionInfo P_MX P_MY ≤ mutualInfoBase 2 Prod.fst Prod.snd Q :=
  biInf_le (fun Q ↦ mutualInfoBase 2 Prod.fst Prod.snd Q) hQ

/-- Unrestricted BROJA union information is bounded above by the infimum over compatible Gaussian
couplings. -/
theorem brojaUnionInfo_le_inf_gaussianCouplings {ιM ιX ιY : Type*}
    [Fintype ιM] [Fintype ιX] [Fintype ιY]
    (P_MX : Measure (EuclideanSpace ℝ ιM × EuclideanSpace ℝ ιX))
    (P_MY : Measure (EuclideanSpace ℝ ιM × EuclideanSpace ℝ ιY)) :
    brojaUnionInfo P_MX P_MY ≤
      ⨅ Q ∈ compatibleGaussianCouplings P_MX P_MY, mutualInfoBase 2 Prod.fst Prod.snd Q :=
  le_iInf₂ fun _ hQ ↦ brojaUnionInfo_le_of_mem (compatibleGaussianCouplings_subset P_MX P_MY hQ)

private lemma brojaUnionInfo_le_comm {αM αX αY : Type*}
    [MeasurableSpace αM] [MeasurableSpace αX] [MeasurableSpace αY]
    (P_MX : Measure (αM × αX)) (P_MY : Measure (αM × αY)) [IsProbabilityMeasure P_MX] :
    brojaUnionInfo P_MY P_MX ≤ brojaUnionInfo P_MX P_MY := by
  refine le_iInf₂ fun Q hQ ↦ ?_
  have hprobQ : IsProbabilityMeasure Q := isProbabilityMeasure_of_mem_compatibleCouplings hQ
  let f : αM × αX × αY → αM × αY × αX := fun q ↦ (q.1, q.2.2, q.2.1)
  have hf : Measurable f := by fun_prop
  have hQf : Q.map f ∈ compatibleCouplings P_MY P_MX := by
    rw [compatibleCouplings_mem_iff]
    exact ⟨by rw [Measure.map_map (by fun_prop) hf]; exact hQ.2,
      by rw [Measure.map_map (by fun_prop) hf]; exact hQ.1⟩
  refine (brojaUnionInfo_le_of_mem hQf).trans_eq ?_
  rw [mutualInfoBase_def, mutualInfoBase_def, InformationTheory.mutualInfoRV_def,
    InformationTheory.mutualInfoRV_def, Measure.map_map (by fun_prop) hf]
  have hcomp : ((fun q : αM × αY × αX ↦ (q.1, q.2)) ∘ f) =
      fun q : αM × αX × αY ↦ (q.1, (q.2.2, q.2.1)) := rfl
  have hmi1 : InformationTheory.mutualInfo
      (Q.map fun q : αM × αX × αY ↦ (q.1, (q.2.2, q.2.1))) =
      InformationTheory.mutualInfoRV Prod.fst (fun q : αM × αX × αY ↦ (q.2.2, q.2.1)) Q :=
    (InformationTheory.mutualInfoRV_def Prod.fst (fun q : αM × αX × αY ↦ (q.2.2, q.2.1)) Q).symm
  have hmi2 : InformationTheory.mutualInfo
      (Q.map fun q : αM × αX × αY ↦ (q.1, q.2)) =
      InformationTheory.mutualInfoRV Prod.fst Prod.snd Q :=
    (InformationTheory.mutualInfoRV_def Prod.fst Prod.snd Q).symm
  rw [hcomp, hmi1, hmi2, mutualInfoRV_fst_swap_snd_eq Q]

/-- Symmetry of BROJA union information under swapping the two sources `X` and `Y`. -/
theorem brojaUnionInfo_comm {αM αX αY : Type*}
    [MeasurableSpace αM] [MeasurableSpace αX] [MeasurableSpace αY]
    (P_MX : Measure (αM × αX)) (P_MY : Measure (αM × αY))
    [IsProbabilityMeasure P_MX] [IsProbabilityMeasure P_MY] :
    brojaUnionInfo P_MX P_MY = brojaUnionInfo P_MY P_MX :=
  le_antisymm (brojaUnionInfo_le_comm P_MY P_MX) (brojaUnionInfo_le_comm P_MX P_MY)

/-- Symmetry of BROJA redundant information when `I(M; X) < ∞` and `I(M; Y) < ∞`. -/
theorem brojaRedundancy_symm {αM αX αY : Type*}
    [MeasurableSpace αM] [MeasurableSpace αX] [MeasurableSpace αY]
    (P_MX : Measure (αM × αX)) (P_MY : Measure (αM × αY))
    [IsProbabilityMeasure P_MX] [IsProbabilityMeasure P_MY]
    (hX : mutualInfoBase 2 Prod.fst Prod.snd P_MX ≠ ⊤)
    (hY : mutualInfoBase 2 Prod.fst Prod.snd P_MY ≠ ⊤) :
    brojaRedundancy P_MX P_MY = brojaRedundancy P_MY P_MX := by
  rw [brojaRedundancy_def, brojaRedundancy_def,
    brojaUniqueInfoX_eq_brojaUnionInfo_sub P_MX P_MY hY,
    brojaUniqueInfoX_eq_brojaUnionInfo_sub P_MY P_MX hX,
    brojaUnionInfo_comm P_MX P_MY]
  set IX := mutualInfoBase 2 Prod.fst Prod.snd P_MX
  set IY := mutualInfoBase 2 Prod.fst Prod.snd P_MY
  set IU := brojaUnionInfo P_MY P_MX
  have hIX0 : 0 ≤ IX := mutualInfoBase_nonneg one_lt_two _ _ _
  have hIY0 : 0 ≤ IY := mutualInfoBase_nonneg one_lt_two _ _ _
  have hIU0 : 0 ≤ IU := le_iInf₂ fun Q _ ↦ mutualInfoBase_nonneg one_lt_two _ _ _
  by_cases hIUtop : IU = ⊤
  · rw [hIUtop, ← ereal_coe_toReal_of_nonneg hIY0 hY, ← ereal_coe_toReal_of_nonneg hIX0 hX]
    simp
  · rw [← ereal_coe_toReal_of_nonneg hIX0 hX, ← ereal_coe_toReal_of_nonneg hIY0 hY,
      ← ereal_coe_toReal_of_nonneg hIU0 hIUtop]
    simp only [← EReal.coe_sub]
    ring_nf

private lemma brojaUniqueInfoX_nonneg {αM αX αY : Type*}
    [MeasurableSpace αM] [MeasurableSpace αX] [MeasurableSpace αY]
    (P_MX : Measure (αM × αX)) (P_MY : Measure (αM × αY))
    [IsProbabilityMeasure P_MX]
    (hY : mutualInfoBase 2 Prod.fst Prod.snd P_MY ≠ ⊤) :
    0 ≤ brojaUniqueInfoX P_MX P_MY := by
  rw [brojaUniqueInfoX_def]
  refine le_iInf₂ (α := EReal) fun Q hQ ↦ ?_
  have hprobQ : IsProbabilityMeasure Q := isProbabilityMeasure_of_mem_compatibleCouplings hQ
  have h2 : (fun q : αM × αX × αY ↦ q.2.2) = Prod.snd ∘ Prod.snd := rfl
  have hle : mutualInfoBase 2 Prod.fst (fun q : αM × αX × αY ↦ q.2.2) Q ≤
      mutualInfoBase 2 Prod.fst Prod.snd Q :=
    h2 ▸ mutualInfoBase_comp_le one_lt_two measurable_fst.aemeasurable
      measurable_snd.aemeasurable measurable_id measurable_snd
  have hQ2 : mutualInfoBase 2 Prod.fst (fun q : αM × αX × αY ↦ q.2.2) Q =
      mutualInfoBase 2 Prod.fst Prod.snd P_MY := by
    rw [← hQ.2, ← mutualInfoBase_map_fst_snd_eq 2 Prod.fst (fun q : αM × αX × αY ↦ q.2.2) Q]
  rw [hQ2] at hle
  have hIY0 : 0 ≤ mutualInfoBase 2 Prod.fst Prod.snd P_MY :=
    mutualInfoBase_nonneg one_lt_two _ _ _
  rw [← ereal_coe_toReal_of_nonneg hIY0 hY] at hle
  rw [condMutualInfoBase_eq_sub_of_mem_compatibleCouplings hQ,
    ← ereal_coe_toReal_of_nonneg hIY0 hY]
  cases hQval : mutualInfoBase 2 Prod.fst Prod.snd Q with
  | bot =>
    exfalso
    have h0 := mutualInfoBase_nonneg one_lt_two (Prod.fst : αM × αX × αY → αM) Prod.snd Q
    exact absurd (hQval ▸ h0) (by decide)
  | top => simp
  | coe q =>
    rw [hQval, EReal.coe_le_coe_iff] at hle
    rw [← EReal.coe_sub, EReal.coe_nonneg]
    linarith

/-- Marginal PID identity for `X`: `RI^{BROJA} + UI_X^{BROJA} = I(M; X)` (`eq:pid-marginals`). -/
theorem brojaRedundancy_add_brojaUniqueInfoX {αM αX αY : Type*}
    [MeasurableSpace αM] [MeasurableSpace αX] [MeasurableSpace αY]
    (P_MX : Measure (αM × αX)) (P_MY : Measure (αM × αY))
    [IsProbabilityMeasure P_MX]
    (hX : mutualInfoBase 2 Prod.fst Prod.snd P_MX ≠ ⊤)
    (hY : mutualInfoBase 2 Prod.fst Prod.snd P_MY ≠ ⊤)
    (hUX : brojaUniqueInfoX P_MX P_MY ≠ ⊤) :
    brojaRedundancy P_MX P_MY + brojaUniqueInfoX P_MX P_MY =
      mutualInfoBase 2 Prod.fst Prod.snd P_MX := by
  have hUX0 : 0 ≤ brojaUniqueInfoX P_MX P_MY := brojaUniqueInfoX_nonneg P_MX P_MY hY
  have hX0 : 0 ≤ mutualInfoBase 2 Prod.fst Prod.snd P_MX :=
    mutualInfoBase_nonneg one_lt_two _ _ _
  rw [brojaRedundancy_def, ← ereal_coe_toReal_of_nonneg hX0 hX,
    ← ereal_coe_toReal_of_nonneg hUX0 hUX, ← EReal.coe_sub, ← EReal.coe_add, sub_add_cancel]

/-- Marginal PID identity for `Y`: `RI^{BROJA} + UI_Y^{BROJA} = I(M; Y)` (`eq:pid-marginals`). -/
theorem brojaRedundancy_add_brojaUniqueInfoY {αM αX αY : Type*}
    [MeasurableSpace αM] [MeasurableSpace αX] [MeasurableSpace αY]
    (P_MX : Measure (αM × αX)) (P_MY : Measure (αM × αY))
    [IsProbabilityMeasure P_MX] [IsProbabilityMeasure P_MY]
    (hX : mutualInfoBase 2 Prod.fst Prod.snd P_MX ≠ ⊤)
    (hY : mutualInfoBase 2 Prod.fst Prod.snd P_MY ≠ ⊤)
    (hUY : brojaUniqueInfoY P_MX P_MY ≠ ⊤) :
    brojaRedundancy P_MX P_MY + brojaUniqueInfoY P_MX P_MY =
      mutualInfoBase 2 Prod.fst Prod.snd P_MY := by
  have hUY_eq : brojaUniqueInfoY P_MX P_MY = brojaUniqueInfoX P_MY P_MX := by
    rw [brojaUniqueInfoY_eq_brojaUnionInfo_sub P_MX P_MY hX,
      brojaUniqueInfoX_eq_brojaUnionInfo_sub P_MY P_MX hX,
      brojaUnionInfo_comm P_MX P_MY]
  rw [brojaRedundancy_symm P_MX P_MY hX hY, hUY_eq]
  exact brojaRedundancy_add_brojaUniqueInfoX P_MY P_MX hY hX (hUY_eq ▸ hUY)

/-- Union information decomposition: `I_∪^{BROJA}(M; X, Y) = RI^{BROJA} + UI_X^{BROJA} +
UI_Y^{BROJA}` (Equation (3)). -/
theorem brojaUnionInfo_eq_sum {αM αX αY : Type*}
    [MeasurableSpace αM] [MeasurableSpace αX] [MeasurableSpace αY]
    (P_MX : Measure (αM × αX)) (P_MY : Measure (αM × αY))
    [IsProbabilityMeasure P_MX]
    (hX : mutualInfoBase 2 Prod.fst Prod.snd P_MX ≠ ⊤)
    (hY : mutualInfoBase 2 Prod.fst Prod.snd P_MY ≠ ⊤)
    (hU : brojaUnionInfo P_MX P_MY ≠ ⊤) :
    brojaUnionInfo P_MX P_MY =
      brojaRedundancy P_MX P_MY + brojaUniqueInfoX P_MX P_MY + brojaUniqueInfoY P_MX P_MY := by
  have hUX : brojaUniqueInfoX P_MX P_MY ≠ ⊤ := by
    rw [brojaUniqueInfoX_eq_brojaUnionInfo_sub P_MX P_MY hY]
    have hY0 : 0 ≤ mutualInfoBase 2 Prod.fst Prod.snd P_MY :=
      mutualInfoBase_nonneg one_lt_two _ _ _
    have hU0 : 0 ≤ brojaUnionInfo P_MX P_MY :=
      le_iInf₂ fun Q _ ↦ mutualInfoBase_nonneg one_lt_two _ _ _
    rw [← ereal_coe_toReal_of_nonneg hU0 hU, ← ereal_coe_toReal_of_nonneg hY0 hY,
      ← EReal.coe_sub]
    exact EReal.coe_ne_top _
  rw [brojaRedundancy_add_brojaUniqueInfoX P_MX P_MY hX hY hUX,
    brojaUniqueInfoY_eq_brojaUnionInfo_sub P_MX P_MY hX]
  have hX0 : 0 ≤ mutualInfoBase 2 Prod.fst Prod.snd P_MX :=
    mutualInfoBase_nonneg one_lt_two _ _ _
  have hU0 : 0 ≤ brojaUnionInfo P_MX P_MY :=
    le_iInf₂ fun Q _ ↦ mutualInfoBase_nonneg one_lt_two _ _ _
  rw [← ereal_coe_toReal_of_nonneg hX0 hX, ← ereal_coe_toReal_of_nonneg hU0 hU,
    ← EReal.coe_sub, ← EReal.coe_add, add_sub_cancel]

/-- Full PID union–synergy identity: `I_∪^{BROJA}(M; X, Y) + SI^{BROJA} = I(M; X, Y)`
(Equation (4)). -/
theorem brojaUnionInfo_add_brojaSynergy {αM αX αY : Type*}
    [MeasurableSpace αM] [MeasurableSpace αX] [MeasurableSpace αY]
    (P_MXY : Measure (αM × αX × αY))
    (hfin : mutualInfoBase 2 Prod.fst Prod.snd P_MXY ≠ ⊤) :
    brojaUnionInfo (P_MXY.map fun q ↦ (q.1, q.2.1)) (P_MXY.map fun q ↦ (q.1, q.2.2)) +
        brojaSynergy P_MXY =
      mutualInfoBase 2 Prod.fst Prod.snd P_MXY := by
  set P_MX := P_MXY.map fun q : αM × αX × αY ↦ (q.1, q.2.1)
  set P_MY := P_MXY.map fun q : αM × αX × αY ↦ (q.1, q.2.2)
  have hle : brojaUnionInfo P_MX P_MY ≤ mutualInfoBase 2 Prod.fst Prod.snd P_MXY :=
    brojaUnionInfo_le_of_mem ⟨rfl, rfl⟩
  have hU0 : 0 ≤ brojaUnionInfo P_MX P_MY :=
    le_iInf₂ fun Q _ ↦ mutualInfoBase_nonneg one_lt_two _ _ _
  have hUtop : brojaUnionInfo P_MX P_MY ≠ ⊤ := ne_top_of_le_ne_top hfin hle
  have h0 : 0 ≤ mutualInfoBase 2 Prod.fst Prod.snd P_MXY :=
    mutualInfoBase_nonneg one_lt_two _ _ _
  rw [brojaSynergy_def, ← ereal_coe_toReal_of_nonneg h0 hfin,
    ← ereal_coe_toReal_of_nonneg hU0 hUtop, ← EReal.coe_sub, ← EReal.coe_add, add_sub_cancel]

/-- Full four-component BROJA PID decomposition (`eq:pid-decomposition`):
`I(M; X, Y) = RI^{BROJA} + UI_X^{BROJA} + UI_Y^{BROJA} + SI^{BROJA}`. -/
theorem mutualInfo_eq_brojaPid_sum {αM αX αY : Type*}
    [MeasurableSpace αM] [MeasurableSpace αX] [MeasurableSpace αY]
    (P_MXY : Measure (αM × αX × αY)) [IsProbabilityMeasure P_MXY]
    (hfin : mutualInfoBase 2 Prod.fst Prod.snd P_MXY ≠ ⊤) :
    let P_MX := P_MXY.map fun q ↦ (q.1, q.2.1)
    let P_MY := P_MXY.map fun q ↦ (q.1, q.2.2)
    mutualInfoBase 2 Prod.fst Prod.snd P_MXY =
      brojaRedundancy P_MX P_MY + brojaUniqueInfoX P_MX P_MY +
        brojaUniqueInfoY P_MX P_MY + brojaSynergy P_MXY := by
  intro P_MX P_MY
  have hprobX : IsProbabilityMeasure P_MX :=
    ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hprobY : IsProbabilityMeasure P_MY :=
    ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hX_le : mutualInfoBase 2 Prod.fst Prod.snd P_MX ≤
      mutualInfoBase 2 Prod.fst Prod.snd P_MXY := by
    rw [mutualInfoBase_map_fst_snd_eq]
    exact mutualInfoBase_comp_le one_lt_two measurable_fst.aemeasurable
      measurable_snd.aemeasurable measurable_id measurable_fst
  have hY_le : mutualInfoBase 2 Prod.fst Prod.snd P_MY ≤
      mutualInfoBase 2 Prod.fst Prod.snd P_MXY := by
    rw [mutualInfoBase_map_fst_snd_eq]
    exact mutualInfoBase_comp_le one_lt_two measurable_fst.aemeasurable
      measurable_snd.aemeasurable measurable_id measurable_snd
  have hU_le : brojaUnionInfo P_MX P_MY ≤ mutualInfoBase 2 Prod.fst Prod.snd P_MXY :=
    brojaUnionInfo_le_of_mem ⟨rfl, rfl⟩
  rw [← brojaUnionInfo_eq_sum P_MX P_MY (ne_top_of_le_ne_top hfin hX_le)
      (ne_top_of_le_ne_top hfin hY_le) (ne_top_of_le_ne_top hfin hU_le),
    brojaUnionInfo_add_brojaSynergy P_MXY hfin]

end BrojaDefinitions

/-! ### 3. Markov Chains and Data-Processing Inequality -/

section MarkovDataProcessing

/-- A random variable `M` and a measurable function `f ∘ Z` are conditionally independent given
`Z`. -/
theorem condIndepFun_of_comp {Ω αM αZ αA : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace αM] [MeasurableSpace αZ] [MeasurableSpace αA]
    {P : Measure Ω} [IsFiniteMeasure P]
    {M : Ω → αM} {Z : Ω → αZ} {f : αZ → αA}
    (hM : Measurable M) (hZ : Measurable Z) (hf : Measurable f) :
    M ⟂ᵢ[Z, hZ; P] (f ∘ Z) :=
  condIndepFun_of_measurable_right hM (hf.comp (comap_measurable Z))

/-- If `(Z, M)` is independent of `W`, then `M` and `g(Z, W)` are conditionally independent given
`Z`, forming the Markov chain `M - Z - g(Z, W)`. -/
theorem condIndepFun_of_indepFun_prod {Ω αM αZ αW αA : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace αM] [MeasurableSpace αZ]
    [MeasurableSpace αW] [MeasurableSpace αA]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → αM} {Z : Ω → αZ} {W : Ω → αW} {g : αZ × αW → αA}
    (hM : Measurable M) (hZ : Measurable Z) (hW : Measurable W)
    (hind : IndepFun (fun ω ↦ (Z ω, M ω)) W P) (hg : Measurable g) :
    M ⟂ᵢ[Z, hZ; P] (fun ω ↦ g (Z ω, W ω)) := by
  let A : Ω → αA := fun ω ↦ g (Z ω, W ω)
  have hA : Measurable A := hg.comp (hZ.prodMk hW)
  have hmZ_le : MeasurableSpace.comap Z inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ (Z ω, M ω)) inferInstance := by
    have hcomp : Z = Prod.fst ∘ (fun ω ↦ (Z ω, M ω)) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_fst.comap_le
  have hmM_le : MeasurableSpace.comap M inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ (Z ω, M ω)) inferInstance := by
    have hcomp : M = Prod.snd ∘ (fun ω ↦ (Z ω, M ω)) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_snd.comap_le
  have hind_m := (IndepFun_iff_Indep _ _ P).1 hind
  have hind_sup := (indep_of_indep_of_le_left hind_m (sup_le hmM_le hmZ_le)).symm
  have hind_Z := (indep_of_indep_of_le_left hind_m hmZ_le).symm
  rw [condIndepFun_iff_condIndep]
  refine TauCeti.Probability.condIndep_of_indicator_condExp_eq
    hM.comap_le hZ.comap_le hA.comap_le ?_
  rintro H ⟨s, hs, rfl⟩
  let φ : αZ × αW → ℝ := fun p ↦ s.indicator (fun _ ↦ (1 : ℝ)) (g p)
  have hφ : StronglyMeasurable φ := stronglyMeasurable_const.indicator (hg hs)
  have hInd_eq : (A ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) = fun ω ↦ φ (Z ω, W ω) := rfl
  have hint : Integrable (fun ω ↦ φ (Z ω, W ω)) P :=
    hInd_eq ▸ (integrable_const (1 : ℝ)).indicator (hA hs)
  have hZ_sup : Measurable[MeasurableSpace.comap M inferInstance ⊔
      MeasurableSpace.comap Z inferInstance] Z :=
    (comap_measurable Z).mono le_sup_right le_rfl
  rw [hInd_eq]
  exact (TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (sup_le hM.comap_le hZ.comap_le) hZ_sup hW hind_sup hφ hint).trans
    (TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
      hZ.comap_le (comap_measurable Z) hW hind_Z hφ hint).symm

private lemma map_prod_eq_compProd_prodMkRight_of_condIndepFun
    {Ω αM αZ αA : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace αM] [MeasurableSpace αZ] [MeasurableSpace αA]
    [StandardBorelSpace αM] [Nonempty αM]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → αM} {Z : Ω → αZ} {A : Ω → αA}
    (hM : Measurable M) (hZ : Measurable Z) (hA : Measurable A)
    (hci : M ⟂ᵢ[Z, hZ; P] A) :
    P.map (fun ω ↦ ((Z ω, A ω), M ω)) =
      P.map (fun ω ↦ (Z ω, A ω)) ⊗ₘ (condDistrib M Z P).prodMkRight αA := by
  let κ : Kernel (αZ × αA) αM := (condDistrib M Z P).prodMkRight αA
  refine Measure.ext_prod fun {E u} hE hu ↦ ?_
  let μ₁ : Measure (αZ × αA) := (P.restrict (M ⁻¹' u)).map (fun ω ↦ (Z ω, A ω))
  let μ₂ : Measure (αZ × αA) :=
    (P.map (fun ω ↦ (Z ω, A ω))).withDensity (fun p ↦ condDistrib M Z P p.1 u)
  have hμ₁_fin : IsFiniteMeasure μ₁ := inferInstance
  have hμ₂_fin : IsFiniteMeasure μ₂ := ⟨by
    calc μ₂ Set.univ
        = ∫⁻ p, condDistrib M Z P p.1 u ∂(P.map (fun ω ↦ (Z ω, A ω))) :=
          (withDensity_apply _ MeasurableSet.univ).trans (setLIntegral_univ _)
      _ ≤ ∫⁻ _, 1 ∂(P.map (fun ω ↦ (Z ω, A ω))) := lintegral_mono fun _ ↦ prob_le_one
      _ < ∞ := by simp⟩
  have hμ₁_eq : ∀ {F : Set (αZ × αA)}, MeasurableSet F →
      μ₁ F = (P.map (fun ω ↦ ((Z ω, A ω), M ω))) (F ×ˢ u) := fun {F} hF ↦ by
    rw [Measure.map_apply (hZ.prodMk hA) hF,
      Measure.map_apply ((hZ.prodMk hA).prodMk hM) (hF.prod hu),
      Measure.restrict_apply ((hZ.prodMk hA) hF)]
    rfl
  have hμ₂_eq : ∀ {F : Set (αZ × αA)}, MeasurableSet F →
      μ₂ F = (P.map (fun ω ↦ (Z ω, A ω)) ⊗ₘ κ) (F ×ˢ u) := fun {F} hF ↦ by
    rw [withDensity_apply _ hF, Measure.compProd_apply_prod hF hu]
    exact setLIntegral_congr_fun hF fun _ _ ↦ rfl
  rw [← hμ₁_eq hE, ← hμ₂_eq hE]
  suffices μ₁ = μ₂ by rw [this]
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ₁ _),
    ← ENNReal.ofReal_toReal (measure_ne_top μ₂ _)]
  congr 1
  have hmul_ind : ((M ⁻¹' u).indicator (fun _ ↦ (1 : ℝ)) *
      (A ⁻¹' t).indicator (fun _ ↦ (1 : ℝ))) = (M ⁻¹' u ∩ A ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases h1 : ω ∈ M ⁻¹' u <;> by_cases h2 : ω ∈ A ⁻¹' t <;> simp [h1, h2]
  have h1 : (μ₁ (s ×ˢ t)).toReal =
      ∫ ω in Z ⁻¹' s, ((M ⁻¹' u).indicator (fun _ ↦ (1 : ℝ)) *
        (A ⁻¹' t).indicator (fun _ ↦ (1 : ℝ))) ω ∂P := by
    rw [hμ₁_eq (hs.prod ht),
      Measure.map_apply ((hZ.prodMk hA).prodMk hM) ((hs.prod ht).prod hu), ← measureReal_def,
      hmul_ind]
    have hinter : (fun ω ↦ ((Z ω, A ω), M ω)) ⁻¹' ((s ×ˢ t) ×ˢ u) =
        (M ⁻¹' u ∩ A ⁻¹' t) ∩ Z ⁻¹' s := by
      ext ω; simp [Set.mem_prod, and_comm, and_left_comm]
    rw [hinter, ← measureReal_restrict_apply ((hM hu).inter (hA ht)),
      ← integral_indicator_one ((hM hu).inter (hA ht))]
    rfl
  have hint_prod : Integrable ((fun ω ↦ (condDistrib M Z P (Z ω)).real u) *
      (A ⁻¹' t).indicator (fun _ ↦ (1 : ℝ))) P := by
    refine ((integrable_const (1 : ℝ)).indicator (hA ht)).bdd_mul (c := 1)
      (((measurable_condDistrib hu).ennreal_toReal.mono hZ.comap_le le_rfl).aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hci_ae : P[(M ⁻¹' u).indicator (fun _ ↦ (1 : ℝ)) *
      (A ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap Z inferInstance] =ᵐ[P]
      P[(fun ω ↦ (condDistrib M Z P (Z ω)).real u) *
        (A ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) | MeasurableSpace.comap Z inferInstance] := by
    have hci' := (condIndepFun_iff (MeasurableSpace.comap Z inferInstance)
      hZ.comap_le M A hM hA P).1 hci
      (M ⁻¹' u) (A ⁻¹' t) ⟨u, hu, rfl⟩ ⟨t, ht, rfl⟩
    have h_pull := condExp_mul_of_aestronglyMeasurable_left
      (measurable_condDistrib hu).ennreal_toReal.aestronglyMeasurable hint_prod
      ((integrable_const (1 : ℝ)).indicator (hA ht))
    rw [hmul_ind]
    exact hci'.trans (((condDistrib_ae_eq_condExp hZ hM hu).symm.mul EventuallyEq.rfl).trans
      h_pull.symm)
  have h2 : ∫ ω in Z ⁻¹' s, ((M ⁻¹' u).indicator (fun _ ↦ (1 : ℝ)) *
      (A ⁻¹' t).indicator (fun _ ↦ (1 : ℝ))) ω ∂P =
      ∫ ω in Z ⁻¹' s, (condDistrib M Z P (Z ω)).real u *
        (A ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
    have hint0 : Integrable ((M ⁻¹' u).indicator (fun _ ↦ (1 : ℝ)) *
        (A ⁻¹' t).indicator (fun _ ↦ (1 : ℝ))) P :=
      hmul_ind.symm ▸ (integrable_const (1 : ℝ)).indicator ((hM hu).inter (hA ht))
    rw [← setIntegral_condExp hZ.comap_le hint0 ⟨s, hs, rfl⟩,
      setIntegral_congr_ae (hZ hs) (by filter_upwards [hci_ae] with ω hω _; exact hω),
      setIntegral_condExp hZ.comap_le hint_prod ⟨s, hs, rfl⟩]
    rfl
  have h3 : ∫ ω in Z ⁻¹' s, (condDistrib M Z P (Z ω)).real u *
      (A ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) ω ∂P = (μ₂ (s ×ˢ t)).toReal := by
    have hind_eq : (fun ω ↦ (Z ⁻¹' s).indicator
        (fun ω' ↦ (condDistrib M Z P (Z ω')).real u *
          (A ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) ω') ω) =
        fun ω ↦ ((s ×ˢ t).indicator (fun p : αZ × αA ↦ (condDistrib M Z P p.1).real u))
          (Z ω, A ω) := by
      ext ω
      by_cases hωs : Z ω ∈ s <;> by_cases hωt : A ω ∈ t <;>
        simp [Set.mem_prod, hωs, hωt]
    have hset : ∫ ω in Z ⁻¹' s, (condDistrib M Z P (Z ω)).real u *
        (A ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
        ∫ ω, (Z ⁻¹' s).indicator (fun ω' ↦ (condDistrib M Z P (Z ω')).real u *
          (A ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) ω') ω ∂P :=
      (integral_indicator (hZ hs)).symm
    rw [hset, hind_eq]
    have hg_meas : StronglyMeasurable
        ((s ×ˢ t).indicator (fun p : αZ × αA ↦ (condDistrib M Z P p.1).real u)) :=
      ((Kernel.measurable_coe _ hu).comp measurable_fst).ennreal_toReal.stronglyMeasurable.indicator
        (hs.prod ht)
    rw [← integral_map (hZ.prodMk hA).aemeasurable hg_meas.aestronglyMeasurable,
      integral_indicator (hs.prod ht), withDensity_apply _ (hs.prod ht)]
    exact integral_toReal ((Kernel.measurable_coe _ hu).comp measurable_fst).aemeasurable.restrict
      (Eventually.of_forall fun _ ↦ measure_lt_top _ _)
  exact h1.trans (h2.trans h3)

/-- **Conditional data-processing inequality**: if `M - Z - A` is a Markov chain
(`M ⟂ᵢ[Z, hZ; P] A`), then `I_b(M; A) ≤ I_b(M; Z)` for every base `b > 1`. -/
theorem mutualInfoBase_le_of_condIndepFun {b : ℝ} (hb : 1 < b)
    {Ω αM αZ αA : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace αM] [MeasurableSpace αZ] [MeasurableSpace αA]
    {P : Measure Ω} [IsProbabilityMeasure P]
    [StandardBorelSpace αM] [Nonempty αM]
    {M : Ω → αM} {Z : Ω → αZ} {A : Ω → αA}
    (hM : Measurable M) (hZ : Measurable Z) (hA : Measurable A)
    (hci : M ⟂ᵢ[Z, hZ; P] A) :
    mutualInfoBase b M A P ≤ mutualInfoBase b M Z P := by
  have hjoint := map_prod_eq_compProd_prodMkRight_of_condIndepFun hM hZ hA hci
  have hZA : Measurable (fun ω ↦ (Z ω, A ω)) := hZ.prodMk hA
  have h_chain : InformationTheory.mutualInfoRV (fun ω ↦ (Z ω, A ω)) M P =
      InformationTheory.mutualInfoRV Z M P := by
    rw [InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfoRV_def,
      InformationTheory.mutualInfo_def, InformationTheory.mutualInfo_def,
      Measure.fst_map_prodMk hZA hM, Measure.snd_map_prodMk hZA hM,
      Measure.fst_map_prodMk hZ hM, Measure.snd_map_prodMk hZ hM, hjoint,
      ← compProd_map_condDistrib hZ.aemeasurable hM.aemeasurable,
      ← Measure.compProd_const, ← Measure.compProd_const,
      TauCeti.klDiv_compProd_right, TauCeti.klDiv_compProd_right]
    have hmap_fst : (P.map (fun ω ↦ (Z ω, A ω))).map Prod.fst = P.map Z := by
      rw [Measure.map_map measurable_fst hZA]
      rfl
    rw [← hmap_fst, lintegral_map
      (Kernel.measurable_klDiv (condDistrib M Z P) (Kernel.const αZ (P.map M)))
      measurable_fst]
    refine lintegral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    simp [Kernel.prodMkRight_apply]
  have hdp : InformationTheory.mutualInfoRV A M P ≤
      InformationTheory.mutualInfoRV (fun ω ↦ (Z ω, A ω)) M P :=
    InformationTheory.mutualInfoRV_comp_le hZA.aemeasurable hM.aemeasurable
      measurable_snd measurable_id
  have hmi_le : InformationTheory.mutualInfoRV M A P ≤ InformationTheory.mutualInfoRV M Z P := by
    rw [InformationTheory.mutualInfoRV_comm hM.aemeasurable hA.aemeasurable,
      InformationTheory.mutualInfoRV_comm hM.aemeasurable hZ.aemeasurable]
    exact hdp.trans_eq h_chain
  rw [mutualInfoBase_def, mutualInfoBase_def]
  exact mul_le_mul_of_nonneg_left
    (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hmi_le)
    (EReal.coe_nonneg.mpr (inv_nonneg.mpr (Real.log_pos hb).le))

end MarkovDataProcessing

end Papers.arxiv_2610_13464
