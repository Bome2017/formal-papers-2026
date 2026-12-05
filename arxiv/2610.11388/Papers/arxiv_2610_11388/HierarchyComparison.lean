module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Angel Reyero-Lobo, Michele Meziu, Sebastian Uriel Arias, and Peter Grünwald, "Sequential
Conditional Independence Testing with Machine Learning Models", arXiv:2610.11388 (v1),
https://arxiv.org/abs/2610.11388v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2610_11388/README.md. -/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInfo
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2610_11388.GROHierarchy

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Integration
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Hierarchy Comparisons, Derandomization Monotonicity, and Linear Gaussian Exact Model

This module formalizes the information-theoretic hierarchy comparisons, monotonicity and GRO
non-preservation under derandomization, and the exact linear Gaussian model for Reyero-Lobo,
Meziu, Arias, and Grünwald, *Sequential Conditional Independence Testing with Machine Learning
Models* (`arXiv:2610.11388v1`), using standard Lean axioms.

## Main declarations

- `klDiv_pushForward_le`, `lintegral_klDiv_pushForward_le`,
  `lintegral_klDiv_pushForward_le_condMutualInfoRV`, `condMutualInfoRV_comp_xz_le`:
  conditional KL and mutual-information coarsening inequalities via data processing.
- `isEVariableFor_comp_fst_condExchNull`, `ePower_bExch_le_condExch`,
  `klDiv_coarsen_compProd_le`, `lintegral_klDiv_coarsen_le`, `lintegral_klDiv_phi_coarsen_le`,
  `isEVariableFor_pfxCIGROEVal_coarsened`, `ePower_coarsened_ge_phi_kl`:
  power inequalities between `B`-exchangeability, `B`-conditional exchangeability, and
  coarsened conditional likelihood ratios.
- `derandAvg`, `derandAvg_succ`, `identDistrib_leaveOneOut_of_compProd`,
  `identDistrib_leaveOneOut_of_iCondIndepFun`, `ePower_derandAvg_mono`,
  `ePower_derandAvg_mono_of_compProd`, `ePower_derandAvg_mono_of_iCondIndepFun`,
  `realEPower_derandAvg_mono`: monotonicity of extended and real e-power under finite
  derandomization via leave-one-out concavity.
- `ePower_antisymEVal_le_exchGRO`, `isEVariableFor_derandAntisym`,
  `ePower_derandAntisym_le_bExchGRO`, `exists_derand_antisym_gt_derand_exchGRO`:
  GRO optimality before derandomization and explicit `Bool` counterexample showing GRO
  non-preservation after derandomization.
- `linGaussSigma11`, `linGaussSigma12`, `linGaussSigma22`, `linGaussDet`, `linGaussDet_eq`,
  `linGaussKappa`, `linGaussKappa_eq`, `gaussianSqJointDensity`, `gaussianSqDiffDensity`,
  `exchGROEVal_gaussianSqJointDensity_eq`, `symGROEVal_gaussianSqDiffDensity_eq`,
  `linGauss_null_tfae`: exact covariance, density, GRO reduction, and five-way null equivalence
  for the linear Gaussian model.

## Source correspondence

- Appendix B: coarsening error, `B`-exchangeability vs
  `B`-conditional exchangeability, `\varphi(Y, Z)` and `s(Y, Z)` coarsening, and GRO
  non-preservation under derandomization.
- Appendix B: `derandAvg_succ`,
  `ePower_derandAvg_mono`, `ePower_derandAvg_mono_of_compProd`,
  `ePower_derandAvg_mono_of_iCondIndepFun`, and `realEPower_derandAvg_mono`.
- Appendix E.5: linear Gaussian covariance,
  square/difference densities, GRO collapse to `1 + tanh (κ d / 2)`, and five-way equivalence.

## Formalization Notes

None.
-/

public section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2610_11388

/-! ### 1. Information-theoretic KL coarsening and hierarchy e-power comparisons -/

section InfoTheoreticHierarchy

section KLCoarsening

variable {𝓧 𝓨 𝓩 𝓣 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨] [MeasurableSpace 𝓩]
  [MeasurableSpace 𝓣]

/-- **Pointwise conditional KL data processing (coarsening error)**: for any measurable statistic
`T : 𝓧 × 𝓨 × 𝓩 → 𝓣` and fixed `(y, z)`, pushing `Q_X (y, z)` and `K z` forward through
`x ↦ T (x, y, z)` cannot increase the Kullback–Leibler divergence. -/
theorem klDiv_pushForward_le {Q_X : Kernel (𝓨 × 𝓩) 𝓧} [IsFiniteKernel Q_X]
    {K : Kernel 𝓩 𝓧} [IsFiniteKernel K] {T : 𝓧 × 𝓨 × 𝓩 → 𝓣} (hT : Measurable T)
    (y : 𝓨) (z : 𝓩) :
    klDiv ((Q_X (y, z)).map fun x ↦ T (x, y, z)) (pushForwardKernel K T hT (y, z)) ≤
      klDiv (Q_X (y, z)) (K z) := by
  rw [pushForwardKernel_apply]
  exact klDiv_map_le (Q_X (y, z)) (K z) (by fun_prop)

/-- **Integrated conditional KL coarsening**: integrating the pointwise data-processing inequality
over any `(Y, Z)` marginal measure `μYZ` bounds the push-forward expected KL divergence by the
original expected KL divergence. -/
theorem lintegral_klDiv_pushForward_le (μYZ : Measure (𝓨 × 𝓩))
    {Q_X : Kernel (𝓨 × 𝓩) 𝓧} [IsFiniteKernel Q_X]
    {K : Kernel 𝓩 𝓧} [IsFiniteKernel K] {T : 𝓧 × 𝓨 × 𝓩 → 𝓣} (hT : Measurable T) :
    ∫⁻ yz, klDiv ((Q_X yz).map fun x ↦ T (x, yz.1, yz.2))
        (pushForwardKernel K T hT yz) ∂μYZ ≤
      ∫⁻ yz, klDiv (Q_X yz) (K yz.2) ∂μYZ :=
  lintegral_mono fun yz ↦ klDiv_pushForward_le hT yz.1 yz.2

private lemma compProd_prodMkLeft_ae_eq {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure (β × γ)) {κ₁ κ₂ : Kernel γ α} [IsMarkovKernel κ₁]
    [IsMarkovKernel κ₂] (hκ : κ₁ =ᵐ[μ.map Prod.snd] κ₂) :
    μ ⊗ₘ κ₁.prodMkLeft β = μ ⊗ₘ κ₂.prodMkLeft β := by
  refine Measure.compProd_congr ?_
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hκ] with yz hyz
  ext s _; simp [hyz]

/-- **Conditional mutual information identity under the Model-X alternative**: when
`Q(X ∣ Z) = K` almost surely, the expected conditional KL divergence between `Q(X ∣ Y, Z)` and
`K_Z` equals `condMutualInfoRV X Y Z Q`. -/
theorem lintegral_klDiv_condDistrib_eq_condMutualInfoRV
    [StandardBorelSpace 𝓧] [Nonempty 𝓧] [StandardBorelSpace 𝓨] [Nonempty 𝓨]
    (Q : Measure (𝓧 × 𝓨 × 𝓩)) [IsProbabilityMeasure Q]
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K]
    (hK : condDistrib (fun p : 𝓧 × 𝓨 × 𝓩 ↦ p.1) (fun p ↦ p.2.2) Q
      =ᵐ[Q.map (fun p ↦ p.2.2)] K) :
    ∫⁻ yz, klDiv (condDistrib (fun p : 𝓧 × 𝓨 × 𝓩 ↦ p.1) (fun p ↦ (p.2.1, p.2.2)) Q yz)
        (K yz.2) ∂(Q.map fun p ↦ (p.2.1, p.2.2)) =
      condMutualInfoRV (fun p : 𝓧 × 𝓨 × 𝓩 ↦ p.1) (fun p ↦ p.2.1) (fun p ↦ p.2.2) Q := by
  let fX : 𝓧 × 𝓨 × 𝓩 → 𝓧 := fun p ↦ p.1
  let fY : 𝓧 × 𝓨 × 𝓩 → 𝓨 := fun p ↦ p.2.1
  let fZ : 𝓧 × 𝓨 × 𝓩 → 𝓩 := fun p ↦ p.2.2
  let fYZ : 𝓧 × 𝓨 × 𝓩 → 𝓨 × 𝓩 := fun p ↦ (p.2.1, p.2.2)
  have hfX : Measurable fX := measurable_fst
  have hfY : Measurable fY := by fun_prop
  have hfZ : Measurable fZ := by fun_prop
  have hfYZ : Measurable fYZ := by fun_prop
  have hmap_snd : (Q.map fYZ).map Prod.snd = Q.map fZ := by
    rw [Measure.map_map measurable_snd hfYZ]; rfl
  let e : (𝓨 × 𝓩) × 𝓧 ≃ᵐ 𝓩 × (𝓧 × 𝓨) :=
    { toFun := fun q ↦ (q.1.2, (q.2, q.1.1)), invFun := fun r ↦ ((r.2.2, r.1), r.2.1),
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl,
      measurable_toFun := (measurable_snd.comp measurable_fst).prodMk
        (measurable_snd.prodMk (measurable_fst.comp measurable_fst)),
      measurable_invFun := ((measurable_snd.comp measurable_snd).prodMk measurable_fst).prodMk
        (measurable_fst.comp measurable_snd) }
  have hcomp_left : ((Q.map fYZ) ⊗ₘ condDistrib fX fYZ Q).map e =
      Q.map fun p ↦ (fZ p, (fX p, fY p)) := by
    rw [compProd_map_condDistrib hfYZ.aemeasurable hfX.aemeasurable,
      Measure.map_map e.measurable (hfYZ.prodMk hfX)]
    rfl
  have hcomp_right : ((Q.map fYZ) ⊗ₘ K.prodMkLeft 𝓨).map e =
      (Q.map fZ) ⊗ₘ (condDistrib fX fZ Q ×ₖ condDistrib fY fZ Q) := by
    rw [compProd_prodMkLeft_ae_eq (Q.map fYZ) (hmap_snd.symm ▸ hK.symm)]
    have hZY : Q.map fYZ = ((Q.map fZ) ⊗ₘ condDistrib fY fZ Q).map Prod.swap := by
      rw [compProd_map_condDistrib hfZ.aemeasurable hfY.aemeasurable,
        Measure.map_map measurable_swap (hfZ.prodMk hfY)]
      rfl
    ext s hs
    rw [Measure.map_apply e.measurable hs, Measure.compProd_apply (hs.preimage e.measurable),
      Measure.compProd_apply hs, hZY,
      lintegral_map (Kernel.measurable_kernel_prodMk_left (hs.preimage e.measurable))
        measurable_swap,
      Measure.lintegral_compProd (f := fun a : 𝓩 × 𝓨 ↦
        (Kernel.prodMkLeft 𝓨 (condDistrib fX fZ Q)) a.swap (Prod.mk a.swap ⁻¹' (e ⁻¹' s)))
        ((Kernel.measurable_kernel_prodMk_left (hs.preimage e.measurable)).comp measurable_swap)]
    refine lintegral_congr fun z ↦ ?_
    rw [Kernel.prod_apply, Measure.prod_apply_symm (measurable_prodMk_left hs)]
    exact lintegral_congr fun y ↦ by rw [Kernel.prodMkLeft_apply]; rfl
  have hkl_eq : klDiv ((Q.map fYZ) ⊗ₘ condDistrib fX fYZ Q) ((Q.map fYZ) ⊗ₘ K.prodMkLeft 𝓨) =
      klDiv (((Q.map fYZ) ⊗ₘ condDistrib fX fYZ Q).map e)
        (((Q.map fYZ) ⊗ₘ K.prodMkLeft 𝓨).map e) := by
    refine le_antisymm ?_ (klDiv_map_le _ _ e.measurable)
    have hback := klDiv_map_le (((Q.map fYZ) ⊗ₘ condDistrib fX fYZ Q).map e)
      (((Q.map fYZ) ⊗ₘ K.prodMkLeft 𝓨).map e) e.symm.measurable
    rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at hback
  calc
    ∫⁻ yz, klDiv (condDistrib fX fYZ Q yz) (K yz.2) ∂(Q.map fYZ)
      = ∫⁻ yz, klDiv (condDistrib fX fYZ Q yz) ((K.prodMkLeft 𝓨) yz) ∂(Q.map fYZ) := by
          simp_rw [Kernel.prodMkLeft_apply]
    _ = klDiv ((Q.map fYZ) ⊗ₘ condDistrib fX fYZ Q) ((Q.map fYZ) ⊗ₘ K.prodMkLeft 𝓨) :=
          TauCeti.klDiv_compProd_right.symm
    _ = klDiv (Q.map fun p ↦ (fZ p, (fX p, fY p)))
          ((Q.map fZ) ⊗ₘ (condDistrib fX fZ Q ×ₖ condDistrib fY fZ Q)) := by
          rw [hkl_eq, hcomp_left, hcomp_right]
    _ = condMutualInfoRV fX fY fZ Q :=
          (condMutualInfoRV_eq_klDiv_compProd hfX.aemeasurable hfY.aemeasurable
            hfZ.aemeasurable).symm

/-- **Full coarsening bound against `I_Q(X; Y ∣ Z)`**: under the Model-X alternative `Q(X ∣ Z) = K`,
the expected conditional KL divergence of `T(X, Y, Z)` against `K^#` is upper-bounded by
`condMutualInfoRV X Y Z Q`. -/
theorem lintegral_klDiv_pushForward_le_condMutualInfoRV
    [StandardBorelSpace 𝓧] [Nonempty 𝓧] [StandardBorelSpace 𝓨] [Nonempty 𝓨]
    (Q : Measure (𝓧 × 𝓨 × 𝓩)) [IsProbabilityMeasure Q]
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K]
    (hK : condDistrib (fun p : 𝓧 × 𝓨 × 𝓩 ↦ p.1) (fun p ↦ p.2.2) Q
      =ᵐ[Q.map (fun p ↦ p.2.2)] K)
    {T : 𝓧 × 𝓨 × 𝓩 → 𝓣} (hT : Measurable T) :
    ∫⁻ yz, klDiv
        ((condDistrib (fun p : 𝓧 × 𝓨 × 𝓩 ↦ p.1) (fun p ↦ (p.2.1, p.2.2)) Q yz).map
          fun x ↦ T (x, yz.1, yz.2))
        (pushForwardKernel K T hT yz) ∂(Q.map fun p ↦ (p.2.1, p.2.2)) ≤
      condMutualInfoRV (fun p : 𝓧 × 𝓨 × 𝓩 ↦ p.1) (fun p ↦ p.2.1) (fun p ↦ p.2.2) Q :=
  (lintegral_klDiv_pushForward_le _ hT).trans
    (lintegral_klDiv_condDistrib_eq_condMutualInfoRV Q hK).le

/-- **Conditional mutual information data processing for `T(X, Z)`**: applying any measurable map
`T : 𝓧 × 𝓩 → 𝓣` to `(X, Z)` cannot increase `condMutualInfoRV X Y Z Q`. -/
theorem condMutualInfoRV_comp_xz_le {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace 𝓧] [Nonempty 𝓧] [StandardBorelSpace 𝓨] [Nonempty 𝓨]
    [StandardBorelSpace 𝓣] [Nonempty 𝓣]
    {X : Ω → 𝓧} {Y : Ω → 𝓨} {Z : Ω → 𝓩} {Q : Measure Ω} [IsFiniteMeasure Q]
    (hX : AEMeasurable X Q) (hY : AEMeasurable Y Q) (hZ : AEMeasurable Z Q)
    {T : 𝓧 × 𝓩 → 𝓣} (hT : Measurable T) :
    condMutualInfoRV (fun ω ↦ T (X ω, Z ω)) Y Z Q ≤ condMutualInfoRV X Y Z Q :=
  condMutualInfoRV_comp_left_le hX hY hZ hT

end KLCoarsening

section ExchHierarchyPower

variable {𝓨 𝓩 𝓣 : Type*} [MeasurableSpace 𝓨] [MeasurableSpace 𝓩] [MeasurableSpace 𝓣]

/-- **Validity transfer from `bExchNull` to `condExchNull`**: any valid e-variable `E` for
`bExchNull B` pulls back along `Prod.fst` to a valid e-variable for `condExchNull B`. -/
theorem isEVariableFor_comp_fst_condExchNull {B : ℕ} {E : (Fin (B + 1) → 𝓣) → ℝ}
    (hE : IsEVariableFor E (bExchNull B)) :
    IsEVariableFor (fun p : (Fin (B + 1) → 𝓣) × 𝓨 × 𝓩 ↦ E p.1) (condExchNull B) := by
  intro P hP
  have hEv : IsEVariable E (P.map Prod.fst) := hE _ (map_fst_mem_bExchNull hP)
  have hint : Integrable (fun p : (Fin (B + 1) → 𝓣) × 𝓨 × 𝓩 ↦ E p.1) P :=
    (integrable_map_measure hEv.integrable.aestronglyMeasurable measurable_fst.aemeasurable).mp
      hEv.integrable
  have hnn : ∀ᵐ p ∂P, 0 ≤ E p.1 := ae_of_ae_map measurable_fst.aemeasurable hEv.ae_nonneg
  have hle : ∫ p, E p.1 ∂P ≤ 1 := by
    rw [← integral_map measurable_fst.aemeasurable hEv.integrable.aestronglyMeasurable]
    exact hEv.integral_le_one
  exact ⟨hint, hnn, hle⟩

private lemma ePower_map_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {Q : Measure Ω} {φ : Ω → Ω'} (hφ : Measurable φ) {E : Ω' → ℝ} (hE : Measurable E) :
    ePower (Q.map φ) E = ePower Q (E ∘ φ) := by
  have hae_iff : (∀ᵐ y ∂(Q.map φ), 0 < E y) ↔ (∀ᵐ x ∂Q, 0 < (E ∘ φ) x) :=
    ae_map_iff hφ.aemeasurable (measurableSet_lt measurable_const hE)
  by_cases hpos : ∀ᵐ y ∂(Q.map φ), 0 < E y
  · have hpos' : ∀ᵐ x ∂Q, 0 < (E ∘ φ) x := hae_iff.mp hpos
    rw [ePower_of_ae_pos hpos, ePower_of_ae_pos hpos']
    have hm1 : Measurable fun y ↦ ENNReal.ofReal (Real.log (max (E y) 1)) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_log.comp (hE.max measurable_const))
    have hm2 : Measurable fun y ↦
        if 0 < E y then ENNReal.ofReal (max (-Real.log (E y)) 0) else ⊤ :=
      Measurable.ite (measurableSet_lt measurable_const hE)
        (ENNReal.measurable_ofReal.comp ((Real.measurable_log.comp hE).neg.max measurable_const))
        measurable_const
    rw [lintegral_map hm1 hφ, lintegral_map hm2 hφ]
    rfl
  · have hpos' : ¬ ∀ᵐ x ∂Q, 0 < (E ∘ φ) x := mt hae_iff.mpr hpos
    rw [ePower_eq_bot_of_not_ae_pos hpos, ePower_eq_bot_of_not_ae_pos hpos']

/-- **`B`-exchangeability e-power ≤ `B`-conditional exchangeability GRO e-power**: any measurable
valid e-variable `E_b` for `bExchNull B` (in particular, the GRO e-variable for `bExchNull B`) has
no greater e-power under `Q.map Prod.fst` than a GRO e-variable `E_cond` for `condExchNull B`
under `Q`. -/
theorem ePower_bExch_le_condExch {B : ℕ}
    {Q : Measure ((Fin (B + 1) → 𝓣) × 𝓨 × 𝓩)}
    {E_cond : (Fin (B + 1) → 𝓣) × 𝓨 × 𝓩 → ℝ} {E_b : (Fin (B + 1) → 𝓣) → ℝ}
    (hGRO : IsGROFor Q (condExchNull B) E_cond)
    (hEb : IsEVariableFor E_b (bExchNull B)) (hEb_meas : Measurable E_b) :
    ePower (Q.map Prod.fst) E_b ≤ ePower Q E_cond := by
  rw [ePower_map_eq measurable_fst hEb_meas]
  exact hGRO.2 (fun p ↦ E_b p.1) (isEVariableFor_comp_fst_condExchNull hEb)

end ExchHierarchyPower

section CoarseningFactorization

variable {𝓨 𝓩 𝓢 Φ 𝓣 : Type*} [MeasurableSpace 𝓨] [MeasurableSpace 𝓩]
  [MeasurableSpace 𝓢] [MeasurableSpace Φ] [MeasurableSpace 𝓣]

private lemma compProd_comap_map_prodMap {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (μ : Measure α) [SFinite μ]
    (s : α → β) (hs : Measurable s) (K_s : Kernel β γ) [IsSFiniteKernel K_s] :
    (μ ⊗ₘ K_s.comap s hs).map (Prod.map s id) = (μ.map s) ⊗ₘ K_s := by
  ext A hA
  rw [Measure.map_apply (hs.prodMap measurable_id) hA,
    Measure.compProd_apply (hA.preimage (hs.prodMap measurable_id)),
    Measure.compProd_apply hA,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hA) hs]
  refine lintegral_congr fun a ↦ ?_
  rw [Kernel.comap_apply]; rfl

/-- **Coarsened KL data processing on composition products**: when the null kernel depends on the
conditioning variable only through a measurable coarsening `s`, mapping `(x, t) ↦ (s x, t)` shrinks
the relative entropy. -/
theorem klDiv_coarsen_compProd_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (Q_T : Kernel α 𝓣) [IsFiniteKernel Q_T]
    (s : α → 𝓢) (hs : Measurable s) (K_s : Kernel 𝓢 𝓣) [IsFiniteKernel K_s] :
    klDiv ((μ ⊗ₘ Q_T).map (Prod.map s id)) ((μ.map s) ⊗ₘ K_s) ≤
      klDiv (μ ⊗ₘ Q_T) (μ ⊗ₘ K_s.comap s hs) := by
  rw [← compProd_comap_map_prodMap μ s hs K_s]
  exact klDiv_map_le _ _ (hs.prodMap measurable_id)

/-- **Integrated coarsened KL data processing**: when the null kernel factors through
`s : α → 𝓢`, the expected conditional KL divergence after conditioning on `s` is bounded above by
the uncoarsened expected conditional KL divergence. -/
theorem lintegral_klDiv_coarsen_le {α : Type*} [MeasurableSpace α]
    [StandardBorelSpace 𝓣] [Nonempty 𝓣] (μ : Measure α) [IsFiniteMeasure μ]
    (Q_T : Kernel α 𝓣) [IsMarkovKernel Q_T]
    (s : α → 𝓢) (hs : Measurable s) (K_s : Kernel 𝓢 𝓣) [IsMarkovKernel K_s] :
    ∫⁻ u, klDiv (((μ ⊗ₘ Q_T).map (Prod.map s id)).condKernel u) (K_s u) ∂(μ.map s) ≤
      ∫⁻ x, klDiv (Q_T x) (K_s (s x)) ∂μ := by
  let ρ := (μ ⊗ₘ Q_T).map (Prod.map s id)
  have hfst : ρ.fst = μ.map s := by
    dsimp only [ρ]
    rw [Measure.fst, Measure.map_map measurable_fst (hs.prodMap measurable_id)]
    have hcomp : Prod.fst ∘ Prod.map s (id : 𝓣 → 𝓣) = s ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map hs measurable_fst]
    exact congrArg (Measure.map s) (Measure.fst_compProd μ Q_T)
  have hdis : ρ = (μ.map s) ⊗ₘ ρ.condKernel := by
    conv_lhs => rw [← ρ.disintegrate ρ.condKernel, hfst]
  calc
    ∫⁻ u, klDiv (ρ.condKernel u) (K_s u) ∂(μ.map s)
      = klDiv ((μ.map s) ⊗ₘ ρ.condKernel) ((μ.map s) ⊗ₘ K_s) :=
          TauCeti.klDiv_compProd_right.symm
    _ = klDiv ρ ((μ.map s) ⊗ₘ K_s) := by rw [← hdis]
    _ ≤ klDiv (μ ⊗ₘ Q_T) (μ ⊗ₘ K_s.comap s hs) :=
          klDiv_coarsen_compProd_le μ Q_T s hs K_s
    _ = ∫⁻ x, klDiv (Q_T x) (K_s.comap s hs x) ∂μ := TauCeti.klDiv_compProd_right
    _ = ∫⁻ x, klDiv (Q_T x) (K_s (s x)) ∂μ := by simp_rw [Kernel.comap_apply]

/-- **`φ(Y, Z)` coarsening KL bound**: taking `φ(y, z) = Ksharp (y, z)` in `ProbabilityMeasure 𝓣`,
the expected conditional KL divergence given `φ(Y, Z)` is upper-bounded by the expected conditional
KL divergence given `(Y, Z)`. -/
theorem lintegral_klDiv_phi_coarsen_le [StandardBorelSpace 𝓣] [Nonempty 𝓣]
    (μYZ : Measure (𝓨 × 𝓩)) [IsFiniteMeasure μYZ]
    (Q_T : Kernel (𝓨 × 𝓩) 𝓣) [IsMarkovKernel Q_T]
    (Ksharp : Kernel (𝓨 × 𝓩) 𝓣) [IsMarkovKernel Ksharp] :
    let φ : 𝓨 × 𝓩 → ProbabilityMeasure 𝓣 := fun yz ↦ ⟨Ksharp yz, inferInstance⟩
    let _hφ : Measurable φ := Ksharp.measurable.subtype_mk
    let K_φ : Kernel (ProbabilityMeasure 𝓣) 𝓣 :=
      ⟨fun μ ↦ (μ : Measure 𝓣), measurable_subtype_coe⟩
    ∫⁻ w, klDiv (((μYZ ⊗ₘ Q_T).map (Prod.map φ id)).condKernel w) (K_φ w) ∂(μYZ.map φ) ≤
      ∫⁻ yz, klDiv (Q_T yz) (Ksharp yz) ∂μYZ := by
  intro φ hφ K_φ
  have hK : IsMarkovKernel K_φ := ⟨fun μ ↦ μ.prop⟩
  exact lintegral_klDiv_coarsen_le μYZ Q_T φ hφ K_φ

/-- **Validity of `s`-coarsened conditional likelihood ratios under `pfxCINull Ksharp`**: for any
measurable coarsening `s : 𝓨 × 𝓩 → 𝓢`, the ratio `f_{T ∣ s(Y,Z)} / f_{T̃ ∣ Y,Z}` is a valid
e-variable for `pfxCINull Ksharp` whenever its conditional integral over `Ksharp (y, z)` is `≤ 1`.
-/
theorem isEVariableFor_pfxCIGROEVal_coarsened [StandardBorelSpace 𝓣] [Nonempty 𝓣]
    {Ksharp : Kernel (𝓨 × 𝓩) 𝓣} [IsMarkovKernel Ksharp]
    {s : 𝓨 × 𝓩 → 𝓢} (hs : Measurable s)
    {f_Ts : 𝓣 × 𝓢 → ℝ} {f_TtildeYZ : 𝓣 × 𝓨 × 𝓩 → ℝ}
    (hf1 : Measurable f_Ts) (hf2 : Measurable f_TtildeYZ)
    (hf1_nn : ∀ p, 0 ≤ f_Ts p) (hf2_nn : ∀ r, 0 ≤ f_TtildeYZ r)
    (hK_int : ∀ yz : 𝓨 × 𝓩,
      ∫⁻ t, ENNReal.ofReal (f_Ts (t, s yz) / f_TtildeYZ (t, yz.1, yz.2)) ∂Ksharp yz ≤ 1) :
    IsEVariableFor
      (pfxCIGROEVal (fun r : 𝓣 × 𝓨 × 𝓩 ↦ f_Ts (r.1, s (r.2.1, r.2.2))) f_TtildeYZ)
      (pfxCINull Ksharp) :=
  isEVariableFor_pfxCIGROEVal
    (hf1.comp (measurable_fst.prodMk (hs.comp measurable_snd))) hf2
    (fun _ ↦ hf1_nn _) hf2_nn hK_int

/-- **Coarsened likelihood-ratio e-power dominates the `φ`-coarsened KL limit**: when
`Ksharp` factors through `φ = g ∘ s` and `Q_T_s` has density `f_Ts` while `K_φ` has density `f_Tφ`
with respect to a reference measure `ν` on `𝓣`, the ratio `f_{T ∣ s(Y,Z)} / f_{T̃ ∣ Y,Z}` is
valid for `pfxCINull Ksharp` and its real e-power under `Q` is at least the `φ`-coarsened expected
KL divergence. -/
theorem ePower_coarsened_ge_phi_kl [StandardBorelSpace 𝓣] [Nonempty 𝓣]
    {Q : Measure (𝓣 × 𝓣 × 𝓨 × 𝓩)} [IsProbabilityMeasure Q]
    {s : 𝓨 × 𝓩 → 𝓢} (hs : Measurable s)
    {g : 𝓢 → Φ} (hg : Measurable g)
    {ν : Measure 𝓣}
    {f_Ts : 𝓣 × 𝓢 → ℝ} {f_Tφ : 𝓣 × Φ → ℝ}
    (hf1 : Measurable f_Ts) (hf2 : Measurable f_Tφ)
    (hf1_nn : ∀ p, 0 ≤ f_Ts p) (hf2_nn : ∀ p, 0 ≤ f_Tφ p)
    (hac : ∀ u t, f_Tφ (t, g u) = 0 → f_Ts (t, u) = 0)
    {Q_T_s : Kernel 𝓢 𝓣} [IsMarkovKernel Q_T_s]
    (hQ_s_den : ∀ u, Q_T_s u = ν.withDensity (fun t ↦ ENNReal.ofReal (f_Ts (t, u))))
    {K_φ : Kernel Φ 𝓣} [IsMarkovKernel K_φ]
    (hK_φ_den : ∀ w, K_φ w = ν.withDensity (fun t ↦ ENNReal.ofReal (f_Tφ (t, w))))
    (hQ_dis : Q.map (fun q : 𝓣 × 𝓣 × 𝓨 × 𝓩 ↦ (s (q.2.2.1, q.2.2.2), q.2.1)) =
      ((Q.map fun q ↦ q.2.2).map s) ⊗ₘ Q_T_s)
    (hint : Integrable
      (fun q : 𝓣 × 𝓣 × 𝓨 × 𝓩 ↦ Real.log (f_Ts (q.2.1, s (q.2.2.1, q.2.2.2)) /
        f_Tφ (q.2.1, g (s (q.2.2.1, q.2.2.2))))) Q) :
    let φ : 𝓨 × 𝓩 → Φ := g ∘ s
    let Ksharp : Kernel (𝓨 × 𝓩) 𝓣 := K_φ.comap φ (hg.comp hs)
    let f_TtildeYZ : 𝓣 × 𝓨 × 𝓩 → ℝ := fun r ↦ f_Tφ (r.1, φ (r.2.1, r.2.2))
    let E := pfxCIGROEVal (fun r : 𝓣 × 𝓨 × 𝓩 ↦ f_Ts (r.1, s (r.2.1, r.2.2))) f_TtildeYZ
    IsEVariableFor E (pfxCINull Ksharp) ∧
      (∫⁻ w, klDiv (((((Q.map fun q ↦ q.2.2).map s) ⊗ₘ Q_T_s).map
          (Prod.map g id)).condKernel w) (K_φ w)
        ∂((Q.map fun q ↦ q.2.2).map φ)).toReal ≤ realEPower Q E := by
  intro φ Ksharp f_TtildeYZ E
  have hvalid : IsEVariableFor E (pfxCINull Ksharp) := by
    refine isEVariableFor_pfxCIGROEVal_coarsened hs hf1
      (hf2.comp (measurable_fst.prodMk ((hg.comp hs).comp measurable_snd))) hf1_nn
      (fun _ ↦ hf2_nn _) fun yz ↦ ?_
    dsimp only [Ksharp, φ, f_TtildeYZ]
    rw [Kernel.comap_apply, Function.comp_apply, hK_φ_den (g (s yz))]
    rw [lintegral_withDensity_eq_lintegral_mul₀
      (by fun_prop : Measurable fun t ↦ f_Tφ (t, g (s yz))).ennreal_ofReal.aemeasurable
      (by fun_prop : Measurable fun t ↦
        f_Ts (t, s yz) / f_Tφ (t, g (s yz))).ennreal_ofReal.aemeasurable]
    have hle_pw : ∀ t, ENNReal.ofReal (f_Tφ (t, g (s yz))) *
        ENNReal.ofReal (f_Ts (t, s yz) / f_Tφ (t, g (s yz))) ≤
        ENNReal.ofReal (f_Ts (t, s yz)) := fun t ↦ by
      by_cases h0 : f_Tφ (t, g (s yz)) = 0
      · simp [h0]
      · rw [← ENNReal.ofReal_mul (hf2_nn _), mul_div_cancel₀ _ h0]
    calc
      ∫⁻ t, ENNReal.ofReal (f_Tφ (t, g (s yz))) *
          ENNReal.ofReal (f_Ts (t, s yz) / f_Tφ (t, g (s yz))) ∂ν
        ≤ ∫⁻ t, ENNReal.ofReal (f_Ts (t, s yz)) ∂ν := lintegral_mono hle_pw
      _ = (Q_T_s (s yz)) univ := by
          rw [hQ_s_den (s yz), withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      _ = 1 := measure_univ
  refine ⟨hvalid, ?_⟩
  let μYZ := Q.map fun q : 𝓣 × 𝓣 × 𝓨 × 𝓩 ↦ q.2.2
  let μ_s : Measure (𝓢 × 𝓣) := (μYZ.map s) ⊗ₘ Q_T_s
  let ν_s : Measure (𝓢 × 𝓣) := (μYZ.map s) ⊗ₘ (K_φ.comap g hg)
  let ρ : 𝓢 × 𝓣 → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (f_Ts (p.2, p.1) / f_Tφ (p.2, g p.1))
  have hρ_m : Measurable ρ :=
    (by fun_prop : Measurable fun p : 𝓢 × 𝓣 ↦ f_Ts (p.2, p.1) / f_Tφ (p.2, g p.1)).ennreal_ofReal
  have hQ_s_wd : ∀ u, Q_T_s u = (K_φ (g u)).withDensity (fun t ↦ ρ (u, t)) := fun u ↦ by
    have hm1 : Measurable fun t ↦ ENNReal.ofReal (f_Tφ (t, g u)) :=
      (by fun_prop : Measurable fun t ↦ f_Tφ (t, g u)).ennreal_ofReal
    have hm2 : Measurable fun t ↦ ρ (u, t) := hρ_m.comp (measurable_const.prodMk measurable_id)
    rw [hQ_s_den u, hK_φ_den (g u), ← withDensity_mul ν hm1 hm2]
    refine withDensity_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only [Pi.mul_apply, ρ]
    by_cases h0 : f_Tφ (t, g u) = 0
    · simp [h0, hac u t h0]
    · rw [← ENNReal.ofReal_mul (hf2_nn _), mul_div_cancel₀ _ h0]
  have hμ_wd : μ_s = ν_s.withDensity ρ := by
    ext A hA
    rw [withDensity_apply _ hA, ← lintegral_indicator hA ρ,
      Measure.lintegral_compProd (hρ_m.indicator hA), Measure.compProd_apply hA]
    refine lintegral_congr fun u ↦ ?_
    rw [Kernel.comap_apply, hQ_s_wd u, withDensity_apply _ (measurable_prodMk_left hA),
      ← lintegral_indicator (measurable_prodMk_left hA) (fun t ↦ ρ (u, t))]
    rfl
  have hμ_ac : μ_s ≪ ν_s := hμ_wd ▸ withDensity_absolutelyContinuous _ _
  have hrn : μ_s.rnDeriv ν_s =ᵐ[μ_s] ρ := hμ_ac (hμ_wd ▸ Measure.rnDeriv_withDensity ν_s hρ_m)
  have hllr : llr μ_s ν_s =ᵐ[μ_s] fun p ↦ Real.log (f_Ts (p.2, p.1) / f_Tφ (p.2, g p.1)) := by
    filter_upwards [hrn] with p hp
    rw [llr_def]; dsimp only
    rw [hp, ENNReal.toReal_ofReal (div_nonneg (hf1_nn _) (hf2_nn _))]
  let ψ : 𝓣 × 𝓣 × 𝓨 × 𝓩 → 𝓢 × 𝓣 := fun q ↦ (s (q.2.2.1, q.2.2.2), q.2.1)
  have hψ : Measurable ψ := by fun_prop
  have hmeas_f : Measurable fun p : 𝓢 × 𝓣 ↦ Real.log (f_Ts (p.2, p.1) / f_Tφ (p.2, g p.1)) := by
    fun_prop
  have hint_log_μs : Integrable (fun p : 𝓢 × 𝓣 ↦ Real.log (f_Ts (p.2, p.1) / f_Tφ (p.2, g p.1)))
      μ_s := by
    dsimp only [μ_s, μYZ]
    rwa [← hQ_dis, integrable_map_measure hmeas_f.aestronglyMeasurable hψ.aemeasurable]
  have hne_top : klDiv μ_s ν_s ≠ ⊤ := klDiv_ne_top hμ_ac (hint_log_μs.congr hllr.symm)
  have hkl_toReal : (klDiv μ_s ν_s).toReal = realEPower Q E := by
    rw [toReal_klDiv_of_measure_eq hμ_ac (by simp [μ_s, ν_s]), integral_congr_ae hllr]
    dsimp only [μ_s, μYZ]
    rw [← hQ_dis, integral_map hψ.aemeasurable hmeas_f.aestronglyMeasurable, realEPower_def]
    rfl
  have hcoarsen' : ∫⁻ w, klDiv ((μ_s.map (Prod.map g id)).condKernel w) (K_φ w)
      ∂(μYZ.map φ) ≤ klDiv μ_s ν_s := by
    rw [show μYZ.map φ = (μYZ.map s).map g from (Measure.map_map hg hs).symm]
    calc
      ∫⁻ w, klDiv ((μ_s.map (Prod.map g id)).condKernel w) (K_φ w) ∂((μYZ.map s).map g)
        ≤ ∫⁻ u, klDiv (Q_T_s u) (K_φ (g u)) ∂(μYZ.map s) :=
          lintegral_klDiv_coarsen_le (μYZ.map s) Q_T_s g hg K_φ
      _ = ∫⁻ u, klDiv (Q_T_s u) ((K_φ.comap g hg) u) ∂(μYZ.map s) := by
          simp_rw [Kernel.comap_apply]
      _ = klDiv μ_s ν_s := TauCeti.klDiv_compProd_right.symm
  exact (ENNReal.toReal_mono hne_top hcoarsen').trans_eq hkl_toReal

end CoarseningFactorization

end InfoTheoreticHierarchy

/-! ### 2. Monotonicity of derandomized e-power (`prop:rb_monotonically_increases_power`) -/

section PropRBMonotonicity

/-- **Derandomized average statistic**: for a pair statistic `S : 𝓣 × 𝓣 → ℝ` and `B` resamples
`v : Fin B → 𝓣`, `derandAvg S B t v = (1 / B) * ∑ i : Fin B, S (t, v i)`. -/
@[expose] noncomputable def derandAvg {𝓣 : Type*} (S : 𝓣 × 𝓣 → ℝ) (B : ℕ) (t : 𝓣)
    (v : Fin B → 𝓣) : ℝ :=
  (1 / (B : ℝ)) * ∑ i : Fin B, S (t, v i)

/-- Definitional expansion of `derandAvg`. -/
lemma derandAvg_def {𝓣 : Type*} (S : 𝓣 × 𝓣 → ℝ) (B : ℕ) (t : 𝓣) (v : Fin B → 𝓣) :
    derandAvg S B t v = (1 / (B : ℝ)) * ∑ i : Fin B, S (t, v i) := rfl

/-- At `B = 0`, `derandAvg` evaluates to `0`. -/
@[simp, grind =]
lemma derandAvg_zero {𝓣 : Type*} (S : 𝓣 × 𝓣 → ℝ) (t : 𝓣) (v : Fin 0 → 𝓣) :
    derandAvg S 0 t v = 0 := by simp [derandAvg_def]

/-- Strict positivity of `derandAvg` when `1 ≤ B` and `S` is strictly positive. -/
theorem derandAvg_pos {𝓣 : Type*} {S : 𝓣 × 𝓣 → ℝ} (hS : ∀ p, 0 < S p) {B : ℕ} (hB : 1 ≤ B)
    (t : 𝓣) (v : Fin B → 𝓣) : 0 < derandAvg S B t v := by
  rw [derandAvg_def]
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have ⟨i0⟩ := Fin.pos_iff_nonempty.mp hB
  exact mul_pos (one_div_pos.mpr hBpos)
    (Finset.sum_pos (fun i _ ↦ hS (t, v i)) ⟨i0, Finset.mem_univ i0⟩)

/-- **Leave-one-out identity for `derandAvg`**: for `1 ≤ B`, `derandAvg S (B + 1) t v` is the
uniform average of the `B + 1` leave-one-out `B`-averages `derandAvg S B t (v ∘ i.succAbove)`. -/
theorem derandAvg_succ {𝓣 : Type*} (S : 𝓣 × 𝓣 → ℝ) {B : ℕ} (hB : 1 ≤ B) (t : 𝓣)
    (v : Fin (B + 1) → 𝓣) :
    derandAvg S (B + 1) t v =
      (1 / ((B : ℝ) + 1)) * ∑ i : Fin (B + 1), derandAvg S B t (v ∘ i.succAbove) := by
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hB1ne : (B : ℝ) + 1 ≠ 0 := by positivity
  have hleave : ∀ i : Fin (B + 1),
      ∑ j : Fin B, S (t, v (i.succAbove j)) = (∑ k : Fin (B + 1), S (t, v k)) - S (t, v i) :=
    fun i ↦ by linarith [Fin.sum_univ_succAbove (fun k : Fin (B + 1) ↦ S (t, v k)) i]
  simp only [derandAvg_def]
  rw [← Finset.mul_sum]
  have hsum_loo :
      ∑ i : Fin (B + 1), ∑ j : Fin B, S (t, (v ∘ i.succAbove) j) =
        (B : ℝ) * ∑ k : Fin (B + 1), S (t, v k) := by
    simp_rw [Function.comp_apply, hleave, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring
  rw [hsum_loo]
  push_cast
  field_simp [hBne, hB1ne]

/-- **Leave-one-out `IdentDistrib` from kernel disintegration**: when `(T, v)` given `YZ` has
conditional law `K_T ×ₖ iidResampleKernel K_Ttilde (B + 1)`, removing coordinate `i` yields the same
joint distribution as removing coordinate `Fin.last B`. -/
theorem identDistrib_leaveOneOut_of_compProd {Ω 𝓣 γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓣] [MeasurableSpace γ] {B : ℕ} {Q : Measure Ω} [IsProbabilityMeasure Q]
    {T : Ω → 𝓣} {v : Ω → Fin (B + 1) → 𝓣} {YZ : Ω → γ}
    (hT : Measurable T) (hv : Measurable v) (hYZ : Measurable YZ)
    {K_T K_Ttilde : Kernel γ 𝓣} [IsMarkovKernel K_T] [IsMarkovKernel K_Ttilde]
    (hdis : Q.map (fun ω ↦ (YZ ω, (T ω, v ω))) =
      (Q.map YZ) ⊗ₘ (K_T ×ₖ iidResampleKernel K_Ttilde (B + 1)))
    (i : Fin (B + 1)) :
    IdentDistrib (fun ω ↦ (T ω, v ω ∘ i.succAbove))
      (fun ω ↦ (T ω, v ω ∘ (Fin.last B).succAbove)) Q Q := by
  have hmap_eq : ∀ j : Fin (B + 1),
      Q.map (fun ω ↦ (T ω, v ω ∘ j.succAbove)) =
        ((Q.map YZ) ⊗ₘ (K_T ×ₖ iidResampleKernel K_Ttilde B)).map (fun q ↦ q.2) := fun j ↦ by
    let ψj : γ × (𝓣 × (Fin (B + 1) → 𝓣)) → 𝓣 × (Fin B → 𝓣) :=
      fun q ↦ (q.2.1, q.2.2 ∘ j.succAbove)
    have hdrop : Measurable (fun w : Fin (B + 1) → 𝓣 ↦ w ∘ j.succAbove) :=
      Measurable.of_eval fun k ↦ measurable_pi_apply (j.succAbove k)
    have hψj : Measurable ψj :=
      (measurable_fst.comp measurable_snd).prodMk (hdrop.comp (measurable_snd.comp measurable_snd))
    rw [show (fun ω ↦ (T ω, v ω ∘ j.succAbove)) = ψj ∘ fun ω ↦ (YZ ω, (T ω, v ω)) from rfl,
      ← Measure.map_map hψj (hYZ.prodMk (hT.prodMk hv)), hdis]
    ext s hs
    rw [Measure.map_apply hψj hs, Measure.compProd_apply (hs.preimage hψj),
      Measure.map_apply measurable_snd hs, Measure.compProd_apply (hs.preimage measurable_snd)]
    refine lintegral_congr fun yz ↦ ?_
    have hpi_drop :
        (Measure.pi fun _ : Fin (B + 1) ↦ K_Ttilde yz).map (fun w ↦ w ∘ j.succAbove) =
          Measure.pi fun _ : Fin B ↦ K_Ttilde yz := by
      have hmp1 := measurePreserving_piFinSuccAbove (fun _ : Fin (B + 1) ↦ K_Ttilde yz) j
      have hmp2 := measurePreserving_snd (μ := K_Ttilde yz)
        (ν := Measure.pi fun _ : Fin B ↦ K_Ttilde yz)
      rw [show (fun w : Fin (B + 1) → 𝓣 ↦ w ∘ j.succAbove) =
          Prod.snd ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (B + 1) ↦ 𝓣) j from rfl]
      exact (hmp2.comp hmp1).map_eq
    have hprod_map :
        ((K_T ×ₖ iidResampleKernel K_Ttilde (B + 1)) yz).map
            (Prod.map id (fun w ↦ w ∘ j.succAbove)) =
          (K_T ×ₖ iidResampleKernel K_Ttilde B) yz := by
      rw [Kernel.prod_apply, Kernel.prod_apply, iidResampleKernel_apply, iidResampleKernel_apply,
        ← Measure.map_prod_map (K_T yz) (Measure.pi fun _ : Fin (B + 1) ↦ K_Ttilde yz)
          measurable_id hdrop, Measure.map_id, hpi_drop]
    have hsec : MeasurableSet (Prod.mk yz ⁻¹' (Prod.snd ⁻¹' s)) :=
      (hs.preimage (by fun_prop)).preimage (by fun_prop)
    rw [show Prod.mk yz ⁻¹' (ψj ⁻¹' s) =
        Prod.map (id : 𝓣 → 𝓣) (fun w : Fin (B + 1) → 𝓣 ↦ w ∘ j.succAbove) ⁻¹'
          (Prod.mk yz ⁻¹' (Prod.snd ⁻¹' s)) from rfl,
      ← Measure.map_apply (measurable_id.prodMap hdrop) hsec, hprod_map]
  refine ⟨?_, ?_, (hmap_eq i).trans (hmap_eq (Fin.last B)).symm⟩ <;> fun_prop

/-- **Leave-one-out `IdentDistrib` from `iCondIndepFun`**: if `(T, v 0, ..., v B)` are mutually
conditionally independent given `YZ` and the coordinates `v j` share the same conditional
distribution given `YZ`, then `(T, v ∘ i.succAbove)` and `(T, v ∘ (Fin.last B).succAbove)` are
identically distributed. -/
theorem identDistrib_leaveOneOut_of_iCondIndepFun {Ω 𝓣 γ : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace 𝓣] [StandardBorelSpace 𝓣] [Nonempty 𝓣]
    [MeasurableSpace γ] {B : ℕ} {Q : Measure Ω} [IsProbabilityMeasure Q]
    {T : Ω → 𝓣} {v : Ω → Fin (B + 1) → 𝓣} {YZ : Ω → γ}
    (hT : Measurable T) (hv : ∀ j, Measurable (fun ω ↦ v ω j)) (hYZ : Measurable YZ)
    (hind : iCondIndepFun (MeasurableSpace.comap YZ inferInstance) hYZ.comap_le
      (fun x ↦ Option.elim x T (fun j ω ↦ v ω j)) Q)
    (hid : ∀ j : Fin (B + 1),
      condDistrib (fun ω ↦ v ω j) YZ Q =ᵐ[Q.map YZ] condDistrib (fun ω ↦ v ω 0) YZ Q)
    (i : Fin (B + 1)) :
    IdentDistrib (fun ω ↦ (T ω, v ω ∘ i.succAbove))
      (fun ω ↦ (T ω, v ω ∘ (Fin.last B).succAbove)) Q Q := by
  let F : Option (Fin (B + 1)) → Ω → 𝓣 := fun x ↦ Option.elim x T (fun j ω ↦ v ω j)
  have hF : ∀ x, Measurable (F x) := fun x ↦ by cases x <;> [exact hT; exact hv _]
  let ce : Set Ω → Ω → ℝ := fun s ↦ (Q⟦s | MeasurableSpace.comap YZ inferInstance⟧)
  have hlaw_const : ∀ (j : Fin (B + 1)) (A : Set 𝓣) (C : Fin B → Set 𝓣),
      MeasurableSet A → (∀ k, MeasurableSet (C k)) →
      Q.real ((fun ω ↦ (T ω, v ω ∘ j.succAbove)) ⁻¹' (A ×ˢ Set.univ.pi C)) =
        ∫ ω, ce (T ⁻¹' A) ω *
          (∏ k : Fin B, (condDistrib (fun ω' ↦ v ω' 0) YZ Q (YZ ω)).real (C k)) ∂Q := by
    intro j A C hA hC
    let emb : Option (Fin B) → Option (Fin (B + 1)) := Option.map j.succAbove
    have hemb_inj : Function.Injective emb := fun x y hxy ↦ by
      cases x <;> cases y <;> simp_all [emb]
    have hind_sub : iCondIndepFun (MeasurableSpace.comap YZ inferInstance) hYZ.comap_le
        (fun x ↦ F (emb x)) Q :=
      Kernel.iIndepFun.precomp hemb_inj hind
    have hfac := (iCondIndepFun_iff_condExp_inter_preimage_eq_mul (fun _ ↦ inferInstance)
      (fun x ↦ F (emb x)) (fun x ↦ hF (emb x))).mp hind_sub Finset.univ
      (sets := fun x ↦ Option.elim x A C) fun x _ ↦ by cases x <;> [exact hA; exact hC _]
    have hinter :
        (⋂ x ∈ (Finset.univ : Finset (Option (Fin B))), (F (emb x)) ⁻¹' Option.elim x A C) =
          (fun ω ↦ (T ω, v ω ∘ j.succAbove)) ⁻¹' (A ×ˢ Set.univ.pi C) := by
      ext ω; simp [F, emb, Set.mem_pi, Option.forall]
    have hprod_eq :
        (∏ x ∈ (Finset.univ : Finset (Option (Fin B))),
          ce ((F (emb x)) ⁻¹' Option.elim x A C)) =
          ce (T ⁻¹' A) * ∏ k : Fin B, ce ((fun ω ↦ v ω (j.succAbove k)) ⁻¹' C k) :=
      Fintype.prod_option fun x ↦ ce ((F (emb x)) ⁻¹' Option.elim x A C)
    rw [hinter] at hfac
    have hcond_k : ∀ k : Fin B,
        ce ((fun ω ↦ v ω (j.succAbove k)) ⁻¹' C k) =ᵐ[Q]
          fun ω ↦ (condDistrib (fun ω' ↦ v ω' 0) YZ Q (YZ ω)).real (C k) := fun k ↦ by
      have h1 := (condDistrib_ae_eq_condExp (μ := Q) hYZ (hv (j.succAbove k)) (hC k)).symm
      have h2 := ae_of_ae_map hYZ.aemeasurable (hid (j.succAbove k))
      filter_upwards [h1, h2] with ω hω1 hω2
      dsimp only [ce]; rw [hω1, hω2]
    have hprod_ae :
        (ce (T ⁻¹' A) * ∏ k : Fin B, ce ((fun ω ↦ v ω (j.succAbove k)) ⁻¹' C k)) =ᵐ[Q]
          fun ω ↦ ce (T ⁻¹' A) ω *
            ∏ k : Fin B, (condDistrib (fun ω' ↦ v ω' 0) YZ Q (YZ ω)).real (C k) := by
      filter_upwards [ae_all_iff.mpr hcond_k] with ω hω
      simp only [Pi.mul_apply, Finset.prod_apply]
      rw [Finset.prod_congr rfl fun k _ ↦ hω k]
    have hset_m : MeasurableSet ((fun ω ↦ (T ω, v ω ∘ j.succAbove)) ⁻¹' (A ×ˢ Set.univ.pi C)) :=
      (hT.prodMk (Measurable.of_eval fun k ↦ hv (j.succAbove k)))
        (hA.prod (MeasurableSet.univ_pi hC))
    have hint_ce :
        ∫ ω, ce ((fun ω' ↦ (T ω', v ω' ∘ j.succAbove)) ⁻¹' (A ×ˢ Set.univ.pi C)) ω ∂Q =
          Q.real ((fun ω ↦ (T ω, v ω ∘ j.succAbove)) ⁻¹' (A ×ˢ Set.univ.pi C)) := by
      dsimp only [ce]
      rw [integral_condExp hYZ.comap_le, integral_indicator_const _ hset_m, smul_eq_mul, mul_one]
    change ce ((fun ω' ↦ (T ω', v ω' ∘ j.succAbove)) ⁻¹' (A ×ˢ Set.univ.pi C)) =ᵐ[Q]
      ∏ x ∈ (Finset.univ : Finset (Option (Fin B))),
        ce ((F (emb x)) ⁻¹' Option.elim x A C) at hfac
    rw [hprod_eq] at hfac
    rw [← hint_ce, integral_congr_ae (hfac.trans hprod_ae)]
  have hm_fun : ∀ j : Fin (B + 1), Measurable (fun ω ↦ (T ω, v ω ∘ j.succAbove)) := fun j ↦
    hT.prodMk (Measurable.of_eval fun k ↦ hv (j.succAbove k))
  refine ⟨(hm_fun i).aemeasurable, (hm_fun (Fin.last B)).aemeasurable, ?_⟩
  refine Measure.ext_prod_pi fun A hA C hC ↦ ?_
  have hpi : MeasurableSet (A ×ˢ Set.univ.pi C) := hA.prod (MeasurableSet.univ_pi hC)
  have hreal_eq :
      (Q.map (fun ω ↦ (T ω, v ω ∘ i.succAbove))).real (A ×ˢ Set.univ.pi C) =
        (Q.map (fun ω ↦ (T ω, v ω ∘ (Fin.last B).succAbove))).real (A ×ˢ Set.univ.pi C) := by
    rw [map_measureReal_apply (hm_fun i) hpi, map_measureReal_apply (hm_fun (Fin.last B)) hpi,
      hlaw_const i A C hA hC, hlaw_const (Fin.last B) A C hA hC]
  exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal_eq

private lemma derandAvg_succ_pos_of_pos {𝓣 : Type*} {S : 𝓣 × 𝓣 → ℝ} (hS : ∀ p, 0 ≤ S p)
    {B : ℕ} (t : 𝓣) (v : Fin (B + 1) → 𝓣)
    (hpos : 0 < derandAvg S B t (fun i ↦ v i.castSucc)) : 0 < derandAvg S (B + 1) t v := by
  rw [derandAvg_def] at hpos ⊢; rw [Fin.sum_univ_castSucc]
  exact mul_pos (by positivity)
    (add_pos_of_pos_of_nonneg (pos_of_mul_pos_right hpos (by positivity)) (hS _))

/-- **Proposition `prop:rb_monotonically_increases_power`**: under leave-one-out exchangeability of
`(T, v ∘ i.succAbove)`, measurability, and nonnegativity `0 ≤ S`, increasing the derandomization
sample count from `B ≥ 1` to `B + 1` monotonically increases `ePower`. -/
theorem ePower_derandAvg_mono {Ω 𝓣 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓣]
    {Q : Measure Ω} {S : 𝓣 × 𝓣 → ℝ} (hS : ∀ p, 0 ≤ S p) (hS_meas : Measurable S)
    {B : ℕ} (hB : 1 ≤ B) {T : Ω → 𝓣} {v : Ω → Fin (B + 1) → 𝓣}
    (hid : ∀ i : Fin (B + 1),
      IdentDistrib (fun ω ↦ (T ω, v ω ∘ i.succAbove))
        (fun ω ↦ (T ω, v ω ∘ (Fin.last B).succAbove)) Q Q)
    (hintB : (∀ᵐ ω ∂Q, 0 < derandAvg S B (T ω) (fun i ↦ v ω i.castSucc)) →
      Integrable (fun ω ↦ Real.log (derandAvg S B (T ω) (fun i ↦ v ω i.castSucc))) Q)
    (hintB1 : (∀ᵐ ω ∂Q, 0 < derandAvg S B (T ω) (fun i ↦ v ω i.castSucc)) →
      Integrable (fun ω ↦ Real.log (derandAvg S (B + 1) (T ω) (v ω))) Q) :
    ePower Q (fun ω ↦ derandAvg S B (T ω) (fun i ↦ v ω i.castSucc)) ≤
      ePower Q (fun ω ↦ derandAvg S (B + 1) (T ω) (v ω)) := by
  by_cases hpos : ∀ᵐ ω ∂Q, 0 < derandAvg S B (T ω) (fun i ↦ v ω i.castSucc)
  · have hB1pos : (0 : ℝ) < (B : ℝ) + 1 := by positivity
    have hw_sum : ∑ _i ∈ (Finset.univ : Finset (Fin (B + 1))), (1 / ((B : ℝ) + 1)) = 1 := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
        mul_one_div_cancel hB1pos.ne']
    have hf_meas : Measurable (fun q : 𝓣 × (Fin B → 𝓣) ↦ derandAvg S B q.1 q.2) :=
      measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
        hS_meas.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))
    have hid_avg : ∀ i : Fin (B + 1),
        IdentDistrib (fun ω ↦ derandAvg S B (T ω) (v ω ∘ i.succAbove))
          (fun ω ↦ derandAvg S B (T ω) (fun j ↦ v ω j.castSucc)) Q Q := fun i ↦ by
      simpa [Function.comp_def, Fin.succAbove_last] using (hid i).comp hf_meas
    have hpw : ∀ᵐ ω ∂Q, (1 / ((B : ℝ) + 1)) *
          ∑ i : Fin (B + 1), Real.log (derandAvg S B (T ω) (v ω ∘ i.succAbove)) ≤
        Real.log (derandAvg S (B + 1) (T ω) (v ω)) := by
      filter_upwards [ae_all_iff.mpr fun i ↦ (hid_avg i).symm.ae_snd measurableSet_Ioi hpos]
        with ω hω
      have hcon := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
        (fun _ _ ↦ by positivity) hw_sum
        (p := fun i : Fin (B + 1) ↦ derandAvg S B (T ω) (v ω ∘ i.succAbove)) fun i _ ↦ hω i
      simp only [smul_eq_mul, ← Finset.mul_sum] at hcon
      rwa [← derandAvg_succ S hB (T ω) (v ω)] at hcon
    have hid_log : ∀ i : Fin (B + 1),
        IdentDistrib (fun ω ↦ Real.log (derandAvg S B (T ω) (v ω ∘ i.succAbove)))
          (fun ω ↦ Real.log (derandAvg S B (T ω) (fun j ↦ v ω j.castSucc))) Q Q :=
      fun i ↦ (hid_avg i).comp Real.measurable_log
    have hint_i : ∀ i : Fin (B + 1),
        Integrable (fun ω ↦ Real.log (derandAvg S B (T ω) (v ω ∘ i.succAbove))) Q :=
      fun i ↦ (hid_log i).integrable_iff.mpr (hintB hpos)
    have hmono := integral_mono_ae
      ((integrable_finsetSum Finset.univ fun i _ ↦ hint_i i).const_mul _) (hintB1 hpos) hpw
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_i i] at hmono
    simp_rw [(hid_log _).integral_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one] at hmono
    rw [← mul_assoc, one_div_mul_cancel hB1pos.ne', one_mul] at hmono
    rw [ePower_eq_coe_realEPower hpos (hintB hpos), ePower_eq_coe_realEPower
      (hpos.mono fun ω hω ↦ derandAvg_succ_pos_of_pos hS (T ω) (v ω) hω) (hintB1 hpos)]
    exact EReal.coe_le_coe_iff.mpr hmono
  · rw [ePower_eq_bot_of_not_ae_pos hpos]; exact bot_le

/-- **Real-valued `Proposition prop:rb_monotonically_increases_power`**: corollary of
`ePower_derandAvg_mono` under `0 ≤ S` and a.e. positivity of the `B`-sample average. -/
theorem realEPower_derandAvg_mono {Ω 𝓣 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓣]
    {Q : Measure Ω} {S : 𝓣 × 𝓣 → ℝ} (hS : ∀ p, 0 ≤ S p) (hS_meas : Measurable S)
    {B : ℕ} (hB : 1 ≤ B) {T : Ω → 𝓣} {v : Ω → Fin (B + 1) → 𝓣}
    (hid : ∀ i : Fin (B + 1),
      IdentDistrib (fun ω ↦ (T ω, v ω ∘ i.succAbove))
        (fun ω ↦ (T ω, v ω ∘ (Fin.last B).succAbove)) Q Q)
    (hpos : ∀ᵐ ω ∂Q, 0 < derandAvg S B (T ω) (fun i ↦ v ω i.castSucc))
    (hintB : Integrable (fun ω ↦ Real.log (derandAvg S B (T ω) (fun i ↦ v ω i.castSucc))) Q)
    (hintB1 : Integrable (fun ω ↦ Real.log (derandAvg S (B + 1) (T ω) (v ω))) Q) :
    realEPower Q (fun ω ↦ derandAvg S B (T ω) (fun i ↦ v ω i.castSucc)) ≤
      realEPower Q (fun ω ↦ derandAvg S (B + 1) (T ω) (v ω)) := by
  have hmono := ePower_derandAvg_mono hS hS_meas hB hid (fun _ ↦ hintB) (fun _ ↦ hintB1)
  have hposB1 : ∀ᵐ ω ∂Q, 0 < derandAvg S (B + 1) (T ω) (v ω) :=
    hpos.mono fun ω hω ↦ derandAvg_succ_pos_of_pos hS (T ω) (v ω) hω
  rwa [ePower_eq_coe_realEPower hpos hintB, ePower_eq_coe_realEPower hposB1 hintB1,
    EReal.coe_le_coe_iff] at hmono

/-- **Proposition `prop:rb_monotonically_increases_power` via kernel disintegration**. -/
theorem ePower_derandAvg_mono_of_compProd {Ω 𝓣 γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝓣] [MeasurableSpace γ] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {S : 𝓣 × 𝓣 → ℝ} (hS : ∀ p, 0 ≤ S p) (hS_meas : Measurable S)
    {B : ℕ} (hB : 1 ≤ B) {T : Ω → 𝓣} {v : Ω → Fin (B + 1) → 𝓣} {YZ : Ω → γ}
    (hT : Measurable T) (hv : Measurable v) (hYZ : Measurable YZ)
    {K_T K_Ttilde : Kernel γ 𝓣} [IsMarkovKernel K_T] [IsMarkovKernel K_Ttilde]
    (hdis : Q.map (fun ω ↦ (YZ ω, (T ω, v ω))) =
      (Q.map YZ) ⊗ₘ (K_T ×ₖ iidResampleKernel K_Ttilde (B + 1)))
    (hintB : (∀ᵐ ω ∂Q, 0 < derandAvg S B (T ω) (fun i ↦ v ω i.castSucc)) →
      Integrable (fun ω ↦ Real.log (derandAvg S B (T ω) (fun i ↦ v ω i.castSucc))) Q)
    (hintB1 : (∀ᵐ ω ∂Q, 0 < derandAvg S B (T ω) (fun i ↦ v ω i.castSucc)) →
      Integrable (fun ω ↦ Real.log (derandAvg S (B + 1) (T ω) (v ω))) Q) :
    ePower Q (fun ω ↦ derandAvg S B (T ω) (fun i ↦ v ω i.castSucc)) ≤
      ePower Q (fun ω ↦ derandAvg S (B + 1) (T ω) (v ω)) :=
  ePower_derandAvg_mono hS hS_meas hB
    (identDistrib_leaveOneOut_of_compProd hT hv hYZ hdis) hintB hintB1

/-- **Proposition `prop:rb_monotonically_increases_power` via `iCondIndepFun`**. -/
theorem ePower_derandAvg_mono_of_iCondIndepFun {Ω 𝓣 γ : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] [MeasurableSpace 𝓣] [StandardBorelSpace 𝓣] [Nonempty 𝓣]
    [MeasurableSpace γ] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {S : 𝓣 × 𝓣 → ℝ} (hS : ∀ p, 0 ≤ S p) (hS_meas : Measurable S)
    {B : ℕ} (hB : 1 ≤ B) {T : Ω → 𝓣} {v : Ω → Fin (B + 1) → 𝓣} {YZ : Ω → γ}
    (hT : Measurable T) (hv : ∀ j, Measurable (fun ω ↦ v ω j)) (hYZ : Measurable YZ)
    (hind : iCondIndepFun (MeasurableSpace.comap YZ inferInstance) hYZ.comap_le
      (fun x ↦ Option.elim x T (fun j ω ↦ v ω j)) Q)
    (hid : ∀ j : Fin (B + 1),
      condDistrib (fun ω ↦ v ω j) YZ Q =ᵐ[Q.map YZ] condDistrib (fun ω ↦ v ω 0) YZ Q)
    (hintB : (∀ᵐ ω ∂Q, 0 < derandAvg S B (T ω) (fun i ↦ v ω i.castSucc)) →
      Integrable (fun ω ↦ Real.log (derandAvg S B (T ω) (fun i ↦ v ω i.castSucc))) Q)
    (hintB1 : (∀ᵐ ω ∂Q, 0 < derandAvg S B (T ω) (fun i ↦ v ω i.castSucc)) →
      Integrable (fun ω ↦ Real.log (derandAvg S (B + 1) (T ω) (v ω))) Q) :
    ePower Q (fun ω ↦ derandAvg S B (T ω) (fun i ↦ v ω i.castSucc)) ≤
      ePower Q (fun ω ↦ derandAvg S (B + 1) (T ω) (v ω)) :=
  ePower_derandAvg_mono hS hS_meas hB
    (identDistrib_leaveOneOut_of_iCondIndepFun hT hv hYZ hind hid) hintB hintB1

end PropRBMonotonicity

/-! ### 3. GRO non-preservation under derandomization -/

section DerandomizationGROCounterexample

section Inequalities

variable {𝓣 : Type*} [MeasurableSpace 𝓣]

/-- **Single-draw antisymmetric e-power ≤ `exchNull` GRO e-power**: any valid antisymmetric
e-variable `antisymEVal lam g` has e-power at most that of a GRO e-variable `E_exch` for
`exchNull`. -/
theorem ePower_antisymEVal_le_exchGRO {Q : Measure (𝓣 × 𝓣)} {E_exch : 𝓣 × 𝓣 → ℝ}
    (hGRO : IsGROFor Q exchNull E_exch) {lam : ℝ} {g : 𝓣 → 𝓣 → ℝ}
    (hg : Measurable (Function.uncurry g)) (hanti : ∀ a b, g b a = -g a b)
    (hlow : ∀ a b, -1 ≤ lam * g a b) :
    ePower Q (antisymEVal lam g) ≤ ePower Q E_exch :=
  hGRO.2 _ (isEVariableFor_antisymEVal hg hanti hlow)

/-- **Validity of derandomized antisymmetric e-variables under `bExchNull B`**:
`v ↦ 1 + (1 / B) * ∑ i : Fin B, lam * g (v 0) (v i.succ)` is a valid e-variable for
`bExchNull B`. -/
theorem isEVariableFor_derandAntisym (B : ℕ) {lam : ℝ} {g : 𝓣 → 𝓣 → ℝ}
    (hg : Measurable (Function.uncurry g)) (hanti : ∀ a b, g b a = -g a b)
    (hlow : ∀ a b, -1 ≤ lam * g a b) :
    IsEVariableFor (fun v : Fin (B + 1) → 𝓣 ↦
      1 + (1 / (B : ℝ)) * ∑ i : Fin B, lam * g (v 0) (v i.succ)) (bExchNull B) := by
  rcases Nat.eq_zero_or_pos B with rfl | hBpos
  · intro P ⟨_, _⟩
    convert isEVariable_one P
    simp
  · have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hBpos.ne'
    have hrew : (fun v : Fin (B + 1) → 𝓣 ↦
        1 + (1 / (B : ℝ)) * ∑ i : Fin B, lam * g (v 0) (v i.succ)) =
        fun v ↦ ∑ i : Fin B, (1 / (B : ℝ)) * antisymEVal lam g (v 0, v i.succ) := by
      ext v
      simp only [antisymEVal_apply, mul_add, mul_one, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      rw [mul_one_div_cancel hBne]
    rw [hrew]
    refine IsEVariableFor.sum_mul (fun _ _ ↦ by positivity) ?_ fun i _ ↦ ?_
    · rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one_div_cancel hBne]
    · intro P hP
      obtain ⟨hprob, hexch⟩ := hP
      let σ : Equiv.Perm (Fin (B + 1)) := Equiv.swap 0 i.succ
      have hpair_m : Measurable (fun v : Fin (B + 1) → 𝓣 ↦ (v 0, v i.succ)) :=
        (measurable_pi_apply 0).prodMk (measurable_pi_apply i.succ)
      have hmσ : Measurable (fun v : Fin (B + 1) → 𝓣 ↦ v ∘ σ) :=
        Measurable.of_eval fun k ↦ measurable_pi_apply (σ k)
      have hP_pair : P.map (fun v ↦ (v 0, v i.succ)) ∈ exchNull := by
        refine ⟨inferInstance, ?_⟩
        rw [Measure.map_map measurable_swap hpair_m]
        conv_rhs => rw [← hexch σ]
        rw [Measure.map_map hpair_m hmσ]
        have hfn : Prod.swap ∘ (fun v : Fin (B + 1) → 𝓣 ↦ (v 0, v i.succ)) =
            (fun v ↦ (v 0, v i.succ)) ∘ fun v ↦ v ∘ σ := by
          funext v; simp [σ]
        rw [hfn]
      have hEv := isEVariableFor_antisymEVal hg hanti hlow _ hP_pair
      have hmE : Measurable (antisymEVal lam g) := measurable_const.add (hg.const_mul lam)
      refine ⟨(integrable_map_measure hmE.aestronglyMeasurable hpair_m.aemeasurable).mp
          hEv.integrable,
        Eventually.of_forall fun v ↦ (antisymEVal_mem_Icc hanti hlow _).1, ?_⟩
      rw [← integral_map hpair_m.aemeasurable hmE.aestronglyMeasurable]
      exact hEv.integral_le_one

/-- **Derandomized antisymmetric e-power ≤ `bExchNull B` GRO e-power**. -/
theorem ePower_derandAntisym_le_bExchGRO (B : ℕ) {Q : Measure (Fin (B + 1) → 𝓣)}
    {E_bexch : (Fin (B + 1) → 𝓣) → ℝ} (hGRO : IsGROFor Q (bExchNull B) E_bexch)
    {lam : ℝ} {g : 𝓣 → 𝓣 → ℝ}
    (hg : Measurable (Function.uncurry g)) (hanti : ∀ a b, g b a = -g a b)
    (hlow : ∀ a b, -1 ≤ lam * g a b) :
    ePower Q (fun v ↦ 1 + (1 / (B : ℝ)) * ∑ i : Fin B, lam * g (v 0) (v i.succ)) ≤
      ePower Q E_bexch :=
  hGRO.2 _ (isEVariableFor_derandAntisym B hg hanti hlow)

end Inequalities

/-- **GRO non-preservation under derandomization (`≰` counterexample)**: on a concrete `Bool`
model with `B = 2`, `T ~ Bernoulli(3/4)` independent of i.i.d. `T̃₁, T̃₂ ~ Bernoulli(1/4)`,
`exchGROEVal f` is GRO for `exchNull` on every `(T, T̃ᵢ)`, yet derandomizing
`antisymEVal (9 / 10) g` over `B = 2` achieves strictly larger `ePower` and `realEPower` than
derandomizing `exchGROEVal f`. -/
theorem exists_derand_antisym_gt_derand_exchGRO :
    ∃ (μT μTtilde : Measure Bool) (_ : IsProbabilityMeasure μT) (_ : IsProbabilityMeasure μTtilde)
      (f : Bool × Bool → ℝ) (lam : ℝ) (g : Bool → Bool → ℝ),
      let Q : Measure (Bool × (Fin 2 → Bool)) := μT.prod (Measure.pi fun _ : Fin 2 ↦ μTtilde)
      Measurable (Function.uncurry g) ∧ (∀ a b, g b a = -g a b) ∧ (∀ a b, -1 ≤ lam * g a b) ∧
      IsEVariableFor (antisymEVal lam g) exchNull ∧
      (∀ i : Fin 2, IsGROFor (Q.map fun p ↦ (p.1, p.2 i)) exchNull (exchGROEVal f)) ∧
      (∀ p : Bool × (Fin 2 → Bool), 0 < derandAvg (exchGROEVal f) 2 p.1 p.2) ∧
      (∀ p : Bool × (Fin 2 → Bool), 0 < derandAvg (antisymEVal lam g) 2 p.1 p.2) ∧
      ePower Q (fun p ↦ derandAvg (exchGROEVal f) 2 p.1 p.2) <
        ePower Q (fun p ↦ derandAvg (antisymEVal lam g) 2 p.1 p.2) ∧
      realEPower Q (fun p ↦ derandAvg (exchGROEVal f) 2 p.1 p.2) <
        realEPower Q (fun p ↦ derandAvg (antisymEVal lam g) 2 p.1 p.2) := by
  let p₁ : unitInterval := ⟨3 / 4, by constructor <;> norm_num⟩
  let p₀ : unitInterval := ⟨1 / 4, by constructor <;> norm_num⟩
  let ν₁ : Measure Bool := bernoulliMeasure true false p₁
  let ν₀ : Measure Bool := bernoulliMeasure true false p₀
  let Q : Measure (Bool × (Fin 2 → Bool)) := ν₁.prod (Measure.pi fun _ : Fin 2 ↦ ν₀)
  let f : Bool × Bool → ℝ := fun p ↦
    (if p.1 then (3 / 4 : ℝ) else 1 / 4) * (if p.2 then (1 / 4 : ℝ) else 3 / 4)
  let lam : ℝ := 9 / 10
  let g : Bool → Bool → ℝ := fun a b ↦ if a = b then 0 else if a then 1 else -1
  have hg_m : Measurable (Function.uncurry g) := by fun_prop
  have hg_anti : ∀ a b, g b a = -g a b := fun a b ↦ by cases a <;> cases b <;> simp [g]
  have hg_low : ∀ a b, -1 ≤ lam * g a b := fun a b ↦ by
    cases a <;> cases b <;> simp [g, lam] <;> norm_num
  have hf_m : Measurable f := by fun_prop
  have hf_nn : ∀ p, 0 ≤ f p := fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> simp [f] <;> norm_num
  have hcount_swap : (Measure.count : Measure (Bool × Bool)).map Prod.swap = Measure.count := by
    refine Measure.ext_iff_singleton.mpr fun ⟨a, b⟩ ↦ ?_
    rw [Measure.map_apply measurable_swap (measurableSet_singleton _),
      show Prod.swap ⁻¹' {(a, b)} = {(b, a)} by ext ⟨x, y⟩; simp [Prod.swap, and_comm],
      Measure.count_singleton, Measure.count_singleton]
  have hQi_map : ∀ i : Fin 2, (Q.map fun p ↦ (p.1, p.2 i)) = ν₁.prod ν₀ := fun i ↦ by
    dsimp only [Q]
    rw [show (fun p : Bool × (Fin 2 → Bool) ↦ (p.1, p.2 i)) =
        Prod.map id (fun v : Fin 2 → Bool ↦ v i) by rfl,
      ← Measure.map_prod_map ν₁ (Measure.pi fun _ : Fin 2 ↦ ν₀) measurable_id
        (measurable_pi_apply i), Measure.map_id,
      (measurePreserving_eval (fun _ : Fin 2 ↦ ν₀) i).map_eq]
  have hν_prod_wd : ν₁.prod ν₀ =
      (Measure.count : Measure (Bool × Bool)).withDensity (fun p ↦ ENNReal.ofReal (f p)) := by
    refine Measure.ext_iff_singleton.mpr fun ⟨a, b⟩ ↦ ?_
    rw [withDensity_apply _ (measurableSet_singleton _), lintegral_singleton,
      Measure.count_singleton, mul_one, ← Set.singleton_prod_singleton, Measure.prod_prod]
    refine (ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (measure_ne_top _ _)
      (measure_ne_top _ _)) ENNReal.ofReal_ne_top).mp ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hf_nn _), ← measureReal_def, ← measureReal_def]
    cases a <;> cases b <;> simp [ν₁, ν₀, p₁, p₀, f] <;> norm_num
  have hf_int : ∫⁻ p, ENNReal.ofReal (f p) ∂(Measure.count : Measure (Bool × Bool)) = 1 := by
    have h1 := congrArg (fun μ : Measure (Bool × Bool) ↦ μ univ) hν_prod_wd
    rw [measure_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h1
    exact h1.symm
  have hGRO : ∀ i : Fin 2, IsGROFor (Q.map fun p ↦ (p.1, p.2 i)) exchNull (exchGROEVal f) :=
    fun i ↦ by rw [hQi_map i, hν_prod_wd]; exact isGROFor_exchGROEVal hcount_swap hf_m hf_nn hf_int
  have hpos_exch : ∀ p : Bool × (Fin 2 → Bool), 0 < derandAvg (exchGROEVal f) 2 p.1 p.2 :=
    fun p ↦ derandAvg_pos (fun ⟨a, b⟩ ↦ by
      cases a <;> cases b <;> simp [exchGROEVal_apply, f] <;> norm_num) (by omega) p.1 p.2
  have hpos_anti : ∀ p : Bool × (Fin 2 → Bool), 0 < derandAvg (antisymEVal lam g) 2 p.1 p.2 :=
    fun p ↦ derandAvg_pos (fun ⟨a, b⟩ ↦ by
      cases a <;> cases b <;> simp [antisymEVal_apply, g, lam] <;> norm_num) (by omega) p.1 p.2
  have hpow_eval : ∀ (S : Bool × Bool → ℝ),
      realEPower Q (fun p ↦ derandAvg S 2 p.1 p.2) =
        (9 / 32 : ℝ) * Real.log ((1 / 2 : ℝ) * (S (true, true) + S (true, false))) +
        (27 / 64 : ℝ) * Real.log (S (true, false)) +
        (3 / 32 : ℝ) * Real.log ((1 / 2 : ℝ) * (S (false, true) + S (false, false))) +
        (1 / 64 : ℝ) * Real.log (S (false, true)) +
        (3 / 64 : ℝ) * Real.log (S (true, true)) +
        (9 / 64 : ℝ) * Real.log (S (false, false)) := fun S ↦ by
    rw [realEPower_def]
    let e : (Fin 2 → Bool) ≃ᵐ Bool × Bool := MeasurableEquiv.finTwoArrow
    have hpi_eq : Measure.pi (fun _ : Fin 2 ↦ ν₀) = (ν₀.prod ν₀).map e.symm := by
      rw [← (measurePreserving_finTwoArrow ν₀).map_eq,
        Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
    let H : Bool × (Bool × Bool) → ℝ := fun q ↦ Real.log (derandAvg S 2 q.1 (e.symm q.2))
    have hprod_id : Q = (ν₁.prod (ν₀.prod ν₀)).map (Prod.map id e.symm) := by
      rw [← Measure.map_prod_map ν₁ (ν₀.prod ν₀) measurable_id e.symm.measurable,
        Measure.map_id, ← hpi_eq]
    rw [hprod_id, integral_map (measurable_id.prodMap e.symm.measurable).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    change ∫ q : Bool × (Bool × Bool), H q ∂(ν₁.prod (ν₀.prod ν₀)) = _
    rw [integral_prod _ .of_finite]
    have hinner : ∀ t : Bool, ∫ ab : Bool × Bool, H (t, ab) ∂(ν₀.prod ν₀) =
        (1 / 16 : ℝ) * H (t, (true, true)) + (3 / 16 : ℝ) * H (t, (true, false)) +
        (3 / 16 : ℝ) * H (t, (false, true)) + (9 / 16 : ℝ) * H (t, (false, false)) := fun t ↦ by
      rw [integral_prod _ .of_finite]
      simp only [ν₀, integral_bernoulliMeasure, smul_eq_mul]; dsimp only [p₀]; ring
    simp_rw [hinner]; rw [integral_bernoulliMeasure]; simp only [smul_eq_mul]; dsimp only [p₁]
    have he_val : ∀ a b : Bool, derandAvg S 2 a (e.symm (b, b)) = S (a, b) ∧
        derandAvg S 2 a (e.symm (true, false)) = (1 / 2 : ℝ) * (S (a, true) + S (a, false)) ∧
        derandAvg S 2 a (e.symm (false, true)) = (1 / 2 : ℝ) * (S (a, true) + S (a, false)) :=
      fun a b ↦ by
        simp only [derandAvg_def, Fin.sum_univ_two, e, MeasurableEquiv.finTwoArrow_symm_apply,
          Fin.isValue, Fin.cons_zero, Fin.cons_one]
        exact ⟨by ring, by norm_num, by ring⟩
    simp only [H]
    rw [(he_val true true).1, (he_val true false).1, (he_val false true).1, (he_val false false).1,
      (he_val true true).2.1, (he_val true true).2.2, (he_val false false).2.1,
      (he_val false false).2.2]; ring
  have hlt : realEPower Q (fun p ↦ derandAvg (exchGROEVal f) 2 p.1 p.2) <
      realEPower Q (fun p ↦ derandAvg (antisymEVal lam g) 2 p.1 p.2) := by
    rw [hpow_eval (exchGROEVal f), hpow_eval (antisymEVal lam g)]
    simp only [exchGROEVal_apply, antisymEVal_apply, f, g, lam]
    norm_num [Real.log_one]
    have hl : ∀ a b : ℝ, 0 < a → 0 < b → Real.log (a / b) = Real.log a - Real.log b :=
      fun _ _ ha hb ↦ Real.log_div ha.ne' hb.ne'
    have hpos : 0 < Real.log (((29 / 20 / (7 / 5) : ℝ) ^ 18) * ((19 / 10 / (9 / 5) : ℝ) ^ 27) *
        ((11 / 20 / (3 / 5) : ℝ) ^ 6) * (1 / 10 / (1 / 5) : ℝ)) := Real.log_pos (by norm_num)
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow,
      hl (29 / 20) (7 / 5) (by norm_num) (by norm_num),
      hl (19 / 10) (9 / 5) (by norm_num) (by norm_num),
      hl (11 / 20) (3 / 5) (by norm_num) (by norm_num),
      hl (1 / 10) (1 / 5) (by norm_num) (by norm_num)] at hpos
    linarith
  have he_lt : ePower Q (fun p ↦ derandAvg (exchGROEVal f) 2 p.1 p.2) <
      ePower Q (fun p ↦ derandAvg (antisymEVal lam g) 2 p.1 p.2) := by
    rw [ePower_eq_coe_realEPower (Eventually.of_forall hpos_exch) .of_finite,
      ePower_eq_coe_realEPower (Eventually.of_forall hpos_anti) .of_finite]
    exact EReal.coe_lt_coe_iff.mpr hlt
  exact ⟨ν₁, ν₀, inferInstance, inferInstance, f, lam, g, hg_m, hg_anti, hg_low,
    isEVariableFor_antisymEVal hg_m hg_anti hg_low, hGRO, hpos_exch, hpos_anti, he_lt, hlt⟩

end DerandomizationGROCounterexample

/-! ### 4. Linear Gaussian exact model (Appendix E.5) -/

section LinearGaussianModel

/-- Variance `σ_U^2 = 1 + (β - βhat)^2` of `U = (β - βhat) X + ε`. -/
@[expose] def linGaussSigma11 (β βhat : ℝ) : ℝ := 1 + (β - βhat) ^ 2

/-- Covariance `Σ_{12} = 1 + β (β - βhat)` between `U` and `V`. -/
@[expose] def linGaussSigma12 (β βhat : ℝ) : ℝ := 1 + β * (β - βhat)

/-- Variance `σ_V^2 = 1 + β^2 + βhat^2` of `V = β X + ε - βhat X̃`. -/
@[expose] def linGaussSigma22 (β βhat : ℝ) : ℝ := 1 + β ^ 2 + βhat ^ 2

/-- Determinant `det Σ = Σ_{11} Σ_{22} - Σ_{12}^2` of the bivariate normal covariance matrix. -/
@[expose] def linGaussDet (β βhat : ℝ) : ℝ :=
  linGaussSigma11 β βhat * linGaussSigma22 β βhat - (linGaussSigma12 β βhat) ^ 2

/-- Exact log-odds slope parameter `κ = (Σ_{22} - Σ_{11}) / (2 det Σ)`. -/
@[expose] noncomputable def linGaussKappa (β βhat : ℝ) : ℝ :=
  (linGaussSigma22 β βhat - linGaussSigma11 β βhat) / (2 * linGaussDet β βhat)

/-- Definitional expansion of `linGaussSigma11`. -/
lemma linGaussSigma11_def (β βhat : ℝ) : linGaussSigma11 β βhat = 1 + (β - βhat) ^ 2 := rfl

/-- Definitional expansion of `linGaussSigma12`. -/
lemma linGaussSigma12_def (β βhat : ℝ) : linGaussSigma12 β βhat = 1 + β * (β - βhat) := rfl

/-- Definitional expansion of `linGaussSigma22`. -/
lemma linGaussSigma22_def (β βhat : ℝ) : linGaussSigma22 β βhat = 1 + β ^ 2 + βhat ^ 2 := rfl

/-- Definitional expansion of `linGaussDet`. -/
lemma linGaussDet_def (β βhat : ℝ) :
    linGaussDet β βhat =
      linGaussSigma11 β βhat * linGaussSigma22 β βhat - (linGaussSigma12 β βhat) ^ 2 := rfl

/-- Definitional expansion of `linGaussKappa`. -/
lemma linGaussKappa_def (β βhat : ℝ) :
    linGaussKappa β βhat =
      (linGaussSigma22 β βhat - linGaussSigma11 β βhat) / (2 * linGaussDet β βhat) := rfl

/-- **Exact determinant formula**: `linGaussDet β βhat = βhat ^ 2 * (2 + (β - βhat) ^ 2)`. -/
theorem linGaussDet_eq (β βhat : ℝ) :
    linGaussDet β βhat = βhat ^ 2 * (2 + (β - βhat) ^ 2) := by
  simp only [linGaussDet_def, linGaussSigma11_def, linGaussSigma12_def, linGaussSigma22_def]
  ring

/-- Strict positivity of `linGaussDet β βhat` whenever `βhat ≠ 0`. -/
theorem linGaussDet_pos (β : ℝ) {βhat : ℝ} (hβhat : βhat ≠ 0) : 0 < linGaussDet β βhat := by
  rw [linGaussDet_eq]
  exact mul_pos (sq_pos_of_ne_zero hβhat) (by positivity)

/-- **Exact closed form for `κ`**: for `βhat ≠ 0`,
`linGaussKappa β βhat = β / (βhat * (2 + (β - βhat) ^ 2))`. -/
theorem linGaussKappa_eq (β : ℝ) {βhat : ℝ} (hβhat : βhat ≠ 0) :
    linGaussKappa β βhat = β / (βhat * (2 + (β - βhat) ^ 2)) := by
  rw [linGaussKappa_def, linGaussDet_eq, linGaussSigma22_def, linGaussSigma11_def]
  have h2pos : (2 + (β - βhat) ^ 2) ≠ 0 := by positivity
  have hnum : (1 + β ^ 2 + βhat ^ 2) - (1 + (β - βhat) ^ 2) = 2 * β * βhat := by ring
  rw [hnum]
  field_simp [hβhat, h2pos]

private lemma memLp_two_of_hasLaw_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) : MemLp Z 2 P :=
  (memLp_map_measure_iff aestronglyMeasurable_id hZ.aemeasurable).mp
    (hZ.map_eq.symm ▸ memLp_id_gaussianReal 2)

private lemma integral_eq_zero_of_hasLaw_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) : ∫ ω, Z ω ∂P = 0 := by
  rw [hZ.integral_eq, integral_id_gaussianReal]

private lemma integral_mul_self_of_hasLaw_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) :
    ∫ ω, Z ω * Z ω ∂P = 1 := by
  have hvar : Var[Z; P] = 1 := by
    rw [hZ.variance_eq, variance_id_gaussianReal]
    simp
  rw [variance_eq_integral hZ.aemeasurable, integral_eq_zero_of_hasLaw_gaussian hZ] at hvar
  simpa [sub_zero, sq] using hvar

private lemma integral_mul_eq_zero_of_indep_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z₁ Z₂ : Ω → ℝ} (hZ₁ : HasLaw Z₁ (gaussianReal 0 1) P)
    (hZ₂ : HasLaw Z₂ (gaussianReal 0 1) P) (hind : IndepFun Z₁ Z₂ P) :
    ∫ ω, Z₁ ω * Z₂ ω ∂P = 0 := by
  rw [IndepFun.integral_fun_mul_eq_mul_integral hind hZ₁.aemeasurable.aestronglyMeasurable
      hZ₂.aemeasurable.aestronglyMeasurable,
    integral_eq_zero_of_hasLaw_gaussian hZ₁, zero_mul]

private lemma int_mul_gauss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z₁ Z₂ : Ω → ℝ}
    (h1 : HasLaw Z₁ (gaussianReal 0 1) P) (h2 : HasLaw Z₂ (gaussianReal 0 1) P) (c : ℝ) :
    Integrable (fun ω ↦ c * (Z₁ ω * Z₂ ω)) P :=
  ((memLp_two_of_hasLaw_gaussian h1).integrable_mul (memLp_two_of_hasLaw_gaussian h2)).const_mul c

private lemma integral_linComb2_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X ε : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 1) P) (hε : HasLaw ε (gaussianReal 0 1) P)
    (hXε : IndepFun X ε P) (a₁ c₁ a₂ c₂ : ℝ) :
    ∫ ω, (a₁ * X ω + c₁ * ε ω) * (a₂ * X ω + c₂ * ε ω) ∂P = a₁ * a₂ + c₁ * c₂ := by
  rw [show (fun ω ↦ (a₁ * X ω + c₁ * ε ω) * (a₂ * X ω + c₂ * ε ω)) = fun ω ↦
      (a₁ * a₂) * (X ω * X ω) + (a₁ * c₂ + c₁ * a₂) * (X ω * ε ω) + (c₁ * c₂) * (ε ω * ε ω) by
      ext ω; ring,
    integral_add _ (int_mul_gauss hε hε _),
    integral_add (int_mul_gauss hX hX _) (int_mul_gauss hX hε _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_mul_self_of_hasLaw_gaussian hX, integral_mul_eq_zero_of_indep_gaussian hX hε hXε,
    integral_mul_self_of_hasLaw_gaussian hε]
  · ring
  · exact (int_mul_gauss hX hX _).add (int_mul_gauss hX hε _)

private lemma integral_linComb3_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Xtilde ε : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 1) P) (hXtilde : HasLaw Xtilde (gaussianReal 0 1) P)
    (hε : HasLaw ε (gaussianReal 0 1) P)
    (hXε : IndepFun X ε P) (hXXt : IndepFun X Xtilde P) (hXtε : IndepFun Xtilde ε P)
    (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    ∫ ω, (a₁ * X ω + b₁ * Xtilde ω + c₁ * ε ω) *
        (a₂ * X ω + b₂ * Xtilde ω + c₂ * ε ω) ∂P =
      a₁ * a₂ + b₁ * b₂ + c₁ * c₂ := by
  rw [show (fun ω ↦ (a₁ * X ω + b₁ * Xtilde ω + c₁ * ε ω) *
        (a₂ * X ω + b₂ * Xtilde ω + c₂ * ε ω)) =
      fun ω ↦ (a₁ * a₂) * (X ω * X ω) + (b₁ * b₂) * (Xtilde ω * Xtilde ω) +
        (c₁ * c₂) * (ε ω * ε ω) + (a₁ * b₂ + b₁ * a₂) * (X ω * Xtilde ω) +
        (a₁ * c₂ + c₁ * a₂) * (X ω * ε ω) + (b₁ * c₂ + c₁ * b₂) * (Xtilde ω * ε ω) by
      ext ω; ring,
    integral_add _ (int_mul_gauss hXtilde hε _), integral_add _ (int_mul_gauss hX hε _),
    integral_add _ (int_mul_gauss hX hXtilde _), integral_add _ (int_mul_gauss hε hε _),
    integral_add (int_mul_gauss hX hX _) (int_mul_gauss hXtilde hXtilde _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_mul_self_of_hasLaw_gaussian hX,
    integral_mul_self_of_hasLaw_gaussian hXtilde, integral_mul_self_of_hasLaw_gaussian hε,
    integral_mul_eq_zero_of_indep_gaussian hX hXtilde hXXt,
    integral_mul_eq_zero_of_indep_gaussian hX hε hXε,
    integral_mul_eq_zero_of_indep_gaussian hXtilde hε hXtε]
  · ring
  all_goals repeat first
    | exact int_mul_gauss hX hX _ | exact int_mul_gauss hXtilde hXtilde _
    | exact int_mul_gauss hε hε _ | exact int_mul_gauss hX hXtilde _
    | exact int_mul_gauss hX hε _ | apply Integrable.add

section CovarianceMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Xtilde ε : Ω → ℝ}

/-- **Exact variance of `U = (β - βhat) X + ε`**: `∫ U * U ∂P = linGaussSigma11 β βhat`. -/
theorem integral_linGaussU_mul_self (hX : HasLaw X (gaussianReal 0 1) P)
    (hε : HasLaw ε (gaussianReal 0 1) P) (hXε : IndepFun X ε P) (β βhat : ℝ) :
    ∫ ω, ((β - βhat) * X ω + ε ω) * ((β - βhat) * X ω + ε ω) ∂P =
      linGaussSigma11 β βhat := by
  rw [show (fun ω ↦ ((β - βhat) * X ω + ε ω) * ((β - βhat) * X ω + ε ω)) =
      fun ω ↦ ((β - βhat) * X ω + 1 * ε ω) * ((β - βhat) * X ω + 1 * ε ω) by ext ω; ring,
    integral_linComb2_mul hX hε hXε, linGaussSigma11_def]; ring

/-- **Exact cross-covariance of `U` and `V`**: `∫ U * V ∂P = linGaussSigma12 β βhat`. -/
theorem integral_linGaussU_mul_V (hX : HasLaw X (gaussianReal 0 1) P)
    (hXtilde : HasLaw Xtilde (gaussianReal 0 1) P) (hε : HasLaw ε (gaussianReal 0 1) P)
    (hXε : IndepFun X ε P) (hXXt : IndepFun X Xtilde P) (hXtε : IndepFun Xtilde ε P)
    (β βhat : ℝ) :
    ∫ ω, ((β - βhat) * X ω + ε ω) * (β * X ω + ε ω - βhat * Xtilde ω) ∂P =
      linGaussSigma12 β βhat := by
  rw [show (fun ω ↦ ((β - βhat) * X ω + ε ω) * (β * X ω + ε ω - βhat * Xtilde ω)) =
      fun ω ↦ ((β - βhat) * X ω + 0 * Xtilde ω + 1 * ε ω) *
        (β * X ω + (-βhat) * Xtilde ω + 1 * ε ω) by ext ω; ring,
    integral_linComb3_mul hX hXtilde hε hXε hXXt hXtε, linGaussSigma12_def]; ring

/-- **Exact variance of `V = β X + ε - βhat X̃`**: `∫ V * V ∂P = linGaussSigma22 β βhat`. -/
theorem integral_linGaussV_mul_self (hX : HasLaw X (gaussianReal 0 1) P)
    (hXtilde : HasLaw Xtilde (gaussianReal 0 1) P) (hε : HasLaw ε (gaussianReal 0 1) P)
    (hXε : IndepFun X ε P) (hXXt : IndepFun X Xtilde P) (hXtε : IndepFun Xtilde ε P)
    (β βhat : ℝ) :
    ∫ ω, (β * X ω + ε ω - βhat * Xtilde ω) * (β * X ω + ε ω - βhat * Xtilde ω) ∂P =
      linGaussSigma22 β βhat := by
  rw [show (fun ω ↦ (β * X ω + ε ω - βhat * Xtilde ω) * (β * X ω + ε ω - βhat * Xtilde ω)) =
      fun ω ↦ (β * X ω + (-βhat) * Xtilde ω + 1 * ε ω) *
        (β * X ω + (-βhat) * Xtilde ω + 1 * ε ω) by ext ω; ring,
    integral_linComb3_mul hX hXtilde hε hXε hXXt hXtε, linGaussSigma22_def]; ring

/-- **Expectation of `T = (Y - βhat X)^2`**: `∫ T ∂P = linGaussSigma11 β βhat`. -/
theorem integral_linGaussT_eq (hX : HasLaw X (gaussianReal 0 1) P)
    (hε : HasLaw ε (gaussianReal 0 1) P) (hXε : IndepFun X ε P) (β βhat : ℝ) :
    ∫ ω, (β * X ω + ε ω - βhat * X ω) ^ 2 ∂P = linGaussSigma11 β βhat := by
  rw [show (fun ω ↦ (β * X ω + ε ω - βhat * X ω) ^ 2) =
      fun ω ↦ ((β - βhat) * X ω + ε ω) * ((β - βhat) * X ω + ε ω) by ext ω; ring,
    integral_linGaussU_mul_self hX hε hXε]

/-- **Expectation of `T̃ = (Y - βhat X̃)^2`**: `∫ T̃ ∂P = linGaussSigma22 β βhat`. -/
theorem integral_linGaussTtilde_eq (hX : HasLaw X (gaussianReal 0 1) P)
    (hXtilde : HasLaw Xtilde (gaussianReal 0 1) P) (hε : HasLaw ε (gaussianReal 0 1) P)
    (hXε : IndepFun X ε P) (hXXt : IndepFun X Xtilde P) (hXtε : IndepFun Xtilde ε P)
    (β βhat : ℝ) :
    ∫ ω, (β * X ω + ε ω - βhat * Xtilde ω) ^ 2 ∂P = linGaussSigma22 β βhat := by
  rw [show (fun ω ↦ (β * X ω + ε ω - βhat * Xtilde ω) ^ 2) =
      fun ω ↦ (β * X ω + ε ω - βhat * Xtilde ω) * (β * X ω + ε ω - βhat * Xtilde ω) by
        ext ω; ring,
    integral_linGaussV_mul_self hX hXtilde hε hXε hXXt hXtε]

end CovarianceMoments

/-- **Joint density `f_{T, T̃}(t, t̃)` of squared bivariate normal `(U^2, V^2)`** on `(0, ∞)²`. -/
noncomputable def gaussianSqJointDensity (β βhat : ℝ) (p : ℝ × ℝ) : ℝ :=
  if 0 < p.1 ∧ 0 < p.2 then
    (1 / (2 * Real.pi * Real.sqrt (linGaussDet β βhat) * Real.sqrt (p.1 * p.2))) *
      Real.exp (-(linGaussSigma22 β βhat * p.1 + linGaussSigma11 β βhat * p.2) /
        (2 * linGaussDet β βhat)) *
      Real.cosh (linGaussSigma12 β βhat * Real.sqrt (p.1 * p.2) / linGaussDet β βhat)
  else 0

/-- Definitional expansion of `gaussianSqJointDensity`. -/
lemma gaussianSqJointDensity_def (β βhat : ℝ) (p : ℝ × ℝ) :
    gaussianSqJointDensity β βhat p =
      if 0 < p.1 ∧ 0 < p.2 then
        (1 / (2 * Real.pi * Real.sqrt (linGaussDet β βhat) * Real.sqrt (p.1 * p.2))) *
          Real.exp (-(linGaussSigma22 β βhat * p.1 + linGaussSigma11 β βhat * p.2) /
            (2 * linGaussDet β βhat)) *
          Real.cosh (linGaussSigma12 β βhat * Real.sqrt (p.1 * p.2) / linGaussDet β βhat)
      else 0 := by rw [gaussianSqJointDensity]

/-- **Exact density `f_D(d)` of the difference `D = T̃ - T = V^2 - U^2`** via `Real.besselK 0`. -/
noncomputable def gaussianSqDiffDensity (β βhat d : ℝ) : ℝ :=
  let c := Real.sqrt ((linGaussSigma22 β βhat + linGaussSigma11 β βhat) ^ 2 -
    4 * linGaussDet β βhat)
  (1 / (2 * Real.pi * Real.sqrt (linGaussDet β βhat))) *
    Real.exp ((linGaussSigma22 β βhat - linGaussSigma11 β βhat) * d /
      (4 * linGaussDet β βhat)) *
    Real.besselK 0 (c * |d| / (4 * linGaussDet β βhat))

/-- Definitional expansion of `gaussianSqDiffDensity`. -/
lemma gaussianSqDiffDensity_def (β βhat d : ℝ) :
    gaussianSqDiffDensity β βhat d =
      let c := Real.sqrt ((linGaussSigma22 β βhat + linGaussSigma11 β βhat) ^ 2 -
        4 * linGaussDet β βhat)
      (1 / (2 * Real.pi * Real.sqrt (linGaussDet β βhat))) *
        Real.exp ((linGaussSigma22 β βhat - linGaussSigma11 β βhat) * d /
          (4 * linGaussDet β βhat)) *
        Real.besselK 0 (c * |d| / (4 * linGaussDet β βhat)) := by rw [gaussianSqDiffDensity]

private lemma two_div_one_add_exp_eq_one_add_tanh (a : ℝ) :
    2 / (1 + Real.exp (-a)) = 1 + Real.tanh (a / 2) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hcosh : Real.exp (a / 2) + Real.exp (-(a / 2)) ≠ 0 := by positivity
  have hexp : Real.exp (-a) = Real.exp (-(a / 2)) / Real.exp (a / 2) := by
    rw [← Real.exp_sub]; congr 1; ring
  rw [hexp]; field_simp [hcosh]; ring

/-- **Exact collapse of `exchGROEVal` on `gaussianSqJointDensity`**: for `βhat ≠ 0` and
`0 < t, ttilde`, `exchGROEVal (gaussianSqJointDensity β βhat) (t, ttilde)` equals both
`2 / (1 + Real.exp (-linGaussKappa β βhat * (ttilde - t)))` and
`1 + Real.tanh (linGaussKappa β βhat * (ttilde - t) / 2)`. -/
theorem exchGROEVal_gaussianSqJointDensity_eq (β : ℝ) {βhat : ℝ} (hβhat : βhat ≠ 0)
    {t ttilde : ℝ} (ht : 0 < t) (htt : 0 < ttilde) :
    exchGROEVal (gaussianSqJointDensity β βhat) (t, ttilde) =
      2 / (1 + Real.exp (-linGaussKappa β βhat * (ttilde - t))) ∧
    2 / (1 + Real.exp (-linGaussKappa β βhat * (ttilde - t))) =
      1 + Real.tanh (linGaussKappa β βhat * (ttilde - t) / 2) := by
  refine ⟨?_, ?_⟩
  · have hdet : 0 < linGaussDet β βhat := linGaussDet_pos β hβhat
    let A : ℝ := 1 / (2 * Real.pi * Real.sqrt (linGaussDet β βhat) * Real.sqrt (t * ttilde))
    let C : ℝ := Real.cosh (linGaussSigma12 β βhat * Real.sqrt (t * ttilde) / linGaussDet β βhat)
    have hAC : A * C ≠ 0 := (mul_pos (by positivity) (Real.cosh_pos _)).ne'
    have hf1 : gaussianSqJointDensity β βhat (t, ttilde) =
        A * Real.exp (-(linGaussSigma22 β βhat * t + linGaussSigma11 β βhat * ttilde) /
          (2 * linGaussDet β βhat)) * C := by
      rw [gaussianSqJointDensity_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨ht, htt⟩)]
    have hf2 : gaussianSqJointDensity β βhat (ttilde, t) =
        A * Real.exp (-(linGaussSigma22 β βhat * ttilde + linGaussSigma11 β βhat * t) /
          (2 * linGaussDet β βhat)) * C := by
      rw [gaussianSqJointDensity_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨htt, ht⟩)]
      simp only [A, C, mul_comm ttilde t]
    have hexp_diff :
        Real.exp (-(linGaussSigma22 β βhat * ttilde + linGaussSigma11 β βhat * t) /
            (2 * linGaussDet β βhat)) =
          Real.exp (-(linGaussSigma22 β βhat * t + linGaussSigma11 β βhat * ttilde) /
            (2 * linGaussDet β βhat)) * Real.exp (-linGaussKappa β βhat * (ttilde - t)) := by
      rw [← Real.exp_add]; congr 1; rw [linGaussKappa_def]; field_simp [hdet.ne']; ring
    rw [exchGROEVal_apply, hf1, hf2, hexp_diff]
    field_simp [hAC, Real.exp_ne_zero _, (by positivity :
      (0 : ℝ) < 1 + Real.exp (-linGaussKappa β βhat * (ttilde - t))).ne']
    exact div_self hAC
  · rw [show -linGaussKappa β βhat * (ttilde - t) = -(linGaussKappa β βhat * (ttilde - t)) by ring]
    exact two_div_one_add_exp_eq_one_add_tanh _

private lemma linGauss_c_sq_pos (β βhat : ℝ) :
    0 < (linGaussSigma22 β βhat + linGaussSigma11 β βhat) ^ 2 - 4 * linGaussDet β βhat := by
  rw [show (linGaussSigma22 β βhat + linGaussSigma11 β βhat) ^ 2 - 4 * linGaussDet β βhat =
      (2 * β * βhat) ^ 2 + 4 * (1 + β * (β - βhat)) ^ 2 by
    simp only [linGaussDet_def, linGaussSigma11_def, linGaussSigma12_def, linGaussSigma22_def]
    ring]
  by_cases h12 : 1 + β * (β - βhat) = 0
  · have hβ : β ≠ 0 := fun h ↦ by subst h; norm_num at h12
    have hβh : βhat ≠ 0 := fun h ↦ by rw [h, sub_zero] at h12; nlinarith
    have : 0 < (2 * β * βhat) ^ 2 := sq_pos_of_ne_zero (by positivity)
    linarith [sq_nonneg (1 + β * (β - βhat))]
  · have : 0 < 4 * (1 + β * (β - βhat)) ^ 2 := by positivity
    linarith [sq_nonneg (2 * β * βhat)]

/-- **Exact collapse of `symGROEVal` on `gaussianSqDiffDensity`**: for `βhat ≠ 0` and `d ≠ 0`,
`symGROEVal (gaussianSqDiffDensity β βhat) d` equals both
`2 / (1 + Real.exp (-linGaussKappa β βhat * d))` and
`1 + Real.tanh (linGaussKappa β βhat * d / 2)`. -/
theorem symGROEVal_gaussianSqDiffDensity_eq (β : ℝ) {βhat : ℝ} (hβhat : βhat ≠ 0)
    {d : ℝ} (hd : d ≠ 0) :
    symGROEVal (gaussianSqDiffDensity β βhat) d =
      2 / (1 + Real.exp (-linGaussKappa β βhat * d)) ∧
    2 / (1 + Real.exp (-linGaussKappa β βhat * d)) =
      1 + Real.tanh (linGaussKappa β βhat * d / 2) := by
  refine ⟨?_, ?_⟩
  · have hdet : 0 < linGaussDet β βhat := linGaussDet_pos β hβhat
    let c := Real.sqrt ((linGaussSigma22 β βhat + linGaussSigma11 β βhat) ^ 2 -
      4 * linGaussDet β βhat)
    have hK_pos : 0 < Real.besselK 0 (c * |d| / (4 * linGaussDet β βhat)) :=
      Real.besselK_pos 0 (div_pos (mul_pos (Real.sqrt_pos.mpr (linGauss_c_sq_pos β βhat))
        (abs_pos.mpr hd)) (by positivity))
    let B := (1 / (2 * Real.pi * Real.sqrt (linGaussDet β βhat))) *
      Real.besselK 0 (c * |d| / (4 * linGaussDet β βhat))
    have hB_pos : 0 < B := by positivity
    have hf1 : gaussianSqDiffDensity β βhat d = B * Real.exp (linGaussKappa β βhat * d / 2) := by
      rw [gaussianSqDiffDensity_def]; dsimp only [B, c]
      rw [show (linGaussSigma22 β βhat - linGaussSigma11 β βhat) * d / (4 * linGaussDet β βhat) =
        linGaussKappa β βhat * d / 2 by rw [linGaussKappa_def]; ring]; ring
    have hf2 : gaussianSqDiffDensity β βhat (-d) =
        B * Real.exp (-(linGaussKappa β βhat * d / 2)) := by
      rw [gaussianSqDiffDensity_def]; dsimp only [B, c]; rw [abs_neg]
      rw [show (linGaussSigma22 β βhat - linGaussSigma11 β βhat) * (-d) /
        (4 * linGaussDet β βhat) = -(linGaussKappa β βhat * d / 2) by
          rw [linGaussKappa_def]; ring]; ring
    have hexp_neg : Real.exp (-(linGaussKappa β βhat * d / 2)) =
        Real.exp (linGaussKappa β βhat * d / 2) * Real.exp (-linGaussKappa β βhat * d) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [symGROEVal_apply, hf1, hf2, hexp_neg]
    field_simp [hB_pos.ne', Real.exp_ne_zero _, (by positivity :
      (0 : ℝ) < 1 + Real.exp (-linGaussKappa β βhat * d)).ne']
  · rw [show -linGaussKappa β βhat * d = -(linGaussKappa β βhat * d) by ring]
    exact two_div_one_add_exp_eq_one_add_tanh _

/-- **Five-way null equivalence for the linear Gaussian model**: for i.i.d. standard normal
`(X, X̃, ε)` (`HasLaw · (gaussianReal 0 1) P`), `Y = β X + ε`, fixed `βhat ≠ 0`,
`T = (Y - βhat X)^2`, and `T̃ = (Y - βhat X̃)^2`, the five null statements are equivalent:
1. `β = 0`,
2. `∫ ω, T ω ∂P = ∫ ω, T̃ ω ∂P`,
3. `IndepFun X Y P` (`Y ⟂ X`),
4. `P.map (fun ω ↦ (T ω, T̃ ω)) ∈ exchNull`,
5. `P.map (fun ω ↦ T̃ ω - T ω) ∈ symNull`. -/
theorem linGauss_null_tfae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Xtilde ε : Ω → ℝ}
    (hX : HasLaw X (gaussianReal 0 1) P) (hXtilde : HasLaw Xtilde (gaussianReal 0 1) P)
    (hε : HasLaw ε (gaussianReal 0 1) P)
    (hind : iIndepFun (fun i : Fin 3 ↦
      if i = 0 then X else if i = 1 then Xtilde else ε) P)
    (β : ℝ) {βhat : ℝ} (hβhat : βhat ≠ 0) :
    let Y := fun ω ↦ β * X ω + ε ω
    let T := fun ω ↦ (Y ω - βhat * X ω) ^ 2
    let Ttilde := fun ω ↦ (Y ω - βhat * Xtilde ω) ^ 2
    List.TFAE
      [β = 0,
       ∫ ω, T ω ∂P = ∫ ω, Ttilde ω ∂P,
       IndepFun X Y P,
       P.map (fun ω ↦ (T ω, Ttilde ω)) ∈ exchNull,
       P.map (fun ω ↦ Ttilde ω - T ω) ∈ symNull] := by
  intro Y T Ttilde
  let F : Fin 3 → Ω → ℝ := fun i ↦ if i = 0 then X else if i = 1 then Xtilde else ε
  have hF_aem : ∀ i, AEMeasurable (F i) P := fun i ↦ by
    fin_cases i <;> [exact hX.aemeasurable; exact hXtilde.aemeasurable; exact hε.aemeasurable]
  have hXε : IndepFun X ε P := hind.indepFun (show (0 : Fin 3) ≠ 2 by decide)
  have hXXt : IndepFun X Xtilde P := hind.indepFun (show (0 : Fin 3) ≠ 1 by decide)
  have hXtε : IndepFun Xtilde ε P := hind.indepFun (show (1 : Fin 3) ≠ 2 by decide)
  have hET : ∫ ω, T ω ∂P = linGaussSigma11 β βhat := integral_linGaussT_eq hX hε hXε β βhat
  have hETt : ∫ ω, Ttilde ω ∂P = linGaussSigma22 β βhat :=
    integral_linGaussTtilde_eq hX hXtilde hε hXε hXXt hXtε β βhat
  have hX2 := memLp_two_of_hasLaw_gaussian hX
  have hXt2 := memLp_two_of_hasLaw_gaussian hXtilde
  have hε2 := memLp_two_of_hasLaw_gaussian hε
  have hY2 : MemLp Y 2 P := (hX2.const_mul β).add hε2
  have hU2 : MemLp (fun ω ↦ Y ω - βhat * X ω) 2 P := hY2.sub (hX2.const_mul βhat)
  have hV2 : MemLp (fun ω ↦ Y ω - βhat * Xtilde ω) 2 P := hY2.sub (hXt2.const_mul βhat)
  have hT_int : Integrable T P := by
    rw [show T = fun ω ↦ (Y ω - βhat * X ω) * (Y ω - βhat * X ω) by ext ω; dsimp [T]; ring]
    exact hU2.integrable_mul hU2
  have hTt_int : Integrable Ttilde P := by
    rw [show Ttilde = fun ω ↦ (Y ω - βhat * Xtilde ω) * (Y ω - βhat * Xtilde ω) by
      ext ω; dsimp [Ttilde]; ring]
    exact hV2.integrable_mul hV2
  have h13 : β = 0 ↔ IndepFun X Y P := by
    constructor
    · rintro rfl
      have hYε : Y = ε := by ext ω; simp [Y]
      rwa [hYε]
    · intro hXY
      have hmul_zero : ∫ ω, X ω * Y ω ∂P = 0 := by
        rw [IndepFun.integral_fun_mul_eq_mul_integral hXY
            hX.aemeasurable.aestronglyMeasurable hY2.aestronglyMeasurable,
          integral_eq_zero_of_hasLaw_gaussian hX, zero_mul]
      have hmul_val : ∫ ω, X ω * Y ω ∂P = β := by
        have h : (fun ω ↦ X ω * Y ω) = fun ω ↦ (1 * X ω + 0 * ε ω) * (β * X ω + 1 * ε ω) := by
          ext ω; dsimp only [Y]; ring
        rw [h, integral_linComb2_mul hX hε hXε]; ring
      linarith
  have h12 : β = 0 ↔ ∫ ω, T ω ∂P = ∫ ω, Ttilde ω ∂P := by
    rw [hET, hETt, linGaussSigma11_def, linGaussSigma22_def]
    refine ⟨fun h ↦ by rw [h]; ring, fun heq ↦ ?_⟩
    exact (mul_eq_zero.mp (show β * βhat = 0 by linarith)).resolve_right hβhat
  have h14 : β = 0 → P.map (fun ω ↦ (T ω, Ttilde ω)) ∈ exchNull := by
    rintro rfl
    have hF_eval : AEMeasurable (fun ω i ↦ F i ω) P := AEMeasurable.of_eval hF_aem
    have hmap_pi : P.map (fun ω i ↦ F i ω) = Measure.pi (fun _ : Fin 3 ↦ gaussianReal 0 1) := by
      rw [hind.map_fun_eq_pi_map hF_aem]
      congr 1; funext i; fin_cases i <;> [exact hX.map_eq; exact hXtilde.map_eq; exact hε.map_eq]
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    have hσ_m : Measurable (fun w : Fin 3 → ℝ ↦ w ∘ σ) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply (σ i)
    have hmp_σ : MeasurePreserving (fun w : Fin 3 → ℝ ↦ w ∘ σ)
        (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1)
        (Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1) := by
      have h0 := measurePreserving_piCongrLeft (fun _ : Fin 3 ↦ gaussianReal 0 1) σ.symm
      have hfn : (MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ↦ ℝ) σ.symm :
          (Fin 3 → ℝ) → Fin 3 → ℝ) = fun w ↦ w ∘ σ := by
        funext w i; simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
      rwa [hfn] at h0
    have hswap_F : P.map (fun ω i ↦ F (σ i) ω) = P.map (fun ω i ↦ F i ω) := by
      change P.map ((fun w : Fin 3 → ℝ ↦ w ∘ σ) ∘ fun ω i ↦ F i ω) = P.map (fun ω i ↦ F i ω)
      rw [← AEMeasurable.map_map_of_aemeasurable hσ_m.aemeasurable hF_eval, hmap_pi, hmp_σ.map_eq]
    let ψ : (Fin 3 → ℝ) → ℝ × ℝ := fun w ↦ ((w 2 - βhat * w 0) ^ 2, (w 2 - βhat * w 1) ^ 2)
    have hψ : Measurable ψ := by fun_prop
    have hT0 : (fun ω ↦ (T ω, Ttilde ω)) = ψ ∘ fun ω i ↦ F i ω := by
      ext ω <;> simp [T, Ttilde, Y, ψ, F]
    have hT0_sw : Prod.swap ∘ (fun ω ↦ (T ω, Ttilde ω)) = ψ ∘ fun ω i ↦ F (σ i) ω := by
      have hσ2 : σ 2 = 2 := by decide
      ext ω <;> simp [T, Ttilde, Y, ψ, F, σ, hσ2]
    refine ⟨inferInstance, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable
      (hT_int.aemeasurable.prodMk hTt_int.aemeasurable), hT0_sw, hT0,
      ← AEMeasurable.map_map_of_aemeasurable hψ.aemeasurable hF_eval,
      ← AEMeasurable.map_map_of_aemeasurable hψ.aemeasurable
        (AEMeasurable.of_eval fun i ↦ hF_aem (σ i)), hswap_F]
  have h45 : P.map (fun ω ↦ (T ω, Ttilde ω)) ∈ exchNull →
      P.map (fun ω ↦ Ttilde ω - T ω) ∈ symNull := fun h4 ↦ by
    have hsub : Measurable (fun p : ℝ × ℝ ↦ p.2 - p.1) := measurable_snd.sub measurable_fst
    have hcomp_sub : (fun p : ℝ × ℝ ↦ p.2 - p.1) ∘ (fun ω ↦ (T ω, Ttilde ω)) =
        fun ω ↦ Ttilde ω - T ω := rfl
    rw [← hcomp_sub, ← AEMeasurable.map_map_of_aemeasurable hsub.aemeasurable
      (hT_int.aemeasurable.prodMk hTt_int.aemeasurable)]
    exact map_sub_mem_symNull h4
  have h52 : P.map (fun ω ↦ Ttilde ω - T ω) ∈ symNull →
      ∫ ω, T ω ∂P = ∫ ω, Ttilde ω ∂P := fun ⟨_, hneg⟩ ↦ by
    have hD_aem : AEMeasurable (fun ω ↦ Ttilde ω - T ω) P :=
      hTt_int.aemeasurable.sub hT_int.aemeasurable
    have hint_D : ∫ ω, (Ttilde ω - T ω) ∂P = 0 := by
      have h1 : ∫ ω, (Ttilde ω - T ω) ∂P = ∫ d, d ∂(P.map fun ω ↦ Ttilde ω - T ω) :=
        (integral_map hD_aem aestronglyMeasurable_id).symm
      have h2 : ∫ d, d ∂(P.map fun ω ↦ Ttilde ω - T ω) =
          ∫ d, -d ∂(P.map fun ω ↦ Ttilde ω - T ω) := by
        conv_lhs => rw [← hneg]
        exact integral_map measurable_neg.aemeasurable aestronglyMeasurable_id
      rw [integral_neg] at h2; linarith
    rw [integral_sub hTt_int hT_int] at hint_D; linarith
  tfae_finish

/-- **Non-vacuity witness for the linear Gaussian model**: `Measure.pi (fun _ : Fin 3 ↦
gaussianReal 0 1)` with coordinate projections satisfies all hypotheses of `linGauss_null_tfae`. -/
theorem linGauss_null_tfae_witness (β : ℝ) {βhat : ℝ} (hβhat : βhat ≠ 0) :
    let P : Measure (Fin 3 → ℝ) := Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1
    let X : (Fin 3 → ℝ) → ℝ := Function.eval 0
    let Xtilde : (Fin 3 → ℝ) → ℝ := Function.eval 1
    let ε : (Fin 3 → ℝ) → ℝ := Function.eval 2
    let Y := fun ω ↦ β * X ω + ε ω
    let T := fun ω ↦ (Y ω - βhat * X ω) ^ 2
    let Ttilde := fun ω ↦ (Y ω - βhat * Xtilde ω) ^ 2
    List.TFAE
      [β = 0,
       ∫ ω, T ω ∂P = ∫ ω, Ttilde ω ∂P,
       IndepFun X Y P,
       P.map (fun ω ↦ (T ω, Ttilde ω)) ∈ exchNull,
       P.map (fun ω ↦ Ttilde ω - T ω) ∈ symNull] := by
  intro P X Xtilde ε
  have hlaw : ∀ i : Fin 3, HasLaw (Function.eval i) (gaussianReal 0 1) P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  have hind : iIndepFun (fun i : Fin 3 ↦
      if i = 0 then X else if i = 1 then Xtilde else ε) P := by
    have hpi : iIndepFun (fun i (w : Fin 3 → ℝ) ↦ id (w i)) P :=
      iIndepFun_pi fun _ ↦ aemeasurable_id
    have heq : (fun i : Fin 3 ↦ if i = 0 then X else if i = 1 then Xtilde else ε) =
        fun i (w : Fin 3 → ℝ) ↦ id (w i) := by ext i w; fin_cases i <;> rfl
    rwa [heq]
  exact linGauss_null_tfae (hlaw 0) (hlaw 1) (hlaw 2) hind β hβhat

end LinearGaussianModel

end Papers.arxiv_2610_11388
