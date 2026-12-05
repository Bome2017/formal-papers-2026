module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuexing Lu, "DisCo Algebra: Why
   Disintegration and Combination Are Not Inverses", arXiv:2610.15006v1,
   https://arxiv.org/abs/2610.15006v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15006.Objects
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Composition.MeasureComp

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Disintegration.Unique

/-!
# Probability Magma-Operad, Renormalization Operator, and Asymmetry

Formalizes Sections 7, 8, and Section 11 (bullet 4) of Xuexing Lu, *DisCo Algebra: Why
Disintegration and Combination Are Not Inverses* (`arXiv:2610.15006`, `Disco___1.tex`), under
standard Lean axioms: finite indexed product Markov kernels (`kernelPi`), independent block
conditional kernels (`CoordPartition.indepCondKernel`), marginal admissibility (`IsAdmissible`),
the combination map (`CoordPartition.combine`, Eq. `(OP)`), equivalence-class well-definedness
(`combine_kernel_congr_ae`), block-permutation equivariance (`combine_perm`), the renormalization
operator (`CoordPartition.renorm`), Proposition `prop:asym` (i)–(ii), and strict inclusion
(`exists_not_inCombineRange`).

## Source correspondence

* Section 7 (`Disco___1.tex:321-432`), `\label{def:magma-operad}` & `\label{rem:magma}`:
  `kernelPi`, `CoordPartition.indepCondKernel`, `CoordPartition.IsAdmissible`,
  `CoordPartition.combine`, `CoordPartition.combine_kernel_congr_ae`, `CoordPartition.combine_perm`.
* Section 8 (`Disco___1.tex:433-497`), $R_{\mathcal{I}}$ & `\label{prop:asym}`:
  `CoordPartition.renorm`, `CoordPartition.InCombineRange`,
  `CoordPartition.blockMeasure_combine_of_isAdmissible`,
  `CoordPartition.skeleton_combine_of_isAdmissible`,
  `CoordPartition.isAdmissible_iff_exists_disintegrate`, `CoordPartition.blockMeasure_renorm`,
  `CoordPartition.skeleton_renorm`, `CoordPartition.renorm_idempotent`,
  `CoordPartition.inCombineRange_iff_renorm_eq`, `CoordPartition.renorm_eq_self_iff_condDistrib_ae`.
* Section 11 bullet 4 (`Disco___1.tex:587-590`): `CoordPartition.exists_not_inCombineRange`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_15006

open MeasureTheory ProbabilityTheory Set Filter
open scoped unitInterval ENNReal NNReal BigOperators ProbabilityTheory

/-! ### Section 7 (part 1): Finite product Markov kernel `kernelPi` -/

/-- The finite indexed product of Markov kernels
`κ : ∀ i, Kernel (α i) (β i)`, sending `a` to the product probability measure
`Measure.pi fun i ↦ κ i (a i)`. -/
def kernelPi {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (κ : ∀ i, Kernel (α i) (β i)) [∀ i, IsMarkovKernel (κ i)] :
    Kernel (∀ i, α i) (∀ i, β i) where
  toFun a := Measure.pi fun i ↦ κ i (a i)
  measurable' := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_pi.symm isPiSystem_pi ?_
    rintro _ ⟨s, hs, rfl⟩
    simp_rw [Measure.pi_pi]
    refine Finset.measurable_fun_prod _ fun i _ ↦ ?_
    exact (Kernel.measurable_coe (κ i) (hs i (Set.mem_univ i))).comp (measurable_pi_apply i)

/-- Every `kernelPi κ` is a Markov kernel. -/
instance instIsMarkovKernelKernelPi {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (κ : ∀ i, Kernel (α i) (β i)) [∀ i, IsMarkovKernel (κ i)] :
    IsMarkovKernel (kernelPi κ) where
  isProbabilityMeasure a := by
    change IsProbabilityMeasure (Measure.pi fun i ↦ κ i (a i))
    infer_instance

/-- Pointwise evaluation of `kernelPi`. -/
theorem kernelPi_apply {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (κ : ∀ i, Kernel (α i) (β i)) [∀ i, IsMarkovKernel (κ i)] (a : ∀ i, α i) :
    kernelPi κ a = Measure.pi fun i ↦ κ i (a i) := by rfl

/-- Evaluation of `kernelPi` on product rectangles. -/
@[simp]
theorem kernelPi_pi {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (κ : ∀ i, Kernel (α i) (β i)) [∀ i, IsMarkovKernel (κ i)]
    (a : ∀ i, α i) (s : ∀ i, Set (β i)) :
    kernelPi κ a (Set.pi Set.univ s) = ∏ i, κ i (a i) (s i) := by
  rw [kernelPi_apply, Measure.pi_pi]

/-- Lebesgue integral against `kernelPi κ a` equals the integral against `Measure.pi`. -/
theorem lintegral_kernelPi {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (κ : ∀ i, Kernel (α i) (β i)) [∀ i, IsMarkovKernel (κ i)]
    (a : ∀ i, α i) (f : (∀ i, β i) → ℝ≥0∞) :
    ∫⁻ y, f y ∂kernelPi κ a = ∫⁻ y, f y ∂Measure.pi fun i ↦ κ i (a i) := by
  rw [kernelPi_apply]

/-- Marginal `a.e.` congruence for `kernelPi`: if `κ i =ᵐ[Φ.map (eval i)] κ' i` for all `i`,
then `kernelPi κ ∘ₘ Φ = kernelPi κ' ∘ₘ Φ`. -/
theorem kernelPi_congr_ae {ι : Type*} [Fintype ι] {α β : ι → Type*}
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    {κ κ' : ∀ i, Kernel (α i) (β i)} [∀ i, IsMarkovKernel (κ i)]
    [∀ i, IsMarkovKernel (κ' i)] (Φ : Measure (∀ i, α i))
    (h : ∀ i, κ i =ᵐ[Φ.map (Function.eval i)] κ' i) :
    kernelPi κ ∘ₘ Φ = kernelPi κ' ∘ₘ Φ := by
  refine Measure.comp_congr ?_
  have hae : ∀ i : ι, ∀ᵐ a ∂Φ, κ i (a i) = κ' i (a i) := fun i ↦
    ae_of_ae_map (measurable_pi_apply i).aemeasurable (h i)
  filter_upwards [eventually_all.2 hae] with a ha
  rw [kernelPi_apply, kernelPi_apply]
  congr 1
  exact funext ha

/-! ### Private measure-theoretic helpers -/

private theorem map_eq_dirac_of_preimage_singleton_eq_one {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (ρ : Measure α) [IsProbabilityMeasure ρ]
    {g : α → β} (hg : Measurable g) {t : β} (ht : ρ (g ⁻¹' {t}) = 1) :
    ρ.map g = Measure.dirac t := by
  ext s hs
  rw [Measure.map_apply hg hs, Measure.dirac_apply' _ hs]
  by_cases hts : t ∈ s
  · rw [Set.indicator_of_mem hts, Pi.one_apply]
    exact le_antisymm prob_le_one
      (ht ▸ measure_mono (Set.preimage_mono (Set.singleton_subset_iff.2 hts)))
  · rw [Set.indicator_of_notMem hts]
    have hle : ρ (g ⁻¹' {t}) ≤ ρ (g ⁻¹' s)ᶜ :=
      measure_mono fun x hx hxs ↦ hts ((Set.mem_preimage.1 hx) ▸ Set.mem_preimage.1 hxs)
    rw [ht, measure_compl (hg hs) (measure_ne_top _ _), measure_univ] at hle
    have hadd : 1 + ρ (g ⁻¹' s) ≤ 1 := by
      calc 1 + ρ (g ⁻¹' s)
          ≤ (1 - ρ (g ⁻¹' s)) + ρ (g ⁻¹' s) := by gcongr
        _ = 1 := tsub_add_cancel_of_le prob_le_one
    exact le_zero_iff.1
      ((ENNReal.add_le_add_iff_left ENNReal.one_lt_top.ne).1 (by simpa using hadd))

private theorem comp_map_eq_comap_comp {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (κ : Kernel β γ) (μ : Measure α) {f : α → β} (hf : Measurable f) :
    κ ∘ₘ (μ.map f) = (κ.comap f hf) ∘ₘ μ := by
  ext s hs
  rw [Measure.bind_apply hs κ.aemeasurable,
    Measure.bind_apply hs (Kernel.comap κ f hf).aemeasurable,
    lintegral_map (Kernel.measurable_coe κ hs) hf]
  rfl

private theorem map_two_dirac {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (c₁ c₂ : ℝ≥0∞) (x₁ x₂ : α) :
    (c₁ • Measure.dirac x₁ + c₂ • Measure.dirac x₂).map f =
      c₁ • Measure.dirac (f x₁) + c₂ • Measure.dirac (f x₂) := by
  rw [Measure.map_add _ _ hf, Measure.map_smul _ hf.aemeasurable,
    Measure.map_smul _ hf.aemeasurable, Measure.map_dirac' hf, Measure.map_dirac' hf]

private theorem two_dirac_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq α] (x₁ x₂ y : α) :
    ((2 : ℝ≥0∞)⁻¹ • Measure.dirac x₁ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac x₂) {y} =
      (if y = x₁ then (2 : ℝ≥0∞)⁻¹ else 0) + (if y = x₂ then (2 : ℝ≥0∞)⁻¹ else 0) := by
  rw [add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ (MeasurableSet.singleton y),
    Measure.dirac_apply' _ (MeasurableSet.singleton y), smul_eq_mul, smul_eq_mul]
  simp [Set.indicator, eq_comm]

private theorem cdfSummary_two_dirac_half {m : ℕ} (ν : ProbCube m) {v₀ v₁ v : Fin m → I}
    (hν : (ν : Measure (Fin m → I)) =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac v₀ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac v₁)
    (hv₀ : v₀ ≤ v) (hv₁ : ¬ v₁ ≤ v) :
    cdfSummary ν v = ⟨1 / 2, by norm_num, by norm_num⟩ := by
  ext1
  have hm : (ν : Measure (Fin m → I)) (Set.Iic v) = (2 : ℝ≥0∞)⁻¹ := by
    rw [hν, add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ measurableSet_Iic,
      Measure.dirac_apply' _ measurableSet_Iic]
    simp [Set.mem_Iic, hv₀, hv₁]
  rw [coe_cdfSummary, hm, ENNReal.toReal_inv]
  norm_num

private theorem cdfSummary_two_dirac_one {m : ℕ} (ν : ProbCube m) {v₀ v₁ v : Fin m → I}
    (hν : (ν : Measure (Fin m → I)) =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac v₀ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac v₁)
    (hv₀ : v₀ ≤ v) (hv₁ : v₁ ≤ v) : cdfSummary ν v = 1 := by
  ext1
  have hm : (ν : Measure (Fin m → I)) (Set.Iic v) = 1 := by
    rw [hν, add_apply, smul_apply, smul_apply, Measure.dirac_apply' _ measurableSet_Iic,
      Measure.dirac_apply' _ measurableSet_Iic]
    simp [Set.mem_Iic, hv₀, hv₁, ENNReal.inv_two_add_inv_two]
  rw [coe_cdfSummary, hm, ENNReal.toReal_one]
  rfl

private theorem condDistrib_two_dirac_cdf {m : ℕ} [DecidableEq I] [DecidableEq (Fin m → I)]
    (ν : ProbCube m) {v₀ v₁ w : Fin m → I}
    (hν : (ν : Measure (Fin m → I)) =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac v₀ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac v₁)
    {ψ₀ ψ₁ : I} (h0 : cdfSummary ν v₀ = ψ₀) (h1 : cdfSummary ν v₁ = ψ₁) :
    condDistrib id (cdfSummary ν) (ν : Measure _) ψ₀ {w} =
      ((2 : ℝ≥0∞)⁻¹ + (if ψ₀ = ψ₁ then (2 : ℝ≥0∞)⁻¹ else 0))⁻¹ *
        ((if w = v₀ then (2 : ℝ≥0∞)⁻¹ else 0) +
          (if ψ₀ = ψ₁ ∧ w = v₁ then (2 : ℝ≥0∞)⁻¹ else 0)) := by
  have hψ : Measurable (cdfSummary ν) := measurable_cdfSummary ν
  have hpair : Measurable (fun a ↦ (cdfSummary ν a, a)) := hψ.prodMk measurable_id
  have hmap_ne : ((ν : Measure (Fin m → I)).map (cdfSummary ν)) {ψ₀} ≠ 0 := by
    rw [hν, map_two_dirac hψ, two_dirac_singleton, h0]
    simp only [ite_true, ne_eq, add_eq_zero, not_and]
    intro h0'
    simp at h0'
  rw [condDistrib_apply_of_ne_zero hψ measurable_id ψ₀ hmap_ne]
  simp only [id_eq]
  rw [hν, map_two_dirac hψ, map_two_dirac hpair, Set.singleton_prod_singleton,
    two_dirac_singleton, two_dirac_singleton, h0, h1]
  simp [Prod.mk.injEq]

namespace CoordPartition

variable {n k : ℕ} (P : CoordPartition n k)

/-! ### Section 7 (part 2): Independent block conditional kernel & admissibility -/

/-- The conditionally independent product kernel on `Fin n → I` given scalar block summaries
`t : Fin k → I` and block marginals `ν : ∀ j : Fin k, ProbCube (P.blockSize j)`. -/
def indepCondKernel (ν : ∀ j : Fin k, ProbCube (P.blockSize j)) :
    Kernel (Fin k → I) (Fin n → I) :=
  (kernelPi fun j ↦ condDistrib id (cdfSummary (ν j)) (ν j : Measure _)).map P.piEquiv.symm

/-- Definitional unfolding of `indepCondKernel`. -/
theorem indepCondKernel_def (ν : ∀ j : Fin k, ProbCube (P.blockSize j)) :
    P.indepCondKernel ν =
      (kernelPi fun j ↦ condDistrib id (cdfSummary (ν j)) (ν j : Measure _)).map
        P.piEquiv.symm := by rfl

/-- `P.indepCondKernel ν` is a Markov kernel. -/
instance instIsMarkovKernelIndepCondKernel (ν : ∀ j : Fin k, ProbCube (P.blockSize j)) :
    IsMarkovKernel (P.indepCondKernel ν) :=
  Kernel.IsMarkovKernel.map _ P.piEquiv.symm.measurable

/-- Pointwise evaluation of `P.indepCondKernel ν`. -/
theorem indepCondKernel_apply (ν : ∀ j : Fin k, ProbCube (P.blockSize j)) (t : Fin k → I) :
    P.indepCondKernel ν t =
      (Measure.pi fun j ↦ condDistrib id (cdfSummary (ν j)) (ν j : Measure _) (t j)).map
        P.piEquiv.symm := by
  rw [indepCondKernel_def, Kernel.map_apply _ P.piEquiv.symm.measurable, kernelPi_apply]

/-- Marginal admissibility condition (`def:magma-operad`, `rem:magma`): every coordinate marginal
`(π_j)_* Φ` agrees with the CDF-summary pushforward `(Ψ_j)_* ν_j`. -/
def IsAdmissible (Φ : ProbCube k) (ν : ∀ j : Fin k, ProbCube (P.blockSize j)) : Prop :=
  ∀ j : Fin k, Φ.map (Function.eval j) = (ν j).map (cdfSummary (ν j))

/-- Unfolding `IsAdmissible`. -/
theorem isAdmissible_iff (Φ : ProbCube k) (ν : ∀ j : Fin k, ProbCube (P.blockSize j)) :
    P.IsAdmissible Φ ν ↔
      ∀ j : Fin k, Φ.map (Function.eval j) = (ν j).map (cdfSummary (ν j)) := by rfl

/-- Every disintegration pair `(P.skeleton μ, P.blockMeasure μ)` satisfies `IsAdmissible`
(by `rem:compatibility`). -/
@[simp]
theorem isAdmissible_skeleton_blockMeasure (μ : ProbCube n) :
    P.IsAdmissible (P.skeleton μ) (P.blockMeasure μ) :=
  P.map_eval_skeleton μ

/-- Fiber-support under admissibility: for `Φ`-a.e. `t : Fin k → I`, `P.indepCondKernel ν t`
is supported on the fiber `(fun u j ↦ cdfSummary (ν j) (P.blockProj j u)) ⁻¹' {t}`. -/
theorem ae_indepCondKernel_fiber_eq_one {Φ : ProbCube k}
    {ν : ∀ j : Fin k, ProbCube (P.blockSize j)} (hAdm : P.IsAdmissible Φ ν) :
    ∀ᵐ t ∂(Φ : Measure (Fin k → I)),
      P.indepCondKernel ν t ((fun u j ↦ cdfSummary (ν j) (P.blockProj j u)) ⁻¹' {t}) = 1 := by
  let ψ : ∀ j : Fin k, (Fin (P.blockSize j) → I) → I := fun j ↦ cdfSummary (ν j)
  let κ : ∀ j : Fin k, Kernel I (Fin (P.blockSize j) → I) :=
    fun j ↦ condDistrib id (ψ j) (ν j : Measure _)
  have hae_j : ∀ j : Fin k, ∀ᵐ t ∂(Φ : Measure (Fin k → I)),
      ((κ j).map (ψ j)) (t j) = Kernel.id (t j) := fun j ↦ by
    have hψ := measurable_cdfSummary (ν j)
    have hκ_id : (κ j).map (ψ j) =ᵐ[(ν j : Measure _).map (ψ j)] Kernel.id :=
      (condDistrib_comp hψ.aemeasurable aemeasurable_id hψ).symm.trans
        (condDistrib_self hψ.aemeasurable)
    have hmap : (Φ : Measure (Fin k → I)).map (Function.eval j) =
        (ν j : Measure _).map (ψ j) := by
      simpa [ProbabilityMeasure.toMeasure_map] using congrArg ProbabilityMeasure.toMeasure (hAdm j)
    have hmap_ae : (κ j).map (ψ j) =ᵐ[(Φ : Measure (Fin k → I)).map (Function.eval j)]
        Kernel.id := hmap ▸ hκ_id
    exact ae_of_ae_map
      (measurable_pi_apply j : Measurable (fun a : Fin k → I ↦ a j)).aemeasurable hmap_ae
  filter_upwards [eventually_all.2 hae_j] with t ht
  let fν : (Fin n → I) → (Fin k → I) := fun u j ↦ ψ j (P.blockProj j u)
  have hfν : Measurable fν :=
    measurable_pi_iff.2 fun j ↦ (measurable_cdfSummary (ν j)).comp (P.measurable_blockProj j)
  rw [indepCondKernel_apply,
    Measure.map_apply P.piEquiv.symm.measurable (hfν (MeasurableSet.singleton t)),
    show P.piEquiv.symm ⁻¹' (fν ⁻¹' {t}) = Set.pi Set.univ fun j ↦ (ψ j) ⁻¹' {t j} by
      ext v; simp [fν, funext_iff], Measure.pi_pi]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  have hψj := measurable_cdfSummary (ν j)
  have htj := ht j
  rw [Kernel.map_apply _ hψj, Kernel.id_apply] at htj
  simpa [Measure.map_apply hψj (MeasurableSet.singleton (t j))] using
    congrArg (fun m : Measure I ↦ m {t j}) htj

/-- Pushing `P.indepCondKernel ν` forward along `P.blockProj j` yields the `j`-th conditional
kernel composed with the `j`-th coordinate projection. -/
theorem indepCondKernel_map_blockProj (ν : ∀ j : Fin k, ProbCube (P.blockSize j)) (j : Fin k) :
    (P.indepCondKernel ν).map (P.blockProj j) =
      (condDistrib id (cdfSummary (ν j)) (ν j : Measure _)).comap
        (Function.eval j) (measurable_pi_apply j) := by
  ext t s hs
  rw [Kernel.map_apply' _ (P.measurable_blockProj j) t hs, indepCondKernel_apply,
    Measure.map_apply P.piEquiv.symm.measurable (P.measurable_blockProj j hs),
    Kernel.comap_apply',
    show P.piEquiv.symm ⁻¹' (P.blockProj j ⁻¹' s) = Function.eval j ⁻¹' s by ext v; simp,
    ← Measure.map_apply (measurable_pi_apply j) hs,
    (measurePreserving_eval
      (fun i ↦ condDistrib id (cdfSummary (ν i)) (ν i : Measure _) (t i)) j).map_eq]

/-! ### Section 7 (part 3): Combination map `combine`, well-definedness & equivariance -/

/-- The magma-operad combination map (`def:magma-operad`, Equation `(OP)`):
$\gamma(\Phi_k; \mu_1, \dots, \mu_k) := \int_{\mathbb{I}^k}
\bigl(\bigotimes_{j=1}^k \mu_j(\cdot \mid t_j)\bigr)\, d\Phi_k(t)$. -/
def combine (Φ : ProbCube k) (ν : ∀ j : Fin k, ProbCube (P.blockSize j)) : ProbCube n :=
  ⟨P.indepCondKernel ν ∘ₘ (Φ : Measure (Fin k → I)), inferInstance⟩

/-- Definitional unfolding of `combine`. -/
theorem combine_def (Φ : ProbCube k) (ν : ∀ j : Fin k, ProbCube (P.blockSize j)) :
    P.combine Φ ν = ⟨P.indepCondKernel ν ∘ₘ (Φ : Measure (Fin k → I)), inferInstance⟩ := by rfl

/-- Underlying measure of `P.combine Φ ν`. -/
@[simp]
theorem toMeasure_combine (Φ : ProbCube k) (ν : ∀ j : Fin k, ProbCube (P.blockSize j)) :
    (P.combine Φ ν : Measure (Fin n → I)) =
      P.indepCondKernel ν ∘ₘ (Φ : Measure (Fin k → I)) := by rfl

/-- Lebesgue integral against `P.combine Φ ν`. -/
theorem lintegral_combine (Φ : ProbCube k) (ν : ∀ j : Fin k, ProbCube (P.blockSize j))
    {f : (Fin n → I) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u, f u ∂(P.combine Φ ν : Measure (Fin n → I)) =
      ∫⁻ t, ∫⁻ u, f u ∂P.indepCondKernel ν t ∂(Φ : Measure (Fin k → I)) := by
  rw [toMeasure_combine]
  exact Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable

/-- Bochner integral against `P.combine Φ ν`. -/
theorem integral_combine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : ProbCube k) (ν : ∀ j : Fin k, ProbCube (P.blockSize j))
    {f : (Fin n → I) → E} (hf : Integrable f (P.combine Φ ν : Measure (Fin n → I))) :
    ∫ u, f u ∂(P.combine Φ ν : Measure (Fin n → I)) =
      ∫ t, ∫ u, f u ∂P.indepCondKernel ν t ∂(Φ : Measure (Fin k → I)) := by
  rw [toMeasure_combine, Measure.comp_eq_comp_const_apply, ProbabilityTheory.Kernel.integral_comp]
  · simp [Kernel.const_apply]
  · simpa [Kernel.comp_apply, Kernel.const_apply] using hf

/-- Well-definedness on equivalence classes (`rem:magma`): on admissible inputs `(Φ, ν)`,
replacing each conditional kernel `condDistrib id (cdfSummary (ν j)) (ν j : Measure _)` by any
`(ν j).map (cdfSummary (ν j))`-a.e. equal Markov kernel `κ j` leaves `combine` unchanged. -/
theorem combine_kernel_congr_ae {Φ : ProbCube k} {ν : ∀ j : Fin k, ProbCube (P.blockSize j)}
    (hAdm : P.IsAdmissible Φ ν) (κ : ∀ j : Fin k, Kernel I (Fin (P.blockSize j) → I))
    [∀ j, IsMarkovKernel (κ j)]
    (hκ : ∀ j : Fin k,
      κ j =ᵐ[(ν j : Measure _).map (cdfSummary (ν j))]
        condDistrib id (cdfSummary (ν j)) (ν j : Measure _)) :
    ((kernelPi κ).map P.piEquiv.symm) ∘ₘ (Φ : Measure (Fin k → I)) =
      (P.combine Φ ν : Measure (Fin n → I)) := by
  have hΦ : ∀ j : Fin k, κ j =ᵐ[(Φ : Measure (Fin k → I)).map (Function.eval j)]
      condDistrib id (cdfSummary (ν j)) (ν j : Measure _) := fun j ↦ by
    have hmap : (Φ : Measure (Fin k → I)).map (Function.eval j) =
        (ν j : Measure _).map (cdfSummary (ν j)) := by
      simpa [ProbabilityMeasure.toMeasure_map] using congrArg ProbabilityMeasure.toMeasure (hAdm j)
    rw [hmap]
    exact hκ j
  rw [toMeasure_combine, indepCondKernel_def,
    ← Measure.map_comp _ _ P.piEquiv.symm.measurable,
    ← Measure.map_comp _ _ P.piEquiv.symm.measurable,
    kernelPi_congr_ae (Φ : Measure (Fin k → I)) hΦ]

/-- Reindex the blocks of `P` along a permutation `τ : Equiv.Perm (Fin k)`:
new block `j` is `P.blocks (τ.symm j)`. -/
def permuteBlocks (τ : Equiv.Perm (Fin k)) : CoordPartition n k where
  blocks j := P.blocks (τ.symm j)
  nonempty j := P.nonempty (τ.symm j)
  pairwiseDisjoint _ _ h := P.disjoint_blocks (τ.symm.injective.ne h)
  cover := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    obtain ⟨j, hj⟩ := P.exists_mem_blocks i
    exact ⟨τ j, by simpa using hj⟩

/-- Unfolding `(P.permuteBlocks τ).blocks`. -/
@[simp]
theorem permuteBlocks_blocks (τ : Equiv.Perm (Fin k)) (j : Fin k) :
    (P.permuteBlocks τ).blocks j = P.blocks (τ.symm j) := by
  rfl

/-- Block sizes under `permuteBlocks`. -/
@[simp]
theorem permuteBlocks_blockSize (τ : Equiv.Perm (Fin k)) (j : Fin k) :
    (P.permuteBlocks τ).blockSize j = P.blockSize (τ.symm j) := by
  rw [blockSize_def, permuteBlocks_blocks, blockSize_def]

/-- Canonical rank inside `P.blocks j` for any coordinate `i ∈ P.blocks j`. -/
private def blockRank (i : Fin n) (j : Fin k) (hi : i ∈ P.blocks j) : Fin (P.blockSize j) :=
  Fin.cast (congrArg P.blockSize ((P.coordEquiv_apply_fst i).trans (P.blockIndex_eq_iff.2 hi)))
    (P.coordEquiv i).2

private theorem coordAt_blockRank (i : Fin n) (j : Fin k) (hi : i ∈ P.blocks j) :
    P.coordAt j (P.blockRank i j hi) = i := by
  rw [← P.coordEquiv_symm_apply ⟨j, P.blockRank i j hi⟩]
  have hidx : (P.coordEquiv i).1 = j :=
    (P.coordEquiv_apply_fst i).trans (P.blockIndex_eq_iff.2 hi)
  have hpair : (⟨j, P.blockRank i j hi⟩ : (j' : Fin k) × Fin (P.blockSize j')) =
      P.coordEquiv i := by
    change (⟨j, Fin.cast (congrArg P.blockSize hidx) (P.coordEquiv i).2⟩ :
      (j' : Fin k) × Fin (P.blockSize j')) = P.coordEquiv i
    cases hidx
    rfl
  rw [hpair, P.coordEquiv.symm_apply_apply]

private theorem coordAt_injective (j : Fin k) : Function.Injective (P.coordAt j) := fun r₁ r₂ h ↦ by
  rw [← P.coordEquiv_symm_apply ⟨j, r₁⟩, ← P.coordEquiv_symm_apply ⟨j, r₂⟩] at h
  exact Fin.ext
    (congrArg (fun p : (j' : Fin k) × Fin (P.blockSize j') ↦ (p.2 : ℕ))
      (P.coordEquiv.symm.injective h))

/-- Canonical rank bijection between two equal blocks `P.blocks jP = Q.blocks jQ`, constructed
strictly from `Objects` public API. -/
private def blockRankEquiv {Q : CoordPartition n k} {jP jQ : Fin k}
    (h : P.blocks jP = Q.blocks jQ) : Fin (P.blockSize jP) ≃ Fin (Q.blockSize jQ) where
  toFun r := Q.blockRank (P.coordAt jP r) jQ (h ▸ P.coordAt_mem jP r)
  invFun s := P.blockRank (Q.coordAt jQ s) jP (h.symm ▸ Q.coordAt_mem jQ s)
  left_inv r := P.coordAt_injective jP (by rw [P.coordAt_blockRank, Q.coordAt_blockRank])
  right_inv s := Q.coordAt_injective jQ (by rw [Q.coordAt_blockRank, P.coordAt_blockRank])

private theorem coordAt_blockRankEquiv {Q : CoordPartition n k} {jP jQ : Fin k}
    (h : P.blocks jP = Q.blocks jQ) (r : Fin (P.blockSize jP)) :
    Q.coordAt jQ (P.blockRankEquiv h r) = P.coordAt jP r :=
  Q.coordAt_blockRank (P.coordAt jP r) jQ (h ▸ P.coordAt_mem jP r)

/-- Coordinate transport between equal blocks `P.blocks jP = Q.blocks jQ` as a measurable
equivalence `(Fin (Q.blockSize jQ) → I) ≃ᵐ (Fin (P.blockSize jP) → I)`. -/
def blockTransport {Q : CoordPartition n k} {jP jQ : Fin k}
    (h : P.blocks jP = Q.blocks jQ) :
    (Fin (Q.blockSize jQ) → I) ≃ᵐ (Fin (P.blockSize jP) → I) :=
  MeasurableEquiv.piCongrLeft (fun _ ↦ I) (P.blockRankEquiv h).symm

/-- `blockTransport` intertwines block projections. -/
@[simp]
theorem blockTransport_blockProj {Q : CoordPartition n k} {jP jQ : Fin k}
    (h : P.blocks jP = Q.blocks jQ) (u : Fin n → I) :
    P.blockTransport h (Q.blockProj jQ u) = P.blockProj jP u := by
  ext r
  simp [blockTransport, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft,
    P.coordAt_blockRankEquiv h r]

private theorem blockTransport_le_iff {Q : CoordPartition n k} {jP jQ : Fin k}
    (h : P.blocks jP = Q.blocks jQ) (v₁ v₂ : Fin (Q.blockSize jQ) → I) :
    P.blockTransport h v₁ ≤ P.blockTransport h v₂ ↔ v₁ ≤ v₂ := by
  refine ⟨fun hv s ↦ ?_, fun hv r ↦ ?_⟩
  · simpa [blockTransport, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft] using
      hv ((P.blockRankEquiv h).symm s)
  · simpa [blockTransport, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft] using
      hv (P.blockRankEquiv h r)

private theorem cdfSummary_map_blockTransport {Q : CoordPartition n k} {jP jQ : Fin k}
    (h : P.blocks jP = Q.blocks jQ) (νQ : ProbCube (Q.blockSize jQ)) :
    cdfSummary (νQ.map (P.blockTransport h)) ∘ P.blockTransport h = cdfSummary νQ := by
  funext v
  ext1
  simp only [Function.comp_apply, coe_cdfSummary, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_apply (P.blockTransport h).measurable measurableSet_Iic]
  congr 2
  ext w
  simp [Set.mem_preimage, Set.mem_Iic, P.blockTransport_le_iff h]

/-- Admissibility is invariant under block-index permutations `τ : Equiv.Perm (Fin k)`. -/
theorem isAdmissible_permuteBlocks (τ : Equiv.Perm (Fin k))
    (Φ : ProbCube k) (ν : ∀ j : Fin k, ProbCube (P.blockSize j)) :
    (P.permuteBlocks τ).IsAdmissible
        (Φ.map (fun t j ↦ t (τ.symm j)))
        (fun j ↦ (ν (τ.symm j)).map
          ((P.permuteBlocks τ).blockTransport (P.permuteBlocks_blocks τ j))) ↔
      P.IsAdmissible Φ ν := by
  have hcdf : ∀ j : Fin k,
      ((ν (τ.symm j)).map ((P.permuteBlocks τ).blockTransport (P.permuteBlocks_blocks τ j))).map
          (cdfSummary ((ν (τ.symm j)).map
            ((P.permuteBlocks τ).blockTransport (P.permuteBlocks_blocks τ j)))) =
        (ν (τ.symm j)).map (cdfSummary (ν (τ.symm j))) := fun j ↦ by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (measurable_cdfSummary _)
        ((P.permuteBlocks τ).blockTransport (P.permuteBlocks_blocks τ j)).measurable,
      cdfSummary_map_blockTransport]
  have hΦ : ∀ j : Fin k,
      (Φ.map (fun t j' ↦ t (τ.symm j'))).map (Function.eval j) =
        Φ.map (Function.eval (τ.symm j)) := fun j ↦ by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    exact Measure.map_map (measurable_pi_apply j : Measurable (Function.eval j : (Fin k → I) → I))
      (measurable_pi_iff.2 fun i ↦ measurable_pi_apply (τ.symm i))
  constructor
  · intro hAdm j
    have hj := hAdm (τ j)
    rw [hΦ (τ j), hcdf (τ j), τ.symm_apply_apply] at hj
    exact hj
  · intro hAdm j
    rw [hΦ j, hcdf j]
    exact hAdm (τ.symm j)

/-- Permutation equivariance (`def:magma-operad`, symmetric partial composition):
permuting the `k` blocks of `P`, the coordinates of the skeleton `Φ`, and the block marginals `ν`
by `τ : Equiv.Perm (Fin k)` leaves the combined measure `combine` invariant on admissible inputs. -/
theorem combine_perm (τ : Equiv.Perm (Fin k)) {Φ : ProbCube k}
    {ν : ∀ j : Fin k, ProbCube (P.blockSize j)} (hAdm : P.IsAdmissible Φ ν) :
    (P.permuteBlocks τ).combine
        (Φ.map (fun t j ↦ t (τ.symm j)))
        (fun j ↦ (ν (τ.symm j)).map
          ((P.permuteBlocks τ).blockTransport (P.permuteBlocks_blocks τ j))) =
      P.combine Φ ν := by
  let P' := P.permuteBlocks τ
  let φ : ∀ j : Fin k,
      (Fin (P.blockSize (τ.symm j)) → I) ≃ᵐ (Fin (P'.blockSize j) → I) :=
    fun j ↦ P'.blockTransport (P.permuteBlocks_blocks τ j)
  let ν' : ∀ j : Fin k, ProbCube (P'.blockSize j) := fun j ↦ (ν (τ.symm j)).map (φ j)
  let κ : ∀ j : Fin k, Kernel I (Fin (P.blockSize j) → I) :=
    fun j ↦ condDistrib id (cdfSummary (ν j)) (ν j : Measure _)
  let κ' : ∀ j : Fin k, Kernel I (Fin (P'.blockSize j) → I) :=
    fun j ↦ (κ (τ.symm j)).map (φ j)
  have hκ'_markov : ∀ j : Fin k, IsMarkovKernel (κ' j) := fun j ↦
    Kernel.IsMarkovKernel.map _ (φ j).measurable
  have hκ'_ae : ∀ j : Fin k,
      κ' j =ᵐ[(ν' j : Measure _).map (cdfSummary (ν' j))]
        condDistrib id (cdfSummary (ν' j)) (ν' j : Measure _) := fun j ↦ by
    have hX_eq : cdfSummary (ν' j) ∘ ⇑(φ j) = cdfSummary (ν (τ.symm j)) :=
      P'.cdfSummary_map_blockTransport (P.permuteBlocks_blocks τ j) (ν (τ.symm j))
    have hmap_cdf : (ν' j : Measure _).map (cdfSummary (ν' j)) =
        (ν (τ.symm j) : Measure _).map (cdfSummary (ν (τ.symm j))) := by
      change ((ν (τ.symm j) : Measure _).map (φ j)).map (cdfSummary (ν' j)) = _
      rw [Measure.map_map (measurable_cdfSummary _) (φ j).measurable, hX_eq]
    have hcd := condDistrib_map (ν := (ν (τ.symm j) : Measure _)) (f := ⇑(φ j))
      (Y := id) (X := cdfSummary (ν' j))
      (measurable_cdfSummary _).aemeasurable aemeasurable_id (φ j).measurable.aemeasurable
    rw [hX_eq] at hcd
    have hcomp : condDistrib (id ∘ ⇑(φ j)) (cdfSummary (ν (τ.symm j)))
        (ν (τ.symm j) : Measure _) =ᵐ[
          (ν (τ.symm j) : Measure _).map (cdfSummary (ν (τ.symm j)))] κ' j :=
      condDistrib_comp (measurable_cdfSummary _).aemeasurable aemeasurable_id (φ j).measurable
    rw [hmap_cdf]
    exact (hcd.trans hcomp).symm
  have hAdm' : P'.IsAdmissible (Φ.map (fun t j ↦ t (τ.symm j))) ν' :=
    (P.isAdmissible_permuteBlocks τ Φ ν).2 hAdm
  have hcomb_eq := P'.combine_kernel_congr_ae hAdm' κ' hκ'_ae
  apply ProbabilityMeasure.toMeasure_injective
  change (P'.combine (Φ.map (fun t j ↦ t (τ.symm j))) ν' : Measure (Fin n → I)) =
    (P.combine Φ ν : Measure (Fin n → I))
  rw [← hcomb_eq]
  have hperm_meas : Measurable (fun (t : Fin k → I) j ↦ t (τ.symm j)) :=
    measurable_pi_iff.2 fun j ↦ measurable_pi_apply (τ.symm j)
  rw [ProbabilityMeasure.toMeasure_map, comp_map_eq_comap_comp _ _ hperm_meas, toMeasure_combine]
  refine Measure.comp_congr (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Kernel.comap_apply, Kernel.map_apply _ P'.piEquiv.symm.measurable, kernelPi_apply,
    indepCondKernel_apply]
  have hpi_push :
      (Measure.pi fun j ↦ κ' j (t (τ.symm j))).map P'.piEquiv.symm =
        ((Measure.pi fun j ↦ κ (τ.symm j) (t (τ.symm j))).map
          (fun w j ↦ φ j (w j))).map P'.piEquiv.symm := by
    congr 1
    rw [Measure.pi_map_pi fun j ↦ (φ j).measurable.aemeasurable]
    congr 1; funext j; exact Kernel.map_apply _ (φ j).measurable (t (τ.symm j))
  have hφ_meas : Measurable (fun (w : ∀ j, Fin (P.blockSize (τ.symm j)) → I) j ↦ φ j (w j)) :=
    measurable_pi_iff.2 fun j ↦ (φ j).measurable.comp (measurable_pi_apply j)
  rw [hpi_push, Measure.map_map P'.piEquiv.symm.measurable hφ_meas]
  let eL := MeasurableEquiv.piCongrLeft (fun j ↦ Fin (P.blockSize j) → I) τ.symm
  have hcomp_eq :
      ⇑P'.piEquiv.symm ∘ (fun w : ∀ j, Fin (P.blockSize (τ.symm j)) → I ↦ fun j ↦ φ j (w j)) =
        P.piEquiv.symm ∘ eL := by
    funext w
    apply P'.piEquiv.injective
    funext j
    dsimp only [Function.comp_apply]
    rw [P'.piEquiv.apply_symm_apply, P'.piEquiv_apply,
      ← P'.blockTransport_blockProj (P.permuteBlocks_blocks τ j),
      P.blockProj_piEquiv_symm (eL w) (τ.symm j)]
    change φ j (w j) = φ j ((eL w) (τ.symm j))
    congr 1
    exact (Equiv.piCongrLeft_apply_apply (fun j ↦ Fin (P.blockSize j) → I) τ.symm w j).symm
  rw [hcomp_eq, ← Measure.map_map P.piEquiv.symm.measurable eL.measurable,
    Measure.pi_map_piCongrLeft τ.symm (fun j ↦ κ j (t j))]

/-! ### Section 8: Renormalization operator and Proposition `prop:asym` -/

/-- The renormalization operator $R_{\mathcal{I}} := \gamma \circ \Delta_{\mathcal{I}}$:
compresses `μ` to `(P.skeleton μ, P.blockMeasure μ)` and reconstructs via conditionally
independent combination. -/
def renorm (μ : ProbCube n) : ProbCube n :=
  P.combine (P.skeleton μ) (P.blockMeasure μ)

/-- Definitional unfolding of `renorm`. -/
theorem renorm_def (μ : ProbCube n) :
    P.renorm μ = P.combine (P.skeleton μ) (P.blockMeasure μ) := by rfl

/-- Underlying measure of `P.renorm μ`. -/
@[simp]
theorem toMeasure_renorm (μ : ProbCube n) :
    (P.renorm μ : Measure (Fin n → I)) =
      P.indepCondKernel (P.blockMeasure μ) ∘ₘ (P.skeleton μ : Measure (Fin k → I)) := by rfl

/-- Membership in the image $\mathrm{im}(\gamma)$ of the partial combination map on admissible
inputs. -/
def InCombineRange (μ : ProbCube n) : Prop :=
  ∃ (Φ : ProbCube k) (ν : ∀ j : Fin k, ProbCube (P.blockSize j)),
    P.IsAdmissible Φ ν ∧ P.combine Φ ν = μ

/-- Unfolding `InCombineRange`. -/
theorem inCombineRange_iff (μ : ProbCube n) :
    P.InCombineRange μ ↔
      ∃ (Φ : ProbCube k) (ν : ∀ j : Fin k, ProbCube (P.blockSize j)),
        P.IsAdmissible Φ ν ∧ P.combine Φ ν = μ := by rfl

/-- **Proposition `prop:asym` (i), block marginals** (`Disco___1.tex:449-458`):
combining an admissible pair `(Φ, ν)` preserves all block marginals. -/
theorem blockMeasure_combine_of_isAdmissible {Φ : ProbCube k}
    {ν : ∀ j : Fin k, ProbCube (P.blockSize j)} (hAdm : P.IsAdmissible Φ ν) :
    P.blockMeasure (P.combine Φ ν) = ν := by
  funext j
  apply ProbabilityMeasure.toMeasure_injective
  rw [toMeasure_blockMeasure, toMeasure_combine,
    Measure.map_comp _ _ (P.measurable_blockProj j),
    P.indepCondKernel_map_blockProj ν j, ← comp_map_eq_comap_comp]
  have hmap : (Φ : Measure (Fin k → I)).map (Function.eval j) =
      (ν j : Measure _).map (cdfSummary (ν j)) := by
    simpa [ProbabilityMeasure.toMeasure_map] using congrArg ProbabilityMeasure.toMeasure (hAdm j)
  rw [hmap, condDistrib_comp_map (measurable_cdfSummary _).aemeasurable aemeasurable_id,
    Measure.map_id]

/-- **Proposition `prop:asym` (i), skeleton** (`Disco___1.tex:449-458`):
combining an admissible pair `(Φ, ν)` preserves the skeleton measure `Φ`. -/
theorem skeleton_combine_of_isAdmissible {Φ : ProbCube k}
    {ν : ∀ j : Fin k, ProbCube (P.blockSize j)} (hAdm : P.IsAdmissible Φ ν) :
    P.skeleton (P.combine Φ ν) = Φ := by
  have hbm : P.blockMeasure (P.combine Φ ν) = ν := P.blockMeasure_combine_of_isAdmissible hAdm
  let fν : (Fin n → I) → (Fin k → I) := fun u j ↦ cdfSummary (ν j) (P.blockProj j u)
  have hfν : Measurable fν :=
    measurable_pi_iff.2 fun j ↦ (measurable_cdfSummary (ν j)).comp (P.measurable_blockProj j)
  have hjs : P.jointSummary (P.combine Φ ν) = fν := by
    funext u j; simp [fν, jointSummary_apply, hbm]
  apply ProbabilityMeasure.toMeasure_injective
  rw [toMeasure_skeleton, toMeasure_combine,
    Measure.map_comp _ _ (P.measurable_jointSummary _), hjs]
  have hae : (P.indepCondKernel ν).map fν =ᵐ[(Φ : Measure (Fin k → I))] Kernel.id := by
    filter_upwards [P.ae_indepCondKernel_fiber_eq_one hAdm] with t ht
    rw [Kernel.map_apply _ hfν, Kernel.id_apply]
    exact map_eq_dirac_of_preimage_singleton_eq_one (P.indepCondKernel ν t) hfν ht
  rw [Measure.comp_congr hae, Measure.id_comp]

/-- Conditional kernel identity from the proof of `prop:asym` (i) (`Disco___1.tex:478-479`):
for an admissible input `(Φ, ν)`, the regular conditional distribution of `P.combine Φ ν`
along its joint CDF summary agrees `Φ`-a.e. with `P.indepCondKernel ν`. -/
theorem condDistrib_combine_of_isAdmissible {Φ : ProbCube k}
    {ν : ∀ j : Fin k, ProbCube (P.blockSize j)} (hAdm : P.IsAdmissible Φ ν) :
    condDistrib id (P.jointSummary (P.combine Φ ν)) (P.combine Φ ν : Measure (Fin n → I)) =ᵐ[
      (Φ : Measure (Fin k → I))] P.indepCondKernel ν := by
  have hbm : P.blockMeasure (P.combine Φ ν) = ν := P.blockMeasure_combine_of_isAdmissible hAdm
  have hsk : P.skeleton (P.combine Φ ν) = Φ := P.skeleton_combine_of_isAdmissible hAdm
  have hmap_sk : (P.combine Φ ν : Measure (Fin n → I)).map (P.jointSummary (P.combine Φ ν)) =
      (Φ : Measure (Fin k → I)) := by
    simpa [toMeasure_skeleton] using congrArg ProbabilityMeasure.toMeasure hsk
  rw [← hmap_sk, condDistrib_ae_eq_iff_measure_eq_compProd
    (P.measurable_jointSummary _).aemeasurable aemeasurable_id, hmap_sk]
  ext s hs
  have hjs : P.jointSummary (P.combine Φ ν) =
      fun u j ↦ cdfSummary (ν j) (P.blockProj j u) := by
    funext u j; simp [jointSummary_apply, hbm]
  rw [Measure.map_apply ((P.measurable_jointSummary _).prodMk measurable_id) hs,
    Measure.compProd_apply hs, toMeasure_combine,
    Measure.bind_apply (((P.measurable_jointSummary _).prodMk measurable_id) hs)
      (Kernel.aemeasurable _)]
  refine lintegral_congr_ae ?_
  filter_upwards [P.ae_indepCondKernel_fiber_eq_one hAdm] with t ht
  rw [← hjs] at ht
  refine measure_congr ?_
  have hae_fib : ∀ᵐ u ∂P.indepCondKernel ν t, P.jointSummary (P.combine Φ ν) u = t := by
    rw [ae_iff]
    change P.indepCondKernel ν t (P.jointSummary (P.combine Φ ν) ⁻¹' {t})ᶜ = 0
    rw [measure_compl ((P.measurable_jointSummary _) (MeasurableSet.singleton t))
      (measure_ne_top _ _), ht, measure_univ, tsub_self]
  filter_upwards [hae_fib] with u hu
  simp only [Set.mem_preimage, id_eq, hu]

/-- Equivalence between marginal admissibility and the image of disintegration:
`(Φ, ν)` is admissible if and only if `(ν, Φ) = (P.blockMeasure μ, P.skeleton μ)` for some
`μ : ProbCube n`. -/
theorem isAdmissible_iff_exists_disintegrate (Φ : ProbCube k)
    (ν : ∀ j : Fin k, ProbCube (P.blockSize j)) :
    P.IsAdmissible Φ ν ↔ ∃ μ : ProbCube n, P.blockMeasure μ = ν ∧ P.skeleton μ = Φ := by
  refine ⟨fun hAdm ↦ ⟨P.combine Φ ν, P.blockMeasure_combine_of_isAdmissible hAdm,
    P.skeleton_combine_of_isAdmissible hAdm⟩, ?_⟩
  rintro ⟨μ, rfl, rfl⟩
  exact P.isAdmissible_skeleton_blockMeasure μ

/-- Renormalization preserves all block marginals (`prop:asym`). -/
@[simp]
theorem blockMeasure_renorm (μ : ProbCube n) :
    P.blockMeasure (P.renorm μ) = P.blockMeasure μ :=
  P.blockMeasure_combine_of_isAdmissible (P.isAdmissible_skeleton_blockMeasure μ)

/-- Renormalization preserves the skeleton measure (`prop:asym`). -/
@[simp]
theorem skeleton_renorm (μ : ProbCube n) :
    P.skeleton (P.renorm μ) = P.skeleton μ :=
  P.skeleton_combine_of_isAdmissible (P.isAdmissible_skeleton_blockMeasure μ)

/-- Renormalization is idempotent:
$R_{\mathcal{I}}(R_{\mathcal{I}}(\mu)) = R_{\mathcal{I}}(\mu)$. -/
@[simp]
theorem renorm_idempotent (μ : ProbCube n) :
    P.renorm (P.renorm μ) = P.renorm μ := by
  rw [renorm_def, P.skeleton_renorm μ, P.blockMeasure_renorm μ, ← renorm_def]

/-- Characterization of the combination range (`prop:asym` (ii)):
`μ ∈ im(γ)` if and only if `P.renorm μ = μ`. -/
theorem inCombineRange_iff_renorm_eq (μ : ProbCube n) :
    P.InCombineRange μ ↔ P.renorm μ = μ := by
  refine ⟨?_, fun h ↦ ⟨P.skeleton μ, P.blockMeasure μ, P.isAdmissible_skeleton_blockMeasure μ, h⟩⟩
  rintro ⟨Φ, ν, hAdm, rfl⟩
  rw [renorm_def, P.skeleton_combine_of_isAdmissible hAdm,
    P.blockMeasure_combine_of_isAdmissible hAdm]

/-- Conditional-kernel characterization of fixed points of `renorm` (`prop:asym` (ii),
`Disco___1.tex:491-496`): `P.renorm μ = μ` if and only if the true regular conditional
distribution of `μ` along `P.jointSummary μ` agrees `P.skeleton μ`-a.e. with the conditionally
independent product kernel `P.indepCondKernel (P.blockMeasure μ)`. -/
theorem renorm_eq_self_iff_condDistrib_ae (μ : ProbCube n) :
    P.renorm μ = μ ↔
      condDistrib id (P.jointSummary μ) (μ : Measure (Fin n → I)) =ᵐ[
        (P.skeleton μ : Measure (Fin k → I))] P.indepCondKernel (P.blockMeasure μ) := by
  constructor
  · intro h
    have hc := P.condDistrib_combine_of_isAdmissible (P.isAdmissible_skeleton_blockMeasure μ)
    rwa [← renorm_def, h] at hc
  · intro h
    have hmap_sk : (μ : Measure (Fin n → I)).map (P.jointSummary μ) =
        (P.skeleton μ : Measure (Fin k → I)) := (P.toMeasure_skeleton μ).symm
    rw [← hmap_sk, condDistrib_ae_eq_iff_measure_eq_compProd
      (P.measurable_jointSummary μ).aemeasurable aemeasurable_id, hmap_sk] at h
    simp only [id_eq] at h
    have hsnd := congrArg Measure.snd h
    have hpair : Measurable (fun u ↦ (P.jointSummary μ u, u)) :=
      (P.measurable_jointSummary μ).prodMk measurable_id
    have hL : ((μ : Measure (Fin n → I)).map (fun u ↦ (P.jointSummary μ u, u))).snd =
        (μ : Measure (Fin n → I)) := by
      rw [Measure.snd, Measure.map_map measurable_snd hpair]
      exact Measure.map_id
    apply ProbabilityMeasure.toMeasure_injective
    rw [toMeasure_renorm, ← Measure.snd_compProd, ← hsnd, hL]

/-! ### Section 11 (bullet 4): Strict inclusion $\mathrm{im}(\gamma) \subsetneq \mathcal{P}_n$ -/

/-- **Strict inclusion** (`Section 11 bullet 4`, `Disco___1.tex:587-590`): for every non-trivial
partition (`2 ≤ k` and at least one block `j₀` of size `≥ 2`), there exists `μ : ProbCube n`
with `P.renorm μ ≠ μ` and `μ ∉ im(γ)`. -/
theorem exists_not_inCombineRange (hk : 2 ≤ k) (hblock : ∃ j₀ : Fin k, 2 ≤ P.blockSize j₀) :
    ∃ μ : ProbCube n, P.renorm μ ≠ μ ∧ ¬ P.InCombineRange μ := by
  classical
  obtain ⟨j₀, hj₀⟩ := hblock
  obtain ⟨j₁, hj₁⟩ : ∃ j₁ : Fin k, j₁ ≠ j₀ := by
    by_cases h0 : j₀ = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [h0, Fin.ext_iff] at h⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
  obtain ⟨a, ha, b, hb, hab⟩ :=
    Finset.one_lt_card.1 (show 1 < (P.blocks j₀).card by rw [← P.blockSize_def j₀]; omega)
  obtain ⟨c, hc⟩ := P.nonempty j₁
  have hc_not_j₀ : c ∉ P.blocks j₀ := Finset.disjoint_left.1 (P.disjoint_blocks hj₁) hc
  have hca : c ≠ a := fun h ↦ hc_not_j₀ (h ▸ ha)
  have hcb : c ≠ b := fun h ↦ hc_not_j₀ (h ▸ hb)
  have hdisj_coord : ∀ {j j' : Fin k}, j ≠ j' → ∀ s {x : Fin n},
      x ∈ P.blocks j' → P.coordAt j s ≠ x := fun {j _} hne s _ hx h ↦
    Finset.disjoint_left.1 (P.disjoint_blocks hne) (P.coordAt_mem j s) (h ▸ hx)
  let p : Fin n → I := fun i ↦ if i = b then 1 else 0
  let q : Fin n → I := fun i ↦ if i = a ∨ i = c then 1 else 0
  let r : Fin n → I := fun i ↦ if i = a then 1 else 0
  have hrp : r ≠ p := fun h ↦ by have h0 := congrFun h a; simp [r, p, hab] at h0
  have hrq : r ≠ q := fun h ↦ by have h0 := congrFun h c; simp [r, q, hca] at h0
  have h_not_q_p_0 : ¬ P.blockProj j₀ q ≤ P.blockProj j₀ p := fun h ↦ by
    have hle := h (P.blockRank a j₀ ha)
    simp only [blockProj_apply, P.coordAt_blockRank, q, p, hab, ite_false, ite_true,
      true_or] at hle
    exact absurd (Subtype.coe_le_coe.2 hle) (by norm_num)
  have h_not_p_q_0 : ¬ P.blockProj j₀ p ≤ P.blockProj j₀ q := fun h ↦ by
    have hle := h (P.blockRank b j₀ hb)
    simp only [blockProj_apply, P.coordAt_blockRank, p, q, hab.symm, hcb.symm, or_self,
      ite_false, ite_true] at hle
    exact absurd (Subtype.coe_le_coe.2 hle) (by norm_num)
  have h_p0_ne_q0 : P.blockProj j₀ p ≠ P.blockProj j₀ q := fun h ↦ h_not_p_q_0 h.le
  have h_r0_eq_q0 : P.blockProj j₀ r = P.blockProj j₀ q := by
    ext s; simp [blockProj_apply, r, q, hdisj_coord hj₁.symm s hc]
  have h_p1_zero : P.blockProj j₁ p = fun _ ↦ 0 := by
    ext s; simp [blockProj_apply, p, hdisj_coord hj₁ s hb]
  have h_r1_zero : P.blockProj j₁ r = fun _ ↦ 0 := by
    ext s; simp [blockProj_apply, r, hdisj_coord hj₁ s ha]
  have h_p1_le_q1 : P.blockProj j₁ p ≤ P.blockProj j₁ q := by
    rw [h_p1_zero]; exact fun _ ↦ unitInterval.nonneg _
  have h_not_q1_p1 : ¬ P.blockProj j₁ q ≤ P.blockProj j₁ p := fun h ↦ by
    have hle := h (P.blockRank c j₁ hc)
    rw [h_p1_zero] at hle
    simp only [blockProj_apply, P.coordAt_blockRank, q, or_true, ite_true] at hle
    exact absurd (Subtype.coe_le_coe.2 hle) (by norm_num)
  have h_other_zero : ∀ j : Fin k, j ≠ j₀ → j ≠ j₁ →
      P.blockProj j p = (fun _ ↦ 0) ∧ P.blockProj j q = (fun _ ↦ 0) ∧
        P.blockProj j r = (fun _ ↦ 0) := fun j hj0 hj1 ↦ by
    refine ⟨?_, ?_, ?_⟩ <;> ext s <;>
      simp [blockProj_apply, p, q, r, hdisj_coord hj0 s ha, hdisj_coord hj0 s hb,
        hdisj_coord hj1 s hc]
  let μm : Measure (Fin n → I) :=
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac p + (2 : ℝ≥0∞)⁻¹ • Measure.dirac q
  let μ : ProbCube n := ⟨μm, ⟨by simp [μm, ENNReal.inv_two_add_inv_two]⟩⟩
  have hbm_eq : ∀ j : Fin k, (P.blockMeasure μ j : Measure (Fin (P.blockSize j) → I)) =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac (P.blockProj j p) +
        (2 : ℝ≥0∞)⁻¹ • Measure.dirac (P.blockProj j q) := fun j ↦ by
    rw [toMeasure_blockMeasure]; exact map_two_dirac (P.measurable_blockProj j) _ _ p q
  let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hhalf_ne_one : half ≠ 1 := fun h ↦ by
    have hval := congrArg Subtype.val h; norm_num [half] at hval
  have hcdf_0p : cdfSummary (P.blockMeasure μ j₀) (P.blockProj j₀ p) = half :=
    cdfSummary_two_dirac_half _ (hbm_eq j₀) le_rfl h_not_q_p_0
  have hcdf_0q : cdfSummary (P.blockMeasure μ j₀) (P.blockProj j₀ q) = half :=
    cdfSummary_two_dirac_half _ ((hbm_eq j₀).trans (add_comm _ _)) le_rfl h_not_p_q_0
  have hcdf_1p : cdfSummary (P.blockMeasure μ j₁) (P.blockProj j₁ p) = half :=
    cdfSummary_two_dirac_half _ (hbm_eq j₁) le_rfl h_not_q1_p1
  have hcdf_1q : cdfSummary (P.blockMeasure μ j₁) (P.blockProj j₁ q) = 1 :=
    cdfSummary_two_dirac_one _ (hbm_eq j₁) h_p1_le_q1 le_rfl
  have hcdf_other : ∀ j : Fin k, j ≠ j₀ → j ≠ j₁ →
      cdfSummary (P.blockMeasure μ j) (P.blockProj j p) = 1 ∧
        cdfSummary (P.blockMeasure μ j) (P.blockProj j q) = 1 := fun j hj0 hj1 ↦ by
    obtain ⟨hpj, hqj, _⟩ := h_other_zero j hj0 hj1
    exact ⟨cdfSummary_two_dirac_one _ (hbm_eq j) le_rfl (by rw [hpj, hqj]),
      cdfSummary_two_dirac_one _ (hbm_eq j) (by rw [hpj, hqj]) le_rfl⟩
  let t₀ : Fin k → I := P.jointSummary μ p
  have hsk_eq : (P.skeleton μ : Measure (Fin k → I)) =
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac t₀ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (P.jointSummary μ q) := by
    rw [toMeasure_skeleton]; exact map_two_dirac (P.measurable_jointSummary μ) _ _ p q
  have hrenorm_ge : (2 : ℝ≥0∞)⁻¹ * P.indepCondKernel (P.blockMeasure μ) t₀ {r} ≤
      (P.renorm μ : Measure (Fin n → I)) {r} := by
    rw [toMeasure_renorm, Measure.bind_apply (MeasurableSet.singleton r) (Kernel.aemeasurable _),
      hsk_eq, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ (Kernel.measurable_coe _ (MeasurableSet.singleton r)),
      lintegral_dirac' _ (Kernel.measurable_coe _ (MeasurableSet.singleton r))]
    exact le_self_add
  have h_k0 : condDistrib id (cdfSummary (P.blockMeasure μ j₀))
      (P.blockMeasure μ j₀ : Measure _) (t₀ j₀) {P.blockProj j₀ r} = (2 : ℝ≥0∞)⁻¹ := by
    rw [show t₀ j₀ = half from (P.jointSummary_apply μ p j₀).trans hcdf_0p,
      condDistrib_two_dirac_cdf _ (hbm_eq j₀) hcdf_0p hcdf_0q, h_r0_eq_q0]
    simp [h_p0_ne_q0.symm, ENNReal.inv_two_add_inv_two]
  have h_k1 : condDistrib id (cdfSummary (P.blockMeasure μ j₁))
      (P.blockMeasure μ j₁ : Measure _) (t₀ j₁) {P.blockProj j₁ r} = 1 := by
    rw [show t₀ j₁ = half from (P.jointSummary_apply μ p j₁).trans hcdf_1p,
      condDistrib_two_dirac_cdf _ (hbm_eq j₁) hcdf_1p hcdf_1q, h_r1_zero, ← h_p1_zero]
    simpa [hhalf_ne_one] using
      ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have h_kother : ∀ j : Fin k, j ≠ j₀ → j ≠ j₁ →
      condDistrib id (cdfSummary (P.blockMeasure μ j))
        (P.blockMeasure μ j : Measure _) (t₀ j) {P.blockProj j r} = 1 := fun j hj0 hj1 ↦ by
    obtain ⟨hpj, hqj, hrj⟩ := h_other_zero j hj0 hj1
    rw [show t₀ j = 1 from (P.jointSummary_apply μ p j).trans (hcdf_other j hj0 hj1).1,
      condDistrib_two_dirac_cdf _ (hbm_eq j)
        (hcdf_other j hj0 hj1).1 (hcdf_other j hj0 hj1).2, hpj, hqj, hrj]
    simp [ENNReal.inv_two_add_inv_two]
  have hker_t0 : P.indepCondKernel (P.blockMeasure μ) t₀ {r} = (2 : ℝ≥0∞)⁻¹ := by
    rw [indepCondKernel_apply,
      Measure.map_apply P.piEquiv.symm.measurable (MeasurableSet.singleton r),
      show P.piEquiv.symm ⁻¹' {r} = {P.piEquiv r} by ext v; simp [P.piEquiv.symm_apply_eq],
      Measure.pi_singleton]
    have hprod : ∀ j : Fin k,
        condDistrib id (cdfSummary (P.blockMeasure μ j))
            (P.blockMeasure μ j : Measure _) (t₀ j) {P.piEquiv r j} =
          if j = j₀ then (2 : ℝ≥0∞)⁻¹ else 1 := fun j ↦ by
      rw [P.piEquiv_apply r j]
      by_cases hj0' : j = j₀
      · subst hj0'; simpa using h_k0
      · by_cases hj1' : j = j₁
        · subst hj1'; simpa [hj0'] using h_k1
        · simpa [hj0'] using h_kother j hj0' hj1'
    simp_rw [hprod]
    simp [Finset.prod_ite_eq']
  have hrenorm_pos : (P.renorm μ : Measure (Fin n → I)) {r} ≠ 0 := fun h0 ↦
    mul_ne_zero (by simp) (by simp)
      (le_zero_iff.1 (h0 ▸ hker_t0 ▸ hrenorm_ge : (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ≤ 0))
  have hμ_zero : (μ : Measure (Fin n → I)) {r} = 0 := by
    change μm {r} = 0
    simp [μm, Measure.dirac_apply' _ (MeasurableSet.singleton r), hrp.symm, hrq.symm]
  have hne : P.renorm μ ≠ μ := fun heq ↦
    hrenorm_pos ((congrArg (fun m : ProbCube n ↦ (m : Measure (Fin n → I)) {r}) heq).trans hμ_zero)
  exact ⟨μ, hne, (P.inCombineRange_iff_renorm_eq μ).not.2 hne⟩

end CoordPartition

end Papers.arxiv_2610_15006
