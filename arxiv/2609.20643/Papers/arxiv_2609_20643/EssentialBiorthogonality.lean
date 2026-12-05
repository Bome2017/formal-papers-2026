module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente Vergara, "Normal-Direction Energy
   and Fourier Restriction for Convex Planar Curves", arXiv:2609.20643,
   https://arxiv.org/abs/2609.20643. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_20643/README.md.
-/

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Essential Biorthogonality and Plancherel–Cauchy–Schwarz $L^4$ Bound

This module formalizes Definition `def:essential-biorthogonality` and the accompanying
Plancherel–Cauchy–Schwarz $L^4$ square-function bound (`30_direct_general_RGM-EN.tex:12-30`)
of `arXiv:2609.20643`:

- `sumsetFiber` and `IsEssentiallyBiorthogonal` (`def:essential-biorthogonality`).
- `IsEssentiallyBiorthogonal.lintegral_norm_sum_pow_four_le`:
  $\|\sum_{i \in s} H_i\|_{L^4(\mathbb{R}^2)}^4 \le C \sum_{(i, j) \in s^2} \|H_i H_j\|_{L^2}^2$.

All results are proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section

open scoped Real ENNReal NNReal Topology InnerProductSpace FourierTransform Pointwise Convolution
open MeasureTheory Set Filter

namespace Papers.arxiv_2609_20643

/-- The finite fiber $\{(i, j) \in s \times s : \zeta \in \Omega_i + \Omega_j\}$ of ordered index
pairs whose frequency sumset covers $\zeta$. -/
noncomputable def sumsetFiber {ι : Type*} (s : Finset ι)
    (Ω : ι → Set (EuclideanSpace ℝ (Fin 2))) (ζ : EuclideanSpace ℝ (Fin 2)) :
    Finset (ι × ι) :=
  @Finset.filter _ (fun p ↦ ζ ∈ Ω p.1 + Ω p.2) (fun _ ↦ Classical.propDecidable _) (s ×ˢ s)

/-- Membership characterization for `sumsetFiber`. -/
lemma mem_sumsetFiber {ι : Type*} (s : Finset ι)
    (Ω : ι → Set (EuclideanSpace ℝ (Fin 2))) (ζ : EuclideanSpace ℝ (Fin 2)) (p : ι × ι) :
    p ∈ sumsetFiber s Ω ζ ↔ p.1 ∈ s ∧ p.2 ∈ s ∧ ζ ∈ Ω p.1 + Ω p.2 := by
  classical
  change p ∈ (s ×ˢ s).filter (fun q ↦ ζ ∈ Ω q.1 + Ω q.2) ↔ _
  rw [Finset.mem_filter, Finset.mem_product, and_assoc]

/-- Definition `def:essential-biorthogonality`: a finite family $\{\Omega_i\}_{i \in s}$ of
frequency regions in $\mathbb{R}^2$ is essentially biorthogonal with constant $C \ge 0$ if
$\sup_{\zeta \in \mathbb{R}^2} \#\{(i, j) \in s^2 : \zeta \in \Omega_i + \Omega_j\} \le C$. -/
def IsEssentiallyBiorthogonal {ι : Type*} (s : Finset ι)
    (Ω : ι → Set (EuclideanSpace ℝ (Fin 2))) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ ζ : EuclideanSpace ℝ (Fin 2), ((sumsetFiber s Ω ζ).card : ℝ) ≤ C

/-- Definitional unfolding of `IsEssentiallyBiorthogonal`. -/
lemma isEssentiallyBiorthogonal_def {ι : Type*} (s : Finset ι)
    (Ω : ι → Set (EuclideanSpace ℝ (Fin 2))) (C : ℝ) :
    IsEssentiallyBiorthogonal s Ω C =
      (0 ≤ C ∧ ∀ ζ : EuclideanSpace ℝ (Fin 2), ((sumsetFiber s Ω ζ).card : ℝ) ≤ C) := by rfl

/-- Logical characterization of `IsEssentiallyBiorthogonal`. -/
@[simp]
lemma isEssentiallyBiorthogonal_iff {ι : Type*} (s : Finset ι)
    (Ω : ι → Set (EuclideanSpace ℝ (Fin 2))) (C : ℝ) :
    IsEssentiallyBiorthogonal s Ω C ↔
      0 ≤ C ∧ ∀ ζ : EuclideanSpace ℝ (Fin 2), ((sumsetFiber s Ω ζ).card : ℝ) ≤ C := Iff.rfl

private lemma lintegral_ofReal_norm_sq_eq_eLpNorm_sq_eb
    {g : EuclideanSpace ℝ (Fin 2) → ℂ} (hg : AEStronglyMeasurable g volume) :
    ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) = (eLpNorm g 2 volume) ^ (2 : ℝ) := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hg
  rw [show ((2 : ℝ≥0) : ℝ≥0∞) = 2 by rfl, show ((2 : ℝ≥0) : ℝ) = 2 by rfl] at h
  rw [h]
  refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]

private lemma plancherel_fourierInv_norm_sq {g : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hg : Integrable g volume) (hg₂ : MemLp g 2 volume) :
    ∫⁻ x, ENNReal.ofReal (‖𝓕⁻ g x‖ ^ 2) = ∫⁻ ζ, ENNReal.ofReal (‖g ζ‖ ^ 2) := by
  have hneg : ∫⁻ x, ENNReal.ofReal (‖𝓕⁻ g x‖ ^ 2) = ∫⁻ x, ENNReal.ofReal (‖𝓕 g x‖ ^ 2) := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ENNReal.ofReal (‖𝓕⁻ g x‖ ^ 2)) =
        fun x ↦ ENNReal.ofReal (‖𝓕 g (-x)‖ ^ 2) := by
      ext x; simp [Real.fourierInv_eq_fourier_neg]
    rw [hfun]
    exact (Measure.measurePreserving_neg
      (volume : Measure (EuclideanSpace ℝ (Fin 2)))).lintegral_comp_emb
      (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin 2))).measurableEmbedding
      (fun y ↦ ENNReal.ofReal (‖𝓕 g y‖ ^ 2))
  rw [hneg,
    lintegral_ofReal_norm_sq_eq_eLpNorm_sq_eb (hg.memLp_fourier_two hg₂).aestronglyMeasurable,
    lintegral_ofReal_norm_sq_eq_eLpNorm_sq_eb hg₂.aestronglyMeasurable,
    hg.eLpNorm_fourier_two_eq hg₂]

private lemma memLp_two_convolution_of_integrable_memLp
    {g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hg₁ : Integrable g₁ volume) (hg₂ : Integrable g₂ volume)
    (hg₁_2 : MemLp g₁ 2 volume) (hg₂_2 : MemLp g₂ 2 volume) :
    Integrable (g₁ ⋆[ContinuousLinearMap.mul ℂ ℂ] g₂) volume ∧
      MemLp (g₁ ⋆[ContinuousLinearMap.mul ℂ ℂ] g₂) 2 volume := by
  set c := g₁ ⋆[ContinuousLinearMap.mul ℂ ℂ] g₂
  have hc_int : Integrable c volume :=
    hg₁.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hg₂
  refine ⟨hc_int, ?_⟩
  have hsq₁ : Integrable (fun η ↦ ‖g₁ η‖ ^ 2) volume := hg₁_2.integrable_norm_pow (by norm_num)
  have hsq₂ : Integrable (fun η ↦ ‖g₂ η‖ ^ 2) volume := hg₂_2.integrable_norm_pow (by norm_num)
  set M := (1 / 2 : ℝ) * ((∫ u, ‖g₁ u‖ ^ 2) + (∫ u, ‖g₂ u‖ ^ 2))
  have hM_nn : 0 ≤ M := mul_nonneg (by norm_num)
    (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
  have hc_bdd : ∀ ζ : EuclideanSpace ℝ (Fin 2), ‖c ζ‖ ≤ M := by
    intro ζ
    have hdef : c ζ = ∫ η, g₁ η * g₂ (ζ - η) := rfl
    rw [hdef]
    have hsub₂ : Integrable (fun η ↦ ‖g₂ (ζ - η)‖ ^ 2) volume := hsq₂.comp_sub_left ζ
    have hdom : Integrable (fun η ↦ (1 / 2 : ℝ) * (‖g₁ η‖ ^ 2 + ‖g₂ (ζ - η)‖ ^ 2)) volume :=
      (hsq₁.add hsub₂).const_mul (1 / 2)
    have hint_prod : Integrable (fun η ↦ ‖g₁ η * g₂ (ζ - η)‖) volume := by
      refine hdom.mono' ?_ (Filter.Eventually.of_forall fun η ↦ ?_)
      · exact (hg₁.aestronglyMeasurable.mul
          (hg₂.comp_sub_left ζ).aestronglyMeasurable).norm
      · rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
        nlinarith [sq_nonneg (‖g₁ η‖ - ‖g₂ (ζ - η)‖)]
    calc ‖∫ η, g₁ η * g₂ (ζ - η)‖
        ≤ ∫ η, ‖g₁ η * g₂ (ζ - η)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ η, (1 / 2 : ℝ) * (‖g₁ η‖ ^ 2 + ‖g₂ (ζ - η)‖ ^ 2) :=
          integral_mono hint_prod hdom fun η ↦ by
            rw [norm_mul]; nlinarith [sq_nonneg (‖g₁ η‖ - ‖g₂ (ζ - η)‖)]
      _ = M := by
          rw [integral_const_mul, integral_add hsq₁ hsub₂,
            integral_sub_left_eq_self (fun u ↦ ‖g₂ u‖ ^ 2) volume ζ]
  change eLpNorm c 2 volume < ⊤
  have hsq_lt : (eLpNorm c 2 volume) ^ (2 : ℝ) < ⊤ := by
    rw [← lintegral_ofReal_norm_sq_eq_eLpNorm_sq_eb hc_int.aestronglyMeasurable]
    calc ∫⁻ ζ, ENNReal.ofReal (‖c ζ‖ ^ 2)
        ≤ ∫⁻ ζ, ENNReal.ofReal M * ENNReal.ofReal ‖c ζ‖ := by
          refine lintegral_mono fun ζ ↦ ?_
          rw [← ENNReal.ofReal_mul hM_nn]
          exact ENNReal.ofReal_le_ofReal (by
            calc ‖c ζ‖ ^ 2 = ‖c ζ‖ * ‖c ζ‖ := sq _
              _ ≤ M * ‖c ζ‖ := mul_le_mul_of_nonneg_right (hc_bdd ζ) (norm_nonneg _))
      _ = ENNReal.ofReal M * ∫⁻ ζ, ENNReal.ofReal ‖c ζ‖ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := by
          have hfin : (∫⁻ ζ, ENNReal.ofReal ‖c ζ‖) < ⊤ := by
            have := hc_int.hasFiniteIntegral
            rw [HasFiniteIntegral] at this
            simpa [ofReal_norm] using this
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] at hsq_lt
  exact lt_irrefl ⊤ hsq_lt

private lemma integrable_finset_sum_eb {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma memLp_finset_sum_eb {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : ∀ i ∈ s, MemLp (f i) 2 volume) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_eb {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    (∫ x, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfs : ∀ i ∈ s, Integrable (f i) volume :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s)) (integrable_finset_sum_eb s hfs), ih hfs]

private lemma lintegral_finset_sum_eb {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin 2) → ℝ≥0∞}
    (hf : ∀ i ∈ s, AEMeasurable (f i) volume) :
    (∫⁻ x, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫⁻ x, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, AEMeasurable (f i) volume :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_ae : AEMeasurable (fun x ↦ ∑ i ∈ s, f i x) volume := by
      clear hfa ha ih hf
      induction s using Finset.induction_on with
      | empty => simp
      | @insert b t hb iht =>
        simp_rw [Finset.sum_insert hb]
        exact (hfs b (Finset.mem_insert_self b t)).add
          (iht fun j hj ↦ hfs j (Finset.mem_insert_of_mem hj))
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left' hfa, ih hfs]

/-- Plancherel and Cauchy–Schwarz $L^4$ inequality for an essentially biorthogonal family
(Definition `def:essential-biorthogonality`, Equation line 26 of `30_direct_general_RGM-EN.tex`):
if $\{\Omega_i\}_{i \in s}$ has sumset multiplicity at most $C$ and each $H_i$ has
$\mathrm{supp}\, \widehat{H_i} \subseteq \Omega_i$, then
$\|\sum_{i \in s} H_i\|_{L^4}^4 \le C \sum_{(i, j) \in s^2} \|H_i H_j\|_{L^2}^2$. -/
theorem IsEssentiallyBiorthogonal.lintegral_norm_sum_pow_four_le {ι : Type*}
    {s : Finset ι} {Ω : ι → Set (EuclideanSpace ℝ (Fin 2))} {C : ℝ}
    (hbio : IsEssentiallyBiorthogonal s Ω C)
    {H : ι → EuclideanSpace ℝ (Fin 2) → ℂ}
    (hH_cont : ∀ i ∈ s, Continuous (H i))
    (hH_int : ∀ i ∈ s, Integrable (H i) volume)
    (hF_int : ∀ i ∈ s, Integrable (𝓕 (H i)) volume)
    (hF_l2 : ∀ i ∈ s, MemLp (𝓕 (H i)) 2 volume)
    (hsupp : ∀ i ∈ s, Function.support (𝓕 (H i)) ⊆ Ω i) :
    ∫⁻ x, ENNReal.ofReal (‖∑ i ∈ s, H i x‖ ^ 4) ≤
      ENNReal.ofReal C *
        ∑ p ∈ s ×ˢ s, ∫⁻ x, ENNReal.ofReal (‖H p.1 x * H p.2 x‖ ^ 2) := by
  classical
  let g : ι → EuclideanSpace ℝ (Fin 2) → ℂ := fun i ↦ 𝓕 (H i)
  have hinv_H : ∀ i ∈ s, 𝓕⁻ (g i) = H i := fun i hi ↦
    (hH_cont i hi).fourierInv_fourier_eq (hH_int i hi) (hF_int i hi)
  let c : ι × ι → EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun p ↦ (g p.1) ⋆[ContinuousLinearMap.mul ℂ ℂ] (g p.2)
  have hc_int_l2 : ∀ p ∈ s ×ˢ s, Integrable (c p) volume ∧ MemLp (c p) 2 volume := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    exact memLp_two_convolution_of_integrable_memLp
      (hF_int p.1 hp1) (hF_int p.2 hp2) (hF_l2 p.1 hp1) (hF_l2 p.2 hp2)
  have hc_inv : ∀ p ∈ s ×ˢ s, ∀ x, 𝓕⁻ (c p) x = H p.1 x * H p.2 x := by
    intro p hp x
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have h1 := Real.fourier_mul_convolution_eq (hF_int p.1 hp1) (hF_int p.2 hp2) (-x)
    simp only [Real.fourierInv_eq_fourier_neg] at hinv_H ⊢
    rw [h1]
    have hi1 := congrFun (hinv_H p.1 hp1) x
    have hi2 := congrFun (hinv_H p.2 hp2) x
    simp only [Real.fourierInv_eq_fourier_neg] at hi1 hi2
    rw [hi1, hi2]
  have hc_planch : ∀ p ∈ s ×ˢ s,
      ∫⁻ ζ, ENNReal.ofReal (‖c p ζ‖ ^ 2) = ∫⁻ x, ENNReal.ofReal (‖H p.1 x * H p.2 x‖ ^ 2) := by
    intro p hp
    rw [← plancherel_fourierInv_norm_sq (hc_int_l2 p hp).1 (hc_int_l2 p hp).2]
    exact lintegral_congr fun x ↦ by rw [hc_inv p hp x]
  have hc_supp : ∀ p ∈ s ×ˢ s, ∀ ζ, ζ ∉ Ω p.1 + Ω p.2 → c p ζ = 0 := by
    intro p hp ζ hnot
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    change ∫ η, g p.1 η * g p.2 (ζ - η) = 0
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun η ↦ ?_)
    by_cases h1 : g p.1 η = 0
    · simp [h1]
    · have h2 : g p.2 (ζ - η) = 0 := by
        by_contra h2
        apply hnot
        refine ⟨η, hsupp p.1 hp1 h1, ζ - η, hsupp p.2 hp2 h2, by simp⟩
      simp [h2]
  let C_sum : EuclideanSpace ℝ (Fin 2) → ℂ := fun ζ ↦ ∑ p ∈ s ×ˢ s, c p ζ
  have hC_int : Integrable C_sum volume :=
    integrable_finset_sum_eb _ fun p hp ↦ (hc_int_l2 p hp).1
  have hC_l2 : MemLp C_sum 2 volume :=
    memLp_finset_sum_eb _ fun p hp ↦ (hc_int_l2 p hp).2
  have hC_inv : ∀ x, 𝓕⁻ C_sum x = (∑ i ∈ s, H i x) ^ 2 := by
    intro x
    have hsum_eq : 𝓕⁻ C_sum x = ∑ p ∈ s ×ˢ s, 𝓕⁻ (c p) x := by
      rw [Real.fourierInv_eq]
      have hint_each : ∀ p ∈ s ×ˢ s,
          Integrable (fun ζ ↦ Real.fourierChar ⟪ζ, x⟫_ℝ • c p ζ) volume := by
        intro p hp
        refine (hc_int_l2 p hp).1.norm.mono' ?_ (Filter.Eventually.of_forall fun ζ ↦ by simp)
        exact ((Real.continuous_fourierChar.comp
          (continuous_id.inner continuous_const)).aestronglyMeasurable).smul
          (hc_int_l2 p hp).1.aestronglyMeasurable
      have hfn : (fun ζ ↦ Real.fourierChar ⟪ζ, x⟫_ℝ • C_sum ζ) =
          fun ζ ↦ ∑ p ∈ s ×ˢ s, Real.fourierChar ⟪ζ, x⟫_ℝ • c p ζ := by
        ext ζ; simp [C_sum, Circle.smul_def, Finset.mul_sum]
      rw [hfn, integral_finset_sum_eb _ hint_each]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Real.fourierInv_eq]
    rw [hsum_eq, show ∑ p ∈ s ×ˢ s, 𝓕⁻ (c p) x = ∑ p ∈ s ×ˢ s, H p.1 x * H p.2 x from
      Finset.sum_congr rfl fun p hp ↦ hc_inv p hp x, sq, Finset.sum_mul_sum, ← Finset.sum_product']
  have hLHS : ∫⁻ x, ENNReal.ofReal (‖∑ i ∈ s, H i x‖ ^ 4) =
      ∫⁻ ζ, ENNReal.ofReal (‖C_sum ζ‖ ^ 2) := by
    rw [← plancherel_fourierInv_norm_sq hC_int hC_l2]
    refine lintegral_congr fun x ↦ ?_
    rw [hC_inv x, norm_pow]
    ring_nf
  rw [hLHS]
  have hpt_cs : ∀ ζ, ‖C_sum ζ‖ ^ 2 ≤ C * ∑ p ∈ s ×ˢ s, ‖c p ζ‖ ^ 2 := by
    intro ζ
    have hred : C_sum ζ = ∑ p ∈ sumsetFiber s Ω ζ, c p ζ := by
      dsimp [C_sum]
      symm
      refine Finset.sum_subset (fun p hp ↦ ?_) (fun p hp hnot ↦ ?_)
      · obtain ⟨h1, h2, _⟩ := (mem_sumsetFiber s Ω ζ p).mp hp
        exact Finset.mem_product.mpr ⟨h1, h2⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
        refine hc_supp p hp ζ fun hmem ↦ hnot ((mem_sumsetFiber s Ω ζ p).mpr ⟨h1, h2, hmem⟩)
    have hnorm_le : ‖C_sum ζ‖ ≤ ∑ p ∈ sumsetFiber s Ω ζ, ‖c p ζ‖ := by
      rw [hred]; exact norm_sum_le _ _
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (sumsetFiber s Ω ζ) (fun _ ↦ (1 : ℝ))
      (fun p ↦ ‖c p ζ‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsub_sq : ∑ p ∈ sumsetFiber s Ω ζ, ‖c p ζ‖ ^ 2 ≤ ∑ p ∈ s ×ˢ s, ‖c p ζ‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun p hp ↦ by
          obtain ⟨h1, h2, _⟩ := (mem_sumsetFiber s Ω ζ p).mp hp
          exact Finset.mem_product.mpr ⟨h1, h2⟩)
        (fun _ _ _ ↦ sq_nonneg _)
    calc ‖C_sum ζ‖ ^ 2
        ≤ (∑ p ∈ sumsetFiber s Ω ζ, ‖c p ζ‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ ≤ ((sumsetFiber s Ω ζ).card : ℝ) * ∑ p ∈ sumsetFiber s Ω ζ, ‖c p ζ‖ ^ 2 := hcs
      _ ≤ C * ∑ p ∈ s ×ˢ s, ‖c p ζ‖ ^ 2 :=
          mul_le_mul (hbio.2 ζ) hsub_sq
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hbio.1
  calc ∫⁻ ζ, ENNReal.ofReal (‖C_sum ζ‖ ^ 2)
      ≤ ∫⁻ ζ, ENNReal.ofReal (C * ∑ p ∈ s ×ˢ s, ‖c p ζ‖ ^ 2) :=
        lintegral_mono fun ζ ↦ ENNReal.ofReal_le_ofReal (hpt_cs ζ)
    _ = ENNReal.ofReal C *
          ∫⁻ ζ, ∑ p ∈ s ×ˢ s, ENNReal.ofReal (‖c p ζ‖ ^ 2) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun ζ ↦ ?_
        rw [ENNReal.ofReal_mul hbio.1, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
    _ = ENNReal.ofReal C * ∑ p ∈ s ×ˢ s, ∫⁻ ζ, ENNReal.ofReal (‖c p ζ‖ ^ 2) := by
        congr 1
        exact lintegral_finset_sum_eb _ fun p hp ↦
          (((hc_int_l2 p hp).1.aestronglyMeasurable.norm.pow 2).aemeasurable.ennreal_ofReal)
    _ = ENNReal.ofReal C *
          ∑ p ∈ s ×ˢ s, ∫⁻ x, ENNReal.ofReal (‖H p.1 x * H p.2 x‖ ^ 2) := by
        congr 1
        exact Finset.sum_congr rfl fun p hp ↦ hc_planch p hp

end Papers.arxiv_2609_20643
