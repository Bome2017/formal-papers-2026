module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tong Ye, Liu-Quan Yao, Shuai Yuan, Guanghui Wang,
"A Finite-Entropy Criterion for the Entropic Conditional Central Limit Theorem",
arXiv:2608.30579 (v1), https://arxiv.org/abs/2608.30579.
Original paper copyright (c) 2026 Tong Ye, Liu-Quan Yao, Shuai Yuan, Guanghui Wang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the original
authors or copyright holders is implied. See Papers/arxiv-2608.30579/README.md.
-/

public import Papers.arxiv_2608_30579.ERealExpectFekete

import PaperLib.InformationTheory.Entropy.Euclidean
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Scaled Convolution, Barron's Entropy Jump Rigidity, and Dyadic Fisher Subadditivity

This module establishes scaled convolution, Barron's entropy jump inequality, Gaussian
equal-variance rigidity at equality for zero-mean laws, and dyadic location Fisher-information
subadditivity for `arXiv:2608.30579v1` (re-exporting
`Papers.«arxiv-2608.30579».ERealExpectFekete`).

## Main declarations

- `Papers.«arxiv-2608.30579».scaledConv`, `Papers.«arxiv-2608.30579».memLp_id_two_scaledConv`,
  `Papers.«arxiv-2608.30579».integral_scaledConv`,
  `Papers.«arxiv-2608.30579».variance_scaledConv`,
  `Papers.«arxiv-2608.30579».scaledConv_conv_gaussianReal`,
  `Papers.«arxiv-2608.30579».map_scaled_add_eq_scaledConv`.
- `Papers.«arxiv-2608.30579».entropy_jump_inequality`,
  `Papers.«arxiv-2608.30579».toReal_entropy_jump_inequality`,
  `Papers.«arxiv-2608.30579».scaledConv_diffEntropy_eq_iff_gaussianReal_same_var`.
- `Papers.«arxiv-2608.30579».locationFisherInfo_scaledConv_sqrt_half_le`,
  `Papers.«arxiv-2608.30579».locationFisherInfo_pi_dyadic_sum_le`,
  `Papers.«arxiv-2608.30579».locationFisherInfo_pi_dyadic_sum_conv_gaussianReal_le`,
  `Papers.«arxiv-2608.30579».locationFisherInfo_dyadic_conv_le`.

## Source correspondence

- `finite_entropy_cclt_arxiv.tex` (`arXiv:2608.30579v1`):
  - Section 3 (`\label{sec:fisher}`), Eq. (3.8) and Proposition 3.2 proof ingredients:
    `scaledConv`, `entropy_jump_inequality`,
    `scaledConv_diffEntropy_eq_iff_gaussianReal_same_var`.
  - Section 4 (`\label{sec:proof}`), Eqs. (4.30)–(4.36):
    `locationFisherInfo_scaledConv_sqrt_half_le`, `locationFisherInfo_pi_dyadic_sum_le`,
    `locationFisherInfo_pi_dyadic_sum_conv_gaussianReal_le`,
    `locationFisherInfo_dyadic_conv_le`.
-/

@[expose] public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_30579

/-! ### Local measure and convolution helpers -/

section LocalHelpers

private lemma isProb_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → β} (hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf).mpr inferInstance

private lemma memLp_id_two_conv {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) : MemLp id 2 (μ ∗ ν) := by
  rw [Measure.conv, memLp_map_measure_iff aestronglyMeasurable_id measurable_add.aemeasurable]
  exact (hμ2.comp_measurePreserving measurePreserving_fst).add
    (hν2.comp_measurePreserving measurePreserving_snd)

private lemma mp_add (μ ν : Measure ℝ) :
    MeasurePreserving (fun p : ℝ × ℝ ↦ p.1 + p.2) (μ.prod ν) (μ ∗ ν) :=
  ⟨measurable_add, rfl⟩

private lemma conv_gaussianReal_split (μ ν : Measure ℝ) [IsProbabilityMeasure ν] {a t : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (ht : 0 < t) :
    (μ ∗ gaussianReal 0 (a * t).toNNReal) ∗ (ν ∗ gaussianReal 0 ((1 - a) * t).toNNReal) =
      (μ ∗ ν) ∗ gaussianReal 0 t.toNNReal := by
  set G₁ := gaussianReal 0 (a * t).toNNReal
  set G₂ := gaussianReal 0 ((1 - a) * t).toNNReal
  calc (μ ∗ G₁) ∗ (ν ∗ G₂)
      = μ ∗ (G₁ ∗ (ν ∗ G₂)) := Measure.conv_assoc μ G₁ (ν ∗ G₂)
    _ = μ ∗ ((G₁ ∗ ν) ∗ G₂) := by rw [← Measure.conv_assoc G₁ ν G₂]
    _ = μ ∗ ((ν ∗ G₁) ∗ G₂) := by rw [Measure.conv_comm G₁ ν]
    _ = μ ∗ (ν ∗ (G₁ ∗ G₂)) := by rw [Measure.conv_assoc ν G₁ G₂]
    _ = (μ ∗ ν) ∗ (G₁ ∗ G₂) := (Measure.conv_assoc μ ν (G₁ ∗ G₂)).symm
    _ = (μ ∗ ν) ∗ gaussianReal 0 t.toNNReal := by
        dsimp only [G₁, G₂]
        rw [gaussianReal_conv_gaussianReal, add_zero,
          ← Real.toNNReal_add (mul_pos ha0 ht).le (mul_pos (sub_pos.mpr ha1) ht).le,
          show a * t + (1 - a) * t = t by ring]

private lemma integral_id_conv {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ ↦ x) μ) (hν : Integrable (fun y : ℝ ↦ y) ν) :
    ∫ z, z ∂(μ ∗ ν) = ∫ x, x ∂μ + ∫ y, y ∂ν := by
  have hm_x : Integrable (fun p : ℝ × ℝ ↦ p.1) (μ.prod ν) := by
    simpa [mul_one] using hμ.mul_prod (integrable_const (1 : ℝ))
  have hm_y : Integrable (fun p : ℝ × ℝ ↦ p.2) (μ.prod ν) := by
    simpa [one_mul] using (integrable_const (1 : ℝ)).mul_prod hν
  rw [Measure.conv, integral_map measurable_add.aemeasurable (f := fun z : ℝ ↦ z) (by fun_prop),
    integral_add hm_x hm_y,
    show ∫ p : ℝ × ℝ, p.1 ∂μ.prod ν = ∫ p : ℝ × ℝ, p.1 * (1 : ℝ) ∂μ.prod ν by simp,
    integral_prod_mul (f := fun x : ℝ ↦ x) (g := fun _ : ℝ ↦ (1 : ℝ)),
    show ∫ p : ℝ × ℝ, p.2 ∂μ.prod ν = ∫ p : ℝ × ℝ, (1 : ℝ) * p.2 ∂μ.prod ν by simp,
    integral_prod_mul (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun y : ℝ ↦ y)]
  simp

private lemma fin_dyadic_univ_eq (m : ℕ) :
    let e₁ : Fin (2 ^ m) ↪ Fin (2 ^ (m + 1)) :=
      ⟨fun i ↦ ⟨i.1, by have := i.2; rw [pow_succ]; omega⟩,
        fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
    let e₂ : Fin (2 ^ m) ↪ Fin (2 ^ (m + 1)) :=
      ⟨fun i ↦ ⟨2 ^ m + i.1, by have := i.2; rw [pow_succ]; omega⟩,
        fun a b h ↦ Fin.ext (by have := Fin.mk.inj h; omega)⟩
    Disjoint (Finset.univ.map e₁) (Finset.univ.map e₂) ∧
      (Finset.univ : Finset (Fin (2 ^ (m + 1)))) =
        Finset.univ.map e₁ ∪ Finset.univ.map e₂ := by
  intro e₁ e₂
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_map] at hx1 hx2
    obtain ⟨a, _, rfl⟩ := hx1
    obtain ⟨b, _, hb⟩ := hx2
    have hval : (e₂ b).1 = (e₁ a).1 := congrArg Fin.val hb
    have ha := a.2
    change 2 ^ m + b.1 = a.1 at hval
    omega
  · ext ⟨k, hk⟩
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, true_and, true_iff]
    by_cases hkm : k < 2 ^ m
    · exact Or.inl ⟨⟨k, hkm⟩, Fin.ext rfl⟩
    · have hk2 : k - 2 ^ m < 2 ^ m := by rw [pow_succ] at hk; omega
      exact Or.inr ⟨⟨k - 2 ^ m, hk2⟩, Fin.ext (by change 2 ^ m + (k - 2 ^ m) = k; omega)⟩

end LocalHelpers

/-! ### Scaled convolution, entropy jump, equality rigidity, and dyadic Fisher subadditivity -/

section ScaledConvAndEntropyJump

/-- Scaled independent convolution `λ X + √(1 - λ²) Y` on `ℝ` for `λ ∈ [-1, 1]`:
`(μ.map (λ * ·)) ∗ (ν.map (Real.sqrt (1 - λ ^ 2) * ·))`. -/
noncomputable def scaledConv (μ ν : Measure ℝ) (lam : ℝ) : Measure ℝ :=
  (μ.map (lam * ·)) ∗ (ν.map (Real.sqrt (1 - lam ^ 2) * ·))

/-- Definitional unfolding of `scaledConv`. -/
theorem scaledConv_def (μ ν : Measure ℝ) (lam : ℝ) :
    scaledConv μ ν lam = (μ.map (lam * ·)) ∗ (ν.map (Real.sqrt (1 - lam ^ 2) * ·)) :=
  rfl

/-- `scaledConv μ ν lam` is a probability measure whenever `μ` and `ν` are probability measures. -/
instance isProbabilityMeasure_scaledConv (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (lam : ℝ) : IsProbabilityMeasure (scaledConv μ ν lam) := by
  rw [scaledConv_def]
  have _ := isProb_map (μ := μ) (measurable_const_mul lam).aemeasurable
  have _ := isProb_map (μ := ν) (measurable_const_mul (Real.sqrt (1 - lam ^ 2))).aemeasurable
  infer_instance

/-- Finite second moment is preserved under `scaledConv`. -/
theorem memLp_id_two_scaledConv {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) (lam : ℝ) :
    MemLp id 2 (scaledConv μ ν lam) := by
  rw [scaledConv_def]
  have _ := isProb_map (μ := μ) (measurable_const_mul lam).aemeasurable
  have _ := isProb_map (μ := ν) (measurable_const_mul (Real.sqrt (1 - lam ^ 2))).aemeasurable
  have h1 : MemLp id 2 (μ.map (lam * ·)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id (measurable_const_mul lam).aemeasurable).mpr
      (hμ2.const_mul lam)
  have h2 : MemLp id 2 (ν.map (Real.sqrt (1 - lam ^ 2) * ·)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id (measurable_const_mul _).aemeasurable).mpr
      (hν2.const_mul _)
  exact memLp_id_two_conv h1 h2

/-- Mean of `scaledConv μ ν lam` is `lam * ∫ x, x ∂μ + √(1 - lam²) * ∫ y, y ∂ν`. -/
theorem integral_scaledConv {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) (lam : ℝ) :
    ∫ x, x ∂(scaledConv μ ν lam) = lam * ∫ x, x ∂μ + Real.sqrt (1 - lam ^ 2) * ∫ y, y ∂ν := by
  rw [scaledConv_def]
  have _ := isProb_map (μ := μ) (measurable_const_mul lam).aemeasurable
  have _ := isProb_map (μ := ν) (measurable_const_mul (Real.sqrt (1 - lam ^ 2))).aemeasurable
  have hμ_int : Integrable id μ := hμ2.integrable one_le_two
  have hν_int : Integrable id ν := hν2.integrable one_le_two
  have h1_int : Integrable id (μ.map (lam * ·)) :=
    (integrable_map_measure aestronglyMeasurable_id (measurable_const_mul lam).aemeasurable).mpr
      (hμ_int.const_mul lam)
  have h2_int : Integrable id (ν.map (Real.sqrt (1 - lam ^ 2) * ·)) :=
    (integrable_map_measure aestronglyMeasurable_id (measurable_const_mul _).aemeasurable).mpr
      (hν_int.const_mul _)
  rw [integral_id_conv h1_int h2_int,
    integral_map (measurable_const_mul lam).aemeasurable (f := fun x : ℝ ↦ x) (by fun_prop),
    integral_map (measurable_const_mul _).aemeasurable (f := fun y : ℝ ↦ y) (by fun_prop),
    integral_const_mul, integral_const_mul]

/-- Variance of `scaledConv μ ν lam` for `lam ∈ [-1, 1]` is
`lam ^ 2 * Var[id; μ] + (1 - lam ^ 2) * Var[id; ν]`. -/
theorem variance_scaledConv {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν) {lam : ℝ} (hlam : lam ∈ Set.Icc (-1 : ℝ) 1) :
    Var[id; scaledConv μ ν lam] = lam ^ 2 * Var[id; μ] + (1 - lam ^ 2) * Var[id; ν] := by
  have h1m : 0 ≤ 1 - lam ^ 2 := by nlinarith [hlam.1, hlam.2]
  rw [scaledConv_def]
  have _ := isProb_map (μ := μ) (measurable_const_mul lam).aemeasurable
  have _ := isProb_map (μ := ν) (measurable_const_mul (Real.sqrt (1 - lam ^ 2))).aemeasurable
  have h1 : MemLp id 2 (μ.map (lam * ·)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id (measurable_const_mul lam).aemeasurable).mpr
      (hμ2.const_mul lam)
  have h2 : MemLp id 2 (ν.map (Real.sqrt (1 - lam ^ 2) * ·)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id (measurable_const_mul _).aemeasurable).mpr
      (hν2.const_mul _)
  rw [Measure.conv, variance_id_map measurable_add.aemeasurable]
  change Var[fun p : ℝ × ℝ ↦ id p.1 + id p.2;
      (μ.map (lam * ·)).prod (ν.map (Real.sqrt (1 - lam ^ 2) * ·))] = _
  rw [variance_add_prod h1 h2,
    variance_id_map (measurable_const_mul lam).aemeasurable,
    variance_id_map (measurable_const_mul _).aemeasurable,
    variance_const_mul, variance_const_mul, Real.sq_sqrt h1m]
  rfl

/-- Gaussian-smoothing compatibility of `scaledConv`: for `lam ∈ [-1, 1]` and `t : ℝ≥0`,
`scaledConv (μ ∗ gaussianReal 0 t) (ν ∗ gaussianReal 0 t) lam =
  scaledConv μ ν lam ∗ gaussianReal 0 t`. -/
theorem scaledConv_conv_gaussianReal (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {lam : ℝ} (hlam : lam ∈ Set.Icc (-1 : ℝ) 1) (t : ℝ≥0) :
    scaledConv (μ ∗ gaussianReal 0 t) (ν ∗ gaussianReal 0 t) lam =
      scaledConv μ ν lam ∗ gaussianReal 0 t := by
  have h1m : 0 ≤ 1 - lam ^ 2 := by nlinarith [hlam.1, hlam.2]
  have _ := isProb_map (μ := μ) (measurable_const_mul lam).aemeasurable
  have _ := isProb_map (μ := ν) (measurable_const_mul (Real.sqrt (1 - lam ^ 2))).aemeasurable
  have _ := isProb_map (μ := μ ∗ gaussianReal 0 t) (measurable_const_mul lam).aemeasurable
  have _ := isProb_map (μ := ν ∗ gaussianReal 0 t)
    (measurable_const_mul (Real.sqrt (1 - lam ^ 2))).aemeasurable
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  simp only [scaledConv_def, charFun_conv, charFun_map_mul, charFun_gaussianReal,
    Complex.ofReal_zero, Complex.ofReal_mul, mul_zero, zero_mul, zero_sub]
  have hexp : Complex.exp (-((t : ℂ) * ((lam : ℂ) * (u : ℂ)) ^ 2 / 2)) *
      Complex.exp (-((t : ℂ) * ((Real.sqrt (1 - lam ^ 2) : ℂ) * (u : ℂ)) ^ 2 / 2)) =
      Complex.exp (-((t : ℂ) * (u : ℂ) ^ 2 / 2)) := by
    rw [← Complex.exp_add]
    congr 1
    have hsq : (Real.sqrt (1 - lam ^ 2) : ℂ) ^ 2 = (1 - (lam : ℂ) ^ 2) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt h1m]; push_cast; ring
    linear_combination -(t : ℂ) * (u : ℂ) ^ 2 / 2 * hsq
  calc (charFun μ (lam * u) * Complex.exp (-((t : ℂ) * ((lam : ℂ) * (u : ℂ)) ^ 2 / 2))) *
        (charFun ν (Real.sqrt (1 - lam ^ 2) * u) *
          Complex.exp (-((t : ℂ) * ((Real.sqrt (1 - lam ^ 2) : ℂ) * (u : ℂ)) ^ 2 / 2)))
      = (charFun μ (lam * u) * charFun ν (Real.sqrt (1 - lam ^ 2) * u)) *
          (Complex.exp (-((t : ℂ) * ((lam : ℂ) * (u : ℂ)) ^ 2 / 2)) *
            Complex.exp (-((t : ℂ) * ((Real.sqrt (1 - lam ^ 2) : ℂ) * (u : ℂ)) ^ 2 / 2))) := by
          ring
    _ = (charFun μ (lam * u) * charFun ν (Real.sqrt (1 - lam ^ 2) * u)) *
          Complex.exp (-((t : ℂ) * (u : ℂ) ^ 2 / 2)) := by rw [hexp]

/-- Law of `λ X + √(1 - λ²) Y` for independent real random variables `X` and `Y`. -/
theorem map_scaled_add_eq_scaledConv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : IndepFun X Y P) (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (lam : ℝ) :
    P.map (fun ω ↦ lam * X ω + Real.sqrt (1 - lam ^ 2) * Y ω) =
      scaledConv (P.map X) (P.map Y) lam := by
  have hind : IndepFun ((lam * ·) ∘ X) ((Real.sqrt (1 - lam ^ 2) * ·) ∘ Y) P :=
    hXY.comp (measurable_const_mul lam) (measurable_const_mul _)
  rw [scaledConv_def,
    AEMeasurable.map_map_of_aemeasurable (measurable_const_mul lam).aemeasurable hX,
    AEMeasurable.map_map_of_aemeasurable (measurable_const_mul _).aemeasurable hY,
    ← hind.map_add_eq_map_conv_map₀ ((measurable_const_mul lam).comp_aemeasurable hX)
      ((measurable_const_mul _).comp_aemeasurable hY)]
  rfl

private lemma diffEntropy_map_const_mul (μ : Measure ℝ) [IsProbabilityMeasure μ] {c : ℝ}
    (hc : 0 < c) :
    diffEntropy (μ.map (c * ·)) = diffEntropy μ + ((Real.log c : ℝ) : EReal) := by
  have h := InformationTheory.diffEntropy_map_affine (μ := μ) hc.ne' 0
  simpa [add_zero, abs_of_pos hc] using h

private lemma scaledConv_zero (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : scaledConv μ ν 0 = ν := by
  rw [scaledConv_def,
    show (fun x : ℝ ↦ (0 : ℝ) * x) = fun _ ↦ (0 : ℝ) from funext fun _ ↦ zero_mul _,
    Measure.map_const, measure_univ, one_smul,
    show Real.sqrt (1 - (0 : ℝ) ^ 2) = 1 by norm_num,
    show (fun y : ℝ ↦ (1 : ℝ) * y) = id from funext fun _ ↦ one_mul _,
    Measure.map_id, Measure.dirac_conv]
  simp_rw [zero_add]
  exact Measure.map_id

private lemma scaledConv_one (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : scaledConv μ ν 1 = μ := by
  rw [scaledConv_def,
    show (fun x : ℝ ↦ (1 : ℝ) * x) = id from funext fun _ ↦ one_mul _,
    Measure.map_id,
    show Real.sqrt (1 - (1 : ℝ) ^ 2) = 0 by norm_num,
    show (fun y : ℝ ↦ (0 : ℝ) * y) = fun _ ↦ (0 : ℝ) from funext fun _ ↦ zero_mul _,
    Measure.map_const, measure_univ, one_smul, Measure.conv_dirac]
  simp_rw [add_zero]
  exact Measure.map_id

/-- **Barron's entropy jump inequality** (in `EReal`): for probability measures `μ, ν` on `ℝ` with
finite second moments and finite differential entropies, and for every `lam ∈ [0, 1]`,
`lam² * diffEntropy μ + (1 - lam²) * diffEntropy ν ≤ diffEntropy (scaledConv μ ν lam)`. -/
theorem entropy_jump_inequality {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν)
    (hμ_bot : ⊥ < diffEntropy μ) (hν_bot : ⊥ < diffEntropy ν)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    ((lam ^ 2 : ℝ) : EReal) * diffEntropy μ + ((1 - lam ^ 2 : ℝ) : EReal) * diffEntropy ν ≤
      diffEntropy (scaledConv μ ν lam) := by
  have hμ_top : diffEntropy μ ≠ ⊤ := diffEntropy_ne_top_of_memLp_two hμ2
  have hν_top : diffEntropy ν ≠ ⊤ := diffEntropy_ne_top_of_memLp_two hν2
  rcases hlam.1.eq_or_lt with rfl | hlam0
  · simp [scaledConv_zero]
  rcases hlam.2.eq_or_lt with rfl | hlam1
  · simp [scaledConv_one]
  set a : ℝ := lam ^ 2
  set b : ℝ := Real.sqrt (1 - a)
  have ha0 : 0 < a := sq_pos_of_pos hlam0
  have ha1 : a < 1 := by nlinarith [hlam0, hlam1]
  have hb0 : 0 < b := Real.sqrt_pos.mpr (sub_pos.mpr ha1)
  have hμ_coe : ((diffEntropy μ).toReal : EReal) = diffEntropy μ :=
    EReal.coe_toReal hμ_top hμ_bot.ne'
  have hν_coe : ((diffEntropy ν).toReal : EReal) = diffEntropy ν :=
    EReal.coe_toReal hν_top hν_bot.ne'
  have hε_ineq (ε : ℝ) (hε : 0 < ε) :
      a * (diffEntropy (μ ∗ gaussianReal 0 ε.toNNReal)).toReal +
          (1 - a) * (diffEntropy (ν ∗ gaussianReal 0 ε.toNNReal)).toReal ≤
        (diffEntropy (scaledConv μ ν lam ∗ gaussianReal 0 ε.toNNReal)).toReal := by
    set ε_nn : ℝ≥0 := ε.toNNReal
    have hε_nn : ε_nn ≠ 0 := (Real.toNNReal_pos.mpr hε).ne'
    let μ_ε := μ ∗ gaussianReal 0 ε_nn
    let ν_ε := ν ∗ gaussianReal 0 ε_nn
    have hμ_ε_score := hasLocationScore_gaussianSmoothedScore μ hε_nn
    have hν_ε_score := hasLocationScore_gaussianSmoothedScore ν hε_nn
    have hμ_ε_2 : MemLp id 2 μ_ε := memLp_id_two_conv_gaussianReal hμ2 ε_nn
    have hν_ε_2 : MemLp id 2 ν_ε := memLp_id_two_conv_gaussianReal hν2 ε_nn
    have hfn_lam : (fun x : ℝ ↦ lam * x + 0) = (lam * ·) := funext fun _ ↦ add_zero _
    have hfn_b : (fun x : ℝ ↦ b * x + 0) = (b * ·) := funext fun _ ↦ add_zero _
    let μ'_ε := μ_ε.map (fun x : ℝ ↦ lam * x + 0)
    let ν'_ε := ν_ε.map (fun x : ℝ ↦ b * x + 0)
    have hμ'_score := hμ_ε_score.map_affine hlam0.ne' 0
    have hν'_score := hν_ε_score.map_affine hb0.ne' 0
    have hμ'_2 : MemLp id 2 μ'_ε := by
      dsimp only [μ'_ε]; rw [hfn_lam]
      exact (memLp_map_measure_iff aestronglyMeasurable_id
        (measurable_const_mul lam).aemeasurable).mpr (hμ_ε_2.const_mul lam)
    have hν'_2 : MemLp id 2 ν'_ε := by
      dsimp only [ν'_ε]; rw [hfn_b]
      exact (memLp_map_measure_iff aestronglyMeasurable_id
        (measurable_const_mul b).aemeasurable).mpr (hν_ε_2.const_mul b)
    have hlin := hμ'_score.linear_diffEntropy_le_conv hν'_score hμ'_2 hν'_2 ha0 ha1
    have hconv_eq : μ'_ε ∗ ν'_ε = scaledConv μ ν lam ∗ gaussianReal 0 ε_nn := by
      dsimp only [μ'_ε, ν'_ε, μ_ε, ν_ε, b, a]
      rw [hfn_lam, hfn_b, ← scaledConv_def,
        scaledConv_conv_gaussianReal μ ν ⟨by linarith, hlam1.le⟩ ε_nn]
    have hH1 : (diffEntropy μ'_ε).toReal = (diffEntropy μ_ε).toReal + 2⁻¹ * Real.log a := by
      have hfin : diffEntropy μ'_ε = diffEntropy μ_ε + ((Real.log lam : ℝ) : EReal) := by
        dsimp only [μ'_ε]; rw [hfn_lam]; exact diffEntropy_map_const_mul μ_ε hlam0
      have hm1 := EReal.coe_toReal (hμ_ε_score.diffEntropy_ne_top hμ_ε_2)
        (hμ_ε_score.diffEntropy_ne_bot hμ_ε_2)
      have hm2 := EReal.coe_toReal (hμ'_score.diffEntropy_ne_top hμ'_2)
        (hμ'_score.diffEntropy_ne_bot hμ'_2)
      rw [← hm1, ← hm2, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hfin
      have hlog : Real.log lam = 2⁻¹ * Real.log a := by
        rw [show a = lam ^ 2 from rfl, Real.log_pow]; push_cast; ring
      linarith
    have hH2 : (diffEntropy ν'_ε).toReal = (diffEntropy ν_ε).toReal + 2⁻¹ * Real.log (1 - a) := by
      have hfin : diffEntropy ν'_ε = diffEntropy ν_ε + ((Real.log b : ℝ) : EReal) := by
        dsimp only [ν'_ε]; rw [hfn_b]; exact diffEntropy_map_const_mul ν_ε hb0
      have hm1 := EReal.coe_toReal (hν_ε_score.diffEntropy_ne_top hν_ε_2)
        (hν_ε_score.diffEntropy_ne_bot hν_ε_2)
      have hm2 := EReal.coe_toReal (hν'_score.diffEntropy_ne_top hν'_2)
        (hν'_score.diffEntropy_ne_bot hν'_2)
      rw [← hm1, ← hm2, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hfin
      have hlog : Real.log b = 2⁻¹ * Real.log (1 - a) := by
        dsimp only [b]; rw [Real.log_sqrt (sub_pos.mpr ha1).le]; ring
      linarith
    rw [hconv_eq, hH1, hH2] at hlin
    linarith
  have hε_ereal : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ((a : EReal) * diffEntropy (μ ∗ gaussianReal 0 ε.toNNReal) +
          ((1 - a : ℝ) : EReal) * diffEntropy (ν ∗ gaussianReal 0 ε.toNNReal)) ≤
        diffEntropy (scaledConv μ ν lam ∗ gaussianReal 0 ε.toNNReal) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hε_nn : ε.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hε).ne'
    have hs1 := hasLocationScore_gaussianSmoothedScore μ hε_nn
    have hs2 := hasLocationScore_gaussianSmoothedScore ν hε_nn
    have hsc := hasLocationScore_gaussianSmoothedScore (scaledConv μ ν lam) hε_nn
    have hm1 := memLp_id_two_conv_gaussianReal hμ2 ε.toNNReal
    have hm2 := memLp_id_two_conv_gaussianReal hν2 ε.toNNReal
    have hmc := memLp_id_two_conv_gaussianReal (memLp_id_two_scaledConv hμ2 hν2 lam) ε.toNNReal
    rw [← EReal.coe_toReal (hs1.diffEntropy_ne_top hm1) (hs1.diffEntropy_ne_bot hm1),
      ← EReal.coe_toReal (hs2.diffEntropy_ne_top hm2) (hs2.diffEntropy_ne_bot hm2),
      ← EReal.coe_toReal (hsc.diffEntropy_ne_top hmc) (hsc.diffEntropy_ne_bot hmc),
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact hε_ineq ε hε
  have hlhs_lim : Tendsto (fun ε : ℝ ↦
      ((a : EReal) * diffEntropy (μ ∗ gaussianReal 0 ε.toNNReal) +
        ((1 - a : ℝ) : EReal) * diffEntropy (ν ∗ gaussianReal 0 ε.toNNReal)))
      (𝓝[>] 0) (𝓝 (((a : EReal) * diffEntropy μ + ((1 - a : ℝ) : EReal) * diffEntropy ν))) := by
    have ht1 : Tendsto (fun ε : ℝ ↦ (a : EReal) * diffEntropy (μ ∗ gaussianReal 0 ε.toNNReal))
        (𝓝[>] 0) (𝓝 ((a : EReal) * diffEntropy μ)) :=
      EReal.Tendsto.const_mul (tendsto_diffEntropy_conv_gaussianReal_nhdsWithin_zero hμ2)
        (Or.inl (EReal.coe_ne_bot a)) (Or.inl (EReal.coe_ne_top a))
    have ht2 : Tendsto
        (fun ε : ℝ ↦ ((1 - a : ℝ) : EReal) * diffEntropy (ν ∗ gaussianReal 0 ε.toNNReal))
        (𝓝[>] 0) (𝓝 (((1 - a : ℝ) : EReal) * diffEntropy ν)) :=
      EReal.Tendsto.const_mul (tendsto_diffEntropy_conv_gaussianReal_nhdsWithin_zero hν2)
        (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))
    have h1 : (a : EReal) * diffEntropy μ ≠ ⊤ ∨
        ((1 - a : ℝ) : EReal) * diffEntropy ν ≠ ⊥ := by
      rw [← hμ_coe, ← EReal.coe_mul]; exact Or.inl (EReal.coe_ne_top _)
    have h2' : (a : EReal) * diffEntropy μ ≠ ⊥ ∨
        ((1 - a : ℝ) : EReal) * diffEntropy ν ≠ ⊤ := by
      rw [← hμ_coe, ← EReal.coe_mul]; exact Or.inl (EReal.coe_ne_bot _)
    exact (EReal.continuousAt_add h1 h2').tendsto.comp (ht1.prodMk_nhds ht2)
  have hrhs_lim : Tendsto
      (fun ε : ℝ ↦ diffEntropy (scaledConv μ ν lam ∗ gaussianReal 0 ε.toNNReal))
      (𝓝[>] 0) (𝓝 (diffEntropy (scaledConv μ ν lam))) :=
    tendsto_diffEntropy_conv_gaussianReal_nhdsWithin_zero (memLp_id_two_scaledConv hμ2 hν2 lam)
  exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hε_ereal

/-- Real-valued version of Barron's entropy jump inequality. -/
theorem toReal_entropy_jump_inequality {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν)
    (hμ_bot : ⊥ < diffEntropy μ) (hν_bot : ⊥ < diffEntropy ν)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    lam ^ 2 * (diffEntropy μ).toReal + (1 - lam ^ 2) * (diffEntropy ν).toReal ≤
      (diffEntropy (scaledConv μ ν lam)).toReal := by
  have hμ_coe : ((diffEntropy μ).toReal : EReal) = diffEntropy μ :=
    EReal.coe_toReal (diffEntropy_ne_top_of_memLp_two hμ2) hμ_bot.ne'
  have hν_coe : ((diffEntropy ν).toReal : EReal) = diffEntropy ν :=
    EReal.coe_toReal (diffEntropy_ne_top_of_memLp_two hν2) hν_bot.ne'
  have hineq := entropy_jump_inequality hμ2 hν2 hμ_bot hν_bot hlam
  have hsc_bot : ⊥ < diffEntropy (scaledConv μ ν lam) := by
    have hlt : ⊥ < ((lam ^ 2 : ℝ) : EReal) * diffEntropy μ +
        ((1 - lam ^ 2 : ℝ) : EReal) * diffEntropy ν := by
      rw [← hμ_coe, ← hν_coe, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
      exact EReal.bot_lt_coe _
    exact hlt.trans_le hineq
  have hsc_coe : ((diffEntropy (scaledConv μ ν lam)).toReal : EReal) =
      diffEntropy (scaledConv μ ν lam) :=
    EReal.coe_toReal (diffEntropy_ne_top_of_memLp_two (memLp_id_two_scaledConv hμ2 hν2 lam))
      hsc_bot.ne'
  rw [← hμ_coe, ← hν_coe, ← hsc_coe, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hineq
  exact hineq

private lemma exists_hasLocationScore_gaussian_smoothed (M : Measure ℝ) [IsProbabilityMeasure M]
    {t : ℝ} (ht : 0 < t) :
    ∃ ρ : Lp ℝ 2 (M ∗ gaussianReal 0 t.toNNReal),
      HasLocationScore (M ∗ gaussianReal 0 t.toNNReal) ρ ∧
      (ρ : ℝ → ℝ) =ᵐ[M ∗ gaussianReal 0 t.toNNReal]
        fun y ↦ -deriv (gaussianSmoothedPDF M t) y / gaussianSmoothedPDF M t y := by
  have hq_diff : Differentiable ℝ (gaussianSmoothedPDF M t) := fun y ↦
    (hasDerivAt_gaussianSmoothedPDF M ht y).differentiableAt
  have hq'_int : Integrable (deriv (gaussianSmoothedPDF M t)) volume := by
    refine (((integrable_gaussianSmoothedPDF M ht).add
      (integrable_gaussianSmoothedFisherInfo M ht)).div_const 2).mono'
      (continuous_iff_continuousAt.mpr fun y ↦
        (hasDerivAt_deriv_gaussianSmoothedPDF M ht y).continuousAt).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    have hq_pos := gaussianSmoothedPDF_pos M ht y; rw [Real.norm_eq_abs]
    set q := gaussianSmoothedPDF M t y; set d := deriv (gaussianSmoothedPDF M t) y
    have h3 := (div_le_div_iff_of_pos_right hq_pos).mpr
      (by nlinarith [sq_nonneg (|d| - q), sq_abs d] : 2 * |d| * q ≤ q ^ 2 + d ^ 2)
    rw [mul_div_cancel_right₀ _ hq_pos.ne',
      show (q ^ 2 + d ^ 2) / q = q + d ^ 2 / q by field_simp [hq_pos.ne']] at h3
    dsimp only [Pi.add_apply]; linarith
  rw [conv_gaussianReal_eq_withDensity_gaussianSmoothedPDF ht]
  exact ⟨_, hasLocationScore_withDensity_of_differentiable hq_diff
      (fun y ↦ (gaussianSmoothedPDF_pos M ht y).le) (integral_gaussianSmoothedPDF_eq_one M ht)
      hq'_int (integrable_gaussianSmoothedFisherInfo M ht),
    densityLocationScore_ae_eq hq_diff (fun y ↦ (gaussianSmoothedPDF_pos M ht y).le)
      (integrable_gaussianSmoothedFisherInfo M ht)⟩

private lemma linear_of_differentiable_add_decomp {s_P s_Q s_R : ℝ → ℝ} {a : ℝ}
    (hsR_diff : Differentiable ℝ s_R)
    (h_all : ∀ x y : ℝ, s_R (x + y) = a * s_P x + (1 - a) * s_Q y) :
    ∃ c : ℝ, (∀ z, s_R z = c * z + s_R 0) ∧
      (∀ x, a * s_P x = c * x + (s_R 0 - (1 - a) * s_Q 0)) ∧
      (∀ y, (1 - a) * s_Q y = c * y + (s_R 0 - a * s_P 0)) := by
  have hsR_add (x y : ℝ) : s_R (x + y) = s_R x + s_R y - s_R 0 := by
    have hxy := h_all x y
    have hx0 := h_all x 0; rw [add_zero] at hx0
    have h0y := h_all 0 y; rw [zero_add] at h0y
    have h00 := h_all 0 0; rw [add_zero] at h00
    linarith
  have hsR_deriv_const (x : ℝ) : deriv s_R x = deriv s_R 0 := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ s_R (t + x)) (deriv s_R x) 0 := by
      have h := (hsR_diff (0 + x)).hasDerivAt.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).add_const x)
      rw [zero_add, mul_one] at h
      exact h
    have hd2 : HasDerivAt (fun t : ℝ ↦ s_R t + (s_R x - s_R 0)) (deriv s_R 0) 0 :=
      (hsR_diff 0).hasDerivAt.add_const (s_R x - s_R 0)
    have hev : (fun t : ℝ ↦ s_R (t + x)) =ᶠ[𝓝 0] fun t : ℝ ↦ s_R t + (s_R x - s_R 0) :=
      Eventually.of_forall fun t ↦ by dsimp only; linarith [hsR_add t x]
    exact hd1.unique (hd2.congr_of_eventuallyEq hev)
  set c : ℝ := deriv s_R 0
  have hsR_lin (z : ℝ) : s_R z = c * z + s_R 0 := by
    let g : ℝ → ℝ := fun w ↦ s_R w - c * w
    have hg_diff : Differentiable ℝ g := hsR_diff.sub (differentiable_id.const_mul c)
    have hg_deriv (w : ℝ) : deriv g w = 0 := by
      have hd : HasDerivAt g (deriv s_R w - c * 1) w :=
        (hsR_diff w).hasDerivAt.sub ((hasDerivAt_id w).const_mul c)
      rw [hd.deriv, hsR_deriv_const w]; ring
    have hc0 : g z = g 0 := is_const_of_deriv_eq_zero hg_diff hg_deriv z 0
    dsimp only [g] at hc0; linarith
  refine ⟨c, hsR_lin, fun x ↦ ?_, fun y ↦ ?_⟩
  · have hx := h_all x 0; rw [add_zero, hsR_lin x] at hx; linarith
  · have hy := h_all 0 y; rw [zero_add, hsR_lin y] at hy; linarith

private lemma gaussian_of_linear_smoothed_score {M : Measure ℝ} [IsProbabilityMeasure M]
    (hM2 : MemLp id 2 M) (hM_mean : ∫ x, x ∂M = 0) {r t c d : ℝ}
    (hr : 0 < r) (ht : 0 < t) {ρ_P : Lp ℝ 2 ((M.map (r * ·)) ∗ gaussianReal 0 t.toNNReal)}
    (hP_sc : HasLocationScore ((M.map (r * ·)) ∗ gaussianReal 0 t.toNNReal) ρ_P)
    {s_P : ℝ → ℝ} (hP_ae : (ρ_P : ℝ → ℝ) =ᵐ[(M.map (r * ·)) ∗ gaussianReal 0 t.toNNReal] s_P)
    (hsP_lin : ∀ x, t * s_P x = c * x + d) :
    0 < c ∧ Var[id; M] = (t / r ^ 2) * (c⁻¹ - 1) ∧
      ((M.map (r * ·)) ∗ gaussianReal 0 t.toNNReal) =
        gaussianReal 0 (t / c).toNNReal := by
  set P := (M.map (r * ·)) ∗ gaussianReal 0 t.toNNReal with hP_def
  have _ : IsProbabilityMeasure (M.map (r * ·)) := isProb_map (measurable_const_mul r).aemeasurable
  have hM'2 : MemLp id 2 (M.map (r * ·)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id (measurable_const_mul r).aemeasurable).mpr
      (hM2.const_mul r)
  have hM'_mean : ∫ x, x ∂(M.map (r * ·)) = 0 := by
    rw [integral_map (measurable_const_mul r).aemeasurable (f := fun x : ℝ ↦ x) (by fun_prop),
      integral_const_mul, hM_mean, mul_zero]
  have hP2 : MemLp id 2 P := memLp_id_two_conv_gaussianReal hM'2 t.toNNReal
  have hP_int : Integrable (fun x : ℝ ↦ x) P := hP2.integrable one_le_two
  have hP_mean : ∫ x, x ∂P = 0 := by
    rw [hP_def, integral_id_conv (hM'2.integrable one_le_two)
        ((memLp_id_gaussianReal' 2 (by norm_num)).integrable one_le_two),
      hM'_mean, integral_id_gaussianReal, add_zero]
  have hsP_mean : ∫ x, s_P x ∂P = 0 := by
    rw [← integral_congr_ae hP_ae, hP_sc.integral_eq_zero]
  have hd0 : d = 0 := by
    have h1 : ∫ x, t * s_P x ∂P = ∫ x, (c * x + d) ∂P :=
      integral_congr_ae (ae_of_all _ hsP_lin)
    rw [integral_const_mul, hsP_mean, mul_zero,
      integral_add (hP_int.const_mul c) (integrable_const d),
      integral_const_mul, hP_mean, mul_zero, zero_add, integral_const, probReal_univ,
      smul_eq_mul, one_mul] at h1
    exact h1.symm
  have hP_cov : t = c * Var[id; P] := by
    have hcov1 := hP_sc.integral_sub_mean_mul_eq_one hP2
    rw [hP_mean] at hcov1
    have hcov2 : ∫ x, x * (t * s_P x) ∂P = t := by
      rw [show (fun x ↦ x * (t * s_P x)) = fun x ↦ t * (x * s_P x) from funext fun _ ↦ by ring,
        integral_const_mul]
      have h3 : ∫ x, x * s_P x ∂P = 1 := by
        rw [← integral_congr_ae (hP_ae.mono fun x hx ↦ congrArg (x * ·) hx)]
        simpa only [sub_zero] using hcov1
      rw [h3, mul_one]
    have hcov3 : ∫ x, x * (t * s_P x) ∂P = c * Var[id; P] := by
      rw [integral_congr_ae (ae_of_all _ fun x ↦ by rw [hsP_lin x, hd0, add_zero]),
        show (fun x : ℝ ↦ x * (c * x)) = fun x ↦ c * x ^ 2 from funext fun _ ↦ by ring,
        integral_const_mul,
        show ∫ x : ℝ, x ^ 2 ∂P = Var[id; P] from by
          simpa [hP_mean] using (variance_eq_integral hP2.aemeasurable).symm]
    linarith
  have hc_pos : 0 < c := by
    have hVP := hP_sc.variance_id_pos hP2
    nlinarith
  have hP_cramer : (locationFisherInfo P).toReal * Var[id; P] = 1 := by
    have hJ : (locationFisherInfo P).toReal = ∫ x, (s_P x) ^ 2 ∂P := by
      rw [hP_sc.toReal_locationFisherInfo_eq_integral_sq]
      exact integral_congr_ae (hP_ae.mono fun _ hx ↦ congrArg (· ^ 2) hx)
    have hsP_sq : ∫ x, (s_P x) ^ 2 ∂P = (c / t) ^ 2 * Var[id; P] := by
      have heq_f : (fun x ↦ (s_P x) ^ 2) = fun x ↦ (c / t) ^ 2 * x ^ 2 := funext fun x ↦ by
        have hlin := hsP_lin x; rw [hd0, add_zero] at hlin
        rw [show s_P x = (c / t) * x by field_simp [ht.ne']; linarith]; ring
      rw [heq_f, integral_const_mul,
        show ∫ x : ℝ, x ^ 2 ∂P = Var[id; P] from by
          simpa [hP_mean] using (variance_eq_integral hP2.aemeasurable).symm]
    rw [hJ, hsP_sq,
      show (c / t) ^ 2 * Var[id; P] * Var[id; P] = (c * Var[id; P] / t) ^ 2 by ring,
      ← hP_cov, div_self ht.ne', one_pow]
  obtain ⟨v_P, _, hP_gauss⟩ := (hP_sc.locationFisherInfo_mul_variance_eq_one_iff hP2).mp hP_cramer
  rw [hP_mean] at hP_gauss
  have hvP_eq : v_P = (t / c).toNNReal := by
    ext
    have hv : Var[id; P] = (v_P : ℝ) := by
      rw [hP_def, hP_gauss, variance_id_gaussianReal]
    rw [hv] at hP_cov
    rw [Real.coe_toNNReal _ (div_pos ht hc_pos).le]
    field_simp [hc_pos.ne']
    linarith
  have hvar_M : Var[id; M] = (t / r ^ 2) * (c⁻¹ - 1) := by
    have hv : Var[id; P] = (v_P : ℝ) := by
      rw [hP_def, hP_gauss, variance_id_gaussianReal]
    rw [hP_def, Measure.conv, variance_id_map measurable_add.aemeasurable] at hv
    change Var[fun p : ℝ × ℝ ↦ id p.1 + id p.2;
        (M.map (r * ·)).prod (gaussianReal 0 t.toNNReal)] = _ at hv
    rw [variance_add_prod hM'2 (memLp_id_gaussianReal' 2 (by norm_num)),
      variance_id_gaussianReal, hvP_eq,
      Real.coe_toNNReal _ ht.le, Real.coe_toNNReal _ (div_pos ht hc_pos).le,
      variance_id_map (measurable_const_mul r).aemeasurable, variance_const_mul] at hv
    change r ^ 2 * Var[id; M] + t = t / c at hv
    field_simp [hr.ne', hc_pos.ne'] at hv ⊢
    linarith
  rw [hvP_eq] at hP_gauss
  exact ⟨hc_pos, hvar_M, hP_gauss⟩

private lemma eq_gaussianReal_of_scaled_conv_gaussian {M : Measure ℝ} [IsProbabilityMeasure M]
    {r c : ℝ} (hr : 0 < r) (hc : 0 < c) {v : ℝ≥0} (hv : (v : ℝ) = c⁻¹ - 1)
    (hgauss : (M.map (r * ·)) ∗ gaussianReal 0 (r ^ 2).toNNReal =
      gaussianReal 0 (r ^ 2 / c).toNNReal) :
    M = gaussianReal 0 v := by
  have _ : IsProbabilityMeasure (M.map (r * ·)) := isProb_map (measurable_const_mul r).aemeasurable
  refine Measure.ext_of_charFun (funext fun u ↦ ?_)
  have hcf := congrFun (congrArg charFun hgauss) (u / r)
  rw [charFun_conv, charFun_map_mul, charFun_gaussianReal, charFun_gaussianReal,
    mul_div_cancel₀ u hr.ne'] at hcf
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub] at hcf
  have hsimp : -(((r ^ 2).toNNReal : ℂ) * ((u / r : ℝ) : ℂ) ^ 2 / 2) =
      -((u : ℂ) ^ 2 / 2) := by
    have hreal : -(((r ^ 2).toNNReal : ℝ) * (u / r) ^ 2 / 2) = -(u ^ 2 / 2) := by
      rw [Real.coe_toNNReal _ (sq_pos_of_pos hr).le]; field_simp [hr.ne']
    exact_mod_cast hreal
  have hrhs_simp : -(((r ^ 2 / c).toNNReal : ℂ) * ((u / r : ℝ) : ℂ) ^ 2 / 2) =
      -((u : ℂ) ^ 2 / 2) - ((v : ℂ) * (u : ℂ) ^ 2 / 2) := by
    have hreal : -(((r ^ 2 / c).toNNReal : ℝ) * (u / r) ^ 2 / 2) =
        -(u ^ 2 / 2) - (v : ℝ) * u ^ 2 / 2 := by
      rw [Real.coe_toNNReal _ (div_pos (sq_pos_of_pos hr) hc).le, hv]
      field_simp [hr.ne', hc.ne']; ring
    exact_mod_cast hreal
  rw [hsimp, hrhs_simp, sub_eq_add_neg, Complex.exp_add,
    mul_comm (Complex.exp (-((u : ℂ) ^ 2 / 2)))] at hcf
  have hne : Complex.exp (-((u : ℂ) ^ 2 / 2)) ≠ 0 := Complex.exp_ne_zero _
  have hcf_u : charFun M u = Complex.exp (-((v : ℂ) * (u : ℂ) ^ 2 / 2)) :=
    mul_right_cancel₀ hne hcf
  rw [charFun_gaussianReal]
  simpa [neg_div] using hcf_u

private lemma ae_eq_of_hasLocationScore_eq_measure {M₁ M₂ : Measure ℝ} (hM : M₁ = M₂)
    {ρ₁ : Lp ℝ 2 M₁} {ρ₂ : Lp ℝ 2 M₂} (h₁ : HasLocationScore M₁ ρ₁)
    (h₂ : HasLocationScore M₂ ρ₂) {s : ℝ → ℝ} (hs : (ρ₂ : ℝ → ℝ) =ᵐ[M₂] s) :
    (ρ₁ : ℝ → ℝ) =ᵐ[M₁] s := by
  subst hM; rw [h₁.unique h₂]; exact hs

private lemma linear_epi_equality_fisherInfo_eq {μ' ν' : Measure ℝ}
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν'] (hμ'2 : MemLp id 2 μ')
    (hν'2 : MemLp id 2 ν') (hμ'_bot : ⊥ < diffEntropy μ') (hν'_bot : ⊥ < diffEntropy ν')
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (heq_L : (diffEntropy (μ' ∗ ν')).toReal - a * (diffEntropy μ').toReal -
      (1 - a) * (diffEntropy ν').toReal =
      -(2⁻¹ * (a * Real.log a + (1 - a) * Real.log (1 - a))))
    (hμ'ν'_bot : ⊥ < diffEntropy (μ' ∗ ν')) :
    (locationFisherInfo ((μ' ∗ ν') ∗ gaussianReal 0 (1 : ℝ).toNNReal)).toReal =
      a ^ 2 * (locationFisherInfo (μ' ∗ gaussianReal 0 a.toNNReal)).toReal +
        (1 - a) ^ 2 * (locationFisherInfo (ν' ∗ gaussianReal 0 (1 - a).toNNReal)).toReal := by
  have hμ'ν'2 : MemLp id 2 (μ' ∗ ν') := memLp_id_two_conv hμ'2 hν'2
  set L : ℝ := -(2⁻¹ * (a * Real.log a + (1 - a) * Real.log (1 - a)))
  let φ : ℝ → ℝ := fun t ↦ (diffEntropy ((μ' ∗ ν') ∗ gaussianReal 0 t.toNNReal)).toReal -
    a * (diffEntropy (μ' ∗ gaussianReal 0 (a * t).toNNReal)).toReal -
    (1 - a) * (diffEntropy (ν' ∗ gaussianReal 0 ((1 - a) * t).toNNReal)).toReal
  have hderiv (t : ℝ) (ht : 0 < t) : HasDerivAt φ
      (2⁻¹ * ((locationFisherInfo ((μ' ∗ ν') ∗ gaussianReal 0 t.toNNReal)).toReal -
        a ^ 2 * (locationFisherInfo (μ' ∗ gaussianReal 0 (a * t).toNNReal)).toReal -
        (1 - a) ^ 2 * (locationFisherInfo (ν' ∗ gaussianReal 0 ((1 - a) * t).toNNReal)).toReal))
      t := by
    have hdR := hasDerivAt_toReal_diffEntropy_conv_gaussianReal hμ'ν'2 ht
    have hdP := ((hasDerivAt_toReal_diffEntropy_conv_gaussianReal hμ'2 (mul_pos ha0 ht)).comp t
      (by simpa using (hasDerivAt_id t).const_mul a)).const_mul a
    have hdQ := ((hasDerivAt_toReal_diffEntropy_conv_gaussianReal hν'2
      (mul_pos (sub_pos.mpr ha1) ht)).comp t
      (by simpa using (hasDerivAt_id t).const_mul (1 - a))).const_mul (1 - a)
    exact ((hdR.sub hdP).sub hdQ).congr_deriv (by ring)
  have hanti : AntitoneOn φ (Set.Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun t (ht : 0 < t) ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦
        (hderiv t (by rwa [interior_Ioi] at ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have ht0 : 0 < t := by rwa [interior_Ioi] at ht
    rw [(hderiv t ht0).deriv]
    have hP := hasLocationScore_gaussianSmoothedScore μ'
      (Real.toNNReal_pos.mpr (mul_pos ha0 ht0)).ne'
    have hQ := hasLocationScore_gaussianSmoothedScore ν'
      (Real.toNNReal_pos.mpr (mul_pos (sub_pos.mpr ha1) ht0)).ne'
    have hid := hP.toReal_locationFisherInfo_conv_add_integral_sq hQ
      (hP.conv (ν' ∗ gaussianReal 0 ((1 - a) * t).toNNReal)) a
    have hsq : 0 ≤ ∫ p,
        (a * gaussianSmoothedScore μ' (Real.toNNReal_pos.mpr (mul_pos ha0 ht0)).ne' p.1 +
          (1 - a) * gaussianSmoothedScore ν'
            (Real.toNNReal_pos.mpr (mul_pos (sub_pos.mpr ha1) ht0)).ne' p.2 -
          convLocationScore hP (ν' ∗ gaussianReal 0 ((1 - a) * t).toNNReal) (p.1 + p.2)) ^ 2
        ∂((μ' ∗ gaussianReal 0 (a * t).toNNReal).prod
          (ν' ∗ gaussianReal 0 ((1 - a) * t).toNNReal)) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hle : (locationFisherInfo ((μ' ∗ gaussianReal 0 (a * t).toNNReal) ∗
        (ν' ∗ gaussianReal 0 ((1 - a) * t).toNNReal))).toReal ≤
        a ^ 2 * (locationFisherInfo (μ' ∗ gaussianReal 0 (a * t).toNNReal)).toReal +
        (1 - a) ^ 2 * (locationFisherInfo (ν' ∗ gaussianReal 0 ((1 - a) * t).toNNReal)).toReal :=
      by linarith
    rw [conv_gaussianReal_split μ' ν' ha0 ha1 ht0] at hle; linarith
  have hlim_top : Tendsto φ atTop (𝓝 L) := by
    set V₁ := Var[id; μ' ∗ ν']; set V₂ := Var[id; μ']; set V₃ := Var[id; ν']
    have hV1 := variance_nonneg id (μ' ∗ ν')
    have hV2 := variance_nonneg id μ'; have hV3 := variance_nonneg id ν'
    have hlog_div (V c : ℝ) (hc : 0 < c) :
        Tendsto (fun t : ℝ ↦ Real.log (V / t + c)) atTop (𝓝 (Real.log c)) := by
      have h1 : Tendsto (fun t : ℝ ↦ V / t + c) atTop (𝓝 c) := by
        rw [show (fun t : ℝ ↦ V / t + c) = fun t ↦ V * t⁻¹ + c from funext fun _ ↦ by ring]
        simpa using (tendsto_inv_atTop_zero.const_mul V).add_const c
      exact (Real.continuousAt_log hc.ne').tendsto.comp h1
    have hlog_lim : Tendsto (fun t : ℝ ↦ 2⁻¹ * (Real.log (V₁ / t + 1) -
        a * Real.log (V₂ / t + a) - (1 - a) * Real.log (V₃ / t + (1 - a)))) atTop (𝓝 L) := by
      have h := (((hlog_div V₁ 1 one_pos).sub ((hlog_div V₂ a ha0).const_mul a)).sub
        ((hlog_div V₃ (1 - a) (sub_pos.mpr ha1)).const_mul (1 - a))).const_mul (2⁻¹ : ℝ)
      rwa [Real.log_one, show 2⁻¹ * (0 - a * Real.log a - (1 - a) * Real.log (1 - a)) = L by
        dsimp only [L]; ring] at h
    have hkl_sc (M : Measure ℝ) [IsProbabilityMeasure M] (hM2 : MemLp id 2 M) {c : ℝ}
        (hc : 0 < c) : Tendsto (fun t : ℝ ↦ (klDiv (M ∗ gaussianReal 0 (c * t).toNNReal)
          (gaussianReal (∫ x, x ∂M) (Var[id; M] + c * t).toNNReal)).toReal) atTop (𝓝 0) := by
      refine squeeze_zero' (g := fun t : ℝ ↦ Var[id; M] / (2 * c * t))
        (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        have hkl := ENNReal.toReal_le_of_le_ofReal
          (div_nonneg (variance_nonneg id M) (by positivity))
          (klDiv_conv_gaussianReal_add_le hM2 (mul_pos hc ht))
        rwa [show 2 * (c * t) = 2 * c * t by ring] at hkl
      · rw [show (fun t : ℝ ↦ Var[id; M] / (2 * c * t)) =
            fun t ↦ (Var[id; M] / (2 * c)) * t⁻¹ from funext fun _ ↦ by ring]
        simpa using tendsto_inv_atTop_zero.const_mul (Var[id; M] / (2 * c))
    have htot := ((hlog_lim.sub (by simpa [one_mul] using hkl_sc _ hμ'ν'2 one_pos)).add
      ((hkl_sc _ hμ'2 ha0).const_mul a)).add
      ((hkl_sc _ hν'2 (sub_pos.mpr ha1)).const_mul (1 - a))
    simp only [mul_zero, sub_zero, add_zero] at htot
    refine htot.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hc_pos : 0 < 2 * π * Real.exp 1 * t := by positivity
    dsimp only [φ]
    rw [toReal_diffEntropy_conv_gaussianReal_eq_sub_klDiv hμ'ν'2 ht,
      toReal_diffEntropy_conv_gaussianReal_eq_sub_klDiv hμ'2 (mul_pos ha0 ht),
      toReal_diffEntropy_conv_gaussianReal_eq_sub_klDiv hν'2 (mul_pos (sub_pos.mpr ha1) ht),
      show Real.log (2 * π * Real.exp 1 * (V₁ + t)) =
        Real.log (2 * π * Real.exp 1 * t) + Real.log (V₁ / t + 1) by
          rw [← Real.log_mul hc_pos.ne' (by positivity)]; congr 1; field_simp [ht.ne'],
      show Real.log (2 * π * Real.exp 1 * (V₂ + a * t)) =
        Real.log (2 * π * Real.exp 1 * t) + Real.log (V₂ / t + a) by
          rw [← Real.log_mul hc_pos.ne' (by positivity)]; congr 1; field_simp [ht.ne'],
      show Real.log (2 * π * Real.exp 1 * (V₃ + (1 - a) * t)) =
        Real.log (2 * π * Real.exp 1 * t) + Real.log (V₃ / t + (1 - a)) by
          rw [← Real.log_mul hc_pos.ne' (by positivity)]; congr 1; field_simp [ht.ne']]
    ring
  have htoReal_tendsto (M : Measure ℝ) [IsProbabilityMeasure M] (hM2 : MemLp id 2 M)
      (hM_bot : ⊥ < diffEntropy M) :
      Tendsto (fun ε : ℝ ↦ (diffEntropy (M ∗ gaussianReal 0 ε.toNNReal)).toReal)
        (𝓝[>] 0) (𝓝 (diffEntropy M).toReal) :=
    (EReal.tendsto_toReal (diffEntropy_ne_top_of_memLp_two hM2) hM_bot.ne').comp
      (tendsto_diffEntropy_conv_gaussianReal_nhdsWithin_zero hM2)
  have hscale (c : ℝ) (hc : 0 < c) : Tendsto (fun t : ℝ ↦ c * t) (𝓝[>] 0) (𝓝[>] 0) := by
    have hcont : Tendsto (fun t : ℝ ↦ c * t) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_const_mul c).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcont
      (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ mul_pos hc ht)
  have hlim_zero : Tendsto φ (𝓝[>] 0) (𝓝 L) := by
    rw [← heq_L]
    exact ((htoReal_tendsto _ hμ'ν'2 hμ'ν'_bot).sub
      (((htoReal_tendsto _ hμ'2 hμ'_bot).comp (hscale a ha0)).const_mul a)).sub
      (((htoReal_tendsto _ hν'2 hν'_bot).comp (hscale (1 - a) (sub_pos.mpr ha1))).const_mul
        (1 - a))
  have hφ_ev : φ =ᶠ[𝓝 1] fun _ ↦ L := by
    filter_upwards [Ioi_mem_nhds one_pos] with t (ht : 0 < t)
    exact le_antisymm
      (ge_of_tendsto hlim_zero
        (Filter.Eventually.mono (Ioo_mem_nhdsGT ht) fun ε hε ↦ hanti hε.1 ht hε.2.le))
      (le_of_tendsto hlim_top
        ((eventually_ge_atTop t).mono fun T hT ↦ hanti ht (ht.trans_le hT) hT))
  have hd1 := (hderiv 1 one_pos).unique ((hasDerivAt_const (1 : ℝ) L).congr_of_eventuallyEq hφ_ev)
  rw [mul_one, mul_one] at hd1; linarith

/-- **Equality rigidity in Barron's entropy jump inequality**: if `μ, ν` are zero-mean
probability measures on `ℝ` with finite second moments and finite differential entropies, and
`lam ∈ (0, 1)`, then
`diffEntropy (scaledConv μ ν lam) = lam² * diffEntropy μ + (1 - lam²) * diffEntropy ν`
holds if and only if there exists `v > 0` such that `μ = gaussianReal 0 v` and
`ν = gaussianReal 0 v`. -/
theorem scaledConv_diffEntropy_eq_iff_gaussianReal_same_var {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ2 : MemLp id 2 μ) (hν2 : MemLp id 2 ν)
    (hμ_mean : ∫ x, x ∂μ = 0) (hν_mean : ∫ x, x ∂ν = 0)
    (hμ_bot : ⊥ < diffEntropy μ) (hν_bot : ⊥ < diffEntropy ν)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    diffEntropy (scaledConv μ ν lam) =
        ((lam ^ 2 : ℝ) : EReal) * diffEntropy μ +
          ((1 - lam ^ 2 : ℝ) : EReal) * diffEntropy ν ↔
      ∃ v : ℝ≥0, v ≠ 0 ∧ μ = gaussianReal 0 v ∧ ν = gaussianReal 0 v := by
  have hμ_coe : ((diffEntropy μ).toReal : EReal) = diffEntropy μ :=
    EReal.coe_toReal (diffEntropy_ne_top_of_memLp_two hμ2) hμ_bot.ne'
  have hν_coe : ((diffEntropy ν).toReal : EReal) = diffEntropy ν :=
    EReal.coe_toReal (diffEntropy_ne_top_of_memLp_two hν2) hν_bot.ne'
  set a : ℝ := lam ^ 2; set b : ℝ := Real.sqrt (1 - a)
  have ha0 : 0 < a := sq_pos_of_pos hlam0; have ha1 : a < 1 := by nlinarith [hlam0, hlam1]
  have hb0 : 0 < b := Real.sqrt_pos.mpr (sub_pos.mpr ha1)
  have h1a : 1 - a = b ^ 2 := (Real.sq_sqrt (sub_pos.mpr ha1).le).symm
  constructor
  · intro heq
    let μ' := μ.map (lam * ·); let ν' := ν.map (b * ·)
    have _ : IsProbabilityMeasure μ' := isProb_map (measurable_const_mul lam).aemeasurable
    have _ : IsProbabilityMeasure ν' := isProb_map (measurable_const_mul b).aemeasurable
    have hμ'2 : MemLp id 2 μ' :=
      (memLp_map_measure_iff aestronglyMeasurable_id (measurable_const_mul lam).aemeasurable).mpr
        (hμ2.const_mul lam)
    have hν'2 : MemLp id 2 ν' :=
      (memLp_map_measure_iff aestronglyMeasurable_id (measurable_const_mul b).aemeasurable).mpr
        (hν2.const_mul b)
    have hμ'ν'2 : MemLp id 2 (μ' ∗ ν') := memLp_id_two_conv hμ'2 hν'2
    have hμ'_bot : ⊥ < diffEntropy μ' := by
      rw [diffEntropy_map_const_mul μ hlam0, ← hμ_coe, ← EReal.coe_add]; exact EReal.bot_lt_coe _
    have hν'_bot : ⊥ < diffEntropy ν' := by
      rw [diffEntropy_map_const_mul ν hb0, ← hν_coe, ← EReal.coe_add]; exact EReal.bot_lt_coe _
    have hμ'_coe := EReal.coe_toReal (diffEntropy_ne_top_of_memLp_two hμ'2) hμ'_bot.ne'
    have hν'_coe := EReal.coe_toReal (diffEntropy_ne_top_of_memLp_two hν'2) hν'_bot.ne'
    have hconv_eq : μ' ∗ ν' = scaledConv μ ν lam := rfl
    have hμ'ν'_bot : ⊥ < diffEntropy (μ' ∗ ν') := by
      rw [hconv_eq, heq, ← hμ_coe, ← hν_coe, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
      exact EReal.bot_lt_coe _
    have hμ'ν'_coe := EReal.coe_toReal (diffEntropy_ne_top_of_memLp_two hμ'ν'2) hμ'ν'_bot.ne'
    have hHμ' : (diffEntropy μ').toReal = (diffEntropy μ).toReal + 2⁻¹ * Real.log a := by
      have hf := diffEntropy_map_const_mul μ hlam0
      rw [← hμ'_coe, ← hμ_coe, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hf
      have hlog : Real.log lam = 2⁻¹ * Real.log a := by
        rw [show a = lam ^ 2 from rfl, Real.log_pow]; push_cast; ring
      linarith
    have hHν' : (diffEntropy ν').toReal = (diffEntropy ν).toReal + 2⁻¹ * Real.log (1 - a) := by
      have hf := diffEntropy_map_const_mul ν hb0
      rw [← hν'_coe, ← hν_coe, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hf
      have hlog : Real.log b = 2⁻¹ * Real.log (1 - a) := by
        dsimp only [b]; rw [Real.log_sqrt (sub_pos.mpr ha1).le]; ring
      linarith
    have heq_real : (diffEntropy (μ' ∗ ν')).toReal =
        a * (diffEntropy μ).toReal + (1 - a) * (diffEntropy ν).toReal := by
      have h0 := heq
      rwa [← hconv_eq, ← hμ'ν'_coe, ← hμ_coe, ← hν_coe, ← EReal.coe_mul, ← EReal.coe_mul,
        ← EReal.coe_add, EReal.coe_eq_coe_iff] at h0
    have hJ_eq := linear_epi_equality_fisherInfo_eq hμ'2 hν'2 hμ'_bot hν'_bot ha0 ha1
      (by rw [heq_real, hHμ', hHν']; ring) hμ'ν'_bot
    let P := μ' ∗ gaussianReal 0 a.toNNReal; let Q := ν' ∗ gaussianReal 0 (1 - a).toNNReal
    have hPQ_eq : P ∗ Q = (μ' ∗ ν') ∗ gaussianReal 0 (1 : ℝ).toNNReal := by
      simpa [P, Q] using conv_gaussianReal_split μ' ν' ha0 ha1 one_pos
    obtain ⟨ρ_P, hP_sc, hP_ae⟩ := exists_hasLocationScore_gaussian_smoothed μ' ha0
    obtain ⟨ρ_Q, hQ_sc, hQ_ae⟩ := exists_hasLocationScore_gaussian_smoothed ν' (sub_pos.mpr ha1)
    let ρ_conv := convLocationScore hP_sc Q
    have hconv_sc : HasLocationScore (P ∗ Q) ρ_conv := hP_sc.conv Q
    obtain ⟨ρ_R, hR_sc, hR_ae⟩ := exists_hasLocationScore_gaussian_smoothed (μ' ∗ ν') one_pos
    let s_P : ℝ → ℝ := fun x ↦ -deriv (gaussianSmoothedPDF μ' a) x / gaussianSmoothedPDF μ' a x
    let s_Q : ℝ → ℝ :=
      fun y ↦ -deriv (gaussianSmoothedPDF ν' (1 - a)) y / gaussianSmoothedPDF ν' (1 - a) y
    let s_R : ℝ → ℝ :=
      fun z ↦ -deriv (gaussianSmoothedPDF (μ' ∗ ν') 1) z / gaussianSmoothedPDF (μ' ∗ ν') 1 z
    have hconv_ae : (ρ_conv : ℝ → ℝ) =ᵐ[P ∗ Q] s_R :=
      ae_eq_of_hasLocationScore_eq_measure hPQ_eq hconv_sc hR_sc hR_ae
    have hid := hP_sc.toReal_locationFisherInfo_conv_add_integral_sq hQ_sc hconv_sc a
    have hJ_PQ : (locationFisherInfo (P ∗ Q)).toReal =
        (locationFisherInfo ((μ' ∗ ν') ∗ gaussianReal 0 (1 : ℝ).toNNReal)).toReal := by
      rw [hPQ_eq]
    have hint_zero : ∫ p, (a * ρ_P p.1 + (1 - a) * ρ_Q p.2 - ρ_conv (p.1 + p.2)) ^ 2
        ∂(P.prod Q) = 0 := by
      change (locationFisherInfo (P ∗ Q)).toReal +
          ∫ p, (a * ρ_P p.1 + (1 - a) * ρ_Q p.2 - ρ_conv (p.1 + p.2)) ^ 2 ∂(P.prod Q) =
          a ^ 2 * (locationFisherInfo P).toReal + (1 - a) ^ 2 * (locationFisherInfo Q).toReal at hid
      change (locationFisherInfo ((μ' ∗ ν') ∗ gaussianReal 0 (1 : ℝ).toNNReal)).toReal =
          a ^ 2 * (locationFisherInfo P).toReal +
          (1 - a) ^ 2 * (locationFisherInfo Q).toReal at hJ_eq
      linarith
    have hint_lp : MemLp (fun p : ℝ × ℝ ↦ a * ρ_P p.1 + (1 - a) * ρ_Q p.2 - ρ_conv (p.1 + p.2))
        2 (P.prod Q) :=
      (((Lp.memLp ρ_P).comp_measurePreserving measurePreserving_fst).const_mul a |>.add
        (((Lp.memLp ρ_Q).comp_measurePreserving measurePreserving_snd).const_mul (1 - a))).sub
        ((Lp.memLp ρ_conv).comp_measurePreserving (mp_add P Q))
    have hae_PQ : ∀ᵐ p ∂(P.prod Q),
        a * ρ_P p.1 + (1 - a) * ρ_Q p.2 - ρ_conv (p.1 + p.2) = 0 :=
      ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
        hint_lp.integrable_sq).mp hint_zero).mono fun _ hp ↦ sq_eq_zero_iff.mp hp
    have hsP_diff : Differentiable ℝ s_P := fun x ↦
      (((hasDerivAt_deriv_gaussianSmoothedPDF μ' ha0 x).differentiableAt).neg.div
        (hasDerivAt_gaussianSmoothedPDF μ' ha0 x).differentiableAt
        (gaussianSmoothedPDF_pos μ' ha0 x).ne')
    have hsQ_diff : Differentiable ℝ s_Q := fun y ↦
      (((hasDerivAt_deriv_gaussianSmoothedPDF ν' (sub_pos.mpr ha1) y).differentiableAt).neg.div
        (hasDerivAt_gaussianSmoothedPDF ν' (sub_pos.mpr ha1) y).differentiableAt
        (gaussianSmoothedPDF_pos ν' (sub_pos.mpr ha1) y).ne')
    have hsR_diff : Differentiable ℝ s_R := fun z ↦
      (((hasDerivAt_deriv_gaussianSmoothedPDF (μ' ∗ ν') one_pos z).differentiableAt).neg.div
        (hasDerivAt_gaussianSmoothedPDF (μ' ∗ ν') one_pos z).differentiableAt
        (gaussianSmoothedPDF_pos (μ' ∗ ν') one_pos z).ne')
    have hac_PQ : (volume.prod volume : Measure (ℝ × ℝ)) ≪ P.prod Q :=
      ((conv_gaussianReal_absolutelyContinuous_and_symm μ' ha0).2).prod
        ((conv_gaussianReal_absolutelyContinuous_and_symm ν' (sub_pos.mpr ha1)).2)
    have hae_vol_prod : ∀ᵐ p ∂(volume.prod volume : Measure (ℝ × ℝ)),
        a * s_P p.1 + (1 - a) * s_Q p.2 - s_R (p.1 + p.2) = 0 := by
      refine hac_PQ.ae_le ?_
      filter_upwards [hae_PQ,
        measurePreserving_fst.quasiMeasurePreserving.ae_eq_comp hP_ae,
        measurePreserving_snd.quasiMeasurePreserving.ae_eq_comp hQ_ae,
        ae_eq_comp_add_prod hconv_ae] with p hp h1 h2 h3
      change ρ_P p.1 = s_P p.1 at h1
      change ρ_Q p.2 = s_Q p.2 at h2
      rw [← h1, ← h2, ← h3]; exact hp
    have hcont_fn :
        Continuous (fun p : ℝ × ℝ ↦ a * s_P p.1 + (1 - a) * s_Q p.2 - s_R (p.1 + p.2)) :=
      ((continuous_const.mul (hsP_diff.continuous.comp continuous_fst)).add
        (continuous_const.mul (hsQ_diff.continuous.comp continuous_snd))).sub
        (hsR_diff.continuous.comp continuous_add)
    have h_all (x y : ℝ) : s_R (x + y) = a * s_P x + (1 - a) * s_Q y := by
      have h0 : (fun p : ℝ × ℝ ↦ a * s_P p.1 + (1 - a) * s_Q p.2 - s_R (p.1 + p.2)) (x, y) = 0 :=
        congrFun ((hcont_fn.ae_eq_iff_eq (volume.prod volume) continuous_zero).mp hae_vol_prod)
          (x, y)
      dsimp only at h0; linarith
    obtain ⟨c, _, hsP_lin, hsQ_lin⟩ := linear_of_differentiable_add_decomp hsR_diff h_all
    obtain ⟨hc_pos, hvar_μ, hP_gauss⟩ :=
      gaussian_of_linear_smoothed_score hμ2 hμ_mean hlam0 ha0 hP_sc hP_ae hsP_lin
    obtain ⟨_, hvar_ν, hQ_gauss⟩ :=
      gaussian_of_linear_smoothed_score hν2 hν_mean hb0 (sub_pos.mpr ha1) hQ_sc hQ_ae hsQ_lin
    rw [show a / lam ^ 2 = 1 from div_self ha0.ne', one_mul] at hvar_μ
    have hv_pos : 0 < c⁻¹ - 1 := by
      by_contra hle
      have hvar0 : Var[id; μ] = 0 := le_antisymm (hvar_μ ▸ not_lt.mp hle) (variance_nonneg id μ)
      rw [eq_dirac_of_variance_id_eq_zero hμ2 hvar0, diffEntropy_dirac] at hμ_bot
      exact lt_irrefl (⊥ : EReal) hμ_bot
    set v : ℝ≥0 := (c⁻¹ - 1 : ℝ).toNNReal
    have hv_ne : v ≠ 0 := (Real.toNNReal_pos.mpr hv_pos).ne'
    have hv_coe : (v : ℝ) = c⁻¹ - 1 := Real.coe_toNNReal _ hv_pos.le
    refine ⟨v, hv_ne,
      eq_gaussianReal_of_scaled_conv_gaussian hlam0 hc_pos hv_coe hP_gauss,
      eq_gaussianReal_of_scaled_conv_gaussian hb0 hc_pos hv_coe (by rwa [← h1a])⟩
  · rintro ⟨v, hv, rfl, rfl⟩
    have hsc : scaledConv (gaussianReal 0 v) (gaussianReal 0 v) lam = gaussianReal 0 v := by
      refine Measure.ext_of_charFun (funext fun u ↦ ?_)
      rw [scaledConv_def, charFun_conv, charFun_map_mul, charFun_map_mul,
        charFun_gaussianReal, charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
      congr 1
      have hsq : (Real.sqrt (1 - lam ^ 2) : ℂ) ^ 2 = 1 - (lam : ℂ) ^ 2 := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (by nlinarith [hlam0, hlam1])]; push_cast; ring
      push_cast; linear_combination -(v : ℂ) * (u : ℂ) ^ 2 / 2 * hsq
    rw [hsc, diffEntropy_gaussianReal 0 hv, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
    congr 1; ring

/-- **Equal-weight (`1 / √2`) scaled convolution Fisher information inequality**: for any
probability measures `μ, ν` on `ℝ`,
`2 * locationFisherInfo (scaledConv μ ν (1 / Real.sqrt 2)) ≤
  locationFisherInfo μ + locationFisherInfo ν`. -/
theorem locationFisherInfo_scaledConv_sqrt_half_le (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    2 * locationFisherInfo (scaledConv μ ν (1 / Real.sqrt 2)) ≤
      locationFisherInfo μ + locationFisherInfo ν := by
  set c : ℝ := 1 / Real.sqrt 2
  have hc_pos : 0 < c := by positivity
  have hc_sq : c ^ 2 = 2⁻¹ := by
    dsimp only [c]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num), one_div]
  have hsqrt : Real.sqrt (1 - c ^ 2) = c := by
    rw [hc_sq, show (1 - 2⁻¹ : ℝ) = 2⁻¹ by norm_num, Real.sqrt_inv]; dsimp only [c]; ring
  have hsc_eq : scaledConv μ ν c = (μ ∗ ν).map (c * ·) := by
    rw [scaledConv_def, hsqrt]
    have _ := isProb_map (μ := μ) (measurable_const_mul c).aemeasurable
    have _ := isProb_map (μ := ν) (measurable_const_mul c).aemeasurable
    have _ := isProb_map (μ := μ ∗ ν) (measurable_const_mul c).aemeasurable
    refine Measure.ext_of_charFun (funext fun u ↦ ?_)
    simp only [charFun_conv, charFun_map_mul]
  have hJ_map (M : Measure ℝ) :
      locationFisherInfo (M.map (c * ·)) = 2 * locationFisherInfo M := by
    have h := locationFisherInfo_map_affine M hc_pos.ne' 0
    simp only [add_zero] at h
    have hc_inv_sq : c⁻¹ ^ 2 = 2 := by rw [inv_pow, hc_sq, inv_inv]
    rw [h, hc_inv_sq, ENNReal.ofReal_ofNat]
  rw [hsc_eq, hJ_map (μ ∗ ν)]
  by_cases hμ : ∃ ρ_μ : Lp ℝ 2 μ, HasLocationScore μ ρ_μ
  · by_cases hν : ∃ ρ_ν : Lp ℝ 2 ν, HasLocationScore ν ρ_ν
    · obtain ⟨ρ_μ, hρμ⟩ := hμ; obtain ⟨ρ_ν, hρν⟩ := hν
      have hμν := hρμ.conv ν
      have hconv_le := hρμ.toReal_locationFisherInfo_conv_add_integral_sq hρν hμν (2⁻¹ : ℝ)
      have hsq_nn : 0 ≤ ∫ p, ((2⁻¹ : ℝ) * ρ_μ p.1 + (1 - 2⁻¹) * ρ_ν p.2 -
          convLocationScore hρμ ν (p.1 + p.2)) ^ 2 ∂(μ.prod ν) :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hr : 4 * (locationFisherInfo (μ ∗ ν)).toReal ≤
          (locationFisherInfo μ).toReal + (locationFisherInfo ν).toReal := by linarith
      rw [← ENNReal.ofReal_toReal hρμ.locationFisherInfo_ne_top,
        ← ENNReal.ofReal_toReal hρν.locationFisherInfo_ne_top,
        ← ENNReal.ofReal_toReal hμν.locationFisherInfo_ne_top,
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
      have h4 : (2 : ℝ≥0∞) * (2 * ENNReal.ofReal (locationFisherInfo (μ ∗ ν)).toReal) =
          ENNReal.ofReal (4 * (locationFisherInfo (μ ∗ ν)).toReal) := by
        rw [← mul_assoc, show (2 : ℝ≥0∞) * 2 = ENNReal.ofReal 4 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num)]
      rw [h4]
      exact ENNReal.ofReal_le_ofReal hr
    · rw [locationFisherInfo_of_not_exists_hasLocationScore hν, add_top]; exact le_top
  · rw [locationFisherInfo_of_not_exists_hasLocationScore hμ, top_add]; exact le_top

/-- **Dyadic location Fisher-information subadditivity** (product-measure form): for any
`μ : ℕ → Measure ℝ` of probability measures and `m : ℕ`,
`2 ^ m * J((∏_{i < 2^m} μ i).map (x ↦ (√(2^m))⁻¹ * ∑ i, x i)) ≤ ∑ i, J(μ i)`. -/
theorem locationFisherInfo_pi_dyadic_sum_le (μ : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] : ∀ m : ℕ,
    ((2 ^ m : ℕ) : ℝ≥0∞) *
        locationFisherInfo
          ((Measure.pi fun i : Fin (2 ^ m) ↦ μ i).map
            (fun x ↦ (Real.sqrt (2 ^ m : ℝ))⁻¹ * ∑ i : Fin (2 ^ m), x i)) ≤
      ∑ i : Fin (2 ^ m), locationFisherInfo (μ i)
  | 0 => by
    have hmap : (Measure.pi fun i : Fin (2 ^ 0) ↦ μ i).map
        (fun x ↦ (Real.sqrt (2 ^ 0 : ℝ))⁻¹ * ∑ i : Fin (2 ^ 0), x i) = μ 0 := by
      have _ := isProb_map (μ := Measure.pi fun i : Fin (2 ^ 0) ↦ μ i)
        (f := fun x ↦ (Real.sqrt (2 ^ 0 : ℝ))⁻¹ * ∑ i : Fin (2 ^ 0), x i) (by fun_prop)
      refine Measure.ext_of_charFun (funext fun u ↦ ?_)
      rw [charFun_map_mul_comp (by fun_prop),
        iIndepFun.charFun_map_fun_sum_eq_prod (fun i ↦ (measurable_pi_apply i).aemeasurable)
          (iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)), Finset.prod_apply]
      change (∏ x : Fin 1, charFun ((Measure.pi fun i : Fin 1 ↦ μ i.1).map (fun f ↦ f x))
        ((Real.sqrt 1)⁻¹ * u)) = charFun (μ 0) u
      rw [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
        (measurePreserving_eval (fun i : Fin 1 ↦ μ i.1) 0).map_eq, Real.sqrt_one, inv_one, one_mul]
      rfl
    rw [hmap]; simp
  | m + 1 => by
    let e₁ : Fin (2 ^ m) ↪ Fin (2 ^ (m + 1)) :=
      ⟨fun i ↦ ⟨i.1, by have := i.2; rw [pow_succ]; omega⟩,
        fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
    let e₂ : Fin (2 ^ m) ↪ Fin (2 ^ (m + 1)) :=
      ⟨fun i ↦ ⟨2 ^ m + i.1, by have := i.2; rw [pow_succ]; omega⟩,
        fun a b h ↦ Fin.ext (by have := Fin.mk.inj h; omega)⟩
    obtain ⟨hdisj, huniv⟩ := fin_dyadic_univ_eq m
    let ν₁ : Measure ℝ := (Measure.pi fun i : Fin (2 ^ m) ↦ μ (e₁ i).1).map
      (fun x ↦ (Real.sqrt (2 ^ m : ℝ))⁻¹ * ∑ i : Fin (2 ^ m), x i)
    let ν₂ : Measure ℝ := (Measure.pi fun i : Fin (2 ^ m) ↦ μ (e₂ i).1).map
      (fun x ↦ (Real.sqrt (2 ^ m : ℝ))⁻¹ * ∑ i : Fin (2 ^ m), x i)
    have _ : IsProbabilityMeasure ν₁ := isProb_map (by fun_prop)
    have _ : IsProbabilityMeasure ν₂ := isProb_map (by fun_prop)
    have _ : IsProbabilityMeasure ((Measure.pi fun i : Fin (2 ^ (m + 1)) ↦ μ i).map
        (fun x ↦ (Real.sqrt (2 ^ (m + 1) : ℝ))⁻¹ * ∑ i : Fin (2 ^ (m + 1)), x i)) :=
      isProb_map (by fun_prop)
    have hsplit : (Measure.pi fun i : Fin (2 ^ (m + 1)) ↦ μ i).map
        (fun x ↦ (Real.sqrt (2 ^ (m + 1) : ℝ))⁻¹ * ∑ i : Fin (2 ^ (m + 1)), x i) =
        scaledConv ν₁ ν₂ (1 / Real.sqrt 2) := by
      refine Measure.ext_of_charFun (funext fun u ↦ ?_)
      have hsqrt_m1 : (Real.sqrt (2 ^ (m + 1) : ℝ))⁻¹ =
          (1 / Real.sqrt 2) * (Real.sqrt (2 ^ m : ℝ))⁻¹ := by
        rw [pow_succ, Real.sqrt_mul (by positivity), one_div, mul_inv,
          mul_comm (Real.sqrt (2 ^ m : ℝ))⁻¹ (Real.sqrt 2)⁻¹]
      have h1m : Real.sqrt (1 - (1 / Real.sqrt 2) ^ 2) = 1 / Real.sqrt 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num),
          show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, Real.sqrt_div (by norm_num), Real.sqrt_one]
      have hlhs : charFun ((Measure.pi fun i : Fin (2 ^ (m + 1)) ↦ μ i).map
          (fun x ↦ (Real.sqrt (2 ^ (m + 1) : ℝ))⁻¹ * ∑ i : Fin (2 ^ (m + 1)), x i)) u =
          ∏ i : Fin (2 ^ (m + 1)), charFun (μ i) ((Real.sqrt (2 ^ (m + 1) : ℝ))⁻¹ * u) := by
        rw [charFun_map_mul_comp (by fun_prop),
          iIndepFun.charFun_map_fun_sum_eq_prod (fun i ↦ (measurable_pi_apply i).aemeasurable)
            (iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)), Finset.prod_apply]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [(measurePreserving_eval (fun j : Fin (2 ^ (m + 1)) ↦ μ j.1) i).map_eq]
      have hrhs1 : charFun (ν₁.map ((1 / Real.sqrt 2) * ·)) u =
          ∏ i : Fin (2 ^ m), charFun (μ (e₁ i).1)
            ((1 / Real.sqrt 2) * (Real.sqrt (2 ^ m : ℝ))⁻¹ * u) := by
        dsimp only [ν₁]
        rw [charFun_map_mul, charFun_map_mul_comp (by fun_prop),
          iIndepFun.charFun_map_fun_sum_eq_prod (fun i ↦ (measurable_pi_apply i).aemeasurable)
            (iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)), Finset.prod_apply]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [(measurePreserving_eval (fun j : Fin (2 ^ m) ↦ μ (e₁ j).1) i).map_eq]; ring_nf
      have hrhs2 : charFun (ν₂.map (Real.sqrt (1 - (1 / Real.sqrt 2) ^ 2) * ·)) u =
          ∏ i : Fin (2 ^ m), charFun (μ (e₂ i).1)
            ((1 / Real.sqrt 2) * (Real.sqrt (2 ^ m : ℝ))⁻¹ * u) := by
        dsimp only [ν₂]
        rw [h1m, charFun_map_mul, charFun_map_mul_comp (by fun_prop),
          iIndepFun.charFun_map_fun_sum_eq_prod (fun i ↦ (measurable_pi_apply i).aemeasurable)
            (iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)), Finset.prod_apply]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [(measurePreserving_eval (fun j : Fin (2 ^ m) ↦ μ (e₂ j).1) i).map_eq]; ring_nf
      rw [hlhs, scaledConv_def, charFun_conv, hrhs1, hrhs2]
      have hprod : (∏ i : Fin (2 ^ (m + 1)), charFun (μ i) ((Real.sqrt (2 ^ (m + 1) : ℝ))⁻¹ * u)) =
          (∏ i : Fin (2 ^ m), charFun (μ (e₁ i).1) ((Real.sqrt (2 ^ (m + 1) : ℝ))⁻¹ * u)) *
            ∏ i : Fin (2 ^ m), charFun (μ (e₂ i).1) ((Real.sqrt (2 ^ (m + 1) : ℝ))⁻¹ * u) := by
        rw [huniv, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
      rw [hprod, hsqrt_m1]
    have hih1 := locationFisherInfo_pi_dyadic_sum_le (fun k ↦ μ (if k < 2 ^ m then k else 0)) m
    have hih1' : ((2 ^ m : ℕ) : ℝ≥0∞) * locationFisherInfo ν₁ ≤
        ∑ i : Fin (2 ^ m), locationFisherInfo (μ (e₁ i).1) := by
      have heq1 (i : Fin (2 ^ m)) : μ (if (i : ℕ) < 2 ^ m then i else 0) = μ (e₁ i).1 := by
        simp only [i.isLt, ↓reduceIte]; rfl
      simp_rw [heq1] at hih1
      exact hih1
    have hih2' : ((2 ^ m : ℕ) : ℝ≥0∞) * locationFisherInfo ν₂ ≤
        ∑ i : Fin (2 ^ m), locationFisherInfo (μ (e₂ i).1) :=
      locationFisherInfo_pi_dyadic_sum_le (fun k ↦ μ (2 ^ m + k)) m
    have hsum_split : (∑ i : Fin (2 ^ (m + 1)), locationFisherInfo (μ i)) =
        (∑ i : Fin (2 ^ m), locationFisherInfo (μ (e₁ i).1)) +
          ∑ i : Fin (2 ^ m), locationFisherInfo (μ (e₂ i).1) := by
      rw [huniv, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
    have hstep := locationFisherInfo_scaledConv_sqrt_half_le ν₁ ν₂
    calc ((2 ^ (m + 1) : ℕ) : ℝ≥0∞) *
          locationFisherInfo ((Measure.pi fun i : Fin (2 ^ (m + 1)) ↦ μ i).map
            (fun x ↦ (Real.sqrt (2 ^ (m + 1) : ℝ))⁻¹ * ∑ i : Fin (2 ^ (m + 1)), x i))
        = ((2 ^ m : ℕ) : ℝ≥0∞) * (2 * locationFisherInfo (scaledConv ν₁ ν₂ (1 / Real.sqrt 2))) := by
          rw [hsplit, pow_succ, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
      _ ≤ ((2 ^ m : ℕ) : ℝ≥0∞) * (locationFisherInfo ν₁ + locationFisherInfo ν₂) :=
          mul_le_mul_of_nonneg_left hstep zero_le
      _ = ((2 ^ m : ℕ) : ℝ≥0∞) * locationFisherInfo ν₁ +
            ((2 ^ m : ℕ) : ℝ≥0∞) * locationFisherInfo ν₂ := mul_add _ _ _
      _ ≤ ∑ i : Fin (2 ^ m), locationFisherInfo (μ (e₁ i).1) +
            ∑ i : Fin (2 ^ m), locationFisherInfo (μ (e₂ i).1) := add_le_add hih1' hih2'
      _ = ∑ i : Fin (2 ^ (m + 1)), locationFisherInfo (μ i) := hsum_split.symm

/-- **Gaussian-smoothed dyadic location Fisher-information subadditivity**: for any
`μ : ℕ → Measure ℝ` of probability measures, `m : ℕ`, and `t : ℝ≥0`,
`2 ^ m * J((∏_{i < 2^m} μ i).map (x ↦ (√(2^m))⁻¹ * ∑ i, x i) ∗ N(0, t)) ≤
  ∑ i, J(μ i ∗ N(0, t))`. -/
theorem locationFisherInfo_pi_dyadic_sum_conv_gaussianReal_le (μ : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (m : ℕ) (t : ℝ≥0) :
    ((2 ^ m : ℕ) : ℝ≥0∞) *
        locationFisherInfo
          (((Measure.pi fun i : Fin (2 ^ m) ↦ μ i).map
            (fun x ↦ (Real.sqrt (2 ^ m : ℝ))⁻¹ * ∑ i : Fin (2 ^ m), x i)) ∗
              gaussianReal 0 t) ≤
      ∑ i : Fin (2 ^ m), locationFisherInfo (μ i ∗ gaussianReal 0 t) := by
  have _ : IsProbabilityMeasure ((Measure.pi fun i : Fin (2 ^ m) ↦ μ i).map
      (fun x ↦ (Real.sqrt (2 ^ m : ℝ))⁻¹ * ∑ i : Fin (2 ^ m), x i)) :=
    isProb_map (by fun_prop)
  have _ : IsProbabilityMeasure ((Measure.pi fun i : Fin (2 ^ m) ↦ μ i ∗ gaussianReal 0 t).map
      (fun x ↦ (Real.sqrt (2 ^ m : ℝ))⁻¹ * ∑ i : Fin (2 ^ m), x i)) :=
    isProb_map (by fun_prop)
  have hconv_eq :
      ((Measure.pi fun i : Fin (2 ^ m) ↦ μ i).map
        (fun x ↦ (Real.sqrt (2 ^ m : ℝ))⁻¹ * ∑ i : Fin (2 ^ m), x i)) ∗ gaussianReal 0 t =
      (Measure.pi fun i : Fin (2 ^ m) ↦ μ i ∗ gaussianReal 0 t).map
        (fun x ↦ (Real.sqrt (2 ^ m : ℝ))⁻¹ * ∑ i : Fin (2 ^ m), x i) := by
    refine Measure.ext_of_charFun (funext fun u ↦ ?_)
    rw [charFun_conv, charFun_map_mul_comp (by fun_prop), charFun_map_mul_comp (by fun_prop),
      iIndepFun.charFun_map_fun_sum_eq_prod (fun i ↦ (measurable_pi_apply i).aemeasurable)
        (iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)),
      iIndepFun.charFun_map_fun_sum_eq_prod (fun i ↦ (measurable_pi_apply i).aemeasurable)
        (iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)),
      Finset.prod_apply, Finset.prod_apply]
    have h1 (i : Fin (2 ^ m)) :
        charFun ((Measure.pi fun j : Fin (2 ^ m) ↦ μ j).map (fun p ↦ p i))
          ((Real.sqrt (2 ^ m : ℝ))⁻¹ * u) =
        charFun (μ i) ((Real.sqrt (2 ^ m : ℝ))⁻¹ * u) := by
      rw [(measurePreserving_eval (fun j : Fin (2 ^ m) ↦ μ j.1) i).map_eq]
    have h2 (i : Fin (2 ^ m)) :
        charFun ((Measure.pi fun j : Fin (2 ^ m) ↦ μ j ∗ gaussianReal 0 t).map (fun p ↦ p i))
          ((Real.sqrt (2 ^ m : ℝ))⁻¹ * u) =
        charFun (μ i) ((Real.sqrt (2 ^ m : ℝ))⁻¹ * u) *
          charFun (gaussianReal 0 t) ((Real.sqrt (2 ^ m : ℝ))⁻¹ * u) := by
      rw [(measurePreserving_eval (fun j : Fin (2 ^ m) ↦ μ j.1 ∗ gaussianReal 0 t) i).map_eq,
        charFun_conv]
    simp_rw [h1, h2, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_nat_mul]
    congr 1
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
    have hreal : -((t : ℝ) * u ^ 2 / 2) =
        ((2 ^ m : ℕ) : ℝ) * -((t : ℝ) * ((Real.sqrt (2 ^ m : ℝ))⁻¹ * u) ^ 2 / 2) := by
      rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), Nat.cast_pow, Nat.cast_ofNat]
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [h2m]
    exact_mod_cast hreal
  have hpi := locationFisherInfo_pi_dyadic_sum_le
    (fun k ↦ (if k < 2 ^ m then μ k ∗ gaussianReal 0 t else gaussianReal 0 t)) m
  have heq : (fun i : Fin (2 ^ m) ↦
      if (i : ℕ) < 2 ^ m then μ i ∗ gaussianReal 0 t else gaussianReal 0 t) =
      fun i : Fin (2 ^ m) ↦ μ i ∗ gaussianReal 0 t := funext fun i ↦ by simp [i.isLt]
  rw [hconv_eq]
  simpa [heq] using hpi

/-- **Dyadic location Fisher-information subadditivity** (`iIndepFun` random-variable form): for
independent real random variables `W : Fin (2 ^ m) → Ω → ℝ` on `(Ω, P)`,
`2 ^ m * J(P.map (ω ↦ (√(2^m))⁻¹ * ∑ i, W i ω)) ≤ ∑ i, J(P.map (W i))`. -/
theorem locationFisherInfo_dyadic_conv_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (m : ℕ) (W : Fin (2 ^ m) → Ω → ℝ)
    (hW_meas : ∀ i, AEMeasurable (W i) P) (hW_ind : iIndepFun W P) :
    ((2 ^ m : ℕ) : ℝ≥0∞) *
        locationFisherInfo
          (P.map (fun ω ↦ (Real.sqrt (2 ^ m : ℝ))⁻¹ * ∑ i : Fin (2 ^ m), W i ω)) ≤
      ∑ i : Fin (2 ^ m), locationFisherInfo (P.map (W i)) := by
  let μ : ℕ → Measure ℝ := fun k ↦ if h : k < 2 ^ m then P.map (W ⟨k, h⟩) else Measure.dirac 0
  have _ (k : ℕ) : IsProbabilityMeasure (μ k) := by
    dsimp only [μ]
    split_ifs with h
    · exact isProb_map (hW_meas ⟨k, h⟩)
    · infer_instance
  have hsum_meas : AEMeasurable (fun ω ↦ ∑ i : Fin (2 ^ m), W i ω) P :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ hW_meas i
  have h_eq : P.map (fun ω ↦ (Real.sqrt (2 ^ m : ℝ))⁻¹ * ∑ i : Fin (2 ^ m), W i ω) =
      (Measure.pi fun i : Fin (2 ^ m) ↦ μ i).map
        (fun x ↦ (Real.sqrt (2 ^ m : ℝ))⁻¹ * ∑ i : Fin (2 ^ m), x i) := by
    have _ : IsProbabilityMeasure
        (P.map (fun ω ↦ (Real.sqrt (2 ^ m : ℝ))⁻¹ * ∑ i : Fin (2 ^ m), W i ω)) :=
      isProb_map ((measurable_const_mul _).comp_aemeasurable hsum_meas)
    have _ : IsProbabilityMeasure ((Measure.pi fun i : Fin (2 ^ m) ↦ μ i).map
        (fun x ↦ (Real.sqrt (2 ^ m : ℝ))⁻¹ * ∑ i : Fin (2 ^ m), x i)) :=
      isProb_map (by fun_prop)
    refine Measure.ext_of_charFun (funext fun u ↦ ?_)
    rw [charFun_map_mul_comp hsum_meas, charFun_map_mul_comp (by fun_prop),
      hW_ind.charFun_map_fun_sum_eq_prod hW_meas,
      iIndepFun.charFun_map_fun_sum_eq_prod (fun i ↦ (measurable_pi_apply i).aemeasurable)
        (iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)),
      Finset.prod_apply, Finset.prod_apply]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [(measurePreserving_eval (fun j : Fin (2 ^ m) ↦ μ j.1) i).map_eq]
    dsimp only [μ]; simp [i.isLt]
  have hμ_eq (i : Fin (2 ^ m)) : μ i.1 = P.map (W i) := by
    dsimp only [μ]; simp [i.isLt]
  simpa [h_eq, hμ_eq] using locationFisherInfo_pi_dyadic_sum_le μ m

end ScaledConvAndEntropyJump

end Papers.arxiv_2608_30579
