module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grégoire Lambrecht, Mathieu Laurière,
   "Population-Aware Imitation Learning in Mean-field Games with Common Noise", arXiv:2605.03357
   (v2), https://arxiv.org/abs/2605.03357v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_03357.Divergences

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-State Common-Noise Mean Field Game Example

Formalizes an analytical finite-horizon realization of the Section 4.6 Two-State Common-Noise
Mean Field Game of Grégoire Lambrecht and Mathieu Laurière,
*Population-Aware Imitation Learning in Mean-field Games with Common Noise* (`arXiv:2605.03357v2`),
verified under standard Lean axioms:

- **Two-state model (`twoStateMFG`)**: Finite-horizon (`H = 3`) model on
  `TwoStateNoise := Set.Icc (1 / 5 : ℝ) (4 / 5)` with symmetric 4-atom common noise `twoStateNu0`,
  explicit mean-field Lipschitz constants `(1 / 2, 25 / 8)` (`isMeanFieldLipschitzMFG_twoStateMFG`),
  and uniform reward boundedness `isRewardBounded_twoStateMFG` (`rmax = 1` over `Set.univ`).
- **Equilibrium, vanilla separation, and joint non-vacuity**: Analytical population-aware Nash
  equilibrium `twoStateExpertPolicy` (`isNashEquilibrium_twoStateExpert`,
  `exploitability_twoStateExpert_eq_zero`), strict positive exploitability separation
  `twoState_vanilla_pos_exploitability` for every population-unaware policy, and joint non-vacuity
  `twoState_joint_nonvacuity` of all hypotheses of Theorems 3.1, 3.2, 3.5, and 3.6 and the
  relative evaluation metrics.

## Main declarations

- `TwoStateNoise`, `twoStatePerturb`, `twoStateNu0`, `isProb_twoStateNu0`, `twoStateP`,
  `twoStateR`, `twoStateMFG`, `isMeanFieldLipschitzMFG_twoStateMFG`, `isRewardBounded_twoStateMFG`.
- `twoStateMeanPush`, `twoStateExpertPolicy`, `isPointwiseLipschitz_twoStateExpert`,
  `value_eq_twoStateExpert`, `isNashEquilibrium_twoStateExpert`,
  `exploitability_twoStateExpert_eq_zero`.
- `twoStateLipPolicies`, `twoState_vanilla_pos_exploitability`, `twoStateApproxPolicy`,
  `twoState_joint_nonvacuity`.

## Source correspondence

Corresponds to `Arxiv_v2.tex` (`arXiv:2605.03357v2`), Section 4.6
`\label{subsection:example1}` (lines 597–660): `TwoStateNoise`, `twoStatePerturb`, `twoStateNu0`,
`twoStateMFG`, `isRewardBounded_twoStateMFG`, `twoStateExpertPolicy`, `twoStateLipPolicies`,
`twoState_vanilla_pos_exploitability`, and `twoState_joint_nonvacuity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_03357

open Convexity MeasureTheory

/-! ### Shared Binary Simplex and Strategy Builders -/

private lemma measurable_simplex_weight {S : Type*} (s : S) :
    Measurable fun p : StdSimplex ℝ S ↦ p.weights s :=
  (measurable_pi_apply s).comp StdSimplex.measurable_toFun_comp_weights

private lemma simplex_weights_zero (ρ : StdSimplex ℝ (Fin 2)) : ρ.weights 0 = 1 - ρ.weights 1 := by
  have h := ρ.total_of_fintype; rw [Fin.sum_univ_two] at h; linarith

private lemma simplex_weight_le_one {S : Type*} (ρ : StdSimplex ℝ S) (s : S) : ρ.weights s ≤ 1 := by
  by_cases hs : s ∈ ρ.weights.support
  · exact (Finset.single_le_sum (fun i _ ↦ ρ.weights_nonneg i) hs).trans_eq ρ.total
  · rw [Finsupp.notMem_support_iff.mp hs]; norm_num

private lemma simplex_weights_one_mem_Icc (ρ : StdSimplex ℝ (Fin 2)) :
    ρ.weights 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨ρ.weights_nonneg 1, simplex_weight_le_one ρ 1⟩

private lemma simplexL1Dist_fin2 (ρ₁ ρ₂ : StdSimplex ℝ (Fin 2)) :
    simplexL1Dist ρ₁ ρ₂ = 2 * |ρ₁.weights 1 - ρ₂.weights 1| := by
  rw [simplexL1Dist_def, Fin.sum_univ_two, simplex_weights_zero ρ₁, simplex_weights_zero ρ₂,
    show (1 - ρ₁.weights 1) - (1 - ρ₂.weights 1) = -(ρ₁.weights 1 - ρ₂.weights 1) by ring,
    abs_neg]; ring

private noncomputable def mkBinarySimplex (w : ℝ) (hw : 0 ≤ w ∧ w ≤ 1) : StdSimplex ℝ (Fin 2) :=
  mkStdSimplex (fun s : Fin 2 ↦ if s = 0 then 1 - w else w)
    (fun s ↦ by fin_cases s <;> dsimp <;> linarith [hw.1, hw.2])
    (by rw [Fin.sum_univ_two]; norm_num)

private lemma weights_mkBinarySimplex_one (w : ℝ) (hw : 0 ≤ w ∧ w ≤ 1) :
    (mkBinarySimplex w hw).weights 1 = w := by simp [mkBinarySimplex]

private lemma measurable_mkBinarySimplex {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ}
    (hf01 : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) (hfm : Measurable f) :
    Measurable fun ω ↦ mkBinarySimplex (f ω) (hf01 ω) := by
  rw [StdSimplex.measurable_iff_toFun_comp_weights, measurable_pi_iff]
  intro s; fin_cases s <;> [simpa [mkBinarySimplex] using hfm.const_sub 1;
    simpa [mkBinarySimplex] using hfm]

private noncomputable def mkBinaryStrat {X : Type*} [Fintype X] (p : X → StdSimplex ℝ X → ℝ)
    (hp : ∀ x ρ, 0 ≤ p x ρ ∧ p x ρ ≤ 1) (hpm : ∀ x, Measurable (p x)) : Strategy X (Fin 2) where
  toFun x ρ := mkBinarySimplex (p x ρ) (hp x ρ)
  measurable_toFun x := measurable_mkBinarySimplex (hp x) (hpm x)

private lemma weights_mkBinaryStrat_one {X : Type*} [Fintype X] (p : X → StdSimplex ℝ X → ℝ)
    (hp : ∀ x ρ, 0 ≤ p x ρ ∧ p x ρ ≤ 1) (hpm : ∀ x, Measurable (p x)) (x : X)
    (ρ : StdSimplex ℝ X) : (mkBinaryStrat p hp hpm x ρ).weights 1 = p x ρ := by
  simp [mkBinaryStrat, weights_mkBinarySimplex_one]

private lemma isPointwiseLipschitzPolicy_of_binary {H : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (π : Policy (Fin 2) (Fin 2) H)
    (hπ : ∀ (n : Fin H) (x : Fin 2) (ρ₁ ρ₂ : StdSimplex ℝ (Fin 2)),
      |(π n x ρ₁).weights 1 - (π n x ρ₂).weights 1| ≤ L * |ρ₁.weights 1 - ρ₂.weights 1|) :
    IsPointwiseLipschitzPolicy L π := by
  rw [isPointwiseLipschitzPolicy_def]; exact ⟨hL, fun n x ρ₁ ρ₂ ↦ by
    rw [simplexL1Dist_fin2, simplexL1Dist_fin2]; linarith [hπ n x ρ₁ ρ₂]⟩

private lemma isPointwiseLipschitzPolicy_mono {X A : Type*} [Fintype X] [Fintype A] {H : ℕ}
    {L₁ L₂ : ℝ} (hL : L₁ ≤ L₂) {π : Policy X A H} (hπ : IsPointwiseLipschitzPolicy L₁ π) :
    IsPointwiseLipschitzPolicy L₂ π := by
  rw [isPointwiseLipschitzPolicy_def] at hπ ⊢; exact ⟨hπ.1.trans hL, fun n x ρ₁ ρ₂ ↦
    (hπ.2 n x ρ₁ ρ₂).trans (mul_le_mul_of_nonneg_right hL (simplexL1Dist_nonneg ρ₁ ρ₂))⟩

private noncomputable def popAct1 (σ : Strategy (Fin 2) (Fin 2)) (ρ' ρ : StdSimplex ℝ (Fin 2)) :
    ℝ := ∑ x : Fin 2, ρ'.weights x * (σ x ρ).weights 1

private lemma popAct1_mem_Icc (σ : Strategy (Fin 2) (Fin 2)) (ρ' ρ : StdSimplex ℝ (Fin 2)) :
    0 ≤ popAct1 σ ρ' ρ ∧ popAct1 σ ρ' ρ ≤ 1 := by
  rw [popAct1, Fin.sum_univ_two, simplex_weights_zero ρ']
  have h0 := simplex_weights_one_mem_Icc (σ 0 ρ); have h1 := simplex_weights_one_mem_Icc (σ 1 ρ)
  have hw := simplex_weights_one_mem_Icc ρ'
  constructor <;> nlinarith [h0.1, h0.2, h1.1, h1.2, hw.1, hw.2]

private lemma fin2_meanFieldStep_weights_one {E0 : Type*}
    [TopologicalSpace E0] [PolishSpace E0] [MeasurableSpace E0] [BorelSpace E0]
    (M : CommonNoiseMFG (Fin 2) (Fin 2) E0) (n : Fin M.H) (ρ' : StdSimplex ℝ (Fin 2))
    (π : Policy (Fin 2) (Fin 2) M.H) (ρ : StdSimplex ℝ (Fin 2)) (e0 : E0) (g : Fin 2 → ℝ)
    (hg : ∀ x a, (M.P x a ρ e0).weights 1 = g a) :
    (meanFieldStep M n ρ' π ρ e0).weights 1 =
      (1 - popAct1 (π n) ρ' ρ) * g 0 + popAct1 (π n) ρ' ρ * g 1 := by
  rw [weights_meanFieldStep, popAct1]; simp only [hg]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    simplex_weights_zero (π n 0 ρ), simplex_weights_zero (π n 1 ρ),
    simplex_weights_zero ρ']; ring

private lemma sum_weights_mul_le {X A : Type*} [Fintype X] [Fintype A]
    (ρ : StdSimplex ℝ (X × A)) (f : X → A → ℝ) {C : ℝ} (hC : ∀ x a, f x a ≤ C) :
    (∑ x : X, ∑ a : A, ρ.weights (x, a) * f x a) ≤ C :=
  (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun a _ ↦
    mul_le_mul_of_nonneg_left (hC x a) (ρ.weights_nonneg _)).trans_eq
    (by rw [← Fintype.sum_prod_type (fun p : X × A ↦ ρ.weights p * C), ← Finset.sum_mul,
      ρ.total_of_fintype, one_mul])

/-! ### Section 4.6 Two-State Common-Noise MFG -/

/-- Compact positive-margin common-noise interval `[1/5, 4/5]` for the two-state MFG. -/
abbrev TwoStateNoise : Type := Set.Icc (1 / 5 : ℝ) (4 / 5)

private noncomputable def twoStateAtom1 : TwoStateNoise := ⟨1 / 5, by norm_num⟩
private noncomputable def twoStateAtom2 : TwoStateNoise := ⟨2 / 5, by norm_num⟩
private noncomputable def twoStateAtom3 : TwoStateNoise := ⟨3 / 5, by norm_num⟩
private noncomputable def twoStateAtom4 : TwoStateNoise := ⟨4 / 5, by norm_num⟩
private noncomputable def twoStateDenom (e p : ℝ) : ℝ := e * p + (1 - e) * (1 - p)

private lemma twoStateDenom_pos {e p : ℝ} (he : e ∈ Set.Icc (1 / 5 : ℝ) (4 / 5))
    (hp : p ∈ Set.Icc (0 : ℝ) 1) : 1 / 5 ≤ twoStateDenom e p ∧ 0 < twoStateDenom e p :=
  ⟨by rw [twoStateDenom]; nlinarith [he.1, he.2, hp.1, hp.2],
   by rw [twoStateDenom]; nlinarith [he.1, he.2, hp.1, hp.2]⟩

private noncomputable def twoStatePush (e p : ℝ) : ℝ := (e * p) / twoStateDenom e p

private lemma twoStatePush_mem_Icc {e p : ℝ} (he : e ∈ Set.Icc (1 / 5 : ℝ) (4 / 5))
    (hp : p ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ twoStatePush e p ∧ twoStatePush e p ≤ 1 := by
  have hden := (twoStateDenom_pos he hp).2
  have hprod : 0 ≤ (1 - e) * (1 - p) := mul_nonneg (by linarith [he.2]) (by linarith [hp.2])
  have hle : e * p ≤ twoStateDenom e p := by rw [twoStateDenom]; linarith
  exact ⟨div_nonneg (mul_nonneg (by linarith [he.1]) hp.1) hden.le, (div_le_one hden).mpr hle⟩

private lemma twoStatePush_half (e : ℝ) : twoStatePush e (1 / 2) = e := by
  rw [twoStatePush, show twoStateDenom e (1 / 2) = 1 / 2 by rw [twoStateDenom]; ring]; ring

private lemma twoStatePush_sub_abs_le {e p₁ p₂ : ℝ} (he : e ∈ Set.Icc (1 / 5 : ℝ) (4 / 5))
    (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) :
    |twoStatePush e p₁ - twoStatePush e p₂| ≤ (25 / 4 : ℝ) * |p₁ - p₂| := by
  obtain ⟨hden1, hd1⟩ := twoStateDenom_pos he hp₁
  obtain ⟨hden2, hd2⟩ := twoStateDenom_pos he hp₂
  rw [show twoStatePush e p₁ - twoStatePush e p₂ =
      (e * (1 - e) * (p₁ - p₂)) / (twoStateDenom e p₁ * twoStateDenom e p₂) by
      rw [twoStatePush, twoStatePush]; field_simp [hd1.ne', hd2.ne']; simp [twoStateDenom]; ring,
    abs_div, abs_mul, abs_of_pos (mul_pos hd1 hd2),
    abs_of_nonneg (mul_nonneg (by linarith [he.1]) (by linarith [he.2]))]
  exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right
    (by nlinarith [sq_nonneg (2 * e - 1)] : e * (1 - e) ≤ 1 / 4) (abs_nonneg _))
    (by norm_num) (by nlinarith : 1 / 25 ≤ twoStateDenom e p₁ * twoStateDenom e p₂)).trans_eq
    (by ring)

/-- Perturbed probability measure `[e0 ρ]` on `Fin 2`, sending state `1` to
`(e0 * ρ(1)) / (e0 * ρ(1) + (1 - e0) * ρ(0))`. -/
noncomputable def twoStatePerturb (e0 : TwoStateNoise) (ρ : StdSimplex ℝ (Fin 2)) :
    StdSimplex ℝ (Fin 2) :=
  mkBinarySimplex (twoStatePush e0.1 (ρ.weights 1))
    (twoStatePush_mem_Icc e0.2 (simplex_weights_one_mem_Icc ρ))

private lemma weights_twoStatePerturb_one (e0 : TwoStateNoise) (ρ : StdSimplex ℝ (Fin 2)) :
    (twoStatePerturb e0 ρ).weights 1 = twoStatePush e0.1 (ρ.weights 1) := by
  simp [twoStatePerturb, weights_mkBinarySimplex_one]

/-- Symmetric 4-atom common-noise distribution `ν0` on `{1/5, 2/5, 3/5, 4/5} ⊂ TwoStateNoise`. -/
noncomputable def twoStateNu0 : Measure TwoStateNoise :=
  (1 / 4 : ENNReal) • (Measure.dirac twoStateAtom1 + Measure.dirac twoStateAtom2 +
    Measure.dirac twoStateAtom3 + Measure.dirac twoStateAtom4)

/-- `twoStateNu0` is a probability measure. -/
theorem isProb_twoStateNu0 : IsProbabilityMeasure twoStateNu0 := by
  refine ⟨?_⟩; rw [twoStateNu0]
  simp only [smul_apply, add_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply]
  rw [show (1 + 1 + 1 + 1 : ENNReal) = 4 by norm_num, one_div,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

private lemma integral_twoStateNu0 (f : TwoStateNoise → ℝ) :
    ∫ e, f e ∂twoStateNu0 =
      (1 / 4 : ℝ) * (f twoStateAtom1 + f twoStateAtom2 + f twoStateAtom3 + f twoStateAtom4) := by
  have hd : ∀ e, Integrable f (Measure.dirac e) := fun _ ↦ integrable_dirac eNorm_lt_top
  rw [twoStateNu0, integral_smul_measure,
    integral_add_measure (((hd _).add_measure (hd _)).add_measure (hd _)) (hd _),
    integral_add_measure ((hd _).add_measure (hd _)) (hd _), integral_add_measure (hd _) (hd _),
    integral_dirac, integral_dirac, integral_dirac, integral_dirac, smul_eq_mul,
    show (1 / 4 : ENNReal).toReal = 1 / 4 by norm_num]

/-- Transition kernel `twoStateP x a ρ e0 = (1/2) * δ_a + (1/2) * [e0 ρ]` on `Fin 2`. -/
noncomputable def twoStateP (_ a : Fin 2) (ρ : StdSimplex ℝ (Fin 2)) (e0 : TwoStateNoise) :
    StdSimplex ℝ (Fin 2) :=
  mkBinarySimplex
    ((1 / 2 : ℝ) * (if a = 1 then 1 else 0) + (1 / 2 : ℝ) * (twoStatePerturb e0 ρ).weights 1)
    (by have hp := (twoStatePerturb e0 ρ).weights_nonneg 1
        have hp1 := (simplex_weights_one_mem_Icc (twoStatePerturb e0 ρ)).2
        split_ifs <;> constructor <;> linarith)

private lemma weights_twoStateP_one (x a : Fin 2) (ρ : StdSimplex ℝ (Fin 2)) (e0 : TwoStateNoise) :
    (twoStateP x a ρ e0).weights 1 =
      (1 / 2 : ℝ) * (if a = 1 then 1 else 0) + (1 / 2 : ℝ) * twoStatePush e0.1 (ρ.weights 1) := by
  simp [twoStateP, weights_mkBinarySimplex_one, weights_twoStatePerturb_one]

/-- Joint measurability of `twoStateP x a`. -/
theorem measurable_twoStateP (x a : Fin 2) :
    Measurable fun p : StdSimplex ℝ (Fin 2) × TwoStateNoise ↦ twoStateP x a p.1 p.2 := by
  rw [StdSimplex.measurable_iff_toFun_comp_weights, measurable_pi_iff]
  have he : Measurable fun p : StdSimplex ℝ (Fin 2) × TwoStateNoise ↦ (p.2 : ℝ) :=
    continuous_subtype_val.measurable.comp measurable_snd
  have hw : Measurable fun p : StdSimplex ℝ (Fin 2) × TwoStateNoise ↦ p.1.weights 1 :=
    (measurable_simplex_weight 1).comp measurable_fst
  have hpush : Measurable fun p : StdSimplex ℝ (Fin 2) × TwoStateNoise ↦
      twoStatePush p.2.1 (p.1.weights 1) :=
    (he.mul hw).div ((he.mul hw).add ((he.const_sub 1).mul (hw.const_sub 1)))
  intro s; fin_cases s
  · simpa [twoStateP, mkBinarySimplex, weights_twoStatePerturb_one] using
      ((hpush.const_mul (1 / 2 : ℝ)).const_add _).const_sub 1
  · simpa [twoStateP, mkBinarySimplex, weights_twoStatePerturb_one] using
      (hpush.const_mul (1 / 2 : ℝ)).const_add _

/-- Congestion reward `r(x, a, ρ) = -ρ(x)` on `Fin 2`. -/
def twoStateR (x _ : Fin 2) (ρ : StdSimplex ℝ (Fin 2)) : ℝ := -(ρ.weights x)

/-- Measurability of `twoStateR x a`. -/
theorem measurable_twoStateR (x a : Fin 2) : Measurable (twoStateR x a) :=
  continuous_neg.measurable.comp (measurable_simplex_weight x)

/-- Two-state Common-Noise MFG on `TwoStateNoise` with horizon `H = 3`, initial law
`ρ0 = (1/2, 1/2)`, transition kernel `twoStateP`, congestion reward `twoStateR`, and symmetric
4-atom common-noise distribution `twoStateNu0`. -/
noncomputable abbrev twoStateMFG : CommonNoiseMFG (Fin 2) (Fin 2) TwoStateNoise where
  ν0 := twoStateNu0
  isProb_ν0 := isProb_twoStateNu0
  P := twoStateP
  measurable_P := measurable_twoStateP
  r := twoStateR
  measurable_r := measurable_twoStateR
  H := 3
  hH := by norm_num
  ρ0 := mkStdSimplex (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num)
    (by rw [Fin.sum_univ_two]; norm_num)

/-- Mean-field Lipschitz regularity of `twoStateMFG` with `(Lr, LP) = (1 / 2, 25 / 8)`. -/
theorem isMeanFieldLipschitzMFG_twoStateMFG :
    IsMeanFieldLipschitzMFG twoStateMFG (1 / 2) (25 / 8) := by
  rw [isMeanFieldLipschitzMFG_iff, isRewardLipschitz_iff, isKernelLipschitz_iff]
  refine ⟨⟨by norm_num, fun x _ ρ₁ ρ₂ ↦ ?_⟩, ⟨by norm_num, fun x a ρ₁ ρ₂ e0 ↦ ?_⟩⟩
  · rw [simplexL1Dist_fin2]
    fin_cases x <;> dsimp <;> simp only [twoStateR, simplex_weights_zero] <;>
      rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (ρ₁.weights 1 - ρ₂.weights 1), neg_le_abs (ρ₁.weights 1 - ρ₂.weights 1)]
  · rw [simplexL1Dist_fin2, simplexL1Dist_fin2, weights_twoStateP_one, weights_twoStateP_one,
      show ((1 / 2 : ℝ) * (if a = 1 then 1 else 0) + (1 / 2 : ℝ) * twoStatePush e0.1
        (ρ₁.weights 1)) - ((1 / 2 : ℝ) * (if a = 1 then 1 else 0) + (1 / 2 : ℝ) *
        twoStatePush e0.1 (ρ₂.weights 1)) = (1 / 2 : ℝ) * (twoStatePush e0.1 (ρ₁.weights 1) -
        twoStatePush e0.1 (ρ₂.weights 1)) by ring, abs_mul, abs_of_nonneg (by norm_num)]
    linarith [twoStatePush_sub_abs_le e0.2
      (simplex_weights_one_mem_Icc ρ₁) (simplex_weights_one_mem_Icc ρ₂)]

/-- Expected perturbed weight `twoStateMeanPush p = E_{e ~ ν0}[[e (1 - p, p)](1)]` at
`p ∈ [0, 1]`. -/
noncomputable def twoStateMeanPush (p : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (twoStatePush (1 / 5) p + twoStatePush (2 / 5) p +
    twoStatePush (3 / 5) p + twoStatePush (4 / 5) p)

private lemma twoStateMeanPush_mem_Icc {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ twoStateMeanPush p ∧ twoStateMeanPush p ≤ 1 := by
  have h := fun e he ↦ twoStatePush_mem_Icc (e := e) he hp; rw [twoStateMeanPush]
  constructor <;> linarith [h (1 / 5) (by norm_num), h (2 / 5) (by norm_num),
    h (3 / 5) (by norm_num), h (4 / 5) (by norm_num)]

private lemma twoStateMeanPush_sub_abs_le {p₁ p₂ : ℝ} (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) 1) :
    |twoStateMeanPush p₁ - twoStateMeanPush p₂| ≤ (25 / 4 : ℝ) * |p₁ - p₂| := by
  let f (e : ℝ) := twoStatePush e p₁ - twoStatePush e p₂
  have h := fun e he ↦ twoStatePush_sub_abs_le (e := e) he hp₁ hp₂
  have ha := (abs_add_le _ _).trans (add_le_add
    (abs_add_le (f (1 / 5)) (f (2 / 5))) (abs_add_le (f (3 / 5)) (f (4 / 5))))
  rw [show twoStateMeanPush p₁ - twoStateMeanPush p₂ = (1 / 4 : ℝ) * ((f (1 / 5) + f (2 / 5)) +
    (f (3 / 5) + f (4 / 5))) by simp only [twoStateMeanPush, f]; ring, abs_mul,
    abs_of_nonneg (by norm_num)]
  dsimp [f] at ha; linarith [h (1 / 5) (by norm_num), h (2 / 5) (by norm_num),
    h (3 / 5) (by norm_num), h (4 / 5) (by norm_num)]

private lemma measurable_twoStateMeanPush :
    Measurable fun ρ : StdSimplex ℝ (Fin 2) ↦ twoStateMeanPush (ρ.weights 1) := by
  have hw := measurable_simplex_weight (S := Fin 2) 1
  have hp (c : ℝ) : Measurable fun ρ : StdSimplex ℝ (Fin 2) ↦ twoStatePush c (ρ.weights 1) :=
    (hw.const_mul c).div ((hw.const_mul c).add ((hw.const_sub 1).const_mul (1 - c)))
  exact ((((hp _).add (hp _)).add (hp _)).add (hp _)).const_mul (1 / 4)

/-- Analytical population-aware Nash equilibrium policy for `twoStateMFG`: `(1/2, 1/2)` at steps
`n = 0, 2`, and `(twoStateMeanPush (ρ 1), 1 - twoStateMeanPush (ρ 1))` at step `n = 1`. -/
noncomputable def twoStateExpertPolicy : Policy (Fin 2) (Fin 2) 3
  | ⟨0, _⟩ => mkBinaryStrat (fun _ _ ↦ 1 / 2) (fun _ _ ↦ by norm_num) (fun _ ↦ measurable_const)
  | ⟨1, _⟩ => mkBinaryStrat (fun _ ρ ↦ 1 - twoStateMeanPush (ρ.weights 1))
      (fun _ ρ ↦ have h := twoStateMeanPush_mem_Icc (simplex_weights_one_mem_Icc ρ)
        ⟨by linarith [h.2], by linarith [h.1]⟩)
      (fun _ ↦ measurable_twoStateMeanPush.const_sub 1)
  | ⟨2, _⟩ => mkBinaryStrat (fun _ _ ↦ 1 / 2) (fun _ _ ↦ by norm_num) (fun _ ↦ measurable_const)

/-- `twoStateExpertPolicy` is pointwise `10`-Lipschitz in the population distribution. -/
theorem isPointwiseLipschitz_twoStateExpert :
    IsPointwiseLipschitzPolicy 10 twoStateExpertPolicy := by
  refine isPointwiseLipschitzPolicy_of_binary (by norm_num) twoStateExpertPolicy fun n x ρ₁ ρ₂ ↦ ?_
  fin_cases n <;> dsimp [twoStateExpertPolicy] <;>
    rw [weights_mkBinaryStrat_one, weights_mkBinaryStrat_one]
  · simp
  · rw [show (1 - twoStateMeanPush (ρ₁.weights 1)) - (1 - twoStateMeanPush (ρ₂.weights 1)) =
        -(twoStateMeanPush (ρ₁.weights 1) - twoStateMeanPush (ρ₂.weights 1)) by ring, abs_neg]
    linarith [twoStateMeanPush_sub_abs_le (simplex_weights_one_mem_Icc ρ₁)
      (simplex_weights_one_mem_Icc ρ₂), abs_nonneg (ρ₁.weights 1 - ρ₂.weights 1)]
  · simp

/-- `twoStateMFG` satisfies `IsRewardBounded` on `Set.univ` with `rmax = 1`. -/
theorem isRewardBounded_twoStateMFG : IsRewardBounded twoStateMFG Set.univ 1 :=
  (isRewardBounded_iff_ae _ _).mpr ⟨by norm_num, fun π _ n x a ↦
    Filter.Eventually.of_forall fun ω ↦ by
      rw [show twoStateMFG.r x a (popMeanField twoStateMFG π n ω) =
        -((popMeanField twoStateMFG π n ω).weights x) from rfl, abs_neg,
        abs_of_nonneg ((popMeanField twoStateMFG π n ω).weights_nonneg x)]
      exact simplex_weight_le_one _ x⟩

/-! ### Integration and Step-by-Step Value Helpers for `twoStateMFG` -/

private lemma integrable_twoStateNu0 (f : TwoStateNoise → ℝ) : Integrable f twoStateNu0 := by
  have h (e) : Integrable f (Measure.dirac e) := integrable_dirac eNorm_lt_top
  rw [twoStateNu0]
  exact ((((h _).add_measure (h _)).add_measure (h _)).add_measure (h _)).smul_measure (by norm_num)

private lemma integral_twoStateNoise_split (f : NoiseTrajectory twoStateMFG → ℝ)
    (hf : Integrable f (noiseMeasure twoStateMFG)) :
    ∫ ω, f ω ∂noiseMeasure twoStateMFG =
      ∫ e₁, (∫ e₂, f ![e₁, e₂] ∂twoStateNu0) ∂twoStateNu0 := by
  have := isProb_twoStateNu0
  let e : NoiseTrajectory twoStateMFG ≃ᵐ TwoStateNoise × TwoStateNoise :=
    MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ TwoStateNoise)
  have mp : MeasurePreserving e (noiseMeasure twoStateMFG) (twoStateNu0.prod twoStateNu0) := by
    rw [noiseMeasure_def]; exact measurePreserving_piFinTwo (fun _ : Fin 2 ↦ twoStateNu0)
  let g : TwoStateNoise × TwoStateNoise → ℝ := fun p ↦ f ![p.1, p.2]
  have heq : f = fun ω ↦ g (e ω) :=
    funext fun ω ↦ congrArg f (funext fun i ↦ by fin_cases i <;> rfl)
  have hint : Integrable g (twoStateNu0.prod twoStateNu0) := by
    rw [← mp.integrable_comp_emb e.measurableEmbedding]; rwa [← show f = g ∘ e from heq]
  conv_lhs => rw [heq]; rw [mp.integral_comp' g, integral_prod g hint]

private noncomputable def twoStateStepVal (π π' : Policy (Fin 2) (Fin 2) 3) (n : Fin 3)
    (ω : NoiseTrajectory twoStateMFG) : ℝ :=
  ∑ x : Fin 2, ∑ a : Fin 2, (stateActionLaw twoStateMFG π π' n ω).weights (x, a) *
    twoStateMFG.r x a (popMeanField twoStateMFG π n ω)

private lemma integrable_twoStateStepVal (π π' : Policy (Fin 2) (Fin 2) 3) (n : Fin 3) :
    Integrable (twoStateStepVal π π' n) (noiseMeasure twoStateMFG) := by
  refine integrable_of_bounded_noiseMeasure twoStateMFG (Finset.measurable_sum _ fun x _ ↦
    Finset.measurable_sum _ fun a _ ↦ ((measurable_simplex_weight (x, a)).comp
      (measurable_stateActionLaw twoStateMFG π π' n)).mul ((twoStateMFG.measurable_r x a).comp
      (measurable_popMeanField twoStateMFG π n))) (C := 1) fun ω ↦ ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun _ _ ↦
    Finset.abs_sum_le_sum_abs _ _).trans ?_)
  rw [show (∑ x : Fin 2, ∑ a : Fin 2, |(stateActionLaw twoStateMFG π π' n ω).weights (x, a) *
        twoStateMFG.r x a (popMeanField twoStateMFG π n ω)|) =
      ∑ x : Fin 2, ∑ a : Fin 2, (stateActionLaw twoStateMFG π π' n ω).weights (x, a) *
        |twoStateMFG.r x a (popMeanField twoStateMFG π n ω)| from
    Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun a _ ↦ by
      rw [abs_mul, abs_of_nonneg ((stateActionLaw twoStateMFG π π' n ω).weights_nonneg _)]]
  exact sum_weights_mul_le _ _ fun x a ↦ by
    rw [show twoStateMFG.r x a _ = -((popMeanField twoStateMFG π n ω).weights x) from rfl, abs_neg,
      abs_of_nonneg ((popMeanField twoStateMFG π n ω).weights_nonneg x)]
    exact simplex_weight_le_one _ x

private lemma value_twoState_eq_sum (π' π : Policy (Fin 2) (Fin 2) 3) :
    value twoStateMFG π' π =
      ∫ ω, twoStateStepVal π π' 0 ω ∂noiseMeasure twoStateMFG +
      ∫ ω, twoStateStepVal π π' 1 ω ∂noiseMeasure twoStateMFG +
      ∫ ω, twoStateStepVal π π' 2 ω ∂noiseMeasure twoStateMFG := by
  rw [value_def]
  have heq : (fun ω ↦ ∑ n : Fin 3, ∑ x : Fin 2, ∑ a : Fin 2,
        (stateActionLaw twoStateMFG π π' n ω).weights (x, a) *
          twoStateMFG.r x a (popMeanField twoStateMFG π n ω)) =
      fun ω ↦ twoStateStepVal π π' 0 ω + twoStateStepVal π π' 1 ω +
        twoStateStepVal π π' 2 ω := by
    ext ω; rw [Fin.sum_univ_three]; simp only [twoStateStepVal, add_assoc]
  have h01 := integral_add (integrable_twoStateStepVal π π' 0) (integrable_twoStateStepVal π π' 1)
  have h012 := integral_add ((integrable_twoStateStepVal π π' 0).add
    (integrable_twoStateStepVal π π' 1)) (integrable_twoStateStepVal π π' 2)
  simp only [Pi.add_apply] at h012; rw [heq, h012, h01]

private lemma twoStateStepVal_eq (π π' : Policy (Fin 2) (Fin 2) 3) (n : Fin 3)
    (ω : NoiseTrajectory twoStateMFG) : twoStateStepVal π π' n ω =
      -(1 - (popMeanField twoStateMFG π n ω).weights 1) +
        (agentMeanField twoStateMFG π π' n ω).weights 1 *
          (1 - 2 * (popMeanField twoStateMFG π n ω).weights 1) := by
  rw [twoStateStepVal, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [weights_stateActionLaw, twoStateR, simplex_weights_zero]; ring

private lemma weights_twoStateStep_one (n : Fin 3) (ρ' ρ : StdSimplex ℝ (Fin 2))
    (π : Policy (Fin 2) (Fin 2) 3) (e0 : TwoStateNoise) :
    (meanFieldStep twoStateMFG n ρ' π ρ e0).weights 1 =
      (1 / 2 : ℝ) * popAct1 (π n) ρ' ρ + (1 / 2 : ℝ) * twoStatePush e0.1 (ρ.weights 1) := by
  rw [fin2_meanFieldStep_weights_one twoStateMFG n ρ' π ρ e0 _
    (fun x a ↦ weights_twoStateP_one x a ρ e0)]
  have h01 : ((0 : Fin 2) = 1) = False := by decide
  simp [h01]; ring

private lemma ts_popMeanField_1 (π : Policy (Fin 2) (Fin 2) 3) (ω : NoiseTrajectory twoStateMFG) :
    popMeanField twoStateMFG π 1 ω =
      meanFieldStep twoStateMFG 0 twoStateMFG.ρ0 π twoStateMFG.ρ0 (ω (0 : Fin 2)) := by
  rw [show (1 : Fin 3) = ⟨0 + 1, by decide⟩ from rfl, popMeanField_succ, popMeanField_zero]; rfl

private lemma ts_popMeanField_2 (π : Policy (Fin 2) (Fin 2) 3) (ω : NoiseTrajectory twoStateMFG) :
    popMeanField twoStateMFG π 2 ω = meanFieldStep twoStateMFG 1
      (popMeanField twoStateMFG π 1 ω) π (popMeanField twoStateMFG π 1 ω) (ω (1 : Fin 2)) := by
  rw [show (2 : Fin 3) = ⟨1 + 1, by decide⟩ from rfl, popMeanField_succ]; rfl

private lemma ts_agentMeanField_1 (π π' : Policy (Fin 2) (Fin 2) 3)
    (ω : NoiseTrajectory twoStateMFG) : agentMeanField twoStateMFG π π' 1 ω =
      meanFieldStep twoStateMFG 0 twoStateMFG.ρ0 π' twoStateMFG.ρ0 (ω (0 : Fin 2)) := by
  rw [show (1 : Fin 3) = ⟨0 + 1, by decide⟩ from rfl, agentMeanField_succ, agentMeanField_zero,
    popMeanField_zero]; rfl

private lemma ts_agentMeanField_2 (π π' : Policy (Fin 2) (Fin 2) 3)
    (ω : NoiseTrajectory twoStateMFG) : agentMeanField twoStateMFG π π' 2 ω = meanFieldStep
      twoStateMFG 1 (agentMeanField twoStateMFG π π' 1 ω) π' (popMeanField twoStateMFG π 1 ω)
      (ω (1 : Fin 2)) := by
  rw [show (2 : Fin 3) = ⟨1 + 1, by decide⟩ from rfl, agentMeanField_succ]; rfl

private lemma twoState_popExpert_weights_zero : (twoStateMFG.ρ0).weights 1 = 1 / 2 :=
  weights_mkStdSimplex (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num)
    (by rw [Fin.sum_univ_two]; norm_num) 1

private lemma twoState_popExpert_weights_one (ω : NoiseTrajectory twoStateMFG) :
    (popMeanField twoStateMFG twoStateExpertPolicy 1 ω).weights 1 =
      1 / 4 + (1 / 2 : ℝ) * (ω (0 : Fin 2)).1 := by
  rw [ts_popMeanField_1, weights_twoStateStep_one, twoState_popExpert_weights_zero,
    twoStatePush_half, show popAct1 (twoStateExpertPolicy 0) twoStateMFG.ρ0 twoStateMFG.ρ0 = 1 / 2
      by rw [popAct1, Fin.sum_univ_two, simplex_weights_zero twoStateMFG.ρ0,
           twoState_popExpert_weights_zero]
         simp [twoStateExpertPolicy, weights_mkBinaryStrat_one]; norm_num]; ring

private lemma twoState_popExpert_weights_two (ω : NoiseTrajectory twoStateMFG) :
    (popMeanField twoStateMFG twoStateExpertPolicy 2 ω).weights 1 =
      (1 / 2 : ℝ) * (1 - twoStateMeanPush (1 / 4 + (1 / 2 : ℝ) * (ω (0 : Fin 2)).1)) +
        (1 / 2 : ℝ) * twoStatePush (ω (1 : Fin 2)).1 (1 / 4 + (1 / 2 : ℝ) * (ω (0 : Fin 2)).1) := by
  rw [ts_popMeanField_2, weights_twoStateStep_one]
  have h1 := twoState_popExpert_weights_one ω
  rw [show popAct1 (twoStateExpertPolicy 1) (popMeanField twoStateMFG twoStateExpertPolicy 1 ω)
      (popMeanField twoStateMFG twoStateExpertPolicy 1 ω) =
      1 - twoStateMeanPush (1 / 4 + (1 / 2 : ℝ) * (ω (0 : Fin 2)).1) by
    rw [popAct1, Fin.sum_univ_two, simplex_weights_zero _]
    simp only [twoStateExpertPolicy, weights_mkBinaryStrat_one, h1]; ring, h1]

/-- For every deviating policy `π'`, `value twoStateMFG π' twoStateExpertPolicy` equals
`value twoStateMFG twoStateExpertPolicy twoStateExpertPolicy`. -/
theorem value_eq_twoStateExpert (π' : Policy (Fin 2) (Fin 2) 3) :
    value twoStateMFG π' twoStateExpertPolicy =
      value twoStateMFG twoStateExpertPolicy twoStateExpertPolicy := by
  have := instIsProbabilityMeasureNoiseMeasure twoStateMFG; have := isProb_twoStateNu0
  have hstep0 (π'') : (∫ ω, twoStateStepVal twoStateExpertPolicy π'' 0 ω
      ∂noiseMeasure twoStateMFG) = -(1 / 2 : ℝ) := by
    have hc (ω) : twoStateStepVal twoStateExpertPolicy π'' 0 ω = -(1 / 2 : ℝ) := by
      rw [twoStateStepVal_eq, show (0 : Fin 3) = ⟨0, twoStateMFG.hH⟩ from rfl, popMeanField_zero,
        agentMeanField_zero, twoState_popExpert_weights_zero]; norm_num
    simp_rw [hc, integral_const, probReal_univ, one_smul]
  have hstep1 (π'') : (∫ ω, twoStateStepVal twoStateExpertPolicy π'' 1 ω
      ∂noiseMeasure twoStateMFG) = -(21 / 40 : ℝ) := by
    rw [integral_twoStateNoise_split _ (integrable_twoStateStepVal twoStateExpertPolicy π'' 1)]
    let α₀ : ℝ := popAct1 (π'' 0) twoStateMFG.ρ0 twoStateMFG.ρ0
    have hpt (e₁ e₂) : twoStateStepVal twoStateExpertPolicy π'' 1 ![e₁, e₂] =
        -(1 - (1 / 4 + (1 / 2 : ℝ) * e₁.1)) + ((1 / 2 : ℝ) * α₀ + (1 / 2 : ℝ) * e₁.1) *
          (1 - 2 * (1 / 4 + (1 / 2 : ℝ) * e₁.1)) := by
      rw [twoStateStepVal_eq, twoState_popExpert_weights_one, ts_agentMeanField_1,
        weights_twoStateStep_one, twoState_popExpert_weights_zero, twoStatePush_half]; rfl
    simp_rw [hpt, integral_const, probReal_univ, one_smul, integral_twoStateNu0]
    simp only [twoStateAtom1, twoStateAtom2, twoStateAtom3, twoStateAtom4]; ring
  let p₁ : TwoStateNoise → ℝ := fun e₁ ↦ 1 / 4 + (1 / 2 : ℝ) * e₁.1
  let F : TwoStateNoise → TwoStateNoise → ℝ := fun e₁ e₂ ↦ -(1 - ((1 / 2 : ℝ) *
    (1 - twoStateMeanPush (p₁ e₁)) + (1 / 2 : ℝ) * twoStatePush e₂.1 (p₁ e₁))) + ((1 / 2 : ℝ) *
    twoStatePush e₂.1 (p₁ e₁)) * (1 - 2 * ((1 / 2 : ℝ) * (1 - twoStateMeanPush (p₁ e₁)) +
    (1 / 2 : ℝ) * twoStatePush e₂.1 (p₁ e₁)))
  have hstep2 (π'') : (∫ ω, twoStateStepVal twoStateExpertPolicy π'' 2 ω
      ∂noiseMeasure twoStateMFG) = ∫ e₁, (∫ e₂, F e₁ e₂ ∂twoStateNu0) ∂twoStateNu0 := by
    rw [integral_twoStateNoise_split _ (integrable_twoStateStepVal twoStateExpertPolicy π'' 2)]
    congr 1; ext e₁
    let α₁ : ℝ := popAct1 (π'' 1) (meanFieldStep twoStateMFG 0 twoStateMFG.ρ0 π'' twoStateMFG.ρ0 e₁)
      (meanFieldStep twoStateMFG 0 twoStateMFG.ρ0 twoStateExpertPolicy twoStateMFG.ρ0 e₁)
    let G : TwoStateNoise → ℝ := fun e₂ ↦
      ((1 / 2 : ℝ) * α₁) * (twoStateMeanPush (p₁ e₁) - twoStatePush e₂.1 (p₁ e₁))
    have hpt (e₂) : twoStateStepVal twoStateExpertPolicy π'' 2 ![e₁, e₂] = F e₁ e₂ + G e₂ := by
      rw [twoStateStepVal_eq, twoState_popExpert_weights_two, ts_agentMeanField_2,
        weights_twoStateStep_one, twoState_popExpert_weights_one, ts_agentMeanField_1,
        ts_popMeanField_1]; dsimp only [F, G, p₁, α₁]
      rw [show (![e₁, e₂] : NoiseTrajectory twoStateMFG) (0 : Fin 2) = e₁ from rfl,
        show (![e₁, e₂] : NoiseTrajectory twoStateMFG) (1 : Fin 2) = e₂ from rfl]; ring
    have hzero : ∫ e₂, G e₂ ∂twoStateNu0 = 0 := by
      simp only [G, integral_twoStateNu0, twoStateMeanPush,
        twoStateAtom1, twoStateAtom2, twoStateAtom3, twoStateAtom4]; ring
    simp_rw [hpt]
    rw [integral_add (integrable_twoStateNu0 (F e₁)) (integrable_twoStateNu0 G), hzero, add_zero]
  rw [value_twoState_eq_sum, value_twoState_eq_sum, hstep0 π', hstep0 twoStateExpertPolicy,
    hstep1 π', hstep1 twoStateExpertPolicy, hstep2 π', hstep2 twoStateExpertPolicy]

/-- `twoStateExpertPolicy` is a Nash equilibrium of `twoStateMFG` in any policy class `pols`
containing `twoStateExpertPolicy` (including `Set.univ`). -/
theorem isNashEquilibrium_twoStateExpert {pols : Set (Policy (Fin 2) (Fin 2) 3)}
    (hmem : twoStateExpertPolicy ∈ pols) :
    IsNashEquilibrium twoStateMFG pols twoStateExpertPolicy := by
  rw [isNashEquilibrium_iff]; exact ⟨hmem, fun π' _ ↦ le_of_eq (value_eq_twoStateExpert π')⟩

/-- Exploitability of `twoStateExpertPolicy` is `0` in any policy class containing it. -/
theorem exploitability_twoStateExpert_eq_zero {pols : Set (Policy (Fin 2) (Fin 2) 3)}
    (hmem : twoStateExpertPolicy ∈ pols) :
    exploitability twoStateMFG pols twoStateExpertPolicy = 0 :=
  (isNashEquilibrium_iff_exploitability_eq_zero twoStateMFG hmem
    (bddAbove_value_image_of_rewardBounded twoStateMFG pols twoStateExpertPolicy
      isRewardBounded_twoStateMFG (Set.mem_univ _))).mp (isNashEquilibrium_twoStateExpert hmem)

/-! ### Lipschitz Policy Class, Vanilla Separation, and Joint Non-Vacuity -/

/-- The `100`-Lipschitz policy class `twoStateLipPolicies` on `twoStateMFG`. -/
def twoStateLipPolicies : Set (Policy (Fin 2) (Fin 2) 3) := {π | IsPointwiseLipschitzPolicy 100 π}

/-- `twoStateExpertPolicy` belongs to `twoStateLipPolicies`. -/
theorem twoStateExpert_mem_twoStateLipPolicies : twoStateExpertPolicy ∈ twoStateLipPolicies :=
  isPointwiseLipschitzPolicy_mono (by norm_num) isPointwiseLipschitz_twoStateExpert

/-- Every policy in `twoStateLipPolicies` satisfies `IsMeanFieldLipschitzPolicy` with `LE = 100`. -/
theorem isMeanFieldLipschitzPolicy_of_mem_twoStateLipPolicies
    {π : Policy (Fin 2) (Fin 2) 3} (hπ : π ∈ twoStateLipPolicies) :
    IsMeanFieldLipschitzPolicy twoStateMFG twoStateLipPolicies 100 π :=
  (show IsPointwiseLipschitzPolicy 100 π from hπ).isMeanFieldLipschitzPolicy

/-- Every population-unaware policy belongs to `twoStateLipPolicies` (with `0 ≤ 100`). -/
theorem mem_twoStateLipPolicies_of_unaware {π : Policy (Fin 2) (Fin 2) 3}
    (hunaware : ∀ n x ρ₁ ρ₂, π n x ρ₁ = π n x ρ₂) : π ∈ twoStateLipPolicies := by
  refine isPointwiseLipschitzPolicy_mono (L₁ := 0) (by norm_num) ?_
  rw [isPointwiseLipschitzPolicy_def]
  exact ⟨le_refl 0, fun n x ρ₁ ρ₂ ↦ by rw [hunaware n x ρ₁ ρ₂, simplexL1Dist_self, zero_mul]⟩

private lemma twoStatePush_thirdDiff (e p h : ℝ) (h0 : twoStateDenom e p ≠ 0)
    (h1 : twoStateDenom e (p + h) ≠ 0) (h2 : twoStateDenom e (p + 2 * h) ≠ 0)
    (h3 : twoStateDenom e (p + 3 * h) ≠ 0) :
    twoStatePush e (p + 3 * h) - 3 * twoStatePush e (p + 2 * h) +
        3 * twoStatePush e (p + h) - twoStatePush e p =
      (6 * e * (1 - e) * (2 * e - 1) ^ 2 * h ^ 3) / (twoStateDenom e p *
        twoStateDenom e (p + h) * twoStateDenom e (p + 2 * h) * twoStateDenom e (p + 3 * h)) := by
  let d0 := twoStateDenom e p; let d1 := twoStateDenom e (p + h)
  let d2 := twoStateDenom e (p + 2 * h); let d3 := twoStateDenom e (p + 3 * h)
  have n0 : d0 ≠ 0 := h0; have n1 : d1 ≠ 0 := h1; have n2 : d2 ≠ 0 := h2; have n3 : d3 ≠ 0 := h3
  refine (eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero n0 n1) n2) n3)).mpr ?_
  change (e * (p + 3 * h) / d3 - 3 * (e * (p + 2 * h) / d2) + 3 * (e * (p + h) / d1) -
    e * p / d0) * (d0 * d1 * d2 * d3) = _
  rw [sub_mul, add_mul, sub_mul, mul_assoc 3, mul_assoc 3,
    show e * p / d0 * (d0 * d1 * d2 * d3) = e * p * d1 * d2 * d3 by field_simp [n0],
    show e * (p + h) / d1 * (d0 * d1 * d2 * d3) = e * (p + h) * d0 * d2 * d3 by field_simp [n1],
    show e * (p + 2 * h) / d2 * (d0 * d1 * d2 * d3) = e * (p + 2 * h) * d0 * d1 * d3 by
      field_simp [n2],
    show e * (p + 3 * h) / d3 * (d0 * d1 * d2 * d3) = e * (p + 3 * h) * d0 * d1 * d2 by
      field_simp [n3]]; simp only [d0, d1, d2, d3, twoStateDenom]; ring

private lemma twoStateMeanPush_thirdDiff_pos {p₀ : ℝ} (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) :
    0 < twoStateMeanPush (p₀ / 2 + 4 / 10) - 3 * twoStateMeanPush (p₀ / 2 + 3 / 10) +
      3 * twoStateMeanPush (p₀ / 2 + 2 / 10) - twoStateMeanPush (p₀ / 2 + 1 / 10) := by
  let x : ℝ := p₀ / 2 + 1 / 10
  have hx (t : ℝ) (_ : 0 ≤ t) (_ : t ≤ 3 / 10) : x + t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by dsimp [x]; linarith [hp₀.1], by dsimp [x]; linarith [hp₀.2]⟩
  have hterm (e : ℝ) (he : e ∈ Set.Icc (1 / 5 : ℝ) (4 / 5)) (hne : e ≠ 1 / 2) :
      0 < twoStatePush e (x + 3 * (1 / 10)) - 3 * twoStatePush e (x + 2 * (1 / 10)) +
        3 * twoStatePush e (x + 1 / 10) - twoStatePush e x := by
    have d0 := (twoStateDenom_pos he (add_zero x ▸ hx 0 (by norm_num) (by norm_num))).2
    have d1 := (twoStateDenom_pos he (hx (1 / 10) (by norm_num) (by norm_num))).2
    have d2 := (twoStateDenom_pos he (hx (2 * (1 / 10)) (by norm_num) (by norm_num))).2
    have d3 := (twoStateDenom_pos he (hx (3 * (1 / 10)) (by norm_num) (by norm_num))).2
    rw [twoStatePush_thirdDiff e x (1 / 10) d0.ne' d1.ne' d2.ne' d3.ne']
    have he0 : 0 < e := lt_of_lt_of_le (by norm_num) he.1
    have he1 : 0 < 1 - e := sub_pos.mpr (lt_of_le_of_lt he.2 (by norm_num))
    have hne' : 0 < (2 * e - 1) ^ 2 := sq_pos_of_ne_zero (fun h ↦ hne (by linarith))
    positivity
  rw [show p₀ / 2 + 2 / 10 = x + 1 / 10 by dsimp [x]; ring, show p₀ / 2 + 3 / 10 =
    x + 2 * (1 / 10) by dsimp [x]; ring, show p₀ / 2 + 4 / 10 = x + 3 * (1 / 10) by dsimp [x]; ring]
  simp only [twoStateMeanPush]; linarith [hterm (1 / 5) (by norm_num) (by norm_num),
    hterm (2 / 5) (by norm_num) (by norm_num), hterm (3 / 5) (by norm_num) (by norm_num),
    hterm (4 / 5) (by norm_num) (by norm_num)]

/-- Strict exploitability separation: every population-unaware ("vanilla") policy `πVan` has
strictly positive exploitability in `twoStateLipPolicies` (whereas `twoStateExpertPolicy` has
exploitability `0`). -/
theorem twoState_vanilla_pos_exploitability (πVan : Policy (Fin 2) (Fin 2) 3)
    (hunaware : ∀ n x ρ₁ ρ₂, πVan n x ρ₁ = πVan n x ρ₂) :
    0 < exploitability twoStateMFG twoStateLipPolicies πVan := by
  let πDev : Policy (Fin 2) (Fin 2) 3 := fun n ↦ if n = 1 then twoStateExpertPolicy 1 else πVan n
  have hDev_mem : πDev ∈ twoStateLipPolicies := by
    refine isPointwiseLipschitzPolicy_of_binary (by norm_num) πDev fun n x ρ₁ ρ₂ ↦ ?_
    fin_cases n <;> dsimp
    · rw [show πDev 0 x ρ₁ = πDev 0 x ρ₂ by simp [πDev, hunaware 0 x ρ₁ ρ₂]]; simp
    · have hdist := ((isPointwiseLipschitzPolicy_def _ _).mp
        isPointwiseLipschitz_twoStateExpert).2 1 x ρ₁ ρ₂
      rw [simplexL1Dist_fin2, simplexL1Dist_fin2] at hdist
      rw [show πDev 1 = twoStateExpertPolicy 1 from by simp [πDev]]
      linarith [abs_nonneg (ρ₁.weights 1 - ρ₂.weights 1)]
    · rw [show πDev 2 x ρ₁ = πDev 2 x ρ₂ by simp [πDev, hunaware 2 x ρ₁ ρ₂]]; simp
  let p₀ : ℝ := popAct1 (πVan 0) twoStateMFG.ρ0 twoStateMFG.ρ0
  let q : ℝ → ℝ := fun p ↦ (πVan 1 0 twoStateMFG.ρ0).weights 1 +
    ((πVan 1 1 twoStateMFG.ρ0).weights 1 - (πVan 1 0 twoStateMFG.ρ0).weights 1) * p
  let p₁ : TwoStateNoise → ℝ := fun e₁ ↦ p₀ / 2 + e₁.1 / 2
  have hp₀_mem : p₀ ∈ Set.Icc (0 : ℝ) 1 := popAct1_mem_Icc _ _ _
  have hpop1_w (e₁ e₂) : (popMeanField twoStateMFG πVan 1 ![e₁, e₂]).weights 1 = p₁ e₁ := by
    rw [ts_popMeanField_1, weights_twoStateStep_one, twoState_popExpert_weights_zero,
      twoStatePush_half]; change (1 / 2 : ℝ) * p₀ + (1 / 2 : ℝ) * e₁.1 = p₁ e₁; dsimp [p₁]; ring
  have hamf1_eq (ω) :
      agentMeanField twoStateMFG πVan πDev 1 ω = popMeanField twoStateMFG πVan 1 ω := by
    rw [ts_agentMeanField_1, ts_popMeanField_1]
    exact StdSimplex.ext (Finsupp.ext fun s ↦ by
      simp only [weights_meanFieldStep, show πDev 0 = πVan 0 by simp [πDev]])
  have hact_van (ρ : StdSimplex ℝ (Fin 2)) : popAct1 (πVan 1) ρ ρ = q (ρ.weights 1) := by
    rw [popAct1, Fin.sum_univ_two, hunaware 1 0 ρ twoStateMFG.ρ0,
      hunaware 1 1 ρ twoStateMFG.ρ0, simplex_weights_zero ρ]; dsimp [q]; ring
  let d : TwoStateNoise → ℝ := fun e ↦ 1 - twoStateMeanPush (p₁ e) - q (p₁ e)
  have hdiff2 : (∫ ω, twoStateStepVal πVan πDev 2 ω ∂noiseMeasure twoStateMFG) -
        (∫ ω, twoStateStepVal πVan πVan 2 ω ∂noiseMeasure twoStateMFG) =
      (1 / 8 : ℝ) * ((d twoStateAtom1) ^ 2 + (d twoStateAtom2) ^ 2 +
        (d twoStateAtom3) ^ 2 + (d twoStateAtom4) ^ 2) := by
    rw [← integral_sub (integrable_twoStateStepVal πVan πDev 2)
      (integrable_twoStateStepVal πVan πVan 2), integral_twoStateNoise_split
      (fun ω ↦ twoStateStepVal πVan πDev 2 ω - twoStateStepVal πVan πVan 2 ω)
      ((integrable_twoStateStepVal πVan πDev 2).sub (integrable_twoStateStepVal πVan πVan 2))]
    have hpt (e₁ e₂) : twoStateStepVal πVan πDev 2 ![e₁, e₂] -
        twoStateStepVal πVan πVan 2 ![e₁, e₂] =
        (1 / 2 : ℝ) * d e₁ * (1 - q (p₁ e₁) - twoStatePush e₂.1 (p₁ e₁)) := by
      rw [twoStateStepVal_eq, twoStateStepVal_eq, agentMeanField_self]
      have hpop2 : (popMeanField twoStateMFG πVan 2 ![e₁, e₂]).weights 1 =
          (1 / 2 : ℝ) * q (p₁ e₁) + (1 / 2 : ℝ) * twoStatePush e₂.1 (p₁ e₁) := by
        rw [ts_popMeanField_2, weights_twoStateStep_one, hact_van, hpop1_w e₁ e₂]; rfl
      have hamf2 : (agentMeanField twoStateMFG πVan πDev 2 ![e₁, e₂]).weights 1 =
          (1 / 2 : ℝ) * (1 - twoStateMeanPush (p₁ e₁)) +
            (1 / 2 : ℝ) * twoStatePush e₂.1 (p₁ e₁) := by
        rw [ts_agentMeanField_2, weights_twoStateStep_one, hamf1_eq ![e₁, e₂],
          show popAct1 (πDev 1) (popMeanField twoStateMFG πVan 1 ![e₁, e₂])
            (popMeanField twoStateMFG πVan 1 ![e₁, e₂]) = 1 - twoStateMeanPush (p₁ e₁) by
            rw [show πDev 1 = twoStateExpertPolicy 1 by simp [πDev], popAct1, Fin.sum_univ_two,
              simplex_weights_zero (popMeanField twoStateMFG πVan 1 ![e₁, e₂])]
            simp only [twoStateExpertPolicy, weights_mkBinaryStrat_one, hpop1_w e₁ e₂]; ring,
          hpop1_w e₁ e₂]; rfl
      rw [hpop2, hamf2]; dsimp [d]; ring
    simp_rw [hpt, integral_twoStateNu0]
    simp only [d, twoStateAtom1, twoStateAtom2, twoStateAtom3, twoStateAtom4, twoStateMeanPush]
    ring
  have hsq_pos : 0 < (d twoStateAtom1) ^ 2 + (d twoStateAtom2) ^ 2 +
      (d twoStateAtom3) ^ 2 + (d twoStateAtom4) ^ 2 := by
    by_contra hle; push Not at hle
    have hz (a b c e : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)
        (h : a + b + c + e ≤ 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0 :=
      ⟨by linarith, by linarith, by linarith, by linarith⟩
    obtain ⟨h1, h2, h3, h4⟩ := hz _ _ _ _ (sq_nonneg (d twoStateAtom1))
      (sq_nonneg (d twoStateAtom2)) (sq_nonneg (d twoStateAtom3)) (sq_nonneg (d twoStateAtom4)) hle
    have z1 := sq_eq_zero_iff.mp h1; have z2 := sq_eq_zero_iff.mp h2
    have z3 := sq_eq_zero_iff.mp h3; have z4 := sq_eq_zero_iff.mp h4
    have hq_td : (1 - q (p₁ twoStateAtom4)) - 3 * (1 - q (p₁ twoStateAtom3)) +
        3 * (1 - q (p₁ twoStateAtom2)) - (1 - q (p₁ twoStateAtom1)) = 0 := by
      simp only [q, p₁, twoStateAtom1, twoStateAtom2, twoStateAtom3, twoStateAtom4]; ring
    have hp : p₁ twoStateAtom1 = p₀ / 2 + 1 / 10 ∧ p₁ twoStateAtom2 = p₀ / 2 + 2 / 10 ∧
        p₁ twoStateAtom3 = p₀ / 2 + 3 / 10 ∧ p₁ twoStateAtom4 = p₀ / 2 + 4 / 10 := by
      simp only [p₁, twoStateAtom1, twoStateAtom2, twoStateAtom3, twoStateAtom4]; norm_num
    exact (twoStateMeanPush_thirdDiff_pos hp₀_mem).ne'
      (by dsimp [d] at z1 z2 z3 z4; rw [← hp.1, ← hp.2.1, ← hp.2.2.1, ← hp.2.2.2]; linarith)
  have hdiff0 : (∫ ω, twoStateStepVal πVan πDev 0 ω ∂noiseMeasure twoStateMFG) =
      ∫ ω, twoStateStepVal πVan πVan 0 ω ∂noiseMeasure twoStateMFG := by
    congr 1; ext ω
    simp only [twoStateStepVal_eq, show (0 : Fin 3) = ⟨0, twoStateMFG.hH⟩ from rfl,
      agentMeanField_zero]
  have hdiff1 : (∫ ω, twoStateStepVal πVan πDev 1 ω ∂noiseMeasure twoStateMFG) =
      ∫ ω, twoStateStepVal πVan πVan 1 ω ∂noiseMeasure twoStateMFG := by
    congr 1; ext ω; rw [twoStateStepVal_eq, twoStateStepVal_eq, hamf1_eq ω, agentMeanField_self]
  have hval_lt : value twoStateMFG πVan πVan < value twoStateMFG πDev πVan := by
    rw [value_twoState_eq_sum πDev πVan, value_twoState_eq_sum πVan πVan, hdiff0, hdiff1]; linarith
  have hbdd := bddAbove_value_image_of_rewardBounded twoStateMFG twoStateLipPolicies πVan
    isRewardBounded_twoStateMFG (Set.mem_univ _)
  rw [exploitability_def]; linarith [le_csSup hbdd ⟨πDev, hDev_mem, rfl⟩]

/-- Constant uniform policy `(1/2, 1/2)` serving as a concrete learner policy in
`twoStateLipPolicies` with strictly positive BC and ADV divergences from `twoStateExpertPolicy`. -/
noncomputable def twoStateApproxPolicy : Policy (Fin 2) (Fin 2) 3 :=
  fun _ ↦ mkBinaryStrat (fun _ _ ↦ 1 / 2) (fun _ _ ↦ by norm_num) (fun _ ↦ measurable_const)

private lemma integral_twoStateNoise_pos_of_nonneg_of_pos_e11
    (f : NoiseTrajectory twoStateMFG → ℝ) (hf_int : Integrable f (noiseMeasure twoStateMFG))
    (hf_nn : ∀ ω, 0 ≤ f ω) (hf_pos : 0 < f ![twoStateAtom1, twoStateAtom1]) :
    0 < ∫ ω, f ω ∂noiseMeasure twoStateMFG := by
  rw [integral_twoStateNoise_split f hf_int, integral_twoStateNu0]
  have hnn : ∀ e₁, 0 ≤ ∫ e₂, f ![e₁, e₂] ∂twoStateNu0 := fun _ ↦ integral_nonneg fun _ ↦ hf_nn _
  have hpos : 0 < ∫ e₂, f ![twoStateAtom1, e₂] ∂twoStateNu0 := by
    rw [integral_twoStateNu0]; linarith [hf_nn ![twoStateAtom1, twoStateAtom2],
      hf_nn ![twoStateAtom1, twoStateAtom3], hf_nn ![twoStateAtom1, twoStateAtom4]]
  linarith [hnn twoStateAtom2, hnn twoStateAtom3, hnn twoStateAtom4]

private lemma twoStateApprox_pop1_e11 :
    (popMeanField twoStateMFG twoStateApproxPolicy 1 ![twoStateAtom1, twoStateAtom1]).weights 1 =
      7 / 20 := by
  rw [ts_popMeanField_1, weights_twoStateStep_one, twoState_popExpert_weights_zero,
    twoStatePush_half, show popAct1 (twoStateApproxPolicy 0) twoStateMFG.ρ0 twoStateMFG.ρ0 = 1 / 2
      by rw [popAct1, Fin.sum_univ_two, simplex_weights_zero twoStateMFG.ρ0,
           twoState_popExpert_weights_zero]
         simp [twoStateApproxPolicy, weights_mkBinaryStrat_one]; norm_num]
  change 1 / 2 * (1 / 2 : ℝ) + 1 / 2 * twoStateAtom1.1 = 7 / 20; rw [twoStateAtom1]; norm_num

private lemma twoStateExpert_pop1_e11 :
    (popMeanField twoStateMFG twoStateExpertPolicy 1 ![twoStateAtom1, twoStateAtom1]).weights 1 =
      7 / 20 := by
  rw [twoState_popExpert_weights_one]
  change 1 / 4 + (1 / 2 : ℝ) * twoStateAtom1.1 = 7 / 20; rw [twoStateAtom1]; norm_num

private lemma twoStateMeanPush_7_20_lt_half : twoStateMeanPush (7 / 20) < 1 / 2 := by
  norm_num [twoStateMeanPush, twoStatePush, twoStateDenom]

/-- Joint non-vacuity of all hypotheses of the Behavioral Cloning and Adversarial exploitability
and value-gap bounds on `twoStateMFG` with strictly positive regularity constants
`(Lr, LP, rmax, LE) = (1/2, 25/8, 1, 100)`, `twoStateExpertPolicy`, and `twoStateApproxPolicy`
(`0 < bcDivergence`, `0 < advDivergence`), as well as `value ≠ 0` for relative metrics. -/
theorem twoState_joint_nonvacuity :
    0 < (1 / 2 : ℝ) ∧ 0 < (25 / 8 : ℝ) ∧ 0 < (1 : ℝ) ∧ 0 < (100 : ℝ) ∧
    IsMeanFieldLipschitzMFG twoStateMFG (1 / 2) (25 / 8) ∧
    IsRewardBounded twoStateMFG twoStateLipPolicies 1 ∧
    IsNashEquilibrium twoStateMFG twoStateLipPolicies twoStateExpertPolicy ∧
    twoStateExpertPolicy ∈ twoStateLipPolicies ∧
    twoStateApproxPolicy ∈ twoStateLipPolicies ∧
    (∀ π ∈ twoStateLipPolicies, IsMeanFieldLipschitzPolicy twoStateMFG twoStateLipPolicies 100 π) ∧
    0 < bcDivergence twoStateMFG twoStateExpertPolicy twoStateApproxPolicy ∧
    0 < advDivergence twoStateMFG twoStateExpertPolicy twoStateApproxPolicy ∧
    value twoStateMFG twoStateExpertPolicy twoStateExpertPolicy ≠ 0 := by
  let ω₀ : NoiseTrajectory twoStateMFG := ![twoStateAtom1, twoStateAtom1]
  let ρE := popMeanField twoStateMFG twoStateExpertPolicy 1
  let ρ1E := ρE ω₀; let ρ1A := popMeanField twoStateMFG twoStateApproxPolicy 1 ω₀
  have hbc : 0 < bcDivergence twoStateMFG twoStateExpertPolicy twoStateApproxPolicy := by
    refine lt_of_lt_of_le ?_ (bcDivergenceStep_le_bcDivergence twoStateMFG _ _ 1)
    rw [bcDivergenceStep_def]; refine integral_twoStateNoise_pos_of_nonneg_of_pos_e11 _ ?_ ?_ ?_
    · refine integrable_of_bounded_noiseMeasure twoStateMFG (Finset.measurable_sum _ fun x _ ↦
        ((measurable_simplex_weight x).comp (measurable_popMeanField twoStateMFG _ 1)).mul
          (measurable_simplexL1Dist ((twoStateApproxPolicy 1).measurable_comp x
            (measurable_popMeanField twoStateMFG _ 1)) ((twoStateExpertPolicy 1).measurable_comp
            x (measurable_popMeanField twoStateMFG _ 1)))) (C := 2) fun ω ↦ ?_
      rw [abs_of_nonneg (Finset.sum_nonneg fun x _ ↦
        mul_nonneg ((ρE ω).weights_nonneg x) (simplexL1Dist_nonneg _ _))]
      exact (Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (simplexL1Dist_le_two _ _)
        ((ρE ω).weights_nonneg x)).trans_eq
        (by rw [← Finset.sum_mul, (ρE ω).total_of_fintype, one_mul])
    · exact fun ω ↦ Finset.sum_nonneg fun x _ ↦
        mul_nonneg ((ρE ω).weights_nonneg x) (simplexL1Dist_nonneg _ _)
    · rw [Fin.sum_univ_two]
      have hpos1 : 0 < ρ1E.weights 1 := by
        dsimp [ρ1E, ρE, ω₀]; rw [twoStateExpert_pop1_e11]; norm_num
      have hd1 : 0 < simplexL1Dist (twoStateApproxPolicy 1 1 ρ1E)
          (twoStateExpertPolicy 1 1 ρ1E) := by
        rw [simplexL1Dist_fin2]; have := twoStateMeanPush_7_20_lt_half
        simp only [twoStateApproxPolicy, twoStateExpertPolicy, weights_mkBinaryStrat_one,
          ρ1E, ρE, ω₀, twoStateExpert_pop1_e11]
        linarith [abs_pos.mpr (by linarith : (1 / 2 : ℝ) - (1 - twoStateMeanPush (7 / 20)) ≠ 0)]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (ρ1E.weights_nonneg 0)
        (simplexL1Dist_nonneg _ _)) (mul_pos hpos1 hd1)
  have hadv : 0 < advDivergence twoStateMFG twoStateExpertPolicy twoStateApproxPolicy := by
    refine lt_of_lt_of_le ?_ (advDivergenceStep_le_advDivergence twoStateMFG _ _ 1)
    rw [advDivergenceStep_def]; refine integral_twoStateNoise_pos_of_nonneg_of_pos_e11 _ ?_ ?_ ?_
    · refine integrable_of_bounded_noiseMeasure twoStateMFG (measurable_simplexL1Dist
        (measurable_popStateActionLaw twoStateMFG twoStateExpertPolicy 1)
        (measurable_popStateActionLaw twoStateMFG twoStateApproxPolicy 1)) (C := 2) fun ω ↦ ?_
      rw [abs_of_nonneg (simplexL1Dist_nonneg _ _)]; exact simplexL1Dist_le_two _ _
    · exact fun _ ↦ simplexL1Dist_nonneg _ _
    · rw [simplexL1Dist_def]
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun p : Fin 2 × Fin 2 ↦
          |(popStateActionLaw twoStateMFG twoStateExpertPolicy 1 ω₀).weights p -
            (popStateActionLaw twoStateMFG twoStateApproxPolicy 1 ω₀).weights p|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ ((0 : Fin 2), (0 : Fin 2))))
      simp only [weights_popStateActionLaw, simplex_weights_zero]
      have hE1 : ρ1E.weights 1 = 7 / 20 := twoStateExpert_pop1_e11
      have hA1 : ρ1A.weights 1 = 7 / 20 := twoStateApprox_pop1_e11
      change 0 < |(1 - ρ1E.weights 1) * (1 - (twoStateExpertPolicy 1 0 ρ1E).weights 1) -
        (1 - ρ1A.weights 1) * (1 - (twoStateApproxPolicy 1 0 ρ1A).weights 1)|
      simp only [twoStateApproxPolicy, twoStateExpertPolicy, weights_mkBinaryStrat_one, hE1, hA1]
      have := twoStateMeanPush_7_20_lt_half
      exact abs_pos.mpr (by linarith :
        (1 - (7 / 20 : ℝ)) * (1 - (1 - twoStateMeanPush (7 / 20))) -
          (1 - (7 / 20 : ℝ)) * (1 - 1 / 2) ≠ 0)
  have hval_ne : value twoStateMFG twoStateExpertPolicy twoStateExpertPolicy ≠ 0 := by
    have := instIsProbabilityMeasureNoiseMeasure twoStateMFG
    have h0 : ∫ ω, twoStateStepVal twoStateExpertPolicy twoStateExpertPolicy 0 ω
        ∂noiseMeasure twoStateMFG = -(1 / 2 : ℝ) := by
      have hc (ω) :
          twoStateStepVal twoStateExpertPolicy twoStateExpertPolicy 0 ω = -(1 / 2 : ℝ) := by
        rw [twoStateStepVal_eq, show (0 : Fin 3) = ⟨0, twoStateMFG.hH⟩ from rfl,
          popMeanField_zero, agentMeanField_zero, twoState_popExpert_weights_zero]; norm_num
      simp_rw [hc, integral_const, probReal_univ, one_smul]
    have hle (n : Fin 3) : ∫ ω, twoStateStepVal twoStateExpertPolicy twoStateExpertPolicy n ω
        ∂noiseMeasure twoStateMFG ≤ 0 :=
      integral_nonpos fun ω ↦ Finset.sum_nonpos fun x _ ↦ Finset.sum_nonpos fun a _ ↦
        mul_nonpos_of_nonneg_of_nonpos ((stateActionLaw _ _ _ _ _).weights_nonneg _)
          (neg_nonpos.mpr ((popMeanField _ _ _ _).weights_nonneg x))
    rw [value_twoState_eq_sum]
    linarith [hle 1, hle 2]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    isMeanFieldLipschitzMFG_twoStateMFG, isRewardBounded_twoStateMFG.mono (Set.subset_univ _),
    isNashEquilibrium_twoStateExpert twoStateExpert_mem_twoStateLipPolicies,
    twoStateExpert_mem_twoStateLipPolicies, mem_twoStateLipPolicies_of_unaware fun _ _ _ _ ↦ rfl,
    fun _ hπ ↦ isMeanFieldLipschitzPolicy_of_mem_twoStateLipPolicies hπ, hbc, hadv, hval_ne⟩

end Papers.arxiv_2605_03357
