module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon
   Lee, "Optimal Privacy-Utility Trade-Offs in LDP: Functional and Geometric Perspectives",
   arXiv:2605.02319 (v2), https://arxiv.org/abs/2605.02319. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Papers.arxiv_2605_02319.Defs
public import Papers.arxiv_2605_02319.GroupInvariantPUT

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discrete Cardioid Model, Cyclic Invariance, and Complex Phasor Sum

Model setup and harmonic prerequisites for Section IV-B (`\label{sec:priv_PE}`) of
`arXiv:2605.02319v2`: the angle parameter/decision space $[0, 2\pi)$ (`AngleParam`), uniform prior
via the normalized Haar measure on `AddCircle (2 * π)`, transitive cyclic $\mathbb{Z}_m$ actions
on $\mathbb{Z}_m$ and $[0, 2\pi)$, the discrete cardioid likelihood model and cosine loss
`DecisionScenario`, exact cardioid-cosine expectation integrals, complex phasor sum $Z_y$ and
optimal alignment angle $a^*(y)$, and the Bayes decision rule `cardioidBayesRule`.

## Main declarations

- `Papers.«arxiv-2605.02319».AngleParam`, `Papers.«arxiv-2605.02319».addCircleEquivAngleParam`,
  `Papers.«arxiv-2605.02319».uniformAnglePrior`,
  `Papers.«arxiv-2605.02319».integral_uniformAnglePrior`: parameter space $[0, 2\pi)$ and uniform
  Haar prior integration.
- `Papers.«arxiv-2605.02319».instMulActionMultiplicativeZMod`,
  `Papers.«arxiv-2605.02319».isPretransitive_multiplicativeZMod`,
  `Papers.«arxiv-2605.02319».instMulActionMultiplicativeZModAngleParam`,
  `Papers.«arxiv-2605.02319».uniformAnglePrior_isGInvariantPrior`: cyclic $\mathbb{Z}_m$ actions
  and prior invariance.
- `Papers.«arxiv-2605.02319».cardioidModel`, `Papers.«arxiv-2605.02319».cosineLoss`,
  `Papers.«arxiv-2605.02319».sum_zmod_cos_nat_mul_eq_zero`,
  `Papers.«arxiv-2605.02319».sum_zmod_cos_eq_zero`,
  `Papers.«arxiv-2605.02319».cardioidPEScenario`,
  `Papers.«arxiv-2605.02319».cardioidPEScenario_isGInvariant`: discrete cardioid scenario and
  cyclic symmetry.
- `Papers.«arxiv-2605.02319».cardioid_cosineLoss_intervalIntegral`,
  `Papers.«arxiv-2605.02319».integral_uniformAnglePrior_cosineLoss`: exact trigonometric integrals
  for Bayesian and uniform-randomized risk.
- `Papers.«arxiv-2605.02319».phasorSum`, `Papers.«arxiv-2605.02319».optAngle`,
  `Papers.«arxiv-2605.02319».exp_I_mul_optAngle`,
  `Papers.«arxiv-2605.02319».sum_cos_eq_norm_phasorSum_mul_cos`,
  `Papers.«arxiv-2605.02319».sum_cos_sub_optAngle`,
  `Papers.«arxiv-2605.02319».phasorSum_actProperSubset`,
  `Papers.«arxiv-2605.02319».norm_phasorSum_actProperSubset`,
  `Papers.«arxiv-2605.02319».orbitPhasorNorm`,
  `Papers.«arxiv-2605.02319».cardioidBayesRule`: complex phasor alignment and optimal Bayes rule.

## Source correspondence

From `2611_main_single.tex` (`arXiv:2605.02319v2`), Section IV-B
(`\label{sec:priv_PE}`):

- Discrete cardioid setup, $\mathbb{Z}_m$ actions, and uniform prior: `AngleParam`,
  `uniformAnglePrior`, `isPretransitive_multiplicativeZMod`,
  `uniformAnglePrior_isGInvariantPrior`, `cardioidModel`, `cosineLoss`, `cardioidPEScenario`,
  `cardioidPEScenario_isGInvariant`.
- Trigonometric integrals: `sum_zmod_cos_nat_mul_eq_zero`, `sum_zmod_cos_eq_zero`,
  `cardioid_cosineLoss_intervalIntegral`, `integral_uniformAnglePrior_cosineLoss`.
- Complex phasor $Z_y$, optimal angle $a^*(y)$, and optimal Bayes rule (`\label{eq:pf_PE_max_a}`):
  `phasorSum`, `sum_cos_eq_re_exp_mul_phasorSum`, `sum_cos_le_norm_phasorSum`, `optAngle`,
  `exp_I_mul_optAngle`, `sum_cos_eq_norm_phasorSum_mul_cos`, `sum_cos_sub_optAngle`,
  `phasorSum_actProperSubset`, `norm_phasorSum_actProperSubset`, `orbitPhasorNorm`,
  `cardioidBayesRule`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_02319

open MeasureTheory ProbabilityTheory
open scoped BigOperators Real

/-! ### 1. Parameter space `[0, 2π)`, uniform prior, and cyclic `ZMod m` actions -/

/-- Parameter and decision space $\Theta = \mathcal{A} = [0, 2\pi) \subseteq \mathbb{R}$. -/
abbrev AngleParam : Type := Set.Ico (0 : ℝ) (2 * Real.pi)

private local instance fact_two_pi_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Measurable equivalence between `AddCircle (2 * π)` and `AngleParam` (`[0, 2π)`). -/
noncomputable def addCircleEquivAngleParam : AddCircle (2 * Real.pi) ≃ᵐ AngleParam :=
  (AddCircle.measurableEquivIco (T := 2 * Real.pi) 0).trans
    { toEquiv :=
        { toFun := fun y ↦ ⟨y.1, y.2.1, by simpa using y.2.2⟩
          invFun := fun θ ↦ ⟨θ.1, θ.2.1, by simpa using θ.2.2⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext rfl }
      measurable_toFun := measurable_subtype_coe.subtype_mk
      measurable_invFun := measurable_subtype_coe.subtype_mk }

@[simp, grind =] theorem addCircleEquivAngleParam_coe (x : ℝ) :
    (addCircleEquivAngleParam (x : AddCircle (2 * Real.pi))).1 =
      toIcoMod Real.two_pi_pos 0 x := by
  change (AddCircle.equivIco (2 * Real.pi) 0 (x : AddCircle (2 * Real.pi))).1 =
    toIcoMod Real.two_pi_pos 0 x
  dsimp [AddCircle.equivIco]

/-- Uniform prior measure $\lambda$ on `AngleParam` (`[0, 2π)`), obtained by pushing forward the
normalized Haar probability measure on `AddCircle (2 * π)` along `addCircleEquivAngleParam`. -/
noncomputable def uniformAnglePrior : Measure AngleParam :=
  Measure.map addCircleEquivAngleParam AddCircle.haarAddCircle

/-- `uniformAnglePrior` is a probability measure. -/
instance instIsProbabilityMeasureUniformAnglePrior : IsProbabilityMeasure uniformAnglePrior :=
  (Measure.isProbabilityMeasure_map_iff
    addCircleEquivAngleParam.measurable.aemeasurable).mpr inferInstance

/-- Integral of any function $f : [0, 2\pi) \to E$ against `uniformAnglePrior` equals
$\frac{1}{2\pi} \int_0^{2\pi} f(\theta \bmod 2\pi)\, d\theta$. -/
theorem integral_uniformAnglePrior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : AngleParam → E} (hf : AEStronglyMeasurable f uniformAnglePrior) :
    ∫ θ, f θ ∂uniformAnglePrior =
      (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi),
        f ⟨toIcoMod Real.two_pi_pos 0 t, toIcoMod_mem_Ico' Real.two_pi_pos t⟩ := by
  dsimp only [uniformAnglePrior]
  rw [integral_map addCircleEquivAngleParam.measurable.aemeasurable hf,
    AddCircle.integral_haarAddCircle]
  congr 1
  have h0 : ∫ t in (0 : ℝ)..(0 + 2 * Real.pi), f (addCircleEquivAngleParam (t : AddCircle _)) =
      ∫ b : AddCircle (2 * Real.pi), f (addCircleEquivAngleParam b) :=
    AddCircle.intervalIntegral_preimage (2 * Real.pi) 0 fun b ↦ f (addCircleEquivAngleParam b)
  rw [zero_add] at h0
  rw [← h0]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  congr 1

/-- Cyclic shift action of `Multiplicative (ZMod m)` on `ZMod m`: $g \cdot x = g + x \pmod m$. -/
scoped instance instMulActionMultiplicativeZMod (m : ℕ) :
    MulAction (Multiplicative (ZMod m)) (ZMod m) where
  smul g x := g.toAdd + x
  one_smul x := zero_add x
  mul_smul g h x := by
    change (g * h).toAdd + x = g.toAdd + (h.toAdd + x)
    rw [toAdd_mul, add_assoc]

/-- The cyclic shift action of `Multiplicative (ZMod m)` on `ZMod m` is transitive. -/
theorem isPretransitive_multiplicativeZMod (m : ℕ) :
    MulAction.IsPretransitive (Multiplicative (ZMod m)) (ZMod m) :=
  ⟨fun x y ↦ ⟨Multiplicative.ofAdd (y - x), by
    change y - x + x = y
    exact sub_add_cancel y x⟩⟩

private lemma zmod_val_add_eq_sub {m : ℕ} (hm : 1 ≤ m) (a b : ZMod m) :
    ((a + b).val : ℝ) = (a.val : ℝ) + (b.val : ℝ) - (((a.val + b.val) / m : ℕ) : ℝ) * m := by
  have _ : NeZero m := ⟨by omega⟩
  have hdiv : (a + b).val + m * ((a.val + b.val) / m) = a.val + b.val := by
    rw [ZMod.val_add, add_comm ((a.val + b.val) % m) (m * ((a.val + b.val) / m))]
    exact Nat.div_add_mod (a.val + b.val) m
  have hR : ((a + b).val : ℝ) + (m : ℝ) * (((a.val + b.val) / m : ℕ) : ℝ) =
      (a.val : ℝ) + (b.val : ℝ) := by exact_mod_cast hdiv
  linarith

/-- Cyclic rotation action of `Multiplicative (ZMod m)` on `AngleParam` ($[0, 2\pi)$):
$g \cdot \theta = (\theta + 2\pi g / m) \pmod{2\pi}$. -/
noncomputable scoped instance instMulActionMultiplicativeZModAngleParam (m : ℕ) :
    MulAction (Multiplicative (ZMod m)) AngleParam where
  smul g θ := ⟨toIcoMod Real.two_pi_pos 0 (θ.1 + 2 * Real.pi * (g.toAdd.val : ℝ) / m),
    toIcoMod_mem_Ico' Real.two_pi_pos _⟩
  one_smul θ := by
    ext
    change toIcoMod Real.two_pi_pos 0 (θ.1 + 2 * Real.pi * ((0 : ZMod m).val : ℝ) / m) = θ.1
    simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, add_zero]
    exact (toIcoMod_eq_self Real.two_pi_pos).mpr ⟨θ.2.1, by simpa using θ.2.2⟩
  mul_smul g h θ := by
    by_cases hm : m = 0
    · subst hm
      ext
      have hself : toIcoMod Real.two_pi_pos 0 θ.1 = θ.1 :=
        (toIcoMod_eq_self Real.two_pi_pos).mpr ⟨θ.2.1, by simpa using θ.2.2⟩
      change toIcoMod Real.two_pi_pos 0
          (θ.1 + 2 * Real.pi * ((g * h).toAdd.val : ℝ) / (0 : ℕ)) =
        toIcoMod Real.two_pi_pos 0
          (toIcoMod Real.two_pi_pos 0 (θ.1 + 2 * Real.pi * (h.toAdd.val : ℝ) / (0 : ℕ)) +
            2 * Real.pi * (g.toAdd.val : ℝ) / (0 : ℕ))
      simp only [Nat.cast_zero, div_zero, add_zero, hself]
    · ext
      change toIcoMod Real.two_pi_pos 0
          (θ.1 + 2 * Real.pi * ((g.toAdd + h.toAdd).val : ℝ) / m) =
        toIcoMod Real.two_pi_pos 0
          (toIcoMod Real.two_pi_pos 0 (θ.1 + 2 * Real.pi * (h.toAdd.val : ℝ) / m) +
            2 * Real.pi * (g.toAdd.val : ℝ) / m)
      have hdivR := zmod_val_add_eq_sub (Nat.one_le_iff_ne_zero.mpr hm) g.toAdd h.toAdd
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      let q : ℕ := (g.toAdd.val + h.toAdd.val) / m
      have hmq : toIcoMod Real.two_pi_pos 0
          (θ.1 + 2 * Real.pi * ((g.toAdd + h.toAdd).val : ℝ) / m) =
        toIcoMod Real.two_pi_pos 0
          (θ.1 + 2 * Real.pi * (h.toAdd.val : ℝ) / m +
            2 * Real.pi * (g.toAdd.val : ℝ) / m) := by
        have hstep : θ.1 + 2 * Real.pi * (h.toAdd.val : ℝ) / m +
              2 * Real.pi * (g.toAdd.val : ℝ) / m =
            (θ.1 + 2 * Real.pi * ((g.toAdd + h.toAdd).val : ℝ) / m) +
              (q : ℝ) * (2 * Real.pi) := by
          rw [hdivR]
          field_simp [hm0]
          ring
        rw [hstep, toIcoMod_add_natCast_mul]
      rw [hmq]
      have hmod : toIcoMod Real.two_pi_pos 0
            (θ.1 + 2 * Real.pi * (h.toAdd.val : ℝ) / m) +
              2 * Real.pi * (g.toAdd.val : ℝ) / m =
          (θ.1 + 2 * Real.pi * (h.toAdd.val : ℝ) / m +
              2 * Real.pi * (g.toAdd.val : ℝ) / m) -
            toIcoDiv Real.two_pi_pos 0 (θ.1 + 2 * Real.pi * (h.toAdd.val : ℝ) / m) *
              (2 * Real.pi) := by
        have hs := toIcoMod_add_toIcoDiv_mul Real.two_pi_pos 0
          (θ.1 + 2 * Real.pi * (h.toAdd.val : ℝ) / m)
        linarith
      rw [hmod, sub_eq_add_neg, ← neg_mul, ← Int.cast_neg, toIcoMod_add_intCast_mul]

/-- Value of cyclic shift action on `AngleParam`. -/
lemma smul_angleParam_coe (m : ℕ) (g : Multiplicative (ZMod m)) (θ : AngleParam) :
    (g • θ).1 = toIcoMod Real.two_pi_pos 0 (θ.1 + 2 * Real.pi * (g.toAdd.val : ℝ) / m) := rfl

/-- Compatibility of `addCircleEquivAngleParam` with discrete cyclic shifts. -/
theorem addCircleEquivAngleParam_add (m : ℕ) (g : Multiplicative (ZMod m))
    (z : AddCircle (2 * Real.pi)) :
    addCircleEquivAngleParam (((2 * Real.pi * (g.toAdd.val : ℝ) / m : ℝ) : AddCircle _) + z) =
      g • addCircleEquivAngleParam z := by
  induction z using QuotientAddGroup.induction_on with
  | H x =>
    ext
    rw [← QuotientAddGroup.mk_add, addCircleEquivAngleParam_coe, smul_angleParam_coe,
      addCircleEquivAngleParam_coe, add_comm]
    have hs := toIcoMod_add_toIcoDiv_mul Real.two_pi_pos 0 x
    have hstep : toIcoMod Real.two_pi_pos 0 x + 2 * Real.pi * (g.toAdd.val : ℝ) / m =
        (x + 2 * Real.pi * (g.toAdd.val : ℝ) / m) -
          toIcoDiv Real.two_pi_pos 0 x * (2 * Real.pi) := by linarith
    rw [hstep, sub_eq_add_neg, ← neg_mul, ← Int.cast_neg, toIcoMod_add_intCast_mul]

/-- The rotation action on `AngleParam` is measurable in each fixed group element. -/
scoped instance instMeasurableConstSMulMultiplicativeZModAngleParam (m : ℕ) :
    MeasurableConstSMul (Multiplicative (ZMod m)) AngleParam where
  measurable_const_smul g := by
    have hfn : (fun θ : AngleParam ↦ g • θ) =
        fun θ ↦ addCircleEquivAngleParam
          (((2 * Real.pi * (g.toAdd.val : ℝ) / m : ℝ) : AddCircle (2 * Real.pi)) +
            addCircleEquivAngleParam.symm θ) := by
      ext θ
      rw [addCircleEquivAngleParam_add, addCircleEquivAngleParam.apply_symm_apply]
    rw [hfn]
    refine addCircleEquivAngleParam.measurable.comp ?_
    exact (measurable_const_add _).comp addCircleEquivAngleParam.symm.measurable

/-- The uniform prior on `AngleParam` is invariant under the cyclic `Multiplicative (ZMod m)`
rotation action. -/
theorem uniformAnglePrior_isGInvariantPrior (m : ℕ) :
    IsGInvariantPrior (Multiplicative (ZMod m)) uniformAnglePrior := by
  rw [isGInvariantPrior_iff]
  intro g B hB
  have hpre : (g • ·) '' B = (g⁻¹ • ·) ⁻¹' B := by
    ext θ
    exact ⟨fun ⟨θ', hθ', h⟩ ↦ by simpa [← h] using hθ',
      fun hθ ↦ ⟨g⁻¹ • θ, hθ, smul_inv_smul g θ⟩⟩
  rw [hpre, ← Measure.map_apply (measurable_const_smul g⁻¹) hB]
  congr 1
  dsimp only [uniformAnglePrior]
  rw [Measure.map_map (measurable_const_smul g⁻¹) addCircleEquivAngleParam.measurable]
  have hcomp : ((fun θ : AngleParam ↦ g⁻¹ • θ) ∘ addCircleEquivAngleParam) =
      fun z : AddCircle (2 * Real.pi) ↦
        addCircleEquivAngleParam
          (((2 * Real.pi * (g⁻¹.toAdd.val : ℝ) / m : ℝ) : AddCircle (2 * Real.pi)) + z) := by
    ext1 z
    exact (addCircleEquivAngleParam_add m g⁻¹ z).symm
  rw [hcomp]
  have hcomp2 : (fun z : AddCircle (2 * Real.pi) ↦
        addCircleEquivAngleParam
          (((2 * Real.pi * (g⁻¹.toAdd.val : ℝ) / m : ℝ) : AddCircle (2 * Real.pi)) + z)) =
      (⇑addCircleEquivAngleParam) ∘
        (fun z : AddCircle (2 * Real.pi) ↦
          ((2 * Real.pi * (g⁻¹.toAdd.val : ℝ) / m : ℝ) : AddCircle (2 * Real.pi)) + z) := rfl
  rw [hcomp2, ← Measure.map_map addCircleEquivAngleParam.measurable (measurable_const_add _),
    MeasureTheory.map_add_left_eq_self]

/-! ### 2. Discrete cardioid model, cosine loss, and `DecisionScenario` -/

/-- Discrete cardioid likelihood model
$(P_{X|\vartheta})_{x, \theta} = \frac{1}{m}\left(1 + \gamma \cos\left(\frac{2\pi x}{m} -
\theta\right)\right)$ on $\mathcal{X} = \mathbb{Z}_m$ and $\Theta = [0, 2\pi)$. -/
noncomputable def cardioidModel (m : ℕ) (γ : ℝ) (θ : AngleParam) (x : ZMod m) : ℝ :=
  (1 / (m : ℝ)) * (1 + γ * Real.cos (2 * Real.pi * (x.val : ℝ) / m - θ.1))

theorem cardioidModel_def (m : ℕ) (γ : ℝ) (θ : AngleParam) (x : ZMod m) :
    cardioidModel m γ θ x =
      (1 / (m : ℝ)) * (1 + γ * Real.cos (2 * Real.pi * (x.val : ℝ) / m - θ.1)) := by rfl

/-- Cosine distance loss function $l(\theta, a) = 1 - \cos(\theta - a)$ on $[0, 2\pi)^2$. -/
noncomputable def cosineLoss (θ a : AngleParam) : ℝ :=
  1 - Real.cos (θ.1 - a.1)

theorem cosineLoss_def (θ a : AngleParam) :
    cosineLoss θ a = 1 - Real.cos (θ.1 - a.1) := by rfl

/-- Harmonic vanishing sum $\sum_{x \in \mathbb{Z}_m} \cos\left(\frac{2\pi c x}{m} +
\varphi\right) = 0$ for any integer harmonic $1 \le c < m$. -/
theorem sum_zmod_cos_nat_mul_eq_zero {m c : ℕ} (hc₁ : 1 ≤ c) (hc₂ : c < m) (φ : ℝ) :
    let _ : NeZero m := ⟨by omega⟩
    ∑ x : ZMod m, Real.cos (2 * Real.pi * (c : ℝ) * (x.val : ℝ) / m + φ) = 0 := by
  intro hm_nz
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let e : Fin m ≃ ZMod m :=
    { toFun := fun i ↦ (i.1 : ZMod m)
      invFun := fun x ↦ ⟨x.val, ZMod.val_lt x⟩
      left_inv := fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.2)
      right_inv := fun x ↦ ZMod.natCast_zmod_val x }
  rw [← e.sum_comp]
  have hterm : ∀ i : Fin m,
      Real.cos (2 * Real.pi * (c : ℝ) * ((e i).val : ℝ) / m + φ) =
        Real.cos ((2 * Real.pi * (c : ℝ) / m) * (i.1 : ℝ) + φ) := fun i ↦ by
    have hval : (e i).val = i.1 := ZMod.val_natCast_of_lt i.2
    rw [hval]
    ring_nf
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range
    (fun i : ℕ ↦ Real.cos (2 * Real.pi * (c : ℝ) / m * (i : ℝ) + φ)) m]
  have ha : ∀ k : ℤ, (2 * Real.pi * (c : ℝ) / m : ℝ) ≠ (k : ℝ) * (2 * Real.pi) := fun k hk ↦ by
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    have h1 : (c : ℝ) / m = k := by
      have hk' : (2 * Real.pi) * ((c : ℝ) / m) = (2 * Real.pi) * k := by
        calc (2 * Real.pi) * ((c : ℝ) / m)
            = 2 * Real.pi * (c : ℝ) / m := by ring
          _ = (k : ℝ) * (2 * Real.pi) := hk
          _ = (2 * Real.pi) * k := by ring
      exact mul_left_cancel₀ hpi hk'
    have hlt1 : (c : ℝ) / m < 1 := by
      rw [div_lt_one hm_pos]
      exact_mod_cast hc₂
    have hpos1 : (0 : ℝ) < (c : ℝ) / m :=
      div_pos (Nat.cast_pos.mpr (by omega)) hm_pos
    have hk_gt : (0 : ℤ) < k := by
      have : (0 : ℝ) < (k : ℝ) := h1 ▸ hpos1
      exact_mod_cast this
    have hk_lt : k < (1 : ℤ) := by
      have : (k : ℝ) < (1 : ℝ) := h1 ▸ hlt1
      exact_mod_cast this
    omega
  rw [Real.sum_cos m ha φ]
  have hmul : (m : ℝ) * (2 * Real.pi * (c : ℝ) / m) / 2 = (c : ℝ) * Real.pi := by
    field_simp [hm0]
  rw [hmul, Real.sin_nat_mul_pi, zero_mul, zero_div]

/-- Fundamental harmonic vanishing sum $\sum_{x \in \mathbb{Z}_m} \cos\left(\frac{2\pi x}{m} +
\varphi\right) = 0$ for $m \ge 2$. -/
theorem sum_zmod_cos_eq_zero {m : ℕ} (hm : 2 ≤ m) (φ : ℝ) :
    let _ : NeZero m := ⟨by omega⟩
    ∑ x : ZMod m, Real.cos (2 * Real.pi * (x.val : ℝ) / m + φ) = 0 := by
  intro hm_nz
  simpa using sum_zmod_cos_nat_mul_eq_zero (c := 1) le_rfl hm φ

/-- Normalization of `cardioidModel`: $\sum_{x \in \mathbb{Z}_m} P_{X|\vartheta}(x \mid \theta) = 1$
for $m \ge 2$. -/
theorem cardioidModel_sum {m : ℕ} (hm : 2 ≤ m) (γ : ℝ) (θ : AngleParam) :
    let _ : NeZero m := ⟨by omega⟩
    ∑ x : ZMod m, cardioidModel m γ θ x = 1 := by
  have hm_nz : NeZero m := ⟨by omega⟩
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [cardioidModel_def, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  have hcos : ∑ x : ZMod m, Real.cos (2 * Real.pi * (x.val : ℝ) / m - θ.1) = 0 := by
    simpa [sub_eq_add_neg] using sum_zmod_cos_eq_zero hm (-θ.1)
  rw [hcos, mul_zero, add_zero, one_div, inv_mul_cancel₀ hm0]

/-- Nonnegativity of `cardioidModel` when $|\gamma| \le 1$. -/
theorem cardioidModel_nonneg {m : ℕ} {γ : ℝ} (hγ : |γ| ≤ 1)
    (θ : AngleParam) (x : ZMod m) : 0 ≤ cardioidModel m γ θ x := by
  rw [cardioidModel_def]
  refine mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg m)) ?_
  have hcos := Real.abs_cos_le_one (2 * Real.pi * (x.val : ℝ) / m - θ.1)
  have hprod : |γ * Real.cos (2 * Real.pi * (x.val : ℝ) / m - θ.1)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hγ hcos (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  linarith [(abs_le.mp hprod).1]

/-- Statistical decision-making scenario for discrete cardioid parametric estimation
($\mathcal{X} = \mathbb{Z}_m$, $m \ge 3$, $\Theta = \mathcal{A} = [0, 2\pi)$,
$\gamma \in (0, 1]$). -/
noncomputable def cardioidPEScenario (m : ℕ) (hm : 3 ≤ m) {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) :
    let _ : NeZero m := ⟨by omega⟩
    DecisionScenario AngleParam (ZMod m) AngleParam :=
  let _ : NeZero m := ⟨by omega⟩
  { model := cardioidModel m γ
    model_nonneg := cardioidModel_nonneg (abs_le.mpr ⟨by linarith, hγ₁⟩)
    model_sum := fun θ ↦ by simpa using cardioidModel_sum (by omega) γ θ
    model_measurable := fun x ↦ by
      refine measurable_const.mul (measurable_const.add (measurable_const.mul ?_))
      exact (Real.continuous_cos.comp (continuous_const.sub continuous_subtype_val)).measurable
    loss := cosineLoss
    loss_measurable := by
      refine measurable_const.sub (Real.continuous_cos.measurable.comp ?_)
      exact ((continuous_subtype_val.comp continuous_fst).sub
        (continuous_subtype_val.comp continuous_snd)).measurable
    loss_bdd := ⟨2, fun θ a ↦ by
      rw [cosineLoss_def]
      have hcos := Real.abs_cos_le_one (θ.1 - a.1)
      have hlo : -1 ≤ Real.cos (θ.1 - a.1) := (abs_le.mp hcos).1
      have hhi : Real.cos (θ.1 - a.1) ≤ 1 := (abs_le.mp hcos).2
      rw [abs_le]
      constructor <;> linarith⟩ }

@[simp] theorem cardioidPEScenario_model_apply (m : ℕ) (hm : 3 ≤ m) {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (θ : AngleParam) (x : ZMod m) :
    let _ : NeZero m := ⟨by omega⟩
    (cardioidPEScenario m hm hγ₀ hγ₁).model θ x = cardioidModel m γ θ x := by rfl

@[simp] theorem cardioidPEScenario_loss_apply (m : ℕ) (hm : 3 ≤ m) {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (θ a : AngleParam) :
    let _ : NeZero m := ⟨by omega⟩
    (cardioidPEScenario m hm hγ₀ hγ₁).loss θ a = cosineLoss θ a := by rfl

private lemma cos_sub_toIcoMod_angle (m : ℕ) (hm : 1 ≤ m) (g : Multiplicative (ZMod m))
    (θ : AngleParam) (x : ZMod m) :
    Real.cos (2 * Real.pi * ((g • x).val : ℝ) / m - (g • θ).1) =
      Real.cos (2 * Real.pi * (x.val : ℝ) / m - θ.1) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hgx_val := zmod_val_add_eq_sub hm g.toAdd x
  let q : ℕ := (g.toAdd.val + x.val) / m
  have hθR : (g • θ).1 =
      (θ.1 + 2 * Real.pi * (g.toAdd.val : ℝ) / m) -
        (toIcoDiv Real.two_pi_pos 0 (θ.1 + 2 * Real.pi * (g.toAdd.val : ℝ) / m) : ℤ) *
          (2 * Real.pi) := by
    rw [smul_angleParam_coe, ← self_sub_toIcoDiv_zsmul Real.two_pi_pos 0, zsmul_eq_mul]
  let z : ℤ := toIcoDiv Real.two_pi_pos 0 (θ.1 + 2 * Real.pi * (g.toAdd.val : ℝ) / m)
  have hdiff : 2 * Real.pi * ((g • x).val : ℝ) / m - (g • θ).1 =
      (2 * Real.pi * (x.val : ℝ) / m - θ.1) + ((z - (q : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
    change 2 * Real.pi * ((g.toAdd + x).val : ℝ) / m - (g • θ).1 = _
    rw [hgx_val, hθR]
    change 2 * Real.pi * ((g.toAdd.val : ℝ) + (x.val : ℝ) - (q : ℝ) * m) / m -
        (θ.1 + 2 * Real.pi * (g.toAdd.val : ℝ) / m - (z : ℝ) * (2 * Real.pi)) =
      2 * Real.pi * (x.val : ℝ) / m - θ.1 + ((z - (q : ℤ) : ℤ) : ℝ) * (2 * Real.pi)
    push_cast
    field_simp [hm0]
    ring
  rw [hdiff, Real.cos_add_int_mul_two_pi]

/-- The discrete cardioid parametric estimation scenario is `Multiplicative (ZMod m)`-invariant. -/
theorem cardioidPEScenario_isGInvariant (m : ℕ) (hm : 3 ≤ m) {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) :
    let _ : NeZero m := ⟨by omega⟩
    (cardioidPEScenario m hm hγ₀ hγ₁).IsGInvariant (Multiplicative (ZMod m)) := by
  have _ : NeZero m := ⟨by omega⟩
  rw [DecisionScenario.isGInvariant_iff]
  refine ⟨fun g θ x ↦ ?_, fun g θ a ↦ ?_⟩
  · change cardioidModel m γ (g • θ) (g • x) = cardioidModel m γ θ x
    simp only [cardioidModel_def, cos_sub_toIcoMod_angle m (by omega) g θ x]
  · change cosineLoss (g • θ) (g • a) = cosineLoss θ a
    simp only [cosineLoss_def]
    congr 1
    have hθ := toIcoMod_add_toIcoDiv_mul Real.two_pi_pos 0
      (θ.1 + 2 * Real.pi * (g.toAdd.val : ℝ) / m)
    have ha := toIcoMod_add_toIcoDiv_mul Real.two_pi_pos 0
      (a.1 + 2 * Real.pi * (g.toAdd.val : ℝ) / m)
    let kθ := toIcoDiv Real.two_pi_pos 0 (θ.1 + 2 * Real.pi * (g.toAdd.val : ℝ) / m)
    let ka := toIcoDiv Real.two_pi_pos 0 (a.1 + 2 * Real.pi * (g.toAdd.val : ℝ) / m)
    have hdiff : (g • θ).1 - (g • a).1 =
        (θ.1 - a.1) + ((ka - kθ : ℤ) : ℝ) * (2 * Real.pi) := by
      have hθ' : (g • θ).1 =
          θ.1 + 2 * Real.pi * (g.toAdd.val : ℝ) / m - (kθ : ℝ) * (2 * Real.pi) := by
        rw [smul_angleParam_coe]; linarith
      have ha' : (g • a).1 =
          a.1 + 2 * Real.pi * (g.toAdd.val : ℝ) / m - (ka : ℝ) * (2 * Real.pi) := by
        rw [smul_angleParam_coe]; linarith
      rw [hθ', ha']
      push_cast
      ring
    rw [hdiff, Real.cos_add_int_mul_two_pi]

/-! ### 3. Exact trigonometric integrals and complex phasor sum $Z_y$ -/

private lemma intervalIntegral_cos_sub_zero_two_pi (c : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (θ - c) = 0 := by
  rw [intervalIntegral.integral_comp_sub_right Real.cos c, integral_cos]
  have h1 : Real.sin (2 * Real.pi - c) = Real.sin (-c) := by
    simp [sub_eq_add_neg, add_comm]
  rw [zero_sub, h1, sub_self]

private lemma intervalIntegral_cos_sub_left_zero_two_pi (c : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (c - θ) = 0 := by
  have heq : (fun θ : ℝ ↦ Real.cos (c - θ)) = fun θ ↦ Real.cos (θ - c) := by
    ext θ
    rw [← Real.cos_neg, neg_sub]
  rw [heq, intervalIntegral_cos_sub_zero_two_pi]

private lemma intervalIntegral_cos_add_zero_two_pi (c : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * θ + c) = 0 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t ↦ Real.sin (2 * t + c) / 2) (Real.cos (2 * x + c)) x := fun x _ ↦ by
    have h1 := ((hasDerivAt_id x).const_mul 2).add_const c
    have h2 := (Real.hasDerivAt_sin (2 * x + c)).comp x h1
    simpa using h2.div_const 2
  have hint : IntervalIntegrable (fun x ↦ Real.cos (2 * x + c)) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h1 : Real.sin (2 * (2 * Real.pi) + c) = Real.sin c := by
    have : 2 * (2 * Real.pi) + c = c + ((2 : ℤ) : ℝ) * (2 * Real.pi) := by ring
    rw [this, Real.sin_add_int_mul_two_pi]
  rw [mul_zero, zero_add, h1, sub_self]

/-- Exact cardioid-cosine expectation identity (Section IV-B, `\label{sec:priv_PE}`):
$\frac{1}{2\pi} \int_0^{2\pi} P_{X|\vartheta}(x \mid \theta) (1 - \cos(\theta - a))\, d\theta
= \frac{1}{m}\left(1 - \frac{\gamma}{2} \cos\left(\frac{2\pi x}{m} - a\right)\right)$.
(Note: `2611_main_single.tex` pulls the $1/m$ factor outside the sum on line 1007 while omitting it
on the RHS of line 1013; both factors match the substituted expression on line 1018.) -/
theorem cardioid_cosineLoss_intervalIntegral (m : ℕ) (γ : ℝ) (x : ZMod m) (a : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (1 / (m : ℝ)) * (1 + γ * Real.cos (2 * Real.pi * (x.val : ℝ) / m - θ)) *
          (1 - Real.cos (θ - a)) =
      (1 / (m : ℝ)) * (1 - (γ / 2) * Real.cos (2 * Real.pi * (x.val : ℝ) / m - a)) := by
  let α : ℝ := 2 * Real.pi * (x.val : ℝ) / m
  have hpi0 : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hpt : ∀ θ : ℝ,
      (1 / (m : ℝ)) * (1 + γ * Real.cos (α - θ)) * (1 - Real.cos (θ - a)) =
        (1 / (m : ℝ)) * (1 - Real.cos (θ - a) + γ * Real.cos (α - θ) -
          (γ / 2) * Real.cos (α - a) - (γ / 2) * Real.cos (2 * θ - (α + a))) := fun θ ↦ by
    have hmul := Real.two_mul_cos_mul_cos (α - θ) (θ - a)
    have h1 : (α - θ) - (θ - a) = -(2 * θ - (α + a)) := by ring
    have h2 : (α - θ) + (θ - a) = α - a := by ring
    rw [h1, h2, Real.cos_neg] at hmul
    have hprod : Real.cos (α - θ) * Real.cos (θ - a) =
        (Real.cos (2 * θ - (α + a)) + Real.cos (α - a)) / 2 := by linarith
    rw [show (1 / (m : ℝ)) * (1 + γ * Real.cos (α - θ)) * (1 - Real.cos (θ - a)) =
        (1 / (m : ℝ)) * (1 - Real.cos (θ - a) + γ * Real.cos (α - θ) -
          γ * (Real.cos (α - θ) * Real.cos (θ - a))) by ring, hprod]
    ring
  have hcongr : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (1 / (m : ℝ)) * (1 + γ * Real.cos (α - θ)) * (1 - Real.cos (θ - a)) =
    (1 / (m : ℝ)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((1 - (γ / 2) * Real.cos (α - a)) - Real.cos (θ - a) +
        γ * Real.cos (α - θ) - (γ / 2) * Real.cos (2 * θ + (-(α + a)))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [hpt θ]
    ring_nf
  have hc1 : IntervalIntegrable (fun _ : ℝ ↦ 1 - (γ / 2) * Real.cos (α - a))
      volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have hc2 : IntervalIntegrable (fun θ : ℝ ↦ Real.cos (θ - a)) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _
  have hc3 : IntervalIntegrable (fun θ : ℝ ↦ γ * Real.cos (α - θ)) volume 0 (2 * Real.pi) :=
    (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
  have hc4 : IntervalIntegrable (fun θ : ℝ ↦ (γ / 2) * Real.cos (2 * θ + (-(α + a))))
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul
      (Real.continuous_cos.comp
        ((continuous_const.mul continuous_id).add continuous_const))).intervalIntegrable _ _
  have hint : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((1 - (γ / 2) * Real.cos (α - a)) - Real.cos (θ - a) +
        γ * Real.cos (α - θ) - (γ / 2) * Real.cos (2 * θ + (-(α + a)))) =
      (2 * Real.pi) * (1 - (γ / 2) * Real.cos (α - a)) := by
    rw [intervalIntegral.integral_sub ((hc1.sub hc2).add hc3) hc4,
      intervalIntegral.integral_add (hc1.sub hc2) hc3,
      intervalIntegral.integral_sub hc1 hc2,
      intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral_cos_sub_zero_two_pi a,
      intervalIntegral_cos_sub_left_zero_two_pi α,
      intervalIntegral_cos_add_zero_two_pi (-(α + a))]
    simp [smul_eq_mul]
  rw [hcongr, hint]
  change (2 * Real.pi)⁻¹ * (1 / (m : ℝ) * (2 * Real.pi * (1 - γ / 2 * Real.cos (α - a)))) =
    1 / (m : ℝ) * (1 - γ / 2 * Real.cos (α - a))
  field_simp [hpi0]

/-- Expected cosine loss of the uniform randomized rule `uniformAnglePrior` equals $1$ for every
parameter $\theta \in [0, 2\pi)$ (Section IV-B). -/
theorem integral_uniformAnglePrior_cosineLoss (θ : AngleParam) :
    ∫ a : AngleParam, cosineLoss θ a ∂uniformAnglePrior = 1 := by
  have hpi0 : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hf_cont : Continuous (fun a : AngleParam ↦ cosineLoss θ a) :=
    continuous_const.sub (Real.continuous_cos.comp (continuous_const.sub continuous_subtype_val))
  rw [integral_uniformAnglePrior hf_cont.measurable.aestronglyMeasurable, smul_eq_mul]
  have hcongr : ∫ t in (0 : ℝ)..(2 * Real.pi),
      cosineLoss θ ⟨toIcoMod Real.two_pi_pos 0 t, toIcoMod_mem_Ico' Real.two_pi_pos t⟩ =
      ∫ t in (0 : ℝ)..(2 * Real.pi), (1 - Real.cos (θ.1 - t)) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    let k : ℤ := toIcoDiv Real.two_pi_pos 0 t
    have hs := toIcoMod_add_toIcoDiv_mul Real.two_pi_pos 0 t
    have hk : toIcoMod Real.two_pi_pos 0 t = t - (k : ℝ) * (2 * Real.pi) := by linarith
    have harg : θ.1 - toIcoMod Real.two_pi_pos 0 t = (θ.1 - t) + (k : ℝ) * (2 * Real.pi) := by
      rw [hk]; ring
    change 1 - Real.cos (θ.1 - toIcoMod Real.two_pi_pos 0 t) = 1 - Real.cos (θ.1 - t)
    rw [harg, Real.cos_add_int_mul_two_pi]
  have hc1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 (2 * Real.pi) :=
    intervalIntegrable_const
  have hc2 : IntervalIntegrable (fun t : ℝ ↦ Real.cos (θ.1 - t)) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  rw [hcongr, intervalIntegral.integral_sub hc1 hc2, intervalIntegral.integral_const,
    intervalIntegral_cos_sub_left_zero_two_pi θ.1]
  simp only [sub_zero, smul_eq_mul, mul_one]
  exact inv_mul_cancel₀ hpi0

/-- Complex phasor sum $Z_y = \sum_{x \in y} e^{2\pi i x / m}$ for a subset
$y \subseteq \mathbb{Z}_m$. -/
noncomputable def phasorSum (m : ℕ) (y : Finset (ZMod m)) : ℂ :=
  ∑ x ∈ y, Complex.exp (2 * Real.pi * Complex.I * (x.val : ℝ) / m)

theorem phasorSum_def (m : ℕ) (y : Finset (ZMod m)) :
    phasorSum m y = ∑ x ∈ y, Complex.exp (2 * Real.pi * Complex.I * (x.val : ℝ) / m) := by rfl

private lemma exp_two_pi_I_val_eq (m : ℕ) (x : ZMod m) :
    Complex.exp (2 * Real.pi * Complex.I * (x.val : ℝ) / m) =
      Complex.exp (((2 * Real.pi * (x.val : ℝ) / m : ℝ) : ℂ) * Complex.I) := by
  congr 1; push_cast; ring

/-- Identity $\sum_{x \in y} \cos\left(\frac{2\pi x}{m} - a\right) = \mathrm{Re}(e^{-ia} Z_y)$
(`\label{eq:pf_PE_max_a}`). -/
theorem sum_cos_eq_re_exp_mul_phasorSum (m : ℕ) (y : Finset (ZMod m)) (a : ℝ) :
    ∑ x ∈ y, Real.cos (2 * Real.pi * (x.val : ℝ) / m - a) =
      (Complex.exp (-Complex.I * a) * phasorSum m y).re := by
  rw [phasorSum_def, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [exp_two_pi_I_val_eq, ← Complex.exp_add]
  have harg : -Complex.I * (a : ℂ) +
      ((2 * Real.pi * (x.val : ℝ) / m : ℝ) : ℂ) * Complex.I =
      (((2 * Real.pi * (x.val : ℝ) / m - a : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I_re]

/-- Upper bound $\sum_{x \in y} \cos\left(\frac{2\pi x}{m} - a\right) \le \|Z_y\|$. -/
theorem sum_cos_le_norm_phasorSum (m : ℕ) (y : Finset (ZMod m)) (a : ℝ) :
    ∑ x ∈ y, Real.cos (2 * Real.pi * (x.val : ℝ) / m - a) ≤ ‖phasorSum m y‖ := by
  rw [sum_cos_eq_re_exp_mul_phasorSum]
  refine (Complex.re_le_norm _).trans_eq ?_
  have hexp : Complex.exp (-Complex.I * (a : ℂ)) =
      Complex.exp (((-a : ℝ) : ℂ) * Complex.I) := by
    congr 1; push_cast; ring
  rw [Complex.norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Optimal decision angle $a^*(y) = \mathrm{arg}(Z_y) \pmod{2\pi}$ in $[0, 2\pi)$. -/
noncomputable def optAngle (m : ℕ) (y : Finset (ZMod m)) : AngleParam :=
  ⟨toIcoMod Real.two_pi_pos 0 (Complex.arg (phasorSum m y)),
    toIcoMod_mem_Ico' Real.two_pi_pos _⟩

theorem optAngle_coe (m : ℕ) (y : Finset (ZMod m)) :
    (optAngle m y).1 = toIcoMod Real.two_pi_pos 0 (Complex.arg (phasorSum m y)) := by rfl

private lemma exp_I_mul_toIcoMod (r : ℝ) :
    Complex.exp (Complex.I * ((toIcoMod Real.two_pi_pos 0 r : ℝ) : ℂ)) =
      Complex.exp ((r : ℂ) * Complex.I) := by
  let m₀ : ℝ := toIcoMod Real.two_pi_pos 0 r
  have hs := toIcoMod_add_toIcoDiv_mul Real.two_pi_pos 0 r
  let k : ℤ := toIcoDiv Real.two_pi_pos 0 r
  have hmod : Complex.I * (m₀ : ℂ) =
      (r : ℂ) * Complex.I + ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    have hr : m₀ = r - (k : ℝ) * (2 * Real.pi) := by dsimp [m₀]; linarith
    rw [hr]
    push_cast
    ring
  change Complex.exp (Complex.I * (m₀ : ℂ)) = _
  rw [hmod, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Unit-phasor representation $e^{i a^*(y)} = Z_y / \|Z_y\|$ whenever $\|Z_y\| > 0$. -/
theorem exp_I_mul_optAngle (m : ℕ) (y : Finset (ZMod m)) (hy : 0 < ‖phasorSum m y‖) :
    Complex.exp (Complex.I * (optAngle m y).1) = phasorSum m y / ‖phasorSum m y‖ := by
  rw [optAngle_coe, exp_I_mul_toIcoMod]
  have hnorm : (‖phasorSum m y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hpol := Complex.norm_mul_exp_arg_mul_I (phasorSum m y)
  exact eq_div_of_mul_eq hnorm (by rw [mul_comm]; exact hpol)

/-- Cosine alignment identity $\sum_{x \in y} \cos\left(\frac{2\pi x}{m} - \theta\right) =
\|Z_y\| \cos(a^*(y) - \theta)$ (Section IV-B). -/
theorem sum_cos_eq_norm_phasorSum_mul_cos (m : ℕ) (y : Finset (ZMod m)) (θ : ℝ) :
    ∑ x ∈ y, Real.cos (2 * Real.pi * (x.val : ℝ) / m - θ) =
      ‖phasorSum m y‖ * Real.cos ((optAngle m y).1 - θ) := by
  rw [sum_cos_eq_re_exp_mul_phasorSum]
  by_cases hy : 0 < ‖phasorSum m y‖
  · have hZ : phasorSum m y =
        (‖phasorSum m y‖ : ℂ) * Complex.exp (Complex.I * (optAngle m y).1) := by
      rw [exp_I_mul_optAngle m y hy]
      have hne : (‖phasorSum m y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
      exact (mul_div_cancel₀ _ hne).symm
    conv_lhs =>
      rw [hZ, ← mul_assoc, mul_comm (Complex.exp (-Complex.I * (θ : ℂ))) (‖phasorSum m y‖ : ℂ),
        mul_assoc, ← Complex.exp_add]
    have harg : -Complex.I * (θ : ℂ) + Complex.I * ((optAngle m y).1 : ℂ) =
        (((optAngle m y).1 - θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, mul_one, zero_mul]
  · have hnorm0 : ‖phasorSum m y‖ = 0 := le_antisymm (not_lt.mp hy) (norm_nonneg _)
    have hZ0 : phasorSum m y = 0 := norm_eq_zero.mp hnorm0
    simp [hZ0]

/-- Optimal cosine alignment $\sum_{x \in y} \cos\left(\frac{2\pi x}{m} - a^*(y)\right) = \|Z_y\|$
(`\label{eq:pf_PE_max_a}`). -/
theorem sum_cos_sub_optAngle (m : ℕ) (y : Finset (ZMod m)) :
    ∑ x ∈ y, Real.cos (2 * Real.pi * (x.val : ℝ) / m - (optAngle m y).1) = ‖phasorSum m y‖ := by
  rw [sum_cos_eq_norm_phasorSum_mul_cos, sub_self, Real.cos_zero, mul_one]

/-- Cyclic shift equivariance $Z_{g \cdot y} = e^{2\pi i g / m} Z_y$ of the complex phasor
sum. -/
theorem phasorSum_actProperSubset {m : ℕ} [NeZero m]
    (g : Multiplicative (ZMod m)) (y : ProperSubset (ZMod m)) :
    phasorSum m (actProperSubset g y).1 =
      Complex.exp (2 * Real.pi * Complex.I * (g.toAdd.val : ℝ) / m) * phasorSum m y.1 := by
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [phasorSum_def, phasorSum_def, Finset.mul_sum]
  have hmap : (actProperSubset g y).1 =
      y.1.map (MulAction.toPerm g).toEmbedding := by
    ext x
    rw [mem_actProperSubset_iff, Finset.mem_map]
    refine ⟨fun hx ↦ ⟨g⁻¹ • x, hx, ?_⟩, ?_⟩
    · simp [MulAction.toPerm_apply]
    · rintro ⟨z, hz, rfl⟩
      simpa [MulAction.toPerm_apply] using hz
  rw [hmap, Finset.sum_map]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  change Complex.exp (2 * Real.pi * Complex.I * ((g • x).val : ℝ) / m) = _
  have hval := zmod_val_add_eq_sub hm g.toAdd x
  let q : ℕ := (g.toAdd.val + x.val) / m
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (((g • x).val : ℝ) : ℂ) / (m : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (g.toAdd.val : ℝ) / (m : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (x.val : ℝ) / (m : ℂ) +
        ((-q : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    change 2 * (Real.pi : ℂ) * Complex.I * (((g.toAdd + x).val : ℝ) : ℂ) / (m : ℂ) = _
    rw [hval]
    have hm0C : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm0
    push_cast
    field_simp [hm0C]
    ring
  rw [← Complex.exp_add, hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Cyclic shift invariance $\|Z_{g \cdot y}\| = \|Z_y\|$. -/
theorem norm_phasorSum_actProperSubset {m : ℕ} [NeZero m]
    (g : Multiplicative (ZMod m)) (y : ProperSubset (ZMod m)) :
    ‖phasorSum m (actProperSubset g y).1‖ = ‖phasorSum m y.1‖ := by
  rw [phasorSum_actProperSubset, Complex.norm_mul]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (g.toAdd.val : ℝ) / (m : ℂ) =
      ((2 * Real.pi * (g.toAdd.val : ℝ) / m : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Constant phasor magnitude $\|Z_y\|$ shared by every subset $y$ in a proper-subset orbit
$\mathcal{O} \in \mathcal{B}(\mathbb{Z}_m) / \mathbb{Z}_m$. -/
noncomputable def orbitPhasorNorm (m : ℕ) [NeZero m]
    (O : ProperSubsetOrbit (Multiplicative (ZMod m)) (ZMod m)) : ℝ :=
  Quotient.liftOn O (fun y : ProperSubset (ZMod m) ↦ ‖phasorSum m y.1‖) fun _ y₂ h ↦ by
    obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.mp h
    exact norm_phasorSum_actProperSubset g y₂

@[simp, grind =] theorem orbitPhasorNorm_mk {m : ℕ} [NeZero m] (y : ProperSubset (ZMod m)) :
    orbitPhasorNorm m
      (Quotient.mk (@MulAction.orbitRel (Multiplicative (ZMod m)) (ProperSubset (ZMod m)) _
        (instMulActionProperSubset (Multiplicative (ZMod m)) (ZMod m))) y) =
      ‖phasorSum m y.1‖ := by rfl

theorem orbitPhasorNorm_eq_norm_phasorSum {m : ℕ} [NeZero m]
    {O : ProperSubsetOrbit (Multiplicative (ZMod m)) (ZMod m)}
    (y : ProperSubsetOrbitMem O) :
    ‖phasorSum m y.1.1‖ = orbitPhasorNorm m O := by
  rcases y with ⟨y, hy⟩
  subst hy
  rfl

/-- Optimal Bayesian decision rule $P^*_{A|Y}$ for a single-orbit staircase channel on
$\mathbb{Z}_m$: deterministic $y \mapsto \delta_{a^*(y)}$ when $\|Z_y\| > 0$, and the uniform
prior `uniformAnglePrior` when $\|Z_y\| = 0$. -/
noncomputable def cardioidBayesRule (m : ℕ) [NeZero m]
    (O : ProperSubsetOrbit (Multiplicative (ZMod m)) (ZMod m)) :
    DecisionRule (ProperSubsetOrbitMem O) AngleParam := fun y ↦
  if 0 < ‖phasorSum m y.1.1‖ then
    ⟨Measure.dirac (optAngle m y.1.1), Measure.dirac.isProbabilityMeasure⟩
  else
    ⟨uniformAnglePrior, inferInstance⟩

@[simp] theorem cardioidBayesRule_apply (m : ℕ) [NeZero m]
    (O : ProperSubsetOrbit (Multiplicative (ZMod m)) (ZMod m)) (y : ProperSubsetOrbitMem O) :
    (cardioidBayesRule m O y).1 =
      if 0 < ‖phasorSum m y.1.1‖ then Measure.dirac (optAngle m y.1.1)
      else uniformAnglePrior := by
  dsimp [cardioidBayesRule]
  split_ifs <;> rfl

end Papers.arxiv_2605_02319

end
