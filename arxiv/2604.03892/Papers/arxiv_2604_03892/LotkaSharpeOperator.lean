module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miroslav Krstic, Iasson Karafyllis, Luke
   Bhan, Carina Veil, "Lotka-Sharpe Neural Operators for Control of Population PDEs",
   arXiv:2604.03892 (v1), https://arxiv.org/abs/2604.03892. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Order.ProjIcc

/-!
# Lotka-Sharpe Operator, Explicit Integral Operators, and Predator-Prey Equilibrium

This module formalizes the foundational mathematical objects of Krstic, Karafyllis, Bhan, and Veil,
*Lotka-Sharpe Neural Operators for Control of Population PDEs* (`arXiv:2604.03892v1`, Sections 2–3):

- Canonical age-profile space `AgeProfile A` (`BoundedContinuousFunction (Set.Icc (0 : ℝ) A) ℝ`)
  and its continuous extension `extendProfile` to `ℝ`.
- The Lotka-Sharpe characteristic integral `lotkaSharpeCharFn` and its equivalence
  `laplaceNetMaternity_eq_lotkaSharpeCharFn` with the Laplace transform of the zero-extended net
  maternity profile `netMaternityZeroExt`.
- Existence, uniqueness, and strict positivity of the intrinsic growth rate
  `lotkaSharpeOp A hA k μ` (`\mathcal{G}_{\mathrm{LS}}(k, \mu)`) on the admissible set
  `IsLotkaSharpeAdmissible`.
- The three explicit integral operators `kappaOp` (`\mathcal{G}_\kappa`), `gammaOp`
  (`\mathcal{G}_\gamma`), and `piOp` (`\mathcal{G}_\pi`), together with the adjoint pairing identity
  `inner_piOp_ageDist_eq_kappaOp` (`\langle \pi_{0,i}, n_i \rangle = \kappa_i`) and strict
  positivity across all real shift parameters.
- The age-structured predator-prey model `PredatorPreyModel` and full forward-and-converse
  characterization of positive equilibria (`predatorPreyEquilibrium_characterization`,
  corresponding to `\ref{prop:steady}`).
-/

@[expose] public section

namespace Papers.arxiv_2604_03892

open MeasureTheory Filter Topology

/-- Canonical Banach space `C^0([0, A]; ℝ)` of continuous age-dependent profiles on `[0, A]`
equipped with the supremum norm. -/
abbrev AgeProfile (A : ℝ) := BoundedContinuousFunction (Set.Icc (0 : ℝ) A) ℝ

/-- Continuous extension of an age profile `f ∈ C^0([0, A]; ℝ)` to all of `ℝ` by clamping outside
`[0, A]`. -/
noncomputable def extendProfile {A : ℝ} (hA : 0 ≤ A) (f : AgeProfile A) (a : ℝ) : ℝ :=
  Set.IccExtend hA f a

theorem extendProfile_def {A : ℝ} (hA : 0 ≤ A) (f : AgeProfile A) (a : ℝ) :
    extendProfile hA f a = Set.IccExtend hA f a := rfl

@[simp]
theorem extendProfile_apply_mem {A : ℝ} (hA : 0 ≤ A) (f : AgeProfile A) {a : ℝ}
    (ha : a ∈ Set.Icc 0 A) : extendProfile hA f a = f ⟨a, ha⟩ :=
  Set.IccExtend_of_mem (h := hA) (f := (f : Set.Icc (0 : ℝ) A → ℝ)) ha

@[continuity, fun_prop]
theorem continuous_extendProfile {A : ℝ} (hA : 0 ≤ A) (f : AgeProfile A) :
    Continuous (extendProfile hA f) :=
  continuous_IccExtend_iff.mpr f.continuous

theorem intervalIntegrable_extendProfile {A : ℝ} (hA : 0 ≤ A) (f : AgeProfile A) (a b : ℝ) :
    IntervalIntegrable (extendProfile hA f) volume a b :=
  (continuous_extendProfile hA f).intervalIntegrable a b

theorem nonneg_extendProfile {A : ℝ} (hA : 0 ≤ A) {f : AgeProfile A}
    (hf : ∀ x, 0 ≤ f x) (a : ℝ) : 0 ≤ extendProfile hA f a :=
  hf (Set.projIcc 0 A hA a)

theorem abs_extendProfile_le_norm {A : ℝ} (hA : 0 ≤ A) (f : AgeProfile A) (a : ℝ) :
    |extendProfile hA f a| ≤ ‖f‖ := by
  simpa [extendProfile, Set.IccExtend_apply, Real.norm_eq_abs] using
    f.norm_coe_le_norm ⟨max 0 (min A a), le_max_left _ _, max_le hA (min_le_left _ _)⟩

/-- Survival probability up to age `a` under mortality profile `μ`:
`\Pi(a) = \exp(-\int_0^a \mu(s)\,ds)`. -/
noncomputable def survivalFn (A : ℝ) (hA : 0 ≤ A) (μ : AgeProfile A) (a : ℝ) : ℝ :=
  Real.exp (-∫ s in (0 : ℝ)..a, extendProfile hA μ s)

theorem survivalFn_def (A : ℝ) (hA : 0 ≤ A) (μ : AgeProfile A) (a : ℝ) :
    survivalFn A hA μ a = Real.exp (-∫ s in (0 : ℝ)..a, extendProfile hA μ s) := rfl

@[continuity, fun_prop]
theorem continuous_survivalFn (A : ℝ) (hA : 0 ≤ A) (μ : AgeProfile A) :
    Continuous (survivalFn A hA μ) := by
  unfold survivalFn
  refine (intervalIntegral.continuous_primitive
    (fun a b ↦ intervalIntegrable_extendProfile hA μ a b) 0).neg.rexp

/-- Net maternity function `k(a)\Pi(a)` extended by zero outside `[0, A]` for Laplace transform
evaluation on `[0, \infty)`. -/
noncomputable def netMaternityZeroExt (A : ℝ) (hA : 0 ≤ A) (k μ : AgeProfile A) (a : ℝ) : ℝ :=
  Set.indicator (Set.Icc 0 A) (fun x ↦ extendProfile hA k x * survivalFn A hA μ x) a

theorem netMaternityZeroExt_def (A : ℝ) (hA : 0 ≤ A) (k μ : AgeProfile A) (a : ℝ) :
    netMaternityZeroExt A hA k μ a =
      Set.indicator (Set.Icc 0 A) (fun x ↦ extendProfile hA k x * survivalFn A hA μ x) a := rfl

@[simp]
theorem netMaternityZeroExt_of_mem {A : ℝ} {hA : 0 ≤ A} {k μ : AgeProfile A} {a : ℝ}
    (ha : a ∈ Set.Icc 0 A) :
    netMaternityZeroExt A hA k μ a = extendProfile hA k a * survivalFn A hA μ a :=
  Set.indicator_of_mem ha _

@[simp]
theorem netMaternityZeroExt_of_notMem {A : ℝ} {hA : 0 ≤ A} {k μ : AgeProfile A} {a : ℝ}
    (ha : a ∉ Set.Icc 0 A) : netMaternityZeroExt A hA k μ a = 0 :=
  Set.indicator_of_notMem ha _

/-- Lotka-Sharpe characteristic integral
`\int_0^A k(a) e^{-\zeta a - \int_0^a \mu(s)\,ds}\,da`. -/
noncomputable def lotkaSharpeCharFn (A : ℝ) (hA : 0 ≤ A) (k μ : AgeProfile A) (ζ : ℝ) : ℝ :=
  ∫ a in (0 : ℝ)..A,
    extendProfile hA k a * Real.exp (-ζ * a - ∫ s in (0 : ℝ)..a, extendProfile hA μ s)

theorem lotkaSharpeCharFn_def (A : ℝ) (hA : 0 ≤ A) (k μ : AgeProfile A) (ζ : ℝ) :
    lotkaSharpeCharFn A hA k μ ζ =
      ∫ a in (0 : ℝ)..A,
        extendProfile hA k a *
          Real.exp (-ζ * a - ∫ s in (0 : ℝ)..a, extendProfile hA μ s) := rfl

/-- Laplace transform
`\mathcal{L}\{k\Pi\}(\zeta) = \int_0^\infty k_{\mathrm{ext}}(a)\Pi(a)e^{-\zeta a}\,da`
of the zero-extended net maternity profile. -/
noncomputable def laplaceNetMaternity (A : ℝ) (hA : 0 ≤ A) (k μ : AgeProfile A) (ζ : ℝ) : ℝ :=
  ∫ a in Set.Ioi (0 : ℝ), netMaternityZeroExt A hA k μ a * Real.exp (-ζ * a)

theorem laplaceNetMaternity_def (A : ℝ) (hA : 0 ≤ A) (k μ : AgeProfile A) (ζ : ℝ) :
    laplaceNetMaternity A hA k μ ζ =
      ∫ a in Set.Ioi (0 : ℝ), netMaternityZeroExt A hA k μ a * Real.exp (-ζ * a) := rfl

/-- Equivalence between the Laplace transform of the zero-extended net maternity function on
`(0, \infty)` and the finite-horizon Lotka-Sharpe integral on `[0, A]`. -/
theorem laplaceNetMaternity_eq_lotkaSharpeCharFn (A : ℝ) (hA : 0 ≤ A)
    (k μ : AgeProfile A) (ζ : ℝ) :
    laplaceNetMaternity A hA k μ ζ = lotkaSharpeCharFn A hA k μ ζ := by
  rw [laplaceNetMaternity_def, lotkaSharpeCharFn_def]
  have hcont : ContinuousOn
      (fun a ↦ extendProfile hA k a * survivalFn A hA μ a * Real.exp (-ζ * a)) (Set.Icc 0 A) :=
    ((continuous_extendProfile hA k).mul (continuous_survivalFn A hA μ)).mul
      (continuous_const.mul continuous_id).rexp |>.continuousOn
  have hint : IntegrableOn
      (fun a ↦ netMaternityZeroExt A hA k μ a * Real.exp (-ζ * a)) (Set.Icc 0 A) := by
    refine (hcont.integrableOn_Icc).congr_fun ?_ measurableSet_Icc
    intro a ha
    dsimp only
    rw [netMaternityZeroExt_of_mem ha]
  have hintIoiA : IntegrableOn
      (fun a ↦ netMaternityZeroExt A hA k μ a * Real.exp (-ζ * a)) (Set.Ioi A) := by
    refine (integrableOn_zero (μ := volume) (s := Set.Ioi A)).congr_fun ?_ measurableSet_Ioi
    intro a ha
    have hnot : a ∉ Set.Icc 0 A := fun h ↦ not_lt_of_ge h.2 ha
    dsimp only
    rw [netMaternityZeroExt_of_notMem hnot, zero_mul]
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 A ∪ Set.Ioi A :=
    (Set.Ioc_union_Ioi_eq_Ioi hA).symm
  have hIoiIoc : ∫ a in Set.Ioi (0 : ℝ), netMaternityZeroExt A hA k μ a * Real.exp (-ζ * a) =
      ∫ a in Set.Ioc 0 A, netMaternityZeroExt A hA k μ a * Real.exp (-ζ * a) := by
    rw [hsplit, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.mono_set Set.Ioc_subset_Icc_self) hintIoiA]
    have hzero : ∫ a in Set.Ioi A, netMaternityZeroExt A hA k μ a * Real.exp (-ζ * a) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun a ha ↦ by
        have hnot : a ∉ Set.Icc 0 A := fun h ↦ not_lt_of_ge h.2 ha
        rw [netMaternityZeroExt_of_notMem hnot, zero_mul]
    rw [hzero, add_zero]
  rw [hIoiIoc, ← intervalIntegral.integral_of_le hA]
  refine intervalIntegral.integral_congr fun a ha ↦ ?_
  rw [Set.uIcc_of_le hA] at ha
  rw [netMaternityZeroExt_of_mem ha, survivalFn_def, mul_assoc, ← Real.exp_add]
  ring_nf

/-- Admissibility condition `(k, \mu) \in B` for the Lotka-Sharpe equation: `k, \mu \ge 0` on
`[0, A]` and net reproductive number `\int_0^A k(a) e^{-\int_0^a \mu(s)\,ds}\,da > 1`. -/
def IsLotkaSharpeAdmissible (A : ℝ) (hA : 0 ≤ A) (k μ : AgeProfile A) : Prop :=
  (∀ a, 0 ≤ k a) ∧ (∀ a, 0 ≤ μ a) ∧ 1 < lotkaSharpeCharFn A hA k μ 0

theorem IsLotkaSharpeAdmissible.nonneg_k {A : ℝ} {hA : 0 ≤ A} {k μ : AgeProfile A}
    (h : IsLotkaSharpeAdmissible A hA k μ) : ∀ a, 0 ≤ k a := h.1

theorem IsLotkaSharpeAdmissible.nonneg_mu {A : ℝ} {hA : 0 ≤ A} {k μ : AgeProfile A}
    (h : IsLotkaSharpeAdmissible A hA k μ) : ∀ a, 0 ≤ μ a := h.2.1

theorem IsLotkaSharpeAdmissible.one_lt_charFn_zero {A : ℝ} {hA : 0 ≤ A} {k μ : AgeProfile A}
    (h : IsLotkaSharpeAdmissible A hA k μ) : 1 < lotkaSharpeCharFn A hA k μ 0 := h.2.2

theorem IsLotkaSharpeAdmissible.age_pos {A : ℝ} {hA : 0 ≤ A} {k μ : AgeProfile A}
    (h : IsLotkaSharpeAdmissible A hA k μ) : 0 < A := by
  by_contra hle
  have hA0 : A = 0 := le_antisymm (not_lt.mp hle) hA
  have hz : lotkaSharpeCharFn A hA k μ 0 = 0 := by
    simp [lotkaSharpeCharFn, hA0]
  linarith [h.one_lt_charFn_zero]

private lemma continuous_charFnIntegrand {A : ℝ} (hA : 0 ≤ A) (k μ : AgeProfile A) (ζ : ℝ) :
    Continuous
      (fun a ↦ extendProfile hA k a *
        Real.exp (-ζ * a - ∫ s in (0 : ℝ)..a, extendProfile hA μ s)) :=
  (continuous_extendProfile hA k).mul ((continuous_const.mul continuous_id).sub
    (intervalIntegral.continuous_primitive
      (fun a b ↦ intervalIntegrable_extendProfile hA μ a b) 0)).rexp

private lemma integrable_charFnIntegrand {A : ℝ} (hA : 0 ≤ A) (k μ : AgeProfile A) (ζ : ℝ) :
    IntervalIntegrable
      (fun a ↦ extendProfile hA k a * Real.exp (-ζ * a - ∫ s in (0 : ℝ)..a, extendProfile hA μ s))
      volume 0 A :=
  (continuous_charFnIntegrand hA k μ ζ).intervalIntegrable 0 A

theorem lotkaSharpeCharFn_continuous (A : ℝ) (hA : 0 ≤ A) (k μ : AgeProfile A) :
    Continuous (lotkaSharpeCharFn A hA k μ) := by
  rw [continuous_iff_continuousAt]
  intro ζ₀
  have hmeas : ∀ᶠ ζ in 𝓝 ζ₀, AEStronglyMeasurable
      (fun a ↦ extendProfile hA k a * Real.exp (-ζ * a - ∫ s in (0 : ℝ)..a, extendProfile hA μ s))
      (volume.restrict (Set.uIoc 0 A)) :=
    Eventually.of_forall fun ζ ↦ (continuous_charFnIntegrand hA k μ ζ).aestronglyMeasurable
  have hbound : ∀ᶠ ζ in 𝓝 ζ₀, ∀ᵐ a ∂volume, a ∈ Set.uIoc 0 A →
      ‖extendProfile hA k a * Real.exp (-ζ * a - ∫ s in (0 : ℝ)..a, extendProfile hA μ s)‖ ≤
        ‖k‖ * Real.exp ((|ζ₀| + 1) * A + A * ‖μ‖) := by
    refine Metric.eventually_nhds_iff.mpr
      ⟨1, one_pos, fun ζ hζ ↦ Eventually.of_forall fun a ha ↦ ?_⟩
    rw [Set.uIoc_of_le hA] at ha
    have ha0 : 0 ≤ a := ha.1.le
    have haA : a ≤ A := ha.2
    have hμint : |∫ s in (0 : ℝ)..a, extendProfile hA μ s| ≤ A * ‖μ‖ := by
      have h1 : ‖∫ s in (0 : ℝ)..a, extendProfile hA μ s‖ ≤ ‖μ‖ * |a - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ by
          simpa [Real.norm_eq_abs] using abs_extendProfile_le_norm hA μ s
      rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ha0, mul_comm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right haA (norm_nonneg μ))
    have hζabs : |ζ| ≤ |ζ₀| + 1 := by
      have := abs_sub_abs_le_abs_sub ζ ζ₀
      rw [Real.dist_eq] at hζ
      linarith
    have hexp_le : -ζ * a - ∫ s in (0 : ℝ)..a, extendProfile hA μ s ≤
        (|ζ₀| + 1) * A + A * ‖μ‖ := by
      have h1 : -ζ * a ≤ (|ζ₀| + 1) * A := by
        calc -ζ * a ≤ |ζ| * a := mul_le_mul_of_nonneg_right (neg_le_abs ζ) ha0
          _ ≤ (|ζ₀| + 1) * A := mul_le_mul hζabs haA ha0 (by positivity)
      have h2 : -(∫ s in (0 : ℝ)..a, extendProfile hA μ s) ≤ A * ‖μ‖ :=
        (neg_le_abs _).trans hμint
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (abs_extendProfile_le_norm hA k a) (Real.exp_le_exp.mpr hexp_le)
      (Real.exp_pos _).le (norm_nonneg k)
  have hint : IntervalIntegrable (fun _ : ℝ ↦ ‖k‖ * Real.exp ((|ζ₀| + 1) * A + A * ‖μ‖))
      volume 0 A := intervalIntegrable_const
  refine intervalIntegral.continuousAt_of_dominated_interval hmeas hbound hint ?_
  filter_upwards with a
  fun_prop

theorem lotkaSharpeCharFn_strictAnti {A : ℝ} {hA : 0 ≤ A} {k μ : AgeProfile A}
    (hk : ∀ a, 0 ≤ k a) (hpos : 0 < lotkaSharpeCharFn A hA k μ 0) :
    StrictAnti (lotkaSharpeCharFn A hA k μ) := by
  intro ζ₁ ζ₂ hζ
  rw [lotkaSharpeCharFn_def, lotkaSharpeCharFn_def]
  have hint1 := integrable_charFnIntegrand hA k μ ζ₁
  have hint2 := integrable_charFnIntegrand hA k μ ζ₂
  have hle : ∀ a ∈ Set.Icc 0 A,
      extendProfile hA k a * Real.exp (-ζ₂ * a - ∫ s in (0 : ℝ)..a, extendProfile hA μ s) ≤
      extendProfile hA k a * Real.exp (-ζ₁ * a - ∫ s in (0 : ℝ)..a, extendProfile hA μ s) := by
    intro a ha
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (nonneg_extendProfile hA hk a)
    nlinarith [ha.1]
  have hne : lotkaSharpeCharFn A hA k μ ζ₂ ≠ lotkaSharpeCharFn A hA k μ ζ₁ := by
    intro heq
    let g : ℝ → ℝ := fun a ↦
      extendProfile hA k a * Real.exp (-ζ₁ * a - ∫ s in (0 : ℝ)..a, extendProfile hA μ s) -
      extendProfile hA k a * Real.exp (-ζ₂ * a - ∫ s in (0 : ℝ)..a, extendProfile hA μ s)
    have hg_cont : Continuous g :=
      (continuous_charFnIntegrand hA k μ ζ₁).sub (continuous_charFnIntegrand hA k μ ζ₂)
    have hg_nonneg : ∀ a ∈ Set.Icc 0 A, 0 ≤ g a := fun a ha ↦ sub_nonneg.mpr (hle a ha)
    have hdiff0 : ∫ a in (0 : ℝ)..A, g a = 0 := by
      rw [intervalIntegral.integral_sub hint1 hint2]
      exact sub_eq_zero.mpr heq.symm
    have hzero : ∀ a ∈ Set.Icc 0 A, g a = 0 := by
      intro a ha
      by_contra hga
      have hga_pos : 0 < g a := lt_of_le_of_ne (hg_nonneg a ha) (Ne.symm hga)
      have hApos : 0 < A := by
        by_contra hleA
        have hA0 : A = 0 := le_antisymm (not_lt.mp hleA) hA
        simp [lotkaSharpeCharFn, hA0] at hpos
      have hint_pos := intervalIntegral.integral_pos hApos hg_cont.continuousOn
        (fun x hx ↦ hg_nonneg x ⟨hx.1.le, hx.2⟩) ⟨a, ha, hga_pos⟩
      linarith
    have hkzero : ∀ a ∈ Set.Icc 0 A, extendProfile hA k a = 0 := by
      intro a ha
      rcases eq_or_lt_of_le ha.1 with rfl | hapos
      · by_contra hk0
        have hkpos : 0 < extendProfile hA k 0 :=
          lt_of_le_of_ne (nonneg_extendProfile hA hk 0) (Ne.symm hk0)
        have hApos : 0 < A := by
          by_contra hleA
          have hA0 : A = 0 := le_antisymm (not_lt.mp hleA) hA
          simp [lotkaSharpeCharFn, hA0] at hpos
        obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp
          (continuous_extendProfile hA k).continuousAt (extendProfile hA k 0 / 2) (by linarith)
        let a₁ := min (A / 2) (δ / 2)
        have ha₁_pos : 0 < a₁ := lt_min (by linarith) (by linarith)
        have ha₁_mem : a₁ ∈ Set.Icc 0 A := ⟨ha₁_pos.le, (min_le_left _ _).trans (by linarith)⟩
        have hdist : dist a₁ 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos ha₁_pos]
          exact (min_le_right _ _).trans_lt (by linarith)
        have hk_a₁ : 0 < extendProfile hA k a₁ := by
          have := abs_lt.mp (hδ hdist)
          linarith
        have hz_a₁ := hzero a₁ ha₁_mem
        have hexp_lt : Real.exp (-ζ₂ * a₁ - ∫ s in (0 : ℝ)..a₁, extendProfile hA μ s) <
            Real.exp (-ζ₁ * a₁ - ∫ s in (0 : ℝ)..a₁, extendProfile hA μ s) :=
          Real.exp_lt_exp.mpr (by nlinarith)
        dsimp only [g] at hz_a₁
        nlinarith
      · have hz_a := hzero a ha
        have hexp_lt : Real.exp (-ζ₂ * a - ∫ s in (0 : ℝ)..a, extendProfile hA μ s) <
            Real.exp (-ζ₁ * a - ∫ s in (0 : ℝ)..a, extendProfile hA μ s) :=
          Real.exp_lt_exp.mpr (by nlinarith)
        by_contra hk0
        have hkpos : 0 < extendProfile hA k a :=
          lt_of_le_of_ne (nonneg_extendProfile hA hk a) (Ne.symm hk0)
        dsimp only [g] at hz_a
        nlinarith
    have h0eq : lotkaSharpeCharFn A hA k μ 0 = 0 :=
      intervalIntegral.integral_zero_ae (Eventually.of_forall fun a ha ↦ by
        rw [Set.mem_uIoc] at ha
        rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [hkzero a ⟨h1.le, h2⟩]
        · exact False.elim (not_lt_of_ge hA (h1.trans_le h2)))
    linarith
  exact lt_of_le_of_ne (intervalIntegral.integral_mono_on hA hint2 hint1 hle) hne

theorem lotkaSharpeCharFn_tendsto_zero_atTop {A : ℝ} (hA : 0 < A)
    {k μ : AgeProfile A} (hk : ∀ a, 0 ≤ k a) (hμ : ∀ a, 0 ≤ μ a) :
    Tendsto (lotkaSharpeCharFn A hA.le k μ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδpos, hδA, hδ1⟩ : ∃ δ > 0, δ ≤ A ∧ δ * ‖k‖ < ε / 2 := by
    refine ⟨min A (ε / (4 * (‖k‖ + 1))), ?_, min_le_left _ _, ?_⟩
    · positivity
    · calc min A (ε / (4 * (‖k‖ + 1))) * ‖k‖
          ≤ (ε / (4 * (‖k‖ + 1))) * ‖k‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg k)
        _ < ε / 2 := by
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith [norm_nonneg k]
  let Z := max 1 (Real.log (2 * A * (‖k‖ + 1) / ε) / δ)
  refine ⟨Z, fun ζ hζ ↦ ?_⟩
  have hζpos : 0 < ζ := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hζ)
  have hζ_ge : Real.log (2 * A * (‖k‖ + 1) / ε) / δ ≤ ζ := (le_max_right _ _).trans hζ
  rw [Real.dist_eq, sub_zero]
  have hnonneg : 0 ≤ lotkaSharpeCharFn A hA.le k μ ζ :=
    intervalIntegral.integral_nonneg hA.le fun a _ ↦
      mul_nonneg (nonneg_extendProfile hA.le hk a) (Real.exp_pos _).le
  rw [abs_of_nonneg hnonneg, lotkaSharpeCharFn_def]
  have hint := integrable_charFnIntegrand hA.le k μ ζ
  have h0δA : Set.uIcc 0 δ ⊆ Set.uIcc 0 A := by
    rw [Set.uIcc_of_le hδpos.le, Set.uIcc_of_le hA.le]
    exact Set.Icc_subset_Icc_right hδA
  have hδAA : Set.uIcc δ A ⊆ Set.uIcc 0 A := by
    rw [Set.uIcc_of_le hδA, Set.uIcc_of_le hA.le]
    exact Set.Icc_subset_Icc_left hδpos.le
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set h0δA) (hint.mono_set hδAA)]
  have hI1 : ∫ a in (0 : ℝ)..δ,
      extendProfile hA.le k a * Real.exp (-ζ * a - ∫ s in (0 : ℝ)..a, extendProfile hA.le μ s) ≤
      δ * ‖k‖ := by
    have hle : ∫ a in (0 : ℝ)..δ,
        extendProfile hA.le k a * Real.exp (-ζ * a - ∫ s in (0 : ℝ)..a, extendProfile hA.le μ s) ≤
        ∫ _ in (0 : ℝ)..δ, ‖k‖ := by
      refine intervalIntegral.integral_mono_on hδpos.le
        (hint.mono_set h0δA) intervalIntegrable_const ?_
      intro a ha
      have hμnonneg : 0 ≤ ∫ s in (0 : ℝ)..a, extendProfile hA.le μ s :=
        intervalIntegral.integral_nonneg ha.1 fun s _ ↦ nonneg_extendProfile hA.le hμ s
      have hexp : Real.exp (-ζ * a - ∫ s in (0 : ℝ)..a, extendProfile hA.le μ s) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [ha.1])
      calc extendProfile hA.le k a * Real.exp (-ζ * a - ∫ s in (0 : ℝ)..a, extendProfile hA.le μ s)
          ≤ extendProfile hA.le k a * 1 :=
            mul_le_mul_of_nonneg_left hexp (nonneg_extendProfile hA.le hk a)
        _ ≤ ‖k‖ := by
            rw [mul_one]
            exact (le_abs_self _).trans (abs_extendProfile_le_norm hA.le k a)
    simpa [intervalIntegral.integral_const, smul_eq_mul, abs_of_pos hδpos] using hle
  have hI2 : ∫ a in δ..A,
      extendProfile hA.le k a * Real.exp (-ζ * a - ∫ s in (0 : ℝ)..a, extendProfile hA.le μ s) ≤
      ε / 2 := by
    have hexp_bound : Real.exp (-ζ * δ) ≤ ε / (2 * A * (‖k‖ + 1)) := by
      have h1 : Real.log (2 * A * (‖k‖ + 1) / ε) ≤ ζ * δ := (div_le_iff₀ hδpos).mp hζ_ge
      have h2 : -(ζ * δ) ≤ -Real.log (2 * A * (‖k‖ + 1) / ε) := neg_le_neg h1
      calc Real.exp (-ζ * δ) = Real.exp (-(ζ * δ)) := by ring_nf
        _ ≤ Real.exp (-Real.log (2 * A * (‖k‖ + 1) / ε)) := Real.exp_le_exp.mpr h2
        _ = (2 * A * (‖k‖ + 1) / ε)⁻¹ := (Real.exp_neg _).trans (by
            rw [Real.exp_log (by positivity)])
        _ = ε / (2 * A * (‖k‖ + 1)) := inv_div _ _
    have hle : ∫ a in δ..A,
        extendProfile hA.le k a * Real.exp (-ζ * a - ∫ s in (0 : ℝ)..a, extendProfile hA.le μ s) ≤
        ∫ _ in δ..A, ‖k‖ * Real.exp (-ζ * δ) := by
      refine intervalIntegral.integral_mono_on hδA
        (hint.mono_set hδAA) intervalIntegrable_const ?_
      intro a ha
      have ha0 : 0 ≤ a := hδpos.le.trans ha.1
      have hμnonneg : 0 ≤ ∫ s in (0 : ℝ)..a, extendProfile hA.le μ s :=
        intervalIntegral.integral_nonneg ha0 fun s _ ↦ nonneg_extendProfile hA.le hμ s
      have hexp : Real.exp (-ζ * a - ∫ s in (0 : ℝ)..a, extendProfile hA.le μ s) ≤
          Real.exp (-ζ * δ) :=
        Real.exp_le_exp.mpr (by nlinarith [ha.1])
      exact mul_le_mul ((le_abs_self _).trans (abs_extendProfile_le_norm hA.le k a)) hexp
        (Real.exp_pos _).le (norm_nonneg k)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    calc ∫ a in δ..A,
          extendProfile hA.le k a * Real.exp (-ζ * a - ∫ s in (0 : ℝ)..a, extendProfile hA.le μ s)
        ≤ (A - δ) * (‖k‖ * Real.exp (-ζ * δ)) := hle
      _ ≤ A * ((‖k‖ + 1) * (ε / (2 * A * (‖k‖ + 1)))) := by
          refine mul_le_mul (by linarith) ?_ (by positivity) hA.le
          exact mul_le_mul (by linarith) hexp_bound (Real.exp_pos _).le (by positivity)
      _ = ε / 2 := by field_simp
  linarith

/-- Existence, uniqueness, and positivity of the Lotka-Sharpe intrinsic growth rate `ζ > 0` for
every admissible `(k, μ) ∈ B`. -/
theorem existsUnique_lotkaSharpeRoot {A : ℝ} {hA : 0 ≤ A} {k μ : AgeProfile A}
    (hadm : IsLotkaSharpeAdmissible A hA k μ) :
    ∃! ζ : ℝ, lotkaSharpeCharFn A hA k μ ζ = 1 ∧ 0 < ζ := by
  have hApos := hadm.age_pos
  have hanti := lotkaSharpeCharFn_strictAnti (A := A) (hA := hA) (k := k) (μ := μ)
    hadm.nonneg_k (zero_lt_one.trans hadm.one_lt_charFn_zero)
  have hcont := lotkaSharpeCharFn_continuous A hA k μ
  have htend := lotkaSharpeCharFn_tendsto_zero_atTop hApos (k := k) (μ := μ)
    hadm.nonneg_k hadm.nonneg_mu
  obtain ⟨Z, hZ⟩ := (Metric.tendsto_atTop.mp htend) (1 / 2) (by norm_num)
  have hZpos : 0 < Z := by
    by_contra hle
    have hZ0 : Z ≤ 0 := not_lt.mp hle
    have h1 := hanti.antitone hZ0
    have h2 := abs_lt.mp (hZ Z le_rfl)
    linarith [hadm.one_lt_charFn_zero]
  have hvalZ : lotkaSharpeCharFn A hA k μ Z < 1 := by
    have h2 := abs_lt.mp (hZ Z le_rfl)
    linarith
  have hivt : (1 : ℝ) ∈ Set.Icc (lotkaSharpeCharFn A hA k μ Z) (lotkaSharpeCharFn A hA k μ 0) :=
    ⟨hvalZ.le, hadm.one_lt_charFn_zero.le⟩
  obtain ⟨ζ, hζmem, hζeq⟩ := intermediate_value_Icc' hZpos.le hcont.continuousOn hivt
  have hζpos : 0 < ζ := by
    rcases eq_or_lt_of_le hζmem.1 with rfl | hpos
    · linarith [hadm.one_lt_charFn_zero]
    · exact hpos
  refine ⟨ζ, ⟨hζeq, hζpos⟩, fun ζ' ⟨hζ'eq, _⟩ ↦ hanti.injective (hζ'eq.trans hζeq.symm)⟩

/-- The Lotka-Sharpe operator `\mathcal{G}_{\mathrm{LS}}(k, \mu)`, returning the unique positive
intrinsic growth rate `\zeta > 0` for admissible `(k, \mu) \in B` (and `0` outside `B`). -/
noncomputable def lotkaSharpeOp (A : ℝ) (hA : 0 ≤ A) (k μ : AgeProfile A) : ℝ :=
  by
    classical
    exact if h : IsLotkaSharpeAdmissible A hA k μ then
      (existsUnique_lotkaSharpeRoot h).choose
    else 0

theorem lotkaSharpeOp_spec {A : ℝ} {hA : 0 ≤ A} {k μ : AgeProfile A}
    (hadm : IsLotkaSharpeAdmissible A hA k μ) :
    lotkaSharpeCharFn A hA k μ (lotkaSharpeOp A hA k μ) = 1 ∧ 0 < lotkaSharpeOp A hA k μ := by
  classical
  have hspec := (existsUnique_lotkaSharpeRoot hadm).choose_spec.1
  have heq : lotkaSharpeOp A hA k μ = (existsUnique_lotkaSharpeRoot hadm).choose := by
    unfold lotkaSharpeOp
    split_ifs
    rfl
  simpa [heq] using hspec

theorem lotkaSharpeOp_charFn {A : ℝ} {hA : 0 ≤ A} {k μ : AgeProfile A}
    (hadm : IsLotkaSharpeAdmissible A hA k μ) :
    lotkaSharpeCharFn A hA k μ (lotkaSharpeOp A hA k μ) = 1 :=
  (lotkaSharpeOp_spec hadm).1

theorem lotkaSharpeOp_pos {A : ℝ} {hA : 0 ≤ A} {k μ : AgeProfile A}
    (hadm : IsLotkaSharpeAdmissible A hA k μ) :
    0 < lotkaSharpeOp A hA k μ :=
  (lotkaSharpeOp_spec hadm).2

theorem lotkaSharpeOp_unique {A : ℝ} {hA : 0 ≤ A} {k μ : AgeProfile A}
    (hadm : IsLotkaSharpeAdmissible A hA k μ) {ζ : ℝ}
    (hζ : lotkaSharpeCharFn A hA k μ ζ = 1) :
    ζ = lotkaSharpeOp A hA k μ := by
  have hanti := lotkaSharpeCharFn_strictAnti (A := A) (hA := hA) (k := k) (μ := μ)
    hadm.nonneg_k (zero_lt_one.trans hadm.one_lt_charFn_zero)
  exact hanti.injective (hζ.trans (lotkaSharpeOp_charFn hadm).symm)

/-- Explicit operator
`\mathcal{G}_\kappa(k, \mu, \zeta) = \int_0^A a k(a) e^{-\int_0^a (\zeta + \mu(s))\,ds}\,da`. -/
noncomputable def kappaOp (A : ℝ) (hA : 0 ≤ A) (k μ : AgeProfile A) (ζ : ℝ) : ℝ :=
  ∫ a in (0 : ℝ)..A,
    a * extendProfile hA k a * Real.exp (-∫ s in (0 : ℝ)..a, (ζ + extendProfile hA μ s))

theorem kappaOp_def (A : ℝ) (hA : 0 ≤ A) (k μ : AgeProfile A) (ζ : ℝ) :
    kappaOp A hA k μ ζ =
      ∫ a in (0 : ℝ)..A,
        a * extendProfile hA k a *
          Real.exp (-∫ s in (0 : ℝ)..a, (ζ + extendProfile hA μ s)) := rfl

/-- Explicit operator
`\mathcal{G}_\gamma(g, \zeta, \mu) = \int_0^A g(a) e^{-\int_0^a (\zeta + \mu(s))\,ds}\,da`. -/
noncomputable def gammaOp (A : ℝ) (hA : 0 ≤ A) (g : AgeProfile A) (ζ : ℝ)
    (μ : AgeProfile A) : ℝ :=
  ∫ a in (0 : ℝ)..A,
    extendProfile hA g a * Real.exp (-∫ s in (0 : ℝ)..a, (ζ + extendProfile hA μ s))

theorem gammaOp_def (A : ℝ) (hA : 0 ≤ A) (g : AgeProfile A) (ζ : ℝ) (μ : AgeProfile A) :
    gammaOp A hA g ζ μ =
      ∫ a in (0 : ℝ)..A,
        extendProfile hA g a *
          Real.exp (-∫ s in (0 : ℝ)..a, (ζ + extendProfile hA μ s)) := rfl

/-- Pointwise integral kernel
`\mathcal{G}_\pi(k, \mu, \zeta)(a) = \int_a^A k(s) e^{\int_s^a (\zeta + \mu(l))\,dl}\,ds`
extended continuously to `ℝ`. -/
noncomputable def piOpFun (A : ℝ) (hA : 0 ≤ A) (k μ : AgeProfile A) (ζ : ℝ) (a : ℝ) : ℝ :=
  ∫ s in a..A,
    extendProfile hA k s * Real.exp (∫ l in s..a, (ζ + extendProfile hA μ l))

theorem piOpFun_def (A : ℝ) (hA : 0 ≤ A) (k μ : AgeProfile A) (ζ : ℝ) (a : ℝ) :
    piOpFun A hA k μ ζ a =
      ∫ s in a..A,
        extendProfile hA k s * Real.exp (∫ l in s..a, (ζ + extendProfile hA μ l)) := rfl

private lemma continuous_piOpInner (A : ℝ) (hA : 0 ≤ A) (k μ : AgeProfile A) (ζ : ℝ) (a : ℝ) :
    Continuous
      (fun s ↦ extendProfile hA k s * Real.exp (∫ l in s..a, (ζ + extendProfile hA μ l))) := by
  have hint : ∀ u v, IntervalIntegrable (fun l ↦ ζ + extendProfile hA μ l) volume u v :=
    fun u v ↦ intervalIntegrable_const.add (intervalIntegrable_extendProfile hA μ u v)
  have hrew : (fun s ↦ Real.exp (∫ l in s..a, (ζ + extendProfile hA μ l))) =
      fun s ↦ Real.exp ((∫ l in (0 : ℝ)..a, (ζ + extendProfile hA μ l)) -
              (∫ l in (0 : ℝ)..s, (ζ + extendProfile hA μ l))) := by
    ext s
    have h1 : (∫ l in s..a, (ζ + extendProfile hA μ l)) =
        (∫ l in (0 : ℝ)..a, (ζ + extendProfile hA μ l)) -
        (∫ l in (0 : ℝ)..s, (ζ + extendProfile hA μ l)) := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals (hint 0 s) (hint s a)
      linarith
    rw [h1]
  refine (continuous_extendProfile hA k).mul ?_
  rw [hrew]
  exact (continuous_const.sub (intervalIntegral.continuous_primitive hint 0)).rexp

@[continuity, fun_prop]
theorem continuous_piOpFun (A : ℝ) (hA : 0 ≤ A) (k μ : AgeProfile A) (ζ : ℝ) :
    Continuous (piOpFun A hA k μ ζ) := by
  have hint : ∀ u v, IntervalIntegrable (fun l ↦ ζ + extendProfile hA μ l) volume u v :=
    fun u v ↦ intervalIntegrable_const.add (intervalIntegrable_extendProfile hA μ u v)
  let F : ℝ → ℝ := fun u ↦ ∫ l in (0 : ℝ)..u, (ζ + extendProfile hA μ l)
  have hF_cont : Continuous F := intervalIntegral.continuous_primitive hint 0
  have hrew : piOpFun A hA k μ ζ =
      fun a ↦ Real.exp (F a) * ∫ s in a..A, extendProfile hA k s * Real.exp (-F s) := by
    ext a
    rw [piOpFun_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hadj : F s + ∫ l in s..a, (ζ + extendProfile hA μ l) = F a :=
      intervalIntegral.integral_add_adjacent_intervals (hint 0 s) (hint s a)
    have hexp_eq : ∫ l in s..a, (ζ + extendProfile hA μ l) = F a - F s := by linarith
    rw [hexp_eq, sub_eq_add_neg, Real.exp_add]
    ring
  rw [hrew]
  refine hF_cont.rexp.mul ?_
  have hint2 : ∀ u v,
      IntervalIntegrable (fun s ↦ extendProfile hA k s * Real.exp (-F s)) volume u v :=
    fun u v ↦ ((continuous_extendProfile hA k).mul hF_cont.neg.rexp).intervalIntegrable u v
  have hrew2 : (fun a ↦ ∫ s in a..A, extendProfile hA k s * Real.exp (-F s)) =
      fun a ↦ (∫ s in (0 : ℝ)..A, extendProfile hA k s * Real.exp (-F s)) -
              (∫ s in (0 : ℝ)..a, extendProfile hA k s * Real.exp (-F s)) := by
    ext a
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint2 0 a) (hint2 a A)]
    ring
  rw [hrew2]
  exact continuous_const.sub (intervalIntegral.continuous_primitive hint2 0)

/-- Explicit operator `\mathcal{G}_\pi(k, \mu, \zeta) \in C^0([0, A]; \mathbb{R})`. -/
noncomputable def piOp (A : ℝ) (hA : 0 ≤ A) (k μ : AgeProfile A) (ζ : ℝ) : AgeProfile A :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun a : Set.Icc (0 : ℝ) A ↦ piOpFun A hA k μ ζ a.1,
      (continuous_piOpFun A hA k μ ζ).comp continuous_subtype_val⟩

@[simp]
theorem piOp_apply (A : ℝ) (hA : 0 ≤ A) (k μ : AgeProfile A) (ζ : ℝ) (a : Set.Icc (0 : ℝ) A) :
    piOp A hA k μ ζ a = piOpFun A hA k μ ζ a.1 := by
  exact BoundedContinuousFunction.mkOfCompact_apply _ a

/-- Adjoint pairing identity
`\langle \mathcal{G}_\pi(k, \mu, \zeta), n \rangle = \mathcal{G}_\kappa(k, \mu, \zeta)`,
where `n(a) = \exp(-\int_0^a (\zeta + \mu(s))\,ds)`. -/
theorem inner_piOp_ageDist_eq_kappaOp (A : ℝ) (hA : 0 ≤ A) (k μ : AgeProfile A) (ζ : ℝ) :
    (∫ a in (0 : ℝ)..A,
      extendProfile hA (piOp A hA k μ ζ) a *
        Real.exp (-∫ s in (0 : ℝ)..a, (ζ + extendProfile hA μ s))) =
    kappaOp A hA k μ ζ := by
  have hint : ∀ u v, IntervalIntegrable (fun l ↦ ζ + extendProfile hA μ l) volume u v :=
    fun u v ↦ intervalIntegrable_const.add (intervalIntegrable_extendProfile hA μ u v)
  let F : ℝ → ℝ := fun u ↦ ∫ l in (0 : ℝ)..u, (ζ + extendProfile hA μ l)
  let h : ℝ → ℝ := fun s ↦ extendProfile hA k s * Real.exp (-F s)
  have hh_cont : Continuous h :=
    (continuous_extendProfile hA k).mul (intervalIntegral.continuous_primitive hint 0).neg.rexp
  let v : ℝ → ℝ := fun a ↦ ∫ s in a..A, h s
  have hv_eq : ∀ a ∈ Set.Icc 0 A,
      extendProfile hA (piOp A hA k μ ζ) a * Real.exp (-F a) = v a := by
    intro a ha
    rw [extendProfile_apply_mem hA _ ha, piOp_apply, piOpFun_def,
      ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hadj : F s + ∫ l in s..a, (ζ + extendProfile hA μ l) = F a :=
      intervalIntegral.integral_add_adjacent_intervals (hint 0 s) (hint s a)
    have hexp : ∫ l in s..a, (ζ + extendProfile hA μ l) = F a - F s := by linarith
    rw [hexp, mul_assoc, ← Real.exp_add]
    have hsum : F a - F s + -F a = -F s := by ring
    rw [hsum]
  have hcongr : (∫ a in (0 : ℝ)..A,
      extendProfile hA (piOp A hA k μ ζ) a * Real.exp (-F a)) = ∫ a in (0 : ℝ)..A, v a :=
    intervalIntegral.integral_congr fun a ha ↦ by
      rw [Set.uIcc_of_le hA] at ha
      exact hv_eq a ha
  rw [hcongr, kappaOp_def]
  have hv_deriv : ∀ a ∈ Set.uIcc 0 A, HasDerivAt v (-h a) a := fun a _ ↦
    intervalIntegral.integral_hasDerivAt_left (hh_cont.intervalIntegrable a A)
      (hh_cont.stronglyMeasurableAtFilter _ _) hh_cont.continuousAt
  have hu_deriv : ∀ a ∈ Set.uIcc 0 A, HasDerivAt (fun x : ℝ ↦ x) 1 a := fun a _ ↦
    hasDerivAt_id a
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hv_deriv
    intervalIntegrable_const ((hh_cont.neg).intervalIntegrable 0 A)
  simp only [one_mul, intervalIntegral.integral_same, mul_zero, zero_mul, sub_self, v] at hibp
  have hneg : (∫ x in (0 : ℝ)..A, x * -h x) = -∫ x in (0 : ℝ)..A, x * h x := by
    simp_rw [mul_neg, intervalIntegral.integral_neg]
  rw [hneg] at hibp
  have hres : (∫ x in (0 : ℝ)..A, v x) = ∫ x in (0 : ℝ)..A, x * h x := by linarith
  simpa [h, F, mul_assoc] using hres

private lemma integral_pos_of_nonneg_of_integral_pos {A : ℝ} (hA : 0 ≤ A) {f : ℝ → ℝ}
    (hf_nonneg : ∀ a, 0 ≤ f a) (hf_pos : 0 < ∫ a in (0 : ℝ)..A, f a) :
    ∃ a₀ ∈ Set.Icc 0 A, 0 < f a₀ := by
  by_contra hnone
  push Not at hnone
  have hzero : ∫ a in (0 : ℝ)..A, f a = 0 :=
    intervalIntegral.integral_zero_ae (Eventually.of_forall fun a ha ↦ by
      rw [Set.mem_uIoc] at ha
      rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact le_antisymm (hnone a ⟨h1.le, h2⟩) (hf_nonneg a)
      · exact False.elim (not_lt_of_ge hA (h1.trans_le h2)))
  linarith

theorem gammaOp_pos {A : ℝ} (hA : 0 ≤ A) {g μ : AgeProfile A}
    (hg : ∀ a, 0 ≤ g a) (hg_int : 0 < ∫ a in (0 : ℝ)..A, extendProfile hA g a) (ζ : ℝ) :
    0 < gammaOp A hA g ζ μ := by
  obtain ⟨a₀, ha₀, hga₀⟩ :=
    integral_pos_of_nonneg_of_integral_pos hA (nonneg_extendProfile hA hg) hg_int
  have hcont : Continuous
      (fun a ↦ extendProfile hA g a * Real.exp (-∫ s in (0 : ℝ)..a, (ζ + extendProfile hA μ s))) :=
    (continuous_extendProfile hA g).mul (intervalIntegral.continuous_primitive
      (fun x y ↦ intervalIntegrable_const.add (intervalIntegrable_extendProfile hA μ x y))
      0).neg.rexp
  have hnonneg : ∀ a ∈ Set.Ioc 0 A, 0 ≤
      extendProfile hA g a * Real.exp (-∫ s in (0 : ℝ)..a, (ζ + extendProfile hA μ s)) :=
    fun a _ ↦ mul_nonneg (nonneg_extendProfile hA hg a) (Real.exp_pos _).le
  have hApos : 0 < A := by
    by_contra hle
    have hA0 : A = 0 := le_antisymm (not_lt.mp hle) hA
    simp [hA0] at hg_int
  have hval : 0 < extendProfile hA g a₀ *
      Real.exp (-∫ s in (0 : ℝ)..a₀, (ζ + extendProfile hA μ s)) :=
    mul_pos hga₀ (Real.exp_pos _)
  exact intervalIntegral.integral_pos hApos hcont.continuousOn hnonneg ⟨a₀, ha₀, hval⟩

theorem kappaOp_pos {A : ℝ} (hA : 0 ≤ A) {k μ : AgeProfile A}
    (hk : ∀ a, 0 ≤ k a) (hk_int : 0 < ∫ a in (0 : ℝ)..A, extendProfile hA k a) (ζ : ℝ) :
    0 < kappaOp A hA k μ ζ := by
  obtain ⟨a₀, ha₀, hka₀⟩ :=
    integral_pos_of_nonneg_of_integral_pos hA (nonneg_extendProfile hA hk) hk_int
  have hApos : 0 < A := by
    by_contra hle
    have hA0 : A = 0 := le_antisymm (not_lt.mp hle) hA
    simp [hA0] at hk_int
  obtain ⟨a₁, ha₁_mem, ha₁_pos, hka₁⟩ :
      ∃ a₁ ∈ Set.Icc 0 A, 0 < a₁ ∧ 0 < extendProfile hA k a₁ := by
    rcases eq_or_lt_of_le ha₀.1 with rfl | hpos
    · obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp
        (continuous_extendProfile hA k).continuousAt (extendProfile hA k 0 / 2) (by linarith)
      let a₁ := min A (δ / 2)
      refine ⟨a₁, ⟨by positivity, min_le_left _ _⟩, by positivity, ?_⟩
      have hdist : dist a₁ 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
        exact (min_le_right _ _).trans_lt (by linarith)
      linarith [(abs_lt.mp (hδ hdist)).1]
    · exact ⟨a₀, ha₀, hpos, hka₀⟩
  have hcont : Continuous
      (fun a ↦ a * extendProfile hA k a *
        Real.exp (-∫ s in (0 : ℝ)..a, (ζ + extendProfile hA μ s))) :=
    (continuous_id.mul (continuous_extendProfile hA k)).mul (intervalIntegral.continuous_primitive
      (fun x y ↦ intervalIntegrable_const.add (intervalIntegrable_extendProfile hA μ x y))
      0).neg.rexp
  have hnonneg : ∀ a ∈ Set.Ioc 0 A, 0 ≤
      a * extendProfile hA k a * Real.exp (-∫ s in (0 : ℝ)..a, (ζ + extendProfile hA μ s)) :=
    fun a ha ↦ mul_nonneg (mul_nonneg ha.1.le (nonneg_extendProfile hA hk a)) (Real.exp_pos _).le
  exact intervalIntegral.integral_pos hApos hcont.continuousOn hnonneg
    ⟨a₁, ha₁_mem, mul_pos (mul_pos ha₁_pos hka₁) (Real.exp_pos _)⟩

theorem inner_piOp_ageDist_pos {A : ℝ} (hA : 0 ≤ A) {k μ : AgeProfile A}
    (hk : ∀ a, 0 ≤ k a) (hk_int : 0 < ∫ a in (0 : ℝ)..A, extendProfile hA k a) (ζ₁ ζ₂ : ℝ) :
    0 < ∫ a in (0 : ℝ)..A,
      extendProfile hA (piOp A hA k μ ζ₁) a *
        Real.exp (-∫ s in (0 : ℝ)..a, (ζ₂ + extendProfile hA μ s)) := by
  obtain ⟨a₀, ha₀, hka₀⟩ :=
    integral_pos_of_nonneg_of_integral_pos hA (nonneg_extendProfile hA hk) hk_int
  have hApos : 0 < A := by
    by_contra hle
    have hA0 : A = 0 := le_antisymm (not_lt.mp hle) hA
    simp [hA0] at hk_int
  have hpi_nonneg : ∀ a ∈ Set.Icc 0 A, 0 ≤ extendProfile hA (piOp A hA k μ ζ₁) a := by
    intro a ha
    rw [extendProfile_apply_mem hA _ ha, piOp_apply, piOpFun_def]
    exact intervalIntegral.integral_nonneg ha.2 fun s _ ↦
      mul_nonneg (nonneg_extendProfile hA hk s) (Real.exp_pos _).le
  have hpi_pos_at_zero : 0 < extendProfile hA (piOp A hA k μ ζ₁) 0 := by
    rw [extendProfile_apply_mem hA _ ⟨le_rfl, hA⟩, piOp_apply, piOpFun_def]
    have hcont : Continuous
        (fun s ↦ extendProfile hA k s * Real.exp (∫ l in s..0, (ζ₁ + extendProfile hA μ l))) :=
      continuous_piOpInner A hA k μ ζ₁ 0
    exact intervalIntegral.integral_pos hApos hcont.continuousOn
      (fun s _ ↦ mul_nonneg (nonneg_extendProfile hA hk s) (Real.exp_pos _).le)
      ⟨a₀, ha₀, mul_pos hka₀ (Real.exp_pos _)⟩
  have hcont : Continuous
      (fun a ↦ extendProfile hA (piOp A hA k μ ζ₁) a *
        Real.exp (-∫ s in (0 : ℝ)..a, (ζ₂ + extendProfile hA μ s))) :=
    (continuous_extendProfile hA _).mul (intervalIntegral.continuous_primitive
      (fun x y ↦ intervalIntegrable_const.add (intervalIntegrable_extendProfile hA μ x y))
      0).neg.rexp
  exact intervalIntegral.integral_pos hApos hcont.continuousOn
    (fun a ha ↦ mul_nonneg (hpi_nonneg a ⟨ha.1.le, ha.2⟩) (Real.exp_pos _).le)
    ⟨0, ⟨le_rfl, hA⟩, mul_pos hpi_pos_at_zero (Real.exp_pos _)⟩

/-- Age-structured predator-prey chemostat model with continuous birth, mortality, and interaction
profiles on `[0, A]`. -/
@[ext]
structure PredatorPreyModel (A : ℝ) where
  /-- Positivity of maximum age `A > 0`. -/
  agePos : 0 < A
  /-- Prey birth rate `k_1 \in C^0([0, A]; \mathbb{R}_{\ge 0})`. -/
  k₁ : AgeProfile A
  /-- Predator birth rate `k_2 \in C^0([0, A]; \mathbb{R}_{\ge 0})`. -/
  k₂ : AgeProfile A
  /-- Prey mortality rate `\mu_1 \in C^0([0, A]; \mathbb{R}_{\ge 0})`. -/
  μ₁ : AgeProfile A
  /-- Predator mortality rate `\mu_2 \in C^0([0, A]; \mathbb{R}_{\ge 0})`. -/
  μ₂ : AgeProfile A
  /-- Predator-on-prey interaction kernel `g_1 \in C^0([0, A]; \mathbb{R}_{\ge 0})`. -/
  g₁ : AgeProfile A
  /-- Prey-supporting interaction kernel `g_2 \in C^0([0, A]; \mathbb{R}_{\ge 0})`. -/
  g₂ : AgeProfile A
  k₁_nonneg : ∀ a, 0 ≤ k₁ a
  k₂_nonneg : ∀ a, 0 ≤ k₂ a
  μ₁_nonneg : ∀ a, 0 ≤ μ₁ a
  μ₂_nonneg : ∀ a, 0 ≤ μ₂ a
  g₁_nonneg : ∀ a, 0 ≤ g₁ a
  g₂_nonneg : ∀ a, 0 ≤ g₂ a
  μ₁_int_pos : 0 < ∫ a in (0 : ℝ)..A, extendProfile agePos.le μ₁ a
  μ₂_int_pos : 0 < ∫ a in (0 : ℝ)..A, extendProfile agePos.le μ₂ a
  g₁_int_pos : 0 < ∫ a in (0 : ℝ)..A, extendProfile agePos.le g₁ a
  g₂_int_pos : 0 < ∫ a in (0 : ℝ)..A, extendProfile agePos.le g₂ a
  k₁_int_pos : 0 < ∫ a in (0 : ℝ)..A, extendProfile agePos.le k₁ a
  k₂_int_pos : 0 < ∫ a in (0 : ℝ)..A, extendProfile agePos.le k₂ a
  adm₁ : IsLotkaSharpeAdmissible A agePos.le k₁ μ₁
  adm₂ : IsLotkaSharpeAdmissible A agePos.le k₂ μ₂

namespace PredatorPreyModel

/-- Prey Lotka-Sharpe growth rate `\zeta_1 = \mathcal{G}_{\mathrm{LS}}(k_1, \mu_1)`. -/
noncomputable def ζ₁ {A : ℝ} (m : PredatorPreyModel A) : ℝ :=
  lotkaSharpeOp A m.agePos.le m.k₁ m.μ₁

/-- Predator Lotka-Sharpe growth rate `\zeta_2 = \mathcal{G}_{\mathrm{LS}}(k_2, \mu_2)`. -/
noncomputable def ζ₂ {A : ℝ} (m : PredatorPreyModel A) : ℝ :=
  lotkaSharpeOp A m.agePos.le m.k₂ m.μ₂

/-- Prey normalized steady age distribution `n_1(a)`. -/
noncomputable def n₁ {A : ℝ} (m : PredatorPreyModel A) (a : ℝ) : ℝ :=
  Real.exp (-∫ s in (0 : ℝ)..a, (m.ζ₁ + extendProfile m.agePos.le m.μ₁ s))

/-- Predator normalized steady age distribution `n_2(a)`. -/
noncomputable def n₂ {A : ℝ} (m : PredatorPreyModel A) (a : ℝ) : ℝ :=
  Real.exp (-∫ s in (0 : ℝ)..a, (m.ζ₂ + extendProfile m.agePos.le m.μ₂ s))

/-- Nominal interaction gain `\gamma_1 = \mathcal{G}_\gamma(g_1, \zeta_2, \mu_2)`. -/
noncomputable def γ₁ {A : ℝ} (m : PredatorPreyModel A) : ℝ :=
  gammaOp A m.agePos.le m.g₁ m.ζ₂ m.μ₂

/-- Nominal interaction gain `\gamma_2 = \mathcal{G}_\gamma(g_2, \zeta_1, \mu_1)`. -/
noncomputable def γ₂ {A : ℝ} (m : PredatorPreyModel A) : ℝ :=
  gammaOp A m.agePos.le m.g₂ m.ζ₁ m.μ₁

/-- Nominal mean generation time `\kappa_1 = \mathcal{G}_\kappa(k_1, \mu_1, \zeta_1)`. -/
noncomputable def κ₁ {A : ℝ} (m : PredatorPreyModel A) : ℝ :=
  kappaOp A m.agePos.le m.k₁ m.μ₁ m.ζ₁

/-- Nominal mean generation time `\kappa_2 = \mathcal{G}_\kappa(k_2, \mu_2, \zeta_2)`. -/
noncomputable def κ₂ {A : ℝ} (m : PredatorPreyModel A) : ℝ :=
  kappaOp A m.agePos.le m.k₂ m.μ₂ m.ζ₂

/-- Nominal prey adjoint weight `\pi_{0,1} = \mathcal{G}_\pi(k_1, \mu_1, \zeta_1)`. -/
noncomputable def π₀₁ {A : ℝ} (m : PredatorPreyModel A) : AgeProfile A :=
  piOp A m.agePos.le m.k₁ m.μ₁ m.ζ₁

/-- Nominal predator adjoint weight `\pi_{0,2} = \mathcal{G}_\pi(k_2, \mu_2, \zeta_2)`. -/
noncomputable def π₀₂ {A : ℝ} (m : PredatorPreyModel A) : AgeProfile A :=
  piOp A m.agePos.le m.k₂ m.μ₂ m.ζ₂

theorem ζ₁_pos {A : ℝ} (m : PredatorPreyModel A) : 0 < m.ζ₁ :=
  lotkaSharpeOp_pos m.adm₁

theorem ζ₂_pos {A : ℝ} (m : PredatorPreyModel A) : 0 < m.ζ₂ :=
  lotkaSharpeOp_pos m.adm₂

theorem γ₁_pos {A : ℝ} (m : PredatorPreyModel A) : 0 < m.γ₁ :=
  gammaOp_pos m.agePos.le m.g₁_nonneg m.g₁_int_pos m.ζ₂

theorem γ₂_pos {A : ℝ} (m : PredatorPreyModel A) : 0 < m.γ₂ :=
  gammaOp_pos m.agePos.le m.g₂_nonneg m.g₂_int_pos m.ζ₁

theorem κ₁_pos {A : ℝ} (m : PredatorPreyModel A) : 0 < m.κ₁ :=
  kappaOp_pos m.agePos.le m.k₁_nonneg m.k₁_int_pos m.ζ₁

theorem κ₂_pos {A : ℝ} (m : PredatorPreyModel A) : 0 < m.κ₂ :=
  kappaOp_pos m.agePos.le m.k₂_nonneg m.k₂_int_pos m.ζ₂

theorem inner_π₀₁_n₁ {A : ℝ} (m : PredatorPreyModel A) :
    (∫ a in (0 : ℝ)..A, extendProfile m.agePos.le m.π₀₁ a * m.n₁ a) = m.κ₁ :=
  inner_piOp_ageDist_eq_kappaOp A m.agePos.le m.k₁ m.μ₁ m.ζ₁

theorem inner_π₀₂_n₂ {A : ℝ} (m : PredatorPreyModel A) :
    (∫ a in (0 : ℝ)..A, extendProfile m.agePos.le m.π₀₂ a * m.n₂ a) = m.κ₂ :=
  inner_piOp_ageDist_eq_kappaOp A m.agePos.le m.k₂ m.μ₂ m.ζ₂

end PredatorPreyModel

/-- Steady-state equilibrium condition for the age-structured predator-prey PDE system with
`\partial_t x_i = 0` and constant dilution `uStar`. -/
def IsPredatorPreyEquilibrium {A : ℝ} (m : PredatorPreyModel A)
    (x₁Star x₂Star : ℝ → ℝ) (uStar : ℝ) : Prop :=
  (∀ a ∈ Set.Icc 0 A, 0 < x₁Star a ∧ 0 < x₂Star a) ∧
  ContinuousOn x₁Star (Set.Icc 0 A) ∧ ContinuousOn x₂Star (Set.Icc 0 A) ∧
  (∀ a ∈ Set.Icc 0 A, HasDerivWithinAt x₁Star
    (-x₁Star a * (extendProfile m.agePos.le m.μ₁ a + uStar +
      ∫ α in (0 : ℝ)..A, extendProfile m.agePos.le m.g₁ α * x₂Star α))
    (Set.Icc 0 A) a) ∧
  (∀ a ∈ Set.Icc 0 A, HasDerivWithinAt x₂Star
    (-x₂Star a * (extendProfile m.agePos.le m.μ₂ a + uStar +
      (∫ α in (0 : ℝ)..A, extendProfile m.agePos.le m.g₂ α * x₁Star α)⁻¹))
    (Set.Icc 0 A) a) ∧
  x₁Star 0 = (∫ a in (0 : ℝ)..A, extendProfile m.agePos.le m.k₁ a * x₁Star a) ∧
  x₂Star 0 = (∫ a in (0 : ℝ)..A, extendProfile m.agePos.le m.k₂ a * x₂Star a)

private lemma steady_ode_solution {A : ℝ} {x μ : ℝ → ℝ}
    (hx_cont : ContinuousOn x (Set.Icc 0 A)) (hμ_cont : Continuous μ) (ζ : ℝ)
    (hode : ∀ a ∈ Set.Icc 0 A, HasDerivWithinAt x (-x a * (μ a + ζ)) (Set.Icc 0 A) a) :
    ∀ a ∈ Set.Icc 0 A, x a = x 0 * Real.exp (-∫ s in (0 : ℝ)..a, (ζ + μ s)) := by
  let F : ℝ → ℝ := fun a ↦ ∫ s in (0 : ℝ)..a, (ζ + μ s)
  have hF_deriv : ∀ a, HasDerivAt F (ζ + μ a) a := fun a ↦
    intervalIntegral.integral_hasDerivAt_right
      ((continuous_const.add hμ_cont).intervalIntegrable 0 a)
      ((continuous_const.add hμ_cont).stronglyMeasurableAtFilter _ _)
      (continuous_const.add hμ_cont).continuousAt
  let w : ℝ → ℝ := fun a ↦ x a * Real.exp (F a)
  have hw_deriv : ∀ a ∈ Set.Ico 0 A, HasDerivWithinAt w 0 (Set.Ici a) a := by
    intro a ha
    have haIcc : a ∈ Set.Icc 0 A := ⟨ha.1, ha.2.le⟩
    have hnhds_Ici : Set.Icc a A ∈ 𝓝[Set.Ici a] a :=
      mem_of_superset (inter_mem_nhdsWithin (Set.Ici a) (Iio_mem_nhds ha.2))
        fun _ hs ↦ ⟨hs.1, hs.2.le⟩
    have hx_d : HasDerivWithinAt x (-x a * (μ a + ζ)) (Set.Ici a) a := by
      have hmono : HasDerivWithinAt x (-x a * (μ a + ζ)) (Set.Icc a A) a :=
        (hode a haIcc).mono fun y (hy : y ∈ Set.Icc a A) ↦ ⟨ha.1.trans hy.1, hy.2⟩
      exact hmono.mono_of_mem_nhdsWithin hnhds_Ici
    have hexp_d : HasDerivWithinAt (fun t ↦ Real.exp (F t))
        (Real.exp (F a) * (ζ + μ a)) (Set.Ici a) a :=
      (hF_deriv a).exp.hasDerivWithinAt
    have hprod := hx_d.mul hexp_d
    have hzero : (-x a * (μ a + ζ)) * Real.exp (F a) +
        x a * (Real.exp (F a) * (ζ + μ a)) = 0 := by ring
    rwa [hzero] at hprod
  have hw_cont : ContinuousOn w (Set.Icc 0 A) :=
    hx_cont.mul (intervalIntegral.continuous_primitive
      (fun u v ↦ (continuous_const.add hμ_cont).intervalIntegrable u v) 0).rexp.continuousOn
  intro a ha
  have hconst := constant_of_has_deriv_right_zero hw_cont hw_deriv a ha
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  simp only [w, hF0, Real.exp_zero, mul_one] at hconst
  calc x a = (x a * Real.exp (F a)) * Real.exp (-F a) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = x 0 * Real.exp (-F a) := by rw [hconst]

/-- Complete characterization and existence of positive steady-state equilibria `(x_1^*, x_2^*,
u^*)` of the age-structured predator-prey system: every positive steady state has exponential age
distributions `x_i^*(a) = x_i^*(0) n_i(a)` with `u^* > 0` iff `x_1^*(0) > (\zeta_2 \gamma_2)^{-1}`
and `u^* < \min\{\zeta_1, \zeta_2\}`, and conversely every newborn prey density
`x_1^*(0) > (\zeta_2 \gamma_2)^{-1}` satisfying `\zeta_1 - \zeta_2 + (x_1^*(0)\gamma_2)^{-1} > 0`
determines a unique positive steady state. -/
theorem predatorPreyEquilibrium_characterization {A : ℝ} (m : PredatorPreyModel A) :
    (∀ x₁Star x₂Star : ℝ → ℝ, ∀ uStar : ℝ,
      IsPredatorPreyEquilibrium m x₁Star x₂Star uStar →
      let lam₁ := ∫ a in (0 : ℝ)..A, extendProfile m.agePos.le m.g₂ a * x₁Star a
      let lam₂ := ∫ a in (0 : ℝ)..A, extendProfile m.agePos.le m.g₁ a * x₂Star a
      (∀ a ∈ Set.Icc 0 A, x₁Star a = x₁Star 0 * m.n₁ a ∧ x₂Star a = x₂Star 0 * m.n₂ a) ∧
      lam₁ = x₁Star 0 * m.γ₂ ∧
      lam₂ = x₂Star 0 * m.γ₁ ∧
      uStar = m.ζ₁ - lam₂ ∧
      uStar = m.ζ₂ - lam₁⁻¹ ∧
      x₁Star 0 = ((m.ζ₂ - uStar) * m.γ₂)⁻¹ ∧
      x₂Star 0 = (m.ζ₁ - uStar) / m.γ₁ ∧
      x₂Star 0 = m.γ₁⁻¹ * (m.ζ₁ - m.ζ₂ + (x₁Star 0 * m.γ₂)⁻¹) ∧
      uStar < min m.ζ₁ m.ζ₂ ∧
      (0 < uStar ↔ (m.ζ₂ * m.γ₂)⁻¹ < x₁Star 0)) ∧
    (∀ x₁Zero : ℝ, (m.ζ₂ * m.γ₂)⁻¹ < x₁Zero →
      0 < m.ζ₁ - m.ζ₂ + (x₁Zero * m.γ₂)⁻¹ →
      let uStar := m.ζ₂ - (x₁Zero * m.γ₂)⁻¹
      let x₂Zero := m.γ₁⁻¹ * (m.ζ₁ - m.ζ₂ + (x₁Zero * m.γ₂)⁻¹)
      IsPredatorPreyEquilibrium m (fun a ↦ x₁Zero * m.n₁ a) (fun a ↦ x₂Zero * m.n₂ a) uStar ∧
      uStar ∈ Set.Ioo 0 (min m.ζ₁ m.ζ₂)) := by
  have hA := m.agePos
  have hγ₁ := m.γ₁_pos
  have hγ₂ := m.γ₂_pos
  have hζ₁ := m.ζ₁_pos
  have hζ₂ := m.ζ₂_pos
  refine ⟨?_, ?_⟩
  · intro x₁Star x₂Star uStar heq
    rcases heq with ⟨hpos, hx₁_cont, hx₂_cont, hode₁, hode₂, hbc₁, hbc₂⟩
    dsimp only
    set lam₁ := ∫ a in (0 : ℝ)..A, extendProfile hA.le m.g₂ a * x₁Star a
    set lam₂ := ∫ a in (0 : ℝ)..A, extendProfile hA.le m.g₁ a * x₂Star a
    have hx₁_prof : ∀ a ∈ Set.Icc 0 A,
        x₁Star a = x₁Star 0 *
          Real.exp (-∫ s in (0 : ℝ)..a, ((uStar + lam₂) + extendProfile hA.le m.μ₁ s)) :=
      steady_ode_solution hx₁_cont (continuous_extendProfile hA.le m.μ₁) (uStar + lam₂)
        fun a ha ↦ by
          convert hode₁ a ha using 2
          ring
    have hx₂_prof : ∀ a ∈ Set.Icc 0 A,
        x₂Star a = x₂Star 0 *
          Real.exp (-∫ s in (0 : ℝ)..a, ((uStar + lam₁⁻¹) + extendProfile hA.le m.μ₂ s)) :=
      steady_ode_solution hx₂_cont (continuous_extendProfile hA.le m.μ₂) (uStar + lam₁⁻¹)
        fun a ha ↦ by
          convert hode₂ a ha using 2
          ring
    have hx₁0_pos : 0 < x₁Star 0 := (hpos 0 ⟨le_rfl, hA.le⟩).1
    have hx₂0_pos : 0 < x₂Star 0 := (hpos 0 ⟨le_rfl, hA.le⟩).2
    have hchar₁ : lotkaSharpeCharFn A hA.le m.k₁ m.μ₁ (uStar + lam₂) = 1 := by
      have h1 : x₁Star 0 = x₁Star 0 * lotkaSharpeCharFn A hA.le m.k₁ m.μ₁ (uStar + lam₂) := by
        calc x₁Star 0 = ∫ a in (0 : ℝ)..A, extendProfile hA.le m.k₁ a * x₁Star a := hbc₁
          _ = ∫ a in (0 : ℝ)..A, x₁Star 0 *
                (extendProfile hA.le m.k₁ a *
                  Real.exp (-(uStar + lam₂) * a -
                    ∫ s in (0 : ℝ)..a, extendProfile hA.le m.μ₁ s)) := by
              refine intervalIntegral.integral_congr fun a ha ↦ ?_
              rw [Set.uIcc_of_le hA.le] at ha
              rw [hx₁_prof a ha]
              have hint : ∫ s in (0 : ℝ)..a, ((uStar + lam₂) + extendProfile hA.le m.μ₁ s) =
                  (uStar + lam₂) * a + ∫ s in (0 : ℝ)..a, extendProfile hA.le m.μ₁ s := by
                rw [intervalIntegral.integral_add intervalIntegrable_const
                  (intervalIntegrable_extendProfile hA.le m.μ₁ 0 a),
                  intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
              rw [hint]
              ring_nf
          _ = x₁Star 0 * lotkaSharpeCharFn A hA.le m.k₁ m.μ₁ (uStar + lam₂) :=
              intervalIntegral.integral_const_mul _ _
      exact mul_left_cancel₀ hx₁0_pos.ne' (by linarith)
    have hchar₂ : lotkaSharpeCharFn A hA.le m.k₂ m.μ₂ (uStar + lam₁⁻¹) = 1 := by
      have h1 : x₂Star 0 = x₂Star 0 * lotkaSharpeCharFn A hA.le m.k₂ m.μ₂ (uStar + lam₁⁻¹) := by
        calc x₂Star 0 = ∫ a in (0 : ℝ)..A, extendProfile hA.le m.k₂ a * x₂Star a := hbc₂
          _ = ∫ a in (0 : ℝ)..A, x₂Star 0 *
                (extendProfile hA.le m.k₂ a *
                  Real.exp (-(uStar + lam₁⁻¹) * a -
                    ∫ s in (0 : ℝ)..a, extendProfile hA.le m.μ₂ s)) := by
              refine intervalIntegral.integral_congr fun a ha ↦ ?_
              rw [Set.uIcc_of_le hA.le] at ha
              rw [hx₂_prof a ha]
              have hint : ∫ s in (0 : ℝ)..a, ((uStar + lam₁⁻¹) + extendProfile hA.le m.μ₂ s) =
                  (uStar + lam₁⁻¹) * a + ∫ s in (0 : ℝ)..a, extendProfile hA.le m.μ₂ s := by
                rw [intervalIntegral.integral_add intervalIntegrable_const
                  (intervalIntegrable_extendProfile hA.le m.μ₂ 0 a),
                  intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
              rw [hint]
              ring_nf
          _ = x₂Star 0 * lotkaSharpeCharFn A hA.le m.k₂ m.μ₂ (uStar + lam₁⁻¹) :=
              intervalIntegral.integral_const_mul _ _
      exact mul_left_cancel₀ hx₂0_pos.ne' (by linarith)
    have hζ₁_eq : uStar + lam₂ = m.ζ₁ := lotkaSharpeOp_unique m.adm₁ hchar₁
    have hζ₂_eq : uStar + lam₁⁻¹ = m.ζ₂ := lotkaSharpeOp_unique m.adm₂ hchar₂
    have hprof : ∀ a ∈ Set.Icc 0 A, x₁Star a = x₁Star 0 * m.n₁ a ∧ x₂Star a = x₂Star 0 * m.n₂ a :=
      fun a ha ↦ ⟨by simpa [PredatorPreyModel.n₁, hζ₁_eq] using hx₁_prof a ha,
                  by simpa [PredatorPreyModel.n₂, hζ₂_eq] using hx₂_prof a ha⟩
    have hlam₁_eq : lam₁ = x₁Star 0 * m.γ₂ := by
      calc lam₁ = ∫ a in (0 : ℝ)..A, extendProfile hA.le m.g₂ a * (x₁Star 0 * m.n₁ a) :=
            intervalIntegral.integral_congr fun a ha ↦ by
              rw [Set.uIcc_of_le hA.le] at ha
              rw [(hprof a ha).1]
        _ = ∫ a in (0 : ℝ)..A, x₁Star 0 * (extendProfile hA.le m.g₂ a * m.n₁ a) :=
            intervalIntegral.integral_congr fun a _ ↦ by ring
        _ = x₁Star 0 * m.γ₂ := intervalIntegral.integral_const_mul _ _
    have hlam₂_eq : lam₂ = x₂Star 0 * m.γ₁ := by
      calc lam₂ = ∫ a in (0 : ℝ)..A, extendProfile hA.le m.g₁ a * (x₂Star 0 * m.n₂ a) :=
            intervalIntegral.integral_congr fun a ha ↦ by
              rw [Set.uIcc_of_le hA.le] at ha
              rw [(hprof a ha).2]
        _ = ∫ a in (0 : ℝ)..A, x₂Star 0 * (extendProfile hA.le m.g₁ a * m.n₂ a) :=
            intervalIntegral.integral_congr fun a _ ↦ by ring
        _ = x₂Star 0 * m.γ₁ := intervalIntegral.integral_const_mul _ _
    have hu₁ : uStar = m.ζ₁ - lam₂ := by linarith
    have hu₂ : uStar = m.ζ₂ - lam₁⁻¹ := by linarith
    have hx₁_formula : x₁Star 0 = ((m.ζ₂ - uStar) * m.γ₂)⁻¹ := by
      have hsub : m.ζ₂ - uStar = (x₁Star 0 * m.γ₂)⁻¹ := by rw [hu₂, hlam₁_eq]; ring
      rw [hsub]
      field_simp [hx₁0_pos.ne', hγ₂.ne']
    have hx₂_formula₁ : x₂Star 0 = (m.ζ₁ - uStar) / m.γ₁ := by
      have hsub : m.ζ₁ - uStar = x₂Star 0 * m.γ₁ := by linarith
      field_simp [hγ₁.ne']
      linarith
    have hx₂_formula₂ : x₂Star 0 = m.γ₁⁻¹ * (m.ζ₁ - m.ζ₂ + (x₁Star 0 * m.γ₂)⁻¹) := by
      rw [hx₂_formula₁, hu₂, hlam₁_eq]
      field_simp [hγ₁.ne']
      ring
    have hu_lt : uStar < min m.ζ₁ m.ζ₂ := by
      refine lt_min ?_ ?_
      · have : 0 < lam₂ := hlam₂_eq ▸ mul_pos hx₂0_pos hγ₁
        linarith
      · have : 0 < lam₁⁻¹ := inv_pos.mpr (hlam₁_eq ▸ mul_pos hx₁0_pos hγ₂)
        linarith
    have hu_pos_iff : 0 < uStar ↔ (m.ζ₂ * m.γ₂)⁻¹ < x₁Star 0 := by
      rw [hu₂, hlam₁_eq, sub_pos]
      have hprod_pos : 0 < x₁Star 0 * m.γ₂ := mul_pos hx₁0_pos hγ₂
      have hbase_pos : 0 < m.ζ₂ * m.γ₂ := mul_pos hζ₂ hγ₂
      constructor
      · intro hlt
        have h1 : 1 < m.ζ₂ * (x₁Star 0 * m.γ₂) := (inv_lt_iff_one_lt_mul₀ hprod_pos).mp hlt
        rw [inv_lt_iff_one_lt_mul₀ hbase_pos]
        linarith
      · intro hlt
        have h1 : 1 < x₁Star 0 * (m.ζ₂ * m.γ₂) := (inv_lt_iff_one_lt_mul₀ hbase_pos).mp hlt
        rw [inv_lt_iff_one_lt_mul₀ hprod_pos]
        linarith
    exact ⟨hprof, hlam₁_eq, hlam₂_eq, hu₁, hu₂, hx₁_formula, hx₂_formula₁, hx₂_formula₂, hu_lt,
      hu_pos_iff⟩
  · intro x₁Zero hx₁Zero hx₂Expr
    dsimp only
    set uStar := m.ζ₂ - (x₁Zero * m.γ₂)⁻¹
    set x₂Zero := m.γ₁⁻¹ * (m.ζ₁ - m.ζ₂ + (x₁Zero * m.γ₂)⁻¹)
    have hx₁Zero_pos : 0 < x₁Zero := lt_trans (inv_pos.mpr (mul_pos hζ₂ hγ₂)) hx₁Zero
    have hx₂Zero_pos : 0 < x₂Zero := mul_pos (inv_pos.mpr hγ₁) hx₂Expr
    have hn₁_cont : Continuous m.n₁ :=
      (intervalIntegral.continuous_primitive
        (fun a b ↦ intervalIntegrable_const.add (intervalIntegrable_extendProfile hA.le m.μ₁ a b))
        0).neg.rexp
    have hn₂_cont : Continuous m.n₂ :=
      (intervalIntegral.continuous_primitive
        (fun a b ↦ intervalIntegrable_const.add (intervalIntegrable_extendProfile hA.le m.μ₂ a b))
        0).neg.rexp
    have hlam₁ : (∫ a in (0 : ℝ)..A, extendProfile hA.le m.g₂ a * (x₁Zero * m.n₁ a)) =
        x₁Zero * m.γ₂ := by
      calc (∫ a in (0 : ℝ)..A, extendProfile hA.le m.g₂ a * (x₁Zero * m.n₁ a))
          = ∫ a in (0 : ℝ)..A, x₁Zero * (extendProfile hA.le m.g₂ a * m.n₁ a) :=
            intervalIntegral.integral_congr fun a _ ↦ by ring
        _ = x₁Zero * m.γ₂ := intervalIntegral.integral_const_mul _ _
    have hlam₂ : (∫ a in (0 : ℝ)..A, extendProfile hA.le m.g₁ a * (x₂Zero * m.n₂ a)) =
        x₂Zero * m.γ₁ := by
      calc (∫ a in (0 : ℝ)..A, extendProfile hA.le m.g₁ a * (x₂Zero * m.n₂ a))
          = ∫ a in (0 : ℝ)..A, x₂Zero * (extendProfile hA.le m.g₁ a * m.n₂ a) :=
            intervalIntegral.integral_congr fun a _ ↦ by ring
        _ = x₂Zero * m.γ₁ := intervalIntegral.integral_const_mul _ _
    have hF₁_deriv : ∀ a, HasDerivAt
        (fun t ↦ ∫ s in (0 : ℝ)..t, (m.ζ₁ + extendProfile hA.le m.μ₁ s))
        (m.ζ₁ + extendProfile hA.le m.μ₁ a) a := fun a ↦
      intervalIntegral.integral_hasDerivAt_right
        ((continuous_const.add (continuous_extendProfile hA.le m.μ₁)).intervalIntegrable 0 a)
        ((continuous_const.add (continuous_extendProfile hA.le m.μ₁)).stronglyMeasurableAtFilter
          _ _)
        (continuous_const.add (continuous_extendProfile hA.le m.μ₁)).continuousAt
    have hF₂_deriv : ∀ a, HasDerivAt
        (fun t ↦ ∫ s in (0 : ℝ)..t, (m.ζ₂ + extendProfile hA.le m.μ₂ s))
        (m.ζ₂ + extendProfile hA.le m.μ₂ a) a := fun a ↦
      intervalIntegral.integral_hasDerivAt_right
        ((continuous_const.add (continuous_extendProfile hA.le m.μ₂)).intervalIntegrable 0 a)
        ((continuous_const.add (continuous_extendProfile hA.le m.μ₂)).stronglyMeasurableAtFilter
          _ _)
        (continuous_const.add (continuous_extendProfile hA.le m.μ₂)).continuousAt
    refine ⟨⟨fun a _ ↦ ⟨mul_pos hx₁Zero_pos (Real.exp_pos _),
        mul_pos hx₂Zero_pos (Real.exp_pos _)⟩,
      (continuous_const.mul hn₁_cont).continuousOn,
      (continuous_const.mul hn₂_cont).continuousOn,
      fun a _ ↦ ?_, fun a _ ↦ ?_, ?_, ?_⟩, ?_⟩
    · rw [hlam₂]
      have hd := (hasDerivAt_const a x₁Zero).mul (hF₁_deriv a).neg.exp
      have hx₂g : x₂Zero * m.γ₁ = m.ζ₁ - m.ζ₂ + (x₁Zero * m.γ₂)⁻¹ := by
        dsimp [x₂Zero]
        rw [mul_comm, mul_inv_cancel_left₀ hγ₁.ne']
      have hderiv_eq : (0 : ℝ) * Real.exp
            (-∫ s in (0 : ℝ)..a, (m.ζ₁ + extendProfile hA.le m.μ₁ s)) +
          x₁Zero * (Real.exp (-∫ s in (0 : ℝ)..a, (m.ζ₁ + extendProfile hA.le m.μ₁ s)) *
            -(m.ζ₁ + extendProfile hA.le m.μ₁ a)) =
          -(x₁Zero * m.n₁ a) * (extendProfile hA.le m.μ₁ a + uStar + x₂Zero * m.γ₁) := by
        dsimp [PredatorPreyModel.n₁, uStar]
        rw [hx₂g]
        ring
      change HasDerivWithinAt (fun a ↦ x₁Zero * m.n₁ a)
        (-(x₁Zero * m.n₁ a) * (extendProfile hA.le m.μ₁ a + uStar + x₂Zero * m.γ₁))
        (Set.Icc 0 A) a
      rw [← hderiv_eq]
      exact hd.hasDerivWithinAt
    · rw [hlam₁]
      have hd := (hasDerivAt_const a x₂Zero).mul (hF₂_deriv a).neg.exp
      have hderiv_eq : (0 : ℝ) * Real.exp
            (-∫ s in (0 : ℝ)..a, (m.ζ₂ + extendProfile hA.le m.μ₂ s)) +
          x₂Zero * (Real.exp (-∫ s in (0 : ℝ)..a, (m.ζ₂ + extendProfile hA.le m.μ₂ s)) *
            -(m.ζ₂ + extendProfile hA.le m.μ₂ a)) =
          -(x₂Zero * m.n₂ a) * (extendProfile hA.le m.μ₂ a + uStar + (x₁Zero * m.γ₂)⁻¹) := by
        dsimp [PredatorPreyModel.n₂, uStar]
        ring
      change HasDerivWithinAt (fun a ↦ x₂Zero * m.n₂ a)
        (-(x₂Zero * m.n₂ a) * (extendProfile hA.le m.μ₂ a + uStar + (x₁Zero * m.γ₂)⁻¹))
        (Set.Icc 0 A) a
      rw [← hderiv_eq]
      exact hd.hasDerivWithinAt
    · have hn₁0 : m.n₁ 0 = 1 := by simp [PredatorPreyModel.n₁]
      change x₁Zero * m.n₁ 0 = ∫ a in (0 : ℝ)..A, extendProfile hA.le m.k₁ a * (x₁Zero * m.n₁ a)
      rw [hn₁0, mul_one]
      have hchar : lotkaSharpeCharFn A hA.le m.k₁ m.μ₁ m.ζ₁ = 1 := lotkaSharpeOp_charFn m.adm₁
      calc x₁Zero = x₁Zero * 1 := (mul_one x₁Zero).symm
        _ = x₁Zero * lotkaSharpeCharFn A hA.le m.k₁ m.μ₁ m.ζ₁ := by rw [hchar]
        _ = ∫ a in (0 : ℝ)..A, x₁Zero *
              (extendProfile hA.le m.k₁ a *
                Real.exp (-m.ζ₁ * a - ∫ s in (0 : ℝ)..a, extendProfile hA.le m.μ₁ s)) :=
            (intervalIntegral.integral_const_mul _ _).symm
        _ = ∫ a in (0 : ℝ)..A, extendProfile hA.le m.k₁ a * (x₁Zero * m.n₁ a) := by
            refine intervalIntegral.integral_congr fun a _ ↦ ?_
            have hint : ∫ s in (0 : ℝ)..a, (m.ζ₁ + extendProfile hA.le m.μ₁ s) =
                m.ζ₁ * a + ∫ s in (0 : ℝ)..a, extendProfile hA.le m.μ₁ s := by
              rw [intervalIntegral.integral_add intervalIntegrable_const
                (intervalIntegrable_extendProfile hA.le m.μ₁ 0 a),
                intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
            dsimp [PredatorPreyModel.n₁]
            rw [hint]
            ring_nf
    · have hn₂0 : m.n₂ 0 = 1 := by simp [PredatorPreyModel.n₂]
      change x₂Zero * m.n₂ 0 = ∫ a in (0 : ℝ)..A, extendProfile hA.le m.k₂ a * (x₂Zero * m.n₂ a)
      rw [hn₂0, mul_one]
      have hchar : lotkaSharpeCharFn A hA.le m.k₂ m.μ₂ m.ζ₂ = 1 := lotkaSharpeOp_charFn m.adm₂
      calc x₂Zero = x₂Zero * 1 := (mul_one x₂Zero).symm
        _ = x₂Zero * lotkaSharpeCharFn A hA.le m.k₂ m.μ₂ m.ζ₂ := by rw [hchar]
        _ = ∫ a in (0 : ℝ)..A, x₂Zero *
              (extendProfile hA.le m.k₂ a *
                Real.exp (-m.ζ₂ * a - ∫ s in (0 : ℝ)..a, extendProfile hA.le m.μ₂ s)) :=
            (intervalIntegral.integral_const_mul _ _).symm
        _ = ∫ a in (0 : ℝ)..A, extendProfile hA.le m.k₂ a * (x₂Zero * m.n₂ a) := by
            refine intervalIntegral.integral_congr fun a _ ↦ ?_
            have hint : ∫ s in (0 : ℝ)..a, (m.ζ₂ + extendProfile hA.le m.μ₂ s) =
                m.ζ₂ * a + ∫ s in (0 : ℝ)..a, extendProfile hA.le m.μ₂ s := by
              rw [intervalIntegral.integral_add intervalIntegrable_const
                (intervalIntegrable_extendProfile hA.le m.μ₂ 0 a),
                intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
            dsimp [PredatorPreyModel.n₂]
            rw [hint]
            ring_nf
    · refine ⟨?_, lt_min ?_ ?_⟩
      · have hbase : 0 < m.ζ₂ * m.γ₂ := mul_pos hζ₂ hγ₂
        have h1 : 1 < x₁Zero * (m.ζ₂ * m.γ₂) := (inv_lt_iff_one_lt_mul₀ hbase).mp hx₁Zero
        have h2 : (x₁Zero * m.γ₂)⁻¹ < m.ζ₂ :=
          (inv_lt_iff_one_lt_mul₀ (mul_pos hx₁Zero_pos hγ₂)).mpr (by linarith)
        dsimp [uStar]
        linarith
      · dsimp [uStar]
        linarith
      · have hpos : 0 < (x₁Zero * m.γ₂)⁻¹ := inv_pos.mpr (mul_pos hx₁Zero_pos hγ₂)
        dsimp [uStar]
        linarith

end Papers.arxiv_2604_03892

end
