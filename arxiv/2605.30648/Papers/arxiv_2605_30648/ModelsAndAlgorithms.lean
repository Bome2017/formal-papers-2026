module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sharan Vaswani, Yifan Sun, Reza Babanezhad,
   "Convergence of Steepest Descent and Adam under Non-Uniform Smoothness", arXiv:2605.30648
   (v1), https://arxiv.org/abs/2605.30648. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_30648.Defs
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp

/-!
# Optimization Algorithms and Machine Learning Objective Definitions

Optimization update rules, trajectories, and machine-learning objective functions for
`arXiv:2605.30648v1`: *Convergence of Steepest Descent and Adam under Non-Uniform Smoothness*
by Sharan Vaswani, Yifan Sun, and Reza Babanezhad.

## Main declarations

- **Steepest descent & line search**: `IsNSDDirection`, `IsNSDStep`, `IsNSDTrajectory`, `signReal`,
  `signVec`, `signGDStep`, `normGDStep`, `IsSignCDStep`, `IsArmijoCondition`,
  `IsArmijoScaledCondition`, `IsArmijoSDStep`.
- **Adaptive coordinate algorithms**: `rmsSecondMoment`, `rmsDir`, `IsRMSTrajectory`,
  `adamFirstMoment`, `adamFirstMomentZero`, `adamSecondMoment`, `adamDir`, `adamDirZero`,
  `IsAdamTrajectory`, `IsAdamZeroTrajectory`.
- **Scalar momentum lower-bound framework**: `scalarLogisticLoss`, `scalarMomentum`,
  `IsEffectiveMomentumTrajectory`.
- **Benchmark ML objectives**: `binaryMargin`, `expLoss`, `logisticLoss`, `banditLoss`,
  `blockRow`, `twoLayerNet`, `twoLayerLoss`, `multiclassLoss`, `multiclassMargin`,
  `multiclassMinMarginRaw`, `logisticLink`, `glmLoss`, `glmUpsilon`.

## Source correspondence

- `Sections/Problem.tex` (`\label{prop:exponential}`, `\label{prop:logistic}`,
  `\label{prop:bandits}`, `\label{prop:nn}`).
- `Sections/SD.tex` (`\label{eq:sd-update}`), `Sections/RMS-Adam.tex`
  (`\label{eq:rmsprop-update-coordinate}`, `\label{eq:adam-update-coordinate}`).
- `Sections/LB.tex` (`\label{thm:slow}`), `Appendix/Examples.tex` (`\label{prop:multiclass}`,
  `\label{prop:glm}`), `Appendix/LS.tex` (`\label{eq:sdls}`, `\label{eq:sd-armijo}`).
-/

public section

namespace Papers.arxiv_2605_30648

open scoped ENNReal NNReal RealInnerProductSpace BigOperators
open Set Finset

/-! ### Steepest-descent algorithms and Armijo line search (`Sections/SD.tex`, `Appendix/LS.tex`) -/

section SteepestDescentAlgorithms

variable {ι : Type*} [Fintype ι]

/-- `d` is a normalized steepest-descent direction for vector `g` in the `ℓ_p` unit ball:
`d ∈ argmax_{‖u‖_p ≤ 1} ⟪u, g⟫`. -/
def IsNSDDirection (p : ℝ≥0∞) (g d : EuclideanSpace ℝ ι) : Prop :=
  lpNorm p d ≤ 1 ∧ ∀ u : EuclideanSpace ℝ ι, lpNorm p u ≤ 1 → ⟪u, g⟫ ≤ ⟪d, g⟫

@[simp]
theorem isNSDDirection_iff {p : ℝ≥0∞} {g d : EuclideanSpace ℝ ι} :
    IsNSDDirection p g d ↔
      lpNorm p d ≤ 1 ∧ ∀ u : EuclideanSpace ℝ ι, lpNorm p u ≤ 1 → ⟪u, g⟫ ≤ ⟪d, g⟫ := by rfl

/-- For Hölder conjugates `(p, q)`, any NSD direction `d` for `g` achieves `⟪d, g⟫ = ‖g‖_q`. -/
theorem IsNSDDirection.inner_eq_lpNorm {p q : ℝ≥0∞} (hpq : p.HolderConjugate q)
    {g d : EuclideanSpace ℝ ι} (hd : IsNSDDirection p g d) :
    ⟪d, g⟫ = lpNorm q g := by
  apply le_antisymm
  · exact (inner_le_lpNorm_mul_lpNorm hpq d g).trans
      (mul_le_of_le_one_left (lpNorm_nonneg (ENNReal.HolderConjugate.one_le q p) g) hd.1)
  · obtain ⟨u, hu, hug⟩ := exists_unit_lpNorm_inner_eq hpq g
    exact hug ▸ hd.2 u hu

/-- Single Normalized Steepest Descent (`NSD`, `eq:sd-update`) step `θ' = θ - η d` with
`d ∈ argmax_{‖u‖_p ≤ 1} ⟪u, ∇ f(θ)⟫`. -/
def IsNSDStep (p : ℝ≥0∞) (f : EuclideanSpace ℝ ι → ℝ) (η : ℝ)
    (θ θ' : EuclideanSpace ℝ ι) : Prop :=
  ∃ d : EuclideanSpace ℝ ι, IsNSDDirection p (gradient f θ) d ∧ θ' = θ - η • d

@[simp]
theorem isNSDStep_iff {p : ℝ≥0∞} {f : EuclideanSpace ℝ ι → ℝ} {η : ℝ}
    {θ θ' : EuclideanSpace ℝ ι} :
    IsNSDStep p f η θ θ' ↔
      ∃ d : EuclideanSpace ℝ ι, IsNSDDirection p (gradient f θ) d ∧ θ' = θ - η • d := by rfl

/-- Trajectory `θ : ℕ → EuclideanSpace ℝ ι` (1-indexed in the source paper, `t ≥ 1`) generated
by Normalized Steepest Descent (`eq:sd-update`) with step-size sequence `η : ℕ → ℝ`. -/
def IsNSDTrajectory (p : ℝ≥0∞) (f : EuclideanSpace ℝ ι → ℝ) (η : ℕ → ℝ)
    (θ : ℕ → EuclideanSpace ℝ ι) : Prop :=
  ∀ t : ℕ, 1 ≤ t → IsNSDStep p f (η t) (θ t) (θ (t + 1))

@[simp]
theorem isNSDTrajectory_iff {p : ℝ≥0∞} {f : EuclideanSpace ℝ ι → ℝ} {η : ℕ → ℝ}
    {θ : ℕ → EuclideanSpace ℝ ι} :
    IsNSDTrajectory p f η θ ↔ ∀ t : ℕ, 1 ≤ t → IsNSDStep p f (η t) (θ t) (θ (t + 1)) := by rfl

/-- Scalar sign function `sign(x) ∈ {-1, 0, 1}` with `sign(0) = 0`. -/
noncomputable def signReal (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

theorem signReal_def (x : ℝ) :
    signReal x = if 0 < x then 1 else if x < 0 then -1 else 0 := by rfl

@[simp] theorem signReal_zero : signReal 0 = 0 := by simp [signReal]

theorem signReal_of_pos {x : ℝ} (hx : 0 < x) : signReal x = 1 := by simp [signReal, hx]

theorem signReal_of_neg {x : ℝ} (hx : x < 0) : signReal x = -1 := by
  simp [signReal, hx, not_lt.mpr hx.le]

@[simp]
theorem mul_signReal_eq_abs (x : ℝ) : x * signReal x = |x| := by
  rcases lt_trichotomy 0 x with hpos | rfl | hneg
  · rw [signReal_of_pos hpos, mul_one, abs_of_pos hpos]
  · simp
  · rw [signReal_of_neg hneg, mul_neg_one, abs_of_neg hneg]

@[simp]
theorem signReal_mul_eq_abs (x : ℝ) : signReal x * x = |x| := by
  rw [mul_comm, mul_signReal_eq_abs]

theorem abs_signReal_le_one (x : ℝ) : |signReal x| ≤ 1 := by
  unfold signReal; split_ifs <;> norm_num

/-- Coordinate-wise sign vector `sign(g) ∈ {-1, 0, 1}^ι` on `EuclideanSpace ℝ ι`. -/
noncomputable def signVec (g : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ signReal (g.ofLp i)

omit [Fintype ι] in
theorem signVec_def (g : EuclideanSpace ℝ ι) :
    signVec g = WithLp.toLp 2 fun i ↦ signReal (g.ofLp i) := by rfl

omit [Fintype ι] in
@[simp]
theorem signVec_ofLp (g : EuclideanSpace ℝ ι) (i : ι) :
    (signVec g).ofLp i = signReal (g.ofLp i) := by rfl

/-- Sign Gradient Descent (`SignGD`) update `θ - η • sign(∇ f(θ))`. -/
noncomputable def signGDStep (f : EuclideanSpace ℝ ι → ℝ) (η : ℝ)
    (θ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  θ - η • signVec (gradient f θ)

theorem signGDStep_def (f : EuclideanSpace ℝ ι → ℝ) (η : ℝ) (θ : EuclideanSpace ℝ ι) :
    signGDStep f η θ = θ - η • signVec (gradient f θ) := by rfl

/-- Normalized Gradient Descent (`NormGD`) update `θ - η • (∇ f(θ) / ‖∇ f(θ)‖₂)`. -/
noncomputable def normGDStep (f : EuclideanSpace ℝ ι → ℝ) (η : ℝ)
    (θ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  θ - η • (‖gradient f θ‖⁻¹ • gradient f θ)

theorem normGDStep_def (f : EuclideanSpace ℝ ι → ℝ) (η : ℝ) (θ : EuclideanSpace ℝ ι) :
    normGDStep f η θ = θ - η • (‖gradient f θ‖⁻¹ • gradient f θ) := by rfl

/-- Sign Coordinate Descent with Gauss–Southwell selection (`Sign CD-GS`): chooses
`i_t ∈ argmax_i |∇ f(θ)_i|` and updates `θ' = θ - η • sign(∇ f(θ)_{i_t}) e_{i_t}`. -/
def IsSignCDStep [DecidableEq ι] (f : EuclideanSpace ℝ ι → ℝ) (η : ℝ)
    (θ θ' : EuclideanSpace ℝ ι) : Prop :=
  ∃ i₀ : ι, (∀ j : ι, |(gradient f θ).ofLp j| ≤ |(gradient f θ).ofLp i₀|) ∧
    θ' = θ - η • EuclideanSpace.single i₀ (signReal ((gradient f θ).ofLp i₀))

@[simp]
theorem isSignCDStep_iff [DecidableEq ι] {f : EuclideanSpace ℝ ι → ℝ} {η : ℝ}
    {θ θ' : EuclideanSpace ℝ ι} :
    IsSignCDStep f η θ θ' ↔
      ∃ i₀ : ι, (∀ j : ι, |(gradient f θ).ofLp j| ≤ |(gradient f θ).ofLp i₀|) ∧
        θ' = θ - η • EuclideanSpace.single i₀ (signReal ((gradient f θ).ofLp i₀)) := by rfl

/-- Literal unscaled Armijo condition from display `eq:sd-armijo` (`Appendix/LS.tex:7`):
`f(θ - η d) ≤ f(θ) - c η ‖∇ f(θ)‖_q²` and `0 ≤ η ≤ η_max`. -/
def IsArmijoCondition (q : ℝ≥0∞) (f : EuclideanSpace ℝ ι → ℝ) (c ηMax : ℝ)
    (θ d : EuclideanSpace ℝ ι) (η : ℝ) : Prop :=
  0 ≤ η ∧ η ≤ ηMax ∧ f (θ - η • d) ≤ f θ - c * η * (lpNorm q (gradient f θ)) ^ 2

@[simp]
theorem isArmijoCondition_iff {q : ℝ≥0∞} {f : EuclideanSpace ℝ ι → ℝ} {c ηMax : ℝ}
    {θ d : EuclideanSpace ℝ ι} {η : ℝ} :
    IsArmijoCondition q f c ηMax θ d η ↔
      0 ≤ η ∧ η ≤ ηMax ∧ f (θ - η • d) ≤ f θ - c * η * (lpNorm q (gradient f θ)) ^ 2 := by rfl

/-- Scaled steepest-descent Armijo condition consistent with `eq:sdls` (`Appendix/LS.tex:5`) and
its proof (`Appendix/LS.tex:19-28`): `f(θ - η ‖∇ f(θ)‖_q d) ≤ f(θ) - c η ‖∇ f(θ)‖_q²`. -/
def IsArmijoScaledCondition (q : ℝ≥0∞) (f : EuclideanSpace ℝ ι → ℝ) (c ηMax : ℝ)
    (θ d : EuclideanSpace ℝ ι) (η : ℝ) : Prop :=
  0 ≤ η ∧ η ≤ ηMax ∧
    f (θ - (η * lpNorm q (gradient f θ)) • d) ≤ f θ - c * η * (lpNorm q (gradient f θ)) ^ 2

@[simp]
theorem isArmijoScaledCondition_iff {q : ℝ≥0∞} {f : EuclideanSpace ℝ ι → ℝ} {c ηMax : ℝ}
    {θ d : EuclideanSpace ℝ ι} {η : ℝ} :
    IsArmijoScaledCondition q f c ηMax θ d η ↔
      0 ≤ η ∧ η ≤ ηMax ∧
        f (θ - (η * lpNorm q (gradient f θ)) • d) ≤
          f θ - c * η * (lpNorm q (gradient f θ)) ^ 2 := by rfl

/-- Largest step-size `η_t ≤ η_max` satisfying the steepest-descent Armijo condition (`eq:sdls`). -/
def IsArmijoSDStep (p q : ℝ≥0∞) (f : EuclideanSpace ℝ ι → ℝ) (c ηMax : ℝ)
    (θ d : EuclideanSpace ℝ ι) (ηₜ : ℝ) : Prop :=
  IsNSDDirection p (gradient f θ) d ∧
    IsArmijoScaledCondition q f c ηMax θ d ηₜ ∧
    ∀ η : ℝ, IsArmijoScaledCondition q f c ηMax θ d η → η ≤ ηₜ

@[simp]
theorem isArmijoSDStep_iff {p q : ℝ≥0∞} {f : EuclideanSpace ℝ ι → ℝ} {c ηMax : ℝ}
    {θ d : EuclideanSpace ℝ ι} {ηₜ : ℝ} :
    IsArmijoSDStep p q f c ηMax θ d ηₜ ↔
      IsNSDDirection p (gradient f θ) d ∧
        IsArmijoScaledCondition q f c ηMax θ d ηₜ ∧
        ∀ η : ℝ, IsArmijoScaledCondition q f c ηMax θ d η → η ≤ ηₜ := by rfl

end SteepestDescentAlgorithms

/-! ### RMSProp and Adam updates (`Sections/RMS-Adam.tex`) -/

section CoordAlgorithms

variable {ι : Type*}

/-- Second-moment accumulator `v_{t,i} = (1 - β) ∑_{s=1}^t β^{t-s} g_{s,i}²` (`v_{0,i} = 0`)
for RMSProp and Adam (`eq:rmsprop-update-coordinate`, `eq:adam-update-coordinate`). -/
def rmsSecondMoment (β : ℝ) (g : ℕ → EuclideanSpace ℝ ι) : ℕ → ι → ℝ
  | 0, _ => 0
  | t + 1, i => β * rmsSecondMoment β g t i + (1 - β) * ((g (t + 1)).ofLp i) ^ 2

@[simp]
theorem rmsSecondMoment_zero (β : ℝ) (g : ℕ → EuclideanSpace ℝ ι) (i : ι) :
    rmsSecondMoment β g 0 i = 0 := by rfl

@[simp]
theorem rmsSecondMoment_succ (β : ℝ) (g : ℕ → EuclideanSpace ℝ ι) (t : ℕ) (i : ι) :
    rmsSecondMoment β g (t + 1) i =
      β * rmsSecondMoment β g t i + (1 - β) * ((g (t + 1)).ofLp i) ^ 2 := by rfl

/-- Closed-form sum `v_{t,i} = (1 - β) ∑_{s ∈ Icc 1 t} β^{t-s} g_{s,i}²` for `t : ℕ`. -/
theorem rmsSecondMoment_eq_sum (β : ℝ) (g : ℕ → EuclideanSpace ℝ ι) (t : ℕ) (i : ι) :
    rmsSecondMoment β g t i =
      (1 - β) * ∑ s ∈ Finset.Icc 1 t, β ^ (t - s) * ((g s).ofLp i) ^ 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [rmsSecondMoment_succ, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 t),
      Nat.sub_self, pow_zero, one_mul, mul_add, ← mul_assoc, mul_comm β (1 - β),
      mul_assoc, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hst : s ≤ t := (Finset.mem_Icc.mp hs).2
    rw [Nat.succ_sub hst, Nat.succ_eq_add_one, pow_succ']
    ring

/-- Coordinate-wise RMSProp direction `d_{t,i} = g_{t,i} / (√v_{t,i} + δ)`. -/
noncomputable def rmsDir (β δ : ℝ) (g : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ (g t).ofLp i / (Real.sqrt (rmsSecondMoment β g t i) + δ)

theorem rmsDir_def (β δ : ℝ) (g : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    rmsDir β δ g t =
      WithLp.toLp 2 fun i ↦ (g t).ofLp i / (Real.sqrt (rmsSecondMoment β g t i) + δ) := by rfl

@[simp]
theorem rmsDir_ofLp (β δ : ℝ) (g : ℕ → EuclideanSpace ℝ ι) (t : ℕ) (i : ι) :
    (rmsDir β δ g t).ofLp i = (g t).ofLp i / (Real.sqrt (rmsSecondMoment β g t i) + δ) := by rfl

/-- Adam first-moment accumulator initialized at `m_{0,i} = g_{1,i}` (`Sections/RMS-Adam.tex:72`),
satisfying `m_{t,i} = β₁ m_{t-1,i} + (1 - β₁) g_{t,i}` for all `t ≥ 1` (so `m_{1,i} = g_{1,i}`). -/
def adamFirstMoment (β₁ : ℝ) (g : ℕ → EuclideanSpace ℝ ι) : ℕ → ι → ℝ
  | 0, i => (g 1).ofLp i
  | t + 1, i => β₁ * adamFirstMoment β₁ g t i + (1 - β₁) * (g (t + 1)).ofLp i

@[simp]
theorem adamFirstMoment_zero (β₁ : ℝ) (g : ℕ → EuclideanSpace ℝ ι) (i : ι) :
    adamFirstMoment β₁ g 0 i = (g 1).ofLp i := by rfl

@[simp]
theorem adamFirstMoment_succ (β₁ : ℝ) (g : ℕ → EuclideanSpace ℝ ι) (t : ℕ) (i : ι) :
    adamFirstMoment β₁ g (t + 1) i =
      β₁ * adamFirstMoment β₁ g t i + (1 - β₁) * (g (t + 1)).ofLp i := by rfl

theorem adamFirstMoment_one (β₁ : ℝ) (g : ℕ → EuclideanSpace ℝ ι) (i : ι) :
    adamFirstMoment β₁ g 1 i = (g 1).ofLp i := by
  simp [adamFirstMoment]; ring

/-- Adam first-moment accumulator under zero initialization `m_{0,i} = 0`, equal to the closed-form
sum `(1 - β₁) ∑_{s=1}^t β₁^{t-s} g_{s,i}` (`Sections/RMS-Adam.tex:75`). -/
def adamFirstMomentZero (β₁ : ℝ) (g : ℕ → EuclideanSpace ℝ ι) : ℕ → ι → ℝ
  | 0, _ => 0
  | t + 1, i => β₁ * adamFirstMomentZero β₁ g t i + (1 - β₁) * (g (t + 1)).ofLp i

@[simp]
theorem adamFirstMomentZero_zero (β₁ : ℝ) (g : ℕ → EuclideanSpace ℝ ι) (i : ι) :
    adamFirstMomentZero β₁ g 0 i = 0 := by rfl

@[simp]
theorem adamFirstMomentZero_succ (β₁ : ℝ) (g : ℕ → EuclideanSpace ℝ ι) (t : ℕ) (i : ι) :
    adamFirstMomentZero β₁ g (t + 1) i =
      β₁ * adamFirstMomentZero β₁ g t i + (1 - β₁) * (g (t + 1)).ofLp i := by rfl

theorem adamFirstMomentZero_eq_sum (β₁ : ℝ) (g : ℕ → EuclideanSpace ℝ ι) (t : ℕ) (i : ι) :
    adamFirstMomentZero β₁ g t i =
      (1 - β₁) * ∑ s ∈ Finset.Icc 1 t, β₁ ^ (t - s) * (g s).ofLp i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [adamFirstMomentZero_succ, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 t),
      Nat.sub_self, pow_zero, one_mul, mul_add, ← mul_assoc, mul_comm β₁ (1 - β₁),
      mul_assoc, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hst : s ≤ t := (Finset.mem_Icc.mp hs).2
    rw [Nat.succ_sub hst, Nat.succ_eq_add_one, pow_succ']
    ring

/-- Exact relation between `m₀ = g₁` and `m₀ = 0` first moments:
`m_{t,i} = β₁^t g_{1,i} + m^{(0)}_{t,i}` for all `t : ℕ`. -/
theorem adamFirstMoment_eq_pow_add_zero (β₁ : ℝ) (g : ℕ → EuclideanSpace ℝ ι) (t : ℕ) (i : ι) :
    adamFirstMoment β₁ g t i = β₁ ^ t * (g 1).ofLp i + adamFirstMomentZero β₁ g t i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [adamFirstMoment_succ, adamFirstMomentZero_succ, ih, pow_succ']
    ring

/-- Adam second-moment accumulator `v_{t,i} = (1 - β₂) ∑_{s=1}^t β₂^{t-s} g_{s,i}²`. -/
abbrev adamSecondMoment (β₂ : ℝ) (g : ℕ → EuclideanSpace ℝ ι) : ℕ → ι → ℝ :=
  rmsSecondMoment β₂ g

/-- Coordinate-wise Adam direction `d_{t,i} = m_{t,i} / (√v_{t,i} + δ)` under `m₀ = g₁`. -/
noncomputable def adamDir (β₁ β₂ δ : ℝ) (g : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦
    adamFirstMoment β₁ g t i / (Real.sqrt (adamSecondMoment β₂ g t i) + δ)

theorem adamDir_def (β₁ β₂ δ : ℝ) (g : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    adamDir β₁ β₂ δ g t = WithLp.toLp 2 fun i ↦
      adamFirstMoment β₁ g t i / (Real.sqrt (adamSecondMoment β₂ g t i) + δ) := by rfl

@[simp]
theorem adamDir_ofLp (β₁ β₂ δ : ℝ) (g : ℕ → EuclideanSpace ℝ ι) (t : ℕ) (i : ι) :
    (adamDir β₁ β₂ δ g t).ofLp i =
      adamFirstMoment β₁ g t i / (Real.sqrt (adamSecondMoment β₂ g t i) + δ) := by rfl

/-- Coordinate-wise Adam direction under zero initialization `m_{0,i} = 0`. -/
noncomputable def adamDirZero (β₁ β₂ δ : ℝ) (g : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦
    adamFirstMomentZero β₁ g t i / (Real.sqrt (adamSecondMoment β₂ g t i) + δ)

theorem adamDirZero_def (β₁ β₂ δ : ℝ) (g : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    adamDirZero β₁ β₂ δ g t = WithLp.toLp 2 fun i ↦
      adamFirstMomentZero β₁ g t i / (Real.sqrt (adamSecondMoment β₂ g t i) + δ) := by rfl

@[simp]
theorem adamDirZero_ofLp (β₁ β₂ δ : ℝ) (g : ℕ → EuclideanSpace ℝ ι) (t : ℕ) (i : ι) :
    (adamDirZero β₁ β₂ δ g t).ofLp i =
      adamFirstMomentZero β₁ g t i / (Real.sqrt (adamSecondMoment β₂ g t i) + δ) := by rfl

end CoordAlgorithms

section AdaptiveTrajectories

variable {ι : Type*} [Fintype ι]

/-- RMSProp trajectory (`eq:rmsprop-update-coordinate`, 1-indexed `t ≥ 1`). -/
def IsRMSTrajectory (f : EuclideanSpace ℝ ι → ℝ) (β δ : ℝ) (η : ℕ → ℝ)
    (θ : ℕ → EuclideanSpace ℝ ι) : Prop :=
  ∀ t : ℕ, 1 ≤ t → θ (t + 1) = θ t - η t • rmsDir β δ (fun s ↦ gradient f (θ s)) t

@[simp]
theorem isRMSTrajectory_iff {f : EuclideanSpace ℝ ι → ℝ} {β δ : ℝ} {η : ℕ → ℝ}
    {θ : ℕ → EuclideanSpace ℝ ι} :
    IsRMSTrajectory f β δ η θ ↔
      ∀ t : ℕ, 1 ≤ t → θ (t + 1) = θ t - η t • rmsDir β δ (fun s ↦ gradient f (θ s)) t := by
  rfl

/-- Adam trajectory (`eq:adam-update-coordinate`, `m_{0,i} = g_{1,i}`, 1-indexed `t ≥ 1`). -/
def IsAdamTrajectory (f : EuclideanSpace ℝ ι → ℝ) (β₁ β₂ δ : ℝ) (η : ℕ → ℝ)
    (θ : ℕ → EuclideanSpace ℝ ι) : Prop :=
  ∀ t : ℕ, 1 ≤ t →
    θ (t + 1) = θ t - η t • adamDir β₁ β₂ δ (fun s ↦ gradient f (θ s)) t

@[simp]
theorem isAdamTrajectory_iff {f : EuclideanSpace ℝ ι → ℝ} {β₁ β₂ δ : ℝ} {η : ℕ → ℝ}
    {θ : ℕ → EuclideanSpace ℝ ι} :
    IsAdamTrajectory f β₁ β₂ δ η θ ↔
      ∀ t : ℕ, 1 ≤ t →
        θ (t + 1) = θ t - η t • adamDir β₁ β₂ δ (fun s ↦ gradient f (θ s)) t := by rfl

/-- Adam trajectory under zero initialization `m_{0,i} = 0`. -/
def IsAdamZeroTrajectory (f : EuclideanSpace ℝ ι → ℝ) (β₁ β₂ δ : ℝ) (η : ℕ → ℝ)
    (θ : ℕ → EuclideanSpace ℝ ι) : Prop :=
  ∀ t : ℕ, 1 ≤ t →
    θ (t + 1) = θ t - η t • adamDirZero β₁ β₂ δ (fun s ↦ gradient f (θ s)) t

@[simp]
theorem isAdamZeroTrajectory_iff {f : EuclideanSpace ℝ ι → ℝ} {β₁ β₂ δ : ℝ} {η : ℕ → ℝ}
    {θ : ℕ → EuclideanSpace ℝ ι} :
    IsAdamZeroTrajectory f β₁ β₂ δ η θ ↔
      ∀ t : ℕ, 1 ≤ t →
        θ (t + 1) = θ t - η t • adamDirZero β₁ β₂ δ (fun s ↦ gradient f (θ s)) t := by rfl

end AdaptiveTrajectories

/-! ### Scalar momentum / effective step-size lower-bound framework (`Sections/LB.tex`) -/

section ScalarLB

/-- One-dimensional logistic loss `f(θ) = ln(1 + exp(-θ))` (`Sections/LB.tex:3`). -/
noncomputable def scalarLogisticLoss (θ : ℝ) : ℝ :=
  Real.log (1 + Real.exp (-θ))

theorem scalarLogisticLoss_def (θ : ℝ) :
    scalarLogisticLoss θ = Real.log (1 + Real.exp (-θ)) := by rfl

/-- Scalar momentum sequence `m_t = (1 - β) ∑_{s=1}^t β^{t-s} f'(θ_s)` (`Sections/LB.tex:6`). -/
noncomputable def scalarMomentum (f : ℝ → ℝ) (β : ℝ) (θ : ℕ → ℝ) (t : ℕ) : ℝ :=
  (1 - β) * ∑ s ∈ Finset.Icc 1 t, β ^ (t - s) * deriv f (θ s)

theorem scalarMomentum_def (f : ℝ → ℝ) (β : ℝ) (θ : ℕ → ℝ) (t : ℕ) :
    scalarMomentum f β θ t =
      (1 - β) * ∑ s ∈ Finset.Icc 1 t, β ^ (t - s) * deriv f (θ s) := by rfl

/-- 1D effective-step-size momentum trajectory (`thm:slow`, `Sections/LB.tex:5-8`):
`θ₁ = 0`, `θ_{t+1} = θ_t - η_t m_t`, `η_t ≥ 0` non-increasing and bounded, `β ∈ [0, 1)`. -/
def IsEffectiveMomentumTrajectory (f : ℝ → ℝ) (β : ℝ) (η θ : ℕ → ℝ) : Prop :=
  θ 1 = 0 ∧ β ∈ Set.Ico 0 1 ∧ (∀ t : ℕ, 1 ≤ t → 0 ≤ η t) ∧
    (∀ s t : ℕ, 1 ≤ s → s ≤ t → η t ≤ η s) ∧
    ∀ t : ℕ, 1 ≤ t → θ (t + 1) = θ t - η t * scalarMomentum f β θ t

@[simp]
theorem isEffectiveMomentumTrajectory_iff {f : ℝ → ℝ} {β : ℝ} {η θ : ℕ → ℝ} :
    IsEffectiveMomentumTrajectory f β η θ ↔
      θ 1 = 0 ∧ β ∈ Set.Ico 0 1 ∧ (∀ t : ℕ, 1 ≤ t → 0 ≤ η t) ∧
        (∀ s t : ℕ, 1 ≤ s → s ≤ t → η t ≤ η s) ∧
        ∀ t : ℕ, 1 ≤ t → θ (t + 1) = θ t - η t * scalarMomentum f β θ t := by rfl

end ScalarLB

/-! ### Benchmark machine learning objectives (`Sections/Problem.tex`, `Appendix/Examples.tex`) -/

section Objectives

/-- Normalized `ℓ_p` margin `γ_p = sup_{‖θ‖_p ≤ 1} min_i y_i ⟪x_i, θ⟫`
(`Sections/Problem.tex:53,64,99`). -/
noncomputable def binaryMargin {n : ℕ} {ι : Type*} [Fintype ι] [NeZero n]
    (p : ℝ≥0∞) (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ) : ℝ :=
  sSup ((fun u : EuclideanSpace ℝ ι ↦
    (univ : Finset (Fin n)).inf' univ_nonempty fun i ↦ y i * ⟪x i, u⟫) ''
      {u | lpNorm p u ≤ 1})

theorem binaryMargin_def {n : ℕ} {ι : Type*} [Fintype ι] [NeZero n]
    (p : ℝ≥0∞) (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ) :
    binaryMargin p x y =
      sSup ((fun u : EuclideanSpace ℝ ι ↦
        (univ : Finset (Fin n)).inf' univ_nonempty fun i ↦ y i * ⟪x i, u⟫) ''
          {u | lpNorm p u ≤ 1}) := by rfl

/-- Binary classification with exponential loss:
`f(θ) = (1/n) ∑_{i=1}^n exp(-y_i ⟪x_i, θ⟫)` (`prop:exponential`, `Sections/Problem.tex:50`). -/
noncomputable def expLoss {n : ℕ} {ι : Type*} [Fintype ι]
    (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ) (θ : EuclideanSpace ℝ ι) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, Real.exp (-(y i * ⟪x i, θ⟫))

theorem expLoss_def {n : ℕ} {ι : Type*} [Fintype ι]
    (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ) (θ : EuclideanSpace ℝ ι) :
    expLoss x y θ = (n : ℝ)⁻¹ * ∑ i : Fin n, Real.exp (-(y i * ⟪x i, θ⟫)) := by rfl

/-- Binary logistic regression loss:
`f(θ) = (1/n) ∑_{i=1}^n ln(1 + exp(-y_i ⟪x_i, θ⟫))` (`prop:logistic`, `Sections/Problem.tex:61`). -/
noncomputable def logisticLoss {n : ℕ} {ι : Type*} [Fintype ι]
    (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ) (θ : EuclideanSpace ℝ ι) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (1 + Real.exp (-(y i * ⟪x i, θ⟫)))

theorem logisticLoss_def {n : ℕ} {ι : Type*} [Fintype ι]
    (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ) (θ : EuclideanSpace ℝ ι) :
    logisticLoss x y θ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (1 + Real.exp (-(y i * ⟪x i, θ⟫))) := by rfl

/-- Multi-armed bandit softmax policy gradient objective:
`f(θ) = max_a r(a) - ⟪π_θ, r⟫` (`prop:bandits`, `Sections/Problem.tex:79`). -/
noncomputable def banditLoss {K : ℕ} [NeZero K] (r : Fin K → ℝ)
    (θ : EuclideanSpace ℝ (Fin K)) : ℝ :=
  (univ : Finset (Fin K)).sup' univ_nonempty r -
    ∑ a : Fin K, (univ : Finset (Fin K)).softmax θ.ofLp a * r a

theorem banditLoss_def {K : ℕ} [NeZero K] (r : Fin K → ℝ)
    (θ : EuclideanSpace ℝ (Fin K)) :
    banditLoss r θ =
      (univ : Finset (Fin K)).sup' univ_nonempty r -
        ∑ a : Fin K, (univ : Finset (Fin K)).softmax θ.ofLp a * r a := by rfl

/-- Row extraction `θ_j ∈ EuclideanSpace ℝ ι` from `θ ∈ EuclideanSpace ℝ (Fin m × ι)`. -/
noncomputable def blockRow {m : ℕ} {ι : Type*}
    (θ : EuclideanSpace ℝ (Fin m × ι)) (j : Fin m) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun k ↦ θ.ofLp (j, k)

theorem blockRow_def {m : ℕ} {ι : Type*}
    (θ : EuclideanSpace ℝ (Fin m × ι)) (j : Fin m) :
    blockRow θ j = WithLp.toLp 2 fun k ↦ θ.ofLp (j, k) := by rfl

@[simp]
theorem blockRow_ofLp {m : ℕ} {ι : Type*}
    (θ : EuclideanSpace ℝ (Fin m × ι)) (j : Fin m) (k : ι) :
    (blockRow θ j).ofLp k = θ.ofLp (j, k) := by rfl

/-- Two-layer neural network `Φ(θ, x) = ∑_{j=1}^m a_j σ(⟪θ_j, x⟫)` (`Sections/Problem.tex:90`). -/
noncomputable def twoLayerNet {m : ℕ} {ι : Type*} [Fintype ι]
    (a : Fin m → ℝ) (σ : ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin m × ι))
    (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ j : Fin m, a j * σ ⟪blockRow θ j, x⟫

theorem twoLayerNet_def {m : ℕ} {ι : Type*} [Fintype ι]
    (a : Fin m → ℝ) (σ : ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin m × ι))
    (x : EuclideanSpace ℝ ι) :
    twoLayerNet a σ θ x = ∑ j : Fin m, a j * σ ⟪blockRow θ j, x⟫ := by rfl

/-- Empirical loss `f(θ) = (1/n) ∑_{i=1}^n g(y_i Φ(θ, x_i))` for a two-layer network
(`prop:nn`, `Sections/Problem.tex:96`). -/
noncomputable def twoLayerLoss {n m : ℕ} {ι : Type*} [Fintype ι]
    (a : Fin m → ℝ) (σ g : ℝ → ℝ) (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ)
    (θ : EuclideanSpace ℝ (Fin m × ι)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, g (y i * twoLayerNet a σ θ (x i))

theorem twoLayerLoss_def {n m : ℕ} {ι : Type*} [Fintype ι]
    (a : Fin m → ℝ) (σ g : ℝ → ℝ) (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ)
    (θ : EuclideanSpace ℝ (Fin m × ι)) :
    twoLayerLoss a σ g x y θ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, g (y i * twoLayerNet a σ θ (x i)) := by rfl

/-- Multiclass cross-entropy loss with one-hot labels `c_i ∈ Fin K`:
`f(θ) = (1/n) ∑_{i=1}^n (-ln π^{(i)}_θ(c_i))` (`prop:multiclass`,
`Appendix/Examples.tex:190,209`). -/
noncomputable def multiclassLoss {n K : ℕ} {ι : Type*} [Fintype ι]
    (x : Fin n → EuclideanSpace ℝ ι) (c : Fin n → Fin K)
    (θ : EuclideanSpace ℝ (Fin K × ι)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n,
    -Real.log ((univ : Finset (Fin K)).softmax (fun k ↦ ⟪x i, blockRow θ k⟫) (c i))

theorem multiclassLoss_def {n K : ℕ} {ι : Type*} [Fintype ι]
    (x : Fin n → EuclideanSpace ℝ ι) (c : Fin n → Fin K)
    (θ : EuclideanSpace ℝ (Fin K × ι)) :
    multiclassLoss x c θ =
      (n : ℝ)⁻¹ * ∑ i : Fin n,
        -Real.log ((univ : Finset (Fin K)).softmax (fun k ↦ ⟪x i, blockRow θ k⟫) (c i)) := by rfl

/-- Normalized multiclass margin `γ_p = sup_{‖θ‖_p ≤ 1} min_i min_{k ≠ c_i} ⟪x_i, θ_{c_i} - θ_k⟫`
matching the proof at `Appendix/Examples.tex:245,250`. -/
noncomputable def multiclassMargin {n K : ℕ} {ι : Type*} [Fintype ι] [NeZero n]
    (hK : 2 ≤ K) (p : ℝ≥0∞) (x : Fin n → EuclideanSpace ℝ ι) (c : Fin n → Fin K) : ℝ :=
  have hne : ∀ i : Fin n, ((univ : Finset (Fin K)).erase (c i)).Nonempty := fun i ↦ by
    rw [Finset.erase_nonempty (Finset.mem_univ (c i))]
    have hcard : (univ : Finset (Fin K)).card = K := Finset.card_fin K
    exact Finset.one_lt_card.mp (by omega)
  sSup ((fun θ : EuclideanSpace ℝ (Fin K × ι) ↦
    (univ : Finset (Fin n)).inf' univ_nonempty fun i ↦
      ((univ : Finset (Fin K)).erase (c i)).inf' (hne i) fun k ↦
        ⟪x i, blockRow θ (c i) - blockRow θ k⟫) '' {θ | lpNorm p θ ≤ 1})

theorem multiclassMargin_def {n K : ℕ} {ι : Type*} [Fintype ι] [NeZero n]
    (hK : 2 ≤ K) (p : ℝ≥0∞) (x : Fin n → EuclideanSpace ℝ ι) (c : Fin n → Fin K) :
    multiclassMargin hK p x c =
      sSup ((fun θ : EuclideanSpace ℝ (Fin K × ι) ↦
        (univ : Finset (Fin n)).inf' univ_nonempty fun i ↦
          ((univ : Finset (Fin K)).erase (c i)).inf'
            (by
              rw [Finset.erase_nonempty (Finset.mem_univ (c i))]
              have hcard : (univ : Finset (Fin K)).card = K := Finset.card_fin K
              exact Finset.one_lt_card.mp (by omega))
            fun k ↦ ⟪x i, blockRow θ (c i) - blockRow θ k⟫) '' {θ | lpNorm p θ ≤ 1}) := by
  rfl

/-- Literal margin formula with `- min_{k ≠ c_i}` from `Appendix/Examples.tex:195` (restricted to
`‖θ‖_p ≤ 1` from line 245), exposed to verify the counterexample in
`README.md#formalization-notes`. -/
noncomputable def multiclassMinMarginRaw {n K : ℕ} {ι : Type*} [Fintype ι] [NeZero n]
    (hK : 2 ≤ K) (p : ℝ≥0∞) (x : Fin n → EuclideanSpace ℝ ι) (c : Fin n → Fin K) : ℝ :=
  have hne : ∀ i : Fin n, ((univ : Finset (Fin K)).erase (c i)).Nonempty := fun i ↦ by
    rw [Finset.erase_nonempty (Finset.mem_univ (c i))]
    have hcard : (univ : Finset (Fin K)).card = K := Finset.card_fin K
    exact Finset.one_lt_card.mp (by omega)
  sSup ((fun θ : EuclideanSpace ℝ (Fin K × ι) ↦
    (univ : Finset (Fin n)).inf' univ_nonempty fun i ↦
      ⟪x i, blockRow θ (c i)⟫ -
        ((univ : Finset (Fin K)).erase (c i)).inf' (hne i) fun k ↦
          ⟪x i, blockRow θ k⟫) '' {θ | lpNorm p θ ≤ 1})

theorem multiclassMinMarginRaw_def {n K : ℕ} {ι : Type*} [Fintype ι] [NeZero n]
    (hK : 2 ≤ K) (p : ℝ≥0∞) (x : Fin n → EuclideanSpace ℝ ι) (c : Fin n → Fin K) :
    multiclassMinMarginRaw hK p x c =
      sSup ((fun θ : EuclideanSpace ℝ (Fin K × ι) ↦
        (univ : Finset (Fin n)).inf' univ_nonempty fun i ↦
          ⟪x i, blockRow θ (c i)⟫ -
            ((univ : Finset (Fin K)).erase (c i)).inf'
              (by
                rw [Finset.erase_nonempty (Finset.mem_univ (c i))]
                have hcard : (univ : Finset (Fin K)).card = K := Finset.card_fin K
                exact Finset.one_lt_card.mp (by omega))
              fun k ↦ ⟪x i, blockRow θ k⟫) '' {θ | lpNorm p θ ≤ 1}) := by
  rfl

/-- Logistic sigmoid link `σ(z) = 1 / (1 + exp(-z))` (`Appendix/Examples.tex:272`). -/
noncomputable def logisticLink (z : ℝ) : ℝ :=
  (1 + Real.exp (-z))⁻¹

theorem logisticLink_def (z : ℝ) : logisticLink z = (1 + Real.exp (-z))⁻¹ := by rfl

/-- Generalized linear model squared-error objective with logistic link:
`f(θ) = (1/(2n)) ∑_{i=1}^n (σ(⟪x_i, θ⟫) - y_i)²` (`prop:glm`, `Appendix/Examples.tex:274`). -/
noncomputable def glmLoss {n : ℕ} {ι : Type*} [Fintype ι]
    (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ) (θ : EuclideanSpace ℝ ι) : ℝ :=
  (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, (logisticLink ⟪x i, θ⟫ - y i) ^ 2

theorem glmLoss_def {n : ℕ} {ι : Type*} [Fintype ι]
    (x : Fin n → EuclideanSpace ℝ ι) (y : Fin n → ℝ) (θ : EuclideanSpace ℝ ι) :
    glmLoss x y θ = (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, (logisticLink ⟪x i, θ⟫ - y i) ^ 2 := by rfl

/-- Minimum link derivative `υ(θ) = min_i π_i(θ)(1 - π_i(θ))` (`Appendix/Examples.tex:277`). -/
noncomputable def glmUpsilon {n : ℕ} {ι : Type*} [Fintype ι] [NeZero n]
    (x : Fin n → EuclideanSpace ℝ ι) (θ : EuclideanSpace ℝ ι) : ℝ :=
  (univ : Finset (Fin n)).inf' univ_nonempty fun i ↦
    logisticLink ⟪x i, θ⟫ * (1 - logisticLink ⟪x i, θ⟫)

theorem glmUpsilon_def {n : ℕ} {ι : Type*} [Fintype ι] [NeZero n]
    (x : Fin n → EuclideanSpace ℝ ι) (θ : EuclideanSpace ℝ ι) :
    glmUpsilon x θ =
      (univ : Finset (Fin n)).inf' univ_nonempty fun i ↦
        logisticLink ⟪x i, θ⟫ * (1 - logisticLink ⟪x i, θ⟫) := by rfl

end Objectives

end Papers.arxiv_2605_30648
