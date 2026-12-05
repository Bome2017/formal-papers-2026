module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Ford, "Quantitative Stability,
   Coercivity and Uniqueness of Optimal Transport Plans", arXiv:2609.35574,
   https://arxiv.org/abs/2609.35574. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.BrenierMcCann
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Euclidean Carriers, Regularity Constants, Upper Ahlfors Measures, and Supported Laws

This module defines the Euclidean space carrier, set radius $R_{\mathcal{X}}$, unit-ball Lebesgue
volume $\beta_d$, dimensional quantitative-regularity constant $c_d$, stability/uniqueness exponent
$\nu(q, r, \theta)$, the upper Ahlfors measure condition $A(M, \theta)$, and compactly/boundedly
supported probability measures in Lean under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_35574.Euc`, `Papers.arxiv_2609_35574.setRadius`,
  `Papers.arxiv_2609_35574.unitBallVol`, `Papers.arxiv_2609_35574.quantRegConst`,
  `Papers.arxiv_2609_35574.planExp`: Euclidean space carrier, set radius $R_{\mathcal{X}}$,
  unit-ball Lebesgue volume $\beta_d$, dimensional regularity constant $c_d$, and quantitative
  stability/uniqueness exponent $\nu(q, r, \theta)$.
- `Papers.arxiv_2609_35574.IsUpperAhlforsMeasure`: upper Ahlfors measure condition $A(M, \theta)$
  with open-to-closed-ball continuity-from-above bridge, Lipschitz-graph nullity, translation
  invariance, and positive support diameter/radius in positive dimension.
- `Papers.arxiv_2609_35574.IsSupportedProbOn`: probability measures supported on a subset
  $E \subseteq \alpha$, with support inclusion, moment finiteness, pushforward, and coupling
  product properties.

## Source correspondence

- `body.tex` (`arXiv:2609.35574`):
  - `\label{ass: alfors}`, `\label{eq: assumption eqn}`: `IsUpperAhlforsMeasure`,
    `IsSupportedProbOn`.
  - `\label{thrm: quant reg}`, `\label{thrm: quant unique general}`: `setRadius`, `unitBallVol`,
    `quantRegConst`, `planExp`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2609_35574

/-! ### 1. Euclidean Space, Radii, Unit-Ball Volume, Dimensional Constant, and Exponent -/

/-- Standard $d$-dimensional real Euclidean space $\mathbb{R}^d$. -/
abbrev Euc (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- The radius $R_X = \sup_{x \in X} \|x\|$ of a subset $X \subseteq \mathbb{R}^d$. -/
def setRadius {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sSup ((fun x ↦ ‖x‖) '' X)

/-- Definitional unfolding of `setRadius`. -/
theorem setRadius_def {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) :
    setRadius X = sSup ((fun x ↦ ‖x‖) '' X) := by rfl

/-- The radius of the empty set is zero. -/
@[simp]
theorem setRadius_empty {d : ℕ} : setRadius (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  simp [setRadius]

/-- The set radius `setRadius X` is always nonnegative. -/
theorem setRadius_nonneg {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d))) : 0 ≤ setRadius X := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨x, -, rfl⟩
  exact norm_nonneg x

private lemma bddAbove_norm_image {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : Bornology.IsBounded X) : BddAbove ((fun x ↦ ‖x‖) '' X) := by
  obtain ⟨R, hR⟩ := hX.subset_closedBall 0
  refine ⟨R, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  simpa [mem_closedBall_zero_iff] using hR hx

/-- Every point of a bounded set $X$ has norm at most `setRadius X`. -/
theorem norm_le_setRadius {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : Bornology.IsBounded X) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    ‖x‖ ≤ setRadius X := by
  exact le_csSup (bddAbove_norm_image hX) ⟨x, hx, rfl⟩

/-- Characterization of upper bounds on `setRadius X` for bounded $X$ and $R \ge 0$. -/
theorem setRadius_le_iff {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : Bornology.IsBounded X) {R : ℝ} (hR : 0 ≤ R) :
    setRadius X ≤ R ↔ ∀ x ∈ X, ‖x‖ ≤ R := by
  constructor
  · intro h x hx
    exact (norm_le_setRadius hX hx).trans h
  · intro h
    rcases X.eq_empty_or_nonempty with rfl | hne
    · simpa using hR
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact h x hx

/-- Monotonicity of `setRadius` on bounded sets. -/
theorem setRadius_mono {d : ℕ} {X₁ X₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hsub : X₁ ⊆ X₂) (hX₂ : Bornology.IsBounded X₂) :
    setRadius X₁ ≤ setRadius X₂ := by
  rw [setRadius_le_iff (hX₂.subset hsub) (setRadius_nonneg X₂)]
  intro x hx
  exact norm_le_setRadius hX₂ (hsub hx)

/-- When $0 \in X$ and $X$ is bounded, the radius `setRadius X` is at most `Metric.diam X`. -/
theorem setRadius_le_diam_of_zero_mem {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : Bornology.IsBounded X) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X) :
    setRadius X ≤ Metric.diam X := by
  rw [setRadius_le_iff hX Metric.diam_nonneg]
  intro x hx
  simpa [dist_zero_right] using Metric.dist_le_diam_of_mem hX hx h0

/-- For any bounded set $X$, `Metric.diam X ≤ 2 * setRadius X`. -/
theorem diam_le_two_mul_setRadius {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : Bornology.IsBounded X) : Metric.diam X ≤ 2 * setRadius X := by
  refine Metric.diam_le_of_forall_dist_le (by positivity [setRadius_nonneg X]) fun x hx y hy ↦ ?_
  calc dist x y = ‖x - y‖ := dist_eq_norm x y
    _ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    _ ≤ setRadius X + setRadius X :=
        add_le_add (norm_le_setRadius hX hx) (norm_le_setRadius hX hy)
    _ = 2 * setRadius X := (two_mul _).symm

/-- The radius of `Metric.closedBall 0 R` ($R \ge 0$, $d \ge 1$) is $R$. -/
@[simp]
theorem setRadius_closedBall_zero {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 ≤ R) :
    setRadius (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) = R := by
  refine le_antisymm ?_ ?_
  · rw [setRadius_le_iff isBounded_closedBall hR]
    intro x hx
    exact mem_closedBall_zero_iff.mp hx
  · let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hx_norm : ‖R • e₀‖ = R := by rw [norm_smul, Real.norm_of_nonneg hR, he₀, mul_one]
    have hx_mem : R • e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
      rw [mem_closedBall_zero_iff, hx_norm]
    calc R = ‖R • e₀‖ := hx_norm.symm
      _ ≤ setRadius (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) :=
          norm_le_setRadius isBounded_closedBall hx_mem

/-- Volume $\beta_d = |B_1|$ of the unit open ball in $\mathbb{R}^d$. -/
def unitBallVol (d : ℕ) : ℝ :=
  (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1)

/-- Definitional unfolding of `unitBallVol`. -/
theorem unitBallVol_def (d : ℕ) :
    unitBallVol d = (volume : Measure (EuclideanSpace ℝ (Fin d))).real (Metric.ball 0 1) := by rfl

/-- Strict positivity of the $d$-dimensional unit-ball volume $\beta_d > 0$ for every $d$. -/
theorem unitBallVol_pos (d : ℕ) : 0 < unitBallVol d := by
  rw [unitBallVol, measureReal_def]
  exact ENNReal.toReal_pos
    (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) zero_lt_one).ne'
    measure_ball_lt_top.ne

/-- Nonnegativity of `unitBallVol d`. -/
theorem unitBallVol_nonneg (d : ℕ) : 0 ≤ unitBallVol d :=
  (unitBallVol_pos d).le

/-- Dimensional constant $c_d = \frac{4}{3} \frac{6^d d^2 (d + 1) \beta_d}{\beta_{d - 1}}$
governing the quantitative $L^q$ subgradient oscillation bound on $\mathbb{R}^d$. -/
def quantRegConst (d : ℕ) : ℝ :=
  (4 / 3 : ℝ) *
    ((6 : ℝ) ^ d * (d : ℝ) ^ 2 * ((d : ℝ) + 1) * unitBallVol d / unitBallVol (d - 1))

/-- Definitional unfolding of `quantRegConst`. -/
theorem quantRegConst_def (d : ℕ) :
    quantRegConst d = (4 / 3 : ℝ) *
      ((6 : ℝ) ^ d * (d : ℝ) ^ 2 * ((d : ℝ) + 1) * unitBallVol d / unitBallVol (d - 1)) := by rfl

/-- Strict positivity of `quantRegConst d` for every $d \ge 1$. -/
theorem quantRegConst_pos {d : ℕ} (hd : 1 ≤ d) : 0 < quantRegConst d := by
  rw [quantRegConst]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hb₁ : 0 < unitBallVol d := unitBallVol_pos d
  have hb₂ : 0 < unitBallVol (d - 1) := unitBallVol_pos (d - 1)
  positivity

/-- Nonnegativity of `quantRegConst d` for all $d : \mathbb{N}$. -/
theorem quantRegConst_nonneg (d : ℕ) : 0 ≤ quantRegConst d := by
  rw [quantRegConst]
  have hb₁ : 0 ≤ unitBallVol d := unitBallVol_nonneg d
  have hb₂ : 0 ≤ unitBallVol (d - 1) := unitBallVol_nonneg (d - 1)
  positivity

/-- Stability and quantitative-uniqueness exponent
$\nu(q, r, \theta) = \theta / q$ if $r = \infty$ and $r \theta / (q (r + \theta))$ otherwise. -/
def planExp (q : ℝ) (r : ℝ≥0∞) (θ : ℝ) : ℝ :=
  if r = ⊤ then θ / q else r.toReal * θ / (q * (r.toReal + θ))

/-- Definitional unfolding of `planExp`. -/
theorem planExp_def (q : ℝ) (r : ℝ≥0∞) (θ : ℝ) :
    planExp q r θ = if r = ⊤ then θ / q else r.toReal * θ / (q * (r.toReal + θ)) := by rfl

/-- Evaluation of `planExp` at $r = \infty$. -/
@[simp, grind =]
theorem planExp_top (q θ : ℝ) : planExp q ⊤ θ = θ / q := by
  simp [planExp]

/-- Evaluation of `planExp` at finite $r \ne \infty$. -/
@[simp, grind =]
theorem planExp_of_ne_top {q : ℝ} {r : ℝ≥0∞} (hr : r ≠ ⊤) (θ : ℝ) :
    planExp q r θ = r.toReal * θ / (q * (r.toReal + θ)) := by
  simp [planExp, hr]

/-- Evaluation of `planExp` at `ENNReal.ofReal r₀` ($r_0 \ge 0$). -/
theorem planExp_ofReal {q r₀ : ℝ} (hr₀ : 0 ≤ r₀) (θ : ℝ) :
    planExp q (ENNReal.ofReal r₀) θ = r₀ * θ / (q * (r₀ + θ)) := by
  simp [planExp, ENNReal.toReal_ofReal hr₀]

/-- Evaluation of `planExp` at $r = 1$. -/
theorem planExp_one (q θ : ℝ) : planExp q 1 θ = θ / (q * (1 + θ)) := by
  simp [planExp]

/-- Strict positivity of `planExp q r θ` when $q > 0$, $r \ge 1$, and $\theta > 0$. -/
theorem planExp_pos {q : ℝ} {r : ℝ≥0∞} {θ : ℝ} (hq : 0 < q) (hr : 1 ≤ r) (hθ : 0 < θ) :
    0 < planExp q r θ := by
  by_cases htop : r = ⊤
  · rw [htop, planExp_top]
    positivity
  · rw [planExp_of_ne_top htop]
    have hr_pos : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hr).ne' htop
    positivity

/-- Upper bound `planExp q r θ ≤ 1` when $q \ge 1$, $r \ge 1$, and $\theta \in (0, 1]$. -/
theorem planExp_le_one {q : ℝ} {r : ℝ≥0∞} {θ : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) : planExp q r θ ≤ 1 := by
  by_cases htop : r = ⊤
  · rw [htop, planExp_top, div_le_one (zero_lt_one.trans_le hq)]
    exact hθ₁.trans hq
  · rw [planExp_of_ne_top htop]
    have hr_pos : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hr).ne' htop
    rw [div_le_one (by positivity)]
    nlinarith

/-- Membership `planExp q r θ ∈ Set.Ioc 0 1` when $q \ge 1$, $r \ge 1$, and $\theta \in (0, 1]$. -/
theorem planExp_mem_Ioc {q : ℝ} {r : ℝ≥0∞} {θ : ℝ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hθ₀ : 0 < θ) (hθ₁ : θ ≤ 1) : planExp q r θ ∈ Set.Ioc 0 1 :=
  ⟨planExp_pos (zero_lt_one.trans_le hq) hr hθ₀, planExp_le_one hq hr hθ₀ hθ₁⟩

/-! ### 2. Upper Ahlfors Regularity Condition $A(M, \theta)$ -/

/-- Upper Ahlfors measure condition $A(M, \theta)$ on $\mathbb{R}^d$: $\rho$ is a probability
measure with finite second moment, $M > 0$, $\theta \in (0, 1]$, and
$\rho(B_\eta(x)) \le M \eta^{d - 1 + \theta}$ for every $x \in \mathbb{R}^d$ and $\eta > 0$. -/
def IsUpperAhlforsMeasure {d : ℕ} (M θ : ℝ)
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsProbabilityMeasure ρ ∧ TauCeti.HasFiniteMoment 2 ρ ∧ 0 < M ∧ 0 < θ ∧ θ ≤ 1 ∧
    ∀ (x : EuclideanSpace ℝ (Fin d)) {η : ℝ}, 0 < η →
      ρ (Metric.ball x η) ≤ ENNReal.ofReal (M * η ^ ((d : ℝ) - 1 + θ))

/-- Definitional unfolding of `IsUpperAhlforsMeasure`. -/
theorem isUpperAhlforsMeasure_def {d : ℕ} (M θ : ℝ)
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) :
    IsUpperAhlforsMeasure M θ ρ =
      (IsProbabilityMeasure ρ ∧ TauCeti.HasFiniteMoment 2 ρ ∧ 0 < M ∧ 0 < θ ∧ θ ≤ 1 ∧
        ∀ (x : EuclideanSpace ℝ (Fin d)) {η : ℝ}, 0 < η →
          ρ (Metric.ball x η) ≤ ENNReal.ofReal (M * η ^ ((d : ℝ) - 1 + θ))) := by rfl

/-- Logical characterization of `IsUpperAhlforsMeasure`. -/
@[grind =]
theorem isUpperAhlforsMeasure_iff {d : ℕ} {M θ : ℝ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} :
    IsUpperAhlforsMeasure M θ ρ ↔
      IsProbabilityMeasure ρ ∧ TauCeti.HasFiniteMoment 2 ρ ∧ 0 < M ∧ 0 < θ ∧ θ ≤ 1 ∧
        ∀ (x : EuclideanSpace ℝ (Fin d)) {η : ℝ}, 0 < η →
          ρ (Metric.ball x η) ≤ ENNReal.ofReal (M * η ^ ((d : ℝ) - 1 + θ)) := by rfl

/-- Probability-measure projection of `IsUpperAhlforsMeasure`. -/
theorem IsUpperAhlforsMeasure.isProbabilityMeasure {d : ℕ} {M θ : ℝ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} (h : IsUpperAhlforsMeasure M θ ρ) :
    IsProbabilityMeasure ρ := by exact h.1

/-- Finite-second-moment projection of `IsUpperAhlforsMeasure`. -/
theorem IsUpperAhlforsMeasure.hasFiniteMoment {d : ℕ} {M θ : ℝ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} (h : IsUpperAhlforsMeasure M θ ρ) :
    TauCeti.HasFiniteMoment 2 ρ := by exact h.2.1

/-- Strict positivity $M > 0$ from `IsUpperAhlforsMeasure`. -/
theorem IsUpperAhlforsMeasure.M_pos {d : ℕ} {M θ : ℝ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} (h : IsUpperAhlforsMeasure M θ ρ) : 0 < M := by
  exact h.2.2.1

/-- Strict positivity $\theta > 0$ from `IsUpperAhlforsMeasure`. -/
theorem IsUpperAhlforsMeasure.θ_pos {d : ℕ} {M θ : ℝ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} (h : IsUpperAhlforsMeasure M θ ρ) : 0 < θ := by
  exact h.2.2.2.1

/-- Upper bound $\theta \le 1$ from `IsUpperAhlforsMeasure`. -/
theorem IsUpperAhlforsMeasure.θ_le_one {d : ℕ} {M θ : ℝ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} (h : IsUpperAhlforsMeasure M θ ρ) : θ ≤ 1 := by
  exact h.2.2.2.2.1

/-- Open-ball upper bound $\rho(B_\eta(x)) \le M \eta^{d - 1 + \theta}$ for $\eta > 0$. -/
theorem IsUpperAhlforsMeasure.measure_ball_le {d : ℕ} {M θ : ℝ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} (h : IsUpperAhlforsMeasure M θ ρ)
    (x : EuclideanSpace ℝ (Fin d)) {η : ℝ} (hη : 0 < η) :
    ρ (Metric.ball x η) ≤ ENNReal.ofReal (M * η ^ ((d : ℝ) - 1 + θ)) := by
  exact h.2.2.2.2.2 x hη

/-- Closed-ball upper bound $\rho(\overline{B}_\eta(x)) \le M \eta^{d - 1 + \theta}$ with the exact
same constant $M$, deduced by approximating $\overline{B}_\eta(x) \subseteq B_{\eta + 1/(n+1)}(x)$
as $n \to \infty$. -/
theorem IsUpperAhlforsMeasure.measure_closedBall_le {d : ℕ} {M θ : ℝ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} (h : IsUpperAhlforsMeasure M θ ρ)
    (x : EuclideanSpace ℝ (Fin d)) {η : ℝ} (hη : 0 < η) :
    ρ (Metric.closedBall x η) ≤ ENNReal.ofReal (M * η ^ ((d : ℝ) - 1 + θ)) := by
  let s : ℝ := (d : ℝ) - 1 + θ
  let r : ℕ → ℝ := fun n ↦ η + 1 / ((n : ℝ) + 1)
  have hr_tendsto : Tendsto r atTop (𝓝 η) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [r] using (tendsto_const_nhds (x := η)).add hinv
  have hcont : ContinuousAt (fun t : ℝ ↦ ENNReal.ofReal (M * t ^ s)) η :=
    ENNReal.continuous_ofReal.continuousAt.comp
      (continuousAt_const.mul (Real.continuousAt_rpow_const η s (Or.inl hη.ne')))
  have hle : ∀ n : ℕ, ρ (Metric.closedBall x η) ≤ ENNReal.ofReal (M * r n ^ s) := fun n ↦ by
    have hr_pos : 0 < r n := by positivity
    have hlt : η < r n := lt_add_of_pos_right η (by positivity)
    exact (measure_mono (Metric.closedBall_subset_ball hlt)).trans (h.measure_ball_le x hr_pos)
  exact ge_of_tendsto (hcont.tendsto.comp hr_tendsto) (Eventually.of_forall hle)

/-- Real-valued closed-ball upper bound $\rho(\overline{B}_\eta(x)) \le M \eta^{d - 1 + \theta}$. -/
theorem IsUpperAhlforsMeasure.measureReal_closedBall_le {d : ℕ} {M θ : ℝ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} (h : IsUpperAhlforsMeasure M θ ρ)
    (x : EuclideanSpace ℝ (Fin d)) {η : ℝ} (hη : 0 < η) :
    ρ.real (Metric.closedBall x η) ≤ M * η ^ ((d : ℝ) - 1 + θ) := by
  have hM := h.M_pos
  have hnn : 0 ≤ M * η ^ ((d : ℝ) - 1 + θ) := by positivity
  rw [measureReal_def, ← ENNReal.toReal_ofReal hnn]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.measure_closedBall_le x hη)

/-- If $\rho(\overline{B}_R(x_0)) = 1$ for $R > 0$ and $\rho$ satisfies $A(M, \theta)$, then
$1 \le M R^{d - 1 + \theta}$. -/
theorem IsUpperAhlforsMeasure.one_le_mul_rpow_of_closedBall {d : ℕ} {M θ : ℝ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} (h : IsUpperAhlforsMeasure M θ ρ)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ} (hR : 0 < R)
    (hfull : ρ (Metric.closedBall x₀ R) = 1) :
    1 ≤ M * R ^ ((d : ℝ) - 1 + θ) := by
  have hle := h.measure_closedBall_le x₀ hR
  rw [hfull] at hle
  exact ENNReal.one_le_ofReal.mp hle

/-- Bridge from `IsUpperAhlforsMeasure M θ ρ` to `MeasureTheory.IsUpperAhlforsRegularWith`. -/
theorem IsUpperAhlforsMeasure.isUpperAhlforsRegularWith {d : ℕ} {M θ : ℝ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} (h : IsUpperAhlforsMeasure M θ ρ) :
    MeasureTheory.IsUpperAhlforsRegularWith ((d : ℝ) - 1 + θ) ⟨M, h.M_pos.le⟩ ρ := by
  refine ⟨Subtype.mk_lt_mk.mpr h.M_pos, fun x r hr ↦ ?_⟩
  have hle : ρ (Metric.closedBall x r) ≤
      ENNReal.ofReal M * ENNReal.ofReal (r ^ ((d : ℝ) - 1 + θ)) :=
    (h.measure_closedBall_le x hr).trans_eq (ENNReal.ofReal_mul h.M_pos.le)
  have hrp : ENNReal.ofReal (r ^ ((d : ℝ) - 1 + θ)) = ENNReal.ofReal r ^ ((d : ℝ) - 1 + θ) :=
    (ENNReal.ofReal_rpow_of_pos hr).symm
  have hMnn : ENNReal.ofReal M = ENNReal.ofNNReal ⟨M, h.M_pos.le⟩ :=
    ENNReal.ofReal_eq_coe_nnreal h.M_pos.le
  exact hle.trans_eq (by rw [hrp, hMnn])

/-- Every measure satisfying $A(M, \theta)$ in dimension $d \ge 1$ vanishes on Lipschitz
hypersurface graphs (`MeasureTheory.VanishesOnLipschitzGraphs`). -/
theorem IsUpperAhlforsMeasure.vanishesOnLipschitzGraphs {d : ℕ} {M θ : ℝ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} (h : IsUpperAhlforsMeasure M θ ρ) (hd : 1 ≤ d) :
    MeasureTheory.VanishesOnLipschitzGraphs ρ := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hdim : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := hfin.symm ▸ hd
  have hQ : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) - 1 < (d : ℝ) - 1 + θ := by
    rw [hfin]
    linarith [h.θ_pos]
  exact h.isUpperAhlforsRegularWith.vanishesOnLipschitzGraphs hdim hQ

/-- Translation invariance of `IsUpperAhlforsMeasure` under `(· + c)`. -/
theorem IsUpperAhlforsMeasure.map_add_right {d : ℕ} {M θ : ℝ}
    {ρ : Measure (EuclideanSpace ℝ (Fin d))} (h : IsUpperAhlforsMeasure M θ ρ)
    (c : EuclideanSpace ℝ (Fin d)) :
    IsUpperAhlforsMeasure M θ (ρ.map (· + c)) := by
  have _ : IsProbabilityMeasure ρ := h.isProbabilityMeasure
  have hm : Measurable (· + c : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :=
    measurable_id.add_const c
  refine ⟨inferInstance, ?_, h.M_pos, h.θ_pos, h.θ_le_one, fun x η hη ↦ ?_⟩
  · have hmem_id : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2
        (ρ.map (· + c)) := by
      have hed : AEStronglyMeasurable
          (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ρ.map (· + c)) :=
        measurable_id.aestronglyMeasurable
      rw [memLp_map_measure_iff hed hm.aemeasurable]
      exact h.hasFiniteMoment.memLp_id.add (memLp_const c)
    exact (TauCeti.hasFiniteMoment_iff_memLp_edist (x := 0)
      (measurable_const.edist measurable_id).aestronglyMeasurable).mpr <| by
        simpa only [edist_zero_left, ← eNorm_eq_nnNorm, id_eq] using hmem_id.eNorm
  · rw [Measure.map_apply hm measurableSet_ball]
    have hpre : (· + c) ⁻¹' Metric.ball x η = Metric.ball (x - c) η := by
      ext z
      simp [Metric.mem_ball, dist_eq_norm]
    rw [hpre]
    exact h.measure_ball_le (x - c) hη

/-! ### 3. Supported Probability Measures -/

/-- Predicate `μ ∈ P(E)` asserting that `μ` is a probability measure assigning zero mass to `Eᶜ`. -/
def IsSupportedProbOn {α : Type*} [MeasurableSpace α] (E : Set α) (μ : Measure α) : Prop :=
  IsProbabilityMeasure μ ∧ μ Eᶜ = 0

/-- Definitional unfolding of `IsSupportedProbOn`. -/
theorem isSupportedProbOn_def {α : Type*} [MeasurableSpace α] (E : Set α) (μ : Measure α) :
    IsSupportedProbOn E μ = (IsProbabilityMeasure μ ∧ μ Eᶜ = 0) := by rfl

/-- Logical characterization of `IsSupportedProbOn`. -/
@[grind =]
theorem isSupportedProbOn_iff {α : Type*} [MeasurableSpace α] {E : Set α} {μ : Measure α} :
    IsSupportedProbOn E μ ↔ IsProbabilityMeasure μ ∧ μ Eᶜ = 0 := by rfl

/-- Probability-measure projection of `IsSupportedProbOn`. -/
theorem IsSupportedProbOn.isProbabilityMeasure {α : Type*} [MeasurableSpace α] {E : Set α}
    {μ : Measure α} (h : IsSupportedProbOn E μ) : IsProbabilityMeasure μ := by exact h.1

/-- Null-complement projection of `IsSupportedProbOn`. -/
theorem IsSupportedProbOn.measure_compl_eq_zero {α : Type*} [MeasurableSpace α] {E : Set α}
    {μ : Measure α} (h : IsSupportedProbOn E μ) : μ Eᶜ = 0 := by exact h.2

/-- Almost-everywhere membership `∀ᵐ x ∂μ, x ∈ E` from `IsSupportedProbOn E μ`. -/
theorem IsSupportedProbOn.ae_mem {α : Type*} [MeasurableSpace α] {E : Set α}
    {μ : Measure α} (h : IsSupportedProbOn E μ) : ∀ᵐ x ∂μ, x ∈ E := by
  exact mem_ae_iff.mpr h.2

/-- Any set supporting a probability measure is nonempty. -/
theorem IsSupportedProbOn.nonempty {α : Type*} [MeasurableSpace α] {E : Set α}
    {μ : Measure α} (h : IsSupportedProbOn E μ) : E.Nonempty := by
  have _ := h.isProbabilityMeasure
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  subst hemp
  have h1 : μ Set.univ = 1 := measure_univ
  have h0 : μ Set.univ = 0 := by simpa using h.2
  exact zero_ne_one (h0.symm.trans h1)

/-- Full-mass evaluation `μ E = 1` when `E` is measurable. -/
theorem IsSupportedProbOn.measure_eq_one {α : Type*} [MeasurableSpace α] {E : Set α}
    {μ : Measure α} (h : IsSupportedProbOn E μ) (hE : MeasurableSet E) : μ E = 1 := by
  have _ := h.isProbabilityMeasure
  exact prob_compl_eq_zero_iff hE |>.mp h.2

/-- Restriction identity `μ.restrict E = μ` from `IsSupportedProbOn E μ`. -/
theorem IsSupportedProbOn.restrict_eq_self {α : Type*} [MeasurableSpace α] {E : Set α}
    {μ : Measure α} (h : IsSupportedProbOn E μ) : μ.restrict E = μ :=
  Measure.restrict_eq_self_of_ae_mem h.ae_mem

/-- Monotonicity of `IsSupportedProbOn` in the carrier set. -/
theorem IsSupportedProbOn.mono {α : Type*} [MeasurableSpace α] {E₁ E₂ : Set α}
    {μ : Measure α} (h : IsSupportedProbOn E₁ μ) (hsub : E₁ ⊆ E₂) :
    IsSupportedProbOn E₂ μ := by
  exact ⟨h.1, measure_mono_null (compl_subset_compl.mpr hsub) h.2⟩

/-- For closed `E` in a second-countable space, `IsSupportedProbOn E μ` is equivalent to
`IsProbabilityMeasure μ ∧ μ.support ⊆ E`. -/
theorem isSupportedProbOn_iff_support_subset {α : Type*} [TopologicalSpace α]
    [SecondCountableTopology α] [MeasurableSpace α]
    {E : Set α} (hE : IsClosed E) {μ : Measure α} :
    IsSupportedProbOn E μ ↔ IsProbabilityMeasure μ ∧ μ.support ⊆ E := by
  rw [isSupportedProbOn_iff, and_congr_right_iff]
  intro _
  constructor
  · intro hc
    exact Measure.support_subset_of_isClosed hE (by simpa [mem_ae_iff] using hc)
  · intro hsub
    exact measure_mono_null (Set.compl_subset_compl.mpr hsub) Measure.measure_compl_support

/-- Support inclusion `μ.support ⊆ E` when `E` is closed and `IsSupportedProbOn E μ`. -/
theorem IsSupportedProbOn.support_subset {α : Type*} [TopologicalSpace α]
    [SecondCountableTopology α] [MeasurableSpace α]
    {E : Set α} {μ : Measure α} (h : IsSupportedProbOn E μ) (hE : IsClosed E) :
    μ.support ⊆ E :=
  ((isSupportedProbOn_iff_support_subset hE).mp h).2

/-- A probability measure supported on a bounded set has finite $p$-th moments for every $p$. -/
theorem IsSupportedProbOn.hasFiniteMoment {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {E : Set α} {μ : Measure α}
    (h : IsSupportedProbOn E μ) (hE : Bornology.IsBounded E) (p : ℝ≥0∞) :
    TauCeti.HasFiniteMoment p μ := by
  have _ := h.isProbabilityMeasure
  obtain ⟨x₀, -⟩ := h.nonempty
  exact TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x₀ hE h.ae_mem

/-- Pushforward of a supported probability measure along an a.e.-measurable map sending `E` into a
measurable set `F`. -/
theorem IsSupportedProbOn.map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {E : Set α} {F : Set β} {μ : Measure α} (h : IsSupportedProbOn E μ)
    {f : α → β} (hf : AEMeasurable f μ) (hmaps : Set.MapsTo f E F) (hF : MeasurableSet F) :
    IsSupportedProbOn F (μ.map f) := by
  have _ := h.isProbabilityMeasure
  refine ⟨inferInstance, ?_⟩
  rw [Measure.map_apply_of_aemeasurable hf hF.compl]
  have hsub : f ⁻¹' Fᶜ ⊆ Eᶜ := fun x hx hxE ↦ hx (hmaps hxE)
  exact measure_mono_null hsub h.2

/-- Any coupling of `ρ ∈ P(X)` and `μ ∈ P(Y)` belongs to `P(X ×ˢ Y)`. -/
theorem IsSupportedProbOn.prod_of_isCoupling {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {X : Set α} {Y : Set β} {ρ : Measure α} {μ : Measure β} {γ : Measure (α × β)}
    (hγ : TauCeti.IsCoupling γ ρ μ) (hρ : IsSupportedProbOn X ρ) (hμ : IsSupportedProbOn Y μ) :
    IsSupportedProbOn (X ×ˢ Y) γ := by
  have _ := hρ.isProbabilityMeasure
  refine ⟨hγ.isProbabilityMeasure, ?_⟩
  rw [← compl_mem_ae_iff, compl_compl]
  filter_upwards [hγ.measurePreserving_fst.quasiMeasurePreserving.ae hρ.ae_mem,
    hγ.measurePreserving_snd.quasiMeasurePreserving.ae hμ.ae_mem] with z hz₁ hz₂
  exact ⟨hz₁, hz₂⟩

/-- In positive dimension $d \ge 1$, any set $X$ supporting a measure satisfying $A(M, \theta)$
contains at least two distinct points. -/
theorem IsUpperAhlforsMeasure.exists_ne_of_isSupportedProbOn {d : ℕ} {M θ : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {ρ : Measure (EuclideanSpace ℝ (Fin d))}
    (h : IsUpperAhlforsMeasure M θ ρ) (hd : 1 ≤ d) (hsupp : IsSupportedProbOn X ρ) :
    ∃ x ∈ X, ∃ y ∈ X, x ≠ y := by
  by_contra hall
  push Not at hall
  obtain ⟨x₀, hx₀⟩ := hsupp.nonempty
  have hsub : X ⊆ {x₀} := fun x hx ↦ Set.mem_singleton_iff.mpr (hall x hx x₀ hx₀)
  let s : ℝ := (d : ℝ) - 1 + θ
  have hs_pos : 0 < s := by
    have hd_cast : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    linarith [h.θ_pos]
  have hle : ∀ n : ℕ, 1 ≤ M * (1 / ((n : ℝ) + 1)) ^ s := fun n ↦ by
    have hr_pos : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    have hball_supp : IsSupportedProbOn (Metric.closedBall x₀ (1 / ((n : ℝ) + 1))) ρ :=
      hsupp.mono (hsub.trans (Set.singleton_subset_iff.mpr (Metric.mem_closedBall_self hr_pos.le)))
    exact h.one_le_mul_rpow_of_closedBall hr_pos
      (hball_supp.measure_eq_one measurableSet_closedBall)
  have htend : Tendsto (fun n : ℕ ↦ M * (1 / ((n : ℝ) + 1)) ^ s) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hrpow : ContinuousAt (fun t : ℝ ↦ t ^ s) 0 :=
      Real.continuousAt_rpow_const 0 s (Or.inr hs_pos.le)
    simpa [Real.zero_rpow hs_pos.ne'] using (hrpow.tendsto.comp hinv).const_mul M
  linarith [ge_of_tendsto htend (Eventually.of_forall hle)]

/-- In positive dimension $d \ge 1$, any bounded set $X$ supporting a measure satisfying
$A(M, \theta)$ has strictly positive diameter `0 < Metric.diam X` and radius `0 < setRadius X`. -/
theorem IsUpperAhlforsMeasure.diam_and_setRadius_pos {d : ℕ} {M θ : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : Bornology.IsBounded X)
    {ρ : Measure (EuclideanSpace ℝ (Fin d))}
    (h : IsUpperAhlforsMeasure M θ ρ) (hd : 1 ≤ d) (hsupp : IsSupportedProbOn X ρ) :
    0 < Metric.diam X ∧ 0 < setRadius X := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h.exists_ne_of_isSupportedProbOn hd hsupp
  have hdiam : 0 < Metric.diam X :=
    (dist_pos.mpr hxy).trans_le (Metric.dist_le_diam_of_mem hX hx hy)
  exact ⟨hdiam, by linarith [diam_le_two_mul_setRadius hX]⟩

end Papers.arxiv_2609_35574
