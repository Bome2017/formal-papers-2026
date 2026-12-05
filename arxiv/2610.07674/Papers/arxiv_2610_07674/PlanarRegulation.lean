module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clinton Enwerem, Saleh Kemal, John S.
   Baras, Calin Belta, "Belief-Informed Hybrid Control with Almost-Sure Target-Set Convergence",
   arXiv:2610.07674 (v1), https://arxiv.org/abs/2610.07674v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07674.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.Kernel.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Planar Regulation with Unknown Control Direction

This module formalizes Section 5.1 of Enwerem, Kemal, Baras, and Belta (`arXiv:2610.07674v1`),
analyzing the planar hybrid system $\dot{x} = \omega J x + \theta u$ with unknown control-direction
sign $\theta \in \{-1, +1\}$ and four radial feedback modes.

## Main declarations

- `PlanarDirection`, `PlanarMode`, `planarGain`, `planarFlow`, `hasDerivAt_planarFlow`, &
  `normSq_planarFlow`: continuous-time planar rotational-radial dynamics and exact flow.
- `planarTarget`, `planarV`, & `planar_isTargetProgress`: verification of `IsTargetProgress`
  for $\mathcal{A} = \{(x, q) : x = 0\}$ and $V(x, q) = \|x\|^2$.
- `planarPsi`, `planarKernel`, `planarStep_identifiable`, & `planar_bayesUpdate_identifiable`:
  noiseless discrete transition kernel at $h = 1$ and single-step identifiability of $\theta$.
- `nominal_oneStep_k1_noAdmissible`, `nominal_twoStep_score_eq`,
  `planarClosedLoop_recursively_feasible`, `planarClosedLoop_exact_solution`,
  `nominal_infinite_sum_bound`, & `nominal_first_entry_at_11`: complete analysis of the nominal
  instance $(p, \beta) = (0.5, 0.12)$.
- `comparison_example_oneStep_vs_twoStep`: comparison at $(p, \beta) = (0.6, 0.13)$ showing
  one-step dead-end versus two-step recursive feasibility.

## Source correspondence

- `main_arxiv.tex`:
  `PlanarDirection`, `PlanarMode`, `planarGain`, `planarFlow`, `hasDerivAt_planarFlow`,
  `normSq_planarFlow`, `planar_isTargetProgress`, `planarStep_identifiable`.
- `main_arxiv.tex`:
  `nominal_twoStep_score_eq`, `planarClosedLoop_recursively_feasible`,
  `planarClosedLoop_exact_solution`, `nominal_infinite_sum_bound`, `nominal_first_entry_at_11`,
  `comparison_example_oneStep_vs_twoStep`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_07674

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

section PlanarDynamics

/-- Unknown control-direction sign $\theta \in \{-1, +1\}$. -/
inductive PlanarDirection where
  | neg
  | pos
  deriving DecidableEq, Repr

instance : Fintype PlanarDirection where
  elems := {.neg, .pos}
  complete x := by cases x <;> simp

instance : MeasurableSpace PlanarDirection := ⊤
instance : MeasurableSingletonClass PlanarDirection := ⟨fun _ ↦ trivial⟩

/-- Real numerical value $\theta \in \{-1, +1\}$ of a `PlanarDirection`. -/
@[expose] def PlanarDirection.val : PlanarDirection → ℝ
  | .neg => -1
  | .pos => 1

@[simp] lemma PlanarDirection.val_neg : PlanarDirection.neg.val = -1 := rfl
@[simp] lemma PlanarDirection.val_pos : PlanarDirection.pos.val = 1 := rfl

lemma PlanarDirection.val_injective : Function.Injective PlanarDirection.val := by
  intro θ₁ θ₂ h
  cases θ₁ <;> cases θ₂ <;> simp at h ⊢ <;> norm_num at h

/-- Four discrete radial feedback modes $\{q_{\mathrm{hold}}, q_{\mathrm{test}}, q_-, q_+\}$. -/
inductive PlanarMode where
  | hold
  | test
  | gainNeg
  | gainPos
  deriving DecidableEq, Repr

instance : Fintype PlanarMode where
  elems := {.hold, .test, .gainNeg, .gainPos}
  complete x := by cases x <;> simp

instance : MeasurableSpace PlanarMode := ⊤
instance : MeasurableSingletonClass PlanarMode := ⟨fun _ ↦ trivial⟩

/-- Radial feedback gain $g_q \in \{0, -0.05, -0.5, 0.5\}$ (`eq:planar-gains`). -/
@[expose] def planarGain : PlanarMode → ℝ
  | .hold => 0
  | .test => -0.05
  | .gainNeg => -0.5
  | .gainPos => 0.5

@[simp] lemma planarGain_hold : planarGain .hold = 0 := rfl
@[simp] lemma planarGain_test : planarGain .test = -0.05 := rfl
@[simp] lemma planarGain_gainNeg : planarGain .gainNeg = -0.5 := rfl
@[simp] lemma planarGain_gainPos : planarGain .gainPos = 0.5 := rfl

/-- Ordered catalog of candidate actions for the planar benchmark. -/
@[expose] def planarCatalog : List PlanarMode := [.hold, .test, .gainNeg, .gainPos]

lemma planarCatalog_def : planarCatalog = [.hold, .test, .gainNeg, .gainPos] := rfl

/-- Squared Euclidean norm $\|x\|^2 = x_1^2 + x_2^2$ on $\mathbb{R}^2$. -/
@[expose] def planarNormSq (x : ℝ × ℝ) : ℝ := x.1 ^ 2 + x.2 ^ 2

@[simp] lemma planarNormSq_apply (x : ℝ × ℝ) : planarNormSq x = x.1 ^ 2 + x.2 ^ 2 := rfl

lemma planarNormSq_nonneg (x : ℝ × ℝ) : 0 ≤ planarNormSq x := by
  rw [planarNormSq_apply]; positivity

lemma planarNormSq_eq_zero_iff (x : ℝ × ℝ) : planarNormSq x = 0 ↔ x = (0, 0) := by
  rw [planarNormSq_apply]
  refine ⟨fun h ↦ Prod.ext (by nlinarith [sq_nonneg x.1, sq_nonneg x.2])
    (by nlinarith [sq_nonneg x.1, sq_nonneg x.2]), ?_⟩
  rintro rfl; norm_num

lemma planarNormSq_pos_iff (x : ℝ × ℝ) : 0 < planarNormSq x ↔ x ≠ (0, 0) := by
  rw [ne_eq, ← planarNormSq_eq_zero_iff]
  exact ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (planarNormSq_nonneg x) (Ne.symm h)⟩

lemma planarNormSq_smul (c : ℝ) (x : ℝ × ℝ) : planarNormSq (c • x) = c ^ 2 * planarNormSq x := by
  change (c * x.1) ^ 2 + (c * x.2) ^ 2 = c ^ 2 * (x.1 ^ 2 + x.2 ^ 2); ring

private noncomputable def toEuclid2 (x : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x.1, x.2]

private lemma norm_toEuclid2 (x : ℝ × ℝ) : ‖toEuclid2 x‖ = Real.sqrt (planarNormSq x) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [toEuclid2, planarNormSq_apply]

private lemma dist_toEuclid2 (x y : ℝ × ℝ) :
    dist (toEuclid2 x) (toEuclid2 y) = Real.sqrt (planarNormSq (x.1 - y.1, x.2 - y.2)) := by
  rw [dist_eq_norm]
  have hsub : toEuclid2 x - toEuclid2 y = toEuclid2 (x.1 - y.1, x.2 - y.2) := by
    ext i; fin_cases i <;> simp [toEuclid2]
  rw [hsub, norm_toEuclid2]

/-- Hybrid state $s = (x, q) \in \mathbb{R}^2 \times \mathcal{Q}$ of the planar system, equipped
with Euclidean distance on $x$ and discrete distance on $q$. -/
@[expose] def PlanarState := (ℝ × ℝ) × PlanarMode

noncomputable instance : PseudoMetricSpace PlanarState where
  dist s₁ s₂ :=
    max (Real.sqrt (planarNormSq (s₁.1.1 - s₂.1.1, s₁.1.2 - s₂.1.2)))
      (if s₁.2 = s₂.2 then 0 else 1)
  dist_self s := by simp [planarNormSq_apply]
  dist_comm s₁ s₂ := by
    congr 1
    · congr 1; simp only [planarNormSq_apply]; ring
    · simp only [eq_comm]
  dist_triangle s₁ s₂ s₃ := by
    have h1 : Real.sqrt (planarNormSq (s₁.1.1 - s₃.1.1, s₁.1.2 - s₃.1.2)) ≤
        Real.sqrt (planarNormSq (s₁.1.1 - s₂.1.1, s₁.1.2 - s₂.1.2)) +
          Real.sqrt (planarNormSq (s₂.1.1 - s₃.1.1, s₂.1.2 - s₃.1.2)) := by
      rw [← dist_toEuclid2, ← dist_toEuclid2, ← dist_toEuclid2]; exact dist_triangle _ _ _
    have h2 : (if s₁.2 = s₃.2 then (0 : ℝ) else 1) ≤
        (if s₁.2 = s₂.2 then 0 else 1) + (if s₂.2 = s₃.2 then 0 else 1) := by
      split_ifs <;> simp_all
    exact max_le (le_trans h1 (add_le_add (le_max_left _ _) (le_max_left _ _)))
      (le_trans h2 (add_le_add (le_max_right _ _) (le_max_right _ _)))

instance : MeasurableSpace PlanarState :=
  (inferInstance : MeasurableSpace ((ℝ × ℝ) × PlanarMode))

instance : MeasurableSingletonClass PlanarState :=
  (inferInstance : MeasurableSingletonClass ((ℝ × ℝ) × PlanarMode))

/-- Natural drift angular velocity $\omega = 0.4\,\mathrm{rad/s}$. -/
@[expose] def ω₀ : ℝ := 0.4

/-- Skew-symmetric matrix action $J x = (-x_2, x_1)$. -/
@[expose] def J_mul (x : ℝ × ℝ) : ℝ × ℝ := (-x.2, x.1)

@[simp] lemma J_mul_apply (x : ℝ × ℝ) : J_mul x = (-x.2, x.1) := rfl

/-- Planar rotation $R(\varphi) x = \exp(\varphi J) x$. -/
@[expose] noncomputable def rot2D (φ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos φ * x.1 - Real.sin φ * x.2, Real.sin φ * x.1 + Real.cos φ * x.2)

@[simp] lemma rot2D_apply (φ : ℝ) (x : ℝ × ℝ) :
    rot2D φ x = (Real.cos φ * x.1 - Real.sin φ * x.2, Real.sin φ * x.1 + Real.cos φ * x.2) :=
  rfl

lemma rot2D_zero (x : ℝ × ℝ) : rot2D 0 x = x := by simp [rot2D_apply]

lemma rot2D_add (φ ψ : ℝ) (x : ℝ × ℝ) : rot2D (φ + ψ) x = rot2D φ (rot2D ψ x) := by
  ext <;> simp only [rot2D_apply, Real.cos_add, Real.sin_add] <;> ring

lemma planarNormSq_rot2D (φ : ℝ) (x : ℝ × ℝ) : planarNormSq (rot2D φ x) = planarNormSq x := by
  simp only [planarNormSq_apply, rot2D_apply]
  have h : (Real.cos φ * x.1 - Real.sin φ * x.2) ^ 2 +
      (Real.sin φ * x.1 + Real.cos φ * x.2) ^ 2 =
      (Real.sin φ ^ 2 + Real.cos φ ^ 2) * (x.1 ^ 2 + x.2 ^ 2) := by ring
  rw [h, Real.sin_sq_add_cos_sq, one_mul]

/-- Exact continuous-time solution $x(t) = e^{\theta g t} R(\omega_0 t) x_0$ of
$\dot{x} = \omega_0 J x + \theta g x$. -/
@[expose] noncomputable def planarFlow (θ g t : ℝ) (x₀ : ℝ × ℝ) : ℝ × ℝ :=
  Real.exp (θ * g * t) • rot2D (ω₀ * t) x₀

lemma planarFlow_def (θ g t : ℝ) (x₀ : ℝ × ℝ) :
    planarFlow θ g t x₀ = Real.exp (θ * g * t) • rot2D (ω₀ * t) x₀ := rfl

@[simp] lemma planarFlow_zero (θ g : ℝ) (x₀ : ℝ × ℝ) : planarFlow θ g 0 x₀ = x₀ := by
  simp [planarFlow_def]

lemma planarFlow_add (θ g t₁ t₂ : ℝ) (x₀ : ℝ × ℝ) :
    planarFlow θ g (t₁ + t₂) x₀ = planarFlow θ g t₁ (planarFlow θ g t₂ x₀) := by
  ext <;> simp only [planarFlow_def, rot2D_apply, Prod.smul_mk, smul_eq_mul, mul_add, Real.exp_add,
    Real.cos_add, Real.sin_add] <;> ring

/-- The trajectory `planarFlow θ g · x₀` solves the planar ODE
$\dot{x}(t) = \omega_0 J x(t) + (\theta g) x(t)$ (`eq:planar-flow`). -/
theorem hasDerivAt_planarFlow (θ g : ℝ) (x₀ : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun τ ↦ planarFlow θ g τ x₀)
      (ω₀ • J_mul (planarFlow θ g t x₀) + (θ * g) • planarFlow θ g t x₀) t := by
  have hexp : HasDerivAt (fun τ ↦ Real.exp (θ * g * τ)) (Real.exp (θ * g * t) * (θ * g)) t := by
    convert (Real.hasDerivAt_exp (θ * g * t)).comp t ((hasDerivAt_id t).const_mul (θ * g)) using 1
    · ext τ; simp [mul_comm]
    · simp [mul_one]
  have hcos : HasDerivAt (fun τ ↦ Real.cos (ω₀ * τ)) (-Real.sin (ω₀ * t) * ω₀) t := by
    convert (Real.hasDerivAt_cos (ω₀ * t)).comp t ((hasDerivAt_id t).const_mul ω₀) using 1
    · ext τ; simp [mul_comm]
    · simp [mul_one]
  have hsin : HasDerivAt (fun τ ↦ Real.sin (ω₀ * τ)) (Real.cos (ω₀ * t) * ω₀) t := by
    convert (Real.hasDerivAt_sin (ω₀ * t)).comp t ((hasDerivAt_id t).const_mul ω₀) using 1
    · ext τ; simp [mul_comm]
    · simp [mul_one]
  have h1 : HasDerivAt (fun τ ↦ (planarFlow θ g τ x₀).1)
      (ω₀ • J_mul (planarFlow θ g t x₀) + (θ * g) • planarFlow θ g t x₀).1 t := by
    convert hexp.mul ((hcos.mul_const x₀.1).sub (hsin.mul_const x₀.2)) using 1
    · ext τ; simp only [planarFlow_def, rot2D_apply, Prod.smul_mk, smul_eq_mul, Pi.mul_apply,
        Pi.sub_apply]
    · simp only [planarFlow_def, rot2D_apply, J_mul_apply, Prod.fst_add, Prod.smul_mk,
        smul_eq_mul, Pi.sub_apply]; ring
  have h2 : HasDerivAt (fun τ ↦ (planarFlow θ g τ x₀).2)
      (ω₀ • J_mul (planarFlow θ g t x₀) + (θ * g) • planarFlow θ g t x₀).2 t := by
    convert hexp.mul ((hsin.mul_const x₀.1).add (hcos.mul_const x₀.2)) using 1
    · ext τ; simp only [planarFlow_def, rot2D_apply, Prod.smul_mk, smul_eq_mul, Pi.mul_apply,
        Pi.add_apply]
    · simp only [planarFlow_def, rot2D_apply, J_mul_apply, Prod.snd_add, Prod.smul_mk,
        smul_eq_mul, Pi.add_apply]; ring
  exact h1.prodMk h2

/-- Norm-squared evolution $V(x(t)) = e^{2 \theta g t} V(x_0)$ along `planarFlow`. -/
theorem normSq_planarFlow (θ g t : ℝ) (x₀ : ℝ × ℝ) :
    planarNormSq (planarFlow θ g t x₀) = Real.exp (2 * θ * g * t) * planarNormSq x₀ := by
  rw [planarFlow_def, planarNormSq_smul, planarNormSq_rot2D, ← Real.exp_nat_mul]; congr 2; ring

end PlanarDynamics

section TargetProgressVerification

/-- Target set $\mathcal{A} = \{(x, q) : x = (0, 0)\}$. -/
@[expose] def planarTarget : Set PlanarState := {s | s.1 = (0, 0)}

/-- Quadratic progress function $V(x, q) = \|x\|^2$. -/
@[expose] def planarV (s : PlanarState) : ℝ := planarNormSq s.1

@[simp] lemma planarV_apply (s : PlanarState) : planarV s = planarNormSq s.1 := rfl

lemma planarV_nonneg (s : PlanarState) : 0 ≤ planarV s := planarNormSq_nonneg s.1

lemma infDist_planarTarget_eq (s : PlanarState) :
    Metric.infDist s planarTarget = Real.sqrt (planarV s) := by
  have hne : planarTarget.Nonempty := ⟨((0, 0), .hold), rfl⟩
  apply le_antisymm
  · calc
      Metric.infDist s planarTarget ≤ dist s ((0, 0), s.2) := Metric.infDist_le_dist_of_mem rfl
      _ = Real.sqrt (planarV s) := by simp [dist, planarV, planarNormSq_apply]
  · rw [Metric.le_infDist hne]
    intro z hz
    have hz1 : z.1 = (0, 0) := hz
    calc
      Real.sqrt (planarV s) = Real.sqrt (planarNormSq (s.1.1 - z.1.1, s.1.2 - z.1.2)) := by
        simp [hz1, planarV, planarNormSq_apply]
      _ ≤ dist s z := le_max_left _ _

/-- Verification of `IsTargetProgress` (`asm:anonemp`, `eq:comparison`) for the planar system with
$\alpha_1(r) = \alpha_2(r) = r^2$. -/
theorem planar_isTargetProgress :
    IsTargetProgress planarTarget planarV (fun r ↦ r ^ 2) (fun r ↦ r ^ 2) := by
  rw [isTargetProgress_iff]
  have hne : planarTarget.Nonempty := ⟨((0, 0), .hold), rfl⟩
  have hcont : Continuous (fun s : PlanarState ↦ s.1) := by
    rw [continuous_iff_continuousAt]
    intro s
    refine Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun {s'} hlt ↦ ?_⟩
    have h1 : |s'.1.1 - s.1.1| ≤ dist s' s := by
      calc
        |s'.1.1 - s.1.1| = Real.sqrt ((s'.1.1 - s.1.1) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (planarNormSq (s'.1.1 - s.1.1, s'.1.2 - s.1.2)) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
        _ ≤ dist s' s := le_max_left _ _
    have h2 : |s'.1.2 - s.1.2| ≤ dist s' s := by
      calc
        |s'.1.2 - s.1.2| = Real.sqrt ((s'.1.2 - s.1.2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (planarNormSq (s'.1.1 - s.1.1, s'.1.2 - s.1.2)) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
        _ ≤ dist s' s := le_max_left _ _
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨lt_of_le_of_lt h1 hlt, lt_of_le_of_lt h2 hlt⟩
  have hclosed : IsClosed planarTarget := isClosed_singleton.preimage hcont
  have hK : ODE.IsClassKInf (fun r : ℝ ↦ r ^ 2) := ODE.isClassKInf_pow (by decide)
  have hmeas : Measurable planarV := by unfold planarV planarNormSq; fun_prop
  refine ⟨hne, hclosed, hK, hK, hmeas, planarV_nonneg, fun s ↦ ?_⟩
  rw [infDist_planarTarget_eq, Real.sq_sqrt (planarV_nonneg s)]
  exact ⟨le_rfl, le_rfl⟩

end TargetProgressVerification

section DiscreteKernelAndIdentifiability

/-- Deterministic one-step endpoint and duration map $\Psi_\theta(s, a) = ((x', a), 1)$ over
sampling period $h = 1$. -/
@[expose] noncomputable def planarPsi (θ : PlanarDirection) (s : PlanarState) (a : PlanarMode) :
    PlanarState × ℝ :=
  ((planarFlow θ.val (planarGain a) 1 s.1, a), 1)

@[simp] lemma planarPsi_apply (θ : PlanarDirection) (s : PlanarState) (a : PlanarMode) :
    planarPsi θ s a = ((planarFlow θ.val (planarGain a) 1 s.1, a), 1) := rfl

lemma planarV_planarPsi_fst (θ : PlanarDirection) (s : PlanarState) (a : PlanarMode) :
    planarV (planarPsi θ s a).1 = Real.exp (2 * θ.val * planarGain a) * planarV s := by
  rw [planarV_apply, planarPsi_apply, normSq_planarFlow, planarV_apply, mul_one]

/-- Noiseless Markov transition kernel $P_\theta(\mathrm{d}s', \mathrm{d}o \mid s, a) =
\delta_{\Psi_\theta(s, a)}$. -/
noncomputable def planarKernel :
    Kernel (PlanarDirection × PlanarState × PlanarMode) (PlanarState × ℝ) :=
  Kernel.deterministic (fun p ↦ planarPsi p.1 p.2.1 p.2.2) (by
    unfold planarPsi planarFlow rot2D; fun_prop)

instance : IsMarkovKernel planarKernel := by unfold planarKernel; infer_instance

/-- Single-step identifiability: for $x \ne 0$ and $g_a \ne 0$, the discrete transition outcome
uniquely determines the control-direction sign $\theta \in \{-1, +1\}$. -/
theorem planarStep_identifiable {s : PlanarState} {a : PlanarMode}
    (hx : s.1 ≠ (0, 0)) (hg : planarGain a ≠ 0) {θ₁ θ₂ : PlanarDirection}
    (heq : planarPsi θ₁ s a = planarPsi θ₂ s a) : θ₁ = θ₂ := by
  have hV := congrArg (fun y : PlanarState × ℝ ↦ planarV y.1) heq
  simp only [planarV_planarPsi_fst] at hV
  have hVpos : 0 < planarV s := (planarNormSq_pos_iff s.1).mpr hx
  have hexp : Real.exp (2 * θ₁.val * planarGain a) = Real.exp (2 * θ₂.val * planarGain a) :=
    mul_right_cancel₀ hVpos.ne' hV
  have harg := Real.exp_injective hexp
  have hval : θ₁.val = θ₂.val := by
    have hmul : θ₁.val * (2 * planarGain a) = θ₂.val * (2 * planarGain a) := by linarith
    exact mul_right_cancel₀ (mul_ne_zero two_ne_zero hg) hmul
  exact PlanarDirection.val_injective hval

/-- Applying any nonzero-gain action (such as `test`) at $x \ne 0$ concentrates the atomic Bayes
posterior onto the true parameter $\theta$ in a single step (`eq:atomic-likelihood`). -/
theorem planar_bayesUpdate_identifiable (b : Measure PlanarDirection) [IsFiniteMeasure b]
    {s : PlanarState} {a : PlanarMode} (hx : s.1 ≠ (0, 0)) (hg : planarGain a ≠ 0)
    {θ : PlanarDirection} (hb0 : b {θ} ≠ 0) :
    bayesUpdate (atomicLikelihood planarPsi) b s a (planarPsi θ s a).1 (planarPsi θ s a).2 =
      Measure.dirac θ :=
  bayesUpdate_atomicLikelihood_unique planarPsi b rfl
    (fun _ hi ↦ (planarStep_identifiable hx hg hi).symm) hb0

end DiscreteKernelAndIdentifiability

section AdmissibilityAndLookaheadCalculations

/-- Decrease fraction $c = 0.1$ ($\rho = 1 - c = 0.9$). -/
@[expose] def planarC : ℝ := 0.1

/-- Zero stage cost $L(s, a, s') = 0$. -/
@[expose] def planarL : PlanarState → PlanarMode → PlanarState → ℝ := fun _ _ _ ↦ 0

/-- Terminal weight $\gamma = 1$. -/
@[expose] def planarGamma : ℝ := 1

/-- Unconstrained mode availability $\mathcal{U}(s) = \mathrm{univ}$. -/
@[expose] def planarU : PlanarState → Set PlanarMode := fun _ ↦ Set.univ

/-- Initial state $s_0 = ((1, 0), q_{\mathrm{hold}})$ with $V(s_0) = 1$. -/
@[expose] def planarS₀ : PlanarState := ((1, 0), .hold)

lemma planarV_planarS₀ : planarV planarS₀ = 1 := by
  rw [planarV_apply, planarS₀, planarNormSq_apply]; norm_num

private lemma planarS₀_fst_ne_zero : planarS₀.1 ≠ (0, 0) := by simp [planarS₀]

/-- Parameter belief $b_0 = p\,\delta_{-1} + (1 - p)\,\delta_{+1}$ with $p = b_0(-1) \in [0, 1]$. -/
noncomputable def planarPrior (p : ℝ) : Measure PlanarDirection :=
  ENNReal.ofReal p • Measure.dirac .neg + ENNReal.ofReal (1 - p) • Measure.dirac .pos

lemma planarPrior_apply_neg (p : ℝ) : planarPrior p {.neg} = ENNReal.ofReal p := by
  simp [planarPrior]

lemma planarPrior_apply_pos (p : ℝ) : planarPrior p {.pos} = ENNReal.ofReal (1 - p) := by
  simp [planarPrior]

lemma planarPrior_isProbabilityMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (planarPrior p) := by
  refine ⟨?_⟩
  simp only [planarPrior, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    mul_one]
  rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]

/-- Contracting high-gain feedback mode matched to $\theta \in \{-1, +1\}$:
$q_+$ for $\theta = -1$ and $q_-$ for $\theta = +1$. -/
@[expose] def optimalMode : PlanarDirection → PlanarMode
  | .neg => .gainPos
  | .pos => .gainNeg

@[simp] lemma optimalMode_neg : optimalMode .neg = .gainPos := rfl
@[simp] lemma optimalMode_pos : optimalMode .pos = .gainNeg := rfl

@[simp] lemma val_mul_planarGain_optimalMode (θ : PlanarDirection) :
    θ.val * planarGain (optimalMode θ) = -0.5 := by
  cases θ <;> norm_num

private lemma integral_dirac_fun {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (f : α → ℝ) (a : α) : ∫ x, f x ∂Measure.dirac a = f a :=
  integral_dirac f a

lemma postMean_planar_dirac (θ : PlanarDirection) (s : PlanarState) (a : PlanarMode) :
    postMean planarKernel planarV s (Measure.dirac θ) a =
      Real.exp (2 * θ.val * planarGain a) * planarV s := by
  have hm : Measurable fun ϑ : PlanarDirection ↦ planarKernel (ϑ, s, a) :=
    (Kernel.measurable _).comp (by fun_prop)
  rw [postMean_def, predictiveMeasure_def, Measure.dirac_bind hm, planarKernel,
    Kernel.deterministic_apply, integral_dirac_fun, planarV_planarPsi_fst]

lemma reqSlack_planar_dirac (θ : PlanarDirection) (s : PlanarState) (a : PlanarMode) :
    reqSlack planarKernel planarV planarC s (Measure.dirac θ) a =
      max ((Real.exp (2 * θ.val * planarGain a) - 0.9) * planarV s) 0 := by
  rw [reqSlack_def, postMean_planar_dirac, planarC]; ring_nf

lemma predictiveMeasure_planarPrior (p : ℝ) (s : PlanarState) (a : PlanarMode) :
    predictiveMeasure planarKernel (planarPrior p) s a =
      ENNReal.ofReal p • Measure.dirac (planarPsi .neg s a) +
        ENNReal.ofReal (1 - p) • Measure.dirac (planarPsi .pos s a) := by
  have hm : Measurable fun θ : PlanarDirection ↦ planarKernel (θ, s, a) :=
    (Kernel.measurable _).comp (by fun_prop)
  ext E hE
  rw [predictiveMeasure_def, Measure.bind_apply hE hm.aemeasurable, planarPrior,
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac]
  simp only [planarKernel, Kernel.deterministic_apply, FunLike.coe_add, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply]

lemma integrable_predictiveMeasure_planarPrior {p : ℝ} (_hp0 : 0 ≤ p) (_hp1 : p ≤ 1)
    (s : PlanarState) (a : PlanarMode) (g : PlanarState × ℝ → ℝ) :
    Integrable g (predictiveMeasure planarKernel (planarPrior p) s a) := by
  rw [predictiveMeasure_planarPrior]
  exact ((integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top)

lemma integral_predictiveMeasure_planarPrior {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s : PlanarState) (a : PlanarMode) (g : PlanarState × ℝ → ℝ) :
    ∫ y, g y ∂predictiveMeasure planarKernel (planarPrior p) s a =
      p * g (planarPsi .neg s a) + (1 - p) * g (planarPsi .pos s a) := by
  have h1 : Integrable g (ENNReal.ofReal p • Measure.dirac (planarPsi .neg s a)) :=
    (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable g (ENNReal.ofReal (1 - p) • Measure.dirac (planarPsi .pos s a)) :=
    (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
  rw [predictiveMeasure_planarPrior, integral_add_measure h1 h2, integral_smul_measure,
    integral_smul_measure, integral_dirac_fun, integral_dirac_fun]
  simp [ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

lemma postMean_planarPrior {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s : PlanarState) (a : PlanarMode) :
    postMean planarKernel planarV s (planarPrior p) a =
      (p * Real.exp (-2 * planarGain a) + (1 - p) * Real.exp (2 * planarGain a)) * planarV s := by
  rw [postMean_def, integral_predictiveMeasure_planarPrior hp0 hp1, planarV_planarPsi_fst,
    planarV_planarPsi_fst]
  simp only [PlanarDirection.val_neg, PlanarDirection.val_pos]
  ring_nf

lemma reqSlack_planarPrior {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s : PlanarState) (a : PlanarMode) :
    reqSlack planarKernel planarV planarC s (planarPrior p) a =
      max ((p * Real.exp (-2 * planarGain a) + (1 - p) * Real.exp (2 * planarGain a) - 0.9) *
        planarV s) 0 := by
  rw [reqSlack_def, postMean_planarPrior hp0 hp1, planarC]; ring_nf

private lemma exp_point_one_bounds : 1.105 ≤ Real.exp 0.1 ∧ Real.exp 0.1 ≤ 1.106 := by
  refine ⟨?_, ?_⟩
  · have hb := Real.sum_le_exp_of_nonneg (x := (0.1 : ℝ)) (by norm_num) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
    linarith
  · have hb := Real.exp_bound' (x := 0.1) (by norm_num) (by norm_num) (n := 3) (by decide)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hb
    linarith

private lemma exp_neg_point_one_bounds : 0.9 ≤ Real.exp (-0.1) ∧ Real.exp (-0.1) ≤ 0.905 :=
  ⟨by linarith [Real.add_one_le_exp (-0.1 : ℝ)],
   by linarith [Real.exp_le_one_add_add_sq_div_two_of_nonpos (x := -0.1) (by norm_num)]⟩

private lemma cosh_point_one_bounds : 1 ≤ Real.cosh 0.1 ∧ Real.cosh 0.1 ≤ 1.006 :=
  ⟨Real.one_le_cosh 0.1,
   by rw [Real.cosh_eq]; linarith [exp_point_one_bounds.2, exp_neg_point_one_bounds.2]⟩

private lemma exp_neg_one_bounds : 0.3678 ≤ Real.exp (-1) ∧ Real.exp (-1) ≤ 0.368 := by
  rw [Real.exp_neg]
  have hgt := Real.exp_one_gt_d9
  have hlt := Real.exp_one_lt_d9
  exact ⟨by rw [le_inv_comm₀ (by norm_num) (by linarith)]; linarith,
         by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith⟩

private lemma cosh_one_gt : 1.54 ≤ Real.cosh 1 := by
  rw [Real.cosh_eq]; linarith [Real.exp_one_gt_d9, exp_neg_one_bounds.1]

lemma planarPsi_hold_eq_neg (θ : PlanarDirection) (s : PlanarState) :
    planarPsi θ s .hold = planarPsi .neg s .hold := by
  cases θ <;> (simp [planarPsi_apply, planarFlow_def, planarGain_hold]; rfl)

lemma bayesUpdate_planarPrior_hold {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : PlanarState) :
    bayesUpdate (atomicLikelihood planarPsi) (planarPrior p) s .hold
      (planarPsi .neg s .hold).1 (planarPsi .neg s .hold).2 = planarPrior p := by
  classical
  have h1 : ∀ θ : PlanarDirection,
      ENNReal.ofReal (atomicLikelihood planarPsi θ
        (planarPsi .neg s .hold).1 (planarPsi .neg s .hold).2 s .hold) = 1 := by
    intro θ
    rw [atomicLikelihood_def, Prod.mk.eta, planarPsi_hold_eq_neg θ s,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ENNReal.ofReal_one]
  have hprob : IsProbabilityMeasure (planarPrior p) := planarPrior_isProbabilityMeasure hp0 hp1
  rw [bayesUpdate_def]
  simp only [h1, lintegral_const, measure_univ, mul_one, inv_one, one_smul]
  exact withDensity_one

lemma admissibleSet_planar_empty_of_small_budget {p B : ℝ} (hp0 : 0.5 ≤ p) (hp1 : p ≤ 0.6)
    (hB : B < 0.1) {s : PlanarState} (hV : planarV s = 1) :
    admissibleSet planarKernel planarV planarC planarU s (planarPrior p) B = ∅ := by
  ext a
  simp only [mem_admissibleSet_iff, planarU, Set.mem_univ, true_and, Set.mem_empty_iff_false,
    iff_false, not_le]
  rw [reqSlack_planarPrior (by linarith) (by linarith), hV, mul_one]
  refine lt_of_lt_of_le hB (le_max_of_le_left ?_)
  cases a
  · simp only [planarGain_hold, mul_zero, Real.exp_zero]; linarith
  · simp only [planarGain_test]
    have hexp : Real.exp (-2 * -0.05) = Real.exp 0.1 ∧ Real.exp (2 * -0.05) = Real.exp (-0.1) :=
      ⟨by congr 1; norm_num, by congr 1; norm_num⟩
    rw [hexp.1, hexp.2]
    have hdiff : 0 ≤ (p - 0.5) * (Real.exp 0.1 - Real.exp (-0.1)) :=
      mul_nonneg (by linarith) (by linarith [exp_point_one_bounds.1, exp_neg_point_one_bounds.2])
    have hcosh : (Real.exp 0.1 + Real.exp (-0.1)) / 2 = Real.cosh 0.1 := (Real.cosh_eq 0.1).symm
    linarith [cosh_point_one_bounds.1]
  · simp only [planarGain_gainNeg]
    have hexp : Real.exp (-2 * -0.5) = Real.exp 1 := by congr 1; norm_num
    rw [hexp]
    have hgt := Real.exp_one_gt_d9
    have hnonneg : 0 ≤ (1 - p) * Real.exp (2 * -0.5) := mul_nonneg (by linarith) (Real.exp_nonneg _)
    nlinarith
  · simp only [planarGain_gainPos]
    have hexp : Real.exp (2 * 0.5) = Real.exp 1 := by congr 1; norm_num
    rw [hexp]
    have hgt := Real.exp_one_gt_d9
    have hnonneg : 0 ≤ p * Real.exp (-2 * 0.5) := mul_nonneg (by linarith) (Real.exp_nonneg _)
    nlinarith

private lemma ae_dirac_of_apply {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {a : α} {P : α → Prop} (h : P a) : ∀ᵐ y ∂Measure.dirac a, P y := by
  rw [ae_iff, Measure.dirac_apply]; simp [h]

private lemma apply_of_ae_dirac {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {a : α} {P : α → Prop} (h : ∀ᵐ y ∂Measure.dirac a, P y) : P a := by
  rw [ae_iff, Measure.dirac_apply] at h; by_contra hna; simp [hna] at h

lemma twoStepObjective_planar_hold_eq_top {p β : ℝ} (hp0 : 0.5 ≤ p) (hp1 : p ≤ 0.6)
    (hβ : β < 0.2) :
    twoStepObjective planarKernel (atomicLikelihood planarPsi) planarV planarL planarC planarGamma
      planarU planarS₀ (planarPrior p) β .hold = ⊤ := by
  apply twoStepObjective_eq_top_of_not_ae_ne_top
  rw [predictiveMeasure_planarPrior]
  have heq : planarPsi .pos planarS₀ .hold = planarPsi .neg planarS₀ .hold :=
    planarPsi_hold_eq_neg .pos planarS₀
  have hmeas : predictiveMeasure planarKernel (planarPrior p) planarS₀ .hold =
      Measure.dirac (planarPsi .neg planarS₀ .hold) := by
    rw [predictiveMeasure_planarPrior, heq, ← add_smul,
      ← ENNReal.ofReal_add (by linarith) (by linarith), add_sub_cancel,
      ENNReal.ofReal_one, one_smul]
  rw [← predictiveMeasure_planarPrior, hmeas]
  intro hae
  have hne := apply_of_ae_dirac hae
  have hslack : reqSlack planarKernel planarV planarC planarS₀ (planarPrior p) .hold = 0.1 := by
    rw [reqSlack_planarPrior (by linarith) (by linarith), planarV_planarS₀]
    simp [planarGain_hold]; norm_num
  have hV1 : planarV (planarPsi .neg planarS₀ .hold).1 = 1 := by
    rw [planarV_planarPsi_fst, planarV_planarS₀]; simp [planarGain_hold]
  rw [bayesUpdate_planarPrior_hold (by linarith) (by linarith), hslack,
    secondStageCostToGo_eq_top_of_empty
      (admissibleSet_planar_empty_of_small_budget hp0 hp1 (by linarith) hV1)] at hne
  simp at hne

lemma secondStageCostToGo_planar_dirac (θ : PlanarDirection) (s : PlanarState) {B' : ℝ}
    (hB' : 0 ≤ B') :
    secondStageCostToGo planarKernel planarV planarL planarC planarGamma planarU s
      (Measure.dirac θ) B' = ((Real.exp (-1) * planarV s : ℝ) : EReal) := by
  rw [secondStageCostToGo_def]
  apply le_antisymm
  · have hadm : optimalMode θ ∈ admissibleSet planarKernel planarV planarC planarU s
        (Measure.dirac θ) B' := by
      rw [mem_admissibleSet_iff]
      refine ⟨Set.mem_univ _, ?_⟩
      rw [reqSlack_planar_dirac, mul_assoc, val_mul_planarGain_optimalMode]
      have hexp : Real.exp (2 * -0.5) = Real.exp (-1) := by congr 1; norm_num
      have hle : (Real.exp (2 * -0.5) - 0.9) * planarV s ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith [exp_neg_one_bounds.2, hexp]) (planarV_nonneg s)
      rw [max_eq_right hle]
      exact hB'
    have hm : Measurable fun ϑ : PlanarDirection ↦ planarKernel (ϑ, s, optimalMode θ) :=
      (Kernel.measurable _).comp (by fun_prop)
    have hint : Integrable (fun y ↦ planarL s (optimalMode θ) y.1 + planarGamma * planarV y.1)
        (predictiveMeasure planarKernel (Measure.dirac θ) s (optimalMode θ)) := by
      rw [predictiveMeasure_def, Measure.dirac_bind hm, planarKernel, Kernel.deterministic_apply]
      exact integrable_dirac (by norm_num)
    have hcost : singleStageCost planarKernel planarV planarL planarGamma s (Measure.dirac θ)
        (optimalMode θ) = Real.exp (-1) * planarV s := by
      rw [singleStageCost_def, predictiveMeasure_def, Measure.dirac_bind hm, planarKernel,
        Kernel.deterministic_apply, integral_dirac_fun, planarL, planarGamma, zero_add,
        one_mul, planarV_planarPsi_fst, mul_assoc, val_mul_planarGain_optimalMode]
      congr 2
      norm_num
    calc
      ⨅ (a' : PlanarMode) (_ : a' ∈ admissibleSet planarKernel planarV planarC planarU s
          (Measure.dirac θ) B')
          (_ : Integrable (fun y ↦ planarL s a' y.1 + planarGamma * planarV y.1)
            (predictiveMeasure planarKernel (Measure.dirac θ) s a')),
          (singleStageCost planarKernel planarV planarL planarGamma s (Measure.dirac θ) a' : EReal)
        ≤ (singleStageCost planarKernel planarV planarL planarGamma s (Measure.dirac θ)
            (optimalMode θ) : EReal) :=
          iInf_le_of_le (optimalMode θ) (iInf_le_of_le hadm (iInf_le _ hint))
      _ = ((Real.exp (-1) * planarV s : ℝ) : EReal) := by rw [hcost]
  · refine le_iInf fun a' ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ ?_
    have hm : Measurable fun ϑ : PlanarDirection ↦ planarKernel (ϑ, s, a') :=
      (Kernel.measurable _).comp (by fun_prop)
    rw [EReal.coe_le_coe_iff, singleStageCost_def, predictiveMeasure_def, Measure.dirac_bind hm,
      planarKernel, Kernel.deterministic_apply, integral_dirac_fun, planarL, planarGamma,
      zero_add, one_mul, planarV_planarPsi_fst]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (planarV_nonneg s)
    cases θ <;> cases a' <;> norm_num

lemma twoStepObjective_planar_test {p β : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hβ : reqSlack planarKernel planarV planarC planarS₀ (planarPrior p) .test ≤ β) :
    twoStepObjective planarKernel (atomicLikelihood planarPsi) planarV planarL planarC planarGamma
      planarU planarS₀ (planarPrior p) β .test =
      ((Real.exp (-1) * (p * Real.exp 0.1 + (1 - p) * Real.exp (-0.1)) : ℝ) : EReal) := by
  have : IsProbabilityMeasure (planarPrior p) :=
    planarPrior_isProbabilityMeasure hp0.le hp1.le
  have hB' : 0 ≤ β - reqSlack planarKernel planarV planarC planarS₀ (planarPrior p) .test :=
    sub_nonneg.mpr hβ
  have hb_neg : bayesUpdate (atomicLikelihood planarPsi) (planarPrior p) planarS₀ .test
      (planarPsi .neg planarS₀ .test).1 (planarPsi .neg planarS₀ .test).2 = Measure.dirac .neg := by
    refine planar_bayesUpdate_identifiable (planarPrior p) planarS₀_fst_ne_zero (by norm_num) ?_
    rw [planarPrior_apply_neg]
    exact (ENNReal.ofReal_pos.mpr hp0).ne'
  have hb_pos : bayesUpdate (atomicLikelihood planarPsi) (planarPrior p) planarS₀ .test
      (planarPsi .pos planarS₀ .test).1 (planarPsi .pos planarS₀ .test).2 = Measure.dirac .pos := by
    refine planar_bayesUpdate_identifiable (planarPrior p) planarS₀_fst_ne_zero (by norm_num) ?_
    rw [planarPrior_apply_pos]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hp1)).ne'
  have hΦ_neg :
      ((planarL planarS₀ .test (planarPsi .neg planarS₀ .test).1 : EReal) +
        secondStageCostToGo planarKernel planarV planarL planarC planarGamma planarU
          (planarPsi .neg planarS₀ .test).1
          (bayesUpdate (atomicLikelihood planarPsi) (planarPrior p) planarS₀ .test
            (planarPsi .neg planarS₀ .test).1 (planarPsi .neg planarS₀ .test).2)
          (β - reqSlack planarKernel planarV planarC planarS₀ (planarPrior p) .test)) =
        ((Real.exp (-1) * Real.exp 0.1 : ℝ) : EReal) := by
    rw [hb_neg, secondStageCostToGo_planar_dirac .neg _ hB', planarL, EReal.coe_zero, zero_add,
      planarV_planarPsi_fst, planarV_planarS₀]
    congr 1; simp [planarGain_test]; norm_num
  have hΦ_pos :
      ((planarL planarS₀ .test (planarPsi .pos planarS₀ .test).1 : EReal) +
        secondStageCostToGo planarKernel planarV planarL planarC planarGamma planarU
          (planarPsi .pos planarS₀ .test).1
          (bayesUpdate (atomicLikelihood planarPsi) (planarPrior p) planarS₀ .test
            (planarPsi .pos planarS₀ .test).1 (planarPsi .pos planarS₀ .test).2)
          (β - reqSlack planarKernel planarV planarC planarS₀ (planarPrior p) .test)) =
        ((Real.exp (-1) * Real.exp (-0.1) : ℝ) : EReal) := by
    rw [hb_pos, secondStageCostToGo_planar_dirac .pos _ hB', planarL, EReal.coe_zero, zero_add,
      planarV_planarPsi_fst, planarV_planarS₀]
    congr 1; simp [planarGain_test]; norm_num
  have hae : ∀ᵐ y ∂predictiveMeasure planarKernel (planarPrior p) planarS₀ .test,
      (planarL planarS₀ .test y.1 : EReal) +
        secondStageCostToGo planarKernel planarV planarL planarC planarGamma planarU y.1
          (bayesUpdate (atomicLikelihood planarPsi) (planarPrior p) planarS₀ .test y.1 y.2)
          (β - reqSlack planarKernel planarV planarC planarS₀ (planarPrior p) .test) ≠ ⊤ := by
    rw [predictiveMeasure_planarPrior, ae_add_measure_iff]
    refine ⟨?_, ?_⟩
    · rw [ae_iff, smul_apply,
        (ae_iff.mp (ae_dirac_of_apply (by rw [hΦ_neg]; exact EReal.coe_ne_top _))), smul_zero]
    · rw [ae_iff, smul_apply,
        (ae_iff.mp (ae_dirac_of_apply (by rw [hΦ_pos]; exact EReal.coe_ne_top _))), smul_zero]
  rw [twoStepObjective_eq_of_ae_ne_top hae
      (integrable_predictiveMeasure_planarPrior hp0.le hp1.le _ _ _),
    integral_predictiveMeasure_planarPrior hp0.le hp1.le, hΦ_neg, hΦ_pos, EReal.toReal_coe,
    EReal.toReal_coe]
  congr 1; ring

lemma recedingHorizonStep_planar_dirac (hp : HorizonChoice) {s : PlanarState}
    (hx : s.1 ≠ (0, 0)) {B : ℝ} (hB0 : 0 ≤ B) (θ : PlanarDirection) :
    recedingHorizonStep planarKernel (atomicLikelihood planarPsi) planarV planarL planarC
      planarGamma planarU planarCatalog hp s (Measure.dirac θ) B
      (planarPsi θ s (optimalMode θ)) =
      .selected (optimalMode θ) B (Measure.dirac θ) := by
  classical
  have hslack0 : reqSlack planarKernel planarV planarC s (Measure.dirac θ) (optimalMode θ) = 0 := by
    rw [reqSlack_planar_dirac, mul_assoc, val_mul_planarGain_optimalMode]
    refine max_eq_right (mul_nonpos_of_nonpos_of_nonneg ?_ (planarV_nonneg s))
    linarith [exp_neg_one_bounds.2, show Real.exp (2 * -0.5) = Real.exp (-1) by congr 1; norm_num]
  have hadm_opt : optimalMode θ ∈ admissibleSet planarKernel planarV planarC planarU s
      (Measure.dirac θ) B := by
    rw [mem_admissibleSet_iff]
    exact ⟨Set.mem_univ _, hslack0 ▸ hB0⟩
  have hscore_adm : ∀ a ∈ admissibleSet planarKernel planarV planarC planarU s
      (Measure.dirac θ) B,
      horizonScore planarKernel (atomicLikelihood planarPsi) planarV planarL planarC planarGamma
        planarU hp s (Measure.dirac θ) B a =
        match hp with
        | .oneStep => ((Real.exp (2 * θ.val * planarGain a) * planarV s : ℝ) : EReal)
        | .twoStep => ((Real.exp (-1) * (Real.exp (2 * θ.val * planarGain a) * planarV s) : ℝ) :
            EReal) := by
    intro a ha
    rw [mem_admissibleSet_iff] at ha
    have hm : Measurable fun ϑ : PlanarDirection ↦ planarKernel (ϑ, s, a) :=
      (Kernel.measurable _).comp (by fun_prop)
    have hpred : predictiveMeasure planarKernel (Measure.dirac θ) s a =
        Measure.dirac (planarPsi θ s a) := by
      rw [predictiveMeasure_def, Measure.dirac_bind hm, planarKernel, Kernel.deterministic_apply]
    cases hp
    · rw [horizonScore_oneStep_of_integrable, postMean_planar_dirac]
      rw [hpred]
      exact integrable_dirac (by norm_num)
    · rw [horizonScore_twoStep]
      have hB' : 0 ≤ B - reqSlack planarKernel planarV planarC s (Measure.dirac θ) a :=
        sub_nonneg.mpr ha.2
      have hb_id : bayesUpdate (atomicLikelihood planarPsi) (Measure.dirac θ) s a
          (planarPsi θ s a).1 (planarPsi θ s a).2 = Measure.dirac θ := by
        ext E hE
        rw [bayesUpdate_def, smul_apply, smul_eq_mul, withDensity_apply _ hE,
          ← lintegral_indicator hE, lintegral_dirac, lintegral_dirac,
          Measure.dirac_apply' _ hE]
        by_cases hθE : θ ∈ E
        · simp only [hθE, Set.indicator_of_mem, Pi.one_apply]
          rw [atomicLikelihood_def, Prod.mk.eta, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          simp
        · simp [hθE]
      have hae : ∀ᵐ y ∂predictiveMeasure planarKernel (Measure.dirac θ) s a,
          (planarL s a y.1 : EReal) +
            secondStageCostToGo planarKernel planarV planarL planarC planarGamma planarU y.1
              (bayesUpdate (atomicLikelihood planarPsi) (Measure.dirac θ) s a y.1 y.2)
              (B - reqSlack planarKernel planarV planarC s (Measure.dirac θ) a) ≠ ⊤ := by
        rw [hpred]
        refine ae_dirac_of_apply ?_
        rw [hb_id, secondStageCostToGo_planar_dirac θ _ hB', planarL, EReal.coe_zero, zero_add]
        exact EReal.coe_ne_top _
      rw [twoStepObjective_eq_of_ae_ne_top hae]
      · rw [hpred, integral_dirac_fun, hb_id, secondStageCostToGo_planar_dirac θ _ hB',
          planarL, EReal.coe_zero, zero_add, EReal.toReal_coe, planarV_planarPsi_fst]
      · rw [hpred]
        exact integrable_dirac (by norm_num)
  have hfin_adm : ∀ a ∈ admissibleSet planarKernel planarV planarC planarU s
      (Measure.dirac θ) B,
      horizonScore planarKernel (atomicLikelihood planarPsi) planarV planarL planarC planarGamma
        planarU hp s (Measure.dirac θ) B a ≠ ⊤ := by
    intro a ha
    rw [hscore_adm a ha]
    cases hp <;> exact EReal.coe_ne_top _
  have hlt_opt : ∀ a ∈ admissibleSet planarKernel planarV planarC planarU s
      (Measure.dirac θ) B, a ≠ optimalMode θ →
      horizonScore planarKernel (atomicLikelihood planarPsi) planarV planarL planarC planarGamma
        planarU hp s (Measure.dirac θ) B (optimalMode θ) <
      horizonScore planarKernel (atomicLikelihood planarPsi) planarV planarL planarC planarGamma
        planarU hp s (Measure.dirac θ) B a := by
    intro a ha hne
    rw [hscore_adm (optimalMode θ) hadm_opt, hscore_adm a ha]
    have hVpos : 0 < planarV s := (planarNormSq_pos_iff s.1).mpr hx
    have hexp_lt : Real.exp (2 * θ.val * planarGain (optimalMode θ)) <
        Real.exp (2 * θ.val * planarGain a) := by
      apply Real.exp_lt_exp.mpr
      cases θ <;> cases a <;> simp at hne <;> norm_num
    cases hp <;> simp only [EReal.coe_lt_coe_iff]
    · exact mul_lt_mul_of_pos_right hexp_lt hVpos
    · exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hexp_lt hVpos) (Real.exp_pos _)
  have hadm_mem : optimalMode θ ∈ planarCatalog.filter (fun a ↦
      decide (a ∈ admissibleSet planarKernel planarV planarC planarU s (Measure.dirac θ) B)) := by
    rw [List.mem_filter]
    refine ⟨?_, by simp [hadm_opt]⟩
    cases θ <;> simp [planarCatalog_def]
  have hlam : 0 < ∫ ϑ, atomicLikelihood planarPsi ϑ (planarPsi θ s (optimalMode θ)).1
      (planarPsi θ s (optimalMode θ)).2 s (optimalMode θ) ∂Measure.dirac θ := by
    rw [integral_dirac_fun, atomicLikelihood_def, Prod.mk.eta,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    norm_num
  have hb_post : bayesUpdate (atomicLikelihood planarPsi) (Measure.dirac θ) s (optimalMode θ)
      (planarPsi θ s (optimalMode θ)).1 (planarPsi θ s (optimalMode θ)).2 = Measure.dirac θ :=
    bayesUpdate_atomicLikelihood_unique planarPsi (Measure.dirac θ) rfl
      (fun _ hi ↦ (planarStep_identifiable hx (by cases θ <;> norm_num) hi).symm)
      (by simp)
  refine (recedingHorizonStep_eq_selected_of_min (fun a ↦ by simp) hadm_mem
    (fun a ha ↦ hfin_adm a (of_decide_eq_true (List.mem_filter.mp ha).2))
    (fun y hy hne ↦ hlt_opt y (of_decide_eq_true (List.mem_filter.mp hy).2) hne) hlam).trans ?_
  rw [hslack0, sub_zero, hb_post]

end AdmissibilityAndLookaheadCalculations

section NominalAndComparisonCases

/-- Nominal `(p, β) = (0.5, 0.12)` exact posterior means and required slacks across the four
actions: `hold` (`e = 0.1 ≤ 0.12`) and `test` (`e = cosh 0.1 - 0.9 ≤ 0.12`) are admissible,
whereas `gainNeg` and `gainPos` (`e = cosh 1 - 0.9 > 0.12`) exceed the budget. -/
theorem nominal_reqSlack_bounds :
    postMean planarKernel planarV planarS₀ (planarPrior (1 / 2)) .hold = 1 ∧
      reqSlack planarKernel planarV planarC planarS₀ (planarPrior (1 / 2)) .hold = 0.1 ∧
      reqSlack planarKernel planarV planarC planarS₀ (planarPrior (1 / 2)) .hold ≤ 0.12 ∧
      postMean planarKernel planarV planarS₀ (planarPrior (1 / 2)) .test = Real.cosh 0.1 ∧
      reqSlack planarKernel planarV planarC planarS₀ (planarPrior (1 / 2)) .test =
        Real.cosh 0.1 - 0.9 ∧
      reqSlack planarKernel planarV planarC planarS₀ (planarPrior (1 / 2)) .test ≤ 0.12 ∧
      reqSlack planarKernel planarV planarC planarS₀ (planarPrior (1 / 2)) .gainNeg =
        Real.cosh 1 - 0.9 ∧
      (0.12 : ℝ) < reqSlack planarKernel planarV planarC planarS₀ (planarPrior (1 / 2)) .gainNeg ∧
      reqSlack planarKernel planarV planarC planarS₀ (planarPrior (1 / 2)) .gainPos =
        Real.cosh 1 - 0.9 ∧
      (0.12 : ℝ) <
        reqSlack planarKernel planarV planarC planarS₀ (planarPrior (1 / 2)) .gainPos := by
  have hmean_hold : postMean planarKernel planarV planarS₀ (planarPrior (1 / 2)) .hold = 1 := by
    rw [postMean_planarPrior (by norm_num) (by norm_num), planarV_planarS₀]; simp [planarGain_hold]
  have hslack_hold : reqSlack planarKernel planarV planarC planarS₀ (planarPrior (1 / 2)) .hold =
      0.1 := by rw [reqSlack_def, hmean_hold, planarV_planarS₀, planarC]; norm_num
  have hmean_test : postMean planarKernel planarV planarS₀ (planarPrior (1 / 2)) .test =
      Real.cosh 0.1 := by
    rw [postMean_planarPrior (by norm_num) (by norm_num), planarV_planarS₀, mul_one, Real.cosh_eq]
    simp only [planarGain_test]
    have hexp : Real.exp (-2 * -0.05) = Real.exp 0.1 ∧ Real.exp (2 * -0.05) = Real.exp (-0.1) :=
      ⟨by congr 1; norm_num, by congr 1; norm_num⟩
    rw [hexp.1, hexp.2]; ring
  have hslack_test : reqSlack planarKernel planarV planarC planarS₀ (planarPrior (1 / 2)) .test =
      Real.cosh 0.1 - 0.9 := by
    rw [reqSlack_def, hmean_test, planarV_planarS₀, planarC]
    exact (max_eq_left (by linarith [cosh_point_one_bounds.1])).trans (by ring)
  have hmean_neg : postMean planarKernel planarV planarS₀ (planarPrior (1 / 2)) .gainNeg =
      Real.cosh 1 := by
    rw [postMean_planarPrior (by norm_num) (by norm_num), planarV_planarS₀, mul_one, Real.cosh_eq]
    simp only [planarGain_gainNeg]
    have hexp : Real.exp (-2 * -0.5) = Real.exp 1 ∧ Real.exp (2 * -0.5) = Real.exp (-1) :=
      ⟨by congr 1; norm_num, by congr 1; norm_num⟩
    rw [hexp.1, hexp.2]; ring
  have hmean_pos : postMean planarKernel planarV planarS₀ (planarPrior (1 / 2)) .gainPos =
      Real.cosh 1 := by
    rw [← hmean_neg, postMean_planarPrior (by norm_num) (by norm_num),
      postMean_planarPrior (by norm_num) (by norm_num)]
    simp only [planarGain_gainPos, planarGain_gainNeg]
    have hexp : Real.exp (-2 * 0.5) = Real.exp (2 * -0.5) ∧
        Real.exp (2 * 0.5) = Real.exp (-2 * -0.5) := ⟨by congr 1; norm_num, by congr 1; norm_num⟩
    rw [hexp.1, hexp.2]; ring
  have hslack_neg :
      reqSlack planarKernel planarV planarC planarS₀ (planarPrior (1 / 2)) .gainNeg =
        Real.cosh 1 - 0.9 := by
    rw [reqSlack_def, hmean_neg, planarV_planarS₀, planarC]
    exact (max_eq_left (by linarith [cosh_one_gt])).trans (by ring)
  have hslack_pos :
      reqSlack planarKernel planarV planarC planarS₀ (planarPrior (1 / 2)) .gainPos =
        Real.cosh 1 - 0.9 := by
    rw [reqSlack_def, hmean_pos, planarV_planarS₀, planarC]
    exact (max_eq_left (by linarith [cosh_one_gt])).trans (by ring)
  refine ⟨hmean_hold, hslack_hold, by linarith, hmean_test, hslack_test,
    by linarith [cosh_point_one_bounds.2], hslack_neg, by linarith [cosh_one_gt],
    hslack_pos, by linarith [cosh_one_gt]⟩

/-- Failure of one-step selection after `hold` in the nominal case: `B₁ = 0.02`, `b₁ = b₀`,
$\mathcal{K}(s_1, b_1, B_1) = \varnothing$, the one-step selector returns `.noAdmissible` at
$k = 1$, and $J_2(a_{\mathrm{hold}}) = \top$. -/
theorem nominal_oneStep_k1_noAdmissible (θ : PlanarDirection) :
    let s₁ := (planarPsi θ planarS₀ .hold).1
    let b₁ := bayesUpdate (atomicLikelihood planarPsi) (planarPrior (1 / 2)) planarS₀ .hold
      (planarPsi θ planarS₀ .hold).1 (planarPsi θ planarS₀ .hold).2
    let B₁ := (0.12 : ℝ) -
      reqSlack planarKernel planarV planarC planarS₀ (planarPrior (1 / 2)) .hold
    b₁ = planarPrior (1 / 2) ∧ B₁ = 0.02 ∧
      admissibleSet planarKernel planarV planarC planarU s₁ b₁ B₁ = ∅ ∧
      recedingHorizonStep planarKernel (atomicLikelihood planarPsi) planarV planarL planarC
        planarGamma planarU planarCatalog .oneStep s₁ b₁ B₁ (planarPsi θ s₁ .hold) =
        .noAdmissible ∧
      twoStepObjective planarKernel (atomicLikelihood planarPsi) planarV planarL planarC planarGamma
        planarU planarS₀ (planarPrior (1 / 2)) 0.12 .hold = ⊤ := by
  dsimp only
  have hb₁ : bayesUpdate (atomicLikelihood planarPsi) (planarPrior (1 / 2)) planarS₀ .hold
      (planarPsi θ planarS₀ .hold).1 (planarPsi θ planarS₀ .hold).2 = planarPrior (1 / 2) := by
    rw [planarPsi_hold_eq_neg]
    exact bayesUpdate_planarPrior_hold (by norm_num) (by norm_num) planarS₀
  have hB₁ : (0.12 : ℝ) -
      reqSlack planarKernel planarV planarC planarS₀ (planarPrior (1 / 2)) .hold = 0.02 := by
    rw [nominal_reqSlack_bounds.2.1]; norm_num
  have hV₁ : planarV (planarPsi θ planarS₀ .hold).1 = 1 := by
    rw [planarV_planarPsi_fst, planarV_planarS₀]; simp [planarGain_hold]
  have hadm : admissibleSet planarKernel planarV planarC planarU
      (planarPsi θ planarS₀ .hold).1 (planarPrior (1 / 2)) 0.02 = ∅ :=
    admissibleSet_planar_empty_of_small_budget (by norm_num) (by norm_num) (by norm_num) hV₁
  refine ⟨hb₁, hB₁, by rw [hb₁, hB₁]; exact hadm, ?_,
    twoStepObjective_planar_hold_eq_top (by norm_num) (by norm_num) (by norm_num)⟩
  rw [hb₁, hB₁]
  exact recedingHorizonStep_eq_noAdmissible fun a _ ↦ by rw [hadm]; exact Set.notMem_empty a

/-- Exact two-step lookahead objective of the `test` action in the nominal case (`eq:planar-score`):
$J_2(a_{\mathrm{test}}) = e^{-1} \cosh(0.1)$. -/
theorem nominal_twoStep_score_eq :
    twoStepObjective planarKernel (atomicLikelihood planarPsi) planarV planarL planarC planarGamma
      planarU planarS₀ (planarPrior (1 / 2)) 0.12 .test =
      ((Real.exp (-1) * Real.cosh 0.1 : ℝ) : EReal) := by
  rw [twoStepObjective_planar_test (by norm_num) (by norm_num) nominal_reqSlack_bounds.2.2.2.2.2.1,
    Real.cosh_eq]
  congr 1; ring

private lemma planar_k0_admissibleSet_iff {p β : ℝ} (hp0 : 0.5 ≤ p) (hp1 : p ≤ 0.6)
    (hβ_hold : (0.1 : ℝ) ≤ β)
    (hβ_test : reqSlack planarKernel planarV planarC planarS₀ (planarPrior p) .test ≤ β)
    (hβ_hi : β < 0.18) (a : PlanarMode) :
    a ∈ admissibleSet planarKernel planarV planarC planarU planarS₀ (planarPrior p) β ↔
      a = .hold ∨ a = .test := by
  rw [mem_admissibleSet_iff]
  refine ⟨fun ⟨_, ha⟩ ↦ ?_, fun ha ↦ ⟨Set.mem_univ _, ?_⟩⟩
  · cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso
      rw [reqSlack_planarPrior (by linarith) (by linarith), planarV_planarS₀, mul_one] at ha
      simp only [planarGain_gainNeg] at ha
      have hexp : Real.exp (-2 * -0.5) = Real.exp 1 := by congr 1; norm_num
      rw [hexp] at ha
      have hgt := Real.exp_one_gt_d9
      have hle := le_trans (le_max_left _ _) ha
      nlinarith [Real.exp_nonneg (2 * -0.5)]
    · exfalso
      rw [reqSlack_planarPrior (by linarith) (by linarith), planarV_planarS₀, mul_one] at ha
      simp only [planarGain_gainPos] at ha
      have hexp : Real.exp (2 * 0.5) = Real.exp 1 := by congr 1; norm_num
      rw [hexp] at ha
      have hgt := Real.exp_one_gt_d9
      have hle := le_trans (le_max_left _ _) ha
      have hprod : (0.4 : ℝ) * 2.7182818283 ≤ (1 - p) * Real.exp 1 :=
        mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
      have hnonneg : 0 ≤ p * Real.exp (-2 * 0.5) := mul_nonneg (by linarith) (Real.exp_nonneg _)
      linarith
  · rcases ha with rfl | rfl
    · rw [reqSlack_planarPrior (by linarith) (by linarith), planarV_planarS₀]
      simp only [planarGain_hold, mul_zero, Real.exp_zero, mul_one]
      exact max_le (by linarith) (by linarith)
    · exact hβ_test

private lemma planar_k0_twoStep_selected {p β : ℝ} (hp0 : 0.5 ≤ p) (hp1 : p ≤ 0.6)
    (hβ_hold : (0.1 : ℝ) ≤ β)
    (hβ_test : reqSlack planarKernel planarV planarC planarS₀ (planarPrior p) .test ≤ β)
    (hβ_hi : β < 0.18) (θ : PlanarDirection) :
    recedingHorizonStep planarKernel (atomicLikelihood planarPsi) planarV planarL planarC
      planarGamma planarU planarCatalog .twoStep planarS₀ (planarPrior p) β
      (planarPsi θ planarS₀ .test) =
      .selected .test (β - reqSlack planarKernel planarV planarC planarS₀ (planarPrior p) .test)
        (Measure.dirac θ) := by
  classical
  have : IsProbabilityMeasure (planarPrior p) :=
    planarPrior_isProbabilityMeasure (by linarith) (by linarith)
  have hadm_iff := planar_k0_admissibleSet_iff hp0 hp1 hβ_hold hβ_test hβ_hi
  have hscore_test :
      twoStepObjective planarKernel (atomicLikelihood planarPsi) planarV planarL planarC planarGamma
        planarU planarS₀ (planarPrior p) β .test ≠ ⊤ := by
    rw [twoStepObjective_planar_test (by linarith) (by linarith) hβ_test]; exact EReal.coe_ne_top _
  have hfilter :
      (planarCatalog.filter (fun a ↦ decide (a = .hold ∨ a = .test))).filter
        (fun a ↦ decide (horizonScore planarKernel (atomicLikelihood planarPsi) planarV planarL
          planarC planarGamma planarU .twoStep planarS₀ (planarPrior p) β a ≠ ⊤)) =
        [.test] := by
    have h1 : planarCatalog.filter (fun a ↦ decide (a = .hold ∨ a = .test)) = [.hold, .test] := by
      simp [planarCatalog_def]
    have hhold : horizonScore planarKernel (atomicLikelihood planarPsi) planarV planarL planarC
        planarGamma planarU .twoStep planarS₀ (planarPrior p) β .hold = ⊤ :=
      (horizonScore_twoStep ..).trans (twoStepObjective_planar_hold_eq_top hp0 hp1 (by linarith))
    have htest : horizonScore planarKernel (atomicLikelihood planarPsi) planarV planarL planarC
        planarGamma planarU .twoStep planarS₀ (planarPrior p) β .test ≠ ⊤ := by
      rw [horizonScore_twoStep]; exact hscore_test
    rw [h1]; simp [hhold, htest]
  have hlam : 0 < ∫ ϑ, atomicLikelihood planarPsi ϑ (planarPsi θ planarS₀ .test).1
      (planarPsi θ planarS₀ .test).2 planarS₀ .test ∂planarPrior p := by
    have h1 : Integrable (fun ϑ ↦ atomicLikelihood planarPsi ϑ (planarPsi θ planarS₀ .test).1
        (planarPsi θ planarS₀ .test).2 planarS₀ .test)
        (ENNReal.ofReal p • Measure.dirac .neg) :=
      (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
    have h2 : Integrable (fun ϑ ↦ atomicLikelihood planarPsi ϑ (planarPsi θ planarS₀ .test).1
        (planarPsi θ planarS₀ .test).2 planarS₀ .test)
        (ENNReal.ofReal (1 - p) • Measure.dirac .pos) :=
      (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
    rw [planarPrior, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac' _ _ (measurable_of_countable _).stronglyMeasurable,
      integral_dirac' _ _ (measurable_of_countable _).stronglyMeasurable]
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (by linarith : 0 ≤ p),
      ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - p)]
    rw [atomicLikelihood_def, atomicLikelihood_def]
    cases θ
    · have hne : planarPsi .neg planarS₀ .test ≠ planarPsi .pos planarS₀ .test :=
        fun h ↦ by cases planarStep_identifiable planarS₀_fst_ne_zero (by norm_num) h
      simp only [↓reduceIte, hne, mul_one, mul_zero, add_zero]; linarith
    · have hne : planarPsi .pos planarS₀ .test ≠ planarPsi .neg planarS₀ .test :=
        fun h ↦ by cases planarStep_identifiable planarS₀_fst_ne_zero (by norm_num) h
      simp only [↓reduceIte, hne, mul_one, mul_zero, zero_add]; linarith
  have hb_post : bayesUpdate (atomicLikelihood planarPsi) (planarPrior p) planarS₀ .test
      (planarPsi θ planarS₀ .test).1 (planarPsi θ planarS₀ .test).2 = Measure.dirac θ := by
    refine planar_bayesUpdate_identifiable (planarPrior p) planarS₀_fst_ne_zero (by norm_num) ?_
    cases θ
    · rw [planarPrior_apply_neg]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    · rw [planarPrior_apply_pos]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  refine (recedingHorizonStep_eq_selected_of_filter_singleton
    (p₁ := fun a ↦ decide (a = .hold ∨ a = .test))
    (p₂ := fun a ↦ decide (horizonScore planarKernel (atomicLikelihood planarPsi) planarV planarL
      planarC planarGamma planarU .twoStep planarS₀ (planarPrior p) β a ≠ ⊤))
    (fun a ↦ by simp [hadm_iff a]) (fun a ↦ by simp) hfilter hlam).trans ?_
  rw [hb_post]

/-- At $k = 0$ in the nominal case, two-step selection chooses `.test`, leaves remaining slack
$B_1 = 1.02 - \cosh(0.1) > 0$, and concentrates the posterior onto $\delta_\theta$. -/
theorem nominal_twoStep_k0_selected (θ : PlanarDirection) :
    recedingHorizonStep planarKernel (atomicLikelihood planarPsi) planarV planarL planarC
      planarGamma planarU planarCatalog .twoStep planarS₀ (planarPrior (1 / 2)) 0.12
      (planarPsi θ planarS₀ .test) =
      .selected .test (1.02 - Real.cosh 0.1) (Measure.dirac θ) := by
  have hB1_eq : (0.12 : ℝ) -
      reqSlack planarKernel planarV planarC planarS₀ (planarPrior (1 / 2)) .test =
      1.02 - Real.cosh 0.1 := by rw [nominal_reqSlack_bounds.2.2.2.2.1]; ring
  rw [planar_k0_twoStep_selected (by norm_num) (by norm_num) (by norm_num)
    nominal_reqSlack_bounds.2.2.2.2.2.1 (by norm_num), hB1_eq]

/-- Closed-loop action applied at step $k$ under two-step selection: `.test` at $k = 0$ and
`optimalMode θ` for $k \ge 1$. -/
@[expose] def planarClosedLoopAction (θ : PlanarDirection) (k : ℕ) : PlanarMode :=
  if k = 0 then .test else optimalMode θ

/-- Closed-loop state trajectory $s_k$ generated by two-step selection for true parameter $\theta$.
-/
@[expose] noncomputable def planarClosedLoopState (θ : PlanarDirection) : ℕ → PlanarState
  | 0 => planarS₀
  | k + 1 => (planarPsi θ (planarClosedLoopState θ k) (planarClosedLoopAction θ k)).1

private lemma rot2D_smul (φ c : ℝ) (x : ℝ × ℝ) : rot2D φ (c • x) = c • rot2D φ x := by
  ext <;> simp [rot2D] <;> ring

/-- Exact closed-loop trajectory (`eq:planar-solution`):
$x_k = e^{-0.05 \theta - 0.5(k - 1)} R(0.4 k) x_0$ for all $k \ge 1$. -/
theorem planarClosedLoop_exact_solution (θ : PlanarDirection) (k : ℕ) (hk : 1 ≤ k) :
    (planarClosedLoopState θ k).1 =
      Real.exp (-0.05 * θ.val - 0.5 * ((k : ℝ) - 1)) • rot2D (0.4 * k) (1, 0) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  induction m with
  | zero =>
    rw [planarClosedLoopState, planarClosedLoopAction]
    simp only [↓reduceIte, planarPsi_apply, planarFlow_def, planarGain_test, ω₀,
      Nat.cast_one, sub_self, mul_zero, sub_zero, mul_one]
    congr 2; ring
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    change (planarPsi θ (planarClosedLoopState θ (m + 1))
      (planarClosedLoopAction θ (m + 1))).1.1 = _
    simp only [planarClosedLoopAction, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      planarPsi_apply, planarFlow_def]
    rw [ih hm1, rot2D_smul, smul_smul, ← Real.exp_add]
    have hrot : rot2D (ω₀ * 1) (rot2D (0.4 * ↑(m + 1)) (1, 0)) =
        rot2D (0.4 * ↑(m + 1 + 1)) (1, 0) := by
      rw [← rot2D_add]; congr 1; simp only [ω₀, Nat.cast_add, Nat.cast_one]; ring
    rw [hrot]; congr 2
    have hgain : θ.val * planarGain (optimalMode θ) * 1 = -0.5 := by
      rw [mul_one, val_mul_planarGain_optimalMode]
    rw [hgain]; simp only [Nat.cast_succ]; ring

lemma planarV_closedLoopState_succ (θ : PlanarDirection) (k : ℕ) (hk : 1 ≤ k) :
    planarV (planarClosedLoopState θ (k + 1)) =
      Real.exp (-1) * planarV (planarClosedLoopState θ k) := by
  simp only [planarClosedLoopState, planarClosedLoopAction, Nat.ne_of_gt hk, ↓reduceIte,
    planarV_planarPsi_fst, mul_assoc, val_mul_planarGain_optimalMode]
  congr 2; norm_num

lemma planarV_closedLoopState_eq (θ : PlanarDirection) (k : ℕ) (hk : 1 ≤ k) :
    planarV (planarClosedLoopState θ k) =
      Real.exp (-0.1 * θ.val) * (Real.exp (-1)) ^ (k - 1) := by
  rw [planarV_apply, planarClosedLoop_exact_solution θ k hk, planarNormSq_smul,
    planarNormSq_rot2D]
  have h1 : planarNormSq (1, 0) = 1 := by simp [planarNormSq_apply]
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk]; norm_num
  rw [h1, mul_one, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, hcast]
  congr 1; ring

lemma planarClosedLoopState_fst_ne_zero (θ : PlanarDirection) (k : ℕ) :
    (planarClosedLoopState θ k).1 ≠ (0, 0) := by
  rw [← planarNormSq_pos_iff, ← planarV_apply]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [planarClosedLoopState, planarV_planarS₀]; norm_num
  · rw [planarV_closedLoopState_eq θ k hk]; positivity

/-- Recursive feasibility (`asm:feasible`) along both trajectories $\theta \in \{-1, +1\}$:
after `.test` at $k = 0$ with remaining budget $B_1 = 1.02 - \cosh(0.1) > 0$, every subsequent
decision $k \ge 1$ selects `optimalMode θ` with zero required slack and contraction
$V(s_{k+1}) = e^{-1} V(s_k) \le 0.9 V(s_k)$. -/
theorem planarClosedLoop_recursively_feasible (θ : PlanarDirection) :
    let B₁ := (1.02 : ℝ) - Real.cosh 0.1
    0 < B₁ ∧
      recedingHorizonStep planarKernel (atomicLikelihood planarPsi) planarV planarL planarC
        planarGamma planarU planarCatalog .twoStep (planarClosedLoopState θ 0)
        (planarPrior (1 / 2)) 0.12 (planarPsi θ (planarClosedLoopState θ 0) .test) =
        .selected .test B₁ (Measure.dirac θ) ∧
      ∀ k ≥ 1,
        recedingHorizonStep planarKernel (atomicLikelihood planarPsi) planarV planarL planarC
          planarGamma planarU planarCatalog .twoStep (planarClosedLoopState θ k)
          (Measure.dirac θ) B₁ (planarPsi θ (planarClosedLoopState θ k) (optimalMode θ)) =
          .selected (optimalMode θ) B₁ (Measure.dirac θ) ∧
          reqSlack planarKernel planarV planarC (planarClosedLoopState θ k)
            (Measure.dirac θ) (optimalMode θ) = 0 ∧
          planarV (planarClosedLoopState θ (k + 1)) =
            Real.exp (-1) * planarV (planarClosedLoopState θ k) ∧
          planarV (planarClosedLoopState θ (k + 1)) ≤
            0.9 * planarV (planarClosedLoopState θ k) := by
  dsimp only
  have hB1_pos : 0 < (1.02 : ℝ) - Real.cosh 0.1 := by linarith [cosh_point_one_bounds.2]
  refine ⟨hB1_pos, nominal_twoStep_k0_selected θ, fun k hk ↦ ?_⟩
  refine ⟨recedingHorizonStep_planar_dirac .twoStep (planarClosedLoopState_fst_ne_zero θ k)
      hB1_pos.le θ, ?_, planarV_closedLoopState_succ θ k hk, ?_⟩
  · rw [reqSlack_planar_dirac, mul_assoc, val_mul_planarGain_optimalMode]
    refine max_eq_right (mul_nonpos_of_nonpos_of_nonneg ?_ (planarV_nonneg _))
    linarith [exp_neg_one_bounds.2, show Real.exp (2 * -0.5) = Real.exp (-1) by congr 1; norm_num]
  · rw [planarV_closedLoopState_succ θ k hk]
    exact mul_le_mul_of_nonneg_right (by linarith [exp_neg_one_bounds.2]) (planarV_nonneg _)

/-- Prior-averaged expected progress $\mathbb{E}[V(s_k)]$ under $b_0(\pm 1) = 1/2$. -/
noncomputable def expectedPlanarV (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * planarV (planarClosedLoopState .neg k) +
    (1 / 2 : ℝ) * planarV (planarClosedLoopState .pos k)

lemma expectedPlanarV_zero : expectedPlanarV 0 = 1 := by
  simp only [expectedPlanarV, planarClosedLoopState]; rw [planarV_planarS₀]; norm_num

lemma expectedPlanarV_succ (k : ℕ) :
    expectedPlanarV (k + 1) = Real.cosh 0.1 * (Real.exp (-1)) ^ k := by
  simp only [expectedPlanarV]
  rw [planarV_closedLoopState_eq .neg (k + 1) (Nat.succ_pos k),
    planarV_closedLoopState_eq .pos (k + 1) (Nat.succ_pos k), Nat.add_sub_cancel, Real.cosh_eq]
  simp only [PlanarDirection.val_neg, PlanarDirection.val_pos]
  have h1 : -0.1 * (-1 : ℝ) = 0.1 := by norm_num
  have h2 : -0.1 * (1 : ℝ) = -0.1 := by norm_num
  rw [h1, h2]; ring

/-- Infinite sum evaluation and convergence bound (`eq:bound`) in the nominal case:
$\sum_{k \ge 0} \mathbb{E}[V(s_k)] = 1 + \frac{\cosh(0.1)}{1 - e^{-1}} \le 11.2$. -/
theorem nominal_infinite_sum_bound :
    Summable expectedPlanarV ∧
      ∑' k, expectedPlanarV k = 1 + Real.cosh 0.1 / (1 - Real.exp (-1)) ∧
      ∑' k, expectedPlanarV k ≤ (1 + 0.12) / 0.1 := by
  have hr_nonneg : 0 ≤ Real.exp (-1) := Real.exp_nonneg _
  have hr_lt : Real.exp (-1) < 1 := by linarith [exp_neg_one_bounds.2]
  have hsum_succ : Summable (fun k ↦ expectedPlanarV (k + 1)) := by
    simp_rw [expectedPlanarV_succ]; exact (summable_geometric_of_lt_one hr_nonneg hr_lt).mul_left _
  have hsum : Summable expectedPlanarV := (summable_nat_add_iff 1).mp hsum_succ
  have htsum : ∑' k, expectedPlanarV k = 1 + Real.cosh 0.1 / (1 - Real.exp (-1)) := by
    rw [hsum.tsum_eq_zero_add, expectedPlanarV_zero]; congr 1; simp_rw [expectedPlanarV_succ]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt, div_eq_mul_inv]
  refine ⟨hsum, htsum, ?_⟩
  rw [htsum]
  have hden : 0.632 ≤ 1 - Real.exp (-1) := by linarith [exp_neg_one_bounds.2]
  have hdiv : Real.cosh 0.1 / (1 - Real.exp (-1)) ≤ 1.006 / 0.632 :=
    div_le_div₀ (by linarith [cosh_point_one_bounds.1]) cosh_point_one_bounds.2 (by norm_num) hden
  linarith

/-- First entry into the ball $\|x\| \le 0.01$ occurs at decision $k = 11$ for both control
directions $\theta \in \{-1, +1\}$. -/
theorem nominal_first_entry_at_11 :
    (∀ θ : PlanarDirection, ∀ k < 11, 0.01 < Real.sqrt (planarV (planarClosedLoopState θ k))) ∧
      (∀ θ : PlanarDirection, Real.sqrt (planarV (planarClosedLoopState θ 11)) ≤ 0.01) := by
  refine ⟨fun θ k hk ↦ ?_, fun θ ↦ ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [planarClosedLoopState, planarV_planarS₀]; norm_num
    · rw [planarV_closedLoopState_eq θ k hk1]
      have hk_sub : k - 1 ≤ 9 := by omega
      have hpow : (Real.exp (-1)) ^ 9 ≤ (Real.exp (-1)) ^ (k - 1) :=
        pow_le_pow_of_le_one (Real.exp_nonneg _) (by linarith [exp_neg_one_bounds.2]) hk_sub
      have hθ : Real.exp (-0.1) ≤ Real.exp (-0.1 * θ.val) :=
        Real.exp_le_exp.mpr (by cases θ <;> norm_num)
      have hpow9 : (0.3678 : ℝ) ^ 9 ≤ (Real.exp (-1)) ^ 9 :=
        pow_le_pow_left₀ (by norm_num) exp_neg_one_bounds.1 9
      nlinarith [mul_le_mul hθ hpow (pow_nonneg (Real.exp_nonneg _) _) (Real.exp_nonneg _),
        exp_neg_point_one_bounds.1]
  · rw [Real.sqrt_le_left (by norm_num), planarV_closedLoopState_eq θ 11 (by decide)]
    simp only [Nat.reduceSubDiff]
    have hθ : Real.exp (-0.1 * θ.val) ≤ Real.exp 0.1 :=
      Real.exp_le_exp.mpr (by cases θ <;> norm_num)
    have hpow10 : (Real.exp (-1)) ^ 10 ≤ (0.368 : ℝ) ^ 10 :=
      pow_le_pow_left₀ (Real.exp_nonneg _) exp_neg_one_bounds.2 10
    nlinarith [mul_le_mul_of_nonneg_right hθ (pow_nonneg (Real.exp_nonneg (-1)) 10),
      exp_point_one_bounds.2, Real.exp_pos 0.1]

/-- Prior/slack comparison at `(p, β) = (0.6, 0.13)`: `hold` (`e = 0.1 ≤ 0.13`) is selected by
one-step lookahead and leaves `B₁ = 0.03` with empty $\mathcal{K}_1$, whereas `test`
(`e = 0.6 e^{0.1} + 0.4 e^{-0.1} - 0.9 ≤ 0.13`) has finite two-step objective
$J_2(a_{\mathrm{test}}) = 0.6 e^{-0.9} + 0.4 e^{-1.1} \approx 0.377$, is selected by two-step
lookahead, and yields zero slack at all subsequent steps. -/
theorem comparison_example_oneStep_vs_twoStep (θ : PlanarDirection) :
    let b₀ := planarPrior 0.6
    let s₁_hold := (planarPsi θ planarS₀ .hold).1
    let B₁_hold := (0.13 : ℝ) - reqSlack planarKernel planarV planarC planarS₀ b₀ .hold
    let B₁_test := (0.13 : ℝ) - reqSlack planarKernel planarV planarC planarS₀ b₀ .test
    reqSlack planarKernel planarV planarC planarS₀ b₀ .hold = 0.1 ∧
      reqSlack planarKernel planarV planarC planarS₀ b₀ .test =
        0.6 * Real.exp 0.1 + 0.4 * Real.exp (-0.1) - 0.9 ∧
      reqSlack planarKernel planarV planarC planarS₀ b₀ .test ≤ 0.13 ∧
      recedingHorizonStep planarKernel (atomicLikelihood planarPsi) planarV planarL planarC
        planarGamma planarU planarCatalog .oneStep planarS₀ b₀ 0.13
        (planarPsi θ planarS₀ .hold) = .selected .hold B₁_hold b₀ ∧
      B₁_hold = 0.03 ∧
      admissibleSet planarKernel planarV planarC planarU s₁_hold b₀ B₁_hold = ∅ ∧
      recedingHorizonStep planarKernel (atomicLikelihood planarPsi) planarV planarL planarC
        planarGamma planarU planarCatalog .oneStep s₁_hold b₀ B₁_hold
        (planarPsi θ s₁_hold .hold) = .noAdmissible ∧
      twoStepObjective planarKernel (atomicLikelihood planarPsi) planarV planarL planarC planarGamma
        planarU planarS₀ b₀ 0.13 .hold = ⊤ ∧
      twoStepObjective planarKernel (atomicLikelihood planarPsi) planarV planarL planarC planarGamma
        planarU planarS₀ b₀ 0.13 .test =
        ((0.6 * Real.exp (-0.9) + 0.4 * Real.exp (-1.1) : ℝ) : EReal) ∧
      (0.376 : ℝ) ≤ 0.6 * Real.exp (-0.9) + 0.4 * Real.exp (-1.1) ∧
      0.6 * Real.exp (-0.9) + 0.4 * Real.exp (-1.1) ≤ 0.378 ∧
      0 < B₁_test ∧
      recedingHorizonStep planarKernel (atomicLikelihood planarPsi) planarV planarL planarC
        planarGamma planarU planarCatalog .twoStep planarS₀ b₀ 0.13
        (planarPsi θ planarS₀ .test) = .selected .test B₁_test (Measure.dirac θ) ∧
      ∀ k ≥ 1,
        reqSlack planarKernel planarV planarC (planarClosedLoopState θ k)
          (Measure.dirac θ) (optimalMode θ) = 0 := by
  classical
  dsimp only
  have hslack_hold : reqSlack planarKernel planarV planarC planarS₀ (planarPrior 0.6) .hold =
      0.1 := by
    rw [reqSlack_planarPrior (by norm_num) (by norm_num), planarV_planarS₀]
    simp [planarGain_hold]; norm_num
  have hslack_test : reqSlack planarKernel planarV planarC planarS₀ (planarPrior 0.6) .test =
      0.6 * Real.exp 0.1 + 0.4 * Real.exp (-0.1) - 0.9 := by
    rw [reqSlack_planarPrior (by norm_num) (by norm_num), planarV_planarS₀, mul_one]
    simp only [planarGain_test]
    have hexp : Real.exp (-2 * -0.05) = Real.exp 0.1 ∧ Real.exp (2 * -0.05) = Real.exp (-0.1) :=
      ⟨by congr 1; norm_num, by congr 1; norm_num⟩
    rw [hexp.1, hexp.2]
    exact (max_eq_left (by linarith [exp_point_one_bounds.1, exp_neg_point_one_bounds.1])).trans
      (by ring)
  have hslack_test_le : reqSlack planarKernel planarV planarC planarS₀ (planarPrior 0.6) .test ≤
      0.13 := by rw [hslack_test]; linarith [exp_point_one_bounds.2, exp_neg_point_one_bounds.2]
  have hB1_hold : (0.13 : ℝ) -
      reqSlack planarKernel planarV planarC planarS₀ (planarPrior 0.6) .hold = 0.03 := by
    rw [hslack_hold]; norm_num
  have hV1_hold : planarV (planarPsi θ planarS₀ .hold).1 = 1 := by
    rw [planarV_planarPsi_fst, planarV_planarS₀]; simp [planarGain_hold]
  have hadm_hold : admissibleSet planarKernel planarV planarC planarU
      (planarPsi θ planarS₀ .hold).1 (planarPrior 0.6) 0.03 = ∅ :=
    admissibleSet_planar_empty_of_small_budget (by norm_num) (by norm_num) (by norm_num) hV1_hold
  have he1 : Real.exp (-0.9) = Real.exp (-1) * Real.exp 0.1 := by
    rw [← Real.exp_add]; congr 1; norm_num
  have he2 : Real.exp (-1.1) = Real.exp (-1) * Real.exp (-0.1) := by
    rw [← Real.exp_add]; congr 1; norm_num
  have hscore_test :
      twoStepObjective planarKernel (atomicLikelihood planarPsi) planarV planarL planarC planarGamma
        planarU planarS₀ (planarPrior 0.6) 0.13 .test =
        ((0.6 * Real.exp (-0.9) + 0.4 * Real.exp (-1.1) : ℝ) : EReal) := by
    rw [twoStepObjective_planar_test (by norm_num) (by norm_num) hslack_test_le, he1, he2]
    congr 1; linarith
  have hB1_test_pos : 0 < (0.13 : ℝ) -
      reqSlack planarKernel planarV planarC planarS₀ (planarPrior 0.6) .test := by
    linarith [hslack_test, exp_point_one_bounds.2, exp_neg_point_one_bounds.2]
  have hnum_low : (0.376 : ℝ) ≤ 0.6 * Real.exp (-0.9) + 0.4 * Real.exp (-1.1) := by
    rw [he1, he2]; nlinarith [exp_neg_one_bounds.1, exp_point_one_bounds.1,
      exp_neg_point_one_bounds.1, Real.exp_pos (-1), Real.exp_pos 0.1, Real.exp_pos (-0.1)]
  have hnum_high : 0.6 * Real.exp (-0.9) + 0.4 * Real.exp (-1.1) ≤ 0.378 := by
    rw [he1, he2]; nlinarith [exp_neg_one_bounds.2, exp_point_one_bounds.2,
      exp_neg_point_one_bounds.2, Real.exp_pos (-1), Real.exp_pos 0.1, Real.exp_pos (-0.1)]
  have hadm_iff := planar_k0_admissibleSet_iff (p := 0.6) (β := 0.13) (by norm_num) (by norm_num)
    (by linarith [hslack_hold]) hslack_test_le (by norm_num)
  have h1step_hold : recedingHorizonStep planarKernel (atomicLikelihood planarPsi) planarV planarL
      planarC planarGamma planarU planarCatalog .oneStep planarS₀ (planarPrior 0.6) 0.13
      (planarPsi θ planarS₀ .hold) =
      .selected .hold
        ((0.13 : ℝ) - reqSlack planarKernel planarV planarC planarS₀ (planarPrior 0.6) .hold)
        (planarPrior 0.6) := by
    have hadm_eq :
        planarCatalog.filter (fun a ↦ decide (a = .hold ∨ a = .test)) = [.hold, .test] := by
      simp [planarCatalog_def]
    have hscore_hold : horizonScore planarKernel (atomicLikelihood planarPsi) planarV planarL
        planarC planarGamma planarU .oneStep planarS₀ (planarPrior 0.6) 0.13 .hold =
        (1 : EReal) := by
      rw [horizonScore_oneStep_of_integrable
        (integrable_predictiveMeasure_planarPrior (by norm_num) (by norm_num) _ _ _),
        postMean_planarPrior (by norm_num) (by norm_num), planarV_planarS₀]
      simp [planarGain_hold]
    have hscore_test1 : horizonScore planarKernel (atomicLikelihood planarPsi) planarV planarL
        planarC planarGamma planarU .oneStep planarS₀ (planarPrior 0.6) 0.13 .test =
        ((0.6 * Real.exp 0.1 + 0.4 * Real.exp (-0.1) : ℝ) : EReal) := by
      rw [horizonScore_oneStep_of_integrable
        (integrable_predictiveMeasure_planarPrior (by norm_num) (by norm_num) _ _ _),
        postMean_planarPrior (by norm_num) (by norm_num), planarV_planarS₀, mul_one]
      simp only [planarGain_test]
      have hexp : Real.exp (-2 * -0.05) = Real.exp 0.1 ∧ Real.exp (2 * -0.05) = Real.exp (-0.1) :=
        ⟨by congr 1; norm_num, by congr 1; norm_num⟩
      rw [hexp.1, hexp.2]; congr 1; ring
    have h1_top : (1 : EReal) ≠ ⊤ := by intro h; cases h
    have hlam_hold : 0 < ∫ ϑ, atomicLikelihood planarPsi ϑ (planarPsi θ planarS₀ .hold).1
        (planarPsi θ planarS₀ .hold).2 planarS₀ .hold ∂planarPrior 0.6 := by
      have h1 : Integrable (fun ϑ ↦ atomicLikelihood planarPsi ϑ (planarPsi θ planarS₀ .hold).1
          (planarPsi θ planarS₀ .hold).2 planarS₀ .hold)
          (ENNReal.ofReal 0.6 • Measure.dirac .neg) :=
        (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
      have h2 : Integrable (fun ϑ ↦ atomicLikelihood planarPsi ϑ (planarPsi θ planarS₀ .hold).1
          (planarPsi θ planarS₀ .hold).2 planarS₀ .hold)
          (ENNReal.ofReal (1 - 0.6) • Measure.dirac .pos) :=
        (integrable_dirac (by norm_num)).smul_measure ENNReal.ofReal_ne_top
      rw [planarPrior, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
        integral_dirac_fun, integral_dirac_fun, atomicLikelihood_def, atomicLikelihood_def,
        Prod.mk.eta, planarPsi_hold_eq_neg θ planarS₀, planarPsi_hold_eq_neg .pos planarS₀]
      simp only [↓reduceIte, smul_eq_mul, mul_one,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 0.6),
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - 0.6)]
      norm_num
    have hb_hold : bayesUpdate (atomicLikelihood planarPsi) (planarPrior 0.6) planarS₀ .hold
        (planarPsi θ planarS₀ .hold).1 (planarPsi θ planarS₀ .hold).2 = planarPrior 0.6 := by
      rw [planarPsi_hold_eq_neg θ planarS₀]
      exact bayesUpdate_planarPrior_hold (by norm_num) (by norm_num) planarS₀
    refine (recedingHorizonStep_eq_selected_of_min
      (p₁ := fun a ↦ decide (a = .hold ∨ a = .test)) (fun a ↦ by simp [hadm_iff a])
      (by simp [planarCatalog_def])
      (fun a ha ↦ by
        rw [hadm_eq] at ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · rw [hscore_hold]; exact h1_top
        · rw [hscore_test1]; exact EReal.coe_ne_top _)
      (fun y hy hne ↦ by
        rw [hadm_eq] at hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact absurd rfl hne
        · rw [hscore_hold, hscore_test1, ← EReal.coe_one, EReal.coe_lt_coe_iff]
          linarith [exp_point_one_bounds.1, exp_neg_point_one_bounds.1])
      hlam_hold).trans ?_
    rw [hb_hold]
  refine ⟨hslack_hold, hslack_test, hslack_test_le, h1step_hold, hB1_hold,
    by rw [hB1_hold]; exact hadm_hold,
    by rw [hB1_hold]; exact recedingHorizonStep_eq_noAdmissible (fun a _ ↦ by
      rw [hadm_hold]; exact Set.notMem_empty a),
    twoStepObjective_planar_hold_eq_top (by norm_num) (by norm_num) (by norm_num),
    hscore_test, hnum_low, hnum_high, hB1_test_pos,
    planar_k0_twoStep_selected (by norm_num) (by norm_num) (by norm_num) hslack_test_le
      (by norm_num) θ,
    fun k hk ↦ (planarClosedLoop_recursively_feasible θ).2.2 k hk |>.2.1⟩

end NominalAndComparisonCases

end Papers.arxiv_2610_07674
