module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Ali Hamza, "On the blow-up of
   solutions to scale-invariant wave equations with damping and mass: Beyond the positive
   discriminant restriction", arXiv:2604.06478, https://arxiv.org/abs/2604.06478. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2604_06478/README.md.
-/

public import Papers.arxiv_2604_06478.Defs
public import Papers.arxiv_2604_06478.TestFunctions
public import Papers.arxiv_2604_06478.FunctionalIdentities
public import Papers.arxiv_2604_06478.IntegralInequalities
public import Papers.arxiv_2604_06478.NonlinearBlowupODE

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Finite-Time Blow-Up and Lifespan Upper Bounds Beyond Positive Discriminant

This module assembles the functional identities, Volterra comparison bounds, and nonlinear
power-law differential inequalities into the main finite-time blow-up theorem of
`arXiv:2604.06478` under standard Lean axioms, covering all discriminant signs
$\delta(\mu, \nu) = (\mu - 1)^2 - 4\nu^2 \in \mathbb{R}$, including $\delta < 0$.

## Main declarations

* `Papers.arxiv_2604_06478.functionalF_nonneg`,
  `Papers.arxiv_2604_06478.functionalF_pos`,
  `Papers.arxiv_2604_06478.functionalF_pos_of_f_ne_zero`,
  `Papers.arxiv_2604_06478.functionalF_ge_const_on_Ico_one`: Lemma 3.4
  instantiated for energy solutions with forward light-cone support, together with the boundary
  witness `functionalF_zero_eq_zero_of_initial_f_zero` at `t = 0`.
* `Papers.arxiv_2604_06478.functionalG_nonneg`,
  `Papers.arxiv_2604_06478.functionalG_ge_const_on_Ico_one`: Lemma 3.5
  instantiated for energy solutions with forward light-cone support.
* `Papers.arxiv_2604_06478.blowup_lifespan_upper_bound`,
  `Papers.arxiv_2604_06478.blowup_lifespan_upper_bound_forall_shift`,
  `Papers.arxiv_2604_06478.blowup_lifespan_upper_bound_of_discriminant_neg`: Theorem 2.2
  (`\label{blowup01}`, `\eqref{life2}`), establishing the small-data lifespan upper bound
  $$T \le C_d \, \varepsilon^{-\frac{2(p - 1)}{2 - (n + d - 1)(p - 1)}}$$
  for every $1 < p < p_{\mathrm{Gla}}(n + \mu)$ and $d \in (\mu, \frac{p + 1}{p - 1} - n)$
  irrespective of the sign of $\delta(\mu, \nu)$.
* `Papers.arxiv_2604_06478.lifespanExponent_strictMonoOn`,
  `Papers.arxiv_2604_06478.lifespanExponent_gt_damping_exponent`,
  `Ioo_damping_shift_eq_empty_at_glasseyExponent`: Remarks 2.3 and 2.4 on the monotonicity of
  the perturbed lifespan exponent
  and emptiness of the shift interval at the critical threshold $p = p_{\mathrm{Gla}}(n + \mu)$.
* `Papers.arxiv_2604_06478.exists_joint_negative_discriminant_blowup_data`: non-vacuity witness
  verifying that all hypotheses of `blowup_lifespan_upper_bound` hold jointly in the negative
  discriminant regime $\delta(\mu, \nu) < 0$.

## Source correspondence

* `Hamza_ARxiv1.tex` (`arXiv:2604.06478`):
  * Section 2 (Theorem 2.2 `\label{blowup01}`, `\eqref{life2}`, Remarks 2.3–2.4
    `\label{Perturb1}`, lines 192–219).
  * Section 3.2–3.3 (Lemma 3.4 `\label{F1-n}`, `\eqref{F1postive0}`–`\eqref{F1postive}`,
    Lemma 3.5 `\label{F21}`, `\eqref{F2postive0}`–`\eqref{F2postive}`, lines 350–636).
  * Section 4 (Proof of Theorem 2.2 `\label{blowup01}`, lines 650–728).
-/

public section

noncomputable section

namespace Papers.arxiv_2604_06478

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Interval Topology

/-! ### Private initial-data integrability and sign helpers -/

private theorem integrable_initial_mul_spatialPhi {n : ℕ} {R : ℝ}
    {f : H1Space n} {g : L2Space n} (hfg : IsNonnegCompactInitialData n R f g) (η : ℝ) :
    Integrable (fun x ↦ TauCeti.W1p.value f x * spatialPhi n η x) volume ∧
      Integrable (fun x ↦ g x * spatialPhi n η x) volume := by
  rw [isNonnegCompactInitialData_iff] at hfg
  exact ⟨integrable_mul_of_ae_ball_zero_of_continuous (TauCeti.W1p.value f) hfg.2.2.1
      (continuous_spatialPhi n η),
    integrable_mul_of_ae_ball_zero_of_continuous g hfg.2.2.2 (continuous_spatialPhi n η)⟩

private theorem initConstC0_pos_of_initial {n : ℕ} (hn : 1 ≤ n) {R : ℝ}
    {f : H1Space n} {g : L2Space n} (hfg : IsNonnegCompactInitialData n R f g)
    (hne : f ≠ 0 ∨ g ≠ 0) (η : ℝ) :
    0 < initConstC0 η (TauCeti.W1p.value f) g := by
  rw [initConstC0_def]
  exact hfg.integral_add_mul_pos hne (continuous_spatialPhi n η) (spatialPhi_pos hn η)

private theorem initConstC0_le_initConstC1_of_initial {n : ℕ} {μ d η R : ℝ}
    (hμ : 0 ≤ μ) (hd : 0 ≤ d) (hη : d + 2 ≤ η)
    {f : H1Space n} {g : L2Space n} (hfg : IsNonnegCompactInitialData n R f g) :
    initConstC0 η (TauCeti.W1p.value f) g ≤ initConstC1 μ d η (TauCeti.W1p.value f) g := by
  obtain ⟨hf_int, hg_int⟩ := integrable_initial_mul_spatialPhi hfg η
  rw [isNonnegCompactInitialData_iff] at hfg
  exact initConstC0_le_initConstC1 hμ hd hη hf_int hg_int hfg.1

private theorem functionalF_zero_nonneg_of_initial {n : ℕ} {μ ν p ε T R : ℝ}
    {f : H1Space n} {g : L2Space n} (sol : EnergySolution n μ ν p ε T f g)
    (hfg : IsNonnegCompactInitialData n R f g) (hε : 0 ≤ ε) (d η : ℝ) :
    0 ≤ functionalF sol d η 0 := by
  rw [isNonnegCompactInitialData_iff] at hfg
  rw [functionalF_zero]
  exact mul_nonneg hε (integral_mul_spatialPhi_nonneg η hfg.1)

private theorem functionalG_zero_nonneg_of_initial {n : ℕ} {μ ν p ε T R : ℝ}
    {f : H1Space n} {g : L2Space n} (sol : EnergySolution n μ ν p ε T f g)
    (hfg : IsNonnegCompactInitialData n R f g) (hε : 0 ≤ ε) (d η : ℝ) :
    0 ≤ functionalG sol d η 0 := by
  rw [isNonnegCompactInitialData_iff] at hfg
  rw [functionalG_zero]
  exact mul_nonneg hε (integral_mul_spatialPhi_nonneg η hfg.2.1)

/-! ### Instantiated functional lower bounds (Lemmas 3.4 and 3.5) -/

/-- First-functional non-negativity for an energy solution with forward light-cone support and
non-negative non-trivial compactly supported initial data: $\mathcal{F}_d^\eta(t) \ge 0$ for all
$t \in [0, T)$ whenever $d > \mu$ and $\eta \ge \eta_0(d, \mu, \nu)$. -/
theorem functionalF_nonneg {n : ℕ} (hn : 1 ≤ n) {μ ν d η p ε T R : ℝ}
    (hμ : 0 < μ) (hμd : μ < d) (hη : etaZero d μ ν ≤ η) (hp : 0 < p) (hε : 0 ≤ ε)
    {f : H1Space n} {g : L2Space n} (hfg : IsNonnegCompactInitialData n R f g)
    (hne : f ≠ 0 ∨ g ≠ 0) (sol : EnergySolution n μ ν p ε T f g)
    (hcone : HasConeSupport sol R) {t : ℝ} (ht : t ∈ Ico 0 T) :
    0 ≤ functionalF sol d η t := by
  have hC₀_pos := initConstC0_pos_of_initial hn hfg hne η
  have hC₀C₁ := initConstC0_le_initConstC1_of_initial hμ.le (by linarith)
    ((add_two_le_etaZero d μ ν).trans hη) hfg
  exact first_functional_nonneg hμ hμd ((etaTilde_le_etaZero hμ hμd ν).trans hη)
    (functionalF_zero_nonneg_of_initial sol hfg hε d η)
    (mul_nonneg hε (hC₀_pos.le.trans hC₀C₁))
    (fun s hs ↦ nonlinearSlice_nonneg hn sol d η (by linarith [hs.1]))
    (fun s hs ↦ intervalIntegrable_nonlinearSlice sol hcone hp d η hs)
    (hasDerivWithinAt_functionalF sol hcone d η)
    (fun s hs ↦ functional_volterra_eq5bis sol hcone hp d η hs) ht

/-- Strict positivity of the first functional on $(0, T)$ under non-trivial initial data
$(f, g) \ne (0, 0)$: $\mathcal{F}_d^\eta(t) > 0$ for all $t \in (0, T)$ whenever $\varepsilon > 0$,
$d > \mu$, and $\eta \ge \eta_0(d, \mu, \nu)$. -/
theorem functionalF_pos {n : ℕ} (hn : 1 ≤ n) {μ ν d η p ε T R : ℝ}
    (hμ : 0 < μ) (hμd : μ < d) (hη : etaZero d μ ν ≤ η) (hp : 0 < p) (hε : 0 < ε)
    {f : H1Space n} {g : L2Space n} (hfg : IsNonnegCompactInitialData n R f g)
    (hne : f ≠ 0 ∨ g ≠ 0) (sol : EnergySolution n μ ν p ε T f g)
    (hcone : HasConeSupport sol R) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    0 < functionalF sol d η t := by
  have hC₀_pos := initConstC0_pos_of_initial hn hfg hne η
  have hC₀C₁ := initConstC0_le_initConstC1_of_initial hμ.le (by linarith)
    ((add_two_le_etaZero d μ ν).trans hη) hfg
  have hge := first_functional_ge_one_sub_exp hμ hμd ((etaTilde_le_etaZero hμ hμd ν).trans hη)
    hε hC₀_pos.le hC₀C₁ (functionalF_zero_nonneg_of_initial sol hfg hε.le d η)
    (fun s hs ↦ nonlinearSlice_nonneg hn sol d η (by linarith [hs.1]))
    (fun s hs ↦ intervalIntegrable_nonlinearSlice sol hcone hp d η hs)
    (hasDerivWithinAt_functionalF sol hcone d η)
    (fun s hs ↦ functional_volterra_eq5bis sol hcone hp d η hs) ⟨ht.1.le, ht.2⟩
  have hη_pos : 0 < η := lt_of_lt_of_le zero_lt_two ((two_le_etaZero hμ hμd ν).trans hη)
  have hexp_lt : Real.exp (-η * t) < 1 := by
    rw [Real.exp_lt_one_iff]; nlinarith [ht.1]
  have hpos : 0 < (ε * initConstC0 η (TauCeti.W1p.value f) g / (2 * η)) *
      (1 - Real.exp (-η * t)) :=
    mul_pos (div_pos (mul_pos hε hC₀_pos) (by positivity)) (by linarith)
  linarith

/-- Strict positivity of the first functional on $[0, T)$ when the initial displacement $f$ is
non-zero: $\mathcal{F}_d^\eta(t) > 0$ for all $t \in [0, T)$ whenever $f \ne 0$, $\varepsilon > 0$,
$d > \mu$, and $\eta \ge \eta_0(d, \mu, \nu)$. -/
theorem functionalF_pos_of_f_ne_zero {n : ℕ} (hn : 1 ≤ n) {μ ν d η p ε T R : ℝ}
    (hμ : 0 < μ) (hμd : μ < d) (hη : etaZero d μ ν ≤ η) (hp : 0 < p) (hε : 0 < ε)
    {f : H1Space n} {g : L2Space n} (hfg : IsNonnegCompactInitialData n R f g)
    (hf : f ≠ 0) (sol : EnergySolution n μ ν p ε T f g)
    (hcone : HasConeSupport sol R) {t : ℝ} (ht : t ∈ Ico 0 T) :
    0 < functionalF sol d η t := by
  have hfg_full := (isNonnegCompactInitialData_iff n R f g).mp hfg
  have hf_int := (integrable_initial_mul_spatialPhi hfg η).1
  have hf_ne_ae : ¬ ((TauCeti.W1p.value f : Space n → ℝ) =ᵐ[volume] 0) := fun hae ↦
    hf (TauCeti.W1p.ext_value (Lp.ext (by
      rw [w1p_value_zero]
      exact EventuallyEq.trans (MeasureTheory.ae_restrict_of_ae hae)
        (Lp.coeFn_zero ℝ 2 _).symm)))
  have hF0_pos : 0 < functionalF sol d η 0 := by
    rw [functionalF_zero]
    exact mul_pos hε (integral_mul_spatialPhi_pos hn η hf_int hfg_full.1 hf_ne_ae)
  have hC₀_pos := initConstC0_pos_of_initial hn hfg (Or.inl hf) η
  have hC₀C₁ := initConstC0_le_initConstC1_of_initial hμ.le (by linarith)
    ((add_two_le_etaZero d μ ν).trans hη) hfg
  exact first_functional_pos_of_pos_init hμ hμd ((etaTilde_le_etaZero hμ hμd ν).trans hη)
    hF0_pos (mul_nonneg hε.le (hC₀_pos.le.trans hC₀C₁))
    (fun s hs ↦ nonlinearSlice_nonneg hn sol d η (by linarith [hs.1]))
    (fun s hs ↦ intervalIntegrable_nonlinearSlice sol hcone hp d η hs)
    (hasDerivWithinAt_functionalF sol hcone d η)
    (fun s hs ↦ functional_volterra_eq5bis sol hcone hp d η hs) ht

/-- Sharpness at $t = 0$: there exist non-negative compactly supported initial data $(0, g)$ with
$g \ne 0$ (satisfying $f \ne 0 \lor g \ne 0$), and for any energy solution with initial data
$(0, g)$ one has $\mathcal{F}_d^\eta(0) = 0$. -/
theorem functionalF_zero_eq_zero_of_initial_f_zero {n : ℕ} {R : ℝ} (hR : 0 < R) :
    ∃ g : L2Space n, IsNonnegCompactInitialData n R 0 g ∧ g ≠ 0 ∧
      ∀ (μ ν p ε T d η : ℝ) (sol : EnergySolution n μ ν p ε T 0 g),
        functionalF sol d η 0 = 0 := by
  obtain ⟨f₀, g₀, hfg₀, _, hg₀_ne⟩ := exists_nonnegCompactInitialData_ne_zero n hR
  have hfg₀' := (isNonnegCompactInitialData_iff n R f₀ g₀).mp hfg₀
  have h0_nn : ∀ᵐ x ∂(volume : Measure (Space n)), 0 ≤ TauCeti.W1p.value (0 : H1Space n) x := by
    filter_upwards [ae_of_all _ fun _ ↦ le_refl (0 : ℝ)] with x _
    simp
  have h0_supp : ∀ᵐ x ∂(volume : Measure (Space n)),
      x ∉ Metric.ball (0 : Space n) R → TauCeti.W1p.value (0 : H1Space n) x = 0 := by
    filter_upwards with x _; simp
  refine ⟨g₀, (isNonnegCompactInitialData_iff n R 0 g₀).mpr
      ⟨h0_nn, hfg₀'.2.1, h0_supp, hfg₀'.2.2.2⟩, hg₀_ne, fun μ ν p ε T d η sol ↦ ?_⟩
  rw [functionalF_zero]
  simp

/-- Uniform coercive lower bound on the first functional:
$$\mathcal{F}_d^\eta(t) \ge \frac{C_0^\eta(f, g)}{4 \eta} \varepsilon, \qquad t \in [1, T),$$
for all $d > \mu$ and $\eta \ge \eta_0(d, \mu, \nu)$. -/
theorem functionalF_ge_const_on_Ico_one {n : ℕ} (hn : 1 ≤ n) {μ ν d η p ε T R : ℝ}
    (hμ : 0 < μ) (hμd : μ < d) (hη : etaZero d μ ν ≤ η) (hp : 0 < p) (hε : 0 < ε)
    {f : H1Space n} {g : L2Space n} (hfg : IsNonnegCompactInitialData n R f g)
    (hne : f ≠ 0 ∨ g ≠ 0) (sol : EnergySolution n μ ν p ε T f g)
    (hcone : HasConeSupport sol R) {t : ℝ} (ht : t ∈ Ico 1 T) :
    (initConstC0 η (TauCeti.W1p.value f) g / (4 * η)) * ε ≤ functionalF sol d η t := by
  have hC₀_pos := initConstC0_pos_of_initial hn hfg hne η
  have hC₀C₁ := initConstC0_le_initConstC1_of_initial hμ.le (by linarith)
    ((add_two_le_etaZero d μ ν).trans hη) hfg
  exact first_functional_ge_const_on_Ico_one hμ hμd ((etaTilde_le_etaZero hμ hμd ν).trans hη)
    hε hC₀_pos.le hC₀C₁ (functionalF_zero_nonneg_of_initial sol hfg hε.le d η)
    (fun s hs ↦ nonlinearSlice_nonneg hn sol d η (by linarith [hs.1]))
    (fun s hs ↦ intervalIntegrable_nonlinearSlice sol hcone hp d η hs)
    (hasDerivWithinAt_functionalF sol hcone d η)
    (fun s hs ↦ functional_volterra_eq5bis sol hcone hp d η hs) ht

/-- Second-functional non-negativity $\mathcal{G}_d^\eta(t) \ge 0$ for all $t \in [0, T)$ whenever
$d > \mu$ and $\eta \ge \eta_1(d, \mu, \nu)$. -/
theorem functionalG_nonneg {n : ℕ} (hn : 1 ≤ n) {μ ν d η p ε T R : ℝ}
    (hμ : 0 < μ) (hμd : μ < d) (hη : etaOne d μ ν ≤ η) (hp : 0 < p) (hε : 0 ≤ ε)
    {f : H1Space n} {g : L2Space n} (hfg : IsNonnegCompactInitialData n R f g)
    (hne : f ≠ 0 ∨ g ≠ 0) (sol : EnergySolution n μ ν p ε T f g)
    (hcone : HasConeSupport sol R) {t : ℝ} (ht : t ∈ Ico 0 T) :
    0 ≤ functionalG sol d η t := by
  have hC₀_pos := initConstC0_pos_of_initial hn hfg hne η
  have hC₀C₁ := initConstC0_le_initConstC1_of_initial hμ.le (by linarith)
    ((add_two_le_etaZero d μ ν).trans ((etaZero_le_etaOne hμ hμd ν).trans hη)) hfg
  exact second_functional_nonneg hμ hμd hη (functionalG_zero_nonneg_of_initial sol hfg hε d η)
    hC₀_pos.le hC₀C₁ hε
    (fun s hs ↦ first_functional_nonneg hμ hμd ((etaTilde_le_etaOne hμ hμd ν).trans hη)
      (functionalF_zero_nonneg_of_initial sol hfg hε d η)
      (mul_nonneg hε (hC₀_pos.le.trans hC₀C₁))
      (fun r hr ↦ nonlinearSlice_nonneg hn sol d η (by linarith [hr.1]))
      (fun r hr ↦ intervalIntegrable_nonlinearSlice sol hcone hp d η hr)
      (hasDerivWithinAt_functionalF sol hcone d η)
      (fun r hr ↦ functional_volterra_eq5bis sol hcone hp d η hr) hs)
    (fun s hs ↦ nonlinearSlice_nonneg hn sol d η (by linarith [hs.1]))
    (fun s hs ↦ intervalIntegrable_nonlinearSlice sol hcone hp d η hs)
    (hasDerivWithinAt_functionalF sol hcone d η)
    (fun s hs ↦ functional_volterra_eq5bis sol hcone hp d η hs) ht

/-- Uniform coercive lower bound on the second functional:
$$\mathcal{G}_d^\eta(t) \ge \frac{C_0^\eta(f, g)}{18} \varepsilon, \qquad t \in [1, T),$$
for all $d > \mu$ and $\eta \ge \eta_1(d, \mu, \nu)$. -/
theorem functionalG_ge_const_on_Ico_one {n : ℕ} (hn : 1 ≤ n) {μ ν d η p ε T R : ℝ}
    (hμ : 0 < μ) (hμd : μ < d) (hη : etaOne d μ ν ≤ η) (hp : 0 < p) (hε : 0 ≤ ε)
    {f : H1Space n} {g : L2Space n} (hfg : IsNonnegCompactInitialData n R f g)
    (hne : f ≠ 0 ∨ g ≠ 0) (sol : EnergySolution n μ ν p ε T f g)
    (hcone : HasConeSupport sol R) {t : ℝ} (ht : t ∈ Ico 1 T) :
    (initConstC0 η (TauCeti.W1p.value f) g / 18) * ε ≤ functionalG sol d η t := by
  have hC₀_pos := initConstC0_pos_of_initial hn hfg hne η
  have hC₀C₁ := initConstC0_le_initConstC1_of_initial hμ.le (by linarith)
    ((add_two_le_etaZero d μ ν).trans ((etaZero_le_etaOne hμ hμd ν).trans hη)) hfg
  exact second_functional_ge_const_on_Ico_one hμ hμd hη
    (functionalG_zero_nonneg_of_initial sol hfg hε d η) hC₀_pos.le hC₀C₁ hε
    (fun s hs ↦ first_functional_nonneg hμ hμd ((etaTilde_le_etaOne hμ hμd ν).trans hη)
      (functionalF_zero_nonneg_of_initial sol hfg hε d η)
      (mul_nonneg hε (hC₀_pos.le.trans hC₀C₁))
      (fun r hr ↦ nonlinearSlice_nonneg hn sol d η (by linarith [hr.1]))
      (fun r hr ↦ intervalIntegrable_nonlinearSlice sol hcone hp d η hr)
      (hasDerivWithinAt_functionalF sol hcone d η)
      (fun r hr ↦ functional_volterra_eq5bis sol hcone hp d η hr) hs)
    (fun s hs ↦ nonlinearSlice_nonneg hn sol d η (by linarith [hs.1]))
    (fun s hs ↦ intervalIntegrable_nonlinearSlice sol hcone hp d η hs)
    (hasDerivWithinAt_functionalF sol hcone d η)
    (fun s hs ↦ functional_volterra_eq5bis sol hcone hp d η hs) ht

/-! ### Main finite-time blow-up theorem (`\label{blowup01}`, `\eqref{life2}`) -/

/-- Small-data finite-time blow-up lifespan upper bound: let $n \ge 1$, $\mu > 0$,
$\nu \in \mathbb{R}$, $p > 1$, and $d \in (\mu, \frac{p + 1}{p - 1} - n)$. For any non-negative,
non-trivial compactly supported initial data $(f, g) \in H^1(\mathbb{R}^n) \times
L^2(\mathbb{R}^n)$ supported in $B(0, R)$, there exist constants $C_d > 0$ and $\varepsilon_0 > 0$
(independent of $\varepsilon$, $T$, and $u$) such that every energy solution $u$ on $[0, T)$ with
$0 < \varepsilon \le \varepsilon_0$ and $\mathrm{supp}(u) \subseteq \{(x, t) : \|x\| \le t + R\}$
has lifespan bounded by
$$T \le C_d \, \varepsilon^{-\frac{2(p - 1)}{2 - (n + d - 1)(p - 1)}}.$$ -/
theorem blowup_lifespan_upper_bound {n : ℕ} (hn : 1 ≤ n) {μ ν p R d : ℝ}
    (hμ : 0 < μ) (hp : 1 < p)
    {f : H1Space n} {g : L2Space n} (hfg : IsNonnegCompactInitialData n R f g)
    (hne : f ≠ 0 ∨ g ≠ 0) (hd : d ∈ Ioo μ ((p + 1) / (p - 1) - (n : ℝ))) :
    ∃ C_d > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ T > 0,
      ∀ sol : EnergySolution n μ ν p ε T f g, HasConeSupport sol R →
        T ≤ C_d * ε ^ (-(2 * (p - 1) / (2 - ((n : ℝ) + d - 1) * (p - 1)))) := by
  set η : ℝ := etaOne d μ ν
  set C₀ : ℝ := initConstC0 η (TauCeti.W1p.value f) g
  have hR_pos : 0 < R := hfg.radius_pos hne
  have hη_pos : 0 < η := lt_of_lt_of_le zero_lt_two (two_le_etaOne hμ hd.1 ν)
  have hC₀_pos : 0 < C₀ := initConstC0_pos_of_initial hn hfg hne η
  have hθ_pos : 0 < blowUpTheta n d p := (blowUpTheta_pos_iff hp).mpr hd.2
  obtain ⟨C_nonlin, hC_nonlin_pos, hN_lower_core⟩ :=
    exists_rpow_integral_closedBall_testPsi_ge hn d hR_pos.le hη_pos hp
  refine ⟨lifespanConstCd n d p C₀ C_nonlin,
    lifespanConstCd_pos hp hθ_pos hC₀_pos hC_nonlin_pos,
    lifespanThresholdEps0 n d p C₀ C_nonlin,
    lifespanThresholdEps0_pos hp hθ_pos hC₀_pos hC_nonlin_pos,
    fun ε hε T hT sol hcone ↦ ?_⟩
  have hC₀C₁ : C₀ ≤ initConstC1 μ d η (TauCeti.W1p.value f) g :=
    initConstC0_le_initConstC1_of_initial hμ.le (by linarith [hd.1])
      ((add_two_le_etaZero d μ ν).trans (etaZero_le_etaOne hμ hd.1 ν)) hfg
  have hN_lower : ∀ t ∈ Ico 1 T, ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioo 1 t),
      C_nonlin * (functionalG sol d η s) ^ p *
          (1 + s) ^ (-(((n : ℝ) + d - 1) * (p - 1) / 2)) ≤
        nonlinearSlice sol d η s := by
    intro t ht
    have ht0 : t ∈ Ico 0 T := ⟨zero_le_one.trans ht.1, ht.2⟩
    have hae_int := (ae_restrict_iff' measurableSet_Ioo).mp
      (ae_integrable_nonlinearSlice sol hcone (zero_lt_one.trans hp) d η ht0)
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae_int] with s hs_int hs_Ioo
    have hs : s ∈ Ico 1 T := ⟨hs_Ioo.1.le, hs_Ioo.2.trans ht.2⟩
    have hs0 : 0 ≤ s := zero_le_one.trans hs.1
    have htm1 : -1 < s := by linarith
    have hsR : 0 < s + R := by linarith
    have hGs_nn : 0 ≤ functionalG sol d η s :=
      functionalG_nonneg hn hμ hd.1 le_rfl (zero_lt_one.trans hp) hε.1.le hfg hne sol hcone
        ⟨hs0, hs.2⟩
    set B : Set (Space n) := Metric.closedBall (0 : Space n) (s + R)
    have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
    have hs_Ico : s ∈ Ico 0 T := ⟨hs0, hs.2⟩
    have hG_ball : functionalG sol d η s = ∫ x in B, sol.ut s x * testPsi n d η x s := by
      rw [functionalG_def, ← integral_indicator hB_meas]; refine integral_congr_ae ?_
      filter_upwards [hcone.ut_ae_eq_zero hs_Ico] with x hut
      by_cases hxB : x ∈ B
      · simp [hxB]
      · simp [hxB, hut (by simpa [B, Metric.mem_closedBall, dist_zero_right] using hxB)]
    have hN_ball : nonlinearSlice sol d η s =
        ∫ x in B, |sol.ut s x| ^ p * testPsi n d η x s := by
      rw [nonlinearSlice_def, ← integral_indicator hB_meas]; refine integral_congr_ae ?_
      filter_upwards [sol.utSpacetime_ae_eq s hs_Ico, hcone.utSpacetime_ae_eq_zero hs_Ico]
        with x hae hut
      by_cases hxB : x ∈ B
      · simp [hxB, hae]
      · simp [hxB, hut (by simpa [B, Metric.mem_closedBall, dist_zero_right] using hxB),
          Real.zero_rpow (zero_lt_one.trans hp).ne']
    have hint_psi_B : IntegrableOn (fun x ↦ testPsi n d η x s) B volume :=
      integrableOn_testPsi n d η s (s + R)
    have hint_abs_B : IntegrableOn (fun x ↦ |sol.ut s x| * testPsi n d η x s) B volume := by
      have h0 : IntegrableOn (fun x ↦ sol.ut s x * testPsi n d η x s) B volume :=
        (integrable_mul_of_ae_ball_zero_of_continuous (sol.ut s) (R := s + R + 1)
          (by
            filter_upwards [hcone.ut_ae_eq_zero hs_Ico] with x hut hx_not
            have hle : s + R + 1 ≤ ‖x‖ := by
              simpa [Metric.mem_ball, dist_zero_right] using hx_not
            exact hut (by linarith))
          (contDiff_testPsi_left n d η s (k := 0)).continuous).integrableOn
      refine h0.norm.congr (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (testPsi_pos hn htm1 d η x)]
    have hG_le_abs : functionalG sol d η s ≤ ∫ x in B, |sol.ut s x| * testPsi n d η x s := by
      rw [hG_ball]
      calc ∫ x in B, sol.ut s x * testPsi n d η x s
          ≤ ‖∫ x in B, sol.ut s x * testPsi n d η x s‖ := Real.le_norm_self _
        _ ≤ ∫ x in B, ‖sol.ut s x * testPsi n d η x s‖ := norm_integral_le_integral_norm _
        _ = ∫ x in B, |sol.ut s x| * testPsi n d η x s := by
            refine setIntegral_congr_fun hB_meas fun x _ ↦ ?_
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (testPsi_pos hn htm1 d η x)]
    have hint_N_B : IntegrableOn (fun x ↦ |sol.ut s x| ^ p * testPsi n d η x s) B volume := by
      refine (hs_int ⟨hs_Ioo.1.trans' zero_lt_one, hs_Ioo.2⟩).integrableOn.congr ?_
      filter_upwards [ae_restrict_of_forall_mem hB_meas fun x _ ↦ trivial,
        (sol.utSpacetime_ae_eq s hs_Ico).restrict] with x _ hae
      simp [hae]
    have h1p : 0 ≤ 1 / p := by positivity
    have h1q : 0 ≤ 1 - 1 / p := by
      have : 1 / p ≤ 1 := (div_le_one (zero_lt_one.trans hp)).mpr hp.le; linarith
    have hsum : 1 / p + (1 - 1 / p) = 1 := by ring
    have hp0 : 0 < p := zero_lt_one.trans hp
    have hholder_enn :
        (∫⁻ x in B, ENNReal.ofReal (|sol.ut s x| * testPsi n d η x s)) ≤
          (∫⁻ x in B, ENNReal.ofReal (|sol.ut s x| ^ p * testPsi n d η x s)) ^ (1 / p) *
            (∫⁻ x in B, ENNReal.ofReal (testPsi n d η x s)) ^ (1 - 1 / p) := by
      refine Eq.trans_le ?_ (ENNReal.lintegral_mul_norm_pow_le
        hint_N_B.aemeasurable.ennreal_ofReal hint_psi_B.aemeasurable.ennreal_ofReal h1p h1q hsum)
      refine lintegral_congr fun x ↦ ?_
      have hpsi_nn : 0 ≤ testPsi n d η x s := (testPsi_pos hn htm1 d η x).le
      have hut_nn : 0 ≤ |sol.ut s x| := abs_nonneg _
      have hp_nn : 0 ≤ |sol.ut s x| ^ p * testPsi n d η x s :=
        mul_nonneg (Real.rpow_nonneg hut_nn _) hpsi_nn
      symm
      rw [ENNReal.ofReal_rpow_of_nonneg hp_nn h1p,
        ENNReal.ofReal_rpow_of_nonneg hpsi_nn h1q,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hp_nn _)]
      congr 1
      rw [Real.mul_rpow (Real.rpow_nonneg hut_nn _) hpsi_nn, ← Real.rpow_mul hut_nn,
        mul_one_div_cancel hp0.ne', Real.rpow_one, mul_assoc,
        ← Real.rpow_add (testPsi_pos hn htm1 d η x), hsum, Real.rpow_one]
    have hofReal_abs : ENNReal.ofReal (∫ x in B, |sol.ut s x| * testPsi n d η x s) =
        ∫⁻ x in B, ENNReal.ofReal (|sol.ut s x| * testPsi n d η x s) :=
      ofReal_integral_eq_lintegral_ofReal hint_abs_B
        (ae_of_all _ fun x ↦ mul_nonneg (abs_nonneg _) (testPsi_pos hn htm1 d η x).le)
    have hofReal_N : ENNReal.ofReal (nonlinearSlice sol d η s) =
        ∫⁻ x in B, ENNReal.ofReal (|sol.ut s x| ^ p * testPsi n d η x s) := by
      rw [hN_ball]
      exact ofReal_integral_eq_lintegral_ofReal hint_N_B
        (ae_of_all _ fun x ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
          (testPsi_pos hn htm1 d η x).le)
    have hofReal_psi : ENNReal.ofReal (∫ x in B, testPsi n d η x s) =
        ∫⁻ x in B, ENNReal.ofReal (testPsi n d η x s) :=
      ofReal_integral_eq_lintegral_ofReal hint_psi_B
        (ae_of_all _ fun x ↦ (testPsi_pos hn htm1 d η x).le)
    rw [← hofReal_abs, ← hofReal_N, ← hofReal_psi] at hholder_enn
    have hN_nn : 0 ≤ nonlinearSlice sol d η s := nonlinearSlice_nonneg hn sol d η htm1
    have hpsi_pos : 0 < ∫ x in B, testPsi n d η x s :=
      integral_closedBall_testPsi_pos hn d η htm1 hsR
    have hholder_real : ∫ x in B, |sol.ut s x| * testPsi n d η x s ≤
        (nonlinearSlice sol d η s) ^ (1 / p) * (∫ x in B, testPsi n d η x s) ^ (1 - 1 / p) := by
      rw [ENNReal.ofReal_rpow_of_nonneg hN_nn h1p, ENNReal.ofReal_rpow_of_nonneg hpsi_pos.le h1q,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hN_nn _)] at hholder_enn
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hN_nn _)
        (Real.rpow_nonneg hpsi_pos.le _))).mp hholder_enn
    have hG_rpow : (functionalG sol d η s) ^ p ≤
        nonlinearSlice sol d η s * (∫ x in B, testPsi n d η x s) ^ (p - 1) := by
      calc (functionalG sol d η s) ^ p
          ≤ ((nonlinearSlice sol d η s) ^ (1 / p) *
              (∫ x in B, testPsi n d η x s) ^ (1 - 1 / p)) ^ p :=
            Real.rpow_le_rpow hGs_nn (hG_le_abs.trans hholder_real) hp0.le
        _ = ((nonlinearSlice sol d η s) ^ (1 / p)) ^ p *
              ((∫ x in B, testPsi n d η x s) ^ (1 - 1 / p)) ^ p :=
            Real.mul_rpow (Real.rpow_nonneg hN_nn _) (Real.rpow_nonneg hpsi_pos.le _)
        _ = nonlinearSlice sol d η s * (∫ x in B, testPsi n d η x s) ^ (p - 1) := by
            rw [← Real.rpow_mul hN_nn, one_div_mul_cancel hp0.ne', Real.rpow_one,
              ← Real.rpow_mul hpsi_pos.le]
            congr 2; field_simp [hp0.ne']
    calc C_nonlin * (functionalG sol d η s) ^ p *
          (1 + s) ^ (-(((n : ℝ) + d - 1) * (p - 1) / 2))
        = (functionalG sol d η s) ^ p *
            (C_nonlin * (1 + s) ^ (-((d + (n : ℝ) - 1) * (p - 1) / 2))) := by
          rw [show (n : ℝ) + d = d + (n : ℝ) by ring]; ring
      _ ≤ (functionalG sol d η s) ^ p * (∫ x in B, testPsi n d η x s) ^ (1 - p) :=
          mul_le_mul_of_nonneg_left (hN_lower_core s hs0 hsR) (Real.rpow_nonneg hGs_nn _)
      _ ≤ (nonlinearSlice sol d η s * (∫ x in B, testPsi n d η x s) ^ (p - 1)) *
            (∫ x in B, testPsi n d η x s) ^ (1 - p) :=
          mul_le_mul_of_nonneg_right hG_rpow (Real.rpow_nonneg hpsi_pos.le _)
      _ = nonlinearSlice sol d η s := by
          rw [mul_assoc, ← Real.rpow_add hpsi_pos, show (p - 1) + (1 - p) = 0 by ring,
            Real.rpow_zero, mul_one]
  exact lifespan_upper_bound_of_functional_system hμ hd.1 le_rfl
    (functionalG_zero_nonneg_of_initial sol hfg hε.1.le d η) hC₀_pos hC₀C₁ hε.1 hε.2 hp hθ_pos
    hC_nonlin_pos
    (fun s hs ↦ first_functional_nonneg hμ hd.1 ((etaTilde_le_etaOne hμ hd.1 ν).trans le_rfl)
      (functionalF_zero_nonneg_of_initial sol hfg hε.1.le d η)
      (mul_nonneg hε.1.le (hC₀_pos.le.trans hC₀C₁))
      (fun r hr ↦ nonlinearSlice_nonneg hn sol d η (by linarith [hr.1]))
      (fun r hr ↦ intervalIntegrable_nonlinearSlice sol hcone (zero_lt_one.trans hp) d η hr)
      (hasDerivWithinAt_functionalF sol hcone d η)
      (fun r hr ↦ functional_volterra_eq5bis sol hcone (zero_lt_one.trans hp) d η hr) hs)
    (fun s hs ↦ nonlinearSlice_nonneg hn sol d η (by linarith [hs.1]))
    (fun s hs ↦ intervalIntegrable_nonlinearSlice sol hcone (zero_lt_one.trans hp) d η hs)
    (hasDerivWithinAt_functionalF sol hcone d η)
    (fun s hs ↦ functional_volterra_eq5bis sol hcone (zero_lt_one.trans hp) d η hs)
    hN_lower

/-- Universal shift-parameter form of the finite-time blow-up lifespan upper bound:
for $1 < p < p_{\mathrm{Gla}}(n + \mu)$, the shift interval $(\mu, \frac{p + 1}{p - 1} - n)$ is
non-empty and for every $d$ in it there exist $C_d > 0$ and $\varepsilon_0 > 0$ such that
$T \le C_d \varepsilon^{-\frac{2(p - 1)}{2 - (n + d - 1)(p - 1)}}$ for all
$0 < \varepsilon \le \varepsilon_0$. -/
theorem blowup_lifespan_upper_bound_forall_shift {n : ℕ} (hn : 1 ≤ n) {μ ν p R : ℝ}
    (hμ : 0 < μ) (hp : 1 < p) (hp_sub : p < glasseyExponent ((n : ℝ) + μ))
    {f : H1Space n} {g : L2Space n} (hfg : IsNonnegCompactInitialData n R f g)
    (hne : f ≠ 0 ∨ g ≠ 0) :
    (Ioo μ ((p + 1) / (p - 1) - (n : ℝ))).Nonempty ∧
      ∀ d ∈ Ioo μ ((p + 1) / (p - 1) - (n : ℝ)), ∃ C_d > 0, ∃ ε₀ > 0,
        ∀ ε ∈ Ioc 0 ε₀, ∀ T > 0, ∀ sol : EnergySolution n μ ν p ε T f g,
          HasConeSupport sol R →
            T ≤ C_d * ε ^ (-(2 * (p - 1) / (2 - ((n : ℝ) + d - 1) * (p - 1)))) :=
  ⟨(nonempty_Ioo_damping_shift_iff hn hμ hp).mpr hp_sub,
    fun _ hd ↦ blowup_lifespan_upper_bound hn hμ hp hfg hne hd⟩

/-- Existence of a finite-time blow-up shift parameter and lifespan bound in the negative
discriminant regime $\delta(\mu, \nu) = (\mu - 1)^2 - 4\nu^2 < 0$ (which implies $\nu^2 > 0$). -/
theorem blowup_lifespan_upper_bound_of_discriminant_neg {n : ℕ} (hn : 1 ≤ n) {μ ν p R : ℝ}
    (hμ : 0 < μ) (hdisc : waveDiscriminant μ ν < 0)
    (hp : 1 < p) (hp_sub : p < glasseyExponent ((n : ℝ) + μ))
    {f : H1Space n} {g : L2Space n} (hfg : IsNonnegCompactInitialData n R f g)
    (hne : f ≠ 0 ∨ g ≠ 0) :
    0 < ν ^ 2 ∧
      ∃ d ∈ Ioo μ ((p + 1) / (p - 1) - (n : ℝ)), ∃ C_d > 0, ∃ ε₀ > 0,
        ∀ ε ∈ Ioc 0 ε₀, ∀ T > 0, ∀ sol : EnergySolution n μ ν p ε T f g,
          HasConeSupport sol R →
            T ≤ C_d * ε ^ (-(2 * (p - 1) / (2 - ((n : ℝ) + d - 1) * (p - 1)))) := by
  have hν_sq : 0 < ν ^ 2 := by
    rw [waveDiscriminant_def] at hdisc
    nlinarith [sq_nonneg (μ - 1)]
  obtain ⟨d, hd⟩ := (nonempty_Ioo_damping_shift_iff hn hμ hp).mpr hp_sub
  obtain ⟨C_d, hC_d, ε₀, hε₀, hbound⟩ := blowup_lifespan_upper_bound hn hμ hp hfg hne hd
  exact ⟨hν_sq, d, hd, C_d, hC_d, ε₀, hε₀, hbound⟩

/-! ### Perturbation remarks and non-vacuity witness -/

/-- Strict monotonicity of the lifespan exponent
$d \mapsto \frac{2(p - 1)}{2 - (n + d - 1)(p - 1)}$ on $(-\infty, \frac{p + 1}{p - 1} - n)$ for
every $n \in \mathbb{N}$ and $p > 1$. -/
theorem lifespanExponent_strictMonoOn (n : ℕ) {p : ℝ} (hp : 1 < p) :
    StrictMonoOn (fun d : ℝ ↦ 2 * (p - 1) / (2 - ((n : ℝ) + d - 1) * (p - 1)))
      (Iio ((p + 1) / (p - 1) - (n : ℝ))) := by
  intro d₁ hd₁ d₂ hd₂ hd_lt
  dsimp only
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hθ₁ : 0 < blowUpTheta n d₁ p := (blowUpTheta_pos_iff hp).mpr hd₁
  have hθ₂ : 0 < blowUpTheta n d₂ p := (blowUpTheta_pos_iff hp).mpr hd₂
  rw [lifespanExponent_eq_div_blowUpTheta, lifespanExponent_eq_div_blowUpTheta]
  refine div_lt_div_of_pos_left hp1 hθ₂ ?_
  rw [blowUpTheta_def, blowUpTheta_def]
  nlinarith

/-- For any $d \in (\mu, \frac{p + 1}{p - 1} - n)$, the perturbed lifespan upper-bound exponent
strictly exceeds the unperturbed $\delta \ge 0$ exponent at $d = \mu$. -/
theorem lifespanExponent_gt_damping_exponent (n : ℕ) {μ p d : ℝ}
    (hp : 1 < p) (hd : d ∈ Ioo μ ((p + 1) / (p - 1) - (n : ℝ))) :
    2 * (p - 1) / (2 - ((n : ℝ) + μ - 1) * (p - 1)) <
      2 * (p - 1) / (2 - ((n : ℝ) + d - 1) * (p - 1)) :=
  lifespanExponent_strictMonoOn n hp
    (show μ ∈ Iio ((p + 1) / (p - 1) - (n : ℝ)) from hd.1.trans hd.2) hd.2 hd.1

/-- At the critical Glassey exponent $p = p_{\mathrm{Gla}}(n + \mu)$, the perturbative shift
interval $(\mu, \frac{p + 1}{p - 1} - n)$ is empty. -/
theorem Ioo_damping_shift_eq_empty_at_glasseyExponent {n : ℕ} (hn : 1 ≤ n) {μ : ℝ} (hμ : 0 < μ) :
    Ioo μ ((glasseyExponent ((n : ℝ) + μ) + 1) /
      (glasseyExponent ((n : ℝ) + μ) - 1) - (n : ℝ)) = ∅ := by
  have hp : 1 < glasseyExponent ((n : ℝ) + μ) := by
    refine one_lt_glasseyExponent ?_
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [← Set.not_nonempty_iff_eq_empty, nonempty_Ioo_damping_shift_iff hn hμ hp]
  exact lt_irrefl _

/-- Joint non-vacuity witness for the main finite-time blow-up theorem in the negative-discriminant
regime: at $n = 3$, $\mu = 1$, $\nu = 2$ ($\delta = -16 < 0$), $p = 3/2 < p_{\mathrm{Gla}}(4) =
5/3$, $d = 3/2 \in (1, 2)$, and $R = 1$, all parameter hypotheses hold and there exist non-zero
smooth bump initial data $(f, g) \in H^1(\mathbb{R}^3) \times L^2(\mathbb{R}^3)$ satisfying
`IsNonnegCompactInitialData`, yielding explicit positive constants $C_d > 0$ and
$\varepsilon_0 > 0$ for the lifespan bound. -/
theorem exists_joint_negative_discriminant_blowup_data :
    let n : ℕ := 3
    let μ : ℝ := 1
    let ν : ℝ := 2
    let p : ℝ := 3 / 2
    let d : ℝ := 3 / 2
    let R : ℝ := 1
    1 ≤ n ∧ 0 < μ ∧ 0 < ν ^ 2 ∧ waveDiscriminant μ ν < 0 ∧
      1 < p ∧ p < glasseyExponent ((n : ℝ) + μ) ∧
      d ∈ Ioo μ ((p + 1) / (p - 1) - (n : ℝ)) ∧
      ∃ (f : H1Space n) (g : L2Space n),
        IsNonnegCompactInitialData n R f g ∧ (f ≠ 0 ∨ g ≠ 0) ∧
        ∃ C_d > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ T > 0,
          ∀ sol : EnergySolution n μ ν p ε T f g, HasConeSupport sol R →
            T ≤ C_d * ε ^ (-(2 * (p - 1) / (2 - ((n : ℝ) + d - 1) * (p - 1)))) := by
  dsimp only
  have hn : 1 ≤ (3 : ℕ) := by norm_num
  have hμ : (0 : ℝ) < 1 := by norm_num
  have hν : (0 : ℝ) < (2 : ℝ) ^ 2 := by norm_num
  have hdisc : waveDiscriminant 1 2 < 0 := by rw [waveDiscriminant_def]; norm_num
  have hp : (1 : ℝ) < 3 / 2 := by norm_num
  have hp_sub : (3 / 2 : ℝ) < glasseyExponent ((3 : ℕ) + (1 : ℝ)) := by
    rw [glasseyExponent_def]; norm_num
  have hd : (3 / 2 : ℝ) ∈
      Ioo (1 : ℝ) (((3 / 2 : ℝ) + 1) / ((3 / 2 : ℝ) - 1) - (3 : ℕ)) := by
    constructor <;> norm_num
  obtain ⟨f, g, hfg, hf_ne, _⟩ :=
    exists_nonnegCompactInitialData_ne_zero 3 (by norm_num : (0 : ℝ) < 1)
  obtain ⟨C_d, hC_d, ε₀, hε₀, hbound⟩ :=
    blowup_lifespan_upper_bound hn hμ hp hfg (Or.inl hf_ne) hd
  exact ⟨hn, hμ, hν, hdisc, hp, hp_sub, hd, f, g, hfg, Or.inl hf_ne, C_d, hC_d, ε₀, hε₀, hbound⟩

end Papers.arxiv_2604_06478
