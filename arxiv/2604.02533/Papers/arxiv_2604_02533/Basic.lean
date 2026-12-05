module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. T. Feng, "Hidden Harmonic Structure,
   Universal Damping, and Stability Bounds in Nonlinear Contact Dynamics", arXiv:2604.02533
   (v1), https://arxiv.org/abs/2604.02533. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2604_02533/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Conservative and Dissipative Contact Systems (Section 3)

This module defines the one-degree-of-freedom contact oscillator of Section 3 of
*Hidden Harmonic Structure, Universal Damping, and Stability Bounds in Nonlinear Contact Dynamics*
(`arXiv:2604.02533v1`), together with the monotonicity and regularity hypotheses on the contact
potential $U(q)$, turning points $q_{\max}(E)$, the inverse potential map $U^{-1}(E)$, and
energy conservation along conservative trajectories.
-/

public section

namespace Papers.arxiv_2604_02533

noncomputable section

open Set Filter Topology

/-! ### Contact Oscillator Parameters and Potentials -/

/-- A one-degree-of-freedom contact oscillator with positive mass $m > 0$ and scalar contact
potential $U : \mathbb{R} \to \mathbb{R}$ (Section 3). -/
structure ContactSystem where
  /-- Particle mass $m > 0$. -/
  m : ℝ
  /-- Contact potential $U(q)$. -/
  U : ℝ → ℝ
  /-- Positivity of the particle mass $m$. -/
  hm : 0 < m

/-- Monotone energy-consistent contact potential on a half-open penetration interval $[0, R)$
with $R > 0$ (accommodating both global potentials and finite-geometry contacts such as the
ellipsoid model of Section 10). -/
structure LocalContactPotential (U : ℝ → ℝ) (R : ℝ) : Prop where
  /-- Positive upper penetration bound $R > 0$. -/
  hR : 0 < R
  /-- Continuous differentiability of $U$ on $[0, R)$. -/
  hContDiff1 : ContDiffOn ℝ 1 U (Ico 0 R)
  /-- Twice continuous differentiability of $U$ on $(0, R)$. -/
  hContDiff2 : ContDiffOn ℝ 2 U (Ioo 0 R)
  /-- Zero potential at initial contact $U(0) = 0$. -/
  hZero : U 0 = 0
  /-- Strictly positive restoring force $U'(q) > 0$ for all $q \in (0, R)$. -/
  hDerivPos : ∀ q ∈ Ioo 0 R, 0 < deriv U q

/-- Global monotone energy-consistent contact potential on $[0, \infty)$ satisfying conditions
(1)–(4) of Section 3:
1. $U \in C^2((0, \infty)) \cap C^1([0, \infty))$,
2. $U(0) = 0$,
3. $U'(q) > 0$ for all $q > 0$,
4. For each energy $E > 0$, there exists a turning point $q_{\max}(E) > 0$ with
   $U(q_{\max}(E)) = E$. -/
structure ContactPotential (U : ℝ → ℝ) : Prop where
  /-- $U \in C^1([0, \infty))$. -/
  hContDiff1 : ContDiffOn ℝ 1 U (Ici 0)
  /-- $U \in C^2((0, \infty))$. -/
  hContDiff2 : ContDiffOn ℝ 2 U (Ioi 0)
  /-- $U(0) = 0$. -/
  hZero : U 0 = 0
  /-- $U'(q) > 0$ for all $q > 0$. -/
  hDerivPos : ∀ q ∈ Ioi 0, 0 < deriv U q
  /-- Existence of a turning point $q_{\max}(E) > 0$ with $U(q_{\max}(E)) = E$ for every $E > 0$. -/
  hCoercive : ∀ E ∈ Ioi 0, ∃ q ∈ Ioi 0, U q = E

/-- Restricting a global `ContactPotential` to $[0, R)$ yields a `LocalContactPotential` for
every $R > 0$. -/
theorem ContactPotential.toLocalContactPotential {U : ℝ → ℝ} (hU : ContactPotential U)
    {R : ℝ} (hR : 0 < R) : LocalContactPotential U R where
  hR := hR
  hContDiff1 := hU.hContDiff1.mono Ico_subset_Ici_self
  hContDiff2 := hU.hContDiff2.mono Ioo_subset_Ioi_self
  hZero := hU.hZero
  hDerivPos q hq := hU.hDerivPos q hq.1

/-! ### Basic Calculus and Monotonicity of Local Contact Potentials -/

theorem LocalContactPotential.continuousOn {U : ℝ → ℝ} {R : ℝ}
    (hU : LocalContactPotential U R) : ContinuousOn U (Ico 0 R) :=
  hU.hContDiff1.continuousOn

theorem LocalContactPotential.continuousOn_Icc {U : ℝ → ℝ} {R q₁ : ℝ}
    (hU : LocalContactPotential U R) (hq₁ : q₁ ∈ Ico 0 R) : ContinuousOn U (Icc 0 q₁) :=
  hU.continuousOn.mono (Icc_subset_Ico_right hq₁.2)

theorem LocalContactPotential.differentiableAt_of_mem_Ioo {U : ℝ → ℝ} {R q : ℝ}
    (hU : LocalContactPotential U R) (hq : q ∈ Ioo 0 R) : DifferentiableAt ℝ U q :=
  (hU.hContDiff2.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hq)

theorem LocalContactPotential.hasDerivAt_of_mem_Ioo {U : ℝ → ℝ} {R q : ℝ}
    (hU : LocalContactPotential U R) (hq : q ∈ Ioo 0 R) : HasDerivAt U (deriv U q) q :=
  (hU.differentiableAt_of_mem_Ioo hq).hasDerivAt

theorem LocalContactPotential.contDiffOn_deriv_Ioo {U : ℝ → ℝ} {R : ℝ}
    (hU : LocalContactPotential U R) : ContDiffOn ℝ 1 (deriv U) (Ioo 0 R) := by
  have h2 : ContDiffOn ℝ (1 + 1) U (Ioo 0 R) := hU.hContDiff2
  rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo] at h2
  exact h2.2.2

theorem LocalContactPotential.differentiableAt_deriv_of_mem_Ioo {U : ℝ → ℝ} {R q : ℝ}
    (hU : LocalContactPotential U R) (hq : q ∈ Ioo 0 R) : DifferentiableAt ℝ (deriv U) q :=
  (hU.contDiffOn_deriv_Ioo.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hq)

theorem LocalContactPotential.hasDerivAt_deriv_of_mem_Ioo {U : ℝ → ℝ} {R q : ℝ}
    (hU : LocalContactPotential U R) (hq : q ∈ Ioo 0 R) :
    HasDerivAt (deriv U) (deriv (deriv U) q) q :=
  (hU.differentiableAt_deriv_of_mem_Ioo hq).hasDerivAt

theorem LocalContactPotential.continuousOn_deriv_Ioo {U : ℝ → ℝ} {R : ℝ}
    (hU : LocalContactPotential U R) : ContinuousOn (deriv U) (Ioo 0 R) :=
  hU.contDiffOn_deriv_Ioo.continuousOn

theorem LocalContactPotential.continuousOn_deriv_deriv_Ioo {U : ℝ → ℝ} {R : ℝ}
    (hU : LocalContactPotential U R) : ContinuousOn (deriv (deriv U)) (Ioo 0 R) := by
  have h1 : ContDiffOn ℝ (0 + 1) (deriv U) (Ioo 0 R) := hU.contDiffOn_deriv_Ioo
  rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo] at h1
  exact h1.2.2.continuousOn

theorem LocalContactPotential.strictMonoOn {U : ℝ → ℝ} {R : ℝ}
    (hU : LocalContactPotential U R) : StrictMonoOn U (Ico 0 R) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 R) hU.continuousOn fun x hx ↦ ?_
  rw [interior_Ico] at hx
  exact hU.hDerivPos x hx

theorem LocalContactPotential.pos_of_mem_Ioo {U : ℝ → ℝ} {R q : ℝ}
    (hU : LocalContactPotential U R) (hq : q ∈ Ioo 0 R) : 0 < U q := by
  rw [← hU.hZero]
  exact hU.strictMonoOn (left_mem_Ico.mpr hU.hR) (Ioo_subset_Ico_self hq) hq.1

theorem LocalContactPotential.nonneg_of_mem_Ico {U : ℝ → ℝ} {R q : ℝ}
    (hU : LocalContactPotential U R) (hq : q ∈ Ico 0 R) : 0 ≤ U q := by
  rcases eq_or_lt_of_le hq.1 with rfl | hpos
  · simp [hU.hZero]
  · exact (hU.pos_of_mem_Ioo ⟨hpos, hq.2⟩).le

theorem LocalContactPotential.eq_zero_iff_of_mem_Ico {U : ℝ → ℝ} {R q : ℝ}
    (hU : LocalContactPotential U R) (hq : q ∈ Ico 0 R) : U q = 0 ↔ q = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h, hU.hZero]⟩
  by_contra hne
  have hpos : 0 < q := lt_of_le_of_ne hq.1 (Ne.symm hne)
  exact (hU.pos_of_mem_Ioo ⟨hpos, hq.2⟩).ne' h

theorem LocalContactPotential.existsUnique_turningPoint {U : ℝ → ℝ} {R E : ℝ}
    (hU : LocalContactPotential U R) (hE₀ : 0 < E) (hER : ∃ q ∈ Ioo 0 R, E ≤ U q) :
    ∃! q, q ∈ Ioo 0 R ∧ U q = E := by
  rcases hER with ⟨q₁, hq₁, hEq₁⟩
  have hcont : ContinuousOn U (Icc 0 q₁) := hU.continuousOn_Icc (Ioo_subset_Ico_self hq₁)
  have hmem : E ∈ Icc (U 0) (U q₁) := ⟨by rw [hU.hZero]; exact hE₀.le, hEq₁⟩
  rcases intermediate_value_Icc hq₁.1.le hcont hmem with ⟨q, hq_icc, hUq⟩
  have hq0 : 0 < q := by
    refine lt_of_le_of_ne hq_icc.1 fun h0 ↦ ?_
    rw [← h0, hU.hZero] at hUq
    linarith
  have hqR : q < R := lt_of_le_of_lt hq_icc.2 hq₁.2
  refine ⟨q, ⟨⟨hq0, hqR⟩, hUq⟩, fun q' ⟨hq', hUq'⟩ ↦ ?_⟩
  exact hU.strictMonoOn.injOn (Ioo_subset_Ico_self hq') (Ioo_subset_Ico_self ⟨hq0, hqR⟩)
    (hUq'.trans hUq.symm)

/-! ### Turning Points and Inverse Potential -/

/-- Unique turning point $q_{\max}(E) \in (0, \infty)$ satisfying $U(q_{\max}(E)) = E$ for a global
contact potential $U$ and energy $E > 0$ (Section 3, condition (4)). -/
def turningPoint (U : ℝ → ℝ) (E : ℝ) : ℝ :=
  @dite _ (∃ q ∈ Ioi (0 : ℝ), U q = E) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

theorem turningPoint_mem_Ioi {U : ℝ → ℝ} (hU : ContactPotential U) {E : ℝ} (hE : 0 < E) :
    turningPoint U E ∈ Ioi 0 := by
  have hex := hU.hCoercive E hE
  rw [turningPoint, dite_eq_left_of_eq_true (eq_true hex)]
  exact (Classical.choose_spec hex).1

theorem turningPoint_pos {U : ℝ → ℝ} (hU : ContactPotential U) {E : ℝ} (hE : 0 < E) :
    0 < turningPoint U E :=
  turningPoint_mem_Ioi hU hE

theorem apply_turningPoint {U : ℝ → ℝ} (hU : ContactPotential U) {E : ℝ} (hE : 0 < E) :
    U (turningPoint U E) = E := by
  have hex := hU.hCoercive E hE
  rw [turningPoint, dite_eq_left_of_eq_true (eq_true hex)]
  exact (Classical.choose_spec hex).2

theorem turningPoint_unique {U : ℝ → ℝ} (hU : ContactPotential U) {E q : ℝ}
    (hq : 0 < q) (hUq : U q = E) : turningPoint U E = q := by
  have hE : 0 < E := by
    rw [← hUq]
    have hq_pos : (0 : ℝ) < q + 1 := by linarith
    exact (hU.toLocalContactPotential hq_pos).pos_of_mem_Ioo ⟨hq, by linarith⟩
  have htp_pos : 0 < turningPoint U E := turningPoint_pos hU hE
  let R : ℝ := max q (turningPoint U E) + 1
  have hR : 0 < R := by
    have : 0 ≤ max q (turningPoint U E) := le_trans hq.le (le_max_left _ _)
    linarith
  have hloc := hU.toLocalContactPotential hR
  have hq_mem : q ∈ Ico 0 R :=
    ⟨hq.le, lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)⟩
  have htp_mem : turningPoint U E ∈ Ico 0 R :=
    ⟨htp_pos.le, lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)⟩
  refine hloc.strictMonoOn.injOn htp_mem hq_mem ?_
  rw [hUq, apply_turningPoint hU hE]

/-- Local turning point $q_{\max}(E) \in (0, R)$ for a `LocalContactPotential U R`. -/
def localTurningPoint (U : ℝ → ℝ) (R E : ℝ) : ℝ :=
  @dite _ (∃ q ∈ Ioo 0 R, U q = E) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)

theorem localTurningPoint_spec {U : ℝ → ℝ} {R E : ℝ} (hU : LocalContactPotential U R)
    (hE₀ : 0 < E) (hER : ∃ q ∈ Ioo 0 R, E ≤ U q) :
    localTurningPoint U R E ∈ Ioo 0 R ∧ U (localTurningPoint U R E) = E := by
  obtain ⟨q, hq, _⟩ := hU.existsUnique_turningPoint hE₀ hER
  have hex : ∃ q ∈ Ioo 0 R, U q = E := ⟨q, hq⟩
  rw [localTurningPoint, dite_eq_left_of_eq_true (eq_true hex)]
  exact Classical.choose_spec hex

theorem localTurningPoint_unique {U : ℝ → ℝ} {R E q : ℝ} (hU : LocalContactPotential U R)
    (hq : q ∈ Ioo 0 R) (hUq : U q = E) : localTurningPoint U R E = q := by
  have hE₀ : 0 < E := hUq ▸ hU.pos_of_mem_Ioo hq
  have hspec := localTurningPoint_spec hU hE₀ ⟨q, hq, hUq.ge⟩
  exact hU.strictMonoOn.injOn (Ioo_subset_Ico_self hspec.1) (Ioo_subset_Ico_self hq)
    (hspec.2.trans hUq.symm)

theorem localTurningPoint_strictMonoOn {U : ℝ → ℝ} {R E₁ E₂ : ℝ}
    (hU : LocalContactPotential U R) (hE₁ : 0 < E₁) (hE₂ : E₁ < E₂)
    (hER₂ : ∃ q ∈ Ioo 0 R, E₂ ≤ U q) :
    localTurningPoint U R E₁ < localTurningPoint U R E₂ := by
  have hspec₂ := localTurningPoint_spec hU (hE₁.trans hE₂) hER₂
  have hspec₁ := localTurningPoint_spec hU hE₁
    ⟨localTurningPoint U R E₂, hspec₂.1, hE₂.le.trans hspec₂.2.ge⟩
  rcases lt_trichotomy (localTurningPoint U R E₁) (localTurningPoint U R E₂) with hlt | heq | hgt
  · exact hlt
  · linarith [hspec₁.2, hspec₂.2, congrArg U heq]
  · have hUle := hU.strictMonoOn (Ioo_subset_Ico_self hspec₂.1)
      (Ioo_subset_Ico_self hspec₁.1) hgt
    linarith [hspec₁.2, hspec₂.2]

theorem hasDerivAt_localTurningPoint {U : ℝ → ℝ} {R E : ℝ} (hU : LocalContactPotential U R)
    (hE₀ : 0 < E) (hER : ∃ q ∈ Ioo 0 R, E < U q) :
    HasDerivAt (localTurningPoint U R)
      (deriv U (localTurningPoint U R E))⁻¹ E := by
  rcases hER with ⟨q1, hq1, hEq1⟩
  have hspec := localTurningPoint_spec hU hE₀ ⟨q1, hq1, hEq1.le⟩
  have hq : localTurningPoint U R E ∈ Ioo 0 R := hspec.1
  have hUq : U (localTurningPoint U R E) = E := hspec.2
  have hd : HasDerivAt U (deriv U (localTurningPoint U R E)) (localTurningPoint U R E) :=
    hU.hasDerivAt_of_mem_Ioo hq
  have hd_ne : deriv U (localTurningPoint U R E) ≠ 0 := (hU.hDerivPos _ hq).ne'
  have hcont_at : ContinuousAt (localTurningPoint U R) E := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    let q_lo := max (localTurningPoint U R E / 2) (localTurningPoint U R E - ε / 2)
    let q_hi := min ((localTurningPoint U R E + q1) / 2) (localTurningPoint U R E + ε / 2)
    have hq_lo_mem : q_lo ∈ Ioo 0 R := by
      refine ⟨lt_max_of_lt_left (half_pos hq.1), max_lt (by linarith [hq.1, hq.2]) ?_⟩
      linarith [hq.2]
    have hq_lo_lt : q_lo < localTurningPoint U R E :=
      max_lt (half_lt_self hq.1) (by linarith)
    have hq_hi_gt : localTurningPoint U R E < q_hi := by
      have h1 : localTurningPoint U R E < q1 := by
        rcases lt_trichotomy (localTurningPoint U R E) q1 with hlt | heq | hgt
        · exact hlt
        · linarith [hUq, congrArg U heq]
        · have := hU.strictMonoOn (Ioo_subset_Ico_self hq1) (Ioo_subset_Ico_self hq) hgt
          linarith
      exact lt_min (by linarith) (by linarith)
    have hq_hi_mem : q_hi ∈ Ioo 0 R :=
      ⟨hq.1.trans hq_hi_gt, (min_le_left _ _).trans_lt (by linarith [hq.2, hq1.2])⟩
    have hU_lo : U q_lo < E := by
      rw [← hUq]
      exact hU.strictMonoOn (Ioo_subset_Ico_self hq_lo_mem) (Ioo_subset_Ico_self hq) hq_lo_lt
    have hU_hi : E < U q_hi := by
      rw [← hUq]
      exact hU.strictMonoOn (Ioo_subset_Ico_self hq) (Ioo_subset_Ico_self hq_hi_mem) hq_hi_gt
    refine ⟨min (E - U q_lo) (U q_hi - E), lt_min (by linarith) (by linarith), fun E' hE' ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hE'
    have hE'lo : U q_lo < E' := by
      linarith [min_le_left (E - U q_lo) (U q_hi - E), hE'.1]
    have hE'hi : E' < U q_hi := by
      linarith [min_le_right (E - U q_lo) (U q_hi - E), hE'.2]
    have hE'pos : 0 < E' := (hU.pos_of_mem_Ioo hq_lo_mem).trans hE'lo
    have hspec' := localTurningPoint_spec hU hE'pos ⟨q_hi, hq_hi_mem, hE'hi.le⟩
    have hlt₁ : q_lo < localTurningPoint U R E' := by
      rcases lt_trichotomy q_lo (localTurningPoint U R E') with hlt | heq | hgt
      · exact hlt
      · linarith [hspec'.2, congrArg U heq]
      · have := hU.strictMonoOn (Ioo_subset_Ico_self hspec'.1)
          (Ioo_subset_Ico_self hq_lo_mem) hgt
        linarith [hspec'.2]
    have hlt₂ : localTurningPoint U R E' < q_hi := by
      rcases lt_trichotomy (localTurningPoint U R E') q_hi with hlt | heq | hgt
      · exact hlt
      · linarith [hspec'.2, congrArg U heq]
      · have := hU.strictMonoOn (Ioo_subset_Ico_self hq_hi_mem)
          (Ioo_subset_Ico_self hspec'.1) hgt
        linarith [hspec'.2]
    rw [Real.dist_eq, abs_lt]
    constructor
    · have : localTurningPoint U R E - ε / 2 ≤ q_lo := le_max_right _ _
      linarith
    · have : q_hi ≤ localTurningPoint U R E + ε / 2 := min_le_right _ _
      linarith
  refine HasDerivAt.of_local_left_inverse hcont_at hd hd_ne ?_
  filter_upwards [eventually_gt_nhds hE₀, eventually_lt_nhds hEq1] with E' hE'₀ hE'hi
  exact (localTurningPoint_spec hU hE'₀ ⟨q1, hq1, hE'hi.le⟩).2

/-! ### Hamiltonian, Equations of Motion, and Energy Conservation (Section 3) -/

/-- Conservative contact Hamiltonian $H(q, p) = \frac{p^2}{2m} + U(q)$ (Eq. 1). -/
@[expose] def contactHamiltonian (sys : ContactSystem) (q p : ℝ) : ℝ :=
  p ^ 2 / (2 * sys.m) + sys.U q

lemma contactHamiltonian_def (sys : ContactSystem) (q p : ℝ) :
    contactHamiltonian sys q p = p ^ 2 / (2 * sys.m) + sys.U q := rfl

@[simp]
lemma contactHamiltonian_apply (sys : ContactSystem) (q p : ℝ) :
    contactHamiltonian sys q p = p ^ 2 / (2 * sys.m) + sys.U q := rfl

/-- A trajectory $q : \mathbb{R} \to \mathbb{R}$ solves the conservative contact oscillator
$m\ddot{q} + U'(q) = 0$ on an open interval $I \subseteq \mathbb{R}$ with $q(t) \in [0, R)$. -/
structure IsConservativeMotionOn (sys : ContactSystem) (R : ℝ) (q : ℝ → ℝ) (I : Set ℝ) : Prop where
  /-- $I$ is an open interval. -/
  hOpen : IsOpen I
  /-- $I$ is convex (an interval). -/
  hConvex : Convex ℝ I
  /-- $q$ stays in the physical contact domain $[0, R)$. -/
  hRange : ∀ t ∈ I, q t ∈ Ico 0 R
  /-- Velocity relation $\dot{q}(t) = v(t)$. -/
  hDeriv1 : ∀ t ∈ I, HasDerivAt q (deriv q t) t
  /-- Newton's second law $m \ddot{q}(t) + U'(q(t)) = 0$. -/
  hDeriv2 : ∀ t ∈ I, HasDerivAt (deriv q) (-(deriv sys.U (q t)) / sys.m) t

/-- Energy conservation along a conservative contact motion:
$\frac{d}{dt} H(q(t), m\dot{q}(t)) = 0$, so $H(q(t), m\dot{q}(t))$ is constant on $I$. -/
theorem IsConservativeMotionOn.energy_const {sys : ContactSystem} {R : ℝ}
    (hU : LocalContactPotential sys.U R) {q : ℝ → ℝ} {I : Set ℝ}
    (hmot : IsConservativeMotionOn sys R q I) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    contactHamiltonian sys (q t₁) (sys.m * deriv q t₁) =
      contactHamiltonian sys (q t₂) (sys.m * deriv q t₂) := by
  let E : ℝ → ℝ := fun t ↦ contactHamiltonian sys (q t) (sys.m * deriv q t)
  have hE_deriv : ∀ t ∈ I, HasDerivAt E 0 t := by
    intro t ht
    have hq_mem : q t ∈ Ico 0 R := hmot.hRange t ht
    have hkin : HasDerivAt (fun s ↦ (sys.m * deriv q s) ^ 2 / (2 * sys.m))
        (2 * (sys.m * deriv q t) ^ (2 - 1) * (sys.m * (-(deriv sys.U (q t)) / sys.m)) /
          (2 * sys.m)) t :=
      (((hmot.hDeriv2 t ht).const_mul sys.m).pow 2).div_const (2 * sys.m)
    rcases eq_or_lt_of_le hq_mem.1 with h0 | hpos
    · have hqt0 : q t = 0 := h0.symm
      have hmin : IsLocalMin q t := by
        filter_upwards [hmot.hOpen.mem_nhds ht] with s hs
        rw [hqt0]
        exact (hmot.hRange s hs).1
      have hdq0 : deriv q t = 0 := hmin.hasDerivAt_eq_zero (hmot.hDeriv1 t ht)
      have hd : DifferentiableWithinAt ℝ sys.U (Ico 0 R) (q t) :=
        hU.hContDiff1.differentiableOn (by simp) (q t) hq_mem
      have hcomp : HasDerivWithinAt (fun s ↦ sys.U (q s))
          (derivWithin sys.U (Ico 0 R) (q t) * deriv q t) I t :=
        hd.hasDerivWithinAt.comp t (hmot.hDeriv1 t ht).hasDerivWithinAt
          (fun s hs ↦ hmot.hRange s hs)
      have hU_at : HasDerivAt (fun s ↦ sys.U (q s)) 0 t := by
        have hcomp0 : HasDerivWithinAt (fun s ↦ sys.U (q s)) 0 I t := by
          simpa [hdq0] using hcomp
        exact hcomp0.hasDerivAt (hmot.hOpen.mem_nhds ht)
      have hsum : HasDerivAt E
          (2 * (sys.m * deriv q t) ^ (2 - 1) * (sys.m * (-(deriv sys.U (q t)) / sys.m)) /
            (2 * sys.m) + 0) t :=
        hkin.add hU_at
      convert hsum using 1
      simp [hdq0]
    · have hU_at : HasDerivAt (fun s ↦ sys.U (q s)) (deriv sys.U (q t) * deriv q t) t :=
        (hU.hasDerivAt_of_mem_Ioo ⟨hpos, hq_mem.2⟩).comp t (hmot.hDeriv1 t ht)
      have hsum : HasDerivAt E
          (2 * (sys.m * deriv q t) ^ (2 - 1) * (sys.m * (-(deriv sys.U (q t)) / sys.m)) /
            (2 * sys.m) + deriv sys.U (q t) * deriv q t) t :=
        hkin.add hU_at
      convert hsum using 1
      have hm0 : sys.m ≠ 0 := sys.hm.ne'
      simp only [Nat.add_one_sub_one, pow_one]
      field_simp
      ring
  exact hmot.hOpen.is_const_of_deriv_eq_zero hmot.hConvex.isPreconnected
    (fun t ht ↦ (hE_deriv t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hE_deriv t ht).deriv) ht₁ ht₂

/-- Velocity magnitude relation $\dot{q}(t)^2 = \frac{2(E - U(q(t)))}{m}$ along a conservative
trajectory of total energy $E$. -/
theorem sq_deriv_eq_of_contactHamiltonian_eq {sys : ContactSystem} {q : ℝ → ℝ} {t p E : ℝ}
    (hH : contactHamiltonian sys (q t) p = E) (hp : p = sys.m * deriv q t) :
    deriv q t ^ 2 = 2 * (E - sys.U (q t)) / sys.m := by
  have hm0 : sys.m ≠ 0 := sys.hm.ne'
  rw [← hH, contactHamiltonian_apply, hp]
  field_simp
  ring

/-- A trajectory $q : \mathbb{R} \to \mathbb{R}$ solves the dissipative contact oscillator
$m\ddot{q} + C(q)\dot{q} + U'(q) = 0$ on an open interval $I \subseteq \mathbb{R}$
(Section 8, Eq. 232). -/
structure IsDissipativeMotionOn (sys : ContactSystem) (R : ℝ) (C : ℝ → ℝ)
    (q : ℝ → ℝ) (I : Set ℝ) : Prop where
  /-- $I$ is an open interval. -/
  hOpen : IsOpen I
  /-- $I$ is convex. -/
  hConvex : Convex ℝ I
  /-- $q$ stays in the positive contact interior $(0, R)$. -/
  hRange : ∀ t ∈ I, q t ∈ Ioo 0 R
  /-- First derivative of $q$. -/
  hDeriv1 : ∀ t ∈ I, HasDerivAt q (deriv q t) t
  /-- Dissipative Newton equation $m\ddot{q}(t) + C(q(t))\dot{q}(t) + U'(q(t)) = 0$. -/
  hDeriv2 : ∀ t ∈ I,
    HasDerivAt (deriv q) (-(C (q t) * deriv q t + deriv sys.U (q t)) / sys.m) t

end

end Papers.arxiv_2604_02533
