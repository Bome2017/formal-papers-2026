module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lesniewski, "Consistent histories
   and the ultrametric on infinite tensor products", arXiv:2609.37375 (v1),
   https://arxiv.org/abs/2609.37375. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Core Definitions for Repeated Branching, Record Families, Bures Defect, and Consistency Rate

This module defines the core carriers and invariants shared across the formalization of
Andrew Lesniewski, *"Consistent histories and the ultrametric on infinite tensor products of
Hilbert spaces"* (`arXiv:2609.37375v1`):

* `History X`: sequences of outcomes $\boldsymbol{\Omega} = (\Omega_1, \Omega_2, \dots)$ in
  $X^\infty$ indexed by `m : ℕ` (representing time step $m + 1 \ge 1$).
* `RecordFamily X H`: families of unit vectors $r(\omega) \in \mathcal{H}_{\mathrm{reg}}$,
  together with their two-point fidelity
  $F(\omega, \omega') = |\langle r(\omega), r(\omega')\rangle|$, per-step fidelity
  $F_m(\boldsymbol{\Omega}, \boldsymbol{\Theta})$, and per-step defect
  $b_m(\boldsymbol{\Omega}, \boldsymbol{\Theta}) =
  1 - F_m(\boldsymbol{\Omega}, \boldsymbol{\Theta})$.
* `pureFidelity` and `buresDist`: pure-state fidelity and Bures distance
  $d_B(r, r')^2 = 2(1 - F(r, r'))$, along with the quasi-subadditivity inequalities for
  complex inner-product defects and Bures defects (Lemma 4.6).
* `BranchStructure`: branch amplitudes, the Gell-Mann--Hartle decoherence functional
  $\mathcal{D}_N(\boldsymbol{\Omega}, \boldsymbol{\Theta})$, and the Dowker--Halliwell ratio
  $\mathfrak{d}_N(\boldsymbol{\Omega}, \boldsymbol{\Theta})$ (Definition 2.3).
* `RecordSeq H`, `StrongEquiv`, `WeakEquiv`, and `MergerEquiv`: record sequences and their
  summability equivalence relations (Definition 4.1 and Lemma 4.6).
* `convergenceExponent` and `RecordFamily.consistencyRate`: the convergence exponent
  $\mathcal{E}(a) = \inf\{p \ge 0 : \sum_{m \ge 1} a_m m^{-p} < \infty\}$ and the consistency rate
  $\delta(\boldsymbol{\Omega}, \boldsymbol{\Theta}) = \mathcal{E}(\{b_m(\boldsymbol{\Omega},
  \boldsymbol{\Theta})\}_m)$ (Definition 5.1).
-/

@[expose] public section

namespace Papers.arxiv_2609_37375

open scoped Real NNReal ComplexInnerProductSpace BigOperators

/-- A history of outcomes in `X`, indexed by `m : ℕ` corresponding to step $m + 1 \ge 1$. -/
abbrev History (X : Type*) : Type _ := ℕ → X

/-- A record family assigning to each outcome $\omega \in X$ a unit vector
$r(\omega) \in \mathcal{H}_{\mathrm{reg}}$. Topological continuity and nondegeneracy are defined
as separate predicates so that results requiring neither carry no unnecessary assumptions. -/
structure RecordFamily (X H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- The unit record state $r(\omega) \in \mathcal{H}_{\mathrm{reg}}$ associated with $\omega$. -/
  vec : X → H
  /-- Every record state is a unit vector: $\|r(\omega)\| = 1$. -/
  norm_vec : ∀ ω, ‖vec ω‖ = 1

section PureStateHelpers

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Pure-state Uhlmann fidelity $F(u, v) = |\langle u, v\rangle|$ between vectors in a complex
Hilbert space. -/
noncomputable def pureFidelity (u v : H) : ℝ :=
  ‖⟪u, v⟫‖

theorem pureFidelity_def (u v : H) : pureFidelity u v = ‖⟪u, v⟫‖ := rfl

@[simp]
theorem pureFidelity_nonneg (u v : H) : 0 ≤ pureFidelity u v :=
  norm_nonneg _

theorem pureFidelity_comm (u v : H) : pureFidelity u v = pureFidelity v u := by
  simpa [pureFidelity] using norm_inner_symm u v

theorem pureFidelity_le_one {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    pureFidelity u v ≤ 1 := by
  calc
    pureFidelity u v ≤ ‖u‖ * ‖v‖ := norm_inner_le_norm u v
    _ = 1 := by rw [hu, hv, mul_one]

@[simp]
theorem pureFidelity_self {u : H} (hu : ‖u‖ = 1) : pureFidelity u u = 1 := by
  rw [pureFidelity, inner_self_eq_norm_sq_to_K, hu]
  simp

/-- The pure-state Bures distance $d_B(u, v) = \sqrt{2(1 - |\langle u, v\rangle|)}$. -/
noncomputable def buresDist (u v : H) : ℝ :=
  Real.sqrt (2 * (1 - pureFidelity u v))

theorem buresDist_def (u v : H) : buresDist u v = Real.sqrt (2 * (1 - pureFidelity u v)) := rfl

@[simp]
theorem buresDist_nonneg (u v : H) : 0 ≤ buresDist u v := by
  unfold buresDist
  exact Real.sqrt_nonneg _

theorem buresDist_comm (u v : H) : buresDist u v = buresDist v u := by
  simp [buresDist, pureFidelity_comm]

@[simp]
theorem buresDist_self {u : H} (hu : ‖u‖ = 1) : buresDist u u = 0 := by
  simp [buresDist, pureFidelity_self hu]

theorem buresDist_sq {u v : H} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (buresDist u v) ^ 2 = 2 * (1 - pureFidelity u v) := by
  apply Real.sq_sqrt
  have hle : pureFidelity u v ≤ 1 := pureFidelity_le_one hu hv
  linarith

/-- Quasi-subadditivity of complex overlap defects for unit vectors:
$|1 - \langle u, w\rangle| \le 2(|1 - \langle u, v\rangle| + |1 - \langle v, w\rangle|)$. -/
theorem norm_one_sub_inner_le_two_add {u v w : H}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ‖(1 : ℂ) - ⟪u, w⟫‖ ≤
      2 * (‖(1 : ℂ) - ⟪u, v⟫‖ + ‖(1 : ℂ) - ⟪v, w⟫‖) := by
  have hvv : ⟪v, v⟫ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hv]
    simp
  have hid : (1 : ℂ) - ⟪u, w⟫ =
      ((1 : ℂ) - ⟪u, v⟫) + ((1 : ℂ) - ⟪v, w⟫) + ⟪u - v, v - w⟫ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hvv]
    ring
  have h_norm_sub : ∀ {x y : H}, ‖x‖ = 1 → ‖y‖ = 1 →
      ‖x - y‖ ^ 2 ≤ 2 * ‖(1 : ℂ) - ⟪x, y⟫‖ := by
    intro x y hx hy
    have hsq : ‖x - y‖ ^ 2 = 2 * (1 - (⟪x, y⟫).re) := by
      rw [norm_sub_sq (𝕜 := ℂ), hx, hy]
      simp
      ring
    have hre : 1 - (⟪x, y⟫).re ≤ ‖(1 : ℂ) - ⟪x, y⟫‖ := by
      have := Complex.re_le_norm ((1 : ℂ) - ⟪x, y⟫)
      simpa using this
    linarith
  have hcs : ‖⟪u - v, v - w⟫‖ ≤
      ‖(1 : ℂ) - ⟪u, v⟫‖ + ‖(1 : ℂ) - ⟪v, w⟫‖ := by
    have h1 : ‖⟪u - v, v - w⟫‖ ≤ ‖u - v‖ * ‖v - w‖ := norm_inner_le_norm _ _
    have h2 : ‖u - v‖ * ‖v - w‖ ≤ (‖u - v‖ ^ 2 + ‖v - w‖ ^ 2) / 2 := by
      have : 0 ≤ (‖u - v‖ - ‖v - w‖) ^ 2 := sq_nonneg _
      linarith
    have h3 := h_norm_sub hu hv
    have h4 := h_norm_sub hv hw
    linarith
  calc
    ‖(1 : ℂ) - ⟪u, w⟫‖
      = ‖((1 : ℂ) - ⟪u, v⟫) + ((1 : ℂ) - ⟪v, w⟫) + ⟪u - v, v - w⟫‖ := by rw [hid]
    _ ≤ ‖((1 : ℂ) - ⟪u, v⟫) + ((1 : ℂ) - ⟪v, w⟫)‖ + ‖⟪u - v, v - w⟫‖ :=
      norm_add_le _ _
    _ ≤ ‖(1 : ℂ) - ⟪u, v⟫‖ + ‖(1 : ℂ) - ⟪v, w⟫‖ + ‖⟪u - v, v - w⟫‖ := by
      gcongr
      exact norm_add_le _ _
    _ ≤ 2 * (‖(1 : ℂ) - ⟪u, v⟫‖ + ‖(1 : ℂ) - ⟪v, w⟫‖) := by linarith

/-- Existence of a unit complex phase aligning
$\langle c \cdot u, v\rangle = |\langle u, v\rangle|$. -/
theorem exists_unit_phase_inner_eq_norm (u v : H) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ⟪c • u, v⟫ = (‖⟪u, v⟫‖ : ℂ) := by
  by_cases h : ⟪u, v⟫ = 0
  · refine ⟨1, norm_one, ?_⟩
    simp [h]
  · refine ⟨⟪u, v⟫ / ‖⟪u, v⟫‖, ?_, ?_⟩
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.mpr h)
    · rw [inner_smul_left, map_div₀, Complex.conj_ofReal]
      have hmul : starRingEnd ℂ ⟪u, v⟫ * ⟪u, v⟫ = (‖⟪u, v⟫‖ : ℂ) ^ 2 := by
        rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
        push_cast
        rfl
      have hne : (‖⟪u, v⟫‖ : ℂ) ≠ 0 := by
        exact_mod_cast norm_ne_zero_iff.mpr h
      calc
        starRingEnd ℂ ⟪u, v⟫ / (‖⟪u, v⟫‖ : ℂ) * ⟪u, v⟫
          = (starRingEnd ℂ ⟪u, v⟫ * ⟪u, v⟫) / (‖⟪u, v⟫‖ : ℂ) := div_mul_eq_mul_div _ _ _
        _ = (‖⟪u, v⟫‖ : ℂ) ^ 2 / (‖⟪u, v⟫‖ : ℂ) := by rw [hmul]
        _ = (‖⟪u, v⟫‖ : ℂ) := by rw [sq, mul_div_cancel_right₀ _ hne]

/-- Quasi-subadditivity of the pure-state fidelity defect:
$1 - F(u, w) \le 2((1 - F(u, v)) + (1 - F(v, w)))$. -/
theorem one_sub_pureFidelity_le_two_add {u v w : H}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    1 - pureFidelity u w ≤ 2 * ((1 - pureFidelity u v) + (1 - pureFidelity v w)) := by
  rcases exists_unit_phase_inner_eq_norm u v with ⟨c₁, hc₁, hinner₁⟩
  rcases exists_unit_phase_inner_eq_norm w v with ⟨c₂, hc₂, hinner₂⟩
  have hu' : ‖c₁ • u‖ = 1 := by rw [norm_smul, hc₁, hu, mul_one]
  have hw' : ‖c₂ • w‖ = 1 := by rw [norm_smul, hc₂, hw, mul_one]
  have h1 : ‖(1 : ℂ) - ⟪c₁ • u, v⟫‖ = 1 - pureFidelity u v := by
    rw [hinner₁, pureFidelity]
    have hle : ‖⟪u, v⟫‖ ≤ 1 := pureFidelity_le_one hu hv
    have : (1 : ℂ) - (‖⟪u, v⟫‖ : ℂ) = ((1 - ‖⟪u, v⟫‖ : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hinner₂' : ⟪v, c₂ • w⟫ = (‖⟪v, w⟫‖ : ℂ) := by
    have := congrArg (starRingEnd ℂ) hinner₂
    simpa [norm_inner_symm] using this
  have h2 : ‖(1 : ℂ) - ⟪v, c₂ • w⟫‖ = 1 - pureFidelity v w := by
    rw [hinner₂', pureFidelity]
    have hle : ‖⟪v, w⟫‖ ≤ 1 := pureFidelity_le_one hv hw
    have : (1 : ℂ) - (‖⟪v, w⟫‖ : ℂ) = ((1 - ‖⟪v, w⟫‖ : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h3 : 1 - pureFidelity u w ≤ ‖(1 : ℂ) - ⟪c₁ • u, c₂ • w⟫‖ := by
    have hnorm : ‖⟪c₁ • u, c₂ • w⟫‖ = pureFidelity u w := by
      rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul,
        RingHomIsometric.norm_map, hc₁, hc₂, one_mul, one_mul, pureFidelity]
    have := norm_sub_norm_le (1 : ℂ) ⟪c₁ • u, c₂ • w⟫
    simpa [hnorm] using this
  have hmain := norm_one_sub_inner_le_two_add hu' hv hw'
  linarith

end PureStateHelpers

namespace RecordFamily

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (r : RecordFamily X H)

/-- The two-point fidelity $F(\omega, \omega') = |\langle r(\omega), r(\omega')\rangle|$. -/
noncomputable def twoPointFidelity (ω ω' : X) : ℝ :=
  pureFidelity (r.vec ω) (r.vec ω')

theorem twoPointFidelity_def (ω ω' : X) :
    r.twoPointFidelity ω ω' = pureFidelity (r.vec ω) (r.vec ω') := rfl

/-- A record family is nondegenerate if $F(\omega, \omega') < 1$ whenever $\omega \neq \omega'$. -/
def IsNondegenerate : Prop :=
  ∀ ⦃ω ω' : X⦄, ω ≠ ω' → r.twoPointFidelity ω ω' < 1

theorem isNondegenerate_iff :
    r.IsNondegenerate ↔ ∀ ⦃ω ω' : X⦄, ω ≠ ω' → r.twoPointFidelity ω ω' < 1 := Iff.rfl

/-- Continuity of a record family on a topological outcome space $X$. -/
def IsContinuous [TopologicalSpace X] : Prop :=
  Continuous r.vec

theorem isContinuous_iff [TopologicalSpace X] :
    r.IsContinuous ↔ Continuous r.vec := Iff.rfl

@[simp]
theorem twoPointFidelity_nonneg (ω ω' : X) : 0 ≤ r.twoPointFidelity ω ω' :=
  pureFidelity_nonneg _ _

theorem twoPointFidelity_le_one (ω ω' : X) : r.twoPointFidelity ω ω' ≤ 1 :=
  pureFidelity_le_one (r.norm_vec ω) (r.norm_vec ω')

@[simp]
theorem twoPointFidelity_self (ω : X) : r.twoPointFidelity ω ω = 1 :=
  pureFidelity_self (r.norm_vec ω)

theorem twoPointFidelity_comm (ω ω' : X) :
    r.twoPointFidelity ω ω' = r.twoPointFidelity ω' ω :=
  pureFidelity_comm _ _

/-- Per-step record fidelity
$F_m(\boldsymbol{\Omega}, \boldsymbol{\Theta}) = F(\Omega_m, \Theta_m)$. -/
noncomputable def stepFidelity (Ω Θ : History X) (m : ℕ) : ℝ :=
  r.twoPointFidelity (Ω m) (Θ m)

theorem stepFidelity_def (Ω Θ : History X) (m : ℕ) :
    r.stepFidelity Ω Θ m = r.twoPointFidelity (Ω m) (Θ m) := rfl

/-- Per-step record defect
$b_m(\boldsymbol{\Omega}, \boldsymbol{\Theta}) =
1 - F_m(\boldsymbol{\Omega}, \boldsymbol{\Theta})$. -/
noncomputable def stepDefect (Ω Θ : History X) (m : ℕ) : ℝ :=
  1 - r.stepFidelity Ω Θ m

theorem stepDefect_def (Ω Θ : History X) (m : ℕ) :
    r.stepDefect Ω Θ m = 1 - r.stepFidelity Ω Θ m := rfl

@[simp]
theorem stepFidelity_nonneg (Ω Θ : History X) (m : ℕ) : 0 ≤ r.stepFidelity Ω Θ m :=
  r.twoPointFidelity_nonneg _ _

theorem stepFidelity_le_one (Ω Θ : History X) (m : ℕ) : r.stepFidelity Ω Θ m ≤ 1 :=
  r.twoPointFidelity_le_one _ _

@[simp]
theorem stepFidelity_self (Ω : History X) (m : ℕ) : r.stepFidelity Ω Ω m = 1 :=
  r.twoPointFidelity_self _

theorem stepFidelity_comm (Ω Θ : History X) (m : ℕ) :
    r.stepFidelity Ω Θ m = r.stepFidelity Θ Ω m :=
  r.twoPointFidelity_comm _ _

@[simp]
theorem stepDefect_nonneg (Ω Θ : History X) (m : ℕ) : 0 ≤ r.stepDefect Ω Θ m := by
  have hle := r.stepFidelity_le_one Ω Θ m
  unfold stepDefect
  linarith

theorem stepDefect_le_one (Ω Θ : History X) (m : ℕ) : r.stepDefect Ω Θ m ≤ 1 := by
  have hnn := r.stepFidelity_nonneg Ω Θ m
  unfold stepDefect
  linarith

@[simp]
theorem stepDefect_self (Ω : History X) (m : ℕ) : r.stepDefect Ω Ω m = 0 := by
  simp [stepDefect]

theorem stepDefect_comm (Ω Θ : History X) (m : ℕ) :
    r.stepDefect Ω Θ m = r.stepDefect Θ Ω m := by
  simp [stepDefect, r.stepFidelity_comm]

/-- The per-step defect is half the squared Bures distance of the per-step records:
$b_m = \frac{1}{2} d_B(r(\Omega_m), r(\Theta_m))^2$. -/
theorem stepDefect_eq_half_buresDist_sq (Ω Θ : History X) (m : ℕ) :
    r.stepDefect Ω Θ m = (buresDist (r.vec (Ω m)) (r.vec (Θ m))) ^ 2 / 2 := by
  rw [buresDist_sq (r.norm_vec (Ω m)) (r.norm_vec (Θ m))]
  simp [stepDefect, stepFidelity, twoPointFidelity]

/-- Quasi-subadditivity of the per-step record defect:
$b_m(\boldsymbol{\Omega}, \boldsymbol{\Xi}) \le 2(b_m(\boldsymbol{\Omega}, \boldsymbol{\Theta}) +
b_m(\boldsymbol{\Theta}, \boldsymbol{\Xi}))$. -/
theorem stepDefect_quasi_subadditive (Ω Θ Ξ : History X) (m : ℕ) :
    r.stepDefect Ω Ξ m ≤ 2 * (r.stepDefect Ω Θ m + r.stepDefect Θ Ξ m) :=
  one_sub_pureFidelity_le_two_add (r.norm_vec (Ω m)) (r.norm_vec (Θ m)) (r.norm_vec (Ξ m))

/-- Accumulated Bures defect $\Sigma_N(\boldsymbol{\Omega}, \boldsymbol{\Theta}) = \sum_{m < N} b_m$
over the first $N$ registration steps. -/
noncomputable def accumulatedDefect (Ω Θ : History X) (N : ℕ) : ℝ :=
  ∑ m ∈ Finset.range N, r.stepDefect Ω Θ m

theorem accumulatedDefect_def (Ω Θ : History X) (N : ℕ) :
    r.accumulatedDefect Ω Θ N = ∑ m ∈ Finset.range N, r.stepDefect Ω Θ m := rfl

/-- Maximum per-step defect $\beta_N(\boldsymbol{\Omega}, \boldsymbol{\Theta}) = \max_{m < N} b_m$
over the first $N$ registration steps, equal to $0$ when $N = 0$. -/
noncomputable def maxDefect (Ω Θ : History X) (N : ℕ) : ℝ :=
  (((Finset.range N).sup fun m =>
    (⟨r.stepDefect Ω Θ m, r.stepDefect_nonneg Ω Θ m⟩ : ℝ≥0)) : ℝ≥0)

theorem stepDefect_le_maxDefect (Ω Θ : History X) {m N : ℕ} (hm : m < N) :
    r.stepDefect Ω Θ m ≤ r.maxDefect Ω Θ N := by
  unfold maxDefect
  have hm' : m ∈ Finset.range N := Finset.mem_range.mpr hm
  exact_mod_cast Finset.le_sup (f := fun k =>
    (⟨r.stepDefect Ω Θ k, r.stepDefect_nonneg Ω Θ k⟩ : ℝ≥0)) hm'

theorem maxDefect_nonneg (Ω Θ : History X) (N : ℕ) : 0 ≤ r.maxDefect Ω Θ N := by
  unfold maxDefect
  exact NNReal.coe_nonneg _

/-- Cumulative record fidelity $\prod_{m < N} F_m(\boldsymbol{\Omega}, \boldsymbol{\Theta})$
at truncation step $N$. -/
noncomputable def cumulativeFidelity (Ω Θ : History X) (N : ℕ) : ℝ :=
  ∏ m ∈ Finset.range N, r.stepFidelity Ω Θ m

theorem cumulativeFidelity_def (Ω Θ : History X) (N : ℕ) :
    r.cumulativeFidelity Ω Θ N = ∏ m ∈ Finset.range N, r.stepFidelity Ω Θ m := rfl

/-- Negative log-interference $S_N(\boldsymbol{\Omega}, \boldsymbol{\Theta}) =
-\log \prod_{m < N} F_m(\boldsymbol{\Omega}, \boldsymbol{\Theta})$. -/
noncomputable def negLogInterference (Ω Θ : History X) (N : ℕ) : ℝ :=
  -Real.log (r.cumulativeFidelity Ω Θ N)

theorem negLogInterference_def (Ω Θ : History X) (N : ℕ) :
    r.negLogInterference Ω Θ N = -Real.log (r.cumulativeFidelity Ω Θ N) := rfl

end RecordFamily

/-- A branch structure over a record family, specifying nonzero complex
branch amplitudes $c_{\boldsymbol{\Omega}, N} \in \mathbb{C}$ for each history and step $N$. -/
structure BranchStructure (X H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- The underlying record family $r : X \to \mathcal{H}_{\mathrm{reg}}$. -/
  record : RecordFamily X H
  /-- The branch amplitude $c_{\boldsymbol{\Omega}, N} \in \mathbb{C}$ at truncation step $N$. -/
  amplitude : History X → ℕ → ℂ
  /-- Branch amplitudes are nonzero: $c_{\boldsymbol{\Omega}, N} \neq 0$. -/
  amplitude_ne_zero : ∀ Ω N, amplitude Ω N ≠ 0

namespace BranchStructure

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (B : BranchStructure X H)

/-- The Gell-Mann--Hartle decoherence functional truncated at $N$ steps:
$\mathcal{D}_N(\boldsymbol{\Omega}, \boldsymbol{\Theta}) = \bar{c}_{\boldsymbol{\Theta}, N}
c_{\boldsymbol{\Omega}, N} \prod_{m < N} \langle r(\Theta_m), r(\Omega_m)\rangle$. -/
noncomputable def decoherenceFunctional (Ω Θ : History X) (N : ℕ) : ℂ :=
  starRingEnd ℂ (B.amplitude Θ N) * B.amplitude Ω N *
    ∏ m ∈ Finset.range N, ⟪B.record.vec (Θ m), B.record.vec (Ω m)⟫

theorem decoherenceFunctional_def (Ω Θ : History X) (N : ℕ) :
    B.decoherenceFunctional Ω Θ N =
      starRingEnd ℂ (B.amplitude Θ N) * B.amplitude Ω N *
        ∏ m ∈ Finset.range N, ⟪B.record.vec (Θ m), B.record.vec (Ω m)⟫ := rfl

/-- The diagonal decoherence functional is real and strictly positive:
$\mathcal{D}_N(\boldsymbol{\Omega}, \boldsymbol{\Omega}) = |c_{\boldsymbol{\Omega}, N}|^2 > 0$. -/
theorem decoherenceFunctional_self (Ω : History X) (N : ℕ) :
    B.decoherenceFunctional Ω Ω N = (‖B.amplitude Ω N‖ ^ 2 : ℝ) := by
  unfold decoherenceFunctional
  have hprod : (∏ m ∈ Finset.range N, ⟪B.record.vec (Ω m), B.record.vec (Ω m)⟫) = 1 := by
    apply Finset.prod_eq_one
    intro m _
    rw [inner_self_eq_norm_sq_to_K, B.record.norm_vec (Ω m)]
    simp
  rw [hprod, mul_one, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

/-- The Dowker--Halliwell normalized consistency ratio:
$\mathfrak{d}_N(\boldsymbol{\Omega}, \boldsymbol{\Theta}) =
\mathcal{D}_N(\boldsymbol{\Omega}, \boldsymbol{\Theta}) /
\sqrt{\mathcal{D}_N(\boldsymbol{\Omega}, \boldsymbol{\Omega})
\mathcal{D}_N(\boldsymbol{\Theta}, \boldsymbol{\Theta})}$. -/
noncomputable def dowkerHalliwellRatio (Ω Θ : History X) (N : ℕ) : ℂ :=
  B.decoherenceFunctional Ω Θ N /
    (Real.sqrt (‖B.amplitude Ω N‖ ^ 2 * ‖B.amplitude Θ N‖ ^ 2) : ℝ)

theorem dowkerHalliwellRatio_def (Ω Θ : History X) (N : ℕ) :
    B.dowkerHalliwellRatio Ω Θ N =
      B.decoherenceFunctional Ω Θ N /
        (Real.sqrt (‖B.amplitude Ω N‖ ^ 2 * ‖B.amplitude Θ N‖ ^ 2) : ℝ) := rfl

/-- Amplitude cancellation in the Dowker--Halliwell ratio:
$|\mathfrak{d}_N(\boldsymbol{\Omega}, \boldsymbol{\Theta})| = \prod_{m < N} F_m(\boldsymbol{\Omega},
\boldsymbol{\Theta})$. -/
theorem norm_dowkerHalliwellRatio (Ω Θ : History X) (N : ℕ) :
    ‖B.dowkerHalliwellRatio Ω Θ N‖ = B.record.cumulativeFidelity Ω Θ N := by
  unfold dowkerHalliwellRatio decoherenceFunctional RecordFamily.cumulativeFidelity
  rw [norm_div, norm_mul, norm_mul, RingHomIsometric.norm_map, Complex.norm_real]
  have hΩ : 0 < ‖B.amplitude Ω N‖ := norm_pos_iff.mpr (B.amplitude_ne_zero Ω N)
  have hΘ : 0 < ‖B.amplitude Θ N‖ := norm_pos_iff.mpr (B.amplitude_ne_zero Θ N)
  have hsqrt : Real.sqrt (‖B.amplitude Ω N‖ ^ 2 * ‖B.amplitude Θ N‖ ^ 2) =
      ‖B.amplitude Θ N‖ * ‖B.amplitude Ω N‖ := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hΩ), Real.sqrt_sq (le_of_lt hΘ),
      mul_comm]
  rw [hsqrt, Real.norm_of_nonneg (mul_nonneg (le_of_lt hΘ) (le_of_lt hΩ))]
  rw [mul_div_cancel_left₀ _ (mul_ne_zero (ne_of_gt hΘ) (ne_of_gt hΩ))]
  rw [norm_prod]
  refine Finset.prod_congr rfl fun m _ => ?_
  exact pureFidelity_comm (B.record.vec (Θ m)) (B.record.vec (Ω m))

end BranchStructure

/-- A sequence of unit vectors $R = (r_m)_{m \ge 1}$ in $\mathcal{H}_{\mathrm{reg}}$. -/
structure RecordSeq (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- The $m$-th register unit vector $r_m \in \mathcal{H}_{\mathrm{reg}}$. -/
  vec : ℕ → H
  /-- Every vector in the sequence has unit norm: $\|r_m\| = 1$. -/
  norm_vec : ∀ m, ‖vec m‖ = 1

section RecordSeqHelpers

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The record sequence $R(\boldsymbol{\Omega}) = (r(\Omega_m))_{m \ge 1}$ associated with a
history $\boldsymbol{\Omega}$. -/
def RecordFamily.recordSeq (r : RecordFamily X H) (Ω : History X) : RecordSeq H where
  vec m := r.vec (Ω m)
  norm_vec m := r.norm_vec (Ω m)

@[simp]
theorem RecordFamily.recordSeq_vec (r : RecordFamily X H) (Ω : History X) (m : ℕ) :
    (r.recordSeq Ω).vec m = r.vec (Ω m) := rfl

/-- Strong equivalence of unit-vector sequences $R \sim R'$:
$\sum_m |1 - \langle r_m, r'_m\rangle| < \infty$. -/
def StrongEquiv (R R' : RecordSeq H) : Prop :=
  Summable fun m => ‖(1 : ℂ) - ⟪R.vec m, R'.vec m⟫‖

theorem strongEquiv_iff (R R' : RecordSeq H) :
    StrongEquiv R R' ↔ Summable fun m => ‖(1 : ℂ) - ⟪R.vec m, R'.vec m⟫‖ := Iff.rfl

/-- Weak equivalence of unit-vector sequences $R \sim_w R'$:
$\sum_m (1 - |\langle r_m, r'_m\rangle|) < \infty$. -/
def WeakEquiv (R R' : RecordSeq H) : Prop :=
  Summable fun m => 1 - ‖⟪R.vec m, R'.vec m⟫‖

theorem weakEquiv_iff (R R' : RecordSeq H) :
    WeakEquiv R R' ↔ Summable fun m => 1 - ‖⟪R.vec m, R'.vec m⟫‖ := Iff.rfl

/-- The merger relation on histories $\boldsymbol{\Omega} \sim \boldsymbol{\Theta}$:
$\sum_m b_m(\boldsymbol{\Omega}, \boldsymbol{\Theta}) < \infty$. -/
def RecordFamily.MergerEquiv (r : RecordFamily X H) (Ω Θ : History X) : Prop :=
  Summable (r.stepDefect Ω Θ)

theorem RecordFamily.mergerEquiv_iff (r : RecordFamily X H) (Ω Θ : History X) :
    r.MergerEquiv Ω Θ ↔ Summable (r.stepDefect Ω Θ) := Iff.rfl

/-- The convergence exponent $\mathcal{E}(a) = \inf\{p \ge 0 : \sum_{m \ge 1} a_m m^{-p} < \infty\}$
of a sequence $a : \mathbb{N} \to \mathbb{R}$ (Equation `(1)` / line 136).
Since `m : ℕ` indexes step $m + 1 \ge 1$, the weight is $(m + 1)^{-p}$. -/
noncomputable def convergenceExponent (a : ℕ → ℝ) : ℝ :=
  sInf {p : ℝ | 0 ≤ p ∧ Summable fun m : ℕ => a m * ((m + 1 : ℕ) : ℝ) ^ (-p)}

theorem convergenceExponent_def (a : ℕ → ℝ) :
    convergenceExponent a =
      sInf {p : ℝ | 0 ≤ p ∧ Summable fun m : ℕ => a m * ((m + 1 : ℕ) : ℝ) ^ (-p)} := rfl

/-- The consistency rate $\delta(\boldsymbol{\Omega}, \boldsymbol{\Theta}) =
\mathcal{E}(\{b_m(\boldsymbol{\Omega}, \boldsymbol{\Theta})\}_m)$ of a pair of histories. -/
noncomputable def RecordFamily.consistencyRate (r : RecordFamily X H) (Ω Θ : History X) : ℝ :=
  convergenceExponent (r.stepDefect Ω Θ)

theorem RecordFamily.consistencyRate_def (r : RecordFamily X H) (Ω Θ : History X) :
    r.consistencyRate Ω Θ = convergenceExponent (r.stepDefect Ω Θ) := rfl

end RecordSeqHelpers

end Papers.arxiv_2609_37375
