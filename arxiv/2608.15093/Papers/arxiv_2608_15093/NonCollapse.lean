module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyyed Ahmad Edalatpanah, "The Awareness
   Logic of Ambiguity (ALA): Triadic Interpretive States and Their Structure-Preserving
   Operational Core", arXiv:2608.15093 (v1), https://arxiv.org/abs/2608.15093v1, DOI:
   https://doi.org/10.22105/jfea.2026.582827.2294. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15093.ScalarProjection
import Mathlib.Topology.Order.IntermediateValue

/-!
# Projection Equivalence and Non-Collapse

This module formalizes Section 6 of Edalatpanah's *The Awareness Logic of Ambiguity (ALA)*
(`arXiv:2608.15093v1`), distinguishing coordinatewise exact equality on $\mathcal{A} = [0, 1]^3$
from projection-induced scalar equivalence $\sim_\phi$, proving the universal existence of
compensatory equivalent pairs for every strictly admissible scalar projection
$\phi \in \Phi_{\mathrm{adm}}$, establishing operational fracturing under both cognitive join
$\vee_{\mathcal{A}}$ and cognitive meet $\wedge_{\mathcal{A}}$, deriving the ALA Non-Collapse
Theorem, and characterizing non-collapse as the failure of $\sim_\phi$ to be a lattice congruence
on $(\mathcal{A}, \vee_{\mathcal{A}}, \wedge_{\mathcal{A}})$.

## Main declarations

- `exact_equality_iff`, `ProjEquiv`, `projEquivClass`, `equivalence_projEquiv`, `projSetoid`:
  coordinatewise exact equality, projection-induced equivalence $A \sim_\phi B$, equivalence
  classes $[A]_\phi$, and induced `Setoid` structure.
- `scalar_equality_without_exact_equality_example`: explicit balanced-projection witness of
  cognitively incomparable states with identical scalar readout $2/3$.
- `exists_compensatory_pair_ordered`, `exists_compensatory_projEquiv`,
  `not_injective_of_isStrictlyAdmissible`: intermediate-value construction of distinct states
  with $\theta_1 < \theta_2$, $\sigma_1 = \sigma_2$, $\gamma_1 < \gamma_2$, and
  $\phi(A_1) = \phi(A_2)$ for every strictly admissible projection $\phi$.
- `operational_fracturing_sup_of_probe`, `operational_fracturing_sup`,
  `operational_fracturing_inf_of_probe`, `operational_fracturing_inf`: probe-based fracturing of
  projection equivalence under join $\vee_{\mathcal{A}}$ and meet $\wedge_{\mathcal{A}}$.
- `ala_non_collapse`: the ALA Non-Collapse Theorem for arbitrary $\phi \in \Phi_{\mathrm{adm}}$.
- `IsLatticeCongruence`, `not_sup_congruence_projEquiv`, `not_inf_congruence_projEquiv`,
  `not_isLatticeCongruence_projEquiv`: failure of $\sim_\phi$ to be a congruence for either
  lattice operation.
- `non_collapse_visual_example`: concrete balanced-projection separation witness under join with
  probe state $B = (0.40, 0.50, 0.10)$.

## Source correspondence

From `ALA_arXiv_mathGM_FINAL.tex` (`arXiv:2608.15093v1`):

- Definition (Exact equality): `exact_equality_iff`.
- Definition and Proposition (Projection equivalence is an
  equivalence relation): `ProjEquiv`, `projEquiv_iff`, `projEquivClass`, `mem_projEquivClass_iff`,
  `equivalence_projEquiv`, `projSetoid`.
- Example (Scalar equality without exact equality):
  `scalar_equality_without_exact_equality_example`.
- Lemma:
  `exists_compensatory_pair_ordered`, `exists_compensatory_projEquiv`.
- Lemma:
  `operational_fracturing_sup_of_probe`, `operational_fracturing_sup`,
  `operational_fracturing_inf_of_probe`, `operational_fracturing_inf`.
- Theorem: `ala_non_collapse`.
- Figure: `non_collapse_visual_example`.
- Remark: `IsLatticeCongruence`, `not_sup_congruence_projEquiv`,
  `not_inf_congruence_projEquiv`, `not_isLatticeCongruence_projEquiv`,
  `not_injective_of_isStrictlyAdmissible`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_15093

/-! ### Equality Layers and Projection-Induced Equivalence -/

/-- **Exact equality** on the ALA state space $\mathcal{A}$: two states $A$ and $B$ are equal if
and only if their interpretive valuation, contextual alignment, and epistemic restraint
coordinates coincide. -/
theorem exact_equality_iff {A B : ALAState} :
    A = B ↔ A.theta = B.theta ∧ A.sigma = B.sigma ∧ A.gamma = B.gamma := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨hθ, hσ, hγ⟩
    exact TypedALAState.ext hθ hσ hγ

/-- **Projection-induced equivalence** $A \sim_\phi B$: two ALA states are equivalent under a
scalar projection $\phi : \mathcal{A} \to [0, 1]$ when they yield the same scalar value. -/
def ProjEquiv (φ : ALAState → unitInterval) (A B : ALAState) : Prop :=
  φ A = φ B

/-- Characterization of projection-induced equivalence $A \sim_\phi B$ as $\phi(A) = \phi(B)$. -/
@[simp]
lemma projEquiv_iff {φ : ALAState → unitInterval} {A B : ALAState} :
    ProjEquiv φ A B ↔ φ A = φ B :=
  Iff.rfl

/-- Exact equality implies projection-induced equivalence for every scalar projection $\phi$. -/
lemma projEquiv_of_eq {φ : ALAState → unitInterval} {A B : ALAState} (h : A = B) :
    ProjEquiv φ A B :=
  congrArg φ h

/-- The projection-induced equivalence class $[A]_\phi = \{B \in \mathcal{A} : \phi(B) = \phi(A)\}$
of an ALA state $A$ under a scalar projection $\phi$. -/
def projEquivClass (φ : ALAState → unitInterval) (A : ALAState) : Set ALAState :=
  {B | φ B = φ A}

/-- Membership in the projection-induced equivalence class $[A]_\phi$. -/
@[simp]
lemma mem_projEquivClass_iff {φ : ALAState → unitInterval} {A B : ALAState} :
    B ∈ projEquivClass φ A ↔ φ B = φ A :=
  Iff.rfl

/-- Every ALA state belongs to its own projection-induced equivalence class $[A]_\phi$. -/
lemma self_mem_projEquivClass (φ : ALAState → unitInterval) (A : ALAState) :
    A ∈ projEquivClass φ A :=
  rfl

/-- Two ALA states determine the same projection-induced equivalence class if and only if they are
equivalent under $\phi$. -/
lemma projEquivClass_eq_iff {φ : ALAState → unitInterval} {A B : ALAState} :
    projEquivClass φ A = projEquivClass φ B ↔ ProjEquiv φ A B := by
  constructor
  · intro h
    have hA : A ∈ projEquivClass φ B := h ▸ self_mem_projEquivClass φ A
    exact hA
  · intro h
    rw [projEquiv_iff] at h
    ext C
    simp [h]

/-- **Projection equivalence is an equivalence relation**: for every scalar projection
$\phi : \mathcal{A} \to [0, 1]$, the relation $\sim_\phi$ is reflexive, symmetric, and transitive
on $\mathcal{A}$. -/
theorem equivalence_projEquiv (φ : ALAState → unitInterval) : Equivalence (ProjEquiv φ) where
  refl _ := rfl
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

/-- The `Setoid` on $\mathcal{A}$ induced by a scalar projection $\phi : \mathcal{A} \to [0, 1]$.
-/
def projSetoid (φ : ALAState → unitInterval) : Setoid ALAState where
  r := ProjEquiv φ
  iseqv := equivalence_projEquiv φ

/-- Unfolding the underlying relation of `projSetoid`. -/
@[simp]
lemma projSetoid_r {φ : ALAState → unitInterval} {A B : ALAState} :
    (projSetoid φ).r A B ↔ φ A = φ B :=
  Iff.rfl

/-- **Scalar equality without exact equality**: under the balanced projection
$\phi_{\mathrm{bal}}$, the states $A = (0.80, 0.40, 0.20)$ and $B = (0.60, 0.80, 0.40)$ both
project to $2/3$, yet $A \ne B$ and $A \parallel_{\mathcal{A}} B$. -/
theorem scalar_equality_without_exact_equality_example :
    let A : ALAState :=
      ⟨⟨4 / 5, by norm_num, by norm_num⟩,
       ⟨2 / 5, by norm_num, by norm_num⟩,
       ⟨1 / 5, by norm_num, by norm_num⟩⟩
    let B : ALAState :=
      ⟨⟨3 / 5, by norm_num, by norm_num⟩,
       ⟨4 / 5, by norm_num, by norm_num⟩,
       ⟨2 / 5, by norm_num, by norm_num⟩⟩
    (balancedProj A : ℝ) = 2 / 3 ∧
      (balancedProj B : ℝ) = 2 / 3 ∧
      ProjEquiv balancedProj A B ∧
      A ≠ B ∧
      Incomparable A B := by
  intro A B
  have hA : (balancedProj A : ℝ) = 2 / 3 := by
    rw [coe_balancedProj]
    change ((4 / 5 : ℝ) + 2 / 5 + (1 - 1 / 5)) / 3 = 2 / 3
    norm_num
  have hB : (balancedProj B : ℝ) = 2 / 3 := by
    rw [coe_balancedProj]
    change ((3 / 5 : ℝ) + 4 / 5 + (1 - 2 / 5)) / 3 = 2 / 3
    norm_num
  have hEq : ProjEquiv balancedProj A B := by
    rw [projEquiv_iff]
    exact Subtype.ext (hA.trans hB.symm)
  have hne : A ≠ B := by
    intro h
    have hθ : (4 / 5 : ℝ) = 3 / 5 := congrArg (fun s : ALAState ↦ (s.theta : ℝ)) h
    norm_num at hθ
  have hinc : Incomparable A B := by
    refine ⟨?_, ?_⟩
    · intro hle
      have hθ : (4 / 5 : ℝ) ≤ 3 / 5 := hle.1
      norm_num at hθ
    · intro hle
      have hσ : (4 / 5 : ℝ) ≤ 2 / 5 := hle.2.1
      norm_num at hσ
  exact ⟨hA, hB, hEq, hne, hinc⟩

/-! ### Compensatory Projection Equivalence -/

/-- **Compensatory projection equivalence (ordered coordinate form)**: for every strictly
admissible scalar projection $\phi \in \Phi_{\mathrm{adm}}$, there exist states $A_1, A_2 \in
\mathcal{A}$ with strictly larger valuation ($\theta_1 < \theta_2$), identical contextual
alignment ($\sigma_1 = \sigma_2$), strictly larger epistemic restraint ($\gamma_1 < \gamma_2$),
and identical projected scalar value $\phi(A_1) = \phi(A_2)$. -/
theorem exists_compensatory_pair_ordered {φ : ALAState → unitInterval}
    (hφ : IsStrictlyAdmissible φ) :
    ∃ A₁ A₂ : ALAState,
      A₁.theta < A₂.theta ∧ A₁.sigma = A₂.sigma ∧ A₁.gamma < A₂.gamma ∧ φ A₁ = φ A₂ := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let A₁ : ALAState := ⟨half, half, half⟩
  have hhalf_lt_one : half < 1 := by
    change (1 / 2 : ℝ) < 1
    norm_num
  -- Strictly increasing restraint from 1/2 to 1 lowers the projected scalar value.
  have hlt_top_gamma : φ ⟨half, half, 1⟩ < φ A₁ :=
    restraint_polarity_proj hφ hhalf_lt_one
  -- Continuity in the valuation coordinate at (1/2, 1/2, 1) yields θ₂ ∈ (1/2, 1) with
  -- φ(θ₂, 1/2, 1) < φ(A₁).
  let g : unitInterval → unitInterval := fun θ ↦ φ ⟨θ, half, 1⟩
  have hg_cont : Continuous g :=
    hφ.1.1.comp (TypedALAState.continuous_mk continuous_id continuous_const continuous_const)
  have hδ_pos : 0 < (φ A₁ : ℝ) - (g half : ℝ) :=
    sub_pos.mpr hlt_top_gamma
  obtain ⟨ε, hε_pos, hε⟩ :=
    Metric.continuous_iff.mp hg_cont half ((φ A₁ : ℝ) - (g half : ℝ)) hδ_pos
  let step : ℝ := min (ε / 2) (1 / 4)
  have hstep_pos : 0 < step := lt_min (half_pos hε_pos) (by norm_num)
  have hstep_le_quarter : step ≤ 1 / 4 := min_le_right _ _
  have hstep_lt_eps : step < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos)
  let θ₂ : unitInterval := ⟨1 / 2 + step, by linarith, by linarith⟩
  have hhalf_lt_θ₂ : half < θ₂ := by
    change (1 / 2 : ℝ) < 1 / 2 + step
    linarith
  have hdist_θ₂ : dist θ₂ half < ε := by
    rw [Subtype.dist_eq, Real.dist_eq]
    change |(1 / 2 + step) - 1 / 2| < ε
    rw [add_sub_cancel_left, abs_of_pos hstep_pos]
    exact hstep_lt_eps
  have hlt_at_one : φ ⟨θ₂, half, 1⟩ < φ A₁ := by
    have hdist_g : dist (g θ₂) (g half) < (φ A₁ : ℝ) - (g half : ℝ) := hε θ₂ hdist_θ₂
    rw [Subtype.dist_eq, Real.dist_eq] at hdist_g
    have hsub : (g θ₂ : ℝ) - (g half : ℝ) < (φ A₁ : ℝ) - (g half : ℝ) :=
      lt_of_le_of_lt (le_abs_self _) hdist_g
    change (g θ₂ : ℝ) < (φ A₁ : ℝ)
    linarith
  -- Strict isotonicity in the valuation coordinate gives φ(A₁) < φ(θ₂, 1/2, 1/2).
  have hA₁_lt_mid : A₁ < ⟨θ₂, half, half⟩ := by
    rw [ala_lt_iff_coords]
    exact ⟨⟨hhalf_lt_θ₂.le, le_rfl, le_rfl⟩, Or.inl hhalf_lt_θ₂⟩
  have hlt_at_half : φ A₁ < φ ⟨θ₂, half, half⟩ := hφ.2 hA₁_lt_mid
  -- Apply the intermediate value theorem to h(γ) = φ(θ₂, 1/2, γ) on [1/2, 1].
  let h : unitInterval → unitInterval := fun γ ↦ φ ⟨θ₂, half, γ⟩
  have hh_cont : Continuous h :=
    hφ.1.1.comp (TypedALAState.continuous_mk continuous_const continuous_const continuous_id)
  have hmem_Icc : φ A₁ ∈ Set.Icc (h 1) (h half) := ⟨hlt_at_one.le, hlt_at_half.le⟩
  obtain ⟨γ₂, hγ₂_mem, hγ₂_eq⟩ :=
    intermediate_value_Icc' hhalf_lt_one.le hh_cont.continuousOn hmem_Icc
  have hhalf_lt_γ₂ : half < γ₂ := by
    refine lt_of_le_of_ne hγ₂_mem.1 ?_
    intro heq
    have hcontra : h half = φ A₁ := by rwa [heq]
    exact hlt_at_half.ne' hcontra
  refine ⟨A₁, ⟨θ₂, half, γ₂⟩, hhalf_lt_θ₂, rfl, hhalf_lt_γ₂, hγ₂_eq.symm⟩

/-- **Compensatory projection equivalence**: for every strictly admissible scalar projection
$\phi \in \Phi_{\mathrm{adm}}$, there exist distinct ALA states $A_1 \ne A_2$ with
$\phi(A_1) = \phi(A_2)$. -/
theorem exists_compensatory_projEquiv {φ : ALAState → unitInterval}
    (hφ : IsStrictlyAdmissible φ) :
    ∃ A₁ A₂ : ALAState, A₁ ≠ A₂ ∧ φ A₁ = φ A₂ := by
  obtain ⟨A₁, A₂, hθ, _, _, hφeq⟩ := exists_compensatory_pair_ordered hφ
  refine ⟨A₁, A₂, fun h ↦ hθ.ne (congrArg TypedALAState.theta h), hφeq⟩

/-- Every strictly admissible scalar projection $\phi : \mathcal{A} \to [0, 1]$ is non-injective.
-/
theorem not_injective_of_isStrictlyAdmissible {φ : ALAState → unitInterval}
    (hφ : IsStrictlyAdmissible φ) :
    ¬ Function.Injective φ := by
  intro hinj
  obtain ⟨A₁, A₂, hne, hφeq⟩ := exists_compensatory_projEquiv hφ
  exact hne (hinj hφeq)

/-! ### Operational Fracturing -/

/-- **Probe-level join fracturing**: given a compensatory pair $(A_1, A_2)$ with
$\theta_1 < \theta_2$, $\sigma_1 = \sigma_2$, and $\gamma_1 < \gamma_2$, joining with any probe
state $B$ satisfying $\theta_B \le \theta_1$, $\sigma_B \le \sigma_1$, and
$\gamma_B \le \gamma_1$ collapses both restraint coordinates to $\gamma_B$ while preserving
$\theta_1 < \theta_2$, yielding $A_1 \vee_{\mathcal{A}} B \prec_{\mathcal{A}}
A_2 \vee_{\mathcal{A}} B$ and $\phi(A_1 \vee_{\mathcal{A}} B) < \phi(A_2 \vee_{\mathcal{A}} B)$.
-/
theorem operational_fracturing_sup_of_probe {φ : ALAState → unitInterval}
    (hφ : IsStrictlyAdmissible φ) {A₁ A₂ B : ALAState}
    (hθ : A₁.theta < A₂.theta) (hσ : A₁.sigma = A₂.sigma) (hγ : A₁.gamma < A₂.gamma)
    (hBθ : B.theta ≤ A₁.theta) (hBσ : B.sigma ≤ A₁.sigma) (hBγ : B.gamma ≤ A₁.gamma) :
    A₁ ⊔ B = ⟨A₁.theta, A₁.sigma, B.gamma⟩ ∧
      A₂ ⊔ B = ⟨A₂.theta, A₁.sigma, B.gamma⟩ ∧
      A₁ ⊔ B < A₂ ⊔ B ∧
      φ (A₁ ⊔ B) < φ (A₂ ⊔ B) := by
  have h1 : A₁ ⊔ B = ⟨A₁.theta, A₁.sigma, B.gamma⟩ := by
    rw [ala_sup_eq, max_eq_left hBθ, max_eq_left hBσ, min_eq_right hBγ]
  have h2 : A₂ ⊔ B = ⟨A₂.theta, A₁.sigma, B.gamma⟩ := by
    rw [ala_sup_eq, max_eq_left (hBθ.trans hθ.le), ← hσ, max_eq_left hBσ,
      min_eq_right (hBγ.trans hγ.le)]
  have hlt : A₁ ⊔ B < A₂ ⊔ B := by
    rw [h1, h2, ala_lt_iff_coords]
    exact ⟨⟨hθ.le, le_rfl, le_rfl⟩, Or.inl hθ⟩
  exact ⟨h1, h2, hlt, hφ.2 hlt⟩

/-- **Operational fracturing under cognitive join**: for every strictly admissible scalar
projection $\phi \in \Phi_{\mathrm{adm}}$, there exist distinct states $A_1, A_2$ and a probe
state $B$ such that $\phi(A_1) = \phi(A_2)$ yet $\phi(A_1 \vee_{\mathcal{A}} B) \ne
\phi(A_2 \vee_{\mathcal{A}} B)$. -/
theorem operational_fracturing_sup {φ : ALAState → unitInterval}
    (hφ : IsStrictlyAdmissible φ) :
    ∃ A₁ A₂ B : ALAState, A₁ ≠ A₂ ∧ φ A₁ = φ A₂ ∧ φ (A₁ ⊔ B) ≠ φ (A₂ ⊔ B) := by
  obtain ⟨A₁, A₂, hθ, hσ, hγ, hφeq⟩ := exists_compensatory_pair_ordered hφ
  let B : ALAState := ⟨0, 0, 0⟩
  have hprobe := operational_fracturing_sup_of_probe hφ hθ hσ hγ
    unitInterval.nonneg' unitInterval.nonneg' unitInterval.nonneg' (B := B)
  exact ⟨A₁, A₂, B, fun h ↦ hθ.ne (congrArg TypedALAState.theta h), hφeq, hprobe.2.2.2.ne⟩

/-- **Probe-level meet fracturing**: given a compensatory pair $(A_1, A_2)$ with
$\theta_1 < \theta_2$, $\sigma_1 = \sigma_2$, and $\gamma_1 < \gamma_2$, taking the cognitive
meet with any probe state $B$ satisfying $\theta_2 \le \theta_B$, $\sigma_1 \le \sigma_B$, and
$\gamma_2 \le \gamma_B$ equalizes both restraint coordinates to $\gamma_B$ while preserving
$\theta_1 < \theta_2$, yielding $A_1 \wedge_{\mathcal{A}} B \prec_{\mathcal{A}}
A_2 \wedge_{\mathcal{A}} B$ and $\phi(A_1 \wedge_{\mathcal{A}} B) < \phi(A_2 \wedge_{\mathcal{A}}
B)$. -/
theorem operational_fracturing_inf_of_probe {φ : ALAState → unitInterval}
    (hφ : IsStrictlyAdmissible φ) {A₁ A₂ B : ALAState}
    (hθ : A₁.theta < A₂.theta) (hσ : A₁.sigma = A₂.sigma) (hγ : A₁.gamma < A₂.gamma)
    (hBθ : A₂.theta ≤ B.theta) (hBσ : A₁.sigma ≤ B.sigma) (hBγ : A₂.gamma ≤ B.gamma) :
    A₁ ⊓ B = ⟨A₁.theta, A₁.sigma, B.gamma⟩ ∧
      A₂ ⊓ B = ⟨A₂.theta, A₁.sigma, B.gamma⟩ ∧
      A₁ ⊓ B < A₂ ⊓ B ∧
      φ (A₁ ⊓ B) < φ (A₂ ⊓ B) := by
  have h1 : A₁ ⊓ B = ⟨A₁.theta, A₁.sigma, B.gamma⟩ := by
    rw [ala_inf_eq, min_eq_left (hθ.le.trans hBθ), min_eq_left hBσ, max_eq_right (hγ.le.trans hBγ)]
  have h2 : A₂ ⊓ B = ⟨A₂.theta, A₁.sigma, B.gamma⟩ := by
    rw [ala_inf_eq, min_eq_left hBθ, ← hσ, min_eq_left hBσ, max_eq_right hBγ]
  have hlt : A₁ ⊓ B < A₂ ⊓ B := by
    rw [h1, h2, ala_lt_iff_coords]
    exact ⟨⟨hθ.le, le_rfl, le_rfl⟩, Or.inl hθ⟩
  exact ⟨h1, h2, hlt, hφ.2 hlt⟩

/-- **Operational fracturing under cognitive meet**: for every strictly admissible scalar
projection $\phi \in \Phi_{\mathrm{adm}}$, there exist distinct states $A_1, A_2$ and a probe
state $B$ such that $\phi(A_1) = \phi(A_2)$ yet $\phi(A_1 \wedge_{\mathcal{A}} B) \ne
\phi(A_2 \wedge_{\mathcal{A}} B)$. -/
theorem operational_fracturing_inf {φ : ALAState → unitInterval}
    (hφ : IsStrictlyAdmissible φ) :
    ∃ A₁ A₂ B : ALAState, A₁ ≠ A₂ ∧ φ A₁ = φ A₂ ∧ φ (A₁ ⊓ B) ≠ φ (A₂ ⊓ B) := by
  obtain ⟨A₁, A₂, hθ, hσ, hγ, hφeq⟩ := exists_compensatory_pair_ordered hφ
  let B : ALAState := ⟨1, 1, 1⟩
  have hprobe := operational_fracturing_inf_of_probe hφ hθ hσ hγ
    unitInterval.le_one' unitInterval.le_one' unitInterval.le_one' (B := B)
  exact ⟨A₁, A₂, B, fun h ↦ hθ.ne (congrArg TypedALAState.theta h), hφeq, hprobe.2.2.2.ne⟩

/-! ### ALA Non-Collapse Theorem and Failure of Lattice Congruence -/

/-- **ALA Non-Collapse Theorem**: for every strictly admissible scalar projection
$\phi \in \Phi_{\mathrm{adm}}$, there exist distinct states $A_1, A_2 \in \mathcal{A}$, a probe
state $B \in \mathcal{A}$, and a structure-preserving lattice operation
$\star \in \{\vee_{\mathcal{A}}, \wedge_{\mathcal{A}}\}$ such that $\phi(A_1) = \phi(A_2)$ yet
$\phi(A_1 \star B) \ne \phi(A_2 \star B)$. -/
theorem ala_non_collapse {φ : ALAState → unitInterval} (hφ : IsStrictlyAdmissible φ) :
    ∃ (A₁ A₂ B : ALAState) (op : ALAState → ALAState → ALAState),
      (op = (· ⊔ ·) ∨ op = (· ⊓ ·)) ∧
      A₁ ≠ A₂ ∧ φ A₁ = φ A₂ ∧ φ (op A₁ B) ≠ φ (op A₂ B) := by
  obtain ⟨A₁, A₂, B, hne, hφeq, hfrac⟩ := operational_fracturing_sup hφ
  exact ⟨A₁, A₂, B, (· ⊔ ·), Or.inl rfl, hne, hφeq, hfrac⟩

/-- A binary relation $r$ on $\mathcal{A}$ is a **lattice congruence** if it is an equivalence
relation compatible with both the cognitive join $\vee_{\mathcal{A}}$ and the cognitive meet
$\wedge_{\mathcal{A}}$. -/
def IsLatticeCongruence (r : ALAState → ALAState → Prop) : Prop :=
  Equivalence r ∧
    (∀ A₁ A₂ B, r A₁ A₂ → r (A₁ ⊔ B) (A₂ ⊔ B)) ∧
    (∀ A₁ A₂ B, r A₁ A₂ → r (A₁ ⊓ B) (A₂ ⊓ B))

/-- Unfolding characterization of `IsLatticeCongruence`. -/
@[simp]
lemma isLatticeCongruence_iff (r : ALAState → ALAState → Prop) :
    IsLatticeCongruence r ↔
      Equivalence r ∧
        (∀ A₁ A₂ B, r A₁ A₂ → r (A₁ ⊔ B) (A₂ ⊔ B)) ∧
        (∀ A₁ A₂ B, r A₁ A₂ → r (A₁ ⊓ B) (A₂ ⊓ B)) :=
  Iff.rfl

/-- By commutativity and transitivity, any lattice congruence preserves cognitive join in both
arguments simultaneously. -/
lemma IsLatticeCongruence.sup_congr {r : ALAState → ALAState → Prop}
    (hr : IsLatticeCongruence r) {A₁ A₂ B₁ B₂ : ALAState}
    (hA : r A₁ A₂) (hB : r B₁ B₂) :
    r (A₁ ⊔ B₁) (A₂ ⊔ B₂) := by
  have h1 : r (A₁ ⊔ B₁) (A₂ ⊔ B₁) := hr.2.1 A₁ A₂ B₁ hA
  have h2 : r (B₁ ⊔ A₂) (B₂ ⊔ A₂) := hr.2.1 B₁ B₂ A₂ hB
  rw [sup_comm B₁ A₂, sup_comm B₂ A₂] at h2
  exact hr.1.trans h1 h2

/-- By commutativity and transitivity, any lattice congruence preserves cognitive meet in both
arguments simultaneously. -/
lemma IsLatticeCongruence.inf_congr {r : ALAState → ALAState → Prop}
    (hr : IsLatticeCongruence r) {A₁ A₂ B₁ B₂ : ALAState}
    (hA : r A₁ A₂) (hB : r B₁ B₂) :
    r (A₁ ⊓ B₁) (A₂ ⊓ B₂) := by
  have h1 : r (A₁ ⊓ B₁) (A₂ ⊓ B₁) := hr.2.2 A₁ A₂ B₁ hA
  have h2 : r (B₁ ⊓ A₂) (B₂ ⊓ A₂) := hr.2.2 B₁ B₂ A₂ hB
  rw [inf_comm B₁ A₂, inf_comm B₂ A₂] at h2
  exact hr.1.trans h1 h2

/-- Projection-induced equivalence $\sim_\phi$ fails to be compatible with the cognitive join
$\vee_{\mathcal{A}}$ for every strictly admissible scalar projection
$\phi \in \Phi_{\mathrm{adm}}$. -/
theorem not_sup_congruence_projEquiv {φ : ALAState → unitInterval}
    (hφ : IsStrictlyAdmissible φ) :
    ¬ ∀ A₁ A₂ B : ALAState, ProjEquiv φ A₁ A₂ → ProjEquiv φ (A₁ ⊔ B) (A₂ ⊔ B) := by
  intro hcong
  obtain ⟨A₁, A₂, B, _, hφeq, hfrac⟩ := operational_fracturing_sup hφ
  exact hfrac (hcong A₁ A₂ B hφeq)

/-- Projection-induced equivalence $\sim_\phi$ fails to be compatible with the cognitive meet
$\wedge_{\mathcal{A}}$ for every strictly admissible scalar projection
$\phi \in \Phi_{\mathrm{adm}}$. -/
theorem not_inf_congruence_projEquiv {φ : ALAState → unitInterval}
    (hφ : IsStrictlyAdmissible φ) :
    ¬ ∀ A₁ A₂ B : ALAState, ProjEquiv φ A₁ A₂ → ProjEquiv φ (A₁ ⊓ B) (A₂ ⊓ B) := by
  intro hcong
  obtain ⟨A₁, A₂, B, _, hφeq, hfrac⟩ := operational_fracturing_inf hφ
  exact hfrac (hcong A₁ A₂ B hφeq)

/-- **Non-collapse as failure of congruence**: for every strictly admissible scalar projection
$\phi \in \Phi_{\mathrm{adm}}$, the projection-induced equivalence $\sim_\phi$ is not a lattice
congruence on $(\mathcal{A}, \vee_{\mathcal{A}}, \wedge_{\mathcal{A}})$. -/
theorem not_isLatticeCongruence_projEquiv {φ : ALAState → unitInterval}
    (hφ : IsStrictlyAdmissible φ) :
    ¬ IsLatticeCongruence (ProjEquiv φ) :=
  fun h ↦ not_sup_congruence_projEquiv hφ h.2.1

/-- Concrete non-collapse mechanism under the balanced projection $\phi_{\mathrm{bal}}$:
$A_1 = (0.50, 0.60, 0.30)$ and $A_2 = (0.80, 0.60, 0.60)$ share the scalar report
$\phi_{\mathrm{bal}}(A_1) = \phi_{\mathrm{bal}}(A_2) = 3/5$, yet joining both with the probe
state $B = (0.40, 0.50, 0.10)$ yields $A_1 \vee_{\mathcal{A}} B = (0.50, 0.60, 0.10)$ and
$A_2 \vee_{\mathcal{A}} B = (0.80, 0.60, 0.10)$, separating their balanced projections to $2/3$
and $23/30$. -/
theorem non_collapse_visual_example :
    let A₁ : ALAState :=
      ⟨⟨1 / 2, by norm_num, by norm_num⟩,
       ⟨3 / 5, by norm_num, by norm_num⟩,
       ⟨3 / 10, by norm_num, by norm_num⟩⟩
    let A₂ : ALAState :=
      ⟨⟨4 / 5, by norm_num, by norm_num⟩,
       ⟨3 / 5, by norm_num, by norm_num⟩,
       ⟨3 / 5, by norm_num, by norm_num⟩⟩
    let B : ALAState :=
      ⟨⟨2 / 5, by norm_num, by norm_num⟩,
       ⟨1 / 2, by norm_num, by norm_num⟩,
       ⟨1 / 10, by norm_num, by norm_num⟩⟩
    A₁ ≠ A₂ ∧
      (balancedProj A₁ : ℝ) = 3 / 5 ∧
      (balancedProj A₂ : ℝ) = 3 / 5 ∧
      balancedProj A₁ = balancedProj A₂ ∧
      A₁ ⊔ B =
        ⟨⟨1 / 2, by norm_num, by norm_num⟩,
         ⟨3 / 5, by norm_num, by norm_num⟩,
         ⟨1 / 10, by norm_num, by norm_num⟩⟩ ∧
      A₂ ⊔ B =
        ⟨⟨4 / 5, by norm_num, by norm_num⟩,
         ⟨3 / 5, by norm_num, by norm_num⟩,
         ⟨1 / 10, by norm_num, by norm_num⟩⟩ ∧
      (balancedProj (A₁ ⊔ B) : ℝ) = 2 / 3 ∧
      (balancedProj (A₂ ⊔ B) : ℝ) = 23 / 30 ∧
      balancedProj (A₁ ⊔ B) ≠ balancedProj (A₂ ⊔ B) := by
  intro A₁ A₂ B
  have hne : A₁ ≠ A₂ := by
    intro h
    have hθ : (1 / 2 : ℝ) = 4 / 5 := congrArg (fun s : ALAState ↦ (s.theta : ℝ)) h
    norm_num at hθ
  have hφ₁ : (balancedProj A₁ : ℝ) = 3 / 5 := by
    rw [coe_balancedProj]
    change ((1 / 2 : ℝ) + 3 / 5 + (1 - 3 / 10)) / 3 = 3 / 5
    norm_num
  have hφ₂ : (balancedProj A₂ : ℝ) = 3 / 5 := by
    rw [coe_balancedProj]
    change ((4 / 5 : ℝ) + 3 / 5 + (1 - 3 / 5)) / 3 = 3 / 5
    norm_num
  have hφeq : balancedProj A₁ = balancedProj A₂ :=
    Subtype.ext (hφ₁.trans hφ₂.symm)
  have hsup₁ :
      A₁ ⊔ B =
        ⟨⟨1 / 2, by norm_num, by norm_num⟩,
         ⟨3 / 5, by norm_num, by norm_num⟩,
         ⟨1 / 10, by norm_num, by norm_num⟩⟩ := by
    ext
    · change max (1 / 2 : ℝ) (2 / 5) = 1 / 2; norm_num
    · change max (3 / 5 : ℝ) (1 / 2) = 3 / 5; norm_num
    · change min (3 / 10 : ℝ) (1 / 10) = 1 / 10; norm_num
  have hsup₂ :
      A₂ ⊔ B =
        ⟨⟨4 / 5, by norm_num, by norm_num⟩,
         ⟨3 / 5, by norm_num, by norm_num⟩,
         ⟨1 / 10, by norm_num, by norm_num⟩⟩ := by
    ext
    · change max (4 / 5 : ℝ) (2 / 5) = 4 / 5; norm_num
    · change max (3 / 5 : ℝ) (1 / 2) = 3 / 5; norm_num
    · change min (3 / 5 : ℝ) (1 / 10) = 1 / 10; norm_num
  have hφsup₁ : (balancedProj (A₁ ⊔ B) : ℝ) = 2 / 3 := by
    rw [hsup₁, coe_balancedProj]
    change ((1 / 2 : ℝ) + 3 / 5 + (1 - 1 / 10)) / 3 = 2 / 3
    norm_num
  have hφsup₂ : (balancedProj (A₂ ⊔ B) : ℝ) = 23 / 30 := by
    rw [hsup₂, coe_balancedProj]
    change ((4 / 5 : ℝ) + 3 / 5 + (1 - 1 / 10)) / 3 = 23 / 30
    norm_num
  have hφsup_ne : balancedProj (A₁ ⊔ B) ≠ balancedProj (A₂ ⊔ B) := by
    intro h
    have hval : (2 / 3 : ℝ) = 23 / 30 := by
      rw [← hφsup₁, ← hφsup₂, h]
    norm_num at hval
  exact ⟨hne, hφ₁, hφ₂, hφeq, hsup₁, hsup₂, hφsup₁, hφsup₂, hφsup_ne⟩

end Papers.arxiv_2608_15093
