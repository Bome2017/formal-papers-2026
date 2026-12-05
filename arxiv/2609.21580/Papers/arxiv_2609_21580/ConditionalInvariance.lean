module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Silano, Martin Saska, "Tilt as a
   Certified Resource: Preserving Motor Wrench-Rate Authority on Articulated Multirotors",
   arXiv:2609.21580 (v1), https://arxiv.org/abs/2609.21580v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2609_21580.PhysicalCommandQP

import PaperLib.Analysis.ODE.LyapunovComparison

/-!
# Conditional Forward Invariance and Worst-Direction Wrench-Rate Authority

Canonical UPC-QP feedback selection, closed-loop Picard--Lindelöf existence and uniqueness,
forward invariance of the mechanical tilt box $[\underline{\alpha}, \overline{\alpha}]^n$,
exponential comparison $h(x(t)) \ge h(x(0)) e^{-\chi t}$ and conditional forward invariance on
$[0, T]$, and worst-direction motor wrench-rate authority $\eta(v,\alpha)$ for actively
articulated multirotors following Silano and Saska (`arXiv:2609.21580v1`), formalized in Lean
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_21580.ArticulatedMultirotor.barrierFeasibleSetOf`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.upcqpSolutionOf`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.upcqpSolutionOf_spec`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.upcqpSolution`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.closedLoopField`: state-indexed feasible set,
  canonical UPC-QP command selection map, and autonomous closed-loop vector field.
- `Papers.arxiv_2609_21580.ArticulatedMultirotor.locallyLipschitzOn_closedLoopField`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.closedLoop_local_existence`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.closedLoop_unique_on_Icc`: local Lipschitz
  regularity, local Picard--Lindelöf existence, and uniqueness on $[0, T]$ of closed-loop
  trajectories.
- `Papers.arxiv_2609_21580.ArticulatedMultirotor.servo_tilt_box_forward_invariant`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.conditional_forward_invariance`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.conditional_forward_invariance_unique`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.conditional_forward_invariance_barrier`:
  forward invariance of $[\underline{\alpha}, \overline{\alpha}]^n$, exponential comparison
  $h(x(t)) \ge h(x(0)) e^{-\chi t}$, and conditional forward invariance on $[0, T]$.
- `Papers.arxiv_2609_21580.ArticulatedMultirotor.directionalAuthority`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.worstDirectionAuthority`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.directionalAuthority_eq_sum`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.sqrt_coMetric_le_directionalAuthority`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.worstDirectionAuthority_pos_iff_coMetric_posDef`:
  directional support function of $J_v \mathcal{B}_{\bar{a}}$, its $\ell^1$ closed form,
  ellipsoidal lower bound, and worst-direction wrench-rate authority $\eta(v,\alpha)$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.21580v1`):

- `\label{thm:invariance}`: closed-loop local existence and uniqueness from a locally Lipschitz
  UPC-QP solution map, mechanical tilt-interval forward invariance, exponential comparison
  $h(x(t)) \ge h(x(0)) e^{-\chi t}$, and conditional forward invariance on $[0, T]$.
- `\label{sec:disc}`, `\label{eq:eta}`: worst-direction motor wrench-rate authority
  $\eta(v,\alpha) = \min_{\|y\|=1} \max_{\dot{w} \in J_v \mathcal{B}_{\bar{a}}} y^{\!\top}\dot{w}$,
  its $\ell^1$ directional evaluation, ellipsoidal lower bound $\sqrt{y^{\!\top} D(v,\alpha) y}$,
  and non-degeneracy equivalence $\eta(v,\alpha) > 0 \leftrightarrow D(v,\alpha) \succ 0$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21580

open scoped Matrix NNReal Topology

namespace ArticulatedMultirotor

variable {m n : ℕ}

section Helpers

private lemma abs_phi_sub_le (r₁ r₂ : ℝ) : |phi r₁ - phi r₂| ≤ (|r₁| + |r₂|) * |r₁ - r₂| := by
  rcases le_total 0 r₁ with h₁ | h₁ <;> rcases le_total 0 r₂ with h₂ | h₂
  · rw [phi_of_nonneg h₁, phi_of_nonneg h₂, abs_of_nonneg h₁, abs_of_nonneg h₂,
      show r₁ ^ 2 - r₂ ^ 2 = (r₁ + r₂) * (r₁ - r₂) by ring, abs_mul,
      abs_of_nonneg (add_nonneg h₁ h₂)]
  · rw [phi_of_nonneg h₁, phi_of_nonpos h₂, sub_neg_eq_add,
      abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)), abs_of_nonneg h₁, abs_of_nonpos h₂,
      abs_of_nonneg (by linarith)]
    nlinarith
  · rw [phi_of_nonpos h₁, phi_of_nonneg h₂, show -(r₁ ^ 2) - r₂ ^ 2 = -(r₁ ^ 2 + r₂ ^ 2) by ring,
      abs_neg, abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)), abs_of_nonpos h₁,
      abs_of_nonneg h₂, abs_of_nonpos (by linarith)]
    nlinarith
  · rw [phi_of_nonpos h₁, phi_of_nonpos h₂, abs_of_nonpos h₁, abs_of_nonpos h₂]
    rw [show -(r₁ ^ 2) - -(r₂ ^ 2) = ((-r₁) + (-r₂)) * (r₁ - r₂) by ring, abs_mul,
      abs_of_nonneg (by linarith)]

private lemma continuous_sum_univ {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {f : ι → X → ℝ} (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  have h : ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      have hstep : Continuous (fun x ↦ f a x + ∑ i ∈ s, f i x) := (hf a).add ih
      simpa only [Finset.sum_insert ha] using hstep
  exact h Finset.univ

private lemma continuousOn_sum_univ {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {S : Set X} {f : ι → X → ℝ} (hf : ∀ i, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i : ι, f i x) S := by
  classical
  have h : ∀ s : Finset ι, ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | insert a s ha ih =>
      have hstep : ContinuousOn (fun x ↦ f a x + ∑ i ∈ s, f i x) S := (hf a).add ih
      simpa only [Finset.sum_insert ha] using hstep
  exact h Finset.univ

end Helpers

section ConditionalForwardInvariance

/-- State-indexed feasible set of the Unified Physical-Command QP for barrier $h$ and gain
$\chi$. -/
noncomputable def barrierFeasibleSetOf (V : ArticulatedMultirotor m n)
    (h : (Fin n → ℝ) × (Fin n → ℝ) → ℝ) (chi : ℝ) (x : (Fin n → ℝ) × (Fin n → ℝ)) :
    Set (Fin n ⊕ Fin n → ℝ) :=
  V.upcqpFeasibleSet x.2 (V.cbfRowVec (gradVOf h x) (gradAlphaOf h x)) chi (h x)
    (V.barrierDriftOf x.1 x.2 (gradVOf h x) (gradAlphaOf h x))

/-- Defining equation for `barrierFeasibleSetOf`. -/
theorem barrierFeasibleSetOf_def (V : ArticulatedMultirotor m n)
    (h : (Fin n → ℝ) × (Fin n → ℝ) → ℝ) (chi : ℝ) (x : (Fin n → ℝ) × (Fin n → ℝ)) :
    V.barrierFeasibleSetOf h chi x =
      V.upcqpFeasibleSet x.2 (V.cbfRowVec (gradVOf h x) (gradAlphaOf h x)) chi (h x)
        (V.barrierDriftOf x.1 x.2 (gradVOf h x) (gradAlphaOf h x)) := (rfl)

/-- Canonical UPC-QP physical-command map $x \mapsto u^\star(x)$ returning the unique minimizer on
`barrierFeasibleSetOf` whenever $W \succ 0$, $R \succ 0$, and the feasible set is nonempty, and
`trimCommand` otherwise. -/
noncomputable def upcqpSolutionOf (V : ArticulatedMultirotor m n) (W : Matrix (Fin m) (Fin m) ℝ)
    (R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (h : (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (chi : ℝ) (wDotTar : (Fin n → ℝ) × (Fin n → ℝ) → Fin m → ℝ)
    (x : (Fin n → ℝ) × (Fin n → ℝ)) : Fin n ⊕ Fin n → ℝ :=
  @dite _ (W.PosDef ∧ R.PosDef ∧ (V.barrierFeasibleSetOf h chi x).Nonempty)
    (Classical.propDecidable _)
    (fun hok ↦
      (V.existsUnique_upcqp_minimizer hok.1 hok.2.1 x.1 x.2 (wDotTar x)
        (V.cbfRowVec (gradVOf h x) (gradAlphaOf h x)) chi (h x)
        (V.barrierDriftOf x.1 x.2 (gradVOf h x) (gradAlphaOf h x))
        (by have hne := hok.2.2; rwa [barrierFeasibleSetOf_def] at hne)).choose)
    (fun _ ↦ V.trimCommand x.1 x.2)

/-- Defining equation for `upcqpSolutionOf`. -/
theorem upcqpSolutionOf_def (V : ArticulatedMultirotor m n) (W : Matrix (Fin m) (Fin m) ℝ)
    (R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (h : (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (chi : ℝ) (wDotTar : (Fin n → ℝ) × (Fin n → ℝ) → Fin m → ℝ)
    (x : (Fin n → ℝ) × (Fin n → ℝ)) :
    V.upcqpSolutionOf W R h chi wDotTar x =
      @dite _ (W.PosDef ∧ R.PosDef ∧ (V.barrierFeasibleSetOf h chi x).Nonempty)
        (Classical.propDecidable _)
        (fun hok ↦
          (V.existsUnique_upcqp_minimizer hok.1 hok.2.1 x.1 x.2 (wDotTar x)
            (V.cbfRowVec (gradVOf h x) (gradAlphaOf h x)) chi (h x)
            (V.barrierDriftOf x.1 x.2 (gradVOf h x) (gradAlphaOf h x))
            (by have hne := hok.2.2; rwa [barrierFeasibleSetOf_def] at hne)).choose)
        (fun _ ↦ V.trimCommand x.1 x.2) := (rfl)

/-- Feasibility and optimality specification of `upcqpSolutionOf`. -/
theorem upcqpSolutionOf_spec (V : ArticulatedMultirotor m n)
    {W : Matrix (Fin m) (Fin m) ℝ} {R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hW : W.PosDef) (hR : R.PosDef) (h : (Fin n → ℝ) × (Fin n → ℝ) → ℝ) (chi : ℝ)
    (wDotTar : (Fin n → ℝ) × (Fin n → ℝ) → Fin m → ℝ) {x : (Fin n → ℝ) × (Fin n → ℝ)}
    (hfeas : (V.barrierFeasibleSetOf h chi x).Nonempty) :
    V.upcqpSolutionOf W R h chi wDotTar x ∈ V.barrierFeasibleSetOf h chi x ∧
      IsMinOn (V.upcqpObjective W R x.1 x.2 (wDotTar x)) (V.barrierFeasibleSetOf h chi x)
        (V.upcqpSolutionOf W R h chi wDotTar x) := by
  have hok : W.PosDef ∧ R.PosDef ∧ (V.barrierFeasibleSetOf h chi x).Nonempty := ⟨hW, hR, hfeas⟩
  have hsol : V.upcqpSolutionOf W R h chi wDotTar x =
      (V.existsUnique_upcqp_minimizer hok.1 hok.2.1 x.1 x.2 (wDotTar x)
        (V.cbfRowVec (gradVOf h x) (gradAlphaOf h x)) chi (h x)
        (V.barrierDriftOf x.1 x.2 (gradVOf h x) (gradAlphaOf h x))
        (by rwa [barrierFeasibleSetOf_def] at hfeas)).choose := by
    rw [upcqpSolutionOf_def]
    cases Classical.propDecidable (W.PosDef ∧ R.PosDef ∧ (V.barrierFeasibleSetOf h chi x).Nonempty)
      with
    | isTrue _ => rfl
    | isFalse hnot => exact absurd hok hnot
  rw [hsol]
  have hspec := (V.existsUnique_upcqp_minimizer hok.1 hok.2.1 x.1 x.2 (wDotTar x)
    (V.cbfRowVec (gradVOf h x) (gradAlphaOf h x)) chi (h x)
    (V.barrierDriftOf x.1 x.2 (gradVOf h x) (gradAlphaOf h x))
    (by rwa [barrierFeasibleSetOf_def] at hfeas)).choose_spec.1
  have hset : V.upcqpFeasibleSet x.2 (V.cbfRowVec (gradVOf h x) (gradAlphaOf h x)) chi (h x)
      (V.barrierDriftOf x.1 x.2 (gradVOf h x) (gradAlphaOf h x)) =
      V.barrierFeasibleSetOf h chi x := (V.barrierFeasibleSetOf_def h chi x).symm
  exact ⟨(Set.ext_iff.mp hset _).mp hspec.1,
    fun y hy ↦ hspec.2 ((Set.ext_iff.mp hset y).mpr hy)⟩

/-- Canonical UPC-QP solution map specialized to `V.barrier lmin` and `V.targetWrenchRate`. -/
noncomputable def upcqpSolution (V : ArticulatedMultirotor m n) (W : Matrix (Fin m) (Fin m) ℝ)
    (R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (kw lmin chi : ℝ) (wDes : Fin m → ℝ)
    (x : (Fin n → ℝ) × (Fin n → ℝ)) : Fin n ⊕ Fin n → ℝ :=
  V.upcqpSolutionOf W R (fun z ↦ V.barrier lmin z.1 z.2) chi
    (fun z ↦ V.targetWrenchRate kw wDes z.1 z.2) x

/-- Defining equation for `upcqpSolution`. -/
theorem upcqpSolution_def (V : ArticulatedMultirotor m n) (W : Matrix (Fin m) (Fin m) ℝ)
    (R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (kw lmin chi : ℝ) (wDes : Fin m → ℝ)
    (x : (Fin n → ℝ) × (Fin n → ℝ)) :
    V.upcqpSolution W R kw lmin chi wDes x =
      V.upcqpSolutionOf W R (fun z ↦ V.barrier lmin z.1 z.2) chi
        (fun z ↦ V.targetWrenchRate kw wDes z.1 z.2) x := (rfl)

/-- Autonomous closed-loop vector field $z \mapsto f_{\mathrm{plant}}(z, u^\star(z))$. -/
noncomputable def closedLoopField (V : ArticulatedMultirotor m n)
    (uStar : (Fin n → ℝ) × (Fin n → ℝ) → Fin n ⊕ Fin n → ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) : (Fin n → ℝ) × (Fin n → ℝ) :=
  V.plantField z (uStar z)

/-- Defining equation for `closedLoopField`. -/
theorem closedLoopField_def (V : ArticulatedMultirotor m n)
    (uStar : (Fin n → ℝ) × (Fin n → ℝ) → Fin n ⊕ Fin n → ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) :
    V.closedLoopField uStar z = V.plantField z (uStar z) := (rfl)

@[simp, grind =]
theorem closedLoopField_apply (V : ArticulatedMultirotor m n)
    (uStar : (Fin n → ℝ) × (Fin n → ℝ) → Fin n ⊕ Fin n → ℝ)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) :
    V.closedLoopField uStar z = V.plantField z (uStar z) := (rfl)

/-- Whenever $z \mapsto u^\star(z)$ is locally Lipschitz on $\Omega$, `V.closedLoopField uStar` is
locally Lipschitz on $\Omega$. -/
theorem locallyLipschitzOn_closedLoopField (V : ArticulatedMultirotor m n)
    {Ω : Set ((Fin n → ℝ) × (Fin n → ℝ))}
    {uStar : (Fin n → ℝ) × (Fin n → ℝ) → Fin n ⊕ Fin n → ℝ}
    (huStar : LocallyLipschitzOn Ω uStar) :
    LocallyLipschitzOn Ω (V.closedLoopField uStar) := by
  intro z₀ hz₀
  obtain ⟨Ku, t, ht_mem, hlip_u⟩ := huStar hz₀
  let s := t ∩ Metric.ball z₀ 1
  have hs_mem : s ∈ nhdsWithin z₀ Ω :=
    Filter.inter_mem ht_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ zero_lt_one))
  let Mjm : ℝ := ∑ i : Fin n, |(V.jm i)⁻¹|
  let Mdrag : ℝ := ∑ i : Fin n, |V.drag i|
  have hMjm_nn : 0 ≤ Mjm := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hMdrag_nn : 0 ≤ Mdrag := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  let C : ℝ := Mjm * ((Ku : ℝ) + Mdrag * (2 * (‖z₀‖ + 1))) + |(V.tauS)⁻¹| * ((Ku : ℝ) + 1)
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨⟨C, hC_nn⟩, s, hs_mem, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hdu : dist (uStar x) (uStar y) ≤ (Ku : ℝ) * dist x y := hlip_u.dist_le_mul x hx.1 y hy.1
  have hx_bd : ∀ i : Fin n, |x.1 i| ≤ ‖z₀‖ + 1 := fun i ↦ by
    have h1 : |x.1 i| ≤ ‖x.1‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x.1 i
    have h2 : ‖x‖ ≤ ‖x - z₀‖ + ‖z₀‖ := norm_le_norm_sub_add x z₀
    have h3 : ‖x - z₀‖ < 1 := by simpa [dist_eq_norm] using hx.2
    have hfst_le : ‖x.1‖ ≤ ‖x‖ := by rw [Prod.norm_def]; exact le_max_left _ _
    exact h1.trans (hfst_le.trans (by linarith))
  have hy_bd : ∀ i : Fin n, |y.1 i| ≤ ‖z₀‖ + 1 := fun i ↦ by
    have h1 : |y.1 i| ≤ ‖y.1‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y.1 i
    have h2 : ‖y‖ ≤ ‖y - z₀‖ + ‖z₀‖ := norm_le_norm_sub_add y z₀
    have h3 : ‖y - z₀‖ < 1 := by simpa [dist_eq_norm] using hy.2
    have hfst_le : ‖y.1‖ ≤ ‖y‖ := by rw [Prod.norm_def]; exact le_max_left _ _
    exact h1.trans (hfst_le.trans (by linarith))
  have hfst : dist (V.closedLoopField uStar x).1 (V.closedLoopField uStar y).1 ≤
      Mjm * ((Ku : ℝ) + Mdrag * (2 * (‖z₀‖ + 1))) * dist x y := by
    rw [dist_pi_le_iff (by positivity)]
    intro i
    rw [Real.dist_eq, closedLoopField_apply, closedLoopField_apply, plantField_fst, plantField_fst,
      motorAccel_def, motorAccel_def, Function.comp_apply, Function.comp_apply,
      show (uStar x (Sum.inl i) - V.drag i * phi (x.1 i)) / V.jm i -
          (uStar y (Sum.inl i) - V.drag i * phi (y.1 i)) / V.jm i =
        (V.jm i)⁻¹ * ((uStar x (Sum.inl i) - uStar y (Sum.inl i)) -
          V.drag i * (phi (x.1 i) - phi (y.1 i))) by ring, abs_mul]
    have hui : |uStar x (Sum.inl i) - uStar y (Sum.inl i)| ≤ (Ku : ℝ) * dist x y := by
      have h0 : |uStar x (Sum.inl i) - uStar y (Sum.inl i)| ≤ dist (uStar x) (uStar y) := by
        simpa [Real.dist_eq] using dist_le_pi_dist (uStar x) (uStar y) (Sum.inl i)
      exact h0.trans hdu
    have hxi : |x.1 i - y.1 i| ≤ dist x y := by
      have h0 : |x.1 i - y.1 i| ≤ dist x.1 y.1 := by
        simpa [Real.dist_eq] using dist_le_pi_dist x.1 y.1 i
      exact h0.trans (le_max_left _ _)
    have hphi : |phi (x.1 i) - phi (y.1 i)| ≤ (2 * (‖z₀‖ + 1)) * dist x y :=
      (abs_phi_sub_le _ _).trans (mul_le_mul (by linarith [hx_bd i, hy_bd i]) hxi
        (abs_nonneg _) (by positivity))
    have hdrag_i : |V.drag i| ≤ Mdrag :=
      Finset.single_le_sum (f := fun j ↦ |V.drag j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    have hjm_i : |(V.jm i)⁻¹| ≤ Mjm :=
      Finset.single_le_sum (f := fun j ↦ |(V.jm j)⁻¹|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    have hsub : |(uStar x (Sum.inl i) - uStar y (Sum.inl i)) -
        V.drag i * (phi (x.1 i) - phi (y.1 i))| ≤
        ((Ku : ℝ) + Mdrag * (2 * (‖z₀‖ + 1))) * dist x y := by
      calc
        |(uStar x (Sum.inl i) - uStar y (Sum.inl i)) - V.drag i * (phi (x.1 i) - phi (y.1 i))| ≤
            |uStar x (Sum.inl i) - uStar y (Sum.inl i)| +
              |V.drag i| * |phi (x.1 i) - phi (y.1 i)| := by
          rw [← abs_mul]; exact abs_sub _ _
        _ ≤ (Ku : ℝ) * dist x y + Mdrag * ((2 * (‖z₀‖ + 1)) * dist x y) :=
          add_le_add hui (mul_le_mul hdrag_i hphi (abs_nonneg _) hMdrag_nn)
        _ = ((Ku : ℝ) + Mdrag * (2 * (‖z₀‖ + 1))) * dist x y := by ring
    exact (mul_le_mul hjm_i hsub (abs_nonneg _) hMjm_nn).trans_eq (by ring)
  have hsnd : dist (V.closedLoopField uStar x).2 (V.closedLoopField uStar y).2 ≤
      |(V.tauS)⁻¹| * ((Ku : ℝ) + 1) * dist x y := by
    rw [dist_pi_le_iff (by positivity)]
    intro i
    rw [Real.dist_eq, closedLoopField_apply, closedLoopField_apply, plantField_snd, plantField_snd,
      servoRate_def, servoRate_def, Function.comp_apply, Function.comp_apply,
      show (uStar x (Sum.inr i) - x.2 i) / V.tauS - (uStar y (Sum.inr i) - y.2 i) / V.tauS =
        (V.tauS)⁻¹ * ((uStar x (Sum.inr i) - uStar y (Sum.inr i)) - (x.2 i - y.2 i)) by ring,
      abs_mul]
    have hui : |uStar x (Sum.inr i) - uStar y (Sum.inr i)| ≤ (Ku : ℝ) * dist x y := by
      have h0 : |uStar x (Sum.inr i) - uStar y (Sum.inr i)| ≤ dist (uStar x) (uStar y) := by
        simpa [Real.dist_eq] using dist_le_pi_dist (uStar x) (uStar y) (Sum.inr i)
      exact h0.trans hdu
    have hai : |x.2 i - y.2 i| ≤ dist x y := by
      have h0 : |x.2 i - y.2 i| ≤ dist x.2 y.2 := by
        simpa [Real.dist_eq] using dist_le_pi_dist x.2 y.2 i
      exact h0.trans (le_max_right _ _)
    have hsub : |(uStar x (Sum.inr i) - uStar y (Sum.inr i)) - (x.2 i - y.2 i)| ≤
        ((Ku : ℝ) + 1) * dist x y :=
      (abs_sub _ _).trans (by linarith)
    exact (mul_le_mul_of_nonneg_left hsub (abs_nonneg _)).trans_eq (by ring)
  have h1 : 0 ≤ Mjm * ((Ku : ℝ) + Mdrag * (2 * (‖z₀‖ + 1))) * dist x y := by positivity
  have h2 : 0 ≤ |(V.tauS)⁻¹| * ((Ku : ℝ) + 1) * dist x y := by positivity
  change max (dist (V.closedLoopField uStar x).1 (V.closedLoopField uStar y).1)
    (dist (V.closedLoopField uStar x).2 (V.closedLoopField uStar y).2) ≤ C * dist x y
  exact max_le (hfst.trans (by dsimp [C]; linarith)) (hsnd.trans (by dsimp [C]; linarith))

/-- Local Picard--Lindelöf existence of a closed-loop trajectory on an open domain $\Omega$ from a
locally Lipschitz command law $u^\star$. -/
theorem closedLoop_local_existence (V : ArticulatedMultirotor m n)
    {Ω : Set ((Fin n → ℝ) × (Fin n → ℝ))}
    {uStar : (Fin n → ℝ) × (Fin n → ℝ) → Fin n ⊕ Fin n → ℝ}
    {x₀ : (Fin n → ℝ) × (Fin n → ℝ)}
    (hΩ : IsOpen Ω) (huStar : LocallyLipschitzOn Ω uStar) (hx₀ : x₀ ∈ Ω) :
    ∃ δ > (0 : ℝ), ∃ x : ℝ → (Fin n → ℝ) × (Fin n → ℝ),
      ODE.IsLocalForwardODESol (V.closedLoopField uStar) Ω x₀ δ x :=
  ODE.exists_localForwardODESol hΩ (V.locallyLipschitzOn_closedLoopField huStar) hx₀

/-- Uniqueness on $[0, T]$ of closed-loop trajectories driven by a locally Lipschitz command law
$u^\star$. -/
theorem closedLoop_unique_on_Icc (V : ArticulatedMultirotor m n)
    {Ω : Set ((Fin n → ℝ) × (Fin n → ℝ))}
    {uStar : (Fin n → ℝ) × (Fin n → ℝ) → Fin n ⊕ Fin n → ℝ}
    {x₀ : (Fin n → ℝ) × (Fin n → ℝ)} {T : ℝ} {x y : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (huStar : LocallyLipschitzOn Ω uStar)
    (hx : ODE.IsLocalForwardODESol (V.closedLoopField uStar) Ω x₀ T x)
    (hy : ODE.IsLocalForwardODESol (V.closedLoopField uStar) Ω x₀ T y) :
    Set.EqOn x y (Set.Icc 0 T) :=
  ODE.eqOn_Icc_of_locallyLipschitzOn (V.locallyLipschitzOn_closedLoopField huStar) hx hy

private lemma hasDerivWithinAt_snd_coord {Ω : Set ((Fin n → ℝ) × (Fin n → ℝ))}
    {vField : (Fin n → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) × (Fin n → ℝ)}
    {x₀ : (Fin n → ℝ) × (Fin n → ℝ)} {T : ℝ} {x : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hx : ODE.IsLocalForwardODESol vField Ω x₀ T x) (i : Fin n) {s : ℝ} (hs : s ∈ Set.Ico 0 T) :
    HasDerivWithinAt (fun t ↦ (x t).2 i) ((vField (x s)).2 i) (Set.Ici s) s :=
  ((ContinuousLinearMap.proj (R := ℝ) i).comp
    (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))).hasFDerivAt.comp_hasDerivWithinAt s
    (hx.hasDerivWithinAt_Ici hs)

/-- Forward invariance of the mechanical tilt box $[\underline{\alpha}, \overline{\alpha}]^n$ along
any closed-loop trajectory satisfying $\alpha_i(0) \in [\underline{\alpha}, \overline{\alpha}]$ and
$\rho_{\mathrm{CBF}}(x(t)) \ge 0$ on $[0, T]$. -/
theorem servo_tilt_box_forward_invariant {V : ArticulatedMultirotor m n}
    (hV : V.PositiveActuators) {Ω : Set ((Fin n → ℝ) × (Fin n → ℝ))}
    {h : (Fin n → ℝ) × (Fin n → ℝ) → ℝ} {chi : ℝ}
    {uStar : (Fin n → ℝ) × (Fin n → ℝ) → Fin n ⊕ Fin n → ℝ}
    {x₀ : (Fin n → ℝ) × (Fin n → ℝ)} {T : ℝ} {x : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hx : ODE.IsLocalForwardODESol (V.closedLoopField uStar) Ω x₀ T x)
    (hα₀ : ∀ i, x₀.2 i ∈ Set.Icc V.alphaMin V.alphaMax)
    (huStar : ∀ z ∈ Ω, (V.barrierFeasibleSetOf h chi z).Nonempty →
      uStar z ∈ V.barrierFeasibleSetOf h chi z)
    (hρ : ∀ t ∈ Set.Icc 0 T, 0 ≤ V.barrierFeasibilityMarginOf h chi (x t)) :
    (∀ t ∈ Set.Icc 0 T, ∀ i, (x t).2 i ∈ Set.Icc V.alphaMin V.alphaMax) ∧
      ∀ t ∈ Set.Icc 0 T, (V.commandBox (x t).2).Nonempty := by
  have hsub_invar : ∀ {t₁ : ℝ}, t₁ ∈ Set.Icc 0 T →
      (∀ s ∈ Set.Icc 0 t₁, uStar (x s) ∈ V.commandBox (x s).2) →
      ∀ s ∈ Set.Icc 0 t₁, ∀ i, (x s).2 i ∈ Set.Icc V.alphaMin V.alphaMax := by
    intro t₁ ht₁ hbox s hs i
    have hx_sub := hx.restrict_Icc ht₁.1 ht₁.2
    have hcont_i : ContinuousOn (fun r ↦ (x r).2 i) (Set.Icc 0 t₁) :=
      (((ContinuousLinearMap.proj (R := ℝ) i).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))).continuous).comp_continuousOn
        hx_sub.continuousOn
    have hderiv_i : ∀ r ∈ Set.Ico 0 t₁,
        HasDerivWithinAt (fun t ↦ (x t).2 i)
          (V.servoRate (x r).2 (uStar (x r) ∘ Sum.inr) i) (Set.Ici r) r := fun r hr ↦ by
      have hd := hasDerivWithinAt_snd_coord hx_sub i hr
      rwa [closedLoopField_apply, plantField_snd] at hd
    have hup := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
      (V := fun r ↦ (x r).2 i - V.alphaMax)
      (V' := fun r ↦ V.servoRate (x r).2 (uStar (x r) ∘ Sum.inr) i) (lam := (V.tauS)⁻¹)
      (hcont_i.sub continuousOn_const)
      (fun r hr ↦ (hderiv_i r hr).sub_const V.alphaMax)
      (fun r hr ↦ by
        have hbox_r := (V.mem_commandBox_iff _ _).mp (hbox r (Set.Ico_subset_Icc_self hr))
        have hcmd := (hbox_r.2 i).2.2
        rw [servoRate_def, Function.comp_apply, div_eq_mul_inv]
        have hmul := mul_le_mul_of_nonneg_right
          (show uStar (x r) (Sum.inr i) - (x r).2 i ≤ V.alphaMax - (x r).2 i by linarith)
          (inv_nonneg.mpr hV.tauS_pos.le)
        linarith [show (V.alphaMax - (x r).2 i) * (V.tauS)⁻¹ =
          -(V.tauS)⁻¹ * ((x r).2 i - V.alphaMax) by ring]) hs
    have hlo := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
      (V := fun r ↦ V.alphaMin - (x r).2 i)
      (V' := fun r ↦ -V.servoRate (x r).2 (uStar (x r) ∘ Sum.inr) i) (lam := (V.tauS)⁻¹)
      (continuousOn_const.sub hcont_i)
      (fun r hr ↦ (hderiv_i r hr).const_sub V.alphaMin)
      (fun r hr ↦ by
        have hbox_r := (V.mem_commandBox_iff _ _).mp (hbox r (Set.Ico_subset_Icc_self hr))
        have hcmd := (hbox_r.2 i).2.1
        rw [servoRate_def, Function.comp_apply, div_eq_mul_inv]
        have hmul := mul_le_mul_of_nonneg_right
          (show V.alphaMin - (x r).2 i ≤ uStar (x r) (Sum.inr i) - (x r).2 i by linarith)
          (inv_nonneg.mpr hV.tauS_pos.le)
        linarith [show -((V.alphaMin - (x r).2 i) * (V.tauS)⁻¹) =
          -(V.tauS)⁻¹ * (V.alphaMin - (x r).2 i) by ring]) hs
    have h0_hi : (x 0).2 i - V.alphaMax ≤ 0 := by rw [hx.apply_zero]; linarith [(hα₀ i).2]
    have h0_lo : V.alphaMin - (x 0).2 i ≤ 0 := by rw [hx.apply_zero]; linarith [(hα₀ i).1]
    have hexp_pos : 0 < Real.exp (-((V.tauS)⁻¹ * (s - 0))) := Real.exp_pos _
    exact ⟨by nlinarith, by nlinarith⟩
  have hall : ∀ t ∈ Set.Icc 0 T, ∀ i, (x t).2 i ∈ Set.Icc V.alphaMin V.alphaMax := by
    by_contra hnot; push Not at hnot
    obtain ⟨t_bad, ht_bad, i_bad, hi_bad⟩ := hnot
    let δ : ℝ := V.tauS * V.uBar
    have hδ_pos : 0 < δ := mul_pos hV.tauS_pos hV.uBar_pos
    let term : Fin n → ℝ → ℝ := fun i s ↦
      max 0 ((x s).2 i - V.alphaMax) + max 0 (V.alphaMin - (x s).2 i)
    let Φ : ℝ → ℝ := fun s ↦ ∑ i : Fin n, term i s
    have hmax0 : Continuous (fun y : ℝ ↦ max (0 : ℝ) y) := continuous_const.max continuous_id
    have hΦ_cont : ContinuousOn Φ (Set.Icc 0 t_bad) :=
      continuousOn_sum_univ fun i ↦ by
        have hc : ContinuousOn (fun s ↦ (x s).2 i) (Set.Icc 0 t_bad) :=
          (((ContinuousLinearMap.proj (R := ℝ) i).comp
            (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))).continuous).comp_continuousOn
            (hx.continuousOn.mono (Set.Icc_subset_Icc_right ht_bad.2))
        exact (hmax0.comp_continuousOn (hc.sub continuousOn_const)).add
          (hmax0.comp_continuousOn (continuousOn_const.sub hc))
    have hΦ_zero : Φ 0 = 0 := Finset.sum_eq_zero fun i _ ↦ by
      dsimp [term]; rw [hx.apply_zero]
      rw [max_eq_left (by linarith [(hα₀ i).2]), max_eq_left (by linarith [(hα₀ i).1]), add_zero]
    have hterm_bad : 0 < term i_bad t_bad := by
      dsimp [term]; rw [Set.mem_Icc, not_and_or] at hi_bad
      rcases hi_bad with hlt | hgt
      · have h1 : 0 < max (0 : ℝ) (V.alphaMin - (x t_bad).2 i_bad) :=
          lt_max_of_lt_right (by linarith)
        have h2 : 0 ≤ max (0 : ℝ) ((x t_bad).2 i_bad - V.alphaMax) := le_max_left _ _
        linarith
      · have h1 : 0 < max (0 : ℝ) ((x t_bad).2 i_bad - V.alphaMax) :=
          lt_max_of_lt_right (by linarith)
        have h2 : 0 ≤ max (0 : ℝ) (V.alphaMin - (x t_bad).2 i_bad) := le_max_left _ _
        linarith
    have hΦ_bad_pos : 0 < Φ t_bad := lt_of_lt_of_le hterm_bad <|
      Finset.single_le_sum (f := fun i ↦ term i t_bad)
        (fun i _ ↦ add_nonneg (le_max_left _ _) (le_max_left _ _)) (Finset.mem_univ i_bad)
    let c : ℝ := min (δ / 2) (Φ t_bad)
    have hc_pos : 0 < c := lt_min (half_pos hδ_pos) hΦ_bad_pos
    let Sbad : Set ℝ := {s ∈ Set.Icc 0 t_bad | c ≤ Φ s}
    let t₁ := sInf Sbad
    have ht₁_mem : t₁ ∈ Sbad :=
      (hΦ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
        ⟨t_bad, ⟨ht_bad.1, le_rfl⟩, min_le_right _ _⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
    have hΦ_le : ∀ s ∈ Set.Icc 0 t₁, Φ s ≤ δ := fun s hs ↦ by
      rcases hs.2.eq_or_lt with rfl | hslt
      · have ht₁_pos : 0 < t₁ :=
          lt_of_le_of_ne ht₁_mem.1.1 fun h0 ↦ by linarith [h0 ▸ ht₁_mem.2, hΦ_zero]
        have hne_bot : (nhdsWithin t₁ (Set.Ico 0 t₁)).NeBot := by
          rw [nhdsWithin_Ico_eq_nhdsLT ht₁_pos]; infer_instance
        have hlt_c : ∀ r ∈ Set.Ico 0 t₁, Φ r ≤ c := fun r hr ↦ by
          by_contra hnc
          exact (not_le_of_gt hr.2) (csInf_le ⟨0, fun _ h ↦ h.1.1⟩
            ⟨⟨hr.1, hr.2.le.trans ht₁_mem.1.2⟩, (not_le.mp hnc).le⟩)
        have htend : Filter.Tendsto Φ (nhdsWithin t₁ (Set.Ico 0 t₁)) (𝓝 (Φ t₁)) :=
          (hΦ_cont t₁ ht₁_mem.1).mono fun r hr ↦ ⟨hr.1, hr.2.le.trans ht₁_mem.1.2⟩
        exact (le_of_tendsto htend (eventually_nhdsWithin_of_forall hlt_c)).trans
          ((min_le_left _ _).trans (by linarith))
      · by_contra hgt
        exact (not_le_of_gt hslt) (csInf_le ⟨0, fun _ h ↦ h.1.1⟩
          ⟨⟨hs.1, hslt.le.trans ht₁_mem.1.2⟩,
            (min_le_left _ _).trans (by linarith [not_le.mp hgt])⟩)
    have hbox_t₁ : ∀ s ∈ Set.Icc 0 t₁, uStar (x s) ∈ V.commandBox (x s).2 := fun s hs ↦ by
      have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans (ht₁_mem.1.2.trans ht_bad.2)⟩
      have hne_s : (V.commandBox (x s).2).Nonempty := V.commandBox_nonempty_of_mem_enlarged hV
        fun i ↦ by
          have hi_le : term i s ≤ Φ s := Finset.single_le_sum (f := fun j ↦ term j s)
            (fun _ _ ↦ add_nonneg (le_max_left _ _) (le_max_left _ _)) (Finset.mem_univ i)
          dsimp [term] at hi_le
          have hnn1 : (0 : ℝ) ≤ max 0 ((x s).2 i - V.alphaMax) := le_max_left _ _
          have hnn2 : (0 : ℝ) ≤ max 0 (V.alphaMin - (x s).2 i) := le_max_left _ _
          have h1 : (x s).2 i - V.alphaMax ≤ δ := by
            have := le_max_right (0 : ℝ) ((x s).2 i - V.alphaMax)
            linarith [hΦ_le s hs]
          have h2 : V.alphaMin - (x s).2 i ≤ δ := by
            have := le_max_right (0 : ℝ) (V.alphaMin - (x s).2 i)
            linarith [hΦ_le s hs]
          exact ⟨by linarith, by linarith⟩
      have hρs := hρ s hsT
      rw [barrierFeasibilityMarginOf_def] at hρs
      have hfeas_s : (V.barrierFeasibleSetOf h chi (x s)).Nonempty := by
        rw [barrierFeasibleSetOf_def]
        exact (V.upcqpFeasibleSet_nonempty_iff_margin_nonneg hne_s _ _ _ _).mpr hρs
      have hmem_s := huStar (x s) (hx.mem_domain hsT) hfeas_s
      rw [barrierFeasibleSetOf_def, mem_upcqpFeasibleSet_iff] at hmem_s
      exact hmem_s.1
    have ht₁_in := hsub_invar ⟨ht₁_mem.1.1, ht₁_mem.1.2.trans ht_bad.2⟩ hbox_t₁ t₁
      ⟨ht₁_mem.1.1, le_rfl⟩
    have hΦ_t₁ : Φ t₁ = 0 := Finset.sum_eq_zero fun i _ ↦ by
      dsimp [term]
      rw [max_eq_left (by linarith [(ht₁_in i).2]), max_eq_left (by linarith [(ht₁_in i).1]),
        add_zero]
    linarith [ht₁_mem.2]
  exact ⟨hall, fun t ht ↦ V.commandBox_nonempty hV (hall t ht)⟩

/-- Conditional forward invariance and exponential comparison on $[0, T]$: if $h$ is $C^1$ on an
open domain $\Omega$ containing a closed-loop trajectory $x$ on $[0, T]$, initial tilts lie in
$[\underline{\alpha}, \overline{\alpha}]$, $\rho_{\mathrm{CBF}}(x(t)) \ge 0$ on $[0, T]$, and
$u^\star$ selects a feasible command whenever `barrierFeasibleSetOf` is nonempty, then tilts remain
in $[\underline{\alpha}, \overline{\alpha}]$, $h(x(t)) \ge h(x(0)) e^{-\chi t}$ on $[0, T]$, and
$(\forall t \in [0, T],\, h(x(t)) \ge 0) \leftrightarrow h(x(0)) \ge 0$. -/
theorem conditional_forward_invariance {V : ArticulatedMultirotor m n} (hV : V.PositiveActuators)
    {Ω : Set ((Fin n → ℝ) × (Fin n → ℝ))} (hΩ : IsOpen Ω)
    {h : (Fin n → ℝ) × (Fin n → ℝ) → ℝ} (hh : ContDiffOn ℝ 1 h Ω) {chi : ℝ}
    {uStar : (Fin n → ℝ) × (Fin n → ℝ) → Fin n ⊕ Fin n → ℝ}
    {x₀ : (Fin n → ℝ) × (Fin n → ℝ)} {T : ℝ} {x : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hx : ODE.IsLocalForwardODESol (V.closedLoopField uStar) Ω x₀ T x)
    (hα₀ : ∀ i, x₀.2 i ∈ Set.Icc V.alphaMin V.alphaMax)
    (huStar : ∀ z ∈ Ω, (V.barrierFeasibleSetOf h chi z).Nonempty →
      uStar z ∈ V.barrierFeasibleSetOf h chi z)
    (hρ : ∀ t ∈ Set.Icc 0 T, 0 ≤ V.barrierFeasibilityMarginOf h chi (x t)) :
    (∀ t ∈ Set.Icc 0 T, ∀ i, (x t).2 i ∈ Set.Icc V.alphaMin V.alphaMax) ∧
      (∀ t ∈ Set.Icc 0 T, h (x 0) * Real.exp (-chi * t) ≤ h (x t)) ∧
      ((∀ t ∈ Set.Icc 0 T, 0 ≤ h (x t)) ↔ 0 ≤ h (x 0)) := by
  obtain ⟨htilt, hbox_ne⟩ := V.servo_tilt_box_forward_invariant hV hx hα₀ huStar hρ
  have hdiff_at : ∀ s ∈ Set.Icc 0 T, DifferentiableAt ℝ h (x s) := fun s hs ↦
    (hh.differentiableOn one_ne_zero (x s) (hx.mem_domain hs)).differentiableAt
      (hΩ.mem_nhds (hx.mem_domain hs))
  have hcomp_cont : ContinuousOn (fun s ↦ -h (x s)) (Set.Icc 0 T) :=
    (hh.continuousOn.comp hx.continuousOn fun s hs ↦ hx.mem_domain hs).neg
  have hcomp_deriv : ∀ s ∈ Set.Ico 0 T,
      HasDerivWithinAt (fun r ↦ -h (x r))
        (-(fderiv ℝ h (x s) (V.plantField (x s) (uStar (x s))))) (Set.Ici s) s := fun s hs ↦
    ((hdiff_at s (Set.Ico_subset_Icc_self hs)).hasFDerivAt.comp_hasDerivWithinAt s
      (hx.hasDerivWithinAt_Ici hs)).neg
  have hcomp_le : ∀ s ∈ Set.Ico 0 T,
      -(fderiv ℝ h (x s) (V.plantField (x s) (uStar (x s)))) ≤ -chi * (-h (x s)) := fun s hs ↦ by
    have hs_icc := Set.Ico_subset_Icc_self hs
    have hρs := hρ s hs_icc
    rw [barrierFeasibilityMarginOf_def] at hρs
    have hfeas : (V.barrierFeasibleSetOf h chi (x s)).Nonempty := by
      rw [barrierFeasibleSetOf_def]
      exact (V.upcqpFeasibleSet_nonempty_iff_margin_nonneg (hbox_ne s hs_icc) _ _ _ _).mpr hρs
    have hmem := huStar (x s) (hx.mem_domain hs_icc) hfeas
    rw [barrierFeasibleSetOf_def, mem_upcqpFeasibleSet_iff] at hmem
    have hrate := V.fderiv_plantField_eq_cbfRowVec_sub_drift (hdiff_at s hs_icc) (uStar (x s))
    linarith [hmem.2]
  have hexp_bound : ∀ t ∈ Set.Icc 0 T, h (x 0) * Real.exp (-chi * t) ≤ h (x t) := fun t ht ↦ by
    have hneg := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
      hcomp_cont hcomp_deriv hcomp_le ht
    rw [show -(chi * (t - 0)) = -chi * t by ring] at hneg
    linarith
  refine ⟨htilt, hexp_bound, ⟨fun hall ↦ hall 0 ⟨le_rfl, hx.nonneg⟩, fun h0 t ht ↦ ?_⟩⟩
  exact (mul_nonneg h0 (Real.exp_pos _).le).trans (hexp_bound t ht)

/-- Combined trajectory uniqueness and conditional forward invariance under a locally Lipschitz
feedback law $u^\star$. -/
theorem conditional_forward_invariance_unique {V : ArticulatedMultirotor m n}
    (hV : V.PositiveActuators) {Ω : Set ((Fin n → ℝ) × (Fin n → ℝ))} (hΩ : IsOpen Ω)
    {h : (Fin n → ℝ) × (Fin n → ℝ) → ℝ} (hh : ContDiffOn ℝ 1 h Ω) {chi : ℝ}
    {uStar : (Fin n → ℝ) × (Fin n → ℝ) → Fin n ⊕ Fin n → ℝ}
    (huLip : LocallyLipschitzOn Ω uStar)
    {x₀ : (Fin n → ℝ) × (Fin n → ℝ)} {T : ℝ} {x : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hx : ODE.IsLocalForwardODESol (V.closedLoopField uStar) Ω x₀ T x)
    (hα₀ : ∀ i, x₀.2 i ∈ Set.Icc V.alphaMin V.alphaMax)
    (huStar : ∀ z ∈ Ω, (V.barrierFeasibleSetOf h chi z).Nonempty →
      uStar z ∈ V.barrierFeasibleSetOf h chi z)
    (hρ : ∀ t ∈ Set.Icc 0 T, 0 ≤ V.barrierFeasibilityMarginOf h chi (x t)) :
    (∀ y : ℝ → (Fin n → ℝ) × (Fin n → ℝ),
        ODE.IsLocalForwardODESol (V.closedLoopField uStar) Ω x₀ T y →
        Set.EqOn x y (Set.Icc 0 T)) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ i, (x t).2 i ∈ Set.Icc V.alphaMin V.alphaMax) ∧
      (∀ t ∈ Set.Icc 0 T, h (x 0) * Real.exp (-chi * t) ≤ h (x t)) ∧
      ((∀ t ∈ Set.Icc 0 T, 0 ≤ h (x t)) ↔ 0 ≤ h (x 0)) :=
  ⟨fun _ hy ↦ V.closedLoop_unique_on_Icc huLip hx hy,
    V.conditional_forward_invariance hV hΩ hh hx hα₀ huStar hρ⟩

/-- Conditional forward invariance specialized to `V.barrier lmin` under the canonical UPC-QP
feedback law `V.upcqpSolution W R kw lmin chi wDes`. -/
theorem conditional_forward_invariance_barrier {V : ArticulatedMultirotor m n}
    (hV : V.PositiveActuators) {W : Matrix (Fin m) (Fin m) ℝ}
    {R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hW : W.PosDef) (hR : R.PosDef)
    {kw lmin chi : ℝ} {wDes : Fin m → ℝ} {Ω : Set ((Fin n → ℝ) × (Fin n → ℝ))} (hΩ : IsOpen Ω)
    (hh : ContDiffOn ℝ 1 (fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ V.barrier lmin z.1 z.2) Ω)
    {x₀ : (Fin n → ℝ) × (Fin n → ℝ)} {T : ℝ} {x : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hx : ODE.IsLocalForwardODESol
      (V.closedLoopField (V.upcqpSolution W R kw lmin chi wDes)) Ω x₀ T x)
    (hα₀ : ∀ i, x₀.2 i ∈ Set.Icc V.alphaMin V.alphaMax)
    (hρ : ∀ t ∈ Set.Icc 0 T, 0 ≤ V.barrierFeasibilityMargin lmin chi (x t).1 (x t).2) :
    (∀ t ∈ Set.Icc 0 T, ∀ i, (x t).2 i ∈ Set.Icc V.alphaMin V.alphaMax) ∧
      (∀ t ∈ Set.Icc 0 T,
        V.barrier lmin (x 0).1 (x 0).2 * Real.exp (-chi * t) ≤ V.barrier lmin (x t).1 (x t).2) ∧
      ((∀ t ∈ Set.Icc 0 T, 0 ≤ V.barrier lmin (x t).1 (x t).2) ↔
        0 ≤ V.barrier lmin (x 0).1 (x 0).2) :=
  V.conditional_forward_invariance hV hΩ hh hx hα₀
    (fun z _ hfeas ↦ by
      rw [upcqpSolution_def]
      exact (V.upcqpSolutionOf_spec hW hR _ chi _ hfeas).1)
    (fun t ht ↦ by rw [barrierFeasibilityMarginOf_barrier]; exact hρ t ht)

end ConditionalForwardInvariance

section WorstDirectionAuthority

/-- Directional motor wrench-rate authority
$\sup\{\, y^{\!\top} \dot{w} : \dot{w} \in J_v(v,\alpha)\,\mathcal{B}_{\bar{a}}(v)\,\}$. -/
noncomputable def directionalAuthority (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  sSup ((fun wDot ↦ (y : Fin m → ℝ) ⬝ᵥ wDot) '' ((fun ξ ↦ V.jacV v α *ᵥ ξ) '' V.motorRateBox v))

/-- Defining equation for `directionalAuthority`. -/
theorem directionalAuthority_def (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    V.directionalAuthority v α y =
      sSup ((fun wDot ↦ (y : Fin m → ℝ) ⬝ᵥ wDot) ''
        ((fun ξ ↦ V.jacV v α *ᵥ ξ) '' V.motorRateBox v)) := (rfl)

/-- Worst-direction motor wrench-rate authority
$\eta(v, \alpha) = \inf_{\|y\|_2 = 1} \sup_{\dot{w} \in J_v \mathcal{B}_{\bar{a}}} y^{\!\top}
\dot{w}$. -/
noncomputable def worstDirectionAuthority (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) : ℝ :=
  sInf (V.directionalAuthority v α '' Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)

/-- Defining equation for `worstDirectionAuthority`. -/
theorem worstDirectionAuthority_def (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    V.worstDirectionAuthority v α =
      sInf (V.directionalAuthority v α '' Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) := (rfl)

private lemma isCompact_motorRateBox (V : ArticulatedMultirotor m n) (v : Fin n → ℝ) :
    IsCompact (V.motorRateBox v) := by
  have heq : V.motorRateBox v =
      Set.univ.pi fun i ↦ Set.Icc (-V.aBar i (v i)) (V.aBar i (v i)) := by
    ext ξ
    rw [mem_motorRateBox_iff, Set.mem_univ_pi]
    simp only [Set.mem_Icc, abs_le]
  rw [heq]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Closed-form $\ell^1$ support-function formula for `directionalAuthority` when
$\bar{a}_i(v_i) \ge 0$. -/
theorem directionalAuthority_eq_sum {V : ArticulatedMultirotor m n} {v α : Fin n → ℝ}
    (ha : ∀ i, 0 ≤ V.aBar i (v i)) (y : EuclideanSpace ℝ (Fin m)) :
    V.directionalAuthority v α y =
      ∑ i : Fin n, |((V.jacV v α)ᵀ *ᵥ (y : Fin m → ℝ)) i| * V.aBar i (v i) := by
  rw [directionalAuthority_def, ← Set.image_comp]
  set c : Fin n → ℝ := (V.jacV v α)ᵀ *ᵥ (y : Fin m → ℝ)
  let g : (Fin n → ℝ) → ℝ := (fun wDot ↦ (y : Fin m → ℝ) ⬝ᵥ wDot) ∘ fun ξ ↦ V.jacV v α *ᵥ ξ
  have hg_eq : ∀ ξ : Fin n → ℝ, g ξ = c ⬝ᵥ ξ := fun ξ ↦ by
    dsimp [g, c]; rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hg_cont : Continuous g := by
    rw [show g = fun ξ ↦ c ⬝ᵥ ξ from funext hg_eq]; exact continuous_const.dotProduct continuous_id
  have hbdd : BddAbove (g '' V.motorRateBox v) :=
    ((V.isCompact_motorRateBox v).image hg_cont).bddAbove
  have hne : (V.motorRateBox v).Nonempty := ⟨0, fun i ↦ by simpa using ha i⟩
  let ξStar : Fin n → ℝ := fun i ↦ if 0 ≤ c i then V.aBar i (v i) else -V.aBar i (v i)
  have hξ_mem : ξStar ∈ V.motorRateBox v := fun i ↦ by
    dsimp [ξStar]; split_ifs <;> simp [abs_of_nonneg (ha i)]
  have hξ_val : g ξStar = ∑ i : Fin n, |c i| * V.aBar i (v i) := by
    rw [hg_eq, dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [ξStar]
    split_ifs with hc
    · rw [abs_of_nonneg hc]
    · rw [abs_of_neg (not_le.mp hc)]; ring
  refine le_antisymm (csSup_le (hne.image g) ?_) ?_
  · rintro _ ⟨ξ, hξ, rfl⟩
    change g ξ ≤ _; rw [hg_eq, dotProduct]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mem_motorRateBox_iff] at hξ
    exact (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (hξ i) (abs_nonneg _)))
  · rw [← hξ_val]; exact le_csSup hbdd ⟨ξStar, hξ_mem, rfl⟩

/-- Ellipsoidal lower bound $\sqrt{y^{\!\top} D(v,\alpha) y} \le$ `directionalAuthority` whenever
$\bar{a}_i(v_i) \ge 0$. -/
theorem sqrt_coMetric_le_directionalAuthority {V : ArticulatedMultirotor m n} {v α : Fin n → ℝ}
    (ha : ∀ i, 0 ≤ V.aBar i (v i)) (y : EuclideanSpace ℝ (Fin m)) :
    Real.sqrt ((y : Fin m → ℝ) ⬝ᵥ (V.coMetric v α *ᵥ (y : Fin m → ℝ))) ≤
      V.directionalAuthority v α y := by
  rw [V.directionalAuthority_eq_sum ha y]
  set c : Fin n → ℝ := (V.jacV v α)ᵀ *ᵥ (y : Fin m → ℝ)
  have hquad : (y : Fin m → ℝ) ⬝ᵥ (V.coMetric v α *ᵥ (y : Fin m → ℝ)) =
      ∑ i : Fin n, (|c i| * V.aBar i (v i)) ^ 2 := by
    rw [coMetric_def, motorWeightMat_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    change c ⬝ᵥ (Matrix.diagonal (fun i ↦ (V.aBar i (v i)) ^ 2) *ᵥ c) = _
    simp only [Matrix.mulVec_diagonal, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, sq_abs]; ring
  rw [hquad]
  refine Real.sqrt_le_iff.mpr
    ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (ha i), ?_⟩
  rw [sq, Finset.sum_mul_sum]
  calc
    ∑ i : Fin n, (|c i| * V.aBar i (v i)) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n,
          if j = i then (|c i| * V.aBar i (v i)) * (|c j| * V.aBar j (v j)) else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by simp [sq]
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, (|c i| * V.aBar i (v i)) * (|c j| * V.aBar j (v j)) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (mul_nonneg (abs_nonneg _) (ha i)) (mul_nonneg (abs_nonneg _) (ha j))

/-- When $m > 0$ and $\bar{a}_i(v_i) \ge 0$, `worstDirectionAuthority` is nonnegative and strictly
positive if and only if $D(v, \alpha)$ is positive definite. -/
theorem worstDirectionAuthority_pos_iff_coMetric_posDef {V : ArticulatedMultirotor m n}
    (hm : 0 < m) {v α : Fin n → ℝ} (ha : ∀ i, 0 ≤ V.aBar i (v i)) :
    (0 ≤ V.worstDirectionAuthority v α) ∧
      (0 < V.worstDirectionAuthority v α ↔ (V.coMetric v α).PosDef) := by
  have hsphere_comp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :=
    isCompact_sphere 0 1
  let e0 : EuclideanSpace ℝ (Fin m) := PiLp.single 2 ⟨0, hm⟩ (1 : ℝ)
  have hsphere_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1).Nonempty :=
    ⟨e0, by simp [e0, PiLp.norm_single]⟩
  have hcont : Continuous (V.directionalAuthority v α) := by
    rw [show V.directionalAuthority v α = fun y : EuclideanSpace ℝ (Fin m) ↦
        ∑ i : Fin n, |((V.jacV v α)ᵀ *ᵥ (y : Fin m → ℝ)) i| * V.aBar i (v i) from
      funext fun y ↦ V.directionalAuthority_eq_sum ha y]
    refine continuous_sum_univ fun i ↦ ?_
    exact (((continuous_apply i).comp
      (((Matrix.mulVecLin (V.jacV v α)ᵀ).toContinuousLinearMap.continuous).comp
        (PiLp.continuous_ofLp 2 _))).abs).mul continuous_const
  obtain ⟨yMin, hy_mem, hy_min⟩ := hsphere_comp.exists_isMinOn hsphere_ne hcont.continuousOn
  have hbdd : BddBelow (V.directionalAuthority v α '' Metric.sphere 0 1) :=
    (hsphere_comp.image hcont).bddBelow
  have hval_eq : V.worstDirectionAuthority v α = V.directionalAuthority v α yMin := by
    rw [worstDirectionAuthority_def]
    exact le_antisymm (csInf_le hbdd ⟨yMin, hy_mem, rfl⟩)
      (le_csInf (hsphere_ne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hy_min hy))
  have hnn_all : ∀ y : EuclideanSpace ℝ (Fin m), 0 ≤ V.directionalAuthority v α y := fun y ↦
    (Real.sqrt_nonneg _).trans (V.sqrt_coMetric_le_directionalAuthority ha y)
  refine ⟨hval_eq ▸ hnn_all yMin, ⟨fun hpos ↦ ?_, fun hpd ↦ ?_⟩⟩
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos (V.coMetric_isHermitian v α) fun z hz ↦ ?_
    let yz : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 z
    have hyz_ne : ‖yz‖ ≠ 0 := norm_ne_zero_iff.mpr fun h0 ↦ hz (congrArg WithLp.ofLp h0)
    let u : EuclideanSpace ℝ (Fin m) := (‖yz‖)⁻¹ • yz
    have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hyz_ne]
    have hle_u : V.directionalAuthority v α yMin ≤
        ∑ i : Fin n, |((V.jacV v α)ᵀ *ᵥ (u : Fin m → ℝ)) i| * V.aBar i (v i) := by
      rw [← V.directionalAuthority_eq_sum ha u]
      exact hy_min hu_mem
    have hu_pos : ∑ i : Fin n, (0 : ℝ) <
        ∑ i : Fin n, |((V.jacV v α)ᵀ *ᵥ (u : Fin m → ℝ)) i| * V.aBar i (v i) := by
      rw [Finset.sum_const_zero]
      exact hpos.trans_le (hval_eq ▸ hle_u)
    obtain ⟨i, _, hi_pos⟩ := Finset.exists_lt_of_sum_lt hu_pos
    have hci : ((V.jacV v α)ᵀ *ᵥ z) i * V.aBar i (v i) ≠ 0 := fun h0 ↦ by
      have hu_i : ((V.jacV v α)ᵀ *ᵥ (u : Fin m → ℝ)) i = (‖yz‖)⁻¹ * ((V.jacV v α)ᵀ *ᵥ z) i := by
        change ((V.jacV v α)ᵀ *ᵥ ((‖yz‖)⁻¹ • z)) i = _
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      rw [hu_i, abs_mul, mul_assoc, ← abs_of_nonneg (ha i), ← abs_mul, h0, abs_zero, mul_zero]
        at hi_pos
      exact lt_irrefl 0 hi_pos
    have hquad : star z ⬝ᵥ (V.coMetric v α *ᵥ z) =
        ∑ j : Fin n, (((V.jacV v α)ᵀ *ᵥ z) j * V.aBar j (v j)) ^ 2 := by
      rw [star_trivial, coMetric_def, motorWeightMat_def, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
      simp only [Matrix.mulVec_diagonal, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hquad]
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hci) <|
      Finset.single_le_sum (f := fun j ↦ (((V.jacV v α)ᵀ *ᵥ z) j * V.aBar j (v j)) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  · rw [hval_eq]
    have hy_norm : ‖yMin‖ = 1 := by simpa using hy_mem
    have hy_ne : (yMin : Fin m → ℝ) ≠ 0 := fun h0 ↦ by
      have : yMin = 0 := WithLp.ofLp_injective 2 h0; simp [this] at hy_norm
    have hq_pos : 0 < (yMin : Fin m → ℝ) ⬝ᵥ (V.coMetric v α *ᵥ (yMin : Fin m → ℝ)) := by
      simpa using hpd.dotProduct_mulVec_pos hy_ne
    exact (Real.sqrt_pos.mpr hq_pos).trans_le (V.sqrt_coMetric_le_directionalAuthority ha yMin)

end WorstDirectionAuthority

end ArticulatedMultirotor

end Papers.arxiv_2609_21580
