module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nima Dehghani, "Autonomous Physical
   Computation: A Categorical Closure Criterion for Physical and Neuromorphic Reservoirs",
   arXiv:2607.23902 (v1), https://arxiv.org/abs/2607.23902v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23902.CoarseGrainingSymbolization
public import Papers.arxiv_2607_23902.WaveMemoryErasure

import Mathlib.Data.Fin.Rev

/-!
# Classification of the Wave--Particle Walker Across the Physical-Computational Hierarchy

Classifies the Perrard--Fort--Couder hydrodynamic wave--particle walker across Criteria 1--11 of
the physical-computational hierarchy: trajectory-trace wave memory, active wave writing versus
passive bath storage, exponential storage decay, local slope reading and causal velocity/position
feedback, global non-invertibility and non-surjectivity, isometric trajectory-segment reversal,
externally imposed $\pi$-shift destructive $L^2(\Omega)$ wave erasure, impossibility of internal
$o_\pi$ selection under unperturbed dynamics, and unbounded configuration growth for right-moving
Turing machines.

## Main declarations

- `Papers.arxiv_2607_23902.walkerExperimentalOp`,
  `Papers.arxiv_2607_23902.besselWalkerStep_iterate_field_eq_lag_sum`,
  `Papers.arxiv_2607_23902.besselSource_writeWave_ne_storeWave`,
  `Papers.arxiv_2607_23902.storeWave_iterate_memoryDecay`,
  `Papers.arxiv_2607_23902.nextVelocity_sub_zero_field`,
  `Papers.arxiv_2607_23902.walkerStep_feedback_diverges`.
- `Papers.arxiv_2607_23902.intUnits_neg_ne_self`,
  `Papers.arxiv_2607_23902.phaseShift_not_inverse_walkerStep`,
  `Papers.arxiv_2607_23902.walkerStep_not_surjective_of_zero_decay`,
  `Papers.arxiv_2607_23902.segmentReverse`,
  `Papers.arxiv_2607_23902.trajectoryRmsDist_segmentReverse`,
  `Papers.arxiv_2607_23902.walkerExperimentalOp_closedLoop_forces_normal`,
  `Papers.arxiv_2607_23902.walkerControlledStep_closedLoop_forces_normal`,
  `Papers.arxiv_2607_23902.perrard_walker_classification`.
- `Papers.arxiv_2607_23902.ImplementsTuringMachineOn`,
  `Papers.arxiv_2607_23902.infinite_image_of_rightMoving_turing`.

## Source correspondence

Formalizes `arXiv:2607.23902v1`, `waveComp.tex` §IX (`\label{sec:classification}`, Eqs. (41)--(44))
and `s7_walker.tex` (`\label{sec:S7}`, Criteria 1--11, Classification
Table, and Main Classification Proposition in §A7.13).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2607_23902

open MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal Gradient Real
universe u v w

/-! ### Experimental Walker Operations and Physical Memory-Feedback Criteria -/

section WalkerOps
variable {𝓗 : Type u} (F : WalkerPoint 𝓗 → WalkerPoint 𝓗)

/-- Experimental walker operation family mapping `o_normal` to $F$ and `o_π` to $P_\pi$. -/
def walkerExperimentalOp : WalkerOperation → WalkerPoint 𝓗 → WalkerPoint 𝓗
  | .normal => F
  | .phaseShift => phaseShift

lemma walkerExperimentalOp_def (o : WalkerOperation) (x : WalkerPoint 𝓗) :
    walkerExperimentalOp F o x =
      match o with
      | .normal => F x
      | .phaseShift => phaseShift x := by cases o <;> rfl

@[simp, grind =] lemma walkerExperimentalOp_normal (x : WalkerPoint 𝓗) :
    walkerExperimentalOp F .normal x = F x := rfl

@[simp, grind =] lemma walkerExperimentalOp_phaseShift (x : WalkerPoint 𝓗) :
    walkerExperimentalOp F .phaseShift x = phaseShift x := rfl

end WalkerOps

/-- Iterating `besselWalkerStep` $n$ bounces from $H_0 = 0$ yields the exponentially weighted
Bessel trajectory trace $\sum_{q=1}^n \lambda^{q-1} \sigma_{n-q} \psi_{\mathbf{r}_{n-q}}$. -/
theorem besselWalkerStep_iterate_field_eq_lag_sum (a κ χ T_F lam h₀ k_F : ℝ)
    (V : EuclideanPlane → ℝ) {x₀ : WalkerPoint (EuclideanPlane → ℝ)} (hH₀ : x₀.field = 0)
    (n : ℕ) : ((besselWalkerStep a κ χ T_F lam h₀ k_F V)^[n] x₀).field =
      ∑ q ∈ Finset.Icc 1 n,
        (lam ^ (q - 1) * bounceSign ((besselWalkerStep a κ χ T_F lam h₀ k_F V)^[n - q] x₀).phase) •
          besselSource h₀ k_F ((besselWalkerStep a κ χ T_F lam h₀ k_F V)^[n - q] x₀).pos := by
  rw [besselWalkerStep_iterate_field_eq_waveFieldSeq, hH₀, waveFieldSeq_zero_eq_lag_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [besselWalkerStep_iterate_phase]

/-- Active Bessel wave writing differs strictly from passive bath storage whenever $h_0 \neq 0$. -/
theorem besselSource_writeWave_ne_storeWave {lam h₀ k_F : ℝ} (hh₀ : h₀ ≠ 0)
    (r : EuclideanPlane) (σ : ℤˣ) (H : EuclideanPlane → ℝ) :
    writeWave lam (besselSource h₀ k_F) r σ H ≠ storeWave lam H := by
  intro hEq; have hr := congr_fun hEq r
  rw [writeWave_def, storeWave_def, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, besselSource_self, add_eq_left] at hr
  exact mul_ne_zero (bounceSign_ne_zero σ) hh₀ hr

/-- Over $q$ periods without impacts, passive storage with $\lambda = \exp(-1 / M_e)$ scales the
field by $\exp(-q / M_e)$, with $0 < \lambda < 1$ whenever $M_e > 0$. -/
theorem storeWave_iterate_memoryDecay {𝓗 : Type u} [MulAction ℝ 𝓗] (M_e : ℝ) (q : ℕ) (H : 𝓗) :
    (storeWave (memoryDecay M_e))^[q] H = Real.exp (-(q : ℝ) / M_e) • H ∧
      (0 < M_e → 0 < memoryDecay M_e ∧ memoryDecay M_e < 1) := by
  refine ⟨?_, fun hM ↦ ⟨memoryDecay_pos M_e, memoryDecay_lt_one hM⟩⟩
  rw [← memoryDecay_pow]; induction q with
  | zero => simp
  | succ q ih => rw [Function.iterate_succ_apply', storeWave_def, ih, smul_smul, pow_succ']

private lemma nextVelocity_sub_field (a κ χ : ℝ) (V : EuclideanPlane → ℝ) (v r : EuclideanPlane)
    (σ : ℤˣ) (H H' : EuclideanPlane → ℝ) :
    nextVelocity a κ χ V v r σ H 0 - nextVelocity a κ χ V v r σ H' 0 =
      -(κ * bounceSign σ) • (readSlope H r - readSlope H' r) := by
  rw [nextVelocity_zero_noise, nextVelocity_zero_noise, neg_smul, smul_sub]; abel

/-- Comparing noiseless stroboscopic velocity against $H = 0$ isolates $-(\kappa \sigma) \nabla
H(\mathbf{r})$. -/
theorem nextVelocity_sub_zero_field (a κ χ : ℝ) (V : EuclideanPlane → ℝ) (v r : EuclideanPlane)
    (σ : ℤˣ) (H : EuclideanPlane → ℝ) :
    nextVelocity a κ χ V v r σ H 0 - nextVelocity a κ χ V v r σ 0 0 =
      -(κ * bounceSign σ) • readSlope H r := by
  rw [nextVelocity_sub_field, show readSlope (0 : EuclideanPlane → ℝ) r = 0 from readSlope_zero r,
    sub_zero]

/-- For $\kappa \neq 0$ and $T_F \neq 0$, distinct local slopes $\nabla H(\mathbf{r}) \neq \nabla
H'(\mathbf{r})$ produce distinct next velocities and distinct next impact positions. -/
theorem walkerStep_feedback_diverges (a : ℝ) {κ : ℝ} (hκ : κ ≠ 0) (χ : ℝ) {T_F : ℝ}
    (hT : T_F ≠ 0) (lam : ℝ) (V : EuclideanPlane → ℝ) (ψ : EuclideanPlane → EuclideanPlane → ℝ)
    (r v : EuclideanPlane) (σ : ℤˣ) {H H' : EuclideanPlane → ℝ}
    (hSlope : readSlope H r ≠ readSlope H' r) :
    (walkerStep a κ χ T_F lam V ψ ⟨r, v, σ, H⟩).vel ≠
        (walkerStep a κ χ T_F lam V ψ ⟨r, v, σ, H'⟩).vel ∧
      (walkerStep a κ χ T_F lam V ψ ⟨r, v, σ, H⟩).pos ≠
        (walkerStep a κ χ T_F lam V ψ ⟨r, v, σ, H'⟩).pos := by
  have hvel : (walkerStep a κ χ T_F lam V ψ ⟨r, v, σ, H⟩).vel ≠
      (walkerStep a κ χ T_F lam V ψ ⟨r, v, σ, H'⟩).vel := by
    rw [walkerStep_def, walkerStep_def, ← sub_ne_zero, nextVelocity_sub_field]
    exact smul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hκ (bounceSign_ne_zero σ)))
      (sub_ne_zero.mpr hSlope)
  refine ⟨hvel, ?_⟩
  rw [walkerStep_def, walkerStep_def, nextPosition_def, nextPosition_def, ← sub_ne_zero,
    add_sub_add_left_eq_sub, ← smul_sub]
  exact smul_ne_zero hT (sub_ne_zero.mpr (by simpa [walkerStep_def] using hvel))

/-! ### Non-Invertibility, Segment Reversal, Non-Closure, and Turing Encoding -/

/-- No integer unit $\sigma \in \{+1, -1\}$ equals its own negation. -/
theorem intUnits_neg_ne_self (σ : ℤˣ) : -σ ≠ σ := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> decide

/-- Applying $P_\pi$ flips bounce phase to $-\sigma \neq \sigma$, so $F \circ P_\pi \circ F$ never
inverts $F$ on full state space. -/
theorem phaseShift_not_inverse_walkerStep (a κ χ T_F lam : ℝ) (V : EuclideanPlane → ℝ)
    (ψ : EuclideanPlane → EuclideanPlane → ℝ) (x : WalkerPoint (EuclideanPlane → ℝ)) :
    walkerStep a κ χ T_F lam V ψ (phaseShift (walkerStep a κ χ T_F lam V ψ x)) ≠ x := by
  intro hEq; have hph := congr_arg WalkerPoint.phase hEq
  rw [walkerStep_phase, phaseShift_phase, walkerStep_phase] at hph
  exact intUnits_neg_ne_self x.phase hph

/-- At $\lambda = 0$, any source bounded at $\mathbf{0}$ (including `besselSource`) makes
`walkerStep` non-surjective. -/
theorem walkerStep_not_surjective_of_zero_decay (a κ χ T_F : ℝ) (V : EuclideanPlane → ℝ)
    {ψ : EuclideanPlane → EuclideanPlane → ℝ} (hψ : ∃ M : ℝ, ∀ r : EuclideanPlane, |ψ r 0| ≤ M) :
    ¬ Function.Surjective (walkerStep a κ χ T_F 0 V ψ) := by
  obtain ⟨M, hM⟩ := hψ; intro hSurj
  have hM_nn : 0 ≤ M := (abs_nonneg (ψ 0 0)).trans (hM 0)
  obtain ⟨x, hx⟩ := hSurj ⟨0, 0, 1, fun _ ↦ M + 1⟩
  have hf := congr_fun (congr_arg WalkerPoint.field hx) 0
  rw [walkerStep_field, writeWave_def, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, zero_mul, zero_add] at hf
  have habs : |bounceSign x.phase * ψ x.pos 0| ≤ M := by
    rw [abs_mul, abs_bounceSign, one_mul]; exact hM x.pos
  rw [hf, abs_of_pos (by linarith)] at habs; linarith

/-- Order-reversing involution $G_{\mathrm{rev}}(\mathbf{r}_0, \ldots, \mathbf{r}_{L-1})_i =
\mathbf{r}_{L - 1 - i}$ on $L$-step trajectory segments. -/
def segmentReverse {L : ℕ} (seg : Fin L → EuclideanPlane) : Fin L → EuclideanPlane :=
  fun i ↦ seg i.rev

lemma segmentReverse_def {L : ℕ} (seg : Fin L → EuclideanPlane) :
    segmentReverse seg = fun i ↦ seg i.rev := rfl

@[simp, grind =] lemma segmentReverse_apply {L : ℕ} (seg : Fin L → EuclideanPlane) (i : Fin L) :
    segmentReverse seg i = seg i.rev := rfl

@[simp, grind =] lemma segmentReverse_segmentReverse {L : ℕ} (seg : Fin L → EuclideanPlane) :
    segmentReverse (segmentReverse seg) = seg := by ext i; simp

/-- Segment reversal $G_{\mathrm{rev}}$ is involutive and preserves `trajectoryRmsDist`. -/
theorem trajectoryRmsDist_segmentReverse {L : ℕ} (seg₁ seg₂ : Fin L → EuclideanPlane) :
    Function.Involutive (@segmentReverse L) ∧
      trajectoryRmsDist (segmentReverse seg₁) (segmentReverse seg₂) =
        trajectoryRmsDist seg₁ seg₂ := by
  refine ⟨segmentReverse_segmentReverse, ?_⟩; rw [trajectoryRmsDist_def, trajectoryRmsDist_def]
  congr 2; exact Equiv.sum_comp Fin.revPerm fun i ↦ ‖seg₁ i - seg₂ i‖ ^ 2

private lemma closedLoop_forces_normal_of_phase_flip {X_Y : Type v}
    {F_op : WalkerOperation → WalkerPoint (EuclideanPlane → ℝ) → WalkerPoint (EuclideanPlane → ℝ)}
    {F : WalkerPoint (EuclideanPlane → ℝ) → WalkerPoint (EuclideanPlane → ℝ)}
    (hF : ∀ x, (F x).phase = x.phase) (hFlip : ∀ x, (F_op .phaseShift x).phase = -x.phase)
    (p_Y : WalkerPoint (EuclideanPlane → ℝ) → X_Y) (C : X_Y → WalkerOperation)
    {U : Set (WalkerPoint (EuclideanPlane → ℝ))}
    (hLoop : ∀ x ∈ U, closedLoopMap F_op p_Y C x = F x) :
    ∀ x ∈ U, C (p_Y x) = .normal ∧ C (p_Y x) ≠ .phaseShift := by
  intro x hx; have hEq := hLoop x hx; rw [closedLoopMap_def] at hEq
  cases hC : C (p_Y x) with
  | normal => exact ⟨rfl, by decide⟩
  | phaseShift =>
    rw [hC] at hEq; have hph := congr_arg WalkerPoint.phase hEq
    rw [hFlip x, hF x] at hph; exact False.elim (intUnits_neg_ne_self x.phase hph)

section BesselClassification
variable (a κ χ T_F lam h₀ k_F : ℝ) (V : EuclideanPlane → ℝ)

/-- Any closed-loop representation of unperturbed `besselWalkerStep` over `walkerExperimentalOp` on
$U$ forces $C(p_Y(x)) = o_{\mathrm{normal}}$ ($C(p_Y(x)) \neq o_\pi$) across $U$. -/
theorem walkerExperimentalOp_closedLoop_forces_normal {X_Y : Type v}
    (p_Y : WalkerPoint (EuclideanPlane → ℝ) → X_Y) (C : X_Y → WalkerOperation)
    {U : Set (WalkerPoint (EuclideanPlane → ℝ))}
    (hLoop : ∀ x ∈ U,
      closedLoopMap (walkerExperimentalOp (besselWalkerStep a κ χ T_F lam h₀ k_F V)) p_Y C x =
        besselWalkerStep a κ χ T_F lam h₀ k_F V x) :
    ∀ x ∈ U, C (p_Y x) = .normal ∧ C (p_Y x) ≠ .phaseShift :=
  closedLoop_forces_normal_of_phase_flip
    (fun x ↦ besselWalkerStep_phase a κ χ T_F lam h₀ k_F V x) (fun _ ↦ rfl) p_Y C hLoop

/-- Any closed-loop representation of unperturbed `besselWalkerStep` over `walkerControlledStep` on
$U$ likewise forces $C(p_Y(x)) = o_{\mathrm{normal}}$ across $U$. -/
theorem walkerControlledStep_closedLoop_forces_normal {X_Y : Type v}
    (p_Y : WalkerPoint (EuclideanPlane → ℝ) → X_Y) (C : X_Y → WalkerOperation)
    {U : Set (WalkerPoint (EuclideanPlane → ℝ))}
    (hLoop : ∀ x ∈ U,
      closedLoopMap (walkerControlledStep (besselWalkerStep a κ χ T_F lam h₀ k_F V)) p_Y C x =
        besselWalkerStep a κ χ T_F lam h₀ k_F V x) :
    ∀ x ∈ U, C (p_Y x) = .normal ∧ C (p_Y x) ≠ .phaseShift :=
  closedLoop_forces_normal_of_phase_flip
    (fun x ↦ besselWalkerStep_phase a κ χ T_F lam h₀ k_F V x) (fun _ ↦ rfl) p_Y C hLoop

/-- Classification of the Perrard--Fort--Couder walker on open finite-measure $\Omega \ni
\mathbf{0}$ for $\frac{1}{2} < \lambda < 1$, $h_0 \neq 0$, $\kappa \neq 0$: trajectory-trace memory
from $H_0 = 0$, active wave writing, causal slope reading altering velocity, externally imposed
$P_\pi$ destructive $L^2(\Omega)$ wave erasure, and absence of internal $o_\pi$ selection. -/
theorem perrard_walker_classification {Ω : Set EuclideanPlane}
    (hΩ_open : IsOpen Ω) (h0 : (0 : EuclideanPlane) ∈ Ω) (hΩ_fin : volume Ω ≠ ⊤)
    (hlam_gt : 1 / 2 < lam) (hlam_lt : lam < 1) (hh₀ : h₀ ≠ 0) (hκ : κ ≠ 0) :
    let F := besselWalkerStep a κ χ T_F lam h₀ k_F V
    (∀ (x₀ : WalkerPoint (EuclideanPlane → ℝ)), x₀.field = 0 → ∀ n : ℕ,
      (F^[n] x₀).field = ∑ q ∈ Finset.Icc 1 n,
        (lam ^ (q - 1) * bounceSign (F^[n - q] x₀).phase) •
          besselSource h₀ k_F (F^[n - q] x₀).pos) ∧
    (∀ (r : EuclideanPlane) (σ : ℤˣ) (H : EuclideanPlane → ℝ),
      writeWave lam (besselSource h₀ k_F) r σ H ≠ storeWave lam H) ∧
    (∀ (r v : EuclideanPlane) (σ : ℤˣ) (H : EuclideanPlane → ℝ), readSlope H r ≠ 0 →
      (F ⟨r, v, σ, H⟩).vel ≠ (F ⟨r, v, σ, 0⟩).vel) ∧
    (∀ σ₀ : ℤˣ, normalizedWaveEnergy Ω h₀ k_F
        ((F (phaseShift ⟨0, 0, σ₀, bounceSign σ₀ • besselSource h₀ k_F 0⟩)).field) <
      normalizedWaveEnergy Ω h₀ k_F (storeWave lam (bounceSign σ₀ • besselSource h₀ k_F 0))) ∧
    (∀ {X_Y : Type v} (p_Y : WalkerPoint (EuclideanPlane → ℝ) → X_Y)
      (C : X_Y → WalkerOperation) (U : Set (WalkerPoint (EuclideanPlane → ℝ))),
      (∀ x ∈ U, closedLoopMap (walkerExperimentalOp F) p_Y C x = F x) →
      ∀ x ∈ U, C (p_Y x) ≠ .phaseShift) := by
  intro F
  refine ⟨fun x₀ hH₀ n ↦ besselWalkerStep_iterate_field_eq_lag_sum a κ χ T_F lam h₀ k_F V hH₀ n,
    besselSource_writeWave_ne_storeWave hh₀, ?_, ?_, fun p_Y C U hL x hx ↦
      (walkerExperimentalOp_closedLoop_forces_normal a κ χ T_F lam h₀ k_F V p_Y C hL x hx).2⟩
  · intro r v σ H hSlope; dsimp only [F]
    rw [besselWalkerStep_def, besselWalkerStep_def, walkerStep_def, walkerStep_def,
      ← sub_ne_zero, nextVelocity_sub_zero_field]
    exact smul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hκ (bounceSign_ne_zero σ))) hSlope
  · intro σ₀
    have herase :=
      (besselSource_high_memory_erasure (k_F := k_F) hlam_gt hlam_lt hh₀ hΩ_open h0 hΩ_fin σ₀).2.1
    have hfield : (F (phaseShift ⟨0, 0, σ₀, bounceSign σ₀ • besselSource h₀ k_F 0⟩)).field =
        lam • (bounceSign σ₀ • besselSource h₀ k_F 0) - bounceSign σ₀ • besselSource h₀ k_F 0 := by
      dsimp only [F]
      rw [besselWalkerStep_def, walkerStep_field, phaseShift_pos, phaseShift_phase,
        phaseShift_field, writeWave_def, bounceSign_neg, neg_smul, sub_eq_add_neg]
    rw [hfield, herase, storeWave_def, normalizedWaveEnergy_smul,
      normalizedWaveEnergy_bounceSign_smul,
      normalizedWaveEnergy_besselSource_zero hh₀ hΩ_open h0 hΩ_fin, mul_one]; nlinarith
end BesselClassification

section Turing
variable {X : Type u} {Q : Type v} {Γ : Type w}

/-- Exact transition-preserving simulation $\Pi(F(x)) = \Delta_\delta(\Pi(x))$ of a Turing machine
rule $\delta : Q \times \Gamma \to Q \times \Gamma \times \{L, R\}$ on $U$. -/
def ImplementsTuringMachineOn (F : X → X) (δ : Q × Γ → Q × Γ × Turing.Dir)
    (proj : X → TuringConfiguration Q Γ) (U : Set X) : Prop :=
  PreservesTransitionsOn F (turingStep δ) proj U

@[simp, grind =] lemma implementsTuringMachineOn_iff (F : X → X) (δ : Q × Γ → Q × Γ × Turing.Dir)
    (proj : X → TuringConfiguration Q Γ) (U : Set X) :
    ImplementsTuringMachineOn F δ proj U ↔ ∀ x ∈ U, proj (F x) = turingStep δ (proj x) := Iff.rfl

@[simp, grind =] lemma turingStep_control (δ : Q × Γ → Q × Γ × Turing.Dir)
    (c : TuringConfiguration Q Γ) :
    (turingStep δ c).control = (δ (c.control, c.tape c.head)).1 := by rw [turingStep_def]

@[simp, grind =] lemma turingStep_tape_self (δ : Q × Γ → Q × Γ × Turing.Dir)
    (c : TuringConfiguration Q Γ) :
    (turingStep δ c).tape c.head = (δ (c.control, c.tape c.head)).2.1 := by
  rw [turingStep_def]; simp

private lemma turingStep_iterate_head_of_right {δ : Q × Γ → Q × Γ × Turing.Dir}
    (hRight : ∀ q γ, (δ (q, γ)).2.2 = .right) (c : TuringConfiguration Q Γ) (n : ℕ) :
    ((turingStep δ)^[n] c).head = c.head + (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', turingStep_head, hRight, turingDirOffset_right, ih]
    push_cast; omega

/-- Implementing any right-moving Turing rule on a nonempty $F$-invariant physical domain $U$ forces
the realized configuration image $\Pi(U)$ to be infinite. -/
theorem infinite_image_of_rightMoving_turing {F : X → X} {δ : Q × Γ → Q × Γ × Turing.Dir}
    {proj : X → TuringConfiguration Q Γ} {U : Set X} {x₀ : X} (hMaps : Set.MapsTo F U U)
    (hTM : ImplementsTuringMachineOn F δ proj U) (hRight : ∀ q γ, (δ (q, γ)).2.2 = .right)
    (hx₀ : x₀ ∈ U) : (proj '' U).Infinite := by
  have hIt : ∀ n : ℕ, proj (F^[n] x₀) = (turingStep δ)^[n] (proj x₀) := fun n ↦
    (preservesFiniteHorizonOn_iff F (turingStep δ) proj U n).mp
      (preservesFiniteHorizonOn_of_preservesTransitionsOn hMaps hTM n) n le_rfl x₀ hx₀
  let f : ℕ → ↥(proj '' U) := fun n ↦ ⟨proj (F^[n] x₀), ⟨F^[n] x₀, hMaps.iterate n hx₀, rfl⟩⟩
  refine Set.infinite_coe_iff.mp (Infinite.of_injective f fun m n hmn ↦ ?_)
  have hhead := congr_arg (fun z : ↥(proj '' U) ↦ z.1.head) hmn; dsimp only [f] at hhead
  rw [hIt m, hIt n, turingStep_iterate_head_of_right hRight,
    turingStep_iterate_head_of_right hRight] at hhead; omega
end Turing

end Papers.arxiv_2607_23902
