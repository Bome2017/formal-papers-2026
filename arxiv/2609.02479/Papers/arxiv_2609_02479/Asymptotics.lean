module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Tang, Jun Dong, "Accelerated
   Convergence of a Second-Order Dynamical System and its Application to Splitting Algorithms
   for Comonotone Inclusions", arXiv:2609.02479, https://arxiv.org/abs/2609.02479. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_02479.Lyapunov
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Sequences

/-!
# Accelerated Trajectory Rates and Weak Convergence to the Zero Set

This module formalizes under standard Lean axioms the accelerated asymptotic trajectory,
velocity, acceleration, and operator residual decay rates together with weak trajectory convergence
to $\mathrm{zer}(A + B)$ for `arXiv:2609.02479` on arbitrary complete real Hilbert spaces `H`
(without finite-dimensionality or separability assumptions):

- Parameter scaling and dissipation conditions `(C8)`–`(C12)` on the damping, regularization, and
  Lyapunov weight functions, including an extended-real `Filter.liminf` formulation of `(C11)`
  avoiding real supremum junk values at $+\infty$.
- Improved trajectory and operator residual rates: almost-everywhere acceleration decay
  $\|\ddot{x}(t)\| = \mathcal{O}(\dot{m}(t) / m(t)^2)$, weighted squared-velocity integrability and
  $o(1 / m(t))$ velocity decay, $o(1 / \lambda(t))$ decay of $T_{\lambda(t), \gamma(t)}(x(t))$,
  $o(1 / \gamma(t))$ decay of $A_{\gamma(t)}(x(t) - \gamma(t) B(x(t))) + B(x(t))$, and the
  $\mathcal{O} + o$ decomposition of its time derivative.
- Strong decay $m(t)v(t) \to 0$, existence of anchor-distance limits
  $\lim_{t \to +\infty} \|x(t) - \bar{x}\|$ for every $\bar{x} \in \mathrm{zer}(A + B)$,
  demiclosedness containment of weak sequential cluster points in $\mathrm{zer}(A + B)$, and weak
  convergence of strong global trajectories via continuous-time Opial's lemma.

## Main declarations

- `Papers.«arxiv-2609.02479».ConditionC8`, `Papers.«arxiv-2609.02479».ConditionC9`,
  `Papers.«arxiv-2609.02479».ConditionC10`, `Papers.«arxiv-2609.02479».ConditionC11`,
  `Papers.«arxiv-2609.02479».conditionC11_iff_exists_eventually_ge`,
  `Papers.«arxiv-2609.02479».ConditionC12`
- `Papers.«arxiv-2609.02479».ae_norm_deriv_deriv_x_le`,
  `Papers.«arxiv-2609.02479».ae_norm_deriv_derivWithin_x_le`,
  `Papers.«arxiv-2609.02479».isBigO_ae_deriv_deriv_x`
- `Papers.«arxiv-2609.02479».integrableOn_m_mul_deriv_m_norm_deriv_x_sq`,
  `Papers.«arxiv-2609.02479».integrableOn_m_mul_deriv_m_norm_twoSided_deriv_x_sq`,
  `Papers.«arxiv-2609.02479».tendsto_m_mul_norm_deriv_x_zero`,
  `Papers.«arxiv-2609.02479».isLittleO_deriv_x_inv_m`
- `Papers.«arxiv-2609.02479».tendsto_fbResidualOp_zero`,
  `Papers.«arxiv-2609.02479».tendsto_lam_mul_norm_splittingOp_zero`,
  `Papers.«arxiv-2609.02479».isLittleO_splittingOp_inv_lam`,
  `Papers.«arxiv-2609.02479».tendsto_gamma_mul_norm_yosidaApprox_backward_add_zero`,
  `Papers.«arxiv-2609.02479».isLittleO_yosidaApprox_backward_add_inv_gamma`
- `Papers.«arxiv-2609.02479».isLocallyACOnIci_yosidaApprox_backward_add`,
  `Papers.«arxiv-2609.02479».ae_norm_deriv_yosidaApprox_backward_add_le`,
  `Papers.«arxiv-2609.02479».exists_deriv_yosidaApprox_backward_add_bigO_add_littleO`,
  `Papers.«arxiv-2609.02479».accelerated_trajectory_and_residual_rates`
- `Papers.«arxiv-2609.02479».tendsto_m_smul_shdsVelocityV_zero`,
  `Papers.«arxiv-2609.02479».exists_tendsto_norm_sub_zeroSet`,
  `Papers.«arxiv-2609.02479».mem_zeroSet_of_isWeakSeqClusterPtAtTop`,
  `Papers.«arxiv-2609.02479».existsUnique_weak_tendsto_zeroSet`,
  `Papers.«arxiv-2609.02479».weak_convergence_strongGlobalSol`,
  `Papers.«arxiv-2609.02479».trajectory_norm_and_weak_convergence`

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.02479`):
- Parameter conditions `(C8)`–`(C12)` (lines 744–745 & 855–858): `ConditionC8`, `ConditionC9`,
  `ConditionC9.forall_gt_le`, `ConditionC10`, `ConditionC11`,
  `conditionC11_iff_exists_eventually_ge`, `ConditionC12`.
- Theorem 4.2(3) (`\label{thm:pointwise_magnitudes_layered}`(iv)–(viii), lines 744–752 & 788–844):
  `ae_norm_deriv_deriv_x_le`, `ae_norm_deriv_derivWithin_x_le`, `isBigO_ae_deriv_deriv_x`,
  `integrableOn_m_mul_deriv_m_norm_deriv_x_sq`,
  `integrableOn_m_mul_deriv_m_norm_twoSided_deriv_x_sq`, `tendsto_m_mul_norm_deriv_x_zero`,
  `isLittleO_deriv_x_inv_m`, `tendsto_fbResidualOp_zero`,
  `tendsto_lam_mul_norm_splittingOp_zero`, `isLittleO_splittingOp_inv_lam`,
  `tendsto_gamma_mul_norm_yosidaApprox_backward_add_zero`,
  `isLittleO_yosidaApprox_backward_add_inv_gamma`,
  `isLocallyACOnIci_yosidaApprox_backward_add`,
  `ae_norm_deriv_yosidaApprox_backward_add_le`,
  `exists_deriv_yosidaApprox_backward_add_bigO_add_littleO`,
  `accelerated_trajectory_and_residual_rates`.
- Theorem 4.3 (`\label{thm:weak_convergence_final}`, lines 851–936):
  `tendsto_m_smul_shdsVelocityV_zero`, `exists_tendsto_norm_sub_zeroSet`,
  `mem_zeroSet_of_isWeakSeqClusterPtAtTop`, `existsUnique_weak_tendsto_zeroSet`,
  `weak_convergence_strongGlobalSol`, `trajectory_norm_and_weak_convergence`.

-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped Asymptotics ContDiff ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2609_02479

/-! ### 1. Parameter scaling and dissipation conditions `(C8)`–`(C12)` -/

section ParameterConditions

private lemma ae_gt_of_restrict_Ici (t₀ : ℝ) : ∀ᵐ t ∂volume.restrict (Ici t₀), t₀ < t := by
  have hne : ∀ᵐ t : ℝ, t ≠ t₀ := by simp [ae_iff, measure_singleton]
  filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Ici] with t ht_ne ht_ge
  exact lt_of_le_of_ne ht_ge (Ne.symm ht_ne)

private lemma forall_gt_le_of_ae_le {t₀ : ℝ} {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi t₀)) (hg : ContinuousOn g (Ioi t₀))
    (hae : ∀ᵐ s ∂volume.restrict (Ici t₀), f s ≤ g s) :
    ∀ t > t₀, f t ≤ g t := by
  intro t ht
  by_contra hnot
  push Not at hnot
  let U : Set ℝ := Ioi t₀ ∩ (fun s ↦ f s - g s) ⁻¹' Ioi 0
  have hU_open : IsOpen U := (hf.sub hg).isOpen_inter_preimage isOpen_Ioi isOpen_Ioi
  have htU : t ∈ U := ⟨ht, sub_pos.mpr hnot⟩
  have hpos_vol : 0 < volume U := hU_open.measure_pos volume ⟨t, htU⟩
  have hae' : ∀ᵐ s, s ∈ Ici t₀ → f s ≤ g s := (ae_restrict_iff' measurableSet_Ici).mp hae
  have hnull : volume U = 0 := by
    refine measure_mono_null (fun s hs ↦ ?_) (ae_iff.mp hae')
    exact fun himp ↦ (not_le_of_gt (sub_pos.mp hs.2)) (himp (le_of_lt hs.1))
  exact hpos_vol.ne' hnull

/-- Parameter condition `(C8)`:
$\alpha(t) = \mathcal{O}\bigl(\frac{\dot{m}(t)}{m(t)}\bigr)$,
$\beta(t) = \mathcal{O}\bigl(\frac{m(t)}{\dot{m}(t)}\bigr)$,
$b(t) = \mathcal{O}(1)$ as $t \to +\infty$, and
$b(t)^2 \le C_b \frac{\dot{m}(t)\mathcal{W}_T(t)}{m(t)^3}$ almost everywhere on $[t_0, +\infty)$
for some $C_b > 0$. -/
def ConditionC8 (ρ ν t₀ : ℝ) (lam γ α β b a m c : ℝ → ℝ) : Prop :=
  α =O[atTop] (fun t ↦ deriv m t / m t) ∧
    β =O[atTop] (fun t ↦ m t / deriv m t) ∧
    b =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) ∧
    ∃ Cb : ℝ, 0 < Cb ∧ ∀ᵐ t ∂volume.restrict (Ici t₀),
      b t ^ 2 ≤ Cb * (deriv m t * shdsWeightT ρ ν lam γ α β b a m c t / m t ^ 3)

/-- Definitional unfolding of `ConditionC8`. -/
theorem conditionC8_def (ρ ν t₀ : ℝ) (lam γ α β b a m c : ℝ → ℝ) :
    ConditionC8 ρ ν t₀ lam γ α β b a m c =
      (α =O[atTop] (fun t ↦ deriv m t / m t) ∧
        β =O[atTop] (fun t ↦ m t / deriv m t) ∧
        b =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) ∧
        ∃ Cb : ℝ, 0 < Cb ∧ ∀ᵐ t ∂volume.restrict (Ici t₀),
          b t ^ 2 ≤ Cb * (deriv m t * shdsWeightT ρ ν lam γ α β b a m c t / m t ^ 3)) := rfl

/-- Equivalence characterization of `ConditionC8`. -/
@[simp, grind =] theorem conditionC8_iff {ρ ν t₀ : ℝ} {lam γ α β b a m c : ℝ → ℝ} :
    ConditionC8 ρ ν t₀ lam γ α β b a m c ↔
      α =O[atTop] (fun t ↦ deriv m t / m t) ∧
        β =O[atTop] (fun t ↦ m t / deriv m t) ∧
        b =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) ∧
        ∃ Cb : ℝ, 0 < Cb ∧ ∀ᵐ t ∂volume.restrict (Ici t₀),
          b t ^ 2 ≤ Cb * (deriv m t * shdsWeightT ρ ν lam γ α β b a m c t / m t ^ 3) := Iff.rfl

/-- Sufficient pointwise criterion on $(t_0, +\infty)$ for `ConditionC8`. -/
theorem conditionC8_of_forall {ρ ν t₀ Cb : ℝ} {lam γ α β b a m c : ℝ → ℝ}
    (hα : α =O[atTop] (fun t ↦ deriv m t / m t))
    (hβ : β =O[atTop] (fun t ↦ m t / deriv m t))
    (hb : b =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)))
    (hCb_pos : 0 < Cb)
    (hb_sq : ∀ t > t₀,
      b t ^ 2 ≤ Cb * (deriv m t * shdsWeightT ρ ν lam γ α β b a m c t / m t ^ 3)) :
    ConditionC8 ρ ν t₀ lam γ α β b a m c := by
  refine ⟨hα, hβ, hb, Cb, hCb_pos, ?_⟩
  filter_upwards [ae_gt_of_restrict_Ici t₀] with t ht using hb_sq t ht

/-- Parameter condition `(C9)`: quadratic scaling lower bound
$\lambda(t) \ge C_\lambda m(t)^2$ almost everywhere on $[t_0, +\infty)$ for some
$C_\lambda > 0$. -/
def ConditionC9 (t₀ : ℝ) (lam m : ℝ → ℝ) : Prop :=
  ∃ Clam : ℝ, 0 < Clam ∧ ∀ᵐ t ∂volume.restrict (Ici t₀), Clam * m t ^ 2 ≤ lam t

/-- Definitional unfolding of `ConditionC9`. -/
theorem conditionC9_def (t₀ : ℝ) (lam m : ℝ → ℝ) :
    ConditionC9 t₀ lam m =
      (∃ Clam : ℝ, 0 < Clam ∧ ∀ᵐ t ∂volume.restrict (Ici t₀), Clam * m t ^ 2 ≤ lam t) := rfl

/-- Equivalence characterization of `ConditionC9`. -/
@[simp, grind =] theorem conditionC9_iff {t₀ : ℝ} {lam m : ℝ → ℝ} :
    ConditionC9 t₀ lam m ↔
      ∃ Clam : ℝ, 0 < Clam ∧ ∀ᵐ t ∂volume.restrict (Ici t₀), Clam * m t ^ 2 ≤ lam t := Iff.rfl

/-- Sufficient pointwise criterion on $(t_0, +\infty)$ for `ConditionC9`. -/
theorem conditionC9_of_forall {t₀ Clam : ℝ} {lam m : ℝ → ℝ} (hClam : 0 < Clam)
    (h : ∀ t > t₀, Clam * m t ^ 2 ≤ lam t) : ConditionC9 t₀ lam m := by
  refine ⟨Clam, hClam, ?_⟩
  filter_upwards [ae_gt_of_restrict_Ici t₀] with t ht using h t ht

/-- Under `AssumptionH1Core` and `LyapunovFuncReg`, continuity of $\lambda$ and $m$ upgrades the
almost-everywhere bound in `ConditionC9` to every $t > t_0$. -/
theorem ConditionC9.forall_gt_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H} {lam γ a m c : ℝ → ℝ}
    (hC9 : ConditionC9 t₀ lam m) (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hReg : LyapunovFuncReg t₀ a m c) :
    ∃ Clam : ℝ, 0 < Clam ∧ ∀ t > t₀, Clam * m t ^ 2 ≤ lam t := by
  obtain ⟨Clam, hClam_pos, hae⟩ := hC9
  have hm_cont : ContinuousOn (fun t ↦ Clam * m t ^ 2) (Ioi t₀) :=
    continuousOn_const.mul ((hReg.contDiffOn_m.continuousOn.mono Ioi_subset_Ici_self).pow 2)
  have hlam_cont : ContinuousOn lam (Ioi t₀) :=
    hH1.2.2.2.1.continuousOn.mono Ioi_subset_Ici_self
  exact ⟨Clam, hClam_pos, forall_gt_le_of_ae_le hm_cont hlam_cont hae⟩

/-- Parameter condition `(C10)`: dissipation-weight lower bounds
$\mathcal{W}_v(t) \ge C_v m(t)\dot{m}(t)$ and $\mathcal{W}_T(t) \ge C_T m(t)^2\dot{m}(t)$ almost
everywhere on $[t_0, +\infty)$ for some $C_v, C_T > 0$. -/
def ConditionC10 (ρ ν t₀ : ℝ) (lam γ α β b a m c : ℝ → ℝ) : Prop :=
  ∃ Cv CT : ℝ, 0 < Cv ∧ 0 < CT ∧ ∀ᵐ t ∂volume.restrict (Ici t₀),
    Cv * (m t * deriv m t) ≤ shdsWeightV α a m t ∧
      CT * (m t ^ 2 * deriv m t) ≤ shdsWeightT ρ ν lam γ α β b a m c t

/-- Definitional unfolding of `ConditionC10`. -/
theorem conditionC10_def (ρ ν t₀ : ℝ) (lam γ α β b a m c : ℝ → ℝ) :
    ConditionC10 ρ ν t₀ lam γ α β b a m c =
      (∃ Cv CT : ℝ, 0 < Cv ∧ 0 < CT ∧ ∀ᵐ t ∂volume.restrict (Ici t₀),
        Cv * (m t * deriv m t) ≤ shdsWeightV α a m t ∧
          CT * (m t ^ 2 * deriv m t) ≤ shdsWeightT ρ ν lam γ α β b a m c t) := rfl

/-- Equivalence characterization of `ConditionC10`. -/
@[simp, grind =] theorem conditionC10_iff {ρ ν t₀ : ℝ} {lam γ α β b a m c : ℝ → ℝ} :
    ConditionC10 ρ ν t₀ lam γ α β b a m c ↔
      ∃ Cv CT : ℝ, 0 < Cv ∧ 0 < CT ∧ ∀ᵐ t ∂volume.restrict (Ici t₀),
        Cv * (m t * deriv m t) ≤ shdsWeightV α a m t ∧
          CT * (m t ^ 2 * deriv m t) ≤ shdsWeightT ρ ν lam γ α β b a m c t := Iff.rfl

/-- Sufficient pointwise criterion on $(t_0, +\infty)$ for `ConditionC10`. -/
theorem conditionC10_of_forall {ρ ν t₀ Cv CT : ℝ} {lam γ α β b a m c : ℝ → ℝ}
    (hCv : 0 < Cv) (hCT : 0 < CT)
    (h : ∀ t > t₀, Cv * (m t * deriv m t) ≤ shdsWeightV α a m t ∧
      CT * (m t ^ 2 * deriv m t) ≤ shdsWeightT ρ ν lam γ α β b a m c t) :
    ConditionC10 ρ ν t₀ lam γ α β b a m c := by
  refine ⟨Cv, CT, hCv, hCT, ?_⟩
  filter_upwards [ae_gt_of_restrict_Ici t₀] with t ht using h t ht

/-- Parameter condition `(C11)`:
$\liminf_{t \to +\infty} \frac{m(t)\mathcal{W}_T(t)}{\dot{m}(t)\lambda(t)^2} > 0$ in
$\overline{\mathbb{R}}$, avoiding real supremum junk values when the ratio diverges to $+\infty$. -/
def ConditionC11 (ρ ν : ℝ) (lam γ α β b a m c : ℝ → ℝ) : Prop :=
  (0 : EReal) < Filter.liminf
    (fun t ↦ ((m t * shdsWeightT ρ ν lam γ α β b a m c t / (deriv m t * lam t ^ 2) : ℝ) : EReal))
    atTop

/-- Definitional unfolding of `ConditionC11`. -/
theorem conditionC11_def (ρ ν : ℝ) (lam γ α β b a m c : ℝ → ℝ) :
    ConditionC11 ρ ν lam γ α β b a m c =
      ((0 : EReal) < Filter.liminf
        (fun t ↦
          ((m t * shdsWeightT ρ ν lam γ α β b a m c t / (deriv m t * lam t ^ 2) : ℝ) : EReal))
        atTop) := rfl

/-- Equivalence characterization of `ConditionC11`. -/
@[simp, grind =] theorem conditionC11_iff {ρ ν : ℝ} {lam γ α β b a m c : ℝ → ℝ} :
    ConditionC11 ρ ν lam γ α β b a m c ↔
      (0 : EReal) < Filter.liminf
        (fun t ↦
          ((m t * shdsWeightT ρ ν lam γ α β b a m c t / (deriv m t * lam t ^ 2) : ℝ) : EReal))
        atTop := Iff.rfl

/-- Real eventual-lower-bound characterization of `ConditionC11`:
`ConditionC11` holds if and only if there exists a positive real constant $w > 0$ such that
$w \le \frac{m(t)\mathcal{W}_T(t)}{\dot{m}(t)\lambda(t)^2}$ eventually as $t \to +\infty$. -/
theorem conditionC11_iff_exists_eventually_ge {ρ ν : ℝ} {lam γ α β b a m c : ℝ → ℝ} :
    ConditionC11 ρ ν lam γ α β b a m c ↔
      ∃ w : ℝ, 0 < w ∧ ∀ᶠ t in atTop,
        w ≤ m t * shdsWeightT ρ ν lam γ α β b a m c t / (deriv m t * lam t ^ 2) := by
  let q : ℝ → ℝ := fun t ↦ m t * shdsWeightT ρ ν lam γ α β b a m c t / (deriv m t * lam t ^ 2)
  rw [conditionC11_iff, Filter.liminf_eq, lt_sSup_iff]
  constructor
  · rintro ⟨x, hx_ev, hx_pos⟩
    induction x using EReal.rec with
    | bot => exact (not_lt_bot hx_pos).elim
    | coe r =>
        refine ⟨r, EReal.coe_pos.mp hx_pos, ?_⟩
        filter_upwards [hx_ev] with t ht using EReal.coe_le_coe_iff.mp ht
    | top =>
        refine ⟨1, zero_lt_one, ?_⟩
        filter_upwards [hx_ev] with t ht
        exact EReal.coe_le_coe_iff.mp (le_trans (le_top : ((1 : ℝ) : EReal) ≤ ⊤) ht)
  · rintro ⟨w, hw_pos, hw_ev⟩
    refine ⟨(w : EReal), ?_, EReal.coe_pos.mpr hw_pos⟩
    filter_upwards [hw_ev] with t ht using EReal.coe_le_coe_iff.mpr ht

/-- Parameter condition `(C12)`:
$\lim_{t \to +\infty} (a(t)^2 + c(t)) = \ell > 0$ and
$\dot{\beta}(t) - b(t) = \mathcal{O}\bigl(\frac{\lambda(t)\dot{m}(t)}{m(t)^2}\bigr)$ as
$t \to +\infty$. -/
def ConditionC12 (lam β b a c m : ℝ → ℝ) : Prop :=
  (∃ ℓ : ℝ, 0 < ℓ ∧ Tendsto (fun t ↦ a t ^ 2 + c t) atTop (𝓝 ℓ)) ∧
    (fun t ↦ deriv β t - b t) =O[atTop] (fun t ↦ lam t * deriv m t / m t ^ 2)

/-- Definitional unfolding of `ConditionC12`. -/
theorem conditionC12_def (lam β b a c m : ℝ → ℝ) :
    ConditionC12 lam β b a c m =
      ((∃ ℓ : ℝ, 0 < ℓ ∧ Tendsto (fun t ↦ a t ^ 2 + c t) atTop (𝓝 ℓ)) ∧
        (fun t ↦ deriv β t - b t) =O[atTop] (fun t ↦ lam t * deriv m t / m t ^ 2)) := rfl

/-- Equivalence characterization of `ConditionC12`. -/
@[simp, grind =] theorem conditionC12_iff {lam β b a c m : ℝ → ℝ} :
    ConditionC12 lam β b a c m ↔
      (∃ ℓ : ℝ, 0 < ℓ ∧ Tendsto (fun t ↦ a t ^ 2 + c t) atTop (𝓝 ℓ)) ∧
        (fun t ↦ deriv β t - b t) =O[atTop] (fun t ↦ lam t * deriv m t / m t ^ 2) := Iff.rfl

end ParameterConditions

/-! ### 2. Accelerated trajectory, velocity, acceleration, and operator residual rates -/

private lemma continuousOn_deriv_m_of_gt {t₀ t₁ : ℝ} {a m c : ℝ → ℝ}
    (hReg : LyapunovFuncReg t₀ a m c) (ht₁ : t₀ < t₁) :
    ContinuousOn (deriv m) (Ici t₁) := by
  refine ((hReg.contDiffOn_m.continuousOn_derivWithin (uniqueDiffOn_Ici t₀) le_rfl).mono
    (Ici_subset_Ici.mpr ht₁.le)).congr fun s hs ↦ ?_
  exact (derivWithin_of_mem_nhds (Ici_mem_nhds (lt_of_lt_of_le ht₁ hs))).symm

private lemma continuousOn_deriv_div_m_of_gt {t₀ t₁ : ℝ} {a m c : ℝ → ℝ}
    (hReg : LyapunovFuncReg t₀ a m c) (ht₁ : t₀ < t₁) :
    ContinuousOn (fun t ↦ deriv m t / m t) (Ici t₁) :=
  (continuousOn_deriv_m_of_gt hReg ht₁).div
    (hReg.contDiffOn_m.continuousOn.mono (Ici_subset_Ici.mpr ht₁.le))
    fun _ hs ↦ (hReg.m_pos (le_trans ht₁.le hs)).ne'

section AcceleratedRates

private lemma isBigO_atTop_inf_ae_of_ae_restrict_Ici {t₁ C : ℝ} {f g : ℝ → ℝ}
    (hg_nn : ∀ t ∈ Ici t₁, 0 ≤ g t)
    (hae : ∀ᵐ t ∂volume.restrict (Ici t₁), |f t| ≤ C * g t) :
    f =O[atTop ⊓ ae volume] g := by
  refine Asymptotics.IsBigO.of_bound C ?_
  have hae_imp : ∀ᵐ t ∂volume, t ∈ Ici t₁ → |f t| ≤ C * g t :=
    (ae_restrict_iff' measurableSet_Ici).mp hae
  have hat : ∀ᶠ t in atTop, t ∈ Ici t₁ := eventually_ge_atTop t₁
  filter_upwards [hat.filter_mono inf_le_left, hae_imp.filter_mono inf_le_right] with t ht himp
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (hg_nn t ht)]
  exact himp ht

private lemma isLittleO_inv_of_tendsto_mul_zero {t₀ : ℝ} {f g : ℝ → ℝ}
    (hf_nn : ∀ t ∈ Ici t₀, 0 ≤ f t) (hg_pos : ∀ t ∈ Ici t₀, 0 < g t)
    (hlim : Tendsto (fun t ↦ g t * f t) atTop (𝓝 0)) :
    f =o[atTop] (fun t ↦ 1 / g t) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [eventually_ge_atTop t₀, (tendsto_order.mp hlim).2 c hc] with t ht hlt
  have hg := hg_pos t ht
  rw [Real.norm_of_nonneg (hf_nn t ht), Real.norm_of_nonneg (one_div_nonneg.mpr hg.le),
    mul_one_div, le_div_iff₀' hg]
  exact hlt.le

private lemma isLocallyACOnIci_congr {E : Type*} [PseudoMetricSpace E] {t₀ : ℝ} {f g : ℝ → E}
    (hf : IsLocallyACOnIci t₀ f) (hEq : EqOn f g (Ici t₀)) : IsLocallyACOnIci t₀ g :=
  fun T hT ↦ (hf T hT).congr fun _ ht ↦ hEq (uIcc_of_le hT.le ▸ ht).1

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Almost-everywhere asymptotic acceleration bound
$\|\ddot{x}(t)\| \le C \frac{\dot{m}(t)}{m(t)^2}$ on $[t_1, +\infty)$ for some $t_1 > t_0$ under
Assumptions `(H1)`–`(H3)` and conditions `(C1)`–`(C9)`. -/
theorem ae_norm_deriv_deriv_x_le {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b a m c : ℝ → ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH2 : AssumptionH2 A B) (hH3 : AssumptionH3 t₀ α β b) (hReg : LyapunovFuncReg t₀ a m c)
    (hC1 : ConditionC1 t₀ α a m c) (hC2 : ConditionC2 ρ ν t₀ lam γ α β b a m c)
    (hC3 : ConditionC3 t₀ a c) (hC4 : ConditionC4 t₀ c) (hC5 : ConditionC5 t₀ lam β a m)
    (hC6 : ConditionC6 t₀ γ m) (hC7 : ConditionC7 lam γ m)
    (hC8 : ConditionC8 ρ ν t₀ lam γ α β b a m c) (hC9 : ConditionC9 t₀ lam m)
    (hSol : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x) :
    ∃ t₁ > t₀, ∃ C > 0, ∀ᵐ t ∂volume.restrict (Ici t₁),
      ‖deriv (deriv x) t‖ ≤ C * (deriv m t / m t ^ 2) := by
  obtain ⟨Cx, hCx_pos, hCx⟩ :=
    exists_norm_derivWithin_x_le_div_m hH1 hH2 hH3 hReg hC1 hC2 hC3 hC4 hC5 hSol
  obtain ⟨CT, hCT_pos, hCT⟩ :=
    exists_norm_splittingOp_le_div_lam hH1 hH2 hH3 hReg hC1 hC2 hC3 hC4 hSol
  obtain ⟨tdT, htdT_gt, CdT, hCdT_pos, hdT_ae⟩ :=
    ae_norm_deriv_splittingOp_le hH1 hH2 hH3 hReg hC1 hC2 hC3 hC4 hC5 hC6 hC7 hSol
  obtain ⟨m'Low, _, hm'_pos, hm_bounds⟩ := hC6.deriv_m_bounds_of_gt hReg.contDiffOn_m
  obtain ⟨Clam, hClam_pos, hClam_le⟩ := hC9.forall_gt_le hH1 hReg
  obtain ⟨Cα, hCα_ev⟩ := hC8.1.bound
  obtain ⟨Cβ, hCβ_ev⟩ := hC8.2.1.bound
  obtain ⟨Cb, hCb_ev⟩ := hC8.2.2.1.bound
  obtain ⟨tα, htα⟩ := eventually_atTop.mp hCα_ev
  obtain ⟨tβ, htβ⟩ := eventually_atTop.mp hCβ_ev
  obtain ⟨tb, htb⟩ := eventually_atTop.mp hCb_ev
  let t₁ : ℝ := max tdT (max tα (max tβ tb))
  have ht₁_gt : t₀ < t₁ := lt_of_lt_of_le htdT_gt (le_max_left _ _)
  let Cα' : ℝ := max Cα 0
  let Cβ' : ℝ := max Cβ 0
  let Cb' : ℝ := max Cb 0
  have hCα'_nn : 0 ≤ Cα' := le_max_right Cα 0
  have hCβ'_nn : 0 ≤ Cβ' := le_max_right Cβ 0
  have hCb'_nn : 0 ≤ Cb' := le_max_right Cb 0
  let C : ℝ := Cα' * Cx + (Cβ' * CdT + Cb' * CT) / (Clam * m'Low) + 1
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  refine ⟨t₁, ht₁_gt, C, hC_pos, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ici,
    ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr (le_max_left _ _)) hdT_ae,
    ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr ht₁_gt.le) hSol.ae_ode_deriv]
    with t ht_Ici1 hdT_t hode_t
  have ht_gt : t₀ < t := lt_of_lt_of_le ht₁_gt ht_Ici1
  have ht_Ici0 : t ∈ Ici t₀ := ht_gt.le
  have hm_pos : 0 < m t := hReg.m_pos ht_Ici0
  have hdm_ge : m'Low ≤ deriv m t := (hm_bounds t ht_gt).1
  have hdm_pos : 0 < deriv m t := lt_of_lt_of_le hm'_pos hdm_ge
  have hlam_pos : 0 < lam t := hH1.lam_pos ht_Ici0
  have hddx_eq : deriv (deriv x) t = -(α t • deriv x t +
      β t • deriv (fun s ↦ splittingOp A B (lam s) (γ s) (x s)) t +
      b t • splittingOp A B (lam t) (γ t) (x t)) :=
    eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hode_t)
  have htri : ‖deriv (deriv x) t‖ ≤ |α t| * ‖deriv x t‖ +
      |β t| * ‖deriv (fun s ↦ splittingOp A B (lam s) (γ s) (x s)) t‖ +
      |b t| * ‖splittingOp A B (lam t) (γ t) (x t)‖ := by
    rw [hddx_eq, norm_neg]
    have h1 := norm_add_le
      (α t • deriv x t + β t • deriv (fun s ↦ splittingOp A B (lam s) (γ s) (x s)) t)
      (b t • splittingOp A B (lam t) (γ t) (x t))
    have h2 := norm_add_le (α t • deriv x t)
      (β t • deriv (fun s ↦ splittingOp A B (lam s) (γ s) (x s)) t)
    simp only [norm_smul, Real.norm_eq_abs] at h1 h2
    linarith
  have hα_le : |α t| ≤ Cα' * (deriv m t / m t) := by
    have hb := htα t (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht_Ici1)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (div_pos hdm_pos hm_pos).le] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left Cα 0) (div_pos hdm_pos hm_pos).le)
  have hβ_le : |β t| ≤ Cβ' * (m t / deriv m t) := by
    have hb := htβ t
      (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
        ht_Ici1)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (div_pos hm_pos hdm_pos).le] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left Cβ 0) (div_pos hm_pos hdm_pos).le)
  have hb_le : |b t| ≤ Cb' := by
    have hb := htb t
      (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
        ht_Ici1)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg zero_le_one, mul_one] at hb
    exact hb.trans (le_max_left Cb 0)
  have hdx_le : ‖deriv x t‖ ≤ Cx / m t := by
    rw [← hSol.derivWithin_eq_deriv_of_gt ht_gt, le_div_iff₀ hm_pos, mul_comm]
    exact hCx t ht_Ici0
  have hterm1 : |α t| * ‖deriv x t‖ ≤ (Cα' * Cx) * (deriv m t / m t ^ 2) := by
    calc |α t| * ‖deriv x t‖
        ≤ (Cα' * (deriv m t / m t)) * (Cx / m t) :=
          mul_le_mul hα_le hdx_le (norm_nonneg _) (mul_nonneg hCα'_nn (div_pos hdm_pos hm_pos).le)
      _ = (Cα' * Cx) * (deriv m t / m t ^ 2) := by field_simp [hm_pos.ne']
  have hterm2 : |β t| * ‖deriv (fun s ↦ splittingOp A B (lam s) (γ s) (x s)) t‖ ≤
      (Cβ' * CdT) * (1 / lam t) := by
    calc |β t| * ‖deriv (fun s ↦ splittingOp A B (lam s) (γ s) (x s)) t‖
        ≤ (Cβ' * (m t / deriv m t)) * (CdT * (deriv m t / (m t * lam t))) :=
          mul_le_mul hβ_le hdT_t (norm_nonneg _) (mul_nonneg hCβ'_nn (div_pos hm_pos hdm_pos).le)
      _ = (Cβ' * CdT) * (1 / lam t) := by field_simp [hm_pos.ne', hdm_pos.ne', hlam_pos.ne']
  have hterm3 : |b t| * ‖splittingOp A B (lam t) (γ t) (x t)‖ ≤ (Cb' * CT) * (1 / lam t) := by
    calc |b t| * ‖splittingOp A B (lam t) (γ t) (x t)‖
        ≤ Cb' * (CT / lam t) := mul_le_mul hb_le (hCT t ht_Ici0) (norm_nonneg _) hCb'_nn
      _ = (Cb' * CT) * (1 / lam t) := by ring
  have hinv_lam : 1 / lam t ≤ (1 / (Clam * m'Low)) * (deriv m t / m t ^ 2) := by
    have h1 : 1 / lam t ≤ 1 / (Clam * m t ^ 2) :=
      one_div_le_one_div_of_le (mul_pos hClam_pos (sq_pos_of_pos hm_pos)) (hClam_le t ht_gt)
    have h2 : 1 / (Clam * m t ^ 2) ≤ (deriv m t / m'Low) / (Clam * m t ^ 2) :=
      div_le_div_of_nonneg_right ((one_le_div hm'_pos).mpr hdm_ge)
        (mul_pos hClam_pos (sq_pos_of_pos hm_pos)).le
    exact h1.trans (by
      simpa only [show (deriv m t / m'Low) / (Clam * m t ^ 2) =
        (1 / (Clam * m'Low)) * (deriv m t / m t ^ 2) by
        field_simp [hm'_pos.ne', hClam_pos.ne', hm_pos.ne']] using h2)
  have hterm23 : (Cβ' * CdT + Cb' * CT) * (1 / lam t) ≤
      ((Cβ' * CdT + Cb' * CT) / (Clam * m'Low)) * (deriv m t / m t ^ 2) := by
    calc (Cβ' * CdT + Cb' * CT) * (1 / lam t)
        ≤ (Cβ' * CdT + Cb' * CT) * ((1 / (Clam * m'Low)) * (deriv m t / m t ^ 2)) :=
          mul_le_mul_of_nonneg_left hinv_lam (by positivity)
      _ = ((Cβ' * CdT + Cb' * CT) / (Clam * m'Low)) * (deriv m t / m t ^ 2) := by ring
  have hextra : 0 ≤ 1 * (deriv m t / m t ^ 2) := by
    rw [one_mul]; exact div_nonneg hdm_pos.le (sq_nonneg _)
  dsimp only [C]
  linarith [show (Cα' * Cx + (Cβ' * CdT + Cb' * CT) / (Clam * m'Low) + 1) *
        (deriv m t / m t ^ 2) =
      (Cα' * Cx) * (deriv m t / m t ^ 2) +
        ((Cβ' * CdT + Cb' * CT) / (Clam * m'Low)) * (deriv m t / m t ^ 2) +
        1 * (deriv m t / m t ^ 2) by ring]

/-- Almost-everywhere asymptotic acceleration bound expressed in terms of
`deriv (derivWithin x (Ici t₀))`. -/
theorem ae_norm_deriv_derivWithin_x_le {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b a m c : ℝ → ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH2 : AssumptionH2 A B) (hH3 : AssumptionH3 t₀ α β b) (hReg : LyapunovFuncReg t₀ a m c)
    (hC1 : ConditionC1 t₀ α a m c) (hC2 : ConditionC2 ρ ν t₀ lam γ α β b a m c)
    (hC3 : ConditionC3 t₀ a c) (hC4 : ConditionC4 t₀ c) (hC5 : ConditionC5 t₀ lam β a m)
    (hC6 : ConditionC6 t₀ γ m) (hC7 : ConditionC7 lam γ m)
    (hC8 : ConditionC8 ρ ν t₀ lam γ α β b a m c) (hC9 : ConditionC9 t₀ lam m)
    (hSol : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x) :
    ∃ t₁ > t₀, ∃ C > 0, ∀ᵐ t ∂volume.restrict (Ici t₁),
      ‖deriv (derivWithin x (Ici t₀)) t‖ ≤ C * (deriv m t / m t ^ 2) := by
  obtain ⟨t₁, ht₁_gt, C, hC_pos, hae⟩ :=
    ae_norm_deriv_deriv_x_le hH1 hH2 hH3 hReg hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hC9 hSol
  refine ⟨t₁, ht₁_gt, C, hC_pos, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ici, hae] with t ht hbound
  rwa [hSol.deriv_derivWithin_eq_deriv_deriv_of_gt (lt_of_lt_of_le ht₁_gt ht)]

/-- Filter-asymptotic acceleration rate
$\|\ddot{x}(t)\| = \mathcal{O}\bigl(\frac{\dot{m}(t)}{m(t)^2}\bigr)$ almost everywhere as
$t \to +\infty$ under Assumptions `(H1)`–`(H3)` and conditions `(C1)`–`(C9)`. -/
theorem isBigO_ae_deriv_deriv_x {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b a m c : ℝ → ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH2 : AssumptionH2 A B) (hH3 : AssumptionH3 t₀ α β b) (hReg : LyapunovFuncReg t₀ a m c)
    (hC1 : ConditionC1 t₀ α a m c) (hC2 : ConditionC2 ρ ν t₀ lam γ α β b a m c)
    (hC3 : ConditionC3 t₀ a c) (hC4 : ConditionC4 t₀ c) (hC5 : ConditionC5 t₀ lam β a m)
    (hC6 : ConditionC6 t₀ γ m) (hC7 : ConditionC7 lam γ m)
    (hC8 : ConditionC8 ρ ν t₀ lam γ α β b a m c) (hC9 : ConditionC9 t₀ lam m)
    (hSol : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x) :
    (fun t ↦ ‖deriv (deriv x) t‖) =O[atTop ⊓ ae volume] (fun t ↦ deriv m t / m t ^ 2) := by
  obtain ⟨t₁, ht₁_gt, C, _, hae⟩ :=
    ae_norm_deriv_deriv_x_le hH1 hH2 hH3 hReg hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hC9 hSol
  obtain ⟨m'Low, _, hm'_pos, hm_bounds⟩ := hC6.deriv_m_bounds_of_gt hReg.contDiffOn_m
  refine isBigO_atTop_inf_ae_of_ae_restrict_Ici (t₁ := t₁) (C := C) (fun t ht ↦ ?_) ?_
  · exact div_nonneg (lt_of_lt_of_le hm'_pos (hm_bounds t (lt_of_lt_of_le ht₁_gt ht)).1).le
      (sq_nonneg _)
  · filter_upwards [hae] with t ht
    rwa [abs_of_nonneg (norm_nonneg _)]

/-- Global weighted squared-velocity integrability
$\int_{t_0}^{+\infty} m(t)\dot{m}(t)\|\dot{x}(t)\|^2\,dt < +\infty$ along any strong global
solution under Assumptions `(H1)`–`(H3)` and conditions `(C1)`–`(C4)`, `(C6)`, and
`(C8)`–`(C11)`. -/
theorem integrableOn_m_mul_deriv_m_norm_deriv_x_sq {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H}
    {B : H → H} {lam γ α β b a m c : ℝ → ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH2 : AssumptionH2 A B) (hH3 : AssumptionH3 t₀ α β b) (hReg : LyapunovFuncReg t₀ a m c)
    (hC1 : ConditionC1 t₀ α a m c) (hC2 : ConditionC2 ρ ν t₀ lam γ α β b a m c)
    (hC3 : ConditionC3 t₀ a c) (hC4 : ConditionC4 t₀ c) (hC6 : ConditionC6 t₀ γ m)
    (hC8 : ConditionC8 ρ ν t₀ lam γ α β b a m c) (hC9 : ConditionC9 t₀ lam m)
    (hC10 : ConditionC10 ρ ν t₀ lam γ α β b a m c)
    (hC11 : ConditionC11 ρ ν lam γ α β b a m c)
    (hSol : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x) :
    IntegrableOn (fun t ↦ m t * deriv m t * ‖derivWithin x (Ici t₀) t‖ ^ 2) (Ici t₀) volume := by
  obtain ⟨xBar, hxBar⟩ := hH2
  obtain ⟨-, -, -, hint_T, hint_v⟩ :=
    lyapunovEnergy_bounds_and_integrable hH1 hH3 hReg hC1 hC2 hC3 hC4 hSol hxBar
  obtain ⟨m'Low, _, hm'_pos, hm_bounds⟩ := hC6.deriv_m_bounds_of_gt hReg.contDiffOn_m
  obtain ⟨Clam, hClam_pos, hClam_le⟩ := hC9.forall_gt_le hH1 hReg
  obtain ⟨Cv, _, hCv_pos, -, hC10_ae⟩ := hC10
  obtain ⟨w, hw_pos, hw_ev⟩ := conditionC11_iff_exists_eventually_ge.mp hC11
  obtain ⟨kβ, hkβ_ev⟩ := hC8.2.1.bound
  obtain ⟨tw, htw⟩ := eventually_atTop.mp hw_ev
  obtain ⟨tβ, htβ⟩ := eventually_atTop.mp hkβ_ev
  let t₁ : ℝ := max (t₀ + 1) (max tw tβ)
  have ht₁_gt : t₀ < t₁ := lt_of_lt_of_le (lt_add_one t₀) (le_max_left _ _)
  let g : ℝ → ℝ := fun t ↦ m t * deriv m t * ‖derivWithin x (Ici t₀) t‖ ^ 2
  have hg_Icc : IntegrableOn g (Icc t₀ t₁) volume := by
    have hcont : ContinuousOn
        (fun t ↦ m t * derivWithin m (Ici t₀) t * ‖derivWithin x (Ici t₀) t‖ ^ 2)
        (Icc t₀ t₁) :=
      ((hReg.contDiffOn_m.continuousOn.mono Icc_subset_Ici_self).mul
        ((hReg.contDiffOn_m.continuousOn_derivWithin (uniqueDiffOn_Ici t₀) le_rfl).mono
          Icc_subset_Ici_self)).mul
        (((hSol.2.1.continuousOn.mono Icc_subset_Ici_self).norm).pow 2)
    refine hcont.integrableOn_Icc.congr_fun_ae ?_
    have hne : ∀ᵐ t : ℝ, t ≠ t₀ := by simp [ae_iff, measure_singleton]
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Icc] with t ht_ne ht_mem
    have ht_gt : t₀ < t := lt_of_le_of_ne ht_mem.1 (Ne.symm ht_ne)
    dsimp only [g]
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht_gt)]
  have hg_Ici1 : IntegrableOn g (Ici t₁) volume := by
    let kβ' : ℝ := max kβ 0
    have hkβ'_nn : 0 ≤ kβ' := le_max_right kβ 0
    let K₁ : ℝ := w * Clam ^ 2
    have hK₁_pos : 0 < K₁ := by dsimp only [K₁]; positivity
    let K₀ : ℝ := 2 * kβ' ^ 2 / (K₁ * m'Low ^ 2)
    have hdom_int : IntegrableOn
        (fun t ↦ (2 / Cv) * (shdsWeightV α a m t * ‖shdsVelocityV t₀ A B lam γ β x t‖ ^ 2) +
          K₀ * (shdsWeightT ρ ν lam γ α β b a m c t *
            ‖splittingOp A B (lam t) (γ t) (x t)‖ ^ 2)) (Ici t₁) volume :=
      ((hint_v.mono_set (Ici_subset_Ici.mpr ht₁_gt.le)).const_mul (2 / Cv)).add
        ((hint_T.mono_set (Ici_subset_Ici.mpr ht₁_gt.le)).const_mul K₀)
    have hg_cont : ContinuousOn g (Ici t₁) :=
      ((hReg.contDiffOn_m.continuousOn.mono (Ici_subset_Ici.mpr ht₁_gt.le)).mul
        (continuousOn_deriv_m_of_gt hReg ht₁_gt)).mul
        (((hSol.2.1.continuousOn.mono (Ici_subset_Ici.mpr ht₁_gt.le)).norm).pow 2)
    refine hdom_int.mono' (hg_cont.aestronglyMeasurable measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici,
      ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr ht₁_gt.le)
        (hC10_ae.mono fun _ h ↦ h.1)]
      with t ht_Ici1 hWv_ge
    have ht_gt : t₀ < t := lt_of_lt_of_le ht₁_gt ht_Ici1
    have ht_Ici0 : t ∈ Ici t₀ := ht_gt.le
    have hm_pos : 0 < m t := hReg.m_pos ht_Ici0
    have hdm_ge : m'Low ≤ deriv m t := (hm_bounds t ht_gt).1
    have hdm_pos : 0 < deriv m t := lt_of_lt_of_le hm'_pos hdm_ge
    have hlam_pos : 0 < lam t := hH1.lam_pos ht_Ici0
    have hdx_sq : ‖derivWithin x (Ici t₀) t‖ ^ 2 ≤
        2 * ‖shdsVelocityV t₀ A B lam γ β x t‖ ^ 2 +
          2 * β t ^ 2 * ‖splittingOp A B (lam t) (γ t) (x t)‖ ^ 2 := by
      have hid : derivWithin x (Ici t₀) t =
          shdsVelocityV t₀ A B lam γ β x t - β t • splittingOp A B (lam t) (γ t) (x t) := by
        rw [shdsVelocityV_apply, add_sub_cancel_right]
      have htri := norm_sub_le (shdsVelocityV t₀ A B lam γ β x t)
        (β t • splittingOp A B (lam t) (γ t) (x t))
      rw [← hid, norm_smul, Real.norm_eq_abs] at htri
      set A₁ : ℝ := ‖shdsVelocityV t₀ A B lam γ β x t‖
      set A₂ : ℝ := |β t| * ‖splittingOp A B (lam t) (γ t) (x t)‖
      have hsq1 : ‖derivWithin x (Ici t₀) t‖ ^ 2 ≤ (A₁ + A₂) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hsq2 : (A₁ + A₂) ^ 2 ≤ 2 * A₁ ^ 2 + 2 * A₂ ^ 2 := by nlinarith [sq_nonneg (A₁ - A₂)]
      have hA₂_sq : A₂ ^ 2 = β t ^ 2 * ‖splittingOp A B (lam t) (γ t) (x t)‖ ^ 2 := by
        dsimp only [A₂]; rw [mul_pow, sq_abs]
      linarith
    have hpart_v : 2 * (m t * deriv m t) * ‖shdsVelocityV t₀ A B lam γ β x t‖ ^ 2 ≤
        (2 / Cv) * (shdsWeightV α a m t * ‖shdsVelocityV t₀ A B lam γ β x t‖ ^ 2) := by
      have h1 : m t * deriv m t ≤ shdsWeightV α a m t / Cv :=
        (le_div_iff₀' hCv_pos).mpr hWv_ge
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 zero_le_two)
        (sq_nonneg ‖shdsVelocityV t₀ A B lam γ β x t‖)
      linarith [show 2 * (shdsWeightV α a m t / Cv) * ‖shdsVelocityV t₀ A B lam γ β x t‖ ^ 2 =
        (2 / Cv) * (shdsWeightV α a m t * ‖shdsVelocityV t₀ A B lam γ β x t‖ ^ 2) by ring]
    have hβ_sq : β t ^ 2 ≤ kβ' ^ 2 * (m t / deriv m t) ^ 2 := by
      have hb := htβ t (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht_Ici1)
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (div_pos hm_pos hdm_pos).le] at hb
      have habs : |β t| ≤ kβ' * (m t / deriv m t) :=
        hb.trans (mul_le_mul_of_nonneg_right (le_max_left kβ 0) (div_pos hm_pos hdm_pos).le)
      have hsq := pow_le_pow_left₀ (abs_nonneg (β t)) habs 2
      rwa [sq_abs, mul_pow] at hsq
    have hWT_ge : K₁ * (m t ^ 3 * deriv m t) ≤ shdsWeightT ρ ν lam γ α β b a m c t := by
      have hw_t := htw t (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht_Ici1)
      have hden_pos : 0 < deriv m t * lam t ^ 2 := mul_pos hdm_pos (sq_pos_of_pos hlam_pos)
      have hw_mul : w * (deriv m t * lam t ^ 2) ≤
          m t * shdsWeightT ρ ν lam γ α β b a m c t := (le_div_iff₀ hden_pos).mp hw_t
      have hlam_sq : Clam ^ 2 * m t ^ 4 ≤ lam t ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ Clam * m t ^ 2) (hClam_le t ht_gt) 2
        linarith [show (Clam * m t ^ 2) ^ 2 = Clam ^ 2 * m t ^ 4 by ring]
      have hlhs : m t * (K₁ * (m t ^ 3 * deriv m t)) ≤ w * (deriv m t * lam t ^ 2) := by
        calc m t * (K₁ * (m t ^ 3 * deriv m t))
            = w * (deriv m t * (Clam ^ 2 * m t ^ 4)) := by dsimp only [K₁]; ring
          _ ≤ w * (deriv m t * lam t ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlam_sq hdm_pos.le) hw_pos.le
      exact le_of_mul_le_mul_left (hlhs.trans hw_mul) hm_pos
    have hcoef_T : 2 * (m t * deriv m t) * β t ^ 2 ≤
        K₀ * shdsWeightT ρ ν lam γ α β b a m c t := by
      have hm'_sq : m'Low ^ 2 ≤ deriv m t ^ 2 := pow_le_pow_left₀ hm'_pos.le hdm_ge 2
      calc 2 * (m t * deriv m t) * β t ^ 2
          ≤ 2 * (m t * deriv m t) * (kβ' ^ 2 * (m t / deriv m t) ^ 2) :=
            mul_le_mul_of_nonneg_left hβ_sq (by positivity)
        _ = 2 * kβ' ^ 2 * m t ^ 3 / deriv m t := by field_simp [hdm_pos.ne']
        _ = (2 * kβ' ^ 2 * m t ^ 3 * deriv m t) / deriv m t ^ 2 := by
            field_simp [hdm_pos.ne']
        _ ≤ (2 * kβ' ^ 2 * m t ^ 3 * deriv m t) / m'Low ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hm'_pos) hm'_sq
        _ = K₀ * (K₁ * (m t ^ 3 * deriv m t)) := by
            dsimp only [K₀]; field_simp [hK₁_pos.ne', hm'_pos.ne']
        _ ≤ K₀ * shdsWeightT ρ ν lam γ α β b a m c t :=
            mul_le_mul_of_nonneg_left hWT_ge (by dsimp only [K₀]; positivity)
    have hpart_T : 2 * (m t * deriv m t) * β t ^ 2 * ‖splittingOp A B (lam t) (γ t) (x t)‖ ^ 2 ≤
        K₀ * (shdsWeightT ρ ν lam γ α β b a m c t *
          ‖splittingOp A B (lam t) (γ t) (x t)‖ ^ 2) := by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_right hcoef_T (sq_nonneg ‖splittingOp A B (lam t) (γ t) (x t)‖)
    have hg_nn : 0 ≤ g t := by dsimp only [g]; positivity
    rw [Real.norm_of_nonneg hg_nn]
    have hm_mul := mul_le_mul_of_nonneg_left hdx_sq (mul_pos hm_pos hdm_pos).le
    dsimp only [g]
    linarith [show m t * deriv m t *
          (2 * ‖shdsVelocityV t₀ A B lam γ β x t‖ ^ 2 +
            2 * β t ^ 2 * ‖splittingOp A B (lam t) (γ t) (x t)‖ ^ 2) =
        2 * (m t * deriv m t) * ‖shdsVelocityV t₀ A B lam γ β x t‖ ^ 2 +
          2 * (m t * deriv m t) * β t ^ 2 *
            ‖splittingOp A B (lam t) (γ t) (x t)‖ ^ 2 by ring]
  change IntegrableOn g (Ici t₀) volume
  rw [← Icc_union_Ici_eq_Ici ht₁_gt.le]
  exact hg_Icc.union hg_Ici1

/-- Two-sided derivative formulation of global weighted squared-velocity integrability on
$[t_0, +\infty)$. -/
theorem integrableOn_m_mul_deriv_m_norm_twoSided_deriv_x_sq {ρ ν t₀ γMin γMax : ℝ}
    {A : H → Set H} {B : H → H} {lam γ α β b a m c : ℝ → ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH2 : AssumptionH2 A B) (hH3 : AssumptionH3 t₀ α β b) (hReg : LyapunovFuncReg t₀ a m c)
    (hC1 : ConditionC1 t₀ α a m c) (hC2 : ConditionC2 ρ ν t₀ lam γ α β b a m c)
    (hC3 : ConditionC3 t₀ a c) (hC4 : ConditionC4 t₀ c) (hC6 : ConditionC6 t₀ γ m)
    (hC8 : ConditionC8 ρ ν t₀ lam γ α β b a m c) (hC9 : ConditionC9 t₀ lam m)
    (hC10 : ConditionC10 ρ ν t₀ lam γ α β b a m c)
    (hC11 : ConditionC11 ρ ν lam γ α β b a m c)
    (hSol : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x) :
    IntegrableOn (fun t ↦ m t * deriv m t * ‖deriv x t‖ ^ 2) (Ici t₀) volume := by
  refine (integrableOn_m_mul_deriv_m_norm_deriv_x_sq hH1 hH2 hH3 hReg hC1 hC2 hC3 hC4 hC6 hC8
    hC9 hC10 hC11 hSol).congr_fun_ae ?_
  filter_upwards [ae_gt_of_restrict_Ici t₀] with t ht
  rw [hSol.derivWithin_eq_deriv_of_gt ht]

/-- Accelerated velocity decay $\lim_{t \to +\infty} m(t)\|\dot{x}(t)\| = 0$ along any strong
global solution under Assumptions `(H1)`–`(H3)` and conditions `(C1)`–`(C11)`. -/
theorem tendsto_m_mul_norm_deriv_x_zero {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b a m c : ℝ → ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH2 : AssumptionH2 A B) (hH3 : AssumptionH3 t₀ α β b) (hReg : LyapunovFuncReg t₀ a m c)
    (hC1 : ConditionC1 t₀ α a m c) (hC2 : ConditionC2 ρ ν t₀ lam γ α β b a m c)
    (hC3 : ConditionC3 t₀ a c) (hC4 : ConditionC4 t₀ c) (hC5 : ConditionC5 t₀ lam β a m)
    (hC6 : ConditionC6 t₀ γ m) (hC7 : ConditionC7 lam γ m)
    (hC8 : ConditionC8 ρ ν t₀ lam γ α β b a m c) (hC9 : ConditionC9 t₀ lam m)
    (hC10 : ConditionC10 ρ ν t₀ lam γ α β b a m c)
    (hC11 : ConditionC11 ρ ν lam γ α β b a m c)
    (hSol : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x) :
    Tendsto (fun t ↦ m t * ‖deriv x t‖) atTop (𝓝 0) := by
  obtain ⟨t₁, ht₁_gt, C_ddx, hC_ddx_pos, hddx_ae⟩ :=
    ae_norm_deriv_derivWithin_x_le hH1 hH2 hH3 hReg hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hC9 hSol
  obtain ⟨Cx, hCx_pos, hCx⟩ :=
    exists_norm_derivWithin_x_le_div_m hH1 hH2 hH3 hReg hC1 hC2 hC3 hC4 hC5 hSol
  obtain ⟨hr_pos, hr_loc, hr_div⟩ := hC6.tendsto_integral_deriv_div_m_atTop hReg ht₁_gt
  let F : ℝ → H := fun t ↦ m t • derivWithin x (Ici t₀) t
  let r : ℝ → ℝ := fun t ↦ deriv m t / m t
  have hF_ac : IsLocallyACOnIci t₁ F :=
    (hReg.isLocallyACOnIci_m.smul hSol.2.1).mono ht₁_gt.le
  have hF_int : IntegrableOn (fun t ↦ r t * ‖F t‖ ^ 2) (Ici t₁) volume := by
    refine ((integrableOn_m_mul_deriv_m_norm_deriv_x_sq hH1 hH2 hH3 hReg hC1 hC2 hC3 hC4 hC6
      hC8 hC9 hC10 hC11 hSol).mono_set (Ici_subset_Ici.mpr ht₁_gt.le)).congr_fun (fun t ht ↦ ?_)
      measurableSet_Ici
    have hm_pos : 0 < m t := hReg.m_pos (le_trans ht₁_gt.le ht)
    dsimp only [r, F]
    rw [norm_smul, Real.norm_of_nonneg hm_pos.le, mul_pow]
    field_simp [hm_pos.ne']
  have hF_deriv : ∀ᵐ t ∂volume.restrict (Ici t₁), ‖deriv F t‖ ≤ (Cx + C_ddx) * r t := by
    filter_upwards [ae_restrict_mem measurableSet_Ici, hddx_ae,
      ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr ht₁_gt.le)
        (hReg.isLocallyACOnIci_m.ae_hasDerivAt_smul hSol.2.1)]
      with t ht_Ici1 hddx_t hF_d
    have ht_gt : t₀ < t := lt_of_lt_of_le ht₁_gt ht_Ici1
    have ht_Ici0 : t ∈ Ici t₀ := ht_gt.le
    have hm_pos : 0 < m t := hReg.m_pos ht_Ici0
    have hr_t_pos : 0 < deriv m t / m t := hr_pos t ht_Ici1
    have hdm_pos : 0 < deriv m t := (div_pos_iff_of_pos_right hm_pos).mp hr_t_pos
    rw [hF_d.deriv]
    have htri := norm_add_le (deriv m t • derivWithin x (Ici t₀) t)
      (m t • deriv (derivWithin x (Ici t₀)) t)
    rw [norm_smul, Real.norm_of_nonneg hdm_pos.le, norm_smul, Real.norm_of_nonneg hm_pos.le] at htri
    have hdx_le : ‖derivWithin x (Ici t₀) t‖ ≤ Cx / m t :=
      (le_div_iff₀' hm_pos).mpr (hCx t ht_Ici0)
    have h1 : deriv m t * ‖derivWithin x (Ici t₀) t‖ ≤ Cx * (deriv m t / m t) := by
      calc deriv m t * ‖derivWithin x (Ici t₀) t‖
          ≤ deriv m t * (Cx / m t) := mul_le_mul_of_nonneg_left hdx_le hdm_pos.le
        _ = Cx * (deriv m t / m t) := by ring
    have h2 : m t * ‖deriv (derivWithin x (Ici t₀)) t‖ ≤ C_ddx * (deriv m t / m t) := by
      calc m t * ‖deriv (derivWithin x (Ici t₀)) t‖
          ≤ m t * (C_ddx * (deriv m t / m t ^ 2)) := mul_le_mul_of_nonneg_left hddx_t hm_pos.le
        _ = C_ddx * (deriv m t / m t) := by field_simp [hm_pos.ne']
    dsimp only [r]
    linarith
  have hlim_F := tendsto_norm_zero_of_weighted_integral_and_deriv_le_of_tail_nonneg le_rfl
    (fun t ht ↦ (hr_pos t ht).le) hr_loc hr_div hF_ac hF_int (add_pos hCx_pos hC_ddx_pos) hF_deriv
  refine hlim_F.congr' ?_
  filter_upwards [eventually_gt_atTop t₀] with t ht
  dsimp only [F]
  rw [norm_smul, Real.norm_of_nonneg (hReg.m_pos ht.le).le, hSol.derivWithin_eq_deriv_of_gt ht]

/-- Little-$o$ velocity decay rate $\|\dot{x}(t)\| = o(1 / m(t))$ as $t \to +\infty$ along any
strong global solution under Assumptions `(H1)`–`(H3)` and conditions `(C1)`–`(C11)`. -/
theorem isLittleO_deriv_x_inv_m {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b a m c : ℝ → ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH2 : AssumptionH2 A B) (hH3 : AssumptionH3 t₀ α β b) (hReg : LyapunovFuncReg t₀ a m c)
    (hC1 : ConditionC1 t₀ α a m c) (hC2 : ConditionC2 ρ ν t₀ lam γ α β b a m c)
    (hC3 : ConditionC3 t₀ a c) (hC4 : ConditionC4 t₀ c) (hC5 : ConditionC5 t₀ lam β a m)
    (hC6 : ConditionC6 t₀ γ m) (hC7 : ConditionC7 lam γ m)
    (hC8 : ConditionC8 ρ ν t₀ lam γ α β b a m c) (hC9 : ConditionC9 t₀ lam m)
    (hC10 : ConditionC10 ρ ν t₀ lam γ α β b a m c)
    (hC11 : ConditionC11 ρ ν lam γ α β b a m c)
    (hSol : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x) :
    (fun t ↦ ‖deriv x t‖) =o[atTop] (fun t ↦ 1 / m t) :=
  isLittleO_inv_of_tendsto_mul_zero (fun _ _ ↦ norm_nonneg _) (fun _ ht ↦ hReg.m_pos ht)
    (tendsto_m_mul_norm_deriv_x_zero hH1 hH2 hH3 hReg hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hC9 hC10
      hC11 hSol)

/-- Strong convergence $\lim_{t \to +\infty} R_{\gamma(t)}(x(t)) = 0$ of the unscaled
forward-backward residual along any strong global solution under Assumptions `(H1)`–`(H3)` and
conditions `(C1)`–`(C7)` and `(C11)`. -/
theorem tendsto_fbResidualOp_zero {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b a m c : ℝ → ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH2 : AssumptionH2 A B) (hH3 : AssumptionH3 t₀ α β b) (hReg : LyapunovFuncReg t₀ a m c)
    (hC1 : ConditionC1 t₀ α a m c) (hC2 : ConditionC2 ρ ν t₀ lam γ α β b a m c)
    (hC3 : ConditionC3 t₀ a c) (hC4 : ConditionC4 t₀ c) (hC5 : ConditionC5 t₀ lam β a m)
    (hC6 : ConditionC6 t₀ γ m) (hC7 : ConditionC7 lam γ m)
    (hC11 : ConditionC11 ρ ν lam γ α β b a m c)
    (hSol : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x) :
    Tendsto (fun t ↦ fbResidualOp A B (γ t) (x t)) atTop (𝓝 0) := by
  obtain ⟨xBar, hxBar⟩ := hH2
  obtain ⟨-, -, -, hint_T, -⟩ :=
    lyapunovEnergy_bounds_and_integrable hH1 hH3 hReg hC1 hC2 hC3 hC4 hSol hxBar
  obtain ⟨tU, htU_gt, CU, hCU_pos, hdU_ae⟩ :=
    ae_norm_deriv_lam_smul_splittingOp_bigO hH1 ⟨xBar, hxBar⟩ hH3 hReg hC1 hC2 hC3 hC4 hC5 hC6 hC7
      hSol
  obtain ⟨w, hw_pos, hw_ev⟩ := conditionC11_iff_exists_eventually_ge.mp hC11
  obtain ⟨tw, htw⟩ := eventually_atTop.mp hw_ev
  let t₂ : ℝ := max tU tw
  have ht₂_gt : t₀ < t₂ := lt_of_lt_of_le htU_gt (le_max_left _ _)
  obtain ⟨hr_pos, hr_loc, hr_div⟩ := hC6.tendsto_integral_deriv_div_m_atTop hReg ht₂_gt
  let U : ℝ → H := fun t ↦ fbResidualOp A B (γ t) (x t)
  let r : ℝ → ℝ := fun t ↦ deriv m t / m t
  have hU_ac0 : IsLocallyACOnIci t₀ U := isLocallyACOnIci_fbResidualOp hH1 ⟨xBar, hxBar⟩ hSol.1
  have hU_ac : IsLocallyACOnIci t₂ U := hU_ac0.mono ht₂_gt.le
  have hU_int : IntegrableOn (fun t ↦ r t * ‖U t‖ ^ 2) (Ici t₂) volume := by
    have hdom : IntegrableOn
        (fun t ↦ (1 / w) * (shdsWeightT ρ ν lam γ α β b a m c t *
          ‖splittingOp A B (lam t) (γ t) (x t)‖ ^ 2)) (Ici t₂) volume :=
      (hint_T.mono_set (Ici_subset_Ici.mpr ht₂_gt.le)).const_mul (1 / w)
    have hmeas : AEStronglyMeasurable (fun t ↦ r t * ‖U t‖ ^ 2) (volume.restrict (Ici t₂)) :=
      ((continuousOn_deriv_div_m_of_gt hReg ht₂_gt).mul
        ((hU_ac.continuousOn.norm).pow 2)).aestronglyMeasurable measurableSet_Ici
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht_Ici2
    have ht_gt : t₀ < t := lt_of_lt_of_le ht₂_gt ht_Ici2
    have ht_Ici0 : t ∈ Ici t₀ := ht_gt.le
    have hm_pos : 0 < m t := hReg.m_pos ht_Ici0
    have hlam_pos : 0 < lam t := hH1.lam_pos ht_Ici0
    have hr_t_pos : 0 < r t := hr_pos t ht_Ici2
    have hdm_pos : 0 < deriv m t := (div_pos_iff_of_pos_right hm_pos).mp hr_t_pos
    have hw_t := htw t (le_trans (le_max_right _ _) ht_Ici2)
    have hden_pos : 0 < deriv m t * lam t ^ 2 := mul_pos hdm_pos (sq_pos_of_pos hlam_pos)
    have hw_mul : w * (deriv m t * lam t ^ 2) ≤
        m t * shdsWeightT ρ ν lam γ α β b a m c t := (le_div_iff₀ hden_pos).mp hw_t
    have hcoef_le : (deriv m t / m t) * lam t ^ 2 ≤
        (1 / w) * shdsWeightT ρ ν lam γ α β b a m c t := by
      rw [one_div_mul_eq_div, le_div_iff₀ hw_pos,
        show deriv m t / m t * lam t ^ 2 * w = w * (deriv m t * lam t ^ 2) / m t by ring,
        div_le_iff₀' hm_pos]
      exact hw_mul
    have hU_eq : U t = lam t • splittingOp A B (lam t) (γ t) (x t) :=
      (lam_smul_splittingOp hlam_pos.ne' (x t)).symm
    rw [Real.norm_of_nonneg (mul_nonneg hr_t_pos.le (sq_nonneg _)), hU_eq, norm_smul,
      Real.norm_of_nonneg hlam_pos.le, mul_pow, ← mul_assoc]
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg ‖splittingOp A B (lam t) (γ t) (x t)‖)
  have hU_deriv : ∀ᵐ t ∂volume.restrict (Ici t₂), ‖deriv U t‖ ≤ CU * r t := by
    filter_upwards [ae_restrict_mem measurableSet_Ici,
      ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr (le_max_left tU tw)) hdU_ae]
      with t ht_Ici2 hd_bound
    have ht_gt : t₀ < t := lt_of_lt_of_le ht₂_gt ht_Ici2
    have hev : U =ᶠ[𝓝 t] fun s ↦ lam s • splittingOp A B (lam s) (γ s) (x s) := by
      filter_upwards [Ici_mem_nhds ht_gt] with s hs using
        (lam_smul_splittingOp (hH1.lam_pos hs).ne' (x s)).symm
    rwa [hev.deriv_eq]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_norm_zero_of_weighted_integral_and_deriv_le_of_tail_nonneg le_rfl
      (fun t ht ↦ (hr_pos t ht).le) hr_loc hr_div hU_ac hU_int hCU_pos hU_deriv)

/-- Accelerated splitting-operator decay
$\lim_{t \to +\infty} \lambda(t)\|T_{\lambda(t), \gamma(t)}(x(t))\| = 0$ under Assumptions
`(H1)`–`(H3)` and conditions `(C1)`–`(C7)` and `(C11)`. -/
theorem tendsto_lam_mul_norm_splittingOp_zero {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b a m c : ℝ → ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH2 : AssumptionH2 A B) (hH3 : AssumptionH3 t₀ α β b) (hReg : LyapunovFuncReg t₀ a m c)
    (hC1 : ConditionC1 t₀ α a m c) (hC2 : ConditionC2 ρ ν t₀ lam γ α β b a m c)
    (hC3 : ConditionC3 t₀ a c) (hC4 : ConditionC4 t₀ c) (hC5 : ConditionC5 t₀ lam β a m)
    (hC6 : ConditionC6 t₀ γ m) (hC7 : ConditionC7 lam γ m)
    (hC11 : ConditionC11 ρ ν lam γ α β b a m c)
    (hSol : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x) :
    Tendsto (fun t ↦ lam t * ‖splittingOp A B (lam t) (γ t) (x t)‖) atTop (𝓝 0) := by
  have hU := (tendsto_zero_iff_norm_tendsto_zero.mp
    (tendsto_fbResidualOp_zero hH1 hH2 hH3 hReg hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC11 hSol))
  refine hU.congr' ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  have hlam_pos := hH1.lam_pos ht
  rw [← lam_smul_splittingOp hlam_pos.ne' (x t), norm_smul, Real.norm_of_nonneg hlam_pos.le]

/-- Little-$o$ splitting-operator decay rate
$\|T_{\lambda(t), \gamma(t)}(x(t))\| = o(1 / \lambda(t))$ as $t \to +\infty$ under Assumptions
`(H1)`–`(H3)` and conditions `(C1)`–`(C7)` and `(C11)`. -/
theorem isLittleO_splittingOp_inv_lam {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b a m c : ℝ → ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH2 : AssumptionH2 A B) (hH3 : AssumptionH3 t₀ α β b) (hReg : LyapunovFuncReg t₀ a m c)
    (hC1 : ConditionC1 t₀ α a m c) (hC2 : ConditionC2 ρ ν t₀ lam γ α β b a m c)
    (hC3 : ConditionC3 t₀ a c) (hC4 : ConditionC4 t₀ c) (hC5 : ConditionC5 t₀ lam β a m)
    (hC6 : ConditionC6 t₀ γ m) (hC7 : ConditionC7 lam γ m)
    (hC11 : ConditionC11 ρ ν lam γ α β b a m c)
    (hSol : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x) :
    (fun t ↦ ‖splittingOp A B (lam t) (γ t) (x t)‖) =o[atTop] (fun t ↦ 1 / lam t) :=
  isLittleO_inv_of_tendsto_mul_zero (fun _ _ ↦ norm_nonneg _) (fun _ ht ↦ hH1.lam_pos ht)
    (tendsto_lam_mul_norm_splittingOp_zero hH1 hH2 hH3 hReg hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC11 hSol)

/-- Decay $\lim_{t \to +\infty} \gamma(t)\|A_{\gamma(t)}(x(t) - \gamma(t) B(x(t))) + B(x(t))\| = 0$
of the regularized operator sum along any strong global solution under Assumptions `(H1)`–`(H3)`
and conditions `(C1)`–`(C7)` and `(C11)`. -/
theorem tendsto_gamma_mul_norm_yosidaApprox_backward_add_zero {ρ ν t₀ γMin γMax : ℝ}
    {A : H → Set H} {B : H → H} {lam γ α β b a m c : ℝ → ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH2 : AssumptionH2 A B) (hH3 : AssumptionH3 t₀ α β b) (hReg : LyapunovFuncReg t₀ a m c)
    (hC1 : ConditionC1 t₀ α a m c) (hC2 : ConditionC2 ρ ν t₀ lam γ α β b a m c)
    (hC3 : ConditionC3 t₀ a c) (hC4 : ConditionC4 t₀ c) (hC5 : ConditionC5 t₀ lam β a m)
    (hC6 : ConditionC6 t₀ γ m) (hC7 : ConditionC7 lam γ m)
    (hC11 : ConditionC11 ρ ν lam γ α β b a m c)
    (hSol : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x) :
    Tendsto
      (fun t ↦ γ t * ‖MonotoneOperator.yosidaApprox A (γ t) (x t - γ t • B (x t)) + B (x t)‖)
      atTop (𝓝 0) := by
  refine (tendsto_lam_mul_norm_splittingOp_zero hH1 hH2 hH3 hReg hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC11
    hSol).congr' ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  have hlam_pos := hH1.lam_pos ht
  have hγ_pos := hH1.gamma_pos ht
  rw [yosidaApprox_backward_add_eq_splittingOp hlam_pos.ne' hγ_pos.ne' (x t), norm_smul,
    Real.norm_of_nonneg (div_pos hlam_pos hγ_pos).le, ← mul_assoc, mul_div_cancel₀ _ hγ_pos.ne']

/-- Little-$o$ decay rate
$\|A_{\gamma(t)}(x(t) - \gamma(t) B(x(t))) + B(x(t))\| = o(1 / \gamma(t))$ as $t \to +\infty$
under Assumptions `(H1)`–`(H3)` and conditions `(C1)`–`(C7)` and `(C11)`. -/
theorem isLittleO_yosidaApprox_backward_add_inv_gamma {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H}
    {B : H → H} {lam γ α β b a m c : ℝ → ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH2 : AssumptionH2 A B) (hH3 : AssumptionH3 t₀ α β b) (hReg : LyapunovFuncReg t₀ a m c)
    (hC1 : ConditionC1 t₀ α a m c) (hC2 : ConditionC2 ρ ν t₀ lam γ α β b a m c)
    (hC3 : ConditionC3 t₀ a c) (hC4 : ConditionC4 t₀ c) (hC5 : ConditionC5 t₀ lam β a m)
    (hC6 : ConditionC6 t₀ γ m) (hC7 : ConditionC7 lam γ m)
    (hC11 : ConditionC11 ρ ν lam γ α β b a m c)
    (hSol : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x) :
    (fun t ↦ ‖MonotoneOperator.yosidaApprox A (γ t) (x t - γ t • B (x t)) + B (x t)‖)
      =o[atTop] (fun t ↦ 1 / γ t) :=
  isLittleO_inv_of_tendsto_mul_zero (fun _ _ ↦ norm_nonneg _) (fun _ ht ↦ hH1.gamma_pos ht)
    (tendsto_gamma_mul_norm_yosidaApprox_backward_add_zero hH1 hH2 hH3 hReg hC1 hC2 hC3 hC4 hC5
      hC6 hC7 hC11 hSol)

/-- Local absolute continuity on $[t_0, +\infty)$ of the regularized operator sum
$t \mapsto A_{\gamma(t)}(x(t) - \gamma(t) B(x(t))) + B(x(t))$ along any locally absolutely
continuous trajectory $x$. -/
theorem isLocallyACOnIci_yosidaApprox_backward_add {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H}
    {B : H → H} {lam γ : ℝ → ℝ} (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH2 : AssumptionH2 A B) {x : ℝ → H} (hx : IsLocallyACOnIci t₀ x) :
    IsLocallyACOnIci t₀
      (fun t ↦ MonotoneOperator.yosidaApprox A (γ t) (x t - γ t • B (x t)) + B (x t)) := by
  have hq : IsLocallyACOnIci t₀ (fun t ↦ lam t / γ t) :=
    hH1.isLocallyACOnIci_lam.div hH1.isLocallyACOnIci_gamma fun _ ht ↦ (hH1.gamma_pos ht).ne'
  refine isLocallyACOnIci_congr (hq.smul (isLocallyACOnIci_splittingOp hH1 hH2 hx)) fun t ht ↦ ?_
  exact (yosidaApprox_backward_add_eq_splittingOp (hH1.lam_pos ht).ne' (hH1.gamma_pos ht).ne'
    (x t)).symm

/-- Almost-everywhere time-derivative inequality for the regularized operator sum
$t \mapsto A_{\gamma(t)}(x(t) - \gamma(t) B(x(t))) + B(x(t))$ on $[t_0, +\infty)$. -/
theorem ae_norm_deriv_yosidaApprox_backward_add_le {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H}
    {B : H → H} {lam γ : ℝ → ℝ} (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH2 : AssumptionH2 A B) {x : ℝ → H} (hx : IsLocallyACOnIci t₀ x) :
    ∀ᵐ t ∂volume.restrict (Ici t₀),
      ‖deriv (fun s ↦ MonotoneOperator.yosidaApprox A (γ s) (x s - γ s • B (x s)) + B (x s)) t‖ ≤
        (lam t * |deriv (fun s ↦ γ s / lam s) t| / γ t ^ 2) *
          ‖lam t • splittingOp A B (lam t) (γ t) (x t)‖ +
        (lam t / γ t) * ‖deriv (fun s ↦ splittingOp A B (lam s) (γ s) (x s)) t‖ := by
  let q : ℝ → ℝ := fun s ↦ γ s / lam s
  let Tx : ℝ → H := fun s ↦ splittingOp A B (lam s) (γ s) (x s)
  have hq_ac : IsLocallyACOnIci t₀ q :=
    hH1.isLocallyACOnIci_gamma.div hH1.isLocallyACOnIci_lam fun _ hs ↦ (hH1.lam_pos hs).ne'
  have hTx_ac : IsLocallyACOnIci t₀ Tx := isLocallyACOnIci_splittingOp hH1 hH2 hx
  filter_upwards [ae_gt_of_restrict_Ici t₀, hq_ac.ae_hasDerivAt, hTx_ac.ae_hasDerivAt]
    with t ht hq_d hTx_d
  have ht_Ici : t ∈ Ici t₀ := ht.le
  have hlam_pos : 0 < lam t := hH1.lam_pos ht_Ici
  have hγ_pos : 0 < γ t := hH1.gamma_pos ht_Ici
  have hq_pos : 0 < q t := div_pos hγ_pos hlam_pos
  have hev :
      (fun s ↦ MonotoneOperator.yosidaApprox A (γ s) (x s - γ s • B (x s)) + B (x s)) =ᶠ[𝓝 t]
        fun s ↦ (q s)⁻¹ • Tx s := by
    filter_upwards [Ici_mem_nhds ht] with s hs
    dsimp only [q, Tx]
    rw [inv_div, yosidaApprox_backward_add_eq_splittingOp (hH1.lam_pos hs).ne'
      (hH1.gamma_pos hs).ne' (x s)]
  have hd_prod : HasDerivAt (fun s ↦ (q s)⁻¹ • Tx s)
      ((-deriv q t / q t ^ 2) • Tx t + (q t)⁻¹ • deriv Tx t) t :=
    ((hq_d.inv hq_pos.ne').smul hTx_d).congr_deriv (add_comm _ _)
  rw [hev.deriv_eq, hd_prod.deriv]
  have htri := norm_add_le ((-deriv q t / q t ^ 2) • Tx t) ((q t)⁻¹ • deriv Tx t)
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hq_pos),
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq_pos.le)] at htri
  have hrew1 : (|deriv q t| / q t ^ 2) * ‖Tx t‖ =
      (lam t * |deriv q t| / γ t ^ 2) * ‖lam t • Tx t‖ := by
    dsimp only [q]
    rw [norm_smul, Real.norm_of_nonneg hlam_pos.le]
    field_simp [hlam_pos.ne', hγ_pos.ne']
  have hrew2 : (q t)⁻¹ = lam t / γ t := inv_div (γ t) (lam t)
  dsimp only [q, Tx] at htri hrew1 hrew2
  linarith [hrew1, congrArg (· * ‖deriv (fun s ↦ splittingOp A B (lam s) (γ s) (x s)) t‖) hrew2]

/-- Asymptotic $\mathcal{O} + o$ decomposition for the time derivative of the regularized operator
sum along any strong global solution:
$\bigl\|\frac{d}{dt}\bigl(A_{\gamma(t)}(x(t) - \gamma(t) B(x(t))) + B(x(t))\bigr)\bigr\| \le
g_1(t) + g_2(t)$ a.e. on $[t_0, +\infty)$ with
$g_1(t) = \mathcal{O}\bigl(\frac{\dot{m}(t)}{m(t)\gamma(t)}\bigr)$ a.e. and
$g_2(t) = o\bigl(\frac{\lambda(t)\bigl|\frac{d}{dt}(\gamma(t)/\lambda(t))\bigr|}{\gamma(t)^2}
\bigr)$. -/
theorem exists_deriv_yosidaApprox_backward_add_bigO_add_littleO {ρ ν t₀ γMin γMax : ℝ}
    {A : H → Set H} {B : H → H} {lam γ α β b a m c : ℝ → ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH2 : AssumptionH2 A B) (hH3 : AssumptionH3 t₀ α β b) (hReg : LyapunovFuncReg t₀ a m c)
    (hC1 : ConditionC1 t₀ α a m c) (hC2 : ConditionC2 ρ ν t₀ lam γ α β b a m c)
    (hC3 : ConditionC3 t₀ a c) (hC4 : ConditionC4 t₀ c) (hC5 : ConditionC5 t₀ lam β a m)
    (hC6 : ConditionC6 t₀ γ m) (hC7 : ConditionC7 lam γ m)
    (hC11 : ConditionC11 ρ ν lam γ α β b a m c)
    (hSol : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x) :
    ∃ g₁ g₂ : ℝ → ℝ,
      (∀ᵐ t ∂volume.restrict (Ici t₀),
        ‖deriv (fun s ↦
          MonotoneOperator.yosidaApprox A (γ s) (x s - γ s • B (x s)) + B (x s)) t‖ ≤
          g₁ t + g₂ t) ∧
      g₁ =O[atTop ⊓ ae volume] (fun t ↦ deriv m t / (m t * γ t)) ∧
      g₂ =o[atTop] (fun t ↦ lam t * |deriv (fun s ↦ γ s / lam s) t| / γ t ^ 2) := by
  let g₁ : ℝ → ℝ := fun t ↦
    (lam t / γ t) * ‖deriv (fun s ↦ splittingOp A B (lam s) (γ s) (x s)) t‖
  let g₂ : ℝ → ℝ := fun t ↦
    (lam t * |deriv (fun s ↦ γ s / lam s) t| / γ t ^ 2) *
      ‖lam t • splittingOp A B (lam t) (γ t) (x t)‖
  refine ⟨g₁, g₂, ?_, ?_, ?_⟩
  · filter_upwards [ae_norm_deriv_yosidaApprox_backward_add_le hH1 hH2 hSol.1] with t ht
    dsimp only [g₁, g₂]
    linarith
  · obtain ⟨t₁, ht₁_gt, C, _, hdT_ae⟩ :=
      ae_norm_deriv_splittingOp_le hH1 hH2 hH3 hReg hC1 hC2 hC3 hC4 hC5 hC6 hC7 hSol
    obtain ⟨m'Low, _, hm'_pos, hm_bounds⟩ := hC6.deriv_m_bounds_of_gt hReg.contDiffOn_m
    refine isBigO_atTop_inf_ae_of_ae_restrict_Ici (t₁ := t₁) (C := C) (fun t ht ↦ ?_) ?_
    · have ht_gt : t₀ < t := lt_of_lt_of_le ht₁_gt ht
      exact div_nonneg (lt_of_lt_of_le hm'_pos (hm_bounds t ht_gt).1).le
        (mul_pos (hReg.m_pos ht_gt.le) (hH1.gamma_pos ht_gt.le)).le
    · filter_upwards [ae_restrict_mem measurableSet_Ici, hdT_ae] with t ht_Ici1 hdT_t
      have ht_Ici0 : t ∈ Ici t₀ := le_trans ht₁_gt.le ht_Ici1
      have hlam_pos : 0 < lam t := hH1.lam_pos ht_Ici0
      have hγ_pos : 0 < γ t := hH1.gamma_pos ht_Ici0
      have hm_pos : 0 < m t := hReg.m_pos ht_Ici0
      have hg₁_nn : 0 ≤ g₁ t := mul_nonneg (div_pos hlam_pos hγ_pos).le (norm_nonneg _)
      rw [abs_of_nonneg hg₁_nn]
      calc g₁ t
          ≤ (lam t / γ t) * (C * (deriv m t / (m t * lam t))) :=
            mul_le_mul_of_nonneg_left hdT_t (div_pos hlam_pos hγ_pos).le
        _ = C * (deriv m t / (m t * γ t)) := by
            field_simp [hlam_pos.ne', hγ_pos.ne', hm_pos.ne']
  · rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hlim := tendsto_lam_mul_norm_splittingOp_zero hH1 hH2 hH3 hReg hC1 hC2 hC3 hC4 hC5 hC6
      hC7 hC11 hSol
    filter_upwards [eventually_ge_atTop t₀, (tendsto_order.mp hlim).2 ε hε] with t ht hlt
    have hlam_pos : 0 < lam t := hH1.lam_pos ht
    have hγ_pos : 0 < γ t := hH1.gamma_pos ht
    have hcoef_nn : 0 ≤ lam t * |deriv (fun s ↦ γ s / lam s) t| / γ t ^ 2 :=
      div_nonneg (mul_nonneg hlam_pos.le (abs_nonneg _)) (sq_nonneg _)
    have hu_eq : ‖lam t • splittingOp A B (lam t) (γ t) (x t)‖ =
        lam t * ‖splittingOp A B (lam t) (γ t) (x t)‖ := by
      rw [norm_smul, Real.norm_of_nonneg hlam_pos.le]
    dsimp only [g₂]
    rw [hu_eq, Real.norm_of_nonneg
      (mul_nonneg hcoef_nn (mul_nonneg hlam_pos.le (norm_nonneg _))),
      Real.norm_of_nonneg hcoef_nn, mul_comm ε]
    exact mul_le_mul_of_nonneg_left hlt.le hcoef_nn

/-- Combined accelerated trajectory, velocity, acceleration, splitting-operator, and regularized
operator-sum decay rates along any strong global solution under Assumptions `(H1)`–`(H3)` and
conditions `(C1)`–`(C11)`. -/
theorem accelerated_trajectory_and_residual_rates {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H}
    {B : H → H} {lam γ α β b a m c : ℝ → ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH2 : AssumptionH2 A B) (hH3 : AssumptionH3 t₀ α β b) (hReg : LyapunovFuncReg t₀ a m c)
    (hC1 : ConditionC1 t₀ α a m c) (hC2 : ConditionC2 ρ ν t₀ lam γ α β b a m c)
    (hC3 : ConditionC3 t₀ a c) (hC4 : ConditionC4 t₀ c) (hC5 : ConditionC5 t₀ lam β a m)
    (hC6 : ConditionC6 t₀ γ m) (hC7 : ConditionC7 lam γ m)
    (hC8 : ConditionC8 ρ ν t₀ lam γ α β b a m c) (hC9 : ConditionC9 t₀ lam m)
    (hC10 : ConditionC10 ρ ν t₀ lam γ α β b a m c)
    (hC11 : ConditionC11 ρ ν lam γ α β b a m c)
    (hSol : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x) :
    ((fun t ↦ ‖deriv (deriv x) t‖) =O[atTop ⊓ ae volume] (fun t ↦ deriv m t / m t ^ 2)) ∧
      ((fun t ↦ ‖deriv x t‖) =o[atTop] (fun t ↦ 1 / m t)) ∧
      ((fun t ↦ ‖splittingOp A B (lam t) (γ t) (x t)‖) =o[atTop] (fun t ↦ 1 / lam t)) ∧
      ((fun t ↦ ‖MonotoneOperator.yosidaApprox A (γ t) (x t - γ t • B (x t)) + B (x t)‖)
        =o[atTop] (fun t ↦ 1 / γ t)) ∧
      (∃ g₁ g₂ : ℝ → ℝ,
        (∀ᵐ t ∂volume.restrict (Ici t₀),
          ‖deriv (fun s ↦
            MonotoneOperator.yosidaApprox A (γ s) (x s - γ s • B (x s)) + B (x s)) t‖ ≤
            g₁ t + g₂ t) ∧
        g₁ =O[atTop ⊓ ae volume] (fun t ↦ deriv m t / (m t * γ t)) ∧
        g₂ =o[atTop] (fun t ↦ lam t * |deriv (fun s ↦ γ s / lam s) t| / γ t ^ 2)) :=
  ⟨isBigO_ae_deriv_deriv_x hH1 hH2 hH3 hReg hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hC9 hSol,
    isLittleO_deriv_x_inv_m hH1 hH2 hH3 hReg hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hC9 hC10 hC11 hSol,
    isLittleO_splittingOp_inv_lam hH1 hH2 hH3 hReg hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC11 hSol,
    isLittleO_yosidaApprox_backward_add_inv_gamma hH1 hH2 hH3 hReg hC1 hC2 hC3 hC4 hC5 hC6 hC7
      hC11 hSol,
    exists_deriv_yosidaApprox_backward_add_bigO_add_littleO hH1 hH2 hH3 hReg hC1 hC2 hC3 hC4 hC5
      hC6 hC7 hC11 hSol⟩

end AcceleratedRates

/-! ### 3. Anchor-distance convergence, weak cluster points, and weak trajectory convergence -/

section WeakConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Strong decay $\lim_{t \to +\infty} m(t)v(t) = 0$ of the scaled generalized velocity along any
strong global solution under Assumptions `(H1)`–`(H3)` and conditions `(C1)`–`(C6)`, `(C8)`,
`(C10)`, and `(C12)`. -/
theorem tendsto_m_smul_shdsVelocityV_zero {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b a m c : ℝ → ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH2 : AssumptionH2 A B) (hH3 : AssumptionH3 t₀ α β b) (hReg : LyapunovFuncReg t₀ a m c)
    (hC1 : ConditionC1 t₀ α a m c) (hC2 : ConditionC2 ρ ν t₀ lam γ α β b a m c)
    (hC3 : ConditionC3 t₀ a c) (hC4 : ConditionC4 t₀ c) (hC5 : ConditionC5 t₀ lam β a m)
    (hC6 : ConditionC6 t₀ γ m) (hC8 : ConditionC8 ρ ν t₀ lam γ α β b a m c)
    (hC10 : ConditionC10 ρ ν t₀ lam γ α β b a m c) (hC12 : ConditionC12 lam β b a c m)
    (hSol : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x) :
    Tendsto (fun t ↦ m t • shdsVelocityV t₀ A B lam γ β x t) atTop (𝓝 0) := by
  obtain ⟨xBar, hxBar⟩ := hH2
  obtain ⟨-, -, -, -, hint_v⟩ :=
    lyapunovEnergy_bounds_and_integrable hH1 hH3 hReg hC1 hC2 hC3 hC4 hSol hxBar
  obtain ⟨Cmv, hCmv_pos, hmv⟩ :=
    exists_norm_m_smul_shdsVelocityV_le hH1 ⟨xBar, hxBar⟩ hH3 hReg hC1 hC2 hC3 hC4 hC5.1 hSol
  obtain ⟨Cx, hCx_pos, hCx⟩ :=
    exists_norm_derivWithin_x_le_div_m hH1 ⟨xBar, hxBar⟩ hH3 hReg hC1 hC2 hC3 hC4 hC5 hSol
  obtain ⟨CT, hCT_pos, hCT⟩ :=
    exists_norm_splittingOp_le_div_lam hH1 ⟨xBar, hxBar⟩ hH3 hReg hC1 hC2 hC3 hC4 hSol
  obtain ⟨Cv, _, hCv_pos, -, hC10_ae⟩ := hC10
  obtain ⟨Cα, hCα_ev⟩ := hC8.1.bound
  obtain ⟨C12, hC12_ev⟩ := hC12.2.bound
  obtain ⟨tα, htα⟩ := eventually_atTop.mp hCα_ev
  obtain ⟨t12, ht12⟩ := eventually_atTop.mp hC12_ev
  let t₁ : ℝ := max (t₀ + 1) (max tα t12)
  have ht₁_gt : t₀ < t₁ := lt_of_lt_of_le (lt_add_one t₀) (le_max_left _ _)
  obtain ⟨hr_pos, hr_loc, hr_div⟩ := hC6.tendsto_integral_deriv_div_m_atTop hReg ht₁_gt
  let v : ℝ → H := shdsVelocityV t₀ A B lam γ β x
  let F : ℝ → H := fun t ↦ m t • v t
  let r : ℝ → ℝ := fun t ↦ deriv m t / m t
  have hv_ac : IsLocallyACOnIci t₀ v := hSol.isLocallyACOnIci_shdsVelocityV hH1 ⟨xBar, hxBar⟩ hH3
  have hF_ac : IsLocallyACOnIci t₁ F := (hReg.isLocallyACOnIci_m.smul hv_ac).mono ht₁_gt.le
  have hF_int : IntegrableOn (fun t ↦ r t * ‖F t‖ ^ 2) (Ici t₁) volume := by
    have hdom : IntegrableOn
        (fun t ↦ (1 / Cv) * (shdsWeightV α a m t * ‖v t‖ ^ 2)) (Ici t₁) volume :=
      (hint_v.mono_set (Ici_subset_Ici.mpr ht₁_gt.le)).const_mul (1 / Cv)
    have hmeas : AEStronglyMeasurable (fun t ↦ r t * ‖F t‖ ^ 2) (volume.restrict (Ici t₁)) :=
      ((continuousOn_deriv_div_m_of_gt hReg ht₁_gt).mul
        ((hF_ac.continuousOn.norm).pow 2)).aestronglyMeasurable measurableSet_Ici
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici,
      ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr ht₁_gt.le)
        (hC10_ae.mono fun _ h ↦ h.1)]
      with t ht_Ici1 hWv_ge
    have ht_Ici0 : t ∈ Ici t₀ := le_trans ht₁_gt.le ht_Ici1
    have hm_pos : 0 < m t := hReg.m_pos ht_Ici0
    have hr_t_pos : 0 < r t := hr_pos t ht_Ici1
    have hval : r t * ‖F t‖ ^ 2 = (m t * deriv m t) * ‖v t‖ ^ 2 := by
      dsimp only [r, F]
      rw [norm_smul, Real.norm_of_nonneg hm_pos.le, mul_pow]
      field_simp [hm_pos.ne']
    have h1 : m t * deriv m t ≤ (1 / Cv) * shdsWeightV α a m t := by
      rw [one_div_mul_eq_div, le_div_iff₀' hCv_pos]; exact hWv_ge
    rw [Real.norm_of_nonneg (mul_nonneg hr_t_pos.le (sq_nonneg _)), hval]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖v t‖)
  let Cα' : ℝ := max Cα 0
  let C12' : ℝ := max C12 0
  have hCα'_nn : 0 ≤ Cα' := le_max_right Cα 0
  have hC12'_nn : 0 ≤ C12' := le_max_right C12 0
  let L : ℝ := Cmv + Cα' * Cx + C12' * CT
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hF_deriv : ∀ᵐ t ∂volume.restrict (Ici t₁), ‖deriv F t‖ ≤ L * r t := by
    filter_upwards [ae_restrict_mem measurableSet_Ici,
      ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr ht₁_gt.le)
        hReg.isLocallyACOnIci_m.ae_hasDerivAt,
      ae_restrict_of_ae_restrict_of_subset (Ici_subset_Ici.mpr ht₁_gt.le)
        (hSol.ae_hasDerivAt_shdsVelocityV hH1 ⟨xBar, hxBar⟩ hH3)]
      with t ht_Ici1 hm_d hv_d
    have ht_gt : t₀ < t := lt_of_lt_of_le ht₁_gt ht_Ici1
    have ht_Ici0 : t ∈ Ici t₀ := ht_gt.le
    have hm_pos : 0 < m t := hReg.m_pos ht_Ici0
    have hlam_pos : 0 < lam t := hH1.lam_pos ht_Ici0
    have hr_t_pos : 0 < r t := hr_pos t ht_Ici1
    have hdm_pos : 0 < deriv m t := (div_pos_iff_of_pos_right hm_pos).mp hr_t_pos
    have hF_d : HasDerivAt F
        (deriv m t • v t +
          m t • (-α t • derivWithin x (Ici t₀) t +
            (deriv β t - b t) • splittingOp A B (lam t) (γ t) (x t))) t := by
      refine ((hm_d.smul hv_d).congr_deriv (add_comm _ _)).congr_deriv ?_
      dsimp only [v]
      rw [shdsVelocityV_apply, shdsAuxH_apply]
      module
    rw [hF_d.deriv, smul_add]
    have htri1 := norm_add_le (deriv m t • v t)
      (m t • (-α t • derivWithin x (Ici t₀) t) +
        m t • ((deriv β t - b t) • splittingOp A B (lam t) (γ t) (x t)))
    have htri2 := norm_add_le (m t • (-α t • derivWithin x (Ici t₀) t))
      (m t • ((deriv β t - b t) • splittingOp A B (lam t) (γ t) (x t)))
    have hterm1 : ‖deriv m t • v t‖ ≤ Cmv * r t := by
      have hid : deriv m t • v t = r t • (m t • v t) := by
        dsimp only [r]; rw [smul_smul, div_mul_cancel₀ _ hm_pos.ne']
      rw [hid, norm_smul, Real.norm_of_nonneg hr_t_pos.le, mul_comm]
      exact mul_le_mul_of_nonneg_right (hmv t ht_Ici0) hr_t_pos.le
    have hα_le : |α t| ≤ Cα' * r t := by
      have hb := htα t (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht_Ici1)
      rw [Real.norm_eq_abs, Real.norm_of_nonneg hr_t_pos.le] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left Cα 0) hr_t_pos.le)
    have hterm2 : ‖m t • (-α t • derivWithin x (Ici t₀) t)‖ ≤ (Cα' * Cx) * r t := by
      rw [norm_smul, Real.norm_of_nonneg hm_pos.le, norm_smul, Real.norm_eq_abs, abs_neg]
      have hdx_le : ‖derivWithin x (Ici t₀) t‖ ≤ Cx / m t :=
        (le_div_iff₀' hm_pos).mpr (hCx t ht_Ici0)
      calc m t * (|α t| * ‖derivWithin x (Ici t₀) t‖)
          ≤ m t * ((Cα' * r t) * (Cx / m t)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hα_le hdx_le (norm_nonneg _) (mul_nonneg hCα'_nn hr_t_pos.le)) hm_pos.le
        _ = (Cα' * Cx) * r t := by field_simp [hm_pos.ne']
    have h12_le : |deriv β t - b t| ≤ C12' * (lam t * deriv m t / m t ^ 2) := by
      have hb := ht12 t (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht_Ici1)
      have hpos_rhs : 0 < lam t * deriv m t / m t ^ 2 :=
        div_pos (mul_pos hlam_pos hdm_pos) (sq_pos_of_pos hm_pos)
      rw [Real.norm_eq_abs, Real.norm_of_nonneg hpos_rhs.le] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left C12 0) hpos_rhs.le)
    have hterm3 : ‖m t • ((deriv β t - b t) • splittingOp A B (lam t) (γ t) (x t))‖ ≤
        (C12' * CT) * r t := by
      rw [norm_smul, Real.norm_of_nonneg hm_pos.le, norm_smul, Real.norm_eq_abs]
      have hpos_rhs : 0 ≤ C12' * (lam t * deriv m t / m t ^ 2) :=
        mul_nonneg hC12'_nn (div_pos (mul_pos hlam_pos hdm_pos) (sq_pos_of_pos hm_pos)).le
      calc m t * (|deriv β t - b t| * ‖splittingOp A B (lam t) (γ t) (x t)‖)
          ≤ m t * ((C12' * (lam t * deriv m t / m t ^ 2)) * (CT / lam t)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul h12_le (hCT t ht_Ici0) (norm_nonneg _) hpos_rhs) hm_pos.le
        _ = (C12' * CT) * r t := by dsimp only [r]; field_simp [hm_pos.ne', hlam_pos.ne']
    dsimp only [L]
    linarith
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_norm_zero_of_weighted_integral_and_deriv_le_of_tail_nonneg le_rfl
      (fun t ht ↦ (hr_pos t ht).le) hr_loc hr_div hF_ac hF_int hL_pos hF_deriv)

/-- Anchor-distance convergence: for every $\bar{x} \in \mathrm{zer}(A + B)$, the distance
$\|x(t) - \bar{x}\|$ converges to a finite limit as $t \to +\infty$ under Assumptions `(H1)` and
`(H3)` and conditions `(C1)`–`(C6)`, `(C8)`, `(C10)`, and `(C12)`. -/
theorem exists_tendsto_norm_sub_zeroSet {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b a m c : ℝ → ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH3 : AssumptionH3 t₀ α β b) (hReg : LyapunovFuncReg t₀ a m c)
    (hC1 : ConditionC1 t₀ α a m c) (hC2 : ConditionC2 ρ ν t₀ lam γ α β b a m c)
    (hC3 : ConditionC3 t₀ a c) (hC4 : ConditionC4 t₀ c) (hC5 : ConditionC5 t₀ lam β a m)
    (hC6 : ConditionC6 t₀ γ m) (hC8 : ConditionC8 ρ ν t₀ lam γ α β b a m c)
    (hC10 : ConditionC10 ρ ν t₀ lam γ α β b a m c) (hC12 : ConditionC12 lam β b a c m)
    (hSol : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x) :
    ∀ xBar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)),
      ∃ d : ℝ, Tendsto (fun t ↦ ‖x t - xBar‖) atTop (𝓝 d) := by
  intro xBar hxBar
  have hH2 : AssumptionH2 A B := ⟨xBar, hxBar⟩
  obtain ⟨EInf, _, hE_tend⟩ :=
    exists_tendsto_lyapunovEnergy_atTop hH1 hH3 hReg hC1 hC2 hC3 hSol hxBar
  obtain ⟨-, ⟨Mx, hMx⟩, -, -, -⟩ :=
    lyapunovEnergy_bounds_and_integrable hH1 hH3 hReg hC1 hC2 hC3 hC4 hSol hxBar
  obtain ⟨aBar, haBar⟩ := hC5.1
  obtain ⟨ℓ, hℓ_pos, hℓ_tend⟩ := hC12.1
  have hmv_norm : Tendsto (fun t ↦ ‖m t • shdsVelocityV t₀ A B lam γ β x t‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp
      (tendsto_m_smul_shdsVelocityV_zero hH1 hH2 hH3 hReg hC1 hC2 hC3 hC4 hC5 hC6 hC8 hC10 hC12
        hSol)
  let K : ℝ := max aBar 0 * max Mx 0
  have hcross_zero :
      Tendsto (fun t ↦ a t * ⟪x t - xBar, m t • shdsVelocityV t₀ A B lam γ β x t⟫_ℝ)
        atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hmv_norm.const_mul K)
    filter_upwards [eventually_ge_atTop t₀] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hReg.a_pos ht)]
    have h1 : a t * |⟪x t - xBar, m t • shdsVelocityV t₀ A B lam γ β x t⟫_ℝ| ≤
        a t * (‖x t - xBar‖ * ‖m t • shdsVelocityV t₀ A B lam γ β x t‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (hReg.a_pos ht).le
    have h2 : a t * ‖x t - xBar‖ ≤ K :=
      mul_le_mul ((haBar t ht).trans (le_max_left aBar 0))
        ((hMx t ht).trans (le_max_left Mx 0)) (norm_nonneg _) (le_max_right aBar 0)
    calc a t * |⟪x t - xBar, m t • shdsVelocityV t₀ A B lam γ β x t⟫_ℝ|
        ≤ (a t * ‖x t - xBar‖) * ‖m t • shdsVelocityV t₀ A B lam γ β x t‖ := by linarith
      _ ≤ K * ‖m t • shdsVelocityV t₀ A B lam γ β x t‖ :=
          mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  have hsq_mv_zero :
      Tendsto (fun t ↦ (1 / 2 : ℝ) * ‖m t • shdsVelocityV t₀ A B lam γ β x t‖ ^ 2)
        atTop (𝓝 0) := by
    simpa using (hmv_norm.pow 2).const_mul (1 / 2 : ℝ)
  have hprod_tend :
      Tendsto (fun t ↦ ((a t ^ 2 + c t) / 2) * ‖x t - xBar‖ ^ 2) atTop (𝓝 EInf) := by
    have hsub := (hE_tend.sub hcross_zero).sub hsq_mv_zero
    rw [sub_zero, sub_zero] at hsub
    refine hsub.congr fun t ↦ ?_
    linarith [lyapunovEnergy_eq_expanded t₀ A B lam γ β a m c xBar x t]
  have hcoef_tend : Tendsto (fun t ↦ (a t ^ 2 + c t) / 2) atTop (𝓝 (ℓ / 2)) :=
    hℓ_tend.div_const 2
  have hdiv_tend : Tendsto (fun t ↦ ‖x t - xBar‖ ^ 2) atTop (𝓝 (EInf / (ℓ / 2))) := by
    refine (hprod_tend.div hcoef_tend (half_pos hℓ_pos).ne').congr' ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    have hpos : 0 < (a t ^ 2 + c t) / 2 :=
      half_pos (add_pos (sq_pos_of_pos (hReg.a_pos ht)) (hReg.c_pos ht))
    exact mul_div_cancel_left₀ _ hpos.ne'
  refine ⟨Real.sqrt (EInf / (ℓ / 2)), ?_⟩
  refine (Real.continuous_sqrt.continuousAt.tendsto.comp hdiv_tend).congr fun t ↦ ?_
  exact Real.sqrt_sq (norm_nonneg _)

/-- Every weak sequential cluster point of a strong global trajectory $x(t)$ as $t \to +\infty$
belongs to $\mathrm{zer}(A + B)$ under Assumptions `(H1)`–`(H3)` and conditions `(C1)`–`(C7)` and
`(C11)`. -/
theorem mem_zeroSet_of_isWeakSeqClusterPtAtTop {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b a m c : ℝ → ℝ} {x₀ u₀ xTilde : H} {x : ℝ → H}
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH2 : AssumptionH2 A B) (hH3 : AssumptionH3 t₀ α β b) (hReg : LyapunovFuncReg t₀ a m c)
    (hC1 : ConditionC1 t₀ α a m c) (hC2 : ConditionC2 ρ ν t₀ lam γ α β b a m c)
    (hC3 : ConditionC3 t₀ a c) (hC4 : ConditionC4 t₀ c) (hC5 : ConditionC5 t₀ lam β a m)
    (hC6 : ConditionC6 t₀ γ m) (hC7 : ConditionC7 lam γ m)
    (hC11 : ConditionC11 ρ ν lam γ α β b a m c)
    (hSol : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x)
    (hcl : IsWeakSeqClusterPtAtTop x xTilde) :
    xTilde ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)) := by
  obtain ⟨seq, hseq_top, hw_seq⟩ := hcl
  obtain ⟨xBar, hxBar⟩ := hH2
  obtain ⟨-, ⟨Mx, hMx⟩, -, -, -⟩ :=
    lyapunovEnergy_bounds_and_integrable hH1 hH3 hReg hC1 hC2 hC3 hC4 hSol hxBar
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hseq_top.eventually (eventually_ge_atTop t₀))
  let seq' : ℕ → ℝ := fun n ↦ seq (n + N₀)
  have hseq'_ge : ∀ n : ℕ, seq' n ∈ Ici t₀ := fun n ↦ hN₀ (n + N₀) (Nat.le_add_left N₀ n)
  have hseq'_top : Tendsto seq' atTop atTop := hseq_top.comp (tendsto_add_atTop_nat N₀)
  have hw_seq' : Tendsto (fun n ↦ toWeakSpace ℝ H (x (seq' n))) atTop
      (𝓝 (toWeakSpace ℝ H xTilde)) := hw_seq.comp (tendsto_add_atTop_nat N₀)
  obtain ⟨γStar, hγStar_Icc, φ, hφ_mono, hγ_sub⟩ :=
    isCompact_Icc.tendsto_subseq (x := fun n ↦ γ (seq' n)) fun n ↦ hH1.gamma_mem_Icc (hseq'_ge n)
  have hγStar_Ioo : γStar ∈ Ioo (max 0 (-2 * ρ)) (2 * ν) :=
    ⟨lt_of_lt_of_le hH1.2.2.2.2.2.1 hγStar_Icc.1,
      lt_of_le_of_lt hγStar_Icc.2 hH1.2.2.2.2.2.2.1⟩
  have hγStar_pos : 0 < γStar := lt_of_lt_of_le hH1.gammaMin_pos hγStar_Icc.1
  have hν_pos : 0 < ν := hH1.2.1
  let Mx' : ℝ := max Mx 0
  let MB' : ℝ := ‖B xBar‖ + ν⁻¹ * Mx'
  let tSub : ℕ → ℝ := fun k ↦ seq' (φ k)
  have htSub_top : Tendsto tSub atTop atTop := hseq'_top.comp hφ_mono.tendsto_atTop
  have hw_sub : Tendsto (fun k ↦ toWeakSpace ℝ H (x (tSub k))) atTop
      (𝓝 (toWeakSpace ℝ H xTilde)) := hw_seq'.comp hφ_mono.tendsto_atTop
  have hdiff_zero : Tendsto
      (fun k ↦ fbResidualOp A B γStar (x (tSub k)) - fbResidualOp A B (γ (tSub k)) (x (tSub k)))
      atTop (𝓝 0) := by
    have hγ_diff : Tendsto (fun k ↦ |γStar - γ (tSub k)|) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, sub_self, abs_zero] using
        ((tendsto_const_nhds (x := γStar)).sub hγ_sub).abs
    let C_γ : ℝ := (2 * Mx' + 8 * ν * MB') / γStar
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (by simpa only [mul_zero] using hγ_diff.const_mul C_γ)
    have ht_Ici : tSub k ∈ Ici t₀ := hseq'_ge (φ k)
    have hsens := norm_smul_splittingOp_sub_le hH1.1 hν_pos hH1.2.2.1 zero_lt_one zero_lt_one
      hγStar_Ioo (hH1.gamma_mem_Ioo ht_Ici) hxBar (x (tSub k)) (x (tSub k))
    rw [one_smul, one_smul, splittingOp_one, splittingOp_one, sub_self, norm_zero, mul_zero,
      zero_add] at hsens
    have hx_le : ‖x (tSub k) - xBar‖ ≤ Mx' := (hMx (tSub k) ht_Ici).trans (le_max_left Mx 0)
    have hB_le : ‖B (x (tSub k))‖ ≤ MB' := by
      have htri := norm_le_norm_sub_add (B (x (tSub k))) (B xBar)
      have hlip := hH1.2.2.1.norm_sub_le hν_pos (x (tSub k)) xBar
      have hm := mul_le_mul_of_nonneg_left hx_le (inv_nonneg.mpr hν_pos.le)
      dsimp only [MB']; linarith
    have hsum_le : 2 * ‖x (tSub k) - xBar‖ + 8 * ν * ‖B (x (tSub k))‖ ≤ 2 * Mx' + 8 * ν * MB' := by
      linarith [mul_le_mul_of_nonneg_left hB_le (by positivity : 0 ≤ 8 * ν)]
    calc ‖fbResidualOp A B γStar (x (tSub k)) - fbResidualOp A B (γ (tSub k)) (x (tSub k))‖
        ≤ ((2 * ‖x (tSub k) - xBar‖ + 8 * ν * ‖B (x (tSub k))‖) / γStar) *
            |γStar - γ (tSub k)| := by
          linarith [show 2 * |γStar - γ (tSub k)| / γStar * ‖x (tSub k) - xBar‖ +
              8 * ν * |γStar - γ (tSub k)| / γStar * ‖B (x (tSub k))‖ =
            ((2 * ‖x (tSub k) - xBar‖ + 8 * ν * ‖B (x (tSub k))‖) / γStar) *
              |γStar - γ (tSub k)| by ring]
      _ ≤ C_γ * |γStar - γ (tSub k)| :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsum_le hγStar_pos.le)
            (abs_nonneg _)
  have hU_sub_zero : Tendsto (fun k ↦ fbResidualOp A B (γ (tSub k)) (x (tSub k))) atTop (𝓝 0) :=
    (tendsto_fbResidualOp_zero hH1 ⟨xBar, hxBar⟩ hH3 hReg hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC11
      hSol).comp htSub_top
  have hstrong : Tendsto (fun k ↦ fbResidualOp A B γStar (x (tSub k))) atTop (𝓝 0) := by
    simpa only [zero_add, sub_add_cancel] using hdiff_zero.add hU_sub_zero
  have hmax : MonotoneOperator.IsMaximalMonotone
      (MonotoneOperator.ofFun (fbResidualOp A B γStar)) :=
    MonotoneOperator.isMaximalMonotone_ofFun_of_isCocoercive
      (isCocoercive_fbResidualOp hH1.1 hν_pos hH1.2.2.1 hγStar_Ioo)
      (omegaConst_pos hν_pos hγStar_Ioo)
  have hmem0 : (0 : H) ∈ MonotoneOperator.ofFun (fbResidualOp A B γStar) xTilde :=
    hmax.mem_of_tendsto_toWeakSpace_of_tendsto hw_sub hstrong fun _ ↦ rfl
  have hzero : fbResidualOp A B γStar xTilde = 0 := hmem0.symm
  exact (fbResidualOp_eq_zero_iff_mem_zeroSet hH1.1 hγStar_pos
    (by linarith [(max_lt_iff.mp hγStar_Ioo.1).2]) xTilde).mp hzero

/-- Weak convergence of any strong global trajectory $x(t)$ as $t \to +\infty$ to a unique zero
$x^* \in \mathrm{zer}(A + B)$ under Assumptions `(H1)`–`(H3)` and conditions `(C1)`–`(C8)` and
`(C10)`–`(C12)`. -/
theorem existsUnique_weak_tendsto_zeroSet {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b a m c : ℝ → ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH2 : AssumptionH2 A B) (hH3 : AssumptionH3 t₀ α β b) (hReg : LyapunovFuncReg t₀ a m c)
    (hC1 : ConditionC1 t₀ α a m c) (hC2 : ConditionC2 ρ ν t₀ lam γ α β b a m c)
    (hC3 : ConditionC3 t₀ a c) (hC4 : ConditionC4 t₀ c) (hC5 : ConditionC5 t₀ lam β a m)
    (hC6 : ConditionC6 t₀ γ m) (hC7 : ConditionC7 lam γ m)
    (hC8 : ConditionC8 ρ ν t₀ lam γ α β b a m c)
    (hC10 : ConditionC10 ρ ν t₀ lam γ α β b a m c)
    (hC11 : ConditionC11 ρ ν lam γ α β b a m c) (hC12 : ConditionC12 lam β b a c m)
    (hSol : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x) :
    ∃ xStar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)),
      Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H xStar)) ∧
        ∀ y : H, Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H y)) →
          y = xStar :=
  opial_weak_tendsto_atTop hH2
    (exists_tendsto_norm_sub_zeroSet hH1 hH3 hReg hC1 hC2 hC3 hC4 hC5 hC6 hC8 hC10 hC12 hSol)
    fun _ hcl ↦
      mem_zeroSet_of_isWeakSeqClusterPtAtTop hH1 hH2 hH3 hReg hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC11
        hSol hcl

/-- Weak convergence of any strong global trajectory $x(t)$ to an element of $\mathrm{zer}(A + B)$
as $t \to +\infty$ under Assumptions `(H1)`–`(H3)` and conditions `(C1)`–`(C8)` and
`(C10)`–`(C12)`. -/
theorem weak_convergence_strongGlobalSol {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b a m c : ℝ → ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH2 : AssumptionH2 A B) (hH3 : AssumptionH3 t₀ α β b) (hReg : LyapunovFuncReg t₀ a m c)
    (hC1 : ConditionC1 t₀ α a m c) (hC2 : ConditionC2 ρ ν t₀ lam γ α β b a m c)
    (hC3 : ConditionC3 t₀ a c) (hC4 : ConditionC4 t₀ c) (hC5 : ConditionC5 t₀ lam β a m)
    (hC6 : ConditionC6 t₀ γ m) (hC7 : ConditionC7 lam γ m)
    (hC8 : ConditionC8 ρ ν t₀ lam γ α β b a m c)
    (hC10 : ConditionC10 ρ ν t₀ lam γ α β b a m c)
    (hC11 : ConditionC11 ρ ν lam γ α β b a m c) (hC12 : ConditionC12 lam β b a c m)
    (hSol : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x) :
    ∃ xStar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)),
      Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  obtain ⟨xStar, hxStar, hweak, -⟩ :=
    existsUnique_weak_tendsto_zeroSet hH1 hH2 hH3 hReg hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hC10 hC11
      hC12 hSol
  exact ⟨xStar, hxStar, hweak⟩

/-- Combined anchor-distance convergence and weak trajectory convergence to $\mathrm{zer}(A + B)$
along any strong global solution under Assumptions `(H1)`–`(H3)` and conditions `(C1)`–`(C8)` and
`(C10)`–`(C12)`. -/
theorem trajectory_norm_and_weak_convergence {ρ ν t₀ γMin γMax : ℝ} {A : H → Set H} {B : H → H}
    {lam γ α β b a m c : ℝ → ℝ} {x₀ u₀ : H} {x : ℝ → H}
    (hH1 : AssumptionH1Core ρ ν t₀ γMin γMax A B lam γ)
    (hH2 : AssumptionH2 A B) (hH3 : AssumptionH3 t₀ α β b) (hReg : LyapunovFuncReg t₀ a m c)
    (hC1 : ConditionC1 t₀ α a m c) (hC2 : ConditionC2 ρ ν t₀ lam γ α β b a m c)
    (hC3 : ConditionC3 t₀ a c) (hC4 : ConditionC4 t₀ c) (hC5 : ConditionC5 t₀ lam β a m)
    (hC6 : ConditionC6 t₀ γ m) (hC7 : ConditionC7 lam γ m)
    (hC8 : ConditionC8 ρ ν t₀ lam γ α β b a m c)
    (hC10 : ConditionC10 ρ ν t₀ lam γ α β b a m c)
    (hC11 : ConditionC11 ρ ν lam γ α β b a m c) (hC12 : ConditionC12 lam β b a c m)
    (hSol : IsStrongGlobalSol t₀ A B lam γ α β b x₀ u₀ x) :
    (∀ xBar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)),
      ∃ d : ℝ, Tendsto (fun t ↦ ‖x t - xBar‖) atTop (𝓝 d)) ∧
      ∃ xStar ∈ MonotoneOperator.zeroSet (MonotoneOperator.opAdd A (MonotoneOperator.ofFun B)),
        Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H xStar)) :=
  ⟨exists_tendsto_norm_sub_zeroSet hH1 hH3 hReg hC1 hC2 hC3 hC4 hC5 hC6 hC8 hC10 hC12 hSol,
    weak_convergence_strongGlobalSol hH1 hH2 hH3 hReg hC1 hC2 hC3 hC4 hC5 hC6 hC7 hC8 hC10 hC11
      hC12 hSol⟩

end WeakConvergence

end Papers.arxiv_2609_02479
