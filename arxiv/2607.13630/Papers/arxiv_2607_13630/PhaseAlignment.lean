module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinonso Onah, Stuart Hadfield, Kristel
   Michielsen, "Separating Geometry From Interference in Constrained Quantum Optimization",
   arXiv:2607.13630 (v4), https://arxiv.org/abs/2607.13630. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.ArcConeBound
public import Papers.arxiv_2607_13630.OFMKernel
public import Papers.arxiv_2607_13630.ShellTransfer

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Fintype.BigOperators

/-!
# Phase Alignment, Cone Amplitude Bounds, and Path-Sum Cancellation Geometry

Formalizes Sections 4.1--4.3 (`subsec:shell-transfer-to-amplitude` and
`subsec:phase-alignment-and-cancellation`) of Onah, Hadfield, and Michielsen, *Separating Geometry
From Interference in Constrained Quantum Optimization* (`arXiv:2607.13630v4`), under standard Lean
axioms:

1. **Lattice normalization and OFM penalty phase arcs** (`subsec:shell-transfer-to-amplitude`):
   single-layer and depth-$p$ phase-cone bounds (`lattice_single_layer_phase_arc`,
   `lattice_gamma_choice_bound`, `lattice_path_cost_phase_arc`) and explicit OFM integer-bounded
   penalty bridges (`ofm_penalty_single_layer_phase_arc`, `ofm_penalty_path_phase_arc`).
2. **Exact path-sum formula** (`lem:exact-path-sum`, `eq:exact-path-sum`): expansion of
   $\langle y \mid \psi_p(\vec{\gamma}, \vec{\beta}) \rangle$ via `pathSummand` (`exact_path_sum`),
   energy-shift phase covariance (`pathSummand_add_const`), modulus `pathWeight`
   (`norm_pathSummand_eq_pathWeight`), and identification with $v_0^{(p)}$
   (`sum_pathWeight_eq_shellWeightVector_zero`).
3. **Cone lower bound and phase-aligned amplitude bounds** (`lem:cone-lower-bound-shell`,
   `thm:phase-aligned-path-sum-lower-bound`): `cone_lower_bound_shell`,
   `phase_aligned_path_sum_lower_bound`, `phase_aligned_path_sum_prob_lower_bound`, and
   `bornProb_ceQaoaState_ge_of_phase_aligned`.
4. **Phase alignment and cancellation geometry** (`subsec:phase-alignment-and-cancellation`):
   `pathPhase`, polar form (`pathSummand_eq_polar`), phasor closure
   (`full_path_phasor_closure_iff`), `angularMargin` and `angular_margin_amplitude_bound`,
   destructive cancellation (`pairwise_path_cancellation`, `energy_induced_pairwise_cancellation`,
   `root_of_unity_path_cancellation`), and strict positivity
   (`target_amplitude_pos_of_phase_aligned`).

## Main declarations

- `Papers.«arxiv-2607.13630».lattice_single_layer_phase_arc`,
  `Papers.«arxiv-2607.13630».lattice_gamma_choice_bound`,
  `Papers.«arxiv-2607.13630».lattice_path_cost_phase_arc`,
  `Papers.«arxiv-2607.13630».ofm_penalty_single_layer_phase_arc`,
  `Papers.«arxiv-2607.13630».ofm_penalty_path_phase_arc`.
- `Papers.«arxiv-2607.13630».extendPathWithTarget`, `Papers.«arxiv-2607.13630».pathSummand`,
  `Papers.«arxiv-2607.13630».pathWeight`, `Papers.«arxiv-2607.13630».exact_path_sum`,
  `Papers.«arxiv-2607.13630».sum_pathWeight_eq_shellWeightVector_zero`.
- `Papers.«arxiv-2607.13630».cone_lower_bound_shell`,
  `Papers.«arxiv-2607.13630».phase_aligned_path_sum_lower_bound`,
  `Papers.«arxiv-2607.13630».phase_aligned_path_sum_prob_lower_bound`,
  `Papers.«arxiv-2607.13630».bornProb_ceQaoaState_ge_of_phase_aligned`.
- `Papers.«arxiv-2607.13630».pathPhase`, `Papers.«arxiv-2607.13630».pathSummand_eq_polar`,
  `Papers.«arxiv-2607.13630».angularMargin`,
  `Papers.«arxiv-2607.13630».angular_margin_amplitude_bound`,
  `Papers.«arxiv-2607.13630».pairwise_path_cancellation`,
  `Papers.«arxiv-2607.13630».energy_induced_pairwise_cancellation`,
  `Papers.«arxiv-2607.13630».root_of_unity_path_cancellation`,
  `Papers.«arxiv-2607.13630».target_amplitude_pos_of_phase_aligned`.

## Source correspondence

Formalizes `subsec:shell-transfer-to-amplitude`, `eq:lattice-normalized-cost`,
`eq:lattice-normalized-cost-range`, `eq:lattice-gamma-choice`, `eq:lattice-single-layer-window`,
`eq:lattice-layer-window`, `eq:lattice-total-cone-width`, `eq:lattice-path-phase-window`,
`eq:lattice-path-cost-phase`, `lem:exact-path-sum`, `eq:exact-path-sum`,
`lem:cone-lower-bound-shell`, `thm:phase-aligned-path-sum-lower-bound`,
`eq:phase-aligned-pointwise`, `eq:phase-aligned-pointwise-prob`,
`subsec:phase-alignment-and-cancellation`, `eq:depth-p-path-summand`, `eq:depth-p-path-polar-form`,
`eq:depth-p-path-weight`, `eq:depth-p-accumulated-path-phase`, `eq:relative-depth-p-path-phase`,
`eq:pairwise-path-cancellation-condition`, `eq:energy-induced-pairwise-cancellation`,
`eq:full-path-phasor-closure`, `eq:root-of-unity-path-cancellation`, `eq:v0-closed-form`,
`eq:path-phase-common-arc`, `eq:cone-factor-angular-margin`, and `eq:angular-margin-amplitude-bound`
from `main.tex` (`arXiv:2607.13630v4`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_13630

open scoped BigOperators InnerProductSpace
open QuantumInformation

/-! ### 1. Lattice Normalization and OFM Penalty Phase Arcs -/

section LatticeNormalization

/-- Single-layer diagonal phase arc: whenever $0 \le \gamma E(x) \le \theta$, the cost-phase
factor $e^{-i \gamma E(x)}$ lies in `Complex.InAngularArc _ (-θ / 2) θ`. -/
theorem lattice_single_layer_phase_arc {α : Type*} (E : α → ℝ) {γ θ : ℝ} {x : α}
    (hlow : 0 ≤ γ * E x) (hup : γ * E x ≤ θ) :
    Complex.InAngularArc (Complex.exp (-Complex.I * (γ : ℂ) * (E x : ℂ))) (-θ / 2) θ := by
  have h := Complex.inAngularArc_neg_I_mul_exp hlow hup
  have h0 : -(0 + θ) / 2 = -θ / 2 := by ring
  have h1 : θ - 0 = θ := sub_zero θ
  have hexp : Complex.exp (-Complex.I * ((γ * E x : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (γ : ℂ) * (E x : ℂ)) := by congr 1; push_cast; ring
  rwa [h0, h1, hexp] at h

/-- Choice of phase angle $\gamma = \theta / T_n$ under normalized spectrum bounds
$0 \le E(x) \le T_n$ gives $0 \le \gamma E(x) \le \theta$ (`eq:lattice-gamma-choice`,
`eq:lattice-single-layer-window`). -/
theorem lattice_gamma_choice_bound {α : Type*} (E : α → ℝ) {T_n θ : ℝ} (hT : 0 < T_n)
    (hθ : 0 < θ) {x : α} (hlow : 0 ≤ E x) (hup : E x ≤ T_n) :
    0 ≤ (θ / T_n) * E x ∧ (θ / T_n) * E x ≤ θ := by
  have hγ : 0 ≤ θ / T_n := div_nonneg hθ.le hT.le
  exact ⟨mul_nonneg hγ hlow,
    (mul_le_mul_of_nonneg_left hup hγ).trans_eq (div_mul_cancel₀ θ hT.ne')⟩

/-- Product of depth-$p$ diagonal cost-phase factors collapses to a single exponential of the
accumulated path cost (`eq:lattice-path-cost-phase`). -/
lemma prod_exp_neg_I_mul_eq_exp_sum {α : Type*} (E : α → ℝ) {p : ℕ} (γ : Fin p → ℝ)
    (x : Fin p → α) :
    ∏ ℓ : Fin p, Complex.exp (-Complex.I * (γ ℓ : ℂ) * (E (x ℓ) : ℂ)) =
      Complex.exp (-Complex.I * ((∑ ℓ : Fin p, γ ℓ * E (x ℓ) : ℝ) : ℂ)) := by
  rw [← Complex.exp_sum]; congr 1; push_cast
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ℓ _ ↦ by ring

/-- Accumulated depth-$p$ path phase window (`eq:lattice-path-phase-window`). -/
lemma lattice_path_phase_window {α : Type*} (E : α → ℝ) {p : ℕ} (γ θ : Fin p → ℝ)
    (hγE : ∀ ℓ : Fin p, ∀ z : α, 0 ≤ γ ℓ * E z ∧ γ ℓ * E z ≤ θ ℓ) (x : Fin p → α) :
    0 ≤ ∑ ℓ : Fin p, γ ℓ * E (x ℓ) ∧ ∑ ℓ : Fin p, γ ℓ * E (x ℓ) ≤ ∑ ℓ : Fin p, θ ℓ := by
  exact ⟨Finset.sum_nonneg fun ℓ _ ↦ (hγE ℓ (x ℓ)).1,
    Finset.sum_le_sum fun ℓ _ ↦ (hγE ℓ (x ℓ)).2⟩

/-- Depth-$p$ lattice-normalized diagonal cost phases along any path lie in the common angular arc
centered at $-\bigl(\sum_\ell \theta_\ell\bigr) / 2$ of width $\sum_\ell \theta_\ell$
(`eq:lattice-path-cost-phase`). -/
theorem lattice_path_cost_phase_arc {α : Type*} (E : α → ℝ) {p : ℕ} (γ θ : Fin p → ℝ)
    (hγE : ∀ ℓ : Fin p, ∀ z : α, 0 ≤ γ ℓ * E z ∧ γ ℓ * E z ≤ θ ℓ) (x : Fin p → α) :
    Complex.InAngularArc (∏ ℓ : Fin p, Complex.exp (-Complex.I * (γ ℓ : ℂ) * (E (x ℓ) : ℂ)))
        (-(∑ ℓ : Fin p, θ ℓ) / 2) (∑ ℓ : Fin p, θ ℓ) ∧
      ∏ ℓ : Fin p, Complex.exp (-Complex.I * (γ ℓ : ℂ) * (E (x ℓ) : ℂ)) =
        Complex.exp (-Complex.I * ((∑ ℓ : Fin p, γ ℓ * E (x ℓ) : ℝ) : ℂ)) := by
  have hprod := prod_exp_neg_I_mul_eq_exp_sum E γ x
  have hwin := lattice_path_phase_window E γ θ hγE x
  have harc := Complex.inAngularArc_neg_I_mul_exp hwin.1 hwin.2
  have h0 : -(0 + ∑ ℓ : Fin p, θ ℓ) / 2 = -(∑ ℓ : Fin p, θ ℓ) / 2 := by ring
  rw [h0, sub_zero, ← hprod] at harc
  exact ⟨harc, hprod⟩

/-- Explicit single-layer OFM penalty phase-cone bridge (`subsec:shell-transfer-to-amplitude`,
`def:kernel-requirement`(a)): for `Epen` satisfying `IsIntegerBoundedPenalty m n tMax Epen` with
`0 < tMax` and `0 < θ`, choosing `γ = θ / tMax` places `exp(-i γ Epen(x))` in
`Complex.InAngularArc _ (-θ / 2) θ` for every one-hot configuration `x : Fin m → Fin n`. -/
theorem ofm_penalty_single_layer_phase_arc {m n tMax : ℕ}
    {Epen : (Fin (m * n) → Bool) → ℝ} (hpen : IsIntegerBoundedPenalty m n tMax Epen)
    (htMax : 0 < tMax) {θ : ℝ} (hθ : 0 < θ) (x : Fin m → Fin n) :
    Complex.InAngularArc
      (Complex.exp (-Complex.I * ((θ / (tMax : ℝ) : ℝ) : ℂ) *
        (Epen (productOneHotBits x) : ℂ)))
      (-θ / 2) θ := by
  obtain ⟨k, hk, hEq⟩ := isIntegerBoundedPenalty_iff.mp hpen x
  obtain ⟨h1, h2⟩ := lattice_gamma_choice_bound (fun z ↦ Epen (productOneHotBits z))
    (Nat.cast_pos.mpr htMax) hθ (hEq ▸ Nat.cast_nonneg k) (hEq ▸ Nat.cast_le.mpr hk)
  exact lattice_single_layer_phase_arc (fun z ↦ Epen (productOneHotBits z)) h1 h2

/-- Explicit depth-$p$ OFM penalty path phase-cone bridge (`subsec:shell-transfer-to-amplitude`,
`def:kernel-requirement`(a)): for `Epen` satisfying `IsIntegerBoundedPenalty m n tMax Epen` with
`0 < tMax` and `0 < θ ℓ`, choosing `γ ℓ = θ ℓ / tMax` places the depth-$p$ product of penalty
phases along any one-hot path in `Complex.InAngularArc _ (-(∑ ℓ, θ ℓ) / 2) (∑ ℓ, θ ℓ)`. -/
theorem ofm_penalty_path_phase_arc {m n tMax p : ℕ}
    {Epen : (Fin (m * n) → Bool) → ℝ} (hpen : IsIntegerBoundedPenalty m n tMax Epen)
    (htMax : 0 < tMax) {θ : Fin p → ℝ} (hθ : ∀ ℓ : Fin p, 0 < θ ℓ)
    (x : Fin p → Fin m → Fin n) :
    Complex.InAngularArc
        (∏ ℓ : Fin p, Complex.exp (-Complex.I * ((θ ℓ / (tMax : ℝ) : ℝ) : ℂ) *
          (Epen (productOneHotBits (x ℓ)) : ℂ)))
        (-(∑ ℓ : Fin p, θ ℓ) / 2) (∑ ℓ : Fin p, θ ℓ) ∧
      ∏ ℓ : Fin p, Complex.exp (-Complex.I * ((θ ℓ / (tMax : ℝ) : ℝ) : ℂ) *
          (Epen (productOneHotBits (x ℓ)) : ℂ)) =
        Complex.exp (-Complex.I *
          ((∑ ℓ : Fin p, (θ ℓ / (tMax : ℝ)) * Epen (productOneHotBits (x ℓ)) : ℝ) : ℂ)) := by
  refine lattice_path_cost_phase_arc (fun z ↦ Epen (productOneHotBits z))
    (fun ℓ ↦ θ ℓ / (tMax : ℝ)) θ (fun ℓ z ↦ ?_) x
  obtain ⟨k, hk, hEq⟩ := isIntegerBoundedPenalty_iff.mp hpen z
  exact lattice_gamma_choice_bound (fun w ↦ Epen (productOneHotBits w))
    (Nat.cast_pos.mpr htMax) (hθ ℓ) (hEq ▸ Nat.cast_nonneg k) (hEq ▸ Nat.cast_le.mpr hk)

end LatticeNormalization

/-! ### 2. Exact Path-Sum Formula (`lem:exact-path-sum`) -/

section ExactPathSum

/-- Appends the terminal configuration $y \in [n]^m$ to a length-$p$ configuration tuple
$x : \mathrm{Fin}\,p \to \mathrm{Fin}\,m \to \mathrm{Fin}\,n$. -/
def extendPathWithTarget {m n p : ℕ} (y : Fin m → Fin n) (x : Fin p → Fin m → Fin n) :
    Fin (p + 1) → Fin m → Fin n :=
  Fin.snoc (α := fun _ ↦ Fin m → Fin n) x y

lemma extendPathWithTarget_def {m n p : ℕ} (y : Fin m → Fin n) (x : Fin p → Fin m → Fin n) :
    extendPathWithTarget y x = Fin.snoc (α := fun _ ↦ Fin m → Fin n) x y := by rfl

@[simp, grind =]
lemma extendPathWithTarget_castSucc {m n p : ℕ} (y : Fin m → Fin n)
    (x : Fin p → Fin m → Fin n) (i : Fin p) :
    extendPathWithTarget y x i.castSucc = x i := by
  exact Fin.snoc_castSucc (α := fun _ ↦ Fin m → Fin n) y x i

@[simp, grind =]
lemma extendPathWithTarget_last {m n p : ℕ} (y : Fin m → Fin n) (x : Fin p → Fin m → Fin n) :
    extendPathWithTarget y x (Fin.last p) = y := by
  exact Fin.snoc_last (α := fun _ ↦ Fin m → Fin n) y x

/-- Any path `x : Fin (p + 1) → Fin m → Fin n` equals `extendPathWithTarget` applied to its
terminal coordinate and prefix. -/
lemma extendPathWithTarget_last_castSucc {m n p : ℕ} (x : Fin (p + 1) → Fin m → Fin n) :
    extendPathWithTarget (x (Fin.last p)) (x ∘ Fin.castSucc) = x := by
  ext i b; exact Fin.lastCases (by simp) (fun _ ↦ by simp) i

/-- The depth-$p$ complex path summand
$A(x_0, \dots, x_{p-1}; y) = \prod_{\ell=0}^{p-1} e^{-i \gamma_\ell E(x_\ell)}
\langle x_{\ell+1} \mid U_M(\beta_\ell) \mid x_\ell \rangle$ with $x_p := y$
(`eq:depth-p-path-summand`). -/
noncomputable def pathSummand (m n : ℕ) (E : (Fin (m * n) → Bool) → ℝ) {p : ℕ}
    (γ β : Fin p → ℝ) (y : Fin m → Fin n) (x : Fin p → Fin m → Fin n) : ℂ :=
  ∏ ℓ : Fin p,
    (Complex.exp (-Complex.I * (γ ℓ : ℂ) * (E (productOneHotBits (x ℓ)) : ℂ)) *
      ⟪productOneHotKet (extendPathWithTarget y x ℓ.succ),
        completeXYProductMixer m n (β ℓ) (productOneHotKet (x ℓ))⟫_ℂ)

lemma pathSummand_def (m n : ℕ) (E : (Fin (m * n) → Bool) → ℝ) {p : ℕ}
    (γ β : Fin p → ℝ) (y : Fin m → Fin n) (x : Fin p → Fin m → Fin n) :
    pathSummand m n E γ β y x =
      ∏ ℓ : Fin p,
        (Complex.exp (-Complex.I * (γ ℓ : ℂ) * (E (productOneHotBits (x ℓ)) : ℂ)) *
          ⟪productOneHotKet (extendPathWithTarget y x ℓ.succ),
            completeXYProductMixer m n (β ℓ) (productOneHotKet (x ℓ))⟫_ℂ) := by rfl

@[simp]
lemma pathSummand_zero (m n : ℕ) (E : (Fin (m * n) → Bool) → ℝ) (γ β : Fin 0 → ℝ)
    (y : Fin m → Fin n) (x : Fin 0 → Fin m → Fin n) :
    pathSummand m n E γ β y x = 1 := by exact Finset.prod_empty

/-- Global phase shift covariance of `pathSummand` (`subsec:shell-transfer-to-amplitude`): adding
a constant $\eta_0$ to $E$ rotates every depth-$p$ path summand by
$\exp(-i \eta_0 \sum_\ell \gamma_\ell)$. -/
theorem pathSummand_add_const (m n : ℕ) (E : (Fin (m * n) → Bool) → ℝ) (η₀ : ℝ) {p : ℕ}
    (γ β : Fin p → ℝ) (y : Fin m → Fin n) (x : Fin p → Fin m → Fin n) :
    pathSummand m n (fun z ↦ E z + η₀) γ β y x =
      Complex.exp (-Complex.I * (η₀ : ℂ) * ((∑ ℓ : Fin p, γ ℓ : ℝ) : ℂ)) *
        pathSummand m n E γ β y x := by
  rw [pathSummand_def, pathSummand_def]
  have hfac : ∀ ℓ : Fin p,
      Complex.exp (-Complex.I * (γ ℓ : ℂ) * ((E (productOneHotBits (x ℓ)) + η₀ : ℝ) : ℂ)) *
          ⟪productOneHotKet (extendPathWithTarget y x ℓ.succ),
            completeXYProductMixer m n (β ℓ) (productOneHotKet (x ℓ))⟫_ℂ =
        Complex.exp (-Complex.I * (η₀ : ℂ) * (γ ℓ : ℂ)) *
          (Complex.exp (-Complex.I * (γ ℓ : ℂ) * (E (productOneHotBits (x ℓ)) : ℂ)) *
            ⟪productOneHotKet (extendPathWithTarget y x ℓ.succ),
              completeXYProductMixer m n (β ℓ) (productOneHotKet (x ℓ))⟫_ℂ) := fun ℓ ↦ by
    rw [← mul_assoc]; congr 1; rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hfac, Finset.prod_mul_distrib, ← Complex.exp_sum]
  congr 2; push_cast; rw [Finset.mul_sum]

/-- The real path-transfer weight
$w(x_0, \dots, x_{p-1}; y) = \prod_{\ell=0}^{p-1}
|\langle x_{\ell+1} \mid U_M(\beta_\ell) \mid x_\ell \rangle|$ with $x_p := y$
(`eq:depth-p-path-weight`). -/
noncomputable def pathWeight (m n : ℕ) {p : ℕ} (β : Fin p → ℝ)
    (y : Fin m → Fin n) (x : Fin p → Fin m → Fin n) : ℝ :=
  ∏ ℓ : Fin p,
    ‖⟪productOneHotKet (extendPathWithTarget y x ℓ.succ),
      completeXYProductMixer m n (β ℓ) (productOneHotKet (x ℓ))⟫_ℂ‖

lemma pathWeight_def (m n : ℕ) {p : ℕ} (β : Fin p → ℝ)
    (y : Fin m → Fin n) (x : Fin p → Fin m → Fin n) :
    pathWeight m n β y x =
      ∏ ℓ : Fin p,
        ‖⟪productOneHotKet (extendPathWithTarget y x ℓ.succ),
          completeXYProductMixer m n (β ℓ) (productOneHotKet (x ℓ))⟫_ℂ‖ := by rfl

/-- Nonnegativity of `pathWeight`. -/
lemma pathWeight_nonneg (m n : ℕ) {p : ℕ} (β : Fin p → ℝ)
    (y : Fin m → Fin n) (x : Fin p → Fin m → Fin n) :
    0 ≤ pathWeight m n β y x := by
  rw [pathWeight_def]; exact Finset.prod_nonneg fun _ _ ↦ norm_nonneg _

private lemma norm_exp_neg_I_mul_ofReal (a b : ℝ) :
    ‖Complex.exp (-Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
  have h : -Complex.I * (a : ℂ) * (b : ℂ) = ((-(a * b) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- The modulus of `pathSummand` equals `pathWeight`. -/
@[simp]
theorem norm_pathSummand_eq_pathWeight (m n : ℕ) (E : (Fin (m * n) → Bool) → ℝ) {p : ℕ}
    (γ β : Fin p → ℝ) (y : Fin m → Fin n) (x : Fin p → Fin m → Fin n) :
    ‖pathSummand m n E γ β y x‖ = pathWeight m n β y x := by
  rw [pathSummand_def, pathWeight_def, norm_prod]
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  rw [norm_mul, norm_exp_neg_I_mul_ofReal, one_mul]

/-- The total path weight over all depth-$p$ paths ending at $y$ equals the target-shell
weight $v_0^{(p)}$ (`eq:v0-closed-form`, proof of `thm:phase-aligned-path-sum-lower-bound`)
for $n \ge 2$. -/
theorem sum_pathWeight_eq_shellWeightVector_zero {m n : ℕ} (hn : 2 ≤ n) {p : ℕ}
    (β : Fin p → ℝ) (y : Fin m → Fin n) :
    ∑ x : Fin p → Fin m → Fin n, pathWeight m n β y x =
      shellWeightVector m n (fun j ↦ if hj : j < p then β ⟨j, hj⟩ else 0) p 0 := by
  let βext : ℕ → ℝ := fun j ↦ if hj : j < p then β ⟨j, hj⟩ else 0
  rw [shellWeightVector_zero_eq_sum_paths hn y βext p]
  symm
  refine Finset.sum_bij (fun q _ ↦ fun i : Fin p ↦ q i.castSucc)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro q₁ hq₁ q₂ hq₂ heq
    have hq₁y : q₁ (Fin.last p) = y := (Finset.mem_filter.mp hq₁).2
    have hq₂y : q₂ (Fin.last p) = y := (Finset.mem_filter.mp hq₂).2
    ext i b
    induction i using Fin.lastCases with
    | last => rw [hq₁y, hq₂y]
    | cast j => exact congrArg Fin.val (congrFun (congrFun heq j) b)
  · intro x _
    exact ⟨extendPathWithTarget y x,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, extendPathWithTarget_last y x⟩,
      funext fun i ↦ extendPathWithTarget_castSucc y x i⟩
  · intro q hq
    have hqy : q (Fin.last p) = y := (Finset.mem_filter.mp hq).2
    rw [mixerPathWeight_def, pathWeight_def]
    refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
    have hβ : βext ℓ.1 = β ℓ := by simp [βext, ℓ.isLt]
    have hsucc : extendPathWithTarget y (fun i : Fin p ↦ q i.castSucc) ℓ.succ = q ℓ.succ := by
      induction hℓ : ℓ.succ using Fin.lastCases with
      | last => rw [extendPathWithTarget_last, hqy]
      | cast j => rw [extendPathWithTarget_castSucc]
    rw [hβ, hsucc]

private def snocPathEquiv (m n p : ℕ) :
    (Fin p → Fin m → Fin n) × (Fin m → Fin n) ≃ (Fin (p + 1) → Fin m → Fin n) where
  toFun xz := extendPathWithTarget xz.2 xz.1
  invFun x := (x ∘ Fin.castSucc, x (Fin.last p))
  left_inv xz := by
    exact Prod.ext (funext fun i ↦ extendPathWithTarget_castSucc xz.2 xz.1 i)
      (extendPathWithTarget_last xz.2 xz.1)
  right_inv x := by exact extendPathWithTarget_last_castSucc x

private lemma pathSummand_snoc {m n p : ℕ} (E : (Fin (m * n) → Bool) → ℝ)
    (γ β : Fin (p + 1) → ℝ) (y z : Fin m → Fin n) (x' : Fin p → Fin m → Fin n) :
    pathSummand m n E γ β y (extendPathWithTarget z x') =
      pathSummand m n E (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc) z x' *
        (Complex.exp (-Complex.I * (γ (Fin.last p) : ℂ) * (E (productOneHotBits z) : ℂ)) *
          ⟪productOneHotKet y,
            completeXYProductMixer m n (β (Fin.last p)) (productOneHotKet z)⟫_ℂ) := by
  rw [pathSummand_def, Fin.prod_univ_castSucc, pathSummand_def]
  have hprefix :
      (∏ ℓ : Fin p,
        Complex.exp (-Complex.I * (γ ℓ.castSucc : ℂ) *
            (E (productOneHotBits (extendPathWithTarget z x' ℓ.castSucc)) : ℂ)) *
          ⟪productOneHotKet (extendPathWithTarget y (extendPathWithTarget z x') ℓ.castSucc.succ),
            completeXYProductMixer m n (β ℓ.castSucc)
              (productOneHotKet (extendPathWithTarget z x' ℓ.castSucc))⟫_ℂ) =
      ∏ ℓ : Fin p,
        Complex.exp (-Complex.I * ((γ ∘ Fin.castSucc) ℓ : ℂ) *
            (E (productOneHotBits (x' ℓ)) : ℂ)) *
          ⟪productOneHotKet (extendPathWithTarget z x' ℓ.succ),
            completeXYProductMixer m n ((β ∘ Fin.castSucc) ℓ)
              (productOneHotKet (x' ℓ))⟫_ℂ := by
    refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
    have h1 : ℓ.castSucc.succ = ℓ.succ.castSucc := Fin.ext (by simp)
    rw [h1, extendPathWithTarget_castSucc y (extendPathWithTarget z x') ℓ.succ,
      extendPathWithTarget_castSucc z x' ℓ]
    rfl
  have hlast_succ : (Fin.last p).succ = Fin.last (p + 1) := Fin.ext (by simp)
  rw [hprefix, hlast_succ, extendPathWithTarget_last, extendPathWithTarget_last]

/-- Exact depth-$p$ path-sum expansion (`lem:exact-path-sum`, `eq:exact-path-sum`): for every
target configuration $y \in [n]^m$ and circuit depth $p \in \mathbb{N}$,
$\langle y \mid \psi_p(\vec{\gamma}, \vec{\beta}) \rangle =
\frac{1}{n^{m/2}} \sum_{x_0, \dots, x_{p-1} \in [n]^m} A(x_0, \dots, x_{p-1}; y)$. -/
theorem exact_path_sum (m n : ℕ) (E : (Fin (m * n) → Bool) → ℝ) {p : ℕ}
    (γ β : Fin p → ℝ) (y : Fin m → Fin n) :
    ⟪productOneHotKet y, ceQaoaState m n E γ β⟫_ℂ =
      ((1 / Real.sqrt (n ^ m : ℕ) : ℝ) : ℂ) *
        ∑ x : Fin p → Fin m → Fin n, pathSummand m n E γ β y x := by
  induction p generalizing y with
  | zero =>
    rw [ceQaoaState_zero, inner_productOneHotKet_productUniformOneHotState]
    have hsum : (∑ x : Fin 0 → Fin m → Fin n, pathSummand m n E γ β y x) = 1 := by simp
    rw [hsum, mul_one]
  | succ p ih =>
    let ψp := ceQaoaState m n E (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc)
    have hexp : ψp = ∑ z : Fin m → Fin n, ⟪productOneHotKet z, ψp⟫_ℂ • productOneHotKet z :=
      eq_sum_inner_productOneHotKet_of_mem (ceQaoaState_mem_productOneHotSubspace m n E _ _)
    have hstep :
        ⟪productOneHotKet y, ceQaoaState m n E γ β⟫_ℂ =
          ∑ z : Fin m → Fin n,
            ⟪productOneHotKet z, ψp⟫_ℂ *
              (Complex.exp (-Complex.I * (γ (Fin.last p) : ℂ) *
                  (E (productOneHotBits z) : ℂ)) *
                ⟪productOneHotKet y,
                  completeXYProductMixer m n (β (Fin.last p)) (productOneHotKet z)⟫_ℂ) := by
      rw [ceQaoaState_succ]
      change ⟪productOneHotKet y,
        ceQaoaLayer m n E (γ (Fin.last p)) (β (Fin.last p)) ψp⟫_ℂ = _
      conv_lhs => rw [hexp]
      rw [ceQaoaLayer_apply, map_sum, map_sum, inner_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [map_smul, map_smul, inner_smul_right]; congr 1
      have hdiag : diagPhaseUnitary (γ (Fin.last p)) E (productOneHotKet z) =
          Complex.exp (-Complex.I * (γ (Fin.last p) : ℂ) * (E (productOneHotBits z) : ℂ)) •
            productOneHotKet z := by
        rw [productOneHotKet_def, diagPhaseUnitary_ket, ← productOneHotKet_def]
      rw [hdiag, map_smul, inner_smul_right]
    rw [hstep]; simp_rw [ψp, ih]
    have hpull :
        (∑ z : Fin m → Fin n,
          (((1 / Real.sqrt (n ^ m : ℕ) : ℝ) : ℂ) *
              ∑ x' : Fin p → Fin m → Fin n,
                pathSummand m n E (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc) z x') *
            (Complex.exp (-Complex.I * (γ (Fin.last p) : ℂ) *
                (E (productOneHotBits z) : ℂ)) *
              ⟪productOneHotKet y,
                completeXYProductMixer m n (β (Fin.last p)) (productOneHotKet z)⟫_ℂ)) =
          ((1 / Real.sqrt (n ^ m : ℕ) : ℝ) : ℂ) *
            ∑ z : Fin m → Fin n, ∑ x' : Fin p → Fin m → Fin n,
              pathSummand m n E (γ ∘ Fin.castSucc) (β ∘ Fin.castSucc) z x' *
                (Complex.exp (-Complex.I * (γ (Fin.last p) : ℂ) *
                    (E (productOneHotBits z) : ℂ)) *
                  ⟪productOneHotKet y,
                    completeXYProductMixer m n (β (Fin.last p)) (productOneHotKet z)⟫_ℂ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    rw [hpull]; congr 1; rw [Finset.sum_comm]
    exact (Fintype.sum_prod_type' _).symm.trans
      (Fintype.sum_equiv (snocPathEquiv m n p) _ _ fun xz ↦
        (pathSummand_snoc E γ β y xz.2 xz.1).symm)

end ExactPathSum

/-! ### 3. Cone Lower Bound and Phase-Aligned Amplitude Bounds -/

section PhaseAlignedLowerBounds

/-- Cone lower bound for complex sums (`lem:cone-lower-bound-shell`): if complex summands $z_j$
($j \in s$) lie in a common angular arc of width $\Theta \in [0, \pi)$, then
$\cos(\Theta / 2) \sum_{j \in s} \|z_j\| \le \left\| \sum_{j \in s} z_j \right\|$. -/
theorem cone_lower_bound_shell {ι : Type*} (s : Finset ι) (z : ι → ℂ) {α Θ : ℝ}
    (hΘ0 : 0 ≤ Θ) (hΘpi : Θ < Real.pi) (hz : ∀ j ∈ s, Complex.InAngularArc (z j) α Θ) :
    Real.cos (Θ / 2) * ∑ j ∈ s, ‖z j‖ ≤ ‖∑ j ∈ s, z j‖ := by
  exact Complex.norm_sum_mem_ge_cos_half_mul_sum_norm s z hΘ0 hΘpi hz

/-- Born-probability relation for a multi-register one-hot computational basis configuration:
`bornProb ψ (productOneHotBits y) = ‖⟪productOneHotKet y, ψ⟫_ℂ‖ ^ 2`. -/
lemma bornProb_productOneHotBits_eq_norm_sq_inner {m n : ℕ} (ψ : QubitSpace (m * n))
    (y : Fin m → Fin n) :
    bornProb ψ (productOneHotBits y) = ‖⟪productOneHotKet y, ψ⟫_ℂ‖ ^ 2 := by
  rw [bornProb_apply, productOneHotKet_def, inner_ket_left]

/-- Phase-aligned path-sum amplitude lower bound (`thm:phase-aligned-path-sum-lower-bound`,
`eq:phase-aligned-pointwise`): for $n \ge 2$ and $y \in [n]^m$, if all depth-$p$ path summands
lie in a common angular arc of width $\Theta < \pi$, then
$\frac{1}{n^{m/2}} \cos(\Theta / 2) \, v_0^{(p)} \le
|\langle y \mid \psi_p(\vec{\gamma}, \vec{\beta}) \rangle|$. -/
theorem phase_aligned_path_sum_lower_bound {m n p : ℕ} (hn : 2 ≤ n)
    (E : (Fin (m * n) → Bool) → ℝ) (γ β : Fin p → ℝ) (y : Fin m → Fin n) {α Θ : ℝ}
    (hΘ : Θ < Real.pi)
    (harc : ∀ x : Fin p → Fin m → Fin n, Complex.InAngularArc (pathSummand m n E γ β y x) α Θ) :
    (1 / Real.sqrt (n ^ m : ℕ)) * Real.cos (Θ / 2) *
        shellWeightVector m n (fun j ↦ if hj : j < p then β ⟨j, hj⟩ else 0) p 0 ≤
      ‖⟪productOneHotKet y, ceQaoaState m n E γ β⟫_ℂ‖ := by
  have hΘ0 : 0 ≤ Θ := Complex.nonneg_of_inAngularArc (harc (fun _ ↦ y))
  have hcone := Complex.cos_half_mul_sum_norm_le_norm_sum
    (fun x ↦ pathSummand m n E γ β y x) hΘ0 hΘ harc
  simp_rw [norm_pathSummand_eq_pathWeight] at hcone
  rw [sum_pathWeight_eq_shellWeightVector_zero hn β y] at hcone
  have hamp : ‖⟪productOneHotKet y, ceQaoaState m n E γ β⟫_ℂ‖ =
      (1 / Real.sqrt (n ^ m : ℕ)) *
        ‖∑ x : Fin p → Fin m → Fin n, pathSummand m n E γ β y x‖ := by
    rw [exact_path_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  rw [hamp, mul_assoc]
  exact mul_le_mul_of_nonneg_left hcone (by positivity)

/-- Phase-aligned path-sum Born-probability lower bound
(`thm:phase-aligned-path-sum-lower-bound`, `eq:phase-aligned-pointwise-prob`). -/
theorem phase_aligned_path_sum_prob_lower_bound {m n p : ℕ} (hn : 2 ≤ n)
    (E : (Fin (m * n) → Bool) → ℝ) (γ β : Fin p → ℝ) (y : Fin m → Fin n) {α Θ : ℝ}
    (hΘ : Θ < Real.pi)
    (harc : ∀ x : Fin p → Fin m → Fin n, Complex.InAngularArc (pathSummand m n E γ β y x) α Θ) :
    (1 / ((n ^ m : ℕ) : ℝ)) * Real.cos (Θ / 2) ^ 2 *
        shellWeightVector m n (fun j ↦ if hj : j < p then β ⟨j, hj⟩ else 0) p 0 ^ 2 ≤
      ‖⟪productOneHotKet y, ceQaoaState m n E γ β⟫_ℂ‖ ^ 2 := by
  have hΘ0 : 0 ≤ Θ := Complex.nonneg_of_inAngularArc (harc (fun _ ↦ y))
  have hcos : 0 ≤ Real.cos (Θ / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hv0 : 0 ≤ shellWeightVector m n (fun j ↦ if hj : j < p then β ⟨j, hj⟩ else 0) p 0 := by
    rw [← sum_pathWeight_eq_shellWeightVector_zero hn β y]
    exact Finset.sum_nonneg fun x _ ↦ pathWeight_nonneg m n β y x
  have hlin := phase_aligned_path_sum_lower_bound hn E γ β y hΘ harc
  have hsq := pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by positivity) hcos) hv0) hlin 2
  have hn_pos : (0 : ℝ) < (n ^ m : ℕ) := Nat.cast_pos.mpr (Nat.pow_pos (by omega))
  have hsqrt_sq : (1 / Real.sqrt (n ^ m : ℕ)) ^ 2 = 1 / ((n ^ m : ℕ) : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt hn_pos.le]
  calc
    (1 / ((n ^ m : ℕ) : ℝ)) * Real.cos (Θ / 2) ^ 2 *
        shellWeightVector m n (fun j ↦ if hj : j < p then β ⟨j, hj⟩ else 0) p 0 ^ 2
      = ((1 / Real.sqrt (n ^ m : ℕ)) * Real.cos (Θ / 2) *
          shellWeightVector m n (fun j ↦ if hj : j < p then β ⟨j, hj⟩ else 0) p 0) ^ 2 := by
        rw [mul_pow, mul_pow, hsqrt_sq]
    _ ≤ ‖⟪productOneHotKet y, ceQaoaState m n E γ β⟫_ℂ‖ ^ 2 := hsq

/-- Born-probability formulation of `phase_aligned_path_sum_prob_lower_bound`. -/
theorem bornProb_ceQaoaState_ge_of_phase_aligned {m n p : ℕ} (hn : 2 ≤ n)
    (E : (Fin (m * n) → Bool) → ℝ) (γ β : Fin p → ℝ) (y : Fin m → Fin n) {α Θ : ℝ}
    (hΘ : Θ < Real.pi)
    (harc : ∀ x : Fin p → Fin m → Fin n, Complex.InAngularArc (pathSummand m n E γ β y x) α Θ) :
    (1 / ((n ^ m : ℕ) : ℝ)) * Real.cos (Θ / 2) ^ 2 *
        shellWeightVector m n (fun j ↦ if hj : j < p then β ⟨j, hj⟩ else 0) p 0 ^ 2 ≤
      bornProb (ceQaoaState m n E γ β) (productOneHotBits y) := by
  rw [bornProb_productOneHotBits_eq_norm_sq_inner]
  exact phase_aligned_path_sum_prob_lower_bound hn E γ β y hΘ harc

end PhaseAlignedLowerBounds

/-! ### 4. Phase Alignment and Cancellation Geometry -/

section AlignmentAndCancellation

/-- Accumulated depth-$p$ path phase $\phi(x_0, \dots, x_{p-1}; y)$ combining the diagonal cost
phases $-\sum_\ell \gamma_\ell E(x_\ell)$ and mixer arguments (`eq:depth-p-accumulated-path-phase`).
-/
noncomputable def pathPhase (m n : ℕ) (E : (Fin (m * n) → Bool) → ℝ) {p : ℕ}
    (γ β : Fin p → ℝ) (y : Fin m → Fin n) (x : Fin p → Fin m → Fin n) : ℝ :=
  -(∑ ℓ : Fin p, γ ℓ * E (productOneHotBits (x ℓ))) +
    ∑ ℓ : Fin p,
      Complex.arg
        ⟪productOneHotKet (extendPathWithTarget y x ℓ.succ),
          completeXYProductMixer m n (β ℓ) (productOneHotKet (x ℓ))⟫_ℂ

lemma pathPhase_def (m n : ℕ) (E : (Fin (m * n) → Bool) → ℝ) {p : ℕ}
    (γ β : Fin p → ℝ) (y : Fin m → Fin n) (x : Fin p → Fin m → Fin n) :
    pathPhase m n E γ β y x =
      -(∑ ℓ : Fin p, γ ℓ * E (productOneHotBits (x ℓ))) +
        ∑ ℓ : Fin p,
          Complex.arg
            ⟪productOneHotKet (extendPathWithTarget y x ℓ.succ),
              completeXYProductMixer m n (β ℓ) (productOneHotKet (x ℓ))⟫_ℂ := by rfl

/-- Exact polar representation (`eq:depth-p-path-polar-form`):
$A(x_0, \dots, x_{p-1}; y) = w(x_0, \dots, x_{p-1}; y) \, e^{i \phi(x_0, \dots, x_{p-1}; y)}$. -/
theorem pathSummand_eq_polar (m n : ℕ) (E : (Fin (m * n) → Bool) → ℝ) {p : ℕ}
    (γ β : Fin p → ℝ) (y : Fin m → Fin n) (x : Fin p → Fin m → Fin n) :
    pathSummand m n E γ β y x =
      (pathWeight m n β y x : ℂ) *
        Complex.exp (Complex.I * (pathPhase m n E γ β y x : ℂ)) := by
  rw [pathSummand_def, pathWeight_def, pathPhase_def]
  have hfac : ∀ ℓ : Fin p,
      Complex.exp (-Complex.I * (γ ℓ : ℂ) * (E (productOneHotBits (x ℓ)) : ℂ)) *
          ⟪productOneHotKet (extendPathWithTarget y x ℓ.succ),
            completeXYProductMixer m n (β ℓ) (productOneHotKet (x ℓ))⟫_ℂ =
        (‖⟪productOneHotKet (extendPathWithTarget y x ℓ.succ),
            completeXYProductMixer m n (β ℓ) (productOneHotKet (x ℓ))⟫_ℂ‖ : ℂ) *
          Complex.exp (Complex.I * ((-(γ ℓ * E (productOneHotBits (x ℓ))) +
            Complex.arg ⟪productOneHotKet (extendPathWithTarget y x ℓ.succ),
              completeXYProductMixer m n (β ℓ) (productOneHotKet (x ℓ))⟫_ℂ : ℝ) : ℂ)) := fun ℓ ↦ by
    let z : ℂ := ⟪productOneHotKet (extendPathWithTarget y x ℓ.succ),
      completeXYProductMixer m n (β ℓ) (productOneHotKet (x ℓ))⟫_ℂ
    change Complex.exp (-Complex.I * (γ ℓ : ℂ) * (E (productOneHotBits (x ℓ)) : ℂ)) * z =
      (‖z‖ : ℂ) * Complex.exp (Complex.I *
        ((-(γ ℓ * E (productOneHotBits (x ℓ))) + z.arg : ℝ) : ℂ))
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  simp_rw [hfac, Finset.prod_mul_distrib, Complex.ofReal_prod, ← Complex.exp_sum]
  congr 2; push_cast
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]

/-- Common-arc criterion (`eq:path-phase-common-arc`): whenever
$|\phi(x_0, \dots, x_{p-1}; y) - \alpha| \le \Theta / 2$, `pathSummand` lies in
`Complex.InAngularArc _ α Θ`. -/
lemma inAngularArc_pathSummand_of_abs_pathPhase_sub_le {m n p : ℕ}
    (E : (Fin (m * n) → Bool) → ℝ) (γ β : Fin p → ℝ) (y : Fin m → Fin n)
    (x : Fin p → Fin m → Fin n) {α Θ : ℝ}
    (hφ : |pathPhase m n E γ β y x - α| ≤ Θ / 2) :
    Complex.InAngularArc (pathSummand m n E γ β y x) α Θ := by
  exact ⟨pathWeight m n β y x, pathWeight_nonneg m n β y x, pathPhase m n E γ β y x, hφ,
    pathSummand_eq_polar m n E γ β y x⟩

/-- Relative accumulated phase between two depth-$p$ paths (`eq:relative-depth-p-path-phase`). -/
lemma pathPhase_sub (m n : ℕ) (E : (Fin (m * n) → Bool) → ℝ) {p : ℕ}
    (γ β : Fin p → ℝ) (y : Fin m → Fin n) (x x' : Fin p → Fin m → Fin n) :
    pathPhase m n E γ β y x - pathPhase m n E γ β y x' =
      -(∑ ℓ : Fin p, γ ℓ * (E (productOneHotBits (x ℓ)) - E (productOneHotBits (x' ℓ)))) +
        ∑ ℓ : Fin p,
          (Complex.arg
              ⟪productOneHotKet (extendPathWithTarget y x ℓ.succ),
                completeXYProductMixer m n (β ℓ) (productOneHotKet (x ℓ))⟫_ℂ -
            Complex.arg
              ⟪productOneHotKet (extendPathWithTarget y x' ℓ.succ),
                completeXYProductMixer m n (β ℓ) (productOneHotKet (x' ℓ))⟫_ℂ) := by
  rw [pathPhase_def, pathPhase_def]; simp_rw [mul_sub, Finset.sum_sub_distrib]; ring

/-- Exact phasor-closure characterization of vanishing target amplitude
(`eq:full-path-phasor-closure`, `eq:weighted-path-phasor-closure`). -/
theorem full_path_phasor_closure_iff (m n : ℕ) (E : (Fin (m * n) → Bool) → ℝ) {p : ℕ}
    (γ β : Fin p → ℝ) (y : Fin m → Fin n) :
    ⟪productOneHotKet y, ceQaoaState m n E γ β⟫_ℂ = 0 ↔
      ∑ x : Fin p → Fin m → Fin n,
        (pathWeight m n β y x : ℂ) *
          Complex.exp (Complex.I * (pathPhase m n E γ β y x : ℂ)) = 0 := by
  have hpos : 0 < (n ^ m : ℕ) := by
    cases m with
    | zero => simp
    | succ m' => exact Nat.pow_pos (Fin.pos (y 0))
  have hcoef : ((1 / Real.sqrt (n ^ m : ℕ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity))
  rw [exact_path_sum]; simp_rw [← pathSummand_eq_polar]
  exact mul_eq_zero_iff_left hcoef

/-- Angular margin $\delta_p := \pi - \Theta_p$ separating an angular arc width $\Theta_p$ from
the semicircle boundary $\pi$ (`subsec:phase-alignment-and-cancellation`). -/
noncomputable def angularMargin (Θ : ℝ) : ℝ :=
  Real.pi - Θ

lemma angularMargin_def (Θ : ℝ) : angularMargin Θ = Real.pi - Θ := by rfl

/-- Half-angle sine conversion $\cos(\Theta / 2) = \sin(\delta / 2)$ for $\delta = \pi - \Theta$
(`eq:cone-factor-angular-margin`). -/
lemma cos_half_eq_sin_half_angularMargin (Θ : ℝ) :
    Real.cos (Θ / 2) = Real.sin (angularMargin Θ / 2) := by
  rw [angularMargin_def, show (Real.pi - Θ) / 2 = Real.pi / 2 - Θ / 2 by ring,
    Real.sin_pi_div_two_sub]

/-- Angular-margin sine amplitude bound (`eq:angular-margin-amplitude-bound`): with angular margin
$\delta_p = \pi - \Theta > 0$,
$\frac{1}{n^{m/2}} \sin(\delta_p / 2) \, v_0^{(p)} \le
|\langle y \mid \psi_p(\vec{\gamma}, \vec{\beta}) \rangle|$. -/
theorem angular_margin_amplitude_bound {m n p : ℕ} (hn : 2 ≤ n)
    (E : (Fin (m * n) → Bool) → ℝ) (γ β : Fin p → ℝ) (y : Fin m → Fin n) {α Θ : ℝ}
    (hΘ : Θ < Real.pi)
    (harc : ∀ x : Fin p → Fin m → Fin n, Complex.InAngularArc (pathSummand m n E γ β y x) α Θ) :
    (1 / Real.sqrt (n ^ m : ℕ)) * Real.sin (angularMargin Θ / 2) *
        shellWeightVector m n (fun j ↦ if hj : j < p then β ⟨j, hj⟩ else 0) p 0 ≤
      ‖⟪productOneHotKet y, ceQaoaState m n E γ β⟫_ℂ‖ := by
  rw [← cos_half_eq_sin_half_angularMargin]
  exact phase_aligned_path_sum_lower_bound hn E γ β y hΘ harc

/-- Pairwise path cancellation (`eq:pairwise-path-cancellation-condition`): two depth-$p$ path
summands with equal path weights and relative accumulated phase $\Delta\phi \equiv \pi \pmod{2\pi}$
cancel destructively. -/
theorem pairwise_path_cancellation {m n p : ℕ} (E : (Fin (m * n) → Bool) → ℝ)
    (γ β : Fin p → ℝ) (y : Fin m → Fin n) (x x' : Fin p → Fin m → Fin n)
    (hw : pathWeight m n β y x = pathWeight m n β y x')
    (hφ : ∃ k : ℤ, pathPhase m n E γ β y x - pathPhase m n E γ β y x' =
      (2 * k + 1) * Real.pi) :
    pathSummand m n E γ β y x + pathSummand m n E γ β y x' = 0 := by
  have hnorm : ‖pathSummand m n E γ β y x‖ = ‖pathSummand m n E γ β y x'‖ := by
    rw [norm_pathSummand_eq_pathWeight, norm_pathSummand_eq_pathWeight, hw]
  exact Complex.add_eq_zero_of_norm_eq_of_sub_eq_odd_mul_pi
    (pathWeight_nonneg m n β y x) (pathWeight_nonneg m n β y x') hnorm
    (pathSummand_eq_polar m n E γ β y x) (pathSummand_eq_polar m n E γ β y x') hφ

/-- Energy-induced pairwise cancellation (`eq:energy-induced-pairwise-cancellation`): if two paths
have equal weights and the same accumulated mixer phase, and their accumulated cost difference
satisfies $\sum_\ell \gamma_\ell (E(x_\ell) - E(x'_\ell)) \equiv \pi \pmod{2\pi}$, then their
path summands cancel destructively. -/
theorem energy_induced_pairwise_cancellation {m n p : ℕ} (E : (Fin (m * n) → Bool) → ℝ)
    (γ β : Fin p → ℝ) (y : Fin m → Fin n) (x x' : Fin p → Fin m → Fin n)
    (hw : pathWeight m n β y x = pathWeight m n β y x')
    (hmix :
      (∑ ℓ : Fin p, Complex.arg ⟪productOneHotKet (extendPathWithTarget y x ℓ.succ),
          completeXYProductMixer m n (β ℓ) (productOneHotKet (x ℓ))⟫_ℂ) =
        ∑ ℓ : Fin p, Complex.arg ⟪productOneHotKet (extendPathWithTarget y x' ℓ.succ),
          completeXYProductMixer m n (β ℓ) (productOneHotKet (x' ℓ))⟫_ℂ)
    (hE : ∃ k : ℤ,
      ∑ ℓ : Fin p, γ ℓ * (E (productOneHotBits (x ℓ)) - E (productOneHotBits (x' ℓ))) =
        (2 * k + 1) * Real.pi) :
    pathSummand m n E γ β y x + pathSummand m n E γ β y x' = 0 := by
  obtain ⟨k, hk⟩ := hE
  have hφ : pathPhase m n E γ β y x - pathPhase m n E γ β y x' =
      (2 * ((-k - 1 : ℤ) : ℝ) + 1) * Real.pi := by
    rw [pathPhase_sub]
    have hmix_zero :
        (∑ ℓ : Fin p,
          (Complex.arg ⟪productOneHotKet (extendPathWithTarget y x ℓ.succ),
              completeXYProductMixer m n (β ℓ) (productOneHotKet (x ℓ))⟫_ℂ -
            Complex.arg ⟪productOneHotKet (extendPathWithTarget y x' ℓ.succ),
              completeXYProductMixer m n (β ℓ) (productOneHotKet (x' ℓ))⟫_ℂ)) = 0 := by
      rw [Finset.sum_sub_distrib, hmix, sub_self]
    rw [hmix_zero, add_zero, hk]; push_cast; ring
  exact pairwise_path_cancellation E γ β y x x' hw ⟨-k - 1, hφ⟩

/-- Cyclic root-of-unity sector cancellation (`eq:root-of-unity-path-cancellation`): if the
depth-$p$ paths partition into $q \ge 2$ equally weighted sectors whose phases are shifted by
$2\pi j / q$, then the coherent target amplitude vanishes identically. -/
theorem root_of_unity_path_cancellation {m n p q : ℕ} (hq : 2 ≤ q)
    (E : (Fin (m * n) → Bool) → ℝ) (γ β : Fin p → ℝ) (y : Fin m → Fin n)
    (S : Fin q → Finset (Fin p → Fin m → Fin n))
    (hdisj : (Set.univ : Set (Fin q)).PairwiseDisjoint S)
    (hcover : Finset.univ.biUnion S = Finset.univ)
    (W φ₀ : ℝ) (hw : ∀ j : Fin q, ∑ x ∈ S j, pathWeight m n β y x = W)
    (hφ : ∀ j : Fin q, ∀ x ∈ S j,
      ∃ k : ℤ, pathPhase m n E γ β y x = φ₀ + 2 * Real.pi * (j : ℝ) / q + k * (2 * Real.pi)) :
    ⟪productOneHotKet y, ceQaoaState m n E γ β⟫_ℂ = 0 := by
  rw [exact_path_sum]
  have hsum : (∑ x : Fin p → Fin m → Fin n, pathSummand m n E γ β y x) = 0 := by
    rw [← hcover,
      Finset.sum_biUnion (fun a _ b _ hab ↦ hdisj (Set.mem_univ a) (Set.mem_univ b) hab)]
    have hsec : ∀ j : Fin q,
        ∑ x ∈ S j, pathSummand m n E γ β y x =
          (W : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / q) := fun j ↦ by
      have hterm : ∀ x ∈ S j,
          pathSummand m n E γ β y x =
            (pathWeight m n β y x : ℂ) * (Complex.exp (Complex.I * (φ₀ : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / q)) := fun x hx ↦ by
        obtain ⟨k, hk⟩ := hφ j x hx
        rw [pathSummand_eq_polar, hk]; congr 1
        have harg : Complex.I * ((φ₀ + 2 * Real.pi * (j : ℝ) / q +
              (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
            (Complex.I * (φ₀ : ℂ) + 2 * Real.pi * Complex.I * (j : ℂ) / q) +
              (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
        rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Complex.ofReal_sum, hw j, ← mul_assoc]
    simp_rw [hsec, ← Finset.mul_sum, Complex.sum_exp_two_pi_mul_div_eq_zero hq, mul_zero]
  rw [hsum, mul_zero]

/-- Strict positivity of the target amplitude under acute phase alignment ($\Theta < \pi$) for
$n \ge 2$, using $q_n(\beta) \ge 1$ so that $v_0^{(p)} \ge 1 > 0$. -/
theorem target_amplitude_pos_of_phase_aligned {m n p : ℕ} (hn : 2 ≤ n)
    (E : (Fin (m * n) → Bool) → ℝ) (γ β : Fin p → ℝ) (y : Fin m → Fin n) {α Θ : ℝ}
    (hΘ : Θ < Real.pi)
    (harc : ∀ x : Fin p → Fin m → Fin n, Complex.InAngularArc (pathSummand m n E γ β y x) α Θ) :
    0 < ‖⟪productOneHotKet y, ceQaoaState m n E γ β⟫_ℂ‖ := by
  have hΘ0 : 0 ≤ Θ := Complex.nonneg_of_inAngularArc (harc (fun _ ↦ y))
  have hcos_pos : 0 < Real.cos (Θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hn_pos : 0 < (n ^ m : ℕ) := Nat.pow_pos (by omega)
  have hinv_pos : 0 < 1 / Real.sqrt (n ^ m : ℕ) := by positivity
  have hv0_ge : 1 ≤ shellWeightVector m n (fun j ↦ if hj : j < p then β ⟨j, hj⟩ else 0) p 0 := by
    rw [shellWeightVector_zero_eq_prod]
    exact Finset.prod_induction _ (fun x : ℝ ↦ 1 ≤ x)
      (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl
      (fun j _ ↦ one_le_pow₀ (one_le_oneLayerTransferWeight hn _))
  exact lt_of_lt_of_le (mul_pos (mul_pos hinv_pos hcos_pos) (by linarith))
    (phase_aligned_path_sum_lower_bound hn E γ β y hΘ harc)

end AlignmentAndCancellation

end Papers.arxiv_2607_13630
