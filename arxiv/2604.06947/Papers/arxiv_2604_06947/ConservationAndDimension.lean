module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Park Junhu, Youngsoo Ha, Myungjoo Kang,
   "Continuum dynamics from quantised interaction rules", arXiv:2604.06947,
   https://arxiv.org/abs/2604.06947. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_06947.ConsistencyAndEquivalence

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Exact Discrete Conservation and Cartesian Dimensional Extension

Formalization of Lemma 2.8 and Theorem 2.12 of Park, Ha, and Kang (`arXiv:2604.06947`):
1. Exact 1D discrete mass conservation via telescoping on periodic grids (`ZMod N`), reconstructed
   observable conservation, and preservation under arbitrary block coarse-graining aggregation.
2. Canonical $d$-dimensional Cartesian directional extension (`Fin d → ZMod N`), proving exact
   $d$-dimensional integer mass conservation, linear $\mathcal{O}(M)$ per-step arithmetic work
   ($4d$ operations per cell), and $d$-dimensional $\mathcal{O}(\delta)$ update-level consistency
   with the dimension-by-dimension classical split finite-volume operator.

## Main declarations

- `Papers.arxiv_2604_06947.sum_zmod_sub_pred`,
  `Papers.arxiv_2604_06947.discrete_stokes_1d`,
  `Papers.arxiv_2604_06947.discrete_stokes_1d_traj`,
  `Papers.arxiv_2604_06947.reconstruct_mass_conservation_1d`,
  `Papers.arxiv_2604_06947.coarseMass`,
  `Papers.arxiv_2604_06947.coarse_grained_mass_conservation`.
- `Papers.arxiv_2604_06947.fqnmStepND`, `Papers.arxiv_2604_06947.fqnmTrajND`,
  `Papers.arxiv_2604_06947.discreteMassND`, `Papers.arxiv_2604_06947.discrete_stokes_nd`,
  `Papers.arxiv_2604_06947.discrete_stokes_nd_traj`,
  `Papers.arxiv_2604_06947.fqnmStepOpsND`, `Papers.arxiv_2604_06947.fqnm_nd_work_count`,
  `Papers.arxiv_2604_06947.classicalSplitOpND`,
  `Papers.arxiv_2604_06947.operator_quantisation_error_nd`.

## Source correspondence

- `main.tex` (`arXiv:2604.06947`, Section 2.3):
  - `\label{lem:discrete_stokes_1d}`, `\label{eq:exact_conservation}`: `sum_zmod_sub_pred`,
    `discrete_stokes_1d`, `discrete_stokes_1d_traj`, `reconstruct_mass_conservation_1d`,
    `coarseMass`, `coarse_grained_mass_conservation`.
  - `\label{thm:dimension_extension}`, `\label{eq:complexity}`:
    `fqnmStepND`, `fqnmTrajND`, `discreteMassND`, `discrete_stokes_nd`,
    `discrete_stokes_nd_traj`, `fqnmStepOpsND`, `fqnm_nd_work_count`, `classicalSplitOpND`,
    `operator_quantisation_error_nd`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2604_06947

open scoped BigOperators

/-! ### 1. Lemma 2.8: Discrete Green/Stokes Identity in 1D and Coarse-Graining Invariance -/

section DiscreteStokes1D

variable {N : ℕ} [NeZero N]

/-- Periodic discrete divergence sum on $\mathbb{Z}/N\mathbb{Z}$ vanishes identically for any
additive commutative group $G$: $\sum_{i \in \mathbb{Z}/N\mathbb{Z}} (F_i - F_{i-1}) = 0$. -/
theorem sum_zmod_sub_pred {G : Type*} [AddCommGroup G] (F : ZMod N → G) :
    ∑ i : ZMod N, (F i - F (i - 1)) = 0 := by
  rw [Finset.sum_sub_distrib]
  have hshift : ∑ i : ZMod N, F (i - 1) = ∑ i : ZMod N, F i :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) F
  rw [hshift, sub_self]

/-- **Lemma 2.8 (Exact discrete mass conservation in 1D)**:
For any interface transfer rule $\Phi$, one step of `fqnmStep1D Φ` preserves total integer mass:
$\sum_i q_i^{n+1} = \sum_i q_i^n$. -/
theorem discrete_stokes_1d (Φ : ℤ → ℤ → ℤ) (q : ZMod N → ℤ) :
    discreteMass (fqnmStep1D Φ q) = discreteMass q := by
  simp only [discreteMass_def, fqnmStep1D_def, Finset.sum_sub_distrib]
  have hshift : ∑ x : ZMod N, Φ (q (x - 1)) (q x) = ∑ x : ZMod N, Φ (q x) (q (x + 1)) := by
    have hcomp := Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) (fun x ↦ Φ (q x) (q (x + 1)))
    simp only [Equiv.subRight_apply, sub_add_cancel] at hcomp
    exact hcomp
  rw [hshift, sub_self, sub_zero]

/-- Multi-step exact integer mass conservation $\sum_i q_i^n = \sum_i q_i^0$. -/
theorem discrete_stokes_1d_traj (Φ : ℤ → ℤ → ℤ) (q₀ : ZMod N → ℤ) (n : ℕ) :
    discreteMass (fqnmTraj1D Φ q₀ n) = discreteMass q₀ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fqnmTraj1D_succ, discrete_stokes_1d, ih]

/-- Exact mass conservation for reconstructed physical observables $\mathcal{R}_\delta q^n$. -/
theorem reconstruct_mass_conservation_1d (δ : ℝ) (Φ : ℤ → ℤ → ℤ) (q₀ : ZMod N → ℤ) (n : ℕ) :
    ∑ i : ZMod N, reconstruct δ (fqnmTraj1D Φ q₀ n) i = ∑ i : ZMod N, reconstruct δ q₀ i := by
  simp only [reconstruct_def, ← Finset.mul_sum, ← Int.cast_sum, ← discreteMass_def,
    discrete_stokes_1d_traj]

/-- Block-aggregated coarse-grained integer mass on block $b \in \beta$ under partition map
$\pi : \mathbb{Z}/N\mathbb{Z} \to \beta$. -/
def coarseMass {β : Type*} [DecidableEq β] (π : ZMod N → β) (q : ZMod N → ℤ) (b : β) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i : ZMod N ↦ π i = b), q i

theorem coarseMass_def {β : Type*} [DecidableEq β] (π : ZMod N → β) (q : ZMod N → ℤ) (b : β) :
    coarseMass π q b = ∑ i ∈ Finset.univ.filter (fun i : ZMod N ↦ π i = b), q i := rfl

/-- **Lemma 2.8 (Coarse-grained aggregation invariance)**:
For any finite block aggregation $\pi : \mathbb{Z}/N\mathbb{Z} \to \beta$, the sum of
block-aggregated masses equals the total integer mass and is strictly invariant under the FQNM
update. -/
theorem coarse_grained_mass_conservation {β : Type*} [Fintype β] [DecidableEq β]
    (π : ZMod N → β) (Φ : ℤ → ℤ → ℤ) (q : ZMod N → ℤ) :
    ∑ b : β, coarseMass π (fqnmStep1D Φ q) b = ∑ b : β, coarseMass π q b := by
  have hpart : ∀ p : ZMod N → ℤ, ∑ b : β, coarseMass π p b = discreteMass p := fun p ↦ by
    simp only [coarseMass_def, discreteMass_def]
    rw [← Finset.sum_biUnion]
    · congr 1; ext i; simp
    · intro b₁ _ b₂ _ hb
      dsimp only [Function.onFun]
      rw [Finset.disjoint_filter]; intro i _ h1 h2; exact hb (h1.symm.trans h2)
  rw [hpart, hpart, discrete_stokes_1d]

end DiscreteStokes1D

/-! ### 2. Theorem 2.12: Canonical $d$-Dimensional Cartesian Extension -/

section DimensionExtension

/-- $d$-dimensional Cartesian FQNM update by directional composition on `Fin d → ZMod N`:
$q_{\mathbf{i}}^{n+1} = q_{\mathbf{i}}^n - \sum_{m=1}^d (\Phi(q_{\mathbf{i}}^n,
q_{\mathbf{i}+e_m}^n) - \Phi(q_{\mathbf{i}-e_m}^n, q_{\mathbf{i}}^n))$. -/
def fqnmStepND {d N : ℕ} (Φ : ℤ → ℤ → ℤ) (q : (Fin d → ZMod N) → ℤ)
    (idx : Fin d → ZMod N) : ℤ :=
  q idx - ∑ m : Fin d,
    (Φ (q idx) (q (idx + Pi.single m 1)) - Φ (q (idx - Pi.single m 1)) (q idx))

theorem fqnmStepND_def {d N : ℕ} (Φ : ℤ → ℤ → ℤ) (q : (Fin d → ZMod N) → ℤ)
    (idx : Fin d → ZMod N) :
    fqnmStepND Φ q idx = q idx - ∑ m : Fin d,
      (Φ (q idx) (q (idx + Pi.single m 1)) - Φ (q (idx - Pi.single m 1)) (q idx)) := rfl

/-- Multi-step $d$-dimensional FQNM trajectory. -/
def fqnmTrajND {d N : ℕ} (Φ : ℤ → ℤ → ℤ) (q₀ : (Fin d → ZMod N) → ℤ) (n : ℕ) :
    (Fin d → ZMod N) → ℤ :=
  (fqnmStepND Φ)^[n] q₀

@[simp]
theorem fqnmTrajND_zero {d N : ℕ} (Φ : ℤ → ℤ → ℤ) (q₀ : (Fin d → ZMod N) → ℤ) :
    fqnmTrajND Φ q₀ 0 = q₀ := rfl

@[simp]
theorem fqnmTrajND_succ {d N : ℕ} (Φ : ℤ → ℤ → ℤ) (q₀ : (Fin d → ZMod N) → ℤ) (n : ℕ) :
    fqnmTrajND Φ q₀ (n + 1) = fqnmStepND Φ (fqnmTrajND Φ q₀ n) :=
  Function.iterate_succ_apply' (fqnmStepND Φ) n q₀

/-- Total integer mass on the $d$-dimensional periodic Cartesian grid `Fin d → ZMod N`. -/
def discreteMassND {d N : ℕ} [NeZero N] (q : (Fin d → ZMod N) → ℤ) : ℤ :=
  ∑ idx : Fin d → ZMod N, q idx

theorem discreteMassND_def {d N : ℕ} [NeZero N] (q : (Fin d → ZMod N) → ℤ) :
    discreteMassND q = ∑ idx : Fin d → ZMod N, q idx := rfl

/-- **Theorem 2.12 (i) (Exact $d$-dimensional integer mass conservation)**:
Summing `fqnmStepND Φ q` over all cells $\mathbf{i} \in (\mathbb{Z}/N\mathbb{Z})^d$ yields exact
pairwise cancellation along every coordinate direction $m \in \{1, \dots, d\}$. -/
theorem discrete_stokes_nd {d N : ℕ} [NeZero N] (Φ : ℤ → ℤ → ℤ) (q : (Fin d → ZMod N) → ℤ) :
    discreteMassND (fqnmStepND Φ q) = discreteMassND q := by
  simp only [discreteMassND_def, fqnmStepND_def, Finset.sum_sub_distrib]
  have hshift :
      ∑ idx : Fin d → ZMod N, ∑ m : Fin d, Φ (q (idx - Pi.single m 1)) (q idx) =
        ∑ idx : Fin d → ZMod N, ∑ m : Fin d, Φ (q idx) (q (idx + Pi.single m 1)) := by
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    let em : Fin d → ZMod N := Pi.single m 1
    have hcomp := Equiv.sum_comp (Equiv.subRight em)
      (fun (idx : Fin d → ZMod N) ↦ Φ (q idx) (q (idx + em)))
    simp only [Equiv.subRight_apply, sub_add_cancel] at hcomp
    exact hcomp
  rw [hshift, sub_self, sub_zero]

/-- Multi-step exact $d$-dimensional integer mass conservation. -/
theorem discrete_stokes_nd_traj {d N : ℕ} [NeZero N] (Φ : ℤ → ℤ → ℤ)
    (q₀ : (Fin d → ZMod N) → ℤ) (n : ℕ) :
    discreteMassND (fqnmTrajND Φ q₀ n) = discreteMassND q₀ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fqnmTrajND_succ, discrete_stokes_nd, ih]

/-- **Theorem 2.12 (ii) (Exact per-step arithmetic work count in $d$ dimensions)**:
Each cell evaluates $2d$ directional interface transfers ($\Phi(q_{\mathbf{i}},
q_{\mathbf{i} \pm e_m})$) and performs $2d$ integer additions/subtractions, totaling
$4d \cdot M$ operations on $M = N^d$ grid cells (linear $\mathcal{O}(M)$ for fixed $d$). -/
def fqnmStepOpsND (d N : ℕ) : ℕ :=
  4 * d * N ^ d

theorem fqnmStepOpsND_def (d N : ℕ) :
    fqnmStepOpsND d N = 4 * d * N ^ d := rfl

theorem fqnm_nd_work_count (d N : ℕ) [NeZero N] :
    fqnmStepOpsND d N = 4 * d * Fintype.card (Fin d → ZMod N) := by
  simp [fqnmStepOpsND_def, ZMod.card]

/-- Classical $d$-dimensional dimension-by-dimension split finite-volume operator
$\mathcal{O}_h^{(d)}[u]_{\mathbf{i}} = -\sum_{m=1}^d \frac{\mathcal{F}(u_{\mathbf{i}},
u_{\mathbf{i}+e_m}) - \mathcal{F}(u_{\mathbf{i}-e_m}, u_{\mathbf{i}})}{\Delta x}$. -/
noncomputable def classicalSplitOpND {d N : ℕ} (fPos fNeg : ℝ → ℝ) (dx : ℝ)
    (u : (Fin d → ZMod N) → ℝ) (idx : Fin d → ZMod N) : ℝ :=
  -∑ m : Fin d,
    ((classicalSplitFlux fPos fNeg (u idx) (u (idx + Pi.single m 1)) -
        classicalSplitFlux fPos fNeg (u (idx - Pi.single m 1)) (u idx)) / dx)

theorem classicalSplitOpND_def {d N : ℕ} (fPos fNeg : ℝ → ℝ) (dx : ℝ)
    (u : (Fin d → ZMod N) → ℝ) (idx : Fin d → ZMod N) :
    classicalSplitOpND fPos fNeg dx u idx =
      -∑ m : Fin d,
        ((classicalSplitFlux fPos fNeg (u idx) (u (idx + Pi.single m 1)) -
            classicalSplitFlux fPos fNeg (u (idx - Pi.single m 1)) (u idx)) / dx) := rfl

/-- **Theorem 2.12 (iii) ($d$-dimensional $\mathcal{O}(\delta)$ update-level consistency)**:
Summing the one-dimensional $\mathcal{O}(\delta)$ update correspondence across the $d$ coordinate
directions yields an update-level residual bounded by $2 d |\delta| = \mathcal{O}(\delta)$. -/
theorem operator_quantisation_error_nd {d N : ℕ} (fPos fNeg : ℝ → ℝ)
    (dt dx δ : ℝ) (hδ : δ ≠ 0) (q : (Fin d → ZMod N) → ℤ) (idx : Fin d → ZMod N) :
    let ϕPos := transferPos fPos dt dx δ
    let ϕNeg := transferNeg fNeg dt dx δ
    let u := reconstruct δ q
    let uNext := reconstruct δ (fqnmStepND (countFlux ϕPos ϕNeg) q)
    |(uNext idx - u idx) - dt * classicalSplitOpND fPos fNeg dx u idx| ≤ 2 * (d : ℝ) * |δ| := by
  dsimp only
  set ϕPos := transferPos fPos dt dx δ
  set ϕNeg := transferNeg fNeg dt dx δ
  set u := reconstruct δ q
  have hterm : ∀ m : Fin d,
      |(-δ) * (((ϕPos (q idx) : ℝ) + (ϕNeg (q (idx + Pi.single m 1)) : ℝ)) -
          ((ϕPos (q (idx - Pi.single m 1)) : ℝ) + (ϕNeg (q idx) : ℝ))) +
        dt * ((classicalSplitFlux fPos fNeg (u idx) (u (idx + Pi.single m 1)) -
          classicalSplitFlux fPos fNeg (u (idx - Pi.single m 1)) (u idx)) / dx)| ≤
      2 * |δ| := by
    intro m
    let q1D : ZMod 3 → ℤ := fun j ↦
      if j = 0 then q idx else if j = 1 then q (idx + Pi.single m 1) else q (idx - Pi.single m 1)
    have h01 : ((0 : ZMod 3) + 1) = 1 := by decide
    have h0m1 : ((0 : ZMod 3) - 1) = 2 := by decide
    have h20 : ((2 : ZMod 3) = 0) ↔ False := by decide
    have h21 : ((2 : ZMod 3) = 1) ↔ False := by decide
    have h1d := operator_quantisation_error_step fPos fNeg dt dx δ hδ q1D (0 : ZMod 3)
    dsimp only at h1d
    have hq0 : q1D 0 = q idx := rfl
    have hq1 : q1D 1 = q (idx + Pi.single m 1) := by simp [q1D]
    have hq2 : q1D 2 = q (idx - Pi.single m 1) := by simp [q1D, h20, h21]
    have heq :
        (-δ) * (((ϕPos (q idx) : ℝ) + (ϕNeg (q (idx + Pi.single m 1)) : ℝ)) -
            ((ϕPos (q (idx - Pi.single m 1)) : ℝ) + (ϕNeg (q idx) : ℝ))) +
          dt * ((classicalSplitFlux fPos fNeg (u idx) (u (idx + Pi.single m 1)) -
            classicalSplitFlux fPos fNeg (u (idx - Pi.single m 1)) (u idx)) / dx) =
        (reconstruct δ (fqnmStep1D (countFlux (transferPos fPos dt dx δ)
            (transferNeg fNeg dt dx δ)) q1D) 0 - reconstruct δ q1D 0) -
          (-(dt / dx) *
            (classicalSplitFlux fPos fNeg (reconstruct δ q1D 0) (reconstruct δ q1D (0 + 1)) -
              classicalSplitFlux fPos fNeg (reconstruct δ q1D (0 - 1))
                (reconstruct δ q1D 0))) := by
      simp only [u, reconstruct_def, fqnmStep1D_def, countFlux_def, ϕPos, ϕNeg, h01, h0m1,
        hq0, hq1, hq2, Int.cast_sub, Int.cast_add]
      ring
    rw [heq]
    exact h1d
  have hdecomp :
      (reconstruct δ (fqnmStepND (countFlux ϕPos ϕNeg) q) idx - u idx) -
        dt * classicalSplitOpND fPos fNeg dx u idx =
      ∑ m : Fin d,
        ((-δ) * (((ϕPos (q idx) : ℝ) + (ϕNeg (q (idx + Pi.single m 1)) : ℝ)) -
            ((ϕPos (q (idx - Pi.single m 1)) : ℝ) + (ϕNeg (q idx) : ℝ))) +
          dt * ((classicalSplitFlux fPos fNeg (u idx) (u (idx + Pi.single m 1)) -
            classicalSplitFlux fPos fNeg (u (idx - Pi.single m 1)) (u idx)) / dx)) := by
    simp only [u, reconstruct_def, fqnmStepND_def, classicalSplitOpND_def,
      countFlux_def, Int.cast_sub, Int.cast_sum, Int.cast_add]
    rw [mul_sub, sub_sub_cancel_left, mul_neg, sub_neg_eq_add,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hdecomp]
  calc
    |∑ m : Fin d,
        ((-δ) * (((ϕPos (q idx) : ℝ) + (ϕNeg (q (idx + Pi.single m 1)) : ℝ)) -
            ((ϕPos (q (idx - Pi.single m 1)) : ℝ) + (ϕNeg (q idx) : ℝ))) +
          dt * ((classicalSplitFlux fPos fNeg (u idx) (u (idx + Pi.single m 1)) -
            classicalSplitFlux fPos fNeg (u (idx - Pi.single m 1)) (u idx)) / dx))|
      ≤ ∑ m : Fin d,
          |(-δ) * (((ϕPos (q idx) : ℝ) + (ϕNeg (q (idx + Pi.single m 1)) : ℝ)) -
              ((ϕPos (q (idx - Pi.single m 1)) : ℝ) + (ϕNeg (q idx) : ℝ))) +
            dt * ((classicalSplitFlux fPos fNeg (u idx) (u (idx + Pi.single m 1)) -
              classicalSplitFlux fPos fNeg (u (idx - Pi.single m 1)) (u idx)) / dx)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m : Fin d, 2 * |δ| := Finset.sum_le_sum fun m _ ↦ hterm m
    _ = 2 * (d : ℝ) * |δ| := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end DimensionExtension

end Papers.arxiv_2604_06947
