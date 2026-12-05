module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, Lilu Sahu, "Well-posedness
   for a class of $n\times n$ hyperbolic systems and shock stability for the viscous
   approximation", arXiv:2609.13989, https://arxiv.org/abs/2609.13989. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13989.Defs
public import TauCeti.Analysis.Holder.Iterated

import all Papers.arxiv_2609_13989.Defs
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Holder.JetBounds

/-!
# Decoupling, Reconstruction, and Viscous Cauchy Counterexample (`arxiv-2609.13989`)

Formalizes Section 3 of Rahul Barthwal & Lilu Sahu (2026), *"Well-posedness for a class of
$n\times n$ hyperbolic systems and shock stability for the viscous approximation"*,
`arXiv:2609.13989`: parabolic–transport decoupling, reconstruction equivalence, and the Case 2
counterexample refuting Proposition 3.2 (`lem:global_viscous`).

## Main declarations

- `Papers.arxiv_2609_13989.laplacian_eq_sum_coordPartial`,
  `Papers.arxiv_2609_13989.norm_sq_gradient_eq_sum_coordPartial_sq`:
  coordinate representations of the Euclidean Laplacian and squared gradient norm.
- `Papers.arxiv_2609_13989.viscous_pde_iff_expanded`,
  `Papers.arxiv_2609_13989.scalar_pde_of_expanded`,
  `Papers.arxiv_2609_13989.ratio_pde_of_expanded`: equivalence with `(3.7)` and decoupling into
  `(3.4)-(3.5)`.
- `Papers.arxiv_2609_13989.invariantDomain`,
  `Papers.arxiv_2609_13989.viscous_pde_of_decoupled_pdes`: invariant candidate set `(3.16)`
  and converse reconstruction equivalence.
- `Papers.arxiv_2609_13989.counterG`, `Papers.arxiv_2609_13989.counterK`,
  `Papers.arxiv_2609_13989.counterV`, `Papers.arxiv_2609_13989.counterInit`,
  `Papers.arxiv_2609_13989.viscous_exits_of_pde_at_zero`: explicit $C_b^{2+1/2}$ datum and
  immediate exit from $\mathcal{U}$ and $\mathcal{I}$ refuting Proposition 3.2.

## Source correspondence

- `main.tex`, Section 3 (`sec: viscous`, lines 942-1475):
  - `lem:decoupled_system` and `(3.7)` (L971-1126): `viscous_pde_iff_expanded`,
    `scalar_pde_of_expanded`, `ratio_pde_of_expanded`.
  - Reconstruction (L1445-1474): `contDiff_reconstructState_spatial`,
    `eq_zero_of_fderiv_V_eq_zero_of_fderiv_ratioVec_eq_zero`, `viscous_pde_of_decoupled_pdes`.
  - `lem:global_viscous` (L1128-1170): refuted by `viscous_exits_of_pde_at_zero` (see
    `README.md#formalization-notes`).

## Formalization Notes

Proposition 3.2 (`lem:global_viscous`, `main.tex:1128`) is false as stated: with `n = 2`,
`d = 1`, `k = 1`, `c = 1`, `m = 1`, `M = 2`, `V(u) = u_2`, and smooth bounded initial datum
`U_0(x) = (1, 3/2 + (1/2) \tanh x) \in C_b^{2+1/2}(\mathbb{R}; [1,2]^2)`, every classical
solution satisfies $\partial_t u_1(0,0) = -1/2 < 0$ and immediately exits $\mathcal{U}$ and
$\mathcal{I}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_13989

open Set Filter Topology
open scoped ContDiff Gradient InnerProductSpace NNReal

/-! ### 1. Euclidean Coordinate Calculus, Expanded Viscous System, and Decoupling -/

section CoordinateCalculusAndDecoupling

/-- Euclidean Laplacian as the sum of second coordinate partials. -/
theorem laplacian_eq_sum_coordPartial {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin d)) :
    Laplacian.laplacian f x =
      ∑ j : Fin d, coordPartial j (fun y ↦ coordPartial j f y) x := by
  have hL := congr_fun
    (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (f := f) (EuclideanSpace.basisFun (Fin d) ℝ)) x
  rw [hL]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply]
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  have hfun : (fun y ↦ coordPartial j f y) =
      fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1) := by
    ext y; exact coordPartial_apply j f y
  rw [coordPartial_apply, hfun, TauCeti.fderiv_clm_apply_const_apply hdiff]
  rfl

/-- Squared Euclidean norm of the gradient as the sum of squared coordinate partials. -/
theorem norm_sq_gradient_eq_sum_coordPartial_sq {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient f x‖ ^ 2 = ∑ j : Fin d, coordPartial j f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,
    ← (EuclideanSpace.basisFun (Fin d) ℝ).sum_inner_mul_inner (gradient f x) (gradient f x)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcomm : ⟪EuclideanSpace.single j (1 : ℝ), gradient f x⟫_ℝ =
      ⟪gradient f x, EuclideanSpace.single j 1⟫_ℝ := real_inner_comm _ _
  rw [EuclideanSpace.basisFun_apply, hcomm, inner_gradient_left, ← coordPartial_apply, sq]

private theorem differentiableAt_coneC_V {n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {W : EuclideanSpace ℝ (Fin n)}
    (hW : W ∈ coneC hn G) : DifferentiableAt ℝ V W := by
  rw [isAdmissibleVelocity_iff] at hV
  have hopen : IsOpen (coneC hn G) := isOpen_coneC hn hV.2.2.2.1
  exact (hV.2.2.2.2.2.2.2.1.contDiffAt (hopen.mem_nhds hW)).differentiableAt (by simp)

private theorem differentiableAt_ratioVec_coord {n : ℕ} (hn : 0 < n) (l : Fin (n - 1))
    {W : EuclideanSpace ℝ (Fin n)} (hW : firstCoord hn W ≠ 0) :
    DifferentiableAt ℝ (fun Z ↦ ratioVec hn Z l) W := by
  have hopen : IsOpen {Z : EuclideanSpace ℝ (Fin n) | firstCoord hn Z ≠ 0} :=
    isOpen_ne.preimage (contDiff_firstCoord hn (m := 0)).continuous
  have hcont : ContDiffOn ℝ ∞ (fun W ↦ ratioVec hn W l) {W | firstCoord hn W ≠ 0} :=
    (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.comp_contDiffOn (contDiffOn_ratioVec hn (m := ∞))
  exact (hcont.contDiffAt (hopen.mem_nhds hW)).differentiableAt (by simp)

private theorem fderiv_ratioVec_self {n : ℕ} (hn : 0 < n) {W : EuclideanSpace ℝ (Fin n)}
    (hW : firstCoord hn W ≠ 0) (l : Fin (n - 1)) :
    fderiv ℝ (fun Z ↦ ratioVec hn Z l) W W = 0 := by
  have hdiff := differentiableAt_ratioVec_coord hn l hW
  have hcurve : HasDerivAt (fun lam : ℝ ↦ lam • W) W 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const W
  have hW1 : HasFDerivAt (fun Z ↦ ratioVec hn Z l)
      (fderiv ℝ (fun Z ↦ ratioVec hn Z l) W) ((1 : ℝ) • W) := by
    simpa [one_smul] using hdiff.hasFDerivAt
  have hev : ((fun Z ↦ ratioVec hn Z l) ∘ fun lam : ℝ ↦ lam • W) =ᶠ[𝓝 (1 : ℝ)]
      fun _ ↦ ratioVec hn W l := by
    filter_upwards [eventually_gt_nhds (zero_lt_one)] with lam hlam
    change ratioVec hn (lam • W) l = ratioVec hn W l
    simp [ratioVec_apply, mul_div_mul_left _ _ hlam.ne']
  exact ((hW1.comp_hasDerivAt (1 : ℝ) hcurve).congr_of_eventuallyEq hev.symm).unique
    (hasDerivAt_const (1 : ℝ) _)

/-- Equivalence between the divergence-form viscous PDE `(3.1)` and the expanded form
`(3.7)` at a point `(x, t)` whenever `y ↦ U y t` is `C^1` and `y ↦ V(U y t)` is `C^2`. -/
theorem viscous_pde_iff_expanded {d n : ℕ} {ε : ℝ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hU_diff : DifferentiableAt ℝ (fun y ↦ U y t) x)
    (hVU_c2 : ContDiff ℝ 2 (fun y ↦ V (U y t))) :
    (deriv (fun s ↦ U x s) t +
        ∑ j : Fin d, coordPartial j (fun y ↦ V (U y t) • U y t) x =
      ε • ∑ j : Fin d,
        coordPartial j (fun y ↦ coordPartial j (fun z ↦ V (U z t)) y • U y t) x) ↔
    (deriv (fun s ↦ U x s) t +
        ∑ j : Fin d,
          (V (U x t) - ε * coordPartial j (fun y ↦ V (U y t)) x) •
            coordPartial j (fun y ↦ U y t) x =
      (ε * Laplacian.laplacian (fun y ↦ V (U y t)) x -
        ∑ j : Fin d, coordPartial j (fun y ↦ V (U y t)) x) • U x t) := by
  have hVU_diff : DifferentiableAt ℝ (fun y ↦ V (U y t)) x :=
    (hVU_c2.differentiable (by norm_num)) x
  have hVU_c1 : ContDiff ℝ 1 (fderiv ℝ (fun y ↦ V (U y t))) :=
    hVU_c2.fderiv_right (by norm_num)
  have hflux :
      ∑ j : Fin d, coordPartial j (fun y ↦ V (U y t) • U y t) x =
        ∑ j : Fin d, V (U x t) • coordPartial j (fun y ↦ U y t) x +
          (∑ j : Fin d, coordPartial j (fun y ↦ V (U y t)) x) • U x t := by
    rw [Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coordPartial_apply, fderiv_fun_smul hVU_diff hU_diff]
    simp [coordPartial_apply]
  have hvisc :
      ε • ∑ j : Fin d,
          coordPartial j (fun y ↦ coordPartial j (fun z ↦ V (U z t)) y • U y t) x =
        ∑ j : Fin d, (ε * coordPartial j (fun y ↦ V (U y t)) x) •
            coordPartial j (fun y ↦ U y t) x +
          (ε * Laplacian.laplacian (fun y ↦ V (U y t)) x) • U x t := by
    rw [Finset.smul_sum, laplacian_eq_sum_coordPartial hVU_c2 x, Finset.mul_sum,
      Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_diff : DifferentiableAt ℝ (fun y ↦ coordPartial j (fun z ↦ V (U z t)) y) x := by
      simp only [coordPartial_apply]
      exact (hVU_c1.differentiable (by norm_num) x).clm_apply (differentiableAt_const _)
    rw [coordPartial_apply, fderiv_fun_smul hj_diff hU_diff]
    simp [coordPartial_apply, smul_add, smul_smul]
  rw [hflux, hvisc]
  simp only [sub_smul, Finset.sum_sub_distrib]
  constructor <;> intro h <;> rw [← sub_eq_zero]
  · have h0 := sub_eq_zero.mpr h; rw [← h0]; abel
  · have h0 := sub_eq_zero.mpr h; rw [← h0]; abel

/-- Expanded viscous equation `(3.7)` implies the scalar velocity PDE `(3.4)` for
`Vsol(x, t) = V(U(x, t))`. -/
theorem scalar_pde_of_expanded {d n : ℕ} {hn : 0 < n} {ε k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V)
    {U : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hU_cone : U x t ∈ coneC hn G)
    (hU_dx : DifferentiableAt ℝ (fun y ↦ U y t) x)
    (hU_dt : DifferentiableAt ℝ (fun s ↦ U x s) t)
    (hexp : deriv (fun s ↦ U x s) t +
        ∑ j : Fin d,
          (V (U x t) - ε * coordPartial j (fun y ↦ V (U y t)) x) •
            coordPartial j (fun y ↦ U y t) x =
      (ε * Laplacian.laplacian (fun y ↦ V (U y t)) x -
        ∑ j : Fin d, coordPartial j (fun y ↦ V (U y t)) x) • U x t) :
    deriv (fun s ↦ V (U x s)) t +
        (k + 1) * V (U x t) * ∑ j : Fin d, coordPartial j (fun y ↦ V (U y t)) x =
      ε * (k * V (U x t) * Laplacian.laplacian (fun y ↦ V (U y t)) x +
        ‖gradient (fun y ↦ V (U y t)) x‖ ^ 2) := by
  have hVd := differentiableAt_coneC_V hV hU_cone
  have hdt : deriv (fun s ↦ V (U x s)) t =
      fderiv ℝ V (U x t) (deriv (fun s ↦ U x s) t) :=
    (hVd.hasFDerivAt.comp_hasDerivAt t hU_dt.hasDerivAt).deriv
  have hdx : ∀ j : Fin d, coordPartial j (fun y ↦ V (U y t)) x =
      fderiv ℝ V (U x t) (coordPartial j (fun y ↦ U y t) x) := fun j ↦ by
    have hcomp := (hVd.hasFDerivAt.comp x hU_dx.hasFDerivAt).fderiv
    dsimp only [Function.comp_def] at hcomp
    rw [coordPartial_apply, coordPartial_apply, hcomp, ContinuousLinearMap.comp_apply]
  have heul : fderiv ℝ V (U x t) (U x t) = k * V (U x t) := by
    rw [← inner_gradient_left, euler_homogeneity hV hU_cone]
  have hmap := congr_arg (fderiv ℝ V (U x t)) hexp
  simp only [map_add, map_sum, map_smul, smul_eq_mul] at hmap
  rw [← hdt, heul] at hmap
  have hsum :
      ∑ j : Fin d, (V (U x t) - ε * coordPartial j (fun y ↦ V (U y t)) x) *
          (fderiv ℝ V (U x t)) (coordPartial j (fun y ↦ U y t) x) =
        V (U x t) * ∑ j : Fin d, coordPartial j (fun y ↦ V (U y t)) x -
          ε * ‖gradient (fun y ↦ V (U y t)) x‖ ^ 2 := by
    rw [norm_sq_gradient_eq_sum_coordPartial_sq, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hdx j]; ring
  rw [hsum] at hmap
  linarith

/-- Expanded viscous equation `(3.7)` implies the ratio transport PDE `(3.5)` for
`θ_l(x, t) = ratioVec hn (U(x, t)) l`. -/
theorem ratio_pde_of_expanded {d n : ℕ} {hn : 0 < n} {ε : ℝ}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hU_u1 : firstCoord hn (U x t) ≠ 0)
    (hU_dx : DifferentiableAt ℝ (fun y ↦ U y t) x)
    (hU_dt : DifferentiableAt ℝ (fun s ↦ U x s) t)
    (hexp : deriv (fun s ↦ U x s) t +
        ∑ j : Fin d,
          (V (U x t) - ε * coordPartial j (fun y ↦ V (U y t)) x) •
            coordPartial j (fun y ↦ U y t) x =
      (ε * Laplacian.laplacian (fun y ↦ V (U y t)) x -
        ∑ j : Fin d, coordPartial j (fun y ↦ V (U y t)) x) • U x t)
    (l : Fin (n - 1)) :
    deriv (fun s ↦ ratioVec hn (U x s) l) t +
        ∑ j : Fin d,
          (V (U x t) - ε * coordPartial j (fun y ↦ V (U y t)) x) *
            coordPartial j (fun y ↦ ratioVec hn (U y t) l) x = 0 := by
  have hRd := differentiableAt_ratioVec_coord hn l hU_u1
  have hdt : deriv (fun s ↦ ratioVec hn (U x s) l) t =
      fderiv ℝ (fun Z ↦ ratioVec hn Z l) (U x t) (deriv (fun s ↦ U x s) t) :=
    (hRd.hasFDerivAt.comp_hasDerivAt t hU_dt.hasDerivAt).deriv
  have hdx : ∀ j : Fin d, coordPartial j (fun y ↦ ratioVec hn (U y t) l) x =
      fderiv ℝ (fun Z ↦ ratioVec hn Z l) (U x t) (coordPartial j (fun y ↦ U y t) x) :=
    fun j ↦ by
      have hcomp := (hRd.hasFDerivAt.comp x hU_dx.hasFDerivAt).fderiv
      dsimp only [Function.comp_def] at hcomp
      rw [coordPartial_apply, coordPartial_apply, hcomp, ContinuousLinearMap.comp_apply]
  have hmap := congr_arg (fderiv ℝ (fun Z ↦ ratioVec hn Z l) (U x t)) hexp
  simp only [map_add, map_sum, map_smul, smul_eq_mul,
    fderiv_ratioVec_self hn hU_u1 l, mul_zero] at hmap
  rw [← hdt] at hmap
  convert hmap using 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hdx j]

/-- **Lemma 3.1 (`lem:decoupled_system`, cone version)**: any classical `C^{2,1}` viscous solution
`U` in `coneC hn G` gives a scalar velocity solution `Vsol(x, t) = V(U x t)` of `(3.4)` and
ratio transport solutions `θ_l(x, t) = ratioVec hn (U x t) l` of `(3.5)`. -/
theorem lemma_3_1_decoupled_system_of_coneC {d n : ℕ} {hn : 0 < n} {ε k c T : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V)
    {U₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {U : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hsol : IsViscousCauchySol ε T (coneC hn G) V U₀ U) :
    IsScalarVelocitySol ε k T (fun x ↦ V (U₀ x)) (fun x t ↦ V (U x t)) ∧
      ∀ l : Fin (n - 1),
        IsRatioTransportSol ε T (fun x t ↦ V (U x t))
          (fun x ↦ ratioVec hn (U₀ x) l) (fun x t ↦ ratioVec hn (U x t) l) := by
  have hopenG : IsOpen G := by rw [isAdmissibleVelocity_iff] at hV; exact hV.2.2.2.1
  have hopenC : IsOpen (coneC hn G) := isOpen_coneC hn hopenG
  have hVc2 : ContDiffOn ℝ 2 V (coneC hn G) := by
    rw [isAdmissibleVelocity_iff] at hV
    exact hV.2.2.2.2.2.2.2.1.of_le (by simp)
  have hV_c2 : ∀ t ∈ Icc 0 T, ContDiff ℝ 2 (fun y ↦ V (U y t)) := fun t ht ↦
    hVc2.comp_contDiff (hsol.2.1 t ht) fun y ↦ hsol.2.2.2.2.1 y t ht
  have hopenU1 : IsOpen { Z : EuclideanSpace ℝ (Fin n) | firstCoord hn Z ≠ 0 } :=
    isOpen_ne.preimage (contDiff_firstCoord hn (m := 0)).continuous
  have hexp : ∀ x, ∀ t ∈ Icc 0 T,
      deriv (fun s ↦ U x s) t +
          ∑ j : Fin d,
            (V (U x t) - ε * coordPartial j (fun y ↦ V (U y t)) x) •
              coordPartial j (fun y ↦ U y t) x =
        (ε * Laplacian.laplacian (fun y ↦ V (U y t)) x -
          ∑ j : Fin d, coordPartial j (fun y ↦ V (U y t)) x) • U x t := fun x t ht ↦
    (viscous_pde_iff_expanded ((hsol.2.1 t ht).differentiable (by norm_num) x)
      (hV_c2 t ht)).mp (hsol.2.2.2.2.2 x t ht)
  refine ⟨⟨fun x ↦ by dsimp only; rw [hsol.1 x], hV_c2, ?_, ?_, ?_, ?_⟩, fun l ↦ ?_⟩
  · intro x
    exact hVc2.continuousOn.comp (hsol.2.2.1 x) fun t ht ↦ hsol.2.2.2.2.1 x t ht
  · intro x t ht
    exact (differentiableAt_coneC_V hV (hsol.2.2.2.2.1 x t ht)).comp t (hsol.2.2.2.1 x t ht)
  · intro x t ht
    rw [isAdmissibleVelocity_iff] at hV
    exact hV.2.2.2.2.2.2.2.2.1 _ (hsol.2.2.2.2.1 x t ht)
  · intro x t ht
    exact scalar_pde_of_expanded hV (hsol.2.2.2.2.1 x t ht)
      ((hsol.2.1 t ht).differentiable (by norm_num) x) (hsol.2.2.2.1 x t ht) (hexp x t ht)
  · have hRc1 : ContDiffOn ℝ 1 (fun Z ↦ ratioVec hn Z l)
        { Z : EuclideanSpace ℝ (Fin n) | firstCoord hn Z ≠ 0 } :=
      (EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.comp_contDiffOn (contDiffOn_ratioVec hn (m := 1))
    have hU_u1 : ∀ y, ∀ t ∈ Icc 0 T, firstCoord hn (U y t) ≠ 0 := fun y t ht ↦
      ((mem_coneC_iff hn G _).mp (hsol.2.2.2.2.1 y t ht)).1.ne'
    refine ⟨fun x ↦ by dsimp only; rw [hsol.1 x], ?_, ?_, ?_, ?_⟩
    · intro t ht
      exact hRc1.comp_contDiff ((hsol.2.1 t ht).of_le (by norm_num)) fun y ↦ hU_u1 y t ht
    · intro x
      exact hRc1.continuousOn.comp (hsol.2.2.1 x) fun t ht ↦ hU_u1 x t ht
    · intro x t ht
      exact (differentiableAt_ratioVec_coord hn l (hU_u1 x t ht)).comp t (hsol.2.2.2.1 x t ht)
    · intro x t ht
      exact ratio_pde_of_expanded (hU_u1 x t ht)
        ((hsol.2.1 t ht).differentiable (by norm_num) x) (hsol.2.2.2.1 x t ht) (hexp x t ht) l

/-- **Lemma 3.1 (`lem:decoupled_system`)**: any classical `C^{2,1}` viscous solution `U` in
`𝒰 = stateSpaceU hn c K` gives a scalar velocity solution `Vsol(x, t) = V(U x t)` of `(3.4)` and
ratio transport solutions `θ_l(x, t) = ratioVec hn (U x t) l` of `(3.5)`. -/
theorem lemma_3_1_decoupled_system {d n : ℕ} {hn : 0 < n} {ε k c T : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V)
    {U₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {U : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hsol : IsViscousCauchySol ε T (stateSpaceU hn c K) V U₀ U) :
    IsScalarVelocitySol ε k T (fun x ↦ V (U₀ x)) (fun x t ↦ V (U x t)) ∧
      ∀ l : Fin (n - 1),
        IsRatioTransportSol ε T (fun x t ↦ V (U x t))
          (fun x ↦ ratioVec hn (U₀ x) l) (fun x t ↦ ratioVec hn (U x t) l) := by
  have hsub : stateSpaceU hn c K ⊆ coneC hn G := by
    rw [isAdmissibleVelocity_iff] at hV
    exact stateSpaceU_subset_coneC hn hV.2.1 hV.2.2.2.2.2.2.1
  exact lemma_3_1_decoupled_system_of_coneC hV
    ⟨hsol.1, hsol.2.1, hsol.2.2.1, hsol.2.2.2.1, fun x t ht ↦ hsub (hsol.2.2.2.2.1 x t ht),
      hsol.2.2.2.2.2⟩

end CoordinateCalculusAndDecoupling

/-! ### 2. Reconstruction Regularity, Equivalence, and Invariant Domain -/

section ReconstructionAndInvariantDomain

/-- Candidate invariant domain `ℐ` from `(3.16)`. -/
def invariantDomain {n : ℕ} (hn : 0 < n) (c m M m₀ M₀ : ℝ)
    (K : Set (EuclideanSpace ℝ (Fin (n - 1)))) (V : EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  { U | U ∈ stateSpaceU hn c K ∧ m₀ ≤ V U ∧ V U ≤ M₀ ∧
    ∀ j : Fin (n - 1), m / M ≤ ratioVec hn U j ∧ ratioVec hn U j ≤ M / m }

@[simp]
theorem mem_invariantDomain_iff {n : ℕ} (hn : 0 < n) (c m M m₀ M₀ : ℝ)
    (K : Set (EuclideanSpace ℝ (Fin (n - 1)))) (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (U : EuclideanSpace ℝ (Fin n)) :
    U ∈ invariantDomain hn c m M m₀ M₀ K V ↔
      U ∈ stateSpaceU hn c K ∧ m₀ ≤ V U ∧ V U ≤ M₀ ∧
        ∀ j : Fin (n - 1), m / M ≤ ratioVec hn U j ∧ ratioVec hn U j ≤ M / m := by
  simp [invariantDomain]

private theorem conePoint_eq_equiv_symm {n : ℕ} (hn : 0 < n) (u₁ : ℝ)
    (θ : EuclideanSpace ℝ (Fin (n - 1))) :
    conePoint hn u₁ θ = (EuclideanSpace.equiv (Fin n) ℝ).symm
      (fun i : Fin n ↦ if _hi : i.1 = 0 then u₁ else u₁ * θ ⟨i.1 - 1, by omega⟩) := by
  ext i
  by_cases hi : i.1 = 0
  · have hi0 : i = ⟨0, hn⟩ := Fin.ext hi
    subst hi0; rw [conePoint_apply_zero]; simp
  · let j : Fin (n - 1) := ⟨i.1 - 1, by omega⟩
    have his : (⟨j.1 + 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp [j]; omega)
    rw [← his, conePoint_apply_succ]
    symm
    simp [j, EuclideanSpace.equiv]

private theorem contDiff_conePoint_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (hn : 0 < n) {m : WithTop ℕ∞} {u₁ : E → ℝ}
    {θ : E → EuclideanSpace ℝ (Fin (n - 1))}
    (hu₁ : ContDiff ℝ m u₁) (hθ : ContDiff ℝ m θ) :
    ContDiff ℝ m (fun y ↦ conePoint hn (u₁ y) (θ y)) := by
  have hfun : (fun y ↦ conePoint hn (u₁ y) (θ y)) =
      (EuclideanSpace.equiv (Fin n) ℝ).symm ∘
        fun y i ↦ if _hi : i.1 = 0 then u₁ y else u₁ y * θ y ⟨i.1 - 1, by omega⟩ := by
    funext y; exact conePoint_eq_equiv_symm hn (u₁ y) (θ y)
  rw [hfun]
  refine (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  by_cases hi : i.1 = 0
  · simp [hi, hu₁]
  · simp only [dite_false, hi]
    exact hu₁.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1 - 1, by omega⟩ : Fin (n - 1))).contDiff.comp hθ)

/-- Spatial regularity `C^m` (`m ≤ ∞`) of `y ↦ reconstructState hn k V (v y) (θ y)`. -/
theorem contDiff_reconstructState_spatial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {m : WithTop ℕ∞} (hm : m ≤ ∞)
    {v : E → ℝ} {θ : E → EuclideanSpace ℝ (Fin (n - 1))}
    (hv : ContDiff ℝ m v) (hθ : ContDiff ℝ m θ)
    (hv_pos : ∀ y, 0 < v y) (hθ_G : ∀ y, θ y ∈ G) :
    ContDiff ℝ m (fun y ↦ reconstructState hn k V (v y) (θ y)) := by
  have hfun : (fun y ↦ reconstructState hn k V (v y) (θ y)) =
      fun y ↦ conePoint hn ((v y / radialProfileV hn V (θ y)) ^ (1 / k)) (θ y) := by
    ext y i; rw [reconstructState_def]
  rw [hfun]
  have hg_c : ContDiff ℝ m (fun y ↦ radialProfileV hn V (θ y)) :=
    ((contDiffOn_radialProfileV hV).of_le hm).comp_contDiff hθ hθ_G
  have hdiv : ContDiff ℝ m (fun y ↦ v y / radialProfileV hn V (θ y)) :=
    hv.div hg_c fun y ↦ (radialProfileV_pos hV (hθ_G y)).ne'
  have hrpow : ContDiff ℝ m (fun y ↦ (v y / radialProfileV hn V (θ y)) ^ (1 / k)) :=
    hdiv.rpow_const_of_ne fun y ↦
      (div_pos (hv_pos y) (radialProfileV_pos hV (hθ_G y))).ne'
  exact contDiff_conePoint_pair hn hrpow hθ

private theorem differentiableAt_reconstructState_time {n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {v : ℝ → ℝ}
    {θ : ℝ → EuclideanSpace ℝ (Fin (n - 1))} {t : ℝ}
    (hv_pos : 0 < v t) (hθ_G : θ t ∈ G)
    (hv_dt : DifferentiableAt ℝ v t) (hθ_dt : DifferentiableAt ℝ θ t) :
    DifferentiableAt ℝ (fun s ↦ reconstructState hn k V (v s) (θ s)) t := by
  have hfun : (fun s ↦ reconstructState hn k V (v s) (θ s)) =
      (EuclideanSpace.equiv (Fin n) ℝ).symm ∘
        fun s (i : Fin n) ↦
          if _hi : i.1 = 0 then (v s / radialProfileV hn V (θ s)) ^ (1 / k)
          else (v s / radialProfileV hn V (θ s)) ^ (1 / k) * θ s ⟨i.1 - 1, by omega⟩ := by
    funext s; rw [reconstructState_def]; exact conePoint_eq_equiv_symm hn _ (θ s)
  rw [hfun]
  have hopen : IsOpen G := by rw [isAdmissibleVelocity_iff] at hV; exact hV.2.2.2.1
  have hg_at : DifferentiableAt ℝ (radialProfileV hn V) (θ t) :=
    ((contDiffOn_radialProfileV hV).contDiffAt (hopen.mem_nhds hθ_G)).differentiableAt (by simp)
  have hpow_diff : DifferentiableAt ℝ
      (fun s ↦ (v s / radialProfileV hn V (θ s)) ^ (1 / k)) t :=
    (hv_dt.div (hg_at.comp t hθ_dt) (radialProfileV_pos hV hθ_G).ne').rpow_const
      (Or.inl (div_pos hv_pos (radialProfileV_pos hV hθ_G)).ne')
  refine (EuclideanSpace.equiv (Fin n) ℝ).symm.differentiableAt.comp t
    (differentiableAt_pi.mpr fun i ↦ ?_)
  by_cases hi : i.1 = 0
  · simpa [hi] using hpow_diff
  · simp only [dite_false, hi]
    exact hpow_diff.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1 - 1, by omega⟩ : Fin (n - 1))).differentiableAt.comp t
        hθ_dt)

/-- Algebraic nondegeneracy of the coordinate map `W ↦ (V(W), θ(W))` on `𝒞`:
if `D ∈ ker dV(W) ∩ ker dθ(W)`, then `D = 0`. -/
theorem eq_zero_of_fderiv_V_eq_zero_of_fderiv_ratioVec_eq_zero {n : ℕ} {hn : 0 < n} {k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V) {W : EuclideanSpace ℝ (Fin n)}
    (hW : W ∈ coneC hn G) {D : EuclideanSpace ℝ (Fin n)}
    (hdV : fderiv ℝ V W D = 0)
    (hdθ : ∀ l : Fin (n - 1), fderiv ℝ (fun Z ↦ ratioVec hn Z l) W D = 0) :
    D = 0 := by
  have hu1_pos : 0 < W ⟨0, hn⟩ := by
    rw [← firstCoord_apply hn W]; exact ((mem_coneC_iff hn G W).mp hW).1
  have hu1_ne : W ⟨0, hn⟩ ≠ 0 := hu1_pos.ne'
  have hcol : ∀ i : Fin n, D i = (D ⟨0, hn⟩ / W ⟨0, hn⟩) * W i := by
    intro i
    by_cases hi : i.1 = 0
    · have hi0 : i = ⟨0, hn⟩ := Fin.ext hi; subst hi0; field_simp [hu1_ne]
    · let l : Fin (n - 1) := ⟨i.1 - 1, by omega⟩
      have hl_idx : (⟨l.1 + 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp [l]; omega)
      have hopen : IsOpen {Z : EuclideanSpace ℝ (Fin n) | firstCoord hn Z ≠ 0} :=
        isOpen_ne.preimage (contDiff_firstCoord hn (m := 0)).continuous
      have hW_mem : W ∈ {Z : EuclideanSpace ℝ (Fin n) | firstCoord hn Z ≠ 0} := by
        rw [Set.mem_ofPred_eq, firstCoord_apply]; exact hu1_ne
      let p1 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
        EuclideanSpace.proj (𝕜 := ℝ) (⟨0, hn⟩ : Fin n)
      let pi : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
      have hprod : (fun Z ↦ ratioVec hn Z l * p1 Z) =ᶠ[𝓝 W] (pi : _ → ℝ) := by
        filter_upwards [hopen.mem_nhds hW_mem] with Z hZ
        have hZ0 : Z ⟨0, hn⟩ ≠ 0 := by rw [← firstCoord_apply hn Z]; exact hZ
        change ratioVec hn Z l * Z ⟨0, hn⟩ = Z i
        rw [ratioVec_apply, hl_idx, div_mul_cancel₀ _ hZ0]
      have hRd := differentiableAt_ratioVec_coord hn l hW_mem
      have hmul := congr_arg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L D) hprod.fderiv_eq
      rw [fderiv_fun_mul hRd p1.differentiableAt, ContinuousLinearMap.fderiv,
        ContinuousLinearMap.fderiv] at hmul
      simp only [add_apply, smul_apply, smul_eq_mul, hdθ l, mul_zero, add_zero] at hmul
      change ratioVec hn W l * D ⟨0, hn⟩ = D i at hmul
      rw [ratioVec_apply, hl_idx] at hmul
      rw [← hmul]; ring
  have hD_smul : D = (D ⟨0, hn⟩ / W ⟨0, hn⟩) • W := by
    ext i; simp [PiLp.smul_apply, smul_eq_mul, hcol i]
  rw [hD_smul, map_smul, smul_eq_mul, ← inner_gradient_left, euler_homogeneity hV hW] at hdV
  rw [isAdmissibleVelocity_iff] at hV
  have hkV : k * V W ≠ 0 := mul_ne_zero hV.1.ne' (hV.2.2.2.2.2.2.2.2.1 W hW).ne'
  have hcoeff : D ⟨0, hn⟩ / W ⟨0, hn⟩ = 0 := (mul_eq_zero.mp hdV).resolve_right hkV
  rw [hD_smul, hcoeff, zero_smul]

/-- Converse PDE implication: if `Vsol` satisfies `(3.4)` and each `θ_l` satisfies `(3.5)`,
then `U(x, t) = reconstructState hn k V (Vsol(x, t)) (θ(x, t))` satisfies `(3.1)`. -/
theorem viscous_pde_of_decoupled_pdes {d n : ℕ} {hn : 0 < n} {ε k c : ℝ}
    {G K : Set (EuclideanSpace ℝ (Fin (n - 1)))} {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : IsAdmissibleVelocity hn k c G K V)
    {Vsol : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {θ : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin (n - 1))}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hV_pos : ∀ y, 0 < Vsol y t)
    (hθ_G : ∀ y, θ y t ∈ G)
    (hV_c2 : ContDiff ℝ 2 (fun y ↦ Vsol y t))
    (hθ_c1 : ContDiff ℝ 1 (fun y ↦ θ y t))
    (hV_dt : DifferentiableAt ℝ (fun s ↦ Vsol x s) t)
    (hθ_dt : DifferentiableAt ℝ (fun s ↦ θ x s) t)
    (hV_pde : deriv (fun s ↦ Vsol x s) t +
        (k + 1) * Vsol x t * ∑ j : Fin d, coordPartial j (fun y ↦ Vsol y t) x =
      ε * (k * Vsol x t * Laplacian.laplacian (fun y ↦ Vsol y t) x +
        ‖gradient (fun y ↦ Vsol y t) x‖ ^ 2))
    (hθ_pde : ∀ l : Fin (n - 1),
      deriv (fun s ↦ θ x s l) t +
        ∑ j : Fin d,
          (Vsol x t - ε * coordPartial j (fun y ↦ Vsol y t) x) *
            coordPartial j (fun y ↦ θ y t l) x = 0) :
    let U : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin n) :=
      fun y s ↦ reconstructState hn k V (Vsol y s) (θ y s)
    deriv (fun s ↦ U x s) t +
        ∑ j : Fin d, coordPartial j (fun y ↦ V (U y t) • U y t) x =
      ε • ∑ j : Fin d,
        coordPartial j (fun y ↦ coordPartial j (fun z ↦ V (U z t)) y • U y t) x := by
  intro U
  have hU_cone : ∀ y, U y t ∈ coneC hn G := fun y ↦ by
    dsimp only [U]; rw [reconstructState_def, mem_coneC_iff_exists]
    exact ⟨_, Real.rpow_pos_of_pos (div_pos (hV_pos y) (radialProfileV_pos hV (hθ_G y))) _,
      θ y t, hθ_G y, rfl⟩
  have hVU_eq : ∀ y, V (U y t) = Vsol y t := fun y ↦ V_reconstructState hV (hV_pos y) (hθ_G y)
  have hRU_eq : ∀ y, ratioVec hn (U y t) = θ y t := fun y ↦ by
    dsimp only [U]; rw [reconstructState_def]
    exact ratioVec_conePoint hn (Real.rpow_pos_of_pos
      (div_pos (hV_pos y) (radialProfileV_pos hV (hθ_G y))) (1 / k)).ne' _
  have hU_dx : DifferentiableAt ℝ (fun y ↦ U y t) x :=
    ((contDiff_reconstructState_spatial hV (WithTop.coe_le_coe.mpr le_top)
      (hV_c2.of_le (by norm_num)) hθ_c1 hV_pos hθ_G).differentiable (by norm_num)) x
  have hVU_c2 : ContDiff ℝ 2 (fun y ↦ V (U y t)) := by simpa only [hVU_eq] using hV_c2
  rw [viscous_pde_iff_expanded hU_dx hVU_c2]
  have hU_dt : DifferentiableAt ℝ (fun s ↦ U x s) t :=
    differentiableAt_reconstructState_time hV (hV_pos x) (hθ_G x) hV_dt hθ_dt
  have hopenG : IsOpen G := by rw [isAdmissibleVelocity_iff] at hV; exact hV.2.2.2.1
  have hnhds : ∀ᶠ s in 𝓝 t, 0 < Vsol x s ∧ θ x s ∈ G :=
    Filter.inter_mem
      (hV_dt.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds (hV_pos x)))
      (hθ_dt.continuousAt.preimage_mem_nhds (hopenG.mem_nhds (hθ_G x)))
  have hVU_ev : (fun s ↦ V (U x s)) =ᶠ[𝓝 t] fun s ↦ Vsol x s := by
    filter_upwards [hnhds] with s ⟨hsV, hsθ⟩; exact V_reconstructState hV hsV hsθ
  have hRU_ev : ∀ l : Fin (n - 1),
      (fun s ↦ ratioVec hn (U x s) l) =ᶠ[𝓝 t] fun s ↦ θ x s l := fun l ↦ by
    filter_upwards [hnhds] with s ⟨hsV, hsθ⟩
    have hpos : 0 < (Vsol x s / radialProfileV hn V (θ x s)) ^ (1 / k) :=
      Real.rpow_pos_of_pos (div_pos hsV (radialProfileV_pos hV hsθ)) _
    dsimp only [U]; rw [reconstructState_def, ratioVec_conePoint hn hpos.ne']
  let D : EuclideanSpace ℝ (Fin n) :=
    (deriv (fun s ↦ U x s) t +
        ∑ j : Fin d,
          (V (U x t) - ε * coordPartial j (fun y ↦ V (U y t)) x) •
            coordPartial j (fun y ↦ U y t) x) -
      (ε * Laplacian.laplacian (fun y ↦ V (U y t)) x -
        ∑ j : Fin d, coordPartial j (fun y ↦ V (U y t)) x) • U x t
  have hVU_fun : (fun y ↦ V (U y t)) = fun y ↦ Vsol y t := funext hVU_eq
  rw [← sub_eq_zero]
  change D = 0
  refine eq_zero_of_fderiv_V_eq_zero_of_fderiv_ratioVec_eq_zero hV (hU_cone x) ?_ fun l ↦ ?_
  · have hVd := differentiableAt_coneC_V hV (hU_cone x)
    have hdt : fderiv ℝ V (U x t) (deriv (fun s ↦ U x s) t) = deriv (fun s ↦ Vsol x s) t := by
      have hcomp := (hVd.hasFDerivAt.comp_hasDerivAt t hU_dt.hasDerivAt).deriv
      rw [← hVU_ev.deriv_eq]; exact hcomp.symm
    have hdx : ∀ j : Fin d, fderiv ℝ V (U x t) (coordPartial j (fun y ↦ U y t) x) =
        coordPartial j (fun y ↦ Vsol y t) x := fun j ↦ by
      have hcomp := (hVd.hasFDerivAt.comp x hU_dx.hasFDerivAt).fderiv
      dsimp only [Function.comp_def] at hcomp
      rw [coordPartial_apply, coordPartial_apply, ← ContinuousLinearMap.comp_apply, ← hcomp]
      simp only [hVU_eq]
    have heul : fderiv ℝ V (U x t) (U x t) = k * Vsol x t := by
      rw [← inner_gradient_left, euler_homogeneity hV (hU_cone x), hVU_eq]
    dsimp only [D]
    simp only [map_sub, map_add, map_sum, map_smul, smul_eq_mul, hdt, heul, hVU_eq x,
      hVU_fun, hdx]
    have hsum :
        ∑ j : Fin d, (Vsol x t - ε * coordPartial j (fun y ↦ Vsol y t) x) *
            coordPartial j (fun y ↦ Vsol y t) x =
          Vsol x t * ∑ j : Fin d, coordPartial j (fun y ↦ Vsol y t) x -
            ε * ‖gradient (fun y ↦ Vsol y t) x‖ ^ 2 := by
      rw [norm_sq_gradient_eq_sum_coordPartial_sq, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum]
    linarith
  · have hRd := differentiableAt_ratioVec_coord hn l ((mem_coneC_iff hn G _).mp (hU_cone x)).1.ne'
    have hdt : fderiv ℝ (fun Z ↦ ratioVec hn Z l) (U x t) (deriv (fun s ↦ U x s) t) =
        deriv (fun s ↦ θ x s l) t := by
      have hcomp := (hRd.hasFDerivAt.comp_hasDerivAt t hU_dt.hasDerivAt).deriv
      rw [← (hRU_ev l).deriv_eq]; exact hcomp.symm
    have hdx : ∀ j : Fin d,
        fderiv ℝ (fun Z ↦ ratioVec hn Z l) (U x t) (coordPartial j (fun y ↦ U y t) x) =
          coordPartial j (fun y ↦ θ y t l) x := fun j ↦ by
      have hcomp := (hRd.hasFDerivAt.comp x hU_dx.hasFDerivAt).fderiv
      dsimp only [Function.comp_def] at hcomp
      rw [coordPartial_apply, coordPartial_apply, ← ContinuousLinearMap.comp_apply, ← hcomp]
      have hfun : (fun y ↦ ratioVec hn (U y t) l) = fun y ↦ θ y t l := by
        ext y; exact congr_arg (fun q : EuclideanSpace ℝ (Fin (n - 1)) ↦ q l) (hRU_eq y)
      rw [hfun]
    have hself : fderiv ℝ (fun Z ↦ ratioVec hn Z l) (U x t) (U x t) = 0 :=
      fderiv_ratioVec_self hn ((mem_coneC_iff hn G _).mp (hU_cone x)).1.ne' l
    dsimp only [D]
    simp only [map_sub, map_add, map_sum, map_smul, smul_eq_mul, hdt, hself, mul_zero, sub_zero,
      hVU_eq x, hVU_fun, hdx]
    exact hθ_pde l

end ReconstructionAndInvariantDomain

/-! ### 3. Case 2 Disproof of Proposition 3.2 (`lem:global_viscous`) -/

section Proposition32Refutation

/-- Open convex ratio interval `𝒢 = (0, 3)` in `ℝ^1`. -/
def counterG : Set (EuclideanSpace ℝ (Fin 1)) := { θ | θ 0 ∈ Ioo (0 : ℝ) 3 }

/-- Compact ratio slice `𝒦 = [1/2, 2] ⊂ 𝒢` in `ℝ^1`. -/
def counterK : Set (EuclideanSpace ℝ (Fin 1)) := { θ | θ 0 ∈ Icc (1 / 2 : ℝ) 2 }

/-- Linear homogeneous degree-`1` velocity `V(u₁, u₂) = u₂`. -/
def counterV (u : EuclideanSpace ℝ (Fin 2)) : ℝ := u 1

/-- Smooth bounded initial datum `U₀(x) = (1, 3/2 + (1/2) tanh x₀)`. -/
def counterInitFun (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 1 +
    (3 / 2 + (1 / 2) * Real.tanh (x 0)) • EuclideanSpace.single 1 1

@[simp]
theorem counterInitFun_apply_zero (x : EuclideanSpace ℝ (Fin 1)) :
    counterInitFun x 0 = 1 := by
  simp [counterInitFun]

@[simp]
theorem counterInitFun_apply_one (x : EuclideanSpace ℝ (Fin 1)) :
    counterInitFun x 1 = 3 / 2 + (1 / 2) * Real.tanh (x 0) := by
  simp [counterInitFun]

/-- `(counterG, counterK, counterV)` satisfies Assumption 1.1 (`IsAdmissibleVelocity`)
with `n = 2`, `k = 1`, and `c = 1`. -/
theorem isAdmissibleVelocity_counter :
    IsAdmissibleVelocity (n := 2) (by norm_num) 1 1 counterG counterK counterV := by
  rw [isAdmissibleVelocity_iff]
  have he : counterG = (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ⁻¹' Ioo 0 3 := rfl
  have hKeq : counterK = (EuclideanSpace.equiv (Fin 1) ℝ).symm ''
      Set.pi univ (fun _ : Fin 1 ↦ Icc (1 / 2 : ℝ) 2) := by
    ext θ
    simp only [counterK, mem_ofPred_eq, mem_image, mem_univ_pi]
    exact ⟨fun hθ ↦ ⟨fun _ ↦ θ 0, fun _ ↦ hθ, by ext i; fin_cases i; rfl⟩,
      fun ⟨y, hy, hye⟩ ↦ hye ▸ hy 0⟩
  refine ⟨one_pos, one_pos, ⟨EuclideanSpace.single 0 1, by simp [counterG]⟩, ?_, ?_, ?_,
    fun θ hθ ↦ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩,
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffOn, ?_,
    fun lam _ U _ ↦ by simp [counterV, PiLp.smul_apply, smul_eq_mul, Real.rpow_one]⟩
  · rw [he]; exact isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  · rw [he]
    exact (convex_Ioo 0 3).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toLinearMap
  · rw [hKeq]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous
  · intro U hU
    obtain ⟨u₁, hu₁, θ, hθ, rfl⟩ := (mem_coneC_iff_exists (by norm_num) counterG U).mp hU
    have h1 : (1 : Fin 2) = ⟨(0 : Fin (2 - 1)).1 + 1, by norm_num⟩ := rfl
    dsimp only [counterV]
    rw [h1, conePoint_apply_succ (by norm_num) u₁ θ 0]
    exact mul_pos hu₁ hθ.1

/-- Every point of `[1, 2]^2` lies in `𝒰 = stateSpaceU (by norm_num) 1 counterK`. -/
theorem box_subset_stateSpaceU_counter (U : EuclideanSpace ℝ (Fin 2))
    (h0 : U 0 ∈ Icc (1 : ℝ) 2) (h1 : U 1 ∈ Icc (1 : ℝ) 2) :
    U ∈ stateSpaceU (n := 2) (by norm_num) 1 counterK := by
  rw [mem_stateSpaceU_iff]
  refine ⟨by simpa [firstCoord_apply] using h0.1, ?_⟩
  change ratioVec (by norm_num) U 0 ∈ Icc (1 / 2 : ℝ) 2
  have h0eq : U ⟨0, by norm_num⟩ = U 0 := rfl
  have h1eq : U ⟨1, by norm_num⟩ = U 1 := rfl
  simp only [ratioVec_apply, Fin.val_zero, h0eq, h1eq]
  have hpos : 0 < U 0 := lt_of_lt_of_le one_pos h0.1
  rw [mem_Icc, le_div_iff₀ hpos, div_le_iff₀ hpos]
  exact ⟨by linarith [h0.2, h1.1], by linarith [h0.1, h1.2]⟩

private theorem contDiff_tanh : ContDiff ℝ ∞ Real.tanh := by
  have ht : Real.tanh = fun r ↦ Real.sinh r / Real.cosh r :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [ht]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun r ↦ (Real.cosh_pos r).ne'

private theorem hasDerivAt_tanh (r : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh r ^ 2) r := by
  have ht : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [ht]
  refine ((Real.hasDerivAt_sinh r).fun_div (Real.hasDerivAt_cosh r)
    (Real.cosh_pos r).ne').congr_deriv ?_
  have h1 := Real.cosh_sq_sub_sinh_sq r
  have hc : Real.cosh r ≠ 0 := (Real.cosh_pos r).ne'
  field_simp [hc]

private theorem hasDerivAt_one_sub_tanh_sq (r : ℝ) :
    HasDerivAt (fun z ↦ 1 - Real.tanh z ^ 2) (-2 * Real.tanh r * (1 - Real.tanh r ^ 2)) r := by
  have hsq : HasDerivAt (fun z ↦ Real.tanh z ^ 2)
      (2 * Real.tanh r * (1 - Real.tanh r ^ 2)) r := by
    have hm := (hasDerivAt_tanh r).fun_mul (hasDerivAt_tanh r)
    simp_rw [← sq] at hm
    convert hm using 1; ring
  convert (hasDerivAt_const r (1 : ℝ)).fun_sub hsq using 1; ring

private theorem abs_iteratedDeriv_tanh_le (i : ℕ) (hi : i ≤ 3) (r : ℝ) :
    |iteratedDeriv i Real.tanh r| ≤ 16 := by
  have ht : |Real.tanh r| ≤ 1 := (Real.abs_tanh_lt_one r).le
  have ht2 : |1 - Real.tanh r ^ 2| ≤ 2 := by
    have hsq : Real.tanh r ^ 2 ≤ 1 := by
      simpa [sq_abs] using (sq_le_one_iff_abs_le_one (Real.tanh r)).mpr ht
    rw [abs_le]; constructor <;> linarith [sq_nonneg (Real.tanh r)]
  have h1 : iteratedDeriv 1 Real.tanh = fun x ↦ 1 - Real.tanh x ^ 2 := by
    ext x; rw [iteratedDeriv_one]; exact (hasDerivAt_tanh x).deriv
  have h2 : iteratedDeriv 2 Real.tanh = fun x ↦ -2 * Real.tanh x * (1 - Real.tanh x ^ 2) := by
    ext x; rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, h1]
    exact (hasDerivAt_one_sub_tanh_sq x).deriv
  have h3_deriv : ∀ x, HasDerivAt (fun z ↦ -2 * Real.tanh z * (1 - Real.tanh z ^ 2))
      ((-2 * (1 - Real.tanh x ^ 2)) * (1 - Real.tanh x ^ 2) +
        (-2 * Real.tanh x) * (-2 * Real.tanh x * (1 - Real.tanh x ^ 2))) x := fun x ↦
    ((hasDerivAt_tanh x).const_mul (-2)).mul (hasDerivAt_one_sub_tanh_sq x)
  have h3 : iteratedDeriv 3 Real.tanh = fun x ↦
      (-2 * (1 - Real.tanh x ^ 2)) * (1 - Real.tanh x ^ 2) +
        (-2 * Real.tanh x) * (-2 * Real.tanh x * (1 - Real.tanh x ^ 2)) := by
    ext x; rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, h2]; exact (h3_deriv x).deriv
  interval_cases i
  · rw [iteratedDeriv_zero]; linarith
  · rw [h1]; linarith
  · rw [h2, abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    nlinarith [abs_nonneg (Real.tanh r), abs_nonneg (1 - Real.tanh r ^ 2)]
  · rw [h3]
    calc
      |(-2 * (1 - Real.tanh r ^ 2)) * (1 - Real.tanh r ^ 2) +
          (-2 * Real.tanh r) * (-2 * Real.tanh r * (1 - Real.tanh r ^ 2))|
        ≤ 2 * |1 - Real.tanh r ^ 2| * |1 - Real.tanh r ^ 2| +
            2 * |Real.tanh r| * (2 * |Real.tanh r| * |1 - Real.tanh r ^ 2|) := by
          refine (abs_add_le _ _).trans_eq ?_; simp only [abs_mul]; norm_num
      _ ≤ 2 * 2 * 2 + 2 * 1 * (2 * 1 * 2) := by gcongr
      _ = 16 := by norm_num

private theorem contDiff_counterInitFun : ContDiff ℝ ∞ counterInitFun := by
  have hproj : ContDiff ℝ ∞ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have ht : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 1) ↦
      3 / 2 + (1 / 2) * Real.tanh (x 0)) :=
    contDiff_const.add (contDiff_const.mul (contDiff_tanh.comp hproj))
  exact contDiff_const.add (ht.smul contDiff_const)

private theorem norm_iteratedFDeriv_counterInitFun_le :
    ∀ i ≤ 3, ∃ C : ℝ, ∀ x : EuclideanSpace ℝ (Fin 1),
      ‖iteratedFDeriv ℝ i counterInitFun x‖ ≤ C := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  let S : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (1 / 2 : ℝ) •
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  let c₁ : EuclideanSpace ℝ (Fin 2) :=
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + (3 / 2 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1
  have hfun : counterInitFun = (fun _ ↦ c₁) + (S ∘ (Real.tanh ∘ L)) := by
    ext x i; simp [counterInitFun, c₁, S, L, Pi.add_apply, add_smul, smul_smul, add_assoc]
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl | hipos
  · refine ⟨‖c₁‖ + ‖S‖ * 1, fun x ↦ ?_⟩
    rw [norm_iteratedFDeriv_zero, hfun, Pi.add_apply]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    have ht : ‖Real.tanh (L x)‖ ≤ 1 := by
      rw [Real.norm_eq_abs]; exact (Real.abs_tanh_lt_one _).le
    exact (S.le_opNorm _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg S))
  · refine ⟨‖S‖ * (16 * ‖L‖ ^ i), fun x ↦ ?_⟩
    have hcomp_c : ContDiff ℝ ∞ (S ∘ (Real.tanh ∘ L)) :=
      S.contDiff.comp (contDiff_tanh.comp L.contDiff)
    have hle_inf : ((i : ℕ) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    rw [hfun, iteratedFDeriv_add_apply (contDiff_const.contDiffAt)
      ((hcomp_c.of_le hle_inf).contDiffAt),
      iteratedFDeriv_const_of_ne hipos.ne', Pi.zero_apply, zero_add]
    have hL1 := S.norm_iteratedFDeriv_comp_left
      ((contDiff_tanh.comp L.contDiff).contDiffAt (x := x)) (n := i) hle_inf
    have hL2 := L.norm_iteratedFDeriv_comp_right_le contDiff_tanh x (i := i) hle_inf
    refine hL1.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg S))
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at hL2
    exact hL2.trans (mul_le_mul_of_nonneg_right (abs_iteratedDeriv_tanh_le i hi (L x))
      (pow_nonneg (norm_nonneg L) i))

/-- Explicit smooth bounded initial datum
`counterInit ∈ C_b^{2+1/2}(ℝ; ℝ^2)` constructed via `TauCeti.CkHolderSpace.ofContDiff`. -/
def counterInit :
    TauCeti.CkHolderSpace 2 (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2)) :=
  have hbdd : ∀ i ≤ 2, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ i counterInitFun x‖ ≤ C := fun i hi ↦
    norm_iteratedFDeriv_counterInitFun_le i (by omega)
  have hholder : MemHolder (1 / 2 : ℝ≥0) (iteratedFDeriv ℝ 2 counterInitFun) := by
    obtain ⟨M2, hM2⟩ := norm_iteratedFDeriv_counterInitFun_le 2 (by omega)
    obtain ⟨M3, hM3⟩ := norm_iteratedFDeriv_counterInitFun_le 3 (by omega)
    let M : ℝ≥0 := ⟨max M2 0, le_max_right _ _⟩
    let L : ℝ≥0 := ⟨max M3 0, le_max_right _ _⟩
    have hc3 : ContDiff ℝ (3 : ℕ) counterInitFun :=
      contDiff_counterInitFun.of_le (WithTop.coe_le_coe.mpr le_top)
    have hhow := hc3.contDiffOn.holderOnWith_iteratedFDeriv_of_lt (M := M) (L := L)
      isOpen_univ convex_univ (by norm_num : (2 : ℕ) < 3) (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
      (fun x _ ↦ (hM2 x).trans (le_max_left _ _))
      (fun x _ ↦ (hM3 x).trans (le_max_left _ _))
    exact (holderOnWith_univ.mp hhow).memHolder
  have hc2 : ContDiff ℝ (2 : ℕ) counterInitFun :=
    contDiff_counterInitFun.of_le (WithTop.coe_le_coe.mpr le_top)
  TauCeti.CkHolderSpace.ofContDiff counterInitFun hc2 hbdd hholder

@[simp]
theorem counterInit_apply (x : EuclideanSpace ℝ (Fin 1)) :
    counterInit x = counterInitFun x := by
  have hcoe : (counterInit : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 2)) =
      counterInitFun := by
    simp [counterInit, TauCeti.CkHolderSpace.coe_ofContDiff]
  exact congr_fun hcoe x

/-- `counterInit` takes values in `[1, 2]^2` and hence in
`𝒰 = stateSpaceU (by norm_num) 1 counterK`. -/
theorem counterInit_mem_box_and_stateSpaceU (x : EuclideanSpace ℝ (Fin 1)) :
    counterInit x 0 ∈ Icc (1 : ℝ) 2 ∧ counterInit x 1 ∈ Icc (1 : ℝ) 2 ∧
      counterInit x ∈ stateSpaceU (n := 2) (by norm_num) 1 counterK := by
  rw [counterInit_apply]
  have h0 : counterInitFun x 0 ∈ Icc (1 : ℝ) 2 := by rw [counterInitFun_apply_zero]; norm_num
  have h1 : counterInitFun x 1 ∈ Icc (1 : ℝ) 2 := by
    rw [counterInitFun_apply_one, mem_Icc]
    constructor <;> linarith [Real.neg_one_lt_tanh (x 0), Real.tanh_lt_one (x 0)]
  exact ⟨h0, h1, box_subset_stateSpaceU_counter (counterInitFun x) h0 h1⟩

/-- Exact box minimum `m₀ = 1` and maximum `M₀ = 2` for `counterV` on `[1, 2]^2`. -/
theorem counterV_min_max_on_box :
    IsMinOn counterV {U : EuclideanSpace ℝ (Fin 2) | U 0 ∈ Icc 1 2 ∧ U 1 ∈ Icc 1 2}
        (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1) ∧
      IsMaxOn counterV {U : EuclideanSpace ℝ (Fin 2) | U 0 ∈ Icc 1 2 ∧ U 1 ∈ Icc 1 2}
        (EuclideanSpace.single 0 1 + 2 • EuclideanSpace.single 1 1) ∧
      counterV (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1) = 1 ∧
      counterV (EuclideanSpace.single 0 1 + 2 • EuclideanSpace.single 1 1) = 2 := by
  refine ⟨fun _ hU ↦ ?_, fun _ hU ↦ ?_, by simp [counterV], by simp [counterV]⟩
  · simpa [counterV, PiLp.single_apply] using hU.2.1
  · simpa [counterV, PiLp.single_apply] using hU.2.2

/-- For ANY `ε` and ANY classical solution `U` starting from `counterInit` whose viscous
equation `(3.1)` holds at `(0, 0)`, `∂_t u₁(0, 0) = -1/2 < 0`. -/
theorem viscous_firstCoord_deriv_zero_eq_neg_half {ε : ℝ}
    {U : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hinit : ∀ x, U x 0 = counterInit x)
    (hdiff_t : DifferentiableAt ℝ (fun s ↦ U 0 s) 0)
    (hpde0 : deriv (fun s ↦ U 0 s) 0 +
        ∑ j : Fin 1, coordPartial j (fun y ↦ counterV (U y 0) • U y 0) 0 =
      ε • ∑ j : Fin 1,
        coordPartial j (fun y ↦ coordPartial j (fun z ↦ counterV (U z 0)) y • U y 0) 0) :
    deriv (fun s ↦ U 0 s 0) 0 = -1 / 2 := by
  have hU0 : ∀ y, U y 0 = counterInitFun y := fun y ↦ by rw [hinit y, counterInit_apply]
  simp only [hU0] at hpde0
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  let f : ℝ → ℝ := fun r ↦ 3 / 2 + (1 / 2) * Real.tanh r
  have hf_diff : ∀ r, HasDerivAt f ((1 / 2 : ℝ) * (1 - Real.tanh r ^ 2)) r := fun r ↦ by
    simpa [f] using ((hasDerivAt_tanh r).const_mul (1 / 2 : ℝ)).const_add (3 / 2 : ℝ)
  have hdf_diff : ∀ r, HasDerivAt (fun z ↦ (1 / 2 : ℝ) * (1 - Real.tanh z ^ 2))
      ((1 / 2 : ℝ) * (-2 * Real.tanh r * (1 - Real.tanh r ^ 2))) r := fun r ↦
    (hasDerivAt_one_sub_tanh_sq r).const_mul (1 / 2 : ℝ)
  have hV_eq : (fun y ↦ counterV (counterInitFun y)) = f ∘ L := by
    ext y; simp [counterV, counterInitFun_apply_one, f, L]
  have hVU_cp : ∀ y, coordPartial (0 : Fin 1) (fun z ↦ counterV (counterInitFun z)) y =
      (1 / 2 : ℝ) * (1 - Real.tanh (L y) ^ 2) := fun y ↦ by
    rw [coordPartial_apply, hV_eq]
    rw [((hf_diff (L y)).hasFDerivAt.comp y L.hasFDerivAt).fderiv]; simp [L]
  have hU_diff0 : DifferentiableAt ℝ counterInitFun 0 :=
    contDiff_counterInitFun.differentiable (by simp) 0
  have hproj_cp : ∀ g : EuclideanSpace ℝ (Fin 1) → ℝ, DifferentiableAt ℝ g 0 →
      (coordPartial (0 : Fin 1) (fun y ↦ g y • counterInitFun y) 0) 0 =
        coordPartial (0 : Fin 1) g 0 := fun g hg ↦ by
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    have hcomp := (p0.hasFDerivAt.comp 0 (hg.fun_smul hU_diff0).hasFDerivAt).fderiv
    have hpeq : (p0 ∘ fun y ↦ g y • counterInitFun y) = g := by
      ext y; simp [p0, PiLp.smul_apply, counterInitFun_apply_zero]
    rw [hpeq] at hcomp
    have hev := congr_arg (fun T : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ ↦
      T (EuclideanSpace.single 0 1)) hcomp
    simpa [coordPartial_apply, p0] using hev.symm
  have hV_diff0 : DifferentiableAt ℝ (fun y ↦ counterV (counterInitFun y)) 0 := by
    rw [hV_eq]; exact (hf_diff (L 0)).differentiableAt.comp 0 L.differentiableAt
  have hcp_fun : (fun y ↦ coordPartial (0 : Fin 1) (fun z ↦ counterV (counterInitFun z)) y) =
      (fun r ↦ (1 / 2 : ℝ) * (1 - Real.tanh r ^ 2)) ∘ L := funext hVU_cp
  have hcp_diff0 : DifferentiableAt ℝ
      (fun y ↦ coordPartial (0 : Fin 1) (fun z ↦ counterV (counterInitFun z)) y) 0 := by
    rw [hcp_fun]; exact (hdf_diff (L 0)).differentiableAt.comp 0 L.differentiableAt
  have hflux0 : (coordPartial (0 : Fin 1)
      (fun y ↦ counterV (counterInitFun y) • counterInitFun y) 0) 0 = 1 / 2 := by
    rw [hproj_cp _ hV_diff0, hVU_cp 0]; simp [L, Real.tanh_zero]
  have hvisc0 : (coordPartial (0 : Fin 1) (fun y ↦
      coordPartial (0 : Fin 1) (fun z ↦ counterV (counterInitFun z)) y • counterInitFun y) 0) 0 =
      0 := by
    rw [hproj_cp _ hcp_diff0, coordPartial_apply, hcp_fun,
      ((hdf_diff (L 0)).hasFDerivAt.comp 0 L.hasFDerivAt).fderiv]
    simp [L, Real.tanh_zero]
  have hpde_0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hpde0
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_one, hflux0, hvisc0,
    mul_zero] at hpde_0
  have hdt0 : (deriv (fun s ↦ U 0 s) 0) 0 = deriv (fun s ↦ U 0 s 0) 0 := by
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0
      hdiff_t.hasDerivAt).deriv.symm
  rw [hdt0] at hpde_0
  linarith

/-- For ANY `ε` and ANY `T > 0`, any solution `U` starting from `counterInit` and satisfying
the viscous PDE `(3.1)` at `(0, 0)` exits both `stateSpaceU` and `invariantDomain` at some
`t ∈ (0, T]`. -/
theorem viscous_exits_of_pde_at_zero {ε T : ℝ} (hT : 0 < T)
    {U : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hinit : ∀ x, U x 0 = counterInit x)
    (hdiff_t : DifferentiableAt ℝ (fun s ↦ U 0 s) 0)
    (hpde0 : deriv (fun s ↦ U 0 s) 0 +
        ∑ j : Fin 1, coordPartial j (fun y ↦ counterV (U y 0) • U y 0) 0 =
      ε • ∑ j : Fin 1,
        coordPartial j (fun y ↦ coordPartial j (fun z ↦ counterV (U z 0)) y • U y 0) 0) :
    ∃ t ∈ Ioc 0 T,
      U 0 t ∉ stateSpaceU (n := 2) (by norm_num) 1 counterK ∧
        ∀ m₀ M₀ : ℝ,
          U 0 t ∉ invariantDomain (by norm_num) 1 1 2 m₀ M₀ counterK counterV := by
  have hderiv : deriv (fun s ↦ U 0 s 0) 0 = -1 / 2 :=
    viscous_firstCoord_deriv_zero_eq_neg_half hinit hdiff_t hpde0
  have hdiff0 : DifferentiableAt ℝ (fun s ↦ U 0 s 0) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.comp 0 hdiff_t
  have hhas : HasDerivAt (fun s ↦ U 0 s 0) (-1 / 2) 0 := by
    rw [← hderiv]; exact hdiff0.hasDerivAt
  have htend : Tendsto (slope (fun s ↦ U 0 s 0) 0) (𝓝[>] 0) (𝓝 (-1 / 2)) :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp hhas).2
  have hneg : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope (fun s ↦ U 0 s 0) 0 t < 0 :=
    htend.eventually (Iio_mem_nhds (by norm_num))
  have hIoc : Ioc 0 T ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, hT, fun y ⟨hy1, hy2⟩ ↦ ⟨hy2, hy1.le⟩⟩
  obtain ⟨t, ht_neg, ht_mem⟩ := (hneg.and hIoc).exists
  have h0_val : U 0 0 0 = 1 := by
    rw [hinit 0, counterInit_apply, counterInitFun_apply_zero]
  have hslope_eq : slope (fun s ↦ U 0 s 0) 0 t = (U 0 t 0 - 1) / t := by
    simp [slope_def_field, h0_val]
  rw [hslope_eq, div_lt_iff₀ ht_mem.1, zero_mul] at ht_neg
  have hnotU : U 0 t ∉ stateSpaceU (n := 2) (by norm_num) 1 counterK := by
    rw [mem_stateSpaceU_iff, firstCoord_apply]
    intro hmem
    have h0eq : U 0 t ⟨0, by norm_num⟩ = U 0 t 0 := rfl
    linarith [hmem.1, h0eq]
  refine ⟨t, ht_mem, hnotU, fun m₀ M₀ hI ↦ ?_⟩
  rw [mem_invariantDomain_iff] at hI
  exact hnotU hI.1

/-- Explicit `IsViscousCauchySol` refutation of Proposition 3.2 (`lem:global_viscous`):
even for `counterInit ∈ C_b^{2+1/2}(ℝ; [1, 2]^2) ⊂ 𝒰` and any `ε > 0`, `T > 0`, no
classical `C^{2,1}` solution of `(3.1)-(3.2)` can stay in `𝒰` on `[0, T]`. -/
theorem not_exists_viscousCauchySol_counterInit {ε T : ℝ} (hT : 0 < T) :
    ¬ ∃ U : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 2),
      IsViscousCauchySol ε T (stateSpaceU (n := 2) (by norm_num) 1 counterK)
        counterV (fun x ↦ counterInit x) U := by
  rintro ⟨U, hU⟩
  have hT0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  obtain ⟨t, ht_mem, hnotU, _⟩ := viscous_exits_of_pde_at_zero hT hU.1 (hU.2.2.2.1 0 0 hT0)
    (hU.2.2.2.2.2 0 0 hT0)
  exact hnotU (hU.2.2.2.2.1 0 t (Ioc_subset_Icc_self ht_mem))

end Proposition32Refutation

end Papers.arxiv_2609_13989
