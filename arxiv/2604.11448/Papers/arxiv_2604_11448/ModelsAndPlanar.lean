module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente Vergara, "$p$-variational capacity
   of interior condensers and geometric reduction by a fixed phase", arXiv:2604.11448v1,
   https://arxiv.org/abs/2604.11448v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2604_11448/README.md.
-/

public import Papers.arxiv_2604_11448.Defs
public import Papers.arxiv_2604_11448.Reduced1DProps

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Explicit Planar and Monomial Models and Exactness in the Planar Model

Formalization of Sections 6.1, 6.3, and 6.4 (planar exactness) of the phase-induced capacity
reduction paper, covering:

- The planar cylinder $\Omega = (-L, L) \times D \subset \mathbb{R}^{m+1}$ with linear phase
  $\theta(x) = x_1$, exact fiber size $S_\theta(t) = \mathcal{H}^m(D)$, energy weight
  $A_{p,\theta}(t) = \mathcal{H}^m(D)$, reduced energy $\mathcal{E}_{p,\theta}(v; a, b)$,
  and reduced capacity $\mathrm{cap}_{p,\theta}(a, b) = \mathcal{H}^m(D)(b-a)^{1-p}$.
- Analysis of the planar plates $E = \{x \in \Omega : x_1 \le a\}$ and
  $F = \{x \in \Omega : b \le x_1 \le c\}$: disproof of the paper's claim that $(E, F)$ is an
  interior condenser in $\Omega$ (`not_isInteriorCondenser_planarPlates`), together with the
  sharp compact-cross-section repair (`isInteriorCondenser_planarCompactPlates`).
- The degenerate monomial model $\theta(x) = |x_1|^\gamma$ ($\gamma > 1$) on
  $(-L, L) \times D$: two-slice fiber decomposition, $S_\theta(t) = 2\mathcal{H}^m(D)$,
  $A_{p,\theta}(t) = 2\mathcal{H}^m(D)\gamma^{p-1}t^{(\gamma-1)(p-1)/\gamma}$, asymptotic order
  of the resistance integrand, and local transmissibility $R_{p,\theta}(0, \delta) < \infty$.
- Exactness in the planar model (`relativeCapacity_planarPlates_eq`):
  $\mathrm{Cap}_{p,\Omega}(E, F) = \mathcal{H}^m(D)(b - a)^{1 - p} =
  \mathrm{cap}_{p,\theta}(a, b)$,
  proved via transverse averaging, smooth cutoff exhaustion of $D$, Fubini, dominated
  convergence, 1D weak-derivative absolute continuity, and Jensen's inequality.

## Source correspondence

- `50_ejemplos.tex` (Sections 6.1, 6.3, and 6.4; Remark 6.1, Proposition 6.3).

## Formalization notes

- `not_isInteriorCondenser_planarPlates` refutes the claim in `50_ejemplos.tex` (Section 6.1,
  Remark 6.1, and Section 6.4) that $E = \{x \in \Omega : x_1 \le a\}$ and
  $F = \{x \in \Omega : b \le x_1 \le c\}$ form an interior condenser in
  $\Omega = (-L, L) \times D$ (Definition 2.2), since $\overline{E}$ meets
  $\{-L\} \times D \subset \partial\Omega$ (and for $m \ge 1$ both closures meet lateral
  boundary points in $\partial D$); `isInteriorCondenser_planarCompactPlates`,
  `relativeCapacity_planarCompactPlates_le`, and `relativeCapacity_planarCompactPlates_ge`
  provide the sharp interior-condenser repair.
-/

public section

namespace Papers.arxiv_2604_11448

open scoped ENNReal NNReal Topology ContDiff InnerProductSpace Distributions
open MeasureTheory Set Filter TopologicalSpace TauCeti

section PlanarModel

/-! ### Planar coordinates, product measure, and linear phase -/

/-- Projection onto the transverse coordinates $(x_2, \dots, x_{m+1}) \in \mathbb{R}^m$ of a
point $x \in \mathbb{R}^{m+1}$. -/
@[expose] def planarTail {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun j : Fin m => x j.succ)

theorem planarTail_def {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    planarTail x = WithLp.toLp 2 (fun j : Fin m => x j.succ) := rfl

@[simp]
theorem planarTail_apply {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) (j : Fin m) :
    planarTail x j = x j.succ := rfl

/-- Joining an axial coordinate $t \in \mathbb{R}$ and a transverse vector
$y \in \mathbb{R}^m$ into $(t, y) \in \mathbb{R}^{m+1}$. -/
@[expose] def planarJoin {m : ℕ} (t : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.cons (α := fun _ : Fin (m + 1) => ℝ) t y.ofLp)

theorem planarJoin_def {m : ℕ} (t : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    planarJoin t y = WithLp.toLp 2 (Fin.cons (α := fun _ : Fin (m + 1) => ℝ) t y.ofLp) := rfl

@[simp]
theorem planarJoin_apply_zero {m : ℕ} (t : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    planarJoin t y 0 = t := rfl

@[simp]
theorem planarJoin_apply_succ {m : ℕ} (t : ℝ) (y : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    planarJoin t y j.succ = y j := rfl

@[simp]
theorem planarJoin_planarTail {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    planarJoin (x 0) (planarTail x) = x := by
  ext i; exact Fin.cases rfl (fun _ => rfl) i

@[simp]
theorem planarTail_planarJoin {m : ℕ} (t : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    planarTail (planarJoin t y) = y := by ext j; rfl

private theorem continuous_planarTail {m : ℕ} : Continuous (planarTail (m := m)) :=
  (PiLp.continuous_toLp 2 fun _ : Fin m => ℝ).comp
    (continuous_pi fun j : Fin m => PiLp.continuous_apply 2 (fun _ => ℝ) j.succ)

private theorem continuous_planarJoin {m : ℕ} :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin m) => planarJoin p.1 p.2) :=
  (PiLp.continuous_toLp 2 fun _ : Fin (m + 1) => ℝ).comp
    (continuous_pi fun i => Fin.cases continuous_fst
      (fun j => (PiLp.continuous_apply 2 (fun _ => ℝ) j).comp continuous_snd) i)

private theorem norm_sq_planarJoin {m : ℕ} (t : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    ‖planarJoin t y‖ ^ 2 = t ^ 2 + ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [Real.norm_eq_abs, sq_abs]

private theorem norm_planarJoin_le {m : ℕ} (t : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    ‖planarJoin t y‖ ≤ |t| + ‖y‖ := by
  have hsq : ‖planarJoin t y‖ ^ 2 ≤ (|t| + ‖y‖) ^ 2 := by
    rw [norm_sq_planarJoin]; have h2 : 0 ≤ 2 * |t| * ‖y‖ := by positivity
    nlinarith [sq_abs t]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private theorem abs_apply_zero_le_norm {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    |x 0| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0

private noncomputable def planarHeadCLM {m : ℕ} : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
  { toFun := fun x => x 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
    cont := PiLp.continuous_apply 2 (fun _ => ℝ) 0 }

private noncomputable def planarTailCLM {m : ℕ} :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  { toFun := planarTail, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
    cont := continuous_planarTail }

private noncomputable def planarJoinMeasEquiv (m : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin m)) ≃ᵐ EuclideanSpace ℝ (Fin (m + 1)) where
  toFun q := planarJoin q.1 q.2
  invFun x := (x 0, planarTail x)
  left_inv q := Prod.ext rfl (planarTail_planarJoin q.1 q.2)
  right_inv x := planarJoin_planarTail x
  measurable_toFun := continuous_planarJoin.measurable
  measurable_invFun :=
    (PiLp.continuous_apply 2 (fun _ => ℝ) 0).measurable.prodMk continuous_planarTail.measurable

private lemma planarJoinMeasEquiv_apply {m : ℕ} (q : ℝ × EuclideanSpace ℝ (Fin m)) :
    planarJoinMeasEquiv m q = planarJoin q.1 q.2 := rfl

theorem measurePreserving_planarSplit (m : ℕ) :
    MeasurePreserving (fun x : EuclideanSpace ℝ (Fin (m + 1)) => (x 0, planarTail x))
      volume volume := by
  have h1 := PiLp.volume_preserving_ofLp (Fin (m + 1))
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
  have h3 :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin m))
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin (m + 1)) => (x 0, planarTail x)) :=
    (PiLp.continuous_apply 2 (fun _ => ℝ) 0).measurable.prodMk continuous_planarTail.measurable
  exact (h3.comp (h2.comp h1)).congr hmeas
    (Eventually.of_forall fun _ => Prod.ext rfl (by ext j; rfl))

theorem measurePreserving_planarJoin (m : ℕ) :
    MeasurePreserving (fun p : ℝ × EuclideanSpace ℝ (Fin m) => planarJoin p.1 p.2)
      volume volume := by
  have h1 :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_ofLp (Fin m))
  have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
  have h3 := PiLp.volume_preserving_toLp (Fin (m + 1))
  refine (h3.comp (h2.comp h1)).congr continuous_planarJoin.measurable
    (Eventually.of_forall fun p => ?_)
  simp only [Function.comp_apply]
  rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
  rfl

/-- The planar cylindrical domain $\Omega = (-L, L) \times D \subset \mathbb{R}^{m+1}$. -/
@[expose] def planarDomain {m : ℕ} (L : ℝ) (D : Set (EuclideanSpace ℝ (Fin m)))
    (hD : IsOpen D) : Opens (EuclideanSpace ℝ (Fin (m + 1))) where
  carrier := {x | x 0 ∈ Ioo (-L) L ∧ planarTail x ∈ D}
  is_open' :=
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ => ℝ) 0)).inter
      (hD.preimage ((PiLp.continuous_toLp 2 fun _ : Fin m => ℝ).comp
        (continuous_pi fun j : Fin m => PiLp.continuous_apply 2 (fun _ => ℝ) j.succ)))

@[simp]
theorem mem_planarDomain_iff {m : ℕ} {L : ℝ} {D : Set (EuclideanSpace ℝ (Fin m))}
    {hD : IsOpen D} {x : EuclideanSpace ℝ (Fin (m + 1))} :
    x ∈ planarDomain L D hD ↔ x 0 ∈ Ioo (-L) L ∧ planarTail x ∈ D := Iff.rfl

theorem isBounded_planarDomain {m : ℕ} (L : ℝ) {D : Set (EuclideanSpace ℝ (Fin m))}
    (hD : IsOpen D) (hD_bnd : Bornology.IsBounded D) :
    Bornology.IsBounded (planarDomain L D hD : Set (EuclideanSpace ℝ (Fin (m + 1)))) := by
  obtain ⟨R, hR⟩ := hD_bnd.subset_closedBall (0 : EuclideanSpace ℝ (Fin m))
  refine isBounded_iff_forall_norm_le.mpr ⟨max 0 (|L| + R), fun x hx => ?_⟩
  rcases mem_planarDomain_iff.mp hx with ⟨hx0, hxD⟩
  have h1 : |x 0| ≤ |L| := abs_le.mpr ⟨by linarith [hx0.1, neg_abs_le L, le_abs_self L],
    by linarith [hx0.2, le_abs_self L]⟩
  have h2 : ‖planarTail x‖ ≤ R := by simpa [dist_zero_right] using hR hxD
  calc ‖x‖ = ‖planarJoin (x 0) (planarTail x)‖ := by rw [planarJoin_planarTail]
    _ ≤ |x 0| + ‖planarTail x‖ := norm_planarJoin_le _ _
    _ ≤ |L| + R := add_le_add h1 h2
    _ ≤ max 0 (|L| + R) := le_max_right _ _

/-- The linear planar phase $\theta(x) = x_1$. -/
@[expose] def planarPhase {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) : ℝ := x 0

theorem planarPhase_def {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) : planarPhase x = x 0 := rfl

@[simp]
theorem planarPhase_apply {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    planarPhase x = x 0 := rfl

theorem planarPhase_planarJoin {m : ℕ} (t : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    planarPhase (planarJoin t y) = t := rfl

theorem lipschitzWith_planarPhase {m : ℕ} : LipschitzWith 1 (planarPhase (m := m)) :=
  lipschitzWith_iff_dist_le_mul.mpr fun x y => by
    simpa [Real.norm_eq_abs, planarPhase_apply, dist_eq_norm] using PiLp.norm_apply_le (x - y) 0

theorem hasFDerivAt_planarPhase {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    HasFDerivAt planarPhase (innerSL ℝ (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ))) x := by
  have heq : planarPhase = fun y : EuclideanSpace ℝ (Fin (m + 1)) =>
      innerSL ℝ (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) y := by
    ext y; simp [planarPhase_apply, innerSL_apply_apply, EuclideanSpace.inner_single_left]
  rw [heq]; exact ContinuousLinearMap.hasFDerivAt _

theorem gradient_planarPhase {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    _root_.gradient (planarPhase (m := m)) x = EuclideanSpace.single 0 1 := by
  apply ext_inner_right ℝ; intro w
  rw [_root_.gradient, InnerProductSpace.toDual_symm_apply, (hasFDerivAt_planarPhase x).fderiv,
    innerSL_apply_apply]

private lemma norm_single_zero_one {m : ℕ} :
    ‖(EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ))‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]; simp)

theorem norm_gradient_planarPhase {m : ℕ} (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖_root_.gradient (planarPhase (m := m)) x‖ = 1 := by
  rw [gradient_planarPhase, norm_single_zero_one]

private noncomputable def planarOrthEquiv (m : ℕ) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ]
      (ℝ ∙ (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)))ᗮ where
  toFun y := ⟨planarJoin 0 y, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (by
    rw [EuclideanSpace.inner_single_right]; simp)⟩
  invFun z := planarTail z.1
  map_add' _ _ := by ext i; exact Fin.cases (by simp) (fun _ => by simp) i
  map_smul' _ _ := by ext i; exact Fin.cases (by simp) (fun _ => by simp) i
  left_inv y := planarTail_planarJoin 0 y
  right_inv z := Subtype.ext <| by
    have hz0 : z.1 0 = 0 := by
      simpa [EuclideanSpace.inner_single_right] using
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp z.2
    calc planarJoin 0 (planarTail z.1) = planarJoin (z.1 0) (planarTail z.1) := by rw [hz0]
      _ = z.1 := planarJoin_planarTail z.1
  norm_map' y := by
    have hsq : ‖planarJoin (0 : ℝ) y‖ ^ 2 = ‖y‖ ^ 2 := by rw [norm_sq_planarJoin]; simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem hausdorffMeasure_planarSlice {m : ℕ} (L : ℝ)
    {D : Set (EuclideanSpace ℝ (Fin m))} (hD : IsOpen D) {t : ℝ} (ht : t ∈ Ioo (-L) L) :
    μHE[m] {x ∈ (planarDomain L D hD : Set (EuclideanSpace ℝ (Fin (m + 1)))) | x 0 = t} =
      volume D := by
  let ν : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
  have hhyp : {x : EuclideanSpace ℝ (Fin (m + 1)) | x 0 = t} = {x | ⟪x, ν⟫_ℝ = t} := by
    ext x; simp [ν, EuclideanSpace.inner_single_right]
  have hset : {x ∈ (planarDomain L D hD : Set (EuclideanSpace ℝ (Fin (m + 1)))) | x 0 = t} =
      (planarTail ⁻¹' D) ∩ {x : EuclideanSpace ℝ (Fin (m + 1)) | x 0 = t} := by
    ext x
    simp only [mem_ofPred_eq, SetLike.mem_coe, mem_planarDomain_iff, mem_inter_iff, mem_preimage]
    exact ⟨fun ⟨⟨_, hxD⟩, hxt⟩ => ⟨hxD, hxt⟩, fun ⟨hxD, hxt⟩ => ⟨⟨hxt ▸ ht, hxD⟩, hxt⟩⟩
  have hhyp_meas : MeasurableSet {x : EuclideanSpace ℝ (Fin (m + 1)) | x 0 = t} :=
    (isClosed_singleton.preimage (PiLp.continuous_apply 2 (fun _ => ℝ) 0)).measurableSet
  have hmap_orth := TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq
    (F := EuclideanSpace ℝ (Fin (m + 1))) (norm_single_zero_one (m := m)) t
  rw [show Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) - 1 = m by simp, ← hhyp] at hmap_orth
  have hcomp : (fun y : (ℝ ∙ ν)ᗮ => t • ν + (y : EuclideanSpace ℝ (Fin (m + 1)))) ∘
      (planarOrthEquiv m) = planarJoin t := by
    ext y i
    exact Fin.cases (by simp [ν, planarOrthEquiv]) (fun _ => by simp [ν, planarOrthEquiv]) i
  have hshift_meas : Measurable (fun y : (ℝ ∙ ν)ᗮ =>
      t • ν + (y : EuclideanSpace ℝ (Fin (m + 1)))) :=
    (continuous_const.add continuous_subtype_val).measurable
  have hjoin_cont : Continuous (planarJoin (m := m) t) :=
    continuous_planarJoin.comp (continuous_const.prodMk continuous_id)
  have hmap_join : μHE[m].restrict {x : EuclideanSpace ℝ (Fin (m + 1)) | x 0 = t} =
      (volume : Measure (EuclideanSpace ℝ (Fin m))).map (planarJoin t) := by
    rw [hmap_orth, ← (planarOrthEquiv m).measurePreserving.map_eq,
      Measure.map_map hshift_meas (planarOrthEquiv m).continuous.measurable, hcomp]
  have hpre_D : (planarJoin t) ⁻¹' (planarTail ⁻¹' D) = D := by ext y; simp
  rw [hset, ← Measure.restrict_apply' hhyp_meas, hmap_join,
    Measure.map_apply hjoin_cont.measurable
      (hD.measurableSet.preimage continuous_planarTail.measurable), hpre_D]

/-- **Fiber size in the planar model** (`50_ejemplos.tex`, Section 6.1): for every
$t \in (-L, L)$, $S_\theta(t) = \mathcal{H}^m(D)$. -/
theorem fiberSize_planarDomain {m : ℕ} (L : ℝ) {D : Set (EuclideanSpace ℝ (Fin m))}
    (hD : IsOpen D) {t : ℝ} (ht : t ∈ Ioo (-L) L) :
    fiberSize (planarDomain L D hD : Set (EuclideanSpace ℝ (Fin (m + 1)))) planarPhase t =
      volume D := by
  rw [fiberSize_def]; exact hausdorffMeasure_planarSlice L hD ht

/-- **Energy weight in the planar model** (`\eqref{eq:peso-plano}`): for every $t \in (-L, L)$,
$A_{p,\theta}(t) = \mathcal{H}^m(D)$. -/
theorem energyWeight_planarDomain {m : ℕ} (p : ℝ) (L : ℝ) {D : Set (EuclideanSpace ℝ (Fin m))}
    (hD : IsOpen D) {t : ℝ} (ht : t ∈ Ioo (-L) L) :
    energyWeight p (planarDomain L D hD : Set (EuclideanSpace ℝ (Fin (m + 1)))) planarPhase t =
      volume D := by
  let Ωs : Set (EuclideanSpace ℝ (Fin (m + 1))) := (planarDomain L D hD : Set _)
  have hm : MeasurableSet (levelFiber Ωs planarPhase t) :=
    (planarDomain L D hD).isOpen.measurableSet.inter
      ((PiLp.continuous_apply 2 (fun _ => ℝ) 0).measurable (measurableSet_singleton t))
  rw [energyWeight_def]
  change (∫⁻ x in levelFiber Ωs planarPhase t,
    ENNReal.ofReal (‖_root_.gradient planarPhase x‖ ^ (p - 1)) ∂μHE[m]) = volume D
  rw [setLIntegral_congr_fun hm fun x _ => by
      rw [norm_gradient_planarPhase, Real.one_rpow, ENNReal.ofReal_one],
    setLIntegral_one]
  exact hausdorffMeasure_planarSlice L hD ht

/-- **Reduced energy functional in the planar model** (`\eqref{eq:funcional-plano}`): for
$-L \le a$ and $b \le L$,
$\mathcal{E}_{p,\theta}(v; a, b) = \mathcal{H}^m(D) \int_a^b |v'(t)|^p\,\mathrm{d}t$. -/
theorem reducedEnergy_planarDomain {m : ℕ} (p : ℝ) (L : ℝ) {D : Set (EuclideanSpace ℝ (Fin m))}
    (hD : IsOpen D) (v : ℝ → ℝ) {a b : ℝ} (ha : -L ≤ a) (hb : b ≤ L) :
    reducedEnergy p (planarDomain L D hD : Set (EuclideanSpace ℝ (Fin (m + 1))))
        planarPhase v a b =
      volume D * ∫⁻ t in Ioo a b, ENNReal.ofReal (|deriv v t| ^ p) := by
  rw [reducedEnergy_def, setLIntegral_congr_fun measurableSet_Ioo fun t ht => by
      rw [energyWeight_planarDomain p L hD ⟨lt_of_le_of_lt ha ht.1, lt_of_lt_of_le ht.2 hb⟩,
        mul_comm],
    lintegral_const_mul]
  exact ((measurable_deriv v).norm.pow_const p).ennreal_ofReal

/-- **Bochner integral form of the reduced energy in the planar model**
(`\eqref{eq:funcional-plano}`). -/
theorem reducedEnergy_planarDomain_intervalIntegral {m : ℕ} (p : ℝ) (L : ℝ)
    {D : Set (EuclideanSpace ℝ (Fin m))} (hD : IsOpen D) {v : ℝ → ℝ} {a b : ℝ}
    (ha : -L ≤ a) (hab : a ≤ b) (hb : b ≤ L)
    (hv_int : IntegrableOn (fun t => |deriv v t| ^ p) (Ioo a b)) :
    reducedEnergy p (planarDomain L D hD : Set (EuclideanSpace ℝ (Fin (m + 1))))
        planarPhase v a b =
      volume D * ENNReal.ofReal (∫ t in a..b, |deriv v t| ^ p) := by
  rw [reducedEnergy_planarDomain p L hD v ha hb, intervalIntegral.integral_of_le hab,
    MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal hv_int
      (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)]

/-- **Exact reduced capacity in the planar model** (`\eqref{eq:capacidad-reducida-plano}`):
for $1 < p$, $-L \le a < b \le L$, and bounded nonempty open $D \subset \mathbb{R}^m$,
$\mathrm{cap}_{p,\theta}(a, b) = \mathcal{H}^m(D)\,(b - a)^{1 - p}$. -/
theorem reducedCapacity_planarDomain {m : ℕ} {p : ℝ} (hp : 1 < p) (L : ℝ)
    {D : Set (EuclideanSpace ℝ (Fin m))} (hD : IsOpen D)
    (hD_bnd : Bornology.IsBounded D) (hD_ne : D.Nonempty)
    {a b : ℝ} (ha : -L ≤ a) (hab : a < b) (hb : b ≤ L) :
    reducedCapacity p (planarDomain L D hD : Set (EuclideanSpace ℝ (Fin (m + 1))))
        planarPhase a b =
      volume D * ENNReal.ofReal ((b - a) ^ (1 - p)) := by
  have hp1_pos : 0 < p - 1 := by linarith
  have hD_pos : 0 < volume D := hD.measure_pos volume hD_ne
  have hD_top : volume D < ⊤ := hD_bnd.measure_lt_top
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  rw [reducedCapacity_eq_rpow_reducedResistance hp (planarDomain L D hD).isOpen.measurableSet
    planarPhase hab, reducedResistance_def]
  let Ωs : Set (EuclideanSpace ℝ (Fin (m + 1))) := (planarDomain L D hD : Set _)
  have hres :
      (∫⁻ t in Ioo a b, (energyWeight p Ωs planarPhase t) ^ (-(1 / (p - 1)))) =
        (volume D) ^ (-(1 / (p - 1))) * ENNReal.ofReal (b - a) := by
    rw [setLIntegral_congr_fun measurableSet_Ioo fun t ht => by
        rw [energyWeight_planarDomain p L hD ⟨lt_of_le_of_lt ha ht.1, lt_of_lt_of_le ht.2 hb⟩],
      setLIntegral_const, Real.volume_Ioo]
  have hD_pow_top : (volume D) ^ (-(1 / (p - 1))) ≠ ⊤ := by
    rw [ENNReal.rpow_neg]
    exact ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos hD_pos hD_top.ne).ne'
  rw [hres, ENNReal.mul_rpow_of_ne_top hD_pow_top ENNReal.ofReal_ne_top, ← ENNReal.rpow_mul,
    ENNReal.ofReal_rpow_of_pos hba_pos, show -(1 / (p - 1)) * (1 - p) = 1 by field_simp; ring,
    ENNReal.rpow_one]

/-- The planar lower plate $E = \{x \in \Omega : x_1 \le a\}$ from Sections 6.1/6.4. -/
@[expose] def planarLowerPlate {m : ℕ} (L : ℝ) (D : Set (EuclideanSpace ℝ (Fin m))) (a : ℝ) :
    Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  {x | x 0 ∈ Ioo (-L) L ∧ planarTail x ∈ D ∧ x 0 ≤ a}

theorem planarLowerPlate_def {m : ℕ} (L : ℝ) (D : Set (EuclideanSpace ℝ (Fin m))) (a : ℝ) :
    planarLowerPlate L D a = {x | x 0 ∈ Ioo (-L) L ∧ planarTail x ∈ D ∧ x 0 ≤ a} := rfl

@[simp]
theorem mem_planarLowerPlate_iff {m : ℕ} {L : ℝ} {D : Set (EuclideanSpace ℝ (Fin m))}
    {a : ℝ} {x : EuclideanSpace ℝ (Fin (m + 1))} :
    x ∈ planarLowerPlate L D a ↔ x 0 ∈ Ioo (-L) L ∧ planarTail x ∈ D ∧ x 0 ≤ a := Iff.rfl

/-- The planar upper plate $F = \{x \in \Omega : b \le x_1 \le c\}$ from Sections 6.1/6.4. -/
@[expose] def planarUpperPlate {m : ℕ} (L : ℝ) (D : Set (EuclideanSpace ℝ (Fin m))) (b c : ℝ) :
    Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  {x | x 0 ∈ Ioo (-L) L ∧ planarTail x ∈ D ∧ b ≤ x 0 ∧ x 0 ≤ c}

theorem planarUpperPlate_def {m : ℕ} (L : ℝ) (D : Set (EuclideanSpace ℝ (Fin m))) (b c : ℝ) :
    planarUpperPlate L D b c =
      {x | x 0 ∈ Ioo (-L) L ∧ planarTail x ∈ D ∧ b ≤ x 0 ∧ x 0 ≤ c} := rfl

@[simp]
theorem mem_planarUpperPlate_iff {m : ℕ} {L : ℝ} {D : Set (EuclideanSpace ℝ (Fin m))}
    {b c : ℝ} {x : EuclideanSpace ℝ (Fin (m + 1))} :
    x ∈ planarUpperPlate L D b c ↔ x 0 ∈ Ioo (-L) L ∧ planarTail x ∈ D ∧ b ≤ x 0 ∧ x 0 ≤ c :=
  Iff.rfl

theorem planarLowerPlate_subset_planarDomain {m : ℕ} (L : ℝ)
    {D : Set (EuclideanSpace ℝ (Fin m))} (hD : IsOpen D) (a : ℝ) :
    planarLowerPlate L D a ⊆ (planarDomain L D hD : Set (EuclideanSpace ℝ (Fin (m + 1)))) :=
  fun _ hx => ⟨hx.1, hx.2.1⟩

theorem planarUpperPlate_subset_planarDomain {m : ℕ} (L : ℝ)
    {D : Set (EuclideanSpace ℝ (Fin m))} (hD : IsOpen D) (b c : ℝ) :
    planarUpperPlate L D b c ⊆ (planarDomain L D hD : Set (EuclideanSpace ℝ (Fin (m + 1)))) :=
  fun _ hx => ⟨hx.1, hx.2.1⟩

theorem disjoint_closure_planarPlates {m : ℕ} (L : ℝ) (D : Set (EuclideanSpace ℝ (Fin m)))
    {a b c : ℝ} (hab : a < b) :
    Disjoint (closure (planarLowerPlate L D a)) (closure (planarUpperPlate L D b c)) := by
  have hE : closure (planarLowerPlate L D a) ⊆ {x : EuclideanSpace ℝ (Fin (m + 1)) | x 0 ≤ a} :=
    closure_minimal (fun _ hx => hx.2.2)
      (isClosed_Iic.preimage (PiLp.continuous_apply 2 (fun _ => ℝ) 0))
  have hF : closure (planarUpperPlate L D b c) ⊆ {x : EuclideanSpace ℝ (Fin (m + 1)) | b ≤ x 0} :=
    closure_minimal (fun _ hx => hx.2.2.1)
      (isClosed_Ici.preimage (PiLp.continuous_apply 2 (fun _ => ℝ) 0))
  rw [disjoint_left]; intro x hxE hxF
  linarith [show x 0 ≤ a from hE hxE, show b ≤ x 0 from hF hxF]

/-- **Erratum counterexample for the planar plates** (`50_ejemplos.tex`, Section 6.1 remark and
Section 6.4): whenever $D \neq \varnothing$ and $-L < a < L$, the closure of
$E = \{x \in \Omega : x_1 \le a\}$ contains $\{-L\} \times D \not\subset \Omega$, so $(E, F)$ is
not an interior condenser in $\Omega$. -/
theorem not_isInteriorCondenser_planarPlates {m : ℕ} (L : ℝ)
    {D : Set (EuclideanSpace ℝ (Fin m))} (hD : IsOpen D) (hD_ne : D.Nonempty)
    {a b c : ℝ} (ha : -L < a) (hal : a < L) :
    ¬ IsInteriorCondenser (planarDomain L D hD : Set (EuclideanSpace ℝ (Fin (m + 1))))
        (planarLowerPlate L D a) (planarUpperPlate L D b c) := by
  rintro ⟨_, _, hE_cl, _, _⟩
  obtain ⟨y₀, hy₀⟩ := hD_ne
  let x₀ : EuclideanSpace ℝ (Fin (m + 1)) := planarJoin (-L) y₀
  have hx₀_cl : x₀ ∈ closure (planarLowerPlate L D a) := by
    rw [Metric.mem_closure_iff]; intro ε hε
    let δ : ℝ := min (ε / 2) (min ((a - (-L)) / 2) ((L - (-L)) / 2))
    have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    have hδ_a : δ < a - (-L) :=
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    have hδ_L : δ < L - (-L) :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
    refine ⟨planarJoin (-L + δ) y₀, ⟨⟨by simp; linarith, by simp; linarith⟩, by simpa using hy₀,
      by simp; linarith⟩, ?_⟩
    have hdiff : x₀ - planarJoin (-L + δ) y₀ = planarJoin (-δ) 0 := by
      ext i; exact Fin.cases (by simp [x₀]) (fun _ => by simp [x₀]) i
    rw [dist_eq_norm, show ‖x₀ - planarJoin (-L + δ) y₀‖ = δ from (sq_eq_sq₀ (norm_nonneg _)
      hδ_pos.le).mp (by rw [hdiff, norm_sq_planarJoin]; simp)]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hx₀_mem : x₀ ∈ (planarDomain L D hD : Set (EuclideanSpace ℝ (Fin (m + 1)))) := hE_cl hx₀_cl
  simp only [SetLike.mem_coe, mem_planarDomain_iff, x₀, planarJoin_apply_zero, mem_Ioo,
    lt_irrefl, false_and] at hx₀_mem

/-- Compactly supported planar lower plate
$E_{K,a_0,a} = \{x \in \Omega : a_0 \le x_1 \le a,\ (x_2, \dots, x_{m+1}) \in K\}$. -/
@[expose] def planarCompactLowerPlate {m : ℕ} (L : ℝ) (D K : Set (EuclideanSpace ℝ (Fin m)))
    (a₀ a : ℝ) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  {x | x 0 ∈ Ioo (-L) L ∧ planarTail x ∈ D ∧ a₀ ≤ x 0 ∧ x 0 ≤ a ∧ planarTail x ∈ K}

theorem planarCompactLowerPlate_def {m : ℕ} (L : ℝ) (D K : Set (EuclideanSpace ℝ (Fin m)))
    (a₀ a : ℝ) :
    planarCompactLowerPlate L D K a₀ a =
      {x | x 0 ∈ Ioo (-L) L ∧ planarTail x ∈ D ∧ a₀ ≤ x 0 ∧ x 0 ≤ a ∧ planarTail x ∈ K} := rfl

@[simp]
theorem mem_planarCompactLowerPlate_iff {m : ℕ} {L : ℝ}
    {D K : Set (EuclideanSpace ℝ (Fin m))} {a₀ a : ℝ} {x : EuclideanSpace ℝ (Fin (m + 1))} :
    x ∈ planarCompactLowerPlate L D K a₀ a ↔
      x 0 ∈ Ioo (-L) L ∧ planarTail x ∈ D ∧ a₀ ≤ x 0 ∧ x 0 ≤ a ∧ planarTail x ∈ K := Iff.rfl

/-- Compactly supported planar upper plate
$F_{K,b,c} = \{x \in \Omega : b \le x_1 \le c,\ (x_2, \dots, x_{m+1}) \in K\}$. -/
@[expose] def planarCompactUpperPlate {m : ℕ} (L : ℝ) (D K : Set (EuclideanSpace ℝ (Fin m)))
    (b c : ℝ) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  {x | x 0 ∈ Ioo (-L) L ∧ planarTail x ∈ D ∧ b ≤ x 0 ∧ x 0 ≤ c ∧ planarTail x ∈ K}

theorem planarCompactUpperPlate_def {m : ℕ} (L : ℝ) (D K : Set (EuclideanSpace ℝ (Fin m)))
    (b c : ℝ) :
    planarCompactUpperPlate L D K b c =
      {x | x 0 ∈ Ioo (-L) L ∧ planarTail x ∈ D ∧ b ≤ x 0 ∧ x 0 ≤ c ∧ planarTail x ∈ K} := rfl

@[simp]
theorem mem_planarCompactUpperPlate_iff {m : ℕ} {L : ℝ}
    {D K : Set (EuclideanSpace ℝ (Fin m))} {b c : ℝ} {x : EuclideanSpace ℝ (Fin (m + 1))} :
    x ∈ planarCompactUpperPlate L D K b c ↔
      x 0 ∈ Ioo (-L) L ∧ planarTail x ∈ D ∧ b ≤ x 0 ∧ x 0 ≤ c ∧ planarTail x ∈ K := Iff.rfl

/-- **Sharp interior-condenser repair in the planar cylinder**: truncating $E$ away from
$x_1 = -L$ and both plates laterally to a compact subset $K \subset D$ produces a genuine interior
condenser inside $\Omega = (-L, L) \times D$. -/
theorem isInteriorCondenser_planarCompactPlates {m : ℕ} (L : ℝ)
    {D : Set (EuclideanSpace ℝ (Fin m))} (hD : IsOpen D)
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K) (hKD : K ⊆ D)
    {a₀ a b c : ℝ} (ha₀ : -L < a₀) (ha₀a : a₀ ≤ a) (hab : a < b) (hbc : b ≤ c) (hc : c < L) :
    IsInteriorCondenser (planarDomain L D hD : Set (EuclideanSpace ℝ (Fin (m + 1))))
      (planarCompactLowerPlate L D K a₀ a) (planarCompactUpperPlate L D K b c) := by
  let B : ℝ → ℝ → Set (EuclideanSpace ℝ (Fin (m + 1))) := fun s t =>
    (fun x => x 0) ⁻¹' Icc s t ∩ planarTail ⁻¹' K
  have hB_closed : ∀ s t, IsClosed (B s t) := fun s t =>
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ => ℝ) 0)).inter
      (hK.isClosed.preimage continuous_planarTail)
  have hE_cl : closure (planarCompactLowerPlate L D K a₀ a) ⊆ B a₀ a :=
    closure_minimal (fun _ hx => ⟨⟨hx.2.2.1, hx.2.2.2.1⟩, hx.2.2.2.2⟩) (hB_closed a₀ a)
  have hF_cl : closure (planarCompactUpperPlate L D K b c) ⊆ B b c :=
    closure_minimal (fun _ hx => ⟨⟨hx.2.2.1, hx.2.2.2.1⟩, hx.2.2.2.2⟩) (hB_closed b c)
  refine ⟨fun _ hx => ⟨hx.1, hx.2.1⟩, fun _ hx => ⟨hx.1, hx.2.1⟩,
    fun x hx => ⟨⟨lt_of_lt_of_le ha₀ (hE_cl hx).1.1,
      lt_of_le_of_lt (hE_cl hx).1.2 (hab.trans (hbc.trans_lt hc))⟩, hKD (hE_cl hx).2⟩,
    fun x hx => ⟨⟨lt_of_lt_of_le (ha₀.trans (ha₀a.trans_lt hab)) (hF_cl hx).1.1,
      lt_of_le_of_lt (hF_cl hx).1.2 hc⟩, hKD (hF_cl hx).2⟩,
    disjoint_left.mpr fun x hxE hxF => by linarith [(hE_cl hxE).1.2, (hF_cl hxF).1.1]⟩

end PlanarModel

section MonomialModel

/-! ### Degenerate monomial model (`subsec:modelo-monomial`, `50_ejemplos.tex:192-267`) -/

/-- The degenerate monomial phase $\theta(x) = |x_1|^\gamma$ ($\gamma > 1$). -/
@[expose] noncomputable def monomialPhase {m : ℕ} (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  |x 0| ^ γ

theorem monomialPhase_def {m : ℕ} (γ : ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    monomialPhase γ x = |x 0| ^ γ := rfl

@[simp]
theorem monomialPhase_apply {m : ℕ} (γ : ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    monomialPhase γ x = |x 0| ^ γ := rfl

theorem monomialPhase_planarJoin {m : ℕ} (γ t : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    monomialPhase γ (planarJoin t y) = |t| ^ γ := rfl

private noncomputable def monomialDeriv1D (γ s : ℝ) : ℝ :=
  if s = 0 then 0 else if 0 < s then γ * s ^ (γ - 1) else -(γ * (-s) ^ (γ - 1))

private lemma abs_monomialDeriv1D {γ : ℝ} (hγ : 1 < γ) (s : ℝ) :
    |monomialDeriv1D γ s| = γ * |s| ^ (γ - 1) := by
  have hγ1 : 0 < γ - 1 := by linarith
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [monomialDeriv1D, ite_eq_right_iff.mpr fun h => absurd h hs.ne,
      ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr hs.le), abs_neg, abs_of_neg hs,
      abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (neg_pos.mpr hs).le _))]
  · simp [monomialDeriv1D, Real.zero_rpow hγ1.ne']
  · rw [monomialDeriv1D, ite_eq_right_iff.mpr fun h => absurd h hs.ne',
      ite_eq_left_iff.mpr fun h => absurd hs h, abs_of_pos hs,
      abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hs.le _))]

private theorem hasDerivAt_abs_rpow {γ : ℝ} (hγ : 1 < γ) (s : ℝ) :
    HasDerivAt (fun t : ℝ => |t| ^ γ) (monomialDeriv1D γ s) s := by
  have hγ0 : 0 < γ := by linarith
  have hγ1 : 0 < γ - 1 := by linarith
  rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
  · rw [monomialDeriv1D, ite_eq_right_iff.mpr fun h => absurd h hs_neg.ne,
      ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr hs_neg.le)]
    have hev : (fun t : ℝ => |t| ^ γ) =ᶠ[𝓝 s] (fun t : ℝ => (-t) ^ γ) :=
      eventually_of_mem (Iio_mem_nhds hs_neg) fun t ht => congrArg (· ^ γ) (abs_of_neg ht)
    have hd : HasDerivAt (fun t : ℝ => (-t) ^ γ) ((-1) * γ * (-s) ^ (γ - 1)) s :=
      ((hasDerivAt_id s).neg).rpow_const (Or.inl (neg_pos.mpr hs_neg).ne')
    exact (hd.congr_of_eventuallyEq hev).congr_deriv (by ring)
  · rw [monomialDeriv1D, ite_eq_left_iff.mpr fun h => absurd rfl h,
      hasDerivAt_iff_tendsto_slope_zero]
    have hslope_eq : (fun h : ℝ => h⁻¹ • (|0 + h| ^ γ - |0| ^ γ)) =ᶠ[𝓝[≠] (0 : ℝ)]
        (fun h : ℝ => h⁻¹ * |h| ^ γ) :=
      eventually_nhdsWithin_of_forall fun h _ => by simp [Real.zero_rpow hγ0.ne']
    refine Tendsto.congr' hslope_eq.symm (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
    have hnorm_eq : (fun h : ℝ => ‖h⁻¹ * |h| ^ γ‖) =ᶠ[𝓝[≠] (0 : ℝ)]
        (fun h : ℝ => |h| ^ (γ - 1)) :=
      eventually_nhdsWithin_of_forall fun h hh => by
        change |h⁻¹ * |h| ^ γ| = |h| ^ (γ - 1)
        calc |h⁻¹ * |h| ^ γ| = |h| ^ γ / |h| ^ (1 : ℝ) := by
              rw [abs_mul, abs_inv, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg h) _),
                inv_mul_eq_div, Real.rpow_one]
          _ = |h| ^ (γ - 1) := (Real.rpow_sub (abs_pos.mpr hh) γ 1).symm
    refine Tendsto.congr' hnorm_eq.symm ?_
    have hlim : Tendsto (fun h : ℝ => |h| ^ (γ - 1)) (𝓝 (0 : ℝ)) (𝓝 (|0| ^ (γ - 1))) :=
      (continuous_abs.rpow_const fun _ => Or.inr hγ1.le).tendsto 0
    simpa [Real.zero_rpow hγ1.ne'] using hlim.mono_left nhdsWithin_le_nhds
  · rw [monomialDeriv1D, ite_eq_right_iff.mpr fun h => absurd h hs_pos.ne',
      ite_eq_left_iff.mpr fun h => absurd hs_pos h]
    have hev : (fun t : ℝ => |t| ^ γ) =ᶠ[𝓝 s] (fun t : ℝ => t ^ γ) :=
      eventually_of_mem (Ioi_mem_nhds hs_pos) fun t ht => congrArg (· ^ γ) (abs_of_pos ht)
    exact ((by simpa using (hasDerivAt_id s).rpow_const (Or.inl hs_pos.ne') :
      HasDerivAt (fun t : ℝ => t ^ γ) (γ * s ^ (γ - 1)) s)).congr_of_eventuallyEq hev

private lemma hasFDerivAt_monomialPhase {m : ℕ} {γ : ℝ} (hγ : 1 < γ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    HasFDerivAt (monomialPhase γ)
      ((monomialDeriv1D γ (x 0)) •
        innerSL ℝ (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ))) x := by
  have h2 := (hasDerivAt_abs_rpow hγ (x 0)).comp_hasFDerivAt x (hasFDerivAt_planarPhase x)
  convert h2 using 1; ext y; simp

/-- **Gradient norm in the degenerate monomial model** (`50_ejemplos.tex:215`):
$|\nabla\theta(x)| = \gamma\,|x_1|^{\gamma - 1}$ for $\gamma > 1$. -/
theorem norm_gradient_monomialPhase {m : ℕ} {γ : ℝ} (hγ : 1 < γ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖_root_.gradient (monomialPhase γ) x‖ = γ * |x 0| ^ (γ - 1) := by
  have hfd := hasFDerivAt_monomialPhase hγ x
  have hg : _root_.gradient (monomialPhase γ) x =
      (monomialDeriv1D γ (x 0)) • EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) := by
    apply ext_inner_right ℝ; intro w
    rw [_root_.gradient, InnerProductSpace.toDual_symm_apply, hfd.fderiv]
    simp [innerSL_apply_apply, real_inner_smul_left]
  rw [hg, norm_smul, norm_single_zero_one, mul_one, Real.norm_eq_abs, abs_monomialDeriv1D hγ]

theorem continuous_monomialPhase {m : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) :
    Continuous (monomialPhase (m := m) γ) := by
  change Continuous (fun x : EuclideanSpace ℝ (Fin (m + 1)) => |x 0| ^ γ)
  exact (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ => ℝ) 0)).rpow_const
    fun _ => Or.inr hγ

theorem lipschitzOnWith_monomialPhase {m : ℕ} {γ : ℝ} (hγ : 1 < γ) {L : ℝ} (hL : 0 < L)
    {D : Set (EuclideanSpace ℝ (Fin m))} (hD : IsOpen D) :
    LipschitzOnWith ⟨γ * L ^ (γ - 1), by positivity⟩ (monomialPhase (m := m) γ)
      (closure (planarDomain L D hD : Set (EuclideanSpace ℝ (Fin (m + 1))))) := by
  let K : ℝ≥0 := ⟨γ * L ^ (γ - 1), by positivity⟩
  have h1d : LipschitzOnWith K (fun t : ℝ => |t| ^ γ) (Icc (-L) L) := by
    refine Convex.lipschitzOnWith_of_nnNorm_deriv_le
      (fun t _ => (hasDerivAt_abs_rpow hγ t).differentiableAt)
      (fun t ht => ?_) (convex_Icc (-L) L)
    change ‖deriv (fun s : ℝ => |s| ^ γ) t‖₊ ≤ K
    rw [← NNReal.coe_le_coe, coe_nnNorm, (hasDerivAt_abs_rpow hγ t).deriv, Real.norm_eq_abs,
      abs_monomialDeriv1D hγ]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) (abs_le.mpr ht) (by linarith)) (by linarith)
  have hcl_sub : closure (planarDomain L D hD : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆
      {x : EuclideanSpace ℝ (Fin (m + 1)) | x 0 ∈ Icc (-L) L} :=
    closure_minimal (fun _ hx => Ioo_subset_Icc_self hx.1)
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ => ℝ) 0))
  change LipschitzOnWith K (monomialPhase (m := m) γ) _
  rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy
  have hdx := h1d.dist_le_mul (x 0) (hcl_sub hx) (y 0) (hcl_sub hy)
  change dist (|x 0| ^ γ) (|y 0| ^ γ) ≤ (K : ℝ) * dist x y
  refine hdx.trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
  simpa [Real.dist_eq, dist_eq_norm] using abs_apply_zero_le_norm (x - y)

private lemma rpow_one_div_lt {L γ t : ℝ} (hL : 0 < L) (hγ : 0 < γ)
    (ht0 : 0 ≤ t) (htL : t < L ^ γ) : t ^ (1 / γ) < L := by
  have hpow := Real.rpow_lt_rpow ht0 htL (one_div_pos.mpr hγ)
  rwa [← Real.rpow_mul hL.le, mul_one_div_cancel hγ.ne', Real.rpow_one] at hpow

/-- **Two-slice fiber decomposition in the degenerate monomial model**
(`50_ejemplos.tex:205-212`): for $t \in (0, L^\gamma)$, $\Sigma_t \cap \Omega$ is the disjoint
union of the two planar slices $x_1 = t^{1/\gamma}$ and $x_1 = -t^{1/\gamma}$. -/
theorem levelFiber_planarDomain_monomialPhase {m : ℕ} {L γ : ℝ} (hγ : 1 < γ)
    {D : Set (EuclideanSpace ℝ (Fin m))} (hD : IsOpen D) {t : ℝ} (ht : t ∈ Ioo 0 (L ^ γ)) :
    levelFiber (planarDomain L D hD : Set (EuclideanSpace ℝ (Fin (m + 1)))) (monomialPhase γ) t =
      {x ∈ (planarDomain L D hD : Set (EuclideanSpace ℝ (Fin (m + 1)))) | x 0 = t ^ (1 / γ)} ∪
      {x ∈ (planarDomain L D hD : Set (EuclideanSpace ℝ (Fin (m + 1)))) |
        x 0 = -(t ^ (1 / γ))} := by
  have hγ0 : 0 < γ := by linarith
  have hr_pos : 0 < t ^ (1 / γ) := Real.rpow_pos_of_pos ht.1 _
  ext x
  simp only [mem_levelFiber_iff, SetLike.mem_coe, mem_planarDomain_iff, monomialPhase_apply,
    mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hx0, hxD⟩, hxt⟩
    have hpow : |x 0| = t ^ (1 / γ) := by
      calc |x 0| = (|x 0| ^ γ) ^ (1 / γ) := by
            rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hγ0.ne', Real.rpow_one]
        _ = t ^ (1 / γ) := by rw [hxt]
    rcases (abs_eq hr_pos.le).mp hpow with hpos | hneg
    · exact Or.inl ⟨⟨hx0, hxD⟩, hpos⟩
    · exact Or.inr ⟨⟨hx0, hxD⟩, hneg⟩
  · rintro (⟨⟨hx0, hxD⟩, h⟩ | ⟨⟨hx0, hxD⟩, h⟩) <;> refine ⟨⟨hx0, hxD⟩, ?_⟩
    · rw [h, abs_of_pos hr_pos, ← Real.rpow_mul ht.1.le, one_div_mul_cancel hγ0.ne',
        Real.rpow_one]
    · rw [h, abs_neg, abs_of_pos hr_pos, ← Real.rpow_mul ht.1.le, one_div_mul_cancel hγ0.ne',
        Real.rpow_one]

/-- **Fiber size in the degenerate monomial model** (`50_ejemplos.tex:222-227`): for
$t \in (0, L^\gamma)$, $S_\theta(t) = 2\,\mathcal{H}^m(D)$. -/
theorem fiberSize_planarDomain_monomialPhase {m : ℕ} {L γ : ℝ} (hL : 0 < L) (hγ : 1 < γ)
    {D : Set (EuclideanSpace ℝ (Fin m))} (hD : IsOpen D) {t : ℝ} (ht : t ∈ Ioo 0 (L ^ γ)) :
    fiberSize (planarDomain L D hD : Set (EuclideanSpace ℝ (Fin (m + 1)))) (monomialPhase γ) t =
      2 * volume D := by
  let r : ℝ := t ^ (1 / γ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos ht.1 _
  have hr_lt_L : r < L := rpow_one_div_lt hL (by linarith) ht.1.le ht.2
  let Ωs : Set (EuclideanSpace ℝ (Fin (m + 1))) := (planarDomain L D hD : Set _)
  have hSneg_meas : MeasurableSet {x ∈ Ωs | x 0 = -r} :=
    (planarDomain L D hD).isOpen.measurableSet.inter
      (isClosed_singleton.preimage (PiLp.continuous_apply 2 (fun _ => ℝ) 0)).measurableSet
  have hdisj : Disjoint {x ∈ Ωs | x 0 = r} {x ∈ Ωs | x 0 = -r} :=
    disjoint_left.mpr fun x h1 h2 => by linarith [show x 0 = r from h1.2, show x 0 = -r from h2.2]
  rw [fiberSize_def]; change μHE[m] (levelFiber Ωs _ _) = _
  rw [levelFiber_planarDomain_monomialPhase hγ hD ht, measure_union hdisj hSneg_meas,
    hausdorffMeasure_planarSlice L hD ⟨by linarith, hr_lt_L⟩,
    hausdorffMeasure_planarSlice L hD ⟨by linarith, by linarith⟩, two_mul]

private lemma lintegral_monomialPhase_slice {m : ℕ} {p L γ r : ℝ} (hγ : 1 < γ)
    {D : Set (EuclideanSpace ℝ (Fin m))} (hD : IsOpen D)
    {s : ℝ} (hs_mem : s ∈ Ioo (-L) L) (hs_abs : |s| = r) :
    (∫⁻ x in {x ∈ (planarDomain L D hD : Set (EuclideanSpace ℝ (Fin (m + 1)))) | x 0 = s},
        ENNReal.ofReal (‖_root_.gradient (monomialPhase γ) x‖ ^ (p - 1)) ∂μHE[m]) =
      ENNReal.ofReal ((γ * r ^ (γ - 1)) ^ (p - 1)) * volume D := by
  let Ωs : Set (EuclideanSpace ℝ (Fin (m + 1))) := (planarDomain L D hD : Set _)
  have hm : MeasurableSet {x ∈ Ωs | x 0 = s} :=
    (planarDomain L D hD).isOpen.measurableSet.inter
      (isClosed_singleton.preimage (PiLp.continuous_apply 2 (fun _ => ℝ) 0)).measurableSet
  rw [setLIntegral_congr_fun hm fun x hx => by
      rw [norm_gradient_monomialPhase hγ x, show x 0 = s from hx.2, hs_abs],
    setLIntegral_const, hausdorffMeasure_planarSlice L hD hs_mem]

/-- **Energy weight in the degenerate monomial model** (`\eqref{eq:peso-monomial}`): for
$t \in (0, L^\gamma)$,
$A_{p,\theta}(t) = 2\,\mathcal{H}^m(D)\,\gamma^{p-1}\,t^{(\gamma-1)(p-1)/\gamma}$. -/
theorem energyWeight_monomialPhase {m : ℕ} (p : ℝ) {L γ : ℝ} (hL : 0 < L) (hγ : 1 < γ)
    {D : Set (EuclideanSpace ℝ (Fin m))} (hD : IsOpen D) {t : ℝ} (ht : t ∈ Ioo 0 (L ^ γ)) :
    energyWeight p (planarDomain L D hD : Set (EuclideanSpace ℝ (Fin (m + 1))))
        (monomialPhase γ) t =
      2 * volume D * ENNReal.ofReal (γ ^ (p - 1) * t ^ ((γ - 1) * (p - 1) / γ)) := by
  let r : ℝ := t ^ (1 / γ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos ht.1 _
  have hr_lt_L : r < L := rpow_one_div_lt hL (by linarith) ht.1.le ht.2
  let S : Bool → Set (EuclideanSpace ℝ (Fin (m + 1))) := fun b =>
    cond b {x ∈ (planarDomain L D hD : Set _) | x 0 = r}
      {x ∈ (planarDomain L D hD : Set _) | x 0 = -r}
  have hS_meas : ∀ b ∈ (Finset.univ : Finset Bool), MeasurableSet (S b) := fun b _ => by
    cases b <;> exact (planarDomain L D hD).isOpen.measurableSet.inter
      (isClosed_singleton.preimage (PiLp.continuous_apply 2 (fun _ => ℝ) 0)).measurableSet
  have hS_disj : ((Finset.univ : Finset Bool) : Set Bool).PairwiseDisjoint S := by
    intro b₁ _ b₂ _ hb
    cases b₁ <;> cases b₂ <;> first
      | exact False.elim (hb rfl)
      | exact disjoint_left.mpr fun _ h1 h2 => by
          dsimp only [S, cond] at h1 h2; linarith [h1.2, h2.2]
  have hS_union : levelFiber (planarDomain L D hD : Set _) (monomialPhase γ) t =
      ⋃ b ∈ (Finset.univ : Finset Bool), S b := by
    rw [levelFiber_planarDomain_monomialPhase hγ hD ht]
    ext x; simp [S, Bool.exists_bool, or_comm, r, one_div]
  have hsum := energyWeight_eq_sum_components (Finset.univ : Finset Bool) p
    (planarDomain L D hD : Set _) (monomialPhase γ) t S hS_meas hS_disj hS_union
  change energyWeight p _ _ _ = ∑ b : Bool, ∫⁻ x in S b,
    ENNReal.ofReal (‖_root_.gradient (monomialPhase γ) x‖ ^ (p - 1)) ∂μHE[m] at hsum
  have hpow_eq : (γ * r ^ (γ - 1)) ^ (p - 1) = γ ^ (p - 1) * t ^ ((γ - 1) * (p - 1) / γ) := by
    rw [Real.mul_rpow (by linarith) (Real.rpow_nonneg hr_pos.le _), ← Real.rpow_mul hr_pos.le]
    dsimp only [r]; rw [← Real.rpow_mul ht.1.le]; congr 2; ring
  have hIt := lintegral_monomialPhase_slice (p := p) (L := L) (s := r) hγ hD
    ⟨by linarith, hr_lt_L⟩ (abs_of_pos hr_pos)
  have hIf := lintegral_monomialPhase_slice (p := p) (L := L) (s := -r) hγ hD
    ⟨by linarith, by linarith⟩ (by rw [abs_neg, abs_of_pos hr_pos])
  rw [hsum, Fintype.sum_bool]; dsimp only [S, cond]; rw [hIt, hIf, hpow_eq]; ring

/-- **Exact formula for the resistance integrand in the degenerate monomial model**
(`\eqref{eq:resistencia-monomial}`). -/
theorem resistanceIntegrand_monomialPhase {m : ℕ} {p L γ : ℝ} (hp : 1 < p) (hL : 0 < L)
    (hγ : 1 < γ) {D : Set (EuclideanSpace ℝ (Fin m))} (hD : IsOpen D)
    (hD_bnd : Bornology.IsBounded D) (hD_ne : D.Nonempty) {t : ℝ} (ht : t ∈ Ioo 0 (L ^ γ)) :
    (energyWeight p (planarDomain L D hD : Set (EuclideanSpace ℝ (Fin (m + 1))))
        (monomialPhase γ) t) ^ (-(1 / (p - 1))) =
      ENNReal.ofReal ((2 * (volume D).toReal * γ ^ (p - 1)) ^ (-(1 / (p - 1)))) *
        ENNReal.ofReal (t ^ (-(1 - 1 / γ))) := by
  have hp1_pos : 0 < p - 1 := by linarith
  have hγ0 : 0 < γ := by linarith
  have hD_real_pos : 0 < (volume D).toReal :=
    ENNReal.toReal_pos (hD.measure_pos volume hD_ne).ne' hD_bnd.measure_lt_top.ne
  have hc_pos : 0 < 2 * (volume D).toReal * γ ^ (p - 1) := by positivity
  have hrew : 2 * volume D * ENNReal.ofReal (γ ^ (p - 1) * t ^ ((γ - 1) * (p - 1) / γ)) =
      ENNReal.ofReal (2 * (volume D).toReal * γ ^ (p - 1)) *
        ENNReal.ofReal (t ^ ((γ - 1) * (p - 1) / γ)) := by
    have hvol : (2 : ℝ≥0∞) * volume D = ENNReal.ofReal (2 * (volume D).toReal) := by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
        ENNReal.ofReal_toReal hD_bnd.measure_lt_top.ne]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hγ0.le _), ← mul_assoc, hvol,
      ← ENNReal.ofReal_mul (by positivity)]
  rw [energyWeight_monomialPhase p hL hγ hD ht, hrew,
    ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.ofReal_rpow_of_pos hc_pos,
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht.1 _), ← Real.rpow_mul ht.1.le]
  congr 2; field_simp

/-- **Two-sided asymptotic order of the resistance integrand in the monomial model**
(`\eqref{eq:resistencia-monomial}`):
$(A_{p,\theta}(t))^{-1/(p-1)} \asymp t^{-(1 - 1/\gamma)}$ on $(0, L^\gamma)$. -/
theorem resistanceIntegrand_monomialPhase_asymp {m : ℕ} {p L γ : ℝ} (hp : 1 < p) (hL : 0 < L)
    (hγ : 1 < γ) {D : Set (EuclideanSpace ℝ (Fin m))} (hD : IsOpen D)
    (hD_bnd : Bornology.IsBounded D) (hD_ne : D.Nonempty) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ t ∈ Ioo 0 (L ^ γ),
      ENNReal.ofReal (c₁ * t ^ (-(1 - 1 / γ))) ≤
        (energyWeight p (planarDomain L D hD : Set (EuclideanSpace ℝ (Fin (m + 1))))
          (monomialPhase γ) t) ^ (-(1 / (p - 1))) ∧
      (energyWeight p (planarDomain L D hD : Set (EuclideanSpace ℝ (Fin (m + 1))))
          (monomialPhase γ) t) ^ (-(1 / (p - 1))) ≤
        ENNReal.ofReal (c₂ * t ^ (-(1 - 1 / γ))) := by
  have hγ0 : 0 < γ := by linarith
  have hD_real_pos : 0 < (volume D).toReal :=
    ENNReal.toReal_pos (hD.measure_pos volume hD_ne).ne' hD_bnd.measure_lt_top.ne
  let c : ℝ := (2 * (volume D).toReal * γ ^ (p - 1)) ^ (-(1 / (p - 1)))
  have hc_pos : 0 < c := by positivity
  refine ⟨c, c, hc_pos, hc_pos, fun t ht => ?_⟩
  rw [resistanceIntegrand_monomialPhase hp hL hγ hD hD_bnd hD_ne ht,
    ← ENNReal.ofReal_mul hc_pos.le]
  exact ⟨le_rfl, le_rfl⟩

/-- **Subcritical exponent check for the monomial model** (`50_ejemplos.tex:255-267`):
$\alpha = 1 - 1/\gamma < 1$ and $\nu = 0$ satisfy $\alpha + \nu/(p - 1) < 1$. -/
theorem monomialPhase_subcritical_exponent (p : ℝ) {γ : ℝ} (hγ : 1 < γ) :
    (1 - 1 / γ) + (0 : ℝ) / (p - 1) < 1 := by
  have : 0 < 1 / γ := one_div_pos.mpr (by linarith); rw [zero_div, add_zero]; linarith

/-- **Local transmissibility in the degenerate monomial model** (`50_ejemplos.tex:245-267`):
for every $0 < \delta \le L^\gamma$, $R_{p,\theta}^\Omega(0, \delta) < \infty$. -/
theorem localReducedResistance_monomialPhase_lt_top {m : ℕ} {p L γ δ : ℝ} (hp : 1 < p)
    (hL : 0 < L) (hγ : 1 < γ) {D : Set (EuclideanSpace ℝ (Fin m))} (hD : IsOpen D)
    (hD_bnd : Bornology.IsBounded D) (hD_ne : D.Nonempty)
    (hδ : 0 < δ) (hδL : δ ≤ L ^ γ) :
    localReducedResistance p (planarDomain L D hD : Set (EuclideanSpace ℝ (Fin (m + 1))))
        (monomialPhase γ) 0 δ < ⊤ := by
  let C : ℝ := (2 * (volume D).toReal * γ ^ (p - 1)) ^ (-(1 / (p - 1)))
  let Ωs : Set (EuclideanSpace ℝ (Fin (m + 1))) := (planarDomain L D hD : Set _)
  rw [localReducedResistance_def, zero_add, reducedResistance_def]
  have hcongr : (∫⁻ t in Ioo 0 δ, (energyWeight p Ωs (monomialPhase γ) t) ^ (-(1 / (p - 1)))) =
      ENNReal.ofReal C * ∫⁻ t in Ioo 0 δ, ENNReal.ofReal (t ^ (-(1 - 1 / γ))) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_congr_fun measurableSet_Ioo fun t ht =>
      resistanceIntegrand_monomialPhase hp hL hγ hD hD_bnd hD_ne ⟨ht.1, lt_of_lt_of_le ht.2 hδL⟩
  have hint_ioo : IntegrableOn (fun t : ℝ => t ^ (-(1 - 1 / γ))) (Ioo 0 δ) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).mp
      (intervalIntegral.intervalIntegrable_rpow'
        (by linarith [one_div_pos.mpr (by linarith : 0 < γ)]))).mono_set Ioo_subset_Ioc_self
  rw [hcongr]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hint_ioo
    (ae_restrict_of_forall_mem measurableSet_Ioo fun _ ht => Real.rpow_nonneg ht.1.le _)]
  exact ENNReal.ofReal_lt_top

end MonomialModel

section PlanarExactness

/-! ### Planar exactness (`prop:exactitud-modelo-plano`, `50_ejemplos.tex:296-420`) -/

private lemma convexOn_abs_rpow {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ univ (fun r : ℝ => |r| ^ p) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h1 : |a * x + b * y| ≤ a * |x| + b * |y| := (abs_add_le _ _).trans_eq (by
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  exact (Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)).trans <| by
    simpa [smul_eq_mul] using
      (convexOn_rpow hp).2 (mem_Ici.mpr (abs_nonneg x)) (mem_Ici.mpr (abs_nonneg y)) ha hb hab

private lemma planar_compact_exhaustion {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    (hU : IsOpen U) :
    ∃ K : ℕ → Set (EuclideanSpace ℝ (Fin m)),
      Monotone K ∧ (∀ k, IsCompact (K k)) ∧ (∀ k, K k ⊆ U) ∧ (⋃ k, K k) = U := by
  let K : ℕ → Set (EuclideanSpace ℝ (Fin m)) := fun k =>
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) k ∩
      {y | ∀ z ∈ Uᶜ, 1 / ((k : ℝ) + 1) ≤ dist y z}
  have hKU : ∀ k, K k ⊆ U := fun k y hy => by
    by_contra hyU
    have hle := hy.2 y hyU; rw [dist_self] at hle
    exact absurd hle (not_le.mpr (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
  refine ⟨K, ?_, ?_, hKU, ?_⟩
  · intro i j hij y hy
    refine ⟨Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hij) hy.1, fun z hz => ?_⟩
    exact (one_div_le_one_div_of_le (by positivity) (by gcongr)).trans (hy.2 z hz)
  · intro k
    have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin m) |
        ∀ z ∈ Uᶜ, 1 / ((k : ℝ) + 1) ≤ dist y z} := by
      rw [show {y : EuclideanSpace ℝ (Fin m) | ∀ z ∈ Uᶜ, 1 / ((k : ℝ) + 1) ≤ dist y z} =
          ⋂ z ∈ Uᶜ, {y | 1 / ((k : ℝ) + 1) ≤ dist y z} by ext y; simp]
      exact isClosed_biInter fun z _ =>
        isClosed_Ici.preimage (continuous_id.dist continuous_const)
    exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) k).inter_right hclosed
  · ext y; simp only [mem_iUnion]
    refine ⟨fun ⟨k, hk⟩ => hKU k hk, fun hyU => ?_⟩
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hU y hyU
    obtain ⟨N₁, hN₁⟩ := exists_nat_ge ‖y‖
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / r)
    let k : ℕ := max N₁ N₂
    refine ⟨k, Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]; exact hN₁.trans (Nat.cast_le.mpr (le_max_left _ _))), fun z hz => ?_⟩
    have hz_nb : z ∉ Metric.ball y r := fun h => hz (hr_ball h)
    rw [Metric.mem_ball, not_lt, dist_comm] at hz_nb
    have hk_gt : 1 / r < (k : ℝ) + 1 := by
      have hk2 : (N₂ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_max_right N₁ N₂); linarith
    have hinv_le : 1 / ((k : ℝ) + 1) ≤ r := by
      simpa [one_div_one_div] using one_div_le_one_div_of_le (one_div_pos.mpr hr_pos) hk_gt.le
    exact hinv_le.trans hz_nb

private lemma measurePreserving_planarJoin_prod {m : ℕ} {s : Set ℝ} (hs : MeasurableSet s)
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : MeasurableSet U) :
    MeasurePreserving (planarJoinMeasEquiv m)
      ((volume.restrict s).prod (volume.restrict U))
      (volume.restrict {x : EuclideanSpace ℝ (Fin (m + 1)) | x 0 ∈ s ∧ planarTail x ∈ U}) := by
  let S : Set (EuclideanSpace ℝ (Fin (m + 1))) := {x | x 0 ∈ s ∧ planarTail x ∈ U}
  have hS_meas : MeasurableSet S :=
    (hs.preimage (PiLp.continuous_apply 2 (fun _ => ℝ) 0).measurable).inter
      (hU.preimage continuous_planarTail.measurable)
  have hpre : (planarJoinMeasEquiv m) ⁻¹' S = s ×ˢ U := by ext q; simp [S, planarJoinMeasEquiv]
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← hpre]
  exact (measurePreserving_planarJoin m).restrict_preimage hS_meas

private lemma tendsto_integral_mul_cutoff_eq {m : ℕ}
    {I : Set ℝ} (hI : MeasurableSet I) {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U)
    {K : ℕ → Set (EuclideanSpace ℝ (Fin m))} (hK_mono : Monotone K) (hK_union : (⋃ k, K k) = U)
    {χ : ℕ → EuclideanSpace ℝ (Fin m) → ℝ}
    (hχ_cd : ∀ k, ContDiff ℝ ∞ (χ k)) (hχ_range : ∀ k, range (χ k) ⊆ Icc 0 1)
    (hχ_one : ∀ k, ∀ y ∈ K k, ∀ᶠ z in 𝓝 y, χ k z = 1)
    {f : ℝ → ℝ} (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bnd : ∀ t, |f t| ≤ M)
    {g : ℝ × EuclideanSpace ℝ (Fin m) → ℝ}
    (hg_int : Integrable g ((volume.restrict I).prod (volume.restrict U))) :
    Tendsto (fun k => ∫ q, f q.1 * χ k q.2 * g q ∂((volume.restrict I).prod (volume.restrict U)))
      atTop (𝓝 (∫ t in I, f t * ∫ y in U, g (t, y))) := by
  let μProd : Measure (ℝ × EuclideanSpace ℝ (Fin m)) :=
    (volume.restrict I).prod (volume.restrict U)
  have hχ_bound : ∀ k y, |χ k y| ≤ 1 := fun k y => by
    have hm := hχ_range k (mem_range_self y); rw [abs_of_nonneg hm.1]; exact hm.2
  have hint_lim : Integrable (fun q => f q.1 * g q) μProd := by
    refine Integrable.mono' ((hg_int.norm).const_mul M)
      ((hf_meas.comp measurable_fst).aestronglyMeasurable.mul hg_int.aestronglyMeasurable)
      (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hf_bnd q.1) (abs_nonneg _)
  have hfub : (∫ q, f q.1 * g q ∂μProd) = ∫ t in I, f t * ∫ y in U, g (t, y) := by
    rw [integral_prod _ hint_lim]
    exact setIntegral_congr_fun hI fun t _ => integral_const_mul (f t) _
  rw [← hfub]
  refine tendsto_integral_of_dominated_convergence (fun q => M * ‖g q‖) (fun k =>
      ((hf_meas.comp measurable_fst).mul ((hχ_cd k).continuous.measurable.comp
        measurable_snd)).aestronglyMeasurable.mul hg_int.aestronglyMeasurable)
    ((hg_int.norm).const_mul _) (fun k => Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul (hf_bnd q.1) (hχ_bound k q.2) (abs_nonneg _) hM).trans_eq (mul_one _))
        (abs_nonneg _)) ?_
  have hU_ae : ∀ᵐ q ∂μProd, q.2 ∈ U := by
    dsimp only [μProd]; rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    filter_upwards [ae_restrict_mem (hI.prod hU.measurableSet)] with q hq; exact hq.2
  filter_upwards [hU_ae] with q hqU
  obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp (hK_union.symm ▸ hqU)
  have hχ_tend : Tendsto (fun k => χ k q.2) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨k₀, fun k hk =>
      (hχ_one k q.2 (hK_mono hk hk₀)).self_of_nhds.symm⟩)
  simpa using (tendsto_const_nhds.mul hχ_tend).mul tendsto_const_nhds

private lemma lineDeriv_zero_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x v : E) : lineDeriv ℝ (0 : E → ℝ) x v = 0 := by
  change lineDeriv ℝ (fun _ : E => (0 : ℝ)) x v = 0
  rw [(differentiableAt_const (0 : ℝ)).lineDeriv_eq_fderiv]; simp

private theorem hasWeakLineDerivOn_planarAverage {m : ℕ} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] {L : ℝ}
    {D U : Set (EuclideanSpace ℝ (Fin m))} (hD : IsOpen D) (hU : IsOpen U)
    {a' c' : ℝ}
    (hSC_Ω : {x : EuclideanSpace ℝ (Fin (m + 1)) | x 0 ∈ Ioo a' c' ∧ planarTail x ∈ U} ⊆
      (planarDomain L D hD : Set _))
    (u₁ : W1p (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))) (planarDomain L D hD)
      (ENNReal.ofReal p)) :
    let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
    let valJoin : ℝ × EuclideanSpace ℝ (Fin m) → ℝ := fun q => W1p.value u₁ (planarJoin q.1 q.2)
    let grad0Join : ℝ × EuclideanSpace ℝ (Fin m) → ℝ :=
      fun q => ⟪W1p.gradient u₁ (planarJoin q.1 q.2), e₀⟫_ℝ
    let ū : ℝ → ℝ := fun t => (volume U).toReal⁻¹ * ∫ y in U, valJoin (t, y)
    let ū' : ℝ → ℝ := fun t => (volume U).toReal⁻¹ * ∫ y in U, grad0Join (t, y)
    Integrable valJoin ((volume.restrict (Ioo a' c')).prod (volume.restrict U)) →
    Integrable grad0Join ((volume.restrict (Ioo a' c')).prod (volume.restrict U)) →
    HasWeakLineDerivOn volume ⟨Ioo a' c', isOpen_Ioo⟩ ū ū' 1 := by
  intro e₀ valJoin grad0Join ū ū' hval_int_SC hgrad0_int_SC
  have hū_int : IntegrableOn ū (Ioo a' c') := (hval_int_SC.integral_prod_left).const_mul _
  have hū'_int : IntegrableOn ū' (Ioo a' c') := (hgrad0_int_SC.integral_prod_left).const_mul _
  rw [hasWeakLineDerivOn_iff hū_int.locallyIntegrableOn hū'_int.locallyIntegrableOn]
  intro η hη_cd hη_cpt hη_supp
  obtain ⟨K, hK_mono, hK_cpt, hK_sub, hK_union⟩ := planar_compact_exhaustion hU
  choose χ hχ_cd hχ_range hχ_one hχ_cpt hχ_supp using
    fun k => (hK_cpt k).exists_contDiff_cutoff_eventuallyEq_one hU (hK_sub k)
  let SC : Set (EuclideanSpace ℝ (Fin (m + 1))) := {x | x 0 ∈ Ioo a' c' ∧ planarTail x ∈ U}
  have hSC_meas : MeasurableSet SC :=
    (measurableSet_Ioo.preimage (PiLp.continuous_apply 2 (fun _ => ℝ) 0).measurable).inter
      (hU.measurableSet.preimage continuous_planarTail.measurable)
  have hmp_SC :=
    measurePreserving_planarJoin_prod measurableSet_Ioo hU.measurableSet (s := Ioo a' c')
  let φ : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun k x => η (x 0) * χ k (planarTail x)
  have hφ_cd : ∀ k, ContDiff ℝ ∞ (φ k) := fun k =>
    (hη_cd.comp (planarHeadCLM (m := m)).contDiff).mul ((hχ_cd k).comp planarTailCLM.contDiff)
  have hCk_cpt : ∀ k, IsCompact ((fun q : ℝ × EuclideanSpace ℝ (Fin m) => planarJoin q.1 q.2) ''
      (tsupport η ×ˢ tsupport (χ k))) :=
    fun k => (hη_cpt.prod (hχ_cpt k)).image continuous_planarJoin
  have hsupp_sub : ∀ k, Function.support (φ k) ⊆
      (fun q : ℝ × EuclideanSpace ℝ (Fin m) => planarJoin q.1 q.2) ''
        (tsupport η ×ˢ tsupport (χ k)) := fun k x hx => ⟨(x 0, planarTail x),
    ⟨subset_tsupport η (left_ne_zero_of_mul hx), subset_tsupport (χ k) (right_ne_zero_of_mul hx)⟩,
    planarJoin_planarTail x⟩
  have hφ_supp : ∀ k, tsupport (φ k) ⊆ SC := fun k =>
    (closure_minimal (hsupp_sub k) (hCk_cpt k).isClosed).trans fun _ ⟨⟨_, _⟩, ⟨ht, hy⟩, hq⟩ =>
      hq ▸ ⟨hη_supp ht, hχ_supp k hy⟩
  have hφ_cpt : ∀ k, HasCompactSupport (φ k) :=
    fun k => HasCompactSupport.of_support_subset_isCompact (hCk_cpt k) (hsupp_sub k)
  have hφ_line : ∀ k x, lineDeriv ℝ (φ k) x e₀ = deriv η (x 0) * χ k (planarTail x) := by
    intro k x
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (m + 1)) => η (y 0))
        ((deriv η (x 0)) • planarHeadCLM) x :=
      ((hη_cd.differentiable (by simp) (x 0)).hasDerivAt).comp_hasFDerivAt x
        planarHeadCLM.hasFDerivAt
    have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (m + 1)) => χ k (planarTail y))
        ((fderiv ℝ (χ k) (planarTail x)).comp planarTailCLM) x :=
      ((hχ_cd k).differentiable (by simp) (planarTail x)).hasFDerivAt.comp x
        planarTailCLM.hasFDerivAt
    have hmul : HasFDerivAt (φ k) _ x := h1.mul h2
    rw [hmul.differentiableAt.lineDeriv_eq_fderiv, hmul.fderiv]
    have he₀_head : (planarHeadCLM (m := m)) e₀ = 1 := by change e₀ 0 = 1; simp [e₀]
    have he₀_tail : planarTailCLM e₀ = 0 := by ext j; change planarTail e₀ j = 0; simp [e₀]
    simp [he₀_head, he₀_tail, mul_comm]
  have hibp : ∀ k,
      (∫ q, deriv η q.1 * χ k q.2 * valJoin q
        ∂((volume.restrict (Ioo a' c')).prod (volume.restrict U))) =
      - ∫ q, η q.1 * χ k q.2 * grad0Join q
        ∂((volume.restrict (Ioo a' c')).prod (volume.restrict U)) := by
    intro k
    let Φ : 𝓓(planarDomain L D hD, ℝ) := ⟨φ k, hφ_cd k, hφ_cpt k, (hφ_supp k).trans hSC_Ω⟩
    have hweak := ((W1p.hasWeakFDerivOn u₁).hasWeakLineDerivOn
      e₀).integral_lineDeriv_smul_eq_neg_integral_smul Φ
    have hL_eq : (∫ x, lineDeriv ℝ (Φ : _ → ℝ) x e₀ • W1p.value u₁ x) =
        ∫ x in SC, (deriv η (x 0) * χ k (planarTail x)) * W1p.value u₁ x := by
      have hzero : ∀ x ∉ SC, lineDeriv ℝ (Φ : _ → ℝ) x e₀ • W1p.value u₁ x = 0 := fun x hx => by
        have hev : (φ k) =ᶠ[𝓝 x] 0 :=
          notMem_tsupport_iff_eventuallyEq.mp fun h => hx (hφ_supp k h)
        change lineDeriv ℝ (φ k) x e₀ * W1p.value u₁ x = 0
        rw [hev.lineDeriv_eq, lineDeriv_zero_apply, zero_mul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
      exact setIntegral_congr_fun hSC_meas fun x _ => by
        change lineDeriv ℝ (φ k) x e₀ * W1p.value u₁ x = _; rw [hφ_line k x]
    have hR_eq : (∫ x, (Φ : _ → ℝ) x • innerSL ℝ (W1p.gradient u₁ x) e₀) =
        ∫ x in SC, (η (x 0) * χ k (planarTail x)) * ⟪W1p.gradient u₁ x, e₀⟫_ℝ := by
      have hzero : ∀ x ∉ SC,
          (Φ : _ → ℝ) x • innerSL ℝ (W1p.gradient u₁ x) e₀ = 0 := fun x hx => by
        change φ k x * ⟪W1p.gradient u₁ x, e₀⟫_ℝ = 0
        rw [image_eq_zero_of_notMem_tsupport fun h => hx (hφ_supp k h), zero_mul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
      exact setIntegral_congr_fun hSC_meas fun x _ => by
        simp [Φ, φ, innerSL_apply_apply, real_inner_comm]
    have hL_prod : (∫ q, deriv η q.1 * χ k q.2 * valJoin q
          ∂((volume.restrict (Ioo a' c')).prod (volume.restrict U))) =
        ∫ x in SC, (deriv η (x 0) * χ k (planarTail x)) * W1p.value u₁ x := by
      simpa only [planarJoinMeasEquiv_apply, valJoin, planarJoin_apply_zero,
        planarTail_planarJoin] using hmp_SC.integral_comp'
        (fun x => (deriv η (x 0) * χ k (planarTail x)) * W1p.value u₁ x)
    have hR_prod : (∫ q, η q.1 * χ k q.2 * grad0Join q
          ∂((volume.restrict (Ioo a' c')).prod (volume.restrict U))) =
        ∫ x in SC, (η (x 0) * χ k (planarTail x)) * ⟪W1p.gradient u₁ x, e₀⟫_ℝ := by
      simpa only [planarJoinMeasEquiv_apply, grad0Join, planarJoin_apply_zero,
        planarTail_planarJoin] using hmp_SC.integral_comp'
        (fun x => (η (x 0) * χ k (planarTail x)) * ⟪W1p.gradient u₁ x, e₀⟫_ℝ)
    rw [hL_prod, hR_prod, ← hL_eq, ← hR_eq, hweak]
  obtain ⟨C₀, hC₀⟩ := hη_cd.continuous.norm.bddAbove_range_of_hasCompactSupport hη_cpt.norm
  obtain ⟨C₁, hC₁⟩ := (hη_cd.continuous_deriv (by simp)).norm.bddAbove_range_of_hasCompactSupport
    hη_cpt.deriv.norm
  have hlim_L := tendsto_integral_mul_cutoff_eq measurableSet_Ioo hU hK_mono hK_union hχ_cd
    hχ_range hχ_one (measurable_deriv η) (le_max_left 0 C₁)
    (fun t => (by simpa [Real.norm_eq_abs] using hC₁ ⟨t, rfl⟩ : |deriv η t| ≤ C₁).trans
      (le_max_right _ _)) hval_int_SC
  have hlim_R := (tendsto_integral_mul_cutoff_eq measurableSet_Ioo hU hK_mono hK_union hχ_cd
    hχ_range hχ_one hη_cd.continuous.measurable (le_max_left 0 C₀)
    (fun t => (by simpa [Real.norm_eq_abs] using hC₀ ⟨t, rfl⟩ : |η t| ≤ C₀).trans
      (le_max_right _ _)) hgrad0_int_SC).neg
  have hscaled := congrArg ((volume U).toReal⁻¹ * ·)
    (tendsto_nhds_unique (hlim_L.congr hibp) hlim_R)
  have hscaled_L : (volume U).toReal⁻¹ * ∫ t in Ioo a' c', deriv η t * ∫ y in U, valJoin (t, y) =
      ∫ t in Ioo a' c', deriv η t * ū t := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ => by dsimp only [ū]; ring
  have hscaled_R : (volume U).toReal⁻¹ * - ∫ t in Ioo a' c', η t * ∫ y in U, grad0Join (t, y) =
      - ∫ t in Ioo a' c', η t * ū' t := by
    rw [mul_neg, ← integral_const_mul]; congr 1
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ => by dsimp only [ū']; ring
  rw [hscaled_L, hscaled_R] at hscaled
  have hzero_L : ∀ t ∉ Ioo a' c', lineDeriv ℝ η t 1 • ū t = 0 := fun t ht => by
    have hev : η =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h => ht (hη_supp h)
    change lineDeriv ℝ η t 1 * ū t = 0; rw [hev.lineDeriv_eq, lineDeriv_zero_apply, zero_mul]
  have hzero_R : ∀ t ∉ Ioo a' c', η t • ū' t = 0 := fun t ht => by
    change η t * ū' t = 0; rw [image_eq_zero_of_notMem_tsupport fun h => ht (hη_supp h), zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_L,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_R]
  have hline_deriv : ∀ t, lineDeriv ℝ η t 1 • ū t = deriv η t * ū t := fun t => by
    change lineDeriv ℝ η t 1 * ū t = deriv η t * ū t
    rw [(hη_cd.differentiable (by simp) t).lineDeriv_eq_fderiv, fderiv_apply_one_eq_deriv]
  simp_rw [hline_deriv, show ∀ t, η t • ū' t = η t * ū' t from fun _ => rfl]
  exact hscaled

private theorem planar_transverse_lower_bound {m : ℕ} {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {L : ℝ}
    {D U : Set (EuclideanSpace ℝ (Fin m))} (hD : IsOpen D) (hD_bnd : Bornology.IsBounded D)
    (hU : IsOpen U) (hU_ne : U.Nonempty) (hUD : U ⊆ D)
    {E F : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {a₀ a b c : ℝ} (ha₀L : -L ≤ a₀) (ha₀a : a₀ < a) (hab : a < b) (hbc : b < c) (hcL : c ≤ L)
    (hE_sub : {x : EuclideanSpace ℝ (Fin (m + 1)) | x 0 ∈ Ioo a₀ a ∧ planarTail x ∈ U} ⊆ E)
    (hF_sub : {x : EuclideanSpace ℝ (Fin (m + 1)) | x 0 ∈ Ioo b c ∧ planarTail x ∈ U} ⊆ F) :
    volume U * ENNReal.ofReal ((b - a) ^ (1 - p)) ≤
      relativeCapacity p (planarDomain L D hD) E F := by
  have hp_pos : 0 < p := by linarith
  have hU_bnd : Bornology.IsBounded U := hD_bnd.subset hUD
  have hU_pos : 0 < volume U := hU.measure_pos volume hU_ne
  have hU_top : volume U < ⊤ := hU_bnd.measure_lt_top
  have hU_real_pos : 0 < (volume U).toReal := ENNReal.toReal_pos hU_pos.ne' hU_top.ne
  have hfin_Ω : IsFiniteMeasure
      (volume.restrict (planarDomain L D hD : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (isBounded_planarDomain L hD hD_bnd).measure_lt_top⟩
  let a' : ℝ := (a₀ + a) / 2
  let c' : ℝ := (b + c) / 2
  have ⟨ha₀a', ha'a⟩ : a₀ < a' ∧ a' < a := ⟨by dsimp [a']; linarith, by dsimp [a']; linarith⟩
  have ⟨hbc', hc'c⟩ : b < c' ∧ c' < c := ⟨by dsimp [c']; linarith, by dsimp [c']; linarith⟩
  have hIoo_sub : Ioo a' c' ⊆ Ioo (-L) L :=
    Ioo_subset_Ioo (lt_of_le_of_lt ha₀L ha₀a').le (lt_of_lt_of_le hc'c hcL).le
  let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := norm_single_zero_one
  rw [relativeCapacity_def]
  refine le_sInf ?_; rintro cap ⟨u, hu, rfl⟩
  let u₁ := truncateUnit p u
  have hu₁_en : dirichletEnergy p u₁ ≤ dirichletEnergy p u := dirichletEnergy_truncateUnit_le p u
  rcases hu with ⟨ut, hut_qc, ⟨NE, hNE_cap, hNE⟩, ⟨NF, hNF_cap, hNF⟩⟩
  have hNE_vol : volume NE = 0 := volume_eq_zero_of_sobolevCapacity_eq_zero hNE_cap
  have hNF_vol : volume NF = 0 := volume_eq_zero_of_sobolevCapacity_eq_zero hNF_cap
  let SE : Set (EuclideanSpace ℝ (Fin (m + 1))) := {x | x 0 ∈ Ioo a₀ a ∧ planarTail x ∈ U}
  let SF : Set (EuclideanSpace ℝ (Fin (m + 1))) := {x | x 0 ∈ Ioo b c ∧ planarTail x ∈ U}
  let SC : Set (EuclideanSpace ℝ (Fin (m + 1))) := {x | x 0 ∈ Ioo a' c' ∧ planarTail x ∈ U}
  let Sab : Set (EuclideanSpace ℝ (Fin (m + 1))) := {x | x 0 ∈ Ioo a b ∧ planarTail x ∈ U}
  have hmeas_box : ∀ {s : Set ℝ}, MeasurableSet s →
      MeasurableSet {x : EuclideanSpace ℝ (Fin (m + 1)) | x 0 ∈ s ∧ planarTail x ∈ U} := fun hs =>
    (hs.preimage (PiLp.continuous_apply 2 (fun _ => ℝ) 0).measurable).inter
      (hU.measurableSet.preimage continuous_planarTail.measurable)
  have hSE_Ω : SE ⊆ (planarDomain L D hD : Set _) := fun _ hx =>
    ⟨⟨lt_of_le_of_lt ha₀L hx.1.1, hx.1.2.trans (hab.trans (hbc.trans_le hcL))⟩, hUD hx.2⟩
  have hSF_Ω : SF ⊆ (planarDomain L D hD : Set _) := fun _ hx =>
    ⟨⟨(ha₀L.trans_lt ha₀a).trans (hab.trans hx.1.1), hx.1.2.trans_le hcL⟩, hUD hx.2⟩
  have hSC_Ω : SC ⊆ (planarDomain L D hD : Set _) := fun _ hx => ⟨hIoo_sub hx.1, hUD hx.2⟩
  have hSab_Ω : Sab ⊆ (planarDomain L D hD : Set _) := fun _ hx =>
    ⟨hIoo_sub ⟨ha'a.trans hx.1.1, hx.1.2.trans hbc'⟩, hUD hx.2⟩
  have hnull_ae : ∀ {S N : Set (EuclideanSpace ℝ (Fin (m + 1)))},
      volume N = 0 → ∀ᵐ x ∂volume.restrict S, x ∉ N := fun {S N} hN => by
    rw [ae_iff]
    simpa using nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le S N).trans_eq hN)
  have hu₁_SE : ∀ᵐ x ∂volume.restrict SE, W1p.value u₁ x = 0 := by
    filter_upwards [ae_restrict_mem (hmeas_box measurableSet_Ioo),
      ae_restrict_of_ae_restrict_of_subset hSE_Ω (value_truncateUnit_ae p u),
      ae_restrict_of_ae_restrict_of_subset hSE_Ω hut_qc.1, hnull_ae hNE_vol] with x hx_mem hx1
      hx2 hxN
    rw [hx1, hx2, max_eq_left (hNE x ⟨hE_sub hx_mem, hxN⟩), min_eq_right zero_le_one]
  have hu₁_SF : ∀ᵐ x ∂volume.restrict SF, W1p.value u₁ x = 1 := by
    filter_upwards [ae_restrict_mem (hmeas_box measurableSet_Ioo),
      ae_restrict_of_ae_restrict_of_subset hSF_Ω (value_truncateUnit_ae p u),
      ae_restrict_of_ae_restrict_of_subset hSF_Ω hut_qc.1, hnull_ae hNF_vol] with x hx_mem hx1
      hx2 hxN
    have hut_ge : 1 ≤ ut x := hNF x ⟨hF_sub hx_mem, hxN⟩
    rw [hx1, hx2, max_eq_right (zero_le_one.trans hut_ge), min_eq_left hut_ge]
  have hmp_box : ∀ {s : Set ℝ}, MeasurableSet s → MeasurePreserving (planarJoinMeasEquiv m)
      ((volume.restrict s).prod (volume.restrict U))
      (volume.restrict {x : EuclideanSpace ℝ (Fin (m + 1)) | x 0 ∈ s ∧ planarTail x ∈ U}) :=
    fun hs => measurePreserving_planarJoin_prod hs hU.measurableSet
  have hval_int_Ω : Integrable (W1p.value u₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
      (volume.restrict (planarDomain L D hD : Set _)) :=
    (Lp.memLp (W1p.value u₁)).integrable Fact.out
  have hgrad_int_Ω : Integrable (W1p.gradient u₁ :
      EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
      (volume.restrict (planarDomain L D hD : Set _)) :=
    (Lp.memLp (W1p.gradient u₁)).integrable Fact.out
  have hgrad_rpow_int_Ω : Integrable (fun x => ‖W1p.gradient u₁ x‖ ^ p)
      (volume.restrict (planarDomain L D hD : Set _)) := by
    have hmem := (Lp.memLp (W1p.gradient u₁)).integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hp_pos.le] using hmem
  let valJoin : ℝ × EuclideanSpace ℝ (Fin m) → ℝ := fun q => W1p.value u₁ (planarJoin q.1 q.2)
  let grad0Join : ℝ × EuclideanSpace ℝ (Fin m) → ℝ :=
    fun q => ⟪W1p.gradient u₁ (planarJoin q.1 q.2), e₀⟫_ℝ
  let gradNormPowJoin : ℝ × EuclideanSpace ℝ (Fin m) → ℝ :=
    fun q => ‖W1p.gradient u₁ (planarJoin q.1 q.2)‖ ^ p
  have hval_int_SC :
      Integrable valJoin ((volume.restrict (Ioo a' c')).prod (volume.restrict U)) :=
    (hmp_box measurableSet_Ioo).integrable_comp_of_integrable
      (hval_int_Ω.mono_measure (Measure.restrict_mono hSC_Ω le_rfl))
  have hgrad_int_SC : Integrable (fun q => W1p.gradient u₁ (planarJoin q.1 q.2))
      ((volume.restrict (Ioo a' c')).prod (volume.restrict U)) :=
    (hmp_box measurableSet_Ioo).integrable_comp_of_integrable
      (hgrad_int_Ω.mono_measure (Measure.restrict_mono hSC_Ω le_rfl))
  have hgrad0_int_SC : Integrable grad0Join
      ((volume.restrict (Ioo a' c')).prod (volume.restrict U)) := by
    simpa [grad0Join, innerSL_apply_apply, real_inner_comm] using
      (innerSL ℝ e₀).integrable_comp hgrad_int_SC
  have hgradPow_int_Sab : Integrable gradNormPowJoin
      ((volume.restrict (Ioo a b)).prod (volume.restrict U)) :=
    (hmp_box measurableSet_Ioo).integrable_comp_of_integrable
      (hgrad_rpow_int_Ω.mono_measure (Measure.restrict_mono hSab_Ω le_rfl))
  have hgrad0_int_Sab :
      Integrable grad0Join ((volume.restrict (Ioo a b)).prod (volume.restrict U)) :=
    hgrad0_int_SC.mono_measure
      (Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo ha'a.le hbc'.le) le_rfl) le_rfl)
  let ū : ℝ → ℝ := fun t => (volume U).toReal⁻¹ * ∫ y in U, valJoin (t, y)
  let ū' : ℝ → ℝ := fun t => (volume U).toReal⁻¹ * ∫ y in U, grad0Join (t, y)
  have hū'_int : IntegrableOn ū' (Ioo a' c') := (hgrad0_int_SC.integral_prod_left).const_mul _
  have hū_zero : ū =ᵐ[volume.restrict (Ioo a' a)] 0 := by
    have hae_sub : valJoin =ᵐ[(volume.restrict (Ioo a' a)).prod (volume.restrict U)] 0 :=
      ae_mono (Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo ha₀a'.le le_rfl) le_rfl)
        le_rfl) ((hmp_box measurableSet_Ioo).quasiMeasurePreserving.ae_eq_comp hu₁_SE)
    filter_upwards [Measure.ae_ae_of_ae_prod hae_sub] with t ht
    change (volume U).toReal⁻¹ * ∫ y in U, valJoin (t, y) = 0
    rw [integral_eq_zero_of_ae ht, mul_zero]
  have hū_one : ū =ᵐ[volume.restrict (Ioo b c')] 1 := by
    have hae_sub : valJoin =ᵐ[(volume.restrict (Ioo b c')).prod (volume.restrict U)] 1 :=
      ae_mono (Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl hc'c.le) le_rfl)
        le_rfl) ((hmp_box measurableSet_Ioo).quasiMeasurePreserving.ae_eq_comp hu₁_SF)
    filter_upwards [Measure.ae_ae_of_ae_prod hae_sub] with t ht
    simp only [Pi.one_apply] at ht
    change (volume U).toReal⁻¹ * ∫ y in U, valJoin (t, y) = 1
    rw [integral_congr_ae ht, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
      inv_mul_cancel₀ hU_real_pos.ne']
  have hū_weak : HasWeakLineDerivOn volume ⟨Ioo a' c', isOpen_Ioo⟩ ū ū' 1 :=
    hasWeakLineDerivOn_planarAverage hD hU hSC_Ω u₁ hval_int_SC hgrad0_int_SC
  obtain ⟨v, hv_cont, huv⟩ := hū_weak.exists_continuousOn_ae_eq hū'_int
  have hv_zero : EqOn v 0 (Ioo a' a) :=
    Measure.eqOn_open_of_ae_eq (EventuallyEq.trans (EventuallyEq.symm
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl (hab.trans hbc').le) huv))
      hū_zero) isOpen_Ioo
      (hv_cont.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (hab.trans hbc').le)))
      continuousOn_const
  have hv_one : EqOn v 1 (Ioo b c') :=
    Measure.eqOn_open_of_ae_eq (EventuallyEq.trans (EventuallyEq.symm
        (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo (ha'a.trans hab).le le_rfl) huv))
      hū_one) isOpen_Ioo
      (hv_cont.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left (ha'a.trans hab).le)))
      continuousOn_const
  have hva : v a = 0 :=
    hv_zero.of_subset_closure (hv_cont.mono (Icc_subset_Icc_right (hab.trans hbc').le))
      continuousOn_const Ioo_subset_Icc_self (closure_Ioo ha'a.ne).ge (right_mem_Icc.mpr ha'a.le)
  have hvb : v b = 1 :=
    hv_one.of_subset_closure (hv_cont.mono (Icc_subset_Icc_left (ha'a.trans hab).le))
      continuousOn_const Ioo_subset_Icc_self (closure_Ioo hbc'.ne).ge (left_mem_Icc.mpr hbc'.le)
  have hIoo_ab_sub : Ioo a b ⊆ Ioo a' c' := Ioo_subset_Ioo ha'a.le hbc'.le
  have hv_cont_ab : ContinuousOn v (Icc a b) := hv_cont.mono (Icc_subset_Icc ha'a.le hbc'.le)
  have hv_weak_ab : HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ v ū' 1 :=
    (hū_weak.congr_ae huv).mono hIoo_ab_sub
  have hv_w11 : IsW11On a b v := by
    rw [isW11On_def]; exact ⟨hv_cont_ab, ū', hū'_int.mono_set hIoo_ab_sub, hv_weak_ab⟩
  have hv_deriv_ae : deriv v =ᵐ[volume.restrict (Ioo a b)] ū' := by
    have hae :=
      hv_weak_ab.ae_hasDerivAt (hv_cont_ab.mono Ioo_subset_Icc_self) EventuallyEq.rfl hab.le
    change ∀ᵐ t ∂volume.restrict (Ioo a b), deriv v t = ū' t
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae] with t ht ht_mem
    exact (ht (uIoc_of_le hab.le ▸ Ioo_subset_Ioc_self ht_mem)).deriv
  let μU : Measure (EuclideanSpace ℝ (Fin m)) := (volume U)⁻¹ • volume.restrict U
  have hμU_prob : IsProbabilityMeasure μU := ⟨by
    dsimp only [μU]; rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel hU_pos.ne' hU_top.ne]⟩
  have hU_inv_top : (volume U)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hU_pos.ne'
  have hgrad0_le : ∀ q, |grad0Join q| ≤ ‖W1p.gradient u₁ (planarJoin q.1 q.2)‖ := fun q =>
    (abs_real_inner_le_norm _ _).trans_eq (by rw [he₀_norm, mul_one])
  have hjensen : ∀ᵐ t ∂volume.restrict (Ioo a b),
      |ū' t| ^ p ≤ (volume U).toReal⁻¹ * ∫ y in U, gradNormPowJoin (t, y) := by
    filter_upwards [Integrable.prod_right_ae hgrad0_int_Sab,
      Integrable.prod_right_ae hgradPow_int_Sab] with t ht0 htPow
    have ht0_μU : Integrable (fun y => grad0Join (t, y)) μU := ht0.smul_measure hU_inv_top
    have htPow_μU : Integrable (fun y => gradNormPowJoin (t, y)) μU :=
      htPow.smul_measure hU_inv_top
    have htAbsPow_μU : Integrable (fun y => |grad0Join (t, y)| ^ p) μU := by
      refine Integrable.mono' htPow_μU
        (ht0_μU.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (abs_nonneg _) (hgrad0_le (t, y)) hp_pos.le
    have hmap_le := (convexOn_abs_rpow hp.le).map_integral_le
      (continuous_abs.rpow_const fun _ => Or.inr hp_pos.le).continuousOn isClosed_univ
      (Eventually.of_forall fun _ => mem_univ _) ht0_μU htAbsPow_μU
    rw [show (∫ y, grad0Join (t, y) ∂μU) = ū' t by
      dsimp only [μU, ū']; rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]] at hmap_le
    refine hmap_le.trans ((integral_mono htAbsPow_μU htPow_μU fun y =>
      Real.rpow_le_rpow (abs_nonneg _) (hgrad0_le (t, y)) hp_pos.le).trans_eq ?_)
    dsimp only [μU]; rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]
  have hrhs_int_ab :
      IntegrableOn (fun t => (volume U).toReal⁻¹ * ∫ y in U, gradNormPowJoin (t, y)) (Ioo a b) :=
    (hgradPow_int_Sab.integral_prod_left).const_mul _
  have hū'_pow_int : IntegrableOn (fun t => |ū' t| ^ p) (Ioo a b) := by
    refine Integrable.mono' hrhs_int_ab
      ((hū'_int.mono_set hIoo_ab_sub).aestronglyMeasurable.norm.aemeasurable.pow_const
        p).aestronglyMeasurable ?_
    filter_upwards [hjensen] with t ht
    rwa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have hv_pow_int_ab : IntegrableOn (fun t => |deriv v t| ^ p) (Ioo a b) :=
    hū'_pow_int.congr_fun_ae (by filter_upwards [hv_deriv_ae] with t ht; rw [ht.symm])
  have hint_ab_le : (∫ t in Ioo a b, |deriv v t| ^ p) ≤
      (volume U).toReal⁻¹ * ∫ t in Ioo a b, ∫ y in U, gradNormPowJoin (t, y) := by
    rw [integral_congr_ae (by filter_upwards [hv_deriv_ae] with t ht; rw [ht]),
      ← integral_const_mul]
    exact integral_mono_ae hū'_pow_int hrhs_int_ab hjensen
  have hprod_le_Ω : (volume U).toReal * ∫ t in Ioo a b, |deriv v t| ^ p ≤
      ∫ x in (planarDomain L D hD : Set _), ‖W1p.gradient u₁ x‖ ^ p := by
    calc (volume U).toReal * ∫ t in Ioo a b, |deriv v t| ^ p
        ≤ (volume U).toReal * ((volume U).toReal⁻¹ * ∫ t in Ioo a b, ∫ y in U,
            gradNormPowJoin (t, y)) := mul_le_mul_of_nonneg_left hint_ab_le hU_real_pos.le
      _ = ∫ x in Sab, ‖W1p.gradient u₁ x‖ ^ p := by
          rw [← mul_assoc, mul_inv_cancel₀ hU_real_pos.ne', one_mul,
            ← integral_prod gradNormPowJoin hgradPow_int_Sab]
          exact (hmp_box measurableSet_Ioo).integral_comp' (fun x => ‖W1p.gradient u₁ x‖ ^ p)
      _ ≤ ∫ x in (planarDomain L D hD : Set _), ‖W1p.gradient u₁ x‖ ^ p :=
          setIntegral_mono_set hgrad_rpow_int_Ω
            (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)
            (ae_subset.mpr (measure_mono_null (fun _ hx => False.elim (hx.2 (hSab_Ω hx.1)))
              (measure_empty (μ := volume))))
  let ΩU : Set (EuclideanSpace ℝ (Fin (m + 1))) := (planarDomain L U hU : Set _)
  have hred_v_eq := reducedEnergy_planarDomain_intervalIntegral
    p L hU (ha₀L.trans ha₀a.le) hab.le (hbc.le.trans hcL) hv_pow_int_ab
  have hcap_le_en : volume U * ENNReal.ofReal ((b - a) ^ (1 - p)) ≤
      reducedEnergy p ΩU planarPhase v a b := by
    rw [← reducedCapacity_planarDomain hp L hU hU_bnd hU_ne (ha₀L.trans ha₀a.le) hab
      (hbc.le.trans hcL), reducedCapacity_def]
    exact sInf_le ⟨v, hv_w11, hva, hvb,
      hred_v_eq ▸ ENNReal.mul_lt_top hU_top ENNReal.ofReal_lt_top, rfl⟩
  have hen_le_dir : reducedEnergy p ΩU planarPhase v a b ≤ dirichletEnergy p u₁ := by
    rw [hred_v_eq, intervalIntegral.integral_of_le hab.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, ← ENNReal.ofReal_toReal hU_top.ne,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, dirichletEnergy_def,
      ← ofReal_integral_eq_lintegral_ofReal hgrad_rpow_int_Ω
        (Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
    exact ENNReal.ofReal_le_ofReal hprod_le_Ω
  exact hcap_le_en.trans (hen_le_dir.trans hu₁_en)

/-- **Upper bound in the planar model**
(`prop:exactitud-modelo-plano`, `50_ejemplos.tex:309-315`). -/
theorem relativeCapacity_planarPlates_le {m : ℕ} {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {L : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin m))} (hD : IsOpen D) (hD_bnd : Bornology.IsBounded D)
    {a b c : ℝ} (ha : -L ≤ a) (hab : a < b) (hb : b ≤ L) :
    relativeCapacity p (planarDomain L D hD) (planarLowerPlate L D a)
        (planarUpperPlate L D b c) ≤
      volume D * ENNReal.ofReal ((b - a) ^ (1 - p)) := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hΩ_bnd := isBounded_planarDomain L hD hD_bnd
  let K : ℝ≥0 := ⟨(b - a)⁻¹, inv_nonneg.mpr hba_pos.le⟩
  have hv_lip : LipschitzOnWith K (linearProfile a b) (Icc a b) := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro s _ t _
    change |(s - a) / (b - a) - (t - a) / (b - a)| ≤ (b - a)⁻¹ * |s - t|
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hba_pos, div_eq_inv_mul]
  have hva : linearProfile a b a = 0 := by simp [linearProfile_def]
  have hvb : linearProfile a b b = 1 := by simp [linearProfile_def, div_self hba_pos.ne']
  have hθ_lip : LipschitzOnWith 1 (planarPhase (m := m))
      (closure (planarDomain L D hD : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
    lipschitzWith_planarPhase.lipschitzOnWith
  obtain ⟨u, hu_val, _⟩ :=
    mem_w1p_comp_phase_and_gradient_ae (p := p) hΩ_bnd hθ_lip hab hv_lip hva hvb
  let ut : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun x => truncatedProfile a b (linearProfile a b) (planarPhase x)
  have hut_qc : IsQuasiContinuousRep p u ut :=
    isQuasiContinuousRep_of_continuousOn hp.le u
      ((lipschitzWith_truncatedProfile hab hv_lip hva hvb).continuous.comp
        lipschitzWith_planarPhase.continuous).continuousOn hu_val
  have hE_qe : QuasiEverywhereOn p (planarLowerPlate L D a) (fun x => ut x ≤ 0) :=
    ⟨∅, sobolevCapacity_empty hp.le, fun _ hx =>
      (truncatedProfile_of_le _ (by simpa [planarPhase_apply] using hx.1.2.2)).le⟩
  have hF_qe : QuasiEverywhereOn p (planarUpperPlate L D b c) (fun x => 1 ≤ ut x) :=
    ⟨∅, sobolevCapacity_empty hp.le, fun _ hx =>
      (truncatedProfile_of_ge hab _ (by simpa [planarPhase_apply] using hx.1.2.2.1)).ge⟩
  have hu_adm : u ∈ AdmissibleCondenserClass p (planarDomain L D hD)
      (planarLowerPlate L D a) (planarUpperPlate L D b c) := ⟨ut, hut_qc, hE_qe, hF_qe⟩
  have hdir_eq :=
    dirichletEnergy_comp_phase_eq_reducedEnergy hp hθ_lip hab hv_lip hva hvb u hu_val
  have hderiv : ∀ t : ℝ, |deriv (linearProfile a b) t| ^ p = (b - a)⁻¹ ^ p := fun t => by
    have hd : HasDerivAt (linearProfile a b) (1 / (b - a)) t :=
      funext (linearProfile_def a b) ▸ ((hasDerivAt_id' t).sub_const a).div_const (b - a)
    rw [show deriv (linearProfile a b) t = (b - a)⁻¹ by simpa [one_div] using hd.deriv,
      abs_of_pos (inv_pos.mpr hba_pos)]
  have hlin_int : IntegrableOn (fun t => |deriv (linearProfile a b) t| ^ p) (Ioo a b) := by
    simp_rw [hderiv]
    exact integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  have hred_eq :
      reducedEnergy p (planarDomain L D hD : Set (EuclideanSpace ℝ (Fin (m + 1))))
          planarPhase (linearProfile a b) a b =
        volume D * ENNReal.ofReal ((b - a) ^ (1 - p)) := by
    rw [reducedEnergy_planarDomain_intervalIntegral p L hD ha hab.le hb hlin_int]
    simp_rw [hderiv, intervalIntegral.integral_const, smul_eq_mul]
    congr 2
    calc (b - a) * (b - a)⁻¹ ^ p
        = (b - a) ^ (1 : ℝ) * (b - a) ^ (-p) := by
          rw [Real.rpow_one, Real.inv_rpow hba_pos.le, Real.rpow_neg hba_pos.le]
      _ = (b - a) ^ (1 - p) := by rw [← Real.rpow_add hba_pos]; ring_nf
  have hle : relativeCapacity p (planarDomain L D hD) (planarLowerPlate L D a)
      (planarUpperPlate L D b c) ≤ dirichletEnergy p u := by
    rw [relativeCapacity_def]; exact sInf_le ⟨u, hu_adm, rfl⟩
  exact hle.trans_eq (hdir_eq.trans hred_eq)

/-- **Lower bound in the planar model**
(`prop:exactitud-modelo-plano`, `50_ejemplos.tex:317-412`). -/
theorem relativeCapacity_planarPlates_ge {m : ℕ} {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {L : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin m))} (hD : IsOpen D)
    (hD_bnd : Bornology.IsBounded D) (hD_ne : D.Nonempty)
    {a b c : ℝ} (ha : -L < a) (hab : a < b) (hbc : b < c) (hc : c < L) :
    volume D * ENNReal.ofReal ((b - a) ^ (1 - p)) ≤
      relativeCapacity p (planarDomain L D hD) (planarLowerPlate L D a)
        (planarUpperPlate L D b c) :=
  planar_transverse_lower_bound hp hD hD_bnd hD hD_ne Subset.rfl le_rfl ha hab hbc hc.le
    (fun _ hx => ⟨⟨hx.1.1, hx.1.2.trans (hab.trans (hbc.trans hc))⟩, hx.2, hx.1.2.le⟩)
    (fun _ hx => ⟨⟨ha.trans (hab.trans hx.1.1), hx.1.2.trans hc⟩, hx.2, hx.1.1.le, hx.1.2.le⟩)

/-- **Exactness in the planar model** (`\label{prop:exactitud-modelo-plano}`,
`50_ejemplos.tex:296-420`): for $1 < p$, $-L < a < b < c < L$, and bounded nonempty open
$D \subset \mathbb{R}^m$,
$\mathrm{Cap}_{p,\Omega}(E, F) = \mathcal{H}^m(D)\,(b - a)^{1 - p} =
\mathrm{cap}_{p,\theta}(a, b)$. -/
theorem relativeCapacity_planarPlates_eq {m : ℕ} {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {L : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin m))} (hD : IsOpen D)
    (hD_bnd : Bornology.IsBounded D) (hD_ne : D.Nonempty)
    {a b c : ℝ} (ha : -L < a) (hab : a < b) (hbc : b < c) (hc : c < L) :
    relativeCapacity p (planarDomain L D hD) (planarLowerPlate L D a)
        (planarUpperPlate L D b c) =
      volume D * ENNReal.ofReal ((b - a) ^ (1 - p)) ∧
    relativeCapacity p (planarDomain L D hD) (planarLowerPlate L D a)
        (planarUpperPlate L D b c) =
      reducedCapacity p (planarDomain L D hD : Set (EuclideanSpace ℝ (Fin (m + 1))))
        planarPhase a b := by
  have heq : relativeCapacity p (planarDomain L D hD) (planarLowerPlate L D a)
      (planarUpperPlate L D b c) = volume D * ENNReal.ofReal ((b - a) ^ (1 - p)) :=
    le_antisymm (relativeCapacity_planarPlates_le hp hD hD_bnd ha.le hab (hbc.le.trans hc.le))
      (relativeCapacity_planarPlates_ge hp hD hD_bnd hD_ne ha hab hbc hc)
  refine ⟨heq, ?_⟩
  rw [heq, reducedCapacity_planarDomain hp L hD hD_bnd hD_ne ha.le hab (hbc.le.trans hc.le)]

/-- **Upper bound for compact interior planar plates** (`50_ejemplos.tex`, sharp repair). -/
theorem relativeCapacity_planarCompactPlates_le {m : ℕ} {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {L : ℝ}
    {D K : Set (EuclideanSpace ℝ (Fin m))} (hD : IsOpen D) (hD_bnd : Bornology.IsBounded D)
    {a₀ a b c : ℝ} (ha : -L ≤ a) (hab : a < b) (hb : b ≤ L) :
    relativeCapacity p (planarDomain L D hD) (planarCompactLowerPlate L D K a₀ a)
        (planarCompactUpperPlate L D K b c) ≤
      volume D * ENNReal.ofReal ((b - a) ^ (1 - p)) := by
  have hle : relativeCapacity p (planarDomain L D hD) (planarCompactLowerPlate L D K a₀ a)
      (planarCompactUpperPlate L D K b c) ≤
      relativeCapacity p (planarDomain L D hD) (planarLowerPlate L D a)
        (planarUpperPlate L D b c) := by
    rw [relativeCapacity_def, relativeCapacity_def]
    refine sInf_le_sInf ?_
    rintro cap ⟨u, ⟨ut, hut_qc, ⟨NE, hNE_cap, hNE⟩, ⟨NF, hNF_cap, hNF⟩⟩, rfl⟩
    exact ⟨u, ⟨ut, hut_qc,
      ⟨NE, hNE_cap, fun x hx => hNE x ⟨⟨hx.1.1, hx.1.2.1, hx.1.2.2.2.1⟩, hx.2⟩⟩,
      ⟨NF, hNF_cap, fun x hx => hNF x ⟨⟨hx.1.1, hx.1.2.1, hx.1.2.2.1, hx.1.2.2.2.1⟩, hx.2⟩⟩⟩,
      rfl⟩
  exact hle.trans (relativeCapacity_planarPlates_le hp hD hD_bnd ha hab hb)

/-- **Lower bound for compact interior planar plates** (`50_ejemplos.tex`, sharp repair):
if open $U \subseteq K \subseteq D$ is nonempty and $-L < a_0 < a < b < c < L$, then
$\mathcal{H}^m(U)\,(b - a)^{1 - p} \le \mathrm{Cap}_{p,\Omega}(E_{K,a_0,a}, F_{K,b,c})$. -/
theorem relativeCapacity_planarCompactPlates_ge {m : ℕ} {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {L : ℝ}
    {D U K : Set (EuclideanSpace ℝ (Fin m))} (hD : IsOpen D) (hD_bnd : Bornology.IsBounded D)
    (hU : IsOpen U) (hU_ne : U.Nonempty) (hUK : U ⊆ K) (hKD : K ⊆ D)
    {a₀ a b c : ℝ} (ha₀ : -L < a₀) (ha₀a : a₀ < a) (hab : a < b) (hbc : b < c) (hc : c < L) :
    volume U * ENNReal.ofReal ((b - a) ^ (1 - p)) ≤
      relativeCapacity p (planarDomain L D hD) (planarCompactLowerPlate L D K a₀ a)
        (planarCompactUpperPlate L D K b c) :=
  planar_transverse_lower_bound hp hD hD_bnd hU hU_ne (hUK.trans hKD) ha₀.le ha₀a hab hbc hc.le
    (fun _ hx => ⟨⟨ha₀.trans hx.1.1, hx.1.2.trans (hab.trans (hbc.trans hc))⟩,
      hKD (hUK hx.2), hx.1.1.le, hx.1.2.le, hUK hx.2⟩)
    (fun _ hx => ⟨⟨ha₀.trans (ha₀a.trans (hab.trans hx.1.1)), hx.1.2.trans hc⟩,
      hKD (hUK hx.2), hx.1.1.le, hx.1.2.le, hUK hx.2⟩)

end PlanarExactness

end Papers.arxiv_2604_11448
