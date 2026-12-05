module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Broms, Anna-Karin Tornberg, and Alex H.
   Barnett, "Preconditioning for near-contacts in large 2D Stokes flows: a locally compressed
   method of fundamental solutions", arXiv:2606.11273v1, https://arxiv.org/abs/2606.11273v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2606_11273.MobilityPeanut

import Mathlib.Basic.Real.Pointwise

/-!
# Error Metrics and Concrete Two-Disk Mobility MFS Witness

This module formalizes the Section 6 boundary-residual and rigid-body velocity error metrics of
`arXiv:2606.11273v1` together with a concrete non-degenerate two-disk MFS mobility witness
certifying Gram invertibility, rigid-body projection identities, zero projected force and torque,
nonzero completion force and torque via exact 2D Stokes Gauss's law, `IsMobilityOneBody`,
recompleted MFS injectivity and exact rank-3 RBM range equivalence, collocation identity
equivalence, and exterior homogeneous Stokes PDE satisfaction (under standard Lean axioms).

## Main declarations

All declarations live in `Papers.arxiv_2606_11273`:

* `pointwiseResidual`, `bodyMaxResidual`, `bodyMaxBoundaryNorm`, `relBoundaryResidual`,
  `bodyBoundarySpeed`, `absRigidVelError`, `relRigidVelError`: Section 6 boundary residual and
  rigid-body velocity error metrics with nonnegativity, zero-error, unit-circle speed, triangle
  inequality, and scaling invariance properties.
* `twoDiskMfsCenters`, `twoDiskMfsSourceRadius`, `twoDiskMfsSources`, `twoDiskMfsNodes`,
  `recompletedMfsMatrix_coarse_mulVec_injective`, `twoDiskMobilityMfsWitness`: concrete
  non-degenerate two-disk MFS witness on unit disks centered at $(0, 0)$ and $(3, 0)$ with
  `proxyCircleRadius`-derived interior sources and $M_c = 3$ boundary nodes.

## Source correspondence

* `\label{residual_x}`, `\label{rel_vel_err}` (Section 6):
  `pointwiseResidual`, `bodyMaxResidual`, `bodyMaxBoundaryNorm`, `relBoundaryResidual`,
  `bodyBoundarySpeed`, `absRigidVelError`, `relRigidVelError`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_11273

open Matrix Set TauCeti.PDE
open scoped Pointwise

/-! ### Section 6: Boundary residual and rigid-body velocity error metrics -/

section Metrics

/-- Pointwise Euclidean boundary velocity residual $\epsilon_{\mathrm{res}}(x) =
\|u(x) - g(x)\|_2$ (`\eqref{residual_x}`). -/
def pointwiseResidual
    (u g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖u x - g x‖

/-- Definitional unfolding of `pointwiseResidual`. -/
theorem pointwiseResidual_def
    (u g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    pointwiseResidual u g x = ‖u x - g x‖ := rfl

@[simp, grind =]
theorem pointwiseResidual_self (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : pointwiseResidual u u x = 0 := by
  simp [pointwiseResidual_def]

/-- Nonnegativity of `pointwiseResidual`. -/
theorem pointwiseResidual_nonneg
    (u g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ pointwiseResidual u g x :=
  norm_nonneg _

/-- Positive homogeneity of `pointwiseResidual` under scalar scaling. -/
theorem pointwiseResidual_smul (a : ℝ)
    (u g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    pointwiseResidual (a • u) (a • g) x = |a| * pointwiseResidual u g x := by
  rw [pointwiseResidual_def, pointwiseResidual_def, Pi.smul_apply, Pi.smul_apply, ← smul_sub,
    norm_smul, Real.norm_eq_abs]

/-- Maximum boundary residual on body boundary $B$: $\sup_{x \in B} \|u(x) - g(x)\|_2$. -/
def bodyMaxResidual
    (u g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (B : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  sSup (pointwiseResidual u g '' B)

/-- Maximum boundary data norm on body boundary $B$: $\sup_{x \in B} \|g(x)\|_2$. -/
def bodyMaxBoundaryNorm
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (B : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  sSup ((fun x ↦ ‖g x‖) '' B)

/-- Global relative boundary residual (`\eqref{residual}`):
$\epsilon_{\mathrm{res}}^{\max} = \max_{i} \sup_{x \in B_i} \|u(x) - g^{(i)}(x)\|_2 /
\max_{i} \sup_{x \in B_i} \|g^{(i)}(x)\|_2$. -/
def relBoundaryResidual {P : ℕ}
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (g : Fin P → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (B : Fin P → Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  sSup (Set.range fun i : Fin P ↦ bodyMaxResidual u (g i) (B i)) /
    sSup (Set.range fun i : Fin P ↦ bodyMaxBoundaryNorm (g i) (B i))

/-- Nonnegativity of `bodyMaxResidual`. -/
theorem bodyMaxResidual_nonneg
    (u g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (B : Set (EuclideanSpace ℝ (Fin 2))) : 0 ≤ bodyMaxResidual u g B := by
  refine Real.sSup_nonneg ?_
  rintro y ⟨x, _, rfl⟩
  exact pointwiseResidual_nonneg u g x

/-- Nonnegativity of `bodyMaxBoundaryNorm`. -/
theorem bodyMaxBoundaryNorm_nonneg
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (B : Set (EuclideanSpace ℝ (Fin 2))) : 0 ≤ bodyMaxBoundaryNorm g B := by
  refine Real.sSup_nonneg ?_
  rintro y ⟨x, _, rfl⟩
  exact norm_nonneg _

/-- Nonnegativity of `relBoundaryResidual`. -/
theorem relBoundaryResidual_nonneg {P : ℕ}
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (g : Fin P → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (B : Fin P → Set (EuclideanSpace ℝ (Fin 2))) :
    0 ≤ relBoundaryResidual u g B :=
  div_nonneg
    (Real.sSup_nonneg <| Set.forall_mem_range.mpr fun i ↦ bodyMaxResidual_nonneg u (g i) (B i))
    (Real.sSup_nonneg <| Set.forall_mem_range.mpr fun i ↦ bodyMaxBoundaryNorm_nonneg (g i) (B i))

/-- Vanishing of `relBoundaryResidual` whenever `u` agrees with `g i` on every boundary `B i`. -/
theorem relBoundaryResidual_eq_zero_of_eqOn {P : ℕ}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {g : Fin P → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {B : Fin P → Set (EuclideanSpace ℝ (Fin 2))}
    (h : ∀ i : Fin P, Set.EqOn u (g i) (B i)) :
    relBoundaryResidual u g B = 0 := by
  have hres : ∀ i : Fin P, bodyMaxResidual u (g i) (B i) = 0 := fun i ↦ by
    refine le_antisymm (Real.sSup_le ?_ le_rfl) (bodyMaxResidual_nonneg u (g i) (B i))
    rintro y ⟨x, hx, rfl⟩
    rw [pointwiseResidual_def, h i hx, sub_self, norm_zero]
  have hnum : sSup (Set.range fun i : Fin P ↦ bodyMaxResidual u (g i) (B i)) = 0 := by
    refine le_antisymm (Real.sSup_le ?_ le_rfl) ?_
    · rintro y ⟨i, rfl⟩; simp [hres i]
    · exact Real.sSup_nonneg (Set.forall_mem_range.mpr fun i ↦ bodyMaxResidual_nonneg u (g i) (B i))
  rw [relBoundaryResidual, hnum, zero_div]

/-- Pointwise boundary residual bound on a compact boundary `B` where `u - g` is continuous. -/
theorem pointwiseResidual_le_bodyMaxResidual
    {u g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hB : IsCompact B)
    (hcont : ContinuousOn (fun x ↦ u x - g x) B) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ B) :
    pointwiseResidual u g x ≤ bodyMaxResidual u g B :=
  le_csSup (hB.image_of_continuousOn hcont.norm).bddAbove ⟨x, hx, rfl⟩

private lemma sSup_image_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (s : Set ℝ) :
    sSup ((fun x ↦ c * x) '' s) = c * sSup s := by
  have himg : (fun x ↦ c * x) '' s = c • s := by
    ext y; simp [Set.mem_smul_set, smul_eq_mul, eq_comm]
  rw [himg, Real.sSup_smul_of_nonneg hc s, smul_eq_mul]

private lemma bodyMaxResidual_smul (a : ℝ)
    (u g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (B : Set (EuclideanSpace ℝ (Fin 2))) :
    bodyMaxResidual (a • u) (a • g) B = |a| * bodyMaxResidual u g B := by
  have himg : pointwiseResidual (a • u) (a • g) '' B =
      (fun x ↦ |a| * x) '' (pointwiseResidual u g '' B) := by
    ext z
    simp only [Set.mem_image]
    exact ⟨fun ⟨x, hx, hz⟩ ↦ ⟨pointwiseResidual u g x, ⟨x, hx, rfl⟩,
        by rw [← hz, pointwiseResidual_smul]⟩,
      fun ⟨w, ⟨x, hx, hw⟩, hz⟩ ↦ ⟨x, hx, by rw [← hz, ← hw, pointwiseResidual_smul]⟩⟩
  rw [bodyMaxResidual, bodyMaxResidual, himg, sSup_image_mul_of_nonneg (abs_nonneg a)]

private lemma bodyMaxBoundaryNorm_smul (a : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (B : Set (EuclideanSpace ℝ (Fin 2))) :
    bodyMaxBoundaryNorm (a • g) B = |a| * bodyMaxBoundaryNorm g B := by
  have himg : (fun x ↦ ‖(a • g) x‖) '' B =
      (fun x ↦ |a| * x) '' ((fun x ↦ ‖g x‖) '' B) := by
    ext z
    simp only [Set.mem_image]
    exact ⟨fun ⟨x, hx, hz⟩ ↦ ⟨‖g x‖, ⟨x, hx, rfl⟩,
        by rw [← hz, Pi.smul_apply, norm_smul, Real.norm_eq_abs]⟩,
      fun ⟨w, ⟨x, hx, hw⟩, hz⟩ ↦ ⟨x, hx,
        by rw [← hz, ← hw, Pi.smul_apply, norm_smul, Real.norm_eq_abs]⟩⟩
  rw [bodyMaxBoundaryNorm, bodyMaxBoundaryNorm, himg, sSup_image_mul_of_nonneg (abs_nonneg a)]

/-- Scaling invariance of `relBoundaryResidual` under any nonzero scalar `a ≠ 0`. -/
theorem relBoundaryResidual_smul {P : ℕ} {a : ℝ} (ha : a ≠ 0)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (g : Fin P → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (B : Fin P → Set (EuclideanSpace ℝ (Fin 2))) :
    relBoundaryResidual (a • u) (fun i ↦ a • g i) B = relBoundaryResidual u g B := by
  have hnum : (Set.range fun i : Fin P ↦ bodyMaxResidual (a • u) (a • g i) (B i)) =
      (fun x ↦ |a| * x) '' (Set.range fun i : Fin P ↦ bodyMaxResidual u (g i) (B i)) := by
    ext y
    simp only [Set.mem_range, Set.mem_image]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨bodyMaxResidual u (g i) (B i), ⟨i, rfl⟩,
        by rw [← hi, bodyMaxResidual_smul]⟩,
      fun ⟨w, ⟨i, hi⟩, hy⟩ ↦ ⟨i, by rw [← hy, ← hi, bodyMaxResidual_smul]⟩⟩
  have hden : (Set.range fun i : Fin P ↦ bodyMaxBoundaryNorm (a • g i) (B i)) =
      (fun x ↦ |a| * x) '' (Set.range fun i : Fin P ↦ bodyMaxBoundaryNorm (g i) (B i)) := by
    ext y
    simp only [Set.mem_range, Set.mem_image]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨bodyMaxBoundaryNorm (g i) (B i), ⟨i, rfl⟩,
        by rw [← hi, bodyMaxBoundaryNorm_smul]⟩,
      fun ⟨w, ⟨i, hi⟩, hy⟩ ↦ ⟨i, by rw [← hy, ← hi, bodyMaxBoundaryNorm_smul]⟩⟩
  rw [relBoundaryResidual, relBoundaryResidual, hnum, hden,
    sSup_image_mul_of_nonneg (abs_nonneg a), sSup_image_mul_of_nonneg (abs_nonneg a),
    mul_div_mul_left _ _ (abs_ne_zero.mpr ha)]

/-- Overall particle boundary speed $s^{(i)} = \|v^{(i)}\|_2 + |\omega^{(i)}|$ (`\eqref{speed}`).
-/
def bodyBoundarySpeed (v : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) : ℝ :=
  ‖v‖ + |ω|

/-- Definitional unfolding of `bodyBoundarySpeed`. -/
theorem bodyBoundarySpeed_def (v : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    bodyBoundarySpeed v ω = ‖v‖ + |ω| := rfl

/-- Nonnegativity of `bodyBoundarySpeed`. -/
theorem bodyBoundarySpeed_nonneg (v : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    0 ≤ bodyBoundarySpeed v ω :=
  add_nonneg (norm_nonneg _) (abs_nonneg _)

@[simp, grind =]
theorem bodyBoundarySpeed_eq_zero_iff {v : EuclideanSpace ℝ (Fin 2)} {ω : ℝ} :
    bodyBoundarySpeed v ω = 0 ↔ v = 0 ∧ ω = 0 := by
  rw [bodyBoundarySpeed_def]
  constructor
  · intro h
    have hv : ‖v‖ = 0 := by linarith [norm_nonneg v, abs_nonneg ω]
    have hω : |ω| = 0 := by linarith [norm_nonneg v, abs_nonneg ω]
    exact ⟨norm_eq_zero.mp hv, abs_eq_zero.mp hω⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Scaling law for `bodyBoundarySpeed`. -/
theorem bodyBoundarySpeed_smul (a : ℝ) (v : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) :
    bodyBoundarySpeed (a • v) (a * ω) = |a| * bodyBoundarySpeed v ω := by
  rw [bodyBoundarySpeed_def, bodyBoundarySpeed_def, norm_smul, Real.norm_eq_abs, abs_mul, mul_add]

/-- On the unit circle $\|x - c\| = 1$, the Euclidean norm of `rigidBodyBoundaryVel v c ω x` is
bounded above by `bodyBoundarySpeed v ω`. -/
theorem norm_rigidBodyBoundaryVel_le_bodyBoundarySpeed_of_sphere
    (v c : EuclideanSpace ℝ (Fin 2)) (ω : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.sphere c 1) :
    ‖rigidBodyBoundaryVel v c ω x‖ ≤ bodyBoundarySpeed v ω := by
  rw [Metric.mem_sphere, dist_eq_norm] at hx
  rw [rigidBodyBoundaryVel_def, bodyBoundarySpeed_def]
  calc ‖v + ω • planarPerp (x - c)‖
      ≤ ‖v‖ + ‖ω • planarPerp (x - c)‖ := norm_add_le _ _
    _ = ‖v‖ + |ω| * ‖x - c‖ := by rw [norm_smul, Real.norm_eq_abs, norm_planarPerp]
    _ = ‖v‖ + |ω| := by rw [hx, mul_one]

/-- Absolute rigid-body velocity error $e^{(i)} = \|v^{(i)} - v_{\mathrm{ref}}^{(i)}\|_2 +
|\omega^{(i)} - \omega_{\mathrm{ref}}^{(i)}|$ (`main.tex:2699`). -/
def absRigidVelError (v v_ref : EuclideanSpace ℝ (Fin 2)) (ω ω_ref : ℝ) : ℝ :=
  ‖v - v_ref‖ + |ω - ω_ref|

/-- Definitional unfolding of `absRigidVelError`. -/
theorem absRigidVelError_def (v v_ref : EuclideanSpace ℝ (Fin 2)) (ω ω_ref : ℝ) :
    absRigidVelError v v_ref ω ω_ref = ‖v - v_ref‖ + |ω - ω_ref| := rfl

/-- Nonnegativity of `absRigidVelError`. -/
theorem absRigidVelError_nonneg (v v_ref : EuclideanSpace ℝ (Fin 2)) (ω ω_ref : ℝ) :
    0 ≤ absRigidVelError v v_ref ω ω_ref :=
  add_nonneg (norm_nonneg _) (abs_nonneg _)

@[simp, grind =]
theorem absRigidVelError_eq_zero_iff {v v_ref : EuclideanSpace ℝ (Fin 2)} {ω ω_ref : ℝ} :
    absRigidVelError v v_ref ω ω_ref = 0 ↔ v = v_ref ∧ ω = ω_ref := by
  rw [absRigidVelError_def]
  constructor
  · intro h
    have hv : ‖v - v_ref‖ = 0 := by linarith [norm_nonneg (v - v_ref), abs_nonneg (ω - ω_ref)]
    have hω : |ω - ω_ref| = 0 := by linarith [norm_nonneg (v - v_ref), abs_nonneg (ω - ω_ref)]
    exact ⟨sub_eq_zero.mp (norm_eq_zero.mp hv), sub_eq_zero.mp (abs_eq_zero.mp hω)⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Triangle inequality for `absRigidVelError`. -/
theorem absRigidVelError_triangle (v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 2)) (ω₁ ω₂ ω₃ : ℝ) :
    absRigidVelError v₁ v₃ ω₁ ω₃ ≤
      absRigidVelError v₁ v₂ ω₁ ω₂ + absRigidVelError v₂ v₃ ω₂ ω₃ := by
  rw [absRigidVelError_def, absRigidVelError_def, absRigidVelError_def]
  linarith [norm_sub_le_norm_sub_add_norm_sub v₁ v₂ v₃, abs_sub_le ω₁ ω₂ ω₃]

/-- Relative rigid-body velocity error $E^{(i)} = e^{(i)} / \max_{j} s_{\mathrm{ref}}^{(j)}$
(`\eqref{rel_vel_err}`). -/
def relRigidVelError {P : ℕ} (v v_ref : Fin P → EuclideanSpace ℝ (Fin 2))
    (ω ω_ref : Fin P → ℝ) (i : Fin P) : ℝ :=
  absRigidVelError (v i) (v_ref i) (ω i) (ω_ref i) /
    sSup (Set.range fun j : Fin P ↦ bodyBoundarySpeed (v_ref j) (ω_ref j))

/-- Nonnegativity of `relRigidVelError`. -/
theorem relRigidVelError_nonneg {P : ℕ} (v v_ref : Fin P → EuclideanSpace ℝ (Fin 2))
    (ω ω_ref : Fin P → ℝ) (i : Fin P) : 0 ≤ relRigidVelError v v_ref ω ω_ref i :=
  div_nonneg (absRigidVelError_nonneg _ _ _ _)
    (Real.sSup_nonneg <| Set.forall_mem_range.mpr fun _ ↦ bodyBoundarySpeed_nonneg _ _)

/-- Zero relative error when `(v i, ω i) = (v_ref i, ω_ref i)`. -/
theorem relRigidVelError_eq_zero_of_eq {P : ℕ} {v v_ref : Fin P → EuclideanSpace ℝ (Fin 2)}
    {ω ω_ref : Fin P → ℝ} {i : Fin P} (hv : v i = v_ref i) (hω : ω i = ω_ref i) :
    relRigidVelError v v_ref ω ω_ref i = 0 := by
  rw [relRigidVelError, absRigidVelError_eq_zero_iff.mpr ⟨hv, hω⟩, zero_div]

/-- Scaling invariance of `relRigidVelError` under any nonzero scalar `a ≠ 0`. -/
theorem relRigidVelError_smul {P : ℕ} {a : ℝ} (ha : a ≠ 0)
    (v v_ref : Fin P → EuclideanSpace ℝ (Fin 2)) (ω ω_ref : Fin P → ℝ) (i : Fin P) :
    relRigidVelError (fun j ↦ a • v j) (fun j ↦ a • v_ref j)
        (fun j ↦ a * ω j) (fun j ↦ a * ω_ref j) i =
      relRigidVelError v v_ref ω ω_ref i := by
  have hnum : absRigidVelError (a • v i) (a • v_ref i) (a * ω i) (a * ω_ref i) =
      |a| * absRigidVelError (v i) (v_ref i) (ω i) (ω_ref i) := by
    rw [absRigidVelError_def, absRigidVelError_def, ← smul_sub, norm_smul, Real.norm_eq_abs,
      ← mul_sub, abs_mul, mul_add]
  have hden : (Set.range fun j : Fin P ↦ bodyBoundarySpeed (a • v_ref j) (a * ω_ref j)) =
      (fun x ↦ |a| * x) '' (Set.range fun j : Fin P ↦ bodyBoundarySpeed (v_ref j) (ω_ref j)) := by
    ext y
    simp only [Set.mem_range, Set.mem_image]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨bodyBoundarySpeed (v_ref j) (ω_ref j), ⟨j, rfl⟩,
        by rw [← hj, bodyBoundarySpeed_smul]⟩,
      fun ⟨w, ⟨j, hj⟩, hy⟩ ↦ ⟨j, by rw [← hy, ← hj, bodyBoundarySpeed_smul]⟩⟩
  rw [relRigidVelError, relRigidVelError, hnum, hden,
    sSup_image_mul_of_nonneg (abs_nonneg a), mul_div_mul_left _ _ (abs_ne_zero.mpr ha)]

end Metrics

/-! ### Concrete non-degenerate two-disk MFS witness -/

section ConcreteMfsWitness

/-- Centers $(0, 0)$ and $(3, 0)$ of two disjoint unit disks (surface gap $\delta = 1$). -/
def twoDiskMfsCenters (i : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun a ↦
    match i.1, a.1 with
    | 1, 0 => 3
    | _, _ => 0

/-- Interior proxy radius $R_c = \mathrm{proxyCircleRadius}(2, e^{-1}) = 1 / 2 \in (0, 1)$. -/
def twoDiskMfsSourceRadius : ℝ :=
  proxyCircleRadius 2 (Real.exp (-1))

/-- `twoDiskMfsSourceRadius` equals $1 / 2$ and lies strictly in $(0, 1)$. -/
theorem twoDiskMfsSourceRadius_eq_and_mem_Ioo :
    twoDiskMfsSourceRadius = 1 / 2 ∧
      (0 < twoDiskMfsSourceRadius ∧ twoDiskMfsSourceRadius < 1) := by
  have heq : twoDiskMfsSourceRadius = 1 / 2 := by
    rw [twoDiskMfsSourceRadius, proxyCircleRadius_def, Real.exp_neg, inv_inv, Real.log_exp]
    norm_num
  have hlog : Real.log ((Real.exp (-1))⁻¹) < (2 : ℕ) := by
    rw [Real.exp_neg, inv_inv, Real.log_exp]
    norm_num
  exact ⟨heq, proxyCircleRadius_mem_Ioo (Real.exp_pos _) (Real.exp_lt_one_iff.mpr (by norm_num))
    hlog⟩

/-- Two distinct interior Stokeslet source points per disk:
$c_i + (\pm \mathrm{twoDiskMfsSourceRadius}, 0)$. -/
def twoDiskMfsSources (i j : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  twoDiskMfsCenters i +
    WithLp.toLp 2 fun a ↦
      match j.1, a.1 with
      | 0, 0 => twoDiskMfsSourceRadius
      | 1, 0 => -twoDiskMfsSourceRadius
      | _, _ => 0

/-- Three distinct coarse boundary collocation nodes per unit disk:
$c_i + (1, 0)$, $c_i + (0, 1)$, and $c_i + (-1, 0)$. -/
def twoDiskMfsNodes (i : Fin 2) (m : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  twoDiskMfsCenters i +
    WithLp.toLp 2 fun a ↦
      match m.1, a.1 with
      | 0, 0 => 1
      | 1, 1 => 1
      | 2, 0 => -1
      | _, _ => 0

private lemma twoDiskMfsSources_bounds (i : Fin 2) :
    twoDiskMfsSources i 0 ≠ twoDiskMfsSources i 1 ∧
      (∀ j : Fin 2, ‖twoDiskMfsSources i j - twoDiskMfsCenters i‖ < 1) ∧
      (∀ {k : Fin 2}, k ≠ i → ∀ j : Fin 2, 1 < ‖twoDiskMfsSources i j - twoDiskMfsCenters k‖) := by
  have hr := twoDiskMfsSourceRadius_eq_and_mem_Ioo.1
  have hne : twoDiskMfsSources i 0 ≠ twoDiskMfsSources i 1 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    fin_cases i <;> simp [twoDiskMfsSources, twoDiskMfsCenters, hr] at h0
    · norm_num at h0
    · norm_num at h0
  have hin : ∀ j : Fin 2, ‖twoDiskMfsSources i j - twoDiskMfsCenters i‖ < 1 := fun j ↦ by
    have hsq : ‖twoDiskMfsSources i j - twoDiskMfsCenters i‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;>
        norm_num [twoDiskMfsSources, twoDiskMfsCenters, hr]
    have hn : ‖twoDiskMfsSources i j - twoDiskMfsCenters i‖ = 1 / 2 :=
      (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    linarith
  have hout : ∀ {k : Fin 2}, k ≠ i → ∀ j : Fin 2,
      1 < ‖twoDiskMfsSources i j - twoDiskMfsCenters k‖ := fun {k} hki j ↦ by
    have hsq : 1 < ‖twoDiskMfsSources i j - twoDiskMfsCenters k‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      fin_cases i <;> fin_cases k
      · exact absurd rfl hki
      · fin_cases j <;> norm_num [twoDiskMfsSources, twoDiskMfsCenters, hr]
      · fin_cases j <;> norm_num [twoDiskMfsSources, twoDiskMfsCenters, hr]
      · exact absurd rfl hki
    nlinarith [norm_nonneg (twoDiskMfsSources i j - twoDiskMfsCenters k)]
  exact ⟨hne, hin, hout⟩

private lemma twoDiskMfsNodes_geom (i : Fin 2) :
    Function.Injective (twoDiskMfsNodes i) ∧
      (∀ m : Fin 3, ‖twoDiskMfsNodes i m - twoDiskMfsCenters i‖ = 1) ∧
      (∀ {k : Fin 2}, k ≠ i → ∀ m : Fin 3,
        1 < ‖twoDiskMfsNodes i m - twoDiskMfsCenters k‖) := by
  have hinj : Function.Injective (twoDiskMfsNodes i) := by
    intro m₁ m₂ hm
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v - twoDiskMfsCenters i) 0) hm
    fin_cases m₁ <;> fin_cases m₂ <;> first
      | rfl
      | (exfalso; norm_num [twoDiskMfsNodes] at h0)
  have hon : ∀ m : Fin 3, ‖twoDiskMfsNodes i m - twoDiskMfsCenters i‖ = 1 := fun m ↦ by
    have hsq : ‖twoDiskMfsNodes i m - twoDiskMfsCenters i‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      fin_cases i <;> fin_cases m <;> norm_num [twoDiskMfsNodes, twoDiskMfsCenters]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hout : ∀ {k : Fin 2}, k ≠ i → ∀ m : Fin 3,
      1 < ‖twoDiskMfsNodes i m - twoDiskMfsCenters k‖ := fun {k} hki m ↦ by
    have hsq : 1 < ‖twoDiskMfsNodes i m - twoDiskMfsCenters k‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      fin_cases i <;> fin_cases k
      · exact absurd rfl hki
      · fin_cases m <;> norm_num [twoDiskMfsNodes, twoDiskMfsCenters]
      · fin_cases m <;> norm_num [twoDiskMfsNodes, twoDiskMfsCenters]
      · exact absurd rfl hki
    nlinarith [norm_nonneg (twoDiskMfsNodes i m - twoDiskMfsCenters k)]
  exact ⟨hinj, hon, hout⟩

private lemma twoDiskMfsNodes_disjoint {k i : Fin 2} (hki : k ≠ i) (m : Fin 3) :
    twoDiskMfsNodes k m ∉ Set.range (twoDiskMfsNodes i) := by
  rintro ⟨m', hm'⟩
  have h1 := (twoDiskMfsNodes_geom i).2.1 m'
  have h2 := (twoDiskMfsNodes_geom k).2.2 hki.symm m
  rw [← hm'] at h2
  linarith

private lemma stokesletMatrix_one_entry_mw (x y : EuclideanSpace ℝ (Fin 2)) (a b : Fin 2) :
    4 * Real.pi * stokesletMatrix 1 x y a b =
      (-Real.log ‖x - y‖) * (if a = b then 1 else 0) +
        ‖x - y‖ ^ (-2 : ℝ) * ((x a - y a) * (x b - y b)) := by
  have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  simp only [stokesletMatrix_def, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, PiLp.sub_apply, mul_one]
  rw [← mul_assoc, mul_inv_cancel₀ hpi, one_mul]

/-- Injectivity of the $6 \times 4$ recompleted one-body MFS matrix `recompletedMfsMatrix` on the
coarse two-disk discretization `(twoDiskMfsNodes i, twoDiskMfsSources i, twoDiskMfsCenters i)`.
-/
theorem recompletedMfsMatrix_coarse_mulVec_injective (i : Fin 2) :
    Function.Injective (recompletedMfsMatrix 1 (twoDiskMfsNodes i) (twoDiskMfsSources i)
      (twoDiskMfsCenters i)).mulVec := by
  have hc0 : twoDiskMfsCenters 0 = 0 := by ext a; fin_cases a <;> rfl
  have hX : twoDiskMfsNodes i = fun m ↦ twoDiskMfsCenters i + twoDiskMfsNodes 0 m := by
    ext m a
    fin_cases i <;> fin_cases m <;> fin_cases a <;>
      simp [twoDiskMfsNodes, twoDiskMfsCenters]
  have hY : twoDiskMfsSources i = fun j ↦ twoDiskMfsCenters i + twoDiskMfsSources 0 j := by
    ext j a
    fin_cases i <;> fin_cases j <;> fin_cases a <;>
      simp [twoDiskMfsSources, twoDiskMfsCenters]
  have hP_eq : mfsBlockMatrix 1 (twoDiskMfsNodes i) (twoDiskMfsSources i) =
      mfsBlockMatrix 1 (twoDiskMfsNodes 0) (twoDiskMfsSources 0) := by
    rw [hX, hY, mfsBlockMatrix_translate]
  have hB_eq : rigidBodyMatrix (twoDiskMfsNodes i) (twoDiskMfsCenters i) =
      rigidBodyMatrix (twoDiskMfsNodes 0) 0 := by
    ext ⟨m, a⟩ k; simp [rigidBodyMatrix_def, hX]
  have hK_eq : rigidBodyMatrix (twoDiskMfsSources i) (twoDiskMfsCenters i) =
      rigidBodyMatrix (twoDiskMfsSources 0) 0 := by
    ext ⟨j, a⟩ k; simp [rigidBodyMatrix_def, hY]
  have hSL_eq : recompletedMfsMatrix 1 (twoDiskMfsNodes i) (twoDiskMfsSources i)
      (twoDiskMfsCenters i) =
      recompletedMfsMatrix 1 (twoDiskMfsNodes 0) (twoDiskMfsSources 0) 0 := by
    rw [recompletedMfsMatrix_def, recompletedMfsMatrix_def, rigidBodyProj_def, rigidBodyProj_def,
      hP_eq, hB_eq, hK_eq]
  rw [hSL_eq]
  set SL := recompletedMfsMatrix 1 (twoDiskMfsNodes 0) (twoDiskMfsSources 0) 0
  set P₀ := mfsBlockMatrix 1 (twoDiskMfsNodes 0) (twoDiskMfsSources 0)
  set B₀ := rigidBodyMatrix (twoDiskMfsNodes 0) 0
  set K₀ := rigidBodyMatrix (twoDiskMfsSources 0) 0
  set L₀ := rigidBodyProj (twoDiskMfsSources 0) 0
  change Function.Injective (Matrix.mulVecLin SL)
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  set vp := (1 - L₀) *ᵥ v
  set w := K₀ᵀ *ᵥ v
  have hEq : P₀ *ᵥ vp + B₀ *ᵥ w = 0 := by
    simpa [SL, P₀, B₀, K₀, L₀, vp, w] using (recompletedMfsMatrix_mulVec 1 _ _ 0 v).symm.trans hv
  have hr := twoDiskMfsSourceRadius_eq_and_mem_Ioo.1
  have hKT : K₀ᵀ *ᵥ vp = 0 :=
    rigidBodyMatrix_transpose_mulVec_one_sub_rigidBodyProj (twoDiskMfsSources 0) 0 v
  rw [rigidBodyMatrix_transpose_mulVec] at hKT
  have hKT0 : vp (0, 0) + vp (1, 0) = 0 := by
    have h0 := congrFun hKT 0
    simpa [Fin.sum_univ_two] using h0
  have hKT1 : vp (0, 1) + vp (1, 1) = 0 := by
    have h1 := congrFun hKT 1
    simpa [Fin.sum_univ_two] using h1
  have hKT2 : (1 / 2 : ℝ) * vp (0, 1) - (1 / 2 : ℝ) * vp (1, 1) = 0 := by
    have h2 := congrFun hKT 2
    simp only [Matrix.cons_val, Pi.zero_apply, Fin.sum_univ_two, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial] at h2
    norm_num [twoDiskMfsSources, twoDiskMfsCenters, hr] at h2
    linarith
  have hvp01 : vp (0, 1) = 0 := by linarith
  have hvp11 : vp (1, 1) = 0 := by linarith
  have hvp10 : vp (1, 0) = -vp (0, 0) := by linarith
  have hBw0 : (B₀ *ᵥ w) (0, 0) = w 0 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    norm_num [B₀, twoDiskMfsNodes, twoDiskMfsCenters]
  have hBw2 : (B₀ *ᵥ w) (2, 0) = w 0 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    norm_num [B₀, twoDiskMfsNodes, twoDiskMfsCenters]
  have hP_diff : (4 * Real.pi) * (P₀ *ᵥ vp) (0, 0) - (4 * Real.pi) * (P₀ *ᵥ vp) (2, 0) = 0 := by
    have hr0 := congrFun hEq (0, 0)
    have hr2 := congrFun hEq (2, 0)
    simp only [Pi.add_apply, Pi.zero_apply, hBw0, hBw2] at hr0 hr2
    have hdiff : (P₀ *ᵥ vp) (0, 0) - (P₀ *ᵥ vp) (2, 0) = 0 := by linarith
    linear_combination (4 * Real.pi) * hdiff
  have hnorm_half : ∀ x y : EuclideanSpace ℝ (Fin 2),
      ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = (1 / 2 : ℝ) ^ 2) → ‖x - y‖ = 1 / 2 := fun x y hsq ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simpa [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using hsq
  have hnorm_th : ∀ x y : EuclideanSpace ℝ (Fin 2),
      ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 = (3 / 2 : ℝ) ^ 2) → ‖x - y‖ = 3 / 2 := fun x y hsq ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simpa [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using hsq
  have hn00 : ‖twoDiskMfsNodes 0 0 - twoDiskMfsSources 0 0‖ = 1 / 2 :=
    hnorm_half _ _ (by norm_num [twoDiskMfsNodes, twoDiskMfsSources, twoDiskMfsCenters, hr])
  have hn01 : ‖twoDiskMfsNodes 0 0 - twoDiskMfsSources 0 1‖ = 3 / 2 :=
    hnorm_th _ _ (by norm_num [twoDiskMfsNodes, twoDiskMfsSources, twoDiskMfsCenters, hr])
  have hn20 : ‖twoDiskMfsNodes 0 2 - twoDiskMfsSources 0 0‖ = 3 / 2 :=
    hnorm_th _ _ (by norm_num [twoDiskMfsNodes, twoDiskMfsSources, twoDiskMfsCenters, hr])
  have hn21 : ‖twoDiskMfsNodes 0 2 - twoDiskMfsSources 0 1‖ = 1 / 2 :=
    hnorm_half _ _ (by norm_num [twoDiskMfsNodes, twoDiskMfsSources, twoDiskMfsCenters, hr])
  have hlog_half : -Real.log (1 / 2 : ℝ) = Real.log 2 := by rw [one_div, Real.log_inv, neg_neg]
  have hpow_half : (1 / 2 : ℝ) ^ (-2 : ℝ) = 4 := by norm_num
  have hpow_th : (3 / 2 : ℝ) ^ (-2 : ℝ) = 4 / 9 := by norm_num
  have hexp : ∀ m : Fin 3, (4 * Real.pi) * (P₀ *ᵥ vp) (m, 0) =
      ∑ n : Fin 2, ∑ b : Fin 2, (4 * Real.pi * stokesletMatrix 1 (twoDiskMfsNodes 0 m)
        (twoDiskMfsSources 0 n) 0 b) * vp (n, b) := fun m ↦ by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [P₀, mfsBlockMatrix_apply]; ring
  rw [hexp 0, hexp 2] at hP_diff
  simp only [Fin.sum_univ_two, stokesletMatrix_one_entry_mw, hn00, hn01, hn20, hn21, hlog_half,
    hpow_half, hpow_th, hvp01, hvp11, mul_zero, add_zero] at hP_diff
  norm_num [twoDiskMfsNodes, twoDiskMfsSources, twoDiskMfsCenters, hr] at hP_diff
  have hmul0 : (2 * (Real.log 2 + Real.log (3 / 2))) * vp (0, 0) = 0 := by
    calc (2 * (Real.log 2 + Real.log (3 / 2))) * vp (0, 0)
        = (Real.log 2 + 1) * vp (0, 0) + (-Real.log (3 / 2) + 1) * vp (1, 0) -
            ((-Real.log (3 / 2) + 1) * vp (0, 0) + (Real.log 2 + 1) * vp (1, 0)) := by
          rw [hvp10]; ring
      _ = 0 := hP_diff
  have hlog_pos : 0 < 2 * (Real.log 2 + Real.log (3 / 2)) :=
    mul_pos (by norm_num) (add_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num)))
  have hvp00 : vp (0, 0) = 0 := (mul_eq_zero.mp hmul0).resolve_left hlog_pos.ne'
  have hvp0 : vp = 0 := by
    ext ⟨n, a⟩; fin_cases n <;> fin_cases a <;> simp [hvp00, hvp01, hvp10, hvp11]
  have hw0 : w = 0 := by
    rw [hvp0, Matrix.mulVec_zero, zero_add] at hEq
    exact mulVec_rigidBodyMatrix_injective 0 ⟨0, 1, (twoDiskMfsNodes_geom 0).1.ne (by decide)⟩
      (hEq.trans (Matrix.mulVec_zero _).symm)
  have hLv : L₀ *ᵥ v = 0 := by
    change rigidBodyProj (twoDiskMfsSources 0) 0 *ᵥ v = 0
    rw [rigidBodyProj_eq_mul_inv 0 ⟨0, 1, (twoDiskMfsSources_bounds 0).1⟩, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      show (rigidBodyMatrix (twoDiskMfsSources 0) 0)ᵀ *ᵥ v = w from rfl, hw0,
      Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hv_split : vp + L₀ *ᵥ v = v := by
    dsimp [vp]; rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
  rw [← hv_split, hvp0, hLv, zero_add]

/-- **Concrete non-degenerate two-disk MFS mobility witness.** On two disjoint unit disks centered
at $(0, 0)$ and $(3, 0)$ with `twoDiskMfsSourceRadius = 1 / 2`, interior sources
`twoDiskMfsSources`, and boundary nodes `twoDiskMfsNodes` ($\mu = 1$, `tol ≤ 0`):
1. Each $3 \times 3$ rigid-body Gram matrix $K_i^T K_i$ is positive-definite and invertible, and
   `rigidBodyProj` equals $K_i (K_i^T K_i)^{-1} K_i^T$;
2. For every $\bar{\lambda}$, the projected Stokeslet field $(I - L_i)\bar{\lambda}$ exerts zero net
   hydrodynamic force and torque on **both** disks $k \in \{0, 1\}$ via exact Stokes Gauss's law;
3. For nonzero prescribed force/torque pairs `ft`, `mfsMobCompletionFlow` delivers exact outward
   traction force $-\mathrm{ft}_{\mathrm{force}}$ and torque $-\mathrm{ft}_{\mathrm{torque}}$ on
   disk $i$ and zero on disk $k \ne i$;
4. Each `mfsMobRbmMat` has exact `rank = 3`, spans
   `LinearMap.range (rigidBodyMatrix ...).mulVecLin`, is nonzero, and satisfies `IsMobilityOneBody`,
   yielding `mobOneBodyPrecMatrix` under `mobilityOneBodyCollocMatrix`;
5. `mfsOneBodyMobOp` and `mfsMobCompletionFlow` solve the homogeneous classical Stokes equations on
   `fluidDomain twoDiskMfsCenters (fun _ ↦ 1)`. -/
theorem twoDiskMobilityMfsWitness {tol : ℝ} (htol : tol ≤ 0) (lamBar : Fin 2 × Fin 2 → ℝ)
    (v : Fin 2 → Fin 3 × Fin 2 → ℝ) :
    let R : Fin 2 → ℝ := fun _ ↦ 1
    let ft : Fin 2 → Fin 3 → ℝ := fun i ↦ if i = 0 then ![1, 0, 1 / 2] else ![0, -1, 1]
    (∀ i : Fin 2,
      ((rigidBodyMatrix (twoDiskMfsSources i) (twoDiskMfsCenters i))ᵀ *
          rigidBodyMatrix (twoDiskMfsSources i) (twoDiskMfsCenters i)).PosDef ∧
        IsUnit ((rigidBodyMatrix (twoDiskMfsSources i) (twoDiskMfsCenters i))ᵀ *
          rigidBodyMatrix (twoDiskMfsSources i) (twoDiskMfsCenters i)) ∧
        rigidBodyProj (twoDiskMfsSources i) (twoDiskMfsCenters i) =
          rigidBodyMatrix (twoDiskMfsSources i) (twoDiskMfsCenters i) *
            ((rigidBodyMatrix (twoDiskMfsSources i) (twoDiskMfsCenters i))ᵀ *
              rigidBodyMatrix (twoDiskMfsSources i) (twoDiskMfsCenters i))⁻¹ *
            (rigidBodyMatrix (twoDiskMfsSources i) (twoDiskMfsCenters i))ᵀ) ∧
    (∀ i k : Fin 2,
      let lamHat := nodalVecEquiv.symm
        ((1 - rigidBodyProj (twoDiskMfsSources i) (twoDiskMfsCenters i)) *ᵥ lamBar)
      diskHydrodynamicForce 1 (stokesletSumVel 1 (twoDiskMfsSources i) lamHat)
          (stokesletSumPress (twoDiskMfsSources i) lamHat) twoDiskMfsCenters R k = 0 ∧
        diskHydrodynamicTorque 1 (stokesletSumVel 1 (twoDiskMfsSources i) lamHat)
          (stokesletSumPress (twoDiskMfsSources i) lamHat) twoDiskMfsCenters R k = 0) ∧
    (∀ i k : Fin 2,
      diskHydrodynamicForce 1 (mfsMobCompletionFlow 1 (twoDiskMfsSources i)
            (twoDiskMfsCenters i) (ft i))
          (mfsMobCompletionPress (twoDiskMfsSources i) (twoDiskMfsCenters i) (ft i))
          twoDiskMfsCenters R k =
        (if k = i then -(WithLp.toLp 2 ![ft i 0, ft i 1]) else 0) ∧
      diskHydrodynamicTorque 1 (mfsMobCompletionFlow 1 (twoDiskMfsSources i)
            (twoDiskMfsCenters i) (ft i))
          (mfsMobCompletionPress (twoDiskMfsSources i) (twoDiskMfsCenters i) (ft i))
          twoDiskMfsCenters R k =
        (if k = i then -(ft i 2) else 0) ∧
      ft i ≠ 0) ∧
    (∀ i : Fin 2,
      (mfsMobRbmMat 1 (twoDiskMfsNodes i) (twoDiskMfsSources i)
          (twoDiskMfsCenters i) tol).rank = 3 ∧
        LinearMap.range (mfsMobRbmMat 1 (twoDiskMfsNodes i) (twoDiskMfsSources i)
            (twoDiskMfsCenters i) tol).mulVecLin =
          LinearMap.range (rigidBodyMatrix (twoDiskMfsNodes i) (twoDiskMfsCenters i)).mulVecLin ∧
        mfsMobRbmMat 1 (twoDiskMfsNodes i) (twoDiskMfsSources i) (twoDiskMfsCenters i) tol ≠ 0) ∧
    IsMobilityOneBody twoDiskMfsNodes
      (fun i ↦ mfsMobRbmMat 1 (twoDiskMfsNodes i) (twoDiskMfsSources i)
        (twoDiskMfsCenters i) tol)
      (fun i ↦ mfsOneBodyMobOp 1 (twoDiskMfsNodes i) (twoDiskMfsSources i)
        (twoDiskMfsCenters i) tol) ∧
    mobilityOneBodyCollocMatrix twoDiskMfsNodes
        (fun i ↦ mfsMobRbmMat 1 (twoDiskMfsNodes i) (twoDiskMfsSources i)
          (twoDiskMfsCenters i) tol)
        (fun i ↦ mfsOneBodyMobOp 1 (twoDiskMfsNodes i) (twoDiskMfsSources i)
          (twoDiskMfsCenters i) tol) =
      mobOneBodyPrecMatrix 1 twoDiskMfsNodes twoDiskMfsSources twoDiskMfsCenters tol ∧
    IsHomogeneousStokesOn (fluidDomain twoDiskMfsCenters R) 1
      (mobilityOneBodyFlow
        (fun i ↦ mfsOneBodyMobOp 1 (twoDiskMfsNodes i) (twoDiskMfsSources i)
          (twoDiskMfsCenters i) tol)
        (fun i ↦ mfsMobCompletionFlow 1 (twoDiskMfsSources i) (twoDiskMfsCenters i)) v ft)
      (fun x ↦
        ∑ i : Fin 2, mfsOneBodyExtPress 1 (twoDiskMfsNodes i) (twoDiskMfsSources i)
          (twoDiskMfsCenters i) tol (v i) x +
        ∑ i : Fin 2, mfsMobCompletionPress (twoDiskMfsSources i) (twoDiskMfsCenters i)
          (ft i) x) := by
  intro R ft
  have hY_ne : ∀ i : Fin 2, ∃ j₁ j₂ : Fin 2, twoDiskMfsSources i j₁ ≠ twoDiskMfsSources i j₂ :=
    fun i ↦ ⟨0, 1, (twoDiskMfsSources_bounds i).1⟩
  have hY_mem : ∀ i j : Fin 2,
      twoDiskMfsSources i j ∈ particleClosureUnion twoDiskMfsCenters R := fun i j ↦ by
    rw [mem_particleClosureUnion]
    exact ⟨i, Metric.mem_closedBall.mpr
      (by rw [dist_eq_norm]; exact (twoDiskMfsSources_bounds i).2.1 j |>.le)⟩
  have hX_mem : ∀ i (m : Fin 3),
      twoDiskMfsNodes i m ∈ particleClosureUnion twoDiskMfsCenters R := fun i m ↦ by
    rw [mem_particleClosureUnion]
    exact ⟨i, Metric.mem_closedBall.mpr
      (by rw [dist_eq_norm]; exact (twoDiskMfsNodes_geom i).2.1 m |>.le)⟩
  refine ⟨fun i ↦ ?_, fun i k ↦ ?_, fun i k ↦ ?_, fun i ↦ ?_, ?_, ?_, ?_⟩
  · exact ⟨posDef_rigidBodyMatrix_gram (twoDiskMfsCenters i) (hY_ne i),
      isUnit_rigidBodyMatrix_gram (twoDiskMfsCenters i) (hY_ne i),
      rigidBodyProj_eq_mul_inv (twoDiskMfsCenters i) (hY_ne i)⟩
  · by_cases hki : k = i
    · subst hki
      exact ⟨diskHydrodynamicForce_stokesletSum_one_sub_rigidBodyProj_eq_zero zero_lt_one
          twoDiskMfsCenters R k zero_lt_one (twoDiskMfsSources k)
          (twoDiskMfsSources_bounds k).2.1 lamBar,
        diskHydrodynamicTorque_stokesletSum_one_sub_rigidBodyProj_eq_zero zero_lt_one
          twoDiskMfsCenters R k zero_lt_one (twoDiskMfsSources k)
          (twoDiskMfsSources_bounds k).2.1 lamBar⟩
    · exact diskHydrodynamicForce_torque_stokesletSum_one_sub_rigidBodyProj_exterior_eq_zero
        zero_lt_one twoDiskMfsCenters R i k zero_lt_one (twoDiskMfsSources i)
        ((twoDiskMfsSources_bounds i).2.2 hki) lamBar
  · have hft_ne : ft i ≠ 0 := by
      fin_cases i
      · intro h0; have hc := congrFun h0 0; simp [ft] at hc
      · intro h0; have hc := congrFun h0 2; simp [ft] at hc
    by_cases hki : k = i
    · subst hki
      simp only [↓reduceIte]
      exact ⟨diskHydrodynamicForce_mfsMobCompletionFlow zero_lt_one twoDiskMfsCenters R k
          zero_lt_one (twoDiskMfsSources_bounds k).2.1 (hY_ne k) (ft k),
        diskHydrodynamicTorque_mfsMobCompletionFlow zero_lt_one twoDiskMfsCenters R k
          zero_lt_one (twoDiskMfsSources_bounds k).2.1 (hY_ne k) (ft k),
        hft_ne⟩
    · simp only [hki, ↓reduceIte]
      have hext := diskHydrodynamicForce_torque_mfsMobCompletionFlow_exterior zero_lt_one
        twoDiskMfsCenters R k zero_lt_one (twoDiskMfsSources i)
        ((twoDiskMfsSources_bounds i).2.2 hki) (twoDiskMfsCenters i) (ft i)
      exact ⟨hext.1, hext.2, hft_ne⟩
  · exact mfsMobRbmMat_rank_eq_three_and_range_eq 1 (twoDiskMfsNodes i) (twoDiskMfsCenters i)
      htol (hY_ne i) (recompletedMfsMatrix_coarse_mulVec_injective i)
  · exact isMobilityOneBody_mfsOneBodyMobOp 1 (fun i ↦ (twoDiskMfsNodes_geom i).1)
      twoDiskMfsSources twoDiskMfsCenters tol
  · exact mobilityOneBodyCollocMatrix_mfsOneBodyMobOp_eq 1 (fun i ↦ (twoDiskMfsNodes_geom i).1)
      (fun {_ _} hki m ↦ twoDiskMfsNodes_disjoint hki m) twoDiskMfsSources twoDiskMfsCenters tol
  · exact isHomogeneousStokesOn_mobilityOneBodyFlow (isOpen_fluidDomain twoDiskMfsCenters R)
      (fun i ↦ isHomogeneousStokesOn_mfsOneBodyMobOp zero_lt_one twoDiskMfsCenters R
        (hX_mem i) (hY_mem i) (twoDiskMfsCenters i) tol (v i))
      (fun i ↦ isHomogeneousStokesOn_mfsMobCompletionFlow zero_lt_one twoDiskMfsCenters R
        (hY_mem i) (twoDiskMfsCenters i) (ft i))

end ConcreteMfsWitness

end Papers.arxiv_2606_11273

end
