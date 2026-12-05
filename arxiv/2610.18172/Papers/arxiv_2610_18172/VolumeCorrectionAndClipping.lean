module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniele A. Di Pietro, Simon Mendez,
Aurelio E. Spadotto, "Numerical simulation of biological capsules based on interface-fitted
polygonal meshes", arXiv:2610.18172 (v1), https://arxiv.org/abs/2610.18172.
Original paper copyright (c) 2026 Daniele A. Di Pietro, Simon Mendez, Aurelio E. Spadotto,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Geometry.Polygon.SignedArea
public import Papers.arxiv_2610_18172.CurvilinearMembrane
public import Papers.arxiv_2610_18172.DiscreteMembrane
public import Papers.arxiv_2610_18172.HHOInterfaceStokes

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Topology.Algebra.Monoid

/-!
# Membrane Position Update, Volume-Conserving Projection, and Polygonal Mesh Clipping

Formalization of the time-stepping scheme, volume-conserving projection, and polygonal mesh
clipping algorithm in Section 3.3 (`\label{subsec:simul.algorithm}`,
lines 626–662) and Appendix A (`\label{app.sec:polymemb}`, lines 877–1029) of Di Pietro, Mendez,
and Spadotto, *Numerical simulation of biological capsules based on interface-fitted polygonal
meshes* (`arXiv:2610.18172v1`):

* **Interface velocity projection & forward-Euler prediction**: `projectInterfaceVelocityK0`
  ($\tilde{v}_V = \frac{1}{2}(v_{E^{(-)}} + v_{E^{(+)}})$), linearity, constant-field
  reproduction, average-velocity conservation (`sum_projectInterfaceVelocityK0`), and
  `predictMembraneVertices` ($\Gamma^*_V = \Gamma^{(n)}_V + \tau \tilde{v}_V$).
* **Polygonal enclosed volume & volume-conserving projection**:
  `chainToPolygon`, `enclosedVolume` via `Polygon.signedArea EuclideanGeometry.stdPlaneOrientation`,
  `IsVolumeConserving` ($\mathbb{P}^1_{(VC)}(\Gamma^{(n)}, \mathbb{R}^2)$), `vertexDispEnergy`,
  `IsVolumeConservingProjection` ($\mathcal{C}(\Gamma^*, \Gamma^{(n)})$), existence of global
  minimizers (`exists_volumeConservingProjection`), `volumeConservingProj`, exact preservation and
  uniqueness when volume is already conserved, idempotence, closed-form radial area scaling
  (`radialAreaCorrection`), and the first-order area gradient (`directionalDeriv_enclosedVolume`,
  `enclosedVolumeVertexGrad_eq_edge_normals`).
* **Algorithm 1 inductive volume conservation**: `membraneUpdateStep`,
  `membraneUpdateSeq`, `enclosedVolume_membraneUpdateSeq` ($V(\Gamma^{(n)}) = V(\Gamma_0)$ for all
  $n \in \mathbb{N}$), and stationary-state invariance (`membraneUpdateSeq_stationary`).
* **Appendix A mesh clipping**: `PolyMeshSnapshot`,
  `InterfaceChainData`, `InterfaceEdgeRecord`, `clipTriangleCorner`, `clipTriangleQuad`,
  `signedArea_clipTriangle_add` (exact area partition conservation), `signedArea_clipTriangle_pos`,
  `clipTriangle_shared_chord_opposite_orient`, and `clippedMesh_total_signedArea_eq`.

## Source correspondence

* `capsHHO.tex`, Section 3.3 (`\label{subsec:simul.algorithm}`,
  lines 626–662; `\label{eq:min.pb}`, line 645; `\label{alg:memb.update}`, line 661) and
  Appendix A (`\label{app.sec:polymemb}`, lines 877–1029).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_18172

open scoped InnerProductSpace

local instance instFactFinrankTwo :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  EuclideanGeometry.instFactFinrankEuclideanSpaceFinTwo

/-! ### 1. Interface Velocity Projection and Forward-Euler Vertex Prediction -/

section VelocityProjectionAndPrediction

variable {N : ℕ}

/-- Lowest-order ($k = 0$) nodal interface velocity projection
$\tilde{v}_V = \frac{1}{2}(v_{E^{(-)}} + v_{E^{(+)}}) \in \mathbb{P}^1(\Gamma, \mathbb{R}^2)$
averaging adjacent edge velocities at each vertex $V \in \mathcal{V}_\Gamma$ (line 634). -/
noncomputable def projectInterfaceVelocityK0
    (v : Poly0Gamma N (EuclideanSpace ℝ (Fin 2))) :
    P1Gamma N (EuclideanSpace ℝ (Fin 2)) :=
  fun i ↦ (1 / 2 : ℝ) • (v ((finRotate N).symm i) + v i)

theorem projectInterfaceVelocityK0_def (v : Poly0Gamma N (EuclideanSpace ℝ (Fin 2))) :
    projectInterfaceVelocityK0 v =
      fun i ↦ (1 / 2 : ℝ) • (v ((finRotate N).symm i) + v i) := by rfl

@[simp, grind =] theorem projectInterfaceVelocityK0_apply
    (v : Poly0Gamma N (EuclideanSpace ℝ (Fin 2))) (i : Fin N) :
    projectInterfaceVelocityK0 v i = (1 / 2 : ℝ) • (v ((finRotate N).symm i) + v i) := by rfl

@[simp, grind =] theorem projectInterfaceVelocityK0_zero :
    projectInterfaceVelocityK0 (0 : Poly0Gamma N (EuclideanSpace ℝ (Fin 2))) = 0 := by
  ext i; simp

theorem projectInterfaceVelocityK0_add
    (u v : Poly0Gamma N (EuclideanSpace ℝ (Fin 2))) :
    projectInterfaceVelocityK0 (u + v) =
      projectInterfaceVelocityK0 u + projectInterfaceVelocityK0 v := by
  ext i; simp only [projectInterfaceVelocityK0_apply, Pi.add_apply, smul_add]; abel

theorem projectInterfaceVelocityK0_smul
    (c : ℝ) (v : Poly0Gamma N (EuclideanSpace ℝ (Fin 2))) :
    projectInterfaceVelocityK0 (c • v) = c • projectInterfaceVelocityK0 v := by
  ext i; simp only [projectInterfaceVelocityK0_apply, Pi.smul_apply, smul_add, smul_comm c]

/-- `projectInterfaceVelocityK0` reproduces constant edge velocities identically at all nodes. -/
theorem projectInterfaceVelocityK0_const (c : EuclideanSpace ℝ (Fin 2)) :
    projectInterfaceVelocityK0 (fun _ : Fin N ↦ c) = fun _ : Fin N ↦ c := by
  ext i; simp only [projectInterfaceVelocityK0_apply, ← two_smul ℝ c, smul_smul]; norm_num

/-- Total vertex sum of projected velocities equals the total edge velocity sum:
$\sum_{V \in \mathcal{V}_\Gamma} \tilde{v}_V = \sum_{E \in \mathcal{E}_\Gamma} v_E$. -/
theorem sum_projectInterfaceVelocityK0 (v : Poly0Gamma N (EuclideanSpace ℝ (Fin 2))) :
    ∑ i : Fin N, projectInterfaceVelocityK0 v i = ∑ i : Fin N, v i := by
  simp only [projectInterfaceVelocityK0_apply, ← Finset.smul_sum, Finset.sum_add_distrib]
  rw [Equiv.sum_comp (finRotate N).symm v, ← two_smul ℝ (∑ i : Fin N, v i), smul_smul]
  norm_num

/-- Forward-Euler predictive membrane vertex update $\Gamma^*_V = \Gamma^{(n)}_V + \tau \tilde{v}_V$
for all $V \in \mathcal{V}_\Gamma$ (line 637). -/
def predictMembraneVertices
    (Γ : P1Gamma N (EuclideanSpace ℝ (Fin 2))) (τ : ℝ)
    (vTilde : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    P1Gamma N (EuclideanSpace ℝ (Fin 2)) :=
  fun i ↦ Γ i + τ • vTilde i

theorem predictMembraneVertices_def
    (Γ : P1Gamma N (EuclideanSpace ℝ (Fin 2))) (τ : ℝ)
    (vTilde : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    predictMembraneVertices Γ τ vTilde = fun i ↦ Γ i + τ • vTilde i := by rfl

@[simp, grind =] theorem predictMembraneVertices_apply
    (Γ : P1Gamma N (EuclideanSpace ℝ (Fin 2))) (τ : ℝ)
    (vTilde : P1Gamma N (EuclideanSpace ℝ (Fin 2))) (i : Fin N) :
    predictMembraneVertices Γ τ vTilde i = Γ i + τ • vTilde i := by rfl

@[simp, grind =] theorem predictMembraneVertices_zero_step
    (Γ vTilde : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    predictMembraneVertices Γ 0 vTilde = Γ := by
  ext i; simp

@[simp, grind =] theorem predictMembraneVertices_zero_vel
    (Γ : P1Gamma N (EuclideanSpace ℝ (Fin 2))) (τ : ℝ) :
    predictMembraneVertices Γ τ 0 = Γ := by
  ext i; simp

end VelocityProjectionAndPrediction

/-! ### 2. Polygonal Enclosed Volume and Volume-Conserving Projection -/

section VolumeConservingProjection

variable {N : ℕ}

/-- View a cyclic nodal configuration `Γ : P1Gamma N (EuclideanSpace ℝ (Fin 2))` as a canonical
`Polygon (EuclideanSpace ℝ (Fin 2)) N`. -/
def chainToPolygon (Γ : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    Polygon (EuclideanSpace ℝ (Fin 2)) N := ⟨Γ⟩

theorem chainToPolygon_def (Γ : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    chainToPolygon Γ = ⟨Γ⟩ := by rfl

@[simp, grind =] theorem chainToPolygon_apply
    (Γ : P1Gamma N (EuclideanSpace ℝ (Fin 2))) (i : Fin N) :
    chainToPolygon Γ i = Γ i := by rfl

/-- Signed planar area $V(\Gamma)$ enclosed by a discrete polygonal membrane $\Gamma$,
computed via `Polygon.signedArea EuclideanGeometry.stdPlaneOrientation`. -/
noncomputable def enclosedVolume (Γ : P1Gamma N (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  (chainToPolygon Γ).signedArea EuclideanGeometry.stdPlaneOrientation

theorem enclosedVolume_def (Γ : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    enclosedVolume Γ =
      (chainToPolygon Γ).signedArea EuclideanGeometry.stdPlaneOrientation := by rfl

/-- Shoelace determinant formula $V(\Gamma) = \frac{1}{2} \sum_{i} (\Gamma_i^0 \Gamma_{i+1}^1 -
\Gamma_i^1 \Gamma_{i+1}^0)$. -/
theorem enclosedVolume_eq_half_sum_det (Γ : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    enclosedVolume Γ =
      2⁻¹ * ∑ i : Fin N, (Γ i 0 * Γ (finRotate N i) 1 - Γ i 1 * Γ (finRotate N i) 0) := by
  rw [enclosedVolume_def, Polygon.signedArea_stdPlaneOrientation_eq_sum_det]; rfl

/-- Degenerate chains with $N \le 2$ vertices enclose zero planar area. -/
theorem enclosedVolume_of_le_two (hN : N ≤ 2) (Γ : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    enclosedVolume Γ = 0 := by
  rw [enclosedVolume_def]
  exact Polygon.signedArea_of_le_two EuclideanGeometry.stdPlaneOrientation hN (chainToPolygon Γ)

private lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Rigid translation invariance $V(\Gamma + c) = V(\Gamma)$. -/
theorem enclosedVolume_add_const (Γ : P1Gamma N (EuclideanSpace ℝ (Fin 2)))
    (c : EuclideanSpace ℝ (Fin 2)) :
    enclosedVolume (fun i ↦ c + Γ i) = enclosedVolume Γ := by
  obtain ⟨v, hv⟩ : ∃ v, (chainToPolygon Γ).map (fun x ↦ c +ᵥ x) = ⟨v⟩ := ⟨_, rfl⟩
  have hv' : v = fun i ↦ c + Γ i := funext fun i ↦ by
    have hi := congrArg (fun p : Polygon (EuclideanSpace ℝ (Fin 2)) N ↦ p i) hv
    simpa [Polygon.map_apply] using hi.symm
  have heq : chainToPolygon (fun i ↦ c + Γ i) =
      (chainToPolygon Γ).map (fun x ↦ c +ᵥ x) := by
    rw [hv, hv', chainToPolygon_def]
  rw [enclosedVolume_def, heq,
    Polygon.signedArea_map_vadd EuclideanGeometry.stdPlaneOrientation c (chainToPolygon Γ),
    ← enclosedVolume_def]

/-- Quadratic scaling of enclosed area under homothety around `c` with factor `r`:
$V(c + r(\Gamma - c)) = r^2 V(\Gamma)$. -/
theorem enclosedVolume_homothety (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (Γ : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    enclosedVolume (fun i ↦ AffineMap.homothety c r (Γ i)) = r ^ 2 * enclosedVolume Γ := by
  obtain ⟨v, hv⟩ : ∃ v, (chainToPolygon Γ).map (AffineMap.homothety c r) = ⟨v⟩ := ⟨_, rfl⟩
  have hv' : v = fun i ↦ AffineMap.homothety c r (Γ i) := funext fun i ↦ by
    have hi := congrArg (fun p : Polygon (EuclideanSpace ℝ (Fin 2)) N ↦ p i) hv
    simpa [Polygon.map_apply] using hi.symm
  have heq : chainToPolygon (fun i ↦ AffineMap.homothety c r (Γ i)) =
      (chainToPolygon Γ).map (AffineMap.homothety c r) := by
    rw [hv, hv', chainToPolygon_def]
  rw [enclosedVolume_def, heq,
    Polygon.signedArea_map_homothety EuclideanGeometry.stdPlaneOrientation c r (chainToPolygon Γ),
    ← enclosedVolume_def]

/-- Continuity of the polygonal enclosed volume functional $\Gamma \mapsto V(\Gamma)$. -/
theorem continuous_enclosedVolume :
    Continuous (enclosedVolume : P1Gamma N (EuclideanSpace ℝ (Fin 2)) → ℝ) := by
  rw [show (enclosedVolume : P1Gamma N (EuclideanSpace ℝ (Fin 2)) → ℝ) = fun Γ ↦
      2⁻¹ * ∑ i : Fin N, (Γ i 0 * Γ (finRotate N i) 1 - Γ i 1 * Γ (finRotate N i) 0) from
    funext enclosedVolume_eq_half_sum_det]
  refine continuous_const.mul (continuous_finset_sum' _ fun i _ ↦ ?_)
  have hc (k : Fin N) (a : Fin 2) :
      Continuous fun Γ : P1Gamma N (EuclideanSpace ℝ (Fin 2)) ↦ Γ k a :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) a).continuous).comp (continuous_apply k)
  exact ((hc i 0).mul (hc (finRotate N i) 1)).sub ((hc i 1).mul (hc (finRotate N i) 0))

/-- Membership predicate for the volume-conserving manifold
$\mathbb{P}^1_{(VC)}(\Gamma^{(n)}, \mathbb{R}^2) = \{ \Theta \in \mathbb{P}^1(\Gamma^{(n)},
\mathbb{R}^2) : V(\Theta) = V(\Gamma^{(n)}) \}$ (line 643). -/
def IsVolumeConserving (Γ_ref Θ : P1Gamma N (EuclideanSpace ℝ (Fin 2))) : Prop :=
  enclosedVolume Θ = enclosedVolume Γ_ref

theorem isVolumeConserving_def (Γ_ref Θ : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    IsVolumeConserving Γ_ref Θ = (enclosedVolume Θ = enclosedVolume Γ_ref) := by rfl

@[simp, grind =] theorem isVolumeConserving_iff
    (Γ_ref Θ : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    IsVolumeConserving Γ_ref Θ ↔ enclosedVolume Θ = enclosedVolume Γ_ref := by rfl

theorem isVolumeConserving_self (Γ : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    IsVolumeConserving Γ Γ := by
  rw [isVolumeConserving_iff]

/-- Squared nodal displacement objective $\sum_{V \in \mathcal{V}} \|\Theta_V - \Gamma^*_V\|^2$
minimized in Problem `\label{eq:min.pb}` (line 645). -/
noncomputable def vertexDispEnergy (Θ Γ_star : P1Gamma N (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  ∑ i : Fin N, ‖Θ i - Γ_star i‖ ^ 2

theorem vertexDispEnergy_def (Θ Γ_star : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    vertexDispEnergy Θ Γ_star = ∑ i : Fin N, ‖Θ i - Γ_star i‖ ^ 2 := by rfl

theorem vertexDispEnergy_nonneg (Θ Γ_star : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    0 ≤ vertexDispEnergy Θ Γ_star :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp, grind =] theorem vertexDispEnergy_self
    (Γ_star : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    vertexDispEnergy Γ_star Γ_star = 0 := by
  simp [vertexDispEnergy_def]

theorem vertexDispEnergy_eq_zero_iff
    (Θ Γ_star : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    vertexDispEnergy Θ Γ_star = 0 ↔ Θ = Γ_star := by
  rw [vertexDispEnergy_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by subst h; simp⟩
  have hi := (sq_eq_zero_iff.mp (h i (Finset.mem_univ i)))
  exact sub_eq_zero.mp (norm_eq_zero.mp hi)

theorem norm_sub_le_sqrt_vertexDispEnergy
    (Θ Γ_star : P1Gamma N (EuclideanSpace ℝ (Fin 2))) (i : Fin N) :
    ‖Θ i - Γ_star i‖ ≤ Real.sqrt (vertexDispEnergy Θ Γ_star) := by
  have hle : ‖Θ i - Γ_star i‖ ^ 2 ≤ vertexDispEnergy Θ Γ_star :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (‖Θ j - Γ_star j‖)) (Finset.mem_univ i)
  calc ‖Θ i - Γ_star i‖ = Real.sqrt (‖Θ i - Γ_star i‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (vertexDispEnergy Θ Γ_star) := Real.sqrt_le_sqrt hle

theorem continuous_vertexDispEnergy (Γ_star : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    Continuous fun Θ ↦ vertexDispEnergy Θ Γ_star := by
  rw [show (fun Θ ↦ vertexDispEnergy Θ Γ_star) = fun Θ ↦ ∑ i : Fin N, ‖Θ i - Γ_star i‖ ^ 2 from
    funext fun Θ ↦ vertexDispEnergy_def Θ Γ_star]
  exact continuous_finset_sum' _ fun i _ ↦
    ((continuous_apply i).sub continuous_const).norm.pow 2

/-- Optimality predicate defining $\hat{\Gamma} = \mathcal{C}(\Gamma^*, \Gamma^{(n)})$ as a
global minimizer of `\label{eq:min.pb}` over $\mathbb{P}^1_{(VC)}(\Gamma^{(n)}, \mathbb{R}^2)$
(lines 644–647). -/
def IsVolumeConservingProjection
    (Γ_star Γ_n Γ_hat : P1Gamma N (EuclideanSpace ℝ (Fin 2))) : Prop :=
  IsVolumeConserving Γ_n Γ_hat ∧
    ∀ Θ, IsVolumeConserving Γ_n Θ → vertexDispEnergy Γ_hat Γ_star ≤ vertexDispEnergy Θ Γ_star

theorem isVolumeConservingProjection_def
    (Γ_star Γ_n Γ_hat : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    IsVolumeConservingProjection Γ_star Γ_n Γ_hat =
      (IsVolumeConserving Γ_n Γ_hat ∧
        ∀ Θ, IsVolumeConserving Γ_n Θ →
          vertexDispEnergy Γ_hat Γ_star ≤ vertexDispEnergy Θ Γ_star) := by rfl

/-- When the predicted configuration $\Gamma^*$ already preserves enclosed volume
($V(\Gamma^*) = V(\Gamma^{(n)})$), $\Gamma^*$ itself solves `\label{eq:min.pb}` and is its unique
global minimizer. -/
theorem isVolumeConservingProjection_self_of_volume_eq
    {Γ_star Γ_n : P1Gamma N (EuclideanSpace ℝ (Fin 2))}
    (hvol : enclosedVolume Γ_star = enclosedVolume Γ_n) :
    IsVolumeConservingProjection Γ_star Γ_n Γ_star :=
  ⟨hvol, fun Θ _ ↦ by rw [vertexDispEnergy_self]; exact vertexDispEnergy_nonneg Θ Γ_star⟩

theorem eq_of_isVolumeConservingProjection_of_volume_eq
    {Γ_star Γ_n Γ_hat : P1Gamma N (EuclideanSpace ℝ (Fin 2))}
    (hvol : enclosedVolume Γ_star = enclosedVolume Γ_n)
    (hproj : IsVolumeConservingProjection Γ_star Γ_n Γ_hat) :
    Γ_hat = Γ_star := by
  have hle := hproj.2 Γ_star hvol
  rw [vertexDispEnergy_self] at hle
  exact (vertexDispEnergy_eq_zero_iff Γ_hat Γ_star).mp
    (le_antisymm hle (vertexDispEnergy_nonneg Γ_hat Γ_star))

/-- Idempotence of the volume-conserving projection: projecting an already projected configuration
$\hat{\Gamma}$ against $\Gamma^{(n)}$ returns $\hat{\Gamma}$. -/
theorem isVolumeConservingProjection_idempotent
    {Γ_star Γ_n Γ_hat : P1Gamma N (EuclideanSpace ℝ (Fin 2))}
    (hproj : IsVolumeConservingProjection Γ_star Γ_n Γ_hat) :
    IsVolumeConservingProjection Γ_hat Γ_n Γ_hat :=
  isVolumeConservingProjection_self_of_volume_eq hproj.1

/-- **Existence of a global minimizer for Problem `\label{eq:min.pb}`**: for every predicted
configuration $\Gamma^*$ and current configuration $\Gamma^{(n)}$, the constrained least-squares
problem over $\mathbb{P}^1_{(VC)}(\Gamma^{(n)}, \mathbb{R}^2)$ admits at least one global
minimizer. -/
theorem exists_volumeConservingProjection
    (Γ_star Γ_n : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    ∃ Γ_hat, IsVolumeConservingProjection Γ_star Γ_n Γ_hat := by
  let R : ℝ := Real.sqrt (vertexDispEnergy Γ_n Γ_star)
  let S : Set (P1Gamma N (EuclideanSpace ℝ (Fin 2))) :=
    {Θ | IsVolumeConserving Γ_n Θ} ∩ Metric.closedBall Γ_star R
  have hS_closed : IsClosed S :=
    (isClosed_eq continuous_enclosedVolume continuous_const).inter Metric.isClosed_closedBall
  have hS_compact : IsCompact S :=
    Metric.isCompact_of_isClosed_isBounded hS_closed
      (Metric.isBounded_closedBall.subset Set.inter_subset_right)
  have hΓn_mem : Γ_n ∈ S := by
    refine ⟨isVolumeConserving_self Γ_n, Metric.mem_closedBall.mpr ?_⟩
    rw [dist_pi_le_iff (Real.sqrt_nonneg _)]
    intro i; rw [dist_eq_norm]
    exact norm_sub_le_sqrt_vertexDispEnergy Γ_n Γ_star i
  obtain ⟨Γ_hat, hΓ_hat_S, hmin⟩ :=
    hS_compact.exists_isMinOn ⟨Γ_n, hΓn_mem⟩ (continuous_vertexDispEnergy Γ_star).continuousOn
  refine ⟨Γ_hat, hΓ_hat_S.1, fun Θ hΘ ↦ ?_⟩
  by_cases hΘ_ball : Θ ∈ Metric.closedBall Γ_star R
  · exact hmin ⟨hΘ, hΘ_ball⟩
  · rw [Metric.mem_closedBall, dist_pi_le_iff (Real.sqrt_nonneg _)] at hΘ_ball
    push Not at hΘ_ball
    obtain ⟨i, hi⟩ := hΘ_ball
    rw [dist_eq_norm] at hi
    have h1 : vertexDispEnergy Γ_hat Γ_star ≤ vertexDispEnergy Γ_n Γ_star := hmin hΓn_mem
    have hRsq : R ^ 2 = vertexDispEnergy Γ_n Γ_star :=
      Real.sq_sqrt (vertexDispEnergy_nonneg Γ_n Γ_star)
    have h2 : vertexDispEnergy Γ_n Γ_star < ‖Θ i - Γ_star i‖ ^ 2 := by
      have hR0 : 0 ≤ R := Real.sqrt_nonneg _
      have hn0 : 0 ≤ ‖Θ i - Γ_star i‖ := norm_nonneg _
      nlinarith
    have h3 : ‖Θ i - Γ_star i‖ ^ 2 ≤ vertexDispEnergy Θ Γ_star :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (‖Θ j - Γ_star j‖)) (Finset.mem_univ i)
    linarith

/-- Volume-conserving projection operator $\mathcal{C}(\Gamma^*, \Gamma^{(n)})$ selecting a
global minimizer of Problem `\label{eq:min.pb}` (line 647). -/
noncomputable def volumeConservingProj
    (Γ_star Γ_n : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    P1Gamma N (EuclideanSpace ℝ (Fin 2)) :=
  Classical.choose (exists_volumeConservingProjection Γ_star Γ_n)

theorem volumeConservingProj_spec
    (Γ_star Γ_n : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    IsVolumeConservingProjection Γ_star Γ_n (volumeConservingProj Γ_star Γ_n) :=
  Classical.choose_spec (exists_volumeConservingProjection Γ_star Γ_n)

/-- Exact volume conservation $V(\mathcal{C}(\Gamma^*, \Gamma^{(n)})) = V(\Gamma^{(n)})$. -/
theorem enclosedVolume_volumeConservingProj
    (Γ_star Γ_n : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    enclosedVolume (volumeConservingProj Γ_star Γ_n) = enclosedVolume Γ_n :=
  (volumeConservingProj_spec Γ_star Γ_n).1

/-- When $V(\Gamma^*) = V(\Gamma^{(n)})$, $\mathcal{C}(\Gamma^*, \Gamma^{(n)}) = \Gamma^*$. -/
theorem volumeConservingProj_eq_self
    {Γ_star Γ_n : P1Gamma N (EuclideanSpace ℝ (Fin 2))}
    (hvol : enclosedVolume Γ_star = enclosedVolume Γ_n) :
    volumeConservingProj Γ_star Γ_n = Γ_star :=
  eq_of_isVolumeConservingProjection_of_volume_eq hvol (volumeConservingProj_spec Γ_star Γ_n)

/-- Closed-form radial area-restoring homothety around `c` with scale factor
$\alpha = \sqrt{V(\Gamma^{(n)}) / V(\Gamma^*)}$, showing $\mathbb{P}^1_{(VC)}(\Gamma^{(n)},
\mathbb{R}^2)$ contains radial rescalings of any positive-area predicted polygon $\Gamma^*$. -/
noncomputable def radialAreaCorrection
    (c : EuclideanSpace ℝ (Fin 2))
    (Γ_star Γ_n : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    P1Gamma N (EuclideanSpace ℝ (Fin 2)) :=
  fun i ↦ AffineMap.homothety c
    (Real.sqrt (enclosedVolume Γ_n / enclosedVolume Γ_star)) (Γ_star i)

theorem radialAreaCorrection_def
    (c : EuclideanSpace ℝ (Fin 2))
    (Γ_star Γ_n : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    radialAreaCorrection c Γ_star Γ_n =
      fun i ↦ AffineMap.homothety c
        (Real.sqrt (enclosedVolume Γ_n / enclosedVolume Γ_star)) (Γ_star i) := by rfl

theorem isVolumeConserving_radialAreaCorrection
    (c : EuclideanSpace ℝ (Fin 2))
    {Γ_star Γ_n : P1Gamma N (EuclideanSpace ℝ (Fin 2))}
    (hstar : 0 < enclosedVolume Γ_star) (hn : 0 ≤ enclosedVolume Γ_n) :
    IsVolumeConserving Γ_n (radialAreaCorrection c Γ_star Γ_n) := by
  rw [isVolumeConserving_iff, radialAreaCorrection_def, enclosedVolume_homothety,
    Real.sq_sqrt (div_nonneg hn hstar.le), div_mul_cancel₀ _ hstar.ne']

/-- Vertex gradient $\nabla_{\Gamma_i} V(\Gamma) = \frac{1}{2} \mathrm{outwardNormalRot}
(\Gamma_{i+1} - \Gamma_{i-1})$ of the polygonal enclosed area functional with respect to node
$\Gamma_i$, giving the normal Lagrange-multiplier direction in the KKT system of
`\label{eq:min.pb}`. -/
noncomputable def enclosedVolumeVertexGrad
    (Γ : P1Gamma N (EuclideanSpace ℝ (Fin 2))) (i : Fin N) :
    EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) • outwardNormalRot (Γ (finRotate N i) - Γ ((finRotate N).symm i))

theorem enclosedVolumeVertexGrad_def
    (Γ : P1Gamma N (EuclideanSpace ℝ (Fin 2))) (i : Fin N) :
    enclosedVolumeVertexGrad Γ i =
      (1 / 2 : ℝ) • outwardNormalRot (Γ (finRotate N i) - Γ ((finRotate N).symm i)) := by rfl

/-- Decomposition of the vertex area gradient into adjacent outward edge normals:
$\nabla_{\Gamma_i} V(\Gamma) = \frac{1}{2}(|E_i| \hat{n}_i + |E_{i-1}| \hat{n}_{i-1})$. -/
theorem enclosedVolumeVertexGrad_eq_edge_normals
    (Γ : P1Gamma N (EuclideanSpace ℝ (Fin 2))) (i : Fin N) :
    enclosedVolumeVertexGrad Γ i =
      (1 / 2 : ℝ) • (outwardNormalRot (polyEdgeVec Γ i) +
        outwardNormalRot (polyEdgeVec Γ ((finRotate N).symm i))) := by
  rw [enclosedVolumeVertexGrad_def, ← map_add]
  congr 2
  simp only [polyEdgeVec_apply, Equiv.apply_symm_apply]
  abel

/-- First-order directional variation of polygonal enclosed volume:
$D V(\Gamma)[\delta\Gamma] = \sum_{i \in \mathrm{Fin}\,N} \langle \nabla_{\Gamma_i} V(\Gamma),
\delta\Gamma_i \rangle_{\mathbb{R}}$. -/
theorem directionalDeriv_enclosedVolume
    (Γ δΓ : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    deriv (fun t : ℝ ↦ enclosedVolume (fun i ↦ Γ i + t • δΓ i)) 0 =
      ∑ i : Fin N, ⟪enclosedVolumeVertexGrad Γ i, δΓ i⟫_ℝ := by
  have hpoly (t : ℝ) : enclosedVolume (fun i ↦ Γ i + t • δΓ i) =
      enclosedVolume Γ +
        t * (∑ i : Fin N, ⟪enclosedVolumeVertexGrad Γ i, δΓ i⟫_ℝ) +
        t ^ 2 * enclosedVolume δΓ := by
    simp only [enclosedVolume_eq_half_sum_det, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hterm (i : Fin N) :
        (Γ i 0 + t * δΓ i 0) * (Γ (finRotate N i) 1 + t * δΓ (finRotate N i) 1) -
        (Γ i 1 + t * δΓ i 1) * (Γ (finRotate N i) 0 + t * δΓ (finRotate N i) 0) =
        (Γ i 0 * Γ (finRotate N i) 1 - Γ i 1 * Γ (finRotate N i) 0) +
        t * ((Γ i 0 * δΓ (finRotate N i) 1 - Γ i 1 * δΓ (finRotate N i) 0) +
             (δΓ i 0 * Γ (finRotate N i) 1 - δΓ i 1 * Γ (finRotate N i) 0)) +
        t ^ 2 * (δΓ i 0 * δΓ (finRotate N i) 1 - δΓ i 1 * δΓ (finRotate N i) 0) := by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hshift : ∑ i : Fin N, (Γ i 0 * δΓ (finRotate N i) 1 - Γ i 1 * δΓ (finRotate N i) 0) =
        ∑ i : Fin N, (Γ ((finRotate N).symm i) 0 * δΓ i 1 -
          Γ ((finRotate N).symm i) 1 * δΓ i 0) := by
      rw [← Equiv.sum_comp (finRotate N).symm
        (fun i ↦ Γ i 0 * δΓ (finRotate N i) 1 - Γ i 1 * δΓ (finRotate N i) 0)]
      simp only [Equiv.apply_symm_apply]
    have hgrad : 2⁻¹ * ((∑ i : Fin N, (Γ i 0 * δΓ (finRotate N i) 1 -
          Γ i 1 * δΓ (finRotate N i) 0)) +
        ∑ i : Fin N, (δΓ i 0 * Γ (finRotate N i) 1 - δΓ i 1 * Γ (finRotate N i) 0)) =
        ∑ i : Fin N, ⟪enclosedVolumeVertexGrad Γ i, δΓ i⟫_ℝ := by
      rw [hshift, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [enclosedVolumeVertexGrad_def, real_inner_smul_left, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [outwardNormalRot_apply_zero, outwardNormalRot_apply_one, PiLp.sub_apply,
        RCLike.inner_apply, conj_trivial]
      ring
    rw [Finset.sum_add_distrib]
    set S0 := ∑ i : Fin N, (Γ i 0 * Γ (finRotate N i) 1 - Γ i 1 * Γ (finRotate N i) 0)
    set S1a := ∑ i : Fin N, (Γ i 0 * δΓ (finRotate N i) 1 - Γ i 1 * δΓ (finRotate N i) 0)
    set S1b := ∑ i : Fin N, (δΓ i 0 * Γ (finRotate N i) 1 - δΓ i 1 * Γ (finRotate N i) 0)
    set S2 := ∑ i : Fin N, (δΓ i 0 * δΓ (finRotate N i) 1 - δΓ i 1 * δΓ (finRotate N i) 0)
    have halg : 2⁻¹ * (S0 + t * (S1a + S1b) + t ^ 2 * S2) =
        (2⁻¹ * S0) + t * (2⁻¹ * (S1a + S1b)) + t ^ 2 * (2⁻¹ * S2) := by ring
    rw [halg, hgrad]
  rw [funext hpoly]
  set A := enclosedVolume Γ
  set B := ∑ i : Fin N, ⟪enclosedVolumeVertexGrad Γ i, δΓ i⟫_ℝ
  set C := enclosedVolume δΓ
  have hd : HasDerivAt (fun t : ℝ ↦ A + t * B + t ^ 2 * C) B 0 := by
    have hd0 := ((hasDerivAt_const (0 : ℝ) A).add ((hasDerivAt_id (0 : ℝ)).mul_const B)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const C)
    exact hd0.congr_deriv (by norm_num)
  exact hd.deriv

end VolumeConservingProjection

/-! ### 3. Algorithm 1 Inductive Volume Conservation -/

section AlgorithmOne

variable {N : ℕ}

/-- Single time-step update $\Gamma^{(n+1)} = \mathcal{C}(\Gamma^{(n)} + \tau \tilde{v}^{(n)},
\Gamma^{(n)})$ of Algorithm 1 (`\label{alg:memb.update}`, lines 657–658). -/
noncomputable def membraneUpdateStep
    (τ : ℝ) (vTilde : P1Gamma N (EuclideanSpace ℝ (Fin 2)))
    (Γ_n : P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    P1Gamma N (EuclideanSpace ℝ (Fin 2)) :=
  volumeConservingProj (predictMembraneVertices Γ_n τ vTilde) Γ_n

/-- Multi-step sequence $\{\Gamma^{(n)}\}_{n \in \mathbb{N}}$ generated by Algorithm 1
(`\label{alg:memb.update}`, lines 650–662) from initial polygon $\Gamma^{(0)} = \Gamma_0$. -/
noncomputable def membraneUpdateSeq
    (Γ₀ : P1Gamma N (EuclideanSpace ℝ (Fin 2))) (τ : ℝ)
    (vTildeSeq : ℕ → P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    ℕ → P1Gamma N (EuclideanSpace ℝ (Fin 2))
  | 0 => Γ₀
  | n + 1 => membraneUpdateStep τ (vTildeSeq n) (membraneUpdateSeq Γ₀ τ vTildeSeq n)

@[simp, grind =] theorem membraneUpdateSeq_zero
    (Γ₀ : P1Gamma N (EuclideanSpace ℝ (Fin 2))) (τ : ℝ)
    (vTildeSeq : ℕ → P1Gamma N (EuclideanSpace ℝ (Fin 2))) :
    membraneUpdateSeq Γ₀ τ vTildeSeq 0 = Γ₀ := by rfl

@[simp, grind =] theorem membraneUpdateSeq_succ
    (Γ₀ : P1Gamma N (EuclideanSpace ℝ (Fin 2))) (τ : ℝ)
    (vTildeSeq : ℕ → P1Gamma N (EuclideanSpace ℝ (Fin 2))) (n : ℕ) :
    membraneUpdateSeq Γ₀ τ vTildeSeq (n + 1) =
      membraneUpdateStep τ (vTildeSeq n) (membraneUpdateSeq Γ₀ τ vTildeSeq n) := by rfl

/-- **Exact discrete volume conservation of Algorithm 1**:
$V(\Gamma^{(n)}) = V(\Gamma_0)$ for every time step $n \in \mathbb{N}$. -/
theorem enclosedVolume_membraneUpdateSeq
    (Γ₀ : P1Gamma N (EuclideanSpace ℝ (Fin 2))) (τ : ℝ)
    (vTildeSeq : ℕ → P1Gamma N (EuclideanSpace ℝ (Fin 2))) (n : ℕ) :
    enclosedVolume (membraneUpdateSeq Γ₀ τ vTildeSeq n) = enclosedVolume Γ₀ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [membraneUpdateSeq_succ, membraneUpdateStep, enclosedVolume_volumeConservingProj, ih]

/-- **Equilibrium invariance of Algorithm 1**: when the discrete interface velocity vanishes at
every step ($\tilde{v}^{(n)} = 0$), the polygonal membrane remains stationary
($\Gamma^{(n)} = \Gamma_0$). -/
theorem membraneUpdateSeq_stationary
    (Γ₀ : P1Gamma N (EuclideanSpace ℝ (Fin 2))) (τ : ℝ) (n : ℕ) :
    membraneUpdateSeq Γ₀ τ (fun _ ↦ 0) n = Γ₀ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [membraneUpdateSeq_succ, membraneUpdateStep, ih, predictMembraneVertices_zero_vel,
      volumeConservingProj_eq_self rfl]

end AlgorithmOne

/-! ### 4. Appendix A: `polymemb` Mesh Clipping Conservation -/

section PolymembClipping

/-- Polygonal mesh data structure (`polymemb.mesh`, lines 910–925) storing vertex coordinates
`coords` and counter-clockwise element-to-node index lists `elem2node`. -/
structure PolyMeshSnapshot where
  /-- Global vertex coordinates `mesh.coords`. -/
  coords : Array (EuclideanSpace ℝ (Fin 2))
  /-- Counter-clockwise element-to-node connectivity `mesh.elem2node`. -/
  elem2node : Array (List Nat)

/-- Polygonal membrane interface data (`polymemb.interface`, lines 926–939) storing
counter-clockwise vertex coordinates `coords`. -/
structure InterfaceChainData where
  /-- Counter-clockwise membrane node coordinates `interface.coords`. -/
  coords : Array (EuclideanSpace ℝ (Fin 2))

/-- Interface-edge connectivity record (`intf_edge`, lines 966–973) linking each clipped
interface edge to its adjacent internal and external elements and local edge indices. -/
structure InterfaceEdgeRecord where
  /-- Index `elem_int` of the adjacent element in $\Omega_{\mathrm{int}}$. -/
  elemInt : Nat
  /-- Index `elem_ext` of the adjacent element in $\Omega_{\mathrm{ext}}$. -/
  elemExt : Nat
  /-- Local edge index `local_idx_int` on `elemInt`. -/
  localIdxInt : Nat
  /-- Local edge index `local_idx_ext` on `elemExt`. -/
  localIdxExt : Nat
  /-- Edge index `intface_ie` on the discrete membrane `interface`. -/
  intfaceEdgeIdx : Nat

/-- Corner triangular child element $T_1 = (A, P_{\mathrm{in}}, P_{\mathrm{out}})$ produced when
clipping triangle $(A, B, C)$ along segment $[P_{\mathrm{in}}, P_{\mathrm{out}}]$ with
$P_{\mathrm{in}} = (1 - s) A + s B$ and $P_{\mathrm{out}} = (1 - t) A + t C$
(Appendix A, Figure `\label{fig:polymemb.clip}`, lines 980–1029). -/
noncomputable def clipTriangleCorner
    (A B C : EuclideanSpace ℝ (Fin 2)) (s t : ℝ) :
    Polygon (EuclideanSpace ℝ (Fin 2)) 3 :=
  ⟨![A, AffineMap.lineMap A B s, AffineMap.lineMap A C t]⟩

theorem clipTriangleCorner_def
    (A B C : EuclideanSpace ℝ (Fin 2)) (s t : ℝ) :
    clipTriangleCorner A B C s t =
      ⟨![A, AffineMap.lineMap A B s, AffineMap.lineMap A C t]⟩ := by rfl

/-- Complementary quadrilateral child element $T_2 = (P_{\mathrm{in}}, B, C, P_{\mathrm{out}})$
produced when clipping triangle $(A, B, C)$ along segment $[P_{\mathrm{in}}, P_{\mathrm{out}}]$. -/
noncomputable def clipTriangleQuad
    (A B C : EuclideanSpace ℝ (Fin 2)) (s t : ℝ) :
    Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![AffineMap.lineMap A B s, B, C, AffineMap.lineMap A C t]⟩

theorem clipTriangleQuad_def
    (A B C : EuclideanSpace ℝ (Fin 2)) (s t : ℝ) :
    clipTriangleQuad A B C s t =
      ⟨![AffineMap.lineMap A B s, B, C, AffineMap.lineMap A C t]⟩ := by rfl

/-- Exact area formula $\mathrm{signedArea}(T_1) = (s t) \, \mathrm{signedArea}(A, B, C)$ for the
corner child triangle generated by `polymemb.clip`. -/
theorem signedArea_clipTriangleCorner
    (A B C : EuclideanSpace ℝ (Fin 2)) (s t : ℝ) :
    (clipTriangleCorner A B C s t).signedArea EuclideanGeometry.stdPlaneOrientation =
      (s * t) * (⟨![A, B, C]⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) 3).signedArea
        EuclideanGeometry.stdPlaneOrientation := by
  rw [clipTriangleCorner_def, Polygon.signedArea_three, Polygon.signedArea_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, vsub_eq_sub, AffineMap.lineMap_apply_module', add_sub_cancel_right,
    map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Exact area formula $\mathrm{signedArea}(T_2) = (1 - s t) \, \mathrm{signedArea}(A, B, C)$ for
the complementary quadrilateral child generated by `polymemb.clip`. -/
theorem signedArea_clipTriangleQuad
    (A B C : EuclideanSpace ℝ (Fin 2)) (s t : ℝ) :
    (clipTriangleQuad A B C s t).signedArea EuclideanGeometry.stdPlaneOrientation =
      (1 - s * t) * (⟨![A, B, C]⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) 3).signedArea
        EuclideanGeometry.stdPlaneOrientation := by
  rw [clipTriangleQuad_def, Polygon.signedArea_four_eq_diag, Polygon.signedArea_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, vsub_eq_sub, AffineMap.lineMap_apply_module',
    EuclideanGeometry.stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, PiLp.smul_apply,
    PiLp.add_apply, smul_eq_mul]
  ring

/-- **Exact element-wise area conservation of `polymemb.clip`**: splitting a triangle $(A, B, C)$
into child elements $T_1 = (A, P_{\mathrm{in}}, P_{\mathrm{out}})$ and
$T_2 = (P_{\mathrm{in}}, B, C, P_{\mathrm{out}})$ preserves total signed area identically:
$\mathrm{signedArea}(T_1) + \mathrm{signedArea}(T_2) = \mathrm{signedArea}(A, B, C)$. -/
theorem signedArea_clipTriangle_add
    (A B C : EuclideanSpace ℝ (Fin 2)) (s t : ℝ) :
    (clipTriangleCorner A B C s t).signedArea EuclideanGeometry.stdPlaneOrientation +
      (clipTriangleQuad A B C s t).signedArea EuclideanGeometry.stdPlaneOrientation =
      (⟨![A, B, C]⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) 3).signedArea
        EuclideanGeometry.stdPlaneOrientation := by
  rw [signedArea_clipTriangleCorner, signedArea_clipTriangleQuad]; ring

/-- **Positive orientation preservation under interior edge clipping**: when $(A, B, C)$ is
counter-clockwise ($\mathrm{signedArea}(A, B, C) > 0$) and $0 < s < 1$, $0 < t < 1$, both child
elements $T_1$ and $T_2$ generated by `polymemb.clip` have strictly positive signed area. -/
theorem signedArea_clipTriangle_pos
    {A B C : EuclideanSpace ℝ (Fin 2)}
    (hABC : 0 < (⟨![A, B, C]⟩ : Polygon (EuclideanSpace ℝ (Fin 2)) 3).signedArea
      EuclideanGeometry.stdPlaneOrientation)
    {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1) :
    0 < (clipTriangleCorner A B C s t).signedArea EuclideanGeometry.stdPlaneOrientation ∧
      0 < (clipTriangleQuad A B C s t).signedArea EuclideanGeometry.stdPlaneOrientation := by
  rw [signedArea_clipTriangleCorner, signedArea_clipTriangleQuad]
  have hst_pos : 0 < s * t := mul_pos hs0 ht0
  have hst_lt_one : s * t < 1 := by nlinarith
  exact ⟨mul_pos hst_pos hABC, mul_pos (sub_pos.mpr hst_lt_one) hABC⟩

/-- **Opposite orientation along the shared interface chord**: `clipTriangleCorner` traverses
$P_{\mathrm{in}} \to P_{\mathrm{out}}$ on edge $1$ while `clipTriangleQuad` traverses
$P_{\mathrm{out}} \to P_{\mathrm{in}}$ on edge $3$, so their outward normal orientations sum to
zero ($\omega_{T_1, E} + \omega_{T_2, E} = 0$), matching `InterfaceCompatibleMesh`. -/
theorem clipTriangle_shared_chord_opposite_orient
    (A B C : EuclideanSpace ℝ (Fin 2)) (s t : ℝ) :
    outwardNormalRot (clipTriangleCorner A B C s t 2 - clipTriangleCorner A B C s t 1) +
      outwardNormalRot (clipTriangleQuad A B C s t 0 - clipTriangleQuad A B C s t 3) = 0 := by
  simp only [clipTriangleCorner_def, clipTriangleQuad_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons]
  rw [← map_add, sub_add_sub_cancel', sub_self, map_zero]

/-- **Global area conservation of `polymemb.clip`**: over any finite collection of uncut
background elements and clipped triangular elements, the sum of signed areas of the clipped mesh
equals the sum of signed areas of the background mesh $\mathcal{T}_{h,0}$. -/
theorem clippedMesh_total_signedArea_eq
    {ι_uncut ι_cut : Type*} [Fintype ι_uncut] [Fintype ι_cut]
    (uncutArea : ι_uncut → ℝ)
    (tri : ι_cut → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 2))
    (params : ι_cut → ℝ × ℝ) :
    (∑ i : ι_uncut, uncutArea i) +
      ∑ j : ι_cut,
        ((clipTriangleCorner (tri j).1 (tri j).2.1 (tri j).2.2 (params j).1 (params j).2).signedArea
            EuclideanGeometry.stdPlaneOrientation +
          (clipTriangleQuad (tri j).1 (tri j).2.1 (tri j).2.2 (params j).1 (params j).2).signedArea
            EuclideanGeometry.stdPlaneOrientation) =
      (∑ i : ι_uncut, uncutArea i) +
        ∑ j : ι_cut,
          (⟨![(tri j).1, (tri j).2.1, (tri j).2.2]⟩ :
            Polygon (EuclideanSpace ℝ (Fin 2)) 3).signedArea
            EuclideanGeometry.stdPlaneOrientation := by
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦
    signedArea_clipTriangle_add (tri j).1 (tri j).2.1 (tri j).2.2 (params j).1 (params j).2

end PolymembClipping

end Papers.arxiv_2610_18172

end
