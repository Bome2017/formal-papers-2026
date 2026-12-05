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

public import PaperLib.Analysis.StokesOseenExterior.Stokeslet.Fundamental
public import Papers.arxiv_2606_11273.MobilityFramework

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Piecewise-Nodal Basis Bridge and Concrete Two-Disk Stokeslet Witnesses

This module constructs the piecewise-nodal extension operator `piecewiseNodalBasisOp` and
concrete, non-degenerate two-disk planar Stokeslet witnesses establishing joint satisfiability and
homogeneous exterior Stokes PDE satisfaction for the Section 2 resistance and mobility basis
frameworks (`arXiv:2606.11273v1`).

## Main declarations

All declarations live in `Papers.arxiv_2606_11273`:

* `piecewiseNodalBasisOp`, `sampleNodalVel_piecewiseNodalBasisOp`,
  `isMobilityOneBody_piecewiseNodalBasisOp`, `isReproducingOneBody_piecewiseNodalBasisOp`,
  `isHomogeneousStokesOn_piecewiseNodalBasisOp`: piecewise-nodal basis bridge on exterior Stokes
  domains.
* `twoDiskCenters`, `twoDiskNodes`, `twoDiskNodes_on_circle_and_ne`, `twoDiskRigidLeftInv`,
  `twoDiskRigidLeftInv_mul_rigidBodyMatrix`, `centerStokesletOp`, `centerStokesletPress`,
  `isHomogeneousStokesOn_centerStokesletOp`, `pairBlendWeight`, `twoDiskResOp`, `twoDiskPairCorr`,
  `twoDiskMobMat`, `twoDiskMobOp`.
* `twoDiskResistanceWitness`, `twoDiskMobilityWitness`: joint intended-domain witnesses satisfying
  reproducing, rigid-body projection, pair-correction, collocation-identity, and exterior Stokes PDE
  conditions simultaneously on two disjoint unit disks.

## Source correspondence

* Section 2.1--2.2: `piecewiseNodalBasisOp`, `twoDiskResistanceWitness`,
  and `twoDiskMobilityWitness` instantiate `IsReproducingOneBody`, `IsBoundaryPairCorrection`,
  `IsNodalPairCorrection`, `IsMobilityOneBody`, and the identity pair/diagonal collocation blocks.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_11273

open Matrix Set TauCeti.PDE
open scoped ContDiff Gradient

section WitnessHelpers

private lemma isHomogeneousStokesOn_congr_mob {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    {ν : ℝ} {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p₁ p₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ∀ x ∈ Ω, u₁ x = u₂ x) (hp : ∀ x ∈ Ω, p₁ x = p₂ x)
    (h : IsHomogeneousStokesOn Ω ν u₁ p₁) : IsHomogeneousStokesOn Ω ν u₂ p₂ := by
  have hu_ev : ∀ x ∈ Ω, u₁ =ᶠ[nhds x] u₂ := fun x hx ↦
    Filter.eventually_of_mem (hΩ.mem_nhds hx) hu
  have hp_ev : ∀ x ∈ Ω, p₁ =ᶠ[nhds x] p₂ := fun x hx ↦
    Filter.eventually_of_mem (hΩ.mem_nhds hx) hp
  rw [isHomogeneousStokesOn_iff] at h
  rw [isHomogeneousStokesOn_iff, isClassicalStokesSolutionOn_iff]
  refine ⟨h.contDiffOn_vel.congr fun x hx ↦ (hu x hx).symm,
    h.differentiableOn_press.congr fun x hx ↦ (hp x hx).symm, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [pointwiseDiv_apply, (hu_ev x hx).symm.fderiv_eq, ← pointwiseDiv_apply]
    exact h.pointwiseDiv_eq_zero hx
  · have hΔ : Laplacian.laplacian u₂ x = Laplacian.laplacian u₁ x :=
      (InnerProductSpace.laplacian_congr_nhds (hu_ev x hx).symm).self_of_nhds
    have hgrad : ∇ p₂ x = ∇ p₁ x := by
      rw [gradient, (hp_ev x hx).symm.fderiv_eq, ← gradient]
    rw [stokesResidual_def, hΔ, hgrad, ← stokesResidual_def]
    exact h.stokesResidual_eq hx

private lemma isHomogeneousStokesOn_comp_sub_mob {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {ν : ℝ} {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : EuclideanSpace ℝ (Fin 2) → ℝ} (c : EuclideanSpace ℝ (Fin 2))
    (h : IsHomogeneousStokesOn ((fun y ↦ y - c) '' Ω) ν u p) :
    IsHomogeneousStokesOn Ω ν (fun y ↦ u (y - c)) (fun y ↦ p (y - c)) := by
  rw [isHomogeneousStokesOn_iff] at h
  have hsub_cont : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y - c) :=
    contDiff_id.sub contDiff_const
  have hcd_u : ContDiffOn ℝ 2 (fun y ↦ u (y - c)) Ω :=
    h.contDiffOn_vel.comp hsub_cont.contDiffOn fun y hy ↦ ⟨y, hy, rfl⟩
  have hdiff_p : DifferentiableOn ℝ (fun y ↦ p (y - c)) Ω :=
    h.differentiableOn_press.comp (differentiable_id.sub_const c).differentiableOn
      fun y hy ↦ ⟨y, hy, rfl⟩
  rw [isHomogeneousStokesOn_iff, isClassicalStokesSolutionOn_iff]
  refine ⟨hcd_u, hdiff_p, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have hy_img : y - c ∈ (fun z ↦ z - c) '' Ω := ⟨y, hy, rfl⟩
    have hfd : fderiv ℝ (fun z ↦ u (z - c)) y = fderiv ℝ u (y - c) := by
      have hc_eq : (fun z ↦ u (z - c)) = fun z ↦ u (z + (-c)) := by
        ext z; rw [sub_eq_add_neg]
      rw [hc_eq, fderiv_comp_add_right (𝕜 := ℝ) (f := u) (-c), sub_eq_add_neg]
    rw [pointwiseDiv_apply, hfd, ← pointwiseDiv_apply]
    exact h.pointwiseDiv_eq_zero hy_img
  · have hy_img : y - c ∈ (fun z ↦ z - c) '' Ω := ⟨y, hy, rfl⟩
    have hΔ : Laplacian.laplacian (fun z ↦ u (z - c)) y = Laplacian.laplacian u (y - c) := by
      have hc_eq : (fun z ↦ u (z - c)) = fun z ↦ u (z + (-c)) := by
        ext z; rw [sub_eq_add_neg]
      rw [hc_eq, congrFun (TauCeti.laplacian_comp_add_right u (-c)) y, sub_eq_add_neg]
    have hgrad : ∇ (fun z ↦ p (z - c)) y = ∇ p (y - c) := by
      have hc_eq : (fun z ↦ p (z - c)) = fun z ↦ p (z + (-c)) := by
        ext z; rw [sub_eq_add_neg]
      have hfd_add := fderiv_comp_add_right (𝕜 := ℝ) (f := p) (-c) (x := y)
      rw [gradient, hc_eq, hfd_add, sub_eq_add_neg, ← gradient]
    rw [stokesResidual_def, hΔ, hgrad, ← stokesResidual_def]
    exact h.stokesResidual_eq hy_img


end WitnessHelpers

/-! ### Piecewise-nodal basis bridge and non-degenerate two-disk Stokeslet witness -/

section ConcreteWitness

/-- Piecewise-nodal one-body velocity operator equal to $\mu_m + (\mathcal{R} \mu)_m$ at each
distinct coarse node $x = X_m$, and equal to the exterior operator $u_{\mathrm{ext}}[\mu](x)$
everywhere off the coarse nodes $\{X_0, \dots, X_{M-1}\}$. -/
def piecewiseNodalBasisOp {M : ℕ}
    (nodes : Fin M → EuclideanSpace ℝ (Fin 2))
    (R : Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ)
    (u_ext : (Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))) :
    (Fin M × Fin 2 → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) where
  toFun μ x :=
    (Set.range nodes)ᶜ.indicator (fun y ↦ u_ext μ y) x +
      ∑ m : Fin M, ({nodes m} : Set (EuclideanSpace ℝ (Fin 2))).indicator
        (fun _ ↦ WithLp.toLp 2 fun a ↦ μ (m, a) + (R *ᵥ μ) (m, a)) x
  map_add' μ₁ μ₂ := by
    ext x a
    simp only [map_add, Pi.add_apply, Matrix.mulVec_add, Set.indicator_apply, PiLp.add_apply,
      WithLp.ofLp_sum, Finset.sum_apply]
    have hsum_eq :
        (∑ m : Fin M, (if x ∈ ({nodes m} : Set (EuclideanSpace ℝ (Fin 2))) then
          WithLp.toLp 2 fun b ↦ μ₁ (m, b) + μ₂ (m, b) + ((R *ᵥ μ₁) (m, b) + (R *ᵥ μ₂) (m, b))
          else 0).ofLp a) =
        (∑ m : Fin M, (if x ∈ ({nodes m} : Set (EuclideanSpace ℝ (Fin 2))) then
          WithLp.toLp 2 fun b ↦ μ₁ (m, b) + (R *ᵥ μ₁) (m, b) else 0).ofLp a) +
        (∑ m : Fin M, (if x ∈ ({nodes m} : Set (EuclideanSpace ℝ (Fin 2))) then
          WithLp.toLp 2 fun b ↦ μ₂ (m, b) + (R *ᵥ μ₂) (m, b) else 0).ofLp a) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm : x ∈ ({nodes m} : Set (EuclideanSpace ℝ (Fin 2)))
      · simp [hm]; ring
      · simp [hm]
    rw [hsum_eq]
    by_cases hxr : x ∈ (Set.range nodes)ᶜ
    · simp [hxr]; ring
    · simp [hxr]
  map_smul' c μ := by
    ext x a
    simp only [map_smul, Pi.smul_apply, Matrix.mulVec_smul, Set.indicator_apply, PiLp.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    have hsum : ∀ m : Fin M,
        (if x ∈ ({nodes m} : Set (EuclideanSpace ℝ (Fin 2))) then
          WithLp.toLp 2 fun b ↦ c * μ (m, b) + c * (R *ᵥ μ) (m, b) else 0).ofLp a =
        c * (if x ∈ ({nodes m} : Set (EuclideanSpace ℝ (Fin 2))) then
          WithLp.toLp 2 fun b ↦ μ (m, b) + (R *ᵥ μ) (m, b) else 0).ofLp a := by
      intro m
      by_cases hm : x ∈ ({nodes m} : Set (EuclideanSpace ℝ (Fin 2)))
      · simp [hm]; ring
      · simp [hm]
    have hsum_eq :
        (∑ m : Fin M, (if x ∈ ({nodes m} : Set (EuclideanSpace ℝ (Fin 2))) then
          WithLp.toLp 2 fun b ↦ c * μ (m, b) + c * (R *ᵥ μ) (m, b) else 0).ofLp a) =
        c * (∑ m : Fin M, (if x ∈ ({nodes m} : Set (EuclideanSpace ℝ (Fin 2))) then
          WithLp.toLp 2 fun b ↦ μ (m, b) + (R *ᵥ μ) (m, b) else 0).ofLp a) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ hsum m
    rw [PiLp.add_apply, PiLp.add_apply, WithLp.ofLp_sum, WithLp.ofLp_sum, Finset.sum_apply,
      Finset.sum_apply, hsum_eq]
    by_cases hxr : x ∈ (Set.range nodes)ᶜ
    · simp [hxr]; ring
    · simp [hxr]

/-- Off the coarse nodes (`x ∉ Set.range nodes`), `piecewiseNodalBasisOp` coincides with `u_ext`. -/
theorem piecewiseNodalBasisOp_apply_of_notMem {M : ℕ}
    (nodes : Fin M → EuclideanSpace ℝ (Fin 2))
    (R : Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ)
    (u_ext : (Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))
    (μ : Fin M × Fin 2 → ℝ) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∉ Set.range nodes) :
    piecewiseNodalBasisOp nodes R u_ext μ x = u_ext μ x := by
  rw [piecewiseNodalBasisOp]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_of_mem (Set.mem_compl hx)]
  have hsum : ∑ m : Fin M, ({nodes m} : Set (EuclideanSpace ℝ (Fin 2))).indicator
      (fun _ ↦ WithLp.toLp 2 fun a ↦ μ (m, a) + (R *ᵥ μ) (m, a)) x = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ Set.indicator_of_notMem ?_ _
    intro hm; exact hx ⟨m, (Set.mem_singleton_iff.mp hm).symm⟩
  rw [hsum, add_zero]

/-- At each coarse node `nodes j` of an injective node family, `piecewiseNodalBasisOp` evaluates
to $\mu_j + (\mathcal{R} \mu)_j$. -/
theorem piecewiseNodalBasisOp_apply_node {M : ℕ}
    {nodes : Fin M → EuclideanSpace ℝ (Fin 2)} (hinj : Function.Injective nodes)
    (R : Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ)
    (u_ext : (Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))
    (μ : Fin M × Fin 2 → ℝ) (j : Fin M) :
    piecewiseNodalBasisOp nodes R u_ext μ (nodes j) =
      WithLp.toLp 2 fun a ↦ μ (j, a) + (R *ᵥ μ) (j, a) := by
  rw [piecewiseNodalBasisOp]
  simp only [LinearMap.coe_mk, AddHom.coe_mk,
    Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (Set.mem_range_self j)), zero_add]
  rw [Finset.sum_eq_single j]
  · exact Set.indicator_of_mem (Set.mem_singleton _) _
  · intro m _ hm
    exact Set.indicator_of_notMem (fun h ↦ hm (hinj (Set.mem_singleton_iff.mp h).symm)) _
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Sampling `piecewiseNodalBasisOp` at injective nodes recovers `μ + R *ᵥ μ`. -/
theorem sampleNodalVel_piecewiseNodalBasisOp {M : ℕ}
    {nodes : Fin M → EuclideanSpace ℝ (Fin 2)} (hinj : Function.Injective nodes)
    (R : Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ)
    (u_ext : (Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)))
    (μ : Fin M × Fin 2 → ℝ) :
    sampleNodalVel nodes (piecewiseNodalBasisOp nodes R u_ext μ) = μ + R *ᵥ μ := by
  ext ⟨j, a⟩
  rw [sampleNodalVel_apply, piecewiseNodalBasisOp_apply_node hinj]; rfl

/-- Every family of `piecewiseNodalBasisOp` with injective node sets satisfies
`IsMobilityOneBody`. -/
theorem isMobilityOneBody_piecewiseNodalBasisOp {P M : ℕ}
    {X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2)}
    (hinj : ∀ i : Fin P, Function.Injective (X i))
    (R_mat : Fin P → Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ)
    (u_ext : Fin P → (Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))) :
    IsMobilityOneBody X R_mat (fun i ↦ piecewiseNodalBasisOp (X i) (R_mat i) (u_ext i)) :=
  fun i μ ↦ sampleNodalVel_piecewiseNodalBasisOp (hinj i) (R_mat i) (u_ext i) μ

/-- When `R_mat = 0`, every family of `piecewiseNodalBasisOp` with injective node sets satisfies
`IsReproducingOneBody`. -/
theorem isReproducingOneBody_piecewiseNodalBasisOp {P M : ℕ}
    {X : Fin P → Fin M → EuclideanSpace ℝ (Fin 2)}
    (hinj : ∀ i : Fin P, Function.Injective (X i))
    (u_ext : Fin P → (Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))) :
    IsReproducingOneBody X (fun i ↦ piecewiseNodalBasisOp (X i) 0 (u_ext i)) :=
  (isMobilityOneBody_zero_iff (X := X) (φ := fun i ↦
    piecewiseNodalBasisOp (X i) 0 (u_ext i))).mp
    (isMobilityOneBody_piecewiseNodalBasisOp hinj 0 u_ext)

/-- On any open fluid domain $\Omega$ disjoint from `Set.range nodes`, `piecewiseNodalBasisOp`
solves the homogeneous classical Stokes equations whenever `u_ext μ` does. -/
theorem isHomogeneousStokesOn_piecewiseNodalBasisOp {M : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) {ν : ℝ}
    {nodes : Fin M → EuclideanSpace ℝ (Fin 2)} (hdisj : ∀ x ∈ Ω, x ∉ Set.range nodes)
    (R : Matrix (Fin M × Fin 2) (Fin M × Fin 2) ℝ)
    {u_ext : (Fin M × Fin 2 → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2) → ℝ} {μ : Fin M × Fin 2 → ℝ}
    (hsol : IsHomogeneousStokesOn Ω ν (u_ext μ) p) :
    IsHomogeneousStokesOn Ω ν (piecewiseNodalBasisOp nodes R u_ext μ) p :=
  isHomogeneousStokesOn_congr_mob hΩ
    (fun x hx ↦ (piecewiseNodalBasisOp_apply_of_notMem nodes R u_ext μ (hdisj x hx)).symm)
    (fun _ _ ↦ rfl) hsol

/-- Centers $(0, 0)$ and $(4, 0)$ of two disjoint unit disks in $\mathbb{R}^2$ (gap $2$). -/
def twoDiskCenters (i : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun a ↦
    match i.1, a.1 with
    | 0, 0 => 0
    | 0, 1 => 0
    | 1, 0 => 4
    | _, _ => 0

/-- Two distinct collocation nodes on each unit circle: $(1, 0), (0, 1)$ on disk $0$ and
$(5, 0), (4, 1)$ on disk $1$. -/
def twoDiskNodes (i j : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun a ↦
    match i.1, j.1, a.1 with
    | 0, 0, 0 => 1
    | 0, 0, 1 => 0
    | 0, 1, 0 => 0
    | 0, 1, 1 => 1
    | 1, 0, 0 => 5
    | 1, 0, 1 => 0
    | 1, 1, 0 => 4
    | _, _, _ => 1

/-- Both coarse nodes of each witness disk lie on its unit circle $\|x - c_i\| = 1$, and the two
nodes on each disk are distinct. -/
theorem twoDiskNodes_on_circle_and_ne (i : Fin 2) :
    twoDiskNodes i 0 ≠ twoDiskNodes i 1 ∧
      ∀ j : Fin 2, ‖twoDiskNodes i j - twoDiskCenters i‖ = 1 := by
  fin_cases i
  · constructor
    · intro h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp [twoDiskNodes] at h0
    · intro j
      fin_cases j <;>
        · rw [EuclideanSpace.norm_eq]
          simp [twoDiskNodes, twoDiskCenters, Fin.sum_univ_two]
  · constructor
    · intro h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simp [twoDiskNodes] at h0
    · intro j
      fin_cases j <;>
        · rw [EuclideanSpace.norm_eq]
          norm_num [twoDiskNodes, twoDiskCenters, Fin.sum_univ_two]

/-- Left-inverse matrix $W_i \in \mathbb{R}^{3 \times 4}$ satisfying $W_i B_i = I_3$ for the
two-node rigid-body matrix $B_i = \mathrm{rigidBodyMatrix}(X^{(i)}, c_i)$ on either unit
disk. -/
def twoDiskRigidLeftInv : Matrix (Fin 3) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun r ja ↦
    match r.1, ja.1.1, ja.2.1 with
    | 0, 0, 0 => 1
    | 1, 1, 1 => 1
    | 2, 0, 1 => 1
    | 2, 1, 1 => -1
    | _, _, _ => 0

/-- $W_i \cdot \mathrm{rigidBodyMatrix}(X^{(i)}, c_i) = I_3$ on each witness disk, yielding
an explicit rank-$3$ rigid-body projection matrix $\mathcal{R}^{(i)} = B_i W_i$. -/
theorem twoDiskRigidLeftInv_mul_rigidBodyMatrix (i : Fin 2) :
    twoDiskRigidLeftInv * rigidBodyMatrix (twoDiskNodes i) (twoDiskCenters i) = 1 := by
  fin_cases i
  · ext r s
    fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        twoDiskRigidLeftInv, twoDiskCenters, twoDiskNodes]
  · ext r s
    fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        twoDiskRigidLeftInv, twoDiskCenters, twoDiskNodes]
    norm_num

/-- Interior planar Stokeslet linear operator placing a single point force
$F(\mu) = (\mu_{(0, 0)}, \mu_{(0, 1)})$ at disk center $c_i$ with viscosity $\nu > 0$. -/
def centerStokesletOp (ν : ℝ) (c : EuclideanSpace ℝ (Fin 2)) :
    (Fin 2 × Fin 2 → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) where
  toFun μ x := planarStokesletVel ν (WithLp.toLp 2 fun a ↦ μ (0, a)) (x - c)
  map_add' μ₁ μ₂ := by
    ext x a
    have hF : (WithLp.toLp 2 fun b ↦ (μ₁ + μ₂) (0, b)) =
        (WithLp.toLp 2 fun b ↦ μ₁ (0, b)) + (WithLp.toLp 2 fun b ↦ μ₂ (0, b)) := by
      ext b; rfl
    rw [hF, planarStokesletVel_add_force]; rfl
  map_smul' c_sc μ := by
    ext x a
    have hF : (WithLp.toLp 2 fun b ↦ (c_sc • μ) (0, b)) =
        c_sc • (WithLp.toLp 2 fun b ↦ μ (0, b)) := by
      ext b; rfl
    rw [hF, planarStokesletVel_smul_force]; rfl

/-- Exterior Stokeslet pressure associated with `centerStokesletOp`. -/
def centerStokesletPress (c : EuclideanSpace ℝ (Fin 2)) (μ : Fin 2 × Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  stokesletPress 2 (WithLp.toLp 2 fun a ↦ μ (0, a)) (x - c)

/-- On the exterior $\mathbb{R}^2 \setminus \overline{B_1(c)}$ of the unit disk centered at $c$,
`(centerStokesletOp ν c μ, centerStokesletPress c μ)` solves the homogeneous classical Stokes
equations for every $\nu > 0$. -/
theorem isHomogeneousStokesOn_centerStokesletOp {ν : ℝ} (hν : 0 < ν)
    (c : EuclideanSpace ℝ (Fin 2)) (μ : Fin 2 × Fin 2 → ℝ) :
    IsHomogeneousStokesOn (closure (Metric.ball c 1))ᶜ ν
      (centerStokesletOp ν c μ) (centerStokesletPress c μ) := by
  refine isHomogeneousStokesOn_comp_sub_mob c ?_
  refine (isHomogeneousStokesOn_planarStokesletVel hν _).mono ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [Set.mem_compl_iff, Set.mem_singleton_iff, sub_eq_zero]
  rintro rfl
  exact hy (subset_closure (Metric.mem_ball_self zero_lt_one))

/-- Smooth scalar cutoff weight vanishing on $\|x - c_1\| = 1$ and equal to $1$ on
$\|x - c_2\| = 1$ for centers $c_1 \ne c_2$ of disjoint unit circles. -/
def pairBlendWeight (c₁ c₂ x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (‖x - c₁‖ ^ 2 - 1) / ((‖x - c₁‖ ^ 2 - 1) + (‖x - c₂‖ ^ 2 - 1))

private lemma pairBlendWeight_on_first {c₁ c₂ x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x - c₁‖ = 1) : pairBlendWeight c₁ c₂ x = 0 := by
  simp [pairBlendWeight, hx]

private lemma pairBlendWeight_on_second {c₁ c₂ x : EuclideanSpace ℝ (Fin 2)}
    (hc : 2 < ‖c₁ - c₂‖) (hx : ‖x - c₂‖ = 1) : pairBlendWeight c₁ c₂ x = 1 := by
  have hnorm : c₁ - c₂ = (c₁ - x) - (c₂ - x) := by abel
  have hle : ‖c₁ - c₂‖ ≤ ‖x - c₁‖ + ‖x - c₂‖ := by
    calc ‖c₁ - c₂‖ = ‖(c₁ - x) - (c₂ - x)‖ := by rw [hnorm]
      _ ≤ ‖c₁ - x‖ + ‖c₂ - x‖ := norm_sub_le (c₁ - x) (c₂ - x)
      _ = ‖x - c₁‖ + ‖x - c₂‖ := by rw [norm_sub_rev x c₁, norm_sub_rev x c₂]
  have h1 : 1 < ‖x - c₁‖ := by linarith
  have hne : ‖x - c₁‖ ^ 2 - 1 ≠ 0 := by nlinarith
  simp [pairBlendWeight, hx, div_self hne]

/-- One-body resistance operator on witness disk $i$ built via `piecewiseNodalBasisOp`. -/
def twoDiskResOp (ν : ℝ) (i : Fin 2) :
    (Fin 2 × Fin 2 → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
  piecewiseNodalBasisOp (twoDiskNodes i) 0 (centerStokesletOp ν (twoDiskCenters i))

/-- Pairwise Dirichlet correction operator on witness disks $(i, k)$ scaling `twoDiskResOp ν i`
by `-pairBlendWeight`. -/
def twoDiskPairCorr (ν : ℝ) (i k : Fin 2) :
    (Fin 2 × Fin 2 → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) where
  toFun μ x := -(pairBlendWeight (twoDiskCenters i) (twoDiskCenters k) x • twoDiskResOp ν i μ x)
  map_add' μ₁ μ₂ := by ext x a; simp [map_add, smul_add, add_comm]
  map_smul' c μ := by ext x a; simp [map_smul, smul_comm c]

theorem twoDiskPairCorr_apply (ν : ℝ) (i k : Fin 2) (μ : Fin 2 × Fin 2 → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    twoDiskPairCorr ν i k μ x =
      -(pairBlendWeight (twoDiskCenters i) (twoDiskCenters k) x • twoDiskResOp ν i μ x) := rfl

private lemma pairBlendWeight_on_first_zero_of_mem_sphere {c₁ c₂ x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.sphere c₁ 1) : pairBlendWeight c₁ c₂ x = 0 :=
  pairBlendWeight_on_first (Metric.mem_sphere.mp hx)

private lemma pairBlendWeight_on_second_one_of_mem_sphere {c₁ c₂ x : EuclideanSpace ℝ (Fin 2)}
    (hc : 2 < ‖c₁ - c₂‖) (hx : x ∈ Metric.sphere c₂ 1) : pairBlendWeight c₁ c₂ x = 1 :=
  pairBlendWeight_on_second hc (Metric.mem_sphere.mp hx)

private lemma twoDiskPairCorr_isBoundaryPairCorrection (ν : ℝ) {i k : Fin 2}
    (hdist : 2 < ‖twoDiskCenters i - twoDiskCenters k‖) :
    IsBoundaryPairCorrection (Metric.sphere (twoDiskCenters i) 1)
      (Metric.sphere (twoDiskCenters k) 1) (twoDiskResOp ν i) (twoDiskPairCorr ν i k) := by
  refine isBoundaryPairCorrection_iff.mpr ⟨fun μ x hx ↦ ?_, fun μ x hx ↦ ?_⟩
  · rw [twoDiskPairCorr_apply,
      pairBlendWeight_on_first_zero_of_mem_sphere hx, zero_smul, neg_zero]
  · rw [twoDiskPairCorr_apply,
      pairBlendWeight_on_second_one_of_mem_sphere hdist hx, one_smul]

private lemma twoDiskNodes_injective (i : Fin 2) : Function.Injective (twoDiskNodes i) := by
  intro j₁ j₂ hj; fin_cases j₁ <;> fin_cases j₂
  · rfl
  · exact absurd hj (twoDiskNodes_on_circle_and_ne i).1
  · exact absurd hj.symm (twoDiskNodes_on_circle_and_ne i).1
  · rfl

private lemma twoDiskNodes_notMem_exterior_ball (i : Fin 2)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ (closure (⋃ k : Fin 2, Metric.ball (twoDiskCenters k) 1))ᶜ) :
    x ∉ Set.range (twoDiskNodes i) := by
  rintro ⟨j, hj⟩
  apply hx
  refine closure_mono (Set.subset_iUnion (fun k ↦ Metric.ball (twoDiskCenters k) 1) i) ?_
  rw [closure_ball _ one_ne_zero, Metric.mem_closedBall, dist_eq_norm, ← hj,
    (twoDiskNodes_on_circle_and_ne i).2 j]

private lemma twoDiskResOp_isHomogeneousStokesOn {ν : ℝ} (hν : 0 < ν)
    (μ : Fin 2 → Fin 2 × Fin 2 → ℝ) :
    IsHomogeneousStokesOn (closure (⋃ i : Fin 2, Metric.ball (twoDiskCenters i) 1))ᶜ ν
      (oneBodyFlow (twoDiskResOp ν) μ)
      (fun x ↦ ∑ i : Fin 2, centerStokesletPress (twoDiskCenters i) (μ i) x) := by
  refine isHomogeneousStokesOn_oneBodyFlow_exterior
    (body := fun i : Fin 2 ↦ Metric.ball (twoDiskCenters i) 1)
    (pφ := fun i νμ ↦ centerStokesletPress (twoDiskCenters i) νμ) fun i ↦ ?_
  refine isHomogeneousStokesOn_piecewiseNodalBasisOp isClosed_closure.isOpen_compl ?_ 0
    (isHomogeneousStokesOn_centerStokesletOp hν (twoDiskCenters i) (μ i))
  intro x hx ⟨j, hj⟩
  apply hx
  rw [closure_ball _ one_ne_zero, Metric.mem_closedBall, dist_eq_norm, ← hj,
    (twoDiskNodes_on_circle_and_ne i).2 j]

private lemma twoDisk_dist_centers_01 : 2 < ‖twoDiskCenters 0 - twoDiskCenters 1‖ := by
  have hnorm : ‖twoDiskCenters 0 - twoDiskCenters 1‖ = 4 := by
    rw [EuclideanSpace.norm_eq]; simp [twoDiskCenters, Fin.sum_univ_two]
  linarith

private lemma twoDisk_dist_centers_10 : 2 < ‖twoDiskCenters 1 - twoDiskCenters 0‖ := by
  rw [norm_sub_rev]; exact twoDisk_dist_centers_01

private lemma twoDiskResOp_reproducing (ν : ℝ) :
    IsReproducingOneBody twoDiskNodes (twoDiskResOp ν) :=
  isReproducingOneBody_piecewiseNodalBasisOp twoDiskNodes_injective
    (fun i ↦ centerStokesletOp ν (twoDiskCenters i))

private lemma twoDiskPairCorr_nodal_01 (ν : ℝ) :
    IsNodalPairCorrection twoDiskNodes (twoDiskResOp ν) (twoDiskPairCorr ν) 0 1 := by
  have hcorr := twoDiskPairCorr_isBoundaryPairCorrection ν twoDisk_dist_centers_01
  exact isNodalPairCorrection_of_isBoundaryPairCorrection
    (X := twoDiskNodes) (B_i := Metric.sphere (twoDiskCenters 0) 1)
    (B_k := Metric.sphere (twoDiskCenters 1) 1) (φ := twoDiskResOp ν) (η := twoDiskPairCorr ν)
    (i := 0) (k := 1)
    (fun j ↦ Metric.mem_sphere.mpr ((twoDiskNodes_on_circle_and_ne 0).2 j))
    (fun j ↦ Metric.mem_sphere.mpr ((twoDiskNodes_on_circle_and_ne 1).2 j)) hcorr

private lemma twoDiskPairCorr_nodal_10 (ν : ℝ) :
    IsNodalPairCorrection twoDiskNodes (twoDiskResOp ν) (twoDiskPairCorr ν) 1 0 := by
  have hcorr := twoDiskPairCorr_isBoundaryPairCorrection ν twoDisk_dist_centers_10
  exact isNodalPairCorrection_of_isBoundaryPairCorrection
    (X := twoDiskNodes) (B_i := Metric.sphere (twoDiskCenters 1) 1)
    (B_k := Metric.sphere (twoDiskCenters 0) 1) (φ := twoDiskResOp ν) (η := twoDiskPairCorr ν)
    (i := 1) (k := 0)
    (fun j ↦ Metric.mem_sphere.mpr ((twoDiskNodes_on_circle_and_ne 1).2 j))
    (fun j ↦ Metric.mem_sphere.mpr ((twoDiskNodes_on_circle_and_ne 0).2 j)) hcorr

/-- Rank-$3$ rigid-body velocity projection matrix $\mathcal{R}^{(i)} = B_i W_i$ on witness disk
$i$. -/
def twoDiskMobMat (i : Fin 2) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  rigidBodyMatrix (twoDiskNodes i) (twoDiskCenters i) * twoDiskRigidLeftInv

/-- One-body mobility operator on witness disk $i$ built via `piecewiseNodalBasisOp`. -/
def twoDiskMobOp (ν : ℝ) (i : Fin 2) :
    (Fin 2 × Fin 2 → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :=
  piecewiseNodalBasisOp (twoDiskNodes i) (twoDiskMobMat i) (centerStokesletOp ν (twoDiskCenters i))

/-- **Concrete non-degenerate two-disk resistance witness.** On the two disjoint unit disks
$\Omega^{(0)} = B_1((0, 0))$ and $\Omega^{(1)} = B_1((4, 0))$ with distinct coarse boundary nodes
`twoDiskNodes`, `twoDiskResOp` and `twoDiskPairCorr` simultaneously satisfy
`IsReproducingOneBody`, `IsBoundaryPairCorrection`, `IsNodalPairCorrection`, identity
$4M \times 4M$ two-body collocation (`twoBodyCollocMatrix ... = 1`), and homogeneous Stokes PDE
satisfaction on $\mathbb{R}^2 \setminus \overline{\Omega^{(0)} \cup \Omega^{(1)}}$. -/
theorem twoDiskResistanceWitness {ν : ℝ} (hν : 0 < ν) :
    let body : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦ Metric.ball (twoDiskCenters i) 1
    let contacts : Fin 2 → Finset (Fin 2) := fun i ↦ if i = 0 then {1} else {0}
    IsReproducingOneBody twoDiskNodes (twoDiskResOp ν) ∧
      IsBoundaryPairCorrection (Metric.sphere (twoDiskCenters 0) 1)
        (Metric.sphere (twoDiskCenters 1) 1) (twoDiskResOp ν 0) (twoDiskPairCorr ν 0 1) ∧
      IsBoundaryPairCorrection (Metric.sphere (twoDiskCenters 1) 1)
        (Metric.sphere (twoDiskCenters 0) 1) (twoDiskResOp ν 1) (twoDiskPairCorr ν 1 0) ∧
      IsNodalPairCorrection twoDiskNodes (twoDiskResOp ν) (twoDiskPairCorr ν) 0 1 ∧
      IsNodalPairCorrection twoDiskNodes (twoDiskResOp ν) (twoDiskPairCorr ν) 1 0 ∧
      twoBodyCollocMatrix twoDiskNodes contacts (twoDiskResOp ν) (twoDiskPairCorr ν) = 1 ∧
      ∀ μ : Fin 2 → Fin 2 × Fin 2 → ℝ,
        IsHomogeneousStokesOn (closure (⋃ i : Fin 2, body i))ᶜ ν
          (oneBodyFlow (twoDiskResOp ν) μ)
          (fun x ↦ ∑ i : Fin 2, centerStokesletPress (twoDiskCenters i) (μ i) x) := by
  intro body contacts
  have hc0 : contacts 0 = {1} := by simp [contacts]
  have hc1 : contacts 1 = {0} := by simp [contacts]
  refine ⟨twoDiskResOp_reproducing ν,
    twoDiskPairCorr_isBoundaryPairCorrection ν twoDisk_dist_centers_01,
    twoDiskPairCorr_isBoundaryPairCorrection ν twoDisk_dist_centers_10,
    twoDiskPairCorr_nodal_01 ν, twoDiskPairCorr_nodal_10 ν, ?_,
    fun μ ↦ twoDiskResOp_isHomogeneousStokesOn hν μ⟩
  exact twoBodyCollocMatrix_fin_two_eq_one (X := twoDiskNodes) (contacts := contacts)
    (φ := twoDiskResOp ν) (η := twoDiskPairCorr ν) hc0 hc1
    (twoDiskResOp_reproducing ν) (twoDiskPairCorr_nodal_01 ν) (twoDiskPairCorr_nodal_10 ν)

/-- **Concrete non-degenerate two-disk mobility witness.** On the same two disjoint unit disks with
$M = 2$ nodes per disk ($2M = 4 \ge 3$), `twoDiskMobOp` with `twoDiskMobMat` achieves exact rank
$3$, maps onto the full $3$-dimensional rigid-body velocity subspace, satisfies
`IsMobilityOneBody`, yields identity diagonal blocks in `mobilityOneBodyCollocMatrix`, and solves
the homogeneous Stokes equations on $\mathbb{R}^2 \setminus \overline{\Omega^{(0)} \cup
\Omega^{(1)}}$. -/
theorem twoDiskMobilityWitness {ν : ℝ} (hν : 0 < ν) :
    let body : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦ Metric.ball (twoDiskCenters i) 1
    (∀ i : Fin 2, (twoDiskMobMat i).rank = 3 ∧
      LinearMap.range (twoDiskMobMat i).mulVecLin =
        LinearMap.range (rigidBodyMatrix (twoDiskNodes i) (twoDiskCenters i)).mulVecLin) ∧
      IsMobilityOneBody twoDiskNodes twoDiskMobMat (twoDiskMobOp ν) ∧
      (∀ i : Fin 2, (mobilityOneBodyCollocMatrix twoDiskNodes twoDiskMobMat
        (twoDiskMobOp ν)).submatrix (Prod.mk i) (Prod.mk i) = 1) ∧
      ∀ μ : Fin 2 → Fin 2 × Fin 2 → ℝ,
        IsHomogeneousStokesOn (closure (⋃ i : Fin 2, body i))ᶜ ν
          (mobilityOneBodyFlow (twoDiskMobOp ν)
            (fun i _ ↦ centerStokesletOp ν (twoDiskCenters i) (μ i)) μ 0)
          (fun x ↦ ∑ i : Fin 2, centerStokesletPress (twoDiskCenters i) (μ i) x +
            ∑ i : Fin 2, centerStokesletPress (twoDiskCenters i) (μ i) x) := by
  intro body
  have hrank : ∀ i : Fin 2, (twoDiskMobMat i).rank = 3 ∧
      LinearMap.range (twoDiskMobMat i).mulVecLin =
        LinearMap.range (rigidBodyMatrix (twoDiskNodes i) (twoDiskCenters i)).mulVecLin :=
    fun i ↦ rank_eq_three_and_range_eq_of_mul_eq_one rfl
      (twoDiskRigidLeftInv_mul_rigidBodyMatrix i)
  have hmob : IsMobilityOneBody twoDiskNodes twoDiskMobMat (twoDiskMobOp ν) :=
    isMobilityOneBody_piecewiseNodalBasisOp twoDiskNodes_injective twoDiskMobMat
      (fun i ↦ centerStokesletOp ν (twoDiskCenters i))
  have hdiag : ∀ i : Fin 2,
      (mobilityOneBodyCollocMatrix twoDiskNodes twoDiskMobMat (twoDiskMobOp ν)).submatrix
        (Prod.mk i) (Prod.mk i) = 1 :=
    fun i ↦ submatrix_mobilityOneBodyCollocMatrix_diag_eq_one hmob i
  refine ⟨hrank, hmob, hdiag, fun μ ↦ ?_⟩
  have hopen : IsOpen (closure (⋃ i : Fin 2, body i))ᶜ := isClosed_closure.isOpen_compl
  have hmono : ∀ i : Fin 2,
      (closure (⋃ k : Fin 2, body k))ᶜ ⊆ (closure (body i))ᶜ :=
    fun i ↦ compl_subset_compl.mpr (closure_mono (subset_iUnion body i))
  exact isHomogeneousStokesOn_mobilityOneBodyFlow (P := 2) (M := 2) hopen
    (pφ := fun i νμ ↦ centerStokesletPress (twoDiskCenters i) νμ)
    (pC := fun i _ ↦ centerStokesletPress (twoDiskCenters i) (μ i))
    (fun i ↦ isHomogeneousStokesOn_piecewiseNodalBasisOp hopen
      (fun x hx ↦ twoDiskNodes_notMem_exterior_ball i hx) (twoDiskMobMat i)
      ((isHomogeneousStokesOn_centerStokesletOp hν (twoDiskCenters i) (μ i)).mono (hmono i)))
    (fun i ↦ (isHomogeneousStokesOn_centerStokesletOp hν (twoDiskCenters i) (μ i)).mono
      (hmono i))

end ConcreteWitness

end Papers.arxiv_2606_11273
