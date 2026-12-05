module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: India J. Allan, Dmitriy Y. Anistratov,
   "Second-Moment Method for Transport Problems with Anisotropic Scattering", arXiv:2607.03967,
   https://arxiv.org/abs/2607.03967. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Defs.Basic
public import Papers.arxiv_2607_03967.LLDDiscretization
public import Papers.arxiv_2607_03967.SphericalScattering

import Mathlib.Algebra.BigOperators.Fin

/-!
# Equivalence of Discrete LLD Nonlinear Second-Moment and $S_N$ Transport Systems

Completes the discrete LLD theoretical analysis in `arXiv:2607.03967v2` (Section 3):

- **Linearity of LOSM face traces**: subtraction identities `losmFaceCurrent_sub` and
  `losmFaceScalarFluxLO_sub` showing that high-order boundary and interface closures cancel in
  differences of consistent LOSM face traces.
- **Discrete LLD pure-absorber $P_1$ energy identity and uniqueness**: discrete sum-of-squares
  energy balance across boundary faces, interior cell interfaces, and lumped cell mass matrices,
  implying uniqueness ($\delta\boldsymbol{\phi} = 0$, $\delta\boldsymbol{J} = 0$) whenever
  $\sigma_{t,i} > 0$.
- **Discrete coupled NSM $\iff$ discrete $S_N$-LLD BTE equivalence**: proof that any solution of the
  coupled high-order LLD and discrete LOSM equations with $\sigma_{t,i} > 0$ and quadrature
  orthogonality to the truncated $P_2$ scattering residual satisfies $\boldsymbol{\phi}_i =
  \boldsymbol{\phi}_i[\psi]$ and $\boldsymbol{J}_i = \boldsymbol{J}_i[\psi]$, establishing full
  equivalence with the direct discrete-ordinates LLD Boltzmann transport equation.
- **Discrete NSM outer-iteration fixed-point equivalence**: state representation
  `DiscreteNSMIterState`, single-step transition relation `HoldsDiscreteNSMIterStep`, proof that any
  fixed point solves `HoldsDiscreteBTELLD`, and a non-vacuity witness on a non-uniform 2-cell mesh
  with $S_2$ Gauss-Legendre quadrature.

## Main declarations

- Trace linearity: `losmFaceCurrentLO_sub`, `losmFaceCurrent_sub`, `losmFaceScalarFluxLO_sub`.
- Discrete pure-absorber $P_1$ energy & uniqueness: `HoldsDiscretePureAbsorberP1`,
  `discretePureAbsorberP1_energy_identity`, `discretePureAbsorberP1_eq_zero`.
- Discrete NSM / BTE equivalence: `discreteNSM_moments_eq`, `discreteNSM_iff_discreteBTE`.
- Discrete fixed-point iteration: `DiscreteNSMIterState`, `DiscreteNSMIterState.ofFlux`,
  `HoldsDiscreteNSMIterStep`, `discreteNSMFixedPoint_implies_discreteNSM`,
  `discreteNSMFixedPoint_implies_discreteBTE`, `benchmark_holdsDiscreteNSMIterStep`.

## Source correspondence

- `arXiv:2607.03967v2`, Section 2 (Algorithm 1) and Section 3, Eqs. (18)–(26).

## Formalization Notes

None beyond those documented in `Papers/arxiv_2607_03967/LLDDiscretization.lean`.
-/

@[expose] public section

noncomputable section

open scoped Matrix Real

namespace Papers.arxiv_2607_03967

section LOSMTraceLinearity

/-- Linearity of the low-order half-range $P_1$ cell-face current trace `losmFaceCurrentLO` under
differences. -/
theorem losmFaceCurrentLO_sub {nx : ℕ} (φ₁ J₁ φ₂ J₂ : Fin nx → Fin 2 → ℝ)
    (i : Fin nx) (α : Fin 2) :
    losmFaceCurrentLO φ₁ J₁ i α - losmFaceCurrentLO φ₂ J₂ i α =
      losmFaceCurrentLO (fun k β ↦ φ₁ k β - φ₂ k β) (fun k β ↦ J₁ k β - J₂ k β) i α := by
  rw [losmFaceCurrentLO_def, losmFaceCurrentLO_def, losmFaceCurrentLO_def]
  split_ifs <;> ring

/-- Linearity of the total consistent LOSM cell-face current trace `losmFaceCurrent` under
differences of $(\boldsymbol{\phi}, \boldsymbol{J})$ at fixed angular flux $\psi$: the nonlinear
high-order boundary and interface closure `losmFaceCurrentClosure` cancels identically. -/
theorem losmFaceCurrent_sub (quad : AngularQuadrature) {nx : ℕ}
    (ψInPos ψInNeg : Fin quad.nmu → ℝ) (φ₁ J₁ φ₂ J₂ : Fin nx → Fin 2 → ℝ)
    (ψ : Fin quad.nmu → Fin nx → Fin 2 → ℝ) (i : Fin nx) (α : Fin 2) :
    losmFaceCurrent quad ψInPos ψInNeg φ₁ J₁ ψ i α -
      losmFaceCurrent quad ψInPos ψInNeg φ₂ J₂ ψ i α =
      losmFaceCurrentLO (fun k β ↦ φ₁ k β - φ₂ k β) (fun k β ↦ J₁ k β - J₂ k β) i α := by
  rw [losmFaceCurrent_def, losmFaceCurrent_def, add_sub_add_right_eq_sub, losmFaceCurrentLO_sub]

/-- Linearity of the low-order half-range $P_1$ cell-face scalar flux trace `losmFaceScalarFluxLO`
under differences. -/
theorem losmFaceScalarFluxLO_sub {nx : ℕ} (φ₁ J₁ φ₂ J₂ : Fin nx → Fin 2 → ℝ)
    (i : Fin nx) (α : Fin 2) :
    losmFaceScalarFluxLO φ₁ J₁ i α - losmFaceScalarFluxLO φ₂ J₂ i α =
      losmFaceScalarFluxLO (fun k β ↦ φ₁ k β - φ₂ k β) (fun k β ↦ J₁ k β - J₂ k β) i α := by
  rw [losmFaceScalarFluxLO_def, losmFaceScalarFluxLO_def, losmFaceScalarFluxLO_def]
  split_ifs <;> ring

end LOSMTraceLinearity

section DiscretePureAbsorberP1

/-- Homogeneous discrete LLD pure-absorber $P_1$ system on `mesh` with vacuum half-range Marshak
boundary conditions and cellwise total cross section `σt`. -/
def HoldsDiscretePureAbsorberP1 (mesh : SpatialMesh) (σt : Fin mesh.nx → ℝ)
    (δφ δJ : Fin mesh.nx → Fin 2 → ℝ) : Prop :=
  (∀ i, lldBoundaryMatrix *ᵥ losmFaceCurrentLO δφ δJ i + lldInteriorMatrix *ᵥ δJ i +
      (cellWidth mesh i * σt i) • (lldMassMatrix *ᵥ δφ i) = 0) ∧
  (∀ i, lldBoundaryMatrix *ᵥ losmFaceScalarFluxLO δφ δJ i + lldInteriorMatrix *ᵥ δφ i +
      (3 * cellWidth mesh i * σt i) • (lldMassMatrix *ᵥ δJ i) = 0)

/-- Characterization of `HoldsDiscretePureAbsorberP1`. -/
@[simp] theorem HoldsDiscretePureAbsorberP1_iff (mesh : SpatialMesh) (σt : Fin mesh.nx → ℝ)
    (δφ δJ : Fin mesh.nx → Fin 2 → ℝ) :
    HoldsDiscretePureAbsorberP1 mesh σt δφ δJ ↔
      (∀ i, lldBoundaryMatrix *ᵥ losmFaceCurrentLO δφ δJ i + lldInteriorMatrix *ᵥ δJ i +
          (cellWidth mesh i * σt i) • (lldMassMatrix *ᵥ δφ i) = 0) ∧
      (∀ i, lldBoundaryMatrix *ᵥ losmFaceScalarFluxLO δφ δJ i + lldInteriorMatrix *ᵥ δφ i +
          (3 * cellWidth mesh i * σt i) • (lldMassMatrix *ᵥ δJ i) = 0) :=
  Iff.rfl

private theorem discretePureAbsorberP1_cell_identity (mesh : SpatialMesh) (σt : Fin mesh.nx → ℝ)
    (δφ δJ : Fin mesh.nx → Fin 2 → ℝ) (i : Fin mesh.nx)
    (h0 : lldBoundaryMatrix *ᵥ losmFaceCurrentLO δφ δJ i + lldInteriorMatrix *ᵥ δJ i +
      (cellWidth mesh i * σt i) • (lldMassMatrix *ᵥ δφ i) = 0)
    (h1 : lldBoundaryMatrix *ᵥ losmFaceScalarFluxLO δφ δJ i + lldInteriorMatrix *ᵥ δφ i +
      (3 * cellWidth mesh i * σt i) • (lldMassMatrix *ᵥ δJ i) = 0) :
    (δφ i 0 * δJ i 0 - δφ i 0 * losmFaceCurrentLO δφ δJ i 0 -
        δJ i 0 * losmFaceScalarFluxLO δφ δJ i 0) +
      (-δφ i 1 * δJ i 1 + δφ i 1 * losmFaceCurrentLO δφ δJ i 1 +
        δJ i 1 * losmFaceScalarFluxLO δφ δJ i 1) +
      (cellWidth mesh i * σt i / 2) *
        (δφ i 0 ^ 2 + δφ i 1 ^ 2 + 3 * δJ i 0 ^ 2 + 3 * δJ i 1 ^ 2) = 0 := by
  have d0 : dotProduct (δφ i) (lldBoundaryMatrix *ᵥ losmFaceCurrentLO δφ δJ i +
      lldInteriorMatrix *ᵥ δJ i + (cellWidth mesh i * σt i) • (lldMassMatrix *ᵥ δφ i)) = 0 := by
    rw [h0, dotProduct_zero]
  have d1 : dotProduct (δJ i) (lldBoundaryMatrix *ᵥ losmFaceScalarFluxLO δφ δJ i +
      lldInteriorMatrix *ᵥ δφ i + (3 * cellWidth mesh i * σt i) • (lldMassMatrix *ᵥ δJ i)) =
      0 := by
    rw [h1, dotProduct_zero]
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_lldBoundaryMatrix,
    dotProduct_lldMassMatrix_self] at d0 d1
  have hsymm := dotProduct_lldInteriorMatrix_symm (δφ i) (δJ i)
  linear_combination d0 + d1 - hsymm

private theorem left_boundary_face_energy {n : ℕ} (δφ δJ : Fin (n + 1) → Fin 2 → ℝ) :
    δφ 0 0 * δJ 0 0 - δφ 0 0 * losmFaceCurrentLO δφ δJ 0 0 -
      δJ 0 0 * losmFaceScalarFluxLO δφ δJ 0 0 =
      (1 / 4 : ℝ) * δφ 0 0 ^ 2 + (3 / 4 : ℝ) * δJ 0 0 ^ 2 := by
  rw [losmFaceCurrentLO_def, losmFaceScalarFluxLO_def]
  simp only [↓reduceIte, Fin.val_zero]
  ring

private theorem right_boundary_face_energy {n : ℕ} (δφ δJ : Fin (n + 1) → Fin 2 → ℝ) :
    -δφ (Fin.last n) 1 * δJ (Fin.last n) 1 +
      δφ (Fin.last n) 1 * losmFaceCurrentLO δφ δJ (Fin.last n) 1 +
      δJ (Fin.last n) 1 * losmFaceScalarFluxLO δφ δJ (Fin.last n) 1 =
      (1 / 4 : ℝ) * δφ (Fin.last n) 1 ^ 2 + (3 / 4 : ℝ) * δJ (Fin.last n) 1 ^ 2 := by
  have hnot : ¬ ((Fin.last n : Fin (n + 1)).val + 1 < n + 1) := by simp
  rw [losmFaceCurrentLO_def, losmFaceScalarFluxLO_def]
  simp only [one_ne_zero, ↓reduceIte, dite_eq_right hnot]
  ring

private theorem interior_face_energy {n : ℕ} (δφ δJ : Fin (n + 1) → Fin 2 → ℝ) (i : Fin n) :
    (-δφ i.castSucc 1 * δJ i.castSucc 1 +
        δφ i.castSucc 1 * losmFaceCurrentLO δφ δJ i.castSucc 1 +
        δJ i.castSucc 1 * losmFaceScalarFluxLO δφ δJ i.castSucc 1) +
      (δφ i.succ 0 * δJ i.succ 0 - δφ i.succ 0 * losmFaceCurrentLO δφ δJ i.succ 0 -
        δJ i.succ 0 * losmFaceScalarFluxLO δφ δJ i.succ 0) =
      (1 / 4 : ℝ) * (δφ i.castSucc 1 - δφ i.succ 0) ^ 2 +
        (3 / 4 : ℝ) * (δJ i.castSucc 1 - δJ i.succ 0) ^ 2 := by
  have hne0 : (i.succ : Fin (n + 1)).val ≠ 0 := Nat.add_one_ne_zero i.val
  have hlt : (i.castSucc : Fin (n + 1)).val + 1 < n + 1 := by simp [Fin.val_castSucc]
  rw [losmFaceCurrentLO_def, losmFaceCurrentLO_def,
    losmFaceScalarFluxLO_def, losmFaceScalarFluxLO_def]
  simp only [↓reduceIte, one_ne_zero, hne0, dite_eq_left hlt]
  rw [show (⟨(i.succ : Fin (n + 1)).val - 1, by omega⟩ : Fin (n + 1)) = i.castSucc from
      Fin.ext (by simp [Fin.val_succ, Fin.val_castSucc]),
    show (⟨(i.castSucc : Fin (n + 1)).val + 1, hlt⟩ : Fin (n + 1)) = i.succ from
      Fin.ext (by simp [Fin.val_succ, Fin.val_castSucc])]
  ring

private theorem sum_fin_succ_face_telescope {n : ℕ} (L R : Fin (n + 1) → ℝ) :
    ∑ i : Fin (n + 1), (L i + R i) =
      L 0 + R (Fin.last n) + ∑ i : Fin n, (R i.castSucc + L i.succ) := by
  rw [Finset.sum_add_distrib, Fin.sum_univ_succ L, Fin.sum_univ_castSucc R,
    Finset.sum_add_distrib]
  ring

private theorem losmFaceCurrentLO_cast {n nx : ℕ} (h : n + 1 = nx)
    (φ J : Fin nx → Fin 2 → ℝ) (k : Fin (n + 1)) (α : Fin 2) :
    losmFaceCurrentLO (fun j ↦ φ (j.cast h)) (fun j ↦ J (j.cast h)) k α =
      losmFaceCurrentLO φ J (k.cast h) α := by
  subst h; rfl

private theorem losmFaceScalarFluxLO_cast {n nx : ℕ} (h : n + 1 = nx)
    (φ J : Fin nx → Fin 2 → ℝ) (k : Fin (n + 1)) (α : Fin 2) :
    losmFaceScalarFluxLO (fun j ↦ φ (j.cast h)) (fun j ↦ J (j.cast h)) k α =
      losmFaceScalarFluxLO φ J (k.cast h) α := by
  subst h; rfl

private def faceLeftEnergy {m : ℕ} (φ J : Fin m → Fin 2 → ℝ) (i : Fin m) : ℝ :=
  φ i 0 * J i 0 - φ i 0 * losmFaceCurrentLO φ J i 0 - J i 0 * losmFaceScalarFluxLO φ J i 0

private def faceRightEnergy {m : ℕ} (φ J : Fin m → Fin 2 → ℝ) (i : Fin m) : ℝ :=
  -φ i 1 * J i 1 + φ i 1 * losmFaceCurrentLO φ J i 1 + J i 1 * losmFaceScalarFluxLO φ J i 1

private theorem faceLeftEnergy_cast {n nx : ℕ} (h : n + 1 = nx)
    (φ J : Fin nx → Fin 2 → ℝ) (k : Fin (n + 1)) :
    faceLeftEnergy (fun j ↦ φ (j.cast h)) (fun j ↦ J (j.cast h)) k =
      faceLeftEnergy φ J (k.cast h) := by
  simp only [faceLeftEnergy, losmFaceCurrentLO_cast, losmFaceScalarFluxLO_cast]

private theorem faceRightEnergy_cast {n nx : ℕ} (h : n + 1 = nx)
    (φ J : Fin nx → Fin 2 → ℝ) (k : Fin (n + 1)) :
    faceRightEnergy (fun j ↦ φ (j.cast h)) (fun j ↦ J (j.cast h)) k =
      faceRightEnergy φ J (k.cast h) := by
  simp only [faceRightEnergy, losmFaceCurrentLO_cast, losmFaceScalarFluxLO_cast]

private theorem fin2_eq_zero_or_one (α : Fin 2) : α = 0 ∨ α = 1 := by fin_cases α <;> simp

/-- Discrete LLD pure-absorber $P_1$ sum-of-squares energy identity: summing the cellwise inner
products over all $n_x$ cells telescopes interior interfaces into non-negative face-jump
penalties plus boundary and cell-volume quadratic forms. -/
theorem discretePureAbsorberP1_energy_identity {mesh : SpatialMesh} {σt : Fin mesh.nx → ℝ}
    {δφ δJ : Fin mesh.nx → Fin 2 → ℝ}
    (hp1 : HoldsDiscretePureAbsorberP1 mesh σt δφ δJ) :
    (1 / 4 : ℝ) * δφ ⟨0, mesh.nx_pos⟩ 0 ^ 2 + (3 / 4 : ℝ) * δJ ⟨0, mesh.nx_pos⟩ 0 ^ 2 +
      (1 / 4 : ℝ) * δφ ⟨mesh.nx - 1, Nat.sub_lt mesh.nx_pos Nat.one_pos⟩ 1 ^ 2 +
      (3 / 4 : ℝ) * δJ ⟨mesh.nx - 1, Nat.sub_lt mesh.nx_pos Nat.one_pos⟩ 1 ^ 2 +
      ∑ i : Fin (mesh.nx - 1),
        ((1 / 4 : ℝ) * (δφ (i.castSucc.cast (Nat.sub_add_cancel mesh.nx_pos)) 1 -
            δφ (i.succ.cast (Nat.sub_add_cancel mesh.nx_pos)) 0) ^ 2 +
          (3 / 4 : ℝ) * (δJ (i.castSucc.cast (Nat.sub_add_cancel mesh.nx_pos)) 1 -
            δJ (i.succ.cast (Nat.sub_add_cancel mesh.nx_pos)) 0) ^ 2) +
      ∑ i : Fin mesh.nx,
        (cellWidth mesh i * σt i / 2) *
          (δφ i 0 ^ 2 + δφ i 1 ^ 2 + 3 * δJ i 0 ^ 2 + 3 * δJ i 1 ^ 2) = 0 := by
  have hcell_sum : ∑ i : Fin mesh.nx, ((faceLeftEnergy δφ δJ i + faceRightEnergy δφ δJ i) +
      (cellWidth mesh i * σt i / 2) *
        (δφ i 0 ^ 2 + δφ i 1 ^ 2 + 3 * δJ i 0 ^ 2 + 3 * δJ i 1 ^ 2)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦
      discretePureAbsorberP1_cell_identity mesh σt δφ δJ i (hp1.1 i) (hp1.2 i)
  have hnx : (mesh.nx - 1) + 1 = mesh.nx := Nat.sub_add_cancel mesh.nx_pos
  let φ' : Fin ((mesh.nx - 1) + 1) → Fin 2 → ℝ := fun k ↦ δφ (k.cast hnx)
  let J' : Fin ((mesh.nx - 1) + 1) → Fin 2 → ℝ := fun k ↦ δJ (k.cast hnx)
  have hLR_cast : ∀ k : Fin ((mesh.nx - 1) + 1),
      faceLeftEnergy φ' J' k + faceRightEnergy φ' J' k =
        faceLeftEnergy δφ δJ (k.cast hnx) + faceRightEnergy δφ δJ (k.cast hnx) := fun k ↦ by
    rw [faceLeftEnergy_cast, faceRightEnergy_cast]
  have hface : ∑ i : Fin mesh.nx, (faceLeftEnergy δφ δJ i + faceRightEnergy δφ δJ i) =
      (1 / 4 : ℝ) * δφ ⟨0, mesh.nx_pos⟩ 0 ^ 2 + (3 / 4 : ℝ) * δJ ⟨0, mesh.nx_pos⟩ 0 ^ 2 +
        (1 / 4 : ℝ) * δφ ⟨mesh.nx - 1, Nat.sub_lt mesh.nx_pos Nat.one_pos⟩ 1 ^ 2 +
        (3 / 4 : ℝ) * δJ ⟨mesh.nx - 1, Nat.sub_lt mesh.nx_pos Nat.one_pos⟩ 1 ^ 2 +
        ∑ i : Fin (mesh.nx - 1),
          ((1 / 4 : ℝ) * (δφ (i.castSucc.cast hnx) 1 - δφ (i.succ.cast hnx) 0) ^ 2 +
            (3 / 4 : ℝ) * (δJ (i.castSucc.cast hnx) 1 - δJ (i.succ.cast hnx) 0) ^ 2) := by
    rw [← Fintype.sum_equiv (Fin.castOrderIso hnx).toEquiv _ _ hLR_cast,
      sum_fin_succ_face_telescope (faceLeftEnergy φ' J') (faceRightEnergy φ' J')]
    simp only [faceLeftEnergy, faceRightEnergy,
      left_boundary_face_energy φ' J', right_boundary_face_energy φ' J',
      interior_face_energy φ' J']
    have h0 : ((0 : Fin ((mesh.nx - 1) + 1)).cast hnx) = ⟨0, mesh.nx_pos⟩ := rfl
    have hlast : ((Fin.last (mesh.nx - 1)).cast hnx) =
        ⟨mesh.nx - 1, Nat.sub_lt mesh.nx_pos Nat.one_pos⟩ := rfl
    simp only [φ', J', h0, hlast]; ring
  rw [Finset.sum_add_distrib, hface] at hcell_sum
  exact hcell_sum

/-- Uniqueness for the homogeneous discrete LLD pure-absorber $P_1$ system when $\sigma_{t,i} > 0$
on every cell: $\delta\phi_{i,\alpha} = 0$ and $\delta J_{i,\alpha} = 0$ for all `i` and `α`. -/
theorem discretePureAbsorberP1_eq_zero {mesh : SpatialMesh} {σt : Fin mesh.nx → ℝ}
    {δφ δJ : Fin mesh.nx → Fin 2 → ℝ}
    (hσt : ∀ i, 0 < σt i) (hp1 : HoldsDiscretePureAbsorberP1 mesh σt δφ δJ) :
    ∀ i α, δφ i α = 0 ∧ δJ i α = 0 := by
  have henergy := discretePureAbsorberP1_energy_identity hp1
  have hface_nn : 0 ≤ ∑ i : Fin (mesh.nx - 1),
      ((1 / 4 : ℝ) * (δφ (i.castSucc.cast (Nat.sub_add_cancel mesh.nx_pos)) 1 -
          δφ (i.succ.cast (Nat.sub_add_cancel mesh.nx_pos)) 0) ^ 2 +
        (3 / 4 : ℝ) * (δJ (i.castSucc.cast (Nat.sub_add_cancel mesh.nx_pos)) 1 -
          δJ (i.succ.cast (Nat.sub_add_cancel mesh.nx_pos)) 0) ^ 2) :=
    Finset.sum_nonneg fun i _ ↦ by positivity
  have hvol_term_nn : ∀ i ∈ (Finset.univ : Finset (Fin mesh.nx)),
      0 ≤ (cellWidth mesh i * σt i / 2) *
        (δφ i 0 ^ 2 + δφ i 1 ^ 2 + 3 * δJ i 0 ^ 2 + 3 * δJ i 1 ^ 2) := fun i _ ↦
    mul_nonneg (div_nonneg (mul_nonneg (cellWidth_pos mesh i).le (hσt i).le) (by norm_num))
      (by positivity)
  have hvol_nn : 0 ≤ ∑ i : Fin mesh.nx, (cellWidth mesh i * σt i / 2) *
      (δφ i 0 ^ 2 + δφ i 1 ^ 2 + 3 * δJ i 0 ^ 2 + 3 * δJ i 1 ^ 2) :=
    Finset.sum_nonneg hvol_term_nn
  have hb0φ : 0 ≤ (1 / 4 : ℝ) * δφ ⟨0, mesh.nx_pos⟩ 0 ^ 2 := by positivity
  have hb0J : 0 ≤ (3 / 4 : ℝ) * δJ ⟨0, mesh.nx_pos⟩ 0 ^ 2 := by positivity
  have hb1φ : 0 ≤ (1 / 4 : ℝ) * δφ ⟨mesh.nx - 1, Nat.sub_lt mesh.nx_pos Nat.one_pos⟩ 1 ^ 2 := by
    positivity
  have hb1J : 0 ≤ (3 / 4 : ℝ) * δJ ⟨mesh.nx - 1, Nat.sub_lt mesh.nx_pos Nat.one_pos⟩ 1 ^ 2 := by
    positivity
  have hvol_zero : ∑ i : Fin mesh.nx, (cellWidth mesh i * σt i / 2) *
      (δφ i 0 ^ 2 + δφ i 1 ^ 2 + 3 * δJ i 0 ^ 2 + 3 * δJ i 1 ^ 2) = 0 := by linarith
  have hcell_zero := (Finset.sum_eq_zero_iff_of_nonneg hvol_term_nn).mp hvol_zero
  intro i α
  have hi_zero := hcell_zero i (Finset.mem_univ i)
  have hc_pos : 0 < cellWidth mesh i * σt i / 2 :=
    div_pos (mul_pos (cellWidth_pos mesh i) (hσt i)) (by norm_num)
  have hsq_zero : δφ i 0 ^ 2 + δφ i 1 ^ 2 + 3 * δJ i 0 ^ 2 + 3 * δJ i 1 ^ 2 = 0 :=
    (mul_eq_zero.mp hi_zero).resolve_left hc_pos.ne'
  rcases fin2_eq_zero_or_one α with rfl | rfl
  · exact ⟨by nlinarith [sq_nonneg (δφ i 0), sq_nonneg (δφ i 1),
      sq_nonneg (δJ i 0), sq_nonneg (δJ i 1)],
      by nlinarith [sq_nonneg (δφ i 0), sq_nonneg (δφ i 1),
        sq_nonneg (δJ i 0), sq_nonneg (δJ i 1)]⟩
  · exact ⟨by nlinarith [sq_nonneg (δφ i 0), sq_nonneg (δφ i 1),
      sq_nonneg (δJ i 0), sq_nonneg (δJ i 1)],
      by nlinarith [sq_nonneg (δφ i 0), sq_nonneg (δφ i 1),
        sq_nonneg (δJ i 0), sq_nonneg (δJ i 1)]⟩

end DiscretePureAbsorberP1

section DiscreteNSMEquivalence

/-- Moment consistency of the coupled discrete NSM system: any solution $(\boldsymbol{\phi},
\boldsymbol{J}, \psi)$ of `HoldsDiscreteHighOrderLLD` and `HoldsDiscreteLOSMLLD` with
$\sigma_{t,i} > 0$ and quadrature orthogonality to the truncated $P_2$ scattering residual
satisfies $\boldsymbol{\phi} = \boldsymbol{\phi}[\psi]$ and
$\boldsymbol{J} = \boldsymbol{J}[\psi]$. -/
theorem discreteNSM_moments_eq {quad : AngularQuadrature} {mesh : SpatialMesh}
    {σt σs : Fin mesh.nx → ℝ} {fs : Fin mesh.nx → ℝ → ℝ} {q : Fin mesh.nx → Fin 2 → ℝ}
    {ψInPos ψInNeg : Fin quad.nmu → ℝ} {φ J : Fin mesh.nx → Fin 2 → ℝ}
    {ψ : Fin quad.nmu → Fin mesh.nx → Fin 2 → ℝ}
    (hσt : ∀ i, 0 < σt i) (hres : QuadratureVanishesResidual quad fs)
    (hho : HoldsDiscreteHighOrderLLD quad mesh σt σs fs q ψInPos ψInNeg φ J ψ)
    (hlosm : HoldsDiscreteLOSMLLD quad mesh σt σs fs q ψInPos ψInNeg φ J ψ) :
    φ = discreteCellScalarFlux quad ψ ∧ J = discreteCellCurrent quad ψ := by
  have hmom := discreteHighOrderLLD_moment_equations hho hres
  have hlosm' := (HoldsDiscreteLOSMLLD_iff quad mesh σt σs fs q ψInPos ψInNeg φ J ψ).mp hlosm
  let δφ : Fin mesh.nx → Fin 2 → ℝ := fun i α ↦ discreteCellScalarFlux quad ψ i α - φ i α
  let δJ : Fin mesh.nx → Fin 2 → ℝ := fun i α ↦ discreteCellCurrent quad ψ i α - J i α
  have hp1 : HoldsDiscretePureAbsorberP1 mesh σt δφ δJ := by
    refine (HoldsDiscretePureAbsorberP1_iff mesh σt δφ δJ).mpr ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> ext α
    · have hA := congrFun (hmom.1 i) α
      have hB := congrFun (hlosm'.1 i) α
      rcases fin2_eq_zero_or_one α with rfl | rfl
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
          lldBoundaryMatrix_mulVec_zero, lldInteriorMatrix_mulVec_zero,
          lldMassMatrix_mulVec_zero] at hA hB ⊢
        rw [← losmFaceCurrent_sub quad ψInPos ψInNeg
          (discreteCellScalarFlux quad ψ) (discreteCellCurrent quad ψ) φ J ψ i 0]
        linear_combination hA - hB
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
          lldBoundaryMatrix_mulVec_one, lldInteriorMatrix_mulVec_one,
          lldMassMatrix_mulVec_one] at hA hB ⊢
        rw [← losmFaceCurrent_sub quad ψInPos ψInNeg
          (discreteCellScalarFlux quad ψ) (discreteCellCurrent quad ψ) φ J ψ i 1]
        linear_combination hA - hB
    · have hA := congrFun (hmom.2 i) α
      have hB := congrFun (hlosm'.2 i) α
      rcases fin2_eq_zero_or_one α with rfl | rfl
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
          lldBoundaryMatrix_mulVec_zero, lldInteriorMatrix_mulVec_zero,
          lldMassMatrix_mulVec_zero] at hA hB ⊢
        rw [← losmFaceScalarFluxLO_sub
          (discreteCellScalarFlux quad ψ) (discreteCellCurrent quad ψ) φ J i 0]
        linear_combination 3 * (hA - hB)
      · simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
          lldBoundaryMatrix_mulVec_one, lldInteriorMatrix_mulVec_one,
          lldMassMatrix_mulVec_one] at hA hB ⊢
        rw [← losmFaceScalarFluxLO_sub
          (discreteCellScalarFlux quad ψ) (discreteCellCurrent quad ψ) φ J i 1]
        linear_combination 3 * (hA - hB)
  have hzero := discretePureAbsorberP1_eq_zero hσt hp1
  refine ⟨funext fun i ↦ funext fun α ↦ ?_, funext fun i ↦ funext fun α ↦ ?_⟩
  · exact (sub_eq_zero.mp (hzero i α).1).symm
  · exact (sub_eq_zero.mp (hzero i α).2).symm

/-- Equivalence between the coupled discrete LLD nonlinear second-moment (NSM) system and the
direct discrete-ordinates $S_N$-LLD Boltzmann transport equation when $\sigma_{t,i} > 0$, each cell
phase function is continuous, the quadrature annihilates the truncated $P_2$ scattering residual,
and cell-edge scalar fluxes are nonzero. -/
theorem discreteNSM_iff_discreteBTE {quad : AngularQuadrature} {mesh : SpatialMesh}
    {σt σs : Fin mesh.nx → ℝ} {fs : Fin mesh.nx → ℝ → ℝ} {q : Fin mesh.nx → Fin 2 → ℝ}
    {ψInPos ψInNeg : Fin quad.nmu → ℝ} {φ J : Fin mesh.nx → Fin 2 → ℝ}
    {ψ : Fin quad.nmu → Fin mesh.nx → Fin 2 → ℝ}
    (hσt : ∀ i, 0 < σt i) (hfs : ∀ i, Continuous (fs i))
    (hres : QuadratureVanishesResidual quad fs)
    (hflux : ∀ i α, discreteCellScalarFlux quad ψ i α ≠ 0) :
    (HoldsDiscreteHighOrderLLD quad mesh σt σs fs q ψInPos ψInNeg φ J ψ ∧
        HoldsDiscreteLOSMLLD quad mesh σt σs fs q ψInPos ψInNeg φ J ψ) ↔
      (HoldsDiscreteBTELLD quad mesh σt σs fs q ψInPos ψInNeg ψ ∧
        φ = discreteCellScalarFlux quad ψ ∧ J = discreteCellCurrent quad ψ) := by
  constructor
  · rintro ⟨hho, hlosm⟩
    obtain ⟨hφ, hJ⟩ := discreteNSM_moments_eq hσt hres hho hlosm
    refine ⟨(HoldsDiscreteBTELLD_iff quad mesh σt σs fs q ψInPos ψInNeg ψ).mpr fun i m ↦ ?_,
      hφ, hJ⟩
    have hho_im := (HoldsDiscreteHighOrderLLD_iff quad mesh σt σs fs q ψInPos ψInNeg φ J ψ).mp
      hho i m
    rw [hφ, hJ, discreteProlongedRHS_eq_discreteBTERHS hfs hflux m i] at hho_im
    exact hho_im
  · rintro ⟨hbte, hφ, hJ⟩
    have hho : HoldsDiscreteHighOrderLLD quad mesh σt σs fs q ψInPos ψInNeg φ J ψ := by
      refine (HoldsDiscreteHighOrderLLD_iff quad mesh σt σs fs q ψInPos ψInNeg φ J ψ).mpr
        fun i m ↦ ?_
      rw [hφ, hJ, discreteProlongedRHS_eq_discreteBTERHS hfs hflux m i]
      exact (HoldsDiscreteBTELLD_iff quad mesh σt σs fs q ψInPos ψInNeg ψ).mp hbte i m
    exact ⟨hho, discreteHighOrderLLD_moments_eq_discreteLOSMLLD hho hres hφ hJ⟩

end DiscreteNSMEquivalence

section DiscreteFixedPointIteration

/-- State of the discrete LLD Nonlinear Second-Moment (NSM) fixed-point iteration scheme at outer
iteration `step`, recording the discrete cell-edge scalar flux `φ`, angular current `J`, angular
flux `ψ`, second-moment closure `P`, cell-edge boundary closures `B0` and `B1`, nonlinear
Eddington factor `E`, nonlinear phase-residual factor `FStar`, and estimated convergence rate
`ρ`. -/
@[ext]
structure DiscreteNSMIterState (quad : AngularQuadrature) (mesh : SpatialMesh) where
  /-- Outer iteration index `s`. -/
  step : ℕ
  /-- Discrete cell-edge scalar flux $\boldsymbol{\phi}_i^{(s)} \in \mathbb{R}^2$. -/
  φ : Fin mesh.nx → Fin 2 → ℝ
  /-- Discrete cell-edge angular current $\boldsymbol{J}_i^{(s)} \in \mathbb{R}^2$. -/
  J : Fin mesh.nx → Fin 2 → ℝ
  /-- Discrete angular flux $\boldsymbol{\psi}_{m,i}^{(s)} \in \mathbb{R}^2$. -/
  ψ : Fin quad.nmu → Fin mesh.nx → Fin 2 → ℝ
  /-- Discrete second-moment closure $\boldsymbol{P}_i^{(s)} \in \mathbb{R}^2$. -/
  P : Fin mesh.nx → Fin 2 → ℝ
  /-- Left cell-edge boundary closure factor $B_{i,0}^{(s)}$. -/
  B0 : Fin mesh.nx → ℝ
  /-- Right cell-edge boundary closure factor $B_{i,1}^{(s)}$. -/
  B1 : Fin mesh.nx → ℝ
  /-- Discrete nonlinear Eddington factor $\boldsymbol{E}_i^{(s)} \in \mathbb{R}^2$. -/
  E : Fin mesh.nx → Fin 2 → ℝ
  /-- Discrete nonlinear phase-residual factor $\boldsymbol{F}_{s,m,i}^{*(s)} \in \mathbb{R}^2$. -/
  FStar : Fin quad.nmu → Fin mesh.nx → Fin 2 → ℝ
  /-- Estimated asymptotic convergence rate $\rho^{(s)}$. -/
  ρ : ℝ

/-- Construct a `DiscreteNSMIterState` at outer step `s` with all discrete closures and
prolongation factors computed directly from `ψ`. -/
def DiscreteNSMIterState.ofFlux (quad : AngularQuadrature) (mesh : SpatialMesh) (s : ℕ)
    (fs : Fin mesh.nx → ℝ → ℝ) (φ J : Fin mesh.nx → Fin 2 → ℝ)
    (ψ : Fin quad.nmu → Fin mesh.nx → Fin 2 → ℝ) (ρ : ℝ) : DiscreteNSMIterState quad mesh :=
  { step := s
    φ := φ
    J := J
    ψ := ψ
    P := discreteCellSecondMoment quad ψ
    B0 := discreteCellBoundaryB0 quad ψ
    B1 := discreteCellBoundaryB1 quad ψ
    E := discreteEddingtonFactor quad ψ
    FStar := discreteResidualFactor quad fs ψ
    ρ := ρ }

/-- Definitional unfolding of `DiscreteNSMIterState.ofFlux`. -/
theorem DiscreteNSMIterState.ofFlux_def (quad : AngularQuadrature) (mesh : SpatialMesh) (s : ℕ)
    (fs : Fin mesh.nx → ℝ → ℝ) (φ J : Fin mesh.nx → Fin 2 → ℝ)
    (ψ : Fin quad.nmu → Fin mesh.nx → Fin 2 → ℝ) (ρ : ℝ) :
    DiscreteNSMIterState.ofFlux quad mesh s fs φ J ψ ρ =
      { step := s
        φ := φ
        J := J
        ψ := ψ
        P := discreteCellSecondMoment quad ψ
        B0 := discreteCellBoundaryB0 quad ψ
        B1 := discreteCellBoundaryB1 quad ψ
        E := discreteEddingtonFactor quad ψ
        FStar := discreteResidualFactor quad fs ψ
        ρ := ρ } :=
  rfl

/-- One outer iteration step `prev ↦ curr` of the discrete LLD NSM scheme:
1. `curr.ψ` solves the linearized high-order LLD transport equation using `prev.φ`, `prev.J`, and
   `prev.ψ`.
2. `curr`'s closure and prolongation fields match the discrete functionals of `curr.ψ`.
3. `(curr.φ, curr.J)` solves the discrete LOSM LLD equations closed with `curr.ψ`. -/
def HoldsDiscreteNSMIterStep (quad : AngularQuadrature) (mesh : SpatialMesh)
    (σt σs : Fin mesh.nx → ℝ) (fs : Fin mesh.nx → ℝ → ℝ) (q : Fin mesh.nx → Fin 2 → ℝ)
    (ψInPos ψInNeg : Fin quad.nmu → ℝ)
    (prev curr : DiscreteNSMIterState quad mesh) : Prop :=
  curr.step = prev.step + 1 ∧
  (∀ i m, quad.mu m • (lldBoundaryMatrix *ᵥ upwindCellTrace quad ψInPos ψInNeg curr.ψ m i +
      lldInteriorMatrix *ᵥ curr.ψ m i) +
    (cellWidth mesh i * σt i) • (lldMassMatrix *ᵥ curr.ψ m i) =
    discreteProlongedRHS quad mesh σs fs q prev.φ prev.J prev.ψ m i) ∧
  curr.P = discreteCellSecondMoment quad curr.ψ ∧
  curr.B0 = discreteCellBoundaryB0 quad curr.ψ ∧
  curr.B1 = discreteCellBoundaryB1 quad curr.ψ ∧
  curr.E = discreteEddingtonFactor quad curr.ψ ∧
  curr.FStar = discreteResidualFactor quad fs curr.ψ ∧
  HoldsDiscreteLOSMLLD quad mesh σt σs fs q ψInPos ψInNeg curr.φ curr.J curr.ψ

/-- Characterization of `HoldsDiscreteNSMIterStep`. -/
@[simp] theorem HoldsDiscreteNSMIterStep_iff (quad : AngularQuadrature) (mesh : SpatialMesh)
    (σt σs : Fin mesh.nx → ℝ) (fs : Fin mesh.nx → ℝ → ℝ) (q : Fin mesh.nx → Fin 2 → ℝ)
    (ψInPos ψInNeg : Fin quad.nmu → ℝ)
    (prev curr : DiscreteNSMIterState quad mesh) :
    HoldsDiscreteNSMIterStep quad mesh σt σs fs q ψInPos ψInNeg prev curr ↔
      curr.step = prev.step + 1 ∧
      (∀ i m, quad.mu m • (lldBoundaryMatrix *ᵥ upwindCellTrace quad ψInPos ψInNeg curr.ψ m i +
          lldInteriorMatrix *ᵥ curr.ψ m i) +
        (cellWidth mesh i * σt i) • (lldMassMatrix *ᵥ curr.ψ m i) =
        discreteProlongedRHS quad mesh σs fs q prev.φ prev.J prev.ψ m i) ∧
      curr.P = discreteCellSecondMoment quad curr.ψ ∧
      curr.B0 = discreteCellBoundaryB0 quad curr.ψ ∧
      curr.B1 = discreteCellBoundaryB1 quad curr.ψ ∧
      curr.E = discreteEddingtonFactor quad curr.ψ ∧
      curr.FStar = discreteResidualFactor quad fs curr.ψ ∧
      HoldsDiscreteLOSMLLD quad mesh σt σs fs q ψInPos ψInNeg curr.φ curr.J curr.ψ :=
  Iff.rfl

/-- Any fixed point `(φ^{(s)} = φ^{(s-1)}, J^{(s)} = J^{(s-1)}, ψ^{(s)} = ψ^{(s-1)})` of the
discrete LLD NSM outer iteration solves the coupled discrete NSM system
`(HoldsDiscreteHighOrderLLD ∧ HoldsDiscreteLOSMLLD)`. -/
theorem discreteNSMFixedPoint_implies_discreteNSM {quad : AngularQuadrature}
    {mesh : SpatialMesh} {σt σs : Fin mesh.nx → ℝ} {fs : Fin mesh.nx → ℝ → ℝ}
    {q : Fin mesh.nx → Fin 2 → ℝ} {ψInPos ψInNeg : Fin quad.nmu → ℝ}
    {prev curr : DiscreteNSMIterState quad mesh}
    (hstep : HoldsDiscreteNSMIterStep quad mesh σt σs fs q ψInPos ψInNeg prev curr)
    (hφ_fp : curr.φ = prev.φ) (hJ_fp : curr.J = prev.J) (hψ_fp : curr.ψ = prev.ψ) :
    HoldsDiscreteHighOrderLLD quad mesh σt σs fs q ψInPos ψInNeg curr.φ curr.J curr.ψ ∧
      HoldsDiscreteLOSMLLD quad mesh σt σs fs q ψInPos ψInNeg curr.φ curr.J curr.ψ := by
  rcases (HoldsDiscreteNSMIterStep_iff quad mesh σt σs fs q ψInPos ψInNeg prev curr).mp hstep with
    ⟨_, hho, _, _, _, _, _, hlosm⟩
  refine ⟨(HoldsDiscreteHighOrderLLD_iff quad mesh σt σs fs q ψInPos ψInNeg
      curr.φ curr.J curr.ψ).mpr fun i m ↦ ?_, hlosm⟩
  have him := hho i m
  rw [← hφ_fp, ← hJ_fp, ← hψ_fp] at him
  exact him

/-- Any fixed point `(φ^{(s)} = φ^{(s-1)}, J^{(s)} = J^{(s-1)}, ψ^{(s)} = ψ^{(s-1)})` of the
discrete LLD NSM outer iteration solves `HoldsDiscreteBTELLD` and satisfies
`φ^{(s)} = discreteCellScalarFlux quad ψ^{(s)}` and
`J^{(s)} = discreteCellCurrent quad ψ^{(s)}`. -/
theorem discreteNSMFixedPoint_implies_discreteBTE {quad : AngularQuadrature}
    {mesh : SpatialMesh} {σt σs : Fin mesh.nx → ℝ} {fs : Fin mesh.nx → ℝ → ℝ}
    {q : Fin mesh.nx → Fin 2 → ℝ} {ψInPos ψInNeg : Fin quad.nmu → ℝ}
    {prev curr : DiscreteNSMIterState quad mesh}
    (hσt : ∀ i, 0 < σt i) (hfs : ∀ i, Continuous (fs i))
    (hres : QuadratureVanishesResidual quad fs)
    (hflux : ∀ i α, discreteCellScalarFlux quad curr.ψ i α ≠ 0)
    (hstep : HoldsDiscreteNSMIterStep quad mesh σt σs fs q ψInPos ψInNeg prev curr)
    (hφ_fp : curr.φ = prev.φ) (hJ_fp : curr.J = prev.J) (hψ_fp : curr.ψ = prev.ψ) :
    HoldsDiscreteBTELLD quad mesh σt σs fs q ψInPos ψInNeg curr.ψ ∧
      curr.φ = discreteCellScalarFlux quad curr.ψ ∧
      curr.J = discreteCellCurrent quad curr.ψ :=
  (discreteNSM_iff_discreteBTE hσt hfs hres hflux).mp
    (discreteNSMFixedPoint_implies_discreteNSM hstep hφ_fp hJ_fp hψ_fp)

/-- Non-vacuity fixed-point witness on the non-uniform 2-cell mesh `twoCellMesh` with $S_2$
Gauss-Legendre quadrature `s2Quadrature`, showing that `HoldsDiscreteNSMIterStep`,
`HoldsDiscreteHighOrderLLD`, and `HoldsDiscreteLOSMLLD` are jointly inhabited on a genuine
discrete transport solution. -/
theorem benchmark_holdsDiscreteNSMIterStep :
    let fsBench : Fin twoCellMesh.nx → ℝ → ℝ := fun _ _ ↦ 1 / (4 * π)
    let σtBench : Fin twoCellMesh.nx → ℝ := fun _ ↦ 1
    let σsBench : Fin twoCellMesh.nx → ℝ := fun _ ↦ 1 / 2
    let xNode (i : Fin twoCellMesh.nx) (α : Fin 2) : ℝ :=
      twoCellMesh.edges ⟨i.val + α.val,
        Nat.add_lt_add_of_lt_of_le i.isLt (Nat.lt_succ_iff.mp α.isLt)⟩
    let qBench (i : Fin twoCellMesh.nx) (α : Fin 2) : ℝ := 2 * π * (2 + xNode i α)
    let ψInPos : Fin s2Quadrature.nmu → ℝ := fun m ↦ 2 - s2Quadrature.mu m
    let ψInNeg : Fin s2Quadrature.nmu → ℝ := fun m ↦ 2 + 1 - s2Quadrature.mu m
    let ψBench (m : Fin s2Quadrature.nmu) (i : Fin twoCellMesh.nx) (α : Fin 2) : ℝ :=
      2 + xNode i α - s2Quadrature.mu m
    ∃ prev curr : DiscreteNSMIterState s2Quadrature twoCellMesh,
      HoldsDiscreteNSMIterStep s2Quadrature twoCellMesh σtBench σsBench fsBench
          qBench ψInPos ψInNeg prev curr ∧
        HoldsDiscreteHighOrderLLD s2Quadrature twoCellMesh σtBench σsBench fsBench
          qBench ψInPos ψInNeg curr.φ curr.J curr.ψ ∧
        HoldsDiscreteLOSMLLD s2Quadrature twoCellMesh σtBench σsBench fsBench
          qBench ψInPos ψInNeg curr.φ curr.J curr.ψ ∧
        curr.ψ = ψBench := by
  intro fsBench σtBench σsBench xNode qBench ψInPos ψInNeg ψBench
  obtain ⟨hbte, hres, hflux⟩ := benchmark_holdsDiscreteBTELLD
  have hbte' : HoldsDiscreteBTELLD s2Quadrature twoCellMesh σtBench σsBench fsBench
      qBench ψInPos ψInNeg ψBench := hbte
  have hflux' : ∀ i α, discreteCellScalarFlux s2Quadrature ψBench i α ≠ 0 := hflux
  have hnsm := (discreteNSM_iff_discreteBTE (fun _ ↦ zero_lt_one) (fun _ ↦ continuous_const)
    hres hflux').mpr ⟨hbte', rfl, rfl⟩
  let φBench := discreteCellScalarFlux s2Quadrature ψBench
  let JBench := discreteCellCurrent s2Quadrature ψBench
  let prev := DiscreteNSMIterState.ofFlux s2Quadrature twoCellMesh 0 fsBench φBench JBench ψBench
    (1 / 2)
  let curr := DiscreteNSMIterState.ofFlux s2Quadrature twoCellMesh 1 fsBench φBench JBench ψBench
    (1 / 2)
  refine ⟨prev, curr, ?_, hnsm.1, hnsm.2, rfl⟩
  exact (HoldsDiscreteNSMIterStep_iff s2Quadrature twoCellMesh σtBench σsBench fsBench
    qBench ψInPos ψInNeg prev curr).mpr
    ⟨rfl, (HoldsDiscreteHighOrderLLD_iff s2Quadrature twoCellMesh σtBench σsBench fsBench
      qBench ψInPos ψInNeg φBench JBench ψBench).mp hnsm.1,
      rfl, rfl, rfl, rfl, rfl, hnsm.2⟩

end DiscreteFixedPointIteration

end Papers.arxiv_2607_03967

